"""Agent governance on the Lucent core.

A resource is a kingdom, an agent's request is a vector, and a grant is a road.
Left door: the request is lawful. Right door: a person has approved it.
An action runs only when both doors are open.
"""
import hashlib
import json
from dataclasses import dataclass

from .gate import V7, Gate
from .ledger import Ledger


def _fingerprint(args):
    return hashlib.sha256(json.dumps(args, sort_keys=True).encode("utf-8")).hexdigest()


class Refused(PermissionError):
    pass


@dataclass
class _Request:
    agent: str
    action: str
    resource: str
    fingerprint: str
    lawful: bool
    needs_approval: bool
    approved: bool = False
    used: bool = False


class Governor:
    def __init__(self, approvers, strike_limit=3, ledger=None):
        self.approvers = frozenset(approvers)
        self.strike_limit = strike_limit
        self.ledger = ledger if ledger is not None else Ledger()
        self._laws = set()   # (action, resource) forbidden to every agent
        self._roads = {}     # (agent, action, resource) -> needs approval?
        self._strikes = {}
        self._requests = {}

    def grant(self, approver, agent, action, resource, needs_approval=True):
        self._check_approver(approver, agent)
        if (action, resource) in self._laws:  # never contradict a standing law
            self.ledger.write("contradiction", approver=approver, agent=agent, action=action, resource=resource)
            raise Refused(f"{action} {resource} is forbidden; lift that law first")
        self._roads[(agent, action, resource)] = bool(needs_approval)
        self.ledger.write("grant", approver=approver, agent=agent, action=action,
                          resource=resource, needs_approval=bool(needs_approval))

    def forbid(self, approver, action, resource):
        """Set a law for every agent. Grants that contradict it must be revoked first."""
        self._check_approver(approver)
        holders = sorted(a for a, act, res in self._roads if (act, res) == (action, resource))
        if holders:
            raise Refused(f"{', '.join(holders)} may still {action} {resource}; revoke that first")
        self._laws.add((action, resource))
        self.ledger.write("forbid", approver=approver, action=action, resource=resource)

    def lift(self, approver, action, resource):
        self._check_approver(approver)
        self._laws.discard((action, resource))
        self.ledger.write("lift", approver=approver, action=action, resource=resource)

    def revoke(self, approver, agent, action, resource):
        """Take a road away. Requests already judged on it stop being lawful."""
        self._check_approver(approver)
        self._roads.pop((agent, action, resource), None)
        for req in self._requests.values():
            if (req.agent, req.action, req.resource) == (agent, action, resource):
                req.lawful = False
        self.ledger.write("revoke", approver=approver, agent=agent, action=action, resource=resource)

    def request(self, agent, action, resource, args=None):
        """Judge a request. A YES is a judgment, not an approval (7VEL-GOV-A2)."""
        road = (agent, action, resource)
        lawful = road in self._roads
        if not lawful:  # an unlawful leap: remembered
            self._strikes[agent] = self._strikes.get(agent, 0) + 1
        # Light's memory: an agent that keeps leaping loses unsupervised access.
        watched = self._strikes.get(agent, 0) >= self.strike_limit
        req = _Request(agent, action, resource, _fingerprint(args), lawful,
                       needs_approval=watched or self._roads.get(road, True))
        receipt = self.ledger.write(
            "judgment", agent=agent, action=action, resource=resource, args_sha256=req.fingerprint,
            verdict=(V7.YES if lawful else V7.NO).name, needs_approval=req.needs_approval,
            strikes=self._strikes.get(agent, 0))
        self._requests[receipt["n"]] = req
        return receipt["n"]

    def gate(self, request_id):
        r = self._requests[request_id]
        return Gate.of(r.lawful, r.approved or not r.needs_approval)

    def approve(self, approver, request_id):
        req = self._requests[request_id]
        self._check_approver(approver, req.agent)
        if not req.lawful:
            raise Refused("approval cannot make an unlawful request lawful; grant a road first")
        req.approved = True
        self.ledger.write("approval", approver=approver, request=request_id)

    def execute(self, request_id, fn, args=None):
        """Run fn(args) once, only if both doors are open and args are unchanged."""
        req = self._requests[request_id]
        problem = None
        if self.gate(request_id) is not Gate.BOTH_OPEN:
            problem = f"gate is {self.gate(request_id).name}"
        elif req.used:
            problem = "request was already used"
        elif _fingerprint(args) != req.fingerprint:  # LTO-SPINE-06
            problem = "arguments changed after judgment"
        if problem:
            self.ledger.write("refused", request=request_id, reason=problem)
            raise Refused(problem)
        req.used = True
        self.ledger.write("started", request=request_id)
        try:
            result = fn(args)
        except Exception as e:
            self.ledger.write("failed", request=request_id, error=type(e).__name__)
            raise
        self.ledger.write("finished", request=request_id,
                          result_sha256=hashlib.sha256(repr(result).encode("utf-8")).hexdigest())
        return result

    def _check_approver(self, approver, agent=None):
        if approver not in self.approvers:
            raise Refused(f"{approver} is not an approver")
        if approver == agent:
            raise Refused("an agent cannot approve itself")
