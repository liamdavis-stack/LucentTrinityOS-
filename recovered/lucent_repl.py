#!/usr/bin/env python3
import sys, random, traceback
from dataclasses import dataclass
from enum import IntEnum
from typing import Any, Dict, Callable, List, Optional

# ---------- 7VEL ----------
class V7(IntEnum):
    YES = 1
    NO = 2
    MAYBE = 3
    LIKELY = 4
    NOT_LIKELY = 5
    UNABLE_TO_DETERMINE = 6
    EMPTY_SET = 7

@dataclass
class Verdict:
    v: V7
    reason: str = ""
    basis: str = "evidence"  # evidence | inference | assumption | none

def vprint(ver: Verdict) -> str:
    return f"{ver.v.name}: {ver.reason} (basis={ver.basis})"

# ---------- minimal operator model ----------
@dataclass
class Artifact:
    data: Any
    trace: List[str]

Operator = Callable[[Artifact, Dict[str, Any]], Artifact]

def op_trace(msg: str) -> Operator:
    def _op(a: Artifact, ctx: Dict[str, Any]) -> Artifact:
        a.trace.append(msg)
        return a
    return _op

def op_set(key: str, value: Any) -> Operator:
    def _op(a: Artifact, ctx: Dict[str, Any]) -> Artifact:
        if not isinstance(a.data, dict):
            a.data = {"_": a.data}
        a.data[key] = value
        a.trace.append(f"set {key}={value!r}")
        return a
    return _op

def run_chain(artifact: Artifact, chain: List[Operator], ctx: Optional[Dict[str, Any]] = None) -> Artifact:
    ctx = ctx or {}
    for op in chain:
        artifact = op(artifact, ctx)
    return artifact

# ---------- REPL kernel ----------
BANNER = """LucentGhost Kernel REPL (Python/iSH)
Type Python. State persists.
Commands:
  :help            show help
  :seed N          set RNG seed
  :state           show kernel state keys
  :quit            exit
Try:
  a = Artifact(data={}, trace=[])
  chain = [op_trace("hello"), op_set("x", 42)]
  a = run_chain(a, chain)
  a
"""

def main():
    env: Dict[str, Any] = {
        # expose core objects
        "V7": V7,
        "Verdict": Verdict,
        "vprint": vprint,
        "Artifact": Artifact,
        "op_trace": op_trace,
        "op_set": op_set,
        "run_chain": run_chain,
        "random": random,
    }

    print(BANNER)

    buf: List[str] = []
    while True:
        try:
            prompt = ">>> " if not buf else "... "
            line = input(prompt)
        except (EOFError, KeyboardInterrupt):
            print("\n:quit")
            return

        line_stripped = line.strip()

        # commands
        if not buf and line_stripped.startswith(":"):
            parts = line_stripped.split()
            cmd = parts[0]

            if cmd == ":quit":
                return
            if cmd == ":help":
                print(BANNER)
                continue
            if cmd == ":seed":
                if len(parts) != 2 or not parts[1].lstrip("-").isdigit():
                    print("Usage: :seed N")
                    continue
                n = int(parts[1])
                random.seed(n)
                env["_seed"] = n
                print(f"seed set to {n}")
                continue
            if cmd == ":state":
                keys = sorted(k for k in env.keys() if not k.startswith("__"))
                print("state keys:", ", ".join(keys))
                continue

            print("unknown command. use :help")
            continue

        # accumulate multiline blocks
        buf.append(line)
        src = "\n".join(buf)

        # try execute when block is complete
        try:
            code_obj = compile(src, "<lucent_repl>", "exec")
        except SyntaxError as e:
            # incomplete blocks usually end with unexpected EOF
            msg = str(e)
            if "unexpected EOF" in msg or "expected an indented block" in msg:
                continue
            # real syntax error
            print("SyntaxError:", e)
            buf.clear()
            continue

        # run the code: show the value of an expression, otherwise execute
        try:
            try:
                expr_obj = compile(src, "<lucent_repl_expr>", "eval")
            except SyntaxError:
                exec(code_obj, env, env)
            else:
                val = eval(expr_obj, env, env)
                if val is not None:
                    print(repr(val))
        except Exception:
            traceback.print_exc()
        buf.clear()


if __name__ == "__main__":
    main()
