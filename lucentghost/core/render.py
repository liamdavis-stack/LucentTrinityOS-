import json
from typing import Any, Dict

def render_json(env: Dict[str, Any], compact: bool = False) -> str:
    if compact:
        return json.dumps(env, separators=(",", ":"), ensure_ascii=False)
    return json.dumps(env, indent=2, ensure_ascii=False)

def render_py(env: Dict[str, Any], compact: bool = False) -> str:
    # repr() is a valid Python literal for dict/list/str/ints/etc.
    return repr(env)

def render_lucent(env: Dict[str, Any]) -> str:
    v = env.get("verdict", {}) or {}
    module = env.get("module", "?")
    version = env.get("version", "?")
    trace = env.get("trace", []) or []
    payload = env.get("payload", {}) or {}

    label = v.get("label", "?")
    value = v.get("value", "?")
    basis = v.get("basis", "?")
    reason = v.get("reason", "")

    payload_keys = list(payload.keys()) if isinstance(payload, dict) else []
    lines = []
    lines.append(f"[LUCENT-C] module={module} v{version}")
    lines.append(f"verdict: {label} ({value}) basis={basis}")
    if reason:
        lines.append(f"reason : {reason}")
    lines.append(f"trace  : {len(trace)} entr{'y' if len(trace)==1 else 'ies'}")
    if payload_keys:
        preview = ", ".join(payload_keys[:8])
        more = "" if len(payload_keys) <= 8 else f", +{len(payload_keys)-8} more"
        lines.append(f"payload: keys=[{preview}{more}]")
    else:
        lines.append("payload: (non-dict or empty)")
    return "\n".join(lines)

def render(env: Dict[str, Any], out: str, compact: bool = False) -> str:
    out = out.lower()
    if out == "json":
        return render_json(env, compact=compact)
    if out in ("py", "python"):
        return render_py(env, compact=compact)
    if out in ("lucent", "lucent-c", "lucentc"):
        return render_lucent(env)
    raise ValueError(f"Unknown --out mode: {out}")
