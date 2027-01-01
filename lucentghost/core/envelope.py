from typing import Any, Dict, List, Optional

def make_envelope(
    module: str,
    version: str,
    verdict: Dict[str, Any],
    payload: Any,
    trace: Optional[List[str]] = None,
) -> Dict[str, Any]:
    return {
        "module": module,
        "version": version,
        "trace": trace or [],
        "verdict": verdict,
        "payload": payload,
    }
