"""Generate Lean event topics and emission readers from Solidity ABI entries."""

import json
import re

from evm_tools import abi_signature


def generate_event(event: dict, *, with_view: bool = False) -> list[str]:
    """Emit declarations inside one event namespace. A data view supplies fromLog and View."""
    if event.get("type") != "event" or event.get("anonymous", False):
        raise ValueError("expected a non-anonymous ABI event")
    names = []
    for i, field in enumerate(event["inputs"]):
        if not isinstance(field.get("indexed"), bool):
            raise ValueError(f"{event['name']}: missing or invalid indexed flag at input {i}")
        if field["indexed"]:
            base = field.get("name", "").lstrip("_")
            name = base + "Topic" if re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", base) else f"word{i}"
            names.append(name if name not in names else f"word{i}")
    if len(names) > 3:
        raise ValueError(f"{event['name']}: more than three indexed inputs")
    signature = json.dumps(abi_signature(event))
    args = "".join(f" ({name} : UInt256)" for name in names)
    topics = ", ".join(["topic", *names])
    lines = [
        f"def topic : UInt256 := uInt256OfByteArray (KEC {signature}.toUTF8)", "",
        "/-- The signature followed by the indexed fields' raw topic words in ABI order. -/",
        f"def topics{args} : List UInt256 := [{topics}]", "",
    ]
    if with_view:
        if names:
            lines.extend(["structure Emission extends View where", *(f"  {n} : UInt256" for n in names), ""])
        result = "Emission" if names else "View"
        value = "⟨fromLog data, " + ", ".join(names) + "⟩" if names else "(fromLog data)"
        lines.extend([
            f"def emissions (emitter : AccountAddress) : List LogEntry → List {result} :=",
            "  ABI.Event.collect emitter topic fun",
            f"    | [{', '.join(names)}], data => some {value}",
            "    | _, _ => none", "",
        ])
    return lines
