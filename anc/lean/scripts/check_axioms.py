#!/usr/bin/env python3
"""Verify that `AxiomAudit-output.txt` covers every `#print axioms` line in `AxiomAudit.lean`
and uses only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)."""
from __future__ import annotations

import re
import sys
from pathlib import Path

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main(audit_path: str, output_path: str) -> int:
    expected = sum(
        1
        for line in Path(audit_path).read_text(encoding="utf-8").splitlines()
        if line.lstrip().startswith("#print axioms")
    )
    text = Path(output_path).read_text(encoding="utf-8")

    errors = [line for line in text.splitlines() if "error:" in line.lower()]
    reports = re.findall(r"'(.+?)' depends on axioms: \[([^\]]*)\]", text)
    no_axioms = re.findall(r"'(.+?)' does not depend on any axioms", text)
    bad = []
    for name, axioms in reports:
        used = {a.strip() for a in axioms.split(",") if a.strip()}
        if not used <= ALLOWED:
            bad.append((name, sorted(used - ALLOWED)))

    total = len(reports) + len(no_axioms)
    print(
        f"{total} axiom reports for {expected} '#print axioms' lines; "
        f"{len(bad)} with axioms outside {sorted(ALLOWED)}; {len(errors)} error lines"
    )
    for name, extra in bad:
        print(f"NOT ALLOWED: {name} uses {', '.join(extra)}")
    for line in errors:
        print(f"ERROR: {line}")
    return 1 if (errors or bad or total != expected) else 0


if __name__ == "__main__":
    if len(sys.argv) == 1:
        base = Path(__file__).resolve().parent.parent
        sys.exit(main(str(base / "AxiomAudit.lean"), str(base / "AxiomAudit-output.txt")))
    if len(sys.argv) != 3:
        sys.exit("Usage: python3 scripts/check_axioms.py AxiomAudit.lean AxiomAudit-output.txt")
    sys.exit(main(sys.argv[1], sys.argv[2]))
