"""Require the exact audit names once each, fail on unexpected output or axioms."""
from pathlib import Path
import re
import sys
allowed = {'propext','Classical.choice','Quot.sound'}
source, report = (Path(p).read_text() for p in sys.argv[1:])
names = re.findall(r'^#print axioms (\S+)\s*$',source,re.M)
if len(names) != 50 or len(set(names)) != len(names):
    raise SystemExit("Expected exactly 50 distinct audit declarations")
found = []
for line in report.splitlines():
    if not line.strip():
        continue
    match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",line)
    if not match:
        raise SystemExit("Invalid output: " + line)
    found.append(match[1])
    used = {x.strip() for x in (match[2] or '').split(',') if x.strip()}
    if not used <= allowed:
        raise SystemExit('Unexpected axioms: ' + line)
if names != found:
    raise SystemExit('Unexpected, missing, duplicated or reordered axiom reports')
print(len(names),'names matched one for one. Axiom whitelist:',sorted(allowed))
