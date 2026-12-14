"""Negative controls for the axiom and snapshot checks. All mutations are temporary."""
import subprocess
import sys
import tempfile
import shutil
from pathlib import Path

base = Path(__file__).resolve().parent
lean = base / 'lean'
audit = (lean / 'AxiomAudit.lean').read_text()
report = (lean / 'AxiomAudit-output.txt').read_text()
rows = report.splitlines(keepends=True)

def test(label, args, expected):
    result = subprocess.run([sys.executable, '-B', *args], text=True, capture_output=True)
    if (result.returncode == 0) != (expected is None) or (
            expected is not None and expected not in result.stdout + result.stderr):
        raise SystemExit(f'Unexpected outcome for {label}\n{result.stdout}{result.stderr}')
    print('Accepted' if expected is None else 'Rejected', label)

with tempfile.TemporaryDirectory() as folder:
    d = Path(folder)
    src = d / 'audit.lean'
    output = d / 'report.txt'
    def trial(label, text, expected, source=audit):
        src.write_text(source)
        output.write_text(text)
        test(label, [lean/'scripts/check_axioms.py',src,output],expected)

    trial('original audit', report, None)
    trial('missing line', ''.join(rows[:-1]), 'missing')
    trial('duplicate line', report + rows[-1], 'duplicated')
    trial('out of order', ''.join(rows[::-1]), 'reordered')
    trial('wrong name', report.replace('exists_infinite2357','wrongName',1), 'Unexpected')
    trial('unexpected dependency', report.replace('propext','sorryAx',1), 'Unexpected axioms')
    trial('truncated audit source and report', ''.join(rows[:-1]), 'exactly 50',
          audit[:audit.rfind('#print axioms')])
    for script in ['check_statements.py','verify_abc_suite.py']:
        shutil.copyfile(base/script,d/script)
    (d/'lean').mkdir()
    shutil.copyfile(lean/'EquivalencesAndConsequences.lean',d/'lean/EquivalencesAndConsequences.lean')
    shutil.copytree(base/'upstream', d/'upstream')
    args = [d/'check_statements.py']
    test('original snapshots',args,None)
    source = d/'upstream/MaxPrimeFac.lean.txt'
    source.write_bytes(source.read_bytes()+b'\n')
    test('altered MaxPrimeFac snapshot',args,'Bad digest')
    source.rename(d/'withheld.lean')
    test('missing MaxPrimeFac snapshot',args,'FileNotFoundError')
