"""Check source text against pinned files, not semantics across elaborators."""
from pathlib import Path
import hashlib
import re
import subprocess
import sys
BASE = Path(__file__).resolve().parent
REV = "ace03396d6d62ed2a6e6d5bf29041c0dd6790e5f"
PINS = {
    "FormalConjectures/Wikipedia/ABC.lean": "e05d9ee80f0e05233958028176323b94341eececc0defd9449b8ddeb11dbca88",
    "FormalConjectures/ErdosProblems/977.lean": "ff746d4fb88e69df42868e9094cde9ed5ecf0767779b25e3b9c8e5fa40706ef4",
    "FormalConjecturesForMathlib/Data/Nat/MaxPrimeFac.lean": "9bda7e76c439c23a87826867d6fe81f5399b90b389095052cb7c26c317c07923"
}

def source(text):
    from verify_abc_suite import strip_lean_comments
    return strip_lean_comments(text)

def one(pattern,t):
    m=re.findall(pattern,t,re.M|re.S)
    if len(m)!=1:
        raise ValueError(f'Expected one match for {pattern!r}. Found {len(m)}.')
    return ' '.join(m[0].split())

def same(name,got,want):
    if got!=want:
        raise ValueError(f'{name} differs\n{got}\n{want}')
    print('MATCH',name,got)

def compare(repo=None):
    print('Upstream',REV,'checked against Git objects' if repo else 'pinned snapshots')
    files=[]
    for file,digest in PINS.items():
        b=(BASE/'upstream'/(Path(file).name+'.txt')).read_bytes()
        if hashlib.sha256(b).hexdigest()!=digest:
            raise ValueError('Bad digest '+file)
        if repo and b!=subprocess.check_output(['git','-C',repo,'show',REV+':'+file]):
            raise ValueError('Git object differs '+file)
        print(digest,file)
        files.append(source(b.decode()))
    abc,erdos,nat=files
    mine=source((BASE/'lean/EquivalencesAndConsequences.lean').read_text())
    for f,name in [(abc,'radical'),(abc,'quality'),(nat,'maxPrimeFac')]:
        pat=r'^((?:noncomputable )?def '+name+r' [^\n]+)$'
        same(name,one(pat,mine),one(pat,f))
    for upstream,local in [('abc','ABCStmt'),('abc.variants.lt_constant_mul','ABCLtConstantMulStmt'),
                           ('abc.variants.quality','ABCQualityStmt')]:
        body=one(r'^theorem '+re.escape(upstream)+r' \(ε : ℝ\) \(hε : 0 < ε\) :\s*(.*?) := by',abc)
        actual=one(r'^def '+local+r' : Prop :=\s*(.*?)(?=\n\S)',mine)
        same(local,actual,'∀ (ε : ℝ), 0 < ε → '+body)
    body=one(r'^theorem erdos_977\.variants\.factorial :\s*(.*?) := by',erdos)
    actual=one(r'^theorem erdos_977_factorial_of_abc \(habc : ABCStmt\) :\s*(.*?) := by',mine)
    same('factorial conclusion only',actual,body)

if __name__=='__main__':
    compare(sys.argv[1] if len(sys.argv)>1 else None)
