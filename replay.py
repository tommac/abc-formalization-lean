#!/usr/bin/env python3
"""Re-elaborate local Lean modules from source, using only prebuilt dependencies."""
import concurrent.futures as cf
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import shutil
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
SRC = ROOT / 'anc/lean'
OUT = ROOT / 'evidence'
packages = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else SRC / '.lake/packages'
cache = Path(sys.argv[2]).resolve() if len(sys.argv) > 2 else None
OUT.mkdir(exist_ok=True)
if cache:
    for source in ['QualityCore','QualityData']+['QualityShard'+str(i) for i in range(8)]:
        if (cache/(source+'.lean')).read_bytes() != (SRC/(source+'.lean')).read_bytes():
            raise SystemExit('Changed source ' + source)
    for lock in ['lean-toolchain','lake-manifest.json']:
        if (cache/lock).read_bytes() != (SRC/lock).read_bytes():
            raise SystemExit('Different dependency lock: ' + lock)
    print('PARTIAL REPLAY. Eight unchanged QualityShard modules imported from cache.')
else:
    print('FROM SOURCE. All local modules scheduled.')
version = subprocess.check_output(['lean', '--version'], cwd=SRC, text=True)
if 'version 4.35.0,' not in version:
    raise SystemExit(version)
paths = []
print(version.strip(), flush=True)
for pkg in json.loads((SRC / 'lake-manifest.json').read_text())['packages']:
    path = packages / pkg['name']
    rev = subprocess.check_output(['git', '-C', str(path), 'rev-parse', 'HEAD'], text=True).strip()
    if rev != pkg['rev']:
        raise SystemExit('Wrong dependency commit for ' + pkg['name'])
    print(pkg['name'], rev, flush=True)
    paths.append(str(path / '.lake/build/lib/lean'))
files = {p.stem:p for p in sorted(SRC.glob('*.lean'))}
deps = {n:set(re.findall(r'^import (\w+)', p.read_text(), re.M)) & files.keys()
        for n,p in files.items()}

def compile_one(name):
    start = time.monotonic()
    src = files[name]
    if cache and re.fullmatch(r'QualityShard[0-7]', name):
        obj = cache / '.lake/build/lib/lean' / (name+'.olean')
        shutil.copyfile(obj,build/obj.name)
        return (f'{name} CACHED   source ' + hashlib.sha256(src.read_bytes()).hexdigest()
                + '   olean ' + hashlib.sha256(obj.read_bytes()).hexdigest())
    result = subprocess.run(['lean', '-j1', '-o', str(build/(name+'.olean')), src.name],
                            cwd=SRC, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if result.returncode or 'declaration uses \'sorry\'' in result.stdout:
        raise RuntimeError(result.stdout)
    if name == 'AxiomAudit':
        (OUT/'axioms.txt').write_text(result.stdout)
    return (f'{name} OK   {time.monotonic()-start:.2f}s   '
            + hashlib.sha256(src.read_bytes()).hexdigest())

with tempfile.TemporaryDirectory(prefix='abc-lean-') as tmp:
    build = Path(tmp)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp]+paths))
    done, running = set(), {}
    with cf.ThreadPoolExecutor(max_workers=2) as pool:
        while len(done) < len(files):
            for n in files:
                if n not in done and n not in running.values() and deps[n] <= done:
                    running[pool.submit(compile_one,n)] = n
            if not running:
                raise RuntimeError('Dependency cycle')
            for job in cf.wait(running,return_when=cf.FIRST_COMPLETED).done:
                print(job.result(),flush=True)
                done.add(running.pop(job))
    subprocess.run([sys.executable,'scripts/check_axioms.py','AxiomAudit.lean',str(OUT/'axioms.txt')],
                   cwd=SRC,check=True)
    commands = ['import AxiomAudit']
    names = re.findall(r'^#print axioms (\S+)', files['AxiomAudit'].read_text(), re.M)
    commands.extend('#check '+name for name in names)
    commands.extend('#print ABC.SUnit.'+name for name in ['modulus','Supported','Detects'])
    commands.extend('#check ABC.Quality.q'+str(q)+'_sh'+str(i) for q in (14,15,16) for i in range(8))
    commands.extend('#print ABC.SUnit.'+name for name in
                    ['S23SolsLE','S235SolsLE','S2357SolsLE','S23Hits','S235Hits','S2357Hits'])
    commands.extend('#print ABC.Quality.'+name for name in ['Hits14_100k','Hits15_1M','Hits16_10M'])
    report = subprocess.run(['lean','-j1','--stdin'],cwd=SRC,env=env,input='\n'.join(commands)+'\n',
                            text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (OUT/'types-and-lists.txt').write_text(report.stdout)
    report.check_returncode()
    print('Recompiled',len(files)-(8 if cache else 0),'project modules. Exported',len(names),'audited types, 24 shard types and nine lists.')
