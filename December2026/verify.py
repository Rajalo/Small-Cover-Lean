"""Run in the project directory with 'lake env python3 verify.py'.
Build every project module into a fresh directory without using previous project
oleans. Only the pinned external dependency paths are read from LEAN_PATH."""
from pathlib import Path
import os, subprocess, re, sys, concurrent.futures as cf, tempfile, time
root=Path.cwd()
modules = {'.'.join(f.with_suffix('').parts): f for f in
           [Path('SmallCover.lean'),*sorted(Path('SmallCover').rglob('*.lean'))]}
deps = {m:set(re.findall(r'^import (SmallCover[.\w]*)',f.read_text(), re.M)) for m,f in modules.items()}
seen=set()
def visit(m):
    if m in seen: return
    seen.add(m)
    for dep in deps[m]: visit(dep)
visit('SmallCover')
if seen!=set(modules): raise RuntimeError('Unimported modules: '+repr(set(modules)-seen))
def call(args):
    r=subprocess.run(args,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if r.stdout: print(r.stdout,end='',flush=True)
    r.check_returncode()
flags=['lean','-j2','-t0','-DwarningAsError=true','-DautoImplicit=false']
def compile_one(m):
    f=modules[m]
    o=out/f.with_suffix('.olean')
    o.parent.mkdir(exist_ok=True,parents=True)
    call(flags+['-o',str(o),str(f)])
    return m
def compile_all(members):
    pending = set(members)
    done=set(modules)-pending
    running=set()
    with cf.ThreadPoolExecutor(max_workers=int(os.environ.get('JOBS','4'))) as pool:
        while pending or running:
            for m in sorted(pending):
                if deps[m] <= done:
                    pending.remove(m)
                    running.add(pool.submit(compile_one,m))
            if not running: raise RuntimeError('Import cycle')
            finished,running=cf.wait(running,return_when=cf.FIRST_COMPLETED)
            for f in finished:
                m=f.result()
                done.add(m)
                print(f'{len(done):3d}/{len(modules)} checked {m}',flush=True)
if __name__=='__main__':
    call(['lean','--version'])
    print('Project compiler flags:', *flags[1:],flush=True)
    with tempfile.TemporaryDirectory(prefix="small-cover-") as td:
        out=Path(td)
        paths=[str(out)]+[x for x in os.environ['LEAN_PATH'].split(os.pathsep)
              if x and Path(x).resolve()!=(root/'.lake/build/lib/lean').resolve()]
        os.environ['LEAN_PATH']=os.pathsep.join(paths)
        compile_all(modules)
        for f in ['Audit.lean','Examples.lean','Regression.lean','External.lean','Statements.lean','Run.lean']:
            call(['lean','-t0','-DwarningAsError=true',f])
            print('PASS',f,flush=True)
