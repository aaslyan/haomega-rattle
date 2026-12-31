#!/usr/bin/env python3
"""Compile HAomega with its own Lean (4.26.0), without writing to its repository, or our port of it to Lean 4.35.0.

Usage, on the server:  scripts/build_haomega.py [--port] [MODULE ...]
With --port: the sources are lean/haomega, the results go to build/port/olean, and the default is every module.
Mathlib is the clone in build/m435/mathlib, at v4.35.0.
Default modules: what lean/EmitRattle.lean and the tests import. Results go to build/haomega/olean; a module is compiled
again only if its source or a dependency changed. Mathlib's compiled files come from `lake exe cache get`, run in the
copy at build/haomega/src. `lake build` isn't used, because it insists on rebuilding ProofWidgets.
"""
import glob, hashlib, os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ORIGIN = os.path.join(ROOT, '..', 'lean-math', 'Realizability')
SRC, OUT = f'{ROOT}/build/haomega/src', f'{ROOT}/build/haomega/olean'
LEAN = os.path.expanduser('~/.elan/toolchains/leanprover--lean4---v4.26.0/bin/lean')
PORT = '--port' in sys.argv
if PORT:
    sys.argv.remove('--port')
    SRC, OUT = f'{ROOT}/lean/haomega', f'{ROOT}/build/port/olean'
    LEAN = LEAN.replace('4.26.0', '4.35.0')
    MATHLIB = f'{ROOT}/build/m435/mathlib'
WANTED = sys.argv[1:] or ['HAomega.SquareRoot', 'HAomega.DerivFTC', 'HAomega.ExtractedEngines', 'HAomega.EmitHaskell',
                         'HAomega.UniformContinuity', 'HAomega.BanachModulus', 'HAomega.Weierstrass', 'HAomega.FixedPoint',
                         'HAomega.Taylor', 'HAomega.ODEExtraction']

if PORT and len(sys.argv) == 1:
    WANTED = [os.path.relpath(p, SRC)[:-5].replace('/', '.') for p in glob.glob(f'{SRC}/HAomega/**/*.lean', recursive=True)]
if not PORT:
    os.makedirs(SRC, exist_ok=True)
    subprocess.run(['rsync', '-a', '--delete', '--exclude=.lake', '--exclude=.git', ORIGIN + '/', SRC + '/'], check=True)
if not PORT and not os.path.isdir(f'{SRC}/.lake/packages/mathlib/.lake/build/lib/lean'):
    sys.exit(f'no Mathlib here: run `lake exe cache get` in {SRC}')

def path(m):
    for base in (SRC, f'{SRC}/Realizability/Core/ContinuousFunctionals'):
        p = f"{base}/{m.replace('.', '/')}.lean"
        if os.path.exists(p): return p

deps, text = {}, {}
def visit(m):
    if m in deps: return
    text[m] = open(path(m)).read()
    deps[m] = [d for d in re.findall(r'^(?:public )?import (\S+)', text[m], re.M) if path(d)]
    for d in deps[m]: visit(d)
for m in WANTED: visit(m)

digests = {}
def digest(m):
    if m not in digests:
        digests[m] = hashlib.sha256((LEAN + text[m] + ''.join(digest(d) for d in deps[m])).encode()).hexdigest()
    return digests[m]

packages = glob.glob(f'{SRC}/.lake/packages/*/.lake/build/lib/lean')
if PORT: packages = glob.glob(f'{MATHLIB}/.lake/packages/*/.lake/build/lib/lean') + [f'{MATHLIB}/.lake/build/lib/lean']
env = dict(os.environ, LEAN_PATH=':'.join([OUT] + packages))
# Lean 4.35 by default unfolds less when it compares implicit arguments. The proofs were written for the older rule.
# Some also take longer than its default limit.
OPTIONS = ['-DautoImplicit=false'] + (['-Dbackward.isDefEq.respectTransparency=false', '-DmaxHeartbeats=2000000'] if PORT else [])
def compile_module(m):
    base = f"{OUT}/{m.replace('.', '/')}"
    os.makedirs(os.path.dirname(base), exist_ok=True)
    start = time.time()
    r = subprocess.run(['nice', LEAN, *OPTIONS, '-R', SRC, '-o', base + '.olean', '-i', base + '.ilean',
                        path(m)], env=env, capture_output=True, text=True)
    open(base + '.log', 'w').write(r.stdout + r.stderr)
    if r.returncode == 0: open(base + '.sha', 'w').write(digest(m))
    if time.time() - start > 60 or r.returncode: print(f'{m}: {time.time()-start:.0f} s, exit {r.returncode}', flush=True)
    return r.returncode

def fresh(m):
    base = f"{OUT}/{m.replace('.', '/')}"
    return os.path.exists(base + '.sha') and open(base + '.sha').read() == digest(m)

done, running, bad = {m for m in deps if fresh(m)}, {}, []
print(f'{len(deps)} modules, {len(done)} up to date', flush=True)
with ThreadPoolExecutor(int(os.environ.get('JOBS', '12'))) as pool:
    while len(done) + len(bad) < len(deps):
        for m in deps:
            if m not in done and m not in running and m not in bad and all(d in done for d in deps[m]):
                running[m] = pool.submit(compile_module, m)
        if not running: break
        wait(running.values(), return_when=FIRST_COMPLETED)
        for m in [m for m, f in running.items() if f.done()]:
            (bad.append if running.pop(m).result() else done.add)(m)
print(f'{len(done)} of {len(deps)} modules compiled')
if bad: sys.exit('failed: ' + ', '.join(bad))
