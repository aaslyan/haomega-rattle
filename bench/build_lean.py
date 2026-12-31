#!/usr/bin/env python3
"""On the server: compiles bench/Bench.lean, and all the modules that it needs, to one program.

    build_lean.py OUTPUT_FOLDER

It uses HAomega's own sources and Lean 4.26 (scripts/build_haomega.py has to have run). Mathlib's cache has the C code of its
modules, and Lean makes HAomega's here. All of the C is compiled with -O3.
"""
import glob
import os
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.abspath(sys.argv[1])
SRC, OLEAN = f"{ROOT}/build/haomega/src", f"{ROOT}/build/haomega/olean"
BIN = os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.26.0/bin")
PACKAGES = glob.glob(f"{SRC}/.lake/packages/*")
ENV = dict(os.environ, LEAN_PATH=":".join([OUT, OLEAN] + [f"{p}/.lake/build/lib/lean" for p in PACKAGES]))
os.makedirs(f"{OUT}/c", exist_ok=True)

text = open(f"{ROOT}/lean/Printed.lean").read()
text = re.sub(r"/-- `rfl` that only.*?\n\n", "", text, flags=re.S)
text = re.sub(r"theorem \w+_eq : .*\n", "", text).replace("import Terms", "import HAomega.Syntax")
if text.count("\ndef ") != 14 or "theorem" in text or "Pilots." in text.split("-/", 1)[1]:
    sys.exit("lean/Printed.lean isn't what this expects")
open(f"{OUT}/BenchTerms.lean", "w").write(text)


def source(module):
    """Its root folder and its file."""
    path = module.replace(".", "/") + ".lean"
    for base in (OUT, f"{ROOT}/bench", SRC, f"{SRC}/Realizability/Core/ContinuousFunctionals", *PACKAGES):
        if os.path.exists(f"{base}/{path}"):
            return base, f"{base}/{path}"


deps = {}


def visit(module):
    if module in deps or not source(module):  # what has no source here is Lean's own library
        return
    deps[module] = []
    for found in re.findall(r"^(?:public )?(?:meta )?import (?:all )?([\w.«»]+)", open(source(module)[1]).read(), re.M):
        visit(found)
        deps[module].append(found)


visit("Bench")


def run(*words):
    done = subprocess.run(words, env=ENV, capture_output=True, text=True)
    if done.returncode:
        sys.exit(f"{' '.join(words)[:300]}\n{done.stdout[-1500:]}{done.stderr[-1500:]}")


def compile_module(module):
    base = f"{OUT}/c/{module}"
    if os.path.exists(base + ".o") and module not in ("BenchTerms", "Bench"):
        return
    c = [f"{p}/.lake/build/ir/{module.replace('.', '/')}.c" for p in PACKAGES]
    c = [f for f in c if os.path.exists(f)]
    if not c:
        c = [base + ".c"]
        extra = ["-o", f"{OUT}/{module}.olean"] if module == "BenchTerms" else []
        run(f"{BIN}/lean", "-DautoImplicit=false", *extra, "-R", source(module)[0], "-c", c[0], source(module)[1])
    run(f"{BIN}/leanc", "-c", "-O3", "-DNDEBUG", "-o", base + ".o", c[0])


compile_module("BenchTerms")
with ThreadPoolExecutor(16) as pool:
    list(pool.map(compile_module, [m for m in deps if m != "BenchTerms"]))
run(f"{BIN}/leanc", "-O3", "-o", f"{OUT}/bench_lean", *[f"{OUT}/c/{m}.o" for m in deps])
print(f"{len(deps)} modules")
