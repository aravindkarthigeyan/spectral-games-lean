"""Clean source rebuild, axiom audit, then optional replay by Lean's kernel."""
import argparse, os, re, subprocess, tempfile, sys
from pathlib import Path
from graphlib import TopologicalSorter
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED

parser = argparse.ArgumentParser()
parser.add_argument("--replay",action="store_true")
parser.add_argument("--jobs",type=int,default=2)
args = parser.parse_args()
os.chdir(Path(__file__).resolve().parent)
if not os.environ.get("LEAN_PATH"):
    sys.exit("Run lake env python3 check.py after installing mathlib.")
print(subprocess.check_output(["lean","--version"],text=True).strip(),flush=True)
paths = sorted(Path("Spectral").glob("*.lean")) + [Path("Spectral.lean")]
modules = {str(f.with_suffix("")).replace(os.sep,"."): f for f in paths}
deps = {name: re.findall(r"^import (Spectral[.\w]+)", f.read_text(), re.M) for name,f in modules.items()}
with tempfile.TemporaryDirectory() as tmp:
    out = Path(tmp)
    (out/"Spectral").mkdir()
    env = os.environ.copy()
    env["LEAN_PATH"] = tmp + os.pathsep + env["LEAN_PATH"]
    def run(*cmd):
        r = subprocess.run(cmd,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if r.stdout: print(r.stdout,flush=True,end="")
        if r.returncode: raise RuntimeError(str(cmd)+" failed")
        if "sorryAx" in r.stdout or "declaration uses" in r.stdout:
            raise RuntimeError("Axiom audit failed")
        return r.stdout
    def compile_module(name):
        f=modules[name]
        run("lean","-j2","-o",str(out/f.with_suffix(".olean")),str(f))
        print("PASS", name,flush=True)
    sorter = TopologicalSorter(deps)
    sorter.prepare()
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        running={}
        while sorter.is_active():
            for name in sorter.get_ready():
                running[pool.submit(compile_module,name)]=name
            done,_=wait(running,return_when=FIRST_COMPLETED)
            for future in done:
                future.result()
                sorter.done(running.pop(future))
    output=run("lean","Audit.lean")
    reports=re.findall(r"depends on axioms:\s*\[([^\]]*)\]",output)
    for report in reports:
        assert set(map(str.strip,report.split(","))) <= {"propext","Classical.choice","Quot.sound"},report
    assert len(reports)>=12
    print("PASS",len(modules),"modules and",len(reports),"axiom reports",flush=True)
    if args.replay:
        run("leanchecker","-v","Spectral")
        print("PASS kernel replay",flush=True)
