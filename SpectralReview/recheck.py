"""Rerun with the pinned Mathlib environment using lake env python3 ../SpectralReview/recheck.py."""
import os, subprocess, sys, tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
root = here.parent
project = root / "SpectralGames"
env = dict(os.environ, LEAN_NUM_THREADS="1", PYTHONUTF8="1")
if not env.get("LEAN_PATH"):
    sys.exit("Use lake env python3 ../SpectralReview/recheck.py inside SpectralGames with Mathlib installed.")
if "4.34.1," not in subprocess.check_output(["lean", "--version"], cwd=project, env=env, text=True):
    sys.exit("The pinned Lean toolchain is 4.34.1.")

def run(*cmd, cwd=project, variables=env):
    print("Running", *map(str,cmd), flush=True)
    subprocess.run(cmd, cwd=cwd, env=variables, check=True)

run(sys.executable, "check.py", "--jobs", "2", "--replay")
with tempfile.TemporaryDirectory() as tmp:
    out = Path(tmp)
    variables = dict(env, LEAN_PATH=tmp + os.pathsep + env["LEAN_PATH"])
    # Match the project version even when switching into the other directories.
    variables["ELAN_TOOLCHAIN"] = (project/"lean-toolchain").read_text().strip()
    run("lean", "-j2", "-o", out/"SpectralGames.olean", "SpectralGames.lean",
        cwd=root, variables=variables)
    run("lean", "-j2", "-o", out/"Bridge.olean", "Bridge.lean",
        cwd=here, variables=variables)
    run("lean", "-j2", "Examples.lean", cwd=here, variables=variables)
    run("leanchecker", "-v", "SpectralGames", "Bridge", cwd=here, variables=variables)
for file in ["verify.py", "test_oracle.py", "check_blocks.py"]:
    run(sys.executable, "-B", file, cwd=here)
