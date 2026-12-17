"""Fresh cross-development build using Lean 4.37.0 / Std and Python 3.11+."""
from pathlib import Path
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[1]
exe = shutil.which(sys.argv[1] if len(sys.argv) > 1 else "lean")
if exe is None:
    raise SystemExit("Supply the path to a Lean 4.37.0 executable.")
exe = str(Path(exe).resolve())
binary_order = "Forms Split Count Difference Arith Lower Fixed Rounds Mass Signs Families Genesis Pivot Separate Holes Common Mixed".split()
sources = [root / "D3" / "Pf.lean"] + [root / "Binary" / (x + ".lean") for x in binary_order] + [
    root / "Bridge" / "PfaffianBridge.lean"
]
targets = {
    "nd_iff_pf_one", "coordMat_fromMat", "fromMat_coordMat",
    "readEdges_matrix", "fromMat_nd_iff", "strategy_pfaffian",
}
allowed = {"propext", "Classical.choice", "Quot.sound"}

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def run(args, wd, env):
    proc = subprocess.run([exe, *args], cwd=wd, env=env, capture_output=True)
    output = (proc.stdout + proc.stderr).decode("utf-8").replace("\r", "")
    print(output, end="", flush=True)
    if proc.returncode or re.search(r"warning:|error[:(]|sorryAx|ofReduceBool|Lean\.ofReduce", output):
        raise RuntimeError(args)
    return output

def main():
    seen = set()
    with tempfile.TemporaryDirectory() as tmp:
        wd = Path(tmp)
        env = {**os.environ, "LEAN_PATH": str(wd)}
        version = run(["--version"], wd, env)
        if "version 4.37.0," not in version:
            raise ValueError(version)
        print("Lean executable SHA-256", sha(Path(exe)), flush=True)
        for src in sources:
            data = src.read_text("utf-8")
            if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b", data):
                raise ValueError(src.name)
            dst = wd / src.name
            shutil.copyfile(src, dst)
            print(sha(dst), src.relative_to(root).as_posix(), flush=True)
            log = run(["-DwarningAsError=true", "-o", src.stem + ".olean", src.name], wd, env)
            for line in log.splitlines():
                name = re.match(r"'([^']+)'", line)
                if "depends on axioms:" in line:
                    found = set(line.split("[", 1)[1].split("]", 1)[0].split(", "))
                    if found - allowed:
                        raise ValueError(line)
                    if name:
                        seen.add(name.group(1).split(".")[-1])
                elif "does not depend on any axioms" in line and name:
                    seen.add(name.group(1).split(".")[-1])
        if targets - seen:
            raise RuntimeError(f"Missing audit targets: {targets - seen}")
        print(f"PASS: fresh build of {len(sources)} modules; all {len(targets)} bridge targets audited.",
              flush=True)

if __name__ == "__main__":
    main()
