"""Run with python verify.py [path-to-lean]. Python 3.11+, Lean 4.37.0, Std."""
import sys, re, hashlib, tempfile, shutil, subprocess, os
from pathlib import Path
root=Path(__file__).resolve().parent
exe=shutil.which(sys.argv[1] if len(sys.argv)>1 else "lean")
if not exe: raise SystemExit("Supply the Lean executable path as the first argument.")
exe=str(Path(exe).resolve())
order="Pf Query Upper Reduce Small Block Four Six Dense Step Classify Cost Batch Sizes Optimal Main Promises Boundary Instances".split()
targets={"win_iff_live","holePivot","deletePair","six","step","classification","theoremD3","sizes","firstMinimum","totalLower","exactTwoBatches","fixed_lower","fullPlan","otherLower","savings","collision","adjacent","over2","over3","overRat"}
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def run(args,p,env):
    proc=subprocess.run([exe]+args,cwd=p,env=env,capture_output=True)
    msg=(proc.stdout+proc.stderr).decode('utf-8').replace('\r','')
    print(msg,end='',flush=True)
    if proc.returncode or re.search(r"warning:|error[:(]|sorryAx|ofReduceBool|Lean\.ofReduce",msg):
        raise RuntimeError(args)
    return msg
def main():
    manifest=root/"manifest.sha256"
    if manifest.exists():
        for line in manifest.read_text("utf-8").splitlines():
            dig,fn=line.split("  ",1)
            if sha(root/fn)!=dig: raise ValueError("Mismatch: "+fn)
    seen=set()
    with tempfile.TemporaryDirectory() as tmp:
        p=Path(tmp)
        env={**os.environ,"LEAN_PATH":str(p)}
        v=run(["--version"],p,env)
        if "version 4.37.0," not in v: raise ValueError(v)
        print("Lean executable SHA-256",sha(Path(exe)),flush=True)
        for name in order:
            src=name+".lean"
            data=(root/src).read_text("utf-8")
            if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b",data):
                raise ValueError(src)
            shutil.copyfile(root/src,p/src)
            print(sha(p/src),src,flush=True)
            log=run(["-o",name+".olean",src],p,env)
            for line in log.splitlines():
                if "depends on axioms:" in line:
                    ax=set(line.split("[")[1].split("]")[0].split(", "))
                    if ax-{"Classical.choice","propext","Quot.sound"}: raise ValueError(line)
                    seen.add(line.split("'")[1].split(".")[-1])
                elif "does not depend on any axioms" in line:
                    seen.add(line.split("'")[1].split(".")[-1])
        if targets-seen: raise RuntimeError(str(targets-seen))
        print("PASS: fresh build of",len(order),"modules and",len(seen),"axiom reports.",flush=True)
if __name__=="__main__":main()
