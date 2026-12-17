from pathlib import Path
import hashlib, json, sys, subprocess, shutil, tempfile
root=Path(__file__).resolve().parent
if not __debug__:raise RuntimeError("Enable assertions.")
for line in (root/'manifest.sha256').read_text('utf8').splitlines():
    dig,name=line.split('  ',1)
    if hashlib.sha256((root/name).read_bytes()).hexdigest()!=dig: raise ValueError(name)
print("Manifest verified.",flush=True)
with tempfile.TemporaryDirectory() as tmp:
    for name in ['mixed','experiments']:
        src=root/'experiments'/(name+'.py')
        dst=Path(tmp)/src.name
        shutil.copyfile(src,dst)
        out=subprocess.check_output([sys.executable,'-B',str(dst)],cwd=tmp)
        expected=json.loads(src.with_suffix('.json').read_text('utf8'))
        if json.loads(out)!=expected or json.loads(dst.with_suffix('.json').read_text('utf8'))!=expected:
            raise ValueError('Unexpected output from '+name)
        print('PASS',name,flush=True)
if '--experiments-only' not in sys.argv:
    for name in ['D3','Binary','Bridge']:
        subprocess.run([sys.executable,str(root/name/'verify.py'),*sys.argv[1:]],check=True)
print('Requested checks passed.',flush=True)
