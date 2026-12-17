"""Independent clean build of the saved R2 release. No R2 verification script is run."""
import hashlib, os, re, sys, subprocess, tempfile, zipfile
from pathlib import Path

def sha(b): return hashlib.sha256(b).hexdigest()
def run(lean,args,tmp):
    p=subprocess.run([lean,*args],cwd=tmp,env={**os.environ,"LEAN_PATH":str(tmp)},stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    s=p.stdout.decode('utf8')
    print(s,end='',flush=True)
    if p.returncode or re.search(r'\b(?:warning:|error:|sorryAx|ofReduceBool)\b',s):
        raise RuntimeError(args)
    return s

def verify(archive,lean):
    with zipfile.ZipFile(archive) as z:
        assert z.testzip() is None
        assert len(z.namelist())==len(set(z.namelist()))
        source={n:z.read(n) for n in z.namelist()}
    print('Archive SHA256',sha(Path(archive).read_bytes()),flush=True)
    lines=source['manifest.sha256'].decode().splitlines()
    listed={}
    for line in lines:
        digest,name=line.split('  ',1)
        assert name not in listed
        listed[name]=digest
    assert set(listed)==source.keys()-{'manifest.sha256'}
    assert all(sha(source[n])==h for n,h in listed.items())
    print('CRC and complete manifest PASS',len(listed),flush=True)
    expected={
        'D3':('Instances','Promises','Boundary'),
        'Binary':('Mixed',)
    }
    inspections={
        'D3': '''#check D3.pf
#check D3.Batches
#check D3.Shape
#check D3.Star
#check D3.existsPf
#check D3.exactTwoBatches
#print axioms D3.exactTwoBatches
#print axioms D3.fixed_lower
#print axioms D3.savings
#print axioms D3.collision
#print axioms D3.adjacent''',
        'Binary': '''#check MTG.Candidate
#check MTG.Recovers
#check MTG.Holes.strategy
#check MTG.adaptiveMin
#print axioms MTG.Holes.strategy
#print axioms MTG.adaptiveMin
#print axioms MTG.signAnswer
#print axioms MTG.familyIff
#print axioms MTG.existsNormal'''
    }
    with tempfile.TemporaryDirectory() as t:
        run(lean,['--version'],Path(t))
    print('Executable SHA256',sha(Path(lean).read_bytes()),flush=True)
    for dir, roots in expected.items():
        with tempfile.TemporaryDirectory() as t:
            tmp=Path(t)
            mod={Path(n).stem:b for n,b in source.items() if n.startswith(dir+'/') and n.endswith('.lean')}
            todo=set(mod); done=set()
            while todo:
                progress=False
                for m in sorted(todo):
                    data=mod[m]
                    txt=data.decode('utf8')
                    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b',txt),m
                    deps=set(re.findall(r'(?m)^import\s+(\w+)',txt))
                    assert deps <= mod.keys() | {'Std'},deps
                    if (deps & mod.keys()) - done: continue
                    (tmp/(m+'.lean')).write_bytes(data)
                    print(dir,m,sha(data),flush=True)
                    run(lean,['-o',m+'.olean',m+'.lean'],tmp)
                    done.add(m);todo.remove(m);progress=True
                assert progress
            (tmp/'AuditChecks.lean').write_text('\n'.join('import '+m for m in roots)+'\n'+inspections[dir]+'\n',encoding='utf8')
            report=run(lean,['AuditChecks.lean'],tmp)
            queries=re.findall(r'depends on axioms: \[([^\]]*)\]',report)
            assert len(queries)==5,queries
            for q in queries: assert set(q.split(', ')) <= {'Classical.choice','propext','Quot.sound'},q
            print('PASS',dir,len(done),'modules; five separate audit axiom checks',flush=True)
    print('ALL PASS',flush=True)

if __name__=='__main__':
    verify(sys.argv[1],str(Path(sys.argv[2]).resolve()))
