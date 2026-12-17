"""Exhaustive F2 check of arbitrary linear second batches, coordinate first."""
from itertools import combinations
from collections import Counter
from pathlib import Path
import json

def check(d):
    edges=list(combinations(range(d),2))
    N=len(edges); size=1<<N
    def nonsingular(x):
        rows=[0]*d
        for i,(a,b) in enumerate(edges):
            if x>>i&1:
                rows[a]|=1<<b
                rows[b]|=1<<a
        for k in range(d):
            j=next((i for i in range(k,d) if rows[i]>>k&1),None)
            if j is None: return False
            rows[k],rows[j]=rows[j],rows[k]
            for i in range(k+1,d):
                if rows[i]>>k&1: rows[i]^=rows[k]
        return True
    good=[x for x in range(size) if nonsingular(x)]
    def valid(H):
        fibres={}
        for x in good: fibres.setdefault(x&H,[]).append(x)
        k=N-H.bit_count()
        m=1<<k
        for v in sorted(fibres.values(),key=len,reverse=True):
            if len(v)>m//2:return False
            if len(v)*(len(v)-1)//2+1<m:continue
            diff={0}
            for i,a in enumerate(v):
                diff.update(a^b for b in v[i+1:])
                if len(diff)==m:return False
        return True
    swap=[]
    for i in range(d-1):
        p=list(range(d))
        p[i],p[i+1]=p[i+1],p[i]
        swap.append([edges.index(tuple(sorted((p[a],p[b])))) for a,b in edges])
    seen=set(); counts=Counter(); reps=[]
    for H in range(size):
        if H in seen:continue
        orbit=[H];seen.add(H)
        for v in orbit:
            for perm in swap:
                u=sum(1<<j for i,j in enumerate(perm) if v>>i&1)
                if u not in seen:seen.add(u);orbit.append(u)
        if valid(H):
            counts[H.bit_count()]+=len(orbit)
            reps.append(dict(orbit=len(orbit),first=H.bit_count(),unasked=[e for i,e in enumerate(edges) if not H>>i&1]))
    return dict(dim=d,graphs=len(seen),matrices=len(good),counts=counts,types=reps)
if __name__=="__main__":
    data=[check(d) for d in (4,6)]
    print(json.dumps(data))
    Path(__file__).with_suffix(".json").write_text(json.dumps(data,indent=2)+"\n")
