"""Independent finite tests for the mixed query results. Pure CPython, no dependencies."""
from itertools import combinations, product
from pathlib import Path
from random import Random
import json

def gf2matrix(k,es):
    A=[0]*k
    for i,j in es:A[i]^=1<<j;A[j]^=1<<i
    return A
def parity(v):return v.bit_count()&1
def radical(A):
    # return unique nonzero kernel vector or zero when corank != 1
    B=A[:];n=len(B);ids=[]
    for j in range(n):
        m=len(ids)
        a=next((i for i in range(m,n) if B[i]>>j&1),None)
        if a is None:continue
        B[m],B[a]=B[a],B[m]
        for i in range(n):
            if i!=m and B[i]>>j&1:B[i]^=B[m]
        ids.append(j)
    if len(ids)!=n-1:return 0
    gap=next(j for j in range(n) if j not in ids)
    x=(1<<gap)+sum(((B[i]>>gap)&1)<<j for i,j in enumerate(ids))
    assert x and all(not parity(t&x) for t in A)
    return x
def profiles(k,E,gaps):
    return [radical(gf2matrix(k,E+[g for j,g in enumerate(gaps) if m>>j&1])) for m in range(1<<len(gaps))]
def pf2(A,mask):
    if not mask:return 1
    i=(mask&-mask).bit_length()-1
    t=mask^(1<<i);W=t&A[i];v=0
    while W:
        b=W&-W; W^=b
        v^=pf2(A,t^b)
    return v

def simulate(d,samples,rng):
    k=d-1
    holes=[(0,1),(2,3)]
    es=[e for e in combinations(range(k),2) if e not in holes]
    first=len(es); assert first==d*(d-1)//2-d-1
    cases=0; valid=0; solved=0; combo=0; maxsupport=0
    for m in (range(1<<first) if not samples else [rng.getrandbits(first) for _ in range(samples)]):
        cases+=1
        E=[e for j,e in enumerate(es) if m>>j&1]
        R=profiles(k,E,holes)
        W={r for r in R if r}
        if not W:continue
        valid+=1
        assert all((x^y) not in W for x in W for y in W)
        f=next(u for u in range(1,1<<k) if all(parity(u&r) for r in W))
        if not any(all(r>>j&1 for r in W) for j in range(k)):combo+=1
        maxsupport=max(maxsupport,f.bit_count())
        j=(f&-f).bit_length()-1
        qs=[(1<<i)^(((f>>i)&1)<<j) for i in range(k) if i!=j]
        assert len(qs)+2==d and all(q and not parity(q&f) for q in qs)
        for g,r in enumerate(R):
            inner=E+[e for b,e in enumerate(holes) if g>>b&1]
            # d=6 loops through every full matrix, including invalid ones.
            for star in (range(1<<k) if not samples else [rng.getrandbits(k) for _ in range(3)]):
                full=gf2matrix(d,inner+[(i,k) for i in range(k) if star>>i&1])
                assert pf2(full,(1<<d)-1)==parity(star&r)
                if not parity(star&r): continue
                reply=[parity(star&q) for q in qs]
                zero_at_j=sum(v<<i for i,v in zip((i for i in range(k) if i!=j),reply))
                decoded=zero_at_j if parity(zero_at_j&r) else zero_at_j^f
                assert decoded==star
                solved+=1
    return dict(d=d,first=first,second=d,first_transcripts=cases,feasible=valid,
                need_noncoordinate_star_direction=combo,successful_decodes=solved,max_chosen_weight=maxsupport,
                coverage="all" if not samples else "sample")
def three(k):
    # F2 obstruction with extra disjoint holes, k=2r+1 interior vertices.
    assert k&1 and k>=7
    gaps=[(0,1),(2,3),(4,5)]+[(i,i+1) for i in range(7,k,2)]
    known=[(0,2),(0,4),(2,4),(1,k-1),(3,k-1),(5,k-1)]+[(j,j+1) for j in range(6,k-1,2)]
    P=profiles(k,known,gaps)
    assert P[:8]==[0,40,34,26,10,38,41,21+(1<<(k-1))]
    for delta in range(len(P)):
        U=[(p,P[i^delta]) for i,p in enumerate(P) if p and P[i^delta]]
        if any(a!=b for a,b in U):continue
        eqs={a for a,b in U}
        assert any((a^b) in eqs for a in eqs for b in eqs)
    return dict(k=k,gaps=len(gaps),direction_classes=len(P),base_profiles=P[:8])
def full_difference(k):
    # direct difference set in the d=8 example: 3 internal bits and 7 star bits
    P=profiles(k,[(0,2),(0,4),(2,4),(1,6),(3,6),(5,6)],[(0,1),(2,3),(4,5)])
    level=[(i<<k)+a for i,r in enumerate(P) for a in range(1<<k) if parity(a&r)]
    diff={x^y for x in level for y in level}
    assert len(diff)==1<<(k+3)
    return dict(size=len(level),differences=len(diff))
def field_test(q):
    # q=4 via X^2+X+1, other q prime
    def mul(a,b):
        if q!=4:return a*b%q
        return (a if b&1 else 0) ^ (((a<<1)^(7 if a&2 else 0)) if b&2 else 0)
    def add(a,b):return a^b if q==4 else (a+b)%q
    def sub(a,b):return a^b if q==4 else (a-b)%q
    def diffs(V):return {tuple(sub(a,b) for a,b in zip(x,y)) for x in V for y in V}
    def pf(M,s):
        if not s:return 1
        out=0
        for j,b in enumerate(s[1:],1):
            term=mul(M.get((s[0],b),0),pf(M,s[1:j]+s[j+1:]))
            out=(add if j&1 else sub)(out,term)
        return out
    level=[]
    for u,v,x,y,z in product(range(q),repeat=5):
        f=add(add(mul(u,x),mul(v,y)),mul(mul(u,v),z))
        A={(1,2):u,(3,4):v,(1,5):1,(3,5):1,(0,4):sub(0,x),(0,2):sub(0,y),(0,5):z}
        assert pf(A,list(range(6)))==f
        if f==1:level.append((u,v,x,y,z))
    n=len(diffs(level))
    assert (n==q**5)==(q>2)
    return dict(q=q,level1_size=len(level),differences=n,ambient=q**5)

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Enable Python assertions")
    rng=Random(8291)
    result=dict(seed=8291,decoder=[simulate(d,0 if d==6 else 350,rng) for d in (6,8,10,12)],
        three_holes=[three(k) for k in (7,9,11,13,15)],direct_three=full_difference(7),
        two_hole_fibres=[field_test(q) for q in (2,3,4,5)])
    print(json.dumps(result,indent=2))
    Path(__file__).with_suffix(".json").write_text(json.dumps(result,indent=2)+"\n")
