"""Independent R2 audit: signed matchings, bitset fibre translations and prime-field lines."""
from itertools import combinations, product
from collections import defaultdict, Counter
from pathlib import Path
import json, math

def signed_matchings(vs, ix):
    if not vs:
        yield (), 1
        return
    a = vs[0]
    for j in range(1, len(vs)):
        for rest, sign in signed_matchings(vs[1:j]+vs[j+1:], ix):
            yield (ix[a,vs[j]],)+rest, sign * (-1)**(j-1)

def graph_orbits(d, edges):
    allmask = 1 << len(edges)
    ix = {e:i for i,e in enumerate(edges)}
    # Transpositions of 0 with any other vertex generate all permutations.
    maps = []
    for i in range(1,d):
        p=list(range(d)); p[0],p[i]=p[i],p[0]
        maps.append(tuple(1 << ix[tuple(sorted((p[a],p[b])))] for a,b in edges))
    seen = set()
    for h in range(allmask):
        if h in seen: continue
        orbit = {h}; pending = [h]
        while pending:
            v=pending.pop()
            for mp in maps:
                w=sum(e for i,e in enumerate(mp) if (v>>i)&1)
                if w not in orbit: orbit.add(w); pending.append(w)
        seen |= orbit
        yield h,len(orbit)
    assert len(seen)==allmask

def bitset_translation(v, delta, masks):
    # An XOR by a coordinate bit swaps the two halves of each block.
    while delta:
        flag=delta&-delta
        mask=masks[flag]
        v=((v&mask)<<flag)|((v>>flag)&mask)
        delta^=flag
    return v

def binary(d):
    E=list(combinations(range(d),2)); n=len(E); ix={e:i for i,e in enumerate(E)}
    pm=[sum(1<<i for i in m) for m,s in signed_matchings(tuple(range(d)),ix)]
    good=[x for x in range(1<<n) if sum((x&m)==m for m in pm)%2]
    both=Counter(); linear=Counter(); types=0
    for h,orbit in graph_orbits(d,E):
        types+=1
        unknown=[i for i in range(n) if not (h>>i)&1]; k=len(unknown)
        if not k: continue
        m=1<<k; full=(1<<m)-1
        masks={1<<j: full//((1<<(1<<j))+1) for j in range(k)}
        packed=[0]*(1<<n)
        # Keep the measured portion in its original coordinate positions.
        for x in good:
            packed[x]=sum(((x>>i)&1)<<j for j,i in enumerate(unknown))
        fibres=defaultdict(int)
        for x in good: fibres[x&h] |= 1<<packed[x]
        coord_ok=lin_ok=True
        for b in sorted(fibres.values(),key=int.bit_count,reverse=True):
            if b.bit_count()>m//2:
                coord_ok=lin_ok=False; break
            axis_ok = any(not (b & bitset_translation(b,1<<j,masks)) for j in range(k))
            if not axis_ok:
                coord_ok=False
                # Check all directions by translating the entire fibre,
                # without computing pair differences.
                if not any(not (b & bitset_translation(b,delta,masks))
                            for delta in range(1,m) if delta.bit_count()>1):
                    lin_ok=False; break
        if coord_ok: both[h.bit_count()]+=orbit
        if lin_ok: linear[h.bit_count()]+=orbit
        if lin_ok and d==6 and h.bit_count()==8:
            U=[E[i] for i in unknown]
            star=[v for v in range(d) if sum(v in e for e in U)==d-1]
            assert len(star)==1
            rest=[e for e in U if star[0] not in e]
            assert len(rest)==2 and len(set(sum(rest,())))==4
    result=dict(d=d,field=2,good=len(good),graphs=1<<n,orbits=types,entry=dict(sorted(both.items())),linear_second=dict(sorted(linear.items())))
    assert both==({2:12,3:8} if d==4 else {9:60,10:6}),result
    assert linear==({2:12,3:8} if d==4 else {8:90,9:60,10:6}),result
    return result

def ternary_four():
    d=4; q=3; E=list(combinations(range(d),2)); n=len(E); ix={e:i for i,e in enumerate(E)}
    pm=list(signed_matchings(tuple(range(d)),ix))
    result={}
    for t in (1,2):
        level=[a for a in product(range(q),repeat=n) if sum(s*math.prod(a[i] for i in m) for m,s in pm)%q==t]
        counts=[Counter(),Counter()]
        for h in range(1<<n):
            I=[i for i in range(n) if (h>>i)&1]
            U=[i for i in range(n) if not (h>>i)&1]
            if not U: continue
            k=len(U)
            fibres=defaultdict(set)
            for a in level: fibres[tuple(a[i] for i in I)].add(tuple(a[i] for i in U))
            # One representative of each one-dimensional subspace.
            directions=[v for v in product(range(q),repeat=k) if next((c for c in v if c),0)==1]
            ok=[True,True]
            for F in fibres.values():
                if len(F)>q**(k-1): ok=[False,False]; break
                def disjoint(v):
                    # q=3: testing +v suffices, since a collision with -v is reversed.
                    return all(tuple((x+y)%q for x,y in zip(a,v)) not in F for a in F)
                a=any(disjoint(v) for v in directions if sum(c!=0 for c in v)==1)
                if not a: ok[0]=False
                if not a and not any(disjoint(v) for v in directions if sum(c!=0 for c in v)>1):
                    ok[1]=False; break
            for i in range(2):
                if ok[i]: counts[i][len(I)]+=1
        result[t]=dict(good=len(level),entry=dict(sorted(counts[0].items())),linear_second=dict(sorted(counts[1].items())))
        assert counts[0]=={2:12,3:8},result
    return result

def witness(q,t):
    """Direct check of the two six-vertex paper witnesses and their cofactor supports."""
    E=list(combinations(range(6),2));ix={e:i for i,e in enumerate(E)}
    def pf(a,L):
        return sum(s*math.prod(a.get(E[i],0) for i in m)
                   for m,s in signed_matchings(tuple(L),ix))%q
    def supp(a):
        return [e for e in E if pf(a,[i for i in range(6) if i not in e])]
    path1={(1,5):1,(3,5):1,(1,2):1,(0,4):-t}
    path2={(1,5):1,(3,5):1,(3,4):1,(0,2):-t}
    c1={(0,2):1,(1,3):1,(4,5):-t}
    c2={(0,2):1,(1,3):1,(0,1):1,(2,3):1,(2,4):1,(3,5):-t}
    assert all(pf(a,range(6))==t for a in (path1,path2,c1,c2))
    assert not set(supp(path1))&set(supp(path2))
    assert (4,5) in supp(c1) and (4,5) not in supp(c2)
    return dict(q=q,t=t,path=[supp(path1),supp(path2)],cycle=[supp(c1),supp(c2)])

def full_fibre(d,q,t,holes,known):
    """Direct signed matchings on full matrices, then line translation collision."""
    E=list(combinations(range(d),2)); ix={e:i for i,e in enumerate(E)}
    terms=list(signed_matchings(tuple(range(d)),ix))
    U=[(0,j) for j in range(1,d)]+holes
    k=len(U)
    uk={ix[e]:i for i,e in enumerate(U)}
    # Substitute only the fixed entries, retain the original perfect-matching terms.
    mon=[]
    for inds,s in terms:
        s*=math.prod(known.get(E[i],0) for i in inds if i not in uk)
        if s%q: mon.append((tuple(uk[i] for i in inds if i in uk),s))
    F={a for a in product(range(q),repeat=k)
       if sum(s*math.prod(a[i] for i in m) for m,s in mon)%q==t}
    missing=[]
    for v in product(range(q),repeat=k):
        if next((x for x in v if x),0)!=1: continue
        if all(tuple((x+y)%q for x,y in zip(a,v)) not in F for a in F):
            missing.append(v)
    # For q=2 or 3, avoiding +v avoids all nonzero multiples.
    return dict(d=d,q=q,t=t,unknown=k,level_size=len(F),lines_with_no_collision=len(missing))

if __name__=='__main__':
    result={}
    for d in (4,6):
        result[f'binary_{d}']=binary(d)
        print(result[f'binary_{d}'],flush=True)
    result['ternary_4']=ternary_four()
    print(result['ternary_4'],flush=True)
    result['witnesses']=[witness(q,t) for q in (2,3,5,7) for t in range(1,q)]
    result['full_fibres']=[
        full_fibre(4,3,1,[(1,2),(1,3)],{}),
        full_fibre(6,2,1,[(1,2),(3,4)],{(1,5):1,(3,5):1}),
        full_fibre(6,3,1,[(1,2),(3,4)],{(1,5):1,(3,5):1}),
        full_fibre(8,2,1,[(1,2),(3,4),(5,6)],
                   {e:1 for e in [(1,3),(1,5),(3,5),(2,7),(4,7),(6,7)]})
    ]
    # The binary residual of five variables has one missing direction.
    # Two further free star coordinates give 2**2 full-matrix lifts of that direction.
    assert [r['lines_with_no_collision'] for r in result['full_fibres']]==[0,4,0,0],result['full_fibres']
    print(result['full_fibres'],flush=True)
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n')
    print('PASS',flush=True)
