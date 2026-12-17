"""Independent finite benchmark; Python standard library, no third-party code.

Compare public numerical facts from P. Leopardi, arXiv:1705.04507v6,
Appendix B.2, Table 2, against an exhaustive truth-table enumeration.
Use the public MTG-007 five-query positive construction on the same tables.
This is a cross-artifact local replay, not an independent external adoption.
"""
import csv
import itertools
import json
import sys
from collections import Counter
from pathlib import Path

N = 16
E = tuple(itertools.combinations(range(4), 2))
PAPER = {6: ((16, 6, 2, 2), 6, (1,16,48,32,8)),
         10: ((16, 10, 6, 6), 6, (1,16,80,160,120,16))}

def walsh(f):
    a = [1 - 2*t for t in f]
    step = 1
    while step < len(a):
        for i in range(0, len(a), 2*step):
            for j in range(i, i+step):
                u, v = a[j], a[j+step]
                a[j], a[j+step] = u+v, u-v
        step *= 2
    return a

def rank(rows):
    basis = {}
    for r in rows:
        while r:
            b = r.bit_length()-1
            if b not in basis:
                basis[b] = r
                break
            r ^= basis[b]
    return len(basis)

def quintuple(f):
    # Actual oracle: normalized triple correlations of sign truth table.
    g = [1-2*t for t in f]
    if sum(g) < 0:
        g = [-x for x in g]
    assert sum(g) == 4
    observed = {}
    def query(i, j):
        a, b = 1 << i, 1 << j
        c = sum(g[x]*g[x^a]*g[x^b] for x in range(N))
        assert abs(c) == 4
        assert (i,j) not in observed
        observed[i,j] = int(c<0)
        return observed[i,j]
    p, q, r = query(0,1), query(0,2), query(1,2)
    # Kernel vector of the 3x3 alternating block from those three entries.
    k = [r,q,p]
    hole = next(i for i in range(3) if k[i])
    for i in range(3):
        if i != hole:
            query(i,3)
    assert len(observed) == 5
    observed[hole,3] = 1 ^ (sum(k[i]*observed[i,3] for i in range(3) if i!=hole)&1)
    return tuple(observed[e] for e in E), hole

def polar(f):
    return tuple(f[0]^f[1<<i]^f[1<<j]^f[(1<<i)^(1<<j)] for i,j in E)

def graph_check(f):
    assert f[0] == 0
    neighbors = [sum(1<<v for v in range(N) if f[u^v]) for u in range(N)]
    degree = {x.bit_count() for x in neighbors}
    assert len(degree) == 1
    d = degree.pop()
    adjacent, nonadjacent = set(),set()
    for u,v in itertools.combinations(range(N),2):
        (adjacent if f[u^v] else nonadjacent).add((neighbors[u]&neighbors[v]).bit_count())
    assert len(adjacent)==len(nonadjacent)==1
    parameters = N,d,adjacent.pop(),nonadjacent.pop()
    counts = Counter({0:1})
    def extend(candidates, n):
        while candidates:
            bit = candidates & -candidates
            candidates ^= bit
            v = bit.bit_length()-1
            counts[n+1] += 1
            extend(candidates & neighbors[v], n+1)
    extend((1<<N)-1,0)
    result = parameters,rank(neighbors),tuple(counts[i] for i in range(max(counts)+1))
    assert result == PAPER[d], (f,result)
    return result

def main():
    assert set(map(abs,walsh([0]*N))) != {4}  # negative control
    results=[]; polars=Counter(); weights=Counter(); fibers=Counter()
    for word in range(1<<N):
        f = [(word>>i)&1 for i in range(N)]
        if set(map(abs,walsh(f))) != {4}:
            continue
        true = polar(f)
        # Independent check of the full truth table against the extracted degree-2 ANF.
        c=f[0]; linear=[f[1<<i]^c for i in range(4)]
        assert all(f[x] == ((c+sum(linear[i]*((x>>i)&1) for i in range(4))+
                    sum(v*((x>>i)&1)*((x>>j)&1) for v,(i,j) in zip(true,E)))&1) for x in range(N))
        restored,hole=quintuple(f)
        assert restored==true
        polars[true]+=1
        normword = word if sum(f)==6 else (word^65535)
        fibers[(true,normword)]+=1
        if f[0]==0:
            parameters,r,cliques=graph_check(f)
            weights[sum(f)]+=1
            results.append({'truth_table_lsb_first':''.join(map(str,f)), 'polar_edges':''.join(map(str,true)),
                            'omitted_vertex':hole,'queries':5,'degree':parameters[1],
                            'lambda':parameters[2],'mu':parameters[3],'binary_rank':r,
                            'clique_counts':';'.join(map(str,cliques))})
    assert len(polars)==28 and set(polars.values())=={32}
    assert len(fibers)==448 and set(fibers.values())=={2}
    assert weights=={6:280,10:168}
    assert len(results)==448
    path=Path(__file__).resolve().parent
    with (path/'bent_cayley_fixtures.csv').open('w',newline='',encoding='utf-8') as out:
        w=csv.DictWriter(out,fieldnames=results[0].keys());w.writeheader();w.writerows(results)
    summary={'python':sys.version.split()[0], 'truth_tables_examined':65536,'bent_truth_tables':sum(polars.values()),
             'five_query_recovery_passes':sum(polars.values()),'distinct_labelled_polars':len(polars),
             'affine_variants_per_polar':32,'normalized_variants_per_polar':16,
             'zero_at_origin_graphs_checked':len(results),'weight_classes':dict(weights),
             'table_2_numeric_rows_match':True,'negative_control_rejected':True,
             'paper':'https://arxiv.org/pdf/1705.04507#page=33','scope':'finite four-variable test; no graph-isomorphism classification performed; no full-function reconstruction; no priority claim'}
    (path/'result.json').write_text(json.dumps(summary,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(summary,indent=2))
if __name__=='__main__':main()
