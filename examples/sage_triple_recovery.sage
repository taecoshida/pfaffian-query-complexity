from itertools import combinations
from operator import xor
from sage.all import matrix,GF
from sage.version import version as sage_version
from sage.crypto.boolean_function import BooleanFunction
K=GF(2)
admissible=0
for mask in range(64):
 A=matrix(K,4,4)
 for k,(i,j) in enumerate(combinations(range(4),2)): A[i,j]=A[j,i]=(mask>>k)&1
 if A.rank()!=4:continue
 admissible+=1
 q=[sum(int(A[i,j])*((x>>i)&1)*((x>>j)&1) for i,j in combinations(range(4),2))%2 for x in range(16)]
 assert BooleanFunction(q).is_bent(); g=[(-1)**v for v in q]
 if sum(g)<0:g=[-v for v in g]
 def triple(i,j):
  c=sum(g[x]*g[xor(x,1<<i)]*g[xor(x,1<<j)] for x in range(16));assert abs(c)==4;return int(c<0)
 C=matrix(K,3,3); cnt=0
 for i,j in combinations(range(3),2): C[i,j]=C[j,i]=triple(i,j);cnt+=1
 r=C.right_kernel().basis()[0]; hole=next(i for i in range(3) if r[i]); b={}
 for i in range(3):
  if i!=hole:b[i]=triple(i,3);cnt+=1
 b[hole]=int(1-sum(K(v)*r[i] for i,v in b.items())); R=matrix(K,4,4)
 for i in range(3):
  for j in range(3):R[i,j]=C[i,j]
  R[i,3]=R[3,i]=b[i]
 assert R==A and cnt==5
assert admissible==28
print('SAGE',sage_version,'PASS d=4 all',admissible,'families, 5 queries')
