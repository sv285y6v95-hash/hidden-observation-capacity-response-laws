"""Single-deletion spin and edge tables for the uniformly spaced chain."""
from rotor_chain import *
from rotor_lift import *
from spin_checks import *
from deletion_core import *
from sympy import Matrix as Mat
from sympy import kronecker_product as kron
def square(A):return kron(A,A)
def configs(E,ports,w,param=None):
 n=1+max(max(e) for e in E)
 full=(1<<n)-1
 tt=list(product((0,1),repeat=len(ports)))
 edge=w in ['M','E']
 if w=='M':m=evaluator(n,E,'M',1)
 if not edge:
  x,W=param or {'I':(1,((1,1),(1,0))),'cut':(2,((1,2),(2,1))),'ind':(2,((1,1),(1,2)))}[w]
 def one(d):
  if edge:
   if w=='E':f=cover_table(n,E,d)
   else:f=lambda v:0 if v&d else m(full^(v|d))
   table=[f(sum(1<<i for i,t in zip(ports,b) if t)) for b in tt]
  else:
   table=[0]*len(tt)
   subs=full^d
   live=[(a,b) for a,b in E if not d&((1<<a)|(1<<b))]
   agg=Counter()
   while True:
    p=x**subs.bit_count()
    for a,b in live:p*=W[subs>>a&1][subs>>b&1]
    if p: agg[tuple((subs>>j)&1 for j in ports)]+=p
    if not subs:break
    subs=(subs-1)&(full^d)
   for r,v in agg.items():
    for j,b in enumerate(tt):
     p=v
     for i,t in enumerate(ports):
      if not d>>t&1:p*=W[b[i]][r[i]]
     table[j]+=p
  return Mat(4,len(tt)//4,table)
 return one(0),[one(1<<v) for v in range(n)]
def system(w,cap=CAP10,param=None):
 a,vs=configs(*BLOCK,w,param)
 assert a*D==sp.zeros(4,1) and D.T*a==sp.zeros(1,4)
 c,cs=configs(cap[0],cap[1:],w,param)
 assert c.T*D==sp.zeros(1,1)
 H=sum(((D.T*u)[0]*P*u for u in cs),sp.zeros(3,1))
 if w=='M':
  L=Mat([[1,1],[1,0]]);B=Mat([[1,1],[1,0]])
  F0=square(B);F1=kron(B,sp.diag(1,0))+kron(sp.diag(1,0),B)
 elif w=='E':
  L=B=Mat([[0,1],[1,1]])
  F0=square(Mat([[1,2],[2,2]]));F1=F0-square(B)
 else:
  x,W=param or {'I':(1,((1,1),(1,0))),'cut':(2,((1,2),(2,1))),'ind':(2,((1,1),(1,2)))}[w]
  L=sp.diag(1,x);B=Mat(W)*L
  F0,F1=[square(sp.diag(W[i][0],x*W[i][1])) for i in range(2)]
 K=lift([v*square(L) for v in vs])
 return H,K,S.T*F0*S,S.T*F1*S,lift([square(B)])
