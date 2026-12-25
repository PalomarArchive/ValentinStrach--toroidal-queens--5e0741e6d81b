"""Coefficient of x^(p-1) y^(p-1) in x^h y^h (x-y)^h (x+y)^h modulo p, h = (p-1)/2, for the primes p < 110,
and, for p = 3 mod 4, the rank computations showing that the empty lines are symmetric (note, section 4).
Usage: python3 coefficients.py"""
from math import comb
def primerange(a, b): return [n for n in range(a, b) if n > 1 and all(n % q for q in range(2, n))]
def cc(p,a,b,c,d):
    if a+b+c+d!=2*(p-1) or b>p-1: return 0
    s=p-1-b
    return sum(comb(c,i)*(-1)**i*comb(d,s-i) for i in range(min(c,s)+1))%p
def rank(M,p):
    M=[r[:] for r in M];rk=0
    for c in range(4):
        k=next((i for i in range(rk,len(M)) if M[i][c]%p),None)
        if k is None: continue
        M[rk],M[k]=M[k],M[rk]; iv=pow(M[rk][c],-1,p); M[rk]=[v*iv%p for v in M[rk]]
        for i in range(len(M)):
            if i!=rk and M[i][c]%p: f=M[i][c]; M[i]=[(x-f*y)%p for x,y in zip(M[i],M[rk])]
        rk+=1
    return rk,M[:rk]
for p in primerange(3,110):
    h=(p-1)//2; c0=cc(p,h,h,h,h)
    if p%4==1: print(p,"coef0",c0, "=> gamma >=",(p+1)//2 if c0 else "?"); continue
    rel=lambda P,Q,d:[cc(p,P+h-d,Q+h,h,h),cc(p,P+h,Q+h-d,h,h),cc(p,P+h,Q+h,h-d,h),cc(p,P+h,Q+h,h,h-d)]
    d1=[rel(1,0,1),rel(0,1,1)]
    ok=True
    for d in range(2,h+1):
        rows=[]
        for P in range(d+1):
            Q=d-P
            if P%2==0 or Q%2==0: rows.append(rel(P,Q,d))
            rows.append([(x+y)%p for x,y in zip(rel(P,Q,d),rel(Q,P,d))])
        rk,B=rank(rows,p)
        if d%2: good= rk==4
        else: good= rk==2 and all((r[0]+r[1])%p==0 and (r[2]+r[3])%p==0 for r in B)
        ok&=good
        if not good: print("  ",p,d,rk,B)
    print(p,"coef0",c0,"deg1",d1,"symmetry forced",ok)
