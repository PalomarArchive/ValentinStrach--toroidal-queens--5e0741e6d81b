"""Second program, without symmetry reduction: number of sets U, of pairs (U, V) with
sum v^2 = 2 sum u^2 mod p, and of pairs left (0 = (p-1)/2 queens are not enough). See note, section 4.
Usage: python3 pairs.py 7 19 23 31"""
from itertools import combinations
import sys
def study(p):
    h=(p-1)//2;k=(h+1)//2;nm=lambda x:min(x%p,-x%p)
    parS={}
    for V in combinations(range(1,h+1),k):
        parS.setdefault(sum(v*v for v in V)%p,[]).append(sum(1<<v for v in V))
    n=0;found=0;pairs=0
    for U in combinations(range(1,h+1),k):
        n+=1
        ar=[(1<<nm(a-b))|(1<<nm(a+b)) for a,b in combinations(U,2)]
        for V in parS.get(2*sum(u*u for u in U)%p,[]):
            pairs+=1
            if all(e&V!=e for e in ar): found+=1
    return n,pairs,found
for p in map(int, sys.argv[1:]):
    n, pairs, found = study(p)
    print(f"p={p} sets={n} pairs={pairs} left={found}")
