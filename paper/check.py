#!/usr/bin/env python3
"""Check the finite steps in the signed-tree note. Python 3.9+, no dependencies.

    python3 check.py                # all finite steps and additional tests
    python3 check.py --trees 11     # also enumerate trees (requires NetworkX)

Tests are not a formal verification of the graph-theoretic arguments.
"""
from math import isqrt
from itertools import combinations
from argparse import ArgumentParser

def require(ok, *witness):
    if not ok:
        raise AssertionError(witness)

def E(k, s):
    q, r = divmod(s, k)
    return k*q*(q-1) + 2*q*r

def H(k):
    return (k-1)**2 // 2

def F(n, k):
    return k*(n-k) + E(k, n-k-1) + H(k)

def P(n):
    return n*n//4

def C(n):
    return min(F(n,k) for k in range(1,n//2+1))

def branches(n):
    r = isqrt(n)
    h = n-r*r
    threshold = 2 + int(r%2 == 0)
    if h == threshold or (h == 0 and r%2):
        return [r,r+1]
    return [r] if h < threshold else [r+1]

def J(n,a):
    s = n-a-1
    return a*(n-a) + max(2*p*s - a*p*(p+1) + s - 3*p
                           for p in range(s//4+1))

def finite_proof():
    # The only finite steps needed in the proof. All arithmetic is integral.
    early = [min(F(n,k) for k in range(1,(n-2)//2+1))-P(n)
             for n in range(4,29)]
    require(min(early)>0,early)
    require(C(29)==P(29)==210, "transition")
    delta = [P(n)-C(n) - max(0,P(n-2)-C(n-2)) for n in range(30,121)]
    require(min(delta)>0,delta)
    print("Minimum early strict gap:",min(early))
    print("Minimum two-step deficit gain:",min(delta))
    for lo,hi in [(5,28),(29,39),(40,60),(61,90),(91,120)]:
        gaps = [(J(n,a)-min(P(n),C(n)),n,a)
                for n in range(lo,hi+1) for a in range(1,(n-2)//2+1)
                if n-a>=4]
        require(min(gaps)[0]>0,min(gaps))
        print(f"Mixed signs, n={lo}..{hi}: {len(gaps)} cases, minimum gap {min(gaps)[0]}")

def tree_for(n,k):
    # Consecutive groups of branches get the two opposite central signs.
    edges = []
    q,r=divmod(n-k-1,k)
    v=k+1
    for i in range(1,k+1):
        sign = 1 if i<=k//2 else -1
        edges.append((0,i,sign))
        for _ in range(q+(i<=r)):
            edges.append((i,v,-sign))
            v+=1
    require(v==n,n,k)
    return edges

def score(n, edges):
    adj=[[] for _ in range(n)]
    for u,v,w in edges:
        adj[u].append((v,w))
        adj[v].append((u,w))
    total=0
    for u in range(n):
        stack=[(u,-1,0)]
        while stack:
            v,prev,d=stack.pop()
            if v>u:
                total+=abs(d)
            stack.extend((z,v,d+w) for z,w in adj[v] if z!=prev)
    return total

def extra_tests():
    # Check the explicit tie rule against direct minimization.
    for n in range(29,2001):
        values=[F(n,k) for k in range(1,n//2+1)]
        m=min(values)
        winners=[i for i,v in enumerate(values,1) if v==m]
        require(winners==branches(n),n,winners,branches(n))
        require(all((n-1)//k-1>=3 for k in winners),n)
    print("Branch rule agrees with full minimization for n=29..2000.")
    # Recompute actual path sums without using the formula.
    for n in range(29,201):
        for k in branches(n):
            got=score(n,tree_for(n,k))
            require(got==C(n),n,k,got,C(n))
            if n in [29,30,31,39,49,50,51,100]:
                print(f"Constructed n={n}, k={k}: W={got}, path={P(n)}")
    # Local inequalities, including vertices with no minority sign.
    for s in range(3,121):
        for t in range(s+1):
            for minor in range((t+1)//2+1):
                major=t+1-minor
                x=max(0,minor-1)
                B=minor*(minor-1)+major*(major-1)+x*(s-t)
                for p in range(s//4+1):
                    target=2*p*t-p*(p+1)+(s-3*p if x else 0)
                    require(B>=target,s,t,minor,p,B,target)
    print("Local inequalities checked through s=120.")

def enumerate_trees(max_order):
    import networkx as nx
    for n in range(2,max_order+1):
        trees=trials=0
        best=float("inf")
        for T in nx.nonisomorphic_trees(n):
            trees+=1
            edges=list(T.edges())
            color=nx.bipartite.color(T)
            A=min(([u for u in T if color[u]==i] for i in (0,1)),key=len)
            a=len(A)
            b=n-a
            incidents=[sum(1<<j for j,e in enumerate(edges) if u in e) for u in A]
            # One bit per edge on each path. Fix the first sign by global reversal.
            edge_id={frozenset(e):j for j,e in enumerate(edges)}
            paths=[]
            for u,v in combinations(T,2):
                path=nx.shortest_path(T,u,v)
                mask=sum(1<<edge_id[frozenset(e)] for e in zip(path,path[1:]))
                paths.append((mask,len(path)-1))
            simple_bound=a*b+sum((T.degree(u)-1)*(T.degree(u)-2) for u in A)+H(sum(T.degree(u)>=3 for u in A))
            mixed_bound=J(n,a)
            for signs in range(0,1<<(n-1),2):
                trials+=1
                W=sum(abs(2*(signs & mask).bit_count()-dist) for mask,dist in paths)
                mixed=any((signs & m).bit_count()>=2 and (~signs & m).bit_count()>=2 for m in incidents)
                require(W >= (mixed_bound if mixed else simple_bound),n,edges,signs,W)
                require(W>P(n) or max(dict(T.degree()).values())<=2,n,edges,signs)
                best=min(best,W)
        require(best==P(n),n,best)
        print(f"n={n}: {trees} trees, {trials} signings up to reversal, minimum {best}")

if __name__ == "__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--trees",type=int,default=0,help="optional exhaustive test up to N (Python 3.10+, NetworkX, 2 <= N <= 13)")
    args=parser.parse_args()
    finite_proof()
    extra_tests()
    if args.trees:
        require(2<=args.trees<=13,args.trees)
        enumerate_trees(args.trees)
    print("All requested checks passed.")
