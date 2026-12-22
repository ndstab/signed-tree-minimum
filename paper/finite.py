def F(n, k):
    q, u = divmod(n - k - 1, k)
    return k*(n-k) + k*q*(q-1) + 2*q*u + (k-1)**2//2

early = [F(n, k) - n*n//4 for n in range(4, 29)
         for k in range(1, (n-2)//2 + 1)]
assert (len(early), min(early)) == (169, 1)

mixed = []
for n in range(5, 49):
    U = n*n//4 if n < 29 else min(F(n,k) for k in range(1,n//2+1))
    for a in range(1, (n-2)//2 + 1):
        s = n - a - 1
        if s < 3:
            continue
        p = min((2*s-3)//(2*a), s//4)
        assert 0 <= 4*p <= s
        L = a*(n-a) + 2*p*s - a*p*(p+1) + s - 3*p
        mixed.append(L-U)
assert (len(mixed), min(mixed)) == (528, 1)
