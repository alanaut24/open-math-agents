"""All-size proofs for the three OEIS conjectures below, using exact integers.

For a fixed strip, take one step per new slice (a row or a column). Each
slice avoids the transverse forbidden triples. A state remembers the last
two slices. A successor (b,c) of (a,b) is allowed exactly when every
coordinate of (a,b,c) avoids the longitudinal triples. Thus each valid
array with n>=2 slices is exactly one walk of length n-2.

Partition states by iterating successor-class multiplicities to stability.
Induction on continuation length shows that all members of a final class
have the same counts. If T is the resulting k-by-k integer matrix then
a(n) = initial * T^(n-2) * ones for n>=2. For d the conjectured order,
the residual sequence of its recurrence obeys the order-k characteristic
recurrence of T once all its arguments have at least two slices. This is
Cayley-Hamilton, including for singular T. Checking k consecutive zeros
therefore proves all subsequent residuals vanish. Earlier coefficients
are checked individually, including the numerator and the listed threshold.
The published polynomial is certified independently as a polynomial of
degree at most d-1: it obeys the same d-th-difference recurrence and agrees
at the d initial arguments. No external data or packages are required.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb

# Identifier, width of a slice, transverse and longitudinal forbidden words,
# denominator power, numerator of sum_{n>=1} a(n) x^n (constant term omitted),
# low-to-high coefficients of the published polynomial.
CASES = [
    ('A207258', 7, ('010', '101'), ('001', '101'), 8,
     [42*v for v in [1,34,35,-96,15,14,-1]],
     '0 4/5 42/5 -644/15 119/4 2527/60 77/20 1/60'),
    ('A207304', 7, ('000', '101'), ('001', '110'), 6,
     [2*v for v in [14,308,30,-209,46,-2]],
     '4 209/30 -249/4 455/12 153/4 187/60'),
    ('A208140', 6, ('001', '011'), ('001', '101'), 7,
     [16,144,144,16], '0 0 16/9 16/3 52/9 8/3 4/9')]

def certify(name, width, transverse, longitudinal, d, numerator, polynomial):
    slices = [''.join(w) for w in product('01', repeat=width)
              if all(bad not in ''.join(w) for bad in transverse)]
    pairs = list(product(slices, repeat=2))
    index = {p:i for i,p in enumerate(pairs)}
    transitions = [[index[b,c] for c in slices if
                    all(x+y+z not in longitudinal for x,y,z in zip(a,b,c))]
                   for a,b in pairs]
    partition = [0]*len(pairs)
    while True:
        keys = [(cl, tuple(sorted(Counter(partition[j] for j in dest).items())))
                for cl,dest in zip(partition,transitions)]
        ids = {key:i for i,key in enumerate(dict.fromkeys(keys))}
        refined = [ids[key] for key in keys]
        if refined == partition:
            break
        partition = refined
    k = len(ids)
    matrix = [None]*k
    for key,i in ids.items():
        matrix[i] = key[1]
    initial = Counter(partition)
    ends = [1]*k
    counts = [0,len(slices)]
    for n in range(2,d+k+2):
        counts.append(sum(initial[i]*v for i,v in enumerate(ends)))
        ends = [sum(m*ends[j] for j,m in row) for row in matrix]
    for n in range(1,len(counts)):
        coeff = sum((-1)**j*comb(d,j)*counts[n-j] for j in range(min(d,n)+1))
        assert coeff == (numerator[n-1] if n<=len(numerator) else 0)
    p = list(map(Fraction,polynomial.split()))
    assert len(p)<=d and len(numerator)<=d
    for n in range(1,d+1):
        assert sum(c*n**i for i,c in enumerate(p))==counts[n]
    print(name, 'verified for every n >= 1;', k, 'classes;', counts[1:6])

if __name__ == '__main__':
    for args in CASES:
        certify(*args)
