"""Exact standalone verification of the 14- and 8-bit laws. Python 3.10+.

No files or packages needed. For the passage from the seven-bit tests to
full regression on fourteen bits, see Lemma 3 of the accompanying paper.
"""
from itertools import combinations, combinations_with_replacement, product
from math import comb


def check(test, diagnostic):
    if not test:
        raise ArithmeticError(diagnostic)


def weight(i, j):
    if i and j:
        cost = (i + j - 2)**2
    elif i:
        cost = 30 + (3 - i)**2
    elif j:
        cost = 30 + (4 - j)**2
    else:
        cost = 100
    return 1000**(100 - cost)


R = [sum(comb(4, j)*weight(i, j) for j in range(5)) for i in range(4)]
C = [sum(comb(3, i)*weight(i, j) for i in range(4)) for j in range(5)]


def change(i, j):
    if (i, j) == (0, 0):
        return -28*max(R[0], C[0])
    if (i, j) == (0, 4):
        return 38*R[0]
    if (i, j) == (3, 0):
        return 43*C[0]
    return (10*R[i] if j == 4 else 0) + (15*C[j] if i == 3 else 0)


def counts(x):
    return (x & 7).bit_count(), (x >> 3).bit_count()


words = range(128)
D = [all(counts(x)) for x in words]
P = [weight(*counts(x)) for x in words]
H = [change(*counts(x)) for x in words]
p = [4*w for w in P]
t = [3*w for w in H]
T = sum(p)
u = [0]*127 + [T]
N = 4*T*sum(map(abs, t)) + 3*T*T
M = 1 + 4*T*T*N + 2*N*N


def cuts(r, s):
    # In each row keep the columns j >= threshold. Thresholds decrease
    # weakly as the row increases. Omit the empty and the full events.
    for a in combinations_with_replacement(range(s+2), r+1):
        if a[0] <= s and a[-1] > 0:
            yield a[::-1]


def face(a, b, r, s):
    # a,b fixed ones and r,s free sites. Other sites are fixed to zero.
    for i in range(r+1):
        for j in range(s+1):
            x = (1 << (a+i)) - 1 + 8*((1 << (b+j)) - 1)
            m = comb(r, i)*comb(s, j)
            yield i, j, m*p[x], m*t[x], m*(2*t[x]+3*u[x])


def verify_factor():
    n1 = n2 = n3 = 0
    for a, b in product(range(4), range(5)):
        for r, s in product(range(4-a), range(5-b)):
            F = list(face(a, b, r, s))
            pf = sum(x[2] for x in F)
            vf = sum(x[4] for x in F)
            top = (a+r, b+s) == (3, 4)
            for cut in cuts(r, s):
                L = sum(pf*v-vf*w for i, j, w, _, v in F if j >= cut[i])
                check(L >= int(top), ('up-set', a, b, r, s, cut))
                n3 += 1
            for i1, j1 in [(1, 0), (0, 1)]:
                if i1 > r or j1 > s:
                    continue
                low = list(face(a, b, r-i1, s-j1))
                high = list(face(a+i1, b+j1, r-i1, s-j1))
                p0, p1 = (sum(x[2] for x in row) for row in (low, high))
                t0, t1 = (sum(x[3] for x in row) for row in (low, high))
                check(p0*t1 >= p1*t0, ('bit', a, b, r, s, i1))
                n2 += 1
                for cut in cuts(r-i1, s-j1):
                    w0, w1 = (sum(w for i, j, w, _, _ in row if j >= cut[i])
                              for row in (low, high))
                    check(w0*p1 > w1*p0, ('regression', a, b, r, s, i1, cut))
                    n1 += 1
    check((n1, n2, n3) == (1018, 190, 1208), 'incomplete factor coverage')
    def delta(v):
        return sum(T*v[x]-sum(v)*p[x] for x in words if D[x])
    check(delta(u) > 0 and 4*delta(t)+3*delta(u) < 0, 'gap')
    check(1118*delta(u) < -1000*delta(t) < 1119*delta(u), 'ratio bounds')
    print('Factor passed. Strict regression, bit and up-set tests:', n1, n2, n3)


def positive_covariance(table, label):
    a, b, c, d = table
    check(a*d > b*c, label)
    print(label, 'has strictly positive covariance (integer determinant)')


def verify_fourteen():
    table = [0]*4
    for a, b in product(words, repeat=2):
        w = M*p[a]*p[b] - 2*t[a]*u[b] - 2*u[a]*t[b] - 3*u[a]*u[b]
        check(w > 0, ('weight', a, b))
        table[2*D[a]+D[b]] += w
    positive_covariance(table, '14 bits, D against D')


S = 1 + 10*max(abs(h)//w + 1 for h, w in zip(H, P))
W = [S*P[x] + sign*H[x] for x in words for sign in (1, -1)]


def verify_eight():
    check(min(W) > 0, '8-bit weight')
    table = [0]*4
    for x, w in enumerate(W):
        table[2*(x & 1)+D[x >> 1]] += w
    positive_covariance(table, '8 bits, z against D')
    negative = zero = 0
    for i, j in combinations(range(8), 2):
        rest = [k for k in range(8) if k not in (i, j)]
        for pattern in product((0, 1, None), repeat=6):
            fixed = sum(1 << k for k, d in zip(rest, pattern) if d == 1)
            free = [k for k, d in zip(rest, pattern) if d is None]
            section = [fixed]
            for k in free:
                section += [x | (1 << k) for x in section]
            a, b, c, d = (sum(W[x | mask] for x in section)
                          for mask in (0, 1 << i, 1 << j, (1 << i) | (1 << j)))
            check(a*d <= b*c, ('CNC', i, j, pattern))
            negative += a*d < b*c
            zero += a*d == b*c
    check((negative, zero) == (18261, 2151), 'unexpected determinant counts')
    print('8-bit CNC passed. Negative and zero determinants:', negative, zero)


if __name__ == '__main__':
    verify_factor()
    verify_fourteen()
    verify_eight()
