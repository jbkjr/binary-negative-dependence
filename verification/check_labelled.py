"""Labelled-cube verification of the two examples by maximum closure.

The input below transcribes the displayed matrices, independently of the
formula generator in check_small.py. All comparisons use exact integers.
See README.md for the network and cut argument. Python 3.10 or newer.
"""
from collections import Counter, deque
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb

if not __debug__:
    raise RuntimeError("Run without -O. This verifier requires assertions.")


def arrays():
    V = [[100, 39, 34, 31, 30],
         [34, 0, 1, 4, 9],
         [31, 1, 4, 9, 16],
         [30, 4, 9, 16, 25]]
    P = [[1000**(100-k) for k in row] for row in V]
    R = [sum(comb(4,j)*row[j] for j in range(5)) for row in P]
    C = [sum(comb(3,i)*P[i][j] for i in range(4)) for j in range(5)]
    H = [[-28*max(R[0], C[0]), 0, 0, 0, 38*R[0]],
         [0, 0, 0, 0, 10*R[1]],
         [0, 0, 0, 0, 10*R[2]],
         [43*C[0], 15*C[1], 15*C[2], 15*C[3], 10*R[3]+15*C[4]]]
    def expand(grid):
        return [grid[(a % 8).bit_count()][(a // 8).bit_count()] for a in range(128)]
    a, b = expand(P), expand(H)
    p, t = [4*x for x in a], [3*y for y in b]
    assert min(p) > 0
    T = sum(p)
    N = T*(4*sum(map(abs, t)) + 3*T)
    S = 1 + 10*max(abs(y)//x+1 for x, y in zip(a, b))
    weights = [S*a[i//2] + (-1)**i*b[i//2] for i in range(256)]
    return p, t, [0]*127 + [T], 1 + 4*T*T*N + 2*N*N, weights


@cache
def offsets(mask):
    """Embed each word of the smaller cube in the positions of mask."""
    if mask == 0:
        return (0,)
    highest = 1 << (mask.bit_length() - 1)
    lower = offsets(mask ^ highest)
    return lower + tuple(highest | x for x in lower)


def faces(dimension):
    top = (1 << dimension) - 1
    for free in range(top + 1):
        for ones in offsets(top ^ free):
            yield ones, free


def max_flow(graph, source, sink, limit):
    """Dinic's algorithm. Return the integral flow and its residual source side."""
    total = 0
    while True:
        level = [-1] * len(graph)
        level[source] = 0
        queue = deque([source])
        while queue:
            node = queue.popleft()
            for neighbor, _, capacity in graph[node]:
                if capacity and level[neighbor] == -1:
                    level[neighbor] = level[node] + 1
                    queue.append(neighbor)
        if level[sink] == -1:
            return total, level

        cursor = [0] * len(graph)

        def augment(node, available):
            if node == sink:
                return available
            while cursor[node] < len(graph[node]):
                edge = graph[node][cursor[node]]
                neighbor, reverse, capacity = edge
                if capacity and level[neighbor] == level[node] + 1:
                    sent = augment(neighbor, min(available, capacity))
                    if sent:
                        edge[2] -= sent
                        graph[neighbor][reverse][2] += sent
                        return sent
                cursor[node] += 1
            return 0

        while sent := augment(source, limit):
            total += sent


@cache
def interior_covers(top):
    covers = []
    for word in range(1, top):
        for bit in range(top.bit_length()):
            step = 1 << bit
            upper = word | step
            if upper != word and upper != top:
                covers.append((word, upper))
    return covers


def maximum_nontrivial_upset(coefficients):
    """Maximize the sum over all nonempty proper up-sets of a positive-dimensional cube."""
    top = len(coefficients) - 1
    assert top >= 1 and not top & (top + 1)
    # Top is always included and bottom always excluded. Reuse those nodes
    # as source and sink, and encode closure on the remaining vertices.
    source, sink = top, 0
    graph = [[] for _ in coefficients]

    def add_edge(start, end, capacity):
        graph[start].append([end, len(graph[end]), capacity])
        graph[end].append([start, len(graph[start]) - 1, 0])

    positives = 0
    for word in range(1, top):
        value = coefficients[word]
        if value > 0:
            add_edge(source, word, value)
            positives += value
        elif value < 0:
            add_edge(word, sink, -value)
    prohibit = positives + 1
    covers = interior_covers(top)
    for start, end in covers:
        add_edge(start, end, prohibit)
    flow, level = max_flow(graph, source, sink, prohibit)

    # Check the recovered set is closed and matches the flow's cut value.
    included = [value >= 0 for value in level]
    assert included[top] and not included[0]
    assert all(not included[start] or included[end] for start, end in covers)
    attained = sum(value for value, keep in zip(coefficients, included) if keep)
    assert attained == coefficients[top] + positives - flow
    return attained


def property_one(p, dimension):
    tested = Counter()
    vacuous = 0
    face_count = 0
    for ones, free in faces(dimension):
        face_count += 1
        for bit in range(dimension):
            step = 1 << bit
            if not free & step:
                continue
            residual = free ^ step
            if residual == 0:
                vacuous += 1
                continue
            zero = [p[ones | x] for x in offsets(residual)]
            one = [p[ones | step | x] for x in offsets(residual)]
            sum_zero, sum_one = sum(zero), sum(one)
            coefficients = [a1 * sum_zero - a0 * sum_one for a0, a1 in zip(zero, one)]
            assert sum(coefficients) == 0
            maximum = maximum_nontrivial_upset(coefficients)
            assert maximum < 0, (ones, free, bit, maximum)
            tested[residual.bit_count()] += 1
    assert face_count == 3 ** dimension
    assert vacuous == dimension * 2 ** (dimension - 1)
    assert sum(tested.values()) + vacuous == dimension * 3 ** (dimension - 1)
    print(f"Property 1 ({dimension} bits): {face_count} faces, "
          f"{sum(tested.values())} strict, {vacuous} vacuous, "
          f"by residual dimension {dict(sorted(tested.items()))}", flush=True)


def signed_properties(p, t, u, dimension):
    v = [2 * t_value + 3 * u_value for t_value, u_value in zip(t, u)]
    bit_signs = Counter()
    face_signs = Counter()
    top = (1 << dimension) - 1
    for ones, free in faces(dimension):
        words = [ones | x for x in offsets(free)]
        p_face = sum(p[word] for word in words)
        t_face = sum(t[word] for word in words)
        for bit in range(dimension):
            step = 1 << bit
            if free & step:
                event = [word for word in words if word & step]
                value = p_face * sum(t[word] for word in event) - t_face * sum(p[word] for word in event)
                assert value >= 0, (ones, free, bit, value)
                bit_signs[value > 0] += 1

        if free == 0:
            face_signs["singleton"] += 1
            continue
        v_face = sum(v[word] for word in words)
        # Maximizing the negative of L tests the lower bound on L.
        coefficients = [v_face * p[word] - p_face * v[word] for word in words]
        assert sum(coefficients) == 0
        maximum = maximum_nontrivial_upset(coefficients)
        assert maximum <= 0, (ones, free, maximum)
        if (ones | free) == top:
            assert maximum < 0, (ones, free, maximum)
            face_signs["top strict"] += 1
        elif maximum < 0:
            face_signs["no top strict"] += 1
        else:
            face_signs["no top equality"] += 1
    assert sum(bit_signs.values()) == dimension * 3 ** (dimension - 1)
    assert sum(face_signs.values()) == 3 ** dimension
    assert face_signs["top strict"] == 2 ** dimension - 1
    print(f"Property 2: {bit_signs[True]} positive, {bit_signs[False]} zero")
    print(f"Property 3: {dict(face_signs)}")


def decimal(value):
    with localcontext() as ctx:
        ctx.prec = 32
        return Decimal(value.numerator) / Decimal(value.denominator)


def both_blocks(word, low, high):
    return bool(word & low) and bool(word & high)


def verify_one(p, t, u, scale):
    total = sum(p)
    assert u == [0] * 127 + [total]
    bound = 4 * total * sum(map(abs, t)) + 3 * total ** 2
    minimum_scale = 1 + 4 * total ** 2 * bound + 2 * bound ** 2
    assert scale >= minimum_scale
    print(f"M equals its lower bound: {scale == minimum_scale}")
    property_one(p, 7)
    signed_properties(p, t, u, 7)

    in_d = [both_blocks(word, 0b0000111, 0b1111000) for word in range(128)]
    cells = [[0, 0], [0, 0]]
    positives = 0
    for b in range(128):
        for a in range(128):
            weight = scale * p[a] * p[b] - 2 * t[a] * u[b] - 2 * u[a] * t[b] - 3 * u[a] * u[b]
            assert weight > 0, (a, b, weight)
            positives += 1
            cells[in_d[a]][in_d[b]] += weight
    print(f"Positive 14-bit weights: {positives}")
    assert cells[0][1] == cells[1][0]
    normalizer = sum(map(sum, cells))
    assert normalizer == scale * total ** 2 - 4 * total * sum(t) - 3 * total ** 2
    numerator = cells[0][0] * cells[1][1] - cells[0][1] * cells[1][0]
    assert numerator > 0
    print(f"Cov(1_D(a), 1_D(b)): {decimal(Fraction(numerator, normalizer ** 2))}")

    p_d = sum(weight for weight, keep in zip(p, in_d) if keep)
    t_d = sum(weight for weight, keep in zip(t, in_d) if keep)
    l_t = total * t_d - sum(t) * p_d
    l_u = total * (total - p_d)
    assert l_u > 0 and 4 * l_t + 3 * l_u < 0
    assert 1118*l_u < -1000*l_t < 1119*l_u


def verify_two(weights):
    assert min(weights) > 0
    determinants = Counter()
    for i, j in combinations(range(8), 2):
        other_bits = [1 << bit for bit in range(8) if bit not in (i, j)]
        for assignments in product((0, 1, None), repeat=6):
            pinned = sum(bit for bit, value in zip(other_bits, assignments) if value is not None)
            ones = sum(bit for bit, value in zip(other_bits, assignments) if value == 1)
            a00 = a01 = a10 = a11 = 0
            for word, weight in enumerate(weights):
                if word & pinned != ones:
                    continue
                first, second = (word >> i) & 1, (word >> j) & 1
                if first == 0 and second == 0:
                    a00 += weight
                elif first == 0:
                    a01 += weight
                elif second == 0:
                    a10 += weight
                else:
                    a11 += weight
            det = a00 * a11 - a01 * a10
            determinants[(det > 0) - (det < 0)] += 1
    assert sum(determinants.values()) == 28 * 3 ** 6
    print(f"8-bit determinants: {determinants[-1]} negative, {determinants[0]} zero, "
          f"{determinants[1]} positive")
    assert (determinants[-1], determinants[0], determinants[1]) == (18261, 2151, 0)

    z_mass = d_mass = joint = 0
    for word, weight in enumerate(weights):
        z = bool(word & 1)
        d = both_blocks(word, 0b00001110, 0b11110000)
        if z:
            z_mass += weight
        if d:
            d_mass += weight
        if z and d:
            joint += weight
    normalizer = sum(weights)
    numerator = joint * normalizer - z_mass * d_mass
    assert numerator > 0
    print(f"Cov(z, 1_D): {decimal(Fraction(numerator, normalizer ** 2))}")


if __name__ == "__main__":
    p, t, u, scale, weights = arrays()
    verify_one(p, t, u, scale)
    verify_two(weights)
    print("All labelled checks passed.")
