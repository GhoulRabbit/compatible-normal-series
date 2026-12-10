"""Exact finite witness for C8 and Q8 obtained from a two-generator free cover.

Records the parity of each oriented edge traversed on the Cayley graph of
C4 x C2.  An edge with the opposite orientation contributes to the same bit.
All computations use Python integers and the standard library.
"""
from collections import Counter, deque
from functools import lru_cache


def base_product(g, h):
    return ((g + h) & 3) | ((g ^ h) & 4)


def quat_product(g, h):
    # Low bits record i and j in i^a j^b. Bit 2 denotes the central sign.
    a, b, c, d = g & 1, (g >> 1) & 1, h & 1, (h >> 1) & 1
    sign = ((g ^ h) >> 2) ^ (b & c) ^ (a & c) ^ (b & d)
    return ((a ^ c) | ((b ^ d) << 1) | (sign << 2))


@lru_cache(maxsize=8 * 4096)
def shift_chain(g, chain):
    shifted = 0
    while chain:
        bit = chain & -chain
        index = bit.bit_length() - 1
        src, label = divmod(index, 2)
        shifted |= 1 << (2 * base_product(g, src) + label)
        chain ^= bit
    return shifted


def product(x, y):
    g, c = x
    h, d = y
    return base_product(g, h), c ^ shift_chain(g, d)


identity = (0, 0)
generators = [(1, 1), (4, 2)]


def one_step(u, j):
    return product(u, generators[j])


def build_cover():
    images = {identity: (0, 0)}
    todo = deque([identity])
    while todo:
        u = todo.popleft()
        a, b = images[u]
        for j in (0, 1):
            v = one_step(u, j)
            pair = ((a + (j == 0)) % 8, quat_product(b, (1, 2)[j]))
            if v in images:
                assert images[v] == pair
            else:
                images[v] = pair
                todo.append(v)
    assert len(images) == 4096
    assert set(Counter(a for a, b in images.values()).values()) == {512}
    assert set(Counter(b for a, b in images.values()).values()) == {512}
    assert len({(u[0], a, b) for u, (a, b) in images.items()}) == 32
    return images


def quotient(w, side):
    return w & 3 if side == 0 else (w & 1) | ((w & 4) >> 1)


def inverse_letter(u, j):
    # Inverse of the generator first traverses an edge backwards from identity.
    g = (3, 4)[j]
    inverse = g, 1 << (2 * g + j)
    assert product(inverse, generators[j]) == identity
    return product(u, inverse)


def evaluate(word):
    u = identity
    for step in word:
        if step > 0:
            u = one_step(u, step - 1)
        else:
            u = inverse_letter(u, -step - 1)
    return u


def free_basis(side, images):
    representatives = {0: ()}
    todo = deque([0])
    while todo:
        v = todo.popleft()
        path = representatives[v]
        for j in (1, 2):
            nxt = quotient(evaluate(path + (j,))[0], side)
            if nxt not in representatives:
                representatives[nxt] = path + (j,)
                todo.append(nxt)
    loops = []
    for path in representatives.values():
        for j in (1, 2):
            start = path + (j,)
            target = representatives[quotient(evaluate(start)[0], side)]
            if start == target:
                continue
            loops.append(start + tuple(-a for a in reversed(target)))
    assert len(loops) == 5

    def columns(word):
        val = evaluate(word)
        n = val[0]
        x = images[val][side]
        assert n in (0, (4, 2)[side]) and x in (0, 4)
        return int(n != 0) | (int(x != 0) << 1)

    for i, mask in enumerate((1, 2)):
        pivot = next(j for j in range(i, len(loops)) if columns(loops[j]) & mask)
        loops[i], loops[pivot] = loops[pivot], loops[i]
        for j in range(len(loops)):
            if j != i and columns(loops[j]) & mask:
                loops[j] += loops[i]
    assert [columns(x) for x in loops] == [1, 2, 0, 0, 0]
    return [evaluate(word) for word in loops]


def verify_isomorphism(images):
    left, right = [free_basis(i, images) for i in (0, 1)]
    iso = {identity: identity}
    todo = deque([identity])
    edges = 0
    while todo:
        x = todo.popleft()
        y = iso[x]
        for a, b in zip(left, right):
            u, v = product(x, a), product(y, b)
            edges += 1
            if u in iso:
                assert iso[u] == v
            else:
                iso[u] = v
                todo.append(u)
    assert len(iso) == len(set(iso.values())) == 1024
    assert set(iso) == {x for x in images if quotient(x[0], 0) == 0}
    assert set(iso.values()) == {x for x in images if quotient(x[0], 1) == 0}
    k = {x for x in images if images[x][0] == 0}
    l = {x for x in images if images[x][1] == 0}
    assert {iso[x] for x in k} == l and len(k) == len(l) == 512
    common = {x for x in images if x[0] == 0}
    assert {iso[x] for x in common} == common and len(common) == 512
    return edges


def modular_obstruction():
    # D8 elements are r^a s^b. The last coordinate gives the direct factor C4.
    def mul(x, y):
        a, b, c = x
        d, e, f = y
        return ((a + (-d if b else d)) % 4, b ^ e, (c + f) % 4)
    def hom_counts(cyclic_coordinates):
        group = [(a, b, c) for a in range(4) for b in range(2) for c in cyclic_coordinates]
        involutions = [x for x in group if mul(x, x) == (0, 0, 0)]
        # Two involutions freely generate D8 subject to their product's fourth
        # power being one, automatic in these exponent-four targets.
        count = sum(sum(mul(x, z) == mul(z, x) for x in involutions) ** 2 for z in involutions)
        return (1, len(involutions), len(group)), count
    cyclic_a, labelled_a = hom_counts([0])
    cyclic_b, labelled_b = hom_counts(range(4))
    assert cyclic_a == (1, 6, 8) and cyclic_b == (1, 12, 32)
    assert all((a - b) % 3 == 0 for a, b in zip(cyclic_a, cyclic_b))
    assert (labelled_a, labelled_b) == (136, 1088) and (labelled_a - labelled_b) % 3
    return labelled_a, labelled_b


if __name__ == "__main__":
    images = build_cover()
    edges = verify_isomorphism(images)
    print("Exact nonsplit example: C8 -> C4 and Q8 -> C2 x C2.")
    print("Simultaneous pullback image: 32 elements. Common witness: 4096 elements.")
    print("Verified both quotient maps on all generator edges: 8192 transitions.")
    print("Matched subgroups of order 1024 on", edges, "labelled Cayley edges.")
    print("Kernel isomorphism checked on all 512 elements; common subgroup preserved.")
    small, large = modular_obstruction()
    print("Cyclic probes agree modulo 3 for D8 and D8 x C4.")
    print("The source D8 x C2 gives", small, "and", large, "homomorphisms, distinct modulo 3.")

