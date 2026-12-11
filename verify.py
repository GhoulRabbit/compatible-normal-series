"""Exact finite witness for C8 and Q8 obtained from a two-generator free cover.

Records the parity of each oriented edge traversed on the Cayley graph of
C4 x C2.  An edge with the opposite orientation contributes to the same bit.
All computations use Python integers and the standard library.
"""
if not __debug__:
    raise RuntimeError("Assertions must be enabled")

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


from itertools import product


def check_odd(p):
    a, b, c, z = (p**3, p**2, p, p)
    identity = (0, 0, 0, 0)
    generators = tuple(tuple(int(j == i) for j in range(4)) for i in range(4))

    def mul(x, y):
        i, j, k, l = x
        h, m, n, t = y
        return (i+h) % a, (j+m) % b, (k+n) % c, (l+t+i*m) % z

    def projections(x):
        i, j, k, l = x
        return (i,), (j, i % p), (i % p, j % p, k), (i % p, j % p, l), ((j+p*l) % b, i % p)

    def target_mul(index, x, y):
        if index == 0:
            return ((x[0]+y[0]) % a,)
        if index == 1:
            return (x[0]+y[0]) % b, (x[1]+y[1]) % p
        if index == 2:
            return tuple((s+t) % p for s,t in zip(x,y))
        if index == 3:
            return (x[0]+y[0]) % p,(x[1]+y[1]) % p,(x[2]+y[2]+x[0]*y[1]) % p
        return (x[0]+(1+p*x[1])*y[0]) % b,(x[1]+y[1]) % p

    kernels = [set() for _ in range(5)]
    images = [set() for _ in range(5)]
    identities = projections(identity)
    gen_images = [projections(g) for g in generators]
    for x in product(range(a),range(b),range(c),range(z)):
        fx = projections(x)
        for index, value in enumerate(fx):
            images[index].add(value)
            if value == identities[index]:
                kernels[index].add(x)
        for g,fg in zip(generators,gen_images):
            fnext = projections(mul(x,g))
            for index in range(5):
                assert fnext[index] == target_mul(index,fx[index],fg[index])
    ap,bp = (p,0,0,0),(0,p,0,0)
    _,bg,cg,zg = generators
    generator_lists = [(bg,cg,zg),(ap,cg,zg),(ap,bp,zg),(ap,bp,cg),(ap,(0,p,0,p-1),cg)]
    for kernel,image,basis in zip(kernels,images,generator_lists):
        assert len(kernel)==p**4 and len(image)==p**3
        assert all(mul(s,t)==mul(t,s) for s in basis for t in basis)
        subgroup={identity}
        for g,order in zip(basis,[p**2,p,p]):
            power=identity
            span=set()
            for _ in range(order):
                span.update(mul(v,power) for v in subgroup)
                power=mul(power,g)
            assert power==identity and len(span)==len(subgroup)*order
            subgroup=span
        assert subgroup==kernel
    return dict(prime=p,source_order=p**7,generator_edges=4*p**7,
                quotient_equalities=20*p**7,kernel_orders=[len(k) for k in kernels])

def check_two():
    """The even-prime witness, including exact kernel types."""
    points = list(product(range(4), range(8), range(2)))
    def mul(x,y):
        i,j,k=x
        a,b,c=y
        return ((i+(-1)**j*a)%4,(j+b)%8,(k+c)%2)
    def projection(x):
        i,j,k=x
        return (j, (j%4,k), (i%2,j%2,k), (i,j%2), ((i+2*(j//2))%4,j%2))
    def output_mul(f,g):
        def twisted(x,y,d):
            return ((x[0]+(-1)**x[1]*y[0]+d*x[1]*y[1])%4, (x[1]+y[1])%2)
        return ((f[0]+g[0])%8, ((f[1][0]+g[1][0])%4,(f[1][1]+g[1][1])%2),
                tuple((a+b)%2 for a,b in zip(f[2],g[2])),
                twisted(f[3],g[3],0), twisted(f[4],g[4],2))
    for x,y in product(points,repeat=2):
        assert projection(mul(x,y))==output_mul(projection(x),projection(y))
    identity = (0,0,0)
    for j in range(5):
        assert len({projection(x)[j] for x in points})==8
        ker=[x for x in points if projection(x)[j]==projection(identity)[j]]
        assert len(ker)==8 and all(mul(x,y)==mul(y,x) for x,y in product(ker,repeat=2))
        assert sum(mul(x,x)==identity for x in ker)==4
    print("p=2. All five quotient maps on 4096 pairs. All five kernels C4 x C2.")


def check_staircase():
    """Check all partitions of small prime powers by enumerating fibres."""
    def partitions(n,top):
        if not n:
            yield ()
        for d in range(1,min(n,top)+1):
            for tail in partitions(n-d,d):
                yield (d,)+tail
    checked=0
    for p,n in [(2,1),(2,2),(2,3),(2,4),(2,5),(3,1),(3,2),(3,3),(3,4),(5,3)]:
        mod=[p**i for i in range(1,n+1)]
        for partition in partitions(n,n):
            blocks=[]
            start=0
            for length in partition:
                blocks.append((range(start,start+length),p**length,start+length-1))
                start+=length
            def in_kernel(x):
                return all(sum(x[i]*p**(end-i) for i in seq)%q==0 for seq,q,end in blocks)
            ker=[x for x in product(*map(range,mod)) if in_kernel(x)]
            for r in range(n+1):
                count=sum(all(a*p**r%m==0 for a,m in zip(x,mod)) for x in ker)
                assert count==p**sum(min(r,i) for i in range(n))
            checked+=1
    print("Staircase kernels checked on",checked,"partitions including the full p-power torsion counts.")


if __name__ == "__main__":
    check_two()
    for p in (3,5):
        print(check_odd(p))
    check_staircase()
