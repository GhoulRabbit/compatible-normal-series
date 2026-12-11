"""Reproduce the bound on |R|. Requires Python 3.10+ and the pinned GAP data.
Run python catalogue.py --data /path/to/data or use --download for a first run.
Only integer presentation codes are read from the data files.
"""

import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
from urllib.request import urlopen
import hashlib
import re

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

REVISION = "efd05f20c77526610fa91b57aafae4a65e6b11bb"
BASE = f"https://raw.githubusercontent.com/gap-packages/smallgrp/{REVISION}/small2"
SIZES = {16: 14, 32: 51, 64: 267, 128: 2328, 256: 56092}


HASHES = {
    "col1.z": "979b48010e8a12a989b82682caa7b8e11d71c16427075dad7a674869535641ad",
    "sml128.z": "955af923c380bde2a916572d6c47084517c01b275e1f8436b16c28c09ee8a055",
    "sml256.a": "49758102754c58b2a6490871f114bbba321d50b464dc077485e34371fc61d360",
    "sml256.b": "c59174da912ba8ce6a46bdfda81d5f214350a1105fd1e8011e687573e9fe18dd",
    "sml256.c": "b1131e27272eae12ad25a87909142cf48934b018527494ab16f7fcc14cea5834",
    "sml256.d": "420fdd66fcfb64ad4b6786573a001ecdc5f2fd6001b3f891614127fa361f9915",
    "sml256.e": "bf45d28fdb3352ffb4633f336c4dc9dfdc2ff406a431a1e3598aefd2a9dc958a",
    "sml256.f": "093e1a23ec951d5189c88c2e472c5fc9a53efd072deb78ea0bc8a3b16c847a51",
    "sml256.g": "9ec45b07a8f84504a80e6e125b6f1ad96281e9ed68a9753d6615882158295870",
    "sml256.h": "ec659882f091f155a9c955a964e5cbc4fabcf032edd2bb93c8f47413dcbb2d24",
    "sml256.i": "453b9ec6d498d89557b3e9ed13bb80bd0d3bb3a50365c5fbfaa293edb11e6130",
    "sml256.j": "4ce3582e1e98acfd8d823883a1ddea7d15ff84a8d8002fde92222dca91a355dc",
    "sml256.k": "24fbf7eccc3ea5c9ec7eca07db5bbc3405c1e9eb16b5180ea7df046032ed4512",
    "sml256.l": "b5fb88ee8ee0bc7621d154801a63b25afcaa7a86d01f7df8fe7d205a57f34879",
    "sml256.m": "d6e94e8773247d39ad81ddd7496ea86e8a63d6c9049c2b9901a2654f33f00efa",
    "sml256.n": "3b44040c0f19b4630b8bdbae6411b111f4e39c3d8774bb479b777288c009d6fa",
    "sml256.o": "8f47031009db46c15e896ec3e16fabd2009eb6070eb01a864366e87b03fc8938",
    "sml256.p": "12d53f484060f4270c94190c005ce9ca5047558d677588fc33fa1d57c9a45af6",
    "sml256.q": "8003eff8040553df739c1e7664cba26b5193ca388c7d4f6d9852ca40e72380e2",
    "sml256.r": "167d3cd2e4dfbcefe91c326ec630184cd7c898bb9d413be0e215c561cc34b4b3",
    "sml256.s": "38679825be134d5a0601833c131c959af2188c0ba37974b3d1aafad3ee65df88",
    "sml256.t": "b83e6bac5a430252aab7929981803678dfab33e50fc8faffa82949f5e1359bb1",
    "sml256.u": "0fe4480076632447f2cdcc860d614ee7661f3c60a2c8acec4d262c43c6417cff",
    "sml256.v": "123b90bba6976bb81b21aa9a8d7d85586ed2535965dbc513b9caac9770ddd84f",
    "sml256.w": "6a3e89bf288545a09f2e52c6d18d4a10c701cc9df775a08161fa36cfdf7e3b2d",
    "sml64.z": "bd55115ba62d8e1dfb23a04ab981b01772c4dd824651b163c6bd04663e9dc858"
}

@lru_cache(maxsize=32)
def source(name):
    path = args.data / name
    if not path.exists() and args.download:
        args.data.mkdir(parents=True,exist_ok=True)
        with urlopen(f"{BASE}/{name}", timeout=60) as response:
            contents=response.read()
        assert hashlib.sha256(contents).hexdigest()==HASHES[name]
        path.write_bytes(contents)
    contents=path.read_bytes()
    assert hashlib.sha256(contents).hexdigest()==HASHES[name]
    return contents.decode("ascii")


def codes(order):
    if order <= 32:
        names = ["col1.z"]
    elif order < 256:
        names = [f"sml{order}.z"]
    else:
        names = [f"sml256.{chr(97+i)}" for i in range(23)]
    result = []
    for name in names:
        pattern = rf"SMALL_GROUP_LIB\[\s*{order}\s*\](?:\[\s*\d+\s*\])?\s*:=\s*\[([\d,\s]+)\]"
        match = re.search(pattern, source(name))
        assert match, name
        result.extend(map(int, re.findall(r"\d+", match[1])))
    assert len(result) == SIZES[order], (len(result), order)
    return result


class PCGroup:
    """GAP CodePcgs, with mixed-radix tail words represented by binary integers."""

    def __init__(self, order, code):
        self.order = order
        n = order.bit_length()-1
        self.gens = [1 << i for i in reversed(range(n))]
        self.powers = dict.fromkeys(self.gens, 0)
        self.comms = {}
        keys = [(g,) for g in self.gens[:-1]]
        keys.extend((g, h) for i,g in enumerate(self.gens) for h in self.gens[i+1:])
        flags = code & ((1 << len(keys))-1)
        code >>= len(keys)
        for i, key in enumerate(keys):
            if flags >> i & 1:
                code, word = divmod(code, order)
                if len(key) == 1:
                    self.powers[key[0]] = word
                else:
                    self.comms[key] = word
                assert word < key[-1]
        assert code == 0

    def characters(self):
        """All surjections to C4, up to the two automorphisms of C4."""
        partial = [bytes([0])]
        for g in reversed(self.gens):
            next_partial = []
            constraints = [w for (i,j),w in self.comms.items() if i == g]
            for values in partial:
                if any(values[c] for c in constraints):
                    continue
                double = values[self.powers[g]]
                if double % 2:
                    continue
                for a in (double//2, double//2+2):
                    next_partial.append(values + values.translate(SHIFTS[a]))
            partial = next_partial
        for values in partial:
            odd = next((values[g] for g in self.gens if values[g] % 2), None)
            if odd == 1:
                yield values

    def table(self):
        rows = [bytes([0])]
        for g in reversed(self.gens):
            conjugate = [0] * g
            for word in range(1,g):
                lead = 1 << (word.bit_length()-1)
                image = rows[lead][self.comms.get((g,lead),0)]
                conjugate[word] = rows[image][conjugate[word-lead]]
            shift = UPPER[g]
            upper = [r.translate(shift) for r in rows]
            pow_row = rows[self.powers[g]]
            lower_rows = [rows[x] + upper[conjugate[x]] for x in range(g)]
            upper_rows = [upper[x] + rows[pow_row[conjugate[x]]] for x in range(g)]
            rows = lower_rows + upper_rows
        return rows


SHIFTS = [bytes((x+i)%4 for x in range(256)) for i in range(4)]
UPPER = {g: bytes((x+g)%256 for x in range(256)) for g in (1,2,4,8,16,32,64,128)}


def orders(rows):
    square = [r[i] for i,r in enumerate(rows)]
    result = [0]*len(rows)
    for i in range(1,len(rows)):
        x = i
        while x:
            result[i] += 1
            x = square[x]
            assert result[i] <= len(rows).bit_length()
    return result


def residue(hist):
    return {key: value%3 for key,value in hist.items() if value%3}


def pair_probes(rows, exp, domain):
    commuting = Counter()
    dihedral = Counter()
    for x in domain:
        row = rows[x]
        a = exp[x]
        for y in domain:
            xy = row[y]
            if xy == rows[y][x]:
                commuting[a,exp[y]] += 1
            if a <= 1 and exp[y] <= 1:
                dihedral[exp[xy]] += 1
    return residue(commuting), residue(dihedral)


def commuting_triples(rows, exp, domain):
    """Order-bounded commuting triples, with an optional dihedral last pair."""
    triple = Counter()
    labelled_dihedral = Counter()
    for x in domain:
        centralizer = [y for y in domain if rows[x][y] == rows[y][x]]
        for y in centralizer:
            row = rows[y]
            for z in centralizer:
                if row[z] == rows[z][y]:
                    triple[exp[x],exp[y],exp[z]] += 1
                if exp[y] <= 1 and exp[z] <= 1:
                    labelled_dihedral[exp[x],exp[row[z]]] += 1
    return residue(triple), residue(labelled_dihedral)


def inspect(order, identifier, code, tally):
    group = PCGroup(order,code)
    characters = list(group.characters())
    if not characters:
        return []
    tally["groups_with_C4_quotient"] += 1
    rows = group.table()
    exp = orders(rows)
    domain = list(range(order))
    full_orders = residue(Counter(exp))
    center_inv = [x for x in domain if exp[x]==1 and all(rows[x][j]==rows[j][x] for j in group.gens)]
    full_pairs = full_triples = None
    survivors = []
    for chi in characters:
        tally["cyclic_index_four_kernels"] += 1
        subset = [x for x in domain if chi[x] == 0]
        assert len(subset)*4 == order
        if any(chi[z]==2 for z in center_inv):
            tally["central_involution_separates"] += 1
        elif residue(Counter(exp[x] for x in subset)) != full_orders:
            tally["cyclic_source_separates"] += 1
        else:
            if full_pairs is None:
                full_pairs = pair_probes(rows,exp,domain)
            abelian, dihedral = pair_probes(rows,exp,subset)
            if abelian != full_pairs[0]:
                tally["two_cyclic_factors_separate"] += 1
            elif dihedral != full_pairs[1]:
                tally["dihedral_source_separates"] += 1
            else:
                if full_triples is None:
                    full_triples = commuting_triples(rows,exp,domain)
                abelian3, labelled = commuting_triples(rows,exp,subset)
                if abelian3 != full_triples[0]:
                    tally["three_cyclic_factors_separate"] += 1
                elif labelled != full_triples[1]:
                    tally["central_cyclic_times_dihedral_separates"] += 1
                else:
                    tally["survivors"] += 1
                    survivors.append([order,identifier,[chi[g] for g in group.gens]])
    return survivors


def word_profile(rows, exp, domain):
    """Every component is an exact word order, so histogram bins are equation counts."""
    inv = [r.index(0) for r in rows]
    sq = [r[i] for i,r in enumerate(rows)]
    hist = Counter()
    for a in domain:
        left = rows[a]
        for b in domain:
            ab = left[b]
            ba = rows[b][a]
            comm = rows[inv[ba]][ab]
            s = sq[a]
            t = sq[b]
            hist[exp[a],exp[b],exp[ab],exp[left[inv[b]]],exp[rows[s][b]],
                 exp[left[t]],exp[rows[s][t]],exp[comm],exp[rows[a][comm]],
                 exp[rows[b][comm]],int(rows[a][comm]==rows[comm][a]),
                 int(rows[b][comm]==rows[comm][b]), int(s==t),
                 int(s==comm),int(t==comm), int(sq[ab]==sq[ba])] += 1
    return residue(hist)



def run():
    totals=0
    for n in SIZES:
        tally=Counter()
        survivors=[]
        pairs=associativity=character_edges=0
        identity=bytes(range(n))
        padding=bytes(256-n)
        for i,code in enumerate(codes(n),1):
            survivors.extend(inspect(n,i,code,tally))
            pc=PCGroup(n,code)
            chars=list(pc.characters())
            if not chars:
                continue
            pairs+=len(chars)
            table=pc.table()
            assert table[0] == identity and all(r[0]==i and len(set(r))==n for i,r in enumerate(table))
            right = {g:bytes(r[g] for r in table) for g in pc.gens}
            for j,a in enumerate(pc.gens):
                assert table[a][a] == pc.powers[a]
                for b in pc.gens[j+1:]:
                    assert table[b][a] == table[table[a][b]][pc.comms.get((a,b),0)]
                perm = right[a]
                assert len(set(perm)) == n
                right_map = perm+padding
                for left in table:
                    assert left.translate(right_map) == perm.translate(left+padding)
                associativity += n*n
                for chi in chars:
                    translation = bytes((x+chi[a])%4 for x in range(256))
                    assert perm.translate(chi+padding) == chi.translate(translation)
                    character_edges += n

        assert pairs==tally["cyclic_index_four_kernels"]
        count=0
        data=codes(n)
        for _,i,vec in survivors:
            pc=PCGroup(n,data[i-1])
            rows=pc.table()
            exp=orders(rows)
            full=word_profile(rows,exp,range(n))
            chi=next(v for v in pc.characters() if [v[g] for g in pc.gens]==vec)
            subset=[x for x in range(n) if chi[x]==0]
            assert word_profile(rows,exp,subset)!=full, (n,i,vec)
            count+=1
        print("Order",n,"groups",SIZES[n],"kernels",pairs,"final word tests",count,
              "remaining",len(survivors)-count)
        print("  associativity triples",associativity,"character edges",character_edges)
        print(" ",dict(sorted(tally.items())),flush=True)
        totals+=pairs
    print("Kernels tested",totals)
    assert totals==97083


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--data",type=Path,default=Path("smallgrp-data"))
    parser.add_argument("--download",action="store_true")
    args=parser.parse_args()
    run()
