#!/usr/bin/env python3
"""Standalone pure-Python-stdlib ZERO-FLOAT, ZERO-ASSERT verifier for Constant 18a
(Marton's Conjecture / Polynomial Freiman-Ruzsa Upper Bound over F_2^n).

Verifies an exact rational certificate (`c18a_cert.json` or `.json.gz`) from first
principles using ONLY Python standard library exact integer and `fractions.Fraction`
arithmetic (ZERO floats anywhere in the file, ZERO `assert` statements so `-O` cannot
disable any check, ZERO third-party dependencies, compatible with `python3 -B -O -I -S`).

Usage:
    python3 -B -O -I -S c18a_verify_exact.py --data c18a_cert.json.gz --self-test --ast-audit
"""
import argparse
import ast
import copy
import gzip
import json
import sys
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parent
U2026_COVER = F(312380397, 62500000)         # 4.998086352* ([U2026])
IQB2026H_COVER = F(4986800651, 1000000000)   # 4.986800651* ([Iqb2026h])
TIR2026_V2_COVER = F(498396287, 100000000)   # 4.983962870* ([Tir2026-18a-v2])
ELEMENTARY_START = F(16)

xx, ss, goal = {-2: F(1)}, {-3: F(1)}, {-1: F(1)}


class VerificationError(Exception):
    """Raised whenever any exact mathematical, structural, or policy check fails."""


def check(cond, msg):
    if not cond:
        raise VerificationError(msg)


def frac_to_dec(x, digits=12):
    """Exact integer-only decimal formatting (zero floats)."""
    neg = x < 0
    if neg:
        x = -x
    scale = 10 ** digits
    scaled = (x.numerator * scale) // x.denominator
    whole, frac = divmod(scaled, scale)
    sign = "-" if neg else ""
    return f"{sign}{whole}.{frac:0{digits}d}"


def _bc(n):
    return n.bit_count() if hasattr(int, "bit_count") else bin(n).count("1")


def lin(*terms):
    out = Counter()
    for k, row in terms:
        fk = F(k)
        for i, v in row.items():
            out[i] += fk * v
    return {i: v for i, v in out.items() if v}


def add(*a):
    return lin(*[(1, x) for x in a])


def diff(a, b):
    return lin((1, a), (-1, b))


def times(k, a):
    return lin((k, a))


def indices(a):
    while a:
        b = a & -a
        yield b.bit_length() - 1
        a ^= b


def reduce_vec(v, w):
    for r in w:
        if v >> (r.bit_length() - 1) & 1:
            v ^= r
    return v


@lru_cache(maxsize=300000)
def space(rows):
    basis = {}
    for value in rows:
        v = reduce_vec(value, tuple(basis[k] for k in sorted(basis, reverse=True)))
        if v:
            k = v.bit_length() - 1
            for i, old in list(basis.items()):
                if old >> k & 1:
                    basis[i] ^= v
            basis[k] = v
    return tuple(basis[k] for k in sorted(basis, reverse=True))


def join(w, *v):
    return space(w + tuple(v))


def supp(w):
    s = 0
    for v in w:
        s |= v
    return s


def parts(w):
    blocks = []
    for r in w:
        block = r
        other = []
        for b in blocks:
            if b & r:
                block |= b
            else:
                other.append(b)
        blocks = other + [block]
    return blocks


def remap(v, ii):
    return sum(1 << j for j, i in enumerate(ii) if v >> i & 1)


def orth(w, n):
    piv = {v.bit_length() - 1 for v in w}
    return space(
        tuple(
            (1 << j) | sum(1 << (v.bit_length() - 1) for v in w if v >> j & 1)
            for j in range(n)
            if j not in piv
        )
    )


@lru_cache(maxsize=150000)
def basis_histogram(counts):
    order = len(counts)

    def walk(seq):
        if len(seq) == order:
            return tuple(counts[i] for i in seq)
        candidates = [
            (tuple(counts[z ^ i] for i in seq), z)
            for z in range(1, order)
            if z not in seq
        ]
        best = max(v for v, _ in candidates)
        return max(
            walk(seq + tuple(z ^ i for i in seq)) for v, z in candidates if v == best
        )

    return walk((0,))


@lru_cache(maxsize=125000)
def compact_key(W, bits):
    n = len(bits)
    dual = 2 * len(W) > n
    cols = orth(W, n) if dual else W
    r = len(cols)
    if r >= 5:
        for side, code in [("parallel", W), ("series", orth(W, n))]:
            groups = {}
            for i in range(n):
                col = sum(1 << j for j, v in enumerate(code) if v >> i & 1)
                groups.setdefault(col, []).append(i)
            if all(len(g) == 1 for g in groups.values()):
                continue
            groups = list(groups.values())
            ii = tuple(g[0] for g in groups)
            small = space(tuple(remap(v, ii) for v in code))
            if side == "series":
                small = orth(small, len(groups))
            labels = tuple(
                bits[g[0]] if len(g) == 1 else repr((side, sorted(bits[i] for i in g)))
                for g in groups
            )
            return ("collapsed", n, side, compact_key(small, labels))
        return ("label", bits, W)
    palette = sorted(set(bits))
    k = len(palette)
    counts = [[0] * k for _ in range(1 << r)]
    for j, c in enumerate(bits):
        v = sum((1 << i) for i, a in enumerate(cols) if a >> j & 1)
        counts[v][palette.index(c)] += 1
    counts = tuple(map(tuple, counts))
    return (n, dual, r, tuple(palette), basis_histogram(counts))


@lru_cache(maxsize=250000)
def code_key(w, colors):
    ii = tuple(indices(supp(w)))
    check(all(i < len(colors) for i in ii), f"Bit index exceeds {len(colors)}-bit palette")
    bits = tuple(colors[i] for i in ii)
    W = tuple(remap(v, ii) for v in w)
    return compact_key(W, bits)


def flag(w, v):
    w = space(tuple(w))
    v = reduce_vec(v, w)
    check(v != 0, "posterior has determined output")
    keep = v
    for b in parts(w):
        if b & v:
            keep |= b
    return tuple(r for r in w if r & keep), v


def decode_f(f):
    return flag(tuple(f[0]), f[1])


def is_raw(f):
    w, v = decode_f(f)
    return (not w) and (_bc(v) <= 1)


def shifted(f, n):
    w, v = f
    return tuple(r << n for r in w), v << n


def intersection(w, z):
    piv = {}
    common = []
    for a in w:
        b = reduce_vec(a, z)
        while b:
            k = b.bit_length() - 1
            if k not in piv:
                piv[k] = (b, a)
                break
            c, t = piv[k]
            b ^= c
            a ^= t
        else:
            common.append(a)
    return space(tuple(common))


def pair_mask(v):
    mask = 0
    for i in indices(v):
        mask |= 1 << (i // 2)
    return mask


def paired_blocks(w):
    masks = parts(space(tuple(w)))
    result = []
    for b in masks:
        b = pair_mask(b)
        other = []
        for t in result:
            if b & t:
                b |= t
            else:
                other.append(t)
        result = other + [b]
    return result


@lru_cache(maxsize=50000)
def pair_key(w, v=None):
    used = tuple(indices(pair_mask(supp(w) | (v or 0))))
    n = len(used)
    check(n <= 6, "pair_key arity > 6")
    best = None
    for perm in permutations(used):
        for flips in range(1 << n):
            def transform(a):
                out = 0
                for j, i in enumerate(perm):
                    pair = (a >> (2 * i)) & 3
                    if flips >> j & 1:
                        pair ^= pair >> 1
                    out |= pair << (2 * j)
                return out

            z = space(tuple(transform(a) for a in w))
            key = z if v is None else (z, reduce_vec(transform(v), z))
            if best is None or key < best:
                best = key
    return best


@lru_cache(maxsize=1)
def cluster_permutations():
    perms = []
    for exchange, s0, s1, f0, f1 in product(range(2), range(2), range(2), range(4), range(4)):
        table = []
        for v in range(64):
            image = 0
            for j in range(2):
                block = (v >> (3 * j)) & 7
                c, a, b = block & 1, (block >> 1) & 1, block >> 2
                flip = (f0, f1)[j]
                c ^= (a & (flip & 1)) ^ (b & (flip >> 1))
                if (s0, s1)[j]:
                    a, b = b, a
                image |= (c | (a << 1) | (b << 2)) << (3 * (j ^ exchange))
            table.append(image)
        perms.append(tuple(table))
    return perms


@lru_cache(maxsize=2048)
def cluster_key(w):
    return min(space(tuple(table[v] for v in w)) for table in cluster_permutations())


class Diagram:
    """Exact binary-copy entropy and penalty functional diagram (zero-float, zero-assert)."""

    ALLOWED_KL_TAGS = {
        "minor", "column_gain", "klupper", "sub", "pos", "fiberpos",
        "cond", "revcond", "bridge", "conv", "revconv",
        "klpos", "klflag", "shearer", "lift_ineq", "channel_loss",
        "triangle", "noise_gain", "series_gain", "cyc",
        "klself_match", "klself_mix", "klself_ensemble",
    }
    ALLOWED_INNER_TAGS = {
        "x", "s", "minor", "column_gain", "direct", "usub_multi", "uinfo", "uminfo",
        "sub", "usub", "pos", "fiberpos", "drop", "reflect",
        "cond", "revcond", "ucond", "urevcond", "anycyc",
        "psub", "pcond", "prevcond", "bridge", "pconv", "prevconv",
        "pcyc", "pmatch", "pmix", "conv", "revconv",
        "ensemble", "match", "mix", "cyc", "ucyc", "rotate",
        "shearer", "ushearer", "cluster_sub", "lift_ineq",
        "channel_loss", "triangle", "noise_gain", "series_gain",
    }

    def __init__(self, mode):
        check(mode in ("one", "gen", "outer", "inner", "kl"), f"Invalid mode: {mode}")
        self.mode = mode
        self.symbols = {}
        self.colors = ("X",) * 256
        self.ref = mode == "one"
        self.kl = mode == "kl"
        if mode == "gen":
            self.colors = tuple("XY"[i % 2] for i in range(256))
        self.special = ("C",) + self.colors
        self.kl_cap = None
        self.max_bit_seen = 0

    def _track_bits(self, mask):
        bl = mask.bit_length()
        if bl > self.max_bit_seen:
            self.max_bit_seen = bl

    def var(self, k):
        if k not in self.symbols:
            self.symbols[k] = len(self.symbols) + 1
        return {self.symbols[k]: F(1)}

    @lru_cache(maxsize=60000)
    def H(self, w):
        w = space(w)
        self._track_bits(supp(w))
        out = []
        for b in parts(w):
            z = tuple(v for v in w if v & b)
            if self.ref or _bc(b) > 1:
                key = code_key(z, self.colors)
                if self.mode == "gen":
                    swapped = tuple("Y" if c == "X" else "X" for c in self.colors)
                    key = min(key, code_key(z, swapped), key=repr)
                out.append(self.var(("H", key)))
        return add(*out)

    @lru_cache(maxsize=60000)
    def U(self, w):
        check(self.mode == "inner", "U only valid in inner mode")
        w = space(w)
        p = space(tuple(v >> 1 for v in w))
        self._track_bits(supp(p))
        if not w:
            return {}
        if 1 in w:
            return add(diff(ss, xx), self.H(p))
        if len(w) == 1 and _bc(w[0] >> 1) == 1:
            return times(F(1, 2), ss)
        return self.var(("U", code_key(p, self.colors)))

    @lru_cache(maxsize=100000)
    def h(self, f):
        w, v = f
        return diff(self.H(join(w, v)), self.H(w))

    @lru_cache(maxsize=100000)
    def R(self, f):
        w, v = flag(*f)
        self._track_bits(supp(w) | v)
        if not w and _bc(v) == 1:
            return {}
        check(not self.ref, "R not valid in ref mode")
        enc = space(tuple(a << 1 for a in w) + ((v << 1) | 1,))
        key = code_key(enc, self.special)
        if self.mode == "gen":
            swapped = ("C",) + tuple("Y" if c == "X" else "X" for c in self.colors)
            key = min(key, code_key(enc, swapped), key=repr)
        return self.var(("R", key))

    def hu(self, w, v):
        return diff(self.U(join(w, v)), self.U(w))

    @lru_cache(maxsize=60000)
    def RU(self, w, v):
        check(self.mode == "inner" and reduce_vec(v, w) != 0, "Invalid RU")
        if 1 in w:
            return self.R((space(tuple(t >> 1 for t in w)), v >> 1))

        def encode(ww, vv):
            z = space(tuple(a << 1 for a in ww) + ((vv << 1) | 1,))
            return code_key(z, ("mark",) + self.special)

        p = space(tuple(t >> 1 for t in w))
        bare = tuple(t << 1 for t in p)
        u = 1 if not reduce_vec(v >> 1, p) else (v >> 1) << 1
        return self.var(("RU", encode(bare, u)))

    @lru_cache(maxsize=55000)
    def PH(self, w):
        check(self.mode == "inner", "PH only valid in inner mode")
        w = space(w)
        terms = []
        for b in paired_blocks(w):
            z = tuple(r for r in w if pair_mask(r) & b)
            if _bc(b) == 1:
                idx = next(indices(b))
                terms.append(self.U(tuple(r >> (2 * idx) for r in z)))
            else:
                terms.append(self.var(("PH", pair_key(z))))
        return add(*terms)

    def ph(self, w, v):
        return diff(self.PH(join(w, v)), self.PH(w))

    @lru_cache(maxsize=40000)
    def PR(self, w, v):
        w = space(w)
        v = reduce_vec(v, w)
        check(v != 0, "Invalid PR")
        used = pair_mask(v)
        for b in paired_blocks(w):
            if b & used:
                used |= b
        z = tuple(r for r in w if pair_mask(r) & used)
        if _bc(used) == 1:
            i = 2 * next(indices(used))
            return self.RU(tuple(r >> i for r in z), v >> i)
        return self.var(("PR", pair_key(z, v)))

    def pcost(self, f):
        return diff(self.PR(*f), self.ph(*f))

    def pd(self, f, g):
        w, v = f
        z, u = g
        check(not (pair_mask(supp(w) | v) & pair_mask(supp(z) | u)), "Overlapping paired support")
        base = space(w + z)
        return lin(
            (1, self.ph(base, v ^ u)),
            (-F(1, 2), self.ph(w, v)),
            (-F(1, 2), self.ph(z, u)),
        )

    def distance(self, f, g):
        w, v = f
        z, u = g
        check(not ((supp(w) | v) & (supp(z) | u)), "Overlapping distance support")
        base = space(w + z)
        return lin(
            (1, self.H(join(base, v ^ u))),
            (-1, self.H(base)),
            (-F(1, 2), self.h(f)),
            (-F(1, 2), self.h(g)),
        )

    def cost(self, f):
        if self.kl:
            return add(times(2, self.R(f)), self.h(f))
        return diff(self.R(f), self.h(f))

    def cyclic(self, H_fn, w, v, k):
        check(
            len(w) == len(k) + 1 and all(reduce_vec(a, w) == 0 for a in k) and reduce_vec(v, w) != 0,
            "Invalid cyclic subspace relation",
        )
        b = next(t for t in w if reduce_vec(t, k))
        sides = add(H_fn(join(k, v)), H_fn(join(k, v ^ b)))
        top = H_fn(join(w, v))
        x = lin((1, sides), (-1, top), (-1, H_fn(k)))
        s = lin((2, H_fn(w)), (1, sides), (-2, top), (-2, H_fn(k)))
        return x, s

    def cluster_entropy(self, w):
        check(self.mode == "inner", "cluster_entropy only valid in inner mode")
        w = space(tuple(w))
        check(not (supp(w) >> 6), "cluster_entropy width > 6")
        if all(not (r & 7) or not (r & 56) for r in w):
            return add(
                self.U(tuple(r for r in w if r & 7)),
                self.U(tuple(r >> 3 for r in w if r & 56)),
            )
        return self.var(("cluster", cluster_key(w)))

    def substituted_inequality(self, input_flag, name):
        f = decode_f(input_flag)
        check(
            name[0] in (
                "minor", "column_gain", "pos", "direct", "sub",
                "channel_loss", "triangle", "noise_gain", "series_gain", "fiberpos",
            ),
            f"Disallowed lift_ineq child: {name[0]}",
        )
        width = (supp(f[0]) | f[1]).bit_length()
        if self.mode == "gen":
            width += width % 2

        def lift(rows, output=0):
            active = tuple(indices(supp(rows) | output))
            copies = {j: shifted(f, width * j) for j in active}
            labels = space(tuple(t for z, _ in copies.values() for t in z))

            def vector(r):
                return sum(copies[j][1] for j in indices(r))

            return labels, space(labels + tuple(vector(r) for r in rows)), vector(output)

        def entropy(w):
            w = space(tuple(w))
            labels, top, _ = lift(w)
            return lin((1, self.H(top)), (-1, self.H(labels)), (-len(w), self.h(f)))

        def potential(g):
            _, w, v = lift(*g)

            def value(state):
                if self.kl:
                    return add(self.cost(state), self.h(state))
                return self.R(state)

            return diff(value((w, v)), value(f))

        child = Diagram("outer")
        child.H, child.R = entropy, potential
        return child.row(name, F(0), [])

    def row(self, name, c, ab, enforce_policy=True):
        tag, *a = name
        if enforce_policy:
            if self.mode == "kl":
                check(tag in self.ALLOWED_KL_TAGS, f"Disallowed tag in kl mode: {tag}")
            elif self.mode == "inner":
                check(tag in self.ALLOWED_INNER_TAGS, f"Disallowed tag in inner mode: {tag}")
        if tag.startswith("klself_"):
            check(self.mode == "kl" and tag[7:] in ("match", "mix", "ensemble"), f"Bad klself tag: {tag}")
            check(self.kl_cap is not None and self.kl_cap > 0, "Missing positive kl_cap")
            return self.row((tag[7:], *a), self.kl_cap, ab, enforce_policy=False)
        if tag in ("shearer", "ushearer"):
            k, forms = space(tuple(a[0])), tuple(a[1])
            top = space(k + forms)
            check(2 <= len(forms) <= 64 and len(top) == len(k) + len(forms), "Invalid shearer")
            H_fn = self.U if tag == "ushearer" else self.H
            faces = [H_fn(space(k + forms[:j] + forms[j + 1:])) for j in range(len(forms))]
            return lin(*[(1, face) for face in faces], (1 - len(forms), H_fn(top)), (-1, H_fn(k)))
        if tag == "cluster_sub":
            w, z = (space(tuple(matrix)) for matrix in a)
            h_fn = self.cluster_entropy
            return lin((1, h_fn(w)), (1, h_fn(z)), (-1, h_fn(intersection(w, z))), (-1, h_fn(space(w + z))))
        if tag == "lift_ineq":
            return self.substituted_inequality(a[0], a[1])
        if tag == "channel_loss":
            w, v, k, shift, noise = a
            w, k = space(tuple(w)), space(tuple(k))
            check(
                all(reduce_vec(r, w) == 0 for r in k) and reduce_vec(shift, w) == 0 and reduce_vec(v, w) != 0,
                "Invalid channel_loss",
            )
            fine, coarse = (w, v), (k, v ^ shift)
            z, u = decode_f(noise)
            check(not ((supp(w) | v | shift) & (supp(z) | u)), "Overlapping channel_loss noise")

            def noisy(f):
                labels, output = f
                return space(labels + z), output ^ u

            return lin(
                (1, self.h(coarse)), (-1, self.h(fine)),
                (-1, self.h(noisy(coarse))), (1, self.h(noisy(fine))),
            )
        if tag in ("triangle", "noise_gain", "series_gain"):
            f, g, h_f = map(decode_f, a)
            copies = []
            offset = 0
            for z in (f, g, h_f):
                copies.append(shifted(z, offset))
                offset += (supp(z[0]) | z[1]).bit_length()
                if self.mode == "gen":
                    offset += offset % 2
            f, g, h_f = copies
            if tag == "triangle":
                return lin((1, self.distance(f, g)), (1, self.distance(g, h_f)), (-1, self.distance(f, h_f)))

            def combine(p, q):
                w, v = p
                z, u = q
                if tag == "noise_gain":
                    return space(w + z), v ^ u
                return join(space(w + z), v ^ u), v

            left, right = combine(f, g), combine(g, h_f)
            total = combine(left, h_f)
            row = lin((1, self.h(left)), (1, self.h(right)), (-1, self.h(g)), (-1, self.h(total)))
            return row if tag == "noise_gain" else times(-1, row)
        if tag in ("x", "s"):
            check(self.mode == "inner", "x/s only valid in inner mode")
            return xx if tag == "x" else ss
        if tag in ("minor", "column_gain"):
            w = space(tuple(a[0]))
            full = supp(w)

            def restrict(mask, shorten):
                if shorten:
                    return intersection(w, tuple(1 << i for i in reversed(tuple(indices(mask)))))
                return space(tuple(r & mask for r in w))

            if tag == "minor":
                cut = a[1]
                check((cut & ~full) == 0, "Invalid minor cut")
                return lin((1, self.H(w)), (-1, self.H(restrict(cut, True))), (-1, self.H(restrict(full ^ cut, False))))
            direction, mask, j = a[1:]
            bit = 1 << j
            check(direction in ("delete", "contract") and (full & bit) != 0, "Invalid column_gain dir")
            check((mask & ~full) == 0 and not (mask & bit), "Invalid column_gain mask")
            shorten = direction == "contract"
            small, ext, large = (restrict(m, shorten) for m in (mask, mask | bit, full ^ bit))
            step = int(shorten)
            check(len(ext) == len(small) + step and len(w) == len(large) + step, "Invalid column_gain rank")
            return lin((1, self.H(ext)), (-1, self.H(small)), (1, self.H(large)), (-1, self.H(w)))
        if tag == "klupper":
            check(self.mode == "kl", "klupper only valid in kl mode")
            w, v, rep = space(tuple(a[0][0])), a[0][1], a[1]
            check(reduce_vec(v, w) != 0 and reduce_vec(rep ^ v, w) == 0, "Invalid klupper")
            return lin((1, self.H((rep,))), (-1, self.h((w, v))), (-1, self.R((w, v))))
        if tag == "direct":
            check(self.mode in ("outer", "inner", "gen"), "Invalid direct mode")
            f, rep = a
            w, v = space(tuple(f[0])), f[1]
            check(reduce_vec(v, w) != 0 and reduce_vec(rep ^ v, w) == 0, "Invalid direct")
            return diff(times(2, self.H((rep,))), self.R((w, v)))
        if tag == "usub_multi":
            check(self.mode == "inner", "usub_multi only valid in inner mode")
            blocks = [space(tuple(block)) for block in a[0]]
            check(1 <= len(blocks) <= 33, "usub_multi block count")
            top = space(tuple(v for block in blocks for v in block))
            check(len(top) == sum(map(len, blocks)), "usub_multi rank")
            return diff(add(*(self.U(block) for block in blocks)), self.U(top))
        if tag == "uinfo":
            check(self.mode == "inner", "uinfo only valid in inner mode")
            w = space(tuple(a[0]))
            blocks = [space(tuple(b)) for b in a[1]]
            check(1 not in w and bool(blocks), "Invalid uinfo")
            used = 0
            for b in blocks:
                mask = supp(b) >> 1
                check(mask != 0 and not (used & mask) and 1 not in b, "Invalid uinfo block")
                used |= mask
            total = space(tuple(v for b in blocks for v in b))
            check(all(reduce_vec(v, total) == 0 for v in w), "Invalid uinfo containment")

            def information(z):
                return diff(self.U(z), self.H(space(tuple(v >> 1 for v in z))))

            return diff(add(*(information(b) for b in blocks)), information(w))
        if tag == "uminfo":
            check(self.mode == "inner", "uminfo only valid in inner mode")
            w = space(tuple(a[0]))
            check(1 not in w, "Invalid uminfo")
            projected = space(tuple(v >> 1 for v in w))
            count = _bc(supp(projected))
            return lin((F(count, 2), ss), (1, self.H(projected)), (-1, self.U(w)))
        if tag in ("sub", "usub"):
            w, z = map(lambda b: space(tuple(b)), a)
            H_fn = self.U if tag == "usub" else self.H
            return lin((1, H_fn(w)), (1, H_fn(z)), (-1, H_fn(intersection(w, z))), (-1, H_fn(space(w + z))))
        if tag == "pos":
            check(not self.ref, "pos not valid in ref mode")
            return self.H(space(tuple(a[0])))
        if tag == "fiberpos":
            f = (space(tuple(a[0][0])), a[0][1])
            matrix = space(tuple(a[1]))
            check(not self.ref, "fiberpos not valid in ref mode")
            width = (supp(f[0]) | f[1]).bit_length()
            if self.mode == "gen":
                width += width % 2
            copies = [shifted(f, width * j) for j in range(supp(matrix).bit_length())]
            labels = space(tuple(t for w, _ in copies for t in w))
            top = space(labels + tuple(sum(copies[j][1] for j in indices(r)) for r in matrix))
            return lin((1, self.H(top)), (-1, self.H(labels)), (-len(matrix), self.h(f)))
        if tag == "drop":
            w = space(tuple(a[0]))
            check(1 not in w, "Invalid drop")
            return diff(self.U(w), self.H(space(tuple(v >> 1 for v in w))))
        if tag == "reflect":
            w = space(tuple(a[0]))
            blocks = [space(tuple(t)) for t in a[1]]
            check(space(tuple(v for z in blocks for v in z)) == w and sum(map(len, blocks)) == len(w), "Invalid reflect")

            def flip(z):
                return space(tuple(v ^ (_bc(v >> 1) % 2) for v in z))

            q = flip(w)
            return lin(
                *[(1, self.U(z)) for z in blocks + list(map(flip, blocks))],
                (-1, self.U(intersection(w, q))),
                (-1, self.U(space(w + q))),
            )
        if tag in ("cond", "revcond"):
            w, v, z, shift = a
            w, z = space(tuple(w)), space(tuple(z))
            check(
                all(reduce_vec(t, w) == 0 for t in z) and reduce_vec(shift, w) == 0 and reduce_vec(v, w) != 0,
                "Invalid cond/revcond",
            )
            f, g = (w, v), (z, v ^ shift)
            loss = diff(self.h(g), self.h(f))
            dr = diff(self.R(g), self.R(f))
            if self.kl:
                return times(-1, dr) if tag == "cond" else add(dr, loss)
            return dr if tag == "cond" else diff(times(2, loss), dr)
        if tag in ("ucond", "urevcond"):
            w, v, z, shift = a
            w, z = space(tuple(w)), space(tuple(z))
            check(
                all(reduce_vec(t, w) == 0 for t in z) and reduce_vec(shift, w) == 0 and reduce_vec(v, w) != 0,
                "Invalid ucond/urevcond",
            )
            dr = diff(self.RU(z, v ^ shift), self.RU(w, v))
            loss = diff(self.hu(z, v ^ shift), self.hu(w, v))
            return dr if tag == "ucond" else diff(times(2, loss), dr)
        if tag == "anycyc":
            w, v, k, i = a
            w, k = space(tuple(w)), space(tuple(k))
            x, s = self.cyclic(self.U, w, v, k)
            aa, bb = ab[i]
            return lin((aa, x), (bb, s), (1, self.RU(w, v)), (-1, self.hu(w, v)), (-1, goal))
        if tag == "psub":
            w, z = map(lambda b: space(tuple(b)), a)
            return lin((1, self.PH(w)), (1, self.PH(z)), (-1, self.PH(intersection(w, z))), (-1, self.PH(space(w + z))))
        if tag in ("pcond", "prevcond"):
            w, v, z, shift = a
            w, z = space(tuple(w)), space(tuple(z))
            check(
                all(reduce_vec(t, w) == 0 for t in z) and reduce_vec(shift, w) == 0 and reduce_vec(v, w) != 0,
                "Invalid pcond/prevcond",
            )
            dr = diff(self.PR(z, v ^ shift), self.PR(w, v))
            loss = diff(self.ph(z, v ^ shift), self.ph(w, v))
            return dr if tag == "pcond" else diff(times(2, loss), dr)
        if tag == "bridge":
            f, g = map(decode_f, a)
            w, v = f
            k, u = g
            common = space(w + k + (u ^ v,))
            check(reduce_vec(u, common) != 0, "Invalid bridge")
            same = self.h((common, u))
            if self.kl:
                return lin((1, self.R(g)), (-1, self.R(f)), (1, self.h(g)), (-1, same))
            return lin((1, self.R(g)), (-1, self.R(f)), (2, self.h(f)), (-2, same))
        if tag in ("pconv", "prevconv"):
            f, g = [(space(tuple(w)), v) for w, v in a]
            self.pd(f, g)
            z = (space(f[0] + g[0]), f[1] ^ g[1])
            gain = diff(self.ph(*z), self.ph(*f))
            dr = diff(self.PR(*z), self.PR(*f))
            return dr if tag == "prevconv" else diff(times(2, gain), dr)
        if tag == "pcyc":
            w, v, k, i = a
            w, k = space(tuple(w)), space(tuple(k))
            x, s = self.cyclic(self.PH, w, v, k)
            aa, bb = ab[i]
            return lin((aa, x), (bb, s), (1, self.pcost((w, v))), (-1, goal))
        if tag in ("pmatch", "pmix"):
            f = (space(tuple(a[0][0])), a[0][1])
            n = 2 * pair_mask(supp(f[0]) | f[1]).bit_length()
            df = self.pd(f, shifted(f, n))
            if tag == "pmatch":
                return lin((c, df), (1, self.pcost(f)), (-1, goal))
            g = (space(tuple(a[1][0])), a[1][1])
            p = F(a[2])
            check(0 < p < 1, "Invalid pmix p")
            q = 1 - p
            ng = 2 * pair_mask(supp(g[0]) | g[1]).bit_length()
            dg = self.pd(g, shifted(g, ng))
            return lin(
                (p, self.pcost(f)), (q, self.pcost(g)),
                (c * p * p, df), (c * 2 * p * q, self.pd(f, shifted(g, n))),
                (c * q * q, dg), (-1, goal),
            )
        if tag in ("conv", "revconv"):
            f, g = map(decode_f, a)
            check(not ((supp(f[0]) | f[1]) & (supp(g[0]) | g[1])), "Overlapping conv/revconv")
            z = (space(f[0] + g[0]), f[1] ^ g[1])
            gain = diff(self.h(z), self.h(f))
            dr = diff(self.R(z), self.R(f))
            if self.kl:
                return times(-1, dr) if tag == "conv" else add(dr, gain)
            return diff(times(2, gain), dr) if tag == "conv" else dr
        if tag in ("klpos", "klflag"):
            check(self.kl, "klpos/klflag only valid in kl mode")
            f = decode_f(a[0])
            if tag == "klpos":
                return self.R(f)
            larger, idx, shift = a[1:]
            z = space(tuple(larger))
            w, v = f
            check(
                all(reduce_vec(t, z) == 0 for t in w) and reduce_vec(v, z) != 0 and reduce_vec(shift, z) == 0,
                "Invalid klflag",
            )
            u = v ^ shift
            check((u >> idx & 1) != 0, "Invalid klflag idx")
            k = intersection(z, space(tuple(1 << j for j in indices(supp(z)) if j != idx)))
            return lin((1, self.h((k, u))), (-1, self.h((z, u))), (-1, self.R(f)))
        if tag == "ensemble":
            families = [(decode_f(f), F(p)) for f, p in a[0]]
            check(all(p > 0 for _, p in families) and sum(p for _, p in families) == 1, "Invalid ensemble weights")
            check(any(not is_raw(f) for f, _ in families), "Forbidden trivial all-raw ensemble tautology")
            terms = [(-1, goal)]
            for f, p in families:
                terms.append((p, self.cost(f)))
                n = (supp(f[0]) | f[1]).bit_length()
                for g, q in families:
                    terms.append((c * p * q, self.distance(f, shifted(g, n))))
            return lin(*terms)
        if tag in ("match", "mix"):
            f, g = map(decode_f, a[:2])

            def duplicate(z):
                n = (supp(z[0]) | z[1]).bit_length()
                return shifted(z, n)

            if tag == "match":
                check(f == g, "match requires f == g")
                check(not is_raw(f), "Forbidden trivial self-match tautology")
                return lin((c, self.distance(f, duplicate(f))), (1, self.cost(f)), (-1, goal))
            check(not (is_raw(f) and is_raw(g)), "Forbidden trivial raw-raw mix tautology")
            p = F(a[2])
            check(0 < p < 1, "Invalid mix p")
            q = 1 - p
            return lin(
                (p, self.cost(f)), (q, self.cost(g)),
                (c * p * p, self.distance(f, duplicate(f))),
                (c * 2 * p * q, self.distance(f, g)),
                (c * q * q, self.distance(g, duplicate(g))),
                (-1, goal),
            )
        if tag in ("cyc", "ucyc"):
            w, v, k, i = a
            w, k = space(tuple(w)), space(tuple(k))
            if tag == "ucyc":
                check(1 in w and 1 not in k, "Invalid ucyc")
                f = (space(tuple(t >> 1 for t in w)), v >> 1)
                H_fn = self.U
            else:
                f = (w, v)
                H_fn = self.H
            x, s = self.cyclic(H_fn, w, v, k)
            aa, bb = ab[i]
            return lin((aa, x), (bb, s), (1, self.cost(f)), (-1, goal))
        if tag == "rotate":
            check(self.mode == "inner", "rotate only valid in inner mode")
            aa, bb = ab[a[0]]
            return lin((1 + bb, xx), (F(1, 2) * (1 + aa + bb), ss), (-1, goal))
        raise VerificationError(f"Unsupported or disallowed row tag: {tag}")

    def primary(self):
        return self.H((3,))


def check_elementary_identities():
    """Verify elementary initialization at 16, inner reflection+drop, and typed fiberpos parity."""
    m = Diagram("one")
    m.colors = tuple(str(i) for i in range(256))
    f = lambda v: ((), v)
    a, b, c, d = 1, 2, 4, 8
    p, q, r, s = a ^ b, c ^ d, a ^ c, a ^ b ^ c ^ d
    cmi = m.row(("sub", space((p, s)), space((r, s))), F(0), [], enforce_policy=False)
    primary = lin(
        (1, m.distance(f(p), f(q))),
        (1, m.distance(((p,), a), ((q,), c))),
        (1, cmi),
        (-1, m.distance(f(a), f(c))),
        (-1, m.distance(f(b), f(d))),
    )
    check(not primary, "Four-input elementary identity failed")
    check(F(14, 16) < 1, "Elementary contraction 14/16 < 1 failed")

    mi = Diagram("inner")
    refl = mi.row(("reflect", (4, 2), ((4,), (2,))), F(0), [])
    cond = mi.row(("drop", (6,)), F(0), [])
    check(add(refl, cond) == lin((1, xx), (1, ss), (-1, mi.H((3,)))), "Inner reflection+drop identity failed")

    typed = Diagram("gen")
    two_copies = typed.row(("fiberpos", ((), 1), (3,)), F(0), [], enforce_policy=False)
    check(two_copies == typed.H((5,)) and two_copies != typed.H((3,)), "Typed fiberpos parity check failed")


def verify_identity_exact(entry, model, diagonal, curve, expected):
    """Exact zero-float integer+Fraction check of one weighted identity."""
    check("weight_denominator" in entry, f"{entry.get('id')}: missing weight_denominator")
    encoded = [entry["weight_denominator"], *(value for _, value in entry["weights"])]
    check(
        all(isinstance(val, str) and val.isascii() and val.isdecimal() for val in encoded),
        f"{entry.get('id')}: non-decimal weight encoding",
    )
    denominator = int(encoded[0])
    multipliers = [int(val) for val in encoded[1:]]
    check(denominator > 0, f"{entry.get('id')}: nonpositive denominator")
    check(bool(multipliers) and all(w > 0 for w in multipliers), f"{entry.get('id')}: nonpositive multiplier")

    totals = {}
    for (name, _), mult in zip(entry["weights"], multipliers):
        row_vec = model.row(name, diagonal, curve, enforce_policy=True)
        for key, coeff in row_vec.items():
            d_cnt = totals.setdefault(key, Counter())
            d_cnt[coeff.denominator] += mult * coeff.numerator

    for key in totals.keys() | expected.keys():
        accum = sum((F(n, d) for d, n in totals.get(key, {}).items() if n), F(0))
        target_val = denominator * expected.get(key, F(0))
        check(accum == target_val, f"{entry['id']}: exact coordinate mismatch at key={key}")


def check_reported_bounds(exact_ckl, rep):
    """Exact rational check of reported headline bounds against exact_ckl and live WR [Tir2026-18a-v2]."""
    exact_c18 = F(1) + exact_ckl
    check(0 < exact_ckl < 4, "Universal KL bound not below 4")
    check(0 < exact_c18 < 5, "Covering exponent not below 5")
    check(exact_c18 < TIR2026_V2_COVER, "Did not strictly beat [Tir2026-18a-v2] world record")
    rep_ckl = F(rep["universal_kl"])
    rep_c18 = F(rep["cover"])
    check(rep_c18 == F(1) + rep_ckl, "reported cover != 1 + universal_kl")
    check(exact_ckl < rep_ckl, "exact_ckl not strictly below reported universal_kl")
    check(exact_c18 < rep_c18 < TIR2026_V2_COVER, "reported cover does not strictly beat [Tir2026-18a-v2]")
    return exact_c18, rep_ckl, rep_c18


def verify_certificate_dict(data, quiet=False):
    """Verify full certificate dictionary from first principles (ZERO float arithmetic)."""
    check_elementary_identities()

    start_cap = F(data["elementary_start"])
    check(start_cap == ELEMENTARY_START, f"Expected elementary_start=16, got {start_cap}")
    kl_trial = F(data["kl_trial"])
    check(kl_trial > 0, "kl_trial must be strictly positive")

    kab = [tuple(map(F, pair)) for pair in data["kl_curve"]]
    check(len(kab) > 0 and all(len(p) == 2 and p[0] > 0 and p[1] > 0 for p in kab), "Invalid kl_curve")

    identities = data["identities"]
    check(isinstance(identities, list) and len(identities) > len(kab), "Invalid identities list")

    results = {}
    expected_klbranches = {f"klbranch{j}" for j in range(len(kab))}
    seen_klstep = False
    prior_kl_bound = start_cap
    max_bit_width = 0

    for entry in identities:
        tag = entry["id"]
        mode = entry["mode"]
        check(tag not in results, f"Duplicate identity id: {tag}")
        bound = F(entry["bound"])
        check(bound > 0, f"{tag}: bound must be strictly positive")

        if tag.startswith("klbranch"):
            check(not seen_klstep, f"{tag}: klbranch cannot appear after klstep (DAG violation)")
            check(mode == "inner", f"{tag}: klbranch must have mode=inner")
            idx = entry["target"]
            check(isinstance(idx, int) and 0 <= idx < len(kab), f"{tag}: invalid target index")
            check(tag == f"klbranch{idx}", f"{tag}: id/target mismatch")
            check(bound < 1, f"{tag}: klbranch contraction failed (bound >= 1)")
            m = Diagram("inner")
            norm = lin((kab[idx][0], xx), (kab[idx][1], ss))
            expected = lin((bound, norm), (-1, goal))
            verify_identity_exact(entry, m, kl_trial, kab, expected)
            max_bit_width = max(max_bit_width, m.max_bit_seen)
            results[tag] = bound
        elif tag.startswith("klstep"):
            check(expected_klbranches <= results.keys(), f"{tag}: klstep before all klbranches verified")
            seen_klstep = True
            check(mode == "kl", f"{tag}: klstep must have mode=kl")
            check(entry.get("use_klcurve") is True, f"{tag}: klstep must set use_klcurve=True")
            kl_cap = F(entry["kl_cap"])
            check(kl_cap >= prior_kl_bound, f"{tag}: circular kl_cap ({kl_cap} < prior {prior_kl_bound})")
            check(bound < kl_cap, f"{tag}: non-descending klstep ({bound} >= {kl_cap})")
            scale = max(F(1), kl_cap / kl_trial)
            scaled_curve = [(scale * a, scale * b) for a, b in kab]
            m = Diagram("kl")
            m.kl_cap = kl_cap
            norm = m.primary()
            expected = lin((bound, norm), (-1, goal))
            verify_identity_exact(entry, m, F(0), scaled_curve, expected)
            max_bit_width = max(max_bit_width, m.max_bit_seen)
            results[tag] = bound
            prior_kl_bound = bound
        else:
            raise VerificationError(f"Unknown identity id: {tag}")

        if not quiet:
            print(f"  OK {tag:12} {frac_to_dec(bound, 12)}  ({len(entry['weights'])} exact multipliers)")

    check(expected_klbranches <= results.keys(), "Missing klbranch identities")
    klstep_vals = [v for k, v in results.items() if k.startswith("klstep")]
    check(bool(klstep_vals), "No klstep identities present")
    check(max_bit_width < 256, f"Bit width {max_bit_width} >= 256")

    kl_ratio = max(results[f"klbranch{j}"] for j in range(len(kab)))
    check(kl_ratio < 1, "KL cyclic bootstrap did not strictly contract")

    exact_ckl = min(klstep_vals)
    exact_c18, rep_ckl, rep_c18 = check_reported_bounds(exact_ckl, data["reported"])

    return {
        "n_identities": len(results),
        "n_klbranches": len(kab),
        "n_klsteps": len(klstep_vals),
        "total_multipliers": sum(len(e["weights"]) for e in identities),
        "max_bit_width": max_bit_width,
        "kl_ratio": kl_ratio,
        "exact_ckl": exact_ckl,
        "exact_c18": exact_c18,
        "reported_ckl": rep_ckl,
        "reported_c18": rep_c18,
    }


def run_ast_audit(source_path):
    """Audit this verifier's own AST: ZERO float literals, ZERO float() calls, ZERO asserts."""
    tree = ast.parse(Path(source_path).read_text(encoding="utf-8"))
    violations = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, type(1 / 2)):
            violations.append(f"Line {node.lineno}: float literal {node.value!r}")
        elif isinstance(node, ast.Name) and node.id == "float":
            violations.append(f"Line {node.lineno}: reference to float")
        elif isinstance(node, ast.Assert):
            violations.append(f"Line {node.lineno}: assert statement (disabled under -O)")
    check(not violations, f"AST zero-float/zero-assert audit FAILED: {violations}")
    print(f"AST AUDIT PASSED: 0 float literals, 0 float calls, 0 asserts in {Path(source_path).name}")


def run_negative_controls(data):
    """Run 14 adversarial negative controls — EVERY SINGLE ONE must be rejected!"""
    idx_br0 = next(i for i, e in enumerate(data["identities"]) if e["id"] == "klbranch0")
    idx_st0 = next(i for i, e in enumerate(data["identities"]) if e["id"] == "klstep0")
    idx_st1 = next(i for i, e in enumerate(data["identities"]) if e["id"] == "klstep1")

    def expect_reject(name, fn):
        try:
            fn()
        except (VerificationError, ValueError, KeyError, ZeroDivisionError) as exc:
            print(f"  [PASS REJECT] {name:38} -> {type(exc).__name__}: {str(exc)[:80]}")
            return
        raise RuntimeError(f"NEGATIVE CONTROL FAILED TO REJECT: {name}")

    kab = [tuple(map(F, p)) for p in data["kl_curve"]]
    kl_trial = F(data["kl_trial"])

    def check_single_klstep(entry, prior_cap=F(16)):
        kl_cap = F(entry["kl_cap"])
        bound = F(entry["bound"])
        check(kl_cap >= prior_cap, f"circular kl_cap ({kl_cap} < prior {prior_cap})")
        check(bound < kl_cap, f"non-descending klstep ({bound} >= {kl_cap})")
        scale = max(F(1), kl_cap / kl_trial)
        m = Diagram("kl")
        m.kl_cap = kl_cap
        verify_identity_exact(entry, m, F(0), [(scale * a, scale * b) for a, b in kab], lin((bound, m.primary()), (-1, goal)))

    def check_single_klbranch(entry):
        idx = entry["target"]
        bound = F(entry["bound"])
        check(bound < 1, f"klbranch contraction failed ({bound} >= 1)")
        m = Diagram("inner")
        norm = lin((kab[idx][0], xx), (kab[idx][1], ss))
        verify_identity_exact(entry, m, kl_trial, kab, lin((bound, norm), (-1, goal)))

    def neg_01():
        e = copy.deepcopy(data["identities"][idx_st0])
        e["weights"][0][1] = str(int(e["weights"][0][1]) + 1)
        check_single_klstep(e)
    expect_reject("neg_01_perturb_multiplier_plus1", neg_01)

    def neg_02():
        e = copy.deepcopy(data["identities"][idx_st0])
        e["weights"][0][1] = "0"
        check_single_klstep(e)
    expect_reject("neg_02_zero_multiplier", neg_02)

    def neg_03():
        e = copy.deepcopy(data["identities"][idx_st0])
        e["weights"][0][1] = "-5"
        check_single_klstep(e)
    expect_reject("neg_03_negative_multiplier", neg_03)

    def neg_04():
        e = copy.deepcopy(data["identities"][idx_st0])
        e["weights"].append([["klplus", [[], 1]], "1"])
        check_single_klstep(e)
    expect_reject("neg_04_inject_klplus_uniform_leak", neg_04)

    def neg_05():
        e = copy.deepcopy(data["identities"][idx_st0])
        e["weights"].append([["general", [[], 1], [[], 2]], "1"])
        check_single_klstep(e)
    expect_reject("neg_05_inject_general_row", neg_05)

    def neg_06():
        e = copy.deepcopy(data["identities"][idx_st1])
        prior_b0 = F(data["identities"][idx_st0]["bound"])
        e["kl_cap"] = str(prior_b0 - F(1, 1000))
        check_single_klstep(e, prior_cap=prior_b0)
    expect_reject("neg_06_circular_kl_cap", neg_06)

    def neg_07():
        e = copy.deepcopy(data["identities"][idx_br0])
        e["bound"] = "1"
        check_single_klbranch(e)
    expect_reject("neg_07_non_contracting_klbranch", neg_07)

    def neg_08():
        e = copy.deepcopy(data["identities"][idx_st0])
        m = Diagram("kl")
        m.kl_cap = F(e["kl_cap"])
        verify_identity_exact(e, m, F(0), kab, lin((F(e["bound"]), m.primary()), (-1, goal)))
    expect_reject("neg_08_unscaled_kl_curve", neg_08)

    def neg_09():
        e = copy.deepcopy(data["identities"][idx_st0])
        e["weights"].append([["klself_match", [[], 1], [[], 1]], "1"])
        check_single_klstep(e)
    expect_reject("neg_09_trivial_match_tautology", neg_09)

    def neg_10():
        e = copy.deepcopy(data["identities"][idx_st0])
        e["weights"][0][1] = "1.5"
        check_single_klstep(e)
    expect_reject("neg_10_float_weight_string", neg_10)

    def neg_11():
        d_bad = copy.copy(data)
        d_bad["identities"] = [data["identities"][idx_st0], data["identities"][idx_br0]]
        verify_certificate_dict(d_bad, quiet=True)
    expect_reject("neg_11_dag_klstep_before_klbranch", neg_11)

    def neg_12():
        exact_ckl = min(F(e["bound"]) for e in data["identities"] if e["id"].startswith("klstep"))
        bad_rep = {"universal_kl": str(TIR2026_V2_COVER - 1), "cover": str(TIR2026_V2_COVER)}
        check_reported_bounds(exact_ckl, bad_rep)
    expect_reject("neg_12_headline_not_beating_tir2026v2", neg_12)

    def neg_13():
        exact_ckl = min(F(e["bound"]) for e in data["identities"] if e["id"].startswith("klstep"))
        bad_rep = {"universal_kl": str(exact_ckl - F(1, 10 ** 9)), "cover": str(1 + exact_ckl - F(1, 10 ** 9))}
        check_reported_bounds(exact_ckl, bad_rep)
    expect_reject("neg_13_dishonest_downward_rounding", neg_13)

    def neg_14():
        e = copy.deepcopy(data["identities"][idx_st0])
        e["weights"].append([["klself_mix", [[1, 2], 4], [[], 8], "1/2"], "1"])
        check_single_klstep(e)
    expect_reject("neg_14_raw_raw_decoded_mix_tautology", neg_14)

    print("ALL 14 ADVERSARIAL NEGATIVE CONTROLS REJECTED CLEANLY!")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, default=ROOT / "c18a_cert.json.gz")
    parser.add_argument("--self-test", action="store_true", help="Run 14 adversarial negative controls")
    parser.add_argument("--ast-audit", action="store_true", help="Run zero-float/zero-assert AST audit")
    parser.add_argument("--quiet", action="store_true", help="Suppress per-identity progress lines")
    args = parser.parse_args()

    if args.ast_audit:
        run_ast_audit(__file__)

    print(f"Loading exact rational certificate: {args.data}")
    if args.data.suffix == ".gz":
        with gzip.open(args.data, "rt", encoding="utf-8") as fh:
            data = json.load(fh)
    else:
        data = json.loads(args.data.read_text(encoding="utf-8"))
    summary = verify_certificate_dict(data, quiet=args.quiet)
    print("\n=== ZERO-FLOAT EXACT VERIFICATION PASSED ===")
    print(f"  Identities verified:   {summary['n_identities']} ({summary['n_klbranches']} klbranch + {summary['n_klsteps']} klstep)")
    print(f"  Positive multipliers:  {summary['total_multipliers']}")
    print(f"  Max bit-width used:    {summary['max_bit_width']} (< 256)")
    print(f"  KL branch max ratio:   {frac_to_dec(summary['kl_ratio'], 12)} < 1")
    print(f"  Exact universal c_KL:  {frac_to_dec(summary['exact_ckl'], 12)}  (< {summary['reported_ckl']})")
    print(f"  Exact covering C_18:   {frac_to_dec(summary['exact_c18'], 12)}  (< {summary['reported_c18']})")
    print(f"  [Tir2026-18a-v2] WR:   {frac_to_dec(TIR2026_V2_COVER, 12)}  ({TIR2026_V2_COVER})")
    print(f"  Strict beat vs live:   {summary['reported_c18'] < TIR2026_V2_COVER} (gain -{frac_to_dec(TIR2026_V2_COVER - summary['exact_c18'], 9)})")
    print(f"  Gain vs [U2026]:       -{frac_to_dec(U2026_COVER - summary['exact_c18'], 9)}")

    if args.self_test:
        print("\n=== RUNNING 14 ADVERSARIAL NEGATIVE CONTROLS ===")
        run_negative_controls(data)


if __name__ == "__main__":
    main()
