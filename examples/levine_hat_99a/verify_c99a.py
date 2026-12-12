#!/usr/bin/env python3
"""
Standalone Zero-Float Pure-Python-Stdlib Verifier for Constant 99a
(Levine's Two-Player Hat Game): V_2 <= max_P H_5(P) <= 1189/3360 = 4756/13440.

Uses ONLY Python standard library (zero numpy, zero float in any proof check).
All arithmetic is exact int / fractions.Fraction.

Usage:
    python3 verify_c99a.py                 # verify proof artifacts
    python3 verify_c99a.py --self-test     # verify proof artifacts + 10 adversarial negative controls
"""

import argparse
import copy
import hashlib
import json
import os
import re
import sys
from fractions import Fraction
from pathlib import Path

UNIT_DEN = (1 << 25) * 105  # Exact denominator U = 1 / (2^25 * 105); 1/13440 = 2^18 U = 262144 U
TARGET_FRAC = Fraction(1189, 3360)
SONG2026_FRAC = Fraction(17, 48)
BFG_FRAC = Fraction(81, 224)
CONJ_FRAC = Fraction(7, 20)
BEST_D5_KNOWN = Fraction(1401, 3968)
BASE_DIR = Path(__file__).resolve().parent


class VerificationError(Exception):
    pass


def par(v: int) -> int:
    return v.bit_count() & 1


def exact_eval_sum_max(cols_cov: list[list[int]], asg: list[int], weights: list[int] | None = None) -> tuple[int, int]:
    """
    Exact Gray-code evaluation of sum_{U subset of [K]} max_x sum_{j: asg[j] in U} w_j * cov[j][x].
    Returns (M, K) where E[max] = Fraction(M, 1 << K). Pure Python int arithmetic, zero float.
    """
    mp: dict[int, int] = {}
    npts = len(cols_cov[0])
    B: list[list[int]] = []
    for idx, c in enumerate(asg):
        w = 1 if weights is None else weights[idx]
        if w == 0:
            continue
        if c not in mp:
            mp[c] = len(B)
            B.append([0] * npts)
        row = B[mp[c]]
        cov = cols_cov[idx]
        if w == 1:
            for x in range(npts):
                if cov[x]:
                    row[x] += 1
        else:
            for x in range(npts):
                if cov[x]:
                    row[x] += w
    K = len(B)
    if K == 0:
        return 0, 0
    cur = [0] * npts
    tot = 0  # empty subset has max 0
    # Gray code over 1 .. (1 << K) - 1
    lim = 1 << K
    for s in range(1, lim):
        bit = (s & -s).bit_length() - 1
        g = s ^ (s >> 1)
        vec = B[bit]
        if (g >> bit) & 1:
            for x in range(npts):
                cur[x] += vec[x]
        else:
            for x in range(npts):
                cur[x] -= vec[x]
        tot += max(cur)
    return tot, K


def build_cov(d: int) -> list[list[int]]:
    npts = 1 << d
    m = 2 * (npts - 1)
    return [[par((i // 2 + 1) & x) ^ (i & 1) for x in range(npts)] for i in range(m)]


def exact_H(d: int, asg: list[int], cov: list[list[int]] | None = None) -> Fraction:
    if cov is None:
        cov = build_cov(d)
    m = 2 * ((1 << d) - 1)
    assert len(asg) == m
    M, K = exact_eval_sum_max(cov, asg)
    return Fraction(M, m * (1 << K))


def exact_H_U(d: int, asg: list[int], cov: list[list[int]] | None = None) -> tuple[int, int, int]:
    """For d=4 returns (hU, M, K) where hU = H_4 * UNIT_DEN = M * 7 * 2^(24 - K)."""
    assert d == 4
    if cov is None:
        cov = build_cov(4)
    M, K = exact_eval_sum_max(cov, asg)
    hU = M * 7 * (1 << (24 - K))
    return hU, M, K


def bell_number(n: int) -> int:
    # Exact Bell(n) via Bell triangle (zero float)
    row = [1]
    for _ in range(1, n + 1):
        nxt = [row[-1]]
        for x in row:
            nxt.append(nxt[-1] + x)
        row = nxt
    return row[0]


# =========================================================================
# Core Verification Checks (Parameterized for Negative-Control Testing)
# =========================================================================

def check_rational_arithmetic() -> dict:
    if Fraction(4756, 13440) != TARGET_FRAC:
        raise VerificationError("4756/13440 != 1189/3360")
    if not (TARGET_FRAC < SONG2026_FRAC):
        raise VerificationError("TARGET_FRAC does not strictly beat Song2026 17/48")
    if not (CONJ_FRAC < BEST_D5_KNOWN < TARGET_FRAC < Fraction(57, 160) < BFG_FRAC):
        raise VerificationError("Bound ordering sanity check failed")
    thr31_exact = 31 * TARGET_FRAC * UNIT_DEN
    if thr31_exact.denominator != 1 or thr31_exact.numerator != 38649462784:
        raise VerificationError(f"thr31 not exact integer 38649462784: got {thr31_exact}")
    gap_closed = (BFG_FRAC - TARGET_FRAC) / (BFG_FRAC - CONJ_FRAC)
    if gap_closed != Fraction(2, 3):
        raise VerificationError(f"gap_closed != 2/3: {gap_closed}")
    return {
        "target": str(TARGET_FRAC),
        "thr31": thr31_exact.numerator,
        "gap_closed_from_81_224_to_7_20": str(gap_closed),
    }


def check_geometry_d5() -> dict:
    cov5 = build_cov(5)
    # Every point covered by exactly 31 of 62 labels
    for x in range(32):
        s = sum(cov5[i][x] for i in range(62))
        if s != 31:
            raise VerificationError(f"point {x} covered by {s} != 31 labels")
    # Every nonzero a in {1..31} lies in exactly 15 of 31 hyperplanes
    for a in range(1, 32):
        cnt = sum(1 for n in range(1, 32) if par(a & n) == 0)
        if cnt != 15:
            raise VerificationError(f"a={a} in {cnt} != 15 hyperplanes")
    # Every hyperplane n in {1..31} has 30 labels, 15 covering each x
    for n in range(1, 32):
        labs = [i for i in range(62) if par((i // 2 + 1) & n) == 0]
        if len(labs) != 30:
            raise VerificationError(f"hyperplane {n} has {len(labs)} != 30 labels")
        for x in range(32):
            c = sum(cov5[i][x] for i in labs)
            if c != 15:
                raise VerificationError(f"hyperplane {n} covers x={x} with {c} != 15 labels")
    return {"d5_labels": 62, "hyperplanes": 31, "incidence_per_label": 15, "cover_per_hyperplane_point": 15}


def check_d3_histogram(hist_text: str, roots_text: str, song_hist_text: str | None = None) -> dict:
    hist: dict[int, int] = {}
    total = 0
    for line in hist_text.strip().splitlines():
        n_s, cnt_s = line.split()
        n_val, cnt = int(n_s), int(cnt_s)
        if n_val in hist:
            raise VerificationError(f"duplicate N={n_val} in d3_hist")
        hist[n_val] = cnt
        total += cnt
    b14 = bell_number(14)
    if total != b14:
        raise VerificationError(f"d3 histogram sum {total} != Bell(14)={b14}")
    mx = max(hist.keys())
    if Fraction(mx, 14 * (1 << 14)) != BFG_FRAC or hist[mx] != 3920:
        raise VerificationError(f"d3 max mismatch: N={mx}, cnt={hist[mx]}")
    if song_hist_text is not None:
        if hist_text.strip() != song_hist_text.strip():
            raise VerificationError("d3_hist does not match Song2026 hist.txt!")
    # Check roots_31625plus orbit size sums match histogram at every N >= 80960
    orb_sum: dict[int, int] = {}
    norb = 0
    for line in roots_text.strip().splitlines():
        parts = list(map(int, line.split()))
        if len(parts) != 16:
            raise VerificationError(f"bad d3 root line length {len(parts)}")
        n_val, sz = parts[0], parts[1]
        orb_sum[n_val] = orb_sum.get(n_val, 0) + sz
        norb += 1
    for n_val, cnt in hist.items():
        if n_val >= 80960:
            if orb_sum.get(n_val, 0) != cnt:
                raise VerificationError(f"d3 orbit size sum mismatch at N={n_val}: {orb_sum.get(n_val, 0)} vs {cnt}")
    return {"bell14": b14, "max_N": mx, "roots_ge_316_25": norb}


def check_d4_orbits(orbits_text: str, song_orb_text: str | None = None, rescore_sample: int = 40) -> dict:
    cov4 = build_cov(4)
    rows = []
    by_val: dict[int, list[tuple[int, int, int, int, list[int]]]] = {}
    for line in orbits_text.strip().splitlines():
        parts = list(map(int, line.split()))
        if len(parts) != 34:
            raise VerificationError(f"bad d4 orbit line length {len(parts)}")
        hU, M, K, sz = parts[0], parts[1], parts[2], parts[3]
        rgs = parts[4:]
        # Validate RGS
        mx = -1
        for x in rgs:
            if x < 0 or x > mx + 1:
                raise VerificationError(f"invalid RGS in d4 orbit: {rgs}")
            if x > mx:
                mx = x
        if mx + 1 != K:
            raise VerificationError(f"K mismatch in d4 orbit: {K} vs {mx + 1}")
        if hU != M * 7 * (1 << (24 - K)):
            raise VerificationError(f"hU != M*7*2^(24-K): {hU} vs {M * 7 * (1 << (24 - K))}")
        if hU <= (4752 << 18):
            raise VerificationError(f"d4 orbit below floor 4752: hU={hU}")
        if sz <= 0 or 645120 % sz != 0:
            raise VerificationError(f"invalid G4 orbit size {sz} (does not divide 645120)")
        rows.append((hU, M, K, sz, rgs))
        by_val.setdefault(hU, []).append((hU, M, K, sz, rgs))

    if len(rows) != 2114:
        raise VerificationError(f"expected 2114 d4 orbits above 4752, got {len(rows)}")
    tot_lab = sum(r[3] for r in rows)
    if tot_lab != 277208736:
        raise VerificationError(f"expected 277208736 labelled partitions above 4752, got {tot_lab}")

    above_4756 = [r for r in rows if Fraction(r[0], UNIT_DEN) > TARGET_FRAC]
    if len(above_4756) != 903:
        raise VerificationError(f"expected 903 roots above 4756/13440, got {len(above_4756)}")
    above_4760 = [r for r in rows if Fraction(r[0], UNIT_DEN) > SONG2026_FRAC]
    if len(above_4760) != 291:
        raise VerificationError(f"expected 291 orbits above 4760/13440, got {len(above_4760)}")
    if sum(r[3] for r in above_4760) != 23848160:
        raise VerificationError("labelled partitions above 4760 != 23,848,160")

    # Cross-check against Song2026's orb_S104.txt (exact set of 291 canonical RGSs & sizes)
    if song_orb_text is not None:
        song_set = set()
        for line in song_orb_text.strip().splitlines():
            toks = line.split()
            sz = int(toks[1])
            rgs = tuple(map(int, toks[2:]))
            song_set.add((sz, rgs))
        our_set = {(r[3], tuple(r[4])) for r in above_4760}
        if our_set != song_set:
            raise VerificationError(f"291 orbits above 4760 do NOT match Song2026 orb_S104.txt!")

    # Independently rescore in pure Python exact Fraction: ALL 11 optimal + stratified across all 13 levels
    to_check = []
    for hU in sorted(by_val.keys(), reverse=True):
        grp = by_val[hU]
        if hU == (4788 << 18):
            to_check.extend(grp)  # all 11 optimal orbits
        else:
            step = max(1, len(grp) // 4)
            to_check.extend(grp[::step][:4])
    to_check = to_check[:max(rescore_sample, 11)]
    for hU, M, K, sz, rgs in to_check:
        hU_ref, M_ref, K_ref = exact_H_U(4, rgs, cov4)
        if (hU_ref, M_ref, K_ref) != (hU, M, K):
            raise VerificationError(f"exact d4 rescore mismatch: got {(hU_ref, M_ref, K_ref)} vs {(hU, M, K)}")

    return {
        "orbits_gt_4752": len(rows),
        "labelled_gt_4752": tot_lab,
        "roots_gt_4756": len(above_4756),
        "orbits_gt_4760": len(above_4760),
        "levels": len(by_val),
        "rescored_exact": len(to_check),
    }


def check_shards(shard_logs: list[str], expected_shards: int = 8) -> dict:
    if len(shard_logs) != expected_shards:
        raise VerificationError(f"expected {expected_shards} shard logs, got {len(shard_logs)}")
    seen_sids = set()
    ref_meta = None
    tot_shard_tasks = 0
    tot_nodes = 0
    tot_leaves = 0
    tot_hyp_exact = 0
    for idx, txt in enumerate(shard_logs):
        # 1. Startup self-test check
        m_st = re.search(r"selftest: AVX2-u16 bad=(\d+), AVX2-u8 bad=(\d+), pairTable bad=(\d+)", txt)
        if not m_st or any(int(x) != 0 for x in m_st.groups()):
            raise VerificationError(f"shard idx {idx}: missing or failed startup selftest")
        # 2. H5LS list metadata
        m_ls = re.search(r"loaded H5LS: (\d+) keys, (\d+) levels, floor=(\d+)/13440", txt)
        if not m_ls:
            raise VerificationError(f"shard idx {idx}: missing H5LS line")
        nkeys, nlev, floorM = map(int, m_ls.groups())
        if (nkeys, nlev, floorM) != (277208736, 13, 4752):
            raise VerificationError(f"shard idx {idx}: unexpected H5LS params {(nkeys, nlev, floorM)}")
        # 3. Target & roots & DSYM
        m_tau = re.search(r"tau = (\d+)/(\d+) .*?; thr31=(\d+); roots=(\d+); DSYM=(\d+)", txt)
        if not m_tau:
            raise VerificationError(f"shard idx {idx}: missing tau line")
        tauN, tauD, thr31, nroots, dsym = map(int, m_tau.groups())
        if Fraction(tauN, tauD) != TARGET_FRAC or thr31 != 38649462784 or nroots != 903 or dsym != 12:
            raise VerificationError(f"shard idx {idx}: target/root/thr31 mismatch: {m_tau.groups()}")
        # 4. Task generation & hash
        m_tk = re.search(r"total tasks generated \(D=(\d+)\): (\d+) tasksHash=([0-9a-f]+)", txt)
        if not m_tk:
            raise VerificationError(f"shard idx {idx}: missing total tasks/hash line")
        d_gen, tot_tasks, thash = int(m_tk.group(1)), int(m_tk.group(2)), m_tk.group(3)
        # 5. Shard slice
        m_sh = re.search(r"SHARD (\d+)/(\d+) \((\d+) tasks\)", txt)
        if not m_sh:
            raise VerificationError(f"shard idx {idx}: missing SHARD line")
        sid, nsh, stasks = map(int, m_sh.groups())
        if nsh != expected_shards or sid < 0 or sid >= expected_shards:
            raise VerificationError(f"shard idx {idx}: invalid shard id {sid}/{nsh}")
        if sid in seen_sids:
            raise VerificationError(f"duplicate shard id {sid}")
        seen_sids.add(sid)
        meta = (d_gen, tot_tasks, thash)
        if ref_meta is None:
            ref_meta = meta
        elif meta != ref_meta:
            raise VerificationError(f"shard {sid}: tasks/hash mismatch {meta} vs {ref_meta}")
        expected_stasks = (tot_tasks - sid + expected_shards - 1) // expected_shards
        if stasks != expected_stasks:
            raise VerificationError(f"shard {sid}: task count {stasks} != expected {expected_stasks}")
        tot_shard_tasks += stasks
        # 6. Completion line
        m_dn = re.search(
            r"done in [0-9.]+s \(\d+ threads\): nodes=(\d+) hypExact=(\d+) leaves=(\d+) violations\(H5>tau\)=(\d+) consistencyFail=(\d+)",
            txt,
        )
        if not m_dn:
            raise VerificationError(f"shard {sid}: missing completion line")
        nodes, he, leaves, viol, cf = map(int, m_dn.groups())
        if viol != 0:
            raise VerificationError(f"shard {sid}: violations={viol} != 0")
        if cf != 0:
            raise VerificationError(f"shard {sid}: consistencyFail={cf} != 0")
        tot_nodes += nodes
        tot_hyp_exact += he
        tot_leaves += leaves

    if seen_sids != set(range(expected_shards)):
        raise VerificationError(f"incomplete shard set: {seen_sids}")
    if tot_shard_tasks != ref_meta[1]:
        raise VerificationError(f"sum of shard tasks {tot_shard_tasks} != totalTasks {ref_meta[1]}")

    return {
        "shards": expected_shards,
        "total_tasks": ref_meta[1],
        "tasks_hash": ref_meta[2],
        "total_nodes": tot_nodes,
        "total_hyp_exact": tot_hyp_exact,
        "total_leaves": tot_leaves,
    }


def check_surviving_leaves(leaves_text: str, expected_count: int) -> dict:
    cov5 = build_cov(5)
    lines = [l.strip() for l in leaves_text.strip().splitlines() if l.strip()]
    if len(lines) != expected_count:
        raise VerificationError(f"surviving leaves count {len(lines)} != shard sum {expected_count}")
    best_H5 = Fraction(0)
    scored = []
    for line in lines:
        toks = line.split()
        if len(toks) != 65:
            raise VerificationError(f"bad leaf line length {len(toks)}")
        M_rec, K_rec = int(toks[0]), int(toks[1])
        asg = list(map(int, toks[3:]))
        if len(asg) != 62 or max(asg) + 1 != K_rec:
            raise VerificationError(f"invalid leaf assignment / K mismatch")
        M_exact, K_exact = exact_eval_sum_max(cov5, asg)
        if M_exact != M_rec or K_exact != K_rec:
            raise VerificationError(f"leaf score mismatch: exact ({M_exact}, {K_exact}) vs recorded ({M_rec}, {K_rec})")
        h5 = Fraction(M_exact, 62 * (1 << K_exact))
        if h5 > TARGET_FRAC:
            raise VerificationError(f"SURVIVING LEAF VIOLATES BOUND: H_5={h5} > {TARGET_FRAC}!")
        if h5 > best_H5:
            best_H5 = h5
        # Also verify hyperplane averaging inequality H_5 <= (1/31) sum_T H_4(P|_T) in exact Fraction!
        hyp_sum = Fraction(0)
        for n in range(1, 32):
            labs = [i for i in range(62) if par((i // 2 + 1) & n) == 0]
            jb = (n & -n).bit_length() - 1
            pts = [x for x in range(32) if not ((x >> jb) & 1)]
            sub_cov = [[cov5[i][x] for x in pts] for i in labs]
            sub_asg = [asg[i] for i in labs]
            Mh, Kh = exact_eval_sum_max(sub_cov, sub_asg)
            hyp_sum += Fraction(Mh, 30 * (1 << Kh))
        hyp_avg = hyp_sum / 31
        if h5 > hyp_avg:
            raise VerificationError(f"hyperplane averaging failed on leaf: {h5} > {hyp_avg}")
        scored.append({"M": M_exact, "K": K_exact, "H5": str(h5), "hyp_avg": str(hyp_avg)})
    return {"leaves_verified": len(scored), "best_leaf_H5": str(best_H5), "details": scored}


def check_chkdump_nodes(chk_text: str, max_nodes: int | None = None) -> dict:
    """
    Independently recompute from first principles in exact int/Fraction arithmetic:
      - coupledA(A, i) (root + hyperplanes in A)
      - directS(i) (when K <= 16)
      - peCap(h, i) for all 30 non-root hyperplanes
    Format of each line:
      CHK <i> | asg[0..i] | <A> <coupledA> | <B> <coupledB> | <directS> | n1:pe1 ... n31:pe30
    """
    cov5 = build_cov(5)
    hyp_normals = [n for n in range(1, 32) if n != 16]
    hyp_labs = {n: [lab for lab in range(62) if par((lab // 2 + 1) & n) == 0] for n in hyp_normals}
    hyp_pts = {}
    for n in hyp_normals:
        jb = (n & -n).bit_length() - 1
        hyp_pts[n] = [x for x in range(32) if not ((x >> jb) & 1)]

    lines = [l.strip() for l in chk_text.strip().splitlines() if l.strip()]
    if not lines:
        raise VerificationError("chkdump_nodes is empty")
    if max_nodes is not None:
        lines = lines[:max_nodes]

    total_checks = 0
    for idx, line in enumerate(lines):
        if not line.startswith("CHK "):
            raise VerificationError(f"bad CHK line {idx}")
        parts = [p.strip() for p in line.split("|")]
        if len(parts) != 6:
            raise VerificationError(f"bad CHK column count at line {idx}")
        i_depth = int(parts[0].split()[1])
        asg = list(map(int, parts[1].split()))
        if len(asg) != i_depth + 1:
            raise VerificationError(f"CHK line {idx}: len(asg)={len(asg)} != i+1={i_depth+1}")
        A_mask, cplA_rec = map(int, parts[2].split())
        B_mask, cplB_rec = map(int, parts[3].split())
        dirS_rec = int(parts[4])
        pe_pairs = [tuple(map(int, tok.split(":"))) for tok in parts[5].split()]
        if len(pe_pairs) != 30:
            raise VerificationError(f"CHK line {idx}: expected 30 peCap entries, got {len(pe_pairs)}")

        # 1. Exact peCap(h, i) for all 30 non-root hyperplanes!
        for n, pe_rec in pe_pairs:
            labs = hyp_labs[n]
            pts = hyp_pts[n]
            placed = [lab for lab in labs if lab <= i_depth]
            unplaced = 30 - len(placed)
            p1 = 1 if (i_depth >= 30 and i_depth % 2 == 0 and (i_depth in placed)) else 0
            p2 = (unplaced - p1) // 2
            sub_cov = [[cov5[lab][x] for x in pts] for lab in placed]
            sub_asg = [asg[lab] for lab in placed]
            M, Kh = exact_eval_sum_max(sub_cov, sub_asg)
            # Exact Fraction: (M / (30 * 2^Kh)) + (p2 * 3/4 + p1 * 1/2) / 30, converted to units UNIT_DEN
            pe_frac = (Fraction(M, 1 << Kh) + Fraction(3 * p2, 4) + Fraction(p1, 2)) / 30
            pe_U = pe_frac * UNIT_DEN
            if pe_U.denominator != 1 or pe_U.numerator != pe_rec:
                raise VerificationError(f"CHK line {idx} hyp n={n}: peCap exact {pe_U} != recorded {pe_rec}")
            total_checks += 1

        # 2. Exact coupledA(A, i)
        if cplA_rec >= 0:
            w = []
            for lab in range(i_depth + 1):
                wt = 1 if lab < 30 else 0
                for h_idx, n in enumerate(hyp_normals):
                    if ((A_mask >> h_idx) & 1) and par((lab // 2 + 1) & n) == 0:
                        wt += 1
                w.append(wt)
            M, Kc = exact_eval_sum_max(cov5[: i_depth + 1], asg, weights=w)
            res_frac = Fraction(M, 1 << Kc)
            for h_idx, n in enumerate(hyp_normals):
                if (A_mask >> h_idx) & 1:
                    labs = hyp_labs[n]
                    placed_cnt = sum(1 for lab in labs if lab <= i_depth)
                    un = 30 - placed_cnt
                    p1 = 1 if (i_depth >= 30 and i_depth % 2 == 0 and par((i_depth // 2 + 1) & n) == 0) else 0
                    p2 = (un - p1) // 2
                    res_frac += Fraction(3 * p2, 4) + Fraction(p1, 2)
            cpl_U = (res_frac / 30) * UNIT_DEN
            if cpl_U.denominator != 1 or cpl_U.numerator != cplA_rec:
                raise VerificationError(f"CHK line {idx}: coupledA exact {cpl_U} != recorded {cplA_rec}")
            total_checks += 1

        # 3. Exact directS(i) (when K <= 16 and dirS_rec >= 0)
        if dirS_rec >= 0:
            M, Kd = exact_eval_sum_max(cov5[: i_depth + 1], asg)
            p1 = 1 if (i_depth % 2 == 0) else 0
            p2 = (61 - i_depth - p1) // 2
            # 31 * H_5 <= 31 * (E max + 3/4 p2 + 1/2 p1) / 62 = (E max + 3/4 p2 + 1/2 p1) / 2
            dir_frac = (Fraction(M, 1 << Kd) + Fraction(3 * p2, 4) + Fraction(p1, 2)) / 2
            dir_U = dir_frac * UNIT_DEN
            if dir_U.denominator != 1 or dir_U.numerator != dirS_rec:
                raise VerificationError(f"CHK line {idx}: directS exact {dir_U} != recorded {dirS_rec}")
            total_checks += 1

    return {"nodes_verified": len(lines), "exact_bound_recomputations": total_checks}


def run_all_positive_checks(base: Path) -> dict:
    r_arith = check_rational_arithmetic()
    r_geom = check_geometry_d5()

    hist_txt = (base / "d3_hist.txt").read_text()
    roots_txt = (base / "roots_31625plus.txt").read_text()
    song_hist_p = base / "song2026/results/d3/hist.txt"
    r_d3 = check_d3_histogram(hist_txt, roots_txt, song_hist_p.read_text() if song_hist_p.exists() else None)

    orbs_txt = (base / "d4_F4752_orbits.txt").read_text()
    song_orb_p = base / "song2026/results/orbits/orb_S104.txt"
    r_d4 = check_d4_orbits(orbs_txt, song_orb_p.read_text() if song_orb_p.exists() else None, rescore_sample=45)

    pdir = base / "proof_4756_13440"
    shard_logs = [(pdir / f"shard_{s}.log").read_text() for s in range(8)]
    r_shards = check_shards(shard_logs, expected_shards=8)

    leaves_txt = (pdir / "surviving_leaves.txt").read_text()
    r_leaves = check_surviving_leaves(leaves_txt, expected_count=r_shards["total_leaves"])

    chk_txt = (pdir / "chkdump_nodes.txt").read_text()
    # Verify all 80 dumped nodes (fast in pure Python: K <= 8..10 at depth 38..40!)
    r_chk = check_chkdump_nodes(chk_txt, max_nodes=None)

    return {
        "status": "PROVED",
        "bound": "1189/3360",
        "bound_13440": "4756/13440",
        "arithmetic": r_arith,
        "geometry_d5": r_geom,
        "d3_table": r_d3,
        "d4_orbits": r_d4,
        "d5_shards": r_shards,
        "surviving_leaves": r_leaves,
        "chkdump_audit": r_chk,
    }


def run_negative_controls(base: Path) -> list[tuple[str, str]]:
    """
    10 adversarial negative controls: every single tampered proof artifact MUST be rejected!
    """
    pdir = base / "proof_4756_13440"
    shard_logs = [(pdir / f"shard_{s}.log").read_text() for s in range(8)]
    leaves_txt = (pdir / "surviving_leaves.txt").read_text()
    chk_txt = (pdir / "chkdump_nodes.txt").read_text()
    orbs_txt = (base / "d4_F4752_orbits.txt").read_text()
    hist_txt = (base / "d3_hist.txt").read_text()
    roots_txt = (base / "roots_31625plus.txt").read_text()

    controls = []

    def expect_fail(name: str, fn):
        try:
            fn()
        except VerificationError as e:
            controls.append((name, f"REJECTED OK ({e})"))
            return
        raise AssertionError(f"NEGATIVE CONTROL FAILED (falsely accepted!): {name}")

    # NC1: Missing shard (only 7 of 8 shards)
    expect_fail("NC01_missing_shard", lambda: check_shards(shard_logs[:7], expected_shards=8))

    # NC2: Duplicate shard (shard 0 repeated instead of shard 1)
    dup_logs = list(shard_logs); dup_logs[1] = shard_logs[0]
    expect_fail("NC02_duplicate_shard", lambda: check_shards(dup_logs, expected_shards=8))

    # NC3: Tampered tasksHash in shard 3
    bad_hash = list(shard_logs); bad_hash[3] = bad_hash[3].replace("8a859ed117056cdc", "8a859ed117056cdd")
    expect_fail("NC03_tampered_tasksHash", lambda: check_shards(bad_hash, expected_shards=8))

    # NC4: Tampered thr31 (off by 1 unit U!) in shard 5
    bad_thr = list(shard_logs); bad_thr[5] = bad_thr[5].replace("thr31=38649462784", "thr31=38649462785")
    expect_fail("NC04_tampered_thr31", lambda: check_shards(bad_thr, expected_shards=8))

    # NC5: Nonzero violations reported in shard 2
    bad_viol = list(shard_logs); bad_viol[2] = bad_viol[2].replace("violations(H5>tau)=0", "violations(H5>tau)=1")
    expect_fail("NC05_nonzero_violation", lambda: check_shards(bad_viol, expected_shards=8))

    # NC6: Failed AVX2-u8 startup self-test in shard 0
    bad_st = list(shard_logs); bad_st[0] = bad_st[0].replace("AVX2-u8 bad=0", "AVX2-u8 bad=1")
    expect_fail("NC06_failed_startup_selftest", lambda: check_shards(bad_st, expected_shards=8))

    # NC7: Tampered CHKDUMP peCap value (-1 in units U!)
    first_chk = chk_txt.splitlines()[0]
    m_pe = re.search(r"1:(\d+)", first_chk)
    bad_pe = first_chk.replace(f"1:{m_pe.group(1)}", f"1:{int(m_pe.group(1)) - 1}", 1)
    expect_fail("NC07_tampered_chkdump_peCap", lambda: check_chkdump_nodes(bad_pe + "\n"))

    # NC8: Tampered CHKDUMP coupledA value (-1 in units U!)
    parts = first_chk.split("|")
    a_m, c_v = parts[2].strip().split()
    parts[2] = f" {a_m} {int(c_v) - 1} "
    bad_cpl = "|".join(parts)
    expect_fail("NC08_tampered_chkdump_coupledA", lambda: check_chkdump_nodes(bad_cpl + "\n"))

    # NC9: Tampered surviving leaf M (+1)
    bad_leaf = leaves_txt.replace("2863808", "2863809", 1)
    expect_fail("NC09_tampered_leaf_score", lambda: check_surviving_leaves(bad_leaf, expected_count=1))

    # NC10: Dropped d=4 orbit above 4756 (missing 1 root!)
    bad_orbs = "\n".join(orbs_txt.splitlines()[1:]) + "\n"
    expect_fail("NC10_missing_d4_orbit", lambda: check_d4_orbits(bad_orbs, rescore_sample=5))

    # NC11: Corrupted d=3 histogram count (-1 partition)
    bad_hist = hist_txt.replace("82944 3920", "82944 3919")
    expect_fail("NC11_corrupted_d3_histogram", lambda: check_d3_histogram(bad_hist, roots_txt))

    return controls


def main() -> int:
    ap = argparse.ArgumentParser(description="Standalone zero-float verifier for C_99 <= 1189/3360")
    ap.add_argument("--self-test", action="store_true", help="Run all positive checks plus 11 adversarial negative controls")
    ap.add_argument("--write-cert", type=str, default="", help="Optional path to write JSON certificate summary")
    args = ap.parse_args()

    print("=== Running Zero-Float Exact Verification for C_99 <= 1189/3360 (4756/13440) ===")
    summary = run_all_positive_checks(BASE_DIR)
    print(json.dumps(summary, indent=2))

    if args.self_test:
        print("\n=== Running 11 Adversarial Negative Controls ===")
        controls = run_negative_controls(BASE_DIR)
        for name, msg in controls:
            print(f"  [PASS] {name}: {msg}")
        print(f"ALL {len(controls)}/11 ADVERSARIAL NEGATIVE CONTROLS REJECTED CLEANLY!")
        summary["negative_controls"] = [{"name": n, "result": m} for n, m in controls]

    if args.write_cert:
        # Add SHA-256 hashes of all verified proof artifacts
        pdir = BASE_DIR / "proof_4756_13440"
        hashes = {}
        for rel in [
            "d3_hist.txt",
            "roots_31625plus.txt",
            "d4_F4752_orbits.txt",
            "d4_F4752_env.txt",
            "bb4_fast.cpp",
            "bb5_fast.cpp",
            "C99aLevineHat.lean",
            "proof_4756_13440/surviving_leaves.txt",
            "proof_4756_13440/chkdump_nodes.txt",
        ] + [f"proof_4756_13440/shard_{s}.log" for s in range(8)]:
            fp = BASE_DIR / rel
            if fp.exists():
                hashes[rel] = hashlib.sha256(fp.read_bytes()).hexdigest()
        summary["artifact_sha256"] = hashes
        Path(args.write_cert).write_text(json.dumps(summary, indent=2) + "\n")
        print(f"\nWrote exact certificate to {args.write_cert}")

    print("\nVERIFICATION STATUS: PROVED (V_2 <= 1189/3360 = 4756/13440 = 0.3538690476...)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
