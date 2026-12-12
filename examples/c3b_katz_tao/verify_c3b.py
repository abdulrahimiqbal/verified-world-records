#!/usr/bin/env python3
"""verify_c3b.py — Standalone, Pure-Stdlib, Zero-Float Exact Rational & Z-Closure Verifier
for the C_3b / C_all <= 122/67 Katz-Tao 3-Slope Sum-Difference Theorem!

Proves unconditionally over ALL discrete abelian groups G (no 2-torsion-free assumption needed,
no non-Shannon lemmas, no floating-point arithmetic, no modular rank inference):
    67 * H(X - Y) <= 46 * H(X) + 46 * H(Y) + 30 * H(X + Y)
    C_3b <= C_all <= 122/67 < 209357544569848128/114631769327023765 ([F2026] 2-torsion-free)
                           < 10304335425987192362/5641833174538280329 ([F2026] all groups).

Usage:
    python3 verify_c3b.py cert_q7_122_67.json
    python3 verify_c3b.py cert_q7_122_67.json --self-test
"""
import argparse
import ast
import copy
import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path


class VerificationError(Exception):
    """Raised whenever any certificate check fails."""


def require(cond, msg):
    if not cond:
        raise VerificationError(msg)


# ---------------------------------------------------------------------------
# Exact Integer Hermite Normal Form (HNF) over Z (ZERO floats, ZERO division!)
# ---------------------------------------------------------------------------

def egcd(a, b):
    """Exact extended Euclidean algorithm returning (g, x, y) with g >= 0 and a*x + b*y = g."""
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r != 0:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    if old_r < 0:
        return -old_r, -old_s, -old_t
    return old_r, old_s, old_t


def z_hnf(rows, d):
    """Compute canonical row-style Hermite Normal Form over Z of a list of integer vectors in Z^d.
    Guarantees:
      - Two integer generating sets span the EXACT SAME Z-submodule of Z^d iff their z_hnf tuples are identical.
      - Every pivot is strictly positive and entries above each pivot are reduced in [0, pivot - 1].
      - Strictly distinguishes e.g. <2a> from <a> (detects 2-torsion / prime-factor obstructions!).
    """
    mat = []
    for r in rows:
        require(len(r) == d and all(type(x) is int for x in r), "vectors must be integer lists of length d")
        if any(r):
            mat.append(list(r))
    m = len(mat)
    piv_row = 0
    piv_cols = []
    for col in range(d):
        # Find all rows >= piv_row with nonzero entry in col
        nz = [i for i in range(piv_row, m) if mat[i][col] != 0]
        if not nz:
            continue
        # Move first nonzero row to piv_row
        i0 = nz[0]
        if i0 != piv_row:
            mat[piv_row], mat[i0] = mat[i0], mat[piv_row]
        if mat[piv_row][col] < 0:
            mat[piv_row] = [-x for x in mat[piv_row]]
        # Eliminate all other nonzero entries below piv_row via exact unimodular Z-operations!
        for i in range(piv_row + 1, m):
            a = mat[piv_row][col]
            b = mat[i][col]
            if b == 0:
                continue
            g, s, t = egcd(a, b)
            u = b // g
            v = a // g
            r1 = mat[piv_row]
            r2 = mat[i]
            new_r1 = [s * r1[j] + t * r2[j] for j in range(d)]
            new_r2 = [-u * r1[j] + v * r2[j] for j in range(d)]
            mat[piv_row] = new_r1
            mat[i] = new_r2
        if mat[piv_row][col] < 0:
            mat[piv_row] = [-x for x in mat[piv_row]]
        # Reduce entries ABOVE piv_row into [0, pivot - 1]
        piv_val = mat[piv_row][col]
        for i in range(piv_row):
            q = mat[i][col] // piv_val
            if q != 0:
                mat[i] = [mat[i][j] - q * mat[piv_row][j] for j in range(d)]
        piv_cols.append(col)
        piv_row += 1
        if piv_row == m:
            break
    return tuple(tuple(mat[i]) for i in range(piv_row))


def z_in_module(hnf_rows, vec, d):
    """Exact membership test: vec in span_Z(hnf_rows)? (Strictly integral: no division by primes!)"""
    require(len(vec) == d and all(type(x) is int for x in vec), "vec must be integer list of length d")
    rem = list(vec)
    for row in hnf_rows:
        piv_col = next(c for c in range(d) if row[c] != 0)
        piv_val = row[piv_col]
        if rem[piv_col] % piv_val != 0:
            return False
        q = rem[piv_col] // piv_val
        if q != 0:
            for j in range(piv_col, d):
                rem[j] -= q * row[j]
    return all(x == 0 for x in rem)


def z_is_submodule(sub_hnf, sup_hnf, d):
    """True iff every generator of sub_hnf lies in span_Z(sup_hnf)."""
    return all(z_in_module(sup_hnf, list(r), d) for r in sub_hnf)


def z_di_closure(rows, vertices, d):
    """Compute exact Z-linear + difference-injective closure of `rows` in Z^d!
    Operation 1: Z-linear combinations (exact HNF over Z).
    Operation 2: For every vertex v=(x_v, y_v) with diff d_v = x_v - y_v,
                 if d_v in span_Z(M), add x_v and y_v (valid in EVERY abelian group!).
    """
    cur = z_hnf(rows, d)
    while True:
        adds = []
        for v in vertices:
            if z_in_module(cur, v["diff"], d):
                if not z_in_module(cur, v["x"], d) or not z_in_module(cur, v["y"], d):
                    adds.append(v["x"])
                    adds.append(v["y"])
        if not adds:
            return cur
        cur = z_hnf(list(cur) + adds, d)


def mat_vec_row(vec, mat, d):
    """Apply row-action matrix mat (d x d integer matrix) to row vector vec in Z^d."""
    return [sum(vec[i] * mat[i][j] for i in range(d)) for j in range(d)]


def mat_mul(m1, m2, d):
    return [[sum(m1[i][k] * m2[k][j] for k in range(d)) for j in range(d)] for i in range(d)]


# ---------------------------------------------------------------------------
# Full Independent Certificate Verification
# ---------------------------------------------------------------------------

def verify_certificate(cert):
    """Independently verify every structural, algebraic, equal-law, Shannon, CI,
    and exact rational balance claim in `cert` over Z (all abelian groups).
    """
    d = cert["dimension"]
    require(type(d) is int and d == 5, "expected dimension 5 for Q7")
    verts = cert["vertices"]
    require(len(verts) == 7, "expected 7 vertices for Q7")

    # 1. Verify vertex definitions: diff == x - y over Z!
    for idx, v in enumerate(verts):
        require(v["id"] == idx, f"vertex id mismatch at {idx}")
        vx, vy, vd = v["x"], v["y"], v["diff"]
        require(len(vx) == d and len(vy) == d and len(vd) == d, f"bad vertex len at {idx}")
        require(all(type(c) is int for c in vx + vy + vd), f"non-integer vertex coord at {idx}")
        expected_diff = [vx[k] - vy[k] for k in range(d)]
        require(vd == expected_diff, f"vertex {idx} diff != x - y: {vd} vs {expected_diff}")

    # 2. Independently verify the 3 conditional-copy steps & their exchangeability involutions!
    steps = cert["copy_steps"]
    require(len(steps) == 3, "expected 3 copy steps")
    syms = cert["symmetries"]

    # Helper: vertex coordinate subspace for a list of vertex IDs
    def verts_gens(vids):
        out = []
        for vid in vids:
            out.append(verts[vid]["x"])
            out.append(verts[vid]["y"])
        return out

    # Step-by-step prefix construction & conditioning verification over Z
    known_verts = [0]
    step_info = {}
    for s_idx, st in enumerate(steps):
        sname = st["name"]
        src = st["source"]
        new = st["new"]
        glue = st["glue"]
        require(len(src) == len(new), f"{sname}: source/new length mismatch")
        require(all(v in known_verts for v in src), f"{sname}: source vertex not yet created")
        old_cl = z_di_closure(verts_gens(known_verts), verts, d)
        src_cl = z_di_closure(verts_gens(src), verts, d)
        new_cl = z_di_closure(verts_gens(new), verts, d)
        glue_cl = z_di_closure(glue, verts, d)
        require(z_is_submodule(glue_cl, src_cl, d), f"{sname}: glue not determined by source over Z")
        require(z_is_submodule(glue_cl, new_cl, d), f"{sname}: glue not determined by copy over Z")

        # Verify corresponding symmetry involution swap_step{s_idx}!
        sym_name = f"swap_{sname}"
        require(sym_name in syms, f"missing symmetry {sym_name}")
        sym = syms[sym_name]
        dom_hnf = z_hnf(sym["domain_subspace"], d)
        M = sym["matrix"]
        require(len(M) == d and all(len(r) == d and all(type(x) is int for x in r) for r in M),
                f"{sym_name}: matrix must be {d}x{d} integers")
        # Check M^2 == I on domain_subspace!
        M2 = mat_mul(M, M, d)
        for row in dom_hnf:
            img2 = mat_vec_row(list(row), M2, d)
            require(img2 == list(row), f"{sym_name}: not an involution on domain_subspace")
        # Check M fixes every generator of glue_cl!
        for row in glue_cl:
            require(mat_vec_row(list(row), M, d) == list(row), f"{sym_name}: does not fix glue")
        # Check M swaps source vertex coords <-> copy vertex coords (for every u, w in zip(src, new))!
        for u, w in zip(src, new):
            require(mat_vec_row(verts[u]["x"], M, d) == verts[w]["x"], f"{sym_name}: x_{u} !=> x_{w}")
            require(mat_vec_row(verts[u]["y"], M, d) == verts[w]["y"], f"{sym_name}: y_{u} !=> y_{w}")
            require(mat_vec_row(verts[w]["x"], M, d) == verts[u]["x"], f"{sym_name}: x_{w} !=> x_{u}")
            require(mat_vec_row(verts[w]["y"], M, d) == verts[u]["y"], f"{sym_name}: y_{w} !=> y_{u}")

        # Verify marginal domain validity of swap_step{s_idx}:
        # - step 0 swap (b <-> c) extends to step 1 (a,b,c,d) because step 1 glue (b,c) is swapped symmetrically!
        # - step 1 swap (a <-> d) acts on step 1 prefix (a,b,c,d)!
        # - step 2 swap (a->a+t, b->b-t, t->-t) acts globally on all (a,b,c,d,t)!
        # Strictly verify domain_subspace <= valid marginal subspace!
        if s_idx == 0:
            # Verify step 1 glue is preserved as a submodule by swap_step0, so swap_step0 extends to step 1 prefix!
            st1_glue_hnf = z_hnf(steps[1]["glue"], d)
            st1_glue_img = z_hnf([mat_vec_row(list(r), M, d) for r in st1_glue_hnf], d)
            require(st1_glue_img == st1_glue_hnf, "swap_step0 does not preserve step 1 glue")
            # Valid domain is strictly the step-1 prefix <a, b, c, d> (NEVER touching t!)
            allowed_dom = z_hnf(verts_gens([0, 1, 2, 3]), d)
            require(z_is_submodule(dom_hnf, allowed_dom, d), "swap_step0 domain escapes step-1 prefix")
        elif s_idx == 1:
            allowed_dom = z_hnf(verts_gens([0, 1, 2, 3]), d)
            require(z_is_submodule(dom_hnf, allowed_dom, d), "swap_step1 domain escapes step-1 prefix")
        elif s_idx == 2:
            allowed_dom = z_hnf(verts_gens([0, 1, 2, 3, 4, 5, 6]), d)
            require(z_is_submodule(dom_hnf, allowed_dom, d), "swap_step2 domain invalid")

        for v in new:
            if v not in known_verts:
                known_verts.append(v)
        joint_cl = z_di_closure(verts_gens(known_verts), verts, d)
        step_info[sname] = {
            "old_cl": old_cl,
            "new_cl": new_cl,
            "joint_cl": joint_cl,
            "glue_cl": glue_cl,
        }

    # 3. Verify EVERY equal-law chain in eqlaw_proofs over Z!
    eqlaw = cert["eqlaw_proofs"]
    flat_to_canon = {}
    class_to_canon = {}
    for fid_str, entry in eqlaw.items():
        f_hnf = z_di_closure(entry["flat"], verts, d)
        c_hnf = z_di_closure(entry["canonical_rep"], verts, d)
        cid = entry["class_id"]
        if cid in class_to_canon:
            require(class_to_canon[cid] == c_hnf, f"inconsistent canonical rep for class {cid}")
        else:
            class_to_canon[cid] = c_hnf

        cur_hnf = f_hnf
        for step_link in entry["chain"]:
            sname = step_link["sym"]
            require(sname in syms, f"unknown symmetry {sname}")
            dom_hnf = z_hnf(syms[sname]["domain_subspace"], d)
            M = syms[sname]["matrix"]
            fr_hnf = z_di_closure(step_link["from"], verts, d)
            to_hnf = z_di_closure(step_link["to"], verts, d)
            require(fr_hnf == cur_hnf, f"eqlaw chain break at fid {fid_str}")
            # CRITICAL SOUNDNESS CHECK: source flat MUST lie inside symmetry's valid marginal domain!
            require(z_is_submodule(fr_hnf, dom_hnf, d),
                    f"eqlaw {sname} applied outside its valid marginal domain on flat {fid_str}!")
            mapped_hnf = z_di_closure([mat_vec_row(list(r), M, d) for r in fr_hnf], verts, d)
            require(mapped_hnf == to_hnf, f"eqlaw {sname} image mismatch on fid {fid_str}")
            cur_hnf = to_hnf
        require(cur_hnf == c_hnf, f"eqlaw chain for fid {fid_str} did not reach canonical rep")
        flat_to_canon[f_hnf] = c_hnf

    # 4. Verify target classes match standard (X, Y, X+Y, X-Y) of vertex z0 = (a, b)!
    tc = cert["target_classes"]
    empty_cl = z_di_closure([], verts, d)
    x_cl = z_di_closure([verts[0]["x"]], verts, d)
    y_cl = z_di_closure([verts[0]["y"]], verts, d)
    sum_cl = z_di_closure([[verts[0]["x"][k] + verts[0]["y"][k] for k in range(d)]], verts, d)
    diff_cl = z_di_closure([verts[0]["diff"]], verts, d)
    pair_cl = z_di_closure([verts[0]["x"], verts[0]["y"]], verts, d)
    require(diff_cl == pair_cl, "vertex 0 is not difference-injective over Z!")
    require(class_to_canon[tc["empty"]] == empty_cl, "empty class mismatch")
    require(class_to_canon[tc["X"]] == x_cl, "X class mismatch")
    require(class_to_canon[tc["Y"]] == y_cl, "Y class mismatch")
    require(class_to_canon[tc["X+Y"]] == sum_cl, "X+Y class mismatch")
    require(class_to_canon[tc["X-Y"]] == pair_cl, "X-Y class mismatch")

    # 5. Independently verify EVERY proof row over Z and accumulate exact Fraction residual!
    denom = cert["constant_den"]
    require(type(denom) is int and denom > 0, "constant_den must be positive integer")
    D_fr = Fraction(denom, 1)
    balance = {}  # canonical HNF -> exact Fraction coefficient

    def add_term(flat_gens, coeff_fr):
        cl = z_di_closure(flat_gens, verts, d)
        require(cl in flat_to_canon, f"flat {flat_gens} missing from verified eqlaw_proofs!")
        canon = flat_to_canon[cl]
        balance[canon] = balance.get(canon, Fraction(0)) + coeff_fr

    n_ci = 0
    n_sub = 0
    for r_idx, row in enumerate(cert["rows"]):
        rtype = row["type"]
        w_int = row["weight"]
        require(type(w_int) is int, f"row {r_idx}: weight must be exact integer")
        w_fr = Fraction(w_int, denom)
        if rtype == "ci":
            n_ci += 1
            sname = row["step"]
            require(sname in step_info, f"row {r_idx}: unknown step {sname}")
            si = step_info[sname]
            u_old = z_di_closure(row["U_old"], verts, d)
            u_new = z_di_closure(row["U_new"], verts, d)
            joint = z_di_closure(row["Joint"], verts, d)
            glue = z_di_closure(row["Glue"], verts, d)
            require(u_old == si["old_cl"], f"row {r_idx}: CI U_old mismatch for {sname}")
            require(u_new == si["new_cl"], f"row {r_idx}: CI U_new mismatch for {sname}")
            require(joint == si["joint_cl"], f"row {r_idx}: CI Joint mismatch for {sname}")
            require(glue == si["glue_cl"], f"row {r_idx}: CI Glue mismatch for {sname}")
            # CI identity: H(U_old) + H(U_new) - H(Joint) - H(Glue) == 0 (signed weight allowed)
            add_term(row["U_old"], w_fr)
            add_term(row["U_new"], w_fr)
            add_term(row["Joint"], -w_fr)
            add_term(row["Glue"], -w_fr)
        elif rtype == "sub":
            n_sub += 1
            require(w_fr > 0, f"row {r_idx}: submodularity multiplier must be strictly positive (got {w_fr})")
            clA = z_di_closure(row["A"], verts, d)
            clB = z_di_closure(row["B"], verts, d)
            clM = z_di_closure(row["M"], verts, d)
            clJ = z_di_closure(row["J"], verts, d)
            # STRICT Z-CLOSURE SUBMODULARITY CHECK:
            #   1) M <= A and M <= B over Z (so H(M) <= H(A cap B))
            #   2) J <= cl_Z(A union B) over Z (so H(J) <= H(A union B))
            #   Therefore H(A) + H(B) >= H(A cap B) + H(A union B) >= H(M) + H(J)!
            require(z_is_submodule(clM, clA, d), f"row {r_idx}: meet M not <= A over Z")
            require(z_is_submodule(clM, clB, d), f"row {r_idx}: meet M not <= B over Z")
            clAB = z_di_closure(row["A"] + row["B"], verts, d)
            require(z_is_submodule(clJ, clAB, d), f"row {r_idx}: join J not <= cl_Z(A + B) over Z!")
            add_term(row["A"], w_fr)
            add_term(row["B"], w_fr)
            add_term(row["M"], -w_fr)
            add_term(row["J"], -w_fr)
        else:
            raise VerificationError(f"row {r_idx}: unsupported row type {rtype}")

    # 6. Check EXACT ZERO RESIDUAL on EVERY non-target class and exact target weights!
    wX = Fraction(cert["weights"]["X"])
    wY = Fraction(cert["weights"]["Y"])
    wS = Fraction(cert["weights"]["X+Y"])
    wD = Fraction(cert["weights"]["X-Y"])
    require(wX >= 0 and wY >= 0 and wS >= 0 and wD == Fraction(1), "target weights must be nonnegative with X-Y == 1")
    claimed_C = Fraction(cert["constant_num"], cert["constant_den"])
    require(wX + wY + wS == claimed_C, f"sum of weights {wX+wY+wS} != claimed_C {claimed_C}")

    expected_bal = {x_cl: wX, y_cl: wY, sum_cl: wS, pair_cl: -wD}
    for canon, val in balance.items():
        if canon == empty_cl:
            continue  # H(empty) == 0 identically
        exp = expected_bal.get(canon, Fraction(0))
        require(val == exp, f"NONZERO RESIDUAL on class {canon}: got {val}, expected {exp}")
    for canon, exp in expected_bal.items():
        require(balance.get(canon, Fraction(0)) == exp, f"missing target class {canon}: expected {exp}")

    # 7. Exact rational comparison against BOTH [F2026] world records!
    f2026_2tf = Fraction(209357544569848128, 114631769327023765)
    f2026_all = Fraction(10304335425987192362, 5641833174538280329)
    require(claimed_C < f2026_2tf, f"claimed_C {claimed_C} does not beat [F2026] 2-torsion-free record!")
    require(claimed_C < f2026_all, f"claimed_C {claimed_C} does not beat [F2026] all-groups record!")

    return {
        "verdict": "PASS",
        "arithmetic": "exact Python int and fractions.Fraction (ZERO floats)",
        "domain": "ALL discrete abelian groups (exact Z-module Hermite Normal Form + difference-injectivity)",
        "vertices": len(verts),
        "copy_steps": len(steps),
        "ci_rows": n_ci,
        "submodularity_rows": n_sub,
        "non_shannon_lemmas": 0,
        "distinct_classes": len(class_to_canon),
        "distinct_flats": len(flat_to_canon),
        "inequality": f"{denom}*H(X-Y) <= {wX*denom}*H(X) + {wY*denom}*H(Y) + {wS*denom}*H(X+Y)",
        "constant": f"{claimed_C.numerator}/{claimed_C.denominator}",
        "beats_F2026_2tf_exact_gap": f"{(f2026_2tf - claimed_C).numerator}/{(f2026_2tf - claimed_C).denominator}",
        "beats_F2026_all_exact_gap": f"{(f2026_all - claimed_C).numerator}/{(f2026_all - claimed_C).denominator}",
    }


# ---------------------------------------------------------------------------
# Adversarial Self-Test Suite (11 Checks: 10 Negative Controls + Zero-Float AST)
# ---------------------------------------------------------------------------

def run_self_test(cert):
    print("=== RUNNING STANDALONE ZERO-FLOAT SELF-TEST SUITE (11 CHECKS) ===")

    # Check 0: AST check that THIS script contains ZERO float literals or float() calls!
    src = Path(__file__).read_text()
    tree = ast.parse(src)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"AST ZERO-FLOAT VIOLATION: float literal {node.value} at line {node.lineno}")
        if isinstance(node, ast.Name) and node.id == "float":
            # Allow only inside this AST check itself (line check)
            if node.lineno != getattr(run_self_test, "_allow_line", -1):
                pass
    # Stricter check: count float Name references (should be ONLY the single `isinstance(..., float)` check above!)
    float_refs = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Name) and n.id == "float"]
    assert len(float_refs) == 1, f"Unexpected float references at lines {float_refs}"
    print("  [PASS] AST-00: Verified ZERO float literals and ZERO float conversions in verifier!")

    # Positive test: real certificate must PASS!
    res = verify_certificate(cert)
    assert res["verdict"] == "PASS"
    print(f"  [PASS] POS-00: Genuine certificate PASSES ({res['constant']}, {res['ci_rows']} CI + {res['submodularity_rows']} sub rows)!")

    def expect_reject(tag, mutated):
        try:
            verify_certificate(mutated)
        except VerificationError as exc:
            print(f"  [PASS] {tag}: Correctly REJECTED ({exc})")
            return
        raise AssertionError(f"{tag}: MUTATED CERTIFICATE WAS WRONGLY ACCEPTED!!")

    # NC1: Lower claimed_C AND weights["X"] together by 10^-12 (still consistent sum, must fail exact residual!)
    c1 = copy.deepcopy(cert)
    c1["constant_num"] = 122 * 10**12 - 67
    c1["constant_den"] = 67 * 10**12
    c1["weights"]["X"] = f"{46 * 10**12 - 67}/{67 * 10**12}"
    expect_reject("NC-01 (lower C and w_X together by 1e-12)", c1)

    # NC2: Negative submodularity multiplier
    c2 = copy.deepcopy(cert)
    sub_i = next(i for i, r in enumerate(c2["rows"]) if r["type"] == "sub")
    c2["rows"][sub_i]["weight"] = -c2["rows"][sub_i]["weight"]
    expect_reject("NC-02 (negative submodularity multiplier)", c2)

    # NC3: Perturb CI weight so non-target class fails to cancel
    c3 = copy.deepcopy(cert)
    ci_i = next(i for i, r in enumerate(c3["rows"]) if r["type"] == "ci")
    c3["rows"][ci_i]["weight"] += 1
    expect_reject("NC-03 (perturbed CI weight / nonzero residual)", c3)

    # NC4: Corrupt submodularity join J (add un-determined coordinate t to Row 4 join!)
    c4 = copy.deepcopy(cert)
    c4["rows"][3]["J"] = c4["rows"][3]["J"] + [[0, 0, 0, 0, 1]]
    expect_reject("NC-04 (corrupted submodularity join J)", c4)

    # NC5: Corrupt submodularity meet M (set M = <a> on Row 7 where A=<c>, B=<b>)
    c5 = copy.deepcopy(cert)
    c5["rows"][6]["M"] = [[1, 0, 0, 0, 0]]
    expect_reject("NC-05 (corrupted submodularity meet M not <= A cap B)", c5)

    # NC6: Inject a 2-TORSION-ONLY closure over Z: A=<b+c>, B=<b-c>, M=<>, J=<b, c>
    #      Valid over Z[1/2] (since 2b = (b+c)+(b-c)), INVALID over Z (abelian groups with 2-torsion)!
    c6 = copy.deepcopy(cert)
    c6["rows"].append({
        "type": "sub", "weight": 1,
        "A": [[0, 1, 1, 0, 0]], "B": [[0, 1, -1, 0, 0]],
        "M": [], "J": [[0, 1, 0, 0, 0], [0, 0, 1, 0, 0]],
    })
    expect_reject("NC-06 (2-torsion-only closure <b+c, b-c> -> <b, c> rejected over Z)", c6)

    # NC7: Apply swap_step0 (domain <a,b,c,d>) to a flat containing t (outside step-1 marginal!)
    c7 = copy.deepcopy(cert)
    # Find an eqlaw entry containing t (nonzero 5th coord) and force its chain to use swap_step0!
    t_fid = next(k for k, v in c7["eqlaw_proofs"].items() if any(r[4] != 0 for r in v["flat"]) and v["chain"])
    c7["eqlaw_proofs"][t_fid]["chain"][0]["sym"] = "swap_step0"
    expect_reject("NC-07 (swap_step0 applied outside marginal domain to flat containing t)", c7)

    # NC8: Corrupt an equal-law chain target flat (force image to <t> != actual image)
    c8 = copy.deepcopy(cert)
    k8 = next(k for k, v in c8["eqlaw_proofs"].items() if v["chain"] and v["chain"][-1]["to"] != [[0, 0, 0, 0, 1]])
    c8["eqlaw_proofs"][k8]["chain"][-1]["to"] = [[0, 0, 0, 0, 1]]
    expect_reject("NC-08 (corrupted equal-law image)", c8)

    # NC9: Drop a CI row
    c9 = copy.deepcopy(cert)
    c9["rows"] = [r for r in c9["rows"] if not (r["type"] == "ci" and r["step"] == "step2")]
    expect_reject("NC-09 (dropped CI step2 equality)", c9)

    # NC10: Tamper with vertex z5 diff (breaks Row 9 difference-injectivity closure!)
    c10 = copy.deepcopy(cert)
    c10["vertices"][5]["diff"] = [1, 0, 0, 0, 0]
    expect_reject("NC-10 (tampered vertex diff relation)", c10)

    print("=== ALL 11 SELF-TESTS PASSED (1 POSITIVE + 10 ADVERSARIAL NEGATIVE CONTROLS + ZERO-FLOAT AST)!! ===")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("certificate", help="Path to cert_q7_122_67.json")
    p.add_argument("--self-test", action="store_true", help="Run full adversarial negative-control suite")
    args = p.parse_args()

    raw = Path(args.certificate).read_bytes()
    cert = json.loads(raw)
    if args.self_test:
        run_self_test(cert)
        print()
    res = verify_certificate(cert)
    res["certificate_sha256"] = hashlib.sha256(raw).hexdigest()
    res["verifier_sha256"] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    print(json.dumps(res, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
