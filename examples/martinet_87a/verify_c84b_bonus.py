#!/usr/bin/env python3
"""
Bonus verification: plugging our new unconditional Martinet constant upper bound
  rd(K_H) = 770.6431553972485... < 770.643156
(on the EXACT same degree-12 totally real field K_H / polynomial F_HMR!)
into the 80-digit outward-rounded Tsfasman-Vladut + K_cosh + 4-fold B-spline
real sum-product verifier from `examples/sum_product_c84b/verify_c84b.py`.

Proves unconditionally:
  C_{84b} <= 1.945724277051 < 1.94573 = 194573 / 100000  (saving c >= 0.054275722949),
strictly improving our merged PR #619 record C_{84b} <= 1.94828 (c >= 0.05172355)
by 0.0025557 (+4.93% larger saving!).
"""

import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "sum_product_c84b"))
import verify_c84b as vc


def main():
    vc.RD_UPPER_FRAC = Fraction(770643156, 1000000)  # certified by verify_c87a.py & C87aMartinet.lean
    target = Fraction(194573, 100000)  # 1.94573
    res = vc.verify_c84b(
        b_frac=Fraction(3, 50),        # b = 0.060
        eta_frac=Fraction(1, 3000),    # B-spline smoothing eta = 1/3000
        target_frac=target,
        verbose=True,
    )
    assert res["exp_hi"] < 1.94573
    print(f"\nBONUS C_84b IMPROVEMENT CONFIRMED: {res['exp_hi']:.12f} < 1.94573 (beats PR #619 1.94828 by {1.94828 - float(res['exp_hi']):.6f})")


if __name__ == "__main__":
    main()
