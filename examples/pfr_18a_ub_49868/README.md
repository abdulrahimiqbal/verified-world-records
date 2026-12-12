# Marton's Conjecture / PFR Upper Bound: $C_{18} \le \frac{4986800651}{1000000000} = 4.986800651^*$

Standalone zero-Mathlib Lean 4.36.0 formalization and pure-stdlib exact rational certificate proving:

- **Covering exponent ($C_{18}$):** $C_{18} \le \frac{4986800651}{1000000000} = 4.986800651$ (unrounded exact certificate fraction `4.986800650446859...`, **`6.90×` deeper below `5`** than `[U2026]`'s `4.998086352*`, and strictly improving our earlier `4.9923162*` by `-0.00551555`)
- **Universal KL exponent:** $c_{\mathrm{KL}} \le \frac{3986800651}{1000000000} = 3.986800651$

Uses **100% native `[U2026]` `r5_cert.py` row semantics** (`207` exact identities: `112 klbranch` at `B = 1993/500 = 3.986` + `95 klstep` descending directly from elementary `b_0 = 16`, `74,459` strictly positive exact integer multipliers, ZERO common bootstrap, ZERO `general`/`klplus`/`tmix` rows, max bit-width `77 < 256`).

## Contents

- [`PROOF.md`](PROOF.md): Full mathematical derivation of the 5 structural upgrades, exact-Jacobian Newton + $M$-matrix KL fixed point, `tri_mix` identity, and barrier checks.
- [`C18aPFRUpper.lean`](C18aPFRUpper.lean): Standalone zero-Mathlib (`Init`-only) Lean 4.36.0 proof (`-DwarningAsError=true` exit `0`, zero `sorry`, zero `native_decide`, axioms `[propext, Quot.sound]` only — not even `Classical.choice`).
- [`c18a_cert.json.gz`](c18a_cert.json.gz): Gzipped exact rational certificate (`26.5 MiB` compressed / `69 MiB` raw JSON; `207` identities, `74,459` positive exact integer multipliers).
- [`verify_c18a_ub.py`](verify_c18a_ub.py): Standalone pure-Python-stdlib zero-float verifier (`--self-test` verifies all 207 identities to exact zero residual and rejects **14/14 adversarial negative controls**).
- [`SHA256SUMS.txt`](SHA256SUMS.txt): SHA-256 digests.

## Quick Verification

```bash
python3 verify_c18a_ub.py --data c18a_cert.json.gz --self-test --quiet
lean -DwarningAsError=true C18aPFRUpper.lean
```

## Author & Attribution

Authored by Rahim Iqbal (`@abdulrahimiqbal`), prepared with AI assistance (Antigravity / Gemini) for optimization, parallel FLINT rational extraction, verifier construction, and standalone Lean 4.36.0 formalization; all identities, axioms, and builds were independently audited and verified by the author.
