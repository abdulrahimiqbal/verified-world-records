# Improved Upper Bound $C_{99} \le \frac{1189}{3360} \approx 0.35386905$ for Levine's Two-Player Hat Game

Exact integer branch-and-bound proof, pure-Python-stdlib zero-float verifier, and standalone zero-Mathlib Lean 4.36.0 formalization improving the upper bound on Levine's two-player hat game constant $C_{99} = V_2$:

$$C_{99} \;\le\; \max_P H_5(P) \;\le\; \frac{1189}{3360} = \frac{4756}{13440} = 0.353869047619\ldots$$

- **Improvement over `[Song2026]`** ($\frac{17}{48} = \frac{4760}{13440} \approx 0.35416667$): $-\frac{1}{3360} \approx -0.0002976$ (closes **27.2%** of the remaining gap to the best known $d = 5$ partition $1401/3968$, and **exact two-thirds** $\frac{104}{156} = \frac{2}{3}$ of the gap from the refereed bound $\frac{81}{224}$ to the conjectured $\frac{7}{20}$).
- **Exact $d = 4$ spectrum above $4752/13440$**: `bb4_fast.cpp` enumerates all **2,114 orbits / 277,208,736 labelled partitions** above $4752/13440$ (yielding 903 exact root orbits above $4756/13440$ and a 4-unit margin for every off-list hyperplane), matching all 291 orbits above $4760/13440$ from `[Song2026]` with 346× fewer nodes.
- **Exact $d = 5$ search**: `bb5_fast.cpp` visits `4,976,101,119` nodes across all `94,024` depth-3 tasks (8 shards, identical `tasksHash = 8a859ed117056cdc`, `0` violations, `0` consistency failures) in `123.7s` wall-clock on 128 cloud vCPUs (total Modal budget: `\$0.33`), with sole surviving complete partition $H_5 = \frac{44{,}747}{126{,}976} \approx 0.35240518 < \frac{1189}{3360}$.

## Contents

- [`PROOF.md`](PROOF.md): Full mathematical & algorithmic proof, $d = 4$ spectrum, and cross-check audit summary.
- [`C99aLevineHat.lean`](C99aLevineHat.lean): Standalone zero-Mathlib (`Init`-only) Lean 4.36.0 formalization of the referee upper bound (`referee_upper_bound`), hyperplane averaging (`averaging_inequality`), partial-exact/coupled bounds, `uint8` overflow safety, and exact integer comparisons (`-DwarningAsError=true` exit `0`, zero `sorry`, zero `native_decide`, axioms `[propext, Quot.sound]` only).
- [`verify_c99a.py`](verify_c99a.py): Pure Python 3 stdlib zero-float verifier (`--self-test` checks `2,560` exact internal `CHKDUMP` node bounds, the sole surviving leaf, `2,114` $d = 4$ orbits, the $d = 3$ Bell(14) histogram, all 8 shards, and **11/11 adversarial negative controls**).
- [`certificate_c99a_1189_3360.json`](certificate_c99a_1189_3360.json): Exact-integer summary certificate and digests.
- `bb4_fast.cpp`, `bb5_fast.cpp`, `build_h5ls.cpp`, `expand4_par.cpp`, `orbit4_par.cpp`, `rootclass_par.cpp`: Complete exact-integer C++20/AVX2 engines.
- `d3_hist.txt`, `roots_31625plus.txt`, `d4_F4752_orbits.txt`, `d4_F4752_env.txt`, `proof_4756_13440/*`: Complete catalogs, 8 shard logs, `chkdump_nodes.txt`, `surviving_leaves.txt`, and `crosscheck_report.json`.
- [`SHA256SUMS.txt`](SHA256SUMS.txt): SHA-256 digests.

## Quick Verification

```bash
python3 verify_c99a.py --self-test
lean -DwarningAsError=true C99aLevineHat.lean
```

## Author & Attribution

Authored by Rahim Iqbal (`@abdulrahimiqbal`), prepared with AI assistance (Antigravity / Gemini) for algorithm design, C++20/AVX2 engine implementation, exact-integer auditing, and standalone Lean 4.36.0 formalization; all proofs, verifiers, and builds were independently audited and verified by the author.
