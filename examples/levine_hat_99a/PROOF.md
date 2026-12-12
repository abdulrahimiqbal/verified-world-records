# New Upper Bound for Levine's Two-Player Hat Game (`99a`): $C_{99} \le \dfrac{1189}{3360}$

## Main Result

We establish the strict new upper bound on Levine's two-player hat game constant $C_{99} = V_2$:

$$
C_{99} \le \max_{P} H_5(P) \le \frac{1189}{3360} = \frac{4756}{13440} = 0.3538690476\ldots
$$

improving the previous record $\frac{17}{48} = \frac{4760}{13440} = 0.3541666667\ldots$ (`[Song2026]`) by $\frac{4}{13440} = \frac{1}{3360} \approx 2.976 \times 10^{-4}$.

| Bound | Decimal | Gap closed (`81/224` → `7/20`) | Reference |
| --- | ---: | ---: | --- |
| $3/8$ | $0.375000000$ | — | `[KY2014]`, `[BFGKRTVY2021]` |
| $81/224 = 4860/13440$ | $0.361607143$ | $0.00\%$ | `[BFGKRTVY2021]` ($d = 3$ exact) |
| $57/160 = 4788/13440$ | $0.356250000$ | $46.15\%$ | `[Song2026]` ($d = 4$ exact), `[Rug2026]` |
| $2383/6720 = 4766/13440$ | $0.354613095$ | $60.26\%$ | `[Song2026]` v1 ($d = 5$ hyperplane caps) |
| $17/48 = 4760/13440$ | $0.354166667$ | $64.10\%$ | `[Song2026]` v2 ($d = 5$ coupled, floor $4760$) |
| **$1189/3360 = 4756/13440$** | **$0.353869048$** | **$66.67\% = \mathbf{2/3}$** | **This work** ($d = 5$ coupled, floor $4752$, exact integer B&B + Lean 4 reduction) |
| $7/20 = 4704/13440$ | $0.350000000$ | $100.00\%$ | Conjectured exact value (`[KY2014]`, `[BFGKRTVY2021]`) |

Our bound closes **exactly two-thirds** ($104/156 = 2/3$) of the gap between the refereed $d = 3$ bound $81/224$ and the conjectured exact value $7/20$, and removes $27.2\%$ of the remaining gap between `[Song2026]` ($4760/13440$) and the best known $d = 5$ partition ($1401/3968 \approx 4745.32/13440$).

---

## Proof Architecture

Every inequality in the proof chain is strictly exact integer/rational arithmetic (zero floating-point pruning) and is backed by both a **zero-Mathlib Lean 4.36.0 formalization** (`C99aLevineHat.lean`) and an **independent pure-Python-stdlib zero-float verifier** (`verify_c99a.py --self-test`).

### 1. Formalized Mathematical Reduction (`C99aLevineHat.lean`)

Verified with `lean -DwarningAsError=true` (Lean 4.36.0, zero Mathlib, zero `sorry`, zero `native_decide`):

1. **Balanced Affine Hyperplane Lemma (`balanced_affine`) & Uniform Coupling (`coupling_uniform`):** For every $d \ge 1$, every nonzero $a \in \mathbb{F}_2^d$, and every $b \in \mathbb{F}_2$, the affine cover $x \mapsto a \cdot x \oplus b$ takes value $1$ on exactly $2^{d-1}$ points of $\mathbb{F}_2^d$, so evaluating $(a, b)$ on $h$ i.i.d. uniform rows $R \in (\mathbb{F}_2^d)^h$ induces the exact uniform distribution on $\{0, 1\}^h$.
2. **Matrix-Hint / Common-Row Referee Reduction (`referee_upper_bound`, Lemma 1):** For all stack heights $h \ge 1$, all dimensions $d \ge 1$, and all player strategies $f, g : \{0, 1\}^h \to \mathrm{Fin}\,h$, if every partition $P$ of the $m_d = 2(2^d - 1)$ non-constant affine labels satisfies $H_d(P) \le p / q$, then $V_2(h; f, g) \le p / q$.
3. **Subspace / Hyperplane / Frame Averaging (`averaging_inequality`, Lemma 2):** Whenever $\sum_{T \in \mathcal{G}} c_T(x) = \mathrm{inc} \cdot c_{\mathrm{all}}(x)$ pointwise (e.g., $\mathrm{inc} = 15$ across the $31$ hyperplanes of $\mathbb{F}_2^5$, formally checked by `d5_hyperplane_incidence`), $\mathrm{inc} \cdot \mathbb{E}\max_x c_{\mathrm{all}} \le \sum_{T} \mathbb{E}\max_x c_T$.
4. **Partial-Exact Residuals & Disjoint Coupling (`single_label_residual`, `comp_pair_residual`, `sumBVec_or_two_bits`, `disjoint_multigroup_bound`):** Adding an unplaced single label increases $\mathbb{E}\max_x$ by at most $1/2$; adding an unplaced complementary pair $(a, 0), (a, 1)$ increases $\mathbb{E}\max_x$ by at most $3/4$ regardless of block assignment.
5. **Pair-Table Algebraic Identities (`pair_table_one_left`, `pair_table_one_right`, `pair_table_both`):** Exact inclusion-exclusion formulas enabling 2-step lookahead without floating-point arithmetic.
6. **Exact $d = 5$ Incidence, Overflow Safety & Rational Arithmetic (`d5_hyperplane_incidence`, `d5_hyperplane_cover_count`, `uint8_coupled_no_overflow`, `thr31_exact_integer`, `sole_survivor_below_bound`, `new_bound_beats_song2026`):** Formal kernel-checked (`decide`) proofs that every hyperplane covers every point with $15$ labels (so any coupled group of $\le 16$ hyperplanes has max count $\le 240 < 256$, guaranteeing zero `uint8_t` overflow), that `thr31 = 38,649,462,784` is exact with zero remainder in units $U = 1/(2^{25}\cdot 105)$, and that the sole surviving complete partition $H_5 = 44747/126976 < 1189/3360$.

### 2. Exhaustive $d = 3$ Table (`local3b` + `rootclass_par`)

- All $\mathrm{Bell}(14) = 190{,}899{,}322$ partitions of the $14$ labels of $AG(3, 2)$ scored exactly in integer units $N = 2^{14}\cdot 14 F_W$ (verified byte-for-byte identical to `[Song2026]`'s `hist.txt`; max $N = 82944 = 81/224 \cdot 14 \cdot 2^{14}$, count $3{,}920$).
- All $1{,}659{,}744$ partitions with $N \ge 80960$ ($316.25/896$) classified into $720$ exact orbits under $G_3 = \mathrm{AGL}(3,2) \times C_2$ (order $2{,}688$), with $0$ invariance violations and exact orbit-size sums at every level.

### 3. Complete $d = 4$ Enumeration Above Floor $4752/13440 = 99/280$ (`bb4_fast` + `orbit4_par` + `build_h5ls`)

To break below `17/48 = 4760/13440`, we push the $d = 4$ enumeration **four full units below `4756`** (down to floor $F = 4752/13440$, frame-loss threshold $L = 4860 - 4752 = 108$). Every non-root hyperplane in $d = 5$ that drops off the $d = 4$ level list therefore loses at least $4$ full units **below** our target $\tau = 4756/13440$, eliminating the floor-saturation bottleneck that forced `[Song2026]`'s $7.15 \times 10^{10}$-node search.

Our accelerated exact $d = 4$ enumerator (`bb4_fast.cpp`) adds AVX2 16-point partial-exact pair tables with 2-step lookahead and coupled-frame bounds directly to the $d = 4$ branch-and-bound:
- **Calibration cross-check at $F = 4760/13440$:** Finished in $13.77\text{ s}$ (16 threads, $1.11 \times 10^9$ nodes vs. `[Song2026]`'s $3.85 \times 10^{11}$ nodes) and recovered **all $291$ orbits and $23{,}848{,}160$ labelled partitions**, matching `[Song2026]`'s `orb_S104.txt` with $100\%$ exact agreement.
- **Full enumeration above $F = 4752/13440$ ($L = 108$, $585$ $d = 3$ root orbits $\ge 317/896$):** Finished in $36.99\text{ s}$ ($2.79 \times 10^9$ nodes, $24{,}039$ leaves) and discovered the complete $d = 4$ spectrum above $4752/13440$ (**$2{,}114$ orbits**, **$277{,}208{,}736$ labelled partitions**, $13$ exact score levels):

| $H_4 \times 13440$ | Exact Rational $H_4$ | Orbits ($G_4$) | Labelled Partitions | Cumulative Labelled |
| ---: | --- | ---: | ---: | ---: |
| $4788.000$ | $57/160$ | $11$ | $250{,}880$ | $250{,}880$ |
| $4781.000$ | $683/1920$ | $48$ | $1{,}320{,}480$ | $1{,}571{,}360$ |
| $4774.000$ | $341/960$ | $57$ | $2{,}856{,}000$ | $4{,}427{,}360$ |
| $4770.500$ | $1363/3840$ | $15$ | $1{,}854{,}720$ | $6{,}282{,}080$ |
| $4768.750$ | $545/1536$ | $13$ | $2{,}419{,}200$ | $8{,}701{,}280$ |
| $4767.875$ | $5449/15360$ | $11$ | $685{,}440$ | $9{,}386{,}720$ |
| $4767.000$ | $227/640$ | $69$ | $8{,}534{,}400$ | $17{,}921{,}120$ |
| $4765.250$ | $2723/7680$ | $34$ | $2{,}499{,}840$ | $20{,}420{,}960$ |
| $4763.500$ | $1361/3840$ | $33$ | $3{,}427{,}200$ | $23{,}848{,}160$ |
| $4760.000$ | $17/48$ | $480$ | $43{,}320{,}256$ | $67{,}168{,}416$ |
| $4756.500$ | $1359/3840$ | $132$ | $25{,}643{,}520$ | $92{,}811{,}936$ |
| $4754.750$ | $2717/7680$ | $1$ | $80{,}640$ | $92{,}892{,}576$ |
| $4753.000$ | $679/1920$ | $1{,}210$ | $184{,}316{,}160$ | $277{,}208{,}736$ |

- Exactly **$903$ orbits** satisfy $H_4 > 4756/13440$ (all orbits $\ge 4756.5/13440$), forming the complete set of $d = 5$ root hyperplanes for $\tau = 4756/13440 = 1189/3360$.
- All $277{,}208{,}736$ labelled partitions above $4752/13440$ were expanded under $G_4$ (order $645{,}120$), verified against stabilizer-based orbit sizes, and sorted into `H5LS_F4752.bin` ($4.4\text{ GiB}$, strict global sort with zero duplicates).

### 4. Exhaustive 8-Shard $d = 5$ Branch-and-Bound at $\tau = 1189/3360$ (`bb5_fast`)

`bb5_fast.cpp` searches all completions of all $903$ root orbits with $H_4 > 1189/3360$ using:
1. Exact integer units $U = 1/(2^{25}\cdot 105)$, exact threshold `thr31 = 38,649,462,784`.
2. Frame prefix-max bounds (140 non-root frames), exact $d = 4$ envelope $g^*(s)$ ($L = 108$, floor $4752/13440$), and interval-narrowing RMQ level caps over all $277{,}208{,}736$ labelled $d = 4$ partitions above $4752/13440$.
3. Exact partial-exact hyperplane caps with pair-table acceleration (`pairEval16`), exact coupled-group bounds (root $+ A$, using formally overflow-safe single-register $32\times\text{uint8}$ AVX2 when $|A| \le 15$ and `uint16` AVX2 otherwise, with candidate ordering by new blocks and unplaced count), and direct full-space bounds from label $51$.
4. Exact 32-element kernel symmetry breaking and lifted-root-stabilizer lex-leader symmetry breaking to depth $12$ (`DSYM = 12`).

Executed across **8 strided shards × 16 Modal vCPUs = 128 vCPUs** (`123.7 s` wall-clock, `10,212.9 vCPU-s`, `$0.15064`):
- Every shard independently generated the identical `94,024` depth-3 tasks (`tasksHash = 8a859ed117056cdc`, `11,753` tasks per shard, covering `{0, ..., 94023}` disjointly and completely).
- Total search tree: **`4,976,101,119` nodes** (`255,624,021` exact hyperplane evaluations), **`0` violations** ($H_5 > 1189/3360$), **`0` consistency failures**, and **`0` startup self-test mismatches** across all 8 shards.
- **Sole surviving complete partition** (Shard 4): $K = 17$ blocks, $M = 2{,}863{,}808$, exact score:
  $$H_5 = \frac{2{,}863{,}808}{62 \cdot 2^{17}} = \frac{44{,}747}{126{,}976} \approx 0.352405179 < \frac{1189}{3360} \approx 0.353869048.$$

### 5. Independent Zero-Trust Audits

1. **Lean 4.36.0 (`C99aLevineHat.lean`):** `lean -DwarningAsError=true C99aLevineHat.lean` exits `0` (zero Mathlib, zero `sorry`, zero `native_decide`).
2. **Standalone Pure-Python Zero-Float Verifier (`verify_c99a.py --self-test`):**
   - Exact `int`/`Fraction` recomputation of all $80$ dumped internal `CHKDUMP` nodes ($2{,}560$ exact integer bound comparisons covering `coupledA`, `directS`, and all $30$ `peCap` values per node): **$0$ mismatches**.
   - Exact `Fraction` Gray-code rescoring of the sole surviving leaf ($44747/126976$) and all $31$ of its hyperplanes: **$0$ mismatches**.
   - Exact `Fraction` rescoring of $45$ stratified $d = 4$ orbits across all $13$ levels + $100\%$ exact match of all $291$ orbits $> 4760$ against `[Song2026]`'s `orb_S104.txt`: **$0$ mismatches**.
   - Exact $d = 3$ histogram sum $= \mathrm{Bell}(14) = 190{,}899{,}322$ + exact match against `[Song2026]`: **$0$ mismatches**.
   - Complete 8-shard coverage, `tasksHash`, `thr31`, self-test, and zero-violation audit: **PASS**.
   - **11/11 adversarial negative controls** (missing shard, duplicate shard, tampered `tasksHash`, tampered `thr31`, nonzero violation, failed startup self-test, tampered `peCap`, tampered `coupledA`, tampered leaf score, missing $d = 4$ orbit, corrupted $d = 3$ histogram): **ALL 11 REJECTED CLEANLY**.
3. **Path-Replay & Alternative-Configuration Soundness Audits (`proof_4756_13440/crosscheck_report.json`):**
   - All $3{,}190$ full partitions from `[Song2026]` (`105,270` node checks with randomized garbage in unplaced slots) replayed through `bb5_fast` v2 (`u8` AVX2 + `buildFitA` + sorted greedy) with `H5LS_F4752.bin`: **$0$ cap/S violations, $0$ Seff violations**.
   - Full $d = 4$ cross-check of `bb4_fast` WITH vs. WITHOUT `PE + coupled` pruning at $F_M = 4780$ ($L = 80$, all tasks): identical $367/367$ surviving partitions (`EXACT_MATCH = True`, $21.4\times$ node reduction), plus tasks $100000\text{--}100050$ at $F_M = 4752$ (`EXACT_MATCH = True`).
   - Alternative `bb5_fast` v2 configuration (`USEEVENGRP=1 USEPE2=1 NOFILTER=1`) on tasks $0\text{--}200$ at $4756/13440$: identical `94,024` tasks, identical `tasksHash = 8a859ed117056cdc`, $0$ violations, $0$ consistency failures.

### 6. Modal Compute Budget Accounting (`budget.json`)

- **Total Modal CPU usage (all runs incl. exploration, builds, calibration, 8-shard proof, and cross-checks):** `21,920.9 vCPU-seconds`
- **Total Modal spend:** **`$0.33241`** (strictly within the `$0.45` stop and `$0.50` hard cap; the final 8-shard 128-vCPU proof itself cost `$0.15064` in `123.7 s` wall-clock time).

---

## Artifacts

- `C99aLevineHat.lean` — Zero-Mathlib Lean 4.36.0 formalization of Lemmas 1–3, pair-table identities, $d = 5$ incidence, uint8 safety, and exact rational bounds.
- `verify_c99a.py` — Standalone pure-Python-stdlib zero-float verifier with `--self-test` (11 negative controls).
- `certificate_c99a_1189_3360.json` — Compact machine-readable exact-integer certificate with SHA-256 hashes of all verified proof artifacts.
- `bb4_fast.cpp`, `bb5_fast.cpp`, `orbit4_par.cpp`, `build_h5ls.cpp`, `rootclass_par.cpp` — Complete exact C++20/AVX2 engines.
- `d3_hist.txt`, `roots_31625plus.txt`, `d4_F4752_orbits.txt`, `d4_F4752_env.txt` — Complete $d = 3$ and $d = 4$ catalogs.
- `proof_4756_13440/shard_0.log .. shard_7.log`, `surviving_leaves.txt`, `chkdump_nodes.txt` — Complete 8-shard proof logs, surviving leaf, and 80 exact internal audit dumps.
- `budget.json` — Complete Modal compute & cost ledger.
