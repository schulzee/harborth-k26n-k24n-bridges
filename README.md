# Complete Unconditional Woodall Horizon for $K_{2,6,1\ldots 10}$, Zero-Gap All-Even $K_{2,6,2r}$ Collapse, Exact $\rho_A \le 1$ Stability on $K_{2,4,2c}$, Universal Peeling, 3-Axis Reduction, and Antipodal Shellability

**Author:** Thomas Schulze  
**Release:** `v1.0.0` (`2026-12-08`) · **Monograph:** [`paper/paper_k26n_k24n_bridges.pdf`](paper/paper_k26n_k24n_bridges.pdf) / [`paper/paper_k26n_k24n_bridges.tex`](paper/paper_k26n_k24n_bridges.tex)  
**Research Program Hub:** [`schulzee/harborth-research`](https://github.com/schulzee/harborth-research)

**Lean 4 supplement (2026-12-29).** [Download the source archive](lean/harborth-lean-k26n-k24n-bridges-v1.0.0.tar.xz) for the size-two values, stability and transfer results. Extract it into a fresh directory and follow the enclosed README. The [shared library](https://github.com/schulzee/harborth-lean) lists related proofs. This supplement is separate from the original monograph.

> **Important Epistemic & AI-Provenance Notice:**
> **Update (2026-12-29): Harborth's formula is now proved for all $K_{l,m,n}$, with a Lean 4 proof, in [`harborth-klmn`](https://github.com/schulzee/harborth-klmn) ([doi:10.5281/zenodo.25761030](https://doi.org/10.5281/zenodo.25761030)).** Zarankiewicz's formula was proved in 2026 (OpenAI, preprint); `harborth-klmn` contains another proof. Neither work has completed human peer review. The text of this repository was written before these results.
> All proofs, exact-integer certificates, Lean 4 formalizations, SAT/LRAT verifiers, and text in this release were developed and audited with substantial AI assistance (`[1-ref]` independent automated AI referee audits with all repairs applied). **No human mathematician has yet refereed this monograph or its verification suite.** Independent human verification is strongly encouraged.

> [!NOTE]
> **Subsequent Program Updates (2026-12-22):** The archived `v1.0.0` monograph, certificates, and Lean 4 formalizations remain unchanged. The all-$n$ $K_{3,4,n}$ Zarankiewicz bridge noted as in progress below has since been released in [`harborth-k25n-k34n-k355`](https://github.com/schulzee/harborth-k25n-k34n-k355) (`v2.0.0`); independently, [`harborth-k3mn-k4mn`](https://github.com/schulzee/harborth-k3mn-k4mn) (`v1.0.2`, `[2-ref]`) and subsequent `[2-ref]` computer-free, zero-Zarankiewicz manuscripts (good drawings only — ordinary $\mathrm{cr}$ and rectilinear $\overline{\mathrm{cr}}$, not $\mathrm{iocr}$; independent automated AI referee audits, distinct from human peer review, which remains pending) now settle all $K_{3..7,m,n}$, $K_{8,8..10,n}$, $K_{9,9,2h+1}$, and all-size 1-page (convex) drawings, moving the unique smallest open complete tripartite graph to **$K_{9,9,10}$** ($H = 3{,}136$). See the [Research Program Hub](https://github.com/schulzee/harborth-research).

---

## 1. Five Headline Certified Theorems

For $z(k) := \lfloor k/2 \rfloor \lfloor (k-1)/2 \rfloor$, $Z(a,b) := z(a)z(b)$, and Harborth's tripartite formula $H(l,m,n) := z(l)z(m) + z(m)z(n) + z(n)z(l) + z(l)\lfloor mn/2 \rfloor + z(m)\lfloor nl/2 \rfloor + z(n)\lfloor lm/2 \rfloor$:

| # | Theorem | Headline Verified Result | Dependencies | Verification Engine |
|---|---|---|---|---|
| **1** | **Unconditional 3-Axis All-Even Reduction (`#151A`)** | For all $a,b,c \ge 1$ and both $\mathrm{cr}^* \in \{\mathrm{cr}, \mathrm{iocr}\}$, $(2a+2b+2c-4)H(2a,2b,2c) = 2a H(2a-1,2b,2c) + 2b H(2a,2b-1,2c) + 2c H(2a,2b,2c-1)$ + universal 4-endpoint double-counting $\implies$ Harborth at $(2a,2b,2c)$ from its three single-vertex decrements | **100% Unconditional** (zero Zarankiewicz, zero `[SS26]`, works for both $\mathrm{cr}$ and $\mathrm{iocr}$) | [`lean/AllEvenThreeAxisReduction.lean`](lean/AllEvenThreeAxisReduction.lean) (Lean 4.33.1 / Mathlib `v4.33.1`, `0 sorry`, `0 native_decide`) + [`verifiers/verify_k2mn_and_alleven_3axis.py`](verifiers/verify_k2mn_and_alleven_3axis.py) (`~3 s`) |
| **2** | **Exact $\rho_A \le 1$ Stability on All $K_{2,4,2c}$ & Universal Peeling (`#152`)** | Unconditional $W_A(D) \le 2\sqrt{E_A(D)F_{BC}(D)}$ ($\rho_A(D) \le 1$ exact) for **EVERY** $c \ge 1$ on $K_{2,4,2c}$ (shattering $\sqrt{10/9}$ to exact `1`; proving Harborth for all twin-cloned drawings $D[a,1,1]$ of $K_{2a,4,2c}$) + Universal All $(a,b,c)$ Weighted Parity-Cut Perfect-Square & 6-Line Crossing-Free Pair Peeling Theorems | **Unconditional classical** (Kleitman 1970, Huang–Zhao 2008, Tutte–Wu; **ZERO SAT binaries**, **ZERO `atlas6`**, **ZERO `[SS26]`**, **ZERO floats**) | [`verifiers/verify_k242c_exact_rho1_and_universal_peeling.py`](verifiers/verify_k242c_exact_rho1_and_universal_peeling.py) (100% pure Python stdlib, `~5.4 s`) + `certificates/k242c_exact_rho1_certs.json.gz` (`576.1 KiB`, `28/28` exact-int $L_{\mathrm{int}} L_{\mathrm{int}}^\top$ continuous $\lambda \in [1/2,1]$ intervals) |
| **3** | **Unconditional $\mathrm{cr}(K_{2,6,6}) = 108$ & Zero-Gap All-Even $K_{2,6,2r}$ Collapse (`#153`)** | Unconditional classical $\mathrm{cr}(K_{2,6,6}) = 108 = H(2,6,6)$, plus for every even $2r \ge 12$, assuming both the bipartite Zarankiewicz bounds $\mathrm{cr}(K_{8,k}) \ge Z(8,k)$ ($3 \le k \le 2r$) and the preceding tripartite bounds $\mathrm{cr}(K_{2,6,2r-2}) \ge H(2,6,2r-2)$ and $\mathrm{cr}(K_{2,6,2r-1}) \ge H(2,6,2r-1)$, we have $\mathrm{cr}(K_{2,6,2r}) = H(2,6,2r) = 12r^2$ (closing $2r \in \{12,14,16\}$ to join `#129`'s algebraic closure $2r \ge 18$ with zero finite gap) | Classical Kleitman 1970, Woodall 1993, Ho 2013, upstream `#134` ($K_{2,6,5}=78$), `#124/#129/#135`; **ZERO `atlas6`**, **ZERO `[SS26]`**, **ZERO floats** | [`verifiers/verify_k266_and_k26_alleven.py`](verifiers/verify_k266_and_k26_alleven.py) (100% pure Python stdlib + `cadical`/`lrat-check`, `142/142` LRAT, `48,415` profiles, `1,051/1,051` exact-int Farkas duals in `83.5 KiB`) |
| **4** | **Complete 4th Unconditional Classical Woodall Horizon: $K_{2,6,7\ldots 10}$ (`#156`)** | Unconditional classical $\mathrm{cr}(K_{2,6,7}) = 150$, $\mathrm{cr}(K_{2,6,8}) = 192$, $\mathrm{cr}(K_{2,6,9}) = 246$, $\mathrm{cr}(K_{2,6,10}) = 300$ — completing the entire $K_{2,6,1\ldots 10}$ horizon (`6, 12, 30, 48, 78, 108, 150, 192, 246, 300`) | **Unconditional classical** (Kleitman 1970, Woodall 1993, Ho 2013, `#134`, Theorem 3 `#153`, `#124/#129/#135`, Mantel 1907; **ZERO `atlas6`**, **ZERO `[SS26]`**, **ZERO B&B in new layer**) | [`verifiers/verify_k26_7_to_10_exact_unconditional.py`](verifiers/verify_k26_7_to_10_exact_unconditional.py) (`238/238` `lrat-check` + `383/383` exact `int64` Burer–Monteiro PSD certs across `260` orbits + `309/309` Farkas duals across `75,038` profiles) |
| **5** | **Universal Antipodal Shellability & Felsner-Type Straight-Line Obstructions (`#158`)** | Unconditional $\mathrm{cr}(D) \ge H(l,m,n)$ (and $\mathrm{cr}(D) \ge Z(m,n)$ at $l = 0$) for every antipodally shellable good drawing $D$ of $K_{l,m,n}$ ($\forall l,m,n \ge 0$), incl. Harborth-attaining `Theorem A2(b)` on $K_{12,12,12}$ (`cr = 9,180`, 12 tight steps to $K_{12,0,0}$); PLUS explicit antipodal-free straight-line $\mathbb{R}^2$ Harborth-attaining obstructions at $K_{3,3,3}$ (`27` edges, `cr = 15`, `clean = [0,0,0]`) & $K_{3,3,4}$ (`33` edges, `cr = 25`, `clean = [0,0,0]`) | **100% Unconditional** (solely Kuratowski $\mathrm{cr}(K_{3,3}) \ge 1$ + planar $K_{2,N}$ Jordan-curve lune lemma; **ZERO Zarankiewicz**, **ZERO Kleitman black box**, **ZERO `[SS26]`**, **ZERO floats**) | [`lean/AntipodalShellability.lean`](lean/AntipodalShellability.lean) + [`lean/GeneralReversedPairPeeling.lean`](lean/GeneralReversedPairPeeling.lean) (`0 sorry`, `0 native_decide`) + [`verifiers/verify_antipodal_shellability_and_obstructions.py`](verifiers/verify_antipodal_shellability_and_obstructions.py) (100% pure Python stdlib, `~1.3 s`) |

---

## 2. Explicit Literature Attribution & Scope Notes

- **Classical bipartite & tripartite base cases:** D. J. Kleitman, *J. Combin. Theory* **9** (1970), 315–323 ($\min(a,b) \le 6$); H. Harborth, *Math. Nachr.* **48** (1971), 179–188 (upper-bound formula); K. Asano, *J. Graph Theory* **10** (1986), 1–8 ($K_{1,3,n}, K_{2,3,n}$); D. R. Woodall, *J. Graph Theory* **17(6)** (1993), 657–671 ($K_{7,7..10}$ and $K_{8,7..10}$, plus cyclic-order antidistance); Y. Huang & T. Zhao, *Discrete Math.* **308** (2008), 1634–1638 ($K_{1,4,n}$); P. T. Ho, *Discrete Math.* **308** (2008), 5996–6002 ($K_{1,5,n}$ & conditional $K_{1,m,n}$); P. T. Ho, *Ars Combinatoria* **109** (2013), 527–537 ($K_{2,4,n}$); E. Gethner, L. Hogben, B. Lidický, F. Pfender, A. Ruiz, & M. Young, *J. Graph Theory* **84** (2017), 552–565 (rectilinear upper bounds).
- **Companion machine-checked upstream releases:** Theorems 3 and 4 invoke $\mathrm{cr}(K_{2,6,5}) = 78$ from [`schulzee/harborth-k25n-k34n-k355`](https://github.com/schulzee/harborth-k25n-k34n-k355) and Lean 4.33.1 structural peeling/collapse lemmas from [`schulzee/harborth-k44n-woodall-horizon`](https://github.com/schulzee/harborth-k44n-woodall-horizon).
- **Honest scope notes:**
  - Theorem 1 holds unconditionally for both classical $\mathrm{cr}$ and $\mathrm{iocr}$.
  - Theorem 2 proves scalar Coupled Geometric-Mean Stability $W_A \le 2\sqrt{E_A F_{BC}}$ ($\rho_A \le 1$) and Harborth for all twin-cloned drawings $D[a,1,1]$ of $K_{2a,4,2c}$; it does **not** imply full asymmetric $3 \times 3$ copositivity of $M_{\mathrm{sec}}(D)$ or arbitrary non-two-pole $K_{2a,4,2c}$ (blocked by Wall E1). The Universal Weighted Parity-Cut Perfect-Square Identity and Universal Crossing-Free Pair Peeling Theorem hold unconditionally for **every** good drawing of **every** $K_{2a,2b,2c}$.
  - Theorems 3 and 4 prove exact bounds on the **classical topological crossing number** $\mathrm{cr}$ of good drawings on $S^2$, making no claim on non-good $\mathrm{iocr}$.
  - Theorem 5 establishes the tripartite analogue of Felsner (GD 2026, *Antipodal Pairs and Crossing Numbers*, reporting antipodal-free optimal $K_9$ drawings with attribution to Sunohara and Orthaber/Aichholzer) and Chikkatur–Zeng (`arXiv:2609.11599`): `WITNESS_K333_CPF_R2` and `WITNESS_K334_CPF_R2` certify attainment of $H$ with zero crossing-free same-part pairs (optimality follows separately from Ouyang 2025 / `harborth-k33n`), and do not constitute counterexamples to Felsner's complete-graph conjecture.
- **Modular extension roadmap:** This repository is organized cleanly so that companion results in progress (such as the all $n$ $K_{3,4,n}$ bridge) can slot cleanly into future minor releases without modifying any certificate, Lean module, or verifier here.

---

## 3. Repository Layout & File-Size Discipline

Every single file in this repository is strictly `< 22 MiB` (max `21.83 MiB` / `22.89 MB`, below `25 MB`, zero Git LFS required):

- `paper/` — Unified LaTeX monograph [`paper_k26n_k24n_bridges.tex`](paper/paper_k26n_k24n_bridges.tex) and zero-warning compiled PDF [`paper_k26n_k24n_bridges.pdf`](paper/paper_k26n_k24n_bridges.pdf).
- `verifiers/` — Master runner [`run_all.py`](verifiers/run_all.py) and all 5 sealed primary verifiers (`0` `ast.Div`, `0` `assert`, `0` float literals across all 6 Python files).
- `certificates/` — All 9 exact-integer certificate files (all `< 22 MiB`):
  - Theorem 2 (`#152`): `k242c_exact_rho1_certs.json.gz` (`576.1 KiB`);
  - Theorem 3 (`#153`): `k266_and_k26_alleven_farkas_certs.json.gz` (`83.5 KiB`);
  - Theorem 4 (`#156`): `k26_8_10_farkas_certs.json.gz` (`10.6 KiB`) + `k26_7_9_bm_nontight_{meta.json,part1.npz,part2.npz}` (`41.4 KiB`, `18.17 MiB`, `17.50 MiB`) + `k26_7_9_bm_tight_{meta.json,part1.npz,part2.npz}` (`37.3 KiB`, `20.91 MiB`, `21.83 MiB`).
- `lean/` — Self-contained pinned Lean 4.33.1 / Mathlib `v4.33.1` Lake project ([`AllEvenThreeAxisReduction.lean`](lean/AllEvenThreeAxisReduction.lean), [`GeneralReversedPairPeeling.lean`](lean/GeneralReversedPairPeeling.lean), [`AntipodalShellability.lean`](lean/AntipodalShellability.lean), [`lakefile.toml`](lean/lakefile.toml), [`lake-manifest.json`](lean/lake-manifest.json), [`lean-toolchain`](lean/lean-toolchain), [`lean/README.md`](lean/README.md); `0 sorry`, `0 native_decide`).
- `docs/` — All 5 detailed theorem-by-theorem proof dossiers ([`PROOF_K2MN_COROLLARY_AND_ALLEVEN_3AXIS.md`](docs/PROOF_K2MN_COROLLARY_AND_ALLEVEN_3AXIS.md), [`PROOF_K242C_EXACT_RHO1_AND_UNIVERSAL_PEELING.md`](docs/PROOF_K242C_EXACT_RHO1_AND_UNIVERSAL_PEELING.md), [`PROOF_K266_EXACT_108_AND_K26_ALLEVEN_COLLAPSE.md`](docs/PROOF_K266_EXACT_108_AND_K26_ALLEVEN_COLLAPSE.md), [`PROOF_K26_7_TO_10_EXACT_UNCONDITIONAL.md`](docs/PROOF_K26_7_TO_10_EXACT_UNCONDITIONAL.md), [`PROOF_ANTIPODAL_SHELLABILITY_AND_FELSNER_OBSTRUCTIONS.md`](docs/PROOF_ANTIPODAL_SHELLABILITY_AND_FELSNER_OBSTRUCTIONS.md)).
- `SHA256SUMS` — Exact SHA-256 manifest covering every repository file.

---

## 4. Reproducing the Verifications

> **Python Requirement:** **Python 3.10 or later** (tested on **Python 3.12.12**), since exact bit-count arithmetic uses `int.bit_count()` (introduced in Python 3.10).

### 4.1 Integrity Check (`SHA256SUMS`)
```bash
shasum -a 256 -c SHA256SUMS
```

### 4.2 Fast Pure-Stdlib Smoke-Check Suite (`~9-13 s`, Zero Third-Party Packages, Zero External Binaries!)
Verifies exact-inventory `SHA256SUMS`, strict AST `0/0/0` audit across all 6 scripts, Theorem 1 (`#151A`), Theorem 2 (`#152` in full), Theorem 3 (`#153 --skip-lrat`: all `48,415` profiles & `1,051/1,051` exact-int Farkas duals), and Theorem 5 (`#158` in full) using Python 3.10+ (`python3` pointing to Python 3.10+, e.g., `python3.12`):

```bash
OMP_NUM_THREADS=1 python3 -B -O -W error verifiers/run_all.py --fast
```

### 4.3 Full Verification Suite (Including All 380 Formal LRAT Proofs & 383 `int64` Burer–Monteiro Certificates)
Requires `cadical` and `lrat-check` (via `--cadical`/`--lrat-check`, `CADICAL`/`LRAT_CHECK`, or `PATH`, fail-closed with zero parent-directory fallback) plus NumPy (`pip install numpy`) for Theorem 4's `int64` `.npz` shards:

```bash
pip install numpy
export CADICAL=/path/to/cadical
export LRAT_CHECK=/path/to/lrat-check
OMP_NUM_THREADS=1 python3 -B -O -W error verifiers/run_all.py --full --jobs 2
```

### 4.4 Lean 4.33.1 Build
```bash
cd lean
lake exe cache get
lake build
```
