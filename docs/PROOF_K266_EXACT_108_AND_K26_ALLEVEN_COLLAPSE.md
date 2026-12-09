# Unconditional Classical $\operatorname{cr}(K_{2,6,6}) = 108$ and Complete Zero-Gap All-Even $K_{2,6,2r}$ Collapse

**Theorem 1 (Unconditional Exact Classical Crossing Number of $K_{2,6,6}$).**
*The classical topological crossing number of the complete tripartite graph $K_{2,6,6}$ on the sphere $S^2$ (equivalently in $\mathbb{R}^2$) equals Harborth's conjectured value:*
$$\operatorname{cr}(K_{2,6,6}) \;=\; 108 \;=\; H(2,6,6).$$

**Theorem 2 (Complete Zero-Gap All-Even Zarankiewicz-to-Harborth Collapse for $K_{2,6,2r}$).**
*For **every** even integer $n = 2r \ge 12$, assuming*
1. *(Bipartite Zarankiewicz)* $\operatorname{cr}(K_{8,k}) \ge Z(8,k)$ for all $3 \le k \le 2r$ *(actually only $k \in \{3, 2r-1, 2r\}$ are used in $2r \in \{12, 14, 16\}$, and only $k = 2r$ for $2r \ge 18$)*, and
2. *(Inductive steps)* $\operatorname{cr}(K_{2,6,2r-2}) \ge H(2,6,2r-2)$ and $\operatorname{cr}(K_{2,6,2r-1}) \ge H(2,6,2r-1)$,

*the classical crossing number of $K_{2,6,2r}$ equals Harborth's conjectured value:*
$$\operatorname{cr}(K_{2,6,2r}) \;=\; H(2,6,2r) \;=\; 6(2r) + Z(8, 2r) \;=\; 12r^2.$$
*Combined with upstream `#129` (`EvenPartHorizonCollapse.lean`, pure-algebraic closure for all even $2r \ge 18$), this closes **all three remaining even gap values $2r \in \{12, 14, 16\}$** with **ZERO finite gap**.*

*(Historical note from this dossier prior to Theorem 4 (`#156`): Theorem 1 closes $n = 6$ unconditionally, and Theorem 2 closes every even $2r \ge 12$ modulo Zarankiewicz and the preceding tripartite bounds. At the time this dossier was written, $2r \in \{8, 10\}$ remained open for subsequent work; both cases are now closed unconditionally in Theorem 4 — see [`PROOF_K26_7_TO_10_EXACT_UNCONDITIONAL.md`](PROOF_K26_7_TO_10_EXACT_UNCONDITIONAL.md).)*

**Status & Epistemic Notice:** `PROVED` **`[1-ref]`** (independent Astra 6.2 adversarial audit `REFEREE_K266_AND_K26_ALLEVEN_ASTRA.md`: **`ACCEPT WITH MINOR REPAIRS`** — zero circularity, zero mathematical defects, all `142/142` LRAT proofs & `48,415` profiles & `1,051` exact duals independently replayed; all 5 implementation/prose repairs applied and post-repair verified; generated and verified with AI assistance; zero human peer review yet).  
**Scope Notice (Classical $\operatorname{cr}$, Not Arbitrary $\operatorname{iocr}$):** Both theorems are proved for the **classical topological crossing number** $\operatorname{cr}$ of simple (good) drawings on $S^2$, where adjacent edges do not cross, independent edges cross at most once transversely, and every vertex- or edge-deleted subdrawing $D|_H$ is itself a good drawing of $H$. Neither theorem makes any claim on $\operatorname{iocr}$ over arbitrary non-good or purely algebraic $\mathbb{F}_2$ realizations.

**Zero-`[SS]` / Zero-`atlas6` / Zero-PSD / Zero-Orbit / Zero-B&B / Zero-Float New Verification Layer:**
- **Zero** unrefereed 2026 Zarankiewicz preprints (`[SS]`).
- **Zero** `atlas6.json` dependencies (strictly pure `s2-j1` good-drawing axioms: cyclic rotation parity, $C_4$ single-crossing, and $K_{2,2,2}$ octahedron parity Lemma J1).
- In the **new verification layer** (`verify_k266_and_k26_alleven.py`): **zero** PSD matrices, **zero** core-orbit enumerations, **zero** compiled B&B binaries, **zero** floating-point arithmetic, **zero** `ast.Div` nodes (`parse_float` explicitly rejected; pure Python stdlib `int`/`Fraction`, zero `numpy`/`scipy`). *(Note: for Theorem 1, the upstream `#134` prerequisite $K_{2,6,5}=78$ depends on `#133` $K_{2,5,5}=56$, whose upstream proof uses core orbits and exact B&B.)*
- **100% Machine-Checkable Proof Chain:** `142/142` freshly replayed `cadical --lrat=true` + `lrat-check` UNSAT proofs (`10` $F_{2,6,2}$ + `12` $K_{2,2,6}$ + `120` $K_{3,2,6}$) + `1,051/1,051` exact Python-integer Farkas dual certificates closing all **`48,415`** Lemma-A2 profiles across $n \in \{6, 12, 14, 16\}$ and **all** feasible deficits $L \ge 1$ (`L in {1, 2, 3}` for $n = 6$; `L = 1` uniquely for $n \in \{12, 14, 16\}$) with **`0` survivors**.

**Artifacts (Pinned SHA-256):**
- Standalone Pure-Stdlib Verifier (`1,425` lines): [`../verifiers/verify_k266_and_k26_alleven.py`](../verifiers/verify_k266_and_k26_alleven.py)  
  SHA-256: `a3e06cb06c1225da381804ae874f8ef527847650fefe5ae4b8a5d04d82aa9786` (post-repair; pre-repair Astra-replayed `142/142` LRAT SHA-256: `9a164d09a23389523ad57fe94164ac127e9d98215f060dc1e76c84e82de08306`)
- Exact-Integer Farkas Dual Certificate Payload (`85,499` bytes): [`../certificates/k266_and_k26_alleven_farkas_certs.json.gz`](../certificates/k266_and_k26_alleven_farkas_certs.json.gz)  
  SHA-256: `4aa85973a989c348b0ab556ebd89292051d068bcd71167e92fd0a018ecfb67a3`

---

## 1. Literature Context & Exact Acyclic Dependency Table

Classical literature establishes $\operatorname{cr}(K_{2, 6, 1}) = 6$, $\operatorname{cr}(K_{2, 6, 2}) = 12$ (Ho 2008 / elementary), $\operatorname{cr}(K_{2, 6, 3}) = 30$ (Asano 1986), and $\operatorname{cr}(K_{2, 6, 4}) = 48$ (Ho 2013, *Ars Combinatoria* 109, 527–537, proving $\operatorname{cr}(K_{2, 4, n}) = 6\,z(n) + 2n$ for all $n \ge 1$). Upstream `[1-ref]` `#134` proved $\operatorname{cr}(K_{2, 6, 5}) = 78$ unconditionally. No peer-reviewed proof of $\operatorname{cr}(K_{2, 6, 6}) = 108$ or the all-even $K_{2, 6, 2r}$ Zarankiewicz-to-Harborth collapse was found in standard surveys (Clancy–Haythorpe–Newcombe 2020; Schaefer, *Crossing Numbers of Graphs*; Gethner et al. 2014; independent bibliographic check recommended before external priority claims).

| Component | Source / Verification | Role in Theorem 1 ($n = 6$) | Role in Theorem 2 ($2r \ge 12$) |
|---|---|---|---|
| $\operatorname{cr}(K_{8,k}) = Z(8,k)$ for $k \in \{3, 4, 5, 6\}$ (`12, 24, 48, 72`) | Kleitman (1970); Woodall (1993) — classical published | Unconditional pure-star floor $X_2 \ge Z(8,6)=72$, 1-deletion $Z(8,5)=48$, triple floor $Z(8,3)=12$ | Triple floor $Z(8,3) = 12$ (unconditional) |
| $\operatorname{cr}(K_{8,k}) \ge Z(8,k)$ for $k \in \{2r-1, 2r\}$ | Explicit hypothesis (1) of Theorem 2 | **NOT USED** | Global cap $Z(8,2r)$ and 1-deletion floor $Z(8,2r-1)$ |
| $\operatorname{cr}(K_{2,6,4}) = 48 = H(2,6,4)$ | Ho (2013), *Ars Combinatoria* 109, 527–537 | `#124` Reversed-Pair Peeling base for $n = 6$ | **NOT USED** |
| $\operatorname{cr}(K_{2,6,5}) = 78 = H(2,6,5)$ | Upstream `#134` `[1-ref]` (`verify_k256_exact_classical_78_unconditional.py`) | 1-vertex deletion floor for $n = 6$ | **NOT USED** |
| $\operatorname{cr}(K_{2,6,2r-2}) \ge H$, $\operatorname{cr}(K_{2,6,2r-1}) \ge H$ | Explicit hypothesis (2) of Theorem 2 | **NOT USED** | `#124` peeling ($2r-2$) and `#129`/Lemma A2 ($2r-1$) |
| Mod-2 edge-vertex switching affine $\mathbb{F}_2$ coset | Tutte (1970) / Wu (1955) | Section 2: $100$-var $X_0$-free $K_{2,6,2}$ coset + $F_{2,6,2}$ | Same |
| $C_4$ single-crossing (`#129` Lemma 1) & Lemma J1 ($K_{2,2,2}$ octahedron parity) | Classical topology (`#129` Lemma 1 for $C_4$ single-crossing; Lemma J1 direct parity of good $K_{2,2,2}$ drawings) | Section 3: `132/132` pure `s2-j1` `lrat-check` lemmas | Same |
| General Reversed-Pair Peeling (`#124`) | `PROOF_GENERAL_REVERSED_PAIR_PEELING.md` (`[1-ref]`, Lean 4.33.1 + prose) | Forces $c_{ij}(D) \ge 1$ on all pairs $\{i,j\} \subset C$ | Same (for $2r \in \{12, 14, 16\}$) |
| Even-Part Horizon Collapse (`#129`) | `PROOF_EVEN_PART_HORIZON_COLLAPSE.md` + `EvenPartHorizonCollapse.lean` (`[1-ref]`, Lean 4.33.1) | $F = X_0 \le 15$, $(n-1)L + \Delta \le F$ | Same, plus pure-algebraic closure of **all** even $2r \ge 18$ |
| Lemmas A1 & A2 (`#135`) | `PROOF_K44_2R_ALL_EVEN_GAP_COLLAPSE.md` + `AllEvenGapCollapse.lean` (`[1-ref]`, Lean 4.33.1) | `square_edge_bound_fin`, `all_pos_crossing_sum_bound`, `all_two_crossing_sum_bound`, general-$L$ slack identities | Same |

The dependency DAG is strictly acyclic.

---

## 2. Upper Bounds, Exact Decomposition, `#124` Peeling, and General-$L$ Slack Reduction

### 2.1 Explicit 3D Integer Spherical Geodesic Witnesses ($\operatorname{cr}(K_{2,6,n}) \le H(2,6,n)$)
Harborth's standard cylindrical drawing gives $\operatorname{cr}(K_{2,6,n}) \le H(2,6,n) = 6n + Z(8,n)$ for all $n \ge 1$. Additionally, Section 1 of `verify_k266_and_k26_alleven.py` explicitly constructs integer-coordinate points in $\mathbb{Z}^3 \setminus \{0\}$ (with scale $M = 10^5$) projected radially onto $S^2$ for every $n \in \{6, 12, 14, 16\}$, and verifies in exact integer arithmetic (`det3 != 0` on every 3-vertex triple, zero collinear great circles, exact open geodesic arc intersection, and pairwise distinct crossing rays) that each drawing is good and achieves **exact crossing number $H(2,6,n)$**:
- $n = 6$: `364` non-coplanar triples, **`108`** distinct crossing rays $= H(2,6,6)$.
- $n = 12$: `1,140` non-coplanar triples, **`432`** distinct crossing rays $= H(2,6,12)$.
- $n = 14$: `1,540` non-coplanar triples, **`588`** distinct crossing rays $= H(2,6,14)$.
- $n = 16$: `2,024` non-coplanar triples, **`768`** distinct crossing rays $= H(2,6,16)$.

### 2.2 Crossing Decomposition, `#124` Peeling, and Exact General-$L$ Reduction
Let $n = 2r \in \{6, 12, 14, 16\}$ (for every even $2r \ge 18$, `#129` Theorem 3 already closes $\operatorname{cr}(K_{2,6,2r}) \ge H(2,6,2r)$ purely algebraically because $F = X_0 \le \operatorname{cr}_{\max}(K_{2,6}) = \binom{2}{2}\binom{6}{2} = 15 < 17 \le 2r - 1$). Suppose for contradiction that $D$ is a good drawing of $K_{2,6,n}$ on $S^2$ with
$$\operatorname{cr}(D) \;=\; H(2,6,n) - L \qquad (L \in \mathbb{Z},\; L \ge 1).$$
Write $A, B, C$ for the parts of sizes $2, 6, n$, and decompose the crossings disjointly as
$$\operatorname{cr}(D) \;=\; X_0 + X_1 + X_2, \qquad X_0 := \operatorname{cr}_D(K_{2,6}), \quad X_1 := \sum_{i=1}^{n} x_1(i), \quad X_2 := \sum_{1 \le i < j \le n} c_{ij},$$
where $x_1(i) = \operatorname{cr}_D(S_{c_i}, E(A,B))$ and $c_{ij} = \operatorname{cr}_D(S_{c_i}, S_{c_j})$. Define the star-weight excess $w_i := 6 - x_1(i) \le 6$ and $W := \sum_{i=1}^{n} w_i = 6n - X_1$, and set $\Delta := X_2 - Z(8, n) \ge 0$.

1. **`#124` General Reversed-Pair Peeling ($c_{ij} \ge 1$):** Section 1 verifies the exact identity for all $n \ge 3$:
   $$H(2,6,n-2) + (n - 2)\,z(8) + 2\,z(6) + 6\,z(2) \;=\; H(2,6,n-2) + 12(n-2) + 12 + 0 \;=\; H(2,6,n).$$
   Specifically, for $n = 6$: $48 + 4\cdot 12 + 2\cdot 6 + 6\cdot 0 = 108 = H(2,6,6)$ (using Ho 2013 $\operatorname{cr}(K_{2,6,4}) = 48$). By `#124` General Reversed-Pair Peeling, if any pair $\{u, v\} \subset C$ had $c_{uv}(D) = 0$, then $\operatorname{cr}(D) \ge H(2,6,n)$, contradicting $L \ge 1$. Hence **$c_{ij}(D) \ge 1$ for every $\{i, j\} \subset C$**.
2. **`#129` Even-Step Reduction & Exact Identity $F = X_0$:** Because $H(2,6,n) = c_0 + c_1 n + Z(8,n)$ with $c_0 = Z(2,6) = 0$ and $c_1 = 6$, `#129` Theorem 1 (`join_even_step_reduction`) identifies
   $$F \;=\; X_0 - c_0 \;=\; X_0 \;\le\; \operatorname{cr}_{\max}(K_{2,6}) \;=\; \binom{2}{2}\binom{6}{2} \;=\; 15$$
   and proves $(n - 1) L + \Delta \le F \le 15$, hence $1 \le L \le \lfloor 15 / (n - 1) \rfloor$. Thus:
   - For $n \in \{12, 14, 16\}$: $L = 1$ uniquely ($2(n-1) \ge 22 > 15$).
   - For $n = 6$: $L \in \{1, 2, 3\}$ (all three deficits are exhaustively checked in Section 4).
3. **General-$L$ Slack-Pinning Identities (Generalizing `#135` Lemma A2 to Arbitrary $L \ge 1$):**
   Let $d_2(i) := \sum_{j \ne i} c_{ij}$. By 1-vertex deletion $\operatorname{cr}(D - i) \ge H(2,6,n-1)$,
   $$x_1(i) + d_2(i) \;=\; \operatorname{cr}(D) - \operatorname{cr}(D - i) \;\le\; H(2,6,n) - H(2,6,n-1) - L \;=\; 6 + \big(Z(8,n) - Z(8,n-1)\big) - L.$$
   Thus $t_i := \big(Z(8,n) - Z(8,n-1) + w_i - L\big) - d_2(i) \ge 0$. Also let $\delta_i := (X_2 - d_2(i)) - Z(8, n-1) \ge 0$ (since $X_2 - d_2(i) = \operatorname{cr}(D|_{K_{8,n-1}}) \ge Z(8,n-1)$). Then:
   - $\delta_i = t_i + (\Delta + L - w_i)$, so $\max(0, w_i - (\Delta + L)) \le t_i$ and $\max(0, (\Delta + L) - w_i) \le \delta_i$.
   - Summing over all $i = 1, \dots, n$ using the exact even-$n$ identity $n\,Z(8,n-1) = (n-2)\,Z(8,n)$ (verified in Section 1) and $W = F + \Delta + L$ yields:
     $$\sum_{i=1}^{n} w_i \;=\; F + \Delta + L, \qquad \sum_{i=1}^{n} \max(0, w_i - (\Delta + L)) \;\le\; F - (n - 1)L - \Delta, \qquad \sum_{i=1}^{n} \max(0, (\Delta + L) - w_i) \;\le\; (n - 2)\,\Delta.$$
   - Every vertex $v \in C$ satisfies the 1-vertex deletion crossing lower bound
     $$\sum_{\{i,j\}\subset C \setminus \{v\}} c_{ij} \;=\; X_2 - d_2(v) \;\ge\; Z(8, n - 1) + \max(0, \Delta + L - w_v).$$

---

## 3. Section 2 (`10/10` $F_{2,6,2}$ LRAT) & Section 3 (`132/132` Pure `s2-j1` LRAT)

### 3.1 Section 2: Unconditional $X_0$-Free $K_{2,6,2}$ Pair Lower-Bound Table $F_{2,6,2}(0..12)$
In any good drawing of $K_{2,6,2}$ with parts $A, B, C' = \{u, v\}$, there are $230$ independent edge-pair crossing bits partitioned as $30$ ($X_0$ core pairs) $+ 72$ ($x_1(u)$ pairs) $+ 72$ ($x_1(v)$ pairs) $+ 56$ ($c_{uv}$ pairs). Eliminating all $30$ $X_0$ pivots from the Tutte–Wu $\mathbb{F}_2$ parity-check matrix leaves $40$ independent $X_0$-free equations in which every $(u, v)$-symmetric star-core pair enters only through its XOR sum $s_e = x_1(u)_e \oplus x_1(v)_e \le x_1(u)_e + x_1(v)_e$ (72 aggregated star-core bits) and every $K_{2, 2}$ star-star $C_4$ enters through its XOR pair bit $y_{ab} \le c_{uv}(a, b)$ (28 aggregated pair bits; total $72 + 28 = 100$ binary variables, affine dimension $60$, where $\sum s_e \le x_1(u) + x_1(v)$ and $\sum y_{ab} \le c_{uv}$ hold by subadditivity of XOR, so every valid good drawing maps to a solution with weight at most its true crossing counts). Section 2A programmatically verifies that this $100$-variable $X_0$-free affine coset is **exact-invariant under all 5 adjacent transpositions generating $S_6(B)$**, certifying the soundness of $S_6(B)$ lexicographic symmetry breaking sorting the $6$ pairs $(y_{0b}, y_{1b})$ ($b \in B$). Section 2B then replays `10/10` `cadical --lrat=true` + `lrat-check` UNSAT proofs for every breakpoint $s \in \{0, 1, 2, 3, 4, 5, 7, 9, 10, 11\}$ (with $s := x_1(u) + x_1(v) = 12 - (w_u + w_v)$), establishing the **certified lower-bound table** for **all** good drawings of $K_{2,6,2}$ (independent of $X_0$):
$$F_{2,6,2}(0..12) \;=\; [12,\; 11,\; 10,\; 9,\; 8,\; 7,\; 6,\; 6,\; 5,\; 5,\; 4,\; 3,\; 0],$$
so $c_{uv} \ge \max\big(1, F_{2,6,2}(12 - w_u - w_v)\big)$ under `#124` peeling (and $c_{uv} \ge 13$ whenever $w_u + w_v > 12$, impossible since $w_i \le 6$).

### 3.2 Section 3: Pure `s2-j1` $X_0$-Stratified Pair & Triangle Lemmas (`132/132` `lrat-check` Proofs)
Because $F = X_0 = \operatorname{cr}_D(K_{2,6})$ identically on $K_{2,6,2r}$, any $K_{2,6,2}$ or $K_{2,6,3}$ subdrawing of $D$ inherits the **exact same** core crossing number $X_0 = F$! Using strictly pure `s2-j1` good-drawing rotation axioms (`RotationEncoder` over the `4` canonical dihedral necklaces of $(2, 6)$, ZERO `atlas6`), Section 3 replays `132/132` `cadical --lrat=true` + `lrat-check` UNSAT proofs:

1. **Three $K_{2,2,6}$ Pair Lemmas at $X_0 \ge 11$ (`3 x 4 = 12` `lrat-check` proofs):**
   - `P1`: $X_0 \ge 11,\; w = (2, 2) \implies c_{uv} \ge 6$ (`(4, 4), c <= 5` UNSAT).
   - `P2`: $X_0 \ge 11,\; w = (3, 3) \implies c_{uv} \ge 8$ (`(3, 3), c <= 7` UNSAT).
   - `P3`: $X_0 \ge 11,\; w = (3, 1) \implies c_{uv} \ge 6$ (`(3, 5), c <= 5` UNSAT).
2. **Nine $K_{3,2,6}$ Triangle Lemmas + Lemma S1 (`30 x 4 = 120` `lrat-check` proofs):**
   - **Uncoupled (all $X_0$):**
     - `T1`: $w = (3,3,3) \implies C_3 \ge 20$ (`(6,6,6), (6,6,7)` UNSAT; pair floor $6$).
     - `T2`: $w = (2,2,2) \implies C_3 \ge 18$ (`(5,5,5), (5,5,6), (6,6,5), (5,5,7)` UNSAT; pair floor $5$).
     - `T3`: $w = (2,2,1) \implies C_3 \ge 17$ (`(5,5,5), (5,5,6), (6,5,5)` UNSAT; pair floor $5$).
     - `T4_base`: $w = (1,1,1)$ excludes `(4,4,4), (4,4,5), (5,5,4)` (shared by `T4_le5` and `H1`).
   - **Low-$X_0$ ($X_0 \le 5$):**
     - `T4_le5`: $X_0 \le 5,\; w = (1,1,1) \implies C_3 \ge 15$ (adds `(4,4,6)` UNSAT at $X_0 \le 5$).
   - **High-$X_0$ ($X_0 \ge 11$):**
     - `H1`: $X_0 \ge 11,\; w = (1,1,1) \implies C_3 \ge 16$ **and no $\{5,5,6\}$ triangle [Lemma S1]** (adds `(4,4,6), (5,5,5), (4,5,6), (4,4,7), (5,5,6)` UNSAT at $X_0 \ge 11$).
     - `H2`: $X_0 \ge 11,\; w = (2,2,2) \implies C_3 \ge 20$ (`(6,6,6), (6,6,7)` UNSAT; pair floor $6$ from `P1`).
     - `H3`: $X_0 \ge 11,\; w = (2,2,1) \implies C_3 \ge 18$ (`(5,5,6), (5,5,7), (5,6,6)` UNSAT; pair floors $6, 5$ from `P1`, $F_{2,6,2}$).
     - `H4`: $X_0 \ge 11,\; w = (2,2,0) \implies C_3 \ge 16$ (`(4,4,6), (4,4,7), (4,5,6)` UNSAT; pair floors $6, 4$ from `P1`, $F_{2,6,2}$).
     - `H5`: $X_0 \ge 11,\; w = (2,1,0) \implies C_3 \ge 14$ (`(3,4,5), (3,4,6), (3,5,5), (4,4,5)` UNSAT; pair floors $5, 4, 3$ from $F_{2,6,2}$).

Section 3A programmatically verifies **100% integer-triple partition completeness** modulo only weight-preserving vertex permutations for all 9 triangle lemmas plus Lemma S1, and strictly enforces symmetry-breaking soundness (`all_eq` / `min_alt > 0` only when all 3 weights and all 3 edge values are equal; `break_rest_lex` only when `ms[1] == ms[2]` and `pe[0] == pe[1]`).

### 3.3 Exact Lemma A1 Subset Bounds Used in Section 4
By upstream `#135` Lemma A1 (`AllEvenGapCollapse.lean`, Lean 4.33.1 `square_edge_bound_fin`: $|E(G)| - |P_2(G)| \le \lfloor |V|/2 \rfloor$, with $E(G) \cap P_2(G) = \emptyset$ whenever $G$ is triangle-free), Sections 2 and 3 yield four exact global subset crossing lower bounds:
1. **$S_+ = \{i : w_i \ge 1\}$ ($|S_+| = k$) at $F \ge 11$:** $c_{ij} \ge 4$ (`F_{2,6,2}(10) = 4`), $C_3 \ge 16$, and no $\{5,5,6\}$ (`H1`) $\implies$ `#135` `all_pos_crossing_sum_bound` verbatim:
   $$\sum_{\{i,j\}\subset S_+} c_{ij} \;\ge\; 6\binom{k}{2} - 2\left\lfloor \frac{k}{2} \right\rfloor.$$
2. **$S_2 = \{i : w_i \ge 2\}$ ($|S_2| = b$) at $F \ge 11$:** $c_{ij} \ge 6$ (`P1`) and $C_3 \ge 20$ (`H2`) $\implies$ `#135` `all_two_crossing_sum_bound` verbatim:
   $$\sum_{\{i,j\}\subset S_2} c_{ij} \;\ge\; 7\binom{b}{2} - \left\lfloor \frac{b}{2} \right\rfloor.$$
3. **$S_2 = \{i : w_i \ge 2\}$ ($|S_2| = b$) for $F < 11$:** $c_{ij} \ge 5$ (`F_{2,6,2}(8) = 5`) and $C_3 \ge 18$ (`T2`). Let $H_5 := \{\{i,j\} \subset S_2 : c_{ij} = 5\}$. Since $5+5+5 = 15 < 18$, $H_5$ is triangle-free, so $E(H_5)$ and $P_2(H_5)$ are disjoint. Every pair $\{u, w\} \in P_2(H_5)$ shares a common neighbor $v \in S_2$ with $c_{uv} = c_{vw} = 5$, forcing $c_{uw} \ge 18 - 5 - 5 = 8 \ge 7$. Thus $c_{ij} \ge 6 - \mathbf{1}_{E(H_5)}(ij) + \mathbf{1}_{P_2(H_5)}(ij)$ pointwise on $\binom{S_2}{2}$; summing and applying `square_edge_bound_fin` gives:
   $$\sum_{\{i,j\}\subset S_2} c_{ij} \;\ge\; 6\binom{b}{2} - \left\lfloor \frac{b}{2} \right\rfloor.$$
4. **$S_3 = \{i : w_i \ge 3\}$ ($|S_3| = b$) for all $F$:** $c_{ij} \ge 6$ (`F_{2,6,2}(6) = 6`) and $C_3 \ge 20$ (`T1`) $\implies$ `#135` `all_two_crossing_sum_bound` verbatim:
   $$\sum_{\{i,j\}\subset S_3} c_{ij} \;\ge\; 7\binom{b}{2} - \left\lfloor \frac{b}{2} \right\rfloor.$$

---

## 4. Section 4: Pure-Integer Exhaustive Profile Closure (`48,415` Profiles $\to$ `0` Survivors)

For each $n \in \{6, 12, 14, 16\}$, each $L \in \{1, \dots, \lfloor 15/(n-1)\rfloor\}$, each $F \in \{(n-1)L, \dots, 15\}$, and each $\Delta \in \{0, \dots, F - (n-1)L\}$, Section 4 exhaustively enumerates every non-increasing integer profile $w = (w_1 \ge \dots \ge w_n)$ ($w_i \le 6$) satisfying the general-$L$ slack-pinning identities of Section 2.2. Each profile is refuted in exact Python `int` arithmetic by either:
- (`a1`) Direct global Lemma A1 bound on $S_+$ when $F \ge 11$ and $|S_+| = n$,
- (`sum`) Direct pair-lower-bound sum $\sum_{i<j} \mathrm{pair\_lb}(F, w_i, w_j) > Z(8,n) + \Delta$,
- (`deg`) Single-vertex deletion contradiction $\sum_{j \ne i} \mathrm{pair\_lb}(F, w_i, w_j) > (Z(8,n) + \Delta) - Z(8,n-1) - \max(0, \Delta + L - w_i)$, or
- (`exact-int dual`) A stored exact-integer Farkas certificate $(D_{\mathrm{eff}}, \{(r, Y_r)\})$ with $D_{\mathrm{eff}} > 0$, $Y_r > 0$, $Z_e := D_{\mathrm{eff}} - \sum_{r : e \in S_r} Y_r \ge 0$ for every edge $e \in \binom{C}{2}$, and
  $$\sum_{r} Y_r\,\mathrm{rhs}_r + \sum_{e} Z_e\,\mathrm{lb}_e \;>\; D_{\mathrm{eff}}\,\big(Z(8, n) + \Delta\big),$$
  where the constraint rows $r$ consist strictly of the $n$ 1-vertex deletion rows, the $\binom{n}{3}$ triangle lower bounds (from `T1..T4_le5`, `H1..H5`, and $Z(8,3)=12$), and the Lemma A1 rows on $S_+, S_2, S_3$ from Section 3.3.

| Case | Feasible $L$ | Target $H(2,6,n)$ | $Z(8,n)$ | Total Profiles | `a1` | `sum` | `deg` | Exact-Int Duals | Survivors |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **$n = 6$** (Theorem 1, Unconditional) | $1, 2, 3$ | `108` | `72` | `7,310` (`6,442 + 867 + 1`) | `1,464` | `5,699` | `120` | `27` | **`0`** |
| **$n = 12$** (Theorem 2, Gap #1) | $1$ | `432` | `360` | `39,412` | `75` | `9,322` | `29,423` | `592` | **`0`** |
| **$n = 14$** (Theorem 2, Gap #2) | $1$ | `588` | `504` | `1,692` | `10` | `127` | `1,123` | `432` | **`0`** |
| **$n = 16$** (Theorem 2, Gap #3) | $1$ | `768` | `672` | `1` | `1` | `0` | `0` | `0` | **`0`** |
| **$2r \ge 18$** (`#129` Theorem 3) | none | $12r^2$ | $12r(r-1)$ | `0` (no feasible $L \ge 1$: $F \le 15 < 2r-1$) | — | — | — | `0` | **`0`** |
| **TOTAL** | — | — | — | **`48,415`** | `1,550` | `15,148` | `30,666` | **`1,051`** | **`0`** |

All `1,051` certificates in `k266_and_k26_alleven_farkas_certs.json.gz` are used (`0` unused, `0` missing, `0` floating-point literals). Hence both Theorem 1 and Theorem 2 hold. $\square$

---

## 5. End-to-End Verification Log

Executed cleanly in a single unbroken run on exact SHA-256 `9a164d09a23389523ad57fe94164ac127e9d98215f060dc1e76c84e82de08306` under pure-stdlib Python 3.12 with `-B -O -W error` (`exit 0`, **`254.51s`** wall clock on 2 threads, `3,127,284 KB` total LRAT checked):

```text
LRAT_CHECK=tools/bin/lrat-check python3 -B -O -W error neon/harborth/scripts/verify_k266_and_k26_alleven.py --jobs 2

=== Section 1: Explicit 3D Integer Spherical Geodesic Witnesses & Exact Algebra ===
  [PASS] Explicit 3D integer spherical geodesic K_{2,6, 6}: cr == 108 == H(2,6,6) (364 non-coplanar triples, 108 distinct crossing rays)
  [PASS] Explicit 3D integer spherical geodesic K_{2,6,12}: cr == 432 == H(2,6,12) (1140 non-coplanar triples, 432 distinct crossing rays)
  [PASS] Explicit 3D integer spherical geodesic K_{2,6,14}: cr == 588 == H(2,6,14) (1540 non-coplanar triples, 588 distinct crossing rays)
  [PASS] Explicit 3D integer spherical geodesic K_{2,6,16}: cr == 768 == H(2,6,16) (2024 non-coplanar triples, 768 distinct crossing rays)
  [PASS] #124 peeling, #129 even-step (F_max=15, 2r>=18 closed), and Z(8,k) identities verified (75 ms)
=== Section 2: 100-var X_0-Free K_{2, 6, 2} Tutte-Wu & 10/10 lrat-check F_{2, 6, 2} ===
  [PASS] 2A 100-var X_0-free K_{2,6,2} coset & exact S_6(B) invariance verified (5/5 generators)
    [LRAT VERIFIED] F_{2,6,2}(s<= 0, y<=11) UNSAT (   15 KB,    21 ms)
    [LRAT VERIFIED] F_{2,6,2}(s<= 1, y<=10) UNSAT (  146 KB,    31 ms)
    [LRAT VERIFIED] F_{2,6,2}(s<= 2, y<= 9) UNSAT (  877 KB,   102 ms)
    [LRAT VERIFIED] F_{2,6,2}(s<= 3, y<= 8) UNSAT ( 2717 KB,   299 ms)
    [LRAT VERIFIED] F_{2,6,2}(s<= 4, y<= 7) UNSAT ( 5809 KB,   668 ms)
    [LRAT VERIFIED] F_{2,6,2}(s<= 5, y<= 6) UNSAT (11973 KB,  1412 ms)
    [LRAT VERIFIED] F_{2,6,2}(s<= 7, y<= 5) UNSAT (71808 KB, 10481 ms)
    [LRAT VERIFIED] F_{2,6,2}(s<= 9, y<= 4) UNSAT (312307 KB, 50613 ms)
    [LRAT VERIFIED] F_{2,6,2}(s<=10, y<= 3) UNSAT (334559 KB, 54067 ms)
    [LRAT VERIFIED] F_{2,6,2}(s<=11, y<= 2) UNSAT (203140 KB, 31769 ms)
  [PASS] 2B 10/10 F_{2,6,2} lrat-check VERIFIED (943355 KB total, 84469 ms): F_{2,6,2}(0..12) = [12, 11, 10, 9, 8, 7, 6, 6, 5, 5, 4, 3, 0]
=== Section 3: Pure s2-j1 132/132 lrat-check K_{2, 2, 6} & K_{3, 2, 6} Lemmas ===
  [PASS] 3A Partition completeness & symmetry soundness verified for all 9 triangle lemmas + S1
    [LRAT VERIFIED]  24/132 proofs complete (112406 KB so far)
    [LRAT VERIFIED]  48/132 proofs complete (808232 KB so far)
    [LRAT VERIFIED]  72/132 proofs complete (1479388 KB so far)
    [LRAT VERIFIED]  96/132 proofs complete (1758073 KB so far)
    [LRAT VERIFIED] 120/132 proofs complete (2043014 KB so far)
    [LRAT VERIFIED] 132/132 proofs complete (2183929 KB so far)
  [PASS] 3B 132/132 pure s2-j1 lrat-check VERIFIED (2183929 KB total, 167822 ms)
=== Section 4: Pure-Integer Exhaustive Profile Closure (n = 6, 12, 14, 16) ===
  [PASS] EVEN n= 6 (H=108, Z= 72):  7310 profiles -> 0 SURVIVORS (a1=1464, sum=5699, deg=120, exact-int duals=27)
  [PASS] EVEN n=12 (H=432, Z=360): 39412 profiles -> 0 SURVIVORS (a1=75, sum=9322, deg=29423, exact-int duals=592)
  [PASS] EVEN n=14 (H=588, Z=504):  1692 profiles -> 0 SURVIVORS (a1=10, sum=127, deg=1123, exact-int duals=432)
  [PASS] EVEN n=16 (H=768, Z=672):     1 profiles -> 0 SURVIVORS (a1=1, sum=0, deg=0, exact-int duals=0)
  [PASS] ALL 48415 profiles across n in {6, 12, 14, 16} CLOSED with 0 survivors (1051/1051 exact-int duals verified in 2142 ms)!

==============================================================================
ALL 4 SECTIONS PASSED (142/142 lrat-check + 1,051/1,051 exact-int duals) in 254.51s!
  CERTIFIED Theorem 1: Unconditional Classical cr(K_{2, 6, 6}) = 108 = H(2, 6, 6).
  CERTIFIED Theorem 2: Zero-Gap All-Even K_{2, 6, 2r} Collapse (all even 2r >= 12).
==============================================================================
```

*(Note: `--skip-lrat` runs Sections 1, 2A, 3A, and 4 in **`2.56s`** for rapid auditing in read-only or solver-free sandboxes.)*
