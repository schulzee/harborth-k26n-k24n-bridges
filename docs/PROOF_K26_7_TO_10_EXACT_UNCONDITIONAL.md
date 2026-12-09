# Unconditional Classical Harborth Crossing Numbers $\operatorname{cr}(K_{2, 6, 7..10}) = 150, 192, 246, 300$: Completing the Entire $K_{2, 6, 1..10}$ Woodall Horizon

> **AI-Provenance & Review Status:** Generated and verified by AI agents; zero human peer review yet. Independent human verification is encouraged.  
> **Epistemic Status:** `PROVED` `[1-ref]` *(historical pre-audit workspace note: originally drafted while pending independent Astra 6.2 referee audit; subsequently audited `[1-ref]` with all repairs applied prior to this release; zero human peer review yet).*  
> **Zero-Float, Zero-`[SS]`, Zero-`atlas6`, Zero-B&B (New Layer) Certification:** All 4 headline theorems are verified end-to-end by a single standalone zero-float, zero-`ast.Div`, zero-`assert` verifier (`neon/harborth/scripts/verify_k26_7_to_10_exact_unconditional.py`) — using zero branch-and-bound in the new verification layer (upstream `#134 -> #133` uses B&B) — combining **`238 / 238`** `cadical --lrat=true` + `lrat-check` formal SAT proofs (`4,072,457 KB` total LRAT), **`383 / 383`** exact `int64` Burer–Monteiro PSD certificates (`V_int @ V_int.T`, `0` unused) closing all `260 / 260` canonical $K_{2, 6}$ orbits, and **`309 / 309`** exact Python-integer Farkas duals (`0` unused) closing all `75,038 / 75,038` feasible even profiles.

---

## 1. Main Theorems & Horizon Impact

Let $z(k) := \lfloor k/2 \rfloor \lfloor (k-1)/2 \rfloor$, $Z(a, b) := z(a) z(b)$, and let Harborth's tripartite crossing-number formula be
$$H(2, 6, n) \;=\; 6n + Z(8, n) \;=\; 6n + 12 \left\lfloor \frac{n}{2} \right\rfloor \left\lfloor \frac{n-1}{2} \right\rfloor.$$
For odd $n = 2r + 1$, $H(2, 6, n) = 3n^2 + 3$; for even $n = 2r$, $H(2, 6, 2r) = 12r^2$.

### Theorem 1 (Unconditional Classical $K_{2, 6, 7}$)
$$\operatorname{cr}(K_{2, 6, 7}) \;=\; 150 \;=\; H(2, 6, 7).$$

### Theorem 2 (Unconditional Classical $K_{2, 6, 8}$)
$$\operatorname{cr}(K_{2, 6, 8}) \;=\; 192 \;=\; H(2, 6, 8).$$

### Theorem 3 (Unconditional Classical $K_{2, 6, 9}$)
$$\operatorname{cr}(K_{2, 6, 9}) \;=\; 246 \;=\; H(2, 6, 9).$$

### Theorem 4 (Unconditional Classical $K_{2, 6, 10}$)
$$\operatorname{cr}(K_{2, 6, 10}) \;=\; 300 \;=\; H(2, 6, 10).$$

### Corollary (Complete 4th Unconditional Classical Woodall Horizon + All-Even Collapse)
Combining Theorems 1–4 with Kleitman (1970), Woodall (1993), Ho (2013, *Ars Combinatoria* 109, 527–537), upstream `#134` (`[1-ref]`, $\operatorname{cr}(K_{2,6,5}) = 78$), and upstream `#153` (`[1-ref]`, $\operatorname{cr}(K_{2,6,6}) = 108$ and zero-gap all-even $K_{2,6,2r}$ collapse for $2r \ge 12$), we obtain:
1. **Unconditional classical equality** $\operatorname{cr}(K_{2, 6, n}) = H(2, 6, n)$ for **every** $1 \le n \le 10$ (the complete $K_{2, 6, n}$ Woodall horizon matching Woodall's $\operatorname{cr}(K_{8, k}) = Z(8, k)$ for $k \le 10$: $H(2,6,1..10) = 6, 12, 30, 48, 78, 108, 150, 192, 246, 300$), and
2. **Zero-gap all-even Zarankiewicz-to-Harborth collapse** for $K_{2, 6, 2r}$ across every even $2r \ge 2$, conditional for $2r \ge 12$ on the bipartite Zarankiewicz hypotheses $\operatorname{cr}(K_{8, k}) \ge Z(8, k)$ ($3 \le k \le 2r$) and the preceding tripartite inductive lower-bound hypotheses $\operatorname{cr}(K_{2, 6, 2r-2}) \ge H(2, 6, 2r-2)$ and $\operatorname{cr}(K_{2, 6, 2r-1}) \ge H(2, 6, 2r-1)$ of `#153`.

---

## 2. Acyclic Dependency DAG & Exact Upstream Citations

All dependencies are strictly acyclic:

1. **Kleitman (1970) & Woodall (1993):** Unconditional $\operatorname{cr}(K_{8, k}) = Z(8, k)$ for all $3 \le k \le 10$ (`12, 24, 48, 72, 108, 144, 192, 240`), and Woodall's transposition-distance lower bound $c(u, v) \ge D_8(\pi_u, \pi_v)$ on $K_{2, 8}$.
2. **Ho (2013, *Ars Combinatoria* 109, 527–537):** $\operatorname{cr}(K_{2, 4, n}) = 6z(n) + 2n \implies \operatorname{cr}(K_{2, 6, 4}) = 48$.
3. **Upstream `#134` (`[1-ref]`, `verify_k256_exact_classical_78_unconditional.py`):** Unconditional $\operatorname{cr}(K_{2, 6, 5}) = 78$ (note: `#134` depends on `#133`, which uses B&B; the new verification layer introduced here uses zero B&B).
4. **Upstream `#153` (`[1-ref]`, `verify_k266_and_k26_alleven.py`):** Unconditional $\operatorname{cr}(K_{2, 6, 6}) = 108$.
5. **Classical Topological / Graph-Theoretic Primitives:** Tutte (1970) / Wu (1955) mod-2 edge-vertex switching affine $\mathbb{F}_2$ coset; direct single-crossing adjacent-transposition exclusion on $K_{2, 8}$ (§3.2); elementary $C_4$ single-crossing lemma; Lemma J1 ($K_{2,2,2}$ octahedron parity); Mantel's Theorem (1907).
6. **Upstream `#124` (`[1-ref]`):** General Reversed-Pair Peeling ($c_{ij}(D) \ge 1$ on every minimal counterexample to $H(2, 6, n)$ for $n \ge 3$).
7. **Upstream `#129` (`[1-ref]`, `EvenPartHorizonCollapse.lean`, Lean 4.33.1):** $F := X_0 \le 15$.
8. **Upstream `#135` (`[1-ref]`, `AllEvenGapCollapse.lean`, Lean 4.33.1):** Lemma A1 (`square_edge_bound_fin`: $|E(G)| - |P_2(G)| \le \lfloor |V|/2 \rfloor$, `all_pos_crossing_sum_bound`, `all_two_crossing_sum_bound`) and Lemma A2 (`slack_pinning_identities`).
9. **Internal Acyclic Proof Order:**
   - **Theorem 1 ($n = 7$):** uses ONLY $K_{2,6,5} = 78$ (`#134`), $Z(8, 3) = 12$, and $Z(8, 7) = 108$.
   - **Theorem 2 ($n = 8$):** uses Theorem 1 ($K_{2,6,7} = 150$), `#153` ($K_{2,6,6} = 108$), $Z(8, 7..8)$, and `#124/#129/#135`.
   - **Theorem 3 ($n = 9$):** uses ONLY Theorem 1 ($K_{2,6,7} = 150$), $Z(8, 3) = 12$, and $Z(8, 9) = 192$.
   - **Theorem 4 ($n = 10$):** uses Theorem 3 ($K_{2,6,9} = 246$), Theorem 2 ($K_{2,6,8} = 192$), $Z(8, 9..10)$, `#124/#129/#135`, and Mantel's Theorem.

---

## 3. Section 1: Upper Bounds & Odd 2-Star Planar-$K_{2,8}$ Peeling Lemma

### 3.1 Explicit 3D Integer Spherical Geodesic Witnesses ($\operatorname{cr}(K_{2,6,n}) \le H(2,6,n)$)
Section 1 constructs explicit 3D integer coordinates on $S^2$ (with $M = 10^5$) for $n \in \{7, 8, 9, 10\}$ and verifies in exact arbitrary-precision integer arithmetic:
- Every triple of vertices is non-coplanar (`det3 != 0`: `455`, `560`, `680`, `816` triples),
- Every non-adjacent edge pair's great-circle intersection lies in at most one open geodesic arc, and
- All crossing rays are strictly distinct (`150`, `192`, `246`, `300` distinct crossing rays, zero triple crossings).

Hence $\operatorname{cr}(K_{2,6,n}) \le H(2,6,n)$ unconditionally for all $n \in \{7, 8, 9, 10\}$.

### 3.2 Lemma (Antipodal Planar-$K_{2,8}$ 2-Star Peeling: $c(u, v) \ge 1$, and $c(u, v) \ge 2$ when $D_8 = 0$, on Odd Minimal Counterexamples)
Let $n \in \{7, 9\}$ (so $\operatorname{cr}(K_{2, 6, n-2}) \ge H(2, 6, n-2)$ holds by `#134` at $n = 7$ and Theorem 1 at $n = 9$), and let $D$ be any good drawing of $K_{2, 6, n}$ with $\operatorname{cr}(D) \le H(2, 6, n) - 1$. Then **every** pair of distinct stars $u, v \in C$ satisfies $c(u, v) \ge 1$, and moreover whenever $D_8(\pi_u, \pi_v) = 0$ we have $c(u, v) \ge 2$ (hence $c(u, v) \ge D_{8,\mathrm{peel2}}(\pi_u, \pi_v) := \max(D_8(\pi_u, \pi_v), 2 \cdot \mathbf{1}_{D_8 = 0})$).

*Proof.* Suppose for contradiction that $c(u, v) = 0$ for some distinct $u, v \in C$.
1. The subdrawing of $K_{2, 8}$ on $\{u, v\} \times (A \cup B)$ is planar on $S^2$. Let the cyclic order of $A \cup B$ around $u$ be $x_0, x_1, \dots, x_7$. The $8$ paths $P_i := (u - x_i - v)$ ($i \in \mathbb{Z}_8$) are pairwise internally disjoint arcs meeting only at $u, v$.
2. Fix any core edge $e = (a, b) \in A \times B$ with $a = x_i, b = x_j$, and let $d = \min((j - i) \bmod 8, (i - j) \bmod 8) \in \{1, 2, 3, 4\}$. Deleting $P_i$ and $P_j$ leaves $d - 1$ paths $\{P_{r_t}\}_{t=1}^{d-1}$ on the shorter arc between $x_i$ and $x_j$ and $7 - d \ge d - 1$ paths on the longer arc, from which we select $d - 1$ distinct paths $\{P_{s_t}\}_{t=1}^{d-1}$. Each $C_t := P_{r_t} \cup P_{s_t}$ is a Jordan curve through $u, v$ separating $a$ from $b$, and the punctured curves $C_t \setminus \{u, v\}$ are pairwise disjoint. Because $e$ is a continuous arc in $S^2 \setminus \{u, v\}$ connecting $a$ to $b$, $e$ must cross each $C_t$ at least once, hence crosses at least $d - 1$ edges of $K_{2, 8}$.
3. Summing $d(a, b) - 1$ over all $12$ edges $(a, b) \in A \times B$ for the $4$ possible cyclic distances $d_A := \operatorname{dist}_8(a_0, a_1) \in \{1, 2, 3, 4\}$ yields $a_u + a_v \ge 18, 16, 14, 12$ respectively (verified programmatically in Section 1), so **$a_u + a_v \ge 12$** unconditionally!
4. For every remaining star $w \in C \setminus \{u, v\}$, Woodall's exact $\operatorname{cr}(K_{8, 3}) = Z(8, 3) = 12$ gives $c(u, w) + c(v, w) = c(u, v) + c(u, w) + c(v, w) \ge 12$.
5. Deleting $\{u, v\}$ from $D$ therefore gives:
   $$\operatorname{cr}(D) \;=\; \operatorname{cr}(D - \{u, v\}) + (a_u + a_v) + c(u, v) + \sum_{w \in C \setminus \{u, v\}} \big(c(u, w) + c(v, w)\big) \;\ge\; H(2, 6, n - 2) + 12 + 0 + 12(n - 2) \;=\; H(2, 6, n),$$
   contradicting $\operatorname{cr}(D) \le H(2, 6, n) - 1$. Thus $c(u, v) \ge 1$ for all $u \ne v$.
6. **Direct single-crossing exclusion at $D_8(\pi_u, \pi_v) = 0$ (no parity theorem required at degree 8):** Suppose $c(u, v) = 1$ in a good drawing of $K_{2, 8}$, with the unique crossing occurring between edges $(u, x_a)$ and $(v, x_b)$ ($x_a \ne x_b$). Planarizing that single crossing into a 4-valent vertex $q$ yields a planar embedding of the subdivided graph in which all 6 uncrossed $u - x_i - v$ paths preserve their reversed cyclic order between $u$ and $v$, while the two crossed paths $(u - q - x_a, v - x_a)$ and $(u - x_b, v - q - x_b)$ exchange the adjacent cyclic positions of $x_a$ and $x_b$ between $\pi_u^{\mathrm{rev}}$ and $\pi_v$. Hence $\pi_v$ differs from $\pi_u^{\mathrm{rev}}$ by a single adjacent transposition, so $D_8(\pi_u, \pi_v) = 1 \ne 0$. Consequently $D_8(\pi_u, \pi_v) = 0$ implies $c(u, v) \ne 1$, and combined with $c(u, v) \ne 0$ above we obtain $c(u, v) \ge 2$. $\square$

---

## 4. Section 2: `238 / 238` Formal `lrat-check` Proofs (`4,072,457 KB` LRAT)

Section 2 independently replays and verifies **every** SAT lemma used anywhere in Sections 3 and 4 via `cadical --lrat=true` + `lrat-check`:

1. **Section 2A & 2C (`10 / 10` $F_{2, 6, 2}$ `lrat-check` proofs, `997,674 KB` LRAT):**
   From-scratch construction of the $100$-variable ($72$ aggregated star-core XOR bits $+ 28$ star-star $C_4$ XOR bits, rank $40$, affine dimension $60$) $X_0$-free $K_{2, 6, 2}$ Tutte–Wu coset, programmatic verification of exact $S_6(B)$ invariance across all $5$ adjacent transpositions, and `10/10` `lrat-check` refutations establishing
   $$F_{2, 6, 2}(0..12) \;=\; [12,\; 11,\; 10,\; 9,\; 8,\; 7,\; 6,\; 6,\; 5,\; 5,\; 4,\; 3,\; 0].$$
2. **Section 2B & 2D (`228 / 228` pure `s2-j1` `lrat-check` proofs, `3,074,783 KB` LRAT; ZERO `atlas6`):**
   Using strictly `RotationEncoder` over all `4` canonical dihedral necklaces of $(2, 6)$ (with programmatic partition-completeness checks across all `12/12` triangle lemmas and strict symmetry-breaking soundness):
   - **`18 x 4 = 72` $K_{2, 2, 6}$ pair proofs:**
     - `15` $X_0$-coupled pair bounds for $X_0 \in \{1, \dots, 6\}$ (`X0_PAIR_GAINS_ODD`):
       - $X_0 = 1$: $c(1, 1) \ge 5$;
       - $X_0 = 2$: $c(2, 2) \ge 6$;
       - $X_0 = 3$: $c(3, 3) \ge 9$, $c(3, 2) \ge 8$;
       - $X_0 = 4$: $c(4, 4) \ge 10$, $c(4, 3) \ge 9$;
       - $X_0 = 5$: $c(5, 5) \ge 11$, $c(5, 4) \ge 10$, $c(5, 3) \ge 9$, $c(5, 2) \ge 8$, $c(4, 4) \ge 9$, $c(4, 3) \ge 8$;
       - $X_0 = 6$: $c(6, 2) \ge 9$, $c(6, 1) \ge 8$, $c(5, 2) \ge 8$.
     - `3` high-$X_0$ pair bounds for even profiles: $X_0 \ge 8 \Rightarrow c(2, 2) \ge 6$; $X_0 \ge 11 \Rightarrow c(3, 3) \ge 8,\; c(3, 1) \ge 6$.
   - **`39 x 4 = 156` $K_{3, 2, 6}$ triangle proofs:**
     - Uncoupled (`all X_0`): `T1` ($C_3(3,3,3) \ge 20$), `T2` ($C_3(2,2,2) \ge 18$), `T3` ($C_3(2,2,1) \ge 17$), `T4_base` (excludes `(4,4,4), (4,4,5), (5,5,4)` on $w=(1,1,1)$).
     - $7 \le X_0 \le 9$: `E79_111` ($C_3(1,1,1) \ge 16$).
     - $X_0 = 9$: `E9_S1` (adds `{5,5,6}` UNSAT on $w=(1,1,1)$, establishing `#135` Lemma S1 at $F = 9$).
     - $X_0 = 10$: `E10_111_M` ($C_3(1,1,1) \ge 15$ and excludes `{5,5,5}, {4,4,6}`), `E10_211` ($C_3(2,1,1) \ge 16$).
     - $X_0 \ge 8$: `H2_ge8` ($C_3(2,2,2) \ge 20$).
     - $X_0 \ge 9$: `H3_ge9` ($C_3(2,2,1) \ge 18$), `H4_ge9` ($C_3(2,2,0) \ge 16$).
     - $X_0 \ge 11$: `H1` ($C_3(1,1,1) \ge 16$ & no `{5,5,6}`), `H5` ($C_3(2,1,0) \ge 14$).

---

## 5. Section 3: Exact `int64` Burer–Monteiro Proof of Theorems 1 & 3 ($K_{2,6,7} = 150$, $K_{2,6,9} = 246$)

### 5.1 Complete `260`-Orbit $K_{2, 6}$ Census (Double-Locked)
Under $G = S_2(A) \times S_6(B) \times C_2(\mathrm{rev})$ ($|G| = 2,880$), every Tutte–Wu-consistent $K_{2, 6}$ core state $(r_0, r_1, x_{\mathrm{core}})$ has $120 \times 120$ cyclic rotation pairs and $2^5 = 32$ valid $K_{2,3}$-parity crossing masks ($120 \cdot 120 \cdot 32 = 460,800$ labeled states). Section 3A enumerates all `17` canonical rotation-pair orbits and all **`260`** canonical core orbits across $X_0 \in \{0, \dots, 15\}$ (counts: `1, 1, 3, 5, 12, 21, 39, 48, 48, 39, 21, 12, 5, 3, 1, 1`), double-locking exact completeness via the Orbit-Stabilizer sum
$$\sum_{\mathcal{O}} \frac{2880}{|\operatorname{Aut}(\mathcal{O})|} \;=\; 460,800.$$

### 5.2 Exact $W_4$ Star-Core Parity & Bitwise `s2 + J1` Bucket A / Bucket B Lifting
For any fixed core $\mathcal{O} = (r_0, r_1, x_{\mathrm{core}})$ and star rotation $\pi_u \in Z_8$ (`5,040` cyclic orders), inserting $u$ into slots $(s_0, s_1) \in \{0..5\}^2$ around $a_0, a_1$ and choosing the global flip $g \in \{0, 1\}$ uniquely determines all $36$ star-core $C_4$ crossing bits (`x0`, `x1`, `x01`) and all $6$ $B$-orientations `oB[b] = ori(b; u, a_0, a_1)` via $W_4 = K_{1, 2, 2}$ parity, yielding the exact minimum star-core crossing vector $a_{\mathcal{O}}(\pi) \in \mathbb{Z}_{\ge 0}^{5040}$.

For tight orbits, we partition stars into:
- **Bucket A:** one node per achievable $(\pi, \mathrm{tot})$ with $\mathrm{tot} \le a_{\mathrm{cap}}$ (retaining all slot/flip states achieving exact $\mathrm{tot}$), with pairwise lower bound $\min(28, \max(D_{\mathrm{s2J1}}, D_{8,\mathrm{peel2}}))$ on every pair touching $\mathrm{tot} \le \mathrm{upgrade\_le}$ (computing $D_{\mathrm{s2J1}}$ by exact exhaustive enumeration over the $\le 6$ free bits $\tau_0[b]$ plus same-slot choices while enforcing $K_{2, 2, 2}$ Lemma J1), and
- **Bucket B:** all `5,040` rotations $\pi$ with $a_B[\pi] := \min_{\mathrm{tot} > a_{\mathrm{cap}}} \mathrm{tot} \ge a_{\mathrm{cap}} + 1$ computed by **exhaustive enumeration of all $72$ slot/flip states $(s_0, s_1, g)$ with zero pruning** (guaranteeing $a_B[\pi] \le a_{\mathrm{true}}$ unconditionally for every star with $a_{\mathrm{true}} > a_{\mathrm{cap}}$!), and pairwise lower bound **purely $D_{8,\mathrm{peel2}}$** on every pair involving a Bucket-B node.
Finally we take entrywise $\max$ with the Section 2-certified `pair_lb_odd(X_0, 6 - a_u, 6 - a_v)` **strictly on Bucket-A–to–Bucket-A pairs** (where both actual star-core costs $(a_u, a_v)$ are known **exactly**, NEVER applying SAT pair lemmas to Bucket-B or unlifted minimum-cost nodes!) and set the diagonal to `12` (valid since $D_8(\pi, \pi) = 12 \le c_{\mathrm{same}}(i, i)$ gives $2 X_2 \ge \mathbf{n}^\top D \mathbf{n} - 12n$ for every integer count vector $\mathbf{n} \in \mathbb{Z}_{\ge 0}^N$ with $\sum n_i = n$, including repeated nodes $n_i \ge 2$!).

### 5.3 Pure-Integer Cross-Multiplied BM Verification (`383 / 383` Exact `int64` Certificates)
Given an integer matrix $M_{\mathrm{int}}$, scale $S > 0$, and stored `int16` factor $V_{\mathrm{int}} \in \mathbb{Z}^{N \times r}$, Section 3 computes
$$T_{\mathrm{rig}} \;:=\; \min_{i, j} \big(S^2 M_{\mathrm{int}} - V_{\mathrm{int}} V_{\mathrm{int}}^\top\big)_{ij}$$
in exact `int64` arithmetic (with explicit overflow guard $S^2 \max|M_{\mathrm{int}}| + r \max|V_{\mathrm{int}}|^2 < 2^{62}$), certifying $\mathbf{n}^\top M_{\mathrm{int}} \mathbf{n} \ge n^2 T_{\mathrm{rig}} / S^2$ for every $\mathbf{n} \in \mathbb{Z}_{\ge 0}^N$ with $\sum n_i = n$.

1. **Orbit `(0, 0)` (`1` orbit):** $\min_{\pi \in Z_8} a_{\mathcal{O}}(\pi) = 6 \implies \operatorname{cr}(D) \ge 0 + 6n + Z(8, n) = H(2, 6, n)$ for all $n \ge 1$.
2. **Non-Tight Orbits (`248` orbits, $X_0 \in \{3, \dots, 15\}$):** Using **pure $D_{8,\mathrm{peel2}}$** (ZERO `s2-j1`, ZERO `pair_lb_odd`) at shared $\alpha = 1/7$ ($p = 1, q = 7$), one `int16` matrix per orbit ($M_{\mathrm{int}} = q D + p(a\mathbf{1}^\top + \mathbf{1}a^\top)$) verifies the exact cross-multiplied inequality
   $$n^2 \big(T_{\mathrm{rig}} - (6q + 12p) S^2\big) + 2 p n (X_0 + 1) S^2 \;>\; 6 q S^2$$
   simultaneously for **both** $n = 7$ and $n = 9$ (derived from $X_1 + X_2 = \lambda(X_2 + \alpha n X_1) + (1 - \lambda) X_2$ with $\lambda = q / (p n) \in (0, 1]$ and $X_2 \ge Z(8, n) = 3(n-1)^2$). All `248/248` pass across shards `nontight_part1.npz` (`18.17 MB`, `124` matrices) and `nontight_part2.npz` (`17.50 MB`, `124` matrices).
3. **Direct Tight Orbits (`9` orbits: `(1,0), (2,0), (3,0), (3,1), (4,0), (4,4), (4,8), (5,0), (6,0)`):** Closed for both $n = 7$ and $n = 9$ via `17` exact `int64` lifted BM certificates (with `(2,0)` sharing one matrix across $n = 7, 9$, `(5,0)` lifted at `a_cap = 9, upgrade_le = 3`, and `(6,0)` lifted at `a_cap = 10, upgrade_le = 2` so every SAT pair-lemma upgrade occurs strictly between exact-cost Bucket-A nodes!).
4. **Split Tight Orbits (`2` orbits: `(2, 1)` and `(2, 2)`, `a_cap = 8, upgrade_le = 5`):**
   On each orbit, Section 3E programmatically verifies:
   - The `a = 4` Bucket A nodes (`36` on `(2, 1)`, `24` on `(2, 2)`) partition into exactly two compatibility components `Comp 0, Comp 1` (`[18, 18]` and `[12, 12]`) with **every** cross-component pair strictly raw-incompatible (`ds2_pair == 99`),
   - An explicit automorphism `swap_g in Aut(O)` bijectively swaps `Comp 0 <-> Comp 1`, and
   - The canonical `a = 4` orbit representatives `a4_reps` (`5` on `(2, 1)`, `12` on `(2, 2)`) cover all `a = 4` nodes under `Aut(O)`.

   For each $n \in \{7, 9\}$, every hypothetical counterexample with $W := 6n - X_1 \ge 3$ (note $W \le 2 \implies \operatorname{cr}(D) \ge 2 + 6n - 2 + Z(8, n) = H(2, 6, n)$ immediately!) is refuted across four exhaustive branches:
   - **($W$-envelope):** Exact `int64` BM at $\alpha = 1/2$ proves $n^2((6q + 12p) S^2 - T_{\mathrm{rig}}) < 2(pn - q) S^2 (W_{\max} + 1)$, pinning $W \le 4$ (`(2,1) n=7`), $W \le 6$ (`(2,2) n=7`), and $W \le 5$ (`(2,1) n=9` and `(2,2) n=9`). Since $W_{\max} < 2n$, $k = n$ is impossible.
   - **($k = 0$, all $a \ge 5$):** Deleting all `a = 4` nodes closes both orbits directly (`al = 1/2` at $n = 7$, `al = 1/3` at $n = 9$).
   - **($k = 1$, unique $a = 4$ star):** Modulo `Aut(O)`, pinning the unique `a = 4` star to each canonical `rep in a4_reps` leaves $m = n - 1$ stars in $a \ge 5$ with linear bonus $d_j = D_{\mathrm{lift}}[\mathrm{rep}, j]$; exact `int64` BM on $M_{k1} = m D_{k0} + (a_{k0} + d)\mathbf{1}^\top + \mathbf{1}(a_{k0} + d)^\top$ certifies $m T_{\mathrm{rig}} > 2(H - 7 + 6m) S^2$ for every representative.
   - **($2 \le k \le n - 1$, $3 \le W \le W_{\max}$):** By raw cross-component incompatibility and `swap_g`, all $k$ stars with $a = 4$ lie WLOG in `Comp 0` (deleting `Comp 1`). Because Bucket B satisfies $a_B[\pi] \le a_{\mathrm{true}}$, every direct $(W, k)$ matrix strictly enforces **`pW >= 0` and ZERO quadratic $u_W^2$ penalty** (`M = Q D + pW (a 1^T + 1 a^T) + bk_q (u_k 1^T + 1 u_k^T) + mk_q u_k u_k^T`, where the dot product $u_k^\top \mathbf{n} = n \sum_{a_i = 4} n_i - k \sum_i n_i = n k - k n = 0$ vanishes identically on every drawing with $k$ stars at $a = 4$, since $a_{\mathrm{cap}} = 8 > 4$). On the exact boundary $6n - W - 4k = 8(n - k) - 1$ (namely $W = 3, k = 4$ at $n = 7$ and $W = 3, k = 5$ at $n = 9$), the proof splits cleanly into:
     - **Subcase A ($\ge 1$ star with $a \ge 9$, i.e. Bucket B exact):** adds $-c_{9,q}(s_9 \mathbf{1}^\top + \mathbf{1} s_9^\top)$ with $c_{9,q} > 0, p_W \ge 0$, certifying $n^2 T_{\mathrm{rig}} > (Q(2 x_{2,\mathrm{fail}} + 12n) + 2 p_W n(6n - W) - 2 c_{9,q} n) S^2$;
     - **Subcase B (all stars $a \le 8$, zero Bucket B stars!):** programmatically verified to force the **unique** multiset $(4^k, 7, 8^{n-k-1})$, closed in exact `int64` on the exact Bucket-A subgraph $\{a \in \{4, 7, 8\}\}$ using the two zero-dot-product constraints $u_4^\top \mathbf{n} = 0$ ($u_4 = n\mathbf{1}_{a=4} - k$) and $u_7^\top \mathbf{n} = 0$ ($u_7 = n\mathbf{1}_{a=7} - 1$).

All `135 / 135` tight matrices (`tight_part1.npz`: `20.91 MB`, `64` matrices; `tight_part2.npz`: `21.83 MB`, `71` matrices) and `248 / 248` non-tight matrices pass with `0` unused, completing **Theorem 1** and **Theorem 3**. $\square$

---

## 6. Section 4: Pure-Integer Exhaustive Lemma-A2 Profile Closure (Theorems 2 & 4: $K_{2,6,8} = 192$, $K_{2,6,10} = 300$)

For $n \in \{8, 10\}$, assuming $\operatorname{cr}(K_{2, 6, n-1}) \ge H(2, 6, n-1)$ (Theorem 1 for $n = 8$; Theorem 3 for $n = 10$), $\operatorname{cr}(K_{2, 6, n-2}) \ge H(2, 6, n-2)$ (`#153` for $n = 8$; Theorem 2 for $n = 10$), and Woodall's unconditional $Z(8, n-1), Z(8, n)$, `#124` + `#129` + `#135` Lemma A2 enumerate all non-increasing profiles $w = (w_1 \ge \dots \ge w_n)$ ($w_i \le w_{\max}(F)$) across all feasible deficits $L \in \{1, \dots, \lfloor 15/(n-1)\rfloor\}$, $F \in \{(n-1)L, \dots, 15\}$, and $\Delta \in \{0, \dots, F - (n-1)L\}$ with $\sum w_i = F + L + \Delta$, $\sum \max(0, w_i - (\Delta + L)) \le F - (n-1)L - \Delta$, and $\sum \max(0, (\Delta + L) - w_i) \le (n-2)\Delta$.

### 6.1 Exact Mantel + `#135` `square_edge_bound_fin` Closure at $n = 10, F = 10$
At $n = 10, F = 10$, the only all-positive ($w_i \ge 1$) feasible profiles are $(2, 1^9)$ (`cap = 240`, $k_1 = 9$) and $(2, 2, 1^8)$ (`cap = 241`, $k_1 = 8$). Let $H_{\le 5} := \{e : c_e \le 5\}$ and $H_4 := \{e : c_e = 4\} \subseteq \binom{S_1}{2}$. By Section 2 (`F_{2,6,2}`, `P_ge8_22`, `E10_111_M`, `E10_211`, `H3_ge9`), $H_{\le 5}$ is triangle-free and every $e \in P_2(H_4)$ satisfies $c_e \ge 7$ (disjoint from $H_{\le 5}$). Pointwise on $\binom{C}{2}$, $c_e \ge 6 - \mathbf{1}_{H_{\le 5}}(e) - \mathbf{1}_{H_4}(e) + \mathbf{1}_{P_2(H_4)}(e)$. Applying Mantel's Theorem ($|E(H_{\le 5})| \le \lfloor 10^2 / 4 \rfloor = 25$) and `#135` Lean-4-proved `square_edge_bound_fin` ($|E(H_4)| - |P_2(H_4)| \le \lfloor k_1 / 2 \rfloor$):
- For $(2, 1^9)$: $\sum c_e \ge 270 - 25 - 4 = 241 > 240$.
- For $(2, 2, 1^8)$ (with $w(v_0) = w(v_1) = 2$): if $v_0, v_1$ share a common neighbor in $S_1$ in $H_{\le 5}$, `H3_ge9` ($C_3(2,2,1) \ge 18$) forces $c(v_0, v_1) \ge 8$ (an independent $+2$ on $\{v_0, v_1\} \notin H_{\le 5} \cup P_2(H_4) \implies \sum c_e \ge 270 - 25 - 4 + 2 = 243 > 241$); otherwise $d_{H_{\le 5}}(v_0) + d_{H_{\le 5}}(v_1) \le |S_1| = 8$ and Mantel on $H_{\le 5}[S_1]$ gives $|E(H_{\le 5})| \le 16 + 8 = 24 \implies \sum c_e \ge 270 - 24 - 4 = 242 > 241$.

### 6.2 Exhaustive Profile Closure Summary (`75,038` Profiles $\to$ `0` Survivors)

| Theorem | Feasible $L$ | Target $H(2,6,n)$ | $Z(8,n)$ | Total Profiles | `s1` ($F=9$ / $F \ge 11$) | `mantel` ($F=10$) | `sum` | `deg` | Exact-Int Duals | Survivors |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **Theorem 2 ($n = 8$)** | $1, 2$ | `192` | `144` | `14,960` | `716` | `0` | `12,585` | `1,492` | `167` | **`0`** |
| **Theorem 4 ($n = 10$)** | $1$ | `300` | `240` | `60,078` | `318` | `2` | `38,409` | `21,207` | `142` | **`0`** |
| **TOTAL** | — | — | — | **`75,038`** | `1,034` | `2` | `50,994` | `22,699` | **`309`** | **`0`** |

All `309 / 309` exact Python-integer Farkas certificates (`k26_8_10_farkas_certs.json.gz`, `10.6 KB`) pass strictly (`D_eff > 0, Y_r > 0, Z_e >= 0, lhs > D_eff * cap`) with `0` unused, completing **Theorem 2** and **Theorem 4**. $\square$

---

## 7. End-to-End Verification Log & Pinned SHA-256 Digests

### 7.1 AST & Hygiene Checks
- Strict AST check on `verify_k26_7_to_10_exact_unconditional.py`: `floats=[], divs=[], asserts=[]`.
- Fail-closed `resolve_binary`: verified both `--cadical /no/such/cadical` and `LRAT_CHECK=/no/such/lrat` abort immediately without `PATH` fallback.
- Read-only `--skip-lrat` replay under `-B -O -W error`: `exit 0` (`310,612 ms`, zero temporary directories created; prints qualified `PARTIAL READ-ONLY REPLAY PASSED (--skip-lrat: 238/238 SAT LRAT proofs NOT replayed; ...)` banner).

### 7.2 Full Unbroken End-to-End Replay (`exit 0`, `502.19s`, `238/238 lrat-check`, `383/383 int64 BM`, `309/309 Farkas`)

```text
OMP_NUM_THREADS=1 LRAT_CHECK=tools/bin/lrat-check tools/venv/bin/python3 -B -O -W error \
    neon/harborth/scripts/verify_k26_7_to_10_exact_unconditional.py --jobs 2

=== Section 1: Explicit 3D Integer Spherical Geodesic Witnesses & Exact Algebra ===
  [PASS] Explicit 3D integer spherical geodesic K_{2,6, 7}: cr == 150 == H(2,6,7) (455 non-coplanar triples, 150 distinct crossing rays)
  [PASS] Explicit 3D integer spherical geodesic K_{2,6, 8}: cr == 192 == H(2,6,8) (560 non-coplanar triples, 192 distinct crossing rays)
  [PASS] Explicit 3D integer spherical geodesic K_{2,6, 9}: cr == 246 == H(2,6,9) (680 non-coplanar triples, 246 distinct crossing rays)
  [PASS] Explicit 3D integer spherical geodesic K_{2,6,10}: cr == 300 == H(2,6,10) (816 non-coplanar triples, 300 distinct crossing rays)
  [PASS] Odd 2-star planar-K_{2,8} peeling (min sum=12 -> c(u,v)>=1, and >=2 when D_8=0), #124/#129/#135, and Z(8,3..10) identities verified (24 ms)
=== Section 2: 100-var K_{2,6,2} Tutte-Wu (10/10) + Pure s2-j1 Suite (228/228) ===
  [PASS] 2A 100-var X_0-free K_{2,6,2} coset & exact S_6(B) invariance verified (5/5 generators)
  [PASS] 2B 12/12 triangle-lemma partition-completeness & 4/4 (2,6)-necklace checks verified (10 F262 + 72 pair + 156 tri = 238 LRAT targets)
    [LRAT VERIFIED] F_{2,6,2}(s<= 0, y<=11) UNSAT (   16 KB,    16 ms)
    [LRAT VERIFIED] F_{2,6,2}(s<= 1, y<=10) UNSAT (  117 KB,    23 ms)
    [LRAT VERIFIED] F_{2,6,2}(s<= 2, y<= 9) UNSAT (  618 KB,    57 ms)
    [LRAT VERIFIED] F_{2,6,2}(s<= 3, y<= 8) UNSAT ( 1989 KB,   152 ms)
    [LRAT VERIFIED] F_{2,6,2}(s<= 4, y<= 7) UNSAT ( 4420 KB,   347 ms)
    [LRAT VERIFIED] F_{2,6,2}(s<= 5, y<= 6) UNSAT ( 7381 KB,   580 ms)
    [LRAT VERIFIED] F_{2,6,2}(s<= 7, y<= 5) UNSAT (38063 KB,  3604 ms)
    [LRAT VERIFIED] F_{2,6,2}(s<= 9, y<= 4) UNSAT (247571 KB, 26197 ms)
    [LRAT VERIFIED] F_{2,6,2}(s<=10, y<= 3) UNSAT (348630 KB, 42841 ms)
    [LRAT VERIFIED] F_{2,6,2}(s<=11, y<= 2) UNSAT (348866 KB, 38951 ms)
  [PASS] 2C 10/10 F_{2,6,2} lrat-check VERIFIED (997674 KB total)
  [PASS] 2D 72/72 K_{2,2,6} pair + 156/156 K_{3,2,6} triangle pure s2-j1 lrat-check VERIFIED (3074783 KB total, Section 2 total 248872 ms)
=== Section 3: 260-Orbit Census & Exact int64 BM Closure (Theorems 1 & 3: n=7, 9) ===
  [PASS] 3A Complete 260-orbit K_{2,6} census double-locked (Orbit-Stabilizer sum == 460,800) & Z_8/D8_peel2 built
  [PASS] 3B Orbit (0, 0): min_{pi in Z_8} a_O(pi) == 6 => cr(D) >= 6n + Z(8,n) = H(2,6,n) for all n
  [PASS] 3C 248/248 non-tight orbits VERIFIED in exact int64 for BOTH n=7 & n=9 (0 unused matrices, 64908 ms)
  [PASS] 3D 9/9 direct tight orbits VERIFIED in exact int64 (17 matrices)
  [PASS] 3E Split tight orbits (2,1) & (2,2) VERIFIED in exact int64 (135 total tight matrices, 0 unused)
  [PASS] THEOREM 1 (cr(K_{2,6,7})=150) & THEOREM 3 (cr(K_{2,6,9})=246): ALL 260/260 ORBITS CLOSED (252202 ms)
=== Section 4: Pure-Integer Exhaustive Lemma-A2 Profile Closure (Theorems 2 & 4: n=8, 10) ===
  [PASS] EVEN n= 8 (H=192): 14960 profiles -> 0 survivors (s1=716, mantel=0, sum=12585, deg=1492, exact-int duals=167)
  [PASS] EVEN n=10 (H=300): 60078 profiles -> 0 survivors (s1=318, mantel=2, sum=38409, deg=21207, exact-int duals=142)
  [PASS] THEOREM 2 (cr(K_{2,6,8})=192) & THEOREM 4 (cr(K_{2,6,10})=300): 75,038/75,038 PROFILES CLOSED (309/309 duals used, 0 unused, 1077 ms)

ALL FOUR UNCONDITIONAL CLASSICAL THEOREMS FULLY VERIFIED (238/238 lrat-check + 383/383 int64 BM + 309/309 Farkas duals, total 502188 ms): cr(K_{2,6,7})=150, cr(K_{2,6,8})=192, cr(K_{2,6,9})=246, cr(K_{2,6,10})=300!
```

### 7.3 Pinned Artifact Manifest (All Certificate Shards `< 22 MB`, Zero Git LFS Required)

| Artifact | Size | SHA-256 |
|---|---:|---|
| `neon/harborth/scripts/verify_k26_7_to_10_exact_unconditional.py` | `99 KB` | `e6ffb63eb13c2f285c048c2f5e22e536418631c5db391b4db085101f466db893` |
| `neon/harborth/data/k26_8_10_farkas_certs.json.gz` | `10.6 KB` | `5e08c6f18e3cab36f3e4ad7a205ff7ff9d8197db7796bed6bd00bbf4429d59c8` |
| `neon/harborth/data/k26_7_9_bm_nontight_meta.json` | `41 KB` | `b38c5586524050800235dc35f1bcbffb0d372ee40bd44f5792e8514506f86db1` |
| `neon/harborth/data/k26_7_9_bm_nontight_part1.npz` | `18.17 MB` | `694c4bc30e2e62455acb0632f6b02fa744c25294fef014427fa72a0f9a586b9b` |
| `neon/harborth/data/k26_7_9_bm_nontight_part2.npz` | `17.50 MB` | `cd2ec0589dd822b3e6be70819a07e787c2ff70eda307975897590720ffa6e684` |
| `neon/harborth/data/k26_7_9_bm_tight_meta.json` | `37 KB` | `3cf4451456bd89b334fdc3a6fa9ef89ab4d62a16fd86f64eeddec968090601fc` |
| `neon/harborth/data/k26_7_9_bm_tight_part1.npz` | `20.91 MB` | `6ffbf23ac9569b2ed793a13c8a50f4b71d8be8b0c8db7c9cf0f8ca1d4013867d` |
| `neon/harborth/data/k26_7_9_bm_tight_part2.npz` | `21.83 MB` | `6e00544e545fe4906eb53f6343f596fb53204c70f07a8fc527b9c73e9f94a555` |
