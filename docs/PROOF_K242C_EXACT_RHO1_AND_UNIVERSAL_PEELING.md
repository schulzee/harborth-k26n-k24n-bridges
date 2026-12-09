# Exact Coupled Geometric-Mean Stability on $K_{2, 4, 2c}$ ($\rho_A \le 1$ for All $c \ge 1$) and Universal Crossing-Free Pair Peeling for All $K_{2a, 2b, 2c}$

**Epistemic status:** `PROVED` **`[1-ref]`** (independent Astra 6.2 adversarial audit `REFEREE_K242C_EXACT_RHO1_R2_ASTRA.md`: `ACCEPT WITH MINOR REPAIRS`, zero arithmetic/code defects, all 5 final scope/wording polishes applied; AI-generated, zero human peer review yet)  
**Standalone zero-float verifier:** [`../verifiers/verify_k242c_exact_rho1_and_universal_peeling.py`](../verifiers/verify_k242c_exact_rho1_and_universal_peeling.py) (100% Python stdlib, 0 floats, 0 true divisions `/`, 0 `assert`s, 0 external binaries; `python3 -B -O -W error` pass in `~5.4 s`)  
**Exact-integer certificate bundle:** [`../certificates/k242c_exact_rho1_certs.json.gz`](../certificates/k242c_exact_rho1_certs.json.gz) (`589,965` bytes / `576.1 KiB`, SHA-256 `47f7cf7d6b5bb76c935e5f24ebf771a9fec609928858e3e6b413cc3682cb365c`, exact integer Cholesky factors $L_{\mathrm{int}}$ with $Q_L \in \{64, 128\}$, zero floating-point tokens)

---

## 1. Main Results

For any good drawing $D$ of an even complete tripartite graph $K_{2a, 2b, 2c}$ ($a, b, c \ge 1$) with vertex partition $(A, B, C)$ of sizes $(2a, 2b, 2c)$, recall the Harborth crossing decomposition:
$$\operatorname{cr}(D) - H(2a, 2b, 2c) \;=\; F_{BC}(D) + E_A(D) - W_A(D),$$
where:
- $F_{BC}(D) := X_{BC}(D) - Z(2b, 2c) = X_{BC}(D) - b(b-1)c(c-1)$ is the bipartite $K_{2b, 2c}$ excess,
- $E_A(D) := \big(X_{AB}(D) - a(a-1)b(b-1)\big) + \big(X_{AC}(D) - a(a-1)c(c-1)\big) + \big(d_A(D) - 2ba(a-1)c\big)$ is the $A$-sector crossing excess (for $a = 1$, $E_A(D) = X_{AB}(D) + d_A(D) + X_{AC}(D) \ge 0$),
- $W_A(D) := -\delta_B(D) - \delta_C(D) = \big(2ab(b-1)c - c_{BA}(D)\big) + \big(2abc(c-1) - c_{CA}(D)\big)$ is the $A$-deficit in the mixed $(AB, BC)$ and $(AC, BC)$ sectors.

For every real $\lambda > 0$, define the weighted quadratic stability functional
$$Q_\lambda(D) \;:=\; \lambda F_{BC}(D) + \frac{1}{\lambda} E_A(D) - W_A(D),$$
so that for $E_A(D), F_{BC}(D) \ge 0$, the Coupled Geometric-Mean Stability inequality $W_A(D) \le 2\sqrt{E_A(D)\, F_{BC}(D)}$ ($\rho_A(D) \le 1$) is equivalent to $Q_\lambda(D) \ge 0$ for all $\lambda > 0$.

### Theorem 1 (Universal Weighted Parity-Cut Perfect-Square Identity, All $a, b \ge 1$)
For integers $a, b \ge 1$ ($m := 2a + 2b$) and any real $\lambda > 0$, let $Z_m$ be the set of cyclic rotations of $A \cup B$ ($|A| = 2a,\; |B| = 2b$), anchored at vertex $0 \in A$. For any $(\pi, \sigma) \in Z_m \times Z_m$, let $T_{\pi, \sigma}$ be the set of integer triples $(X_{BB}, c_{CA}, X_{AA})$ obtained from the $2^{m-1}$ parity-cut vectors $z(s) := o(\pi) \oplus o(\sigma) \oplus \mathbf{1}_{\mathrm{nz}} \oplus \mathrm{cut}(s)$ ($s \in \{0, 1\}^m$ with $s_0 = 0$), where $o(\pi)_{ij} = \mathbf{1}[\pi^{-1}(i) < \pi^{-1}(j)]$ for $1 \le i < j < m$ (and $0$ when $i = 0$), $\mathbf{1}_{\mathrm{nz}}$ is the indicator of all non-anchor pairs $1 \le i < j < m$, and $\mathrm{cut}(s)_{ij} = s_i \oplus s_j$. Define the **weighted parity-cut matrix** $D_m^{(\lambda)}$ on $Z_m \times Z_m$ by
$$D_m^{(\lambda)}(\pi, \sigma) \;:=\; \min_{(x_{BB}, x_{AB}, x_{AA}) \in T_{\pi, \sigma}} \Big(\lambda\, x_{BB} + x_{AB} + \frac{1}{\lambda}\, x_{AA}\Big).$$
*(Note: at $\lambda = 1$ and $m = 6$, $D_6^{(1)}$ coincides entrywise with the classical Woodall cyclic-transposition antidistance matrix $D_6$; at $m = 8$, $D_8^{(1)}$ is a strictly weaker entrywise lower bound on classical Woodall $D_8$, differing on $24$ entries of the identity-anchored row.)*

Then for **every** $a, b \ge 1$, **every** $\pi \in Z_m$, and **every** real $\lambda > 0$:
$$D_m^{(\lambda)}(\pi, \pi) \;=\; \lambda\, b(b - 1) + 2ab + \frac{1}{\lambda}\, a(a - 1),$$
which equals **twice** the exact Harborth $(C, C)$-pair baseline of $Q_\lambda(D)$ on $K_{2a, 2b, 2c}$. Moreover, for every reversed pair $(\pi, \pi^{\mathrm{rev}})$ and every $\sigma \in Z_m$,
$$D_m^{(\lambda)}(\pi, \sigma) + D_m^{(\lambda)}(\pi^{\mathrm{rev}}, \sigma) \;\ge\; D_m^{(\lambda)}(\pi, \pi).$$

### Theorem 2 (Universal Crossing-Free Pair Peeling Theorem, All $a, b \ge 1,\; c \ge 2$)
Let $D$ be **any** good drawing of $K_{2a, 2b, 2c}$ ($a, b \ge 1,\; c \ge 2$), and suppose $\{u, v\} \subset C$ is a **crossing-free pair** ($c_{uv}(D) = 0$, i.e., no edge incident to $u$ crosses any edge incident to $v$). Then:
1. $c_{BA}(u) + c_{BA}(v) \ge 2a\, b(b - 1)$,
2. $d_A(u) + d_A(v) \ge 2b\, a(a - 1)$,
3. For **every** real $\lambda > 0$,
   $$Q_\lambda(D) \;\ge\; Q_\lambda(D - \{u, v\}).$$

In particular, for every $a, b \ge 1$ and every $\lambda > 0$ (including Harborth's conjecture at $\lambda = 1$), assuming $Q_\lambda \ge 0$ holds at the base case $c = 1$, any minimal-order counterexample $D$ to $Q_\lambda(D) \ge 0$ over all $c \ge 1$ has $c \ge 2$ and satisfies $c_{uv}(D) \ge 1$ for every pair $\{u, v\} \subset C$, and $c_{uv}(D) \ge 2a + 2b - 1$ on every reversed pair ($\pi_v = \pi_u^{\mathrm{rev}}$).

### Theorem 3 (Exact Coupled Geometric-Mean Stability on All $K_{2, 4, 2c}$, $c \ge 1$)
For **every** integer $c \ge 1$ and **every** good drawing $D$ of $K_{2, 4, 2c}$,
$$W_A(D) \;\le\; 2\sqrt{E_A(D)\, F_{BC}(D)} \qquad \big(\rho_A(D) \le 1 \text{ exact}\big).$$

**Corollary (Twin-Cloned $K_{2a, 4, 2c}$ Drawings):** For every $a, c \ge 1$ and every good drawing $D$ of $K_{2, 4, 2c}$, the twin-cloned drawing $D[a, 1, 1]$ of $K_{2a, 4, 2c}$ satisfies Harborth's Conjecture unconditionally:
$$\operatorname{cr}(D[a, 1, 1]) - H(2a, 4, 2c) \;=\; a^2 E_A(D) + F_{BC}(D) - a W_A(D) \;\ge\; \Big(a\sqrt{E_A(D)} - \sqrt{F_{BC}(D)}\Big)^2 \;\ge\; 0.$$

*(Scope precision: Theorem 3 certifies nonnegativity of the $3 \times 3$ sector quadratic form $M_{\mathrm{sec}}(D)$ on symmetric rays $(t, s, t)$ with $t, s \ge 0$; it does **not** by itself imply full asymmetric $3 \times 3$ copositivity of $M_{\mathrm{sec}}(D)$ over all $(t_1, s, t_2) \in \mathbb{R}_{\ge 0}^3$, which remains separate.)*

This sharpens the previous unconditional bound $\rho_A \le \sqrt{10/9} \approx 1.054093$ (`#34`) all the way to the sharp constant **exact `1`**, while simultaneously eliminating all SAT lifts for $c \ge 2$, all `S^2-atlas6` / `Lemma J1` dependencies, and all finite-$c$ thresholds.

---

## 2. Proofs of Theorems 1 and 2 (Self-Contained, All $a, b, c$)

### Proof of Theorem 1
When $\pi_u = \pi_v = \pi$, the parity-cut vector is $z(s) = \mathbf{1}_{\mathrm{nz}} \oplus \mathrm{cut}(s)$ with $s_0 = 0$. Defining $s' \in \{0, 1\}^m$ by $s'_0 := 1$ and $s'_i := s_i$ for $i \ge 1$, we have for every $0 \le i < j < m$:
- if $i = 0$: $z(s)_{0j} = 0 \oplus s_j = 1 \oplus s'_0 \oplus s'_j$;
- if $i \ge 1$: $z(s)_{ij} = 1 \oplus s_i \oplus s_j = 1 \oplus s'_i \oplus s'_j$.

Thus $z(s)$ is the exact indicator of **same-side** pairs under the bipartition $s' \in \{0, 1\}^m$! Letting $r_A \in \{0, \dots, 2a\}$ and $r_B \in \{0, \dots, 2b\}$ denote the counts of $A$- and $B$-vertices on side $0$ of $s'$, we obtain
$$x_{BB} = \binom{r_B}{2} + \binom{2b - r_B}{2}, \qquad x_{AA} = \binom{r_A}{2} + \binom{2a - r_A}{2}, \qquad x_{AB} = r_A r_B + (2a - r_A)(2b - r_B).$$
Substitute $r_B = b + x$ ($x \in \{-b, \dots, b\}$) and $r_A = a + y$ ($y \in \{-a, \dots, a\}$). Then:
$$\binom{b+x}{2} + \binom{b-x}{2} = b(b-1) + x^2, \qquad \binom{a+y}{2} + \binom{a-y}{2} = a(a-1) + y^2,$$
$$(a+y)(b+x) + (a-y)(b-x) = 2ab + 2xy.$$
Therefore,
$$\lambda x_{BB} + x_{AB} + \frac{1}{\lambda} x_{AA} \;=\; \Big(\lambda\, b(b - 1) + 2ab + \frac{1}{\lambda}\, a(a - 1)\Big) \;+\; \Big(\sqrt{\lambda}\, x + \frac{1}{\sqrt{\lambda}}\, y\Big)^2.$$
The squared term is $\ge 0$ for all $(x, y)$ and vanishes at the integer point $x = y = 0$ (i.e. $r_A = a,\; r_B = b$). Hence $D_m^{(\lambda)}(\pi, \pi) = \lambda b(b-1) + 2ab + \frac{1}{\lambda} a(a-1)$.

For the reversed-pair triangle inequality: under anchor-$0$ normalization, reversing $\pi$ flips every **non-anchor** orientation bit $o(\pi)_{ij}$ ($1 \le i < j < m$) while keeping anchor bits $0$, so $o(\pi) \oplus o(\pi^{\mathrm{rev}}) = \mathbf{1}_{\mathrm{nz}}$. If $s_1, s_2 \in \{0, 1\}^m$ realize $D_m^{(\lambda)}(\pi, \sigma)$ and $D_m^{(\lambda)}(\pi^{\mathrm{rev}}, \sigma)$ via $z_1 = o(\pi) \oplus o(\sigma) \oplus \mathbf{1}_{\mathrm{nz}} \oplus \mathrm{cut}(s_1)$ and $z_2 = o(\pi^{\mathrm{rev}}) \oplus o(\sigma) \oplus \mathbf{1}_{\mathrm{nz}} \oplus \mathrm{cut}(s_2)$, then their XOR cancels $o(\sigma)$ and yields
$$z_1 \oplus z_2 \;=\; \big(o(\pi) \oplus o(\pi^{\mathrm{rev}})\big) \oplus \mathrm{cut}(s_1 \oplus s_2) \;=\; \mathbf{1}_{\mathrm{nz}} \oplus \mathrm{cut}(s_1 \oplus s_2),$$
which is a valid parity-cut vector for the diagonal pair $(\pi, \pi)$ (with cut $s_1 \oplus s_2$). Applying the Hamming triangle inequality $|z_1 \oplus z_2| \le |z_1| + |z_2|$ independently to each of the three disjoint pair blocks $(BB, AB, AA)$ with nonnegative weights $(\lambda, 1, 1/\lambda)$ gives
$$D_m^{(\lambda)}(\pi, \sigma) + D_m^{(\lambda)}(\pi^{\mathrm{rev}}, \sigma) \;\ge\; D_m^{(\lambda)}(\pi, \pi). \qquad \square$$

### Proof of Theorem 2
Assume $c_{uv}(D) = 0$ for $\{u, v\} \subset C$. Then the induced $K_{2, m}$ on $\{u, v\} \times (A \cup B)$ is drawn planarly, so $\pi_v = \pi_u^{\mathrm{rev}}$, and for every $a' \in A$ and $\{b_i, b_j\} \subset B$,
$$\operatorname{ori}_u(a', b_i, b_j) + \operatorname{ori}_v(a', b_i, b_j) \;\equiv\; 1 \pmod 2.$$
For any fixed $a' \in A$ and $\{b_i, b_j\} \subset B$, the $5$-edge graph $K_4 - (b_i, b_j)$ on $\{a', u, b_i, b_j\}$ has **two** independent edge pairs (the two opposite matchings of the $4$-cycle $(a', b_i, u, b_j)$); its total crossing count $\theta_{u, a'}(b_i, b_j)$ sums both and satisfies the $K_4 - e$ parity identity
$$\theta_{u, a'}(b_i, b_j) \;\equiv\; 1 + \operatorname{ori}_{a'}(u, b_i, b_j) + \operatorname{ori}_u(a', b_i, b_j) \pmod 2,$$
and likewise for $v$. Adding the two congruences mod $2$ cancels $\operatorname{ori}_u + \operatorname{ori}_v \equiv 1$ and yields
$$\theta_{u, a'}(b_i, b_j) + \theta_{v, a'}(b_i, b_j) \;\equiv\; 1 + \operatorname{ori}_{a'}(u, b_i, b_j) + \operatorname{ori}_{a'}(v, b_i, b_j) \pmod 2.$$
Around $a'$, the two rays $(a', u)$ and $(a', v)$ partition the cyclic order of the $2b$ rays to $B$ into two arcs of sizes $k_{a'}$ and $2b - k_{a'}$. Every pair $\{b_i, b_j\}$ lying in the **same** arc satisfies $\operatorname{ori}_{a'}(u, b_i, b_j) = \operatorname{ori}_{a'}(v, b_i, b_j)$, forcing $\theta_{u, a'}(b_i, b_j) + \theta_{v, a'}(b_i, b_j) \equiv 1 \pmod 2$ and hence $\ge 1$. Summing over all $\binom{2b}{2}$ pairs and all $2a$ vertices $a' \in A$:
$$c_{BA}(u) + c_{BA}(v) \;\ge\; \sum_{a' \in A} \Big(\binom{k_{a'}}{2} + \binom{2b - k_{a'}}{2}\Big) \;=\; \sum_{a' \in A} \big(b(b - 1) + (k_{a'} - b)^2\big) \;\ge\; 2a\, b(b - 1).$$
Swapping $A \leftrightarrow B$ gives the symmetric bound $d_A(u) + d_A(v) \ge 2b\, a(a - 1)$.

Finally, deleting $\{u, v\}$ from $C$ ($c \mapsto c - 1$) decreases the $c_{BA}$ baseline by $2ab(b-1)$, the $d_A$ baseline by $2ba(a-1)$, and the $(C, C)$-pair baseline by $2(c-1)\, D_m^{(\lambda)}(\pi_u, \pi_u)$. Since $P_\lambda(u, v) = 0$ and each of the $2(c - 1)$ remaining vertices $w \in C \setminus \{u, v\}$ satisfies $P_\lambda(u, w) + P_\lambda(v, w) \ge D_m^{(\lambda)}(\pi_u, \pi_w) + D_m^{(\lambda)}(\pi_u^{\mathrm{rev}}, \pi_w) \ge D_m^{(\lambda)}(\pi_u, \pi_u)$ by Theorem 1, every term in $Q_\lambda(D) - Q_\lambda(D - \{u, v\})$ is nonnegative for all $\lambda > 0$.

For the reversed-pair lower bound in a minimal counterexample ($c \ge 2$): if $\pi_v = \pi_u^{\mathrm{rev}}$, then $o(\pi_u) \oplus o(\pi_v) \oplus \mathbf{1}_{\mathrm{nz}} = 0$, so the $C_4$ crossing-parity bits between stars $u$ and $v$ form a cut $\mathrm{cut}(s)$ of $K_m$ separating $r$ vertices from $m - r$ vertices ($0 \le r \le m$). Since $c_{uv}(D) \ge 1$ excludes the empty cut ($r \in \{0, m\}$), we have $1 \le r \le m - 1$ and hence
$$c_{uv}(D) \;\ge\; |\mathrm{cut}(s)| \;=\; r(m - r) \;\ge\; m - 1 \;=\; 2a + 2b - 1. \qquad \square$$

---

## 3. Proof of Theorem 3 (Exact $\rho_A \le 1$ on All $K_{2, 4, 2c}$, $c \ge 1$)

### Step 1: Unconditional Window Reduction to $\lambda \in [1/2, 1]$
Let $D$ be any good drawing of $K_{2, 4, 2c}$ ($c \ge 1$). We have $E_A(D) = X_{AB} + d_A + X_{AC} \ge 0$ trivially, and $F_{BC}(D) = X_{BC} - Z(4, 2c) \ge 0$ unconditionally by **Kleitman (1970)** ($\operatorname{cr}(K_{4, 2c}) = Z(4, 2c)$).
- If $W_A(D) \le 0$, then $W_A(D) \le 2\sqrt{E_A F_{BC}}$ holds trivially.
- **Upper cap ($W_A \le 2 F_{BC}$):** Deleting $a_1$ (resp. $a_0$) leaves a drawing of $K_{1, 4, 2c}$. By **Huang–Zhao (2008)** (*Discrete Math.* 308 (2008), 1634–1638, $\operatorname{cr}(K_{1, 4, 2c}) = H(1, 4, 2c) = Z(4, 2c) + 2c^2$), summing over $a_0, a_1 \in A$ gives $2 F_{BC} - W_A \ge 0$, i.e., $W_A \le 2 F_{BC}$.
- **Lower cap ($W_A \le 4 E_A$):** By the self-contained Two-Color Semicircle Cap (`#12`), $W_A \le 4 E_A$.

Hence if $W_A > 0$, then $E_A > 0$ and $F_{BC} > 0$, and the unique minimizer $\lambda^* = \sqrt{E_A / F_{BC}}$ satisfies:
- if $\lambda^* \ge 1$ ($F_{BC} \le E_A$), then $W_A \le 2 F_{BC} \le 2\sqrt{E_A F_{BC}}$;
- if $\lambda^* \le 1/2$ ($F_{BC} \ge 4 E_A$), then $W_A \le 4 E_A \le 2\sqrt{E_A F_{BC}}$.

Thus it suffices to prove $Q_\lambda(D) \ge 0$ for all $\lambda \in [1/2, 1]$ and all $c \ge 1$.

### Step 2: Base Case $c = 1$ ($K_{2, 4, 2}$)
At $c = 1$, $F_{BC} = X_{BC} \ge 0$, $E_A = X_{AB} + d_A + X_{AC} \ge 0$, and $W_A = 4 - c_{BA} - c_{CA} \le 4$. Note that $W_A \le 2\sqrt{E_A F_{BC}}$ is equivalent to the impossibility of
$$W_A > 0 \quad\text{and}\quad W_A^2 > 4 E_A F_{BC}$$
(when $W_A \le 0$, the unsquared inequality $W_A \le 2\sqrt{E_A F_{BC}}$ holds trivially). In Section 1 of [`verify_k242c_exact_rho1_and_universal_peeling.py`](../verifiers/verify_k242c_exact_rho1_and_universal_peeling.py), the $27$-row Tutte–Wu $\mathbb{F}_2$ parity system on the $106$ independent edge pairs ($53$ complementary $C_4$ pairs) of $K_{2, 4, 2}$ is constructed from scratch and proven **100% UNSAT** for $(W_A > 0 \land W_A^2 > 4 E_A F_{BC})$ via pure-Python exact GF(2) projection and meet-in-the-middle in `~9 ms` (zero external SAT solver):
- Case (a) $F_{BC} = 0,\; W_A \ge 1$ ($\le 3$ crossings in $W$): eliminating the $15$ $E_A$ $C_4$-pairs yields an $8$-dimensional pure-$(W, F_{BC})$ parity check with $0$ solutions;
- Case (b) $E_A = 0,\; W_A \ge 1$ ($\le 3$ crossings in $W$): eliminating the $6$ $F_{BC}$ $C_4$-pairs yields a $15$-dimensional pure-$(W, E_A)$ parity check with $0$ solutions;
- Case (c) $E_A \ge 1,\; F_{BC} \ge 1$: all $8$ violating triples $(4 - W_A, E_A, F_{BC})$ with $W_A \in \{1, 2, 3, 4\}$ and $W_A^2 > 4 E_A F_{BC}$ have $0$ solutions.

Thus $W_A(D) \le 2\sqrt{E_A(D) F_{BC}(D)}$, and hence $Q_\lambda(D) \ge 0$ for all $\lambda > 0$, holds unconditionally at $c = 1$.

### Step 3: Strong Induction ($c \ge 2$) via Peeling, $k_\lambda \le 0$ Split, and Global Parity Invariant $\Psi_6$
Let $D$ be a minimal-order ($c \ge 2$) counterexample to $Q_\lambda(D) \ge 0$ for some $\lambda \in [1/2, 1]$. By Theorem 2, every $\{u, v\} \subset C$ has $c_{uv}(D) \ge 1$, and every reversed pair ($\pi_v = \pi_u^{\mathrm{rev}}$, $m = 6$) has nonzero cut size $X_{BB}(u, v) + c_{CA}(u, v) + X_{AC}(u, v) \ge m - 1 = 5$. Since $\frac{1}{\lambda} \ge 1 \ge \lambda$ for all $\lambda \in [1/2, 1]$, every reversed pair satisfies
$$P_\lambda(u, v) \;=\; \lambda X_{BB}(u, v) + c_{CA}(u, v) + \frac{1}{\lambda} X_{AC}(u, v) \;\ge\; \lambda\big(X_{BB} + c_{CA} + X_{AC}\big) \;\ge\; 5\lambda \;>\; 2\lambda.$$
Consequently, for every rotation pair $(\pi, \sigma) \in Z_6 \times Z_6$, replacing **only** the excluded zero triple $(0, 0, 0)$ (which occurs solely on reversed pairs $\sigma = \pi^{\mathrm{rev}}$) by the conservative lower-bound triple $(2, 0, 0)$ (weight $2\lambda$):
$$T^{\mathrm{peel}}_{\pi, \sigma} \;:=\; \begin{cases} \big(T_{\pi, \sigma} \setminus \{(0, 0, 0)\}\big) \cup \{(2, 0, 0)\} & \text{if } (0, 0, 0) \in T_{\pi, \sigma}\;\; (\text{i.e., } \sigma = \pi^{\mathrm{rev}}), \\ T_{\pi, \sigma} & \text{otherwise}, \end{cases}$$
defines the **peeled weighted parity-cut matrix**
$$M_{\mathrm{peel}}^{(\lambda)}(\pi, \sigma) \;:=\; \min_{(a, b, c) \in T^{\mathrm{peel}}_{\pi, \sigma}} \Big(\lambda a + b + \frac{1}{\lambda} c\Big),$$
satisfying $P_\lambda(u, v) \ge M_{\mathrm{peel}}^{(\lambda)}(\pi_u, \pi_v)$ for every pair $\{u, v\} \subset C$ in $D$ (leaving all non-reversed pairs untouched at their exact parity-cut lower bound!).

Let $y \in \mathbb{Z}_{\ge 0}^{120}$ be the rotation count vector of $C$ ($\sum_i y_i = 2c$), and define:
- the **actual** $A$-deficit $k_\lambda := (-\delta_B) - \frac{1}{\lambda} d_A = \sum_{u \in C} \big(2 - c_{BA}(u) - \frac{1}{\lambda} d_A(u)\big)$, and
- its **rotation-wise upper bound** $h_\lambda := d_\lambda^T y = \sum_{i=1}^{120} y_i\, d_{\lambda, i}$, where $d_{\lambda, i} := \max_{(c, d) \in F_i} \big(2 - c - \frac{1}{\lambda} d\big)$ maximizes over the parity-compatible relaxation set $F_i$ (`feas_raw` for raw-certified cores, or `feas_g` for $\Psi_6$-fibered cores), which is a sound superset of all geometrically realizable $(c_{BA}, d_A)$ pairs for rotation $\pi_i$ in that core/fiber. Because $F_i$ contains every realizable pair, $k_\lambda \le h_\lambda$ holds unconditionally.

Now split into two cases:
- **Branch $k_\lambda \le 0$:** Rewrite $Q_\lambda(D) = \frac{1}{\lambda} X_{AB} - k_\lambda + \big(\lambda F_{BC} + \frac{1}{\lambda} X_{AC} - (-\delta_C)\big)$. By `#12` / Corollary 1.1 of `PROOF_K242C_TRIPLE_POINT_DESTRUCTION_AND_ASYMPTOTIC_GEOM_MEAN.md` ($-\delta_C \le 2\sqrt{X_{AC} F_{BC}}$, unconditional via Kleitman $K_{4, 2c}, K_{5, 2c}$ + self-contained $-\delta_C \le 4 X_{AC}$), the parenthesized term is $\ge 0$ for all $\lambda > 0$, giving $Q_\lambda(D) \ge 0$.
- **Branch $k_\lambda > 0$:** Then $h_\lambda \ge k_\lambda > 0$ as well (which also forces $X_{AB} \ge 1$, since on the $X_{AB} = 0$ core $d_{\lambda, i} \le 0$ everywhere). Using Theorem 1 ($M_{\mathrm{peel}}^{(\lambda)}(\pi, \pi) = D_6^{(\lambda)}(\pi, \pi) = 2\lambda + 4$), the linear diagonal terms $-c(2\lambda + 4)$ cancel identically:
  $$Q_\lambda(D) \;\ge\; \frac{1}{\lambda} X_{AB} - k_\lambda + \frac{1}{2}\, y^T\big(M_{\mathrm{peel}}^{(\lambda)} - (\lambda + 2) J\big) y.$$
  Whenever the certificate establishes
  $$y^T\big(M_{\mathrm{peel}}^{(\lambda)} - (\lambda + 2) J\big) y \;\ge\; \frac{\lambda}{2 X_{AB}} (d_\lambda^T y)^2 \;=\; \frac{\lambda}{2 X_{AB}} h_\lambda^2 \qquad \forall y \in \mathbb{R}_{\ge 0}^{120} \text{ with } d_\lambda^T y > 0,$$
  we immediately obtain
  $$Q_\lambda(D) \;\ge\; \frac{X_{AB}}{\lambda} - k_\lambda + \frac{\lambda h_\lambda^2}{4 X_{AB}} \;=\; \frac{\lambda}{4 X_{AB}}\Big(h_\lambda - \frac{2 X_{AB}}{\lambda}\Big)^2 + (h_\lambda - k_\lambda) \;\ge\; 0,$$
  since both terms are nonnegative!

To certify this quadratic inequality over ALL $K_{2, 4}$ cores and ALL continuous $\lambda \in [1/2, 1]$:
1. **All `13` canonical $K_{2, 4}$ core orbits:** Fixing $r_0 = (2, 3, 4, 5)$ WLOG by $S_4(B)$-transitivity, all $48$ valid $(r_1, x_m)$ states satisfying Woodall's $4$ $K_{2, 3}$ parity equations reduce under $S_2(A) \times S_4(B) \times C_2(\text{mirror})$ to **exactly `13` canonical core orbits**.
2. **Global parity invariant $\Psi_6 \in \mathbb{F}_2^6$:** On $K_{2, 4, 2}$, eliminating the $30$ $X_2$ and $12$ $X_0$ crossing bits from the $47$-row $\mathbb{F}_2$ system (`27` Tutte–Wu rows + `20` Woodall $K_{2, 6}$ triple-orientation rows) produces `25` pure symmetric $(u, v)$ equations $L_r(X_{1u}, \operatorname{ori}_u) = L_r(X_{1v}, \operatorname{ori}_v)$ with right-hand side $0$. Row-reducing on the $16$ $C_4$-flip columns isolates **`6` independent $C_4$-flip parity functionals $\Psi_6(u) \in \mathbb{F}_2^6$** that must take the **exact same $6$-bit value $\gamma \in \mathbb{F}_2^6$ for every vertex $u \in C$** in $D$.
3. **Continuous-$\lambda$ Exact-Integer Bernstein-PSD Certification:** Multiplying by $\lambda > 0$ sets $\tilde{d}_i(\lambda) := \lambda d_{\lambda, i} = \max_{(c, d) \in F_i} ((2 - c)\lambda - d)$. On each of the **two** rational intervals $[\lambda_a, \lambda_b] \in \{[1/2, 3/5],\; [3/5, 1]\}$ (covering all real $\lambda \in [1/2, 1]$ contiguously with zero gaps):
   - $\tilde{d}_i(\lambda)$ is verified **exact affine** on $[\lambda_a, \lambda_b]$ (a single $(c^*, d^*) \in F_i$ attains the maximum at both endpoints $\lambda_a, \lambda_b$).
   - Each cell $(i, j)$ of $\lambda M_{\mathrm{peel}}^{(\lambda)} - (\lambda^2 + 2\lambda) J$ is lower-bounded entrywise across all $t \in [0, 1]$ ($\lambda(t) = (1-t)\lambda_a + t\lambda_b$) by the exact degree-2 Bernstein polynomial $M_0 B_0(t) + M_1 B_1(t) + M_2 B_2(t)$ taking the entrywise minimum of each Bernstein coefficient across all triples $(a, b, c) \in T^{\mathrm{peel}}_{ij}$.
   - With exact integer vectors $u_a, u_b \in \mathbb{Z}_{\ge 0}^{120}$ ($\tilde{u}(t) = \frac{1}{Q_u}((1-t) u_a + t u_b) \ge 0$) and exact integer lower-triangular matrices $L_0, L_1, L_2 \in \mathbb{Z}^{120 \times 120}$ ($S_k := \frac{1}{Q_L^2} L_k L_k^T \succeq 0$ **by definition**), the verifier checks in **100% exact Python integer arithmetic** that
     $$D_{\mathrm{tot}} \Big(A_k - \operatorname{RLT}_k(u_a, u_b) - \frac{1}{Q_L^2} L_k L_k^T\Big) \;\ge\; 0 \qquad \text{entrywise for } k \in \{0, 1, 2\},$$
     where $A_k = M_k - \frac{1}{2 X_{AB}} D_k$.

Across all `13` canonical $K_{2, 4}$ cores (`Section 4` of the verifier):
- **`4` cores** (`X_AB = 0 (000000)`, `X_AB = 3 (000111)`, `X_AB = 4 (011110)`, `X_AB = 4 (101101)`) satisfy $\tilde{d}(\lambda) \le 0$ on $[1/2, 1]$ (**INSTANT**).
- **`5` cores** (`X_AB = 2 (010010)`, `X_AB = 2 (000110)`, `X_AB = 3 (001011)`, `X_AB = 3 (101100)`, `X_AB = 4 (101011)`) pass **RAW** (unfibered, `10` exact-integer intervals).
- **`4` cores** (`X_AB = 1 (000001)`, `X_AB = 2 (001100)`, `X_AB = 5 (011111)`, `X_AB = 6 (111111)`) pass via $\Psi_6$ (`9` exact $\operatorname{Aut}(\text{core})$-orbits = `18` exact-integer intervals), with every single one of the $64$ $\Psi_6$-fibers explicitly verified to be either $\tilde{d} \le 0$ or mapped by an explicit $\operatorname{Aut}(\text{core})$ isometry preserving both `feas_g` and `cell_triples`.

Total: **`28 / 28` exact-integer $L_{\mathrm{int}} L_{\mathrm{int}}^T$ intervals covering `13 / 13` canonical cores and all continuous $\lambda \in [1/2, 1]$**, completing the proof of Theorem 3. $\square$

---

## 4. Honest Scope & Generalization Barriers

To keep all scope boundaries explicit:
1. **Scalar $\rho_A \le 1$ vs Full $3 \times 3$ Sector Copositivity:**
   - Theorem 3 proves the exact scalar stability inequality $W_A(D) \le 2\sqrt{E_A(D) F_{BC}(D)}$ ($\rho_A(D) \le 1$) and Harborth's Conjecture for all **twin-cloned drawings** $D[a, 1, 1]$ of $K_{2a, 4, 2c}$ ($a, c \ge 1$).
   - It does **not** prove full asymmetric $3 \times 3$ copositivity of $M_{\mathrm{sec}}(D)$ over arbitrary $(t_1, s, t_2) \in \mathbb{R}_{\ge 0}^3$, nor does the present proof cover arbitrary **non-two-pole** drawings of $K_{2a, 4, 2c}$ ($a \ge 2$).
   - However, **Theorem 1** (Universal Weighted Parity-Cut Perfect-Square Identity) holds for all $a, b \ge 1$ and $\lambda > 0$, and **Theorem 2** (Universal Crossing-Free Pair Peeling) holds unconditionally for **every** arbitrary good drawing of **every** $K_{2a, 2b, 2c}$ with $a, b \ge 1,\; c \ge 2$ and every $\lambda > 0$.
2. **$K_{2, 6, 2c}$ ($b = 3$, $D_8^{(\lambda)}$):**
   - Theorems 1 and 2 transfer verbatim ($D_8^{(\lambda)}(\pi, \pi) = 6\lambda + 6$, $c_{BA}(u) + c_{BA}(v) \ge 12$, $Q_\lambda(D) \ge Q_\lambda(D - \{u, v\})$ for all $c \ge 2,\; \lambda > 0$).
   - Two concrete barriers separate $b = 3$ from $b = 2$:
     1. At $m = 8, \lambda = 1$, the parity-cut matrix $D_8^{(1)}$ is strictly weaker than the classical Woodall cyclic adjacent-transposition matrix $D_8$ (differing on $24$ entries of the identity-anchored row), and even classical Woodall $D_8$ is **strictly non-copositive** against $6J$: our explicit `#129` / `#132` witnesses achieve $461/77 < 6$ (`PROOF_EVEN_PART_HORIZON_COLLAPSE.md`) and $59{,}959/10{,}018 < 6$ at 3-body Level-3 (`verify_d7_d8_3body_barrier.py`).
     2. For the upper cap $\lambda \ge 1$, $K_{1, 6, 2c}$ is currently open (unlike $K_{1, 4, 2c}$ proved by Huang–Zhao 2008).

---

## 5. Reproduction & Audit Command

```bash
python3 -B -O -W error neon/harborth/scripts/verify_k242c_exact_rho1_and_universal_peeling.py
```

Expected output (`~5.4 s`, exit code `0`):
- `[PASS] Section 1: Base case c=1 (K_{2,4,2}) (W_A > 0 and W_A^2 > 4 E_A F_BC) 100% UNSAT via pure-Python GF(2) (dim_a=8, dim_b=15, 8 triples in Case c)`
- `[PASS] Section 2: Universal Weighted Parity-Cut & Peeling identities + 120x120 reversed-pair triangle verified`
- `[PASS] Section 3: Reconstructed 13 canonical K_{2,4} cores (48 states) & Psi_6 global invariant`
- `[PASS] Section 4: ALL 13/13 canonical K_{2,4} cores CERTIFIED over continuous lambda in [1/2, 1] (4 instant + 5 raw + 4 Psi_6 cores = 14 tasks, 28 exact-int L*L^T intervals)`
- `ALL CHECKS PASSED (0 floats, 0 true-divisions, 0 asserts, 0 external binaries)`
