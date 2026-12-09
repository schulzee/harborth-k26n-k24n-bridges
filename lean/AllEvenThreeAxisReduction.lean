/-
Harborth Conjecture — Unconditional 3-Axis All-Even Reduction Theorem &
Exact Cut-Minus-Pair / K_{2,m,N} Identities (Pure-Kernel Lean 4.33.1)

Formalizes the tripartite parity-counting reduction (the tripartite analogue of
Kleitman's 1970 bipartite parity-counting reduction, generalizing `HarborthCore.cor_6_4_k444_lower_bound`):

1. `z_add` & `H_eq_cut_minus_pair_add` / `H_eq_cut_minus_pair_int`:
   For ALL `l, m, n : ℕ`:
     `H l m n = Z l (m + n) + Z m (l + n) + Z n (l + m) - Z l m - Z l n - Z m n`.
2. `H_all_even_three_axis`:
   For ALL `a, b, c ≥ 1` (using exact `HarborthCore.H`):
     `(2a + 2b + 2c - 4) * H (2a) (2b) (2c)
        = 2a * H (2a - 1) (2b) (2c) + 2b * H (2a) (2b - 1) (2c) + 2c * H (2a) (2b) (2c - 1)`.
3. `IndepPairCrossingSystem` & `four_endpoint_deletion_sum`:
   Universal 4-endpoint double-counting lemma for ANY non-negative weight function on
   independent edge pairs (covering BOTH classical `cr` on good drawings AND `iocr` on
   arbitrary drawings, with ZERO Zarankiewicz assumption!):
     `(l + m + n - 4) * S.total = ∑ u ∈ A, S.delA u + ∑ v ∈ B, S.delB v + ∑ w ∈ C, S.delC w`.
4. `all_even_three_axis_reduction` (**Unconditional 3-Axis All-Even Reduction Theorem**):
   For ALL `a, b, c ≥ 1` (automatically `a + b + c ≥ 3`), if Harborth holds on all single-vertex
   deletions at `(2a - 1, 2b, 2c)`, `(2a, 2b - 1, 2c)`, and `(2a, 2b, 2c - 1)`, then
   `H (2a) (2b) (2c) ≤ S.total`.
5. `threeAxisDelta`, `threeAxisDelta_all_even`, `general_three_axis_deficit_bound`, &
   `threeAxisDelta_odd_benchmarks`:
   General deficit inequality `(l + m + n - 4) * L ≤ Δ(l, m, n)` with `Δ(2a, 2b, 2c) = 0`,
   and exact odd benchmarks `Δ(3,4,5) = 38`, `Δ(4,4,5) = 32`, `Δ(4,5,5) = 72`, `Δ(5,5,5) = 72`.
6. `dimS_two_eq_H_nat`:
   Exact `K_{2, m, N}` polynomial-space dimension identity `Z (m + 2) (N + 2) - m * N = H 2 m N`
   for all `m, N : ℕ`.

Abstraction boundary: `IndepPairCrossingSystem` models crossings as a weight function `w : P → ℕ`
on a finite index type `P` of independent edge pairs each having 4 distinct endpoints in
`Fin l ⊕ (Fin m ⊕ Fin n)`. For classical `cr`, this applies directly to any simple (good) drawing
(where adjacent edges do not cross); for `iocr`, it applies to every generic drawing by restricting
to odd-crossing independent edge pairs (`w p ∈ {0, 1}`).

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

import Mathlib.Tactic

open scoped BigOperators

namespace Harborth.MainConjecture

/-! ### 0. Self-Contained Zarankiewicz and Harborth Formulas -/

/-- Zarankiewicz factor `z(k) = floor(k/2) * floor((k-1)/2)`. -/
def z (k : ℕ) : ℕ := (k / 2) * ((k - 1) / 2)

/-- Zarankiewicz number `Z(M, N) = z(M) * z(N)`. -/
def Z (M N : ℕ) : ℕ := z M * z N

/-- Harborth conjectured crossing number formula `H(l, m, n)`. -/
def H (l m n : ℕ) : ℕ :=
  z m * z n + z l * (m * n / 2) +
  z l * z n + z m * (l * n / 2) +
  z l * z m + z n * (l * m / 2)

lemma z_even (r : ℕ) : z (2 * r) = r * (r - 1) := by
  unfold z
  have h1 : 2 * r / 2 = r := by omega
  have h2 : (2 * r - 1) / 2 = r - 1 := by omega
  rw [h1, h2]

lemma z_odd (r : ℕ) : z (2 * r + 1) = r * r := by
  unfold z
  have h1 : (2 * r + 1) / 2 = r := by omega
  have h2 : (2 * r + 1 - 1) / 2 = r := by omega
  rw [h1, h2]

/-! ### 1. Exact Cut-Minus-Pair Identity and `K_{2, m, N}` Dimension Identity -/

/-- Universal Zarankiewicz addition identity `z(x + y) = z(x) + z(y) + (x * y) / 2` for all `x, y : ℕ`. -/
theorem z_add (x y : ℕ) : z (x + y) = z x + z y + x * y / 2 := by
  rcases Nat.even_or_odd x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
  rcases Nat.even_or_odd y with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · have hx : a + a = 2 * a := by omega
    have hy : b + b = 2 * b := by omega
    rw [hx, hy]
    have hxy : 2 * a + 2 * b = 2 * (a + b) := by ring
    have hdiv : 2 * a * (2 * b) / 2 = 2 * a * b := by
      have : 2 * a * (2 * b) = 2 * (2 * a * b) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by omega)]
    rw [hxy, hdiv, z_even a, z_even b, z_even (a + b)]
    rcases a with _ | a' <;> rcases b with _ | b'
    · simp
    · simp
    · simp
    · have h1 : a' + 1 + (b' + 1) - 1 = a' + b' + 1 := by omega
      simp only [Nat.add_sub_cancel, h1]; ring
  · have hx : a + a = 2 * a := by omega
    rw [hx]
    have hxy : 2 * a + (2 * b + 1) = 2 * (a + b) + 1 := by ring
    have hdiv : 2 * a * (2 * b + 1) / 2 = a * (2 * b + 1) := by
      rw [mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
    rw [hxy, hdiv, z_even a, z_odd b, z_odd (a + b)]
    rcases a with _ | a'
    · simp
    · simp only [Nat.add_sub_cancel]; ring
  · have hy : b + b = 2 * b := by omega
    rw [hy]
    have hxy : 2 * a + 1 + 2 * b = 2 * (a + b) + 1 := by ring
    have hdiv : (2 * a + 1) * (2 * b) / 2 = (2 * a + 1) * b := by
      have : (2 * a + 1) * (2 * b) = 2 * ((2 * a + 1) * b) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by omega)]
    rw [hxy, hdiv, z_odd a, z_even b, z_odd (a + b)]
    rcases b with _ | b'
    · simp
    · simp only [Nat.add_sub_cancel]; ring
  · have hxy : 2 * a + 1 + (2 * b + 1) = 2 * (a + b + 1) := by ring
    have hdiv : (2 * a + 1) * (2 * b + 1) / 2 = 2 * a * b + a + b := by
      have : (2 * a + 1) * (2 * b + 1) = 2 * (2 * a * b + a + b) + 1 := by ring
      omega
    rw [hxy, hdiv, z_odd a, z_odd b, z_even (a + b + 1)]
    simp only [Nat.add_sub_cancel]; ring

/-- Exact cut-minus-pair identity over `ℕ` (written without truncated subtraction) for ALL `l, m, n : ℕ`:
`H l m n + Z l m + Z l n + Z m n = Z l (m + n) + Z m (l + n) + Z n (l + m)`. -/
theorem H_eq_cut_minus_pair_add (l m n : ℕ) :
    H l m n + Z l m + Z l n + Z m n = Z l (m + n) + Z m (l + n) + Z n (l + m) := by
  unfold H Z
  rw [z_add m n, z_add l n, z_add l m]
  ring

/-- Exact cut-minus-pair identity over `ℤ` for ALL `l, m, n : ℕ`:
`H(l, m, n) = Z(l, m + n) + Z(m, l + n) + Z(n, l + m) - Z(l, m) - Z(l, n) - Z(m, n)`. -/
theorem H_eq_cut_minus_pair_int (l m n : ℕ) :
    (H l m n : ℤ) =
      (Z l (m + n) : ℤ) + (Z m (l + n) : ℤ) + (Z n (l + m) : ℤ)
      - (Z l m : ℤ) - (Z l n : ℤ) - (Z m n : ℤ) := by
  have h := H_eq_cut_minus_pair_add l m n
  omega

/-- Exact `K_{2, m, N}` polynomial-space dimension identity for ALL `m, N : ℕ`:
`H 2 m N + m * N = Z (m + 2) (N + 2)` and `Z (m + 2) (N + 2) - m * N = H 2 m N`. -/
theorem dimS_two_eq_H_nat (m N : ℕ) :
    H 2 m N + m * N = Z (m + 2) (N + 2) ∧ Z (m + 2) (N + 2) - m * N = H 2 m N := by
  have h2 : z 2 = 0 := rfl
  have hm : z (m + 2) = z m + m := by
    rw [z_add m 2, h2]
    have : m * 2 / 2 = m := by omega
    omega
  have hN : z (N + 2) = z N + N := by
    rw [z_add N 2, h2]
    have : N * 2 / 2 = N := by omega
    omega
  have hadd : H 2 m N + m * N = Z (m + 2) (N + 2) := by
    unfold H Z
    rw [h2, hm, hN]
    have h1 : 2 * N / 2 = N := by omega
    have h2' : 2 * m / 2 = m := by omega
    rw [h1, h2']
    ring
  exact ⟨hadd, by omega⟩

/-! ### 2. Exact All-Even 3-Axis Algebraic Identity for `HarborthCore.H` -/

/-- Symmetry of `H` in its arguments (`H l m n = H m l n` and `H l m n = H n m l`). -/
lemma H_comm_12 (l m n : ℕ) : H l m n = H m l n := by
  unfold H
  rw [mul_comm m l]
  ring

lemma H_comm_13 (l m n : ℕ) : H l m n = H n m l := by
  unfold H
  rw [mul_comm n m, mul_comm n l, mul_comm m l]
  ring

/-- Exact single-vertex decrement along an even axis `2a` (`a ≥ 1`) when the other two axes are even:
`H(2a, 2b, 2c) = H(2a - 1, 2b, 2c) + (a - 1) * (z(2b) + z(2c) + 2bc) + b * z(2c) + c * z(2b)`. -/
lemma H_even_sub_pred_a (a b c : ℕ) (ha : 1 ≤ a) :
    H (2 * a) (2 * b) (2 * c) =
      H (2 * a - 1) (2 * b) (2 * c) +
      (a - 1) * (z (2 * b) + z (2 * c) + 2 * b * c) +
      b * z (2 * c) + c * z (2 * b) := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  have hodd : 2 * (a' + 1) - 1 = 2 * a' + 1 := by omega
  have hsub : a' + 1 - 1 = a' := by omega
  rw [hodd, hsub]
  unfold H
  rw [z_even (a' + 1), z_odd a']
  simp only [Nat.add_sub_cancel]
  have hd1 : 2 * b * (2 * c) / 2 = 2 * b * c := by
    have : 2 * b * (2 * c) = 2 * (2 * b * c) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by omega)]
  have hd2 : 2 * (a' + 1) * (2 * c) / 2 = 2 * (a' + 1) * c := by
    have : 2 * (a' + 1) * (2 * c) = 2 * (2 * (a' + 1) * c) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by omega)]
  have hd3 : 2 * (a' + 1) * (2 * b) / 2 = 2 * (a' + 1) * b := by
    have : 2 * (a' + 1) * (2 * b) = 2 * (2 * (a' + 1) * b) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by omega)]
  have hd4 : (2 * a' + 1) * (2 * c) / 2 = (2 * a' + 1) * c := by
    have : (2 * a' + 1) * (2 * c) = 2 * ((2 * a' + 1) * c) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by omega)]
  have hd5 : (2 * a' + 1) * (2 * b) / 2 = (2 * a' + 1) * b := by
    have : (2 * a' + 1) * (2 * b) = 2 * ((2 * a' + 1) * b) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by omega)]
  rw [hd1, hd2, hd3, hd4, hd5]
  ring

/-- **Exact All-Even 3-Axis Algebraic Identity (for ALL `a, b, c ≥ 1`):**
`(2a + 2b + 2c - 4) * H(2a, 2b, 2c) = 2a * H(2a - 1, 2b, 2c) + 2b * H(2a, 2b - 1, 2c) + 2c * H(2a, 2b, 2c - 1)`. -/
theorem H_all_even_three_axis (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    (2 * a + 2 * b + 2 * c - 4) * H (2 * a) (2 * b) (2 * c) =
      2 * a * H (2 * a - 1) (2 * b) (2 * c) +
      2 * b * H (2 * a) (2 * b - 1) (2 * c) +
      2 * c * H (2 * a) (2 * b) (2 * c - 1) := by
  have hA := H_even_sub_pred_a a b c ha
  have hB : H (2 * a) (2 * b) (2 * c) =
      H (2 * a) (2 * b - 1) (2 * c) +
      (b - 1) * (z (2 * a) + z (2 * c) + 2 * a * c) +
      a * z (2 * c) + c * z (2 * a) := by
    rw [H_comm_12 (2 * a) (2 * b) (2 * c), H_comm_12 (2 * a) (2 * b - 1) (2 * c)]
    exact H_even_sub_pred_a b a c hb
  have hC : H (2 * a) (2 * b) (2 * c) =
      H (2 * a) (2 * b) (2 * c - 1) +
      (c - 1) * (z (2 * b) + z (2 * a) + 2 * b * a) +
      b * z (2 * a) + a * z (2 * b) := by
    rw [H_comm_13 (2 * a) (2 * b) (2 * c), H_comm_13 (2 * a) (2 * b) (2 * c - 1)]
    exact H_even_sub_pred_a c b a hc
  -- Expand `H (2a) (2b) (2c)` directly to see the cyclic sum of differences equals `4 * H`:
  have hH_exp : H (2 * a) (2 * b) (2 * c) =
      z (2 * b) * z (2 * c) + z (2 * a) * (2 * b * c) +
      z (2 * a) * z (2 * c) + z (2 * b) * (2 * a * c) +
      z (2 * a) * z (2 * b) + z (2 * c) * (2 * a * b) := by
    unfold H
    have h1 : 2 * b * (2 * c) / 2 = 2 * b * c := by
      have : 2 * b * (2 * c) = 2 * (2 * b * c) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by omega)]
    have h2 : 2 * a * (2 * c) / 2 = 2 * a * c := by
      have : 2 * a * (2 * c) = 2 * (2 * a * c) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by omega)]
    have h3 : 2 * a * (2 * b) / 2 = 2 * a * b := by
      have : 2 * a * (2 * b) = 2 * (2 * a * b) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by omega)]
    rw [h1, h2, h3]
  have hza : 2 * a * (a - 1) = 2 * z (2 * a) := by rw [z_even a]; ring
  have hzb : 2 * b * (b - 1) = 2 * z (2 * b) := by rw [z_even b]; ring
  have hzc : 2 * c * (c - 1) = 2 * z (2 * c) := by rw [z_even c]; ring
  -- Work over `ℤ` for clean linear cancellation, then cast back to `ℕ`
  zify [show 4 ≤ 2 * a + 2 * b + 2 * c by omega]
  have hA' : (H (2 * a) (2 * b) (2 * c) : ℤ) =
      (H (2 * a - 1) (2 * b) (2 * c) : ℤ) +
      ((a - 1 : ℕ) : ℤ) * ((z (2 * b) : ℤ) + (z (2 * c) : ℤ) + 2 * (b : ℤ) * (c : ℤ)) +
      (b : ℤ) * (z (2 * c) : ℤ) + (c : ℤ) * (z (2 * b) : ℤ) := by exact_mod_cast hA
  have hB' : (H (2 * a) (2 * b) (2 * c) : ℤ) =
      (H (2 * a) (2 * b - 1) (2 * c) : ℤ) +
      ((b - 1 : ℕ) : ℤ) * ((z (2 * a) : ℤ) + (z (2 * c) : ℤ) + 2 * (a : ℤ) * (c : ℤ)) +
      (a : ℤ) * (z (2 * c) : ℤ) + (c : ℤ) * (z (2 * a) : ℤ) := by exact_mod_cast hB
  have hC' : (H (2 * a) (2 * b) (2 * c) : ℤ) =
      (H (2 * a) (2 * b) (2 * c - 1) : ℤ) +
      ((c - 1 : ℕ) : ℤ) * ((z (2 * b) : ℤ) + (z (2 * a) : ℤ) + 2 * (b : ℤ) * (a : ℤ)) +
      (b : ℤ) * (z (2 * a) : ℤ) + (a : ℤ) * (z (2 * b) : ℤ) := by exact_mod_cast hC
  have hH' : (H (2 * a) (2 * b) (2 * c) : ℤ) =
      (z (2 * b) : ℤ) * (z (2 * c) : ℤ) + (z (2 * a) : ℤ) * (2 * (b : ℤ) * (c : ℤ)) +
      (z (2 * a) : ℤ) * (z (2 * c) : ℤ) + (z (2 * b) : ℤ) * (2 * (a : ℤ) * (c : ℤ)) +
      (z (2 * a) : ℤ) * (z (2 * b) : ℤ) + (z (2 * c) : ℤ) * (2 * (a : ℤ) * (b : ℤ)) := by
    exact_mod_cast hH_exp
  have hza' : 2 * (a : ℤ) * ((a - 1 : ℕ) : ℤ) = 2 * (z (2 * a) : ℤ) := by exact_mod_cast hza
  have hzb' : 2 * (b : ℤ) * ((b - 1 : ℕ) : ℤ) = 2 * (z (2 * b) : ℤ) := by exact_mod_cast hzb
  have hzc' : 2 * (c : ℤ) * ((c - 1 : ℕ) : ℤ) = 2 * (z (2 * c) : ℤ) := by exact_mod_cast hzc
  have hmulA : 2 * (a : ℤ) * ((H (2 * a) (2 * b) (2 * c) : ℤ) - (H (2 * a - 1) (2 * b) (2 * c) : ℤ)) =
      2 * (z (2 * a) : ℤ) * ((z (2 * b) : ℤ) + (z (2 * c) : ℤ) + 2 * (b : ℤ) * (c : ℤ)) +
      2 * (a : ℤ) * (b : ℤ) * (z (2 * c) : ℤ) + 2 * (a : ℤ) * (c : ℤ) * (z (2 * b) : ℤ) := by
    calc
      2 * (a : ℤ) * ((H (2 * a) (2 * b) (2 * c) : ℤ) - (H (2 * a - 1) (2 * b) (2 * c) : ℤ))
        = (2 * (a : ℤ) * ((a - 1 : ℕ) : ℤ)) * ((z (2 * b) : ℤ) + (z (2 * c) : ℤ) + 2 * (b : ℤ) * (c : ℤ))
          + 2 * (a : ℤ) * (b : ℤ) * (z (2 * c) : ℤ) + 2 * (a : ℤ) * (c : ℤ) * (z (2 * b) : ℤ) := by
            rw [hA']; ring
      _ = _ := by rw [hza']
  have hmulB : 2 * (b : ℤ) * ((H (2 * a) (2 * b) (2 * c) : ℤ) - (H (2 * a) (2 * b - 1) (2 * c) : ℤ)) =
      2 * (z (2 * b) : ℤ) * ((z (2 * a) : ℤ) + (z (2 * c) : ℤ) + 2 * (a : ℤ) * (c : ℤ)) +
      2 * (b : ℤ) * (a : ℤ) * (z (2 * c) : ℤ) + 2 * (b : ℤ) * (c : ℤ) * (z (2 * a) : ℤ) := by
    calc
      2 * (b : ℤ) * ((H (2 * a) (2 * b) (2 * c) : ℤ) - (H (2 * a) (2 * b - 1) (2 * c) : ℤ))
        = (2 * (b : ℤ) * ((b - 1 : ℕ) : ℤ)) * ((z (2 * a) : ℤ) + (z (2 * c) : ℤ) + 2 * (a : ℤ) * (c : ℤ))
          + 2 * (b : ℤ) * (a : ℤ) * (z (2 * c) : ℤ) + 2 * (b : ℤ) * (c : ℤ) * (z (2 * a) : ℤ) := by
            rw [hB']; ring
      _ = _ := by rw [hzb']
  have hmulC : 2 * (c : ℤ) * ((H (2 * a) (2 * b) (2 * c) : ℤ) - (H (2 * a) (2 * b) (2 * c - 1) : ℤ)) =
      2 * (z (2 * c) : ℤ) * ((z (2 * b) : ℤ) + (z (2 * a) : ℤ) + 2 * (b : ℤ) * (a : ℤ)) +
      2 * (c : ℤ) * (b : ℤ) * (z (2 * a) : ℤ) + 2 * (c : ℤ) * (a : ℤ) * (z (2 * b) : ℤ) := by
    calc
      2 * (c : ℤ) * ((H (2 * a) (2 * b) (2 * c) : ℤ) - (H (2 * a) (2 * b) (2 * c - 1) : ℤ))
        = (2 * (c : ℤ) * ((c - 1 : ℕ) : ℤ)) * ((z (2 * b) : ℤ) + (z (2 * a) : ℤ) + 2 * (b : ℤ) * (a : ℤ))
          + 2 * (c : ℤ) * (b : ℤ) * (z (2 * a) : ℤ) + 2 * (c : ℤ) * (a : ℤ) * (z (2 * b) : ℤ) := by
            rw [hC']; ring
      _ = _ := by rw [hzc']
  linarith [hmulA, hmulB, hmulC, hH']

/-! ### 3. Universal 4-Endpoint Deletion Counting Lemma (Both `cr` and `iocr`) -/

/-- Abstract crossing-weight system on a tripartite vertex set `V = Fin l ⊕ (Fin m ⊕ Fin n)`.
Each element `p : P` models an independent edge pair with 4 distinct endpoints `ends p ⊆ V`
and crossing multiplicity `w p : ℕ` (covering both classical `cr` on good drawings and
`iocr` via `w p ∈ {0, 1}` on arbitrary drawings). -/
structure IndepPairCrossingSystem (l m n : ℕ) where
  P : Type
  [fintypeP : Fintype P]
  [decEqP : DecidableEq P]
  ends : P → Finset (Fin l ⊕ (Fin m ⊕ Fin n))
  card_ends : ∀ p : P, (ends p).card = 4
  w : P → ℕ

attribute [instance] IndepPairCrossingSystem.fintypeP IndepPairCrossingSystem.decEqP

namespace IndepPairCrossingSystem

variable {l m n : ℕ} (S : IndepPairCrossingSystem l m n)

/-- Total crossing count `∑ p, w p`. -/
def total : ℕ := ∑ p : S.P, S.w p

/-- Crossing count after deleting vertex `v` (`∑_{p : v ∉ ends p} w p`). -/
def del (v : Fin l ⊕ (Fin m ⊕ Fin n)) : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p : S.P => v ∉ S.ends p), S.w p

/-- Crossing count after deleting `u ∈ A`. -/
def delA (u : Fin l) : ℕ := S.del (Sum.inl u)

/-- Crossing count after deleting `v ∈ B`. -/
def delB (v : Fin m) : ℕ := S.del (Sum.inr (Sum.inl v))

/-- Crossing count after deleting `w ∈ C`. -/
def delC (w : Fin n) : ℕ := S.del (Sum.inr (Sum.inr w))

/-- **Universal 4-Endpoint Counting Lemma:**
For ANY independent-edge-pair crossing system on `l + m + n ≥ 4` vertices (classical `cr`
or `iocr`, with ZERO Zarankiewicz assumption!):
`(l + m + n - 4) * S.total = ∑ u ∈ A, S.delA u + ∑ v ∈ B, S.delB v + ∑ w ∈ C, S.delC w`. -/
theorem four_endpoint_deletion_sum :
    (l + m + n - 4) * S.total =
      (∑ u : Fin l, S.delA u) + (∑ v : Fin m, S.delB v) + (∑ w : Fin n, S.delC w) := by
  have hsum_V :
      (∑ x : Fin l ⊕ (Fin m ⊕ Fin n), S.del x) =
      (∑ u : Fin l, S.delA u) + (∑ v : Fin m, S.delB v) + (∑ w : Fin n, S.delC w) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    unfold delA delB delC
    ring
  rw [← hsum_V]
  unfold del total
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hcard_V : Fintype.card (Fin l ⊕ (Fin m ⊕ Fin n)) = l + m + n := by
    simp [add_assoc]
  have hnotmem :
      (Finset.univ.filter (fun x : Fin l ⊕ (Fin m ⊕ Fin n) => x ∉ S.ends p)).card =
      l + m + n - 4 := by
    have hcompl :
        Finset.univ.filter (fun x : Fin l ⊕ (Fin m ⊕ Fin n) => x ∉ S.ends p) =
        (S.ends p)ᶜ := by
      ext x; simp
    rw [hcompl, Finset.card_compl, hcard_V, S.card_ends p]
  calc
    (l + m + n - 4) * S.w p
      = (Finset.univ.filter (fun x : Fin l ⊕ (Fin m ⊕ Fin n) => x ∉ S.ends p)).card * S.w p := by
        rw [hnotmem]
    _ = ∑ _x ∈ Finset.univ.filter (fun x : Fin l ⊕ (Fin m ⊕ Fin n) => x ∉ S.ends p), S.w p := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ x : Fin l ⊕ (Fin m ⊕ Fin n), if x ∉ S.ends p then S.w p else 0 := by
        rw [Finset.sum_filter]

end IndepPairCrossingSystem

/-! ### 4. Unconditional 3-Axis All-Even Reduction Theorem & General Deficit Inequality -/

/-- **Unconditional 3-Axis All-Even Reduction Theorem (ZERO Zarankiewicz assumption!):**
For ALL `a, b, c ≥ 1` (hence `a + b + c ≥ 3` and `2a + 2b + 2c - 4 ≥ 2`), and ANY
independent-edge-pair crossing system `S` on `K_{2a, 2b, 2c}` (both classical `cr` on good
drawings AND `iocr` on arbitrary drawings):
if every single-vertex deletion satisfies the Harborth lower bound at `(2a - 1, 2b, 2c)`,
`(2a, 2b - 1, 2c)`, and `(2a, 2b, 2c - 1)`, then `H(2a, 2b, 2c) ≤ S.total`. -/
theorem all_even_three_axis_reduction {a b c : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (S : IndepPairCrossingSystem (2 * a) (2 * b) (2 * c))
    (hA : ∀ u : Fin (2 * a), H (2 * a - 1) (2 * b) (2 * c) ≤ S.delA u)
    (hB : ∀ v : Fin (2 * b), H (2 * a) (2 * b - 1) (2 * c) ≤ S.delB v)
    (hC : ∀ w : Fin (2 * c), H (2 * a) (2 * b) (2 * c - 1) ≤ S.delC w) :
    H (2 * a) (2 * b) (2 * c) ≤ S.total := by
  have hcount := S.four_endpoint_deletion_sum
  have hsumA : 2 * a * H (2 * a - 1) (2 * b) (2 * c) ≤ ∑ u : Fin (2 * a), S.delA u := by
    calc
      2 * a * H (2 * a - 1) (2 * b) (2 * c)
        = ∑ _u : Fin (2 * a), H (2 * a - 1) (2 * b) (2 * c) := by simp
      _ ≤ ∑ u : Fin (2 * a), S.delA u := Finset.sum_le_sum fun u _ => hA u
  have hsumB : 2 * b * H (2 * a) (2 * b - 1) (2 * c) ≤ ∑ v : Fin (2 * b), S.delB v := by
    calc
      2 * b * H (2 * a) (2 * b - 1) (2 * c)
        = ∑ _v : Fin (2 * b), H (2 * a) (2 * b - 1) (2 * c) := by simp
      _ ≤ ∑ v : Fin (2 * b), S.delB v := Finset.sum_le_sum fun v _ => hB v
  have hsumC : 2 * c * H (2 * a) (2 * b) (2 * c - 1) ≤ ∑ w : Fin (2 * c), S.delC w := by
    calc
      2 * c * H (2 * a) (2 * b) (2 * c - 1)
        = ∑ _w : Fin (2 * c), H (2 * a) (2 * b) (2 * c - 1) := by simp
      _ ≤ ∑ w : Fin (2 * c), S.delC w := Finset.sum_le_sum fun w _ => hC w
  have hid := H_all_even_three_axis a b c ha hb hc
  have hpos : 0 < 2 * a + 2 * b + 2 * c - 4 := by omega
  have hmul : (2 * a + 2 * b + 2 * c - 4) * H (2 * a) (2 * b) (2 * c) ≤
      (2 * a + 2 * b + 2 * c - 4) * S.total := by omega
  exact Nat.le_of_mul_le_mul_left hmul hpos

/-- General 3-axis deletion discrepancy
`Δ(l, m, n) = (l + m + n - 4) * H(l, m, n) - l * H(l - 1, m, n) - m * H(l, m - 1, n) - n * H(l, m, n - 1)`. -/
def threeAxisDelta (l m n : ℕ) : ℤ :=
  ((l + m + n : ℤ) - 4) * (H l m n : ℤ)
    - (l : ℤ) * (H (l - 1) m n : ℤ)
    - (m : ℤ) * (H l (m - 1) n : ℤ)
    - (n : ℤ) * (H l m (n - 1) : ℤ)

/-- All-even discrepancy vanishes identically: `Δ(2a, 2b, 2c) = 0` for all `a, b, c ≥ 1`. -/
theorem threeAxisDelta_all_even (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    threeAxisDelta (2 * a) (2 * b) (2 * c) = 0 := by
  unfold threeAxisDelta
  have hid := H_all_even_three_axis a b c ha hb hc
  have hid' : (((2 * a + 2 * b + 2 * c - 4 : ℕ) : ℤ)) * (H (2 * a) (2 * b) (2 * c) : ℤ) =
      (2 * a : ℤ) * (H (2 * a - 1) (2 * b) (2 * c) : ℤ) +
      (2 * b : ℤ) * (H (2 * a) (2 * b - 1) (2 * c) : ℤ) +
      (2 * c : ℤ) * (H (2 * a) (2 * b) (2 * c - 1) : ℤ) := by
    exact_mod_cast hid
  have hsub : ((2 * a + 2 * b + 2 * c - 4 : ℕ) : ℤ) =
      2 * (a : ℤ) + 2 * (b : ℤ) + 2 * (c : ℤ) - 4 := by
    omega
  rw [hsub] at hid'
  push_cast
  linarith

/-- **General 3-Axis Deficit Inequality:**
For ALL `l, m, n : ℕ` with `4 ≤ l + m + n`, ANY crossing system `S` on `K_{l, m, n}`,
and ANY integer deficit `L : ℤ` with `S.total + L = H(l, m, n)`, if all 1-vertex deletions
satisfy Harborth, then `(l + m + n - 4) * L ≤ Δ(l, m, n)`. -/
theorem general_three_axis_deficit_bound {l m n : ℕ} (h4 : 4 ≤ l + m + n)
    (S : IndepPairCrossingSystem l m n)
    {L : ℤ} (htot : (S.total : ℤ) + L = (H l m n : ℤ))
    (hA : ∀ u : Fin l, H (l - 1) m n ≤ S.delA u)
    (hB : ∀ v : Fin m, H l (m - 1) n ≤ S.delB v)
    (hC : ∀ w : Fin n, H l m (n - 1) ≤ S.delC w) :
    ((l + m + n : ℤ) - 4) * L ≤ threeAxisDelta l m n := by
  have hcount := S.four_endpoint_deletion_sum
  have hsumA : l * H (l - 1) m n ≤ ∑ u : Fin l, S.delA u := by
    calc l * H (l - 1) m n = ∑ _u : Fin l, H (l - 1) m n := by simp
      _ ≤ ∑ u : Fin l, S.delA u := Finset.sum_le_sum fun u _ => hA u
  have hsumB : m * H l (m - 1) n ≤ ∑ v : Fin m, S.delB v := by
    calc m * H l (m - 1) n = ∑ _v : Fin m, H l (m - 1) n := by simp
      _ ≤ ∑ v : Fin m, S.delB v := Finset.sum_le_sum fun v _ => hB v
  have hsumC : n * H l m (n - 1) ≤ ∑ w : Fin n, S.delC w := by
    calc n * H l m (n - 1) = ∑ _w : Fin n, H l m (n - 1) := by simp
      _ ≤ ∑ w : Fin n, S.delC w := Finset.sum_le_sum fun w _ => hC w
  have hineq : l * H (l - 1) m n + m * H l (m - 1) n + n * H l m (n - 1) ≤
      (l + m + n - 4) * S.total := by omega
  have hineq' : (l : ℤ) * (H (l - 1) m n : ℤ) + (m : ℤ) * (H l (m - 1) n : ℤ) +
      (n : ℤ) * (H l m (n - 1) : ℤ) ≤ ((l + m + n - 4 : ℕ) : ℤ) * (S.total : ℤ) := by
    exact_mod_cast hineq
  have hsub : ((l + m + n - 4 : ℕ) : ℤ) = (l + m + n : ℤ) - 4 := by omega
  rw [hsub] at hineq'
  unfold threeAxisDelta
  nlinarith

/-- Certified odd-part discrepancy benchmarks:
- `K_{3,4,5}`: `H = 62`, 3-axis avg `458 / 8 = 229 / 4`, `Δ = 38`;
- `K_{4,4,5}`: `H = 92`, 3-axis avg `796 / 9`, `Δ = 32`;
- `K_{4,5,5}`: `H = 136`, 3-axis avg `1288 / 10 = 644 / 5`, `Δ = 72`;
- `K_{5,5,5}`: `H = 192`, 3-axis avg `2040 / 11`, `Δ = 72`. -/
theorem threeAxisDelta_odd_benchmarks :
    threeAxisDelta 3 4 5 = 38 ∧
    threeAxisDelta 4 4 5 = 32 ∧
    threeAxisDelta 4 5 5 = 72 ∧
    threeAxisDelta 5 5 5 = 72 := by
  decide

end Harborth.MainConjecture
