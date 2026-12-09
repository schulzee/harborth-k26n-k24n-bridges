# Lean 4.33.1 Formalizations (`AllEvenThreeAxisReduction.lean`, `GeneralReversedPairPeeling.lean`, `AntipodalShellability.lean`)

This self-contained Lake project kernel-verifies two headline theorems of this release with **zero `sorry`, zero `native_decide`, and zero custom axioms** (standard axioms `[propext, Classical.choice, Quot.sound]` only):

1. **`AllEvenThreeAxisReduction.lean` (Theorem 1 / `#151A`):** Unconditional 3-Axis All-Even Reduction Theorem (`z_add`, `H_eq_cut_minus_pair_add`, `H_eq_cut_minus_pair_int`, `H_all_even_three_axis`, `four_endpoint_deletion_sum`, `all_even_three_axis_reduction`, `threeAxisDelta_all_even`, `general_three_axis_deficit_bound`, `threeAxisDelta_odd_benchmarks`, `dimS_two_eq_H_nat`).
2. **`GeneralReversedPairPeeling.lean` + `AntipodalShellability.lean` (Theorem 5 / `#158`):** Elementary Kuratowski induction `k3N_ge_zInt` (`cr(K_{3,N}) >= z(N)` for all `N`), full `S_3` symmetry & planar base vanishing `Htri_eq_zero_of_planarBase`, all-nonnegative peeling `general_reversed_pair_peeling_all0`, and the Universal Antipodally-Shellable Harborth & Zarankiewicz Theorems (`antipodally_shellable_harborth`, `antipodally_shellable_zarankiewicz`, formalized via the inductive numerical shelling certificate `AntipodallyShellable`).

## Pinned Environment
- **Toolchain (`lean-toolchain`):** `leanprover/lean4:v4.33.1`
- **Dependencies (`lakefile.toml` + `lake-manifest.json`):** `mathlib` pinned at `v4.33.1` (`0df444a360eaa60ab8c11dca51a86af692955474`) with all transitive packages pinned in `lake-manifest.json`.

## Reproducible Build (Standard Lake Workflow)

Requires `elan` / `lake` installed with network access to fetch prebuilt Mathlib `.olean` caches:

```bash
cd lean
lake exe cache get
lake build
```

## Offline Verification (With Prebuilt Local Mathlib `.olean` Cache)

If you already have a local Mathlib `v4.33.1` `.lake` directory at `$MATHLIB_LAKE`, you can verify directly offline without re-downloading Mathlib:

```bash
cd lean
LEAN_PATH="$MATHLIB_LAKE/build/lib/lean"
for pkg in LeanSearchClient Qq aesop batteries importGraph mathlib plausible proofwidgets; do
  LEAN_PATH="$LEAN_PATH:$MATHLIB_LAKE/packages/$pkg/.lake/build/lib/lean"
done
LEAN_PATH="$LEAN_PATH" lean AllEvenThreeAxisReduction.lean
LEAN_PATH="$LEAN_PATH" lean -o GeneralReversedPairPeeling.olean GeneralReversedPairPeeling.lean
LEAN_PATH=".:$LEAN_PATH" lean AntipodalShellability.lean
```
