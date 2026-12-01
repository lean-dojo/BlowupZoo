/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Main

/-!
# The master constant is monotone

The master constant `masterK`, the running maximum over `k' ≤ k` of
`K0 (1 + CRc) max(1, frakX Cbar)^k' (1 + rfrak) (1 + calM)`, is monotone in `k` and, for `K0 ≥ 1`,
dominates `1 + CRc k` (`MasterKIndependent.proof`). Lemma 5.9 chooses the number of derivatives
`k_m` against this sequence.
-/

public section

namespace AffineCore.Cascade

/-- For `K0 ≥ 0` and nonnegative `CRc`, `rfrak` and table coefficients, `masterK` is monotone, and
for `K0 ≥ 1` it is at least `1 + CRc k` at every `k`. -/
theorem MasterKIndependent.proof : MasterKIndependent := by
  intro K0 CRc Cbar rfrak LC hK0 hC hr hLC
  refine ⟨fun k k' hkk' ↦ ?_, fun hK1 k ↦ ?_⟩
  · unfold masterK
    exact Finset.sup'_mono _ (Finset.range_subset_range.2 (by omega)) _
  · have hM : 0 ≤ LC.calM k := LevelTableCoeffs.calM_nonneg hLC.1 k
    have h0 : 0 ≤ 1 + CRc k := by linarith [hC k]
    have h1 : 1 ≤ (max 1 (frakX Cbar k)) ^ k := one_le_pow₀ (le_max_left _ _)
    have h2 : 1 ≤ 1 + rfrak k := by linarith [hr k]
    have h3 : 1 ≤ 1 + LC.calM k := by linarith
    have step : 1 + CRc k
        ≤ K0 * (1 + CRc k) * (max 1 (frakX Cbar k)) ^ k * (1 + rfrak k) * (1 + LC.calM k) := by
      have a1 : 1 + CRc k ≤ K0 * (1 + CRc k) := le_mul_of_one_le_left h0 hK1
      have a2 : K0 * (1 + CRc k) ≤ K0 * (1 + CRc k) * (max 1 (frakX Cbar k)) ^ k :=
        le_mul_of_one_le_right (mul_nonneg hK0 h0) h1
      have a3 : K0 * (1 + CRc k) * (max 1 (frakX Cbar k)) ^ k
          ≤ K0 * (1 + CRc k) * (max 1 (frakX Cbar k)) ^ k * (1 + rfrak k) :=
        le_mul_of_one_le_right (by positivity) h2
      have a4 : K0 * (1 + CRc k) * (max 1 (frakX Cbar k)) ^ k * (1 + rfrak k)
          ≤ K0 * (1 + CRc k) * (max 1 (frakX Cbar k)) ^ k * (1 + rfrak k) * (1 + LC.calM k) :=
        le_mul_of_one_le_right (by positivity) h3
      linarith
    unfold masterK
    exact step.trans (Finset.le_sup' (fun k' ↦
      K0 * (1 + CRc k') * (max 1 (frakX Cbar k')) ^ k' * (1 + rfrak k') * (1 + LC.calM k'))
      (Finset.mem_range.2 (Nat.lt_succ_self k)))

end AffineCore.Cascade
