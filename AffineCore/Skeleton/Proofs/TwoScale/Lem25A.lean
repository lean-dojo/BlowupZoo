/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.TwoScale
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Lemma 2.5 (a): the tube of a layer sits in a ball

Part (a) of the nesting lemma. Under `NestingData`, the tube `‖M⁻¹_m x‖ ≤ ℓ_m` of layer `m` lies in
the closed ball of radius `K_m ℓ_m`, and the first tube is exactly the ball of radius `ℓ_1`, since
`K_1 = 1` forces `M_1` to preserve norms (`NestingTubeBallStatement.proof`). The helpers read the
clauses of `NestingData` and are reused by parts (b) and (c).
-/

public section

namespace AffineCore.TwoScale

namespace NestingTubeBallStatement

open BoussinesqBlowup

/-- From `NestingData`, the flow maps `M m t` and `Minv m t` are two-sided inverses for `m ≥ 1` and
`t ∈ I m`. -/
private theorem inv_of_data {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {I : ℕ → Set ℝ}
    {M Minv : ℕ → ℝ → Mat2} {ζ : ℕ → ℝ → R2} {K σ : ℕ → ℝ}
    (hD : NestingData W P N1 I M Minv ζ K σ) {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t ∈ I m) :
    IsTwoSidedInv (M m t) (Minv m t) := by
  obtain ⟨-, -, hinv, -, -, -, -⟩ := hD
  exact hinv m hm t ht

/-- From `NestingData`, both `M m t` and its inverse have operator norm at most `K m` for `m ≥ 1`
and `t ∈ I m`. -/
theorem frame_of_data {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {I : ℕ → Set ℝ}
    {M Minv : ℕ → ℝ → Mat2} {ζ : ℕ → ℝ → R2} {K σ : ℕ → ℝ}
    (hD : NestingData W P N1 I M Minv ζ K σ) {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t ∈ I m) :
    ‖M m t‖ ≤ K m ∧ ‖Minv m t‖ ≤ K m := by
  obtain ⟨-, -, -, -, -, hframe, -⟩ := hD
  exact hframe m hm t ht

/-- From `NestingData`, the frame bound of the first layer is `K 1 = 1`. -/
theorem K_one_of_data {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {I : ℕ → Set ℝ}
    {M Minv : ℕ → ℝ → Mat2} {ζ : ℕ → ℝ → R2} {K σ : ℕ → ℝ}
    (hD : NestingData W P N1 I M Minv ζ K σ) : K 1 = 1 := by cas

/-- A two-sided inverse undoes the map: `M (M⁻¹ x) = x`. -/
private theorem apply_inv {M Minv : Mat2} (h : IsTwoSidedInv M Minv) (x : R2) : M (Minv x) = x := by
  have h' := congrArg (fun f : Mat2 ↦ f x) h.2
  simpa using h'

/-- A point with `‖M⁻¹ x‖ ≤ ℓ` has `‖x‖ ≤ K ℓ` when `‖M‖ ≤ K`. -/
private theorem norm_le_of_tube {M Minv : Mat2} (h : IsTwoSidedInv M Minv) {K ℓ : ℝ} (hM : ‖M‖ ≤ K)
    {x : R2} (hx : ‖Minv x‖ ≤ ℓ) : ‖x‖ ≤ K * ℓ := by
  have hK : 0 ≤ K := le_trans (norm_nonneg _) hM
  calc ‖x‖ = ‖M (Minv x)‖ := by rw [apply_inv h x]
    _ ≤ ‖M‖ * ‖Minv x‖ := M.le_opNorm _
    _ ≤ K * ‖Minv x‖ := mul_le_mul_of_nonneg_right hM (norm_nonneg _)
    _ ≤ K * ℓ := mul_le_mul_of_nonneg_left hx hK

/-- If `M` and its two-sided inverse both have norm at most `1`, then `M⁻¹` preserves norms. -/
private theorem norm_inv_eq {M Minv : Mat2} (h : IsTwoSidedInv M Minv) (hM : ‖M‖ ≤ 1)
    (hMinv : ‖Minv‖ ≤ 1) (x : R2) : ‖Minv x‖ = ‖x‖ := by
  apply le_antisymm
  · calc ‖Minv x‖ ≤ ‖Minv‖ * ‖x‖ := Minv.le_opNorm _
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hMinv (norm_nonneg _)
      _ = ‖x‖ := one_mul _
  · simpa using norm_le_of_tube h hM (le_refl ‖Minv x‖)

end NestingTubeBallStatement

open BoussinesqBlowup in
/-- Lemma 2.5 (a). Under valid windows, an admissible design and `NestingData`, each tube
`tube (Minv m t) ℓ_m` lies in the closed ball of radius `K_m ℓ_m`, and the first tube equals the
closed ball of radius `ℓ_1`. -/
theorem NestingTubeBallStatement.proof : NestingTubeBallStatement := by
  intro W _hW P _hP N1 I M Minv ζ K σ hD
  refine ⟨?_, ?_⟩
  · intro m hm t ht x hx
    rw [mem_closedBall_zero_iff]
    exact TwoScale.NestingTubeBallStatement.norm_le_of_tube
        (TwoScale.NestingTubeBallStatement.inv_of_data hD hm ht)
      (TwoScale.NestingTubeBallStatement.frame_of_data hD hm ht).1 hx
  · intro t ht
    have hinv := TwoScale.NestingTubeBallStatement.inv_of_data hD (le_refl 1) ht
    have hfr := TwoScale.NestingTubeBallStatement.frame_of_data hD (le_refl 1) ht
    rw [TwoScale.NestingTubeBallStatement.K_one_of_data hD] at hfr
    ext x
    rw [mem_closedBall_zero_iff]
    change ‖Minv 1 t x‖ ≤ ell P N1 1 ↔ ‖x‖ ≤ ell P N1 1
    rw [TwoScale.NestingTubeBallStatement.norm_inv_eq hinv hfr.1 hfr.2 x]

end AffineCore.TwoScale
