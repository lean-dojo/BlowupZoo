/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Torus.CommonCover.Solve

/-!
# Normal, clock and amplitude rescaling in the tangent equation

If the normal `n_Φ` of the projected pulse equation (7.13) is scaled by `s ≠ 0`, its pulse
derivative by `s · rate`, and the amplitude by `amp`, then the projected right-hand side scales by
`rate · amp` and the pressure coefficient by `rate · amp / s`. The identities hold for the operators
as defined, including the value at a zero normal where the projection is the identity.

## Main results

* `pressureCoefficient_rescale`: the pressure coefficient scales by `rate · amp / s`.
* `projectedRhs_rescale`: the projected right-hand side scales by `rate · amp`.
* `projectedOperator_rescale`: the projected operator under rescaling.
-/

public section

namespace NavierStokes.NormalScaling

noncomputable section

open scoped InnerProductSpace
open TangentProjection

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The negated tangent projection depends only on the line spanned by `n`. -/
theorem negativeTangentProjection_smul (n : H) {s : ℝ} (hs : s ≠ 0) :
    CommonCoverSolve.negativeTangentProjection (s • n) =
      CommonCoverSolve.negativeTangentProjection n := by
  ext x
  simp only [CommonCoverSolve.negativeTangentProjection_apply]
  by_cases hn : n = 0
  · simp [hn, tangentProj]
  have hn2 : ⟪n, n⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr hn
  simp only [tangentProj, real_inner_smul_left, real_inner_smul_right, smul_smul]
  congr 3
  field_simp

/-- The pressure coefficient scales by `rate · amp / s`. -/
theorem pressureCoefficient_rescale (n nDot u Ku f : H)
    (rate amp : ℝ) {s : ℝ} (hs : s ≠ 0) :
    pressureCoefficient (s • n) ((s * rate) • nDot) (amp • u)
      ((rate * amp) • Ku) ((rate * amp) • f) =
        (rate * amp / s) * pressureCoefficient n nDot u Ku f := by
  by_cases hn : n = 0
  · simp [hn, pressureCoefficient]
  have hn2 : ⟪n, n⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr hn
  simp only [pressureCoefficient, real_inner_smul_left, real_inner_smul_right]
  field_simp

/-- The projected right-hand side scales by `rate · amp`. -/
theorem projectedRhs_rescale (n nDot u Ku f : H)
    (rate amp δ : ℝ) {s : ℝ} (hs : s ≠ 0) :
    projectedRhs (s • n) ((s * rate) • nDot) (amp • u)
      ((rate * amp) • Ku) ((rate * amp) • f) (rate * δ) =
        (rate * amp) • projectedRhs n nDot u Ku f δ := by
  have hP (n nDot u Ku f : H) (δ : ℝ) : projectedRhs n nDot u Ku f δ =
      pressureCoefficient n nDot u Ku f • n - (Ku + δ • u + f) :=
    eq_sub_iff_add_eq.mpr (by simpa only [add_assoc] using projected_balance n nDot u Ku f δ)
  rw [hP, hP, pressureCoefficient_rescale n nDot u Ku f rate amp hs]
  simp only [smul_smul]
  have hc : (rate * amp / s * pressureCoefficient n nDot u Ku f) * s =
      (rate * amp) * pressureCoefficient n nDot u Ku f := by grind
  rw [hc]
  module

/-- The projected linear operator scales by `rate` when `K` and `δ` do. -/
theorem projectedOperator_rescale (n nDot : H) (K : H →L[ℝ] H)
    (rate δ : ℝ) {s : ℝ} (hs : s ≠ 0) :
    TangentODE.projectedOperator (s • n) ((s * rate) • nDot)
      (rate • K) (rate * δ) = rate • TangentODE.projectedOperator n nDot K δ := by
  ext x
  have hn : TangentODE.projectedOperator (s • n) ((s * rate) • nDot)
      (rate • K) (rate * δ) x =
      projectedRhs (s • n) ((s * rate) • nDot) x (rate • K x) 0 (rate * δ) := by
    simpa [tangentProj] using
      TangentODE.projectedOperator_apply (s • n) ((s * rate) • nDot) x 0
        (rate • K) (rate * δ)
  have ho : TangentODE.projectedOperator n nDot K δ x =
      projectedRhs n nDot x (K x) 0 δ := by
    simpa [tangentProj] using TangentODE.projectedOperator_apply n nDot x 0 K δ
  rw [hn]
  simp only [_root_.smul_apply, ho]
  simpa only [one_smul, mul_one, smul_zero] using
    projectedRhs_rescale n nDot x (K x) 0 rate 1 δ hs

end

end NavierStokes.NormalScaling
