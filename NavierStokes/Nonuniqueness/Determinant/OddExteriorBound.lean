/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.OddExteriorEnergy
public import NavierStokes.Nonuniqueness.Determinant.OddExteriorValues
public import NavierStokes.Nonuniqueness.Determinant.ResidualGramFrozen
public import NavierStokes.Nonuniqueness.Ball.Eigenfunctions
public import PDE.Analysis.MeasureTheory.Integral.CollarEstimate

/-!
# The energy of the frozen odd tables outside the ball

The field `oddTableField 22 (frozenP a)` of the frozen table of the odd field `a` is
`-(4π)^(-1/2)` times the field of the stored table, so its energy outside `B(0, 32)` is `22³` times
the integral of the summed squared stored tables against `sin θ` over `[β₁, π/2] × [0, π/2]`
(`integral_compl_ball_frozenP`). With the program values
(`NavierStokes.Nonuniqueness.Determinant.OddExteriorValues`) it is at most
`oddExteriorBound a = 22³ ∑ₖ (v_{ak} + 2^133) / 2^188` (`integral_compl_ball_frozenP_le`), and
`oddExteriorBound a ≤ 1.06 · 10^-9` for every field (`oddExteriorBound_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open MeasureTheory Real PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems.Spherical
open NavierStokes.Nonuniqueness.FiniteRank (ballAngle ballAngle_lt arctan_div_ballAngle)
open scoped RealInnerProductSpace

/-- The stored residual table and its odd-sine coefficient expansion evaluate identically at every
compactified radial and angular coordinate; resizing only supplies the larger ambient degrees. -/
theorem eval_storedP_eq_oddPTable (a : ℕ) (k : Fin 3) (β θ : ℝ) :
    (storedP residualKernel a k).eval β θ =
      (oddPTable (storedPCoeff residualKernel a) k).eval β θ :=
  eval_resize (by norm_num) (by norm_num) _ β θ

/-- Every frozen odd table field is globally square-integrable, since its stored table has the
required odd velocity parity and normalization is scalar multiplication. -/
theorem memLp_oddTableField_frozenP (a : ℕ) :
    MemLp (oddTableField 22 (frozenP a)) 2 volume := by
  rw [show oddTableField 22 (frozenP a) = (-Ball.eigenvectorNormalization) •
      oddTableField 22 (fun k ↦ storedP residualKernel a k) from oddTableField_smul 22 _ _]
  exact (memLp_two_oddTableField (by norm_num)
    (oddVelocityParity_storedP residualKernel a)).const_smul _

/-- **The energy of the frozen odd table outside the ball.** -/
theorem integral_compl_ball_frozenP (a : ℕ) :
    ∫ x in (Metric.ball (0 : ℝ^3) 32)ᶜ, ‖oddTableField 22 (frozenP a) x‖ ^ 2 =
      22 ^ 3 * ∫ β in ballAngle..(π / 2), ∫ θ in (0 : ℝ)..(π / 2),
        (∑ k, (oddPTable (storedPCoeff residualKernel a) k).eval β θ ^ 2) * sin θ := by
  set f := oddTableField 22 (fun k ↦ storedP residualKernel a k)
  have hp := oddVelocityParity_storedP residualKernel a
  have hm : AEStronglyMeasurable f volume :=
    (memLp_two_oddTableField (s := 22) (by norm_num) hp).aestronglyMeasurable
  have hσ : Ball.eigenvectorNormalization ^ 2 = (4 * π)⁻¹ := Ball.eigenvectorNormalization_sq
  have e0 : oddTableField 22 (frozenP a) = (-Ball.eigenvectorNormalization) • f :=
    oddTableField_smul 22 _ _
  have e1 : ∀ x, ‖oddTableField 22 (frozenP a) x‖ ^ 2 =
      Ball.eigenvectorNormalization ^ 2 * ‖f x‖ ^ 2 := fun x ↦ by
    rw [e0, Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, neg_sq]
  simp only [e1]
  rw [integral_const_mul]
  have hI : 0 ≤ ∫ β in ballAngle..(π / 2), ∫ θ in (0 : ℝ)..(π / 2),
      (∑ k, (oddPTable (storedPCoeff residualKernel a) k).eval β θ ^ 2) * sin θ :=
    intervalIntegral.integral_nonneg ballAngle_lt.le fun β _ ↦
      intervalIntegral.integral_nonneg (by linarith [pi_pos]) fun θ hθ ↦
        mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, pi_pos]))
  have hl := setLIntegral_compl_ball_sq_compactifiedFrameField
    (T := fun k β θ ↦ (storedP residualKernel a k).eval β θ) (by norm_num : (0 : ℝ) < 22)
    (fun k ↦ (storedP residualKernel a k).continuous_eval) (fun k hk β ↦ hp.axis k hk β)
    hp.sum_sq_pi_sub
    (by norm_num : (0 : ℝ) < 32)
  rw [arctan_div_ballAngle] at hl
  simp only [eval_storedP_eq_oddPTable] at hl
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    (hm.norm.pow 2).restrict]
  change Ball.eigenvectorNormalization ^ 2 * (∫⁻ x in (Metric.ball (0 : ℝ^3) 32)ᶜ,
    ENNReal.ofReal (‖compactifiedFrameField 22 (fun k β θ ↦ (storedP residualKernel a k).eval β θ)
      x‖ ^ 2)).toReal = _
  simp only [eval_storedP_eq_oddPTable]
  rw [hl, ENNReal.toReal_ofReal (by positivity), hσ]
  field_simp

/-- The bound of the exterior energy of the frozen odd table of the field `a`. -/
def oddExteriorBound (a : Fin 25) : ℝ :=
  22 ^ 3 * ∑ k, ((oddExtValueTable a k : ℝ) + 2 ^ 133) / 2 ^ 188

/-- **The energy of the frozen odd table outside the ball** from the program values. -/
theorem integral_compl_ball_frozenP_le (a : Fin 25) :
    ∫ x in (Metric.ball (0 : ℝ^3) 32)ᶜ, ‖oddTableField 22 (frozenP a) x‖ ^ 2 ≤
      oddExteriorBound a := by
  rw [integral_compl_ball_frozenP, oddExteriorBound]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h := integral_integral_oddExterior_le a.isLt
  simpa only [oddExtValue_eq_table] using h

/-- The common bound `1.06 · 10^-9` of the exterior energies of the frozen odd tables. -/
def oddExteriorMax : ℝ := 106 / 10 ^ 11

/-- For each of the 25 fields, the certified exterior-energy allowance is at most `106/10^11`, after
summing its three exact rounded-program values and moment-error margins. -/
theorem oddExteriorBound_le (a : Fin 25) : oddExteriorBound a ≤ oddExteriorMax := by
  fin_cases a <;>
    simp only [oddExteriorBound, oddExteriorMax, Fin.sum_univ_succ, Fin.sum_univ_zero,
      oddExtValueTable] <;> norm_num

end NavierStokes.Nonuniqueness.Determinant
