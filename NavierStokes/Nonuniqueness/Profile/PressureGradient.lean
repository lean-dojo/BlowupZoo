/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Pressure
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Cartesian pressure derivative bounds

Chebyshev's derivative bound controls the angular factor. Combined with the
odd radial cosine, it gives a pressure derivative of order `1/r` near zero
and `1/r³` at infinity. The singular bound at zero is retained explicitly.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open Polynomial NormedSpace PDE.Analysis.Radial
open scoped BigOperators Topology

/-- The normalized angular derivative has the exact Chebyshev frequency bound. -/
theorem norm_fderiv_pressureAngularKernel_normalize_le (l : ℕ) (x : ℝ^3) :
    ‖fderiv ℝ (pressureAngularKernel l) (NormedSpace.normalize x)‖ ≤ (2 * (l : ℝ)) ^ 2 := by
  let z := NormedSpace.normalize x
  let P := Chebyshev.T ℝ (2 * (l : ℤ))
  have hz : |z 2| ≤ 1 := (PiLp.norm_apply_le z 2).trans (norm_normalize_le_one x)
  have hP : |P.derivative.eval (z 2)| ≤ (2 * (l : ℝ)) ^ 2 := by
    simpa only [P, Function.iterate_one, Chebyshev.derivative_T_eval_one,
      Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using
      Chebyshev.abs_iterate_derivative_T_real_le (2 * (l : ℤ)) 1 hz
  have hd := (P.hasDerivAt (z 2)).comp_hasFDerivAt z
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
  change HasFDerivAt (pressureAngularKernel l) _ z at hd
  rw [hd.fderiv]
  have hp : ‖(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : ℝ^3 →L[ℝ] ℝ)‖ ≤ 1 := by
    refine (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).opNorm_le_bound
      zero_le_one ?_
    intro y
    simpa only [one_mul, EuclideanSpace.coe_proj] using
      PiLp.norm_apply_le y (2 : Fin 3)
  rw [norm_smul, Real.norm_eq_abs]
  simpa only [mul_one] using mul_le_mul hP hp (norm_nonneg _) (sq_nonneg _)


/-- The Cartesian pressure is smooth away from its assigned origin value. -/
theorem CandidateCoefficients.contDiffAt_cartesianPressure {M L : ℕ}
    (B : CandidateCoefficients M L) {x : ℝ^3} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) B.cartesianPressure x := by
  have hn : ContDiffAt ℝ (⊤ : ℕ∞) (NormedSpace.normalize : ℝ^3 → ℝ^3) x :=
    ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
  unfold cartesianPressure
  apply ContDiffAt.sum
  intro m _
  apply ContDiffAt.sum
  intro l _
  exact (contDiffAt_const.mul
    ((contDiff_physicalPressureRadialMode B.scale m).contDiffAt.comp x
      (contDiffAt_norm ℝ hx))).mul
    ((contDiff_pressureAngularKernel l).contDiffAt.comp x hn)

/-- A single physical pressure mode retains both radial and angular derivative decay. -/
theorem norm_fderiv_pressureMode_le {scale : ℝ} (hscale : 0 < scale)
    (m l : ℕ) {x : ℝ^3} (hx : x ≠ 0) :
    ‖fderiv ℝ (fun y : ℝ^3 ↦ physicalPressureRadialMode scale m ‖y‖ *
      pressureAngularKernel l (NormedSpace.normalize y)) x‖ ≤
        (2 * (m : ℝ) + 1) * scale ^ 2 * (2 * (2 * (l : ℝ)) ^ 2 + 2) /
          (‖x‖ * (scale ^ 2 + ‖x‖ ^ 2)) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hf := (hasDerivAt_physicalPressureRadialMode scale m ‖x‖).differentiableAt
  have hH := (contDiff_pressureAngularKernel l).differentiable (by simp)
  refine (norm_fderiv_radial_smul_normalize_le hx hf (hH _)).trans ?_
  calc
    _ ≤ ((2 * (m : ℝ) + 1) * scale ^ 2 / (scale ^ 2 + ‖x‖ ^ 2)) *
        (2 * (l : ℝ)) ^ 2 * (2 / ‖x‖) +
        (2 * (2 * (m : ℝ) + 1) * scale ^ 2 /
          (‖x‖ * (scale ^ 2 + ‖x‖ ^ 2))) * 1 :=
      add_le_add
        (mul_le_mul_of_nonneg_right
          (mul_le_mul (abs_physicalPressureRadialMode_le hscale m ‖x‖)
            (norm_fderiv_pressureAngularKernel_normalize_le l x) (norm_nonneg _)
            (by positivity)) (by positivity))
        (mul_le_mul (abs_deriv_physicalPressureRadialMode_le_radius hscale hr m)
          (abs_pressureAngularKernel_normalize_le l x) (abs_nonneg _) (by positivity))
    _ = _ := by field_simp

/-- The full frequency budget for the pressure derivative. -/
def CandidateCoefficients.pressureGradientBudget {M L : ℕ}
    (B : CandidateCoefficients M L) : ℝ :=
  ∑ m : Fin M, ∑ l : Fin L, |B.pressure m l| * (2 * (m : ℝ) + 1) * B.scale ^ 2 *
    (2 * (2 * (l : ℝ)) ^ 2 + 2)

/-- The pressure derivative budget is nonnegative. -/
theorem CandidateCoefficients.pressureGradientBudget_nonneg {M L : ℕ}
    (B : CandidateCoefficients M L) : 0 ≤ B.pressureGradientBudget := by
  apply Finset.sum_nonneg
  intro m _
  apply Finset.sum_nonneg
  intro l _
  positivity

/-- The full Cartesian derivative is bounded by `C / (r (scale² + r²))`. -/
theorem CandidateCoefficients.norm_fderiv_cartesianPressure_le {M L : ℕ}
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) {x : ℝ^3} (hx : x ≠ 0) :
    ‖fderiv ℝ B.cartesianPressure x‖ ≤
      B.pressureGradientBudget / (‖x‖ * (B.scale ^ 2 + ‖x‖ ^ 2)) := by
  have hd (m : Fin M) (l : Fin L) : DifferentiableAt ℝ
      (fun y : ℝ^3 ↦ physicalPressureRadialMode B.scale m ‖y‖ *
        pressureAngularKernel l (NormedSpace.normalize y)) x :=
    differentiableAt_radial_smul_normalize hx
      (hasDerivAt_physicalPressureRadialMode B.scale m ‖x‖).differentiableAt
      ((contDiff_pressureAngularKernel l).differentiable (by simp) _)
  change ‖fderiv ℝ (fun y ↦ ∑ m : Fin M, ∑ l : Fin L,
    B.pressure m l * physicalPressureRadialMode B.scale m ‖y‖ *
      pressureAngularKernel l (NormedSpace.normalize y)) x‖ ≤ _
  simp_rw [mul_assoc]
  rw [fderiv_fun_sum (A := fun m y ↦ ∑ l : Fin L, B.pressure m l *
    (physicalPressureRadialMode B.scale m ‖y‖ *
      pressureAngularKernel l (NormedSpace.normalize y))) (u := Finset.univ)
    (fun m _ ↦ DifferentiableAt.fun_sum fun l _ ↦ (hd m l).const_mul _)]
  refine (norm_sum_le _ _).trans ?_
  unfold pressureGradientBudget
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro m _
  rw [fderiv_fun_sum (A := fun l y ↦ B.pressure m l *
    (physicalPressureRadialMode B.scale m ‖y‖ *
      pressureAngularKernel l (NormedSpace.normalize y))) (u := Finset.univ)
    (fun l _ ↦ (hd m l).const_mul _)]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro l _
  rw [((hd m l).hasFDerivAt.const_mul (B.pressure m l)).fderiv,
    norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (norm_fderiv_pressureMode_le hscale m l hx)
    (abs_nonneg _)).trans_eq (by ring)

end NavierStokes.SpectralProfile
