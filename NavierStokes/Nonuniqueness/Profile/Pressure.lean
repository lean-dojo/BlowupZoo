/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Candidate
public import NavierStokes.Nonuniqueness.Profile.PressureRadial
public import PDE.Analysis.Calculus.Radial.AngularDerivative
public import PDE.CoordinateSystems.Spherical
public import PDE.FDeriv.Axisymmetric.Spherical
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Cartesian stored pressure from the exact spectral input

Chebyshev polynomials evaluate the even angular cosines without an axis
singularity. The source's odd radial cosines and compactification factor
give inverse-square pressure decay and whole-space `L²` membership. The
origin is assigned its normalized-coordinate value; continuity there is
not required for these Lebesgue estimates.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open Polynomial NormedSpace PDE.Analysis.Radial PDE.FDeriv.Spherical MeasureTheory Filter
open scoped BigOperators ENNReal

/-- The source's even angular cosine as a polynomial in the polar coordinate. -/
def pressureAngularKernel (l : ℕ) (x : ℝ^3) : ℝ :=
  (Chebyshev.T ℝ (2 * (l : ℤ))).eval (x 2)

/-- The angular kernel is smooth in Cartesian variables. -/
theorem contDiff_pressureAngularKernel (l : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (pressureAngularKernel l) := by
  have hp : ContDiff ℝ (⊤ : ℕ∞)
      (fun t : ℝ ↦ (Chebyshev.T ℝ (2 * (l : ℤ))).eval t) := by
    simpa only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] using
      (Chebyshev.T ℝ (2 * (l : ℤ))).contDiff_aeval (𝕜 := ℝ) (⊤ : ℕ∞)
  exact hp.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff

/-- The normalized angular kernel is bounded by one, including the assigned origin value. -/
theorem abs_pressureAngularKernel_normalize_le (l : ℕ) (x : ℝ^3) :
    |pressureAngularKernel l (NormedSpace.normalize x)| ≤ 1 := by
  apply Chebyshev.abs_eval_T_real_le_one
  exact (PiLp.norm_apply_le (NormedSpace.normalize x) 2).trans (norm_normalize_le_one x)

/-- The polynomial angular kernel reproduces the source cosine on spherical points. -/
theorem pressureAngularKernel_point (l : ℕ) {r : ℝ} (hr : 0 < r) (θ φ : ℝ) :
    pressureAngularKernel l (NormedSpace.normalize (PDE.CoordinateSystems.Spherical.point r θ φ)) =
      Real.cos (2 * (l : ℝ) * θ) := by
  have hc : (NormedSpace.normalize
      (PDE.CoordinateSystems.Spherical.point r θ φ)) 2 = Real.cos θ := by
    simp only [NormedSpace.normalize,
      PDE.CoordinateSystems.Spherical.norm_point hr, PiLp.smul_apply]
    change r⁻¹ * (r * Real.cos θ) = Real.cos θ
    rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  unfold pressureAngularKernel
  rw [hc, Chebyshev.T_real_cos]
  push_cast
  rfl

/-- The Cartesian stored pressure represented by the source's full coefficient arrays.
It is `-p` for the momentum pressure `p` of Assumption 1 (`PressureConvention.lean`). -/
def CandidateCoefficients.cartesianPressure {M L : ℕ} (B : CandidateCoefficients M L)
    (x : ℝ^3) : ℝ :=
  ∑ m : Fin M, ∑ l : Fin L, B.pressure m l * physicalPressureRadialMode B.scale m ‖x‖ *
    pressureAngularKernel l (NormedSpace.normalize x)

/-- The Cartesian evaluator is exactly the existing physical spherical pressure. -/
theorem CandidateCoefficients.cartesianPressure_point {M L : ℕ}
    (B : CandidateCoefficients M L) {r : ℝ} (hr : 0 < r) (θ φ : ℝ) :
    B.cartesianPressure (PDE.CoordinateSystems.Spherical.point r θ φ) =
      B.physicalPressure r θ := by
  simp only [cartesianPressure, PDE.CoordinateSystems.Spherical.norm_point hr,
    pressureAngularKernel_point _ hr, physicalPressure, compactifiedPressure,
    physicalPressureRadialMode, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- The full first radial frequency budget controlling the pressure values. -/
def CandidateCoefficients.pressureValueBudget {M L : ℕ} (B : CandidateCoefficients M L) : ℝ :=
  ∑ m : Fin M, ∑ l : Fin L, |B.pressure m l| * (2 * (m : ℝ) + 1)

/-- The pressure budget is nonnegative. -/
theorem CandidateCoefficients.pressureValueBudget_nonneg {M L : ℕ}
    (B : CandidateCoefficients M L) : 0 ≤ B.pressureValueBudget := by
  apply Finset.sum_nonneg
  intro m _
  apply Finset.sum_nonneg
  intro l _
  positivity

/-- Exact compactification gives a nonsingular inverse-square pressure bound. -/
theorem CandidateCoefficients.abs_cartesianPressure_le {M L : ℕ}
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) (x : ℝ^3) :
    |B.cartesianPressure x| ≤
      B.pressureValueBudget * (B.scale ^ 2 / (B.scale ^ 2 + ‖x‖ ^ 2)) := by
  unfold cartesianPressure pressureValueBudget
  simp_rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [abs_mul, abs_mul]
  calc
    _ ≤ (|B.pressure m l| *
        ((2 * (m : ℝ) + 1) * B.scale ^ 2 / (B.scale ^ 2 + ‖x‖ ^ 2))) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left
        (abs_physicalPressureRadialMode_le hscale m ‖x‖) (abs_nonneg _))
        (abs_pressureAngularKernel_normalize_le l x) (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- The Cartesian pressure is measurable on all of space. -/
theorem CandidateCoefficients.measurable_cartesianPressure {M L : ℕ}
    (B : CandidateCoefficients M L) : Measurable B.cartesianPressure := by
  have hn : Measurable (NormedSpace.normalize : ℝ^3 → ℝ^3) := by
    unfold NormedSpace.normalize
    exact measurable_norm.inv.smul measurable_id
  apply Finset.measurable_sum
  intro m _
  apply Finset.measurable_sum
  intro l _
  exact (measurable_const.mul
    ((contDiff_physicalPressureRadialMode B.scale m).continuous.measurable.comp
      measurable_norm)).mul ((contDiff_pressureAngularKernel l).continuous.measurable.comp hn)

/-- A Japanese-bracket majorant gives the explicit decay needed for whole-space pressure energy. -/
theorem CandidateCoefficients.exists_one_add_norm_sq_bound_cartesianPressure {M L : ℕ}
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) :
    ∃ C > 0, ∀ x : ℝ^3, |B.cartesianPressure x| ≤ C / (1 + ‖x‖) ^ 2 := by
  let K := B.pressureValueBudget
  have hK : 0 ≤ K := B.pressureValueBudget_nonneg
  let C := 2 * (K + 1) * (B.scale ^ 2 + 1)
  refine ⟨C, by dsimp [C]; positivity, fun x ↦ (B.abs_cartesianPressure_le hscale x).trans ?_⟩
  have hden : 0 < B.scale ^ 2 + ‖x‖ ^ 2 := by positivity
  have hratio : B.scale ^ 2 / (B.scale ^ 2 + ‖x‖ ^ 2) ≤
      2 * (B.scale ^ 2 + 1) / (1 + ‖x‖) ^ 2 := by
    apply (div_le_div_iff₀ hden (by positivity)).mpr
    nlinarith only [mul_nonneg (sq_nonneg B.scale) (sq_nonneg (‖x‖ - 1)),
      sq_nonneg (B.scale ^ 2), sq_nonneg ‖x‖]
  calc
    _ ≤ K * (2 * (B.scale ^ 2 + 1) / (1 + ‖x‖) ^ 2) :=
      mul_le_mul_of_nonneg_left hratio hK
    _ ≤ (K + 1) * (2 * (B.scale ^ 2 + 1) / (1 + ‖x‖) ^ 2) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
    _ = _ := by dsimp [C]; ring

/-- The actual pressure has finite whole-space `L²` energy. -/
theorem CandidateCoefficients.memLp_two_cartesianPressure {M L : ℕ}
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) :
    MemLp B.cartesianPressure 2 volume := by
  obtain ⟨C, hC, hbound⟩ := B.exists_one_add_norm_sq_bound_cartesianPressure hscale
  have hdim : (Module.finrank ℝ (ℝ^3) : ℝ) < 4 := by
    simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat]
    norm_num
  apply (integrable_norm_rpow_iff B.measurable_cartesianPressure.aestronglyMeasurable
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).mp
  apply ((integrable_one_add_norm (μ := volume) hdim).const_mul (C ^ 2)).mono'
  · exact B.measurable_cartesianPressure.norm.pow_const 2 |>.aestronglyMeasurable
  · apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    calc
      _ ≤ (C / (1 + ‖x‖) ^ 2) ^ (2 : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg _) (hbound x) (by norm_num)
      _ = C ^ 2 * (1 + ‖x‖) ^ (-4 : ℝ) := by
        rw [Real.rpow_two, Real.rpow_neg (by positivity), Real.rpow_ofNat]
        field_simp

end NavierStokes.SpectralProfile
