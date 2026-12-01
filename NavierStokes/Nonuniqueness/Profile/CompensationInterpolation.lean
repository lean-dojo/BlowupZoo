/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Approximation.BilinearInterpolation
public import NavierStokes.Nonuniqueness.Profile.CompensationGridBounds

/-!
# Sharp compensation interpolation bounds from the actual spectral coefficients

Second radial and angular derivative bounds follow from exact coefficient moments.
They give a bilinear interpolation error quadratic in the cell widths. The values
at the four cell vertices retain cancellation between coefficients; only the
interpolation remainder uses absolute moments.

The sampled vertex values are not numerical certificates by themselves. This
analytic estimate is the bridge needed to certify them on complete cells.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open scoped BigOperators ContDiff
open PDE.Analysis.Approximation

/-- The finite expansion for an angular derivative of a radial derivative. -/
def CompensationCoefficients.radialAngularDerivative {M L : ℕ}
    (Q : CompensationCoefficients M L) (slot : Fin 6) (k j : ℕ) (t θ : ℝ) : ℝ :=
  ∑ m : Fin M, ∑ l : Fin L, Q.coefficient slot m l *
    iteratedDeriv k (compensationRadialMode slot m) t *
      iteratedDeriv j (compensationAngularMode slot l) θ

/-- Angular order zero is the actual radial derivative of the represented entry. -/
theorem CompensationCoefficients.radialAngularDerivative_zero {M L : ℕ}
    (Q : CompensationCoefficients M L) (slot : Fin 6) (k : ℕ) (t θ : ℝ) :
    Q.radialAngularDerivative slot k 0 t θ =
      iteratedDeriv k (fun s ↦ Q.normalizedEntry slot s θ) t := by
  rw [Q.iteratedDeriv_normalizedEntry_eq]
  simp only [radialAngularDerivative, iteratedDeriv_zero]

/-- Differentiating the angular expansion gives its next angular derivative. -/
theorem CompensationCoefficients.hasDerivAt_radialAngularDerivative {M L : ℕ}
    (Q : CompensationCoefficients M L) (slot : Fin 6) (k j : ℕ) (t θ : ℝ) :
    HasDerivAt (Q.radialAngularDerivative slot k j t)
      (Q.radialAngularDerivative slot k (j + 1) t θ) θ := by
  unfold radialAngularDerivative
  apply HasDerivAt.fun_sum
  intro m _
  apply HasDerivAt.fun_sum
  intro l _
  have hc := contDiff_infty.mp (contDiff_compensationAngularMode slot l) (j + 1)
  have hd := (hc.differentiable_iteratedDeriv' j θ).hasDerivAt
  rw [← iteratedDeriv_succ] at hd
  exact hd.const_mul _

/-- Every angular basis derivative is bounded by its angular frequency power. -/
theorem abs_iteratedDeriv_compensationAngularMode_le
    (slot : Fin 6) (l j : ℕ) (θ : ℝ) :
    |iteratedDeriv j (compensationAngularMode slot l) θ| ≤
      compensationAngularFrequency slot l ^ j := by
  have hs (w : ℝ) (hw : 0 ≤ w) :
      |iteratedDeriv j (fun z ↦ Real.sin (w * z)) θ| ≤ w ^ j := by
    rw [congrFun (iteratedDeriv_comp_const_mul (Real.contDiff_sin (n := j)) w) θ,
      abs_mul, abs_pow, abs_of_nonneg hw]
    exact (mul_le_mul_of_nonneg_left (Real.abs_iteratedDeriv_sin_le_one j _)
      (by positivity)).trans_eq (mul_one _)
  have hc (w : ℝ) (hw : 0 ≤ w) :
      |iteratedDeriv j (fun z ↦ Real.cos (w * z)) θ| ≤ w ^ j := by
    rw [congrFun (iteratedDeriv_comp_const_mul (Real.contDiff_cos (n := j)) w) θ,
      abs_mul, abs_pow, abs_of_nonneg hw]
    exact (mul_le_mul_of_nonneg_left (Real.abs_iteratedDeriv_cos_le_one j _)
      (by positivity)).trans_eq (mul_one _)
  fin_cases slot <;> dsimp [compensationAngularMode, compensationAngularFrequency]
  all_goals first | exact hc _ (by positivity) | exact hs _ (by positivity)

/-- Exact mixed moment for the pure second angular derivative of the `k`th radial derivative. -/
def CompensationCoefficients.angularSecondDerivativeBudget {M L : ℕ}
    (Q : CompensationCoefficients M L) (slot : Fin 6) (k : ℕ) : ℝ :=
  ∑ m : Fin M, ∑ l : Fin L, |Q.coefficient slot m l| *
    compensationRadialFrequency slot m ^ k * compensationAngularFrequency slot l ^ 2

/-- The pure angular second derivative budget is nonnegative. -/
theorem CompensationCoefficients.angularSecondDerivativeBudget_nonneg {M L : ℕ}
    (Q : CompensationCoefficients M L) (slot : Fin 6) (k : ℕ) :
    0 ≤ Q.angularSecondDerivativeBudget slot k := by
  unfold angularSecondDerivativeBudget
  apply Finset.sum_nonneg
  intro m _
  apply Finset.sum_nonneg
  intro l _
  exact mul_nonneg (mul_nonneg (abs_nonneg _)
    (pow_nonneg (compensationRadialFrequency_pos slot m).le _)) (sq_nonneg _)

/-- All pure second angular derivatives have the exact mixed-moment bound. -/
theorem CompensationCoefficients.abs_radialAngularDerivative_two_le {M L : ℕ}
    (Q : CompensationCoefficients M L) (slot : Fin 6) (k : ℕ) (t θ : ℝ) :
    |Q.radialAngularDerivative slot k 2 t θ| ≤
      Q.angularSecondDerivativeBudget slot k := by
  unfold radialAngularDerivative angularSecondDerivativeBudget
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [abs_mul, abs_mul]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left
      (abs_iteratedDeriv_compensationRadialMode_le slot m k t) (abs_nonneg _))
    (abs_iteratedDeriv_compensationAngularMode_le slot l 2 θ) (abs_nonneg _)
    (mul_nonneg (abs_nonneg _) (pow_nonneg (compensationRadialFrequency_pos slot m).le _))

/-- The actual spectral derivative admits the sharp bilinear interpolation estimate.
Both second-derivative constants are derived from the finite coefficient arrays. -/
theorem CompensationCoefficients.abs_radialDerivative_sub_bilinearInterpolant_le {M L : ℕ}
    (Q : CompensationCoefficients M L) (slot : Fin 6) (k : ℕ)
    {a b c d t θ : ℝ} (hab : a < b) (hcd : c < d)
    (ht : t ∈ Set.Icc a b) (hθ : θ ∈ Set.Icc c d) :
    |iteratedDeriv k (fun s ↦ Q.normalizedEntry slot s θ) t -
      bilinearInterpolant (Q.radialAngularDerivative slot k 0) a b c d t θ| ≤
        Q.radialDerivativeBudget slot (k + 2) * (b - a) ^ 2 / 8 +
          Q.angularSecondDerivativeBudget slot k * (d - c) ^ 2 / 8 := by
  have hr (j : ℕ) (v u : ℝ) :
      HasDerivAt (fun z ↦ iteratedDeriv j (fun s ↦ Q.normalizedEntry slot s v) z)
        (iteratedDeriv (j + 1) (fun s ↦ Q.normalizedEntry slot s v) u) u := by
    have hc := contDiff_infty.mp (Q.contDiff_radial_normalizedEntry slot v) (j + 1)
    have h := (hc.differentiable_iteratedDeriv' j u).hasDerivAt
    rwa [← iteratedDeriv_succ] at h
  have hzero : Q.radialAngularDerivative slot k 0 =
      fun u v ↦ iteratedDeriv k (fun s ↦ Q.normalizedEntry slot s v) u := by
    funext u v
    exact Q.radialAngularDerivative_zero slot k u v
  rw [← Q.radialAngularDerivative_zero slot k t θ]
  apply abs_sub_bilinearInterpolant_le
    (fx := fun u v ↦ iteratedDeriv (k + 1) (fun s ↦ Q.normalizedEntry slot s v) u)
    (fxx := fun u v ↦ iteratedDeriv (k + 2) (fun s ↦ Q.normalizedEntry slot s v) u)
    (fy := Q.radialAngularDerivative slot k 1)
    (fyy := Q.radialAngularDerivative slot k 2) hab hcd
  · intro v _
    rw [hzero]
    exact ((Q.contDiff_radial_normalizedEntry slot v).continuous_iteratedDeriv k
      (by simp)).continuousOn
  · intro v _ u _
    rw [hzero]
    exact hr k v u
  · intro v _ u _
    exact hr (k + 1) v u
  · intro v _ u _
    exact Q.abs_iteratedDeriv_normalizedEntry_le slot (k + 2) u v
  · intro u _
    exact (continuous_iff_continuousAt.mpr
      (fun v ↦ (Q.hasDerivAt_radialAngularDerivative slot k 0 u v).continuousAt)).continuousOn
  · intro u _ v _
    exact Q.hasDerivAt_radialAngularDerivative slot k 0 u v
  · intro u _ v _
    exact Q.hasDerivAt_radialAngularDerivative slot k 1 u v
  · intro u _ v _
    exact Q.abs_radialAngularDerivative_two_le slot k u v
  · exact ht
  · exact hθ

end NavierStokes.SpectralProfile
