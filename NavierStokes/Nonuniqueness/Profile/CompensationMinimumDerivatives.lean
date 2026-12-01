/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CompensationInterpolation
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularBounds
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRadialBounds
public import PDE.Analysis.SpecialFunctions.Trigonometric.SecondDifference

/-!
# Second differences and second derivatives of the compensation entries

The radial second difference of an entry with step `H` differs from `H ^ 2` times its second
radial derivative by at most `(5 / 48) H ^ 4 M₄`, with the radial fourth moment `M₄` of the
coefficients, once `H` times every radial frequency is at most `1`
(`CompensationCoefficients.abs_radialSecondDifference_sub_le`); the angular second difference
compares in the same way with the angular second derivative and the angular fourth moment
(`CompensationCoefficients.abs_angularSecondDifference_sub_le`). The angular second derivative
admits the bilinear interpolation estimate with the mixed moment `∑ |c| n ^ 2 k ^ 2` and the
angular fourth moment
(`CompensationCoefficients.abs_angularSecondDerivative_sub_bilinearInterpolant_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open scoped BigOperators ContDiff
open PDE.Analysis.Approximation Finset

/-! ### Basis functions -/

/-- For a frequency-step product of magnitude at most one, the radial central second difference
differs from `H²` times the second derivative by at most `5/48` times the fourth power. -/
theorem compensationRadialMode_secondDifference_sub_le (slot : Fin 6) (m : ℕ) {H : ℝ}
    (hH : |compensationRadialFrequency slot m * H| ≤ 1) (t : ℝ) :
    |compensationRadialMode slot m (t + H) - 2 * compensationRadialMode slot m t +
        compensationRadialMode slot m (t - H) -
        H ^ 2 * iteratedDeriv 2 (compensationRadialMode slot m) t| ≤
      5 / 48 * (compensationRadialFrequency slot m * H) ^ 4 := by
  fin_cases slot <;> dsimp [compensationRadialMode, compensationRadialFrequency] at hH ⊢
  all_goals first
    | exact PDE.Analysis.abs_cos_secondDifference_sub_le hH t
    | exact PDE.Analysis.abs_sin_secondDifference_sub_le hH t

/-- For a frequency-step product of magnitude at most one, the angular central second difference has
fourth-order error at most `5/48` times that product to the fourth power. -/
theorem compensationAngularMode_secondDifference_sub_le (slot : Fin 6) (l : ℕ) {H : ℝ}
    (hH : |compensationAngularFrequency slot l * H| ≤ 1) (θ : ℝ) :
    |compensationAngularMode slot l (θ + H) - 2 * compensationAngularMode slot l θ +
        compensationAngularMode slot l (θ - H) -
        H ^ 2 * iteratedDeriv 2 (compensationAngularMode slot l) θ| ≤
      5 / 48 * (compensationAngularFrequency slot l * H) ^ 4 := by
  fin_cases slot <;> dsimp [compensationAngularMode, compensationAngularFrequency] at hH ⊢
  all_goals first
    | exact PDE.Analysis.abs_cos_secondDifference_sub_le hH θ
    | exact PDE.Analysis.abs_sin_secondDifference_sub_le hH θ

/-! ### Second differences of the entries -/

/-- **Radial second difference.** -/
theorem CompensationCoefficients.abs_radialSecondDifference_sub_le {M L : ℕ}
    (Q : CompensationCoefficients M L) (slot : Fin 6) {H : ℝ}
    (hH : ∀ m : Fin M, |compensationRadialFrequency slot m * H| ≤ 1) (t θ : ℝ) :
    |Q.normalizedEntry slot (t + H) θ - 2 * Q.normalizedEntry slot t θ +
        Q.normalizedEntry slot (t - H) θ - H ^ 2 * Q.radialAngularDerivative slot 2 0 t θ| ≤
      5 / 48 * H ^ 4 * Q.radialDerivativeBudget slot 4 := by
  have e : Q.normalizedEntry slot (t + H) θ - 2 * Q.normalizedEntry slot t θ +
      Q.normalizedEntry slot (t - H) θ - H ^ 2 * Q.radialAngularDerivative slot 2 0 t θ =
      ∑ m : Fin M, ∑ l : Fin L, Q.coefficient slot m l *
        (compensationRadialMode slot m (t + H) - 2 * compensationRadialMode slot m t +
          compensationRadialMode slot m (t - H) -
          H ^ 2 * iteratedDeriv 2 (compensationRadialMode slot m) t) *
        compensationAngularMode slot l θ := by
    simp only [CompensationCoefficients.normalizedEntry,
      CompensationCoefficients.radialAngularDerivative, iteratedDeriv_zero, mul_sum,
      ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    ring
  rw [e]
  unfold CompensationCoefficients.radialDerivativeBudget
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ ↦ ?_)
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ ↦ ?_)
  rw [abs_mul, abs_mul]
  have h1 := compensationRadialMode_secondDifference_sub_le slot m (hH m) t
  have h2 := abs_compensationAngularMode_le_one slot l θ
  calc _ ≤ |Q.coefficient slot m l| * (5 / 48 * (compensationRadialFrequency slot m * H) ^ 4) *
        1 := mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h2 (abs_nonneg _)
          (mul_nonneg (abs_nonneg _) (by positivity))
    _ = _ := by ring

/-- **Angular second difference.** -/
theorem CompensationCoefficients.abs_angularSecondDifference_sub_le {M L : ℕ}
    (Q : CompensationCoefficients M L) (slot : Fin 6) {H : ℝ}
    (hH : ∀ l : Fin L, |compensationAngularFrequency slot l * H| ≤ 1) (t θ : ℝ) :
    |Q.normalizedEntry slot t (θ + H) - 2 * Q.normalizedEntry slot t θ +
        Q.normalizedEntry slot t (θ - H) - H ^ 2 * Q.radialAngularDerivative slot 0 2 t θ| ≤
      5 / 48 * H ^ 4 * ∑ m : Fin M, ∑ l : Fin L,
        |Q.coefficient slot m l| * compensationAngularFrequency slot l ^ 4 := by
  have e : Q.normalizedEntry slot t (θ + H) - 2 * Q.normalizedEntry slot t θ +
      Q.normalizedEntry slot t (θ - H) - H ^ 2 * Q.radialAngularDerivative slot 0 2 t θ =
      ∑ m : Fin M, ∑ l : Fin L, Q.coefficient slot m l * compensationRadialMode slot m t *
        (compensationAngularMode slot l (θ + H) - 2 * compensationAngularMode slot l θ +
          compensationAngularMode slot l (θ - H) -
          H ^ 2 * iteratedDeriv 2 (compensationAngularMode slot l) θ) := by
    simp only [CompensationCoefficients.normalizedEntry,
      CompensationCoefficients.radialAngularDerivative, iteratedDeriv_zero, mul_sum,
      ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    ring
  rw [e, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ ↦ ?_)
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ ↦ ?_)
  rw [abs_mul, abs_mul]
  have h1 := compensationAngularMode_secondDifference_sub_le slot l (hH l) θ
  have h2 := abs_compensationRadialMode_le_one slot m t
  calc _ ≤ |Q.coefficient slot m l| * 1 *
        (5 / 48 * (compensationAngularFrequency slot l * H) ^ 4) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)) h1 (abs_nonneg _)
          (mul_nonneg (abs_nonneg _) (by norm_num))
    _ = _ := by ring

/-! ### Interpolation of the angular second derivative -/

/-- The angular fourth moment `∑ |c| k ^ 4` of an entry. -/
def CompensationCoefficients.angularFourthBudget {M L : ℕ} (Q : CompensationCoefficients M L)
    (slot : Fin 6) : ℝ :=
  ∑ m : Fin M, ∑ l : Fin L, |Q.coefficient slot m l| * compensationAngularFrequency slot l ^ 4

/-- Each fourth-angular-derivative coefficient budget is nonnegative. -/
theorem CompensationCoefficients.angularFourthBudget_nonneg {M L : ℕ}
    (Q : CompensationCoefficients M L) (slot : Fin 6) : 0 ≤ Q.angularFourthBudget slot :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun l _ ↦
    mul_nonneg (abs_nonneg _) (pow_nonneg (compensationAngularFrequency_nonneg slot l) _)

/-- The fourth angular derivative of each compensation entry is bounded by its coefficient budget at
every point. -/
theorem CompensationCoefficients.abs_radialAngularDerivative_four_le {M L : ℕ}
    (Q : CompensationCoefficients M L) (slot : Fin 6) (t θ : ℝ) :
    |Q.radialAngularDerivative slot 0 4 t θ| ≤ Q.angularFourthBudget slot := by
  unfold CompensationCoefficients.radialAngularDerivative angularFourthBudget
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ ↦ ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ ↦ ?_)
  rw [abs_mul, abs_mul, iteratedDeriv_zero]
  calc _ ≤ |Q.coefficient slot m l| * 1 * compensationAngularFrequency slot l ^ 4 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (abs_compensationRadialMode_le_one slot m t)
          (abs_nonneg _)) (abs_iteratedDeriv_compensationAngularMode_le slot l 4 θ)
          (abs_nonneg _) (by simp)
    _ = _ := by ring

/-- Differentiating the radial factor gives the next radial derivative. -/
theorem CompensationCoefficients.hasDerivAt_radialAngularDerivative_radial {M L : ℕ}
    (Q : CompensationCoefficients M L) (slot : Fin 6) (k j : ℕ) (t θ : ℝ) :
    HasDerivAt (fun z ↦ Q.radialAngularDerivative slot k j z θ)
      (Q.radialAngularDerivative slot (k + 1) j t θ) t := by
  unfold CompensationCoefficients.radialAngularDerivative
  apply HasDerivAt.fun_sum
  intro m _
  apply HasDerivAt.fun_sum
  intro l _
  have hc := contDiff_infty.mp (contDiff_compensationRadialMode slot m) (k + 1)
  have hd := (hc.differentiable_iteratedDeriv' k t).hasDerivAt
  rw [← iteratedDeriv_succ] at hd
  exact (hd.const_mul _).mul_const _

/-- **Interpolation of the angular second derivative.** -/
theorem CompensationCoefficients.abs_angularSecondDerivative_sub_bilinearInterpolant_le
    {M L : ℕ} (Q : CompensationCoefficients M L) (slot : Fin 6)
    {a b c d t θ : ℝ} (hab : a < b) (hcd : c < d)
    (ht : t ∈ Set.Icc a b) (hθ : θ ∈ Set.Icc c d) :
    |Q.radialAngularDerivative slot 0 2 t θ -
      bilinearInterpolant (Q.radialAngularDerivative slot 0 2) a b c d t θ| ≤
        Q.angularSecondDerivativeBudget slot 2 * (b - a) ^ 2 / 8 +
          Q.angularFourthBudget slot * (d - c) ^ 2 / 8 := by
  apply abs_sub_bilinearInterpolant_le
    (fx := Q.radialAngularDerivative slot 1 2) (fxx := Q.radialAngularDerivative slot 2 2)
    (fy := Q.radialAngularDerivative slot 0 3) (fyy := Q.radialAngularDerivative slot 0 4)
    hab hcd
  · intro v _
    exact (continuous_iff_continuousAt.mpr fun u ↦
      (Q.hasDerivAt_radialAngularDerivative_radial slot 0 2 u v).continuousAt).continuousOn
  · intro v _ u _
    exact Q.hasDerivAt_radialAngularDerivative_radial slot 0 2 u v
  · intro v _ u _
    exact Q.hasDerivAt_radialAngularDerivative_radial slot 1 2 u v
  · intro v _ u _
    exact Q.abs_radialAngularDerivative_two_le slot 2 u v
  · intro u _
    exact (continuous_iff_continuousAt.mpr fun v ↦
      (Q.hasDerivAt_radialAngularDerivative slot 0 2 u v).continuousAt).continuousOn
  · intro u _ v _
    exact Q.hasDerivAt_radialAngularDerivative slot 0 2 u v
  · intro u _ v _
    exact Q.hasDerivAt_radialAngularDerivative slot 0 3 u v
  · intro u _ v _
    exact Q.abs_radialAngularDerivative_four_le slot u v
  · exact ht
  · exact hθ

/-- **Bilinear interpolation of an entry with given second-derivative bounds** on the cell. -/
theorem CompensationCoefficients.abs_sub_bilinearInterpolant_le_of_bounds {M L : ℕ}
    (Q : CompensationCoefficients M L) (slot : Fin 6) {a b c d t θ Dt Dh : ℝ}
    (hab : a < b) (hcd : c < d)
    (hDt : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc c d,
      |iteratedDeriv 2 (fun s ↦ Q.normalizedEntry slot s v) u| ≤ Dt)
    (hDh : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc c d, |Q.radialAngularDerivative slot 0 2 u v| ≤ Dh)
    (ht : t ∈ Set.Icc a b) (hθ : θ ∈ Set.Icc c d) :
    |Q.normalizedEntry slot t θ -
      bilinearInterpolant (fun u w ↦ Q.normalizedEntry slot u w) a b c d t θ| ≤
        Dt * (b - a) ^ 2 / 8 + Dh * (d - c) ^ 2 / 8 := by
  have hr (j : ℕ) (v u : ℝ) :
      HasDerivAt (fun z ↦ iteratedDeriv j (fun s ↦ Q.normalizedEntry slot s v) z)
        (iteratedDeriv (j + 1) (fun s ↦ Q.normalizedEntry slot s v) u) u := by
    have hc := contDiff_infty.mp (Q.contDiff_radial_normalizedEntry slot v) (j + 1)
    have h := (hc.differentiable_iteratedDeriv' j u).hasDerivAt
    rwa [← iteratedDeriv_succ] at h
  have hzero : Q.radialAngularDerivative slot 0 0 = fun u v ↦ Q.normalizedEntry slot u v := by
    funext u v
    rw [Q.radialAngularDerivative_zero slot 0 u v, iteratedDeriv_zero]
  have hz (u : ℝ) : Q.radialAngularDerivative slot 0 0 u = Q.normalizedEntry slot u := by
    funext v
    exact congrFun (congrFun hzero u) v
  apply abs_sub_bilinearInterpolant_le
    (fx := fun u v ↦ iteratedDeriv 1 (fun s ↦ Q.normalizedEntry slot s v) u)
    (fxx := fun u v ↦ iteratedDeriv 2 (fun s ↦ Q.normalizedEntry slot s v) u)
    (fy := Q.radialAngularDerivative slot 0 1)
    (fyy := Q.radialAngularDerivative slot 0 2) hab hcd
  · intro v _
    exact ((Q.contDiff_radial_normalizedEntry slot v).continuous).continuousOn
  · intro v _ u _
    have := hr 0 v u
    simpa only [iteratedDeriv_zero] using this
  · intro v _ u _
    exact hr 1 v u
  · intro v hv u hu
    exact hDt u (Set.Ioo_subset_Icc_self hu) v hv
  · intro u _
    rw [← hz u]
    exact (continuous_iff_continuousAt.mpr
      (fun v ↦ (Q.hasDerivAt_radialAngularDerivative slot 0 0 u v).continuousAt)).continuousOn
  · intro u _ v _
    rw [← hz u]
    exact Q.hasDerivAt_radialAngularDerivative slot 0 0 u v
  · intro u _ v _
    exact Q.hasDerivAt_radialAngularDerivative slot 0 1 u v
  · intro u hu v hv
    exact hDh u hu v (Set.Ioo_subset_Icc_self hv)
  · exact ht
  · exact hθ

end NavierStokes.SpectralProfile
