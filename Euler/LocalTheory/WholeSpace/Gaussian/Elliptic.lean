/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.LocalTheory.WholeSpace.Gaussian.Fields
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import PDE.FDeriv.Laplacian.Intrinsic

/-!
# Heat remainders for the logarithmic estimate

The derivative of a smooth field splits along three heat scales. The high part, from time
zero to `ε`, is of order `ε^{1/4}` times the third `L²` jet. The middle part uses an
elliptic identity `ΔA = ∂ₐG - ∂_b H`, with `G` and `H` bounded by `W`, so the averaged second
derivatives are at most `middleCost·t⁻¹·W`. Integrating from `ε` to one gives the logarithm.
The low part at time one is bounded by `lowCost` times the `L²` norm. This is the heat form
of the kernel split behind the logarithmic bound (6.7) in §6.3: the paper's regions `|z| < d`,
`d < |z| < 2` and the far region correspond to the high, middle and low parts. The
partial-derivative rules, including the commutation of `∂ⱼ` with `Δ`, are LeanPDE's.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 6.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 20.
-/

public section

section

noncomputable section

namespace Euler.WholeSpaceGaussian

open MeasureTheory InnerProductSpace EulerSmoothLimit Filter Set ContinuousLinearMap
  EulerLpTranslation EulerLpTranslation.SmoothL2Field EulerMeanSobolevBoundedField
open scoped ContDiff ENNReal RealInnerProductSpace Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The heat remainder of one spatial derivative is O(ε^(1/4))
times the third spatial L² tensor. -/
private theorem derivative_high_remainder (A : SmoothL2Field V) (j : Fin 3) (x : ℝ^3)
    {ε : ℝ} (hε : 0 < ε) :
    ‖fderiv ℝ A.field x (basisVector j) -
        average ε (A.directionalField (basisVector j)).field x‖ ≤
      3 * ε ^ ((1:ℝ) / 4) * ‖A.jetLp 3‖ := by
  let D := A.directionalField (basisVector j)
  let F : ℝ → V := fun t ↦ scaledAverage t D.field x
  let B : ℝ → ℝ := fun t ↦ (3 / 4:ℝ) * t ^ (-(3:ℝ) / 4) * ‖A.jetLp 3‖
  have hc : Continuous F := scaledAverage_continuous D.field D.smooth.continuous
    ‖finiteField D‖ (field_sup_bound D) x
  have hd (t : ℝ) (ht : t ∈ Ioo 0 ε) :
      HasDerivAt F ((1 / 4:ℝ) • secondAverage t D.field x) t :=
    scaledAverage_field_hasDerivAt ht.1 D x
  have hb (t : ℝ) (ht : t ∈ Ioo 0 ε) : ‖deriv F t‖ ≤ B t := by
    rw [(hd t ht).deriv, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1 / 4)]
    have h := mul_le_mul_of_nonneg_left (secondAverage_directional_bound ht.1 A j x)
      (by norm_num : (0:ℝ) ≤ 1 / 4)
    exact h.trans_eq (by dsimp [B]; ring)
  have hbi : IntervalIntegrable B volume 0 ε :=
    ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ) < -(3:ℝ) / 4)).const_mul
      (3 / 4:ℝ)).mul_const ‖A.jetLp 3‖
  have h := norm_sub_le_integral_of_norm_deriv_le_of_le hε.le hc.continuousOn
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (Eventually.of_forall hb) hbi
  have he : (∫ t in (0:ℝ)..ε, B t) = 3 * ε ^ ((1:ℝ) / 4) * ‖A.jetLp 3‖ := by
    dsimp [B]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num : (-1:ℝ) < -(3:ℝ) / 4))]
    rw [show -(3:ℝ) / 4 + 1 = (1:ℝ) / 4 by norm_num,
      Real.zero_rpow (by norm_num : (1:ℝ) / 4 ≠ 0)]
    ring
  rw [he] at h
  change ‖scaledAverage ε D.field x - scaledAverage 0 D.field x‖ ≤ _ at h
  rw [scaledAverage_eq hε, scaledAverage_zero, norm_sub_rev] at h
  exact h

end Euler.WholeSpaceGaussian

end

end

section

/-! The logarithmic middle heat scales for an elliptic curl equation. -/

noncomputable section

namespace Euler.WholeSpaceGaussian

open MeasureTheory InnerProductSpace EulerSmoothLimit Filter Set ContinuousLinearMap
  EulerLpTranslation EulerLpTranslation.SmoothL2Field EulerMeanSobolevBoundedField Laplacian
open scoped ContDiff ENNReal RealInnerProductSpace Topology
open PDE (partialDeriv_sub)

/-- The middle constant `5·2^{3/2}`. -/
def middleCost : ℝ := 5 * (2:ℝ) ^ ((3:ℝ) / 2)

/-- The second average of `∂ⱼA` under the elliptic identity, in terms of second averages of `G`
and `H`. -/
private theorem secondAverage_elliptic (A G H : SmoothL2Field ℝ) (a b j : Fin 3)
    (hΔ : ∀ y, Δ A.field y = ∂[a] G.field y - ∂[b] H.field y)
    {t : ℝ} (ht : 0 < t) (x : ℝ^3) :
    secondAverage t (A.directionalField (basisVector j)).field x =
      average t ((G.directionalField (basisVector a)).directionalField (basisVector j)).field x -
        average t
          ((H.directionalField (basisVector b)).directionalField (basisVector j)).field x := by
  rw [secondAverage_eq_laplacian ht]
  have he : Δ (A.directionalField (basisVector j)).field =
      fun y ↦ ((G.directionalField (basisVector a)).directionalField (basisVector j)).field y -
        ((H.directionalField (basisVector b)).directionalField (basisVector j)).field y := by
    funext y
    change Δ (∂[j] A.field) y = _
    rw [← partialDeriv_laplacian_at j (A.smooth.contDiffAt.of_le (by simp)), funext hΔ,
      partialDeriv_sub ((G.smooth.partialDeriv a).differentiable (by simp) y)
        ((H.smooth.partialDeriv b).differentiable (by simp) y)]
    rfl
  rw [he, average_sub ht _ _
    ((G.directionalField (basisVector a)).directionalField (basisVector j)).memLp
    ((H.directionalField (basisVector b)).directionalField (basisVector j)).memLp]

/-- `|(1/4)·secondAverage t (∂ⱼA)(x)| ≤ middleCost·t⁻¹·W` under the elliptic identity. -/
private theorem secondAverage_elliptic_bound (A G H : SmoothL2Field ℝ) (a b j : Fin 3)
    (hΔ : ∀ y, Δ A.field y = ∂[a] G.field y - ∂[b] H.field y)
    (W : ℝ) (hG : ∀ y, ‖G.field y‖ ≤ W) (hH : ∀ y, ‖H.field y‖ ≤ W)
    {t : ℝ} (ht : 0 < t) (x : ℝ^3) :
    ‖(1 / 4:ℝ) • secondAverage t (A.directionalField (basisVector j)).field x‖ ≤
      middleCost * t⁻¹ * W := by
  have hg := average_field_second_bound ht G W hG (basisVector j) (basisVector a) x
  have hh := average_field_second_bound ht H W hH (basisVector j) (basisVector b) x
  simp only [norm_basisVector, mul_one] at hg hh
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1 / 4),
    secondAverage_elliptic A G H a b j hΔ ht x]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num : (0:ℝ) ≤ 1 / 4)).trans
  have h := mul_le_mul_of_nonneg_left (add_le_add hg hh) (by norm_num : (0:ℝ) ≤ 1 / 4)
  exact h.trans_eq (by unfold middleCost; ring)

/-- Integrating the 1/t estimate gives the logarithmic middle term. -/
private theorem derivative_elliptic_middle (A G H : SmoothL2Field ℝ) (a b j : Fin 3)
    (hΔ : ∀ y, Δ A.field y = ∂[a] G.field y - ∂[b] H.field y)
    (W : ℝ) (hG : ∀ y, ‖G.field y‖ ≤ W) (hH : ∀ y, ‖H.field y‖ ≤ W)
    (x : ℝ^3) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ‖average ε (A.directionalField (basisVector j)).field x -
        average 1 (A.directionalField (basisVector j)).field x‖ ≤
      middleCost * W * (-Real.log ε) := by
  let D := A.directionalField (basisVector j)
  let F : ℝ → ℝ := fun t ↦ scaledAverage t D.field x
  let B : ℝ → ℝ := fun t ↦ middleCost * t⁻¹ * W
  have hc : Continuous F := scaledAverage_continuous D.field D.smooth.continuous
    ‖finiteField D‖ (field_sup_bound D) x
  have hd (t : ℝ) (ht : t ∈ Ioo ε 1) :
      HasDerivAt F ((1 / 4:ℝ) • secondAverage t D.field x) t :=
    scaledAverage_field_hasDerivAt (hε.trans ht.1) D x
  have hb (t : ℝ) (ht : t ∈ Ioo ε 1) : ‖deriv F t‖ ≤ B t := by
    rw [(hd t ht).deriv]
    exact secondAverage_elliptic_bound A G H a b j hΔ W hG hH (hε.trans ht.1) x
  have hbi : IntervalIntegrable B volume ε 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc hε1
    exact (continuousOn_const.mul (continuousOn_id.inv₀
      (fun t ht ↦ (hε.trans_le (And.left ht)).ne'))).mul continuousOn_const
  have h := norm_sub_le_integral_of_norm_deriv_le_of_le hε1 hc.continuousOn
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (Eventually.of_forall hb) hbi
  have he : (∫ t in ε..(1:ℝ), B t) = middleCost * W * (-Real.log ε) := by
    dsimp [B]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      integral_inv_of_pos hε (by norm_num)]
    simp only [one_div, Real.log_inv]
    ring
  rw [he] at h
  change ‖scaledAverage 1 D.field x - scaledAverage ε D.field x‖ ≤ _ at h
  rw [scaledAverage_eq (by norm_num : (0:ℝ) < 1), scaledAverage_eq hε, norm_sub_rev] at h
  exact h

/-- The three heat scales, with every term attached to the original field. -/
theorem elliptic_derivative_split (A G H : SmoothL2Field ℝ) (a b j : Fin 3)
    (hΔ : ∀ y, Δ A.field y = ∂[a] G.field y - ∂[b] H.field y)
    (W : ℝ) (hG : ∀ y, ‖G.field y‖ ≤ W) (hH : ∀ y, ‖H.field y‖ ≤ W)
    (x : ℝ^3) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ‖∂[j] A.field x‖ ≤
      lowCost * ‖A.toLp‖ + middleCost * W * (-Real.log ε) + 3 * ε ^ ((1:ℝ) / 4) * ‖A.jetLp 3‖ := by
  have hh := derivative_high_remainder A j x hε
  have hm := derivative_elliptic_middle A G H a b j hΔ W hG hH x hε hε1
  have hl := average_field_first_bound A (basisVector j) x
  simp only [norm_basisVector, mul_one] at hl
  let v := ∂[j] A.field x
  let m := average ε (A.directionalField (basisVector j)).field x
  let l := average 1 (A.directionalField (basisVector j)).field x
  have he : v = (v - m) + (m - l) + l := by ring
  calc
    ‖v‖ = ‖(v - m) + (m - l) + l‖ := congrArg norm he
    _ ≤ (‖v - m‖ + ‖m - l‖) + ‖l‖ := (norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by
      change ‖v - m‖ ≤ _ at hh
      change ‖m - l‖ ≤ _ at hm
      change ‖l‖ ≤ _ at hl
      linarith

end Euler.WholeSpaceGaussian

end

end
