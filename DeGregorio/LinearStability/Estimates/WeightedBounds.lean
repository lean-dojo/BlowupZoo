/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.MeasureTheory.Lp.WeightedL2
public import DeGregorio.LinearStability.Coercivity
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Weighted pairings on the profile support

These estimates apply the `L²` Cauchy–Schwarz inequality to square-root weighted
functions on `(0,L)`. Only interior nonnegativity is required: the profile weights may
be singular at the endpoints and have either sign outside the support.

`residual_pairing_le` is the residual estimate (4.47) of Chen, Hou and Huang, with an absolute
value on the left. Its hypotheses are weighted square-integrability of the residual and of the
perturbation.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.4.1, estimate (4.47).
-/

@[expose] public section

namespace DeGregorio.LinearStability

open MeasureTheory Set

noncomputable section

/-- Square-root weighted `L²` membership gives integrability of the energy density. -/
theorem integrableOn_weighted_sq
    {L : ℝ} {f phi : ℝ → ℝ}
    (hphi : ∀ x ∈ Ioo 0 L, 0 ≤ phi x)
    (hf : MemLp (fun x ↦ f x * √(phi x)) 2 (volume.restrict (Ioo 0 L))) :
    IntegrableOn (fun x ↦ f x ^ 2 * phi x) (Ioo 0 L) := by
  refine hf.integrable_sq.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simp only [mul_pow, Real.sq_sqrt (hphi x hx)]

/-- A bounded mixed-weight coefficient gives a Cauchy–Schwarz bound on the support.

The weights are required to be nonnegative only on `(0,L)`. -/
theorem abs_integral_mixed_weight_le
    {L K : ℝ} {a b w phi psi : ℝ → ℝ}
    (hK : 0 ≤ K)
    (hphi : ∀ x ∈ Ioo 0 L, 0 ≤ phi x)
    (hpsi : ∀ x ∈ Ioo 0 L, 0 ≤ psi x)
    (hcompare : ∀ x ∈ Ioo 0 L, |w x| ≤ K * √(phi x) * √(psi x))
    (ha : MemLp (fun x ↦ a x * √(phi x)) 2 (volume.restrict (Ioo 0 L)))
    (hb : MemLp (fun x ↦ b x * √(psi x)) 2 (volume.restrict (Ioo 0 L))) :
    |∫ x in Ioo 0 L, a x * b x * w x| ≤
      K * √(∫ x in Ioo 0 L, a x ^ 2 * phi x) *
        √(∫ x in Ioo 0 L, b x ^ 2 * psi x) := by
  -- Without integrability the integral is `0` by convention and the bound is trivial.
  by_cases hterm : IntegrableOn (fun x ↦ a x * b x * w x) (Ioo 0 L)
  swap
  · rw [MeasureTheory.integral_undef hterm, abs_zero]
    positivity
  have hprod : IntegrableOn
      (fun x ↦ (a x * √(phi x)) * (b x * √(psi x))) (Ioo 0 L) :=
    ha.integrable_mul hb
  have hpoint : ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      |a x * b x * w x| ≤ K * |(a x * √(phi x)) * (b x * √(psi x))| := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    calc
      |a x * b x * w x| = |a x| * |b x| * |w x| := by simp only [abs_mul]
      _ ≤ |a x| * |b x| * (K * √(phi x) * √(psi x)) :=
        mul_le_mul_of_nonneg_left (hcompare x hx) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = K * |(a x * √(phi x)) * (b x * √(psi x))| := by
        simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        ring
  have hcs := integral_abs_mul_le_sqrt_integral_sq ha hb
  have haSq :
      (∫ x in Ioo 0 L, (a x * √(phi x)) ^ 2) =
        ∫ x in Ioo 0 L, a x ^ 2 * phi x := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simp only [mul_pow, Real.sq_sqrt (hphi x hx)]
  have hbSq :
      (∫ x in Ioo 0 L, (b x * √(psi x)) ^ 2) =
        ∫ x in Ioo 0 L, b x ^ 2 * psi x := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simp only [mul_pow, Real.sq_sqrt (hpsi x hx)]
  rw [haSq, hbSq] at hcs
  calc
    |∫ x in Ioo 0 L, a x * b x * w x| ≤
        ∫ x in Ioo 0 L, |a x * b x * w x| := abs_integral_le_integral_abs
    _ ≤ ∫ x in Ioo 0 L, K * |(a x * √(phi x)) * (b x * √(psi x))| :=
      integral_mono_ae hterm.abs (hprod.abs.const_mul K) hpoint
    _ = K * ∫ x in Ioo 0 L, |(a x * √(phi x)) * (b x * √(psi x))| :=
      integral_const_mul _ _
    _ ≤ K * (√(∫ x in Ioo 0 L, a x ^ 2 * phi x) *
        √(∫ x in Ioo 0 L, b x ^ 2 * psi x)) :=
      mul_le_mul_of_nonneg_left hcs hK
    _ = _ := by rw [mul_assoc]

/-- Cauchy–Schwarz for a single singular weight; product integrability follows from `L²`. -/
private theorem abs_integral_weighted_mul_le
    {L : ℝ} {f g phi : ℝ → ℝ}
    (hphi : ∀ x ∈ Ioo 0 L, 0 ≤ phi x)
    (hf : MemLp (fun x ↦ f x * √(phi x)) 2 (volume.restrict (Ioo 0 L)))
    (hg : MemLp (fun x ↦ g x * √(phi x)) 2 (volume.restrict (Ioo 0 L))) :
    |∫ x in Ioo 0 L, f x * g x * phi x| ≤
      √(∫ x in Ioo 0 L, f x ^ 2 * phi x) *
        √(∫ x in Ioo 0 L, g x ^ 2 * phi x) := by
  have hterm : IntegrableOn (fun x ↦ f x * g x * phi x) (Ioo 0 L) := by
    refine (hf.integrable_mul hg).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simp only [Pi.mul_apply]
    calc
      f x * √(phi x) * (g x * √(phi x)) = f x * g x * √(phi x) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt (hphi x hx)]
  have hcompare : ∀ x ∈ Ioo 0 L, |phi x| ≤ 1 * √(phi x) * √(phi x) := by
    intro x hx
    rw [abs_of_nonneg (hphi x hx), one_mul, Real.mul_self_sqrt (hphi x hx)]
  simpa only [one_mul] using
    abs_integral_mixed_weight_le (by positivity) hphi hphi hcompare hf hg

/-- Two-component Cauchy–Schwarz preserves the common derivative-energy coefficient `μ`. -/
private theorem sqrt_pairing_add_le
    {a b c d μ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hμ : 0 ≤ μ) :
    √a * √c + μ * (√b * √d) ≤ √(a + μ * b) * √(c + μ * d) := by
  have hf : ∀ i : Bool, 0 ≤ if i then a else μ * b := by
    intro i
    cases i <;> simp [ha, mul_nonneg hμ hb]
  have hg : ∀ i : Bool, 0 ≤ if i then c else μ * d := by
    intro i
    cases i <;> simp [hc, mul_nonneg hμ hd]
  have h := Real.sum_sqrt_mul_sqrt_le Finset.univ hf hg
  simp only [Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true] at h
  rw [Real.sqrt_mul hμ, Real.sqrt_mul hμ] at h
  have hproduct : √μ * √b * (√μ * √d) = μ * (√b * √d) := by
    calc
      √μ * √b * (√μ * √d) = √μ ^ 2 * (√b * √d) := by ring
      _ = _ := by rw [Real.sq_sqrt hμ]
  simpa only [hproduct] using h

/-- Equation (4.47): the residual pairing is bounded by `error(ω̄) E`.

`F` and `FX` are the profile residual and its derivative, assumed to be in weighted `L²`. -/
theorem residual_pairing_le
    {L μ : ℝ} {F FX omega omegaX phi psi : ℝ → ℝ}
    (hμ : 0 ≤ μ)
    (hphi : ∀ x ∈ Ioo 0 L, 0 ≤ phi x)
    (hpsi : ∀ x ∈ Ioo 0 L, 0 ≤ psi x)
    (hF : MemLp (fun x ↦ F x * √(phi x)) 2 (volume.restrict (Ioo 0 L)))
    (hFX : MemLp (fun x ↦ FX x * √(psi x)) 2 (volume.restrict (Ioo 0 L)))
    (homega : MemLp (fun x ↦ omega x * √(phi x)) 2 (volume.restrict (Ioo 0 L)))
    (homegaX : MemLp (fun x ↦ omegaX x * √(psi x)) 2 (volume.restrict (Ioo 0 L))) :
    |(∫ x in Ioo 0 L, F x * omega x * phi x) +
        μ * ∫ x in Ioo 0 L, FX x * omegaX x * psi x| ≤
      √((∫ x in Ioo 0 L, F x ^ 2 * phi x) +
          μ * ∫ x in Ioo 0 L, FX x ^ 2 * psi x) *
        √((∫ x in Ioo 0 L, omega x ^ 2 * phi x) +
          μ * ∫ x in Ioo 0 L, omegaX x ^ 2 * psi x) := by
  calc
    _ ≤ |∫ x in Ioo 0 L, F x * omega x * phi x| +
        |μ * ∫ x in Ioo 0 L, FX x * omegaX x * psi x| := abs_add_le _ _
    _ = |∫ x in Ioo 0 L, F x * omega x * phi x| +
        μ * |∫ x in Ioo 0 L, FX x * omegaX x * psi x| := by
      rw [abs_mul, abs_of_nonneg hμ]
    _ ≤ √(∫ x in Ioo 0 L, F x ^ 2 * phi x) *
          √(∫ x in Ioo 0 L, omega x ^ 2 * phi x) +
        μ * (√(∫ x in Ioo 0 L, FX x ^ 2 * psi x) *
          √(∫ x in Ioo 0 L, omegaX x ^ 2 * psi x)) :=
      add_le_add (abs_integral_weighted_mul_le hphi hF homega)
        (mul_le_mul_of_nonneg_left (abs_integral_weighted_mul_le hpsi hFX homegaX) hμ)
    _ ≤ _ := sqrt_pairing_add_le
      (integral_weighted_sq_nonneg hphi) (integral_weighted_sq_nonneg hpsi)
      (integral_weighted_sq_nonneg hphi) (integral_weighted_sq_nonneg hpsi) hμ

end

end DeGregorio.LinearStability
