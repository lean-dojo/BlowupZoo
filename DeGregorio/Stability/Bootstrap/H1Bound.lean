/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.TimeDerivative.Coercivity.Velocity
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Calculus.Rademacher

/-!
# From the paper energy to the continuation norm

The weighted energy bounds the perturbation in ordinary `H¹` because both
weights have certified positive floors. Adding back the fixed reference
profile gives the bound on the vorticity needed for continuation.

The reference spline has corners at its support endpoints. We therefore use
its almost-everywhere derivative when adding the two `L²` estimates; no
endpoint differentiability of the spline is assumed.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis

namespace DeGregorio.Stability

open _root_.DeGregorio.LinearStability Profiles Certificates
open TimeDerivative.Coercivity

local notation "f₀" => interpolatedProfile exactSlopes

/-- Bounded paper energy gives a uniform ordinary `H¹` bound on the vorticity. The constant `109`
comes from the certified weight floors and is independent of the evolving slice. -/
theorem lpNorm_add_lpNorm_deriv_le_of_weightedEnergySquared_le
    {g : ℝ → ℝ} {E : ℝ}
    (hg : ContDiff ℝ 1 g)
    (hgodd : Function.Odd g) (hgs : ∀ x, 10 ≤ x → g x = 0)
    (hE : 0 ≤ E)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ (fun x ↦ g x - f₀ x))
    (hbound : weightedEnergySquared originCutoff rightCutoff f₀
      (fun x ↦ g x - f₀ x) ≤ E ^ 2) :
    lpNorm g 2 volume + lpNorm (deriv g) 2 volume ≤
      lpNorm f₀ 2 volume + lpNorm (deriv f₀) 2 volume + 109 * E := by
  let q : ℝ → ℝ := fun x ↦ g x - f₀ x
  have hodd : Function.Odd q := odd_sub_interpolatedProfile hgodd exactSlopes
  have hs : ∀ x, 10 ≤ x → q x = 0 := sub_interpolatedProfile_eq_zero hgs exactSlopes
  have hsX : ∀ x, 10 ≤ x → deriv q x = 0 := by
    intro x hx
    have hzero : HasDerivWithinAt q 0 (Ici x) x :=
      (hasDerivWithinAt_const x (Ici x) (0 : ℝ)).congr
        (fun y hy ↦ hs y (hx.trans hy)) (hs x hx)
    exact hzero.deriv_eq_zero (uniqueDiffWithinAt_Ici x)
  have hφ : ∀ x ∈ Ioo (0 : ℝ) 10, (1 / 650 : ℝ) ≤ weight x :=
    fun _ hx ↦ TimeCoercivity.one_div_650_le_weight hx
  have hσ : ∀ x ∈ Ioo (0 : ℝ) 10, (97 / 250000 : ℝ) ≤ derivativeWeight x :=
    fun _ hx ↦ derivativeWeight_uniform_floor hx
  have hweightedX :
      IntegrableOn (fun x ↦ deriv q x ^ 2 * derivativeWeight x) (Ioo 0 10) :=
    integrableOn_deriv_sq_mul_derivativeWeight henergy.derivative
  rw [weightedEnergySquared_eq_weak_energies] at hbound
  have hpair := eLpNorm_add_le_of_even_sq_weighted_energy
    (by norm_num : (0 : ℝ) < 1 / 650) (by norm_num : (0 : ℝ) < 97 / 250000)
    hE (fun x ↦ by simp only [hodd x, neg_sq])
    (fun x ↦ congrArg (fun y : ℝ ↦ y ^ 2) (even_deriv_of_odd hodd x))
    hs hsX hφ hσ henergy.vorticity hweightedX hbound
  have hconstant : √(2 / (1 / 650 : ℝ)) + √(2 / (97 / 250000 : ℝ)) ≤ 109 := by
    have h₀ : √(2 / (1 / 650 : ℝ)) ≤ 37 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h₁ : √(2 / (97 / 250000 : ℝ)) ≤ 72 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith only [h₀, h₁]
  have hqSumBound : lpNorm q 2 volume + lpNorm (deriv q) 2 volume ≤ 109 * E :=
    hpair.trans (mul_le_mul_of_nonneg_right hconstant hE)
  obtain ⟨Kf, hKf⟩ := exists_lipschitzWith_interpolatedProfile exactSlopes
  have hf : MemLp f₀ 2 volume :=
    hKf.continuous.memLp_of_hasCompactSupport (hasCompactSupport_interpolatedProfile _)
  have hfX : MemLp (deriv f₀) 2 volume :=
    Calculus.memLp_deriv_of_lipschitzWith_compactSupport hKf
      (hasCompactSupport_interpolatedProfile _) 2
  have hderiv : deriv g - deriv f₀ =ᵐ[volume] deriv q := by
    filter_upwards [hKf.ae_differentiableAt (μ := volume)] with x hx
    exact (deriv_sub (hg.differentiable one_ne_zero x) hx).symm
  have hderivNorm : lpNorm (deriv g - deriv f₀) 2 volume =
      lpNorm (deriv q) 2 volume :=
    congrArg ENNReal.toReal (eLpNorm_congr_ae hderiv)
  have hgBound := lpNorm_le_lpNorm_add_lpNorm_sub' hf (f := g) (by norm_num)
  have hgXBound := lpNorm_le_lpNorm_add_lpNorm_sub' hfX (f := deriv g) (by norm_num)
  rw [hderivNorm] at hgXBound
  change lpNorm g 2 volume ≤ lpNorm f₀ 2 volume + lpNorm q 2 volume at hgBound
  linarith

end DeGregorio.Stability
