/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.LinearStability.Weight
public import DeGregorio.LinearStability.Estimates.HigherOrder
public import Mathlib.Analysis.Calculus.Deriv.Mul
import CAS.ExactTactic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Endpoint behavior of the paper's weights

The coefficients `1/5` and `1/3` are those of the weight definition.
At a zero endpoint, only the origin cutoff's first derivative affects the
result besides the profile slope and the right cutoff's value.

At the origin, a simple profile zero also fixes the leading singularity of
the derivative weight: `x² ψ(x)` tends to the negative reciprocal slope.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.2, the weight `φ` of (4.6); Section 4.4, the weight `ψ` of (4.37), which is of order
  `x⁻²` near `x = 0`.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace DeGregorio.LinearStability

/-- Endpoint vanishing of the combination does not depend on the value of the
derivative field there, so it also holds at a compact-extension corner. -/
theorem profileCombination_endpoint_eq_zero
    {L : ℝ} {chiOrigin chiRight f fX : ℝ → ℝ}
    (hchi : chiOrigin L = 0) (hf : f L = 0) :
    profileCombination L chiOrigin chiRight f fX L = 0 := by
  simp [profileCombination, originProfileFactor, rightProfileFactor, hchi, hf]

/-- The derivative at a zero endpoint, retaining the cutoff contribution.
The derivative of the right cutoff and the second profile derivative cancel. -/
theorem hasDerivAt_profileCombination_endpoint
    {L s t a b r : ℝ} {chiOrigin chiRight f fX : ℝ → ℝ}
    (hchiOrigin : HasDerivAt chiOrigin a L)
    (hchiRight : HasDerivAt chiRight b L)
    (hf : HasDerivAt f s L) (hfX : HasDerivAt fX t L)
    (hchiOrigin0 : chiOrigin L = 0) (hchiRight0 : chiRight L = r)
    (hf0 : f L = 0) (hfX0 : fX L = s) :
    HasDerivAt (profileCombination L chiOrigin chiRight f fX)
      (((2 / 3 : ℝ) * r - (1 / 5 : ℝ) * L * a) * s) L := by
  have h₁ := hf.sub (((hasDerivAt_id L).const_mul (1 / 5 : ℝ)).mul hfX)
  have h₂ := hf.sub
    ((((hasDerivAt_id L).sub_const L).const_mul (1 / 3 : ℝ)).mul hfX)
  have h := (hchiOrigin.mul h₁).add (hchiRight.mul h₂)
  unfold profileCombination originProfileFactor rightProfileFactor
  apply h.congr_deriv
  simp only [hchiOrigin0, hchiRight0, hfX0]
  cas

/-- A function that vanishes at the origin and has derivative `d` there has `f x / x → d` as
`x → 0⁺`. -/
theorem _root_.DeGregorio.tendsto_div_nhdsGT_zero_of_hasDerivAt {f : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivAt f d 0) (hf0 : f 0 = 0) : Tendsto (fun x ↦ f x / x) (𝓝[>] 0) (𝓝 d) := by
  simpa only [zero_add, hf0, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm] using
    hf.tendsto_slope_zero_right

/-- A simple origin zero determines the limit of the rescaled derivative weight. -/
theorem tendsto_sq_mul_derivativeEnergyWeight_origin
    {f : ℝ → ℝ} {L s : ℝ} (hL : L ≠ 0) (hs : s ≠ 0)
    (hf0 : f 0 = 0) (hf : HasDerivAt f s 0) :
    Tendsto (fun x ↦ x ^ 2 * derivativeEnergyWeight L f x)
      (𝓝[>] 0) (𝓝 (-1 / s)) := by
  have hquot : Tendsto (fun x ↦ f x / x) (𝓝[>] 0) (𝓝 s) :=
    tendsto_div_nhdsGT_zero_of_hasDerivAt hf hf0
  have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := (((hid.pow 2).const_sub (L ^ 2)).div_const (L ^ 2)).div hquot hs
  have hv : (L ^ 2 - (0 : ℝ) ^ 2) / L ^ 2 / s = 1 / s := by cas
  rw [hv] at ht
  rw [neg_div]
  apply ht.neg.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := ne_of_gt hx
  unfold derivativeEnergyWeight
  by_cases hfx : f x = 0
  · simp [hfx]
  · cas

end DeGregorio.LinearStability
