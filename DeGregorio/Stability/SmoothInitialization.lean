/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Calculus.OriginQuotient
public import DeGregorio.LinearStability.Weight.Bounds
public import DeGregorio.LinearStability.Weight.Regularity
public import PDE.Analysis.Approximation.Mollification.SmoothOdd
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Smooth initial data with the paper's singular weights

Linear lower bounds for the negative reference and its weight denominator
give the endpoint control needed for flattening and mollification. The
construction preserves the origin germ and makes the weighted H¹ error
arbitrarily small.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.4.1, the last paragraph: a small odd initial perturbation `ω` with `ω_x(0) = 0`,
  `ω ∈ L²(φ)`, `ω_x ∈ L²(ψ)` and `ω + ω̄` smooth with compact support.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal ContDiff

namespace DeGregorio.LinearStability

open PDE.Analysis.Calculus

/-- Quantitative nondegeneracy gives all weight hypotheses of the flattening
and mollification construction. The quotient conclusion reuses
`memLp_div_sq_of_contDiffAt`, with no global smoothness requirement on the reference. -/
theorem exists_weighted_smooth_initialization
    {f p chiOrigin chiRight : ℝ → ℝ} {K : ℝ≥0} {c d k ε : ℝ}
    (hf : LipschitzWith K f) (hfc : HasCompactSupport f) (hfL : f 10 = 0)
    (hfodd : ∀ x, f (-x) = -f x) (hregular : ContDiffOn ℝ 1 f (Ioo (-10) 10))
    (hp : ContDiff ℝ ∞ p) (hpodd : ∀ x, p (-x) = -p x)
    (hfp : f =ᶠ[𝓝 0] p)
    (hchiOrigin : Continuous chiOrigin) (hchiRight : Continuous chiRight)
    (hfneg : ∀ x ∈ Ioo 0 10, f x < 0)
    (hdenneg : ∀ x ∈ Ioo 0 10,
      profileCombination 10 chiOrigin chiRight f (deriv f) x < 0)
    (hc : 0 < c) (hc5 : c ≤ 5) (hd : 0 < d) (hk : 0 < k)
    (hden : ∀ x ∈ Ioo (10 - c) 10,
      d * (10 - x) ≤ -profileCombination 10 chiOrigin chiRight f (deriv f) x)
    (hprofile : ∀ x ∈ Ioo (10 - c) 10, k * (10 - x) ≤ -f x)
    (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ x, g (-x) = -g x) ∧ tsupport g ⊆ Ioo (-10) 10 ∧
      g =ᶠ[𝓝 0] p ∧ deriv g 0 = deriv f 0 ∧
      deriv (fun x ↦ g x - f x) 0 = 0 ∧
      singularWeightedH1Error
        (energyWeight 10 (1 / 200) (1 / 250) chiOrigin chiRight f (deriv f))
        (derivativeEnergyWeight 10 f) (fun x ↦ g x - f x) 10 < ENNReal.ofReal ε ∧
      ∀ r : ℝ≥0∞, MemLp (fun x ↦ (g x - f x) / x ^ 2) r volume := by
  have hregpos : ContDiffOn ℝ 1 f (Ioo 0 10) :=
    hregular.mono (fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩)
  have hderiv := hregpos.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  have hw := measurable_energyWeight (L := 10) (e := 1 / 200) (f := 1 / 250)
    hchiOrigin.measurable hchiRight.measurable hf.continuous.measurable (measurable_deriv f)
  have hv := measurable_derivativeEnergyWeight (L := 10) hf.continuous.measurable
  have hwc := continuousOn_energyWeight (e := 1 / 200) (f := 1 / 250)
    hchiOrigin.continuousOn hchiRight.continuousOn hf.continuous.continuousOn hderiv
    (fun x hx ↦ (hdenneg x hx).ne)
  have hvc := continuousOn_derivativeEnergyWeight hf.continuous.continuousOn
    (fun x hx ↦ (hfneg x hx).ne)
  obtain ⟨g, hg, hgc, hgodd, hgsupport, hgp, hgslope, hqslope, henergy⟩ :=
    exists_smooth_odd_initialization hf hfL hfodd hregular hp hpodd hfp
      hc (by linarith) hε (by positivity : 0 ≤ 49 / (1000 * d))
      (by positivity : 0 ≤ 3 / (100 * k)) hw hv
      (energyWeight_nonneg hdenneg) (derivativeEnergyWeight_nonneg hfneg) hwc hvc
      (fun x hx ↦ energyWeight_le_endpoint (by linarith [hx.1]) hx.2 hd (hden x hx))
      (fun x hx ↦ derivativeEnergyWeight_le_endpoint
        (by linarith [hx.1]) hx.2 hk (hprofile x hx))
  refine ⟨g, hg, hgc, hgodd, hgsupport, hgp, hgslope, hqslope, henergy, ?_⟩
  have hqzero : (fun x ↦ g x - f x) =ᶠ[𝓝 0] (fun _ ↦ 0) := by
    filter_upwards [hgp.trans hfp.symm] with x hx
    exact sub_eq_zero.mpr hx
  have hqregular : ContDiffAt ℝ 2 (fun x ↦ g x - f x) 0 :=
    contDiffAt_const.congr_of_eventuallyEq hqzero
  exact memLp_div_sq_of_contDiffAt (hg.continuous.sub hf.continuous)
    (hgc.sub hfc) hqregular hqzero.eq_of_nhds hqslope

end DeGregorio.LinearStability
