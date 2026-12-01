/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.SmoothInitialization
public import DeGregorio.Profiles.Reconstruction.Spline
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import DeGregorio.Stability.SmoothInitialization.Energy
public import DeGregorio.Profiles.EnergyWeights.Profile
public import DeGregorio.Profiles.EnergyWeights.Definitions
public import DeGregorio.Certificates.ProfileFactors.Signs
public import PDE.Fluid.DeGregorio.Iteration.Picard.CoupledShapeData
public import DeGregorio.Stability.Refined.FiniteEnergyDomain
public import PDE.Analysis.MeasureTheory.Lp.IntervalMultiplier

/-!
# Smooth initial data and their energy domain

The compact reference profile is approximated by smooth odd functions with
arbitrarily small weighted error. The reference coefficient `ω̄xx ψ` of the refined
derivative domain is continuous inside the support and has a finite left trace at
the endpoint.

## Main results

* `exists_smooth_initialization`: smooth compact odd data `g` that agree with the first cubic of the
  canonical profile `f₀` near zero, with squared paper energy of `g - f₀` below any `ε > 0`.
* `continuousOn_refinedCoefficient_exactSlopes` and `tendsto_refinedCoefficient_exactSlopes_left`:
  given `f₀ < 0` on `(0, 10)`, the coefficient `ω̄xx ψ` is continuous there; it has a finite left
  trace at `10`.

## How it works

The datum flattens `f₀` near `±10` and mollifies it away from the origin. It agrees with the first
cubic near zero, so the origin slope is unchanged and `(g - f₀) / x²` lies in every `Lᵖ`. The
endpoint margins `-f₀(x) ≥ (10 - x)/4` and `-P(x) ≥ (10 - x)/5` near `10`, for the weight
denominator `P`, make the flattening cheap in the singular energy, so any positive energy tolerance
can be reached; the main theorem uses `1/4000000`. The construction is
`LinearStability.exists_weighted_smooth_initialization`. We supply its inputs for the canonical
profile: `exists_exactSlopes_right_endpoint_margins_of_cutoff_values` proves the two margins from
the cutoff values on `(6, 10)`, and the certified signs `interpolatedProfile_exactSlopes_neg` and
`profileCombination_exactSlopes_neg` complete `exists_smooth_initialization`.

Chen, Hou and Huang choose an odd initial perturbation `ω₀` with `ω₀ + ω̄` smooth and compactly
supported and `ω₀,x(0) = 0`, and start the bootstrap from `E(0) < E_* = 5 · 10⁻⁴`; the tolerance
`1/4000000` is `E_*²`.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.1.3 and the end of Section 4.4.1; supplementary material, Section 11.
-/

/-!
## Smooth initial data near the interpolated reference

The shared Hermite slope equations give interior regularity. Together with
the profile's sign and endpoint margins, they produce compact odd smooth
initial data while retaining the first cubic exactly near zero.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal ContDiff

namespace DeGregorio.Profiles

open _root_.DeGregorio.LinearStability PDE.Analysis.Calculus CAS.Splines

/-- Profile and denominator certificates give the Hermite candidate a smooth
initializer in the paper weights. The origin cubic is retained exactly, and the
nonzero backward endpoint slope is allowed. -/
private theorem exists_interpolatedProfile_weighted_initialization
    (slopes : Fin 8001 → ℝ) {chiOrigin chiRight : ℝ → ℝ} {c d k ε : ℝ}
    (heq : (referenceInput slopes).C2SlopeEquations referenceMesh)
    (hnatural : (referenceInput slopes).NaturalOriginRow referenceMesh)
    (hchiOrigin : Continuous chiOrigin) (hchiRight : Continuous chiRight)
    (hfneg : ∀ x ∈ Ioo 0 10, interpolatedProfile slopes x < 0)
    (hdenneg : ∀ x ∈ Ioo 0 10,
      profileCombination 10 chiOrigin chiRight (interpolatedProfile slopes)
        (deriv (interpolatedProfile slopes)) x < 0)
    (hc : 0 < c) (hc5 : c ≤ 5) (hd : 0 < d) (hk : 0 < k)
    (hden : ∀ x ∈ Ioo (10 - c) 10,
      d * (10 - x) ≤ -profileCombination 10 chiOrigin chiRight (interpolatedProfile slopes)
        (deriv (interpolatedProfile slopes)) x)
    (hprofile : ∀ x ∈ Ioo (10 - c) 10, k * (10 - x) ≤ -interpolatedProfile slopes x)
    (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ x, g (-x) = -g x) ∧ tsupport g ⊆ Ioo (-10) 10 ∧
      g =ᶠ[𝓝 0] (((referenceInput slopes).polynomialData referenceMesh).piece 0).eval ∧
      deriv g 0 = deriv (interpolatedProfile slopes) 0 ∧
      deriv (fun x ↦ g x - interpolatedProfile slopes x) 0 = 0 ∧
      singularWeightedH1Error
        (energyWeight 10 (1 / 200) (1 / 250) chiOrigin chiRight (interpolatedProfile slopes)
          (deriv (interpolatedProfile slopes)))
        (derivativeEnergyWeight 10 (interpolatedProfile slopes))
        (fun x ↦ g x - interpolatedProfile slopes x) 10 < ENNReal.ofReal ε ∧
      ∀ r : ℝ≥0∞, MemLp (fun x ↦ (g x - interpolatedProfile slopes x) / x ^ 2) r volume := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_interpolatedProfile slopes
  have hp : ContDiff ℝ ∞ (((referenceInput slopes).polynomialData referenceMesh).piece 0).eval := by
    simpa only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] using
      (((referenceInput slopes).polynomialData referenceMesh).piece 0).contDiff_aeval (𝕜 := ℝ) ∞
  exact exists_weighted_smooth_initialization hK
    (hasCompactSupport_interpolatedProfile slopes)
    (interpolatedProfile_eq_zero slopes (by norm_num))
    (odd_interpolatedProfile slopes)
    ((contDiffOn_two_interpolatedProfile slopes heq hnatural).of_le (by norm_num))
    hp ((referenceInput slopes).first_piece_odd referenceMesh referenceMesh_endpoints.1
      (referenceInput_endpoints slopes).1 hnatural)
    ((referenceInput slopes).compactOddProfile_eventuallyEq_first_piece referenceMesh
      referenceMesh_endpoints.1 (referenceInput_endpoints slopes).1 hnatural)
    hchiOrigin hchiRight hfneg hdenneg hc hc5 hd hk hden hprofile hε

end DeGregorio.Profiles
end
end

/-!
## Small Bochner energy near the canonical exact Hermite profile

The canonical slopes satisfy the interior equations and the natural origin row.
The certificate hypotheses are cutoff continuity, the signs of the profile and of
the weight denominator, and positive linear endpoint margins.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal ContDiff

namespace DeGregorio.Profiles

open _root_.DeGregorio.LinearStability PDE.Analysis.Calculus
open DeGregorio.Stability

local notation "f" => interpolatedProfile exactSlopes

/-- Arbitrarily small paper energy for compact odd smooth initial data near
the canonical exact spline. The origin cubic, hence the origin slope, is retained. -/
private theorem exists_exactSlopes_weighted_energy_initialization
    {chiOrigin chiRight : ℝ → ℝ} {c d k ε : ℝ}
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
      g =ᶠ[𝓝 0] (((referenceInput exactSlopes).polynomialData referenceMesh).piece 0).eval ∧
      deriv g 0 = deriv f 0 ∧
      deriv (fun x ↦ g x - f x) 0 = 0 ∧
      (∀ r : ℝ≥0∞, MemLp (fun x ↦ (g x - f x) / x ^ 2) r volume) ∧
      WeightedEnergyIntegrable chiOrigin chiRight f (fun x ↦ g x - f x) ∧
      weightedEnergySquared chiOrigin chiRight f (fun x ↦ g x - f x) < ε := by
  obtain ⟨g, hg, hgc, hgodd, hgsupport, hgp, hgslope, hqslope, hsmall, hquotient⟩ :=
    exists_interpolatedProfile_weighted_initialization exactSlopes
      c2SlopeEquations_exactSlopes naturalOriginRow_exactSlopes
      hchiOrigin hchiRight hfneg hdenneg hc hc5 hd hk hden hprofile hε
  obtain ⟨K, hK⟩ := exists_lipschitzWith_interpolatedProfile exactSlopes
  have hfm := hK.continuous.measurable
  have hqm := (hg.continuous.sub hK.continuous).measurable
  refine ⟨g, hg, hgc, hgodd, hgsupport, hgp, hgslope, hqslope, hquotient, ?_, ?_⟩
  · exact weightedEnergyIntegrable_of_singularWeightedH1Error_ne_top
      hchiOrigin.measurable hchiRight.measurable hfm hqm hfneg hdenneg
      (hsmall.trans_le le_top).ne
  · exact weightedEnergySquared_lt_of_singularWeightedH1Error_lt
      hchiOrigin.measurable hchiRight.measurable hfm hqm hfneg hdenneg hsmall

end DeGregorio.Profiles
end
end

/-!
## Canonical smooth initialization with endpoint margins discharged

The exactly checked last smoothed samples and the spline's endpoint derivative
give both linear denominator margins. Whole-interval negativity and the cutoff
facts remain hypotheses.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal ContDiff

namespace DeGregorio.Profiles

open _root_.DeGregorio.LinearStability DeGregorio.Stability

local notation "f" => interpolatedProfile exactSlopes

/-- Arbitrarily small paper energy, with the right-endpoint margins proved. The
hypotheses are cutoff continuity, the paper's cutoff values on `(6,10)`, and the
two whole-interval sign certificates. -/
private theorem exists_exactSlopes_weighted_energy_of_cutoff_values
    {chiOrigin chiRight : ℝ → ℝ} {ε : ℝ}
    (hchiOrigin : Continuous chiOrigin) (hchiRight : Continuous chiRight)
    (hfneg : ∀ x ∈ Ioo 0 10, f x < 0)
    (hdenneg : ∀ x ∈ Ioo 0 10,
      profileCombination 10 chiOrigin chiRight f (deriv f) x < 0)
    (hchiOriginRight : ∀ x ∈ Ioo 6 10, chiOrigin x = 0)
    (hchiRightRight : ∀ x ∈ Ioo 6 10, chiRight x = 1)
    (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ x, g (-x) = -g x) ∧ tsupport g ⊆ Ioo (-10) 10 ∧
      g =ᶠ[𝓝 0] (((referenceInput exactSlopes).polynomialData referenceMesh).piece 0).eval ∧
      deriv g 0 = deriv f 0 ∧
      deriv (fun x ↦ g x - f x) 0 = 0 ∧
      (∀ r : ℝ≥0∞, MemLp (fun x ↦ (g x - f x) / x ^ 2) r volume) ∧
      WeightedEnergyIntegrable chiOrigin chiRight f (fun x ↦ g x - f x) ∧
      weightedEnergySquared chiOrigin chiRight f (fun x ↦ g x - f x) < ε := by
  obtain ⟨c, hc, hc5, hprofile, hden⟩ :=
    exists_exactSlopes_right_endpoint_margins_of_cutoff_values hchiOriginRight hchiRightRight
  exact exists_exactSlopes_weighted_energy_initialization hchiOrigin hchiRight hfneg hdenneg
    hc hc5 (by norm_num) (by norm_num) hden hprofile hε

end DeGregorio.Profiles
end
end

/-!
## Smooth initialization with the exact cutoffs and certified endpoint margins

The initialization step needs two sign certificates: the canonical spline is
negative on `(0,10)`, and so is the denominator in its energy weight. The
cutoffs are the paper's own functions. Their smoothness and endpoint values,
the spline's positive left derivative at `x = 10`, and the small weighted
approximation are proved in other modules.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal ContDiff

namespace DeGregorio.Profiles

open _root_.DeGregorio.LinearStability DeGregorio.Stability

local notation "f" => interpolatedProfile exactSlopes

/-- The two whole-interval profile signs give smooth compact odd initial
data with arbitrarily small paper energy. Both energy integrals are
finite, and the data retain the reference cubic near the origin. -/
private theorem exists_smooth_initialization_of_profile_signs
    {ε : ℝ} (hε : 0 < ε)
    (hfneg : ∀ x ∈ Ioo 0 10, f x < 0)
    (hdenneg : ∀ x ∈ Ioo 0 10,
      profileCombination 10 originCutoff rightCutoff f (deriv f) x < 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ x, g (-x) = -g x) ∧ tsupport g ⊆ Ioo (-10) 10 ∧
      g =ᶠ[𝓝 0] (((referenceInput exactSlopes).polynomialData referenceMesh).piece 0).eval ∧
      deriv g 0 = deriv f 0 ∧
      deriv (fun x ↦ g x - f x) 0 = 0 ∧
      (∀ r : ℝ≥0∞, MemLp (fun x ↦ (g x - f x) / x ^ 2) r volume) ∧
      WeightedEnergyIntegrable originCutoff rightCutoff f (fun x ↦ g x - f x) ∧
      weightedEnergySquared originCutoff rightCutoff f (fun x ↦ g x - f x) < ε :=
  exists_exactSlopes_weighted_energy_of_cutoff_values
    (@contDiff_originCutoff 0).continuous (@contDiff_rightCutoff 0).continuous
    hfneg hdenneg
    (fun _ hx ↦ originCutoff_eq_zero hx.1.le)
    (fun _ hx ↦ rightCutoff_eq_one hx.1.le) hε

end DeGregorio.Profiles
end
end

/-!
## Certified smooth initialization for the canonical exact profile

The certified profile and denominator signs complete the initialization theorem
with the paper's cutoffs. Their values and regularity and both positive
endpoint margins are proved elsewhere, so the only input is a positive energy
tolerance.

This is the choice of initial data in the proof of Theorem 1 of Chen, Hou and
Huang, with the canonical exact-mesh reference.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal ContDiff

namespace DeGregorio.Profiles

open DeGregorio.Stability

local notation "f" => interpolatedProfile exactSlopes

/-- The canonical exact reference admits smooth compact odd initialization with
arbitrarily small paper energy. All numerical signs, cutoff properties,
and endpoint margins are discharged. The reference cubic is retained near zero. -/
theorem exists_smooth_initialization {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ x, g (-x) = -g x) ∧ tsupport g ⊆ Ioo (-10) 10 ∧
      g =ᶠ[𝓝 0] (((referenceInput exactSlopes).polynomialData referenceMesh).piece 0).eval ∧
      deriv g 0 = deriv f 0 ∧
      deriv (fun x ↦ g x - f x) 0 = 0 ∧
      (∀ r : ℝ≥0∞, MemLp (fun x ↦ (g x - f x) / x ^ 2) r volume) ∧
      WeightedEnergyIntegrable originCutoff rightCutoff f (fun x ↦ g x - f x) ∧
      weightedEnergySquared originCutoff rightCutoff f (fun x ↦ g x - f x) < ε :=
  exists_smooth_initialization_of_profile_signs hε
    (fun _ hx ↦ interpolatedProfile_exactSlopes_neg hx)
    (fun _ hx ↦ profileCombination_exactSlopes_neg hx)

end DeGregorio.Profiles
end
end

/-!
## Refined domain of the Hermite initializer

The reference coefficient `A₀ = f₀'' ψ` of the exact Hermite profile (`ω̄xx ψ` in the
paper, the profile product `A` of `Refined.DerivativeDomain`) is continuous on `(0, 10)`,
including the interior mesh knots, and has a finite left trace at `10`, determined by the
last polynomial and the certified endpoint slope.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open scoped Topology NNReal ContDiff

namespace DeGregorio.Profiles

open _root_.DeGregorio.LinearStability _root_.DeGregorio.LinearStability.Refined
open DeGregorio.Stability

local notation "f₀" => interpolatedProfile exactSlopes
local notation "ψ" => derivativeEnergyWeight 10 f₀
local notation "A₀" => (fun x : ℝ ↦ deriv (deriv f₀) x * ψ x)

/-- The coefficient in the velocity IBP is continuous between the support
endpoints, including all interior mesh knots. -/
theorem continuousOn_refinedCoefficient_exactSlopes
    (hfneg : ∀ x ∈ Ioo 0 10, f₀ x < 0) :
    ContinuousOn A₀ (Ioo 0 10) := by
  have hf2 := contDiffOn_two_interpolatedProfile_exactSlopes
  have hf1 : ContDiffOn ℝ 1 (deriv f₀) (Ioo (-10) 10) :=
    hf2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hfxx := hf1.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hi : Ioo (0 : ℝ) 10 ⊆ Ioo (-10) 10 := by
    intro x hx
    exact ⟨by linarith [hx.1], hx.2⟩
  obtain ⟨kf, hf⟩ := exists_lipschitzWith_interpolatedProfile exactSlopes
  exact (hfxx.mono hi).mul (continuousOn_derivativeEnergyWeight hf.continuous.continuousOn
    (fun x hx ↦ (hfneg x hx).ne))

/-- The coefficient has a finite left trace at `10`, determined by the final
Hermite polynomial and the last slope. -/
theorem tendsto_refinedCoefficient_exactSlopes_left :
    Tendsto A₀ (𝓝[<] 10)
      (𝓝 ((lastProfilePolynomial exactSlopes).derivative.derivative.eval 10 *
        (2 / (10 ^ 2 * exactSlopes (Fin.last 8000))))) :=
  (tendsto_deriv_deriv_interpolatedProfile_left exactSlopes).mul
    tendsto_derivativeEnergyWeight_exactSlopes_left

end DeGregorio.Profiles
end
end
