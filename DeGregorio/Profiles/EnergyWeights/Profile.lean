/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PDE.Analysis.Approximation.Splines.HermiteEndpointFlattening
public import PDE.Analysis.Approximation.Splines.HermiteRightRegularity
public import PDE.Analysis.Calculus.EndpointLinearMargin
public import DeGregorio.Certificates.ProfileFactors.Signs
public import DeGregorio.Certificates.PsiFloor.Conclusion
public import DeGregorio.Profiles.EnergyWeights.Definitions
public import DeGregorio.Profiles.Reconstruction.Signs
public import DeGregorio.Profiles.Reconstruction.Spline
public import DeGregorio.LinearStability.Weight.Coefficients
public import DeGregorio.LinearStability.Weight.Endpoint
public import DeGregorio.LinearStability.Weight.Regularity
public import DeGregorio.LinearStability.Weight.Traces
public import DeGregorio.LinearStability.Weight.VorticityTraces
public import PDE.Spaces.Sobolev.Inequalities.Morrey.FiniteExponent.OneDimensional.WeightedWeakBound
import Mathlib.Topology.Order.ExtendFrom
import CAS.IntegrationTactic -- shake: keep (cas interval-integral frontend)


/-!
# Canonical energy weights: endpoint behavior and weighted increments

The reference profile determines the two singular energy weights, their endpoint
margins and traces, and the regularity of the linearized coefficients. The
reciprocal comparison turns derivative energy into weighted Sobolev increments
with an origin envelope.

For a perturbation `q` the energy is `E² = ∫₀¹⁰ q² φ + (1/50) ∫₀¹⁰ q_x² ψ`. Both weights grow
at the endpoints, so finite energy forces vanishing conditions on `q`, and those conditions
justify the boundary terms of the later integrations by parts. `EnergyWeights.Definitions`
holds the comparison weights and the smooth partition, and `EnergyWeights.Comparison` reduces
the singular-kernel comparison to certified polynomial margins.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.2, the weight `φ` of (4.6); Section 4.4, the weight `ψ` of (4.37); and
  Section 4.4.1, the energy `E(t)` with `µ = 0.02`.
-/

/-!
## Endpoint traces and linearized coefficients of the reference weights

The last Hermite polynomial determines the one-sided endpoint margins. These
margins justify the weighted traces and coefficient regularity used in integration
by parts, including the corner of the compact extension.
-/

/-!
## Right endpoint margins for the canonical Hermite profile

The left germ of the compact profile is its last physical polynomial. Its
certified positive endpoint slope gives a linear profile margin. The
weight denominator has left derivative two thirds of this slope when the
origin cutoff has zero value and derivative and the right cutoff has value one.
Neither argument assumes differentiability across the compact-extension corner.
-/

@[expose] public section

noncomputable section

open Set Filter CAS.Splines PDE.Analysis.Calculus
open scoped Topology

namespace DeGregorio.Profiles

open _root_.DeGregorio.LinearStability

/-- The physical polynomial on the last panel, extended polynomially to the line. -/
def lastProfilePolynomial (slopes : Fin 8001 → ℝ) : Polynomial ℝ :=
  ((referenceInput slopes).polynomialData referenceMesh).piece (Fin.last 7999)

/-- The compact profile agrees with its last polynomial on the closed last panel. -/
theorem interpolatedProfile_eq_lastPolynomial (slopes : Fin 8001 → ℝ)
    {x : ℝ} (hx : x ∈ Icc (7999 / 800) 10) :
    interpolatedProfile slopes x = (lastProfilePolynomial slopes).eval x := by
  apply (referenceInput slopes).compactOddProfile_eq_piece referenceMesh referenceMesh_endpoints.1
    (referenceInput_endpoints slopes).1 (Fin.last 7999)
  convert hx using 1
  norm_num [referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.panelRight,
    StrictKnotMesh.knot]

/-- Endpoint value of the last polynomial. -/
private theorem lastProfilePolynomial_eval_ten (slopes : Fin 8001 → ℝ) :
    (lastProfilePolynomial slopes).eval 10 = 0 := by
  simpa only [referenceSpline, HermiteData.toSpline, lastProfilePolynomial,
    polynomialJet, Function.iterate_zero, id_eq] using referenceSpline_endpoint slopes

/-- Endpoint derivative of the last polynomial is the supplied last slope. -/
theorem lastProfilePolynomial_derivative_eval_ten (slopes : Fin 8001 → ℝ) :
    (lastProfilePolynomial slopes).derivative.eval 10 = slopes (Fin.last 8000) := by
  have hx : referenceMesh.panelRight (Fin.last 7999) = 10 := referenceMesh_endpoints.2
  change polynomialJet 1
    (((referenceInput slopes).polynomialData referenceMesh).piece (Fin.last 7999)) 10 = _
  rw [← hx, HermiteData.slope_right]
  rfl

/-- The derivative of the compact profile agrees with the polynomial derivative
strictly inside the last panel, without asserting agreement at `10`. -/
theorem deriv_interpolatedProfile_eq_lastPolynomial (slopes : Fin 8001 → ℝ)
    {x : ℝ} (hx : x ∈ Ioo (7999 / 800) 10) :
    deriv (interpolatedProfile slopes) x = (lastProfilePolynomial slopes).derivative.eval x := by
  have he : interpolatedProfile slopes =ᶠ[𝓝 x] (lastProfilePolynomial slopes).eval :=
    Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦
      interpolatedProfile_eq_lastPolynomial slopes ⟨hy.1.le, hy.2.le⟩
  exact he.deriv_eq.trans ((lastProfilePolynomial slopes).hasDerivAt x).deriv

/-- The compact profile has the prescribed left derivative at its support endpoint. -/
theorem hasDerivWithinAt_interpolatedProfile_ten (slopes : Fin 8001 → ℝ) :
    HasDerivWithinAt (interpolatedProfile slopes) (slopes (Fin.last 8000)) (Iio 10) 10 := by
  have hp := ((lastProfilePolynomial slopes).hasDerivAt 10).hasDerivWithinAt (s := Iio 10)
  rw [lastProfilePolynomial_derivative_eval_ten] at hp
  apply hp.congr_of_eventuallyEq
  · apply Filter.mem_of_superset
      ((mem_nhdsLT_iff_exists_Ioo_subset).mpr
        ⟨7999 / 800, by norm_num, subset_rfl⟩)
    intro x hx
    exact interpolatedProfile_eq_lastPolynomial slopes ⟨hx.1.le, hx.2.le⟩
  · exact interpolatedProfile_eq_lastPolynomial slopes (by norm_num)

/-- A uniform coefficient `1/4` gives a positive linear profile margin near `10`.
There are no numerical or sign assumptions in this conclusion. -/
private theorem exists_exactSlopes_right_profile_margin :
    ∃ c : ℝ, 0 < c ∧ c ≤ 5 ∧ ∀ x ∈ Ioo (10 - c) 10,
      (1 / 4 : ℝ) * (10 - x) ≤ -interpolatedProfile exactSlopes x := by
  apply exists_left_linear_margin_of_hasDerivWithinAt
    (hasDerivWithinAt_interpolatedProfile_ten exactSlopes)
    (interpolatedProfile_eq_zero exactSlopes (by norm_num))
  · linarith [one_half_lt_exactSlopes_last]
  · norm_num

/-- The denominator's left derivative retains the exact coefficients of the paper weight. -/
theorem hasDerivWithinAt_profileCombination_interpolatedProfile_ten
    (slopes : Fin 8001 → ℝ) {chiOrigin chiRight : ℝ → ℝ}
    (hchiOrigin : HasDerivAt chiOrigin 0 10)
    (hchiRight : DifferentiableAt ℝ chiRight 10)
    (hchiOrigin0 : chiOrigin 10 = 0) (hchiRight1 : chiRight 10 = 1) :
    HasDerivWithinAt
      (profileCombination 10 chiOrigin chiRight
        (interpolatedProfile slopes) (deriv (interpolatedProfile slopes)))
      ((2 / 3 : ℝ) * slopes (Fin.last 8000)) (Iio 10) 10 := by
  let p := lastProfilePolynomial slopes
  have hp : HasDerivAt p.eval (slopes (Fin.last 8000)) 10 := by
    simpa only [p, lastProfilePolynomial_derivative_eval_ten] using p.hasDerivAt 10
  have h := hasDerivAt_profileCombination_endpoint hchiOrigin hchiRight.hasDerivAt
    hp (p.derivative.hasDerivAt 10) hchiOrigin0 hchiRight1
    (lastProfilePolynomial_eval_ten slopes) (lastProfilePolynomial_derivative_eval_ten slopes)
  have hd : HasDerivAt
      (profileCombination 10 chiOrigin chiRight p.eval p.derivative.eval)
      ((2 / 3 : ℝ) * slopes (Fin.last 8000)) 10 := by
    simpa only [mul_one, mul_zero, sub_zero] using h
  apply hd.hasDerivWithinAt.congr_of_eventuallyEq
  · apply Filter.mem_of_superset
      ((mem_nhdsLT_iff_exists_Ioo_subset).mpr
        ⟨7999 / 800, by norm_num, subset_rfl⟩)
    intro x hx
    change profileCombination 10 chiOrigin chiRight (interpolatedProfile slopes)
      (deriv (interpolatedProfile slopes)) x = _
    simp only [profileCombination, originProfileFactor, rightProfileFactor,
      interpolatedProfile_eq_lastPolynomial slopes ⟨hx.1.le, hx.2.le⟩,
      deriv_interpolatedProfile_eq_lastPolynomial slopes hx, p]
  · rw [profileCombination_endpoint_eq_zero hchiOrigin0
        (interpolatedProfile_eq_zero slopes (by norm_num)),
      profileCombination_endpoint_eq_zero hchiOrigin0 (lastProfilePolynomial_eval_ten slopes)]

/-- A common collar gives both denominator margins with fixed positive
coefficients. Only the cutoff jets at the endpoint are used. -/
private theorem exists_exactSlopes_right_endpoint_margins
    {chiOrigin chiRight : ℝ → ℝ}
    (hchiOrigin : HasDerivAt chiOrigin 0 10)
    (hchiRight : DifferentiableAt ℝ chiRight 10)
    (hchiOrigin0 : chiOrigin 10 = 0) (hchiRight1 : chiRight 10 = 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 5 ∧
      (∀ x ∈ Ioo (10 - c) 10,
        (1 / 4 : ℝ) * (10 - x) ≤ -interpolatedProfile exactSlopes x) ∧
      (∀ x ∈ Ioo (10 - c) 10, (1 / 5 : ℝ) * (10 - x) ≤
        -profileCombination 10 chiOrigin chiRight
          (interpolatedProfile exactSlopes) (deriv (interpolatedProfile exactSlopes)) x) := by
  obtain ⟨cf, hcf, hcf5, hfm⟩ := exists_exactSlopes_right_profile_margin
  have hd := hasDerivWithinAt_profileCombination_interpolatedProfile_ten exactSlopes
    hchiOrigin hchiRight hchiOrigin0 hchiRight1
  obtain ⟨cd, hcd, _, hdm⟩ := exists_left_linear_margin_of_hasDerivWithinAt hd
    (profileCombination_endpoint_eq_zero hchiOrigin0
      (interpolatedProfile_eq_zero exactSlopes (by norm_num)))
    (show (1 / 5 : ℝ) < 2 / 3 * exactSlopes (Fin.last 8000) by
      linarith [one_half_lt_exactSlopes_last]) (show (0 : ℝ) < 5 by norm_num)
  refine ⟨min cf cd, lt_min hcf hcd, (min_le_left _ _).trans hcf5, ?_, ?_⟩
  · intro x hx
    exact hfm x ⟨by linarith [min_le_left cf cd, hx.1], hx.2⟩
  · intro x hx
    exact hdm x ⟨by linarith [min_le_right cf cd, hx.1], hx.2⟩

/-- The cutoff support facts printed in (4.6) suffice for both endpoint margins.
Only values on `(6,10)` are used, so no cutoff derivative or endpoint regularity
hypothesis is needed. -/
theorem exists_exactSlopes_right_endpoint_margins_of_cutoff_values
    {chiOrigin chiRight : ℝ → ℝ}
    (hchiOrigin : ∀ x ∈ Ioo 6 10, chiOrigin x = 0)
    (hchiRight : ∀ x ∈ Ioo 6 10, chiRight x = 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 5 ∧
      (∀ x ∈ Ioo (10 - c) 10,
        (1 / 4 : ℝ) * (10 - x) ≤ -interpolatedProfile exactSlopes x) ∧
      (∀ x ∈ Ioo (10 - c) 10, (1 / 5 : ℝ) * (10 - x) ≤
        -profileCombination 10 chiOrigin chiRight
          (interpolatedProfile exactSlopes) (deriv (interpolatedProfile exactSlopes)) x) := by
  obtain ⟨c, hc, hc5, hfm, hdm⟩ := exists_exactSlopes_right_endpoint_margins
    (hasDerivAt_const (10 : ℝ) (0 : ℝ))
    (differentiableAt_const (1 : ℝ)) rfl rfl
  refine ⟨min c 4, lt_min hc (by norm_num), (min_le_left _ _).trans hc5, ?_, ?_⟩
  · intro x hx
    exact hfm x ⟨by linarith [min_le_left c 4, hx.1], hx.2⟩
  · intro x hx
    have hx6 : x ∈ Ioo 6 10 := ⟨by linarith [min_le_right c 4, hx.1], hx.2⟩
    have h := hdm x ⟨by linarith [min_le_left c 4, hx.1], hx.2⟩
    simpa only [profileCombination, hchiOrigin x hx6, hchiRight x hx6] using h

end DeGregorio.Profiles
end
end

/-!
## Endpoint traces of the certified energy weights

The exact spline slopes determine the two normalized endpoint values of the
paper's vorticity weight. Both slopes are already certified to be nonzero, so
these limits require no further numerical input. The interior derivative also
exists at every spline knot, by C² matching and the proved denominator sign.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace DeGregorio.Profiles

open _root_.DeGregorio.LinearStability

local notation "f₀" => interpolatedProfile exactSlopes
local notation "φ" => energyWeight 10 (1 / 200) (1 / 250)
  originCutoff rightCutoff f₀ (deriv f₀)

/-- The singular vorticity weight is classically differentiable throughout
the positive support, including the interior mesh knots. -/
theorem hasDerivAt_energyWeight_exactSlopes {x : ℝ} (hx : x ∈ Ioo 0 10) :
    HasDerivAt φ (deriv φ x) x := by
  have hx' : x ∈ Ioo (-10 : ℝ) 10 := ⟨by linarith [hx.1], hx.2⟩
  have hfc := contDiffOn_two_interpolatedProfile_exactSlopes.contDiffAt
    (isOpen_Ioo.mem_nhds hx')
  apply (differentiableAt_energyWeight hx
    ((contDiff_originCutoff (n := 1)).differentiable one_ne_zero x)
    ((contDiff_rightCutoff (n := 1)).differentiable one_ne_zero x)
    (hfc.differentiableAt two_ne_zero) _
    (profileCombination_exactSlopes_neg hx).ne).hasDerivAt
  exact (hfc.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero

/-- At the origin, multiplying the vorticity weight by `x⁴` leaves the
negative reciprocal slope with the factor prescribed by the origin cutoff. -/
theorem tendsto_pow_four_mul_energyWeight_exactSlopes_origin :
    Tendsto (fun x ↦ x ^ 4 * φ x) (𝓝[>] 0) (𝓝 (-5 / (4 * exactSlopes 0))) := by
  have hs : exactSlopes 0 ≠ 0 :=
    (exactSlopes_zero_lt_neg_one_half.trans (by norm_num)).ne
  have hfd := hasDerivAt_interpolatedProfile_exactSlopes_zero
  have hfX := tendsto_deriv_interpolatedProfile_origin exactSlopes
  have he : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo 0 4 :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨4, by norm_num, subset_rfl⟩
  exact tendsto_pow_four_mul_energyWeight_origin hs
    (odd_interpolatedProfile exactSlopes).map_zero hfd hfX
    (he.mono fun _ hx ↦ originCutoff_eq_one hx.2.le)
    (he.mono fun _ hx ↦ rightCutoff_eq_zero hx.2.le)

/-- The right trace uses only the derivative from inside the support. There is
no differentiability assumption on the zero extension across ten. -/
theorem tendsto_sq_mul_energyWeight_exactSlopes_left :
    Tendsto (fun x ↦ (10 - x) ^ 2 * φ x) (𝓝[<] 10)
      (𝓝 (3 / (500 * exactSlopes (Fin.last 8000)))) := by
  have hs : exactSlopes (Fin.last 8000) ≠ 0 :=
    ne_of_gt (by linarith [one_half_lt_exactSlopes_last])
  have hfX := tendsto_deriv_interpolatedProfile_left exactSlopes
  have he : ∀ᶠ x in 𝓝[<] (10 : ℝ), x ∈ Ioo 6 10 :=
    mem_nhdsLT_iff_exists_Ioo_subset.mpr ⟨6, by norm_num, subset_rfl⟩
  have ht := tendsto_sq_mul_energyWeight_left (e := 1 / 200) (r := 1 / 250)
    (by norm_num : (0 : ℝ) < 10) hs
    (interpolatedProfile_eq_zero exactSlopes (by norm_num))
    (hasDerivWithinAt_interpolatedProfile_ten exactSlopes) hfX
    (he.mono fun _ hx ↦ originCutoff_eq_zero hx.1.le)
    (he.mono fun _ hx ↦ rightCutoff_eq_one hx.1.le)
  convert ht using 1
  congr 1
  cas

/-- Multiplication by `x²` removes the derivative weight's origin singularity.
The limit uses the certified nonzero slope of the exact profile. -/
theorem tendsto_sq_mul_derivativeEnergyWeight_exactSlopes_origin :
    Tendsto (fun x ↦ x ^ 2 * derivativeEnergyWeight 10
      (interpolatedProfile exactSlopes) x) (𝓝[>] 0) (𝓝 (-1 / exactSlopes 0)) := by
  have hfd := hasDerivAt_interpolatedProfile_exactSlopes_zero
  exact tendsto_sq_mul_derivativeEnergyWeight_origin (by norm_num : (10 : ℝ) ≠ 0)
    (exactSlopes_zero_lt_neg_one_half.trans (by norm_num)).ne
    (odd_interpolatedProfile exactSlopes).map_zero hfd

/-- The second derivative also agrees with the polynomial on the open last cell.
The support endpoint is excluded. -/
private theorem deriv_deriv_interpolatedProfile_eq_lastPolynomial (slopes : Fin 8001 → ℝ)
    {x : ℝ} (hx : x ∈ Ioo (7999 / 800) 10) :
    deriv (deriv (interpolatedProfile slopes)) x =
      (lastProfilePolynomial slopes).derivative.derivative.eval x := by
  have he : deriv (interpolatedProfile slopes) =ᶠ[𝓝 x]
      (lastProfilePolynomial slopes).derivative.eval :=
    Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) fun _ hy ↦
      deriv_interpolatedProfile_eq_lastPolynomial slopes hy
  exact he.deriv_eq.trans ((lastProfilePolynomial slopes).derivative.hasDerivAt x).deriv

/-- The one-sided second derivative trace is the last polynomial curvature. -/
theorem tendsto_deriv_deriv_interpolatedProfile_left (slopes : Fin 8001 → ℝ) :
    Tendsto (deriv (deriv (interpolatedProfile slopes))) (𝓝[<] 10)
      (𝓝 ((lastProfilePolynomial slopes).derivative.derivative.eval 10)) := by
  apply (((lastProfilePolynomial slopes).derivative.derivative.continuous).tendsto 10).mono_left
    nhdsWithin_le_nhds |>.congr'
  filter_upwards [(mem_nhdsLT_iff_exists_Ioo_subset).mpr
    ⟨7999 / 800, by norm_num, subset_rfl⟩] with x hx
  exact (deriv_deriv_interpolatedProfile_eq_lastPolynomial slopes hx).symm

/-- The exact profile has a finite positive right weight trace. Slope nonvanishing
comes from the certified smoothed endpoint samples. -/
theorem tendsto_derivativeEnergyWeight_exactSlopes_left :
    Tendsto (derivativeEnergyWeight 10 (interpolatedProfile exactSlopes)) (𝓝[<] 10)
      (𝓝 (2 / (10 ^ 2 * exactSlopes (Fin.last 8000)))) := by
  apply tendsto_derivativeEnergyWeight_left (by norm_num)
    (ne_of_gt (by linarith [one_half_lt_exactSlopes_last]))
    (interpolatedProfile_eq_zero exactSlopes (by norm_num))
    (hasDerivWithinAt_interpolatedProfile_ten exactSlopes)

end DeGregorio.Profiles
end
end

/-!
## The right derivative of the fixed profile coefficient

For the exact Hermite profile, `A = f'' ψ` has a right derivative at every
point of `(0,10)`, including all 7999 interior mesh knots. Its value uses
the third jet of the polynomial on the right and the classical derivative
of `ψ`. The canonical right derivative is globally measurable.

The profile is negative on `(0,10)` (`interpolatedProfile_exactSlopes_neg`), so
the derivative statements need only `x ∈ (0,10)`.
-/

@[expose] public section

noncomputable section

open Set

namespace DeGregorio.Profiles

open _root_.DeGregorio.LinearStability CAS.Splines

local notation "f₀" => interpolatedProfile exactSlopes
local notation "ψ" => derivativeEnergyWeight 10 f₀
local notation "A₀" => (fun x : ℝ ↦ deriv (deriv f₀) x * ψ x)

/-- The canonical right derivative of the fixed coefficient `f'' ψ`.
It is totalized outside its right differentiability set. -/
def refinedCoefficientRightDeriv (x : ℝ) : ℝ :=
  derivWithin A₀ (Ioi x) x

/-- The right derivative `refinedCoefficientRightDeriv` is measurable, by Mathlib's
measurability theorem for right derivatives. -/
theorem measurable_refinedCoefficientRightDeriv :
    Measurable refinedCoefficientRightDeriv :=
  measurable_derivWithin_Ioi A₀

private theorem hasDerivAt_canonicalDerivativeWeight
    {x : ℝ} (hx : x ∈ Ioo 0 10) :
    HasDerivAt ψ
      (deriv f₀ x / f₀ x ^ 2 * (1 / x - x / 10 ^ 2) +
        (f₀ x)⁻¹ * (1 / x ^ 2 + 1 / 10 ^ 2)) x := by
  have hf : f₀ x ≠ 0 := (interpolatedProfile_exactSlopes_neg hx).ne
  have hx' : x ∈ Ioo (-10 : ℝ) 10 := ⟨by linarith [hx.1], hx.2⟩
  have hfd := ((contDiffOn_two_interpolatedProfile_exactSlopes.differentiableOn
    (by norm_num)) x hx').differentiableAt (isOpen_Ioo.mem_nhds hx')
  exact (hasDerivAt_derivativeEnergyWeight hfd.hasDerivAt
    (by norm_num) hx.1.ne' hf)

/-- The derivative of the weight exists classically throughout `(0,10)`,
including every spline knot. -/
theorem hasDerivAt_derivativeEnergyWeight_exactSlopes
    {x : ℝ} (hx : x ∈ Ioo 0 10) :
    HasDerivAt ψ (deriv ψ x) x := by
  exact (hasDerivAt_canonicalDerivativeWeight hx).differentiableAt.hasDerivAt

/-- The derivative used by spatial production has the explicit quotient formula. -/
theorem deriv_derivativeEnergyWeight_exactSlopes
    {x : ℝ} (hx : x ∈ Ioo 0 10) :
    deriv ψ x =
      deriv f₀ x / f₀ x ^ 2 * (1 / x - x / 10 ^ 2) +
        (f₀ x)⁻¹ * (1 / x ^ 2 + 1 / 10 ^ 2) := by
  exact (hasDerivAt_canonicalDerivativeWeight hx).deriv

/-- `AX` satisfies the right-derivative hypothesis of spatial production
at every interior point. Only C² matching and polynomial right germs are used. -/
theorem hasDerivWithinAt_refinedCoefficient_exactSlopes_right
    {x : ℝ} (hx : x ∈ Ioo 0 10) :
    HasDerivWithinAt A₀ (refinedCoefficientRightDeriv x) (Ioi x) x := by
  have hx' : x ∈ Ioo 0 (referenceMesh.knot (Fin.last 8000)) := by
    simpa only [referenceMesh_endpoints.2] using hx
  have hfxx :=
    (referenceInput exactSlopes).differentiableWithinAt_deriv_deriv_compactOddProfile_right
      referenceMesh referenceMesh_endpoints.1 (referenceInput_endpoints exactSlopes).1
      c2SlopeEquations_exactSlopes hx'
  have hpsi : HasDerivWithinAt ψ (deriv ψ x) (Ioi x) x :=
    (hasDerivAt_derivativeEnergyWeight_exactSlopes hx).hasDerivWithinAt
  exact (hfxx.mul hpsi.differentiableWithinAt).hasDerivWithinAt

/-- On a half-open panel, `AX` is the third polynomial jet times `ψ` plus
the second polynomial jet times `ψ'`. Half-open membership selects the
right polynomial at a shared knot. -/
theorem refinedCoefficientRightDeriv_eq_panel
    (i : Fin 8000) {x : ℝ} (hx : x ∈ Ioo 0 10)
    (hpanel : x ∈ Ico (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    refinedCoefficientRightDeriv x =
      (((referenceInput exactSlopes).polynomialData referenceMesh).piece i
        ).derivative.derivative.derivative.eval x * ψ x +
      (((referenceInput exactSlopes).polynomialData referenceMesh).piece i
        ).derivative.derivative.eval x * deriv ψ x := by
  have hx' : x ∈ Ioo 0 (referenceMesh.knot (Fin.last 8000)) := by
    simpa only [referenceMesh_endpoints.2] using hx
  have hfxx :=
    (referenceInput exactSlopes).hasDerivWithinAt_deriv_deriv_compactOddProfile_right
      referenceMesh referenceMesh_endpoints.1 (referenceInput_endpoints exactSlopes).1
      c2SlopeEquations_exactSlopes i hx' hpanel
  have hvalue :=
    (referenceInput exactSlopes).deriv_deriv_compactOddProfile_eq_piece
      referenceMesh referenceMesh_endpoints.1 (referenceInput_endpoints exactSlopes).1
      c2SlopeEquations_exactSlopes i hx' ⟨hpanel.1, hpanel.2.le⟩
  have hprod := hfxx.mul
    (hasDerivAt_derivativeEnergyWeight_exactSlopes hx).hasDerivWithinAt
  rw [hvalue] at hprod
  exact hprod.derivWithin (uniqueDiffWithinAt_Ioi x)

/-- The velocity-curvature coefficient `B = ubar'' ψ` is measurable. -/
theorem measurable_refinedVelocityCoefficient_exactSlopes :
    Measurable (fun x ↦ deriv (deriv (interpolatedVelocity exactSlopes)) x * ψ x) :=
  measurable_velocityCurvature_mul_derivativeEnergyWeight
    (exists_lipschitzWith_interpolatedProfile exactSlopes).choose_spec.continuous.measurable

/-- The derivative damping formula satisfies the measurability hypothesis of
the refined initializer domain for every normalization rate. -/
theorem measurable_derivativeDampingCoefficient_exactSlopes (c : ℝ) :
    Measurable (derivativeDampingCoefficient c
      (interpolatedVelocity exactSlopes) (deriv (interpolatedVelocity exactSlopes))
      ψ (deriv ψ)) :=
  measurable_derivativeDampingCoefficient
    (contDiff_one_interpolatedVelocity exactSlopes).continuous.measurable
    (measurable_derivativeEnergyWeight
      (exists_lipschitzWith_interpolatedProfile exactSlopes).choose_spec.continuous.measurable)

end DeGregorio.Profiles
end
end

/-!
## Bounded derivative damping for the exact profile

The logarithmic derivative of the derivative-energy weight has apparent poles
at both support endpoints. Transport vanishes at zero and, for the normalized
rate, at ten. Dividing transport and profile by the same endpoint displacement
removes these poles using the certified nonzero profile slopes.

Only the globally C¹ velocity, interior C² profile, and the one-sided
profile jets are used. No velocity-curvature estimate or matching third jet is
required.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace DeGregorio.Profiles

open _root_.DeGregorio.LinearStability

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10
local notation "ψ" => derivativeEnergyWeight 10 f₀
local notation "D₂" => (fun c : ℝ ↦ derivativeDampingCoefficient c u₀ (deriv u₀) ψ (deriv ψ))
local notation "T" => (fun c : ℝ ↦ transportProfile c u₀)

private theorem damping_quotient_identity
    {x w : ℝ} (wx t v : ℝ) (hx : x ≠ 0) (hw : w ≠ 0)
    (hm : x - 10 ≠ 0) (hp : x + 10 ≠ 0) :
    (v * (-(w⁻¹) * (1 / x - x / 10 ^ 2)) +
      t * (wx / w ^ 2 * (1 / x - x / 10 ^ 2) + w⁻¹ * (1 / x ^ 2 + 1 / 10 ^ 2))) /
        (2 * (-(w⁻¹) * (1 / x - x / 10 ^ 2))) =
      v / 2 - t / w * wx / 2 - t / x / 2 + t / (x - 10) * x / (x + 10) := by
  have hk : 1 / x - x / 10 ^ 2 = -(x - 10) * (x + 10) / (100 * x) := by cas
  rw [hk]
  field_simp
  ring

/-- The three quotients expose the endpoint cancellations in the damping. -/
theorem derivativeDampingCoefficient_exactSlopes_eq_quotients
    (c : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 10) :
    D₂ c x = (c + deriv u₀ x) / 2 -
      T c x / f₀ x * deriv f₀ x / 2 - T c x / x / 2 +
      T c x / (x - 10) * x / (x + 10) := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx10 : x - 10 ≠ 0 := sub_ne_zero.mpr hx.2.ne
  have hxp : x + 10 ≠ 0 := ne_of_gt (by linarith [hx.1])
  dsimp only
  unfold derivativeDampingCoefficient transportWeightDerivative
  have hf : f₀ x ≠ 0 := (interpolatedProfile_exactSlopes_neg hx).ne
  rw [deriv_derivativeEnergyWeight_exactSlopes hx]
  unfold derivativeEnergyWeight
  exact damping_quotient_identity (deriv f₀ x) (T c x) (c + deriv u₀ x) hx0 hf hx10 hxp

/-- Interior continuity includes every spline knot; only first profile jets occur. -/
private theorem continuousOn_derivativeDampingCoefficient_exactSlopes (c : ℝ) :
    ContinuousOn (D₂ c) (Ioo 0 10) := by
  have hu : Continuous u₀ := (contDiff_one_interpolatedVelocity exactSlopes).continuous
  have huX : Continuous (deriv u₀) :=
    (contDiff_one_interpolatedVelocity exactSlopes).continuous_deriv_one
  have hf : Continuous f₀ :=
    (exists_lipschitzWith_interpolatedProfile exactSlopes).choose_spec.continuous
  have hfX : ContinuousOn (deriv f₀) (Ioo 0 10) :=
    (contDiffOn_two_interpolatedProfile_exactSlopes.continuousOn_deriv_of_isOpen
      isOpen_Ioo (by norm_num)).mono (fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩)
  have hT : Continuous (T c) := by unfold transportProfile; fun_prop
  have hquot : ContinuousOn
      (fun x ↦ (c + deriv u₀ x) / 2 -
        T c x / f₀ x * deriv f₀ x / 2 - T c x / x / 2 +
        T c x / (x - 10) * x / (x + 10)) (Ioo 0 10) := by
    apply ContinuousOn.div_const (continuousOn_const.add huX.continuousOn) 2 |>.sub
      ((hT.continuousOn.div hf.continuousOn
        (fun x hx ↦ (interpolatedProfile_exactSlopes_neg hx).ne)).mul hfX |>.div_const 2)
      |>.sub ((hT.continuousOn.div continuousOn_id (fun _ hx ↦ (And.left hx).ne')).div_const 2)
      |>.add
    exact ((hT.continuousOn.div (continuousOn_id.sub continuousOn_const)
      (fun _ hx ↦ sub_ne_zero.mpr (And.right hx).ne)).mul continuousOn_id).div
        (continuousOn_id.add continuousOn_const)
        (fun _ hx ↦ ne_of_gt (by linarith [hx.1]))
  exact hquot.congr (fun x hx ↦ derivativeDampingCoefficient_exactSlopes_eq_quotients c hx)

private theorem hasDerivAt_exact_transport (c x : ℝ) :
    HasDerivAt (T c) (c + deriv u₀ x) x := by
  exact (hasDerivAt_const_mul c).add
    (((contDiff_one_interpolatedVelocity exactSlopes).differentiable (by norm_num) x).hasDerivAt)

/-- The singular weight at zero leaves a finite damping trace for every rate. -/
private theorem tendsto_derivativeDampingCoefficient_exactSlopes_origin (c : ℝ) :
    Tendsto (D₂ c) (𝓝[>] 0) (𝓝 (-(c + deriv u₀ 0) / 2)) := by
  have hs : exactSlopes 0 ≠ 0 :=
    (exactSlopes_zero_lt_neg_one_half.trans (by norm_num)).ne
  have hf0 : f₀ 0 = 0 := (odd_interpolatedProfile exactSlopes).map_zero
  have hfd := hasDerivAt_interpolatedProfile_exactSlopes_zero
  have hT0 : T c 0 = 0 := by
    simp only [transportProfile, mul_zero, interpolatedVelocity_zero, add_zero]
  have hTq : Tendsto (fun x ↦ T c x / x) (𝓝[>] 0) (𝓝 (c + deriv u₀ 0)) :=
    tendsto_div_nhdsGT_zero_of_hasDerivAt (hasDerivAt_exact_transport c 0) hT0
  have hfq : Tendsto (fun x ↦ f₀ x / x) (𝓝[>] 0) (𝓝 (exactSlopes 0)) :=
    tendsto_div_nhdsGT_zero_of_hasDerivAt hfd hf0
  have hTf : Tendsto (fun x ↦ T c x / f₀ x) (𝓝[>] 0)
      (𝓝 ((c + deriv u₀ 0) / exactSlopes 0)) := by
    apply (hTq.div hfq hs).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact div_div_div_cancel_right₀ hx.ne' _ _
  have hfX := tendsto_deriv_interpolatedProfile_origin exactSlopes
  have huX : Tendsto (deriv u₀) (𝓝[>] 0) (𝓝 (deriv u₀ 0)) :=
    ((contDiff_one_interpolatedVelocity exactSlopes).continuous_deriv_one.tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hTlim : Tendsto (T c) (𝓝[>] 0) (𝓝 0) := by
    simpa only [hT0] using
      (hasDerivAt_exact_transport c 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ht := (((huX.const_add c).div_const 2).sub ((hTf.mul hfX).div_const 2)).sub
    (hTq.div_const 2) |>.add
      (((hTlim.div (hid.sub_const 10) (by norm_num)).mul hid).div
        (hid.add_const 10) (by norm_num))
  have hv : (c + deriv u₀ 0) / 2 -
      ((c + deriv u₀ 0) / exactSlopes 0) * exactSlopes 0 / 2 -
      (c + deriv u₀ 0) / 2 + (0 / (0 - 10) * 0 / (0 + 10)) =
        -(c + deriv u₀ 0) / 2 := by
    rw [div_mul_cancel₀ _ hs]
    cas
  rw [hv] at ht
  apply ht.congr'
  filter_upwards [(mem_nhdsGT_iff_exists_Ioo_subset).mpr
    ⟨10, by norm_num, subset_rfl⟩] with x hx
  exact (derivativeDampingCoefficient_exactSlopes_eq_quotients c hx).symm

/-- At ten, the normalized transport zero cancels both singular quotients.
The profile is used only through its left slope and last polynomial germ. -/
private theorem tendsto_derivativeDampingCoefficient_exactSlopes_left :
    Tendsto (D₂ c₀) (𝓝[<] 10) (𝓝 ((c₀ + deriv u₀ 10) / 2)) := by
  have hs : exactSlopes (Fin.last 8000) ≠ 0 :=
    ne_of_gt (by linarith [one_half_lt_exactSlopes_last])
  have hf10 : f₀ 10 = 0 := interpolatedProfile_eq_zero exactSlopes (by norm_num)
  have hT10 : T c₀ 10 = 0 := by
    dsimp only [transportProfile]
    cas
  have hTq : Tendsto (fun x ↦ T c₀ x / (x - 10)) (𝓝[<] 10)
      (𝓝 (c₀ + deriv u₀ 10)) := by
    have ht := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (10 : ℝ) ∉ Iio 10)).mp
      (hasDerivAt_exact_transport c₀ 10).hasDerivWithinAt
    apply ht.congr'
    exact Eventually.of_forall fun x ↦ by rw [slope_def_field, hT10, sub_zero]
  have hfq : Tendsto (fun x ↦ f₀ x / (x - 10)) (𝓝[<] 10)
      (𝓝 (exactSlopes (Fin.last 8000))) := by
    have ht := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (10 : ℝ) ∉ Iio 10)).mp
      (hasDerivWithinAt_interpolatedProfile_ten exactSlopes)
    apply ht.congr'
    exact Eventually.of_forall fun x ↦ by rw [slope_def_field, hf10, sub_zero]
  have hTf : Tendsto (fun x ↦ T c₀ x / f₀ x) (𝓝[<] 10)
      (𝓝 ((c₀ + deriv u₀ 10) / exactSlopes (Fin.last 8000))) := by
    apply (hTq.div hfq hs).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact div_div_div_cancel_right₀ (sub_ne_zero.mpr hx.ne) _ _
  have hfX := tendsto_deriv_interpolatedProfile_left exactSlopes
  have huX : Tendsto (deriv u₀) (𝓝[<] 10) (𝓝 (deriv u₀ 10)) :=
    ((contDiff_one_interpolatedVelocity exactSlopes).continuous_deriv_one.tendsto 10).mono_left
      nhdsWithin_le_nhds
  have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[<] 10) (𝓝 10) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hTlim : Tendsto (T c₀) (𝓝[<] 10) (𝓝 0) := by
    simpa only [hT10] using
      (hasDerivAt_exact_transport c₀ 10).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ht := (((huX.const_add c₀).div_const 2).sub ((hTf.mul hfX).div_const 2)).sub
    ((hTlim.div hid (by norm_num)).div_const 2) |>.add
      ((hTq.mul hid).div (hid.add_const 10) (by norm_num))
  have hv : (c₀ + deriv u₀ 10) / 2 -
      ((c₀ + deriv u₀ 10) / exactSlopes (Fin.last 8000)) *
        exactSlopes (Fin.last 8000) / 2 -
      (0 / 10) / 2 + ((c₀ + deriv u₀ 10) * 10 / (10 + 10)) =
        (c₀ + deriv u₀ 10) / 2 := by
    rw [div_mul_cancel₀ _ hs]
    cas
  rw [hv] at ht
  apply ht.congr'
  filter_upwards [(mem_nhdsLT_iff_exists_Ioo_subset).mpr
    ⟨0, by norm_num, subset_rfl⟩] with x hx
  exact (derivativeDampingCoefficient_exactSlopes_eq_quotients c₀ hx).symm

/-- The normalized damping has a finite uniform bound on the whole open
support. Its totalized endpoint values are not used by this estimate. -/
theorem exists_bound_derivativeDampingCoefficient_exactSlopes :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ioo 0 10, |D₂ c₀ x| ≤ C := by
  have hc := continuousOn_derivativeDampingCoefficient_exactSlopes c₀
  have he := continuousOn_Icc_extendFrom_Ioo hc
    (tendsto_derivativeDampingCoefficient_exactSlopes_origin c₀)
    tendsto_derivativeDampingCoefficient_exactSlopes_left
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn he
  refine ⟨max C 0, le_max_right _ _, fun x hx ↦ ?_⟩
  have hb := hC x ⟨hx.1.le, hx.2.le⟩
  rw [extendFrom_extends hc x hx, Real.norm_eq_abs] at hb
  exact hb.trans (le_max_left _ _)

end DeGregorio.Profiles
end
end

/-!
# Reciprocal weights and weighted increments

The explicit reciprocal comparison weight controls the integral of the inverse
derivative weight. Weighted Cauchy–Schwarz then bounds a perturbation by its
derivative energy, including its cubic vanishing at the origin.
-/

/-!
# An explicit integrable reciprocal comparison weight

The reciprocal of the certified lower comparison weight has a removable zero
at the origin. A quadratic majorant retains the cubic vanishing needed for
weighted Sobolev increments.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace DeGregorio.Profiles

/-- The continuous extension of `1 / comparisonPsi` from the punctured real line. -/
def psiReciprocalMajorant (x : ℝ) : ℝ :=
  (10000 / 97) * x ^ 2 / (100 + x ^ 2)

/-- The comparison reciprocal is regular after removing its origin singularity. -/
private theorem one_div_comparisonPsi {x : ℝ} (hx : x ≠ 0) :
    1 / comparisonPsi x = psiReciprocalMajorant x := by
  unfold comparisonPsi psiReciprocalMajorant
  have hden : 100 + x ^ 2 ≠ 0 := by positivity
  cas

/-- The reciprocal majorant is continuous even at the origin. -/
private theorem continuous_psiReciprocalMajorant : Continuous psiReciprocalMajorant := by
  unfold psiReciprocalMajorant
  exact (continuous_const.mul (continuous_id.pow 2)).div
    (continuous_const.add (continuous_id.pow 2)) (fun x ↦ by positivity)

/-- The inverse-square floor also gives a quadratic reciprocal bound. -/
private theorem psiReciprocalMajorant_le_quadratic (x : ℝ) :
    psiReciprocalMajorant x ≤ (100 / 97) * x ^ 2 := by
  unfold psiReciprocalMajorant
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 100 + x ^ 2)).mpr
  nlinarith [sq_nonneg (x ^ 2)]

/-- Exact integral of the quadratic majorant, retaining the origin order. -/
private theorem integral_psiReciprocalQuadratic (x : ℝ) :
    (∫ y in (0 : ℝ)..x, (100 / 97 : ℝ) * y ^ 2) = (100 / 291) * x ^ 3 := by
  cas

end DeGregorio.Profiles
end
end

/-!
## Reciprocal-weight certificates for the canonical profile

The comparison floor gives integrability of the reciprocal weight and its
cubic origin envelope. Every bound includes all interior spline knots and uses
the full exact-slope profile.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace DeGregorio.Profiles

open _root_.DeGregorio.LinearStability

local notation "f₀" => interpolatedProfile exactSlopes
local notation "ψ" => derivativeEnergyWeight 10 f₀

/-- The reciprocal canonical derivative weight lies below the continuous majorant. -/
private theorem inv_derivativeEnergyWeight_exactSlopes_le {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10) :
    1 / ψ x ≤ psiReciprocalMajorant x := by
  rw [← one_div_comparisonPsi hx.1.ne']
  apply one_div_le_one_div_of_le
  · unfold comparisonPsi
    positivity
  · exact comparisonPsi_le_derivativeEnergyWeight_exactSlopes hx

/-- The singular canonical derivative weight has an integrable reciprocal. -/
private theorem integrableOn_inv_derivativeEnergyWeight_exactSlopes :
    IntegrableOn (fun x ↦ 1 / ψ x) (Ioo (0 : ℝ) 10) := by
  have hmajor : IntegrableOn psiReciprocalMajorant (Ioo (0 : ℝ) 10) :=
    continuous_psiReciprocalMajorant.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hfm :=
    (exists_lipschitzWith_interpolatedProfile exactSlopes).choose_spec.continuous.measurable
  have hm : Measurable (fun x ↦ 1 / ψ x) :=
    measurable_const.div (measurable_derivativeEnergyWeight (L := (10 : ℝ)) hfm)
  apply Integrable.mono' hmajor hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (one_div_nonneg.mpr
    (derivativeEnergyWeight_pos hx (interpolatedProfile_exactSlopes_neg hx)).le)]
  exact inv_derivativeEnergyWeight_exactSlopes_le hx

/-- A cubic bound for the reciprocal primitive keeps its vanishing at the origin. -/
private theorem integral_inv_derivativeEnergyWeight_exactSlopes_le_cubic
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 10) :
    (∫ y in Ioo (0 : ℝ) x, 1 / ψ y) ≤ (100 / 291) * x ^ 3 := by
  have hsub : Ioo (0 : ℝ) x ⊆ Ioo 0 10 := Ioo_subset_Ioo le_rfl hx.2
  have hquad : IntegrableOn (fun y : ℝ ↦ (100 / 97 : ℝ) * y ^ 2) (Ioo (0 : ℝ) x) :=
    (continuous_const.mul (continuous_id.pow 2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← integral_psiReciprocalQuadratic, intervalIntegral.integral_of_le hx.1,
    integral_Ioc_eq_integral_Ioo]
  exact setIntegral_mono_on
    (integrableOn_inv_derivativeEnergyWeight_exactSlopes.mono_set hsub)
    hquad measurableSet_Ioo (fun y hy ↦
      (inv_derivativeEnergyWeight_exactSlopes_le (hsub hy)).trans
        (psiReciprocalMajorant_le_quadratic y))

/-- Scaling the derivative weight by the paper's energy mixing factor preserves
reciprocal integrability. -/
private theorem integrableOn_inv_scaled_derivativeEnergyWeight_exactSlopes :
    IntegrableOn (fun x ↦ 1 / (ψ x / 50)) (Ioo (0 : ℝ) 10) := by
  simpa only [IntegrableOn, one_div_div, mul_one_div] using
    integrableOn_inv_derivativeEnergyWeight_exactSlopes.const_mul 50

/-- The scaled reciprocal primitive has the explicit cubic envelope needed for
the weighted Sobolev estimate. -/
private theorem integral_inv_scaled_derivativeEnergyWeight_exactSlopes_le_cubic
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 10) :
    (∫ y in Ioo (0 : ℝ) x, 1 / (ψ y / 50)) ≤ (5000 / 291) * x ^ 3 := by
  have heq : (fun y ↦ 1 / (ψ y / 50)) = fun y ↦ 50 * (1 / ψ y) := by
    ext y
    simp only [one_div_div, mul_one_div]
  rw [heq, integral_const_mul]
  calc
    _ ≤ 50 * ((100 / 291) * x ^ 3) :=
      mul_le_mul_of_nonneg_left
        (integral_inv_derivativeEnergyWeight_exactSlopes_le_cubic hx) (by norm_num)
    _ = (5000 / 291) * x ^ 3 := by cas

end DeGregorio.Profiles
end
end

/-!
## Concrete weighted Sobolev bounds for the canonical profile

The exact reciprocal-weight certificates remove the fixed-profile assumptions
from the weak-derivative increment estimate. The cubic envelope retains the
origin vanishing, and the estimate requires no third derivatives of the spline.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace DeGregorio.Profiles

open _root_.DeGregorio.LinearStability

local notation "f₀" => interpolatedProfile exactSlopes
local notation "σ" => (fun x : ℝ ↦ derivativeEnergyWeight 10 f₀ x / 50)

private theorem canonical_weighted_increment
    {q η : ℝ → ℝ} {x : ℝ}
    (hweak : PDE.Analysis.Evolution.HasWeakTimeDerivativeOn univ q η)
    (hq : Continuous q) (hx : x ∈ Ioo (0 : ℝ) 10)
    (henergy : IntegrableOn (fun y ↦ η y ^ 2 * σ y) (Ioo (0 : ℝ) 10)) :
    |q x - q 0| ≤ √(∫ y in Ioo (0 : ℝ) x, 1 / σ y) *
      √(∫ y in Ioo (0 : ℝ) 10, η y ^ 2 * σ y) := by
  have hfm :=
    (exists_lipschitzWith_interpolatedProfile exactSlopes).choose_spec.continuous.measurable
  have hσm := (measurable_derivativeEnergyWeight (L := (10 : ℝ)) hfm).div_const 50
  have hσpos : ∀ y ∈ Ioo (0 : ℝ) 10, 0 < σ y :=
    fun _ hy ↦ div_pos
      (derivativeEnergyWeight_pos hy (interpolatedProfile_exactSlopes_neg hy)) (by norm_num)
  exact abs_sub_zero_le_weighted_weak_derivative_energy hweak hq hx
    hσm.aestronglyMeasurable hσpos
    integrableOn_inv_scaled_derivativeEnergyWeight_exactSlopes henergy

/-- The canonical scaled derivative energy controls weak increments with an
explicit envelope that vanishes to order `3/2` at the origin. -/
theorem abs_sub_zero_le_exactSlopes_derivative_energy_cubic
    {q η : ℝ → ℝ} {x : ℝ}
    (hweak : PDE.Analysis.Evolution.HasWeakTimeDerivativeOn univ q η)
    (hq : Continuous q) (hx : x ∈ Ioo (0 : ℝ) 10)
    (henergy : IntegrableOn (fun y ↦ η y ^ 2 * σ y) (Ioo (0 : ℝ) 10)) :
    |q x - q 0| ≤ √((5000 / 291) * x ^ 3) *
      √(∫ y in Ioo (0 : ℝ) 10, η y ^ 2 * σ y) := by
  refine (canonical_weighted_increment hweak hq hx henergy).trans ?_
  exact mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt
      (integral_inv_scaled_derivativeEnergyWeight_exactSlopes_le_cubic ⟨hx.1.le, hx.2.le⟩))
    (Real.sqrt_nonneg _)

end DeGregorio.Profiles
end
end
