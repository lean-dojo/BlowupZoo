/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.Rate
public import PDE.Analysis.Calculus.Radial.RealPower

/-!
# The far-field estimate of `ξ₁`: Proposition 6.15

## Motivation

Beyond the circle `|x| = ν/2` the two norms of `ξ₁` in the energy `E_{4,m}` have the far weights
`b |x|^ℓ` and not the Boussinesq weights. Why do these two norms stay small, given the values of
`ξ₁` on the circle and at the initial time? This module states the far-field estimate that the
bootstrap needs and proves it from its ingredients (step 4 of the Euler outline, the far-field
estimate of Part I, Proposition 6.15; questions `bb-steps` and `bb-euler`).

## The idea

Beyond `|x| = ν/2` Chen and Hou estimate `ξ₁ ρ` for the far weights `ρ = b |x|^ℓ`,
`(b, ℓ) = (p₆₅, 1/7)` and `(p₉₂, α_{g,n})`, from the `θ`-equation of the full solution (Part I,
(6.94)-(6.95)): along the characteristics of `c̄_l x + u_tot`,
`∂ₜ(ξ₁ ρ) + (c̄_l x + u_tot)·∇(ξ₁ ρ) = D(ρ) ξ₁ ρ + ρ G` with
`D(ρ) = 2 c_ω,tot + ρ⁻¹ (c̄_l x + u_tot)·∇ρ`. This is a transport equation with the damping
`-D(ρ)` and the forcing `ρ G`. A characteristic that ends in the outer domain `|x| ≥ ν/2` stays
there back to the initial time, or it enters through the circle. If the damping is at least
`κ > 0` and the forcing at most `K` along the path, then `|ξ₁ ρ|` at the end of the path is at
most the maximum of its value at the start of the path and `K/κ`. This is (6.93).

For a power weight `x·∇ρ = ℓ ρ` (6.96), so
`-D(ρ) = -2 c_ω,tot - ℓ c̄_l - ℓ (x·u_tot)/|x|²`; the decay `|u/x₁|, |v/x₂| ≲ ⟨x⟩^{-1/32}` of
(6.97) and the rate estimate (6.112) give the damping `-D(ρ) ≥ κ > 0` of (6.99) for large `ν`
and small `C_l S`, and the forcing bound `|ρ G| ≲ ν^{-1/32}` of (6.101) then gives (6.93). In
detail: (6.97) bounds the last term of the damping by `ℓ C_u ν^{-1/32}` (6.98), and the rate
estimate with the energy bound `μ₆ E_*` of the strain of the perturbation gives
`c_ω,tot ≤ c̄_ω,2D + μ₆ E_* + C₂ (δ + ν^{-γ})`. Since `ℓ ≤ α_{g,n}` and `c̄_l ≥ 0`, the damping is
at least `λ - 2 |C₂| (δ + ν^{-γ}) - α_{g,n} |C_u| ν^{-1/32}` with the margin
`λ = -2 c̄_ω,2D - α_{g,n} c̄_l - 2 μ₆ E_*` (`farDampingMargin`). When `λ > 0` this is at least
`λ/2` for large `ν` and small `δ`, where `δ` bounds `C_l (1 + S)`.

Part I proves the velocity decay (6.97) on the support of the solution only. Where the outer
component vanishes identically, its equation holds with zero forcing for every damping. So the
ingredients (`FarFieldEstimates`) ask, at each point, either for the damping `-D(ρ)` of the
transport field together with the velocity decay, or for a damping that is already at least
`λ/2`.

## Main results

* `farExponent`, `farCoeff`, `farWeight_eq`: the far weights are the power weights
  `ρ_j = b_j |x|^{ℓ_j}` with `ℓ = (1/7, α_{g,n})` and `b = (p₆₅, p₉₂)` (definitions and an
  identity for all `x`).
* `hasFDerivAt_farWeight`, `fderiv_farWeight_apply`: (6.96), `∇ρ(x)·w = ℓ ρ(x) (x·w)/|x|²`
  (both far weights, all `x ≠ 0`).
* `outerDamping`: the damping `-D(ρ)` of the outer equation (6.94) (definition), with
  `outerDamping_eq` its form `-2 c_ω - ℓ c_l - ℓ (x·u)/|x|²` (all rates and velocity fields, all
  `x ≠ 0`).
* `le_outerDamping`: (6.98), `-D(ρ) ≥ -2 c_ω - ℓ c_l - ℓ L` when `|u| ≤ L x₁`, `|v| ≤ L x₂`
  (all points of the open quadrant).
* `OuterEstimate`: the far-field estimate of the bootstrap, the outer components with damping at
  least `κ` and forcing at most `C_G ν^{-1/32}` along inflow paths (definition of a statement
  about all `ν ≥ ν₁`, all `δ ≤ ν₁⁻¹` and all bootstrap histories); `OuterEstimate.mono` for a
  larger `ν₁`.
* `farDampingMargin`: the margin `λ` (definition).
* `FarFieldEstimates`, `outerEstimate_of_farField`: (6.99) from (6.97) and (6.112). If the outer
  components solve their equations with, at each point, either the damping `outerDamping` of the
  actual transport field where the velocity decays as in (6.97), or a damping at least `λ/2`
  where the component vanishes, the rate estimate behind (6.112) holds, and the profile has the
  margin `λ = -2 c̄_ω,2D - α_{g,n} c̄_l - 2 μ₆ E_* > 0` (`farDampingMargin`), then the far-field
  estimate `OuterEstimate` of the bootstrap holds with the damping `κ = λ/2` for all large `ν`
  (and `δ ≤ ν₁'⁻¹`). The scope: all profiles, data, cutoffs and constants `C_G`, `C_u`, `C₂` with
  these hypotheses; the threshold `ν₁'` exists, is chosen before `ν`, `δ`, the history and the
  time, and is not computed.

## Relations

The far weights `farWeight`, the outer domain `outerDomain`, the circle `inflowSet` and the
couplings `outerScale` are definitions of `ModifiedEnergy.lean`. The equation along inflow paths
is `SolvesAlongInflowPaths` of PDEAtlas. Proposition 6.15 in the form (6.93), the bound
`|ξ₁ ρ| ≤ max(sup over the circle, initial values, K/κ)` along inflow paths with damping at
least `κ > 0` and forcing at most `K`, is the estimate `SolvesAlongInflowPaths.abs_le_max` of
PDEAtlas; this module has no statement of its own for it. `outerEstimate_of_farField` uses
`RateEstimate` (`Rate.lean`) and, for the strain of the perturbation,
`abs_scalarFunctional_le_of_modifiedEnergy₄` (`Bootstrap.lean`).

`FarFieldBounds.lean` uses the power form of the far weights. `FarFieldCharacteristics.lean`
uses `outerDamping`, `hasFDerivAt_farWeight` and `farWeight_pos` for the outer equation, proves
the ingredients `FarFieldEstimates` and applies `outerEstimate_of_farField`
(`outerEstimate_of_characteristics`). `NonlinearStability.lean` states the conclusion of
`exists_modifiedEnergy₄_lt_of_certificates` with `OuterEstimate` and `farDampingMargin`, proves
`farDampingMargin_pos`, and passes the estimate to the abstract bootstrap
`modifiedEnergy₄_lt_of_certificates` (`Bootstrap.lean`). That theorem bounds the values on the
circle by the inner part of the energy (`ofReal_outer_le_inner`, `ModifiedEnergy.lean`) and
applies the estimate along inflow paths inside `bootstrap_lt_of_inflow` of PDEAtlas. No later
module uses `fderiv_farWeight_apply`, `outerDamping_eq` or `le_outerDamping`.

## What stays open

`FarFieldEstimates` is a structure of hypotheses: the outer equations along inflow paths, the
forcing bound and the velocity decay are not proved in this module. `FarFieldCharacteristics.lean`
proves them, with the bounds of `FarFieldBounds.lean`. The rate estimate, `c̄_l ≥ 0` and `λ > 0`
are hypotheses of `outerEstimate_of_farField`. `exists_modifiedEnergy₄_lt_of_certificates`
(`NonlinearStability.lean`) supplies them: the rate estimate is `exists_rateEstimate`
(`Rate.lean`), `c̄_l ≥ 0` is the field `spatialRate_nonneg` of the far-field bounds of the
bundle, and `λ > 0` is the theorem `farDampingMargin_pos`, from `P.Spec` and the bundle. So the
margin is not a hypothesis of the Euler theorems. The threshold `ν₁'` is not computed: it comes
from the limits `ν^{-γ} → 0` and `ν^{-1/32} → 0`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, Proposition 6.15 and
  (6.93)-(6.101).
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup PDE.Hyperbolic.Transport
open scoped ENNReal Topology

set_option linter.missingDocs true

/-- The exponents `1/7` and `α_{g,n}` of the far weights. -/
def farExponent (j : Fin 2) : ℝ :=
  ![1 / 7, (growExponent : ℝ)] j

/-- The coefficients `p₆₅` and `p₉₂` of the far weights. -/
def farCoeff (j : Fin 2) : ℝ :=
  ![(decayCoeff 2 4 : ℝ), (growCoeff 2 1 : ℝ)] j

/-- The far weights are power weights: `ρ_j(x) = b_j |x|^{ℓ_j}` with the coefficients `farCoeff`
and the exponents `farExponent`. -/
theorem farWeight_eq (j : Fin 2) (x : ℝ^2) : farWeight j x = farCoeff j * ‖x‖ ^ farExponent j := by
  fin_cases j <;> rfl

/-- The exponents `1/7` and `α_{g,n}` of the far weights are nonnegative. -/
theorem farExponent_nonneg (j : Fin 2) : 0 ≤ farExponent j := by
  fin_cases j <;> norm_num [farExponent, growExponent]

/-- The exponents of the far weights are at most `α_{g,n}`, the exponent in the margin
`farDampingMargin`. -/
theorem farExponent_le (j : Fin 2) : farExponent j ≤ growExponent := by
  fin_cases j <;> norm_num [farExponent, growExponent]

/-- The far weights are positive away from the origin. -/
theorem farWeight_pos (j : Fin 2) {x : ℝ^2} (hx : x ≠ 0) : 0 < farWeight j x := by
  rw [farWeight_eq]
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine mul_pos ?_ (Real.rpow_pos_of_pos hn _)
  fin_cases j <;> norm_num [farCoeff, decayCoeff, growCoeff]

/-- `⟨x, w⟩ = x₁ w₁ + x₂ w₂` in the plane. -/
theorem innerSL_apply_eq (x w : ℝ^2) : innerSL ℝ x w = x 0 * w 0 + x 1 * w 1 := by
  simp [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]
  ring

/-- **The far weights are differentiable away from the origin**: for `ρ = b |x|^ℓ` and `x ≠ 0`
the derivative of `ρ` at `x` is `w ↦ b ℓ |x|^{ℓ - 2} (x·w)`. The product rule for the outer
component `ξ₁ ρ` in `FarFieldCharacteristics.lean` uses it. Proof: the derivative of `|x|^ℓ` away
from the origin (`PDE.Analysis.Radial.hasFDerivAt_norm_rpow_of_ne_zero` of PDEAtlas) times the
coefficient `b`. -/
theorem hasFDerivAt_farWeight (j : Fin 2) {x : ℝ^2} (hx : x ≠ 0) :
    HasFDerivAt (farWeight j)
      ((farCoeff j * (farExponent j * ‖x‖ ^ (farExponent j - 2))) • innerSL ℝ x) x := by
  have h := (PDE.Analysis.Radial.hasFDerivAt_norm_rpow_of_ne_zero (farExponent j) hx).const_mul
    (farCoeff j)
  have heq : farWeight j = fun y ↦ farCoeff j * ‖y‖ ^ farExponent j := funext (farWeight_eq j)
  rw [heq]
  convert h using 1
  rw [smul_smul]

/-- **Part I (6.96)**: for the far weight `ρ = b |x|^ℓ` and `x ≠ 0`,
`∇ρ(x)·w = ℓ ρ(x) (x·w)/|x|²`; in particular `x·∇ρ = ℓ ρ`. This turns the transport term
`ρ⁻¹ (c_l x + u)·∇ρ` of the damping into `ℓ c_l + ℓ (x·u)/|x|²` (`outerDamping_eq`). Proof:
`hasFDerivAt_farWeight` and `|x|^{ℓ - 2} = |x|^ℓ / |x|²`. -/
theorem fderiv_farWeight_apply (j : Fin 2) {x : ℝ^2} (hx : x ≠ 0) (w : ℝ^2) :
    fderiv ℝ (farWeight j) x w =
      farExponent j * farWeight j x * (x 0 * w 0 + x 1 * w 1) / ‖x‖ ^ 2 := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [(hasFDerivAt_farWeight j hx).fderiv, smul_apply, smul_eq_mul, innerSL_apply_eq,
    farWeight_eq, Real.rpow_sub hn, Real.rpow_two]
  field_simp

/-- The damping `-D(ρ) = -2 c_ω - ρ⁻¹ (c_l x + u)·∇ρ` of the outer equation (6.94)-(6.95) for the
far weight `ρ` of index `j`, the rate `c_ω` and the transport field `c_l x + u`. With the rates
and the velocity of a history it is the damping of the outer components on the support of the
solution (`SplitHistory.outerDampingField` in `FarFieldCharacteristics.lean`). -/
def outerDamping (cl cω : ℝ) (u : ℝ^2 → ℝ^2) (j : Fin 2) (x : ℝ^2) : ℝ :=
  -(2 * cω) - fderiv ℝ (farWeight j) x (cl • x + u x) / farWeight j x

/-- The outer damping for a power weight: `-D(ρ) = -2 c_ω - ℓ c_l - ℓ (x·u)/|x|²` for `x ≠ 0`.
The dilation `c_l x` contributes the constant `ℓ c_l`, and only the last term depends on the
velocity; (6.97) makes it small (`le_outerDamping`). Proof: (6.96) (`fderiv_farWeight_apply`) for
the vector `c_l x + u(x)`, with `x·x = |x|²`. -/
theorem outerDamping_eq (cl cω : ℝ) (u : ℝ^2 → ℝ^2) (j : Fin 2) {x : ℝ^2} (hx : x ≠ 0) :
    outerDamping cl cω u j x =
      -(2 * cω) - farExponent j * cl -
        farExponent j * (x 0 * u x 0 + x 1 * u x 1) / ‖x‖ ^ 2 := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hρ := (farWeight_pos j hx).ne'
  have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  rw [outerDamping, fderiv_farWeight_apply j hx]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hn2 : ‖x‖ ^ 2 ≠ 0 := by positivity
  field_simp
  rw [hsq]
  ring

/-- **Part I (6.98)**: on the open quadrant, if `|u| ≤ L x₁` and `|v| ≤ L x₂`, then
`-D(ρ) ≥ -2 c_ω - ℓ c_l - ℓ L`. `outerEstimate_of_farField` uses this lower bound of the damping
with `L = |C_u| ν^{-1/32}` from the velocity decay (6.97). Proof: in `outerDamping_eq`,
`x·u ≤ L |x|²` on the quadrant and `ℓ ≥ 0`. -/
theorem le_outerDamping (cl cω L : ℝ) (u : ℝ^2 → ℝ^2) (j : Fin 2) {x : ℝ^2} (hx : x ∈ quadrant)
    (hu : |u x 0| ≤ L * x 0) (hv : |u x 1| ≤ L * x 1) :
    -(2 * cω) - farExponent j * cl - farExponent j * L ≤ outerDamping cl cω u j x := by
  have hx0 : x ≠ 0 := fun h ↦ by have := hx.1; simp [h] at this
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  rw [outerDamping_eq cl cω u j hx0]
  have hℓ := farExponent_nonneg j
  have hdot : x 0 * u x 0 + x 1 * u x 1 ≤ L * ‖x‖ ^ 2 := by
    rw [hsq]
    have h0 := hx.1.le
    have h1 := hx.2.le
    have e0 : x 0 * u x 0 ≤ x 0 * (L * x 0) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hu) h0
    have e1 : x 1 * u x 1 ≤ x 1 * (L * x 1) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hv) h1
    nlinarith
  have hq : (x 0 * u x 0 + x 1 * u x 1) / ‖x‖ ^ 2 ≤ L := by
    rw [div_le_iff₀ (by positivity)]
    exact hdot
  have := mul_le_mul_of_nonneg_left hq hℓ
  rw [mul_div_assoc]
  linarith

/-! ### The damping (6.99) from the velocity decay (6.97) and the rate (6.112) -/

/-- **The far-field estimate** of Part I (6.94)-(6.101) with damping `κ`: for every `ν ≥ ν₁`,
`δ ≤ ν₁⁻¹` and bootstrap history, the outer components `ξ₁ ρ` solve their equations along inflow
paths through the circle `|x| = ν/2`, and under the bootstrap assumption and (6.91) on `[0, t]`
their dampings are at least `κ` and their forcings at most `C_G ν^{-1/32}`. The forcings are
measured with the couplings `μ_j = outerScale j` of the two outer components in `E_{4,m}`, and
the equations hold on `[ε, T₀]` for every `ε ∈ (0, T₀]`. This is the form in which the abstract
bootstrap `modifiedEnergy₄_lt_of_certificates` (`Bootstrap.lean`) takes the outer components;
`outerEstimate_of_characteristics` (`FarFieldCharacteristics.lean`) proves it with `κ = λ/2`. -/
def OuterEstimate (P : FrozenProfile) (D : FiniteRankData) (B : Budgets D)
    (χ : ℝ → ℝ) (ν₂ CG κ ν₁ : ℝ) : Prop :=
  ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ S : SplitHistory, S.IsBootstrapHistory P D χ ν ν₂ δ →
    ∃ b G : Fin 2 → ℝ^2 → ℝ → ℝ,
      (∀ ε, 0 < ε → ε ≤ S.horizon → ∀ j, SolvesAlongInflowPaths (outerDomain ν) (inflowSet ν)
        (b j) (G j) (fun x t ↦ (S.remainder t).xi x * farWeight j x) ε S.horizon) ∧
      ∀ t ∈ Icc 0 S.horizon, runningMax (S.energy P χ ν) t < ENNReal.ofReal energyThreshold →
        (∀ s ∈ Icc 0 t, ∀ k, |S.nonlinearCoefficient P χ ν k s| < B.scalar.nonlinearModeBound k) →
        ∀ j, ∀ x ∈ outerDomain ν,
          κ ≤ b j x t ∧ outerScale j * |G j x t| ≤ CG * ν ^ (-(1 / 32 : ℝ))

/-- The far-field estimate for a larger `ν₁`. -/
theorem OuterEstimate.mono {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D} {χ : ℝ → ℝ}
    {ν₂ CG κ ν₁ ν₁' : ℝ} (h : OuterEstimate P D B χ ν₂ CG κ ν₁) (hν₁ : 0 < ν₁) (hle : ν₁ ≤ ν₁') :
    OuterEstimate P D B χ ν₂ CG κ ν₁' :=
  fun ν hν δ hδ ↦ h ν (hle.trans hν) δ (hδ.trans (inv_anti₀ hν₁ hle))

/-- The margin `λ = -2 c̄_ω,2D - α_{g,n} c̄_l - 2 μ₆ E_*` of the far damping, Part I (6.99): the
damping of both outer components when the velocity and the rate are within their bounds. It is
positive by the theorem `farDampingMargin_pos` (`NonlinearStability.lean`), from `P.Spec` and the
bundle. The theorems of this module and of `FarFieldCharacteristics.lean` take `λ > 0` as a
hypothesis, and `exists_modifiedEnergy₄_lt_of_certificates` supplies it. -/
def farDampingMargin (P : FrozenProfile) : ℝ :=
  -(2 * P.vorticityRate) - growExponent * P.spatialRate - 2 * scalarScale 2 * energyThreshold

/-- **The ingredients of the far-field estimate**, Part I (6.94)-(6.97) and (6.100)-(6.101): for
every `ν ≥ ν₁`, `δ ≤ ν₁⁻¹` and bootstrap history, the outer components solve their equations
along inflow paths through `|x| = ν/2` with dampings `b` and forcings `G`, and under the bootstrap
assumption and (6.91) on `[0, t]`, at every point of the outer domain the forcing is at most
`C_G ν^{-1/32}`, and either the damping is already at least `λ/2` (`λ = farDampingMargin P`), or
it is the damping `-D(ρ)` of the transport field `c_l x + u_tot` and the rate `c_ω` of the solution
and the velocity decays there, `|u| ≤ C_u ν^{-1/32} x₁`, `|v| ≤ C_u ν^{-1/32} x₂` (6.97).

The alternative is pointwise in space and time. Part I proves (6.97) only on the support of the
solution in the rescaled cell (`|x| ≤ S`); where the outer component vanishes identically
(outside the supports of the solution, of the truncated profile and of `Ŵ₂`), its equation holds
with zero forcing for every damping, so the damping can be taken to be `λ/2` there. A uniform
velocity bound on the whole outer domain would be false: the rescaled velocity is periodic in
`x` with nonzero strain at the origin.

The ingredients are hypotheses in this module. The proof of `outerEstimate_of_characteristics`
(`FarFieldCharacteristics.lean`) establishes them, with the dampings
`SplitHistory.outerDampingField` and the forcings `SplitHistory.outerForcingField`. -/
structure FarFieldEstimates (P : FrozenProfile) (D : FiniteRankData) (B : Budgets D) (χ : ℝ → ℝ)
    (ν₂ CG Cu ν₁ : ℝ) : Prop where
  /-- The outer equations along inflow paths, the forcing bound and the damping alternative. -/
  paths : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ S : SplitHistory, S.IsBootstrapHistory P D χ ν ν₂ δ →
    ∃ b G : Fin 2 → ℝ^2 → ℝ → ℝ,
      (∀ ε, 0 < ε → ε ≤ S.horizon → ∀ j, SolvesAlongInflowPaths (outerDomain ν) (inflowSet ν)
        (b j) (G j) (fun x t ↦ (S.remainder t).xi x * farWeight j x) ε S.horizon) ∧
      ∀ t ∈ Icc 0 S.horizon, runningMax (S.energy P χ ν) t < ENNReal.ofReal energyThreshold →
        (∀ s ∈ Icc 0 t, ∀ k, |S.nonlinearCoefficient P χ ν k s| < B.scalar.nonlinearModeBound k) →
        ∀ j, ∀ x ∈ outerDomain ν, outerScale j * |G j x t| ≤ CG * ν ^ (-(1 / 32 : ℝ)) ∧
          (farDampingMargin P / 2 ≤ b j x t ∨
            b j x t = outerDamping (S.cl t) (S.cω t) (S.velocity t) j x ∧
              |S.velocity t x 0| ≤ Cu * ν ^ (-(1 / 32 : ℝ)) * x 0 ∧
              |S.velocity t x 1| ≤ Cu * ν ^ (-(1 / 32 : ℝ)) * x 1)

/-- **Part I (6.99)**: the far-field estimate of the bootstrap with the damping `κ = λ/2`. From
the outer equations with the damping of the transport field, the velocity decay (6.97), the rate
estimate behind (6.112), `c̄_l ≥ 0` and the margin `λ > 0`, there is `ν₁' ≥ ν₁` such that for
`ν ≥ ν₁'` and `δ ≤ ν₁'⁻¹` the dampings of the outer components are at least `λ/2`: by (6.98),
`-D(ρ) ≥ -2 c_ω - ℓ c̄_l - ℓ C_u ν^{-1/32}`, and `c_ω ≤ c̄_ω,2D + μ₆ E_* + C₂ (δ + ν^{-γ})`.
The paths and the forcing bound `C_G ν^{-1/32}` are those of the hypothesis. This is the step
that makes the damping of the outer components positive; `outerEstimate_of_characteristics`
(`FarFieldCharacteristics.lean`) applies it. Proof: with `ℓ ≤ α_{g,n}` and `c̄_l ≥ 0` the two
bounds give `-D(ρ) ≥ λ - 2 |C₂| (δ + ν^{-γ}) - α_{g,n} |C_u| ν^{-1/32}`, and each of the three
losses `2 |C₂| ν^{-γ}`, `2 |C₂| δ`, `α_{g,n} |C_u| ν^{-1/32}` is at most `λ/6` for `ν ≥ ν₁'` and
`δ ≤ ν₁'⁻¹`. The threshold `ν₁'` comes from two limits `ν → ∞` and is not computed. -/
theorem outerEstimate_of_farField {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}
    {χ : ℝ → ℝ}
    {ν₂ CG Cu C₂ ν₁ γ : ℝ} (hF : FarFieldEstimates P D B χ ν₂ CG Cu ν₁)
    (hR : RateEstimate P D B χ ν₂ C₂ ν₁ γ) (hmargin : 0 < farDampingMargin P)
    (hcl : 0 ≤ P.spatialRate) (hγ : 0 < γ) (hν₁ : 1 ≤ ν₁) :
    ∃ ν₁', ν₁ ≤ ν₁' ∧ OuterEstimate P D B χ ν₂ CG (farDampingMargin P / 2) ν₁' := by
  set lam := farDampingMargin P with hlam
  have hlampos : 0 < lam := hmargin
  have hα : (0 : ℝ) ≤ growExponent := by norm_num [growExponent]
  -- for large `ν` the losses `2 |C₂| ν^{-γ}` and `α_{g,n} |C_u| ν^{-1/32}` are below `λ/6`
  have h₁ : ∀ᶠ ν : ℝ in atTop, 2 * |C₂| * ν ^ (-γ) < lam / 6 := by
    have h := (tendsto_rpow_neg_atTop hγ).const_mul (2 * |C₂|)
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds (by linarith [hlampos]))
  have h₂ : ∀ᶠ ν : ℝ in atTop, growExponent * (|Cu| * ν ^ (-(1 / 32 : ℝ))) < lam / 6 := by
    have h := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 32)).const_mul |Cu|).const_mul
      (growExponent : ℝ)
    rw [mul_zero, mul_zero] at h
    exact h.eventually (gt_mem_nhds (by linarith [hlampos]))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h₁.and h₂)
  -- the threshold: `ν₁' ≥ 12 |C₂| / λ + 1` makes the loss `2 |C₂| δ` at most `λ/6` for `δ ≤ ν₁'⁻¹`
  set ν₁' := max (max ν₁ N) (12 * |C₂| / lam + 1) with hν₁'
  have hν₁le : ν₁ ≤ ν₁' := (le_max_left _ _).trans (le_max_left _ _)
  have hν₁'pos : 0 < ν₁' := lt_of_lt_of_le one_pos (hν₁.trans hν₁le)
  refine ⟨ν₁', hν₁le, fun ν hν δ hδ S hS ↦ ?_⟩
  have hνν₁ : ν₁ ≤ ν := hν₁le.trans hν
  have hνpos : 0 < ν := hν₁'pos.trans_le hν
  have hδν₁ : δ ≤ ν₁⁻¹ := hδ.trans (inv_anti₀ (lt_of_lt_of_le one_pos hν₁) hν₁le)
  have hδpos := hS.delta_pos
  obtain ⟨hA₁, hA₂⟩ := hN ν ((le_max_right _ _).trans ((le_max_left _ _).trans hν))
  have hδC : 2 * |C₂| * δ ≤ lam / 6 := by
    have h12 : 12 * |C₂| ≤ lam * ν₁' := by
      have hle : 12 * |C₂| / lam + 1 ≤ ν₁' := le_max_right _ _
      have := mul_le_mul_of_nonneg_left hle hlampos.le
      rw [mul_add, mul_div_cancel₀ _ hlampos.ne', mul_one] at this
      linarith
    have hδ' : δ * ν₁' ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hδ hν₁'pos.le
      rwa [inv_mul_cancel₀ hν₁'pos.ne'] at this
    nlinarith [abs_nonneg C₂]
  -- the paths and the forcing bound are those of the hypothesis; the damping bound is left
  obtain ⟨b, G, hpath, hG⟩ := hF.paths ν hνν₁ δ hδν₁ S hS
  refine ⟨b, G, hpath, fun t ht hrun hmode j x hx ↦ ⟨?_, (hG t ht hrun hmode j x hx).1⟩⟩
  -- the alternative at the point: the damping is already at least `λ/2`, or it is `-D(ρ)`
  rcases (hG t ht hrun hmode j x hx).2 with hgood | ⟨hbeq, hu, hv⟩
  · exact hgood
  rw [hbeq]
  -- the damping: (6.98) with `L = |C_u| ν^{-1/32}` from the velocity decay (6.97)
  set L := |Cu| * ν ^ (-(1 / 32 : ℝ)) with hL
  have hLnn : 0 ≤ L := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hνpos.le _)
  have hx0 := hx.1.1
  have hx1 := hx.1.2
  have hu' : |S.velocity t x 0| ≤ L * x 0 := hu.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hνpos.le _)) hx0.le)
  have hv' : |S.velocity t x 1| ≤ L * x 1 := hv.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hνpos.le _)) hx1.le)
  have hD := le_outerDamping (S.cl t) (S.cω t) L (S.velocity t) j hx.1 hu' hv'
  rw [hS.cl_eq ht] at hD
  -- the rate: `c_ω ≤ c̄_ω,2D + μ₆ E_* + C₂ (δ + ν^{-γ})` by the rate estimate and the energy
  have hrate := hR ν hνν₁ δ hδν₁ S hS t ht hrun hmode
  have hEt : S.energy P χ ν t ≤ ENNReal.ofReal energyThreshold :=
    (le_iSup₂ (f := fun s (_ : s ∈ Icc 0 t) ↦ S.energy P χ ν s) t ⟨ht.1, le_rfl⟩).trans hrun.le
  have hstrain := abs_scalarFunctional_le_of_modifiedEnergy₄ (k := 2)
    (by norm_num [energyThreshold] : (0 : ℝ) ≤ energyThreshold) hEt
  simp only [scalarFunctional, Matrix.cons_val] at hstrain
  have hcω : S.cω t ≤ P.vorticityRate + scalarScale 2 * energyThreshold + C₂ * (δ + ν ^ (-γ)) := by
    have h1 := (abs_le.mp hrate).2
    have h2 := (abs_le.mp hstrain).2
    linarith
  have hC₂ : C₂ * (δ + ν ^ (-γ)) ≤ |C₂| * δ + |C₂| * ν ^ (-γ) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_right (le_abs_self _)
      (add_nonneg hδpos.le (Real.rpow_nonneg hνpos.le _))
  -- the exponents: `ℓ ≤ α_{g,n}`, so `ℓ c̄_l ≤ α_{g,n} c̄_l` and `ℓ L ≤ α_{g,n} L`; then the sum
  have hℓ := farExponent_le j
  have hℓ0 := farExponent_nonneg j
  have e1 : farExponent j * P.spatialRate ≤ growExponent * P.spatialRate :=
    mul_le_mul_of_nonneg_right hℓ hcl
  have e2 : farExponent j * L ≤ growExponent * L := mul_le_mul_of_nonneg_right hℓ hLnn
  have hlam' : lam = -(2 * P.vorticityRate) - growExponent * P.spatialRate -
      2 * scalarScale 2 * energyThreshold := rfl
  rw [hS.cl_eq ht]
  linarith

end Euler.BoundaryBlowup
