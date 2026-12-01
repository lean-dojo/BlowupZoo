/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.FiniteRankLocalNear
public import EulerBlowup.Boundary.Stability.OnePointBounds

/-!
# The corrected local part of the finite-rank comparison away from the origin

## Motivation

The local part of the difference of the Euler and the Boussinesq linearized operators on the
finite-rank part `Ŵ₂` acts on `Ŵ₂` through the difference of the two profile velocities. Near the
origin the corrected local part is small because it vanishes to third order
(`FiniteRankLocalNear.lean`). Why is it small in the norms `Xᵢ` of the energy away from the
origin, and hence everywhere? (step 4 of the Euler outline, the comparison of Part I,
Section 6.4.9; questions `bb-steps` and `bb-euler`)

## The idea

On the quadrant the corrected local part `Lⱼ` of a state `W = (W_ω, W_η, W_ξ)`
(`correctedLocalDifference P c Ψ W`) is a sum of products:

* `L_ω = -δū·∇W_ω + d W_ω + (r⁻⁴ - 1) W_η - d D²₀W(0) f_{χ,0}`,
* `L_η = -δū·∇W_η + 2 d W_η - ∂ₓδū₀ W_η - ∂ₓδū₁ W_ξ - d D²₁W(0) f_{χ,1}`,
* `L_ξ = -δū·∇W_ξ + 2 d W_ξ - ∂ᵧδū₁ W_ξ - ∂ᵧδū₀ W_η - d D²₂W(0) f_{χ,2}`.

Here `δū = u(Ψ) - ū` is the difference of the 3D velocity of the stream `Ψ` of the truncated
profile at the scale `c` and the Boussinesq profile velocity, `d` the difference of their rates,
`r⁻⁴ - 1` the wall factor with `r = 1 - c x₁`, and `d D²ⱼW(0) f_{χ,j}` the jet correction with
the ranges `f_{χ,j}` of the nonlinear modes.

Every product has a small factor and a factor that is bounded and vanishes beyond a fixed
radius. The small factors come from the profile velocity comparisons
`IsProfileVelocityComparison P ν c ε Ψ` inside `|x| ≤ 2ν + 1`: `|δūₖ| ≤ ε xₖ`, the gradient of
`δū` is at most `ε` and is Hölder in the two-point forms of the comparison, `|d| ≤ ε`, and
`c (ν + 1) ≤ ε`, which bounds the wall factor. The other factors are the components of `W` and
their first derivatives, bounded with their gradients by `M` and zero beyond a radius `R`
(`PerturbationState.HasFarBounds`), and the ranges `f_{χ,j}`, zero beyond `|x| = 15`.

Two criteria bound the far part `(1 - ζ) v g`, `ζ = radialCutoff (1/2)`, of such a product in
`Xᵢ`: `isComponentBounded_far_smoothTerm` when the small factor `v` has value and gradient bounds
(a component of `δū`, the wall factor, the constants `d` and `d D²ⱼW(0)`), and
`isComponentBounded_far_roughTerm` when it is a derivative of `δū`, which is only Hölder. The
sup weights of `Xᵢ` are singular at the vertical axis `x₀ = 0`, so each criterion asks for a
factor that vanishes there: `|δū₀| ≤ ε x₀`, or the vanishing of `Wⱼ`, `∂₁Wⱼ` and `f_{χ,j}` at
the foot `(0, x₁)` of the point. So every product is `O(ε)` in every `Xᵢ`. The criteria ask for
factors vanishing beyond a radius on the whole plane, and a state is only controlled on the
closed upper half-plane; the factors used are `κ Wⱼ` and `κ ∂ₖWⱼ` with `κ = radialCutoff R`,
which agree with `Wⱼ` and `∂ₖWⱼ` on the quadrant.

The finite-rank part has the far bounds at the times of the bootstrap premise: it is bounded
with two derivatives on the closed upper half-plane, with a constant that does not depend on the
history or the time, and it vanishes beyond the radius `finiteRankRadius B`, fixed by the box of
the modes and independent of `ν`. The profile velocity comparisons hold there with
`ε = K (δ + ν^{-γ})`, `γ ≤ 1/32`. So the far part of the corrected local part on `Ŵ₂` is
`K (δ + ν^{-γ})`-bounded, and with the near part `ζ Lᵢ` of `FiniteRankLocalNear.lean` so is the
corrected local part itself (Chen and Hou, Part I, Section 6.4.9).

## Main results

* `PerturbationState.HasFarBounds R M W` (a definition): the components of `W` are `C²`, bounded
  by `M` with their gradients and the gradients of their first derivatives on the closed upper
  half-plane, vanish there beyond the radius `R`, and vanish with their vertical derivatives on
  the vertical axis.
* `exists_isComponentBounded_correctedLocalFar`: for `R ≥ 1` and `M ≥ 0` there is `K ≥ 0` such
  that for `ν ≥ 16`, `R ≤ ν`, a stream with the comparisons `IsProfileVelocityComparison P ν c ε Ψ`
  and a state with the far bounds `(R, M)` and jets at most `M`, the far part `(1 - ζ) Lᵢ` is
  `K ε`-bounded in every `Xᵢ` (all profiles with `P.Spec`, all such scales, streams and states;
  `K` depends on `R` and `M`). The three components are
  `exists_isComponentBounded_correctedLocalFar_omega`,
  `exists_isComponentBounded_correctedLocalFar_eta` and
  `exists_isComponentBounded_correctedLocalFar_xi`.
* `SplitHistory.exists_hasFarBounds_finiteRankPart`: there are `M ≥ 0` and `ν₁ ≥ 1` such that
  for `ν ≥ ν₁`, `δ ≤ ν₁⁻¹` and every time of the bootstrap premise the jets of `Ŵ₂` are at most
  `M` and `Ŵ₂` has the far bounds `(finiteRankRadius B, M)` (all profiles with `P.Spec`, all data
  and budgets with the bundle, all bootstrap histories; the constants exist and are chosen before
  `ν`, `δ`, the history and the time).
* `SplitHistory.exists_isComponentBounded_finiteRankLocalFar`: for `γ ≤ 1/32` there are `K ≥ 0`
  and `ν₁ ≥ 1` such that for `ν ≥ ν₁`, `δ ≤ ν₁⁻¹` and every time of the bootstrap premise the far
  part `(1 - ζ) Lᵢ` of the corrected local part on `Ŵ₂` is `K (δ + ν^{-γ})`-bounded in every `Xᵢ`
  (all profiles, data, budgets and bootstrap histories as in the item before; the constants
  exist and are chosen before `ν`, `δ`, the history and the time).
* `SplitHistory.exists_isComponentBounded_correctedLocalDifference`: the same statement for the
  corrected local part itself, which is the field `localPart` of `FiniteRankDifferenceBounds`
  (all profiles, data, budgets and bootstrap histories as before, with constants of the same
  kind).
* `farTermsConstant` (a definition), `smooth_le_farTermsConstant`, `rough_le_farTermsConstant`:
  one constant for the terms of a far part, and the two inequalities that put the constants of
  the two criteria below it times `ε` (all values of the constants).

## Relations

The corrected local part is `correctedLocalDifference` (`FiniteRankComparison.lean`), in the
componentwise form `correctedLocalDifference_component` (`FiniteRankLocalNear.lean`). The two
criteria and the far cutoff `exists_hasPointBounds_one_sub_radialCutoff` are in
`ResidualFarCriteria.lean`. The comparisons `IsProfileVelocityComparison`, with the point bounds
`IsProfileVelocityComparison.hasPointBounds_velocity` and
`IsProfileVelocityComparison.hasPointBounds_wallFactor`, the ranges
`exists_hasPointBounds_nonlinearRange` and the comparisons at comparison times
`SplitHistory.exists_isProfileVelocityComparison` are in `ResidualFarTerms.lean`. The bounds of
`Ŵ₂` are `SplitHistory.exists_finiteRankPart_iteratedFDeriv_le` (`FiniteRankSpan.lean`), its
support `Certificates.duhamelSum_component_eq_zero_of_lt_norm` (`JetIdentity.lean`) with the
radius `finiteRankRadius` (`VelocityTermSupport.lean`), its jets and axis values
`SplitHistory.exists_hasNearBounds_finiteRankPart` (`FiniteRankLocalNear.lean`). The point bounds
`PDE.HasPointBounds` and the cutoff `radialCutoff` are of PDEAtlas.

`exists_isComponentBounded_correctedLocalFar` is the general form, and
`SplitHistory.exists_isComponentBounded_finiteRankLocalFar` its corollary for `W = Ŵ₂`.
`SplitHistory.exists_isComponentBounded_correctedLocalDifference` adds to it the near part
`SplitHistory.exists_isComponentBounded_finiteRankLocalNear` (`FiniteRankLocalNear.lean`). The
far parts of the lower order part of the residual (`ResidualFar.lean`) and of the transport of
the truncated profile (`FiniteRankNonlocalFar.lean`) are bounded by the same two criteria.

`FiniteRankEstimate.lean` uses `SplitHistory.exists_isComponentBounded_correctedLocalDifference`
for the field `finiteRank` of `InnerComparisons` (`exists_finiteRankComparison`, through
`FiniteRankDifferenceBounds.finiteRank`). `FiniteRankNonlocalFar.lean` uses `farTermsConstant`,
`smooth_le_farTermsConstant` and `rough_le_farTermsConstant`. No other module uses
`PerturbationState.HasFarBounds`, the far part `exists_isComponentBounded_correctedLocalFar` and
its three components, `SplitHistory.exists_hasFarBounds_finiteRankPart` or
`SplitHistory.exists_isComponentBounded_finiteRankLocalFar`.

## What stays open

`P.Spec` and the bundle `Certificates P D B` are hypotheses. This module uses directly the field
`nonlinearMode_le` of the scalar inequalities (`NumericalBounds.scalar`), which puts the
coefficients of the bootstrap premise below the bounds `nonlinearModeBound` of the nonlinear
modes, and the support of the modes; the rest of the bundle enters through the theorems named
above. The profile velocity comparisons are a hypothesis of
`exists_isComponentBounded_correctedLocalFar`; at the times of the bootstrap premise they are
proved in `ResidualFarTerms.lean`. The constants `K`, `M` and `ν₁` exist and are not computed.
The exponent is restricted to `γ ≤ 1/32`. The corrected nonlocal part of the operator difference
is bounded in `FiniteRankEstimate.lean`, not here.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Section 6.4.9.
-/

@[expose] public noncomputable section

open PDE (fderiv_apply_eq_sum_partialDeriv_mul norm_fderiv_le_sum_norm_partialDeriv
  norm_partialDeriv_le_norm_fderiv)

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow
open SobolevSpace.Approximation (radialCutoff)
open scoped Topology

set_option linter.missingDocs true

/-! ### The bounds of a state away from the origin -/

/-- **Far bounds of a state**: the components are `C²`, bounded with their gradients and the
gradients of their partial derivatives by `M` on the closed upper half-plane, vanish there beyond
the radius `R`, and vanish with their vertical derivatives on the vertical axis. These are the
hypotheses on the state of `exists_isComponentBounded_correctedLocalFar`; the finite-rank part
satisfies them with the radius `finiteRankRadius B`
(`SplitHistory.exists_hasFarBounds_finiteRankPart`). -/
structure _root_.Boussinesq.BoundaryBlowup.PerturbationState.HasFarBounds (R M : ℝ)
    (W : PerturbationState) : Prop where
  /-- The components are `C²`. -/
  contDiff : ∀ j, ContDiff ℝ 2 (W.component j)
  /-- The bounds on the closed upper half-plane. -/
  bound : ∀ j, ∀ x : ℝ^2, 0 ≤ x 1 → |W.component j x| ≤ M ∧
    ‖fderiv ℝ (W.component j) x‖ ≤ M ∧ ∀ k : Fin 2, ‖fderiv ℝ (∂[k] (W.component j)) x‖ ≤ M
  /-- The support. -/
  support : ∀ j, ∀ x : ℝ^2, 0 ≤ x 1 → R < ‖x‖ → W.component j x = 0
  /-- The values on the vertical axis. -/
  axis : ∀ j, ∀ x : ℝ^2, x 0 = 0 → 0 < x 1 → W.component j x = 0 ∧
    (∂[1] (W.component j)) x = 0

section Representatives

/-- The cutoff `radialCutoff R`, `R ≥ 1`, has the point bounds `(1, B)` everywhere. -/
private theorem exists_hasPointBounds_radialCutoff : ∃ B, 0 ≤ B ∧ ∀ R : ℝ, 1 ≤ R →
    ∀ x : ℝ^2, PDE.HasPointBounds (radialCutoff R) x 1 B := by
  obtain ⟨B₀, hB₀, h₀⟩ :=
    SobolevSpace.Approximation.exists_radialCutoff_derivative_bound (n := 2) [0]
  obtain ⟨B₁, hB₁, h₁⟩ :=
    SobolevSpace.Approximation.exists_radialCutoff_derivative_bound (n := 2) [1]
  refine ⟨B₀ + B₁, by positivity, fun R hR x ↦ ⟨?_, ?_, ?_⟩⟩
  · exact (SobolevSpace.Approximation.contDiff_radialCutoff (n := 2) (k := 1) R).differentiable
      one_ne_zero x
  · obtain ⟨h0, h1⟩ := SobolevSpace.Approximation.radialCutoff_mem_Icc (n := 2) R x
    rw [abs_le]; constructor <;> linarith
  · refine (norm_fderiv_le_sum_norm_partialDeriv _ x).trans ?_
    rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
    have hR0 : 0 < R := by linarith
    have hRi : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
    have e0 : |(∂[0] (radialCutoff (n := 2) R)) x| ≤ B₀ * R⁻¹ ^ 1 := h₀ R hR0 x
    have e1 : |(∂[1] (radialCutoff (n := 2) R)) x| ≤ B₁ * R⁻¹ ^ 1 := h₁ R hR0 x
    rw [pow_one] at e0 e1
    nlinarith [inv_nonneg.2 hR0.le]

/-- **The cutoff representative of a bounded factor**: for `g` differentiable with
`|g|, ‖∇g‖ ≤ M` on the closed upper half-plane, `κ g`, `κ = radialCutoff R`, has the point bounds
`(G ⟨x⟩^{-2}, G ⟨x⟩^{-3})` on the open upper half-plane, `G = M (1 + B) (1 + 2R)³`. -/
private theorem hasPointBounds_radialCutoff_mul {g : ℝ^2 → ℝ} {R M B : ℝ} (hR : 1 ≤ R)
    (hM : 0 ≤ M) (hκ : ∀ x : ℝ^2, PDE.HasPointBounds (radialCutoff R) x 1 B)
    (hg : Differentiable ℝ g) (hgb : ∀ x : ℝ^2, 0 ≤ x 1 → |g x| ≤ M ∧ ‖fderiv ℝ g x‖ ≤ M)
    {x : ℝ^2} (hx : x ∈ upperHalfPlane) :
    PDE.HasPointBounds (fun y ↦ radialCutoff R y * g y) x
      (M * (1 + B) * (1 + 2 * R) ^ 3 * (1 + ‖x‖) ^ (-2 : ℝ))
      (M * (1 + B) * (1 + 2 * R) ^ 3 * (1 + ‖x‖) ^ ((-2 : ℝ) - 1)) := by
  have hB := (hκ x).deriv_nonneg
  have ht0 : 0 < 1 + ‖x‖ := by positivity
  have ht1 : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  by_cases hxR : 2 * R < ‖x‖
  -- beyond `2R` the product vanishes near `x`
  · have hz : (fun y ↦ radialCutoff R y * g y) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hxR] with y hy
      rw [SobolevSpace.Approximation.radialCutoff_eq_zero_of_le_norm (by linarith)
        (le_of_lt hy), zero_mul]
    exact (PDE.HasPointBounds.of_eventuallyEq_zero hz).mono (by positivity) (by positivity)
  -- inside `|x| ≤ 2R`: the product rule gives `(M, M (1 + B))`, and `1 ≤ (1 + 2R)³ ⟨x⟩⁻³`
  push Not at hxR
  have hgx := hgb x (le_of_lt hx)
  have h := (hκ x).mul ⟨hg x, hgx.1, hgx.2⟩
  have e3 : (1 + ‖x‖) ^ ((-2 : ℝ) - 1) = 1 / (1 + ‖x‖) ^ 3 := by
    rw [show (-2 : ℝ) - 1 = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le,
      Real.rpow_natCast, one_div]
  have e2 : (1 + ‖x‖) ^ (-2 : ℝ) = 1 / (1 + ‖x‖) ^ 2 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le,
      Real.rpow_natCast, one_div]
  have hq : 1 ≤ (1 + 2 * R) ^ 3 * (1 / (1 + ‖x‖) ^ 3) := by
    rw [mul_one_div, one_le_div (by positivity)]
    exact pow_le_pow_left₀ ht0.le (by linarith) 3
  have h23 : 1 / (1 + ‖x‖) ^ 3 ≤ 1 / (1 + ‖x‖) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ ht1 (by norm_num))
  have hMB : 0 ≤ M * (1 + B) := by positivity
  have k3 : M * (1 + B) ≤ M * (1 + B) * (1 + 2 * R) ^ 3 * (1 + ‖x‖) ^ ((-2 : ℝ) - 1) := by
    rw [e3, mul_assoc (M * (1 + B))]
    exact le_mul_of_one_le_right hMB hq
  have k2 : M * (1 + B) * (1 + 2 * R) ^ 3 * (1 + ‖x‖) ^ ((-2 : ℝ) - 1) ≤
      M * (1 + B) * (1 + 2 * R) ^ 3 * (1 + ‖x‖) ^ (-2 : ℝ) := by
    rw [e3, e2]; gcongr
  refine h.mono ?_ ?_
  · nlinarith
  · nlinarith

/-- The cutoff representative vanishes near the points beyond `2R`. -/
private theorem radialCutoff_mul_eventuallyEq_zero {g : ℝ^2 → ℝ} {R : ℝ} (hR : 0 < R)
    {x : ℝ^2} (hx : 2 * R < ‖x‖) : (fun y ↦ radialCutoff R y * g y) =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
  rw [SobolevSpace.Approximation.radialCutoff_eq_zero_of_le_norm hR (le_of_lt hy), zero_mul]

/-- On the quadrant the cutoff representatives agree with the components and their gradients:
`κ Wⱼ = Wⱼ` and `κ ∂ₖWⱼ = ∂ₖWⱼ`, `κ = radialCutoff R`. -/
private theorem _root_.Boussinesq.BoundaryBlowup.PerturbationState.HasFarBounds.radialCutoff_mul_eq
    {W : PerturbationState} {R M : ℝ}
    (hW : W.HasFarBounds R M) (hR : 0 < R) {x : ℝ^2} (hx : x ∈ quadrant) (j : Fin 3) :
    radialCutoff R x * W.component j x = W.component j x ∧
      ∀ k : Fin 2, radialCutoff R x * (∂[k] (W.component j)) x = (∂[k] (W.component j)) x := by
  by_cases hxR : ‖x‖ ≤ R
  · rw [SobolevSpace.Approximation.radialCutoff_eq_one hR hxR]
    exact ⟨one_mul _, fun k ↦ one_mul _⟩
  push Not at hxR
  set U : Set (ℝ^2) := upperHalfPlane ∩ {y | R < ‖y‖} with hU
  have hUo : IsOpen U :=
    isOpen_upperHalfPlane.inter (isOpen_lt continuous_const continuous_norm)
  have h0 : ∀ y ∈ U, W.component j y = 0 := fun y hy ↦
    hW.support j y (show 0 < y 1 from hy.1).le hy.2
  have hxU : x ∈ U := ⟨hx.2, hxR⟩
  refine ⟨by rw [h0 x hxU, mul_zero], fun k ↦ ?_⟩
  rw [partialDeriv_eq_zero_of_forall_eq_zero hUo h0 k x hxU, mul_zero]

end Representatives


section FarConstant

/-- The common constant of the terms of the far part: `Gm` bounds the gap weights, `B` is the
constant of the far cutoff, `Gp` bounds the factors and `M` the jets. Times `ε`, it is the sum
of the constants of the two far criteria at these bounds, `isComponentBounded_far_smoothTerm`
with `V₀ = 256 (1 + M) ε` and `isComponentBounded_far_roughTerm`, so that the terms of a
component can be added with one constant (`smooth_le_farTermsConstant`,
`rough_le_farTermsConstant`). -/
def farTermsConstant (Gm B Gp M : ℝ) : ℝ :=
  (48 + 576 * Gm) * (8 * (2 + B) * (256 * (1 + M)) * Gp) +
    (48 * (8 * Gp) + Gm * (6000 * (100000000 * (1 + B) * Gp)))

/-- A term `(1 - ζ) v g` of the far part is within the common constant: the constant
`(48 + 576 g) (8 (2 + B) V G)` of `isComponentBounded_far_smoothTerm` is at most
`farTermsConstant Gm B Gp M * ε` when `g ≤ Gm`, `V ≤ 256 (1 + M) ε` and `G ≤ Gp`. The three
components of the far part here and of the transport of the truncated profile
(`FiniteRankNonlocalFar.lean`) use it for their terms without a derivative of the velocity
difference. Proof: monotonicity in each factor. -/
theorem smooth_le_farTermsConstant {Gm B Gp M g V G ε : ℝ} (hB : 0 ≤ B) (hGm : 0 ≤ Gm)
    (hM : 0 ≤ M) (hε : 0 ≤ ε) (hgm : g ≤ Gm) (hV : 0 ≤ V)
    (hVε : V ≤ 256 * (1 + M) * ε) (hG : 0 ≤ G) (hGp : G ≤ Gp) :
    (48 + 576 * g) * (8 * (2 + B) * V * G) ≤ farTermsConstant Gm B Gp M * ε := by
  have hGp0 : 0 ≤ Gp := hG.trans hGp
  have h1 : 48 + 576 * g ≤ 48 + 576 * Gm := by linarith
  have h2 : 8 * (2 + B) * V * G ≤ 8 * (2 + B) * (256 * (1 + M) * ε) * Gp :=
    mul_le_mul (mul_le_mul_of_nonneg_left hVε (by positivity)) hGp hG (by positivity)
  have h3 := mul_le_mul h1 h2 (by positivity) (by linarith)
  have h4 : 0 ≤ (48 * (8 * Gp) + Gm * (6000 * (100000000 * (1 + B) * Gp))) * ε := by
    positivity
  unfold farTermsConstant
  nlinarith

/-- A term `(1 - ζ) D g` of the far part with a gradient of the velocity difference is within the
common constant: the constant `48 (8 ε G) + g (6000 ε (100000000 (1 + B) G))` of
`isComponentBounded_far_roughTerm` is at most `farTermsConstant Gm B Gp M * ε` when `g ≤ Gm` and
`G ≤ Gp`. The `η` and `ξ` components of the far part here and of the transport of the truncated
profile (`FiniteRankNonlocalFar.lean`) use it for their terms with a derivative of the velocity
difference. Proof: monotonicity in each factor. -/
theorem rough_le_farTermsConstant {Gm B Gp M g G ε : ℝ} (hB : 0 ≤ B) (hGm : 0 ≤ Gm)
    (hM : 0 ≤ M) (hε : 0 ≤ ε) (hgm : g ≤ Gm) (hG : 0 ≤ G) (hGp : G ≤ Gp) :
    48 * (8 * ε * G) + g * (6000 * ε * (100000000 * (1 + B) * G)) ≤
      farTermsConstant Gm B Gp M * ε := by
  have hGp0 : 0 ≤ Gp := hG.trans hGp
  have h1 : 8 * ε * G ≤ 8 * ε * Gp := mul_le_mul_of_nonneg_left hGp (by positivity)
  have h2 : 6000 * ε * (100000000 * (1 + B) * G) ≤ 6000 * ε * (100000000 * (1 + B) * Gp) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGp (by positivity)) (by positivity)
  have h3 : g * (6000 * ε * (100000000 * (1 + B) * G)) ≤
      Gm * (6000 * ε * (100000000 * (1 + B) * Gp)) :=
    mul_le_mul hgm h2 (by positivity) hGm
  have h4 : 0 ≤ (48 + 576 * Gm) * (8 * (2 + B) * (256 * (1 + M)) * Gp) * ε := by positivity
  unfold farTermsConstant
  nlinarith

end FarConstant

/-! ### The three components -/

section FarComponents

variable {P : FrozenProfile}

/-- The constants of the far part: the far cutoff `Bζ`, the cutoff `κ = radialCutoff R` with
constant `Bκ`, the ranges `C_F` and the gap weights `Gm`. -/
private theorem exists_farTermsConstants : ∃ Bζ Bκ CF Gm : ℝ, 0 ≤ Bζ ∧ 0 ≤ Bκ ∧ 0 ≤ CF ∧
    0 ≤ Gm ∧
    (∀ x : ℝ^2, PDE.HasPointBounds (fun y ↦ 1 - radialCutoff (1 / 2) y) x 1
      (Bζ * (1 + ‖x‖) ^ (-1 : ℝ))) ∧
    (∀ x : ℝ^2, ‖x‖ < 1 / 2 → (fun y ↦ 1 - radialCutoff (1 / 2) y) =ᶠ[𝓝 x] fun _ ↦ 0) ∧
    (∀ R : ℝ, 1 ≤ R → ∀ x : ℝ^2, PDE.HasPointBounds (radialCutoff R) x 1 Bκ) ∧
    (∀ k : Fin 3,
      (∀ x : ℝ^2, PDE.HasPointBounds ((nonlinearRange k).component k) x
        (CF * (1 + ‖x‖) ^ (-(2 / 3) : ℝ)) (CF * (1 + ‖x‖) ^ (-(5 / 3) : ℝ))) ∧
      (∀ x : ℝ^2, 15 < ‖x‖ → (nonlinearRange k).component k =ᶠ[𝓝 x] fun _ ↦ 0) ∧
      ∀ p : ℝ^2, p 0 = 0 → (nonlinearRange k).component k p = 0) ∧
    ∀ i : Fin 3, holderGapBound i ≤ Gm := by
  obtain ⟨Bζ, hBζ, hη, hη0⟩ := exists_hasPointBounds_one_sub_radialCutoff
  obtain ⟨Bκ, hBκ, hκ⟩ := exists_hasPointBounds_radialCutoff
  obtain ⟨CF, hCF, hF⟩ := exists_hasPointBounds_nonlinearRange
  have hG := holderGapBound_nonneg
  refine ⟨Bζ, Bκ, CF, holderGapBound 0 + holderGapBound 1 + holderGapBound 2, hBζ, hBκ, hCF,
    by linarith [hG 0, hG 1, hG 2], hη, hη0, hκ, hF, fun i ↦ ?_⟩
  fin_cases i <;> simp <;> linarith [hG 0, hG 1, hG 2]

/-- The point bounds of the cutoff representatives `κ Wⱼ` and `κ ∂ₖWⱼ` of a state with far
bounds, on the open upper half-plane. -/
private theorem _root_.Boussinesq.BoundaryBlowup.PerturbationState.HasFarBounds.hasPointBounds
    {W : PerturbationState} {R M Bκ : ℝ}
    (hW : W.HasFarBounds R M) (hR : 1 ≤ R) (hM : 0 ≤ M)
    (hκ : ∀ x : ℝ^2, PDE.HasPointBounds (radialCutoff R) x 1 Bκ) (j : Fin 3) {x : ℝ^2}
    (hx : x ∈ upperHalfPlane) :
    PDE.HasPointBounds (fun y ↦ radialCutoff R y * W.component j y) x
        (M * (1 + Bκ) * (1 + 2 * R) ^ 3 * (1 + ‖x‖) ^ (-2 : ℝ))
        (M * (1 + Bκ) * (1 + 2 * R) ^ 3 * (1 + ‖x‖) ^ ((-2 : ℝ) - 1)) ∧
      ∀ k : Fin 2, PDE.HasPointBounds (fun y ↦ radialCutoff R y * (∂[k] (W.component j)) y) x
        (M * (1 + Bκ) * (1 + 2 * R) ^ 3 * (1 + ‖x‖) ^ (-2 : ℝ))
        (M * (1 + Bκ) * (1 + 2 * R) ^ 3 * (1 + ‖x‖) ^ ((-2 : ℝ) - 1)) := by
  refine ⟨hasPointBounds_radialCutoff_mul hR hM hκ ((hW.contDiff j).differentiable
    (by norm_num)) (fun y hy ↦ ⟨(hW.bound j y hy).1, (hW.bound j y hy).2.1⟩) hx, fun k ↦ ?_⟩
  refine hasPointBounds_radialCutoff_mul hR hM hκ
    ((contDiff_partialDeriv (n := 1) (hW.contDiff j) k).differentiable (by norm_num))
    (fun y hy ↦ ⟨?_, (hW.bound j y hy).2.2 k⟩) hx
  rw [← Real.norm_eq_abs]
  exact (norm_partialDeriv_le_norm_fderiv k _ y).trans (hW.bound j y hy).2.1

/-- The cutoff representatives vanish at the foot `(0, x₁)` of a point of the quadrant:
`κ Wⱼ` and `κ ∂₁Wⱼ`. -/
private theorem _root_.Boussinesq.BoundaryBlowup.PerturbationState.HasFarBounds.foot_eq_zero
    {W : PerturbationState} {R M : ℝ}
    (hW : W.HasFarBounds R M) (j : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant) :
    radialCutoff R (EuclideanSpace.single (1 : Fin 2) (x 1)) *
        W.component j (EuclideanSpace.single (1 : Fin 2) (x 1)) = 0 ∧
      radialCutoff R (EuclideanSpace.single (1 : Fin 2) (x 1)) *
        (∂[1] (W.component j)) (EuclideanSpace.single (1 : Fin 2) (x 1)) = 0 := by
  have h := hW.axis j (EuclideanSpace.single (1 : Fin 2) (x 1)) (by simp) (by simpa using hx.2)
  rw [h.1, h.2, mul_zero]
  exact ⟨rfl, rfl⟩

/-- **The vorticity component of the far part**: `(1 - ζ) L_ω` is `K ε`-bounded in `X₁` under
the profile velocity comparisons with the error `ε`, for a state with far bounds `(R, M)`, jets
at most `M`, `ν ≥ 16` and `R ≤ ν`. It is one of the three components of
`exists_isComponentBounded_correctedLocalFar`. Proof: on the quadrant
`L_ω = -δū·∇W_ω + d W_ω + (r⁻⁴ - 1) W_η - d D²₀W(0) f_{χ,0}`; each of the five products is
bounded by `isComponentBounded_far_smoothTerm`, with the axis factor from `|δū₀| ≤ ε x₀` or from
the vanishing of the second factor at the foot `(0, x₁)`, and the constants are put below
`farTermsConstant`. -/
theorem exists_isComponentBounded_correctedLocalFar_omega (hP : P.Spec) {R M : ℝ} (hR : 1 ≤ R)
    (hM : 0 ≤ M) :
    ∃ K, 0 ≤ K ∧ ∀ ⦃ν c ε : ℝ⦄ ⦃Ψ : ℝ^2 → ℝ⦄ ⦃W : PerturbationState⦄, 16 ≤ ν → R ≤ ν →
      IsProfileVelocityComparison P ν c ε Ψ → W.HasFarBounds R M →
      (∀ j, |W.originJet j| ≤ M) →
      IsComponentBounded ν 0 (fun x ↦ (1 - radialCutoff (1 / 2) x) *
        (correctedLocalDifference P c Ψ W).component 0 x) (K * ε) := by
  obtain ⟨Bζ, Bκ, CF, Gm, hBζ, hBκ, hCF, hGm, hη, hη0, hκ, hF, hGi⟩ := exists_farTermsConstants
  set G := M * (1 + Bκ) * (1 + 2 * R) ^ 3 with hGdef
  have hG : 0 ≤ G := by positivity
  set T := farTermsConstant Gm Bζ (G + CF) M with hT
  have hT0 : 0 ≤ T := by rw [hT]; unfold farTermsConstant; positivity
  refine ⟨5 * T, by positivity, fun ν c ε Ψ W hν hRν h hW hjet ↦ ?_⟩
  have hR0 : 0 < R := by linarith
  have hν2 : 2 ≤ ν := by linarith
  have hε := h.error_nonneg
  have hTε : 0 ≤ T * ε := mul_nonneg hT0 hε
  have hκ' := hκ R hR
  have hpb := fun j (x : ℝ^2) (hx : x ∈ upperHalfPlane) ↦ hW.hasPointBounds hR hM hκ' j hx
  have hpa : ∀ a : ℝ, a ≤ -(1 / 7) → a ≤ -envelopeExponent 0 := fun a ha ↦ by
    norm_num [envelopeExponent]; linarith
  have hεle : 2 * ε ≤ 256 * (1 + M) * ε := by nlinarith
  -- the five terms
  -- `δū₀ ∂₀W_ω`: the axis factor is `|δū₀| ≤ ε x₀`
  have hA1 := isComponentBounded_far_smoothTerm (ν := ν) hν2 0 hBζ hη hη0
    (v := fun y ↦ rescaledVelocity c Ψ y 0 - planarStreamVelocity P.streamFunction y 0)
    (g := fun y ↦ radialCutoff R y * (∂[0] (W.component 0)) y) (V₀ := 2 * ε) (G := G)
    (p := 1) (a := -2) (R := 2 * R) (by positivity) hG (by norm_num) le_rfl
    (hpa _ (by norm_num)) (fun x hx hxR ↦ (h.hasPointBounds_velocity hP hx (by linarith) 0).1)
    (fun x hx ↦ (hpb 0 x hx).2 0) (fun x hx ↦ radialCutoff_mul_eventuallyEq_zero hR0 hx)
    (fun x hx _ _ hxR ↦ Or.inl (by
      have := (h.hasPointBounds_velocity hP hx (by linarith) 0).2
      rw [sub_self, Real.rpow_zero, mul_one]; nlinarith [hx.1]))
  -- `δū₁ ∂₁W_ω`: `∂₁W_ω` vanishes at the foot `(0, x₁)`
  have hA2 := isComponentBounded_far_smoothTerm (ν := ν) hν2 0 hBζ hη hη0
    (v := fun y ↦ rescaledVelocity c Ψ y 1 - planarStreamVelocity P.streamFunction y 1)
    (g := fun y ↦ radialCutoff R y * (∂[1] (W.component 0)) y) (V₀ := 2 * ε) (G := G)
    (p := 1) (a := -2) (R := 2 * R) (by positivity) hG (by norm_num) le_rfl
    (hpa _ (by norm_num)) (fun x hx hxR ↦ (h.hasPointBounds_velocity hP hx (by linarith) 1).1)
    (fun x hx ↦ (hpb 0 x hx).2 1) (fun x hx ↦ radialCutoff_mul_eventuallyEq_zero hR0 hx)
    (fun x hx _ _ _ ↦ Or.inr (hW.foot_eq_zero 0 hx).2)
  -- `W_ω`, for the term `d W_ω`
  have hA3 := isComponentBounded_far_smoothTerm (ν := ν) hν2 0 hBζ hη hη0
    (v := fun _ ↦ 1) (g := fun y ↦ radialCutoff R y * W.component 0 y) (V₀ := 1) (G := G)
    (p := 0) (a := -2) (R := 2 * R) zero_le_one hG le_rfl le_rfl (hpa _ (by norm_num))
    (fun x _ _ ↦ (PDE.HasPointBounds.const (x := x) (1 : ℝ)).mono (by simp) (by positivity))
    (fun x hx ↦ (hpb 0 x hx).1) (fun x hx ↦ radialCutoff_mul_eventuallyEq_zero hR0 hx)
    (fun x hx _ _ _ ↦ Or.inr (hW.foot_eq_zero 0 hx).1)
  -- the wall term `(r⁻⁴ - 1) W_η`
  have hA4 := isComponentBounded_far_smoothTerm (ν := ν) hν2 0 hBζ hη hη0
    (v := fun y ↦ 1 / radius c y ^ 4 - 1) (g := fun y ↦ radialCutoff R y * W.component 1 y)
    (V₀ := 256 * c * (ν + 1)) (G := G) (p := 0) (a := -2) (R := 2 * R)
    (by have := h.scale_pos; positivity) hG le_rfl le_rfl (hpa _ (by norm_num))
    (fun x hx hxR ↦ h.hasPointBounds_wallFactor hx (by linarith))
    (fun x hx ↦ (hpb 1 x hx).1) (fun x hx ↦ radialCutoff_mul_eventuallyEq_zero hR0 hx)
    (fun x hx _ _ _ ↦ Or.inr (hW.foot_eq_zero 1 hx).1)
  -- the range `f_{χ,0}`, for the jet correction `d D²₀W(0) f_{χ,0}`
  have hA5 := isComponentBounded_far_smoothTerm (ν := ν) hν2 0 hBζ hη hη0
    (v := fun _ ↦ 1) (g := (nonlinearRange 0).component 0) (V₀ := 1) (G := CF) (p := 0)
    (a := -(2 / 3)) (R := 15) zero_le_one hCF le_rfl (by norm_num) (hpa _ (by norm_num))
    (fun x _ _ ↦ (PDE.HasPointBounds.const (x := x) (1 : ℝ)).mono (by simp) (by positivity))
    (fun x _ ↦ ((hF 0).1 x).mono le_rfl (by norm_num))
    (fun x hx ↦ (hF 0).2.1 x hx)
    (fun x hx _ _ _ ↦ Or.inr ((hF 0).2.2 _ (by simp)))
  -- the constants
  set d := rescaledStrain c Ψ - strainAtOrigin P.vorticity with hd
  have hdε : |d| ≤ 256 * (1 + M) * ε := by
    have := h.rate; rw [profileVorticityRate_sub_eq hP] at this; nlinarith
  have hjε : |d * W.originJet 0| ≤ 256 * (1 + M) * ε := by
    have := h.rate; rw [profileVorticityRate_sub_eq hP] at this
    rw [abs_mul]; nlinarith [abs_nonneg d, abs_nonneg (W.originJet 0), hjet 0]
  have hcε : 256 * c * (ν + 1) ≤ 256 * (1 + M) * ε := by
    have := h.scale_le_error; nlinarith
  have hGp : G ≤ G + CF := by linarith
  have hCFp : CF ≤ G + CF := by linarith
  have k1 := hA1.mono (smooth_le_farTermsConstant hBζ hGm hM hε (hGi 0) (by positivity)
    hεle hG hGp)
  have k2 := hA2.mono (smooth_le_farTermsConstant hBζ hGm hM hε (hGi 0) (by positivity)
    hεle hG hGp)
  have k3 : IsComponentBounded ν 0 _ (T * ε) := (hA3.const_mul d).mono (by
    rw [show |d| * ((48 + 576 * holderGapBound 0) * (8 * (2 + Bζ) * 1 * G)) =
      (48 + 576 * holderGapBound 0) * (8 * (2 + Bζ) * |d| * G) by ring]
    exact smooth_le_farTermsConstant hBζ hGm hM hε (hGi 0) (abs_nonneg _) hdε hG hGp)
  have k4 := hA4.mono (smooth_le_farTermsConstant hBζ hGm hM hε (hGi 0)
    (by have := h.scale_pos; positivity) hcε hG hGp)
  have k5 : IsComponentBounded ν 0 _ (T * ε) := (hA5.const_mul (d * W.originJet 0)).mono (by
    rw [show |d * W.originJet 0| * ((48 + 576 * holderGapBound 0) * (8 * (2 + Bζ) * 1 * CF)) =
      (48 + 576 * holderGapBound 0) * (8 * (2 + Bζ) * |d * W.originJet 0| * CF) by ring]
    exact smooth_le_farTermsConstant hBζ hGm hM hε (hGi 0) (abs_nonneg _) hjε hCF hCFp)
  -- the sum of the five terms is `(1 - ζ) L_ω` on the quadrant, where `κ Wⱼ = Wⱼ`
  have hsum := (((k1.add k2).neg.add k3).add k4).sub k5
  refine (hsum.congr fun x hx ↦ ?_).mono (by linarith)
  obtain ⟨e0, e0d⟩ := hW.radialCutoff_mul_eq hR0 hx 0
  obtain ⟨e1, -⟩ := hW.radialCutoff_mul_eq hR0 hx 1
  beta_reduce
  rw [e0, e0d 0, e0d 1, e1, correctedLocalDifference_component]
  simp only [PerturbationState.component_zero, PerturbationState.component_one, localDifference,
    PDE.advectiveDerivative, fderiv_apply_eq_sum_partialDeriv_mul, Fin.sum_univ_two,
    PiLp.sub_apply, P.velocity_eqOn hx.2, profileVorticityRate_sub_eq hP, hd]
  ring

/-- **The `η` component of the far part**: `(1 - ζ) L_η` is `K ε`-bounded in `X₂`
under the profile velocity comparisons with the error `ε`, for a state with far bounds `(R, M)`,
jets at most `M`, `ν ≥ 16` and `R ≤ ν`. It is one of the three components of
`exists_isComponentBounded_correctedLocalFar`. Proof: on the quadrant
`L_η = -δū·∇W_η + 2 d W_η - ∂ₓδū₀ W_η - ∂ₓδū₁ W_ξ - d D²₁W(0) f_{χ,1}`; the two products with a
derivative of `δū`, which is only Hölder in the two-point forms of the comparison, are bounded by
`isComponentBounded_far_roughTerm`, the four others by `isComponentBounded_far_smoothTerm`. -/
theorem exists_isComponentBounded_correctedLocalFar_eta (hP : P.Spec) {R M : ℝ} (hR : 1 ≤ R)
    (hM : 0 ≤ M) :
    ∃ K, 0 ≤ K ∧ ∀ ⦃ν c ε : ℝ⦄ ⦃Ψ : ℝ^2 → ℝ⦄ ⦃W : PerturbationState⦄, 16 ≤ ν → R ≤ ν →
      IsProfileVelocityComparison P ν c ε Ψ → W.HasFarBounds R M →
      (∀ j, |W.originJet j| ≤ M) →
      IsComponentBounded ν 1 (fun x ↦ (1 - radialCutoff (1 / 2) x) *
        (correctedLocalDifference P c Ψ W).component 1 x) (K * ε) := by
  obtain ⟨Bζ, Bκ, CF, Gm, hBζ, hBκ, hCF, hGm, hη, hη0, hκ, hF, hGi⟩ := exists_farTermsConstants
  set G := M * (1 + Bκ) * (1 + 2 * R) ^ 3 with hGdef
  have hG : 0 ≤ G := by positivity
  set T := farTermsConstant Gm Bζ (G + CF) M with hT
  have hT0 : 0 ≤ T := by rw [hT]; unfold farTermsConstant; positivity
  refine ⟨6 * T, by positivity, fun ν c ε Ψ W hν hRν h hW hjet ↦ ?_⟩
  have hR0 : 0 < R := by linarith
  have hν2 : 2 ≤ ν := by linarith
  have hε := h.error_nonneg
  have hTε : 0 ≤ T * ε := mul_nonneg hT0 hε
  have hκ' := hκ R hR
  have hpb := fun j (x : ℝ^2) (hx : x ∈ upperHalfPlane) ↦ hW.hasPointBounds hR hM hκ' j hx
  have hpa : ∀ a : ℝ, a ≤ -(2 / 3) → a ≤ -envelopeExponent 1 := fun a ha ↦ by
    norm_num [envelopeExponent, growExponent]; linarith
  have hεle : 2 * ε ≤ 256 * (1 + M) * ε := by nlinarith
  -- the gradient of the velocity difference
  have hD : ∀ k l : Fin 2, ∀ x ∈ quadrant, ‖x‖ ≤ 2 * R + 1 →
      |(∂[k] fun z ↦ rescaledVelocity c Ψ z l) x - (∂[k] fun z ↦ P.velocity z l) x| ≤ ε :=
    fun k l x hx hxR ↦ (h.close x hx (by linarith)).partialDeriv k l
  have hfar : ∀ k l : Fin 2, ∀ x ∈ quadrant, ∀ z ∈ quadrant, 1 ≤ ‖x‖ → 1 ≤ ‖z‖ →
      ‖x‖ ≤ 2 * R + 1 → ‖z‖ ≤ 2 * R + 1 →
      |holderWeight 0 x * ((∂[k] fun y ↦ rescaledVelocity c Ψ y l) x -
          (∂[k] fun y ↦ P.velocity y l) x) -
        holderWeight 0 z * ((∂[k] fun y ↦ rescaledVelocity c Ψ y l) z -
          (∂[k] fun y ↦ P.velocity y l) z)| ≤ ε * ‖x - z‖ ^ (1 / 2 : ℝ) :=
    fun k l x hx z hz hx1 hz1 hxR hzR ↦
      (h.holder x hx z hz (by linarith) (by linarith)).far hx1 hz1 k l
  have hnear : ∀ k l : Fin 2, ∀ x ∈ quadrant, ∀ z ∈ quadrant, ‖x‖ ≤ 2 → ‖z‖ ≤ 2 →
      |((∂[k] fun y ↦ rescaledVelocity c Ψ y l) x - (∂[k] fun y ↦ P.velocity y l) x) -
        ((∂[k] fun y ↦ rescaledVelocity c Ψ y l) z - (∂[k] fun y ↦ P.velocity y l) z)| ≤
        ε * ‖x - z‖ ^ (1 / 2 : ℝ) :=
    fun k l x hx z hz hx2 hz2 ↦
      (h.holder x hx z hz (by linarith) (by linarith)).near hx2 hz2 k l
  -- the six terms
  -- the transport terms `δū₀ ∂₀W_η` and `δū₁ ∂₁W_η`
  have hA1 := isComponentBounded_far_smoothTerm (ν := ν) hν2 1 hBζ hη hη0
    (v := fun y ↦ rescaledVelocity c Ψ y 0 - planarStreamVelocity P.streamFunction y 0)
    (g := fun y ↦ radialCutoff R y * (∂[0] (W.component 1)) y) (V₀ := 2 * ε) (G := G)
    (p := 1) (a := -2) (R := 2 * R) (by positivity) hG (by norm_num) le_rfl
    (hpa _ (by norm_num)) (fun x hx hxR ↦ (h.hasPointBounds_velocity hP hx (by linarith) 0).1)
    (fun x hx ↦ (hpb 1 x hx).2 0) (fun x hx ↦ radialCutoff_mul_eventuallyEq_zero hR0 hx)
    (fun x hx _ _ hxR ↦ Or.inl (by
      have := (h.hasPointBounds_velocity hP hx (by linarith) 0).2
      rw [sub_self, Real.rpow_zero, mul_one]; nlinarith [hx.1]))
  have hA2 := isComponentBounded_far_smoothTerm (ν := ν) hν2 1 hBζ hη hη0
    (v := fun y ↦ rescaledVelocity c Ψ y 1 - planarStreamVelocity P.streamFunction y 1)
    (g := fun y ↦ radialCutoff R y * (∂[1] (W.component 1)) y) (V₀ := 2 * ε) (G := G)
    (p := 1) (a := -2) (R := 2 * R) (by positivity) hG (by norm_num) le_rfl
    (hpa _ (by norm_num)) (fun x hx hxR ↦ (h.hasPointBounds_velocity hP hx (by linarith) 1).1)
    (fun x hx ↦ (hpb 1 x hx).2 1) (fun x hx ↦ radialCutoff_mul_eventuallyEq_zero hR0 hx)
    (fun x hx _ _ _ ↦ Or.inr (hW.foot_eq_zero 1 hx).2)
  -- `W_η`, for the term `2 d W_η`
  have hA3 := isComponentBounded_far_smoothTerm (ν := ν) hν2 1 hBζ hη hη0
    (v := fun _ ↦ 1) (g := fun y ↦ radialCutoff R y * W.component 1 y) (V₀ := 1) (G := G)
    (p := 0) (a := -2) (R := 2 * R) zero_le_one hG le_rfl le_rfl (hpa _ (by norm_num))
    (fun x _ _ ↦ (PDE.HasPointBounds.const (x := x) (1 : ℝ)).mono (by simp) (by positivity))
    (fun x hx ↦ (hpb 1 x hx).1) (fun x hx ↦ radialCutoff_mul_eventuallyEq_zero hR0 hx)
    (fun x hx _ _ _ ↦ Or.inr (hW.foot_eq_zero 1 hx).1)
  -- `∂ₓδū₀ W_η` and `∂ₓδū₁ W_ξ`: a derivative of the velocity difference, which is only Hölder
  have hA4 := isComponentBounded_far_roughTerm (ν := ν) hν2 1 hBζ hη hη0
    (D := fun y ↦ (∂[0] fun z ↦ rescaledVelocity c Ψ z 0) y -
      (∂[0] fun z ↦ P.velocity z 0) y)
    (g := fun y ↦ radialCutoff R y * W.component 1 y) (ε := ε) (G := G) (a := -2)
    (R := 2 * R) hε hG le_rfl (by norm_num) (hD 0 0) (hfar 0 0)
    (hnear 0 0) (fun x hx ↦ (hpb 1 x hx).1)
    (fun x hx ↦ (radialCutoff_mul_eventuallyEq_zero hR0 hx).self_of_nhds)
    (fun x hx _ _ _ ↦ Or.inr (hW.foot_eq_zero 1 hx).1)
  have hA5 := isComponentBounded_far_roughTerm (ν := ν) hν2 1 hBζ hη hη0
    (D := fun y ↦ (∂[0] fun z ↦ rescaledVelocity c Ψ z 1) y -
      (∂[0] fun z ↦ P.velocity z 1) y)
    (g := fun y ↦ radialCutoff R y * W.component 2 y) (ε := ε) (G := G) (a := -2)
    (R := 2 * R) hε hG le_rfl (by norm_num) (hD 0 1) (hfar 0 1)
    (hnear 0 1) (fun x hx ↦ (hpb 2 x hx).1)
    (fun x hx ↦ (radialCutoff_mul_eventuallyEq_zero hR0 hx).self_of_nhds)
    (fun x hx _ _ _ ↦ Or.inr (hW.foot_eq_zero 2 hx).1)
  -- the range `f_{χ,1}`, for the jet correction `d D²₁W(0) f_{χ,1}`
  have hA6 := isComponentBounded_far_smoothTerm (ν := ν) hν2 1 hBζ hη hη0
    (v := fun _ ↦ 1) (g := (nonlinearRange 1).component 1) (V₀ := 1) (G := CF) (p := 0)
    (a := -(2 / 3)) (R := 15) zero_le_one hCF le_rfl (by norm_num) (hpa _ (by norm_num))
    (fun x _ _ ↦ (PDE.HasPointBounds.const (x := x) (1 : ℝ)).mono (by simp) (by positivity))
    (fun x _ ↦ ((hF 1).1 x).mono le_rfl (by norm_num))
    (fun x hx ↦ (hF 1).2.1 x hx)
    (fun x hx _ _ _ ↦ Or.inr ((hF 1).2.2 _ (by simp)))
  -- the constants
  set d := rescaledStrain c Ψ - strainAtOrigin P.vorticity with hd
  have hdε : |2 * d| ≤ 256 * (1 + M) * ε := by
    have := h.rate; rw [profileVorticityRate_sub_eq hP] at this
    rw [abs_mul, abs_two]; nlinarith
  have hjε : |d * W.originJet 1| ≤ 256 * (1 + M) * ε := by
    have := h.rate; rw [profileVorticityRate_sub_eq hP] at this
    rw [abs_mul]; nlinarith [abs_nonneg d, abs_nonneg (W.originJet 1), hjet 1]
  have hGp : G ≤ G + CF := by linarith
  have hCFp : CF ≤ G + CF := by linarith
  have k1 := hA1.mono (smooth_le_farTermsConstant hBζ hGm hM hε (hGi 1) (by positivity)
    hεle hG hGp)
  have k2 := hA2.mono (smooth_le_farTermsConstant hBζ hGm hM hε (hGi 1) (by positivity)
    hεle hG hGp)
  have k3 : IsComponentBounded ν 1 _ (T * ε) := (hA3.const_mul (2 * d)).mono (by
    rw [show |2 * d| * ((48 + 576 * holderGapBound 1) * (8 * (2 + Bζ) * 1 * G)) =
      (48 + 576 * holderGapBound 1) * (8 * (2 + Bζ) * |2 * d| * G) by ring]
    exact smooth_le_farTermsConstant hBζ hGm hM hε (hGi 1) (abs_nonneg _) hdε hG hGp)
  have k4 := hA4.mono (rough_le_farTermsConstant hBζ hGm hM hε (hGi 1) hG hGp)
  have k5 := hA5.mono (rough_le_farTermsConstant hBζ hGm hM hε (hGi 1) hG hGp)
  have k6 : IsComponentBounded ν 1 _ (T * ε) := (hA6.const_mul (d * W.originJet 1)).mono (by
    rw [show |d * W.originJet 1| * ((48 + 576 * holderGapBound 1) * (8 * (2 + Bζ) * 1 * CF)) =
      (48 + 576 * holderGapBound 1) * (8 * (2 + Bζ) * |d * W.originJet 1| * CF) by ring]
    exact smooth_le_farTermsConstant hBζ hGm hM hε (hGi 1) (abs_nonneg _) hjε hCF hCFp)
  -- the sum of the six terms is `(1 - ζ) L_η` on the quadrant, where `κ Wⱼ = Wⱼ`
  have hsum := (((((k1.add k2).neg.add k3).sub k4).sub k5).sub k6)
  refine (hsum.congr fun x hx ↦ ?_).mono (by linarith)
  obtain ⟨e0, e0d⟩ := hW.radialCutoff_mul_eq hR0 hx 1
  obtain ⟨e1, -⟩ := hW.radialCutoff_mul_eq hR0 hx 2
  have v1 := hP.velocityDeriv_eq_partialDeriv hx.2
  beta_reduce
  rw [e0, e0d 0, e0d 1, e1, correctedLocalDifference_component]
  simp only [PerturbationState.component_one, PerturbationState.component_two, localDifference,
    (v1 0 0).1, (v1 0 1).1,
    PDE.advectiveDerivative, fderiv_apply_eq_sum_partialDeriv_mul, Fin.sum_univ_two,
    PiLp.sub_apply, P.velocity_eqOn hx.2, profileVorticityRate_sub_eq hP, hd]
  ring

/-- **The `ξ` component of the far part**: `(1 - ζ) L_ξ` is `K ε`-bounded in `X₃`
under the profile velocity comparisons with the error `ε`, for a state with far bounds `(R, M)`,
jets at most `M`, `ν ≥ 16` and `R ≤ ν`. It is one of the three components of
`exists_isComponentBounded_correctedLocalFar`. Proof: on the quadrant
`L_ξ = -δū·∇W_ξ + 2 d W_ξ - ∂ᵧδū₁ W_ξ - ∂ᵧδū₀ W_η - d D²₂W(0) f_{χ,2}`, where the planar profile
velocity is divergence free; the two products with a derivative of `δū` are bounded by
`isComponentBounded_far_roughTerm`, the four others by `isComponentBounded_far_smoothTerm`. -/
theorem exists_isComponentBounded_correctedLocalFar_xi (hP : P.Spec) {R M : ℝ} (hR : 1 ≤ R)
    (hM : 0 ≤ M) :
    ∃ K, 0 ≤ K ∧ ∀ ⦃ν c ε : ℝ⦄ ⦃Ψ : ℝ^2 → ℝ⦄ ⦃W : PerturbationState⦄, 16 ≤ ν → R ≤ ν →
      IsProfileVelocityComparison P ν c ε Ψ → W.HasFarBounds R M →
      (∀ j, |W.originJet j| ≤ M) →
      IsComponentBounded ν 2 (fun x ↦ (1 - radialCutoff (1 / 2) x) *
        (correctedLocalDifference P c Ψ W).component 2 x) (K * ε) := by
  obtain ⟨Bζ, Bκ, CF, Gm, hBζ, hBκ, hCF, hGm, hη, hη0, hκ, hF, hGi⟩ := exists_farTermsConstants
  set G := M * (1 + Bκ) * (1 + 2 * R) ^ 3 with hGdef
  have hG : 0 ≤ G := by positivity
  set T := farTermsConstant Gm Bζ (G + CF) M with hT
  have hT0 : 0 ≤ T := by rw [hT]; unfold farTermsConstant; positivity
  refine ⟨6 * T, by positivity, fun ν c ε Ψ W hν hRν h hW hjet ↦ ?_⟩
  have hR0 : 0 < R := by linarith
  have hν2 : 2 ≤ ν := by linarith
  have hε := h.error_nonneg
  have hTε : 0 ≤ T * ε := mul_nonneg hT0 hε
  have hκ' := hκ R hR
  have hpb := fun j (x : ℝ^2) (hx : x ∈ upperHalfPlane) ↦ hW.hasPointBounds hR hM hκ' j hx
  have hpa : ∀ a : ℝ, a ≤ -(2 / 3) → a ≤ -envelopeExponent 2 := fun a ha ↦ by
    norm_num [envelopeExponent, growExponent]; linarith
  have hεle : 2 * ε ≤ 256 * (1 + M) * ε := by nlinarith
  -- the gradient of the velocity difference
  have hD : ∀ k l : Fin 2, ∀ x ∈ quadrant, ‖x‖ ≤ 2 * R + 1 →
      |(∂[k] fun z ↦ rescaledVelocity c Ψ z l) x - (∂[k] fun z ↦ P.velocity z l) x| ≤ ε :=
    fun k l x hx hxR ↦ (h.close x hx (by linarith)).partialDeriv k l
  have hfar : ∀ k l : Fin 2, ∀ x ∈ quadrant, ∀ z ∈ quadrant, 1 ≤ ‖x‖ → 1 ≤ ‖z‖ →
      ‖x‖ ≤ 2 * R + 1 → ‖z‖ ≤ 2 * R + 1 →
      |holderWeight 0 x * ((∂[k] fun y ↦ rescaledVelocity c Ψ y l) x -
          (∂[k] fun y ↦ P.velocity y l) x) -
        holderWeight 0 z * ((∂[k] fun y ↦ rescaledVelocity c Ψ y l) z -
          (∂[k] fun y ↦ P.velocity y l) z)| ≤ ε * ‖x - z‖ ^ (1 / 2 : ℝ) :=
    fun k l x hx z hz hx1 hz1 hxR hzR ↦
      (h.holder x hx z hz (by linarith) (by linarith)).far hx1 hz1 k l
  have hnear : ∀ k l : Fin 2, ∀ x ∈ quadrant, ∀ z ∈ quadrant, ‖x‖ ≤ 2 → ‖z‖ ≤ 2 →
      |((∂[k] fun y ↦ rescaledVelocity c Ψ y l) x - (∂[k] fun y ↦ P.velocity y l) x) -
        ((∂[k] fun y ↦ rescaledVelocity c Ψ y l) z - (∂[k] fun y ↦ P.velocity y l) z)| ≤
        ε * ‖x - z‖ ^ (1 / 2 : ℝ) :=
    fun k l x hx z hz hx2 hz2 ↦
      (h.holder x hx z hz (by linarith) (by linarith)).near hx2 hz2 k l
  -- the six terms
  -- the transport terms `δū₀ ∂₀W_ξ` and `δū₁ ∂₁W_ξ`
  have hA1 := isComponentBounded_far_smoothTerm (ν := ν) hν2 2 hBζ hη hη0
    (v := fun y ↦ rescaledVelocity c Ψ y 0 - planarStreamVelocity P.streamFunction y 0)
    (g := fun y ↦ radialCutoff R y * (∂[0] (W.component 2)) y) (V₀ := 2 * ε) (G := G)
    (p := 1) (a := -2) (R := 2 * R) (by positivity) hG (by norm_num) le_rfl
    (hpa _ (by norm_num)) (fun x hx hxR ↦ (h.hasPointBounds_velocity hP hx (by linarith) 0).1)
    (fun x hx ↦ (hpb 2 x hx).2 0) (fun x hx ↦ radialCutoff_mul_eventuallyEq_zero hR0 hx)
    (fun x hx _ _ hxR ↦ Or.inl (by
      have := (h.hasPointBounds_velocity hP hx (by linarith) 0).2
      rw [sub_self, Real.rpow_zero, mul_one]; nlinarith [hx.1]))
  have hA2 := isComponentBounded_far_smoothTerm (ν := ν) hν2 2 hBζ hη hη0
    (v := fun y ↦ rescaledVelocity c Ψ y 1 - planarStreamVelocity P.streamFunction y 1)
    (g := fun y ↦ radialCutoff R y * (∂[1] (W.component 2)) y) (V₀ := 2 * ε) (G := G)
    (p := 1) (a := -2) (R := 2 * R) (by positivity) hG (by norm_num) le_rfl
    (hpa _ (by norm_num)) (fun x hx hxR ↦ (h.hasPointBounds_velocity hP hx (by linarith) 1).1)
    (fun x hx ↦ (hpb 2 x hx).2 1) (fun x hx ↦ radialCutoff_mul_eventuallyEq_zero hR0 hx)
    (fun x hx _ _ _ ↦ Or.inr (hW.foot_eq_zero 2 hx).2)
  -- `W_ξ`, for the term `2 d W_ξ`
  have hA3 := isComponentBounded_far_smoothTerm (ν := ν) hν2 2 hBζ hη hη0
    (v := fun _ ↦ 1) (g := fun y ↦ radialCutoff R y * W.component 2 y) (V₀ := 1) (G := G)
    (p := 0) (a := -2) (R := 2 * R) zero_le_one hG le_rfl le_rfl (hpa _ (by norm_num))
    (fun x _ _ ↦ (PDE.HasPointBounds.const (x := x) (1 : ℝ)).mono (by simp) (by positivity))
    (fun x hx ↦ (hpb 2 x hx).1) (fun x hx ↦ radialCutoff_mul_eventuallyEq_zero hR0 hx)
    (fun x hx _ _ _ ↦ Or.inr (hW.foot_eq_zero 2 hx).1)
  -- `∂ᵧδū₁ W_ξ` and `∂ᵧδū₀ W_η`: a derivative of the velocity difference, which is only Hölder
  have hA4 := isComponentBounded_far_roughTerm (ν := ν) hν2 2 hBζ hη hη0
    (D := fun y ↦ (∂[1] fun z ↦ rescaledVelocity c Ψ z 1) y -
      (∂[1] fun z ↦ P.velocity z 1) y)
    (g := fun y ↦ radialCutoff R y * W.component 2 y) (ε := ε) (G := G) (a := -2)
    (R := 2 * R) hε hG le_rfl (by norm_num) (hD 1 1) (hfar 1 1)
    (hnear 1 1) (fun x hx ↦ (hpb 2 x hx).1)
    (fun x hx ↦ (radialCutoff_mul_eventuallyEq_zero hR0 hx).self_of_nhds)
    (fun x hx _ _ _ ↦ Or.inr (hW.foot_eq_zero 2 hx).1)
  have hA5 := isComponentBounded_far_roughTerm (ν := ν) hν2 2 hBζ hη hη0
    (D := fun y ↦ (∂[1] fun z ↦ rescaledVelocity c Ψ z 0) y -
      (∂[1] fun z ↦ P.velocity z 0) y)
    (g := fun y ↦ radialCutoff R y * W.component 1 y) (ε := ε) (G := G) (a := -2)
    (R := 2 * R) hε hG le_rfl (by norm_num) (hD 1 0) (hfar 1 0)
    (hnear 1 0) (fun x hx ↦ (hpb 1 x hx).1)
    (fun x hx ↦ (radialCutoff_mul_eventuallyEq_zero hR0 hx).self_of_nhds)
    (fun x hx _ _ _ ↦ Or.inr (hW.foot_eq_zero 1 hx).1)
  -- the range `f_{χ,2}`, for the jet correction `d D²₂W(0) f_{χ,2}`
  have hA6 := isComponentBounded_far_smoothTerm (ν := ν) hν2 2 hBζ hη hη0
    (v := fun _ ↦ 1) (g := (nonlinearRange 2).component 2) (V₀ := 1) (G := CF) (p := 0)
    (a := -(2 / 3)) (R := 15) zero_le_one hCF le_rfl (by norm_num) (hpa _ (by norm_num))
    (fun x _ _ ↦ (PDE.HasPointBounds.const (x := x) (1 : ℝ)).mono (by simp) (by positivity))
    (fun x _ ↦ ((hF 2).1 x).mono le_rfl (by norm_num))
    (fun x hx ↦ (hF 2).2.1 x hx)
    (fun x hx _ _ _ ↦ Or.inr ((hF 2).2.2 _ (by simp)))
  -- the constants
  set d := rescaledStrain c Ψ - strainAtOrigin P.vorticity with hd
  have hdε : |2 * d| ≤ 256 * (1 + M) * ε := by
    have := h.rate; rw [profileVorticityRate_sub_eq hP] at this
    rw [abs_mul, abs_two]; nlinarith
  have hjε : |d * W.originJet 2| ≤ 256 * (1 + M) * ε := by
    have := h.rate; rw [profileVorticityRate_sub_eq hP] at this
    rw [abs_mul]; nlinarith [abs_nonneg d, abs_nonneg (W.originJet 2), hjet 2]
  have hGp : G ≤ G + CF := by linarith
  have hCFp : CF ≤ G + CF := by linarith
  have k1 := hA1.mono (smooth_le_farTermsConstant hBζ hGm hM hε (hGi 2) (by positivity)
    hεle hG hGp)
  have k2 := hA2.mono (smooth_le_farTermsConstant hBζ hGm hM hε (hGi 2) (by positivity)
    hεle hG hGp)
  have k3 : IsComponentBounded ν 2 _ (T * ε) := (hA3.const_mul (2 * d)).mono (by
    rw [show |2 * d| * ((48 + 576 * holderGapBound 2) * (8 * (2 + Bζ) * 1 * G)) =
      (48 + 576 * holderGapBound 2) * (8 * (2 + Bζ) * |2 * d| * G) by ring]
    exact smooth_le_farTermsConstant hBζ hGm hM hε (hGi 2) (abs_nonneg _) hdε hG hGp)
  have k4 := hA4.mono (rough_le_farTermsConstant hBζ hGm hM hε (hGi 2) hG hGp)
  have k5 := hA5.mono (rough_le_farTermsConstant hBζ hGm hM hε (hGi 2) hG hGp)
  have k6 : IsComponentBounded ν 2 _ (T * ε) := (hA6.const_mul (d * W.originJet 2)).mono (by
    rw [show |d * W.originJet 2| * ((48 + 576 * holderGapBound 2) * (8 * (2 + Bζ) * 1 * CF)) =
      (48 + 576 * holderGapBound 2) * (8 * (2 + Bζ) * |d * W.originJet 2| * CF) by ring]
    exact smooth_le_farTermsConstant hBζ hGm hM hε (hGi 2) (abs_nonneg _) hjε hCF hCFp)
  -- the sum of the six terms is `(1 - ζ) L_ξ` on the quadrant, where `κ Wⱼ = Wⱼ`
  have hsum := (((((k1.add k2).neg.add k3).sub k4).sub k5).sub k6)
  refine (hsum.congr fun x hx ↦ ?_).mono (by linarith)
  obtain ⟨e0, e0d⟩ := hW.radialCutoff_mul_eq hR0 hx 2
  obtain ⟨e1, -⟩ := hW.radialCutoff_mul_eq hR0 hx 1
  have v1 := hP.velocityDeriv_eq_partialDeriv hx.2
  beta_reduce
  rw [e0, e0d 0, e0d 1, e1, correctedLocalDifference_component]
  have e00 : P.velocityDeriv 0 0 x = -(∂[1] fun y ↦ P.velocity y 1) x := by
    linarith [(v1 0 0).2]
  simp only [PerturbationState.component_one, PerturbationState.component_two, localDifference,
    e00, (v1 1 0).1,
    PDE.advectiveDerivative, fderiv_apply_eq_sum_partialDeriv_mul, Fin.sum_univ_two,
    PiLp.sub_apply, P.velocity_eqOn hx.2, profileVorticityRate_sub_eq hP, hd]
  ring

end FarComponents


/-! ### The far part -/

section FarPart

variable {P : FrozenProfile}

/-- **The far part of the corrected local part**: for a state with far bounds `(R, M)` and jets
at most `M`, under the profile velocity comparisons with the error `ε`, `ν ≥ 16` and `R ≤ ν`, the
far part `(1 - ζ) Lᵢ`, `ζ = radialCutoff (1/2)`, of every component of the corrected local part
is `K ε`-bounded in `Xᵢ`, with `K` depending on `R` and `M`. This is the general form of the far
estimate: `SplitHistory.exists_isComponentBounded_finiteRankLocalFar` applies it to `Ŵ₂` and the
stream of the truncated profile. Proof: the three components
(`exists_isComponentBounded_correctedLocalFar_omega`,
`exists_isComponentBounded_correctedLocalFar_eta`,
`exists_isComponentBounded_correctedLocalFar_xi`), with the sum of their constants. -/
theorem exists_isComponentBounded_correctedLocalFar (hP : P.Spec) {R M : ℝ} (hR : 1 ≤ R)
    (hM : 0 ≤ M) :
    ∃ K, 0 ≤ K ∧ ∀ ⦃ν c ε : ℝ⦄ ⦃Ψ : ℝ^2 → ℝ⦄ ⦃W : PerturbationState⦄, 16 ≤ ν → R ≤ ν →
      IsProfileVelocityComparison P ν c ε Ψ → W.HasFarBounds R M →
      (∀ j, |W.originJet j| ≤ M) → ∀ i,
      IsComponentBounded ν i (fun x ↦ (1 - radialCutoff (1 / 2) x) *
        (correctedLocalDifference P c Ψ W).component i x) (K * ε) := by
  obtain ⟨K₀, hK₀, h₀⟩ := exists_isComponentBounded_correctedLocalFar_omega hP hR hM
  obtain ⟨K₁, hK₁, h₁⟩ := exists_isComponentBounded_correctedLocalFar_eta hP hR hM
  obtain ⟨K₂, hK₂, h₂⟩ := exists_isComponentBounded_correctedLocalFar_xi hP hR hM
  refine ⟨K₀ + K₁ + K₂, by positivity, fun ν c ε Ψ W hν hRν h hW hjet i ↦ ?_⟩
  have hε := h.error_nonneg
  fin_cases i
  · exact (h₀ hν hRν h hW hjet).mono (by nlinarith)
  · exact (h₁ hν hRν h hW hjet).mono (by nlinarith)
  · exact (h₂ hν hRν h hW hjet).mono (by nlinarith)

end FarPart

/-! ### The corrected local part on the finite-rank part -/

section Bootstrap

variable {P : FrozenProfile} {D : FiniteRankData} {χ : ℝ → ℝ} {ν₂ : ℝ}

variable {B : Budgets D}

/-- **The far bounds of the finite-rank part**: under the bootstrap premise, uniformly, the jets of
`Ŵ₂` are at most `M` and `Ŵ₂` has the far bounds `(finiteRankRadius B, M)`
(`exists_finiteRankPart_iteratedFDeriv_le`, the support of the modes and the axis values of
`exists_hasNearBounds_finiteRankPart`). From `P.Spec` and the certificate bundle there are
`M ≥ 0` and `ν₁ ≥ 1` such that this holds for `ν ≥ ν₁`, `δ ≤ ν₁⁻¹` and every time of the bootstrap
premise. It is what the far part of the corrected local part needs from `Ŵ₂`: the radius does
not depend on `ν`, and `M` does not depend on the history or the time. Proof: the derivatives of
`Ŵ₂` up to order two are bounded on the closed upper half-plane by its uniform `C⁴` bound; a
Duhamel sum of the modes vanishes there beyond the box of the modes; the jets and the axis values
come with the near bounds. -/
theorem SplitHistory.exists_hasFarBounds_finiteRankPart (hP : P.Spec) (C : Certificates P D B) :
    ∃ M ν₁, 0 ≤ M ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t →
        (∀ j, |(S.finiteRankPart P D χ ν t).originJet j| ≤ M) ∧
        (S.finiteRankPart P D χ ν t).HasFarBounds (finiteRankRadius B) M := by
  obtain ⟨K₄, ν₄, hK₄, hν₄, hreg⟩ := SplitHistory.exists_finiteRankPart_iteratedFDeriv_le
    (χ := χ) (ν₂ := ν₂) hP C (le_refl 1)
  obtain ⟨KW, νW, hKW, hνW, hW⟩ :=
    SplitHistory.exists_hasNearBounds_finiteRankPart (χ := χ) (ν₂ := ν₂) hP C
  refine ⟨K₄ + KW, max ν₄ νW, by positivity, le_max_of_le_right hνW,
    fun ν hν δ hδ S t ht ↦ ?_⟩
  have hν4 : ν₄ ≤ ν := (le_max_left _ _).trans hν
  have hνW' : νW ≤ ν := (le_max_right _ _).trans hν
  have hδ4 : δ ≤ ν₄⁻¹ := hδ.trans (inv_anti₀ (by linarith) (le_max_left _ _))
  have hδW : δ ≤ νW⁻¹ := hδ.trans (inv_anti₀ (by linarith) (le_max_right _ _))
  have hS := ht.history.toIsSupportedHistory
  -- the coefficients of the nonlinear modes are below their bounds on `[0, t)`
  have hmode : ∀ s ∈ Ico 0 t, ∀ k, |S.nonlinearCoefficient P χ ν k s| < nonlinearModeBound k := by
    intro s hs k
    refine (ht.nonlinear_lt s (Ico_subset_Icc_self hs) k).trans_le ?_
    have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
    have h := mul_le_mul_of_nonneg_right (C.scalar.nonlinearMode_le k) hE0
    simpa [nonlinearModeBound] using h
  -- the uniform `C⁴` bounds of `Ŵ₂`, then its jets and axis values
  have hbd := fun j ↦ hreg ν hν4 δ hδ4 S hS t ht.mem ht.energy_lt hmode j
  obtain ⟨hjet, hN⟩ := hW ν hνW' δ hδW S t ht
  refine ⟨fun j ↦ (hjet j).trans (by linarith), ⟨fun j ↦ (hbd j).1.of_le (by norm_num),
    fun j x hx ↦ ⟨?_, ?_, fun k ↦ ?_⟩, fun j x hx hxR ↦ ?_,
    fun j x hx0 hx1 ↦ ⟨(hN.axis j x hx0 hx1).1, (hN.axis j x hx0 hx1).2.1⟩⟩⟩
  -- the value, the gradient and the gradients of the first derivatives
  · have h0 := (hbd j).2.1 0 (by norm_num) x hx
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
    linarith
  · have h1 := (hbd j).2.1 1 (by norm_num) x hx
    rw [norm_iteratedFDeriv_one] at h1
    linarith
  · have h2 := norm_iteratedFDeriv_partialDeriv_le_of_contDiffAt (m := 1)
      (((hbd j).1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).contDiffAt (x := x)) k
    rw [norm_iteratedFDeriv_one] at h2
    linarith [(hbd j).2.1 2 (by norm_num) x hx]
  -- the support: beyond `finiteRankRadius B` a point is beyond the box of the modes
  · exact C.duhamelSum_component_eq_zero_of_lt_norm ht.mem.1 j hx
      (lt_of_le_of_lt (le_max_left _ _) hxR)

/-- **The far part of the corrected local part on `Ŵ₂`** at bootstrap times (Part I,
Section 6.4.9): for `γ ≤ 1/32`, uniformly, the far part `(1 - ζ) Lᵢ`, `ζ = radialCutoff (1/2)`,
of every component of the corrected local part on the finite-rank part is `K (δ + ν^{-γ})`-bounded
in `Xᵢ`. From `P.Spec` and the certificate bundle there are `K ≥ 0` and `ν₁ ≥ 1` such that this
holds for `ν ≥ ν₁`, `δ ≤ ν₁⁻¹` and every time of the bootstrap premise, with the stream of the
truncated profile. With the near part it gives the bound of the corrected local part. Proof:
`exists_isComponentBounded_correctedLocalFar` with the far bounds of `Ŵ₂`, whose radius
`finiteRankRadius B` is at most `ν` for `ν ≥ ν₁`, and with the profile velocity comparisons of
error `K (δ + ν^{-γ})` (`SplitHistory.exists_isProfileVelocityComparison`). -/
theorem SplitHistory.exists_isComponentBounded_finiteRankLocalFar (hP : P.Spec)
    (C : Certificates P D B) {γ : ℝ} (hγ : γ ≤ 1 / 32) :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ i,
        IsComponentBounded ν i (fun x ↦ (1 - radialCutoff (1 / 2) x) *
          (correctedLocalDifference P (S.scale t) (S.profileStream t)
            (S.finiteRankPart P D χ ν t)).component i x) (K * (δ + ν ^ (-γ))) := by
  obtain ⟨M, νM, hM, hνM, hFB⟩ :=
    SplitHistory.exists_hasFarBounds_finiteRankPart (χ := χ) (ν₂ := ν₂) hP C
  obtain ⟨Kc, νc, hKc, hνc, hcmp⟩ :=
    SplitHistory.exists_isProfileVelocityComparison (D := D) (χ := χ) (ν₂ := ν₂) hP B hγ
  have hR : (1 : ℝ) ≤ finiteRankRadius B :=
    (by norm_num : (1 : ℝ) ≤ 20).trans (le_max_right _ _)
  obtain ⟨Kf, hKf, hfar⟩ := exists_isComponentBounded_correctedLocalFar hP hR hM
  set ν₁ := max (max νM νc) (max 16 (finiteRankRadius B)) with hν₁
  have hν₁M : νM ≤ ν₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hν₁c : νc ≤ ν₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hν₁16 : (16 : ℝ) ≤ ν₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hν₁R : finiteRankRadius B ≤ ν₁ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Kf * Kc, ν₁, by positivity, by linarith, fun ν hν δ hδ S t ht i ↦ ?_⟩
  have hδν : ∀ ν', 0 < ν' → ν' ≤ ν₁ → δ ≤ ν'⁻¹ := fun ν' h0 h ↦ hδ.trans (inv_anti₀ h0 h)
  have h := hcmp ν (hν₁c.trans hν) δ (hδν νc (by linarith) hν₁c) S t ht.isComparisonTime
  obtain ⟨hjet, hW⟩ := hFB ν (hν₁M.trans hν) δ (hδν νM (by linarith) hν₁M) S t ht
  exact (hfar (by linarith) (hν₁R.trans hν) h hW hjet i).mono (le_of_eq (by ring))

/-- **The corrected local part on `Ŵ₂`** (Part I, Section 6.4.9; the field `localPart` of
`FiniteRankDifferenceBounds`): for `γ ≤ 1/32`, uniformly at bootstrap times, every component of
the corrected local part on the finite-rank part is `K (δ + ν^{-γ})`-bounded in `Xᵢ`: the near
part `exists_isComponentBounded_finiteRankLocalNear` plus the far part
`exists_isComponentBounded_finiteRankLocalFar`. From `P.Spec` and the certificate bundle there
are `K ≥ 0` and `ν₁ ≥ 1` such that this holds for `ν ≥ ν₁`, `δ ≤ ν₁⁻¹` and every time of the
bootstrap premise. `exists_finiteRankComparison` (`FiniteRankEstimate.lean`) uses it, with the
bound of the corrected nonlocal part, for the field `finiteRank` of `InnerComparisons`. Proof:
`Lᵢ = ζ Lᵢ + (1 - ζ) Lᵢ` and the triangle inequality in `Xᵢ`, with the sum of the two constants
and the larger threshold. -/
theorem SplitHistory.exists_isComponentBounded_correctedLocalDifference (hP : P.Spec)
    (C : Certificates P D B) {γ : ℝ} (hγ : γ ≤ 1 / 32) :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ i,
        IsComponentBounded ν i
          ((correctedLocalDifference P (S.scale t) (S.profileStream t)
            (S.finiteRankPart P D χ ν t)).component i) (K * (δ + ν ^ (-γ))) := by
  obtain ⟨Kn, νn, hKn, hνn, hnear⟩ :=
    SplitHistory.exists_isComponentBounded_finiteRankLocalNear (χ := χ) (ν₂ := ν₂) hP C hγ
  obtain ⟨Kf, νf, hKf, hνf, hfar⟩ :=
    SplitHistory.exists_isComponentBounded_finiteRankLocalFar (χ := χ) (ν₂ := ν₂) hP C hγ
  refine ⟨Kn + Kf, max νn νf, by positivity, le_max_of_le_left hνn, fun ν hν δ hδ S t ht i ↦ ?_⟩
  have hνn' : νn ≤ ν := (le_max_left _ _).trans hν
  have hνf' : νf ≤ ν := (le_max_right _ _).trans hν
  have hδn : δ ≤ νn⁻¹ := hδ.trans (inv_anti₀ (by linarith) (le_max_left _ _))
  have hδf : δ ≤ νf⁻¹ := hδ.trans (inv_anti₀ (by linarith) (le_max_right _ _))
  have hsum := (hnear ν hνn' δ hδn S t ht i).add (hfar ν hνf' δ hδf S t ht i)
  refine (hsum.congr fun x _ ↦ by ring).mono (le_of_eq (by ring))

end Bootstrap

end Euler.BoundaryBlowup
