/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.SplitHistory
public import EulerBlowup.Boundary.Velocity.RescaledVelocity
public import EulerBlowup.Boundary.Velocity.SourceBounds
public import PDE.Fluid.Incompressible.StreamFunction
public import PDE.Hyperbolic.Transport.Bootstrap
public import BoussinesqBlowup.Boundary.Interfaces.Bundle
public import EulerBlowup.Boundary.Stability.FiniteRankBounds
public import EulerBlowup.Boundary.Velocity.RescaledVelocityHolderComparison
public import EulerBlowup.Boundary.Stability.StrainScalars

/-!
# The comparisons of the inner estimates of 3D Euler with the Boussinesq estimates

## Motivation

The equations of `W₁` for 3D Euler are the Boussinesq equations with every term changed a
little. Which differences must be small, in which norms, and under which assumptions on the
solution, for the Boussinesq energy estimate to carry over? This module states them as one
structure and proves those that follow directly from the velocity estimates (step 4 of the Euler
outline, Part I, Sections 6.4.4-6.4.9; questions `bb-steps` and `bb-euler`).

## The idea

Chen and Hou, Part I, Sections 6.4.4-6.4.9, prove the inner energy estimates of 3D Euler by
comparing every term of the equations of `W₁` with the corresponding Boussinesq term: the
differences are small in the norms of the energy `E_{4,m}`, with the factors `C_l S < δ`
(Assumption 1') and `ν^{-γ}`. The comparisons are the fields of `InnerComparisons`; they are the
analytic input of the inner components of the bootstrap (`BootstrapEstimates.inner`).

The Boussinesq profile is a numerical approximation, not a steady state: its residual
`F̄_2D = P.residual` is a forcing of the perturbation equation, bounded by the budgets of the
bundle, and the planar Poisson error `ū - ū^N` stays inside the Boussinesq terms. The
comparisons bound only the Euler terms minus the Boussinesq terms.

The norms:

* `IsComponentBounded ν i f K`: `f` is bounded by `K` in the norm `Xᵢ` of Part I (6.76): the
  weighted sup norms with `φᵢ`, `φ_{g,i}` (with `φ_{3,m}`, `φ_{g,3,m}` of (6.74) for `ξ`) and the
  weighted Hölder seminorm with `ψᵢ` and the gap weight `gᵢ`, on the open quadrant.
* `IsVelocityClose u w ε x`: two velocity fields are `ε`-close at `x` relative to the distances
  to the axes, `|u₀ - w₀| ≤ ε x₀`, `|u₁ - w₁| ≤ ε x₁`, and in all first derivatives;
  `IsVelocityHolderClose u w ε x z`: the first derivatives of `u - w` are `ε`-close at `x` and
  `z` relative to `|x - z|^{1/2}`, weighted by `ψ₁` for `|x|, |z| ≥ 1` (the form (6.62b)) and
  unweighted for `|x|, |z| ≤ 2`.

The compared objects:

* `lowerOperator c Q φ W`: the lower order part `𝓛_R(ω, η)` of the Euler linear operator,
  Part I (6.77), with the velocity remainder `u_R` of (6.46), (6.49).
* `eulerCoupling P c Q Ψ φ W` and `planarCoupling P W ψ`: the terms of the Euler linear operator
  `𝓛` of (6.73) and of the Boussinesq operator `𝓛_2D` (`FrozenProfile.linearizedOperator`) other
  than the transport `-(c̄_l x + ū)·∇Wⱼ` and the diagonal damping, with the range of the strain mode
  removed (the strain mode carries `c_ω(ω₁)` into `Ŵ₂`): the couplings between the components
  and to the profile through the velocity of `W`.
* `jetCorrected G = G - Σₖ D²ₖG(0) F̄_{χ,k}`, `D² = (∂_xy, ∂_xy, ∂_xx)`: the correction of (6.87)
  and of the operator difference of Section 6.4.9. Only the corrected differences are forcings of
  `W₁`; the jets themselves enter the nonlinear modes (`ResidualJetIdentity`).

The transport of `W₁` is kept with the full Euler velocity: the Euler transport field
`c̄_l x + ū + u(ω)` is the Boussinesq field `c̄_l x + ū^N + u_2D(ω + ε̄)` (`ε̄` the planar Poisson
error, `ū = ū^N + u_2D(ε̄)`) plus `profileVelocity` and `perturbationVelocity` differences.

## Main results

The fields of `InnerComparisons P D B χ ν₂ K ν₁ γ` (a structure of sixteen statements; each
is about all `ν ≥ ν₁`, all `δ ≤ ν₁⁻¹`, all bootstrap histories and all times of the comparisons).
Notation: `c = C_l(t)`, the truncated profile `Q = (ω̄₀, θ̄₀)`, the profile stream `Ψ̄(t)`, the
energy component `W₁` with rescaled stream `φ₁`, the perturbation `W` with rescaled stream `φ`,
the finite-rank part `Ŵ₂` (`SplitHistory.finiteRankPart`, equal to `W - W₁` on the horizon) with
rescaled stream `φ₂ = φ - φ₁` and half-plane stream `ψ₂`, and `σ = δ + ν^{-γ}`. The estimates
that involve only `W₁` and the profile are claimed at every time `t ∈ [0, T₀]` with
`E_{4,m}(t) ≤ E_*` (`SplitHistory.IsComparisonTime`); those that involve `Ŵ₂` under the bootstrap
premise of `inner` on `[0, t]` (`SplitHistory.IsBootstrapTime`: the running maximum of `E_{4,m}`
below `E_*` and the nonlinear-mode bounds `|a^E_nl,k| < γ_k E_*`), which control the modes
through (6.92).

Instantaneous (`W₁` and the profile):
* `lower` (Section 6.4.4, (6.83)): `𝓛_R(ω₁, η₁)` is `K σ`-bounded in every component.
* `source` ((6.42) and the third difference of Section 6.4.9): `‖Ω(ω₁) - ω₁‖_{X₁} ≤ K σ` for the
  main source `Ω` of (6.40).
* `linearModes` (Section 6.4.6): the coefficients `aᵢ(Ω(ω₁))` of the modified operator `𝓚₂`
  differ from `aᵢ(ω₁)` by at most `K σ`.
* `remainderStrain` ((6.43) with (6.69)): the rate `u_x(φ₁)(0)` of the 3D velocity of `ω₁` and
  the strain functional `c_ω(ω₁)` differ by at most `K σ` (the coefficient of the strain mode).
* `residual` (Sections 6.4.3 and 6.4.5, (6.82) and (6.87)): the jet-corrected residual
  difference `(F̄ - F̄_2D) - Σₖ D²ₖ(F̄ - F̄_2D)(0) F̄_{χ,k}` is `K σ`-bounded in every component;
  it carries the truncation `F̄_M - F̄_2D` and the lower order part `F̄_R - cᵢ f_{χ,i}`.
* `coupling` (Section 6.4.9, the first three differences, with Section 6.4.4): the coupling
  difference `eulerCoupling(W₁) - planarCoupling(W₁)` is `K σ`-bounded in every component, for
  every half-plane stream `ψ₁` of `ω₁`.
* `profileVelocity`, `profileVelocityHolder` (Section 6.4.9, the transport): the 3D velocity `ū`
  of the truncated profile is `K σ`-close to the Boussinesq profile velocity on `|x| < R₄`
  (`R₄ = cutoffRadius c 4`, where the 3D velocity estimates hold), in the two-point forms of
  `IsVelocityHolderClose` for `|x|, |z| ≤ 2 S(t) + 2 L + 1` (`SplitHistory.activeRadius`, the
  disc containing the supports), and `|c̄_ω - c̄_ω,2D| ≤ K σ`.
* `remainderVelocity`, `remainderVelocityHolder` (Sections 6.4.4 and 6.4.9): the 3D velocity of
  `ω₁` is `K σ`-close to the planar velocity `∇^⊥ψ₁` of every half-plane stream `ψ₁` of `ω₁`, in
  the same two forms on the same domains.

Under the bootstrap premise (`Ŵ₂`):
* `modeSource` (Section 6.4.9): `‖Ω(ω̂₂) - ω̂₂‖_{X₁} ≤ K σ`.
* `strain`: `|u_x(φ)(0) - c_ω(ω)| ≤ K σ` for the perturbation.
* `finiteRank` (Section 6.4.9, the operators of `Ŵ₂`): the jet-corrected operator difference
  `(𝓛 - 𝓛_2D) Ŵ₂ - Σₖ D²ₖ((𝓛 - 𝓛_2D) Ŵ₂)(0) F̄_{χ,k}` is `K σ`-bounded in every component.
* `perturbationVelocity`, `perturbationVelocityHolder`: the 3D velocity of `W` and the planar
  velocity of every half-plane stream of `ω`, in the two forms on the same domains.
* `farXi` (Section 6.4.8): beyond `|x| = ν/2`, the coupling of `η` to `ξ` through the velocity
  of `W` and of the profile: `ρ₂ (|v_x| + |v̄_x|) (|ξ₁| + |∂ᵧθ̄₀|) ≤ K σ` for `ρ₂ = φ₂, φ_{g,2}`.
  Part I, Section 6.4.8 uses `ρ_{3,m} ≳ |x|^{1/4}`, which is false for `ρ_{3,m} = p₆₅ |x|^{1/7}`;
  the argument closes with the exponent `1/7` (`decayWeight_one_le_farWeight`, `farWeight_ge`),
  since `1/7 > 1/32`.

The fields proved in this module, each with `K` and `ν₁` chosen before `ν`, `δ`, `S` and `t`
(all profiles with `P.Spec`, all data and budgets with the bundle):
* `exists_remainderComparisons`: `source`, `linearModes` and `remainderStrain`.
* `exists_strainComparison`: `strain`, with the vorticity budgets of the modes.
* `exists_remainderVelocityComparison`: `remainderVelocity`, for `γ ≤ 1/32`.
* `exists_perturbationVelocityComparison`: `perturbationVelocity`, for `γ ≤ 1/32`, with the
  vorticity budgets of the modes.
* `exists_profileVelocityComparison`: `profileVelocity`, for `γ ≤ 1/32`.
* `exists_remainderVelocityHolderComparison`: `remainderVelocityHolder`.

## Relations

The module uses the histories of `SplitHistory.lean`, the velocity estimates of the folder
`Velocity`, the bounds of the finite-rank part of `FiniteRankBounds.lean` and the weighted class
of the vorticity of `FiniteRankVorticity.lean`. The other fields are proved in their own
modules: `lower` in `LowerComparison.lean` (`exists_lowerComparisons`), `residual` in
`ResidualEstimate.lean` (`exists_residualComparison`), `coupling` in `CouplingEstimate.lean`
(`exists_couplingComparison`), `finiteRank` in `FiniteRankEstimate.lean`
(`exists_finiteRankComparison`), `farXi` in `FarCouplingComparison.lean`
(`exists_farXiComparison`), `modeSource` in `ModeSourceComparison.lean`
(`exists_modeSourceComparison`), `profileVelocityHolder` in `ProfileVelocityHolder.lean` and
`perturbationVelocityHolder` in `PerturbationHolderComparison.lean`.
`exists_innerComparisons` (`InnerInputs.lean`) builds the structure with common constants. The
forcing bounds of the components (`OnePointBounds.lean`, `TwoPointBounds.lean`,
`ScalarBounds.lean`) take the structure as a hypothesis.

## What stays open

This module proves six of the sixteen fields; the structure is otherwise a list of statements.
With the other modules every field is proved (`exists_innerComparisons`), from `P.Spec`, the
bundle and the vorticity budgets of the modes. The constants are not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Sections 6.4.3-6.4.9, (6.40)-(6.49),
  (6.62), (6.73)-(6.92).
-/

@[expose] public noncomputable section

open PDE (partialDeriv_congr_nhds partialDeriv_const partialDeriv_neg)

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow PDE.Hyperbolic.Transport
open PDE (advectiveDerivative)
open scoped ENNReal NNReal Topology

set_option linter.missingDocs true

/-! ### The norms of the components of `E_{4,m}` -/

/-- The decaying weights `φ₁`, `φ₂`, `φ_{3,m}` of the components of `E_{4,m}`, Part I (6.75). -/
def componentDecayWeight (ν : ℝ) : Fin 3 → ℝ^2 → ℝ :=
  ![decayWeight 0, decayWeight 1, modifiedDecayWeight ν]

/-- The growing weights `φ_{g,1}`, `φ_{g,2}`, `φ_{g,3,m}` of the components of `E_{4,m}`, Part I
(6.75). -/
def componentGrowWeight (ν : ℝ) : Fin 3 → ℝ^2 → ℝ :=
  ![growWeight 0, growWeight 1, modifiedGrowWeight ν]

/-- **`f` is bounded by `K` in the norm `Xᵢ`** of Part I (6.76), with the weights of `E_{4,m}`:
on the open quadrant `|f| φᵢ ≤ K`, `|f| φ_{g,i} ≤ K`, and `|f ψᵢ (x) - f ψᵢ (z)| gᵢ(x - z) ≤ K`
for `x ≠ z`. -/
structure IsComponentBounded (ν : ℝ) (i : Fin 3) (f : ℝ^2 → ℝ) (K : ℝ) : Prop where
  /-- The decaying weight. -/
  decay : ∀ x ∈ quadrant, |f x| * componentDecayWeight ν i x ≤ K
  /-- The growing weight. -/
  grow : ∀ x ∈ quadrant, |f x| * componentGrowWeight ν i x ≤ K
  /-- The weighted Hölder seminorm. -/
  holder : ∀ x ∈ quadrant, ∀ z ∈ quadrant, x ≠ z →
    |f x * holderWeight i x - f z * holderWeight i z| * holderGap i (x - z) ≤ K

/-- **Two velocity fields are `ε`-close at `x`** relative to the distances to the axes:
`|u₀ - w₀| ≤ ε x₀`, `|u₁ - w₁| ≤ ε x₁` and `|∂ⱼuₖ - ∂ⱼwₖ| ≤ ε` for all `j`, `k`, the forms in
which the dampings and the forcings of the weighted estimates use the velocity (the weights are
singular like `|x₁|^{-1/2}` at the axis). -/
structure IsVelocityClose (u w : ℝ^2 → ℝ^2) (ε : ℝ) (x : ℝ^2) : Prop where
  /-- The horizontal component. -/
  horizontal : |u x 0 - w x 0| ≤ ε * x 0
  /-- The vertical component. -/
  vertical : |u x 1 - w x 1| ≤ ε * x 1
  /-- The first derivatives. -/
  partialDeriv : ∀ j k : Fin 2, |(∂[j] fun y ↦ u y k) x - (∂[j] fun y ↦ w y k) x| ≤ ε

/-- `IsVelocityClose` is monotone in `ε` at points of the closed quadrant. -/
theorem IsVelocityClose.mono {u w : ℝ^2 → ℝ^2} {ε ε' : ℝ} {x : ℝ^2} (h : IsVelocityClose u w ε x)
    (hε : ε ≤ ε') (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1) : IsVelocityClose u w ε' x :=
  ⟨h.horizontal.trans (mul_le_mul_of_nonneg_right hε hx0),
    h.vertical.trans (mul_le_mul_of_nonneg_right hε hx1), fun j k ↦ (h.partialDeriv j k).trans hε⟩

/-- The triangle inequality for `IsVelocityClose`. -/
theorem IsVelocityClose.add {u v w : ℝ^2 → ℝ^2} {ε ε' : ℝ} {x : ℝ^2}
    (h : IsVelocityClose u v ε x) (h' : IsVelocityClose v w ε' x) :
    IsVelocityClose u w (ε + ε') x where
  horizontal := by
    calc |u x 0 - w x 0| ≤ |u x 0 - v x 0| + |v x 0 - w x 0| := abs_sub_le _ _ _
      _ ≤ ε * x 0 + ε' * x 0 := add_le_add h.horizontal h'.horizontal
      _ = (ε + ε') * x 0 := by ring
  vertical := by
    calc |u x 1 - w x 1| ≤ |u x 1 - v x 1| + |v x 1 - w x 1| := abs_sub_le _ _ _
      _ ≤ ε * x 1 + ε' * x 1 := add_le_add h.vertical h'.vertical
      _ = (ε + ε') * x 1 := by ring
  partialDeriv j k := (abs_sub_le _ _ _).trans (add_le_add (h.partialDeriv j k)
    (h'.partialDeriv j k))

/-- `IsVelocityClose u w ε x` depends on `w` only near `x`. -/
theorem IsVelocityClose.congr_right {u w w' : ℝ^2 → ℝ^2} {ε : ℝ} {x : ℝ^2}
    (h : IsVelocityClose u w ε x) (hw : w =ᶠ[𝓝 x] w') : IsVelocityClose u w' ε x where
  horizontal := by rw [← hw.self_of_nhds]; exact h.horizontal
  vertical := by rw [← hw.self_of_nhds]; exact h.vertical
  partialDeriv j k := by
    have e : (fun y ↦ w y k) =ᶠ[𝓝 x] fun y ↦ w' y k := hw.mono fun y hy ↦ by simp only [hy]
    rw [← partialDeriv_congr_nhds j e]
    exact h.partialDeriv j k

/-- **The first derivatives of two velocity fields are `ε`-close at `x` and `z` in Hölder form**:
away from the origin in the weighted form (6.62b),
`|ψ₁(x) ∂ⱼ(u - w)ₖ(x) - ψ₁(z) ∂ⱼ(u - w)ₖ(z)| ≤ ε |x - z|^{1/2}` for `|x|, |z| ≥ 1`, and near the
origin, where `ψ₁ ~ |x|⁻²` would make the weighted form singular, in the unweighted form
`|∂ⱼ(u - w)ₖ(x) - ∂ⱼ(u - w)ₖ(z)| ≤ ε |x - z|^{1/2}` for `|x|, |z| ≤ 2`. -/
structure IsVelocityHolderClose (u w : ℝ^2 → ℝ^2) (ε : ℝ) (x z : ℝ^2) : Prop where
  /-- The weighted form away from the origin. -/
  far : 1 ≤ ‖x‖ → 1 ≤ ‖z‖ → ∀ j k : Fin 2,
    |holderWeight 0 x * ((∂[j] fun y ↦ u y k) x - (∂[j] fun y ↦ w y k) x) -
        holderWeight 0 z * ((∂[j] fun y ↦ u y k) z - (∂[j] fun y ↦ w y k) z)| ≤
      ε * ‖x - z‖ ^ (1 / 2 : ℝ)
  /-- The unweighted form near the origin. -/
  near : ‖x‖ ≤ 2 → ‖z‖ ≤ 2 → ∀ j k : Fin 2,
    |((∂[j] fun y ↦ u y k) x - (∂[j] fun y ↦ w y k) x) -
        ((∂[j] fun y ↦ u y k) z - (∂[j] fun y ↦ w y k) z)| ≤
      ε * ‖x - z‖ ^ (1 / 2 : ℝ)

/-- `IsVelocityHolderClose` is monotone in `ε`. -/
theorem IsVelocityHolderClose.mono {u w : ℝ^2 → ℝ^2} {ε ε' : ℝ} {x z : ℝ^2}
    (h : IsVelocityHolderClose u w ε x z) (hε : ε ≤ ε') : IsVelocityHolderClose u w ε' x z :=
  ⟨fun hx hz j k ↦ (h.far hx hz j k).trans
      (mul_le_mul_of_nonneg_right hε (Real.rpow_nonneg (norm_nonneg _) _)),
    fun hx hz j k ↦ (h.near hx hz j k).trans
      (mul_le_mul_of_nonneg_right hε (Real.rpow_nonneg (norm_nonneg _) _))⟩

/-! ### The compared objects -/

/-- **The lower order part `𝓛_R(ω, η)` of the Euler linear operator**, Part I (6.77), at the
scale `c` around the profile `Q = (ω̄₀, θ̄₀)`, for a state `W` whose vorticity has the rescaled
stream `φ`: `((r⁻⁴ - 1) η - u_R·∇ω̄₀, -∂ₓ(u_R·∇θ̄₀), -∂ᵧ(u_R·∇θ̄₀))` with the velocity remainder
`u_R` of (6.46), (6.49). It depends only on `ω` (through `φ`) and `η`. -/
def lowerOperator (c : ℝ) (Q : (ℝ^2 → ℝ) × (ℝ^2 → ℝ)) (φ : ℝ^2 → ℝ) (W : PerturbationState) :
    PerturbationState where
  omega x :=
    (1 / radius c x ^ 4 - 1) * W.eta x - advectiveDerivative (velocityRemainder c φ) Q.1 x
  eta := -∂[(0 : Fin 2)] (advectiveDerivative (velocityRemainder c φ) Q.2)
  xi := -∂[(1 : Fin 2)] (advectiveDerivative (velocityRemainder c φ) Q.2)

/-- **The coupling terms of the Euler linear operator** `𝓛` of Part I (6.73) at the scale `c`
around `Q = (ω̄₀, θ̄₀)` with the profile stream `Ψ`, for a state `W` whose vorticity has the
rescaled stream `φ`, without the strain mode: the terms of `𝓛W` other than the transport and the
diagonal damping, minus `c_ω F̄_strain` with `c_ω = u_x(φ)(0)`:
`(η/r⁴ - u·∇ω̄₀ + c_ω ω̄₀, -v̄_x ξ - ∂ₓ(u·∇θ̄₀) + 2 c_ω ∂ₓθ̄₀, -ū_y η - ∂ᵧ(u·∇θ̄₀) + 2 c_ω ∂ᵧθ̄₀)
- c_ω F̄_strain`, `u = u(φ)`, `ū = u(Ψ)`. -/
def eulerCoupling (P : FrozenProfile) (c : ℝ) (Q : (ℝ^2 → ℝ) × (ℝ^2 → ℝ)) (Ψ φ : ℝ^2 → ℝ)
    (W : PerturbationState) : PerturbationState where
  omega x :=
    W.eta x / radius c x ^ 4 - advectiveDerivative (rescaledVelocity c φ) Q.1 x +
      rescaledStrain c φ * (Q.1 x - P.strainRange.omega x)
  eta x :=
    -(∂[(0 : Fin 2)] (fun y ↦ rescaledVelocity c Ψ y 1)) x * W.xi x -
      (∂[(0 : Fin 2)] (advectiveDerivative (rescaledVelocity c φ) Q.2)) x +
      rescaledStrain c φ * (2 * (∂[(0 : Fin 2)] Q.2) x - P.strainRange.eta x)
  xi x :=
    -(∂[(1 : Fin 2)] (fun y ↦ rescaledVelocity c Ψ y 0)) x * W.eta x -
      (∂[(1 : Fin 2)] (advectiveDerivative (rescaledVelocity c φ) Q.2)) x +
      rescaledStrain c φ * (2 * (∂[(1 : Fin 2)] Q.2) x - P.strainRange.xi x)

/-- **The coupling terms of the Boussinesq linear operator** `𝓛_2D`
(`FrozenProfile.linearizedOperator`) for a state `W` whose vorticity has the half-plane stream
`ψ`, without the strain mode: the terms other than the transport and the diagonal damping, minus
`c_ω(ψ) F̄_strain`: `(η - ũ·∇ω̄, -v̄_x ξ - ũ_x·∇θ̄ - ũ·∇θ̄_x, -ū_y η - ũ_y·∇θ̄ - ũ·∇θ̄_y)` with the
strain-free velocity `ũ` of `ψ`. -/
def planarCoupling (P : FrozenProfile) (W : PerturbationState) (ψ : ℝ^2 → ℝ) :
    PerturbationState where
  omega x := W.eta x - transportTerm (strainFreeVelocity ψ .u) (strainFreeVelocity ψ .v)
    P.vorticity x
  eta x := -P.velocityDeriv 0 1 x * W.xi x -
    (strainFreeVelocity ψ .ux x * P.state.eta x + strainFreeVelocity ψ .vx x * P.state.xi x) -
    transportTerm (strainFreeVelocity ψ .u) (strainFreeVelocity ψ .v) P.state.eta x
  xi x := -P.velocityDeriv 1 0 x * W.eta x -
    (strainFreeVelocity ψ .uy x * P.state.eta x - strainFreeVelocity ψ .ux x * P.state.xi x) -
    transportTerm (strainFreeVelocity ψ .u) (strainFreeVelocity ψ .v) P.state.xi x

/-- **The jet correction** `G - Σₖ D²ₖG(0) F̄_{χ,k}` of a state, `D² = (∂_xy, ∂_xy, ∂_xx)`: the
second-order jets at the origin are removed by the ranges `F̄_{χ,k}` of the nonlinear modes, Part I
(6.87) and Section 6.4.9. The Euler differences enter the nonlinear modes through these jets
(`nonlinearCoefficient`), so only the corrected differences are forcings of `W₁`. -/
def jetCorrected (G : PerturbationState) : PerturbationState :=
  G - ∑ k, G.originJet k • nonlinearRange k

namespace SplitHistory

variable (S : SplitHistory) (P : FrozenProfile) (D : FiniteRankData) (χ : ℝ → ℝ) (ν : ℝ)

/-- **The times of the instantaneous comparisons**: a bootstrap history for `ν` and `δ` at a time
`t ∈ [0, T₀]` at which `E_{4,m}(t) ≤ E_*`. -/
structure IsComparisonTime (ν₂ δ t : ℝ) : Prop where
  /-- The history is a bootstrap history. -/
  history : S.IsBootstrapHistory P D χ ν ν₂ δ
  /-- The time lies in the horizon. -/
  mem : t ∈ Icc 0 S.horizon
  /-- The energy is at most the threshold. -/
  energy_le : S.energy P χ ν t ≤ ENNReal.ofReal energyThreshold

/-- **The times of the comparisons that involve the modes**: the premise of
`BootstrapEstimates.inner` at `t`: a bootstrap history, `t ∈ [0, T₀]`, the running maximum of
`E_{4,m}` below `E_*` at `t`, and the nonlinear-mode bounds `|a^E_nl,k| < γ_k E_*` on `[0, t]`
with the coefficients `γ_k` of (5.83), which are numbers of the budgets. -/
structure IsBootstrapTime (B : Budgets D) (ν₂ δ t : ℝ) : Prop where
  /-- The history is a bootstrap history. -/
  history : S.IsBootstrapHistory P D χ ν ν₂ δ
  /-- The time lies in the horizon. -/
  mem : t ∈ Icc 0 S.horizon
  /-- The running maximum of the energy is below the threshold. -/
  energy_lt : runningMax (S.energy P χ ν) t < ENNReal.ofReal energyThreshold
  /-- The nonlinear-mode bounds on `[0, t]`. -/
  nonlinear_lt : ∀ s ∈ Icc 0 t, ∀ k, |S.nonlinearCoefficient P χ ν k s| <
    B.scalar.nonlinearMode k * energyThreshold

end SplitHistory

/-- **The active radius** `2 S(t) + 2 L + 1`, `L = max(L_B, 0)` the box of the modes: the
perturbation, the remainder `W₁`, the finite-rank part and the truncated profile vanish on the
closed upper half-plane beyond it (`2 S(t) ≥ 2ν`). The two-point velocity comparisons are claimed
for pairs inside it, as in Part I, where the remaining velocity terms are bounded for both points
within `2 S`. -/
def SplitHistory.activeRadius (S : SplitHistory) {D : FiniteRankData} (B : Budgets D) (t : ℝ) :
    ℝ :=
  2 * S.support t + 2 * max B.spaceTime.support 0 + 1

/-- **The comparisons of the inner estimates**, Part I, Sections 6.4.4-6.4.9, with the constant
`K` and the thresholds `ν₁`, `γ` fixed before `ν`: for every `ν ≥ ν₁`, every `δ ≤ ν₁⁻¹`, every
bootstrap history and every time of the comparisons, the differences between the Euler and the
Boussinesq terms of the equations of `W₁` are at most `K σ`, `σ = δ + ν^{-γ}`, in the norms of
`E_{4,m}` (see the module docstring for the list). The exponent `γ` is a parameter; the fields
proved here hold for every `γ ≤ 1/32`, in particular for `γ = farPairExponent = 10⁻⁸` of the
inner estimate. -/
structure InnerComparisons (P : FrozenProfile) (D : FiniteRankData) (B : Budgets D)
    (χ : ℝ → ℝ) (ν₂ K ν₁ γ : ℝ) : Prop where
  /-- The lower order operator `𝓛_R(ω₁, η₁)`, Part I (6.83). -/
  lower : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
    S.IsComparisonTime P D χ ν ν₂ δ t → ∀ i,
      IsComponentBounded ν i
        ((lowerOperator (S.scale t) (truncatedProfile P χ ν) (S.remainderStream t)
          (S.remainder t)).component i)
        (K * (δ + ν ^ (-γ)))
  /-- The main source of `ω₁` is close to `ω₁`, (6.42). -/
  source : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
    S.IsComparisonTime P D χ ν ν₂ δ t →
      sourceNorm (fun x ↦ mainSource (S.scale t) (S.remainder t).omega (S.remainderStream t) x -
        (S.remainder t).omega x) ≤ ENNReal.ofReal (K * (δ + ν ^ (-γ)))
  /-- The coefficients of the linear modes of the modified operator `𝓚₂`, Section 6.4.6. -/
  linearModes : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
    S.IsComparisonTime P D χ ν ν₂ δ t → ∀ i,
      |D.approx.functional i
          (mainSource (S.scale t) (S.remainder t).omega (S.remainderStream t)) -
        D.approx.functional i (S.remainder t).omega| ≤ K * (δ + ν ^ (-γ))
  /-- The coefficient of the strain mode, (6.43), (6.69). -/
  remainderStrain : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
    S.IsComparisonTime P D χ ν ν₂ δ t →
      |rescaledStrain (S.scale t) (S.remainderStream t) - strainAtOrigin (S.remainder t).omega| ≤
        K * (δ + ν ^ (-γ))
  /-- The jet-corrected residual difference, Sections 6.4.3 and 6.4.5, (6.82) and (6.87). -/
  residual : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
    S.IsComparisonTime P D χ ν ν₂ δ t → ∀ i,
      IsComponentBounded ν i
        ((jetCorrected (rescaledResidual P (truncatedProfile P χ ν) (S.scale t)
          (S.profileStream t) - P.residual)).component i)
        (K * (δ + ν ^ (-γ)))
  /-- The coupling difference on `W₁`, Section 6.4.9 with Section 6.4.4. -/
  coupling : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
    S.IsComparisonTime P D χ ν ν₂ δ t → ∀ ψ₁, IsHalfPlaneStream (S.remainder t).omega ψ₁ → ∀ i,
      IsComponentBounded ν i
        ((eulerCoupling P (S.scale t) (truncatedProfile P χ ν) (S.profileStream t)
            (S.remainderStream t) (S.remainder t) -
          planarCoupling P (S.remainder t) ψ₁).component i)
        (K * (δ + ν ^ (-γ)))
  /-- The 3D velocity of the truncated profile and the Boussinesq profile velocity, and their
  rates, Section 6.4.9. -/
  profileVelocity : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
    S.IsComparisonTime P D χ ν ν₂ δ t →
      (∀ x ∈ quadrant, ‖x‖ < cutoffRadius (S.scale t) 4 →
        IsVelocityClose (rescaledVelocity (S.scale t) (S.profileStream t)) P.velocity
          (K * (δ + ν ^ (-γ))) x) ∧
      |profileVorticityRate P (S.scale t) (S.profileStream t) - P.vorticityRate| ≤
        K * (δ + ν ^ (-γ))
  /-- The two-point forms of the profile velocity comparison, for pairs in the active disc. -/
  profileVelocityHolder : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
    S.IsComparisonTime P D χ ν ν₂ δ t → ∀ x ∈ quadrant, ∀ z ∈ quadrant,
      ‖x‖ ≤ S.activeRadius B t → ‖z‖ ≤ S.activeRadius B t →
        IsVelocityHolderClose (rescaledVelocity (S.scale t) (S.profileStream t)) P.velocity
          (K * (δ + ν ^ (-γ))) x z
  /-- The 3D velocity of `ω₁` and the planar velocity of its half-plane streams. -/
  remainderVelocity : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
    S.IsComparisonTime P D χ ν ν₂ δ t → ∀ ψ₁, IsHalfPlaneStream (S.remainder t).omega ψ₁ →
      ∀ x ∈ quadrant, ‖x‖ < cutoffRadius (S.scale t) 4 →
        IsVelocityClose (rescaledVelocity (S.scale t) (S.remainderStream t))
          (planarStreamVelocity ψ₁) (K * (δ + ν ^ (-γ))) x
  /-- The two-point forms of the velocity comparison for `ω₁`, for pairs in the active disc. -/
  remainderVelocityHolder : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
    S.IsComparisonTime P D χ ν ν₂ δ t → ∀ ψ₁, IsHalfPlaneStream (S.remainder t).omega ψ₁ →
      ∀ x ∈ quadrant, ∀ z ∈ quadrant,
        ‖x‖ ≤ S.activeRadius B t → ‖z‖ ≤ S.activeRadius B t →
          IsVelocityHolderClose (rescaledVelocity (S.scale t) (S.remainderStream t))
            (planarStreamVelocity ψ₁) (K * (δ + ν ^ (-γ))) x z
  /-- The coupling of `η` to `ξ` beyond `|x| = ν/2`, Section 6.4.8 (with the exponent `1/7` of
  `φ_{3,m}`). -/
  farXi : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
    S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ x ∈ quadrant, ν / 2 ≤ ‖x‖ →
      ∀ ρ ∈ ({decayWeight 1, growWeight 1} : Set (ℝ^2 → ℝ)),
        ρ x * (|(∂[(0 : Fin 2)] fun y ↦ rescaledVelocity (S.scale t) (S.stream t) y 1) x| +
            |(∂[(0 : Fin 2)] fun y ↦ rescaledVelocity (S.scale t) (S.profileStream t) y 1) x|) *
          (|(S.remainder t).xi x| + |(∂[(1 : Fin 2)] (truncatedProfile P χ ν).2) x|) ≤
        K * (δ + ν ^ (-γ))
  /-- The main source of `ω̂₂` is close to `ω̂₂`, Section 6.4.9. -/
  modeSource : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
    S.IsBootstrapTime P D χ ν B ν₂ δ t →
      sourceNorm (fun x ↦ mainSource (S.scale t) (S.finiteRankPart P D χ ν t).omega
          (fun y ↦ S.stream t y - S.remainderStream t y) x -
        (S.finiteRankPart P D χ ν t).omega x) ≤ ENNReal.ofReal (K * (δ + ν ^ (-γ)))
  /-- The rate `c_ω = u_x(φ)(0)` of the perturbation and its strain functional, (6.43), (6.69). -/
  strain : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
    S.IsBootstrapTime P D χ ν B ν₂ δ t →
      |rescaledStrain (S.scale t) (S.stream t) - strainAtOrigin (S.perturbation P χ ν t).omega| ≤
        K * (δ + ν ^ (-γ))
  /-- The jet-corrected operator difference on `Ŵ₂`, Section 6.4.9. -/
  finiteRank : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
    S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ i,
      IsComponentBounded ν i
        ((jetCorrected (rescaledLinearization P (truncatedProfile P χ ν) (S.scale t)
            (S.profileStream t) (fun y ↦ S.stream t y - S.remainderStream t y)
            (S.finiteRankPart P D χ ν t) -
          P.linearizedOperator (S.finiteRankPart P D χ ν t) (S.modeStream t))).component i)
        (K * (δ + ν ^ (-γ)))
  /-- The 3D velocity of the perturbation and the planar velocity of its half-plane streams. -/
  perturbationVelocity : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
    S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ ψ, IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ →
      ∀ x ∈ quadrant, ‖x‖ < cutoffRadius (S.scale t) 4 →
        IsVelocityClose (rescaledVelocity (S.scale t) (S.stream t)) (planarStreamVelocity ψ)
          (K * (δ + ν ^ (-γ))) x
  /-- The two-point forms of the velocity comparison for the perturbation, for pairs in the active
  disc. -/
  perturbationVelocityHolder : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
    S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ ψ, IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ →
      ∀ x ∈ quadrant, ∀ z ∈ quadrant,
        ‖x‖ ≤ S.activeRadius B t → ‖z‖ ≤ S.activeRadius B t →
          IsVelocityHolderClose (rescaledVelocity (S.scale t) (S.stream t))
            (planarStreamVelocity ψ) (K * (δ + ν ^ (-γ))) x z

/-! ### The weights beyond `|x| = ν/2` -/

/-- **The weights of `η` against the far weights of `ξ` beyond the unit disc**, the comparison of
Part I, Section 6.4.8 with the exponent `1/7`: for `|x| ≥ 1`,
`φ₂ ≤ 4 (p₆₅ |x|^{1/7} + |x₁|^{-1/2} ψ₁)` and `φ_{g,2} ≤ 64 (p₉₂ |x|^{α_{g,n}} + |x₁|^{-1/2} ψ₁)`,
with the far weights of `φ_{3,m}` and `φ_{g,3,m}` (6.74). -/
theorem decayWeight_one_le_farWeight {x : ℝ^2} (h1 : 1 ≤ ‖x‖) :
    decayWeight 1 x ≤ 4 * (farWeight 0 x + |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x) ∧
      growWeight 1 x ≤ 64 * (farWeight 1 x + |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x) := by
  have hr : 0 < ‖x‖ := zero_lt_one.trans_le h1
  have hA : 0 ≤ |x 0| ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
  have mono : ∀ a b : ℝ, a ≤ b → ‖x‖ ^ a ≤ ‖x‖ ^ b := fun a b hab ↦
    Real.rpow_le_rpow_of_exponent_le h1 hab
  have hpos : ∀ a : ℝ, 0 ≤ ‖x‖ ^ a := fun a ↦ Real.rpow_nonneg hr.le a
  have hd : decayWeight 1 x = |x 0| ^ (-(1 / 2) : ℝ) *
      (42 / 100 * (917 / 1000) * ‖x‖ ^ (-(5 / 2) : ℝ) +
        144 / 1000 * (917 / 1000) * ‖x‖ ^ (-(3 / 2) : ℝ) +
        198 / 1000 * (917 / 1000) * ‖x‖ ^ (-(1 / 6) : ℝ)) +
      (172 / 1000 * (917 / 1000) * ‖x‖ ^ (-(1 / 4) : ℝ) +
        383 / 10000 * (917 / 1000) * ‖x‖ ^ (1 / 7 : ℝ)) := by
    simp [decayWeight, Fin.sum_univ_three, Fin.sum_univ_two, decayCoeff, decayExponent]
    norm_num
  have hg : growWeight 1 x = decayWeight 1 x +
      (7 / 100 * ‖x‖ ^ (1 / 4 : ℝ) + 2 / 1000 * ‖x‖ ^ (growExponent : ℝ)) := by
    simp [growWeight, Fin.sum_univ_two, growCoeff, growWeightExponent]
  have hψ := holderWeight_zero_eq x
  have hf0 : farWeight 0 x = 239 / 100 * (383 / 10000 * (917 / 1000)) * ‖x‖ ^ (1 / 7 : ℝ) := by
    simp [farWeight, decayCoeff]
  have hf1 : farWeight 1 x = 2 / 1000 * (154 / 1000) / (7 / 100) *
      ‖x‖ ^ (growExponent : ℝ) := by
    simp [farWeight, growCoeff]
  have hα : (1 / 7 : ℝ) ≤ growExponent := by norm_num [growExponent]
  have hα4 : (1 / 4 : ℝ) ≤ growExponent := by norm_num [growExponent]
  have e1 := mono (-(5 / 2)) (-(1 / 6)) (by norm_num)
  have e2 := mono (-(3 / 2)) (-(1 / 6)) (by norm_num)
  have e3 := mono (-(1 / 4)) (1 / 7) (by norm_num)
  have e4 := mono (1 / 7) growExponent hα
  have e5 := mono (1 / 4) growExponent hα4
  have hψ' : 1 / 5 * ‖x‖ ^ (-(1 / 6) : ℝ) ≤ holderWeight 0 x := by
    rw [hψ]; have := hpos (-2); have := hpos (-1); linarith
  have hin : |x 0| ^ (-(1 / 2) : ℝ) *
      (42 / 100 * (917 / 1000) * ‖x‖ ^ (-(5 / 2) : ℝ) +
        144 / 1000 * (917 / 1000) * ‖x‖ ^ (-(3 / 2) : ℝ) +
        198 / 1000 * (917 / 1000) * ‖x‖ ^ (-(1 / 6) : ℝ)) ≤
      4 * (|x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x) := by
    have h : 42 / 100 * (917 / 1000) * ‖x‖ ^ (-(5 / 2) : ℝ) +
        144 / 1000 * (917 / 1000) * ‖x‖ ^ (-(3 / 2) : ℝ) +
        198 / 1000 * (917 / 1000) * ‖x‖ ^ (-(1 / 6) : ℝ) ≤ 4 * holderWeight 0 x := by
      have := hpos (-(1 / 6)); nlinarith
    calc _ ≤ |x 0| ^ (-(1 / 2) : ℝ) * (4 * holderWeight 0 x) := mul_le_mul_of_nonneg_left h hA
      _ = _ := by ring
  have hout : 172 / 1000 * (917 / 1000) * ‖x‖ ^ (-(1 / 4) : ℝ) +
      383 / 10000 * (917 / 1000) * ‖x‖ ^ (1 / 7 : ℝ) ≤ 4 * farWeight 0 x := by
    rw [hf0]; have := hpos (1 / 7); nlinarith
  have hdec : decayWeight 1 x ≤
      4 * (farWeight 0 x + |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x) := by
    rw [hd]; linarith
  refine ⟨hdec, ?_⟩
  have hout' : 172 / 1000 * (917 / 1000) * ‖x‖ ^ (-(1 / 4) : ℝ) +
      383 / 10000 * (917 / 1000) * ‖x‖ ^ (1 / 7 : ℝ) +
      (7 / 100 * ‖x‖ ^ (1 / 4 : ℝ) + 2 / 1000 * ‖x‖ ^ (growExponent : ℝ)) ≤
      64 * farWeight 1 x := by
    rw [hf1]; have := hpos (1 / 7); have := hpos growExponent; nlinarith
  have hin' : 4 * (|x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x) ≤
      64 * (|x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x) := by
    have : 0 ≤ |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x :=
      mul_nonneg hA ((mul_nonneg (by norm_num) (hpos _)).trans hψ')
    linarith
  rw [hg, hd]; linarith

/-- **The far weights of `ξ` grow at least like `|x|^{1/7}`** beyond the unit disc: `p₉₂ |x|^{1/7}`
is below `p₆₅ |x|^{1/7}` and below `p₉₂ |x|^{α_{g,n}}`. This is the bound that replaces
`ρ_{3,m} ≳ |x|^{1/4}` of Part I, Section 6.4.8, which fails for `ρ_{3,m} = p₆₅ |x|^{1/7}`. -/
theorem farWeight_ge {x : ℝ^2} (h1 : 1 ≤ ‖x‖) (j : Fin 2) :
    (growCoeff 2 1 : ℝ) * ‖x‖ ^ (1 / 7 : ℝ) ≤ farWeight j x := by
  have hr : 0 ≤ ‖x‖ ^ (1 / 7 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
  fin_cases j
  · simp only [farWeight, Fin.zero_eta, Matrix.cons_val_zero]
    exact mul_le_mul_of_nonneg_right (by norm_num [growCoeff, decayCoeff]) hr
  · simp only [farWeight, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1
      (by norm_num [growExponent])) (by norm_num [growCoeff])

/-! ### The comparisons proved from the certificates -/

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}

/-- `K δ ≤ K (δ + ν^{-γ})` for `K ≥ 0` and `ν ≥ 0`. -/
theorem mul_le_mul_add_rpow {K δ ν γ : ℝ} (hK : 0 ≤ K) (hν : 0 ≤ ν) :
    K * δ ≤ K * (δ + ν ^ (-γ)) :=
  mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hν _)) hK

/-- **The fields `source`, `linearModes` and `remainderStrain` of `InnerComparisons`**, Part I
(6.42), (6.43) and Section 6.4.6, from `P.Spec` and the certificate bundle: at every time with
`E_{4,m}(t) ≤ E_*`, `‖Ω(ω₁) - ω₁‖_{X₁}`, `|aᵢ(Ω(ω₁)) - aᵢ(ω₁)|` and `|u_x(φ₁)(0) - c_ω(ω₁)|` are at
most `K (δ + ν^{-γ})` (`exists_remainder_comparison`, where they are `O(C_l S') ⊂ O(δ)`). -/
theorem exists_remainderComparisons (hP : P.Spec) (C : Certificates P D B) {χ : ℝ → ℝ}
    {ν₂ γ : ℝ} :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsComparisonTime P D χ ν ν₂ δ t →
        sourceNorm (fun x ↦ mainSource (S.scale t) (S.remainder t).omega (S.remainderStream t) x -
            (S.remainder t).omega x) ≤ ENNReal.ofReal (K * (δ + ν ^ (-γ))) ∧
          (∀ i, |D.approx.functional i
              (mainSource (S.scale t) (S.remainder t).omega (S.remainderStream t)) -
            D.approx.functional i (S.remainder t).omega| ≤ K * (δ + ν ^ (-γ))) ∧
          |rescaledStrain (S.scale t) (S.remainderStream t) -
              strainAtOrigin (S.remainder t).omega| ≤ K * (δ + ν ^ (-γ)) := by
  obtain ⟨K, ν₁, hK0, hν₁, hcmp⟩ := exists_remainder_comparison hP C (χ := χ) (ν₂ := ν₂)
    (ν₁ := 1) le_rfl
  have hc0 : ∀ i, 0 ≤ B.velocity.functional i := fun i ↦ (C.coefficient_ge.1 i).1
  set A := 1 + ∑ i, B.velocity.functional i with hA
  have hA1 : 1 ≤ A := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hc0 i)
  refine ⟨A * K, ν₁, by positivity, hν₁, fun ν hν δ hδ S t ht ↦ ?_⟩
  have hν0 : 0 ≤ ν := zero_le_one.trans (hν₁.trans hν)
  have hδ0 : 0 ≤ δ := ht.history.delta_pos.le
  obtain ⟨hstr, hsrc, hmod⟩ := hcmp ν hν δ hδ S ht.history.toIsSupportedHistory t ht.mem
    ht.energy_le
  have hKA : K * δ ≤ A * K * δ := by nlinarith [mul_nonneg hK0 hδ0]
  have hKσ := mul_le_mul_add_rpow (δ := δ) (γ := γ) (mul_nonneg (by positivity : 0 ≤ A) hK0) hν0
  refine ⟨hsrc.trans (ENNReal.ofReal_le_ofReal (hKA.trans hKσ)), fun i ↦ ?_,
    hstr.trans (hKA.trans hKσ)⟩
  have hci : B.velocity.functional i ≤ A := by
    have := Finset.single_le_sum (fun j _ ↦ hc0 j) (Finset.mem_univ i)
    linarith
  have h1 : B.velocity.functional i * (K * δ) ≤ A * K * δ := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hci hK0) hδ0
  exact (hmod i).trans (h1.trans hKσ)

/-- **The finite-rank vorticity at a bootstrap time**: for a weighted bound `C_V` of `ω̂₂` from
`ν₁` on (`FiniteRankVorticityBound`), under the bootstrap premise on `[0, t]` with the
nonlinear-mode bounds of the budgets, `E_{4,m}(t) ≤ E_*`, `‖w₂ ω̂₂(t)‖_{X₁} ≤ C_V` and
`|ω̂₂(t, y)| ≤ C_V |y|`:
the premise (6.91) on `[0, t)` follows from `|a^E_nl,k| < γ_k E_*`, `γ_k ≤ (5, 10, 10)_k μ₆`. -/
theorem SplitHistory.IsBootstrapTime.finiteRankPart_omega_le (C : Certificates P D B)
    {χ : ℝ → ℝ} {ν₂ CV ν₁ ν δ t : ℝ} {S : SplitHistory}
    (hFV : FiniteRankVorticityBound P D χ ν₂ CV ν₁) (hν : ν₁ ≤ ν) (hδ : δ ≤ ν₁⁻¹)
    (ht : S.IsBootstrapTime P D χ ν B ν₂ δ t) :
    S.energy P χ ν t ≤ ENNReal.ofReal energyThreshold ∧
      sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * (S.finiteRankPart P D χ ν t).omega x) ≤
        ENNReal.ofReal CV ∧
      ∀ y : ℝ^2, 0 < y 1 → |(S.finiteRankPart P D χ ν t).omega y| ≤ CV * ‖y‖ := by
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have hmode : ∀ s ∈ Ico 0 t, ∀ k, |S.nonlinearCoefficient P χ ν k s| < nonlinearModeBound k := by
    intro s hs k
    refine (ht.nonlinear_lt s (Ico_subset_Icc_self hs) k).trans_le ?_
    have h := mul_le_mul_of_nonneg_right (C.scalar.nonlinearMode_le k) hE0
    simpa [nonlinearModeBound] using h
  exact ⟨(le_iSup₂ (f := fun s (_ : s ∈ Icc 0 t) ↦ S.energy P χ ν s) t
      ⟨ht.mem.1, le_rfl⟩).trans ht.energy_lt.le,
    hFV ν hν δ hδ S ht.history.toIsSupportedHistory t ht.mem ht.energy_lt hmode⟩

/-- **The field `strain` of `InnerComparisons`**, Part I (6.43), (6.69) and (6.92): from `P.Spec`,
the certificate bundle and the vorticity budgets of the modes, under the bootstrap premise on
`[0, t]` the rate `u_x(φ)(0)` of the 3D velocity of the perturbation is within `K (δ + ν^{-γ})`
of its strain functional `c_ω(ω)`. The modes enter through the weighted class of `ω̂₂`
(`finiteRankVorticityBound_of_certificates`, `IsBootstrapTime.finiteRankPart_omega_le`). -/
theorem exists_strainComparison (hP : P.Spec) (C : Certificates P D B) {b : D.Mode → ℝ}
    (hV : ModeVorticityCertificates D b) {χ : ℝ → ℝ} {ν₂ γ : ℝ} :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t →
        |rescaledStrain (S.scale t) (S.stream t) - strainAtOrigin (S.perturbation P χ ν t).omega| ≤
          K * (δ + ν ^ (-γ)) := by
  obtain ⟨νF, CF, hνF, hCF, hstr⟩ := exists_abs_rescaledStrain_perturbation_le (D := D) hP
  obtain ⟨CV, ν₁, hν₁, hFV⟩ := finiteRankVorticityBound_of_certificates hP C hV (χ := χ)
    (ν₂ := ν₂) (ν₁ := max 1 (4 / νF)) (le_max_left _ _)
  have hν₁1 : 1 ≤ ν₁ := (le_max_left _ _).trans hν₁
  set K := 2 * CF * perturbationClassBound CV with hKdef
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg (by norm_num) hCF) (perturbationClassBound_nonneg CV)
  refine ⟨K, ν₁, hK0, hν₁1, fun ν hν δ hδ S t ht ↦ ?_⟩
  have hν1 : 1 ≤ ν := hν₁1.trans hν
  have hδF : δ ≤ νF / 4 := by
    have h4 : (4 / νF)⁻¹ = νF / 4 := by rw [inv_div]
    calc δ ≤ ν₁⁻¹ := hδ
      _ ≤ (4 / νF)⁻¹ := inv_anti₀ (by positivity) ((le_max_right _ _).trans hν₁)
      _ = νF / 4 := h4
  obtain ⟨hEt, hV₁, hV₂⟩ := ht.finiteRankPart_omega_le C hFV hν hδ
  refine (hstr ht.history.toIsSupportedHistory hν1 hδF ht.mem hEt hV₁ hV₂).trans ?_
  exact mul_le_mul_add_rpow hK0 (zero_le_one.trans hν1)

/-- **The smallness of the velocity comparisons**: at a time with `C_l (1 + S(t)) < δ` and
`S(t) ≥ ν ≥ 1`, for `γ ≤ 1/32`, `C_l S' ≤ a δ` and `|x| < R₄`,
`C_l S' + C_l |x| ⟨x⟩^{-1/32} ≤ (a + 1)(δ + ν^{-γ})`: inside `|x| ≤ S(t)`, `C_l |x| < δ`; beyond,
`C_l |x| ≤ 1` and `⟨x⟩^{-1/32} ≤ ν^{-1/32} ≤ ν^{-γ}`. -/
private theorem add_mul_norm_rpow_le {c s S' a δ ν γ : ℝ} {x : ℝ^2} (hc : 0 < c)
    (hcS : c * (1 + s) < δ) (hνs : ν ≤ s) (hν1 : 1 ≤ ν) (hγ : γ ≤ 1 / 32) (ha : 0 ≤ a)
    (hcS' : c * S' ≤ a * δ) (hxR : ‖x‖ < cutoffRadius c 4) :
    c * S' + c * ‖x‖ * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) ≤ (a + 1) * (δ + ν ^ (-γ)) := by
  have hν0 : 0 < ν := zero_lt_one.trans_le hν1
  set ρ := (1 + ‖x‖) ^ (-(1 / 32) : ℝ) with hρdef
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by norm_num)
  have hνγ : 0 ≤ ν ^ (-γ) := Real.rpow_nonneg hν0.le _
  have hδ0 : 0 ≤ δ := by
    have : 0 ≤ c * (1 + s) := mul_nonneg hc.le (by linarith)
    linarith
  have hcn0 : 0 ≤ c * ‖x‖ := mul_nonneg hc.le (norm_nonneg x)
  have hcnρ : c * ‖x‖ * ρ ≤ δ + ν ^ (-γ) := by
    by_cases hxS : ‖x‖ ≤ s
    · have h1' : c * ‖x‖ * ρ ≤ c * ‖x‖ := mul_le_of_le_one_right hcn0 hρ1
      have h2' : c * ‖x‖ ≤ c * (1 + s) := mul_le_mul_of_nonneg_left (by linarith) hc.le
      linarith
    · push Not at hxS
      have hρν : ρ ≤ ν ^ (-γ) := by
        have h1' : ρ ≤ ν ^ (-(1 / 32) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos hν0 (by linarith [norm_nonneg x]) (by norm_num)
        have h2' : ν ^ (-(1 / 32) : ℝ) ≤ ν ^ (-γ) :=
          Real.rpow_le_rpow_of_exponent_le hν1 (by linarith)
        exact h1'.trans h2'
      have hcn1 : c * ‖x‖ ≤ 1 := (mul_norm_le_of_norm_lt hc hxR).trans (by norm_num)
      have : c * ‖x‖ * ρ ≤ 1 * ν ^ (-γ) := mul_le_mul hcn1 hρν hρ0 zero_le_one
      linarith
  have : a * δ ≤ a * (δ + ν ^ (-γ)) := mul_le_mul_of_nonneg_left (by linarith) ha
  linarith

/-- **The field `remainderVelocity` of `InnerComparisons`**, Part I, Sections 6.4.4 and 6.4.9: from
`P.Spec` and the certificate bundle, for `γ ≤ 1/32`, at every time with `E_{4,m}(t) ≤ E_*` the
3D velocity of `ω₁` is `K (δ + ν^{-γ})`-close to the planar velocity of every half-plane stream of
`ω₁` at every point of the quadrant inside `|x| < R₄`. Inside the support `|x| ≤ S(t)` the
difference is `O(C_l S')` (`exists_rescaledVelocity_sub_planarStreamVelocity_le`); beyond it
`S(t) ≥ ν` and the decay `⟨x⟩^{-1/32} ≤ ν^{-1/32} ≤ ν^{-γ}` of both velocities gives the bound. -/
theorem exists_remainderVelocityComparison (hP : P.Spec) (C : Certificates P D B)
    {χ : ℝ → ℝ} {ν₂ γ : ℝ} (hγ : γ ≤ 1 / 32) :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsComparisonTime P D χ ν ν₂ δ t → ∀ ψ₁, IsHalfPlaneStream (S.remainder t).omega ψ₁ →
        ∀ x ∈ quadrant, ‖x‖ < cutoffRadius (S.scale t) 4 →
          IsVelocityClose (rescaledVelocity (S.scale t) (S.remainderStream t))
            (planarStreamVelocity ψ₁) (K * (δ + ν ^ (-γ))) x := by
  obtain ⟨νv, Cv, hνv, hCv, hV⟩ := exists_rescaledVelocity_sub_planarStreamVelocity_le
  set E : ℝ := (energyThreshold : ℝ) with hEdef
  have hE0 : 0 ≤ E := by rw [hEdef]; norm_num [energyThreshold]
  set K₁ := 1 + (EnergyComponent.grow 0).scale⁻¹ + (EnergyComponent.holder 0).scale⁻¹ with hK₁
  have hK₁0 : 0 ≤ K₁ := by
    have := inv_pos.2 (EnergyComponent.grow 0).scale_pos
    have := inv_pos.2 (EnergyComponent.holder 0).scale_pos
    rw [hK₁]; linarith
  set M₀ := E * K₁ + 5 / 3 * E with hM₀
  have hM₀0 : 0 ≤ M₀ := by positivity
  set L := max B.spaceTime.support 0 with hL
  have hL0 : 0 ≤ L := le_max_right _ _
  refine ⟨Cv * M₀ * (2 * (1 + L) + 1), max 1 (2 * (1 + L) / νv), by positivity,
    le_max_left _ _, fun ν hν δ hδ S t ht ψ₁ hψ x hx hxR ↦ ?_⟩
  have hν1 : 1 ≤ ν := (le_max_left _ _).trans hν
  have hν0 : 0 < ν := zero_lt_one.trans_le hν1
  have hS := ht.history.toIsSupportedHistory
  have hδ0 : 0 < δ := hS.delta_pos
  have hδv : 2 * (1 + L) * δ ≤ νv := by
    have h := hδ.trans (inv_anti₀ (by positivity) (le_max_right _ _))
    rw [inv_div, le_div_iff₀ (by positivity)] at h
    linarith
  obtain ⟨-, -, hIS, hcS', hsn, -, hlin⟩ := hS.remainder_omega_mem_weighted hP C hν0 ht.mem
    ht.energy_le
  set c := S.scale t with hcdef
  set ω₁ := (S.remainder t).omega with hω₁def
  have hψ' : IsHalfPlaneStream (PDE.Analysis.evenReflection ω₁) ψ₁ :=
    hψ.congr_vorticity fun y (hy : 0 < y 1) ↦ PDE.Analysis.evenReflection_of_nonneg hy.le
  have hlinM : ∀ y : ℝ^2, 0 < y 1 →
      |PDE.Analysis.evenReflection ω₁ y| ≤ M₀ * ‖y‖ := fun y hy ↦
    (hlin y hy).trans (mul_le_mul_of_nonneg_right (by rw [hM₀]; nlinarith) (norm_nonneg _))
  obtain ⟨h0, h1, hk⟩ := hV hIS (hcS'.trans_le hδv) hM₀0 hsn hlinM hψ' x hx.1 hx.2 hxR
  have hc : 0 < c := hIS.scale_pos
  have hcS : c * (1 + S.support t) < δ := (hS.support t ht.mem).trans_le (min_le_left _ _)
  have hcS'δ : c * (2 * S.support t + 2 * L + 1) ≤ 2 * (1 + L) * δ := by
    have : c * (2 * S.support t + 2 * L + 1) ≤ c * (1 + (2 * S.support t + 2 * L + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) hc.le
    linarith
  have hsum := add_mul_norm_rpow_le hc hcS
    (hS.support_ge.trans (SplitHistory.support_zero_le S t)) hν1 hγ (by positivity) hcS'δ hxR
  refine IsVelocityClose.mono ⟨h0, h1, hk⟩ ?_ hx.1.le hx.2.le
  calc _ ≤ Cv * M₀ * ((2 * (1 + L) + 1) * (δ + ν ^ (-γ))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-- **The field `perturbationVelocity` of `InnerComparisons`**, Part I, Section 6.4.9: from
`P.Spec`, the certificate bundle and the vorticity budgets of the modes, for `γ ≤ 1/32`, under the
bootstrap premise on `[0, t]` the 3D velocity of the perturbation is `K (δ + ν^{-γ})`-close to the
planar velocity of every half-plane stream of `ω` at every point of the quadrant inside
`|x| < R₄`. The perturbation is in the weighted class `‖w₂ ω‖_{X₁} ≲ 1`, `|ω(y)| ≲ |y|`
(`perturbation_omega_mem_weighted`, `IsBootstrapTime.finiteRankPart_omega_le`), supported in
`|x| ≤ 2 S(t)`, and `exists_rescaledVelocity_sub_planarStreamVelocity_le_of_mul` gives
`O(C_l S(t) + C_l |x| ⟨x⟩^{-1/32})`, bounded as for `remainderVelocity`. -/
theorem exists_perturbationVelocityComparison (hP : P.Spec) (C : Certificates P D B)
    {b : D.Mode → ℝ} (hV : ModeVorticityCertificates D b) {χ : ℝ → ℝ} {ν₂ γ : ℝ}
    (hγ : γ ≤ 1 / 32) :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t →
        ∀ ψ, IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ →
        ∀ x ∈ quadrant, ‖x‖ < cutoffRadius (S.scale t) 4 →
          IsVelocityClose (rescaledVelocity (S.scale t) (S.stream t)) (planarStreamVelocity ψ)
            (K * (δ + ν ^ (-γ))) x := by
  obtain ⟨νv, Cv, hνv, hCv, hcmp⟩ := exists_rescaledVelocity_sub_planarStreamVelocity_le_of_mul
  obtain ⟨CV, ν₁, hν₁, hFV⟩ := finiteRankVorticityBound_of_certificates hP C hV (χ := χ)
    (ν₂ := ν₂) (ν₁ := max 1 (2 / νv)) (le_max_left _ _)
  have hν₁1 : 1 ≤ ν₁ := (le_max_left _ _).trans hν₁
  set M := perturbationClassBound CV with hMdef
  have hM0 : 0 ≤ M := perturbationClassBound_nonneg CV
  refine ⟨Cv * M * 3, ν₁, by positivity, hν₁1, fun ν hν δ hδ S t ht ψ hψ x hx hxR ↦ ?_⟩
  have hν1 : 1 ≤ ν := hν₁1.trans hν
  have hν0 : 0 < ν := zero_lt_one.trans_le hν1
  have hS := ht.history.toIsSupportedHistory
  have hδv : 2 * δ ≤ νv := by
    have h := hδ.trans (inv_anti₀ (by positivity) ((le_max_right _ _).trans hν₁))
    rw [inv_div, le_div_iff₀ (by positivity)] at h
    linarith
  obtain ⟨hEt, hV₁, hV₂⟩ := ht.finiteRankPart_omega_le C hFV hν hδ
  obtain ⟨hwX, hwL⟩ := hS.perturbation_omega_mem_weighted hP ht.mem hEt hV₁ hV₂
  have hIS := hS.isSupportedRescaledStream_perturbation hP hν0 ht.mem
  set c := S.scale t with hcdef
  have hc : 0 < c := hIS.scale_pos
  have hcS : c * (1 + S.support t) < δ := (hS.support t ht.mem).trans_le (min_le_left _ _)
  have hc2S : c * (1 + 2 * S.support t) < νv := by
    have : c * (1 + 2 * S.support t) ≤ 2 * (c * (1 + S.support t)) := by
      have := mul_le_mul_of_nonneg_left (show 1 + 2 * S.support t ≤ 2 * (1 + S.support t) by
        linarith) hc.le
      linarith
    linarith
  set ω := (S.perturbation P χ ν t).omega with hωdef
  set ω' := PDE.Analysis.evenReflection ω
  have hω' : ∀ y : ℝ^2, 0 ≤ y 1 → ω y = ω' y := fun y hy ↦
    (PDE.Analysis.evenReflection_of_nonneg hy).symm
  have hq : EqOn (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ω x)
      (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ω' x) quadrant := fun y hy ↦ by
    simp only [hω' y hy.2.le]
  obtain ⟨h0, h1, hk⟩ := hcmp hIS hc2S hM0 (by rwa [← sourceNorm_congr hq])
    (fun y hy ↦ by rw [← hω' y hy.le]; exact hwL y hy)
    (hψ.congr_vorticity fun y (hy : 0 < y 1) ↦ (hω' y hy.le).symm) x hx.1 hx.2 hxR
  have hcS' : c * (2 * S.support t) ≤ 2 * δ := by
    have : c * S.support t ≤ c * (1 + S.support t) :=
      mul_le_mul_of_nonneg_left (by linarith) hc.le
    linarith
  have hsum := add_mul_norm_rpow_le hc hcS
    (hS.support_ge.trans (SplitHistory.support_zero_le S t)) hν1 hγ zero_le_two hcS' hxR
  refine IsVelocityClose.mono ⟨h0, h1, hk⟩ ?_ hx.1.le hx.2.le
  calc _ ≤ Cv * M * ((2 + 1) * (δ + ν ^ (-γ))) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-- **The field `remainderVelocityHolder` of `InnerComparisons`**, Part I, Sections 6.4.4 and
6.4.9 with (6.62): from `P.Spec` and the certificate bundle, at every time with `E_{4,m}(t) ≤ E_*`
the gradients of the 3D velocity of `ω₁` and of the planar velocity of every half-plane stream of
`ω₁` are `K (δ + ν^{-γ})`-close in the two-point forms of `IsVelocityHolderClose` for all pairs of
the quadrant in the active disc `|x|, |z| ≤ R = 2 S(t) + 2L + 1`: the comparison
`exists_rescaledVelocity_sub_planarStreamVelocity_holder` with the support size `R` of `ω₁` and
`C_l (1 + R) < 2 (1 + L) δ`. -/
theorem exists_remainderVelocityHolderComparison (hP : P.Spec) (C : Certificates P D B)
    {χ : ℝ → ℝ} {ν₂ γ : ℝ} :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsComparisonTime P D χ ν ν₂ δ t → ∀ ψ₁, IsHalfPlaneStream (S.remainder t).omega ψ₁ →
        ∀ x ∈ quadrant, ∀ z ∈ quadrant,
          ‖x‖ ≤ S.activeRadius B t → ‖z‖ ≤ S.activeRadius B t →
            IsVelocityHolderClose (rescaledVelocity (S.scale t) (S.remainderStream t))
              (planarStreamVelocity ψ₁) (K * (δ + ν ^ (-γ))) x z := by
  obtain ⟨νv, Cv, hνv, hCv, hV⟩ := exists_rescaledVelocity_sub_planarStreamVelocity_holder
  set E : ℝ := (energyThreshold : ℝ) with hEdef
  have hE0 : 0 ≤ E := by rw [hEdef]; norm_num [energyThreshold]
  set K₁ := 1 + (EnergyComponent.grow 0).scale⁻¹ + (EnergyComponent.holder 0).scale⁻¹ with hK₁
  have hK₁0 : 0 ≤ K₁ := by
    have := inv_pos.2 (EnergyComponent.grow 0).scale_pos
    have := inv_pos.2 (EnergyComponent.holder 0).scale_pos
    rw [hK₁]; linarith
  set M₀ := E * K₁ + 5 / 3 * E with hM₀
  have hM₀0 : 0 ≤ M₀ := by positivity
  set L := max B.spaceTime.support 0 with hL
  have hL0 : 0 ≤ L := le_max_right _ _
  refine ⟨Cv * M₀ * (4 * (1 + L)), max (1024 * (1 + L)) (2 * (1 + L) / νv), by positivity,
    le_trans (by linarith) (le_max_left _ _),
    fun ν hν δ hδ S t ht ψ₁ hψ x hx z hz hxR hzR ↦ ?_⟩
  have hν1 : 1 ≤ ν := le_trans (by linarith) ((le_max_left _ _).trans hν)
  have hν0 : 0 < ν := zero_lt_one.trans_le hν1
  have hS := ht.history.toIsSupportedHistory
  have hδ0 : 0 < δ := hS.delta_pos
  have hδv : 2 * (1 + L) * δ ≤ νv := by
    have h := hδ.trans (inv_anti₀ (by positivity) (le_max_right _ _))
    rw [inv_div, le_div_iff₀ (by positivity)] at h
    linarith
  have hδ512 : 2 * (1 + L) * δ ≤ 1 / 512 := by
    have h := hδ.trans (inv_anti₀ (by positivity) (le_max_left _ _))
    have h1 : (1024 * (1 + L))⁻¹ = 1 / (1024 * (1 + L)) := (one_div _).symm
    rw [h1, le_div_iff₀ (by positivity)] at h
    linarith
  obtain ⟨-, -, hIS, hcS', hsn, -, -⟩ := hS.remainder_omega_mem_weighted hP C hν0 ht.mem
    ht.energy_le
  set c := S.scale t with hcdef
  set R := S.activeRadius B t with hRdef
  have hc : 0 < c := hIS.scale_pos
  have hR1 : 1 ≤ R := hIS.one_le
  have hcR : c * R ≤ 2 * (1 + L) * δ := by
    have : c * R ≤ c * (1 + R) := mul_le_mul_of_nonneg_left (by linarith) hc.le
    exact this.trans hcS'.le
  have hψ' : IsHalfPlaneStream (PDE.Analysis.evenReflection (S.remainder t).omega) ψ₁ :=
    hψ.congr_vorticity fun y (hy : 0 < y 1) ↦ PDE.Analysis.evenReflection_of_nonneg hy.le
  have hH := hV hIS (hcS'.trans_le hδv) hM₀0 hsn hψ' hR1 (hcR.trans hδ512) x z hx.2 hz.2 hxR hzR
  have hνγ : 0 ≤ ν ^ (-γ) := Real.rpow_nonneg hν0.le _
  have hε : Cv * M₀ * (c * R + c * R) ≤ Cv * M₀ * (4 * (1 + L)) * (δ + ν ^ (-γ)) := by
    have h1 : c * R + c * R ≤ 4 * (1 + L) * (δ + ν ^ (-γ)) := by
      have : 2 * (1 + L) * δ ≤ 2 * (1 + L) * (δ + ν ^ (-γ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    calc Cv * M₀ * (c * R + c * R) ≤ Cv * M₀ * (4 * (1 + L) * (δ + ν ^ (-γ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have hq : 0 ≤ ‖x - z‖ ^ (1 / 2 : ℝ) := by positivity
  exact
    { far := fun hx1 hz1 j k ↦ ((hH j k).2 hx1 hz1).trans (mul_le_mul_of_nonneg_right hε hq)
      near := fun hx2 hz2 j k ↦ ((hH j k).1 hx2 hz2).trans (mul_le_mul_of_nonneg_right hε hq) }

/-- **Two planar velocities from the germ of the difference of their streams**: if `ψ - ψ' = g`
near `x`, with `ψ`, `ψ'` and `g` `C²` at `x`, `|∂₁g(x)| ≤ ε x₀`, `|∂₀g(x)| ≤ ε x₁` and
`|∂ⱼ∂ₖg(x)| ≤ ε`, then `∇^⊥ψ'` and `∇^⊥ψ` are `ε`-close at `x`. -/
theorem isVelocityClose_planarStreamVelocity {ψ ψ' g : ℝ^2 → ℝ} {ε : ℝ} {x : ℝ^2}
    (hψ : ContDiffAt ℝ 2 ψ x) (hψ' : ContDiffAt ℝ 2 ψ' x) (hg : ContDiffAt ℝ 2 g x)
    (hev : (fun y ↦ ψ y - ψ' y) =ᶠ[𝓝 x] g) (h1 : |(∂[1] g) x| ≤ ε * x 0)
    (h0 : |(∂[0] g) x| ≤ ε * x 1) (h2 : ∀ j k : Fin 2, |(∂[j] (∂[k] g)) x| ≤ ε) :
    IsVelocityClose (planarStreamVelocity ψ') (planarStreamVelocity ψ) ε x := by
  have hev' : (fun y ↦ ψ y - ψ' y) =ᶠ[𝓝 x] fun y ↦ g y + (fun _ ↦ (0 : ℝ)) y :=
    hev.mono fun y hy ↦ by simp only [hy, add_zero]
  have hd := fun i ↦ partialDeriv_sub_eq_add_of_eventuallyEq hψ hψ' hg contDiffAt_const hev' i
  have hz : ∀ i : Fin 2, (∂[i] (fun _ : ℝ^2 ↦ (0 : ℝ))) = fun _ ↦ 0 := fun i ↦
    funext fun y ↦ partialDeriv_const 0
  simp only [hz, partialDeriv_const, add_zero] at hd
  refine ⟨?_, ?_, fun j k ↦ ?_⟩
  · rw [planarStreamVelocity_apply_zero, planarStreamVelocity_apply_zero,
      show -(∂[(1 : Fin 2)] ψ') x - -(∂[(1 : Fin 2)] ψ) x =
        (∂[(1 : Fin 2)] ψ) x - (∂[(1 : Fin 2)] ψ') x by ring, (hd 1).1]
    exact h1
  · rw [planarStreamVelocity_apply_one, planarStreamVelocity_apply_one, abs_sub_comm, (hd 0).1]
    exact h0
  · fin_cases k
    · have a : (fun y ↦ planarStreamVelocity ψ' y 0) = -(∂[(1 : Fin 2)] ψ') := by
        funext y; simp
      have b : (fun y ↦ planarStreamVelocity ψ y 0) = -(∂[(1 : Fin 2)] ψ) := by
        funext y; simp
      simp only [Fin.zero_eta, Fin.isValue]
      rw [a, b, partialDeriv_neg, partialDeriv_neg,
        show ∀ p q : ℝ, -p - -q = q - p from fun p q ↦ by ring, (hd 1).2 j]
      exact h2 j 1
    · have a : (fun y ↦ planarStreamVelocity ψ' y 1) = ∂[(0 : Fin 2)] ψ' := by
        funext y; simp
      have b : (fun y ↦ planarStreamVelocity ψ y 1) = ∂[(0 : Fin 2)] ψ := by
        funext y; simp
      simp only [Fin.mk_one, Fin.isValue]
      rw [a, b, abs_sub_comm, (hd 0).2 j]
      exact h2 j 0

/-- **The field `profileVelocity` of `InnerComparisons`**, Part I, Section 6.4.9: from `P.Spec`,
for `γ ≤ 1/32`, at every time with `E_{4,m}(t) ≤ E_*` the 3D velocity of the truncated profile
is `K (δ + ν^{-γ})`-close to the velocity `ū = ∇^⊥ψ̄` of the profile at every point of the
quadrant inside `|x| < R₄`, and `|c̄_ω,E - c̄_ω| ≤ K (δ + ν^{-γ})`. The velocity difference is
`[u(Ψ̄) - ∇^⊥ψ(ω̄₀)] + ∇^⊥ψ(ω̄₀ - ω̄)`: the first by the weighted comparison for `ω̄₀`, supported
in `|x| ≤ 2ν` (`exists_rescaledVelocity_sub_planarStreamVelocity_le_of_mul`), the second by the
decay of the stream of the tail, `‖ω̄ - ω̄₀‖_{X₁} ≲ ν^{-1/4}`
(`exists_sourceNorm_vorticity_sub_truncatedProfile_le`, `exists_decay_of_source`); the rates by
`exists_abs_rescaledStrain_profileStream_sub_le`. -/
theorem exists_profileVelocityComparison (hP : P.Spec) {χ : ℝ → ℝ} {ν₂ γ : ℝ}
    (hγ : γ ≤ 1 / 32) :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsComparisonTime P D χ ν ν₂ δ t →
        (∀ x ∈ quadrant, ‖x‖ < cutoffRadius (S.scale t) 4 →
          IsVelocityClose (rescaledVelocity (S.scale t) (S.profileStream t)) P.velocity
            (K * (δ + ν ^ (-γ))) x) ∧
        |profileVorticityRate P (S.scale t) (S.profileStream t) - P.vorticityRate| ≤
          K * (δ + ν ^ (-γ)) := by
  by_cases hχ : IsTruncationCutoff χ
  swap
  · refine ⟨0, 1, le_rfl, le_rfl, fun ν _ δ _ S t ht ↦ ?_⟩
    obtain ⟨_, _, _, _, _, _, hA, _⟩ := ht.history.toIsSupportedHistory.admissible
    exact absurd hA.cutoff hχ
  obtain ⟨νv, Cv, hνv, hCv, hcmp⟩ := exists_rescaledVelocity_sub_planarStreamVelocity_le_of_mul
  obtain ⟨MP, hMP, hPM⟩ := exists_sourceNorm_truncatedProfile_le hP hχ
  obtain ⟨CT, hCT, hT⟩ := exists_sourceNorm_vorticity_sub_truncatedProfile_le hP hχ
  obtain ⟨Cd, hCd, hdec⟩ := exists_decay_of_source
  obtain ⟨KP, νP, hKP, hνP, hPR⟩ := exists_abs_rescaledStrain_profileStream_sub_le (D := D) hP hχ
  set K := Cv * MP * 3 + Cd * CT + KP with hKdef
  have hCM3 : 0 ≤ Cv * MP * 3 := by positivity
  have hCT' : 0 ≤ Cd * CT := mul_nonneg hCd hCT
  have hK3 : KP ≤ K := by rw [hKdef]; linarith
  refine ⟨K, max 1 (max (2 / νv) νP⁻¹), by positivity, le_max_left _ _,
    fun ν hν δ hδ S t ht ↦ ?_⟩
  have hν1 : 1 ≤ ν := (le_max_left _ _).trans hν
  have hν0 : 0 < ν := zero_lt_one.trans_le hν1
  have hS := ht.history.toIsSupportedHistory
  have hδ0 : 0 < δ := hS.delta_pos
  have hδv : 2 * δ ≤ νv := by
    have h := hδ.trans (inv_anti₀ (by positivity) ((le_max_left _ _).trans (le_max_right _ _)))
    rw [inv_div, le_div_iff₀ (by positivity)] at h
    linarith
  have hδP : δ ≤ νP := by
    have h := hδ.trans (inv_anti₀ (by positivity) ((le_max_right _ _).trans (le_max_right _ _)))
    rwa [inv_inv] at h
  have hνγ0 : 0 ≤ ν ^ (-γ) := Real.rpow_nonneg hν0.le _
  have hσ : 0 ≤ δ + ν ^ (-γ) := by positivity
  refine ⟨fun x hx hxR ↦ ?_, ?_⟩
  swap
  · -- the rates
    have h := hPR hS hν1 hδP t ht.mem
    have hvr : P.vorticityRate = P.spatialRate / 2 + strainAtOrigin P.vorticity := by
      rw [FrozenProfile.vorticityRate, hP.strain_eq]
    have e : profileVorticityRate P (S.scale t) (S.profileStream t) - P.vorticityRate =
        rescaledStrain (S.scale t) (S.profileStream t) - strainAtOrigin P.vorticity := by
      rw [profileVorticityRate, hvr]; ring
    have hν3 : ν ^ (-(1 / 3 : ℝ)) ≤ ν ^ (-γ) :=
      Real.rpow_le_rpow_of_exponent_le hν1 (by linarith)
    rw [e]
    calc _ ≤ KP * (δ + ν ^ (-(1 / 3 : ℝ))) := h
      _ ≤ KP * (δ + ν ^ (-γ)) := mul_le_mul_of_nonneg_left (by linarith) hKP
      _ ≤ K * (δ + ν ^ (-γ)) := mul_le_mul_of_nonneg_right hK3 hσ
  -- the 3D velocity of the truncated profile against the planar velocity of `ω̄₀`
  have hIP := hS.isSupportedRescaledStream_profile hP hν1 ht.mem
  set c := S.scale t with hcdef
  have hc : 0 < c := hIP.scale_pos
  have hcS : c * (1 + S.support t) < δ := (hS.support t ht.mem).trans_le (min_le_left _ _)
  have hνS : ν ≤ S.support t := hS.support_ge.trans (SplitHistory.support_zero_le S t)
  have hc2ν : c * (1 + 2 * ν) < νv := by
    have : c * (1 + 2 * ν) ≤ 2 * (c * (1 + S.support t)) := by
      have := mul_le_mul_of_nonneg_left (show 1 + 2 * ν ≤ 2 * (1 + S.support t) by
        linarith) hc.le
      linarith
    linarith
  set ωp := (truncatedProfile P χ ν).1 with hωpdef
  set ωp' := PDE.Analysis.evenReflection ωp with hωp'def
  have he : ∀ y : ℝ^2, 0 ≤ y 1 → ωp' y = ωp y := fun y hy ↦
    PDE.Analysis.evenReflection_of_nonneg hy
  obtain ⟨hPX, hPL⟩ := hPM ν hν1
  have hw : EqOn (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ωp x)
      (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ωp' x) quadrant := fun y hy ↦ by
    simp only [he y hy.2.le]
  have hn : sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ωp' x) ≤ ENNReal.ofReal MP := by
    rw [← sourceNorm_congr hw]; exact hPX
  have hlin : ∀ y : ℝ^2, 0 < y 1 → |ωp' y| ≤ MP * ‖y‖ := fun y hy ↦ by
    rw [he y hy.le]; exact hPL y hy.le
  have hψp : IsHalfPlaneStream ωp' (GreenFunction.quadrantPotential ωp') :=
    isHalfPlaneStream_quadrantPotential_of_mul hMP hIP.continuous.continuousOn hIP.odd hn
  obtain ⟨h0, h1, hk⟩ := hcmp hIP hc2ν hMP hn hlin hψp x hx.1 hx.2 hxR
  have hcl₁ : IsVelocityClose (rescaledVelocity c (S.profileStream t))
      (planarStreamVelocity (GreenFunction.quadrantPotential ωp'))
      (Cv * MP * (c * (2 * ν) + c * ‖x‖ * (1 + ‖x‖) ^ (-(1 / 32) : ℝ))) x := ⟨h0, h1, hk⟩
  have hcν : c * (2 * ν) ≤ 2 * δ := by
    have : c * ν ≤ c * (1 + S.support t) := mul_le_mul_of_nonneg_left (by linarith) hc.le
    linarith
  have hsum := add_mul_norm_rpow_le hc hcS hνS hν1 hγ zero_le_two hcν hxR
  -- the planar velocity of the tail `ω̄ - ω̄₀`
  set f : ℝ^2 → ℝ := fun y ↦ P.vorticity y - ωp y with hfdef
  have hMt : 0 ≤ CT * ν ^ (-(1 / 4) : ℝ) := mul_nonneg hCT (Real.rpow_nonneg hν0.le _)
  have hfs : IsSource f (CT * ν ^ (-(1 / 4) : ℝ)) :=
    { nonneg := hMt
      continuousOn := hP.vorticity_regular.contDiffOn.continuousOn.sub
        (continuousOn_truncatedProfile_fst hP hχ ν)
      odd := fun y hy ↦ by
        simp only [hfdef, hωpdef, hP.symmetric.vorticity_odd y hy,
          isTangentiallyOdd_truncatedProfile_fst (χ := χ) (ν := ν) hP y hy]
        ring
      norm_le := hT ν hν1 }
  have hψf := hfs.isHalfPlaneStream.congr_vorticity (ω' := fun y ↦ P.vorticity y - ωp' y)
    fun y (hy : 0 < y 1) ↦ by simp only [hfdef, he y hy.le]
  have hH : {y : ℝ^2 | 0 ≤ y 1} ∈ 𝓝 x :=
    FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem (show x ∈ upperHalfPlane from hx.2)
  have hgerm : (fun y ↦ P.streamFunction y - GreenFunction.quadrantPotential ωp' y) =ᶠ[𝓝 x]
      GreenFunction.quadrantPotential f :=
    Filter.mem_of_superset hH fun y hy ↦ (hP.stream.sub hψp).eqOn hψf hy
  obtain ⟨hf2, hf1, hf0, -⟩ := hdec hfs x hx.2
  set Mt := CT * ν ^ (-(1 / 4) : ℝ) with hMtdef
  have hρ0 : 0 ≤ (1 + ‖x‖) ^ (-(1 / 32) : ℝ) := Real.rpow_nonneg (by positivity) _
  have hρ1 : (1 + ‖x‖) ^ (-(1 / 32) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by norm_num)
  have hCM : 0 ≤ Cd * Mt := mul_nonneg hCd hMt
  have hρle : Cd * Mt * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) ≤ Cd * Mt := mul_le_of_le_one_right hCM hρ1
  have hcl₂ : IsVelocityClose (planarStreamVelocity (GreenFunction.quadrantPotential ωp'))
      (planarStreamVelocity P.streamFunction) (Cd * Mt) x := by
    refine isVelocityClose_planarStreamVelocity (hP.stream.contDiffOn.contDiffAt hH)
      (hψp.contDiffOn.contDiffAt hH) (hfs.isHalfPlaneStream.contDiffOn.contDiffAt hH) hgerm
      ?_ ?_ fun j k ↦ (hf2 k j).trans hρle
    · calc _ ≤ Cd * Mt * |x 0| * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) := hf1
        _ = Cd * Mt * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) * x 0 := by rw [abs_of_pos hx.1]; ring
        _ ≤ Cd * Mt * x 0 := mul_le_mul_of_nonneg_right hρle hx.1.le
    · calc _ ≤ Cd * Mt * x 1 * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) := hf0
        _ = Cd * Mt * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) * x 1 := by ring
        _ ≤ Cd * Mt * x 1 := mul_le_mul_of_nonneg_right hρle hx.2.le
  have hvel : planarStreamVelocity P.streamFunction =ᶠ[𝓝 x] P.velocity :=
    Filter.mem_of_superset (isOpen_upperHalfPlane.mem_nhds (show x ∈ upperHalfPlane from hx.2))
      fun y hy ↦ (P.velocity_eqOn hy).symm
  refine ((hcl₁.add hcl₂).congr_right hvel).mono ?_ hx.1.le hx.2.le
  -- the constant
  have hν4 : ν ^ (-(1 / 4) : ℝ) ≤ ν ^ (-γ) := Real.rpow_le_rpow_of_exponent_le hν1 (by linarith)
  have hb₁ : Cv * MP * (c * (2 * ν) + c * ‖x‖ * (1 + ‖x‖) ^ (-(1 / 32) : ℝ)) ≤
      Cv * MP * 3 * (δ + ν ^ (-γ)) := by
    calc _ ≤ Cv * MP * ((2 + 1) * (δ + ν ^ (-γ))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by ring
  have hb₂ : Cd * Mt ≤ Cd * CT * (δ + ν ^ (-γ)) := by
    rw [hMtdef, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hCd hCT)
  have hb : Cv * MP * 3 * (δ + ν ^ (-γ)) + Cd * CT * (δ + ν ^ (-γ)) ≤ K * (δ + ν ^ (-γ)) := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by rw [hKdef]; linarith) hσ
  linarith

end Euler.BoundaryBlowup
