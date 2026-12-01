/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.ModifiedSystem
public import BoussinesqBlowup.Boundary.Interfaces.ForcingBounds
public import BoussinesqBlowup.Boundary.Analysis.EnergyBootstrap
public import BoussinesqBlowup.Boundary.Analysis.EnergyControl
import PDE.FDeriv.Calculus

/-!
# The weighted modified equation and its forcing

## Motivation

Which equation does a weighted component `W₁ᵢ ρ` of the energy solve, what is its forcing, and
into which pieces is the forcing split for the estimates? This module states the weighted
equation for every weight, splits its forcing, and proves the pointwise bounds of the pieces
that do not depend on tables (steps 3 and 4 of the outline: the equation belongs to the energy,
the bounds of the pieces to the bootstrap; question `bb-steps`).

## The idea

For a weight `ρ`, the component `W₁ᵢ ρ` of the energy component `W₁` satisfies, by Part I
(5.103)-(5.106),
`∂_t (W₁ᵢ ρ) + (c̄_l x + ū^N + U)·∇(W₁ᵢ ρ) = d^num_{i,L}(ρ) W₁ᵢ ρ + Fᵢ(ρ)`, with the combined
velocity `U = u(ω + ε̄)` in the transport, the damping `d^num_{i,L}(ρ)` of (5.105) and the forcing
`Fᵢ(ρ) = (Gᵢ + U·∇W₁ᵢ) ρ + 𝓣_{d,N}(ρ) W₁ᵢ ρ`, `𝓣_{d,N}(ρ) = ρ⁻¹ U·∇ρ`, where `Gᵢ` is the right side
of (5.103) after the transport and the damping. Moving `U` into the transport removes `∇W₁` from
the nonlinearity: the forcing is then a sum of pieces that the estimates of Part I, Sections
5.3, 5.5 and 5.9 bound one by one: the bad terms `B_mod`, the stretching `N_{W₁}`, the
finite-rank nonlinearity `N_{Ŵ₂}`, the local residual, the local residual operator and the
transport of the weight.

The equation holds with right time derivatives, since `W₁` has time corners at the stopping times
of the modes.

## Main results

* `stretchTerm U c G`: the part of `B_op(U, G)` without the transport; for the combined velocity
  and `G = W₁` it is the nonlinearity `N_{W₁}` of (5.107) (definition).
* `FrozenProfile.modifiedVelocityField`, `FrozenProfile.modifiedTransport`,
  `FrozenProfile.modifiedForcing`, `FrozenProfile.weightedForcing`: the field `(U, V)`, the
  transport `c̄_l x + ū^N + U`, the right side `Gᵢ` and the forcing `Fᵢ(ρ)` (definitions).
* `FrozenProfile.hasDerivWithinAt_mul_weight`: the weighted modified equation (5.104)-(5.106)
  (all weights differentiable and nonzero at the point, all histories with the modified system
  at the point).
* `FrozenProfile.modifiedNonlinearTerm_component`, `FrozenProfile.weightedForcing_eq`: the split
  of the modified nonlinearity (5.106)-(5.110) and the pieces of the weighted forcing (all
  states `W = W₁ + Ŵ₂` differentiable at the point).
* `FrozenProfile.abs_modifiedBadTerm_mul_le`: `|B_mod,i| ρ ≤ badTermBound`, the bound of (5.23),
  (D.2), (D.7); `FrozenProfile.abs_modifiedBadTerm_mul_le_add`: the combined bound, with the
  nonlocal part `B_op(u_A(ω₁), W̄)ᵢ` of the vorticity bounded as one quantity;
  `FrozenProfile.badTermBound_nonneg` (all weights `ρ ≥ 0`, all points of the quadrant).
* `abs_stretchTerm_mul_le`: `|N_{W₁,i}| ρ ≤ stretchBound`, (5.107), (D.3), (D.9) (all velocities
  and states with the stated bounds).
* `abs_weightTransport_le`: `|ρ⁻¹ U·∇ρ| ≤ 𝓣_wg(U, ρ)`, (5.114) (all positive weights on the
  quadrant).
* `FrozenProfile.abs_weightedForcing_le`: `|Fᵢ(ρ)|` is at most the sum of the pieces (all split
  states with `κ = 0` and equal second-order jets).
* `ForcingBudget.Dominates`: the tables of a forcing budget bound the pieces that are not linear
  in `W₁` at a point; `ForcingBudget.scaleState`: the budget with these state tables scaled
  (definitions).
* `IsSplitState`: the facts about the split `W = W₁ + Ŵ₂` at one time that the pointwise
  estimates use (definition).

## Relations

The terms of the modified system and the identity `weighted_transport_add_eq` are from
`Stability/ModifiedSystem.lean`; the bounds `badTermBound`, `stretchBound` and
`weightTransportBound` and the budget `ForcingBudget` are defined in
`Interfaces/ForcingBounds.lean`. `FrozenProfile.abs_weightedForcing_le` is `weightedForcing_eq`
and the triangle inequality.

The definitions are used throughout `Stability/` and by `EulerBlowup/Boundary/Stability/`.
`Stability/WeightedCharacteristics.lean` and `Stability/TransportComponents.lean` use the
weighted equation for the equations along characteristics. `Stability/DecayingWeights.lean` and
`Stability/GrowingWeights.lean` put the pointwise bounds together with the tables for the
budgets of the one-point components, and `Stability/StrainForcing.lean` uses the split of the
nonlinearity. `Stability/SplitState.lean` proves `IsSplitState` along a split, and
`Stability/FiniteRankStability.lean` proves `ForcingBudget.Dominates`.

## What stays open

The modified system at the point is a hypothesis of the weighted equation; it is
`SplitHistory.IsSplit.hasDerivWithinAt_remainder` along a split. The bounds of the pieces take
the pointwise bounds of the velocity and of `W₁` as hypotheses. No table is used here: the
comparison with the tables is in the modules on the weights.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (5.102)-(5.114).
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set Filter PDE
open PDE (advectiveDerivative advectiveDerivativeWithin partialDerivWithin)
open scoped Topology

set_option linter.missingDocs true

/-- The part of `B_op(U, G)` without the transport, for a velocity `U = (u, v, u_x, u_y, v_x)` with
strain `c`: `(c G₁, 2c G₂ - u_x G₂ - v_x G₃, 2c G₃ - u_y G₂ + u_x G₃)`. For the combined velocity
of the modified system and `G = W₁` it is the nonlinearity `N_{W₁}` of Part I (5.107). -/
def stretchTerm (U : VelocityComponent → ℝ^2 → ℝ) (c : ℝ) (G : PerturbationState) :
    PerturbationState where
  omega x := c * G.omega x
  eta x := 2 * c * G.eta x - U .ux x * G.eta x - U .vx x * G.xi x
  xi x := 2 * c * G.xi x - U .uy x * G.eta x + U .ux x * G.xi x

/-- `B_op(U, G)ᵢ = -U·∇Gᵢ + (stretchTerm U c G)ᵢ`. -/
theorem velocityTerm_component (U : VelocityComponent → ℝ^2 → ℝ) (c : ℝ) (G : PerturbationState)
    (i : Fin 3) (x : ℝ^2) :
    (velocityTerm U c G).component i x =
      -transportTerm (U .u) (U .v) (G.component i) x + (stretchTerm U c G).component i x := by
  fin_cases i <;> simp [velocityTerm, stretchTerm, PerturbationState.component] <;> ring

namespace FrozenProfile

variable (P : FrozenProfile)

/-- The velocity field `(U, V)` of the combined velocity `U = u(ω + ε̄)` of Part I (5.92), for a
perturbation with stream function `ψ`. -/
def modifiedVelocityField (ψ : ℝ^2 → ℝ) (x : ℝ^2) : ℝ^2 :=
  WithLp.toLp 2 ![P.modifiedVelocity ψ .u x, P.modifiedVelocity ψ .v x]

/-- The transport field `c̄_l x + ū^N + U` of the weighted modified equation (5.104). -/
def modifiedTransport (ψ : ℝ^2 → ℝ) (x : ℝ^2) : ℝ^2 :=
  P.numericalTransport x + P.modifiedVelocityField ψ x

/-- The right side `Gᵢ` of the modified system (5.103) after the transport and the damping:
`B_mod,ᵢ + Ñᵢ + F̄_loc,ᵢ - R_loc,ᵢ + κᵢ f_{χ,i}`, for the energy component `W₁` with stream `ψ₁`,
the full perturbation `W` with stream `ψ`, the finite-rank part `W₂` and the residual operator
`R`. It is the forcing in `SplitHistory.IsSplit.hasDerivWithinAt_remainder`. -/
def modifiedForcing (A : VelocityApproximation) (W₁ W W₂ R : PerturbationState)
    (ψ₁ ψ : ℝ^2 → ℝ) (i : Fin 3) (x : ℝ^2) : ℝ :=
  (P.modifiedBadTerm A W₁ ψ₁ + P.modifiedNonlinearTerm W ψ + P.localResidual A -
      P.localResidualOperator R W₂).component i x +
    P.jetDefect A W W₂ ψ i * (nonlinearRange i).component i x

/-- The forcing `Fᵢ(ρ) = (Gᵢ + U·∇W₁ᵢ) ρ + 𝓣_{d,N}(ρ) W₁ᵢ ρ` of the weighted modified equation
(5.104)-(5.106) for `W₁ᵢ ρ`, with `𝓣_{d,N}(ρ) = ρ⁻¹ U·∇ρ`. -/
def weightedForcing (A : VelocityApproximation) (W₁ W W₂ R : PerturbationState)
    (ψ₁ ψ : ℝ^2 → ℝ) (ρ : ℝ^2 → ℝ) (i : Fin 3) (x : ℝ^2) : ℝ :=
  (P.modifiedForcing A W₁ W W₂ R ψ₁ ψ i x +
      transportTerm (P.modifiedVelocity ψ .u) (P.modifiedVelocity ψ .v) (W₁.component i) x) *
      ρ x +
    (P.modifiedVelocity ψ .u x * (∂[(0 : Fin 2)] ρ) x +
        P.modifiedVelocity ψ .v x * (∂[(1 : Fin 2)] ρ) x) / ρ x * (W₁.component i x * ρ x)

/-- The transport of the weight by the field `(U, V)` in coordinates. -/
theorem advectiveDerivative_modifiedVelocityField (ψ ρ : ℝ^2 → ℝ) (x : ℝ^2) :
    advectiveDerivative (P.modifiedVelocityField ψ) ρ x =
      P.modifiedVelocity ψ .u x * (∂[(0 : Fin 2)] ρ) x +
        P.modifiedVelocity ψ .v x * (∂[(1 : Fin 2)] ρ) x := by
  rw [advectiveDerivative_eq_sum_mul_partialDeriv, Fin.sum_univ_two]
  rfl

/-- On the open upper half-plane the transport by `(U, V)` of a function is `transportTerm`. -/
theorem advectiveDerivative_modifiedVelocityField_eq {ψ f : ℝ^2 → ℝ} {x : ℝ^2}
    (hx : x ∈ upperHalfPlane) :
    advectiveDerivative (P.modifiedVelocityField ψ) f x =
      transportTerm (P.modifiedVelocity ψ .u) (P.modifiedVelocity ψ .v) f x := by
  have hH := closedUpperHalfPlane_mem_nhds_of_mem hx
  rw [P.advectiveDerivative_modifiedVelocityField, transportTerm,
    partialDerivWithin_of_mem_nhds 0 hH, partialDerivWithin_of_mem_nhds 1 hH]

/-- **The weighted modified equation (5.104)-(5.106).** If at the time `t` the component `W₁ᵢ` has
the time derivative (from the right, or within any set of times) given by the modified system
(5.103), `-(c̄_l x + ū^N)·∇W₁ᵢ + d^N_i W₁ᵢ + Gᵢ`, at a point `x` of the open upper half-plane where
`W₁ᵢ(t)` and the time-independent weight `ρ ≠ 0` are differentiable, then `W₁ᵢ ρ` has the time
derivative `-(c̄_l x + ū^N + U)·∇(W₁ᵢ ρ) + d^num_{i,L}(ρ) W₁ᵢ ρ + Fᵢ(ρ)`. This is the equation of
a one-point component of the energy. Proof: the modified system times `ρ`, and the product rule
`weighted_transport_add_eq` with `U` moved into the transport. -/
theorem hasDerivWithinAt_mul_weight (A : VelocityApproximation) {W₁ : ℝ → PerturbationState}
    {W W₂ R : PerturbationState} {ψ₁ ψ ρ : ℝ^2 → ℝ} {i : Fin 3} {x : ℝ^2} {s : Set ℝ} {t : ℝ}
    (hx : x ∈ upperHalfPlane)
    (h : HasDerivWithinAt (fun τ ↦ (W₁ τ).component i x)
      (-advectiveDerivativeWithin P.numericalTransport ((W₁ t).component i) {y | 0 ≤ y 1} x +
        P.numericalRate i x * (W₁ t).component i x + P.modifiedForcing A (W₁ t) W W₂ R ψ₁ ψ i x)
      s t)
    (hf : DifferentiableAt ℝ ((W₁ t).component i) x) (hρ : DifferentiableAt ℝ ρ x)
    (hρ0 : ρ x ≠ 0) :
    HasDerivWithinAt (fun τ ↦ (W₁ τ).component i x * ρ x)
      (-advectiveDerivative (P.modifiedTransport ψ) (fun y ↦ (W₁ t).component i y * ρ y) x +
        P.dampingCoefficient i ρ x * ((W₁ t).component i x * ρ x) +
        P.weightedForcing A (W₁ t) W W₂ R ψ₁ ψ ρ i x) s t := by
  have hH := closedUpperHalfPlane_mem_nhds_of_mem hx
  refine (h.mul_const (ρ x)).congr_deriv ?_
  rw [advectiveDerivativeWithin_of_mem_nhds _ hH,
    weighted_transport_add_eq P.numericalTransport (P.modifiedVelocityField ψ) _ _ hf hρ hρ0,
    P.advectiveDerivative_modifiedVelocityField_eq hx, P.advectiveDerivative_modifiedVelocityField,
    P.dampingCoefficient_eq, weightedForcing]
  unfold modifiedTransport
  ring

/-- **The split of the modified nonlinearity (5.106)-(5.110)**: for `W = W₁ + Ŵ₂` with components
differentiable within the closed upper half-plane at `x`,
`Ñᵢ = -U·∇W₁ᵢ + N_{W₁,i} + N_{Ŵ₂,i} - U_x(0) (D²ᵢWᵢ(0) - D²ᵢŴ₂,ᵢ(0)) f_{χ,i}`; the last term
vanishes when `W₁` has no second-order jet at the origin. -/
theorem modifiedNonlinearTerm_component {W₁ W₂ : PerturbationState} {ψ : ℝ^2 → ℝ} {x : ℝ^2}
    (hx : 0 ≤ x 1) (hW₁ : ∀ j, DifferentiableWithinAt ℝ (W₁.component j) {y | 0 ≤ y 1} x)
    (hW₂ : ∀ j, DifferentiableWithinAt ℝ (W₂.component j) {y | 0 ≤ y 1} x) (i : Fin 3) :
    (P.modifiedNonlinearTerm (W₁ + W₂) ψ).component i x =
      -transportTerm (P.modifiedVelocity ψ .u) (P.modifiedVelocity ψ .v) (W₁.component i) x +
        (stretchTerm (P.modifiedVelocity ψ) (P.modifiedStrain ψ) W₁).component i x +
        (P.modifiedNonlinearTerm W₂ ψ).component i x -
        P.modifiedStrain ψ * ((W₁ + W₂).originJet i - W₂.originJet i) *
          (nonlinearRange i).component i x := by
  have h := velocityTerm_add_right (P.modifiedVelocity ψ) (P.modifiedStrain ψ) W₁ W₂ hx hW₁ hW₂ i
  simp only [modifiedNonlinearTerm, modifiedNonlinearTerm, PerturbationState.sub_component,
    Pi.sub_apply, h, velocityTerm_component, sum_smul_nonlinearRange_component]
  ring

/-- **The pieces of the weighted forcing**: for `W = W₁ + Ŵ₂` with components differentiable
within the closed upper half-plane at `x`,
`Fᵢ(ρ) = (B_mod,ᵢ + N_{W₁,i} + N_{Ŵ₂,i} + F̄_loc,ᵢ - R_loc,ᵢ + κᵢ f_{χ,i}
  - U_x(0) (D²ᵢWᵢ(0) - D²ᵢŴ₂,ᵢ(0)) f_{χ,i}) ρ + 𝓣_{d,N}(ρ) W₁ᵢ ρ`, Part I (5.106)-(5.110). -/
theorem weightedForcing_eq (A : VelocityApproximation) {W₁ W₂ R : PerturbationState}
    {ψ₁ ψ ρ : ℝ^2 → ℝ} {x : ℝ^2} (hx : 0 ≤ x 1)
    (hW₁ : ∀ j, DifferentiableWithinAt ℝ (W₁.component j) {y | 0 ≤ y 1} x)
    (hW₂ : ∀ j, DifferentiableWithinAt ℝ (W₂.component j) {y | 0 ≤ y 1} x) (i : Fin 3) :
    P.weightedForcing A W₁ (W₁ + W₂) W₂ R ψ₁ ψ ρ i x =
      ((P.modifiedBadTerm A W₁ ψ₁).component i x +
          (stretchTerm (P.modifiedVelocity ψ) (P.modifiedStrain ψ) W₁).component i x +
          (P.modifiedNonlinearTerm W₂ ψ).component i x +
          (P.localResidual A).component i x - (P.localResidualOperator R W₂).component i x +
          (P.jetDefect A (W₁ + W₂) W₂ ψ i -
            P.modifiedStrain ψ * ((W₁ + W₂).originJet i - W₂.originJet i)) *
            (nonlinearRange i).component i x) * ρ x +
        (P.modifiedVelocity ψ .u x * (∂[(0 : Fin 2)] ρ) x +
            P.modifiedVelocity ψ .v x * (∂[(1 : Fin 2)] ρ) x) / ρ x *
          (W₁.component i x * ρ x) := by
  simp only [weightedForcing, modifiedForcing, PerturbationState.add_component,
    PerturbationState.sub_component, Pi.add_apply, Pi.sub_apply,
    P.modifiedNonlinearTerm_component hx hW₁ hW₂ i]
  ring

end FrozenProfile

/-! ### Pointwise bounds of the pieces -/

section Bounds

variable {x : ℝ^2}

/-- A weighted bound `|u| w ≤ K` with `w > 0` gives `|u| ρ ≤ (ρ/w) K` for `ρ ≥ 0`. -/
theorem abs_mul_le_div_mul_of_abs_mul_le {u w K ρ : ℝ} (hw : 0 < w) (hρ : 0 ≤ ρ)
    (h : |u| * w ≤ K) : |u| * ρ ≤ ρ / w * K := by
  calc |u| * ρ = |u| * w * (ρ / w) := by field_simp
    _ ≤ K * (ρ / w) := mul_le_mul_of_nonneg_right h (div_nonneg hρ hw.le)
    _ = ρ / w * K := mul_comm _ _

/-- **The transport by a velocity remainder**: if `|ρ₁₀ U_u| ≤ K_u` and `|ρ₁₀ U_v| ≤ K_v`, then
`|U·∇g| ρ ≤ (ρ/ρ₁₀)(K_u |∂ₓg| + K_v |∂ᵧg|)`, the operator `𝓣` of Part I (D.1). -/
theorem abs_transportTerm_mul_le {U : VelocityComponent → ℝ^2 → ℝ} {K : VelocityComponent → ℝ}
    {ρ g : ℝ^2 → ℝ} (hx : x ≠ 0) (hρ : 0 ≤ ρ x)
    (hu : |velocityWeight x * U .u x| ≤ K .u) (hv : |velocityWeight x * U .v x| ≤ K .v) :
    |transportTerm (U .u) (U .v) g x| * ρ x ≤
      ρ x / velocityWeight x * (K .u * |partialDerivWithin 0 g {y | 0 ≤ y 1} x| +
        K .v * |partialDerivWithin 1 g {y | 0 ≤ y 1} x|) := by
  have hw := velocityWeight_pos hx
  rw [abs_mul, abs_of_pos hw, mul_comm] at hu hv
  have h0 := abs_mul_le_div_mul_of_abs_mul_le hw hρ hu
  have h1 := abs_mul_le_div_mul_of_abs_mul_le hw hρ hv
  unfold transportTerm
  calc |U .u x * partialDerivWithin 0 g {y | 0 ≤ y 1} x +
        U .v x * partialDerivWithin 1 g {y | 0 ≤ y 1} x| * ρ x
      ≤ (|U .u x| * ρ x) * |partialDerivWithin 0 g {y | 0 ≤ y 1} x| +
          (|U .v x| * ρ x) * |partialDerivWithin 1 g {y | 0 ≤ y 1} x| := by
        have h := abs_add_le (U .u x * partialDerivWithin 0 g {y | 0 ≤ y 1} x)
          (U .v x * partialDerivWithin 1 g {y | 0 ≤ y 1} x)
        rw [abs_mul, abs_mul] at h
        nlinarith [mul_le_mul_of_nonneg_right h hρ]
    _ ≤ (ρ x / velocityWeight x * K .u) * |partialDerivWithin 0 g {y | 0 ≤ y 1} x| +
          (ρ x / velocityWeight x * K .v) * |partialDerivWithin 1 g {y | 0 ≤ y 1} x| := by
        gcongr
    _ = _ := by ring

namespace FrozenProfile

variable (P : FrozenProfile)

/-- **The bound of the bad terms with a velocity `U`** in a weight `ρ ≥ 0` at a point of the
quadrant: if `|W₁ⱼ(x)| ρ(x) ≤ X j` and `|ρ_f(x) U_f(x)| ≤ K f`, then the coupling terms of `W₁`
plus `B_op(U, W̄)` are within `badTermBound ρ X K i x` at `x`. For the combined remainder
`U = U_A` this is `abs_modifiedBadTerm_mul_le`. -/
theorem abs_numericalCoupling_add_velocityTerm_mul_le (W₁ : PerturbationState)
    (U : VelocityComponent → ℝ^2 → ℝ) {ρ : ℝ^2 → ℝ} (hx : x ∈ quadrant) (hρ : 0 ≤ ρ x)
    {X : Fin 3 → ℝ} (hX : ∀ j, |W₁.component j x| * ρ x ≤ X j) {K : VelocityComponent → ℝ}
    (hK : ∀ f, |f.supWeight x * U f x| ≤ K f) (i : Fin 3) :
    |(P.numericalCoupling W₁ + velocityTerm U 0 P.state).component i x| * ρ x ≤
      P.badTermBound ρ X K i x := by
  have hx0 : x ≠ 0 := fun h ↦ by simpa [h] using hx.1
  have hψ := holderWeight_pos 0 hx0
  have hgrad : ∀ f : VelocityComponent, f ≠ .u → f ≠ .v → |U f x| * ρ x ≤
      ρ x / holderWeight 0 x * K f := by
    intro f hu hv
    have h := hK f
    have hw : f.supWeight x = holderWeight 0 x := by
      cases f <;> simp_all [VelocityComponent.supWeight]
    rw [hw, abs_mul, abs_of_pos hψ, mul_comm] at h
    exact abs_mul_le_div_mul_of_abs_mul_le hψ hρ h
  have hux := hgrad .ux (by decide) (by decide)
  have huy := hgrad .uy (by decide) (by decide)
  have hvx := hgrad .vx (by decide) (by decide)
  have htr := abs_transportTerm_mul_le (U := U) (g := P.state.component i) hx0 hρ (hK .u) (hK .v)
  have hX0 : ∀ j, 0 ≤ X j := fun j ↦ (mul_nonneg (abs_nonneg _) hρ).trans (hX j)
  have hsplit : (P.numericalCoupling W₁ + velocityTerm U 0 P.state).component i x =
      (P.numericalCoupling W₁).component i x +
        (-transportTerm (U .u) (U .v) (P.state.component i) x +
          (stretchTerm U 0 P.state).component i x) := by
    rw [PerturbationState.add_component, Pi.add_apply, velocityTerm_component]
  rw [hsplit]
  have htri : |(P.numericalCoupling W₁).component i x +
        (-transportTerm (U .u) (U .v) (P.state.component i) x +
          (stretchTerm U 0 P.state).component i x)| * ρ x ≤
      |(P.numericalCoupling W₁).component i x| * ρ x +
        |transportTerm (U .u) (U .v) (P.state.component i) x| * ρ x +
        |(stretchTerm U 0 P.state).component i x| * ρ x := by
    set c := (P.numericalCoupling W₁).component i x
    set tr := transportTerm (U .u) (U .v) (P.state.component i) x
    set st := (stretchTerm U 0 P.state).component i x
    have h1 : |c + (-tr + st)| ≤ |c| + |tr| + |st| := by
      calc |c + (-tr + st)| ≤ |c| + |-tr + st| := abs_add_le _ _
        _ ≤ |c| + (|-tr| + |st|) := add_le_add le_rfl (abs_add_le _ _)
        _ = |c| + |tr| + |st| := by rw [abs_neg]; ring
    calc |c + (-tr + st)| * ρ x ≤ (|c| + |tr| + |st|) * ρ x := mul_le_mul_of_nonneg_right h1 hρ
      _ = _ := by ring
  refine htri.trans ?_
  unfold badTermBound
  fin_cases i
  · -- the vorticity: coupling `η₁`, no stretching
    have hc : |(P.numericalCoupling W₁).component 0 x| * ρ x ≤ X 1 := hX 1
    have hs : (stretchTerm U 0 P.state).component 0 x = 0 := by
      simp [stretchTerm, PerturbationState.component]
    simp only [hs, abs_zero, zero_mul, add_zero, Fin.zero_eta, Matrix.cons_val_zero]
    simp only [Fin.zero_eta] at htr
    linarith
  · -- `η`: coupling `-v̄^N_x ξ₁`, stretching `-U_{x,A} θ̄ₓ - V_{x,A} θ̄ᵧ`
    have hc : |(P.numericalCoupling W₁).component 1 x| * ρ x ≤
        |P.numericalVelocityDeriv 0 1 x| * X 2 := by
      have : (P.numericalCoupling W₁).component 1 x =
          -P.numericalVelocityDeriv 0 1 x * W₁.component 2 x := rfl
      rw [this, abs_mul, abs_neg, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hX 2) (abs_nonneg _)
    have hs : |(stretchTerm U 0 P.state).component 1 x| * ρ x ≤
        ρ x / holderWeight 0 x * (K .ux * |P.state.eta x| + K .vx * |P.state.xi x|) := by
      have : (stretchTerm U 0 P.state).component 1 x =
          2 * 0 * P.state.eta x - U .ux x * P.state.eta x - U .vx x * P.state.xi x := rfl
      rw [this]
      calc |2 * 0 * P.state.eta x - U .ux x * P.state.eta x - U .vx x * P.state.xi x| * ρ x
          ≤ (|U .ux x| * ρ x) * |P.state.eta x| + (|U .vx x| * ρ x) * |P.state.xi x| := by
            have h : |2 * 0 * P.state.eta x - U .ux x * P.state.eta x -
                U .vx x * P.state.xi x| ≤ |U .ux x| * |P.state.eta x| +
                  |U .vx x| * |P.state.xi x| := by
              rw [← abs_mul, ← abs_mul]
              calc _ = |-(U .ux x * P.state.eta x) + -(U .vx x * P.state.xi x)| := by ring_nf
                _ ≤ _ := (abs_add_le _ _).trans (by rw [abs_neg, abs_neg])
            nlinarith [mul_le_mul_of_nonneg_right h hρ]
        _ ≤ (ρ x / holderWeight 0 x * K .ux) * |P.state.eta x| +
              (ρ x / holderWeight 0 x * K .vx) * |P.state.xi x| := by gcongr
        _ = _ := by ring
    simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] at htr ⊢
    linarith
  · -- `ξ`: coupling `-ū^N_y η₁`, stretching `-U_{y,A} θ̄ₓ + U_{x,A} θ̄ᵧ`
    have hc : |(P.numericalCoupling W₁).component 2 x| * ρ x ≤
        |P.numericalVelocityDeriv 1 0 x| * X 1 := by
      have : (P.numericalCoupling W₁).component 2 x =
          -P.numericalVelocityDeriv 1 0 x * W₁.component 1 x := rfl
      rw [this, abs_mul, abs_neg, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hX 1) (abs_nonneg _)
    have hs : |(stretchTerm U 0 P.state).component 2 x| * ρ x ≤
        ρ x / holderWeight 0 x * (K .uy * |P.state.eta x| + K .ux * |P.state.xi x|) := by
      have : (stretchTerm U 0 P.state).component 2 x =
          2 * 0 * P.state.xi x - U .uy x * P.state.eta x + U .ux x * P.state.xi x := rfl
      rw [this]
      calc |2 * 0 * P.state.xi x - U .uy x * P.state.eta x + U .ux x * P.state.xi x| * ρ x
          ≤ (|U .uy x| * ρ x) * |P.state.eta x| + (|U .ux x| * ρ x) * |P.state.xi x| := by
            have h : |2 * 0 * P.state.xi x - U .uy x * P.state.eta x +
                U .ux x * P.state.xi x| ≤ |U .uy x| * |P.state.eta x| +
                  |U .ux x| * |P.state.xi x| := by
              rw [← abs_mul, ← abs_mul]
              calc _ = |-(U .uy x * P.state.eta x) + U .ux x * P.state.xi x| := by ring_nf
                _ ≤ _ := (abs_add_le _ _).trans (by rw [abs_neg])
            nlinarith [mul_le_mul_of_nonneg_right h hρ]
        _ ≤ (ρ x / holderWeight 0 x * K .uy) * |P.state.eta x| +
              (ρ x / holderWeight 0 x * K .ux) * |P.state.xi x| := by gcongr
        _ = _ := by ring
    simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at htr ⊢
    linarith

/-- **The bound of the modified bad terms (5.102)** in a weight `ρ ≥ 0` at a point of the quadrant:
if `|W₁ⱼ(x)| ρ(x) ≤ X j` and `|ρ_f(x) U_{A,f}(x)| ≤ K f` for the combined remainder
`U_A = u_A(ω₁) + u_A(ε̄₁)`, then `|B_mod,i(x)| ρ(x) ≤ badTermBound ρ X K i x`. With `ρ = φᵢ` this is
(D.2), with `ρ = φ_{g,i}` it is (D.7). -/
theorem abs_modifiedBadTerm_mul_le (A : VelocityApproximation) (W₁ : PerturbationState)
    (ψ₁ : ℝ^2 → ℝ) {ρ : ℝ^2 → ℝ} (hx : x ∈ quadrant) (hρ : 0 ≤ ρ x) {X : Fin 3 → ℝ}
    (hX : ∀ j, |W₁.component j x| * ρ x ≤ X j) {K : VelocityComponent → ℝ}
    (hK : ∀ f, |f.supWeight x * P.modifiedRemainder A W₁.omega ψ₁ f x| ≤ K f) (i : Fin 3) :
    |(P.modifiedBadTerm A W₁ ψ₁).component i x| * ρ x ≤ P.badTermBound ρ X K i x :=
  P.abs_numericalCoupling_add_velocityTerm_mul_le W₁ _ hx hρ hX hK i

/-- **The combined bound of the modified bad terms**: in a weight `ρ ≥ 0` at a point of the
quadrant, if `|W₁ⱼ(x)| ρ(x) ≤ X j`, `|ρ_f(x) u_A(ε̄₁)_f(x)| ≤ K f` and the nonlocal part of the
vorticity satisfies `|B_op(u_A(ω₁), W̄)ᵢ(x)| ρ(x) ≤ u`, then
`|B_mod,i(x)| ρ(x) ≤ badTermBound ρ X K i x + u`: the coupling and the Poisson-error part are
bounded term by term, the velocity remainder of `ω₁` acts on the profile as one functional. -/
theorem abs_modifiedBadTerm_mul_le_add (A : VelocityApproximation) (W₁ : PerturbationState)
    (ψ₁ : ℝ^2 → ℝ) {ρ : ℝ^2 → ℝ} (hx : x ∈ quadrant) (hρ : 0 ≤ ρ x) {X : Fin 3 → ℝ}
    (hX : ∀ j, |W₁.component j x| * ρ x ≤ X j) {K : VelocityComponent → ℝ}
    (hK : ∀ f, |f.supWeight x *
      A.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream f x| ≤ K f)
    {i : Fin 3} {u : ℝ}
    (hu : |(velocityTerm (A.remainder W₁.omega ψ₁) 0 P.state).component i x| * ρ x ≤ u) :
    |(P.modifiedBadTerm A W₁ ψ₁).component i x| * ρ x ≤ P.badTermBound ρ X K i x + u := by
  have hε := P.abs_numericalCoupling_add_velocityTerm_mul_le W₁
    (A.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream) hx hρ hX hK i
  have he : (P.modifiedBadTerm A W₁ ψ₁).component i x =
      (P.numericalCoupling W₁ + velocityTerm
          (A.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream) 0 P.state).component
        i x + (velocityTerm (A.remainder W₁.omega ψ₁) 0 P.state).component i x := by
    have h := velocityTerm_add_left P.state (A.remainder W₁.omega ψ₁)
      (A.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream) 0 0
    rw [add_zero] at h
    rw [modifiedBadTerm, modifiedRemainder, h]
    simp only [PerturbationState.add_component, Pi.add_apply]
    ring
  rw [he]
  calc _ ≤ (|(P.numericalCoupling W₁ + velocityTerm
          (A.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream) 0 P.state).component
            i x| + |(velocityTerm (A.remainder W₁.omega ψ₁) 0 P.state).component i x|) * ρ x :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) hρ
    _ ≤ _ := by rw [add_mul]; exact add_le_add hε hu

/-- The bound `badTermBound` is nonnegative for nonnegative inputs on the quadrant. -/
theorem badTermBound_nonneg {ρ : ℝ^2 → ℝ} {X : Fin 3 → ℝ} {K : VelocityComponent → ℝ}
    (hx : x ∈ quadrant) (hρ : 0 ≤ ρ x) (hX : ∀ j, 0 ≤ X j) (hK : ∀ f, 0 ≤ K f) (i : Fin 3) :
    0 ≤ P.badTermBound ρ X K i x := by
  have hx0 : x ≠ 0 := fun h ↦ by simpa [h] using hx.1
  have h₁ := velocityWeight_pos hx0
  have h₂ := holderWeight_pos 0 hx0
  have hc : 0 ≤ ![X 1, |P.numericalVelocityDeriv 0 1 x| * X 2,
      |P.numericalVelocityDeriv 1 0 x| * X 1] i := by
    fin_cases i <;> simp [hX, mul_nonneg (abs_nonneg _) (hX _)]
  have hs : 0 ≤ ![0, K .ux * |P.state.eta x| + K .vx * |P.state.xi x|,
      K .uy * |P.state.eta x| + K .ux * |P.state.xi x|] i := by
    have := hK .ux
    have := hK .vx
    have := hK .uy
    fin_cases i
    · change (0 : ℝ) ≤ 0
      exact le_rfl
    · change 0 ≤ K .ux * |P.state.eta x| + K .vx * |P.state.xi x|
      positivity
    · change 0 ≤ K .uy * |P.state.eta x| + K .ux * |P.state.xi x|
      positivity
  unfold FrozenProfile.badTermBound
  have := hK .u
  have := hK .v
  positivity

end FrozenProfile

/-- **The bound of `N_{W₁}` (5.107)** in a weight `ρ ≥ 0`: if `|c| ≤ a`, `|U_x - c| ≤ k₀`,
`|V_x| ≤ k₁`, `|U_y| ≤ k₂` and `|Gⱼ(x)| ρ(x) ≤ X j`, then
`|(stretchTerm U c G)ᵢ(x)| ρ(x) ≤ stretchBound a k X i`. -/
theorem abs_stretchTerm_mul_le {U : VelocityComponent → ℝ^2 → ℝ} {c a : ℝ} {k X : Fin 3 → ℝ}
    {G : PerturbationState} {ρ : ℝ^2 → ℝ} (hρ : 0 ≤ ρ x) (ha : |c| ≤ a)
    (hk : |U .ux x - c| ≤ k 0 ∧ |U .vx x| ≤ k 1 ∧ |U .uy x| ≤ k 2)
    (hX : ∀ j, |G.component j x| * ρ x ≤ X j) (i : Fin 3) :
    |(stretchTerm U c G).component i x| * ρ x ≤ stretchBound a k X i := by
  obtain ⟨hk0, hk1, hk2⟩ := hk
  have hX0 : ∀ j, 0 ≤ X j := fun j ↦ (mul_nonneg (abs_nonneg _) hρ).trans (hX j)
  have hX' : ∀ j, |G.component j x * ρ x| ≤ X j := fun j ↦ by
    rw [abs_mul, abs_of_nonneg hρ]; exact hX j
  have hω : |G.omega x * ρ x| ≤ X 0 := hX' 0
  have hη : |G.eta x * ρ x| ≤ X 1 := hX' 1
  have hξ : |G.xi x * ρ x| ≤ X 2 := hX' 2
  have ha0 : 0 ≤ a := (abs_nonneg _).trans ha
  rw [← abs_of_nonneg hρ, ← abs_mul]
  fin_cases i
  · change |c * G.omega x * ρ x| ≤ a * X 0
    rw [mul_assoc, abs_mul]
    exact mul_le_mul ha hω (abs_nonneg _) ha0
  · change |(2 * c * G.eta x - U .ux x * G.eta x - U .vx x * G.xi x) * ρ x| ≤
      (a + k 0) * X 1 + k 1 * X 2
    have he : (2 * c * G.eta x - U .ux x * G.eta x - U .vx x * G.xi x) * ρ x =
        c * (G.eta x * ρ x) + -(U .ux x - c) * (G.eta x * ρ x) +
          -(U .vx x) * (G.xi x * ρ x) := by ring
    have t1 : |c * (G.eta x * ρ x)| ≤ a * X 1 := by
      rw [abs_mul]; exact mul_le_mul ha hη (abs_nonneg _) ha0
    have t2 : |-(U .ux x - c) * (G.eta x * ρ x)| ≤ k 0 * X 1 := by
      rw [abs_mul, abs_neg]; exact mul_le_mul hk0 hη (abs_nonneg _) ((abs_nonneg _).trans hk0)
    have t3 : |-(U .vx x) * (G.xi x * ρ x)| ≤ k 1 * X 2 := by
      rw [abs_mul, abs_neg]; exact mul_le_mul hk1 hξ (abs_nonneg _) ((abs_nonneg _).trans hk1)
    rw [he]
    calc _ ≤ |c * (G.eta x * ρ x)| + |-(U .ux x - c) * (G.eta x * ρ x)| +
          |-(U .vx x) * (G.xi x * ρ x)| := abs_add_three _ _ _
      _ ≤ _ := by linarith
  · change |(2 * c * G.xi x - U .uy x * G.eta x + U .ux x * G.xi x) * ρ x| ≤
      k 2 * X 1 + (3 * a + k 0) * X 2
    have he : (2 * c * G.xi x - U .uy x * G.eta x + U .ux x * G.xi x) * ρ x =
        -(U .uy x) * (G.eta x * ρ x) + (3 * c) * (G.xi x * ρ x) +
          (U .ux x - c) * (G.xi x * ρ x) := by ring
    have t1 : |-(U .uy x) * (G.eta x * ρ x)| ≤ k 2 * X 1 := by
      rw [abs_mul, abs_neg]; exact mul_le_mul hk2 hη (abs_nonneg _) ((abs_nonneg _).trans hk2)
    have t2 : |(3 * c) * (G.xi x * ρ x)| ≤ 3 * a * X 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      nlinarith [mul_le_mul ha hξ (abs_nonneg _) ha0]
    have t3 : |(U .ux x - c) * (G.xi x * ρ x)| ≤ k 0 * X 2 := by
      rw [abs_mul]; exact mul_le_mul hk0 hξ (abs_nonneg _) ((abs_nonneg _).trans hk0)
    rw [he]
    calc _ ≤ |-(U .uy x) * (G.eta x * ρ x)| + |(3 * c) * (G.xi x * ρ x)| +
          |(U .ux x - c) * (G.xi x * ρ x)| := abs_add_three _ _ _
      _ ≤ _ := by linarith

/-- **The transport of the weight (5.114)**: on the quadrant, for `ρ(x) > 0` and
`|U_u/x₁| ≤ r₀`, `|U_v/x₂| ≤ r₁`, `|ρ⁻¹ U·∇ρ| ≤ 𝓣_wg(U, ρ)(x)`. -/
theorem abs_weightTransport_le {Uu Uv : ℝ} {r : Fin 2 → ℝ} {ρ : ℝ^2 → ℝ} (hx : x ∈ quadrant)
    (hr : |Uu / x 0| ≤ r 0 ∧ |Uv / x 1| ≤ r 1) :
    |(Uu * (∂[(0 : Fin 2)] ρ) x + Uv * (∂[(1 : Fin 2)] ρ) x) / ρ x| ≤
      weightTransportBound r ρ x := by
  have h0 : x 0 ≠ 0 := hx.1.ne'
  have h1 : x 1 ≠ 0 := hx.2.ne'
  have he : (Uu * (∂[(0 : Fin 2)] ρ) x + Uv * (∂[(1 : Fin 2)] ρ) x) / ρ x =
      Uu / x 0 * (x 0 * (∂[(0 : Fin 2)] ρ) x / ρ x) +
        Uv / x 1 * (x 1 * (∂[(1 : Fin 2)] ρ) x / ρ x) := by
    field_simp
  rw [he, weightTransportBound]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hr.1 (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hr.2 (abs_nonneg _))

/-- **The forcing is at most the sum of its pieces**: for `W = W₁ + Ŵ₂` with components
differentiable within the closed upper half-plane at `x`, a weight `ρ(x) ≥ 0`, `κᵢ = 0` and equal
second-order jets `D²ᵢWᵢ(0) = D²ᵢŴ₂,ᵢ(0)`,
`|Fᵢ(ρ)| ≤ |B_mod,ᵢ| ρ + |N_{W₁,i}| ρ + |N_{Ŵ₂,i}| ρ + |F̄_loc,ᵢ| ρ + |R_loc,ᵢ| ρ +
|𝓣_{d,N}(ρ)| |W₁ᵢ ρ|`. The budgets of the one-point components bound these six pieces. Proof:
`weightedForcing_eq`, in which the two near-origin terms vanish, and the triangle inequality. -/
theorem FrozenProfile.abs_weightedForcing_le (P : FrozenProfile) (A : VelocityApproximation)
    {W₁ W W₂ R : PerturbationState} {ψ₁ ψ ρ : ℝ^2 → ℝ} (hW : W = W₁ + W₂) (hx : 0 ≤ x 1)
    (hW₁ : ∀ j, DifferentiableWithinAt ℝ (W₁.component j) {y | 0 ≤ y 1} x)
    (hW₂ : ∀ j, DifferentiableWithinAt ℝ (W₂.component j) {y | 0 ≤ y 1} x) (hρ : 0 ≤ ρ x)
    {i : Fin 3} (hκ : P.jetDefect A W W₂ ψ i = 0) (hJ : W.originJet i = W₂.originJet i) :
    |P.weightedForcing A W₁ W W₂ R ψ₁ ψ ρ i x| ≤
      |(P.modifiedBadTerm A W₁ ψ₁).component i x| * ρ x +
        |(stretchTerm (P.modifiedVelocity ψ) (P.modifiedStrain ψ) W₁).component i x| * ρ x +
        |(P.modifiedNonlinearTerm W₂ ψ).component i x| * ρ x +
        |(P.localResidual A).component i x| * ρ x +
        |(P.localResidualOperator R W₂).component i x| * ρ x +
        |(P.modifiedVelocity ψ .u x * (∂[(0 : Fin 2)] ρ) x +
            P.modifiedVelocity ψ .v x * (∂[(1 : Fin 2)] ρ) x) / ρ x| *
          |W₁.component i x * ρ x| := by
  subst hW
  rw [P.weightedForcing_eq A hx hW₁ hW₂ i, hκ, hJ, sub_self, mul_zero, sub_zero, zero_mul,
    add_zero]
  set b := (P.modifiedBadTerm A W₁ ψ₁).component i x
  set n₁ := (stretchTerm (P.modifiedVelocity ψ) (P.modifiedStrain ψ) W₁).component i x
  set n₂ := (P.modifiedNonlinearTerm W₂ ψ).component i x
  set l := (P.localResidual A).component i x
  set r := (P.localResidualOperator R W₂).component i x
  set τ := (P.modifiedVelocity ψ .u x * (∂[(0 : Fin 2)] ρ) x +
    P.modifiedVelocity ψ .v x * (∂[(1 : Fin 2)] ρ) x) / ρ x
  have h : |b + n₁ + n₂ + l - r| ≤ |b| + |n₁| + |n₂| + |l| + |r| := by
    calc |b + n₁ + n₂ + l - r| ≤ |b + n₁ + n₂ + l| + |r| := abs_sub _ _
      _ ≤ |b + n₁ + n₂| + |l| + |r| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ |b + n₁| + |n₂| + |l| + |r| := by gcongr; exact abs_add_le _ _
      _ ≤ |b| + |n₁| + |n₂| + |l| + |r| := by gcongr; exact abs_add_le _ _
  calc |(b + n₁ + n₂ + l - r) * ρ x + τ * (W₁.component i x * ρ x)|
      ≤ |(b + n₁ + n₂ + l - r) * ρ x| + |τ * (W₁.component i x * ρ x)| := abs_add_le _ _
    _ ≤ (|b| + |n₁| + |n₂| + |l| + |r|) * ρ x + |τ| * |W₁.component i x * ρ x| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hρ]
        exact add_le_add (mul_le_mul_of_nonneg_right h hρ) le_rfl
    _ = _ := by ring

/-- **The forcing budget dominates the forcing at `x`**: the tables of `ForcingBudget` bound, at
the point `x`, the pieces of the forcing of the modified system that are not linear in `W₁`, for
a perturbation with stream `ψ`, its finite-rank part `Ŵ₂` and the residual operator `R`. These
bounds come from the nonlocal error estimates (Part I, Section 5.8; Part II, Lemma 2.3), the
nonlinear estimates (Section 5.9) and the estimates of `Ŵ₂` (Section 5.7) under the bootstrap
assumption. -/
structure ForcingBudget.Dominates (bf : ForcingBudget) (P : FrozenProfile)
    (A : VelocityApproximation) (W₂ R : PerturbationState) (ψ : ℝ^2 → ℝ) (x : ℝ^2) : Prop where
  /-- `|ρ_f u_A(ε̄₁)_f| ≤ C_ε̄,f`, (5.95). -/
  poissonVelocity : ∀ f : VelocityComponent,
    |f.supWeight x * A.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream f x| ≤
      bf.poissonVelocity f x
  /-- `|U/x₁|` and `|V/x₂|` within budget, (5.114). -/
  transportRatio : |P.modifiedVelocity ψ .u x / x 0| ≤ bf.transportRatio 0 x ∧
    |P.modifiedVelocity ψ .v x / x 1| ≤ bf.transportRatio 1 x
  /-- `|U_x - U_x(0)|`, `|V_x|` and `|U_y|` within budget, (5.107). -/
  strainFreeGradient : |P.modifiedVelocity ψ .ux x - P.modifiedStrain ψ| ≤
      bf.strainFreeGradient 0 x ∧ |P.modifiedVelocity ψ .vx x| ≤ bf.strainFreeGradient 1 x ∧
    |P.modifiedVelocity ψ .uy x| ≤ bf.strainFreeGradient 2 x
  /-- `|N_{Ŵ₂,i} φᵢ|` within budget, (5.109). -/
  finiteRankNonlinear : ∀ i, |(P.modifiedNonlinearTerm W₂ ψ).component i x| *
    decayWeight i x ≤ bf.finiteRankNonlinear i x
  /-- `|R_loc,i φᵢ|` within budget, (5.101). -/
  residualOperator : ∀ i, |(P.localResidualOperator R W₂).component i x| * decayWeight i x ≤
    bf.residualOperator i x

/-- The forcing budget with the tables of the four state-dependent pieces (`transportRatio`,
`strainFreeGradient`, `finiteRankNonlinear`, `residualOperator`) multiplied by `s`, and the tables
of the velocity remainders unchanged. Domination by `bf.scaleState s` is the domination of these
pieces up to the factor `s`: the form in which the bounds of the pieces hold for a state whose
coefficients exceed the group bounds (5.88) by a small relative amount. -/
def ForcingBudget.scaleState (bf : ForcingBudget) (s : ℝ) : ForcingBudget where
  vorticityVelocity := bf.vorticityVelocity
  vorticityNonlocal := bf.vorticityNonlocal
  poissonVelocity := bf.poissonVelocity
  transportRatio j x := s * bf.transportRatio j x
  strainFreeGradient j x := s * bf.strainFreeGradient j x
  finiteRankNonlinear i x := s * bf.finiteRankNonlinear i x
  residualOperator i x := s * bf.residualOperator i x

/-- `stretchBound` with the gradient table scaled by `s ≥ 1` is at most `s` times
`stretchBound`, for `a ≥ 0` and nonnegative couplings. -/
theorem stretchBound_smul_le {s a : ℝ} {k X : Fin 3 → ℝ} (hs : 1 ≤ s) (ha : 0 ≤ a)
    (hX : ∀ j, 0 ≤ X j) (i : Fin 3) :
    stretchBound a (fun j ↦ s * k j) X i ≤ s * stretchBound a k X i := by
  have h0 := hX 0
  have h1 := hX 1
  have h2 := hX 2
  have haX : ∀ j, a * X j ≤ s * (a * X j) := fun j ↦
    le_mul_of_one_le_left (mul_nonneg ha (hX j)) hs
  fin_cases i <;> simp only [stretchBound, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  · exact haX 0
  · nlinarith [haX 1]
  · nlinarith [haX 2]

/-- `weightTransportBound` is linear in the table of the ratios. -/
theorem weightTransportBound_smul (s : ℝ) (r : Fin 2 → ℝ) (ρ : ℝ^2 → ℝ) (x : ℝ^2) :
    weightTransportBound (fun j ↦ s * r j) ρ x = s * weightTransportBound r ρ x := by
  simp only [weightTransportBound]
  ring

/-- **The split state at one time**: the facts about `W = W₁ + Ŵ₂`, the streams `ψ₁` of `ω₁` and
`ψ` of `ω`, and the near-origin corrections that the pointwise estimates of the forcing use: the
vorticity `ω₁` is odd in `x₁` on the closed upper half-plane with the half-plane stream `ψ₁`, the
strain of `ψ` is `c_ω(ω)`, the components of `W₁` and `Ŵ₂` are differentiable within the closed
upper half- plane at the points of the quadrant, the near-origin defect `κ` of (5.103) vanishes, and
`W₁` has no second-order jet at the origin (`D²W(0) = D²Ŵ₂(0)`, Part I (5.99), the hypothesis `hJ`
of `FrozenProfile.jetDefect_eq_zero`). -/
structure IsSplitState (P : FrozenProfile) (A : VelocityApproximation)
    (W₁ W W₂ : PerturbationState) (ψ₁ ψ : ℝ^2 → ℝ) : Prop where
  /-- `W = W₁ + Ŵ₂`. -/
  add : W = W₁ + W₂
  /-- `ω₁` is odd in `x₁` on the closed upper half-plane. -/
  odd : IsTangentiallyOdd W₁.omega
  /-- `ψ₁` is the half-plane stream function of `ω₁`. -/
  stream : IsHalfPlaneStream W₁.omega ψ₁
  /-- The strain of `ψ` is `c_ω(ω)`. -/
  strain : streamStrain ψ = strainAtOrigin W.omega
  /-- The components of `W₁` are differentiable within the closed upper half-plane. -/
  differentiable₁ : ∀ x ∈ quadrant, ∀ j,
    DifferentiableWithinAt ℝ (W₁.component j) {y | 0 ≤ y 1} x
  /-- The components of `Ŵ₂` are differentiable within the closed upper half-plane. -/
  differentiable₂ : ∀ x ∈ quadrant, ∀ j,
    DifferentiableWithinAt ℝ (W₂.component j) {y | 0 ≤ y 1} x
  /-- The near-origin defect `κ` vanishes. -/
  jetDefect : ∀ i, P.jetDefect A W W₂ ψ i = 0
  /-- `D²W(0) = D²Ŵ₂(0)`. -/
  originJet : W.originJet = W₂.originJet

end Bounds

end Boussinesq.BoundaryBlowup
