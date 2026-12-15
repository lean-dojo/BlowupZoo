/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.Bootstrap
public import BoussinesqBlowup.Boundary.Stability.NonlinearHolderForcing
public import BoussinesqBlowup.Boundary.Stability.NonlinearSupBounds
public import BoussinesqBlowup.Boundary.Interfaces.WellPosedness

/-!
# Split solution histories and the nonlinear bounds of the bootstrap

## Motivation

Which objects does the proof of Theorem 4 follow in time, and in which form are the hypotheses of
its bootstrap stated? This module fixes them: a solution from admissible data, its split on a
horizon, and the bounds of the nonlinear pieces of the forcing by tables (steps 2 to 4 of the
outline: the definitions that the split, the energy and the bootstrap share; question
`bb-steps`).

## The idea

Chen and Hou prove Theorem 4 of Part I by following a solution of the normalized rescaled system
from admissible data with `E_in < E_*` on its life span, splitting its perturbation as
`W = W₁ + Ŵ₂` on every compact interval of times (Part I (4.19)-(4.21)), and closing the bootstrap
of Lemma A.2 for `E₄(W₁, W)`. This module fixes the objects of that argument. It contains
definitions only.

The nominal transport, stretching, finite-rank and velocity-increment costs are defined at the
ordered pair. The residual price and the regional bounds on the assembled total are still inputs.
Under the bootstrap assumption `SplitHistory.IsSplit.nonlinearBounded` bounds the actual pieces.

## Main results

* `IsAdmissibleHistory`: a solution of the normalized rescaled system on the life span `T` from
  admissible data of order `k ≥ 5` with `E_in < E_*`, with the conclusions of local well-posedness
  (`WellPosedness.exists_solution`): admissibility at every time, continuity of the spatial jets,
  the evolution of the jets at the origin and the constant traces `ω_x(0)`, `θ_xx(0)`
  (definition).
* `SplitHistory`: a solution, a candidate `W₁` and a horizon `T₀`, with the histories that the
  bootstrap uses: the perturbation `W` (`SplitHistory.perturbation`), the finite-rank part `Ŵ₂`
  (`SplitHistory.finiteRankPart`), the residual operator `𝓡` (`SplitHistory.residual`), the
  streams `ψ` of `W` and `ψ₁ = ψ - Ψ̂₂` of `W₁`, the combined velocity `U = u(ω + ε̄)`, the
  forcings `RH` of the two-point equations, the energy `SplitHistory.energy` and the forcings
  `SplitHistory.componentForcing` of the sixteen components (definitions).
* `SplitHistory.IsSplit`: `W₁ = W - Ŵ₂` on `[0, T₀]` with coefficients continuous there
  (definition).
* `SplitHistory.IsNonlinearBounded`: the bounds of the nonlinear pieces of the forcing by the
  tables of the budgets: the ratios `U/x₁`, `V/x₂` and the strain-free gradient of `U` of
  `ForcingBudget.Dominates`, the strain-free velocity and `Ŵ_{2,M}` of
  `FiniteRankNonlinearBudget.Dominates`, and the transport, stretching, finite-rank and
  velocity-increment pieces of `NonlinearHolderBudget.Dominates` (definition).

## Relations

The definitions put together `perturbation` and `IsNormalizedRescaledSolutionOn`
(`Interfaces/Statements.lean`), the admissibility of `Interfaces/WellPosedness.lean`,
`finiteRankPart` (`Interfaces/FiniteRank.lean`), `residualOperator` (`FiniteRank/Evolution.lean`),
`FrozenProfile.componentForcing` (`Stability/Bootstrap.lean`) and the three structures
`Dominates` of `Stability/WeightedForcing.lean`, `Stability/NonlinearSupBounds.lean` and
`Stability/NonlinearHolderForcing.lean`.

Every module on a split uses them. `Stability/FiniteRankStability.lean` builds an admissible
history from local well-posedness (`exists_admissibleHistory`) and the split
(`IsAdmissibleHistory.exists_isSplit`); `Stability/SplitNonlinearBounds.lean` proves
`SplitHistory.IsNonlinearBounded` under the bootstrap assumption; `Stability/SplitState.lean`,
`Stability/SplitEvolution.lean`, `Stability/TransportComponents.lean` and
`Stability/StrainComponents.lean` prove the facts along a split.

## What stays open

Nothing is proved in this module. That an admissible history exists, that it splits, and that
the nonlinear bounds hold under the bootstrap assumption are theorems of the modules named
above.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, Sections 4-5, Lemma 4.7,
  Lemma A.2 and Supplementary material I, Section 8.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open MeasureTheory Set Filter PDE.Hyperbolic.Transport
open HalfPlane (lifeSpan)
open scoped ENNReal NNReal Topology

set_option linter.missingDocs true

/-- **An admissible solution history**: a solution `sol` of the normalized rescaled system with
rates `cl`, `cω`, `cθ` on the life span `T > 0` from admissible data `(ω₀, θ₀)` of order `k ≥ 5`
and exponent `α ∈ (0, 1)` with `E_in < E_*`, admissible at every time, with continuous spatial
jets, the jet equations at the origin at positive times, and the traces `ω_x(0)`, `θ_xx(0)` of
the data: the conclusions of `WellPosedness.exists_solution`. -/
structure IsAdmissibleHistory (P : FrozenProfile) (k : ℕ) (α : ℝ≥0) (ω₀ θ₀ : ℝ^2 → ℝ)
    (T : ℝ≥0∞) (sol : VorticityStreamFields) (cl cω cθ : ℝ → ℝ) : Prop where
  /-- The order `k ≥ 5`. -/
  order : 5 ≤ k
  /-- The exponent is positive. -/
  exponent_pos : 0 < α
  /-- The exponent is below one. -/
  exponent_lt : α < 1
  /-- The data are admissible. -/
  data : IsAdmissibleData k α ω₀ θ₀
  /-- The initial energy is below the threshold. -/
  energy_lt : energy₄ (initialPerturbation P ω₀ θ₀) (initialPerturbation P ω₀ θ₀) <
    ENNReal.ofReal energyThreshold
  /-- The life span is positive. -/
  lifeSpan_pos : 0 < T
  /-- The solution of the normalized class on the life span. -/
  solution : IsNormalizedRescaledSolutionOn sol cl cω cθ (lifeSpan T)
  /-- The initial data. -/
  initial : HasInitialData sol ω₀ θ₀
  /-- Admissibility at every time. -/
  admissible : ∀ t ∈ lifeSpan T, IsAdmissibleAt k α sol t
  /-- The spatial jets are continuous in space and time. -/
  jets : HasContinuousSpatialJetsOn sol (lifeSpan T)
  /-- The jet equations at the origin at positive times. -/
  origin : ∀ t ∈ lifeSpan T, 0 < t → HasOriginJetEvolutionAt sol cl cω cθ t
  /-- The traces keep their initial values. -/
  traces : ∀ t ∈ lifeSpan T, vorticityXAtOrigin sol t = (∂[(0 : Fin 2)] ω₀) 0 ∧
    temperatureXXAtOrigin sol t = (∂[(0 : Fin 2)] (fun x ↦ (∂[(0 : Fin 2)] θ₀) x)) 0

/-- A solution, a candidate energy component `W₁` and a horizon `T₀`: the objects of the bootstrap
on `[0, T₀]`. -/
structure SplitHistory (P : FrozenProfile) (D : FiniteRankData) where
  /-- The solution. -/
  sol : VorticityStreamFields
  /-- The energy component `W₁`. -/
  remainder : ℝ → PerturbationState
  /-- The horizon `T₀`. -/
  horizon : ℝ

namespace SplitHistory

variable {P : FrozenProfile} {D : FiniteRankData} (S : SplitHistory P D)

/-- The perturbation `W(t)` of the solution from the profile. -/
def perturbation (t : ℝ) : PerturbationState :=
  Boussinesq.BoundaryBlowup.perturbation P S.sol t

/-- The coefficients `a_m(W₁(s), W(s))` of the modes. -/
def coefficient (m : D.Mode) (s : ℝ) : ℝ :=
  D.coefficient P (S.remainder s) (S.perturbation s) m

/-- The finite-rank part `Ŵ₂(t)` of (4.19). -/
def finiteRankPart (t : ℝ) : PerturbationState :=
  Boussinesq.BoundaryBlowup.finiteRankPart P D S.remainder S.perturbation t

/-- The residual operator `𝓡(t)` of (4.20). -/
def residual (t : ℝ) : PerturbationState :=
  residualOperator P D S.coefficient t

/-- The stream function `ψ(t) = ψ_sol(t) - ψ̄` of the perturbation. -/
def stream (t : ℝ) : ℝ^2 → ℝ :=
  perturbationStream P S.sol t

/-- The stream function `ψ₁(t) = ψ(t) - Ψ̂₂(t)` of `W₁`. -/
def remainderStream (t : ℝ) : ℝ^2 → ℝ :=
  fun y ↦ S.stream t y - finiteRankStream P D S.remainder S.perturbation t y

/-- The vector field `(U, V)` of the combined velocity `U = u(ω + ε̄)` of (5.93). -/
def velocity (t : ℝ) : ℝ^2 → ℝ^2 :=
  P.modifiedVelocityField (S.stream t)

/-- The forcing `RH_j` of `∂ₜW₁ⱼ + (b_N + U)·∇W₁ⱼ = d^N_j W₁ⱼ + RH_j`: the forcing of the modified
system (5.104) plus the transport of `W₁ⱼ` by `U`, which the modified nonlinearity contains. -/
def holderForcing (j : Fin 3) (x : ℝ^2) (t : ℝ) : ℝ :=
  P.modifiedForcing D.approx (S.remainder t) (S.perturbation t) (S.finiteRankPart t) (S.residual t)
      (S.remainderStream t) (S.stream t) j x +
    transportTerm (P.modifiedVelocity (S.stream t) .u) (P.modifiedVelocity (S.stream t) .v)
      ((S.remainder t).component j) x

/-- The energy `E₄(W₁(t), W(t))`. -/
def energy (t : ℝ) : ℝ≥0∞ :=
  energy₄ (S.remainder t) (S.perturbation t)

/-- The forcings of the sixteen components of `E₄` along the history, with the derivatives and the
jumps of the strain kernels of the modes. -/
def componentForcing (B : Budgets D) : (c : EnergyComponent) → c.Point → ℝ → ℝ :=
  P.componentForcing D B S.remainder S.perturbation S.finiteRankPart S.residual S.remainderStream
    S.stream S.velocity S.holderForcing (fun m ↦ deriv (D.kernel none m))
    (fun m ↦ strainAtOrigin (D.jump m).omega)

/-- **The split on the horizon**: the coefficients are continuous on `[0, T₀]` and
`W₁ = W - Ŵ₂` there. -/
structure IsSplit : Prop where
  /-- The coefficients are continuous on `[0, T₀]`. -/
  continuousOn_coefficient : ∀ m, ContinuousOn (S.coefficient m) (Icc 0 S.horizon)
  /-- `W₁ = W - Ŵ₂` on `[0, T₀]`. -/
  eq_sub : ∀ t ∈ Icc 0 S.horizon, S.remainder t = S.perturbation t - S.finiteRankPart t

/-- **The nonlinear bounds at the time `t`**: the ratios, the ratios of the strain-free part and
the strain-free gradient of the combined velocity `U` (Part I (5.108), (5.115), Appendix D.1.3),
the strain-free velocity `Ũ` and `Ŵ_{2,M}` of the finite-rank nonlinearity (Part I (5.110)), and
the transport, stretching, finite-rank and velocity-increment pieces of the nonlinear Hölder
forcing (Part I (D.14) and Supplementary material I, Sections 8.4-8.5, 8.9), each within its table
of `B`. -/
structure IsNonlinearBounded (B : Budgets D) (t : ℝ) : Prop where
  /-- `|U/x₁|` and `|V/x₂|` within the forcing tables. -/
  transportRatio : ∀ x ∈ quadrant,
    |P.modifiedVelocity (S.stream t) .u x / x 0| ≤ B.forcing.transportRatio 0 x ∧
      |P.modifiedVelocity (S.stream t) .v x / x 1| ≤ B.forcing.transportRatio 1 x
  /-- `|Ũ/x₁|` and `|Ṽ/x₂|` within the forcing tables. -/
  strainFreeRatio : ∀ x ∈ quadrant,
    |(P.modifiedVelocity (S.stream t) .u x - P.modifiedStrain (S.stream t) * x 0) / x 0| ≤
        B.forcing.strainFreeRatio 0 x ∧
      |(P.modifiedVelocity (S.stream t) .v x + P.modifiedStrain (S.stream t) * x 1) / x 1| ≤
        B.forcing.strainFreeRatio 1 x
  /-- `|U_x - U_x(0)|`, `|V_x|` and `|U_y|` within the forcing tables. -/
  strainFreeGradient : ∀ x ∈ quadrant,
    |P.modifiedVelocity (S.stream t) .ux x - P.modifiedStrain (S.stream t)| ≤
        B.forcing.strainFreeGradient 0 x ∧
      |P.modifiedVelocity (S.stream t) .vx x| ≤ B.forcing.strainFreeGradient 1 x ∧
      |P.modifiedVelocity (S.stream t) .uy x| ≤ B.forcing.strainFreeGradient 2 x
  /-- `|Ũ|` and `|Ṽ|` within the finite-rank tables. -/
  strainFreeVelocity : ∀ x ∈ quadrant,
    |P.modifiedVelocity (S.stream t) .u x - P.modifiedStrain (S.stream t) * x 0| ≤
        B.finiteRankNonlinear.velocity 0 x ∧
      |P.modifiedVelocity (S.stream t) .v x + P.modifiedStrain (S.stream t) * x 1| ≤
        B.finiteRankNonlinear.velocity 1 x
  /-- `|Ŵ_{2,j,M}|` within the finite-rank tables. -/
  strainFlow : ∀ x ∈ quadrant, ∀ j,
    |(strainFlowTerm (S.finiteRankPart t)).component j x| ≤ B.finiteRankNonlinear.strainFlow j x
  /-- The transport piece `μ_{h,j} |δ(T_{d,N}(ψⱼ) W₁ⱼ ψⱼ) gⱼ|` of (D.14b) on the ordered pairs. -/
  holderTransport : ∀ j, ∀ x ∈ quadrant, ∀ z ∈ quadrant, x 0 ≤ z 0 → x ≠ z →
    (holderScale j : ℝ) *
      |(holderWeightTransport j (S.velocity t) x *
            ((S.remainder t).component j x * holderWeight j x) -
          holderWeightTransport j (S.velocity t) z *
            ((S.remainder t).component j z * holderWeight j z)) * holderGap j (x - z)| ≤
      (B.nonlinearHolder P).transport j x z
  /-- The stretching piece `μ_{h,j} gⱼ |δ(N_{W₁,j} ψⱼ)|` of (D.14c) on the ordered pairs. -/
  holderStretch : ∀ j, ∀ x ∈ quadrant, ∀ z ∈ quadrant, x 0 ≤ z 0 → x ≠ z →
    (holderScale j : ℝ) * holderGap j (x - z) *
      |(stretchTerm (P.modifiedVelocity (S.stream t)) (P.modifiedStrain (S.stream t))
            (S.remainder t)).component j x * holderWeight j x -
        (stretchTerm (P.modifiedVelocity (S.stream t)) (P.modifiedStrain (S.stream t))
            (S.remainder t)).component j z * holderWeight j z| ≤
      (B.nonlinearHolder P).stretch j x z
  /-- The finite-rank piece `μ_{h,j} gⱼ |δ(N_{Ŵ₂,j} ψⱼ)|` of (D.14d)-(D.14e) on the ordered
  pairs. -/
  holderFiniteRank : ∀ j, ∀ x ∈ quadrant, ∀ z ∈ quadrant, x 0 ≤ z 0 → x ≠ z →
    (holderScale j : ℝ) * holderGap j (x - z) *
      |(jetCorrectedVelocityTerm (P.modifiedVelocity (S.stream t)) (P.modifiedStrain (S.stream t))
            (S.finiteRankPart t)).component j x * holderWeight j x -
        (jetCorrectedVelocityTerm (P.modifiedVelocity (S.stream t))
            (P.modifiedStrain (S.stream t)) (S.finiteRankPart t)).component j z *
          holderWeight j z| ≤
      (B.nonlinearHolder P).finiteRank j x z
  /-- The increments `|U(x) - U(z)|`, `|V(x) - V(z)|` on the ordered pairs. -/
  velocityIncrement : ∀ x ∈ quadrant, ∀ z ∈ quadrant, x 0 ≤ z 0 → x ≠ z →
    |P.modifiedVelocity (S.stream t) .u x - P.modifiedVelocity (S.stream t) .u z| ≤
        (B.nonlinearHolder P).velocityIncrement x z 0 ∧
      |P.modifiedVelocity (S.stream t) .v x - P.modifiedVelocity (S.stream t) .v z| ≤
        (B.nonlinearHolder P).velocityIncrement x z 1

end SplitHistory

end Boussinesq.BoundaryBlowup
