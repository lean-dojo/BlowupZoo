/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.Boussinesq.VorticityStream.Normalization
public import PDE.Fluid.Boussinesq.HalfPlane.LifeSpan
public import BoussinesqBlowup.Boundary.Interfaces.Energy
public import BoussinesqBlowup.Boundary.Interfaces.FiniteRank
public import BoussinesqBlowup.Boundary.Interfaces.ProfileSpec
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.MetricSpace.Holder

/-!
# The stability and blowup statements for 2D Boussinesq

## Motivation

What do the conclusions of the headline theorems say as propositions: which data are admitted,
what is a solution of the rescaled equations, what does "stays near the profile" mean, and what
is blowup? (question `bb-proved`; the class of data is part of question `bb-assumed`)

## The idea

These are the statements of Chen and Hou, Part I, Theorems 3 and 4 and the blowup statement that
follows them, for the half-plane Boussinesq system in the vorticity-stream form of PDEAtlas
(`PDE.Fluid.Boussinesq.VorticityStream`): clockwise vorticity, `u = (-ψ_y, ψ_x)`, `-Δψ = ω`,
`ψ = 0` on the boundary, `ω_t + u·∇ω = θ_x`, `θ_t + u·∇θ = 0`.

* `IsNormalizedRescaledSolutionOn`: a classical solution of the dynamic rescaling equations
  (2.8) with the normalization (2.9) and continuous rates, whose stream functions are the
  half-plane stream functions of its vorticity (`IsHalfPlaneStream`) and whose supports are
  bounded uniformly on compact intervals of times.
* `IsAdmissibleData k α ω₀ θ₀`: the data of Theorem 4: `ω₀ ∈ C^{k,α}`, `θ₀ ∈ C^{k+1,α}`, the
  symmetry (Sym), and compact support. Theorem 4 as printed does not require compact support, but
  its proof does (Lemma 4.7 and (4.47)), and the blowup statement only uses compactly
  supported data. The condition `∂_x ω₀(0) ≠ 0` of (4.47) follows from `E_in < E_*`, since the
  energy forces `ω₀ - ω̄` to vanish to order more than two at the origin.
* `NonlinearStability P`: Part I, Theorem 3 with the closeness quantified as in Theorem 4,
  `E_in(ω₀ - ω̄, θ₀ₓ - θ̄ₓ, θ₀ᵧ - θ̄ᵧ) < E_*`: the solution is global in rescaled time and stays
  within `200 E_*` of the profile in `ω, θ_x, θ_y` and within `100 E_*` in `u_x(0)` and `c_ω`.
* `FiniteRankStability P D`: Part I, Theorem 4: in addition, the perturbation splits as
  `W = W₁ + Ŵ₂` with the finite-rank data `D` and `E₄(W₁(t), W(t)) < E_*` for all `t ≥ 0`.
* `FiniteTimeBlowup`: smooth compactly supported data with the symmetry (Sym) whose classical
  finite-energy solution of the physical system blows up in finite time.

The data `(ω₀, θ₀)` of Theorems 3 and 4 are the full fields at time zero, and `E_in` is evaluated
on their difference from the profile.

## Main results

* `IsHolderClass`, `IsAdmissibleData`, `IsAdmissibleAt`: the class `C^{k,α}`, the admissible
  data and the admissible class at one time (definitions).
* `IsNormalizedRescaledSolutionOn`, `HasInitialData`: the solutions of the normalized rescaled
  equations and their initial values (definitions).
* `perturbation`, `initialPerturbation`, `StaysNearProfile`: the perturbation
  `(ω - ω̄, θ_x - θ̄_x, θ_y - θ̄_y)` and the closeness to the profile at one time (definitions).
* `NonlinearStability`, `FiniteRankStability`, `FiniteTimeBlowup`: the three statements
  (definitions; each is a proposition, stated for all admissible data or as the existence of
  data and of a solution).

## Relations

The energy is `energy₄` (`Interfaces/Energy.lean`), the split `IsFiniteRankSplit`
(`Interfaces/FiniteRank.lean`), the symmetry `IsSymmetricData` (`Interfaces/ProfileSpec.lean`),
the stream function `IsHalfPlaneStream` (`Interfaces/Velocity.lean`). The classical solutions,
the rescaled equations and the normalization are of PDEAtlas.

`Stability/FiniteRankStability.lean` proves `FiniteRankStability` and `NonlinearStability` from
the bundle (`finiteRankStability_of_certificates`, `nonlinearStability_of_certificates`), and
`Blowup/FiniteTime.lean` proves `FiniteTimeBlowup` (`finiteTimeBlowup_of_certificates`).
`Statement.lean` and `Outline.lean` state and prove the headline theorems with these
propositions. `Analysis/InitialData.lean` proves the remark on `∂_x ω₀(0) ≠ 0`.

## What stays open

This module has definitions only. The three statements are proved elsewhere, as results
conditional on the hypotheses `P.Spec`, `D.Spec P B`, `VelocityEstimates P D B` and
`NumericalBounds P D B`.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Filter MeasureTheory Set IncompressibleFlow PDE.Common
open scoped ENNReal NNReal Topology ContDiff

set_option linter.missingDocs true

/-- The Hölder class `C^{k,α}` on `ℝ^2`: `k` times continuously differentiable with an
`α`-Hölder `k`-th derivative. -/
def IsHolderClass (k : ℕ) (α : ℝ≥0) (f : ℝ^2 → ℝ) : Prop :=
  ContDiff ℝ k f ∧ ∃ C : ℝ≥0, HolderWith C α (iteratedFDeriv ℝ k f)

/-- The admissible initial data of Part I, Theorem 4, with the compact support that its proof
uses (Lemma 4.7 and (4.47)): `ω₀ ∈ C^{k,α}`, `θ₀ ∈ C^{k+1,α}`, the symmetry (Sym) and compact
support. -/
structure IsAdmissibleData (k : ℕ) (α : ℝ≥0) (ω₀ θ₀ : ℝ^2 → ℝ) : Prop where
  /-- `ω₀ ∈ C^{k,α}`. -/
  vorticity_holder : IsHolderClass k α ω₀
  /-- `θ₀ ∈ C^{k+1,α}`. -/
  temperature_holder : IsHolderClass (k + 1) α θ₀
  /-- The symmetry (Sym). -/
  symmetric : IsSymmetricData ω₀ θ₀
  /-- The vorticity has compact support. -/
  vorticity_compact : HasCompactSupport ω₀
  /-- The temperature has compact support. -/
  temperature_compact : HasCompactSupport θ₀

/-- A classical solution of the dynamic rescaling equations of Part I (2.8) with the rates
`c_l`, `c_ω`, `c_θ` fixed by the normalization (2.9) at every time, whose stream function is at
every time the half-plane stream function of the vorticity. The rates are continuous in time, and
the supports are bounded uniformly on compact intervals of times; both hold for the solutions of
local well-posedness, the clock `t(τ) = ∫ exp ∫ c_ω` of the dynamic rescaling needs the first, and
uniqueness is stated in the class of the second. -/
structure IsNormalizedRescaledSolutionOn (sol : VorticityStreamFields)
    (spatialRate vorticityRate temperatureRate : ℝ → ℝ) (times : Set ℝ) : Prop where
  /-- Classical regularity of the fields. -/
  regularity : HasClassicalVorticityStreamRegularityOn sol times
  /-- The rescaled vorticity and temperature equations on the upper half-plane. -/
  equations : SatisfiesRescaledScalarEquationsOn sol spatialRate vorticityRate temperatureRate
    upperHalfPlane times
  /-- The stream function is the half-plane stream function of the vorticity. -/
  stream : ∀ t ∈ times,
    IsHalfPlaneStream (fun x ↦ sol.vorticity x t) (fun x ↦ sol.streamFunction x t)
  /-- The normalization (2.9). -/
  normalization : ∀ t ∈ times,
    SatisfiesRescalingNormalizationAt sol spatialRate vorticityRate temperatureRate t
  /-- The dilation rate is continuous in time. -/
  spatialRate_continuousOn : ContinuousOn spatialRate times
  /-- The vorticity rate is continuous in time. -/
  vorticityRate_continuousOn : ContinuousOn vorticityRate times
  /-- The supports are bounded uniformly on compact intervals of times. -/
  support : HalfPlane.HasBoundedSupportOn sol times

/-- The fields take the initial values `(ω₀, θ₀)` on the closed upper half-plane. -/
def HasInitialData (sol : VorticityStreamFields) (ω₀ θ₀ : ℝ^2 → ℝ) : Prop :=
  ∀ x : ℝ^2, 0 ≤ x 1 → sol.vorticity x 0 = ω₀ x ∧ sol.temperature x 0 = θ₀ x

/-- The perturbation `W(t) = (ω - ω̄, θ_x - θ̄_x, θ_y - θ̄_y)` of a solution from the profile,
Part I (2.20). -/
def perturbation (P : FrozenProfile) (sol : VorticityStreamFields) (t : ℝ) :
    PerturbationState :=
  PerturbationState.ofScalars (fun x ↦ sol.vorticity x t - P.vorticity x)
    (fun x ↦ sol.temperature x t - P.temperature x)

/-- The initial perturbation `(ω₀ - ω̄, θ₀ₓ - θ̄ₓ, θ₀ᵧ - θ̄ᵧ)` of Theorem 4. -/
def initialPerturbation (P : FrozenProfile) (ω₀ θ₀ : ℝ^2 → ℝ) : PerturbationState :=
  PerturbationState.ofScalars (fun x ↦ ω₀ x - P.vorticity x) (fun x ↦ θ₀ x - P.temperature x)

/-- The conclusion of Part I, Theorems 3 and 4 at one rescaled time:
`‖ω - ω̄‖, ‖θ_x - θ̄_x‖, ‖θ_y - θ̄_y‖ < 200 E_*` on the upper half-plane and
`|u_x(t, 0) - ū_x(0)|, |c̄_ω - c_ω(t)| < 100 E_*`. -/
structure StaysNearProfile (P : FrozenProfile) (sol : VorticityStreamFields)
    (vorticityRate : ℝ → ℝ) (t : ℝ) : Prop where
  /-- The vorticity stays within `200 E_*`. -/
  vorticity_lt : supNormOn upperHalfPlane (perturbation P sol t).omega <
    ENNReal.ofReal (200 * energyThreshold)
  /-- The horizontal temperature gradient stays within `200 E_*`. -/
  eta_lt : supNormOn upperHalfPlane (perturbation P sol t).eta <
    ENNReal.ofReal (200 * energyThreshold)
  /-- The vertical temperature gradient stays within `200 E_*`. -/
  xi_lt : supNormOn upperHalfPlane (perturbation P sol t).xi <
    ENNReal.ofReal (200 * energyThreshold)
  /-- The strain at the origin stays within `100 E_*`. -/
  strain_lt : |tangentialVelocityXAtOrigin sol t - originLimit (P.velocityDeriv 0 0)| <
    100 * (energyThreshold : ℝ)
  /-- The vorticity rate stays within `100 E_*`. -/
  vorticityRate_lt : |P.vorticityRate - vorticityRate t| < 100 * (energyThreshold : ℝ)

/-- The admissible class at one time: the fields at time `t` are admissible data. -/
def IsAdmissibleAt (k : ℕ) (α : ℝ≥0) (sol : VorticityStreamFields) (t : ℝ) : Prop :=
  IsAdmissibleData k α (fun x ↦ sol.vorticity x t) (fun x ↦ sol.temperature x t)

/-- **Part I, Theorem 3** (with the closeness of Theorem 4, `E_in < E_*`): for admissible data
`(ω₀, θ₀)` with `E_in(ω₀ - ω̄, θ₀ₓ - θ̄ₓ, θ₀ᵧ - θ̄ᵧ) < E_*`, `k ≥ 5` and `α ∈ (0, 1)`, the
normalized rescaled equations have a global classical solution from `(ω₀, θ₀)` that stays
admissible, has the dilation rate `c_l(t) = c̄_l`, and stays near the profile `P` at every time
`t ≥ 0`. -/
def NonlinearStability (P : FrozenProfile) : Prop :=
  ∀ (k : ℕ) (α : ℝ≥0) (ω₀ θ₀ : ℝ^2 → ℝ), 5 ≤ k → 0 < α → α < 1 →
    IsAdmissibleData k α ω₀ θ₀ →
    energy₄ (initialPerturbation P ω₀ θ₀) (initialPerturbation P ω₀ θ₀) <
      ENNReal.ofReal energyThreshold →
    ∃ (sol : VorticityStreamFields) (cl cω cθ : ℝ → ℝ),
      IsNormalizedRescaledSolutionOn sol cl cω cθ (Ici 0) ∧ HasInitialData sol ω₀ θ₀ ∧
        ∀ t, 0 ≤ t → IsAdmissibleAt k α sol t ∧ cl t = P.spatialRate ∧
          StaysNearProfile P sol cω t

/-- **Part I, Theorem 4**: under the hypotheses of `NonlinearStability`, the global solution
also splits as `W = W₁ + Ŵ₂` with the finite-rank data `D` (Part I (4.21)), and
`E₄(W₁(t), W(t)) < E_*` for all `t ≥ 0` (Part I (5.122)). -/
def FiniteRankStability (P : FrozenProfile) (D : FiniteRankData) : Prop :=
  ∀ (k : ℕ) (α : ℝ≥0) (ω₀ θ₀ : ℝ^2 → ℝ), 5 ≤ k → 0 < α → α < 1 →
    IsAdmissibleData k α ω₀ θ₀ →
    energy₄ (initialPerturbation P ω₀ θ₀) (initialPerturbation P ω₀ θ₀) <
      ENNReal.ofReal energyThreshold →
    ∃ (sol : VorticityStreamFields) (cl cω cθ : ℝ → ℝ),
      IsNormalizedRescaledSolutionOn sol cl cω cθ (Ici 0) ∧ HasInitialData sol ω₀ θ₀ ∧
        (∀ t, 0 ≤ t → IsAdmissibleAt k α sol t ∧ cl t = P.spatialRate ∧
          StaysNearProfile P sol cω t) ∧
        ∃ W₁ : ℝ → PerturbationState, IsFiniteRankSplit P D (perturbation P sol) W₁ ∧
          ∀ t, 0 ≤ t → energy₄ (W₁ t) (perturbation P sol t) < ENNReal.ofReal energyThreshold

/-- **Finite-time blowup of 2D Boussinesq on the half-plane** (Part I, Theorem 1 and the last
sentence of Theorems 3 and 4): there are smooth compactly supported data `(ω₀, θ₀)` with the
symmetry (Sym), a time `T > 0` and a classical solution of the physical system on `[0, T)` from
these data that has finite energy, `u(t) ∈ L²(ℝ²₊)`, bounded vorticity and smooth fields on the
closed upper half-plane at every time `t < T`, and whose vorticity is unbounded as `t → T⁻`.
Finite energy also pins the velocity: two classical stream functions of the same vorticity differ
by a harmonic function vanishing on the boundary, and an `L²` gradient forces that function to
vanish. -/
def FiniteTimeBlowup : Prop :=
  ∃ ω₀ θ₀ : ℝ^2 → ℝ, ContDiff ℝ ∞ ω₀ ∧ ContDiff ℝ ∞ θ₀ ∧ HasCompactSupport ω₀ ∧
    HasCompactSupport θ₀ ∧ IsSymmetricData ω₀ θ₀ ∧
    ∃ T : ℝ, 0 < T ∧ ∃ sol : VorticityStreamFields,
      IsClassicalVorticityStreamSolutionOn sol (Ico 0 T) ∧ HasInitialData sol ω₀ θ₀ ∧
      (∀ t ∈ Ico 0 T,
        MemLp (fun x ↦ vorticityStreamVelocity sol x t) 2 (volume.restrict upperHalfPlane) ∧
        supNormOn upperHalfPlane (fun x ↦ sol.vorticity x t) < ⊤ ∧
        ContDiffOn ℝ ∞ (fun x ↦ sol.vorticity x t) {x | 0 ≤ x 1} ∧
        ContDiffOn ℝ ∞ (fun x ↦ sol.temperature x t) {x | 0 ≤ x 1}) ∧
      Tendsto (fun t ↦ supNormOn upperHalfPlane (fun x ↦ sol.vorticity x t)) (𝓝[<] T) (𝓝 ⊤)

end Boussinesq.BoundaryBlowup
