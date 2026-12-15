/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.Boussinesq.VorticityStream.Normalization
public import PDE.Fluid.Boussinesq.VorticityStream.DynamicRescaling.Basic
public import PDE.Fluid.Boussinesq.HalfPlane.LifeSpan
public import PDE.Fluid.Boussinesq.HalfPlane.Solution
public import BoussinesqBlowup.Boundary.Interfaces.Energy
public import BoussinesqBlowup.Boundary.Interfaces.FiniteRank
public import BoussinesqBlowup.Boundary.Interfaces.ProfileSpec
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Stability and blowup for the inviscid, unforced 2D Boussinesq equations in the upper half-plane

## Motivation

What do the conclusions of the headline theorems say as propositions: which data are admitted,
what is a solution of the rescaled equations, what does "stays near the profile" mean, and what
is blowup? (question `bb-proved`; the class of data is part of question `bb-assumed`)

## The idea

These are the statements of Chen and Hou, Part I, Theorems 1, 3 and 4, for the half-plane
Boussinesq system in the vorticity-stream form of PDEAtlas
(`PDE.Fluid.Boussinesq.VorticityStream`): clockwise vorticity, `u = (-ψ_y, ψ_x)`, `-Δψ = ω`,
`ψ = 0` on the boundary, `ω_t + u·∇ω = θ_x`, `θ_t + u·∇θ = 0`.

* `IsNormalizedRescaledSolutionOn`: a classical solution of the dynamic rescaling equations
  (2.8) with the normalization (2.9) and continuous rates, whose stream functions are the
  half-plane stream functions of its vorticity (`IsHalfPlaneStream`) and whose supports are
  bounded uniformly on compact intervals of times.
* `IsAdmissibleData k α ω₀ θ₀`: the data of Theorems 3 and 4: `ω₀ ∈ C^{k,α}`,
  `θ₀ ∈ C^{k+1,α}`, the symmetry (Sym), and compact support of `ω₀` and `θ₀` on the whole plane.
  The version of 9 December 2026 of Part I prints Theorems 3 and 4 for such data, `C_c^{k,α}` and
  `C_c^{k+1,α}`, and its proof uses the compact support: the propagation of compact support
  after (4.47) (Section 4.4.1) and Lemma 4.7. No local theory for
  data without compact support is proved here. (4.47) asks it of `ω₀` and `∇θ₀`; with
  `θ₀(0, x₂) = 0` this is the same as for `ω₀` and `θ₀`. The version of 9 December 2026 also
  asks `∂_x ω₀(0) ≠ 0`, the condition of (4.47); Lean does not assume it, since it follows from
  `E_in < E_*`: the energy forces `ω₀ - ω̄` to vanish to order more than two at the origin
  (`IsAdmissibleData.partialDeriv_vorticity_ne_zero`). Dropping it admits no further data.
* `NonlinearStability P`: the stability of Part I, Theorem 3, the first conjunct of its headline
  in `Statement.lean`, whose "sufficiently close in `E_in`" is realized by the smallness of
  Theorem 4, `E_in(ω₀ - ω̄, θ₀ₓ - θ̄ₓ, θ₀ᵧ - θ̄ᵧ) < E_*`: the solution is
  global in rescaled time, is the only solution of its class from the data
  (`IsUniqueRescaledSolution`, "the corresponding solution" of the theorem), and stays within
  `200 E_*` of the profile in `ω, θ_x, θ_y` and within `100 E_*` in `u_x(0)` and `c_ω`.
* `FiniteRankStability P D`: the stability of Part I, Theorem 4, the first conjunct of its
  headline: in addition, the perturbation splits as
  `W = W₁ + Ŵ₂` with the finite-rank data `D`, the split is unique on `[0, ∞)`, and
  `E₄(W₁(t), W(t)) < E_*` for all `t ≥ 0`.
* The last sentence of Theorems 3 and 4, smooth compactly supported data whose physical solution
  blows up, is `FiniteTimeBlowup`; the headlines of `Statement.lean` conjoin it in the form of
  Theorem 1, `StableBlowup P`, from which it follows.
* `StableBlowup P`: Part I, Theorem 1 as printed: there is `δ > 0` such that the smooth
  compactly supported data with the symmetry (Sym) within `δ` of the profile in the weighted
  `C^{1/2}` norm `E₃` of (5.59) (`IsNearProfileData`) form a nonempty family, and the solution
  from every datum of the family blows up in finite time `T`, is classical with finite energy and
  smooth fields on `[0, T)`, has the Green stream function and supports bounded on compact
  intervals of times, is the only solution of that class from the datum (`IsUniqueSolution`), and
  after the dynamic rescaling stays near the profile, with the bounds of Theorem 3, up to `T`
  (`BlowsUpNearProfile`).
* `StableBlowupInEnergy P`: the same with the closeness `E_in < E_*` of Theorem 4
  (`IsBlowupData`), the reading of Theorem 1 through Theorems 3 and 4. Both are proved; `E₃` and
  `E_in` are equivalent on smooth data (`Blowup/InitialEnergyNorm.lean`).
* `FiniteTimeBlowup`: an existence-only corollary: smooth compactly supported data with the
  symmetry (Sym) whose classical finite-energy solution of the physical system blows up in finite
  time. It says nothing on the closeness of the data, the uniqueness or the rescaling.

The data `(ω₀, θ₀)` of Theorems 1, 3 and 4 are the full fields at time zero, and `E_in` is
evaluated on their difference from the profile.

## Main results

* `IsHolderClass`, `IsAdmissibleData`, `IsAdmissibleAt`: the class `C^{k,α}`, the admissible
  data and the admissible class at one time (definitions).
* `IsNormalizedRescaledSolutionOn`, `HasInitialData`: the solutions of the normalized rescaled
  equations and their initial values (definitions).
* `perturbation`, `initialPerturbation`, `StaysNearProfile`: the perturbation
  `(ω - ω̄, θ_x - θ̄_x, θ_y - θ̄_y)` and the closeness to the profile at one time (definitions).
* `IsNearProfileData`, `IsBlowupData`, `BlowsUpNearProfile`: the data of Theorem 1 near the
  profile in `E₃` and in `E_in`, and the blowup near the profile from one datum (definitions).
* `IsUniqueRescaledSolution`: the solution is the only one of the normalized admissible class
  from its data (definition).
* `IsUniqueSolution`: the physical solution is the only one from its data of the class of the
  half-plane uniqueness theorem, `HalfPlane.IsSolutionOn` (definition).
* `NonlinearStability`, `FiniteRankStability`, `StableBlowup`, `StableBlowupInEnergy`: the
  stability of Theorems 3 and 4, which their headlines conjoin with the last sentence, and
  Theorem 1 in `E₃` and in `E_in` (definitions; each is a proposition about all admissible data,
  and the last two also say that their family of data is nonempty).
* `FiniteTimeBlowup`: the existence of one datum whose solution blows up (definition).

## Relations

The energy is `energy₄` (`Interfaces/Energy.lean`), the split `IsFiniteRankSplit`
(`Interfaces/FiniteRank.lean`), the symmetry `IsSymmetricData` (`Interfaces/ProfileSpec.lean`),
the stream function `IsHalfPlaneStream` (`Interfaces/Velocity.lean`). The classical solutions,
the class `HalfPlane.IsSolutionOn` of the half-plane uniqueness theorem, the rescaled equations
and the normalization are of PDEAtlas.

`Stability/FiniteRankStability.lean` proves `FiniteRankStability` and `NonlinearStability` from
the bundle (`finiteRankStability_of_certificates`, `nonlinearStability_of_certificates`), and
`Blowup/FiniteTime.lean` proves `StableBlowupInEnergy` (`stableBlowupInEnergy_of_certificates`),
derives `StableBlowup` from it with the comparison of `E₃` and `E_in` of
`Blowup/InitialEnergyNorm.lean` (`StableBlowupInEnergy.stableBlowup`,
`stableBlowup_of_certificates`) and `FiniteTimeBlowup` from `StableBlowup`
(`StableBlowup.finiteTimeBlowup`). The dynamic rescaling of
`BlowsUpNearProfile` (`Boussinesq.DynamicRescalingData`, its laws and its rescaled fields) is of
PDEAtlas.
`Statement.lean` and `Outline.lean` state and prove the headline theorems with these
propositions. `Analysis/InitialData.lean` proves the remark on `∂_x ω₀(0) ≠ 0`.

## What stays open

This module has definitions only. The statements are proved elsewhere, as results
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

/-- The admissible initial data of Part I, Theorems 3 and 4, with the compact support that their
proof uses (the propagation of compact support after (4.47) and Lemma 4.7) and that the version of
9 December 2026 prints: `ω₀ ∈ C^{k,α}`, `θ₀ ∈ C^{k+1,α}`, the symmetry (Sym) and compact support
of `ω₀` and `θ₀` as functions on the whole plane. The condition `∂_x ω₀(0) ≠ 0` that this version
asks is not a field: it follows from finite `E_in`
(`IsAdmissibleData.partialDeriv_vorticity_ne_zero`). -/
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

/-- The five bounds that Part I, Theorems 3 and 4 share, at one rescaled time:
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

/-- `sol` is the only solution from `(ω₀, θ₀)` of the class: every solution `sol'` of the
normalized rescaled equations on a life span `[0, T)` (`IsNormalizedRescaledSolutionOn`) with the
data `(ω₀, θ₀)` that is admissible in some `C^{k,α}`, `k ≥ 2`, at every time of `[0, T)` agrees
with `sol` on the closed upper half-plane at every time of `[0, T)`. This is "the corresponding
solution" of Part I, Theorems 3 and 4. -/
def IsUniqueRescaledSolution (sol : VorticityStreamFields) (ω₀ θ₀ : ℝ^2 → ℝ) : Prop :=
  ∀ (k : ℕ) (α : ℝ≥0) (T : ℝ≥0∞) (sol' : VorticityStreamFields) (cl cω cθ : ℝ → ℝ), 2 ≤ k →
    IsNormalizedRescaledSolutionOn sol' cl cω cθ (HalfPlane.lifeSpan T) →
    HasInitialData sol' ω₀ θ₀ → (∀ t ∈ HalfPlane.lifeSpan T, IsAdmissibleAt k α sol' t) →
    ∀ t ∈ HalfPlane.lifeSpan T, ∀ x : ℝ^2, 0 ≤ x 1 →
      sol'.vorticity x t = sol.vorticity x t ∧ sol'.temperature x t = sol.temperature x t

/-- **Part I, Theorem 3**, its stability part (the first conjunct of the headline): for
admissible data `(ω₀, θ₀)` (the symmetry (Sym), `ω₀ ∈ C^{k,α}` and `θ₀ ∈ C^{k+1,α}` with `k ≥ 5`
and `α ∈ (0, 1)`, and compact support) close to the profile `P` in the energy `E_in` of (5.125),
the normalized rescaled equations have a global classical
solution from `(ω₀, θ₀)`, the only one of its class (`IsUniqueRescaledSolution`), that stays
admissible, has the dilation rate `c_l(t) = c̄_l`, and stays near `P` at every time `t ≥ 0`.

The printed "sufficiently close to the profile in the energy `E_in`" is realized by the smallness
of Theorem 4, `E_in(ω₀ - ω̄, θ₀ₓ - θ̄ₓ, θ₀ᵧ - θ̄ᵧ) < E_*`. Since `E_in(W₀) = E₄(W₀, W₀)` for the
split with `Ŵ₂ = 0` (Part I, after (5.125)), it is the hypothesis on `energy₄` below. The last
sentence of Theorem 3, smooth data whose physical solution blows up, is `FiniteTimeBlowup`; the
headline `StabilityFromBounds` conjoins its stronger form `StableBlowup` (Theorem 1). -/
def NonlinearStability (P : FrozenProfile) : Prop :=
  ∀ (k : ℕ) (α : ℝ≥0) (ω₀ θ₀ : ℝ^2 → ℝ), 5 ≤ k → 0 < α → α < 1 →
    IsAdmissibleData k α ω₀ θ₀ →
    energy₄ (initialPerturbation P ω₀ θ₀) (initialPerturbation P ω₀ θ₀) <
      ENNReal.ofReal energyThreshold →
    ∃ (sol : VorticityStreamFields) (cl cω cθ : ℝ → ℝ),
      IsNormalizedRescaledSolutionOn sol cl cω cθ (Ici 0) ∧ HasInitialData sol ω₀ θ₀ ∧
        IsUniqueRescaledSolution sol ω₀ θ₀ ∧
        ∀ t, 0 ≤ t → IsAdmissibleAt k α sol t ∧ cl t = P.spatialRate ∧
          StaysNearProfile P sol cω t

/-- **Part I, Theorem 4**, its stability part (the first conjunct of the headline): under the
hypotheses of `NonlinearStability`, the global solution, the
only one of its class (`IsUniqueRescaledSolution`), also splits as `W = W₁ + Ŵ₂` with the
finite-rank data `D` (Part I (4.21)), the split is unique (every split `W₁'` of the same
perturbation agrees with `W₁` at all times `t ≥ 0`, so `W₁, Ŵ₂` is "the solution to (4.21)" of the
theorem), and `E₄(W₁(t), W₁(t) + Ŵ₂(t)) = E₄(W₁(t), W(t)) < E_*` for all `t ≥ 0` (Part I
(5.123)). Its last sentence is the same as that of Theorem 3, and the
headline `FiniteRankStabilityFromBounds` conjoins `StableBlowup` in the same way. -/
def FiniteRankStability (P : FrozenProfile) (D : FiniteRankData) : Prop :=
  ∀ (k : ℕ) (α : ℝ≥0) (ω₀ θ₀ : ℝ^2 → ℝ), 5 ≤ k → 0 < α → α < 1 →
    IsAdmissibleData k α ω₀ θ₀ →
    energy₄ (initialPerturbation P ω₀ θ₀) (initialPerturbation P ω₀ θ₀) <
      ENNReal.ofReal energyThreshold →
    ∃ (sol : VorticityStreamFields) (cl cω cθ : ℝ → ℝ),
      IsNormalizedRescaledSolutionOn sol cl cω cθ (Ici 0) ∧ HasInitialData sol ω₀ θ₀ ∧
        IsUniqueRescaledSolution sol ω₀ θ₀ ∧
        (∀ t, 0 ≤ t → IsAdmissibleAt k α sol t ∧ cl t = P.spatialRate ∧
          StaysNearProfile P sol cω t) ∧
        ∃ W₁ : ℝ → PerturbationState, IsFiniteRankSplit P D (perturbation P sol) W₁ ∧
          (∀ W₁' : ℝ → PerturbationState, IsFiniteRankSplit P D (perturbation P sol) W₁' →
            EqOn W₁' W₁ (Ici 0)) ∧
          ∀ t, 0 ≤ t → energy₄ (W₁ t) (perturbation P sol t) < ENNReal.ofReal energyThreshold

/-- **Finite-time blowup from one symmetric datum for the inviscid, unforced 2D Boussinesq
equations in the upper half-plane** (an existence-only
corollary of Part I, Theorem 1, which `StableBlowup` implies; it does not say that the datum is
near the profile, that the solution is unique or that it is nearly self-similar): there are
smooth compactly supported data
`(ω₀, θ₀)` with the symmetry (Sym), a time `T > 0` and a classical solution of the physical system
on `[0, T)` from these data that has finite energy, `u(t) ∈ L²(ℝ²₊)`, bounded vorticity and smooth
fields on the closed upper half-plane at every time `t < T`, and whose vorticity is unbounded as
`t → T⁻`. Finite energy also pins the velocity: two classical stream functions of the same
vorticity differ by a harmonic function vanishing on the boundary, and an `L²` gradient forces
that function to vanish. -/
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

/-- The data of Part I, Theorem 1 near the profile `P`: smooth compactly supported `(ω₀, θ₀)` with
the symmetry (Sym), `ω₀` odd and `θ₀` even in `x₁` with `θ₀(0, x₂) = 0`, whose perturbation is
close to the profile in the energy of Theorem 4,
`E_in(ω₀ - ω̄, θ₀ₓ - θ̄ₓ, θ₀ᵧ - θ̄ᵧ) < E_*`. -/
structure IsBlowupData (P : FrozenProfile) (ω₀ θ₀ : ℝ^2 → ℝ) : Prop where
  /-- The vorticity is smooth. -/
  vorticity_smooth : ContDiff ℝ ∞ ω₀
  /-- The temperature is smooth. -/
  temperature_smooth : ContDiff ℝ ∞ θ₀
  /-- The vorticity has compact support. -/
  vorticity_compact : HasCompactSupport ω₀
  /-- The temperature has compact support. -/
  temperature_compact : HasCompactSupport θ₀
  /-- The symmetry (Sym). -/
  symmetric : IsSymmetricData ω₀ θ₀
  /-- The initial perturbation has energy below the threshold, `E_in < E_*`. -/
  energy_lt : energy₄ (initialPerturbation P ω₀ θ₀) (initialPerturbation P ω₀ θ₀) <
    ENNReal.ofReal energyThreshold

/-- Every solution `sol'` of the physical system on a life span `[0, T')` with the Green stream
function on the closed half-plane and supports bounded on compact intervals of times
(`HalfPlane.IsSolutionOn`) with the data `(ω₀, θ₀)` has, on the closed upper half-plane, the
vorticity and the temperature of `sol` at every time of `[0, T')` before `T`. The predicate
compares the other solutions with `sol` and does not say that `sol` is one; with
`HalfPlane.IsSolutionOn sol (Ico 0 T)` and the data `(ω₀, θ₀)` it says that `sol` is on `[0, T)`
the only solution from `(ω₀, θ₀)` of the class of the half-plane uniqueness theorem. This is
"the solution" of Part I, Theorem 1, in the class of the solution of its proof, as
`IsUniqueRescaledSolution` is "the corresponding solution" of Theorems 3 and 4. -/
def IsUniqueSolution (sol : VorticityStreamFields) (T : ℝ) (ω₀ θ₀ : ℝ^2 → ℝ) : Prop :=
  ∀ (T' : ℝ≥0∞) (sol' : VorticityStreamFields),
    HalfPlane.IsSolutionOn sol' (HalfPlane.lifeSpan T') → HasInitialData sol' ω₀ θ₀ →
    ∀ t ∈ HalfPlane.lifeSpan T', t < T → ∀ x : ℝ^2, 0 ≤ x 1 →
      sol'.vorticity x t = sol.vorticity x t ∧ sol'.temperature x t = sol.temperature x t

/-- The blowup of Part I, Theorem 1 from the data `(ω₀, θ₀)`: a time `T > 0` and a classical
solution of the physical system on `[0, T)` from `(ω₀, θ₀)`, whose stream function is the Green
potential of its vorticity on the closed half-plane and whose supports are bounded on compact
intervals of times (`HalfPlane.IsSolutionOn`), the only solution of that class from the data
(`IsUniqueSolution`), that has finite energy, `u(t) ∈ L²(ℝ²₊)`, bounded vorticity and smooth
fields on the closed upper half-plane at every time `t < T`, and whose vorticity is unbounded as
`t → T⁻`. The blowup is nearly self-similar: a
dynamic rescaling (scales `C_ω, C_l, C_θ` with the laws of (2.6), the rate identity
`c_θ = c_l + 2 c_ω` of (2.7) and `C_θ C_l = C_ω²`, the clock `t(τ)` and the rates) maps the
rescaled times `[0, ∞)` onto `[0, T)`, has the dilation rate `c̄_l` of the profile, its rates are
those of the normalization (2.9) of the rescaled fields, and the rescaled fields stay near the
profile at every rescaled time `τ ≥ 0`, with the bounds of Theorem 3. -/
def BlowsUpNearProfile (P : FrozenProfile) (ω₀ θ₀ : ℝ^2 → ℝ) : Prop :=
  ∃ T : ℝ, 0 < T ∧ ∃ sol : VorticityStreamFields,
    HalfPlane.IsSolutionOn sol (Ico 0 T) ∧ HasInitialData sol ω₀ θ₀ ∧
    IsUniqueSolution sol T ω₀ θ₀ ∧
    (∀ t ∈ Ico 0 T,
      MemLp (fun x ↦ vorticityStreamVelocity sol x t) 2 (volume.restrict upperHalfPlane) ∧
      supNormOn upperHalfPlane (fun x ↦ sol.vorticity x t) < ⊤ ∧
      ContDiffOn ℝ ∞ (fun x ↦ sol.vorticity x t) {x | 0 ≤ x 1} ∧
      ContDiffOn ℝ ∞ (fun x ↦ sol.temperature x t) {x | 0 ≤ x 1}) ∧
    Tendsto (fun t ↦ supNormOn upperHalfPlane (fun x ↦ sol.vorticity x t)) (𝓝[<] T) (𝓝 ⊤) ∧
    ∃ data : DynamicRescalingData, data.physicalTime '' Ici 0 = Ico 0 T ∧
      ∀ τ, 0 ≤ τ → SatisfiesDynamicRescalingLawsAt data τ ∧
        SatisfiesRescalingNormalizationAt (dynamicallyRescaledFields data sol) data.spatialRate
          data.vorticityRate data.temperatureRate τ ∧
        data.spatialRate τ = P.spatialRate ∧
        StaysNearProfile P (dynamicallyRescaledFields data sol) data.vorticityRate τ

/-- Part I, Theorem 1 for the profile `P` in the reading through Theorems 3 and 4: the data of
Theorem 1 with the closeness `E_in < E_*` of Theorem 4 (`IsBlowupData`: smooth, compactly
supported, with the symmetry (Sym) and `E_in < E_*`) form a nonempty family, and the solution from
every datum of the family blows up in finite time and is nearly self-similar
(`BlowsUpNearProfile`). `StableBlowup` is Theorem 1 with the weighted `C^{1/2}` norm `E₃` for the
norm that the print does not name; neither form is a one-line consequence of the other, and both
are proved (`Blowup/FiniteTime.lean`). -/
def StableBlowupInEnergy (P : FrozenProfile) : Prop :=
  (∃ ω₀ θ₀ : ℝ^2 → ℝ, IsBlowupData P ω₀ θ₀) ∧
    ∀ ω₀ θ₀ : ℝ^2 → ℝ, IsBlowupData P ω₀ θ₀ → BlowsUpNearProfile P ω₀ θ₀

/-- The data of Part I, Theorem 1 within `δ` of the profile `P` in a weighted `C^{1/2}` norm:
smooth compactly supported `(ω₀, θ₀)` with the symmetry (Sym) whose perturbation
`f = (ω₀ - ω̄, θ₀ₓ - θ̄ₓ, θ₀ᵧ - θ̄ᵧ)` has `E₃(f) < δ`. The energy `E₃` of (5.59) is the weighted
`C^{1/2}` norm of the energy method: the maximum of the weighted sup norms of the components with
the weights `φᵢ`, `φ_{g,i}` and of `ω₀ - ω̄` with `φ₄`, and of the weighted Hölder seminorms
`[fᵢ ψᵢ]_{C^{1/2}_{gᵢ}}` of (2.82), with the scales of (5.25), (5.32) and (5.59). -/
structure IsNearProfileData (P : FrozenProfile) (δ : ℝ) (ω₀ θ₀ : ℝ^2 → ℝ) : Prop where
  /-- The vorticity is smooth. -/
  vorticity_smooth : ContDiff ℝ ∞ ω₀
  /-- The temperature is smooth. -/
  temperature_smooth : ContDiff ℝ ∞ θ₀
  /-- The vorticity has compact support. -/
  vorticity_compact : HasCompactSupport ω₀
  /-- The temperature has compact support. -/
  temperature_compact : HasCompactSupport θ₀
  /-- The symmetry (Sym). -/
  symmetric : IsSymmetricData ω₀ θ₀
  /-- The initial perturbation is within `δ` of zero in the weighted `C^{1/2}` norm `E₃`. -/
  norm_lt : energy₃ (initialPerturbation P ω₀ θ₀) < ENNReal.ofReal δ

/-- **Part I, Theorem 1** for the profile `P`: there is `δ > 0` such that the data of Theorem 1
within `δ` of `P` in the weighted `C^{1/2}` norm `E₃` (`IsNearProfileData`: smooth, compactly
supported, with the symmetry (Sym)) form a nonempty family, and the solution from every datum of
the family blows up in finite time and is nearly self-similar (`BlowsUpNearProfile`). The
stability of the theorem, "within the same symmetry class, the blowup is stable for initial data
`(∇θ₀, ω₀)` close to `(∇θ̄, ω̄)` in some weighted `C^{1/2}` norm", is the second clause. The
paper proves it through Theorems 3 and 4 with `E_in < E_*`; `StableBlowupInEnergy` is that
form. The data are compactly supported, as in the proof ((4.47)), which the print of Theorem 1
does not say: the existence clause asks more than the print, the stability clause covers fewer
data. -/
def StableBlowup (P : FrozenProfile) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ (∃ ω₀ θ₀ : ℝ^2 → ℝ, IsNearProfileData P δ ω₀ θ₀) ∧
    ∀ ω₀ θ₀ : ℝ^2 → ℝ, IsNearProfileData P δ ω₀ θ₀ → BlowsUpNearProfile P ω₀ θ₀

end Boussinesq.BoundaryBlowup
