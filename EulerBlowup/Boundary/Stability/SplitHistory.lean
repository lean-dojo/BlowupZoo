/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.Linearization
public import EulerBlowup.Boundary.Stability.ModifiedEnergy
public import EulerBlowup.Boundary.Support
public import EulerBlowup.Boundary.Stability.RescaledParticleField
public import BoussinesqBlowup.Boundary.Interfaces.WellPosedness

/-!
# Split histories of the rescaled Euler system and the bootstrap assumptions

## Motivation

About which objects are the estimates of the Euler bootstrap stated, and what exactly are
Assumptions 1, 1' and 2 of Part I, Sections 6.4-6.5 in this formalization? This module defines
them, so that every estimate of step 4 has the same hypotheses (steps 4 and 5 of the Euler
outline; question `bb-steps`).

## The idea

The objects of the nonlinear stability argument of Chen and Hou, Part I, Sections 6.4-6.5, for
3D Euler. A split history carries a solution of the rescaled system and a candidate split
`W = W₁ + Ŵ₂` up to a horizon `T₀`. The predicates say, in increasing strength, that the
candidate is the split of Part I (6.89), that the solution comes from admissible data, that its
support is small against the scale (Assumption 1'), and that the flow points outward on the
circle `|x| = ν/2` (Assumption 2). Estimates are stated for the weakest class that they need.

## Main results

* `SplitHistory` (definition): a solution of the rescaled system with its scale `C_l` and rates,
  the profile stream `Ψ̄(t)` of the truncated profile at the scale `C_l(t)`, a candidate `W₁`
  with the rescaled stream `φ₁` of `ω₁`, the half-plane stream `ψ₂` of `Ŵ₂ = W - W₁`, and a
  horizon `T₀`. With the truncated profile `(ω̄₀, θ̄₀)` of `truncatedProfile P χ ν`, the
  definitions `SplitHistory.perturbation`, `SplitHistory.stream`, `SplitHistory.velocity`,
  `SplitHistory.jetCoefficient`, `SplitHistory.nonlinearCoefficient`, `SplitHistory.coefficient`,
  `SplitHistory.finiteRankPart`, `SplitHistory.energy` and `SplitHistory.support` are: the
  perturbation `W(t) = (ω - ω̄₀, θₓ - θ̄₀ₓ, θᵧ - θ̄₀ᵧ)`, its rescaled stream
  `φ(t) = φ_sol(t) - Ψ̄(t)`, the rescaled velocity `u_tot(t)` of the solution (6.13), the jets
  `a^E_nl,j(t)` in the three directions and the coefficients `a^E_nl,k(t)` of the two nonlinear
  modes ((6.89), (6.91)), the coefficients of the modes ((6.89)-(6.90)), the finite-rank part
  `Ŵ₂`, the energy `E_{4,m}(W₁(t), W(t))` of (6.75) and the support size `S(t)` of Definition
  6.2.
* `SplitHistory.IsSplit` (definition): `W₁ = W - Ŵ₂` on `[0, T₀]` with the modified
  coefficients, continuous there, and the streams `φ₁`, `ψ₂` are the rescaled stream of `ω₁`
  and the half-plane stream of `W - W₁`.
* `SplitHistory.IsAdmissible` (definition): the solution is a classical solution of the
  normalized rescaled system on its life span from admissible data of order `k ≥ 5` with
  `E_in,m < E_*`, with the profile streams, the Hölder classes and the symmetry of the slices,
  continuous spatial jets, and a particle field (`IsRescaledParticleField`).
* `SplitHistory.IsSupportSmall` (definition; Assumptions 1 and 1', (6.63), (6.114)):
  `C_l(t)(1 + S(t)) < min(δ, ν₂, 4⁻⁶)`; `S(t)` already contains `S(0)` (Definition 6.2), so the
  maximum `max(S(t), S(0))` of (6.63) is `S(t)`.
* `SplitHistory.IsOutgoing` (definition; Assumption 2, (6.71)): `(c_l x + u_tot)·x > 0` on
  `|x| = ν/2` in the closed upper half-plane, with the transport field of the rescaled
  equations.
* `SplitHistory.IsSupportedHistory` (definition): an admissible split history with `S(0) ≥ ν`
  and Assumption 1' on `[0, T₀]`; the estimates that do not use the outflow on `|x| = ν/2` (the
  weighted class of the vorticity, the velocity, the coefficients of the modes) hold for these.
* `SplitHistory.IsBootstrapHistory` (definition): the premise of the bootstrap: a supported
  history with Assumption 2 on `[0, T₀]`. Assumption 3 (`E_{4,m} < E_*`) is the bootstrap
  assumption of the estimates themselves.
* `SplitHistory.IsSupportedHistory.cl_eq`, `SplitHistory.IsSupportedHistory.delta_pos`,
  `SplitHistory.IsSupportedHistory.horizon_nonneg`, `SplitHistory.IsSplit.energy_zero`: on the
  horizon `c_l = c̄_l`; `δ > 0`; `T₀ ≥ 0`; and `E_{4,m}(W₁(0), W(0)) = E_in,m(W(0))`, since
  `Ŵ₂(0) = 0` (all histories of the stated class).

## Relations

The rescaled system `IsRescaledSolutionOn`, the admissible data `IsAdmissibleData` and the
truncated profile are defined in `Interfaces/Statements.lean`; the support size `supportSize`
in `Support.lean`; the coefficients `modifiedCoefficient` and `nonlinearCoefficient` in
`Linearization.lean`; the energy `modifiedEnergy₄` in `ModifiedEnergy.lean`; the particle field
in `RescaledParticleField.lean`.

Every predicate has instances. `isAdmissible_wallHistory` (`WallHistory.lean`) proves
`SplitHistory.IsAdmissible` for the normalized rescaling of a solution near the wall.
`exists_isSplit_of_continuousScaleFunctionals` (`SplitConstruction.lean`) constructs a split.
`forall_isSupportSmall_and_isOutgoing` (`Persistence.lean`) and `Closing.lean` show that the
solution from admissible data is a bootstrap history on every horizon of its life span. All
modules of step 4 state their estimates for `SplitHistory.IsSupportedHistory` or
`SplitHistory.IsBootstrapHistory`.

## What stays open

Nothing is proved about solutions in this module: it has definitions and four small lemmas.
The existence of the split and of admissible histories is proved in the modules named above.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, Definition 6.2, (6.63), (6.64),
  (6.69), (6.71), (6.89)-(6.92), (6.114).
-/

@[expose] public noncomputable section

open Boussinesq.HalfPlane (Icc_subset_lifeSpan)
namespace Euler.BoundaryBlowup

open Set Boussinesq Boussinesq.BoundaryBlowup
open HalfPlane (lifeSpan)
open scoped ENNReal NNReal

set_option linter.missingDocs true

/-- **A split history of the rescaled Euler system**: a solution with its scale and rates, the
profile streams, a candidate `W₁` with the rescaled stream of its vorticity, the half-plane
stream of `W - W₁`, and a horizon. -/
structure SplitHistory where
  /-- The solution `(ω, θ, φ_sol)` of the rescaled system. -/
  sol : VorticityStreamFields
  /-- The scale `C_l(t)`. -/
  scale : ℝ → ℝ
  /-- The total rate `c_l(t)` of the rescaled equations (profile and perturbation). -/
  cl : ℝ → ℝ
  /-- The total rate `c_ω(t)` of the rescaled equations (profile and perturbation). -/
  cω : ℝ → ℝ
  /-- The total rate `c_θ(t)` of the rescaled equations (profile and perturbation). -/
  cθ : ℝ → ℝ
  /-- The rescaled streams `Ψ̄(t)` of the truncated profile vorticity at the scales `C_l(t)`. -/
  profileStream : ℝ → ℝ^2 → ℝ
  /-- The energy component `W₁`. -/
  remainder : ℝ → PerturbationState
  /-- The rescaled stream `φ₁(t)` of `ω₁(t)`. -/
  remainderStream : ℝ → ℝ^2 → ℝ
  /-- The half-plane stream `ψ₂(t)` of `W(t) - W₁(t)`. -/
  modeStream : ℝ → ℝ^2 → ℝ
  /-- The horizon `T₀`. -/
  horizon : ℝ

namespace SplitHistory

variable (S : SplitHistory) (P : FrozenProfile) (D : FiniteRankData) (χ : ℝ → ℝ) (ν : ℝ)

/-- The perturbation `W(t) = (ω - ω̄₀, θₓ - θ̄₀ₓ, θᵧ - θ̄₀ᵧ)` from the truncated profile. -/
def perturbation (t : ℝ) : PerturbationState :=
  PerturbationState.ofScalars (fun x ↦ S.sol.vorticity x t - (truncatedProfile P χ ν).1 x)
    (fun x ↦ S.sol.temperature x t - (truncatedProfile P χ ν).2 x)

/-- The rescaled stream `φ(t) = φ_sol(t) - Ψ̄(t)` of the perturbation. -/
def stream (t : ℝ) (x : ℝ^2) : ℝ :=
  S.sol.streamFunction x t - S.profileStream t x

/-- The rescaled velocity `u_tot(t) = (-φ_y + (C_l/r) φ, φ_x)` of the solution, Part I (6.13). -/
def velocity (t : ℝ) : ℝ^2 → ℝ^2 :=
  rescaledVelocity (S.scale t) (fun q ↦ S.sol.streamFunction q t)

/-- The jets `a^E_nl,j(t)` of (6.89) and (6.91) in the three directions
`D² = (∂_xy, ∂_xy, ∂_xx)` of the components; the third agrees with the second. -/
def jetCoefficient (j : Fin 3) (t : ℝ) : ℝ :=
  Euler.BoundaryBlowup.nonlinearCoefficient P (truncatedProfile P χ ν) (S.scale t)
    (S.profileStream t) (S.stream t) (S.perturbation P χ ν t)
    (S.perturbation P χ ν t - S.remainder t) (fun x ↦ S.stream t x - S.remainderStream t x)
    (S.modeStream t) j

/-- The coefficients `a^E_nl,k(t)` of the two nonlinear modes, (6.89) and (6.91): the jets of the
first two directions. -/
def nonlinearCoefficient (k : Fin 2) (t : ℝ) : ℝ :=
  S.jetCoefficient P χ ν k.castSucc t

/-- The coefficients of the modes at time `t`, (6.89)-(6.90). -/
def coefficient (m : D.Mode) (t : ℝ) : ℝ :=
  modifiedCoefficient D (S.scale t) (S.remainder t).omega (S.remainderStream t)
    (fun k ↦ S.nonlinearCoefficient P χ ν k t) m

/-- The finite-rank part `Ŵ₂(t) = Σ_m ∫₀ᵗ b_m(s) F̂_m(t - s) ds` with the modes `F̂_m` of the
Boussinesq finite-rank data and the modified coefficients `b_m`, (6.89). -/
def finiteRankPart (t : ℝ) : PerturbationState :=
  D.duhamelSum (S.coefficient P D χ ν) t

/-- The energy `E_{4,m}(W₁(t), W(t))`, (6.75). -/
def energy (t : ℝ) : ℝ≥0∞ :=
  modifiedEnergy₄ ν (S.remainder t) (S.perturbation P χ ν t)

/-- The support size `S(t)` of Definition 6.2 in the cell of period `2`. -/
def support (t : ℝ) : ℝ :=
  supportSize S.sol 2 S.scale t

/-- **The split on the horizon**, Part I (6.89): the coefficients are continuous on `[0, T₀]`,
`W₁ = W - Ŵ₂` there, `φ₁` is the rescaled stream of `ω₁` and `ψ₂` the half-plane stream of
`W - W₁`. Since the coefficients depend on `W₁`, the identity `W₁ = W - Ŵ₂` is a Volterra
equation for `W₁`; this structure states the identity, and the existence of a solution is a
separate statement (Part I, footnote 98 and Section 4.4.3), proved in
`SplitConstruction.lean`. -/
structure IsSplit : Prop where
  /-- The coefficients are continuous on `[0, T₀]`. -/
  continuousOn_coefficient : ∀ m, ContinuousOn (S.coefficient P D χ ν m) (Icc 0 S.horizon)
  /-- `W₁ = W - Ŵ₂` on `[0, T₀]`. -/
  eq_sub : ∀ t ∈ Icc 0 S.horizon,
    S.remainder t = S.perturbation P χ ν t - S.finiteRankPart P D χ ν t
  /-- `φ₁(t)` is the rescaled stream of `ω₁(t)`. -/
  remainderStream : ∀ t ∈ Icc 0 S.horizon,
    IsRescaledStream (S.scale t) (S.remainder t).omega (S.remainderStream t)
  /-- `ψ₂(t)` is the half-plane stream of the vorticity of `W(t) - W₁(t)`. -/
  modeStream : ∀ t ∈ Icc 0 S.horizon,
    IsHalfPlaneStream (S.perturbation P χ ν t - S.remainder t).omega (S.modeStream t)

/-- **An admissible history** for the truncation `(χ, ν)`: a classical solution of the
normalized rescaled system (6.13), (6.69) on the life span `T > 0` from admissible data
`(ω₀, θ₀)` of Theorem 5 of order `k ≥ 5` and exponent `α ∈ (0, 1)`, with support bound `S₀`,
whose perturbation has `E_in,m < E_*` at time zero; the spatial rate is `c̄_l` (6.70); the profile
streams are the rescaled streams
of `ω̄₀` at the scales `C_l(t)`; the slices are in `C^{k,α} × C^{k+1,α}` with `ω` odd and `θ` even
in `x`; the spatial jets are continuous; and the transport field `c_l x + u_tot` has a particle
field, which carries the regularity in time of the velocity that the class of the rescaled system
does not state. -/
structure IsAdmissible (S₀ : ℝ) (k : ℕ) (α : ℝ≥0) (ω₀ θ₀ : ℝ^2 → ℝ) (T : ℝ≥0∞) : Prop where
  /-- The truncation cutoff. -/
  cutoff : IsTruncationCutoff χ
  /-- The order `k ≥ 5`. -/
  order : 5 ≤ k
  /-- The exponent is positive. -/
  exponent_pos : 0 < α
  /-- The exponent is below one. -/
  exponent_lt : α < 1
  /-- The data are admissible. -/
  data : Euler.BoundaryBlowup.IsAdmissibleData ν S₀ k α ω₀ θ₀
  /-- The life span is positive. -/
  lifeSpan_pos : 0 < T
  /-- The solution of the normalized rescaled system on the life span. -/
  solution : IsRescaledSolutionOn S.sol S.scale S.cl S.cω S.cθ (lifeSpan T)
  /-- The initial data. -/
  initial : HasInitialData S.sol ω₀ θ₀
  /-- The spatial rate is the profile rate, `c_l = c̄_l` (Part I (6.70)): the normalization with
  the traces `ω_x(0)`, `θ_xx(0)` of the profile. -/
  spatialRate : ∀ t ∈ lifeSpan T, S.cl t = P.spatialRate
  /-- The initial energy `E_in,m` of the perturbation is below the threshold. -/
  energy_lt : modifiedEnergy ν (S.perturbation P χ ν 0) < ENNReal.ofReal energyThreshold
  /-- The profile streams. -/
  profileStream : ∀ t ∈ lifeSpan T,
    IsRescaledStream (S.scale t) (truncatedProfile P χ ν).1 (S.profileStream t)
  /-- The Hölder classes of the slices. -/
  slices : ∀ t ∈ lifeSpan T, IsHolderClass k α (fun x ↦ S.sol.vorticity x t) ∧
    IsHolderClass (k + 1) α (fun x ↦ S.sol.temperature x t)
  /-- The symmetry of the slices. -/
  symmetric : ∀ t ∈ lifeSpan T, IsTangentiallyOdd (fun x ↦ S.sol.vorticity x t) ∧
    IsTangentiallyEven (fun x ↦ S.sol.temperature x t)
  /-- The spatial jets are continuous in space and time. -/
  jets : HasContinuousSpatialJetsOn S.sol (lifeSpan T)
  /-- The transport field has a particle field. -/
  particleField : ∃ v, IsRescaledParticleField S.sol S.scale S.cl T v

/-- **Assumptions 1 and 1'**, Part I (6.63) and (6.114): `C_l(t)(1 + S(t)) < min(δ, ν₂, 4⁻⁶)`. -/
def IsSupportSmall (ν₂ δ t : ℝ) : Prop :=
  S.scale t * (1 + S.support t) < min δ (min ν₂ (1 / 4 ^ 6))

/-- **Assumption 2**, Part I (6.71): the transport field `c_l x + u_tot` of the rescaled
equations points outward on the circle `|x| = ν/2` of the closed upper half-plane. -/
def IsOutgoing (t : ℝ) : Prop :=
  ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ = ν / 2 →
    0 < (S.cl t * x 0 + rescaledVelocity (S.scale t) (fun q ↦ S.sol.streamFunction q t) x 0) *
        x 0 +
      (S.cl t * x 1 + rescaledVelocity (S.scale t) (fun q ↦ S.sol.streamFunction q t) x 1) * x 1

/-- **A supported history**: an admissible split history whose horizon lies in the life span,
with `S(0) ≥ ν` and Assumption 1' ((6.114): `C_l(t)(1 + S(t)) < min(δ, ν₂, 4⁻⁶)`) on `[0, T₀]`.
The bound `S₀ ≥ ν` of the data is only an upper bound of the support, so the lower bound
`S(0) ≥ ν` of the actual support size is a separate hypothesis. -/
structure IsSupportedHistory (ν₂ δ : ℝ) : Prop where
  /-- The history is admissible and the horizon lies in its life span. -/
  admissible : ∃ (S₀ : ℝ) (k : ℕ) (α : ℝ≥0) (ω₀ θ₀ : ℝ^2 → ℝ) (T : ℝ≥0∞),
    S.IsAdmissible P χ ν S₀ k α ω₀ θ₀ T ∧ S.horizon ∈ lifeSpan T
  /-- The split on the horizon. -/
  split : S.IsSplit P D χ ν
  /-- The support size at time zero is at least `ν`, Part I (6.67) and (6.114). -/
  support_ge : ν ≤ S.support 0
  /-- Assumption 1' on the horizon. -/
  support : ∀ t ∈ Icc 0 S.horizon, S.IsSupportSmall ν₂ δ t

/-- **The premise of the bootstrap**: a supported history with Assumption 2 on `[0, T₀]`. -/
structure IsBootstrapHistory (ν₂ δ : ℝ) : Prop extends S.IsSupportedHistory P D χ ν ν₂ δ where
  /-- Assumption 2 on the horizon. -/
  outgoing : ∀ t ∈ Icc 0 S.horizon, S.IsOutgoing ν t

variable {S P D χ ν}

/-- The spatial rate of a supported history is `c̄_l` on the horizon. -/
theorem IsSupportedHistory.cl_eq {ν₂ δ : ℝ} (h : S.IsSupportedHistory P D χ ν ν₂ δ) {t : ℝ}
    (ht : t ∈ Icc 0 S.horizon) : S.cl t = P.spatialRate := by
  obtain ⟨_, _, _, _, _, _, hA, hT⟩ := h.admissible
  exact hA.spatialRate t (Icc_subset_lifeSpan hT ht)

/-- Assumption 1' at time zero forces `δ > 0`: the scale is positive and `S(0) ≥ 1`. -/
theorem IsSupportedHistory.delta_pos {ν₂ δ : ℝ} (h : S.IsSupportedHistory P D χ ν ν₂ δ) :
    0 < δ := by
  obtain ⟨_, _, _, _, _, _, hA, hT⟩ := h.admissible
  have h0 : (0 : ℝ) ∈ Icc 0 S.horizon := ⟨le_rfl, hT.1⟩
  have hs := h.support 0 h0
  have hpos := hA.solution.scale_pos 0 (Icc_subset_lifeSpan hT h0)
  have hS : 1 ≤ S.support 0 := one_le_supportSize _ _ _ _
  have : 0 < S.scale 0 * (1 + S.support 0) := mul_pos hpos (by linarith)
  exact this.trans (hs.trans_le (min_le_left _ _))

/-- The horizon of a supported history is nonnegative. -/
theorem IsSupportedHistory.horizon_nonneg {ν₂ δ : ℝ} (h : S.IsSupportedHistory P D χ ν ν₂ δ) :
    0 ≤ S.horizon := by
  obtain ⟨_, _, _, _, _, _, _, hT⟩ := h.admissible
  exact hT.1

/-- At time zero `W₁ = W`, since `Ŵ₂(0) = 0`, so `E_{4,m}(W₁(0), W(0)) = E_in,m(W(0))`. -/
theorem IsSplit.energy_zero (h : S.IsSplit P D χ ν) (h0 : 0 ≤ S.horizon) :
    S.energy P χ ν 0 = modifiedEnergy ν (S.perturbation P χ ν 0) := by
  have hW : S.remainder 0 = S.perturbation P χ ν 0 := by
    rw [h.eq_sub 0 ⟨le_rfl, h0⟩, finiteRankPart, FiniteRankData.duhamelSum_zero, sub_zero]
  rw [energy, hW, modifiedEnergy_eq_modifiedEnergy₄]

end SplitHistory

end Euler.BoundaryBlowup
