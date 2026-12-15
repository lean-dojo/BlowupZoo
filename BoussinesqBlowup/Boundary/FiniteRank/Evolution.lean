/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.FiniteRank.Split
public import BoussinesqBlowup.Boundary.Interfaces.Certificates
public import PDE.Analysis.Evolution.FiniteRankResponse.Separated

/-!
# The evolution of `Ŵ₂` and the residual operator with the stopping jump

## Motivation

Which equation in time does the finite-rank part `Ŵ₂` solve, and which equation does that leave
for `W₁ = W - Ŵ₂`? This module defines the residual operator `𝓡` and proves Part I (4.21b) and
(4.21a) with right time derivatives at every time `t ≥ 0`, the stopping times of the approximate
solutions included (step 2 of the outline, the finite-rank split; the equation of `W₁` is the
input of step 3; question `bb-steps`).

## The idea

For coefficients `a_m`, the finite-rank part `Ŵ₂(t) = ∑_m ∫₀ᵗ a_m(s) F̂_m(t - s) ds` satisfies
Part I (4.21b),

`∂_t Ŵ₂ = ∑_m a_m(t) F̄_m + ∑_m ∫₀ᵗ a_m(s) 𝓛F̂_m(t - s) ds + 𝓡(t)`,

where `∑_m a_m F̄_m = 𝓚₁(W₁) + 𝓚₂(W₁) + NF(W)` for the coefficients of the split (Part I (4.16)
and (4.18)) and `𝓡 = 𝓡_l + 𝓡_nl` is the residual operator of Part I (4.20) written with the
stopping jump explicit (Part II (3.35)-(3.36)):

`𝓡(t) = ∑_m [a_m(t) (F̂_m(0) - F̄_m) + ∫₀ᵗ a_m(s) ((∂_t - 𝓛) F̂_m)(t - s) ds`
`        + 1_{T_m ≤ t} a_m(t - T_m) (F̂_m(T_m) - F̂_m(T_m⁻))]`.

The mechanism is the derivative of a Duhamel integral, at each point and for each component. The
derivative in `t` of `∫₀ᵗ a(s) F̂_m(t - s) ds` is `a(t) F̂_m(0) + ∫₀ᵗ a(s) ∂_τF̂_m(t - s) ds`, plus
`a(t - T_m)` times the jump of `F̂_m` once `t` has reached the stopping time `T_m`. With
`∂_τF̂_m = 𝓛F̂_m + (∂_τ - 𝓛)F̂_m` and `F̂_m(0) = F̄_m + (F̂_m(0) - F̄_m)` these are the three terms
of (4.21b) for one mode; the sum over the modes is (4.21b). The equation (4.21a) of `W₁` is the
equation of `W` minus (4.21b).

The approximate solutions are assumed in the weak form `FiniteRankData.HasWeakEvolution`: each
component at each point is the integral of its time derivative from time zero plus the stopping
jump, with an integrable evolution residual. This is the form of the solutions of the paper,
which are piecewise cubic in time and only Lipschitz at the block boundaries (Part II,
Section 3.4). It gives the right time derivative of `Ŵ₂` at every `t ≥ 0`. At `t = T_m` the two
one-sided derivatives differ by `a_m(0)` times the jump, so the statements are for the right
derivative.

The stopping-time convention: the jump term of `𝓡` carries the right-continuous indicator
`1_{T_m ≤ t}`. At `t = T_m` it is `a_m(0) J_m`, the jump part of the right time derivative of
`Ŵ₂`, so that `𝓡` is the forcing of the right-derivative form of (4.21a) at every `t ≥ 0`, the
stopping times included. Away from the stopping times it agrees with `1_{T_m < t}`.

The linear part is kept mode by mode here. For approximate solutions with a separated
representation, `FiniteRankData.SeparatedSolution.linearPart_eq` identifies it with `𝓛(Ŵ₂, Ψ̂₂)`,
which gives (4.21b) as printed.

## Main results

* `FiniteRankData.HasWeakEvolution`: the weak form of `(∂_t - 𝓛) F̂_m = E_m + J_m δ_{T_m}` for the
  approximate solutions (definition). `SpaceTimeCertificates.hasWeakEvolution`: it follows from
  the space-time certificates (all data with the hypothesis `SpaceTimeCertificates`).
* `residualOperator`: the residual operator `𝓡`, the sum over the modes of
  `FiniteRankData.residualTerm` (definitions).
* `FiniteRankData.rangeForcing` and `FiniteRankData.linearPart`: the terms `∑_m a_m(t) F̄_m` and
  `∑_m ∫₀ᵗ a_m(s) 𝓛F̂_m(t - s) ds` of (4.21b) (definitions). `rangeForcing_coefficient`: for the
  coefficients of the split the first is `𝓚₁(W₁) + 𝓚₂(W₁) + NF(W)` (all data and states).
* `FiniteRankData.HasWeakEvolution.duhamel_deriv_eq`: the rearrangement of the derivative of the
  Duhamel integral of one mode into the three terms of (4.21b) (all data with the weak evolution,
  all coefficients continuous on `[0, t]`).
* `FiniteRankData.HasWeakEvolution.hasDerivWithinAt_sum_duhamel`: (4.21b) with the right time
  derivative at every `t ≥ 0`, the stopping times included (all data with the weak evolution, all
  coefficients continuous on `[0, u]` with `t < u`).
  `FiniteRankData.HasWeakEvolution.hasDerivWithinAt_duhamel` is the statement for one mode.
* `FiniteRankData.HasWeakEvolution.hasDerivWithinAt_finiteRankPart`: (4.21b) for the coefficients
  of a split, and `FiniteRankData.HasWeakEvolution.hasDerivWithinAt_sub_finiteRankPart`: the
  resulting equation (4.21a) of `W₁ = W - Ŵ₂` (all `W₁` and `W` whose coefficients are
  continuous on `[0, u]` with `t < u`).

## Relations

The Duhamel term, the coefficients of the split and the evolution residual are `duhamel`,
`FiniteRankData.coefficient` and `FrozenProfile.evolutionResidual` (`Interfaces/FiniteRank.lean`);
the jump is `FiniteRankData.jump` (`Interfaces/Certificates.lean`). The derivative of a scalar
Duhamel integral whose kernel has one jump is
`PDE.Analysis.Evolution.hasDerivWithinAt_integral_smul_of_hasDerivWithJump` of PDEAtlas. Each
statement for a split is the statement for general coefficients applied to the coefficients of
the split.

Later modules use the results as follows. `FiniteRank/LocalResidualOperator.lean` bounds the
local part of `residualOperator`. `FiniteRank/Operator.lean` identifies
`FiniteRankData.linearPart` with `𝓛(Ŵ₂, Ψ̂₂)`. `FiniteRank/Tendency.lean` uses
`FiniteRankData.HasWeakEvolution.duhamel_deriv_eq` for the right side of (4.21b) at a fixed
time. `Stability/ModifiedSystem.lean` uses `rangeForcing_coefficient` for the forcing of the
modified system of `W₁`. `Stability/SplitEvolution.lean` uses the equation (4.21a) along a split
(`SplitHistory.IsSplit.hasDerivWithinAt_remainder`); the equations of the components of the
energy along characteristics start from it. For 3D Euler,
`EulerBlowup/Boundary/Stability/SplitEvolution.lean` uses
`FiniteRankData.HasWeakEvolution.hasDerivWithinAt_sum_duhamel` with the modified coefficients.
Only this module uses the statement for one mode.

## What stays open

The weak evolution `FiniteRankData.HasWeakEvolution` of the approximate solutions is a hypothesis
of every derivative statement here. The bundle provides it
(`SpaceTimeCertificates.hasWeakEvolution`) from the fields `SpaceTimeSpec.hasDerivWithJump`,
`SpaceTimeSpec.integrableOn_evolutionResidual` and `SpaceTimeBounds.stoppingTime_pos`. The
continuity in time of the coefficients is a hypothesis, and so is the time derivative of `W` in
the equation of `W₁`. This module does not identify the linear part with `𝓛Ŵ₂` and does not
bound `𝓡`.

## References

Chen and Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler equations with
smooth data I: Analysis*, arXiv:2210.07191, (4.16)-(4.21) and the footnote on the stopping
jump; *II: Rigorous Numerics*, arXiv:2305.05660v3, (3.35)-(3.36).
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open MeasureTheory Set Filter PDE.Analysis.Evolution
open scoped Interval Topology

set_option linter.missingDocs true

namespace FrozenProfile

variable (P : FrozenProfile)

/-- A component of the evolution residual is the time derivative of the component minus the
component of `𝓛`. -/
theorem evolutionResidual_component (F : ℝ → PerturbationState) (Ψ : ℝ → ℝ^2 → ℝ) (t : ℝ)
    (j : Fin 3) (x : ℝ^2) :
    (P.evolutionResidual F Ψ t).component j x =
      deriv (fun s ↦ (F s).component j x) t - (P.linearizedOperator (F t) (Ψ t)).component j x := by
  fin_cases j <;> rfl

end FrozenProfile

namespace FiniteRankData

variable (D : FiniteRankData) (P : FrozenProfile)

/-- The weak form of `(∂_t - 𝓛) F̂_m = E_m + J_m δ_{T_m}` for the approximate solutions: the
stopping times are positive; each component at each point is the integral from time zero of its
time derivative, plus the jump `F̂_m(T_m) - F̂_m(T_m⁻)` after `T_m`; and the evolution residual
`E_m` is integrable on every `[0, T]`. This is all that the evolution of `Ŵ₂` uses of the time
dependence of the modes; the modes need not be differentiable in time at every time. -/
structure HasWeakEvolution : Prop where
  /-- The stopping times are positive. -/
  stoppingTime_pos : ∀ m, 0 < D.stoppingTime m
  /-- The integrated form of the time derivative with the stopping jump. -/
  hasDerivWithJump : ∀ m j (x : ℝ^2),
    HasDerivWithJump (fun τ ↦ (D.solution m τ).component j x)
      (fun τ ↦ deriv (fun s ↦ (D.solution m s).component j x) τ) (D.stoppingTime m)
      ((D.jump m).component j x)
  /-- The evolution residual is integrable on every `[0, T]`. -/
  integrableOn_evolutionResidual : ∀ m j (x : ℝ^2) T,
    IntegrableOn
      (fun τ ↦ (P.evolutionResidual (D.solution m) (D.solutionStream m) τ).component j x)
      (Icc 0 T)

variable {D P} in
/-- The space-time certificates give the weak evolution of the approximate solutions. This is how
the bundle provides the hypothesis of the derivative statements of this module. Proof: the three
fields are the fields `stoppingTime_pos`, `hasDerivWithJump` and `integrableOn_evolutionResidual`
of the certificates. -/
theorem _root_.Boussinesq.BoundaryBlowup.SpaceTimeCertificates.hasWeakEvolution
    {strainDamping : ℝ} {b : SpaceTimeBudget D} (h : SpaceTimeCertificates P D strainDamping b) :
    D.HasWeakEvolution P where
  stoppingTime_pos := h.stoppingTime_pos
  hasDerivWithJump := h.hasDerivWithJump
  integrableOn_evolutionResidual := h.integrableOn_evolutionResidual

/-- The contribution of one mode to the residual operator: the initial mismatch, the Duhamel
integral of the evolution residual, and the stopping jump with the right-continuous indicator
`1_{T_m ≤ t}`. -/
def residualTerm (a : D.Mode → ℝ → ℝ) (m : D.Mode) (t : ℝ) : PerturbationState :=
  a m t • (D.solution m 0 - D.range P m) +
    duhamel (a m) (P.evolutionResidual (D.solution m) (D.solutionStream m)) t +
    if D.stoppingTime m ≤ t then a m (t - D.stoppingTime m) • D.jump m else 0

/-- The linear operator applied mode by mode to the Duhamel formula:
`∑_m ∫₀ᵗ a_m(s) 𝓛F̂_m(t - s) ds`. -/
def linearPart (a : D.Mode → ℝ → ℝ) (t : ℝ) : PerturbationState :=
  ∑ m, duhamel (a m) (fun τ ↦ P.linearizedOperator (D.solution m τ) (D.solutionStream m τ)) t

/-- The finite-rank forcing `∑_m a_m(t) F̄_m`; for the coefficients of a split it is
`𝓚₁(W₁) + 𝓚₂(W₁) + NF(W)` of Part I (4.16) and (4.18). -/
def rangeForcing (a : D.Mode → ℝ → ℝ) (t : ℝ) : PerturbationState :=
  ∑ m, a m t • D.range P m

end FiniteRankData

/-- **The residual operator of Part I (4.20)**, with the stopping jump explicit:
`𝓡(t) = ∑_m [a_m(t)(F̂_m(0) - F̄_m) + ∫₀ᵗ a_m(s) ((∂_t - 𝓛)F̂_m)(t - s) ds`
`+ 1_{T_m ≤ t} a_m(t - T_m)(F̂_m(T_m) - F̂_m(T_m⁻))]`, with the right-continuous indicator of the
right time derivative. -/
def residualOperator (P : FrozenProfile) (D : FiniteRankData) (a : D.Mode → ℝ → ℝ) (t : ℝ) :
    PerturbationState :=
  ∑ m, D.residualTerm P a m t

/-- For the coefficients of the split, the finite-rank forcing is
`c_ω(ω₁) f̄_{c_ω} + ∑ᵢ aᵢ(ω₁) F̄ᵢ + ∑_k a_{nl,k}(W) F̄_k` with the ranges `F̄_k` of the nonlinear
modes, that is `𝓚₁(W₁) + 𝓚₂(W₁) + NF(W)` when the coefficients agree on the directions of each
mode (`sum_smul_nonlinearModeRange`). `FrozenProfile.Spec.finiteRankRemainderDeriv_eq` uses it
to recognise the finite-rank terms in the equation of `W₁`. Proof: the sum over the modes, written
out for the strain mode, the modes of the velocity approximation and the nonlinear modes. -/
theorem rangeForcing_coefficient (P : FrozenProfile) (D : FiniteRankData)
    (W₁ W : ℝ → PerturbationState) (t : ℝ) :
    D.rangeForcing P (fun m s ↦ D.coefficient P (W₁ s) (W s) m) t =
      strainAtOrigin (W₁ t).omega • P.strainRange +
        (∑ i, D.approx.functional i (W₁ t).omega • P.modeRange D.approx i) +
        ∑ k : Fin 2, P.nonlinearFunctional (W t) k.castSucc • nonlinearModeRange k := by
  simp only [FiniteRankData.rangeForcing, Fintype.sum_sum_type, Fintype.sum_option]
  rfl

/-- The derivative of the Duhamel integral of one mode, rearranged: for the weak evolution of the
mode and coefficients continuous on `[0, t]`, `a(t) F̂_m(0) + ∫₀ᵗ a(s) ∂_τF̂_m(t - s) ds` plus the
jump term with `1_{T_m ≤ t}` is `a(t) F̄_m + ∫₀ᵗ a(s) 𝓛F̂_m(t - s) ds` plus the residual term of the
mode. This is the algebraic step of (4.21b): the derivative statements for one mode and
`FiniteRankData.HasWeakEvolution.tendency_component_eq` use it. Proof: the time derivative of the
mode is `𝓛F̂_m` plus the evolution residual, each integrable against `a` on `[0, t]`, and
`a(t) F̂_m(0) = a(t) F̄_m + a(t) (F̂_m(0) - F̄_m)`. -/
theorem FiniteRankData.HasWeakEvolution.duhamel_deriv_eq {P : FrozenProfile}
    {D : FiniteRankData} (hE : D.HasWeakEvolution P) {a : ℝ → ℝ} (m : D.Mode) {t : ℝ} (ht : 0 ≤ t)
    (ha : ContinuousOn a (Icc 0 t)) (j : Fin 3) (x : ℝ^2) :
    (a t • D.range P m +
        duhamel a (fun τ ↦ P.linearizedOperator (D.solution m τ) (D.solutionStream m τ)) t +
        D.residualTerm P (fun _ ↦ a) m t).component j x =
      a t • (D.solution m 0).component j x +
        (∫ s in 0..t, a s • deriv (fun s ↦ (D.solution m s).component j x) (t - s)) +
        if D.stoppingTime m ≤ t then a (t - D.stoppingTime m) • (D.jump m).component j x
        else 0 := by
  set κ' : ℝ → ℝ := fun τ ↦ deriv (fun s ↦ (D.solution m s).component j x) τ
  set E : ℝ → ℝ := fun τ ↦
    (P.evolutionResidual (D.solution m) (D.solutionStream m) τ).component j x
  set Λ : ℝ → ℝ := fun τ ↦
    (P.linearizedOperator (D.solution m τ) (D.solutionStream m τ)).component j x
  -- by the definition of the evolution residual, `∂_τF̂_m = 𝓛F̂_m + E_m` at the point
  have hκ' : κ' = fun τ ↦ Λ τ + E τ := by
    funext τ
    simp only [κ', Λ, E, FrozenProfile.evolutionResidual_component]
    ring
  -- the integrals of the derivative split into the linear part and the residual
  have hrefl : ∀ g : ℝ → ℝ, IntegrableOn g (Icc 0 t) →
      IntervalIntegrable (fun s ↦ a s * g (t - s)) volume 0 t := fun g hg ↦
    intervalIntegrable_mul_comp_sub ht hg ha
  have hEi := hrefl E (hE.integrableOn_evolutionResidual m j x t)
  have hκi := hrefl κ' ((hE.hasDerivWithJump m j x).integrableOn t)
  have hΛi : IntervalIntegrable (fun s ↦ a s * Λ (t - s)) volume 0 t := by
    have : (fun s ↦ a s * Λ (t - s)) = fun s ↦ a s * κ' (t - s) - a s * E (t - s) := by
      funext s
      rw [hκ']
      ring
    rw [this]
    exact hκi.sub hEi
  have hint : (∫ s in 0..t, a s • κ' (t - s)) =
      (∫ s in 0..t, a s * Λ (t - s)) + ∫ s in 0..t, a s * E (t - s) := by
    rw [← intervalIntegral.integral_add hΛi hEi]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [κ', Λ, E, FrozenProfile.evolutionResidual_component, smul_eq_mul]
    ring
  rw [hint]
  -- the ranges cancel: `a(t) F̄_m + a(t) (F̂_m(0) - F̄_m) = a(t) F̂_m(0)`
  simp only [FiniteRankData.residualTerm, PerturbationState.add_component,
    PerturbationState.smul_component, PerturbationState.sub_component, Pi.add_apply,
    Pi.smul_apply, Pi.sub_apply, duhamel_component, smul_eq_mul, Λ, E]
  split_ifs
  · simp only [PerturbationState.smul_component, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [PerturbationState.zero_component, Pi.zero_apply]
    ring

/-- **Part I (4.21b) for one mode, from the right.** For coefficients `a` continuous on `[0, u]`
and `0 ≤ t < u`, the stopping time included, a component of `∫₀ᵗ a(s) F̂_m(t - s) ds` has the right
time derivative `a(t) F̄_m + ∫₀ᵗ a(s) 𝓛F̂_m(t - s) ds` plus the residual term of the mode, whose
jump term is `a(0) J_m` at `t = T_m`. The sum over the modes is `hasDerivWithinAt_sum_duhamel`.
Proof: the right derivative of a Duhamel integral whose kernel has one jump,
`PDE.Analysis.Evolution.hasDerivWithinAt_integral_smul_of_hasDerivWithJump` of PDEAtlas, and the
rearrangement `duhamel_deriv_eq`. -/
theorem FiniteRankData.HasWeakEvolution.hasDerivWithinAt_duhamel {P : FrozenProfile}
    {D : FiniteRankData} (hE : D.HasWeakEvolution P) {a : ℝ → ℝ} {u : ℝ}
    (ha : ContinuousOn a (Icc 0 u)) (m : D.Mode) {t : ℝ} (ht : 0 ≤ t) (htu : t < u) (j : Fin 3)
    (x : ℝ^2) :
    HasDerivWithinAt (fun τ ↦ (duhamel a (D.solution m) τ).component j x)
      ((a t • D.range P m +
          duhamel a (fun τ ↦ P.linearizedOperator (D.solution m τ) (D.solutionStream m τ)) t +
          D.residualTerm P (fun _ ↦ a) m t).component j x) (Ici t) t := by
  have hd := hasDerivWithinAt_integral_smul_of_hasDerivWithJump (hE.hasDerivWithJump m j x)
    (hE.stoppingTime_pos m) ha ht htu
  have hfun : (fun τ ↦ (duhamel a (D.solution m) τ).component j x) =
      fun τ ↦ ∫ s in 0..τ, a s • (D.solution m (τ - s)).component j x := by
    funext τ
    simp [duhamel_component]
  rw [hfun]
  exact hd.congr_deriv
    (hE.duhamel_deriv_eq m ht (ha.mono (Icc_subset_Icc_right htu.le)) j x).symm

/-- **Part I (4.21b) from the right.** For coefficients continuous on `[0, u]` and
`0 ≤ t < u`, the stopping times included, a component of `Ŵ₂(t) = ∑_m ∫₀ᵗ a_m(s) F̂_m(t - s) ds`
has the right time derivative `∑_m a_m(t) F̄_m + ∑_m ∫₀ᵗ a_m(s) 𝓛F̂_m(t - s) ds + 𝓡(t)`, with the
jump terms `1_{T_m ≤ t} a_m(t - T_m) J_m` of `𝓡`. This is the general form of the right-derivative
statements; the split of 3D Euler uses it with its modified coefficients. Proof: the sum over
the modes of `hasDerivWithinAt_duhamel`. -/
theorem FiniteRankData.HasWeakEvolution.hasDerivWithinAt_sum_duhamel {P : FrozenProfile}
    {D : FiniteRankData} (hE : D.HasWeakEvolution P) {a : D.Mode → ℝ → ℝ} {u : ℝ}
    (ha : ∀ m, ContinuousOn (a m) (Icc 0 u)) {t : ℝ} (ht : 0 ≤ t) (htu : t < u) (j : Fin 3)
    (x : ℝ^2) :
    HasDerivWithinAt (fun τ ↦ (∑ m, duhamel (a m) (D.solution m) τ).component j x)
      ((D.rangeForcing P a t + D.linearPart P a t + residualOperator P D a t).component j x)
      (Ici t) t := by
  have h := HasDerivWithinAt.fun_sum (u := Finset.univ)
    fun m _ ↦ hE.hasDerivWithinAt_duhamel (ha m) m ht htu j x
  convert h using 1
  · funext τ
    simp only [PerturbationState.sum_component, Finset.sum_apply]
  · simp only [FiniteRankData.rangeForcing, FiniteRankData.linearPart, residualOperator,
      ← Finset.sum_add_distrib, PerturbationState.sum_component, Finset.sum_apply]
    rfl

/-- **Part I (4.21b) for the split, from the right.** With the coefficients of the split continuous
on `[0, u]` and `0 ≤ t < u`, the right time derivative of `Ŵ₂` is
`𝓚₁(W₁) + 𝓚₂(W₁) + NF(W) + ∑_m ∫₀ᵗ a_m(s) 𝓛F̂_m(t - s) ds + 𝓡(W₁, W)(t)`, the stopping times
included. The equation of `W₁` from the right is its consequence. Proof:
`hasDerivWithinAt_sum_duhamel` for these coefficients. -/
theorem FiniteRankData.HasWeakEvolution.hasDerivWithinAt_finiteRankPart {P : FrozenProfile}
    {D : FiniteRankData} (hE : D.HasWeakEvolution P) {W₁ W : ℝ → PerturbationState} {u : ℝ}
    (hc : ∀ m, ContinuousOn (fun s ↦ D.coefficient P (W₁ s) (W s) m) (Icc 0 u)) {t : ℝ}
    (ht : 0 ≤ t) (htu : t < u) (j : Fin 3) (x : ℝ^2) :
    HasDerivWithinAt (fun τ ↦ (finiteRankPart P D W₁ W τ).component j x)
      ((D.rangeForcing P (fun m s ↦ D.coefficient P (W₁ s) (W s) m) t +
          D.linearPart P (fun m s ↦ D.coefficient P (W₁ s) (W s) m) t +
          residualOperator P D (fun m s ↦ D.coefficient P (W₁ s) (W s) m) t).component j x)
      (Ici t) t :=
  hE.hasDerivWithinAt_sum_duhamel hc ht htu j x

/-- **Part I (4.21a) from the right.** If `W₁ = W - Ŵ₂` on a right neighbourhood of `t ≥ 0` and a
component of `W` has the right time derivative `w'` at `t`, then the component of `W₁` has the right
derivative `w'` minus the right side of (4.21b), the stopping times included: this is the
right-derivative form of the equation of `W₁` that the transport estimates use
(`SplitHistory.IsSplit.hasDerivWithinAt_remainder`). Proof: the right derivative of `W` minus the
right derivative of `Ŵ₂` from `hasDerivWithinAt_finiteRankPart`. -/
theorem FiniteRankData.HasWeakEvolution.hasDerivWithinAt_sub_finiteRankPart {P : FrozenProfile}
    {D : FiniteRankData} (hE : D.HasWeakEvolution P) {W₁ W : ℝ → PerturbationState} {u : ℝ}
    (hc : ∀ m, ContinuousOn (fun s ↦ D.coefficient P (W₁ s) (W s) m) (Icc 0 u)) {t : ℝ}
    (ht : 0 ≤ t) (htu : t < u)
    (heq : ∀ᶠ τ in 𝓝[≥] t, W₁ τ = W τ - finiteRankPart P D W₁ W τ) (j : Fin 3) (x : ℝ^2)
    {w' : ℝ} (hW : HasDerivWithinAt (fun τ ↦ (W τ).component j x) w' (Ici t) t) :
    HasDerivWithinAt (fun τ ↦ (W₁ τ).component j x)
      (w' - (D.rangeForcing P (fun m s ↦ D.coefficient P (W₁ s) (W s) m) t +
          D.linearPart P (fun m s ↦ D.coefficient P (W₁ s) (W s) m) t +
          residualOperator P D (fun m s ↦ D.coefficient P (W₁ s) (W s) m) t).component j x)
      (Ici t) t := by
  refine (hW.sub (hE.hasDerivWithinAt_finiteRankPart hc ht htu j x)).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [heq] with τ hτ
    rw [hτ, PerturbationState.sub_component, Pi.sub_apply]
    rfl
  · rw [heq.self_of_nhdsWithin self_mem_Ici, PerturbationState.sub_component, Pi.sub_apply]
    rfl

end Boussinesq.BoundaryBlowup
