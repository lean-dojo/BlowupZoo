/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.FarFieldGlue
public import BoussinesqBlowup.Boundary.Stability.RemainderTables
public import BoussinesqBlowup.Boundary.Stability.DecayingWeights
public import BoussinesqBlowup.Boundary.Stability.GrowingWeights
public import BoussinesqBlowup.Boundary.Stability.ScalarComponents
public import BoussinesqBlowup.Boundary.Analysis.EnergyBootstrap
public import BoussinesqBlowup.Boundary.FiniteRank.CoefficientBounds

/-!
# The bootstrap of the energy `E₄` from the certificate bundle

## Motivation

Why does the energy `E₄` stay below the threshold `E_*` on a time interval, once its sixteen
components solve their equations along characteristics and the numerical bounds hold? This
module defines the dampings, the forcings and the budgets of the components and proves the
bootstrap for all histories with these properties (step 4 of the outline, the bootstrap; question
`bb-steps`).

## The idea

Chen and Hou close the nonlinear stability estimate (Part I, Section 5.9.4, (5.122)-(5.123)) by
Lemma A.2 for the sixteen components of `E₄` (`EnergyComponent`), each a solution of its transport
equation or ODE with a damping and a forcing: the weighted modified system (5.104)-(5.107) for
the decaying, axis and growing weights, the two-point equations of Lemma 2.4 for the Hölder
seminorms, and the ODEs (5.68), (5.79), (5.80) of the six scalars. Appendix D.1 bounds the
forcing of each component by a budget that is at most `d E_* - λ E_*` under the bootstrap
assumption. This module assembles these budgets from the estimates of Part I, Section 5 and the
certificate bundle.

Lemma A.2 is a comparison along characteristics with a continuity argument in time. Along a
characteristic a component with coupling `μ` in `E₄` solves `F' = -d F + B`. The bootstrap
assumption at a time `t` is that the running maximum of `E₄` on `[0, t]` is below `E_*`. Suppose
that `E₄` is continuous with `E₄(0) < E_*` and that under this assumption `μ |B| ≤ b` for a
budget with `b ≤ M` and `b ≤ d E_* - ε₀`, at every point of every component, with `ε₀ > 0`. Then
`E₄ < E_*` on the whole interval. The equations are required only on `[ε, T]` for every `ε > 0`,
so they are not needed at `t = 0`.

The common bound `M` of the budgets is the largest of the off-diagonal bound of the tables, the
six scalar budgets and zero; the margin is `ε₀ = λ E_*` with `λ > 0` from `ScalarCertificates`.

## Main results

* `FrozenProfile.componentDamping`, `FrozenProfile.componentForcing`,
  `FrozenProfile.componentBudget`: the dampings, forcings and budgets of the sixteen components;
  `FrozenProfile.scalarForcing`: the forcings of the six scalar ODEs;
  `FrozenProfile.budgetBound`: the common bound of the budgets (construction).
* `FrozenProfile.IsBootstrapState`: the facts about the state at one time that the estimates of
  the forcing use: the split `W = W₁ + Ŵ₂` (`IsSplitState`), the domination of the forcing tables
  (`ForcingBudget.Dominates`), the nonlinear Hölder bound (D.14), and the regularity of the four
  strain pairings (definition).
* `energy₄_lt_of_bootstrap_of_pos`: Lemma A.2 for `E₄` with the equations of the components
  required only at positive times (all histories, dampings, forcings and budgets).
* `FrozenProfile.Spec.energy₄_lt_of_isBootstrapState`: **the bootstrap (5.123)**: if the
  components solve their equations at positive times, `E₄` is continuous with `E₄(0) < E_*`, and
  the state satisfies `IsBootstrapState` with the coefficient bounds (5.89) whenever the running
  maximum of `E₄` is below `E_*`, then `E₄ < E_*` on `[0, T]` (all profiles with `P.Spec`, all
  finite-rank data and budgets with `Certificates P D B`, all histories with these properties).

## Relations

`EnergyComponent` and `energy₄_eq_iSup` are in `Analysis/EnergyBootstrap.lean`;
`energy₄_lt_of_bootstrap_of_pos` is `PDE.Hyperbolic.Transport.bootstrap_lt_of_budget_of_pos` of
PDEAtlas for the family of the components. The bootstrap takes the
three inequalities of each component from earlier modules: `decayBudget` and `axisBudget`
(`Stability/DecayingWeights.lean`), `growBudget` (`Stability/GrowingWeights.lean`),
`FrozenProfile.holder_budget` (`Stability/HolderEstimate.lean`), and for the scalars
`FrozenProfile.scalarBudget_le` with the six bounds of the forcing
`FrozenProfile.Spec.abs_scalarForcing_zero_le_of_certificates` to
`FrozenProfile.abs_scalarForcing_five_le` (`Stability/ScalarComponents.lean`). The inequalities
and the links of the tables on the whole quadrant are `Certificates.inequality`,
`Certificates.decayingWeight`, `Certificates.growingWeight` and `Certificates.holderLinear`
(`Stability/FarFieldGlue.lean`), and `Certificates.coefficient_nonneg` is in
`FiniteRank/CoefficientBounds.lean`.

`SplitHistory.IsSplit.energy_lt` (`Stability/FiniteRankStability.lean`) applies
`FrozenProfile.Spec.energy₄_lt_of_isBootstrapState` to a split of an admissible history; there
the bootstrap state is put together. The equations of the components with these dampings and
forcings are proved in `Stability/TransportComponents.lean`, `Stability/StrainComponents.lean`,
`Stability/Characteristics.lean` and `Stability/ComponentCharacteristics.lean`.
`Stability/BudgetNonneg.lean` proves that the budgets are nonnegative, and
`Stability/Margins.lean` states the inequalities `b ≤ M` and `b ≤ d E_* - ε₀` for the budgets of
the bundle without a state (`Certificates.componentBudget_le`). For 3D Euler, the modules of
`EulerBlowup/Boundary/Stability/` use `FrozenProfile.componentDamping`,
`FrozenProfile.componentBudget` and `FrozenProfile.budgetBound` (for example
`EulerBlowup/Boundary/Stability/Bootstrap.lean` and
`EulerBlowup/Boundary/Stability/OnePointBounds.lean`). No other module uses
`energy₄_lt_of_bootstrap_of_pos`.

## What stays open

The hypotheses of the bootstrap are not proved here: the equations of the components along
characteristics, the continuity of `E₄`, and the bootstrap state with the coefficient bounds
(5.89) under the bootstrap assumption. For a split of an admissible history they are proved in
the modules named above. The inequalities between budgets and dampings are hypotheses: the
bootstrap reads the fields `scalar` and `residual` of `NumericalBounds`, the field `velocity` of
`VelocityEstimates`, and the other fields through the theorems of the bundle named above,
`Certificates.velocityRemainder` (`Stability/RemainderTables.lean`), `Certificates.strain` and
`Certificates.spaceTime`. No budget and no table is computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, Section 5, (5.122)-(5.123),
  Lemma A.2 and Appendix D.1.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open MeasureTheory Set Filter PDE.Hyperbolic.Transport
open scoped ENNReal NNReal Topology

set_option linter.missingDocs true

/-! ### Lemma A.2 for `E₄` from positive times -/

/-- **Part I, Lemma A.2 for `E₄` from positive times**: Lemma A.2 with the
equations of the components required only on `[ε, T]` for every `ε ∈ (0, T]`. If the sixteen
components solve their equations along characteristics there, `E₄` is continuous on `[0, T]` with
`E₄(0) < E_*`, and while the running maximum of `E₄` is below `E_*` the scaled forcing of every
component is at most a budget `b` with `b ≤ M` and `b ≤ d E_* - ε₀`, then `E₄ < E_*` on `[0, T]`.
The bootstrap of the bundle is proved from this form, so it needs no equation at `t = 0`. Proof:
`bootstrap_lt_of_budget_of_pos` of PDEAtlas for the family of the components, with `E₄` as the
supremum of their scaled values (`energy₄_eq_iSup`). -/
theorem energy₄_lt_of_bootstrap_of_pos {W₁ W : ℝ → PerturbationState} {T ε₀ M : ℝ}
    {damp forcing budget : (c : EnergyComponent) → c.Point → ℝ → ℝ}
    (hsol : ∀ ε, 0 < ε → ε ≤ T → ∀ c, SolvesAlongPaths c.domain (damp c) (forcing c)
      (fun p t ↦ c.value (W₁ t) (W t) p) ε T)
    (hE : ContinuousOn (fun t ↦ energy₄ (W₁ t) (W t)) (Icc 0 T))
    (hbudget : ∀ t ∈ Icc 0 T, runningMax (fun t ↦ energy₄ (W₁ t) (W t)) t <
        ENNReal.ofReal energyThreshold → ∀ c, ∀ p ∈ c.domain,
      c.scale * |forcing c p t| ≤ budget c p t ∧ budget c p t ≤ M ∧
        budget c p t ≤ damp c p t * energyThreshold - ε₀)
    (hε₀ : 0 < ε₀) (hM : 0 ≤ M)
    (h0 : energy₄ (W₁ 0) (W 0) < ENNReal.ofReal energyThreshold) :
    ∀ t ∈ Icc 0 T, energy₄ (W₁ t) (W t) < ENNReal.ofReal energyThreshold :=
  bootstrap_lt_of_budget_of_pos (X := EnergyComponent.Point) (D := EnergyComponent.domain)
    (f := fun c p t ↦ c.value (W₁ t) (W t) p) (a := damp) (forcing := forcing) (H := budget)
    (μ := EnergyComponent.scale) (E := fun t ↦ energy₄ (W₁ t) (W t))
    (Estar := energyThreshold) EnergyComponent.scale_pos hsol
    (fun t _ ↦ energy₄_eq_iSup (W₁ t) (W t)) hE hbudget hε₀ hM h0

namespace FrozenProfile

variable (P : FrozenProfile) (D : FiniteRankData) (B : Budgets D)

/-! ### Dampings, forcings and budgets of the components -/

/-- The dampings of the sixteen components of `E₄`: `-d^num_{i,L}(ρ)` for the one-point
components with the weights `φᵢ`, `φ₄`, `φ_{g,i}`, minus the two-point damping coefficient at the
base point of the tables for the Hölder components, and the dampings `d_k` of the scalar ODEs. -/
def componentDamping : (c : EnergyComponent) → c.Point → ℝ → ℝ
  | .decay i => fun x _ ↦ -P.dampingCoefficient i (decayWeight i) x
  | .axis => fun x _ ↦ -P.dampingCoefficient 0 axisWeight x
  | .grow i => fun x _ ↦ -P.dampingCoefficient i (growWeight i) x
  | .holder i => fun q _ ↦ -P.holderDampingCoefficient i
      (if B.stability.holderBase i q.1 q.2 then q.1 else q.2) q.1 q.2
  | .scalar k => fun _ _ ↦ P.scalarDamping B.strainDamping k

/-- The forcings `B_k` of the six scalar ODEs at time `t` (Part I (5.68), (5.79), (5.80)), for the
histories `W₁`, `W`, the finite-rank part `Ŵ₂`, the residual operator `R`, the streams `ψ₁`, `ψ`,
and the derivative `k'` and jumps `J` of the strain kernels of the modes. -/
def scalarForcing (W₁ W W₂ R : ℝ → PerturbationState) (ψ₁ ψ : ℝ → ℝ^2 → ℝ)
    (k' : D.Mode → ℝ → ℝ) (J : D.Mode → ℝ) (t : ℝ) : Fin 6 → ℝ :=
  ![scalarFunctional (W₁ t) (W t) 1 - 4 / Real.pi *
      strainPairing odeCutoff (P.strainForcing D.approx (W₁ t) (W t) (W₂ t) (R t) (ψ₁ t) (ψ t) 0),
    -(4 / Real.pi) *
      strainPairing odeCutoff (P.strainForcing D.approx (W₁ t) (W t) (W₂ t) (R t) (ψ₁ t) (ψ t) 1),
    scalarFunctional (W₁ t) (W t) 3 - 4 / Real.pi *
        strainPairing 1 (P.strainForcing D.approx (W₁ t) (W t) (W₂ t) (R t) (ψ₁ t) (ψ t) 0) +
      (P.numericalVorticityRate + D.kernel none (.inl none) 0 - B.strainDamping) *
        strainAtOrigin (W₁ t).omega +
      D.strainResponseForcing (fun m s ↦ D.coefficient P (W₁ s) (W s) m) k' J B.strainDamping t,
    -(4 / Real.pi) *
      strainPairing 1 (P.strainForcing D.approx (W₁ t) (W t) (W₂ t) (R t) (ψ₁ t) (ψ t) 1),
    scalarFunctional (W₁ t) (W t) 2 * mixedDerivAtOrigin P.state.eta +
      P.nonlinearFunctional (W t) 1,
    scalarFunctional (W₁ t) (W t) 4 +
      scalarFunctional (W₁ t) (W t) 2 * mixedDerivAtOrigin P.vorticity +
      P.nonlinearFunctional (W t) 0]

/-- The forcings of the sixteen components of `E₄`: the weighted forcing of the modified system
(5.105)-(5.107) for the one-point components, the two-point forcing of Lemma 2.4 for the Hölder
components with the velocity `U` of the transport `b_N + U` and the forcings `RH j` of
`∂ₜW₁ⱼ + (b_N + U)·∇W₁ⱼ = d^N_j W₁ⱼ + RH j`, and `scalarForcing` for the scalars. -/
def componentForcing (W₁ W W₂ R : ℝ → PerturbationState) (ψ₁ ψ : ℝ → ℝ^2 → ℝ)
    (U : ℝ → ℝ^2 → ℝ^2) (RH : Fin 3 → ℝ^2 → ℝ → ℝ) (k' : D.Mode → ℝ → ℝ) (J : D.Mode → ℝ) :
    (c : EnergyComponent) → c.Point → ℝ → ℝ
  | .decay i => fun x t ↦
      P.weightedForcing D.approx (W₁ t) (W t) (W₂ t) (R t) (ψ₁ t) (ψ t) (decayWeight i) i x
  | .axis => fun x t ↦
      P.weightedForcing D.approx (W₁ t) (W t) (W₂ t) (R t) (ψ₁ t) (ψ t) axisWeight 0 x
  | .grow i => fun x t ↦
      P.weightedForcing D.approx (W₁ t) (W t) (W₂ t) (R t) (ψ₁ t) (ψ t) (growWeight i) i x
  | .holder i => fun q t ↦ P.holderForcing D.approx i (B.stability.holderBase i q.1 q.2) (U t)
      (W₁ t) (ψ₁ t) (fun y ↦ RH i y t) q.1 q.2
  | .scalar k => fun _ t ↦ P.scalarForcing D B W₁ W W₂ R ψ₁ ψ k' J t k

/-- The budgets of the sixteen components of `E₄`, Part I, Appendix D.1: `L + NF` of (D.2)-(D.3),
`(√2/τ₁)(L + NF)` of (D.5), `μ_{g,i}(L + NF)` of (D.7)-(D.9), `L + NF` of (D.12)-(D.15) on the
ordered pair, and the scalar budgets. -/
def componentBudget : (c : EnergyComponent) → c.Point → ℝ → ℝ
  | .decay i => fun x _ ↦ B.stability.linearDecay i x + B.stability.nonlinearDecay i x
  | .axis => fun x _ ↦
      √2 / holderCoupling * (B.stability.linearAxis x + B.stability.nonlinearAxis x)
  | .grow i => fun x _ ↦
      growScale i * (B.stability.linearGrow i x + B.stability.nonlinearGrow i x)
  | .holder i => fun q _ ↦ B.stability.holderBudget i q.1 q.2
  | .scalar k => fun _ _ ↦ P.scalarBudget B.scalar k

/-- The common bound of the budgets: the largest of the off-diagonal bound of the tables, the six
scalar budgets and zero. -/
def budgetBound : ℝ :=
  max (max B.stability.offDiagonalBound (Finset.univ.sup' Finset.univ_nonempty
    (P.scalarBudget B.scalar))) 0

/-- The facts used by the seven one-point and six scalar rows at one bootstrap time.
No estimate of the two-point forcing or its change of damping enters these rows. -/
structure IsOnePointState (W₁ W W₂ R : PerturbationState) (ψ₁ ψ : ℝ^2 → ℝ) : Prop where
  /-- The split state. -/
  split : IsSplitState P D.approx W₁ W W₂ ψ₁ ψ
  /-- The forcing tables dominate on the quadrant. -/
  dominates : ∀ x ∈ quadrant, B.forcing.Dominates P D.approx W₂ R ψ x
  /-- The pairing of `ω₁` with `χ_ode f_*` is regular. -/
  strainCutoffOmega : P.IsStrainRegular D.approx W₁ W W₂ R ψ₁ ψ odeCutoff 0
  /-- The pairing of `η₁` with `χ_ode f_*` is regular. -/
  strainCutoffEta : P.IsStrainRegular D.approx W₁ W W₂ R ψ₁ ψ odeCutoff 1
  /-- The pairing of `ω₁` with `f_*` is regular. -/
  strainOmega : P.IsStrainRegular D.approx W₁ W W₂ R ψ₁ ψ 1 0
  /-- The pairing of `η₁` with `f_*` is regular. -/
  strainEta : P.IsStrainRegular D.approx W₁ W W₂ R ψ₁ ψ 1 1

/-- **The state of the bootstrap at one time**: the split state, the domination of the forcing
tables on the quadrant, the nonlinear Hölder bound (D.14) with the gap-rate change on the ordered
pairs, for the velocity `U` and the Hölder forcings `RH`, and the regularity of the four strain
pairings of (5.68) and (5.79). -/
structure IsBootstrapState (W₁ W W₂ R : PerturbationState) (ψ₁ ψ : ℝ^2 → ℝ) (U : ℝ^2 → ℝ^2)
    (RH : Fin 3 → ℝ^2 → ℝ) : Prop where
  /-- The one-point estimates and strain pairings in the same state. -/
  toIsOnePointState : P.IsOnePointState D B W₁ W W₂ R ψ₁ ψ
  /-- The nonlinear Hölder bound (D.14) on the ordered pairs. -/
  holder : ∀ j, ∀ x ∈ quadrant, ∀ z ∈ quadrant, x 0 ≤ z 0 → x ≠ z →
    (holderScale j : ℝ) * |P.holderNonlinearForcing j U
      (fun y ↦ W₁.component j y * holderWeight j y)
      (fun y ↦ RH j y - (P.modifiedBadTerm D.approx W₁ ψ₁).component j y) x z| ≤
        B.stability.nonlinearHolder j x z

/-! ### The bootstrap -/

variable {P D B}

section

variable {W₁ W W₂ R : PerturbationState} {ψ₁ ψ : ℝ^2 → ℝ} {U : ℝ^2 → ℝ^2}
  {RH : Fin 3 → ℝ^2 → ℝ} (self : P.IsBootstrapState D B W₁ W W₂ R ψ₁ ψ U RH)

@[inherit_doc IsOnePointState.split]
abbrev IsBootstrapState.split :=
  self.toIsOnePointState.split

@[inherit_doc IsOnePointState.dominates]
abbrev IsBootstrapState.dominates :=
  self.toIsOnePointState.dominates

@[inherit_doc IsOnePointState.strainCutoffOmega]
abbrev IsBootstrapState.strainCutoffOmega :=
  self.toIsOnePointState.strainCutoffOmega

@[inherit_doc IsOnePointState.strainCutoffEta]
abbrev IsBootstrapState.strainCutoffEta :=
  self.toIsOnePointState.strainCutoffEta

@[inherit_doc IsOnePointState.strainOmega]
abbrev IsBootstrapState.strainOmega :=
  self.toIsOnePointState.strainOmega

@[inherit_doc IsOnePointState.strainEta]
abbrev IsBootstrapState.strainEta :=
  self.toIsOnePointState.strainEta

end

/-- The scalar budgets are within the common bound. -/
theorem scalarBudget_le_budgetBound (k : Fin 6) : P.scalarBudget B.scalar k ≤ P.budgetBound D B :=
  (Finset.le_sup' (P.scalarBudget B.scalar) (Finset.mem_univ k)).trans
    ((le_max_right _ _).trans (le_max_left _ _))

/-- The off-diagonal bound of the tables is within the common bound. -/
theorem offDiagonalBound_le_budgetBound : B.stability.offDiagonalBound ≤ P.budgetBound D B :=
  (le_max_left _ _).trans (le_max_left _ _)

/-- Every non-Hölder component satisfies its cap and its damping margin using only the
one-point state and the coefficient bounds. Both forms of the two-point equation can thus
use the same thirteen rows. -/
theorem Spec.component_budget_of_onePointState (hP : P.Spec) (C : Certificates P D B)
    {W₁ W W₂ R : ℝ → PerturbationState} {ψ₁ ψ : ℝ → ℝ^2 → ℝ} {U : ℝ → ℝ^2 → ℝ^2}
    {RH : Fin 3 → ℝ^2 → ℝ → ℝ} {k' : D.Mode → ℝ → ℝ} {J : D.Mode → ℝ} {T : ℝ}
    (hk' : ∀ m, k' m =ᵐ[volume.restrict (Ioi 0)] deriv (D.kernel none m))
    (hJ : ∀ m, J m = strainAtOrigin (D.jump m).omega)
    (hstate : ∀ t ∈ Icc 0 T, runningMax (fun s ↦ energy₄ (W₁ s) (W s)) t <
        ENNReal.ofReal energyThreshold →
      P.IsOnePointState D B (W₁ t) (W t) (W₂ t) (R t) (ψ₁ t) (ψ t) ∧
        ∀ m, ∀ s ∈ Icc 0 t, |D.coefficient P (W₁ s) (W s) m| ≤
          B.spaceTime.coefficient m * energyThreshold)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hmax : runningMax (fun s ↦ energy₄ (W₁ s) (W s)) t <
      ENNReal.ofReal energyThreshold) (c : EnergyComponent) (hn : ∀ j, c ≠ .holder j)
    (p : c.Point) (hp : p ∈ c.domain) :
    c.scale * |P.componentForcing D B W₁ W W₂ R ψ₁ ψ U RH k' J c p t| ≤
        P.componentBudget D B c p t ∧
      P.componentBudget D B c p t ≤ P.budgetBound D B ∧
      P.componentBudget D B c p t ≤ P.componentDamping D B c p t * energyThreshold -
        B.rate * energyThreshold := by
  have hI := C.inequality hP
  have hε : streamStrain P.poissonErrorStream = P.poissonStrain :=
    hP.streamStrain_poissonErrorStream.trans hP.poissonStrain_eq.symm
  -- under the bootstrap assumption the state is split and the forcing tables dominate
  have hsplit : ∀ t ∈ Icc 0 T, runningMax (fun s ↦ energy₄ (W₁ s) (W s)) t <
      ENNReal.ofReal energyThreshold →
      IsSplitState P D.approx (W₁ t) (W t) (W₂ t) (ψ₁ t) (ψ t) ∧
        ∀ x ∈ quadrant, B.forcing.Dominates P D.approx (W₂ t) (R t) (ψ t) x :=
    fun t ht h ↦ ⟨(hstate t ht h).1.split, (hstate t ht h).1.dominates⟩
  -- the three inequalities of the one-point components: decaying, axis and growing weights
  have hdec := decayBudget hI C.residual C.decayingWeight C.velocityRemainder hε
    hsplit
  have hax := axisBudget hI C.residual C.decayingWeight C.velocityRemainder hε hsplit
  have hgr := growBudget hI C.residual C.growingWeight C.velocityRemainder hε hsplit
  have hoff := offDiagonalBound_le_budgetBound (P := P) (D := D) (B := B)
  have hE₄ : energy₄ (W₁ t) (W t) ≤ ENNReal.ofReal energyThreshold :=
    (le_iSup₂ (f := fun s (_ : s ∈ Icc 0 t) ↦ energy₄ (W₁ s) (W s)) t ⟨ht.1, le_rfl⟩).trans
      hmax.le
  obtain ⟨hS, hC⟩ := hstate t ht hmax
  -- the budgets of the tables are at most the off-diagonal bound, so at most `M`; then the scalars
  cases c with
  | decay i =>
    obtain ⟨h₁, h₂, h₃⟩ := hdec t ht hmax i p hp
    exact ⟨h₁, h₂.trans hoff, h₃⟩
  | axis =>
    obtain ⟨h₁, h₂, h₃⟩ := hax t ht hmax p hp
    exact ⟨h₁, h₂.trans hoff, h₃⟩
  | grow i =>
    obtain ⟨h₁, h₂, h₃⟩ := hgr t ht hmax i p hp
    exact ⟨h₁, h₂.trans hoff, h₃⟩
  | holder i => exact (hn i rfl).elim
  | scalar k =>
    refine ⟨?_, scalarBudget_le_budgetBound k, P.scalarBudget_le C.scalar k⟩
    simp only [EnergyComponent.scale, componentForcing, componentBudget]
    fin_cases k
    · exact hP.abs_scalarForcing_zero_le_of_certificates C.residual C.strain C.velocityRemainder
        hS.split hS.dominates hE₄ hS.strainCutoffOmega
    · exact hP.abs_scalarForcing_one_le_of_certificates C.residual C.strain C.velocityRemainder
        hS.split hS.dominates hE₄ hS.strainCutoffEta
    · exact hP.abs_scalarForcing_two_le_of_certificates C.residual C.strain C.spaceTime
        C.coefficient_nonneg C.velocityRemainder ht.1 hS.split hS.dominates hE₄ hS.strainOmega
        hk' hJ hC
    · exact hP.abs_scalarForcing_three_le_of_certificates C.residual C.strain
        C.velocityRemainder hS.split hS.dominates hE₄ hS.strainEta
    · exact P.abs_scalarForcing_four_le B.scalar ((scalarEnergy_le_energy₄ _ _).trans hE₄)
    · exact P.abs_scalarForcing_five_le B.scalar ((scalarEnergy_le_energy₄ _ _).trans hE₄)

/-- **The bootstrap (5.123) from the certificate bundle.** Let `W₁`, `W`, `Ŵ₂`, `R`, `ψ₁`, `ψ`,
`U`, `RH` be histories on `[0, T]` such that the sixteen components of `E₄` solve their equations
with the dampings `componentDamping` and the forcings `componentForcing` on `[ε, T]` for every
`ε ∈ (0, T]`, `t ↦ E₄(W₁(t), W(t))` is continuous with `E₄(0) < E_*`, `ω₁` is odd in `x₁` with the
half-plane stream `ψ₁`, `k'` and `J` are the derivative and the jumps of the strain kernels of the
modes, and whenever the running maximum of `E₄` is below `E_*` the state is a bootstrap state
and the coefficients of the modes obey (5.89) on `[0, t]`. Then `E₄ < E_*` on `[0, T]`. Here the
final inequalities and the scalar inequalities of the bundle are applied to a solution:
`SplitHistory.IsSplit.energy_lt` is this theorem for a split of an admissible history. Proof:
Lemma A.2 in the form `energy₄_lt_of_bootstrap_of_pos`, with the margin `ε₀ = λ E_*` and the
common bound `budgetBound`. Its three inequalities are `decayBudget`, `axisBudget` and
`growBudget` for the one-point components, `holder_budget` for the Hölder components, and for
the scalars the six bounds of the forcing with `scalarBudget_le`. -/
theorem Spec.energy₄_lt_of_isBootstrapState (hP : P.Spec) (C : Certificates P D B)
    {W₁ W W₂ R : ℝ → PerturbationState} {ψ₁ ψ : ℝ → ℝ^2 → ℝ} {U : ℝ → ℝ^2 → ℝ^2}
    {RH : Fin 3 → ℝ^2 → ℝ → ℝ} {k' : D.Mode → ℝ → ℝ} {J : D.Mode → ℝ} {T : ℝ}
    (hsol : ∀ ε, 0 < ε → ε ≤ T → ∀ c, SolvesAlongPaths c.domain (P.componentDamping D B c)
      (P.componentForcing D B W₁ W W₂ R ψ₁ ψ U RH k' J c)
      (fun p t ↦ c.value (W₁ t) (W t) p) ε T)
    (hE : ContinuousOn (fun t ↦ energy₄ (W₁ t) (W t)) (Icc 0 T))
    (h0 : energy₄ (W₁ 0) (W 0) < ENNReal.ofReal energyThreshold)
    (hodd : ∀ t ∈ Icc 0 T, IsTangentiallyOdd (W₁ t).omega)
    (hψ₁ : ∀ t ∈ Icc 0 T, IsHalfPlaneStream (W₁ t).omega (ψ₁ t))
    (hk' : ∀ m, k' m =ᵐ[volume.restrict (Ioi 0)] deriv (D.kernel none m))
    (hJ : ∀ m, J m = strainAtOrigin (D.jump m).omega)
    (hstate : ∀ t ∈ Icc 0 T, runningMax (fun s ↦ energy₄ (W₁ s) (W s)) t <
        ENNReal.ofReal energyThreshold →
      P.IsBootstrapState D B (W₁ t) (W t) (W₂ t) (R t) (ψ₁ t) (ψ t) (U t)
          (fun j y ↦ RH j y t) ∧
        ∀ m, ∀ s ∈ Icc 0 t, |D.coefficient P (W₁ s) (W s) m| ≤
          B.spaceTime.coefficient m * energyThreshold) :
    ∀ t ∈ Icc 0 T, energy₄ (W₁ t) (W t) < ENNReal.ofReal energyThreshold := by
  -- and of the Hölder components, from the nonlinear Hölder bound of the bootstrap state
  have hho (j : Fin 3) := FrozenProfile.holder_budget (P := P) (C.inequality hP)
    C.holderLinear C.velocity
    (W := W) (j := j) (U := U) (R := RH j) hodd hψ₁ fun t ht h ↦ (hstate t ht h).1.holder j
  have hoff := offDiagonalBound_le_budgetBound (P := P) (D := D) (B := B)
  -- Lemma A.2 with the margin `ε₀ = λ E_*` and the common bound `M` of the budgets
  refine energy₄_lt_of_bootstrap_of_pos (damp := P.componentDamping D B)
    (forcing := P.componentForcing D B W₁ W W₂ R ψ₁ ψ U RH k' J)
    (budget := P.componentBudget D B) (ε₀ := B.rate * energyThreshold)
    (M := P.budgetBound D B) hsol hE ?_ (mul_pos C.scalar.rate_pos energyThreshold_pos)
    (le_max_right _ _) h0
  -- it remains to check the inequalities of each component at a time with the assumption
  intro t ht hmax c p hp
  by_cases hh : ∃ j, c = .holder j
  · obtain ⟨j, rfl⟩ := hh
    obtain ⟨h₁, h₂, h₃⟩ := hho j t ht hmax p hp
    exact ⟨h₁, h₂.trans hoff, h₃⟩
  · exact hP.component_budget_of_onePointState C hk' hJ (fun s hs hm ↦
      ⟨(hstate s hs hm).1.toIsOnePointState, (hstate s hs hm).2⟩) ht hmax c
      (fun j hj ↦ hh ⟨j, hj⟩) p hp

end FrozenProfile

end Boussinesq.BoundaryBlowup
