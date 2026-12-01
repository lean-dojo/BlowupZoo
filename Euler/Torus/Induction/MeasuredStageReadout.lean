/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/InductiveMeasuredStageReadout.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.SelectedPhysicalStageSeed
public import Euler.Torus.Induction.CutoffBudget
public import Euler.Torus.Induction.ScheduledReadout
public import Euler.Torus.Induction.StageProfileFlowBounds
public import Euler.Torus.Induction.StageVelocityBounds

/-!
# The estimates of one step from the bounds on the levels of its expansion

One expansion with one truncation must satisfy every estimate that closes a step, and one record
collects them. For a selected wave,
`TorusEuler.SelectedPhysicalStageSeed.exists_scheduledPhysicalStage_of_levels` builds a
`TorusEuler.ScheduledPhysicalStage` from bounds for the levels and the parent, the budget of the
step, a truncation at `λ^5` with cutoff bounds, and residual and pressure bounds. From the level
bounds it derives the sizes of the velocity, the truncation error and the bounds for the pulled-back
profile. `Euler.Torus.Induction.UniformStageEstimates` applies it to the first wave and to every
later wave.

## Motivation

Theorem 5.6 of the paper bounds every level of the finite expansion over a parent. Lemmas 5.8
to 5.10 and Proposition 5.11 turn these bounds into estimates for the approximate solution,
for its truncation in frequency and for the flow of the truncated velocity. Does one expansion
with one truncation satisfy all the estimates that close a step of Theorem 7.1, with the
constants of the schedule? This module carries that assembly, which is the content of items 4
and 5 of Subsection 7.2: from the bounds on the levels of the expansion of a selected wave to
the record of the estimates of a step.

## The idea

The hypothesis is the bound of Theorem 5.6 for every level up to the depth `P` of the step and
every order up to `P + 1`, at the frequencies `μ` of the parent and `λ` of the wave. Three
groups of estimates are read from it. The first is Eulerian: the size of the approximate
velocity `V` in `C^{P,1/2}`, the oscillation, the mean part and the gradients at the origin, as
in Lemma 5.8 and Lemma 5.9. The second is the truncation error at the frequency `Λ = λ^5`,
which the size of `V` and (7.12) make at most the fifth inverse power of the next frequency.
The third is the bound for the profile of the expansion pulled back by the flow of the parent,
with the Fourier tail added; it is the hypothesis of the flow lemma, Lemma 5.10.

What matters is that the same field enters all three. The size of `V` that bounds the
truncation error is the size of the field that is truncated, and the tail in the flow estimate
is the tail of that truncation. The bound for the residual of `V` and the upper bound for the
Hessian of its pressure are hypotheses here and are passed on.

## Main results

* **family** `TorusEuler.SelectedPhysicalStageSeed.exists_scheduledPhysicalStage_of_levels`: for
  every stage `U_i` of the induction restricted to the interval of the next step, every
  expansion over it at the depth of the step with the properties of Lemma 5.8, and every
  selected leading wave with its weight: if the numerical inequalities of step `i` hold for a
  table of costs that dominates the constants of the estimates, the levels of the expansion
  satisfy the bounds of Theorem 5.6, a truncation at `λ^5` with the bounds of Proposition 5.11
  is given, `‖R_V‖_{C^{1,1/2}} ≤ λ_{i+2}^{-7/2}`, and the Hessian of the approximate pressure is
  at most that of the parent pressure plus `C_step λ^{-1/4}`, then there is a
  `TorusEuler.ScheduledPhysicalStage` for this expansion, with the fixed cutoff function.

## Relations

The Eulerian bounds are `TorusEuler.InductiveEulerStage.OnSlab.scheduledPhysicalVelocityBounds`
(`Euler.Torus.Induction.StageVelocityBounds`). The truncation error is
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationProperties.cutoff_error_of_stepBudget`
(`Euler.Torus.Induction.CutoffBudget`). The bound for the pulled-back profile is
`pulledBackProfileJetBounds_of_actualLevels` in `Euler.Torus.Induction.StageProfileFlowBounds`.
The record is assembled by `TorusEuler.ScheduledPhysicalStage.of_actual_readout`
(`Euler.Torus.Induction.ScheduledReadout`). The leading wave is a
`TorusEuler.SelectedPhysicalStageSeed` (`Euler.Torus.Hierarchy.SelectedPhysicalStageSeed`).

`Euler.Torus.Induction.UniformStageEstimates` applies the theorem to the first wave and to
every later wave. The stage that it returns is the input of
`TorusEuler.InductiveFirstWaveSelection.exists_base` and of
`TorusEuler.InductiveEulerTip.SelectedLaterInput.exists_inductiveEulerStep`.

## What stays open

The bounds on the levels are a hypothesis;
`TorusEuler.InductiveEulerStage.OnSlab.exists_inductiveProfileBounds`
(`Euler.Torus.Induction.ProfileBounds`) proves them. The residual bound and the bound for the
Hessian of the pressure are hypotheses, proved in `Euler.Torus.Induction.StageResidualBounds`
and `Euler.Torus.Induction.StagePressureBounds`. The truncation with its bounds is a
hypothesis, supplied by `TorusEuler.exists_inductiveCutoffBudget`. The numerical inequalities
come from the choice of the schedule.
-/

@[expose] public section

open Set
open scoped InnerProductSpace
open TorusEuler.HierarchyTwistedProfile

namespace TorusEuler.SelectedPhysicalStageSeed

noncomputable section

variable {P : InductiveEulerParameters} {i : ℕ} {oldActivation activation : ℝ}
  {parent : InductiveEulerStage P i oldActivation} {k : Vec3} {hT : 0 < P.slab (i + 1) activation}
  {d : parent.OnSlab hT k} {b : PhysicalApproximationData d.geometry parent.pressure (P.stepDepth i)}
  {ι : Type*} {cost : InductiveEulerParameters.StepCosts ι}
  {a r power : ℕ} {seedCost coefficient K bernstein : ℕ → ℝ} {Ccutoff : ℝ}

local notation "T" => P.slab (i + 1) activation
local notation "μ" => P.frequency i
local notation "D" => μ ^ (9 : ℕ)
local notation "freq" => P.frequency (i + 1)
local notation "next" => P.frequency (i + 2)
local notation "depth" => P.stepDepth i
local notation "q" => P.order (i + 1)
local notation "ℓ" => ((D ^ a)⁻¹)
local notation "width" => freq ^ (-1 / 2 : ℝ)
local notation "Clevel" => InductiveEulerStage.scheduledVelocityLevelConstant K depth
local notation "Cstep" => cost.step depth * D ^ P.exponentParameter

set_option maxHeartbeats 2000000 in
/-- The cutoff and its deformation estimates are formed from the same
velocity graph whose full-depth bound is used to estimate the truncation. The statement, for a
stage `parent` of index `i` restricted to the interval of the next step, an expansion `b` over
it at the depth `P.stepDepth i` with its properties, and a selected leading wave `s` with its
weight: assume the numerical inequalities `num` of step `i` for a table `cost`; nonnegative
coefficient constants and level constants `K m ≥ 1`; the coefficient bounds `caps` of the
parent; the bounds `hBernstein` for the derivatives of the parent up to the order `depth + 1`;
that the table dominates the costs of the velocity, step, mean and flow estimates; the bounds
`hLevels` of Theorem 5.6 for the levels `1` to `depth` at every order up to `depth + 1`; a
truncation at the frequency `freq ^ 5` with the bounds of Proposition 5.11 for the constants
`Ccutoff ≥ 0` and `cost.cutoffTail depth ≥ 0`; the bound `next ^ (-7/2)` for the `C^{1,1/2}` norm
of the residual of `b`; and the upper bound for the Hessian of its pressure by that of the
parent pressure plus `Cstep * freq ^ (-1/4)`. Then there is a `ScheduledPhysicalStage` for
`parent`, `b` and the radius exponent `a`, whose cutoff function is `dyadicMultiplierCutoff`.

The stage holds every estimate that the closure of a step needs, for one and the same
truncated field; the uniform estimates of the induction produce it at every step. The proof
reads the Eulerian bounds from the levels (`scheduledPhysicalVelocityBounds`), bounds the
truncation error by them (`cutoff_error_of_stepBudget`), derives the bounds for the pulled-back
profile with this tail (`pulledBackProfileJetBounds_of_actualLevels`), and assembles the record
with `ScheduledPhysicalStage.of_actual_readout`. -/
theorem exists_scheduledPhysicalStage_of_levels
    (s : SelectedPhysicalStageSeed d b a seedCost) (properties : PhysicalApproximationProperties b)
    (num : P.StepNumericalBudget i a (profileFlowJetPower r) r power Ccutoff cost)
    (hCoefficient : ∀ m, 0 ≤ coefficient m) (hK : ∀ m, 1 ≤ K m)
    (caps : InductiveEulerStage.StageCoefficientCaps d a D ℓ width freq coefficient)
    (hBernstein : ∀ t ∈ Icc 0 (P.slab i oldActivation),
      PhaseJetBound (depth + 1) (bernstein depth * μ ^ (5 * (depth + 1) + 1)) (parent.velocity t))
    (parentIndex : ι)
    (hParentCost : InductiveEulerStage.scheduledVelocityParentCost bernstein depth ≤
      |cost.analytic parentIndex depth depth|)
    (hStepCost : InductiveEulerStage.scheduledVelocityStepCost coefficient K depth ≤ cost.step depth)
    (hMeanCost : InductiveEulerStage.scheduledVelocityMeanCost coefficient K q depth ≤ cost.mean q depth)
    (hVelocityPower : max a 1 + 1 + 6 * r ≤ power)
    (hJetCost : 1 + 40 * profileFlowJetConstant coefficient depth Clevel ≤ cost.step depth)
    (hLevels : ∀ m ≤ depth + 1, ∀ j ∈ Finset.Icc 1 depth,
      HierarchyLevelBound (s.measured (zero_le_two.trans num.child_ge_two)) freq (D ^ r) Clevel m j)
    (hKcutoff : 0 ≤ cost.cutoffTail depth) (hCcutoff : 0 ≤ Ccutoff)
    (hCutoff : ∃ cut : TruncatedChildStage T (freq ^ 5) dyadicMultiplierCutoff b.velocity b.residual,
      cut.CutoffBounds (b.potential properties) depth Ccutoff (cost.cutoffTail depth))
    (hResidual : ∀ t ∈ Icc 0 T, spatialHolderHalfNorm 1 (b.residual t) ≤ next ^ (-7 / 2 : ℝ))
    (hPressure : ∀ t ∈ Icc 0 T, ∀ x v : Vec3,
      ⟪v, fderiv ℝ (gradient (b.pressure t)) x v⟫_ℝ ≤
        ⟪v, fderiv ℝ (gradient (parent.pressure t)) x v⟫_ℝ +
        (Cstep * freq ^ (-1 / 4 : ℝ)) * ‖v‖ ^ 2) :
    ∃ step : ScheduledPhysicalStage parent b properties a, step.symbol = dyadicMultiplierCutoff := by
  have hD : 1 ≤ D := one_le_pow₀ (one_le_two.trans num.parent_ge_two)
  have hf : 1 ≤ freq := one_le_two.trans num.child_ge_two
  have hDepth : 2 ≤ depth := (le_max_left _ _).trans num.order_le_depth
  have hClevel : 0 ≤ Clevel := zero_le_one.trans
    (hierarchyLevelConstant_one_le (zero_le_one.trans (hK _)) _)
  have hSupport := isClosed_tsupport (periodizeCentered (radialEnvelope ℓ))
  -- the Eulerian bounds of the expansion, read from the bounds on its levels
  have hVelocity := InductiveEulerStage.OnSlab.scheduledPhysicalVelocityBounds parent d b properties num hCoefficient
    (fun m => zero_le_one.trans (hK m)) hBernstein parentIndex hParentCost hStepCost hMeanCost
    hVelocityPower caps s.activation_nonneg s.activation_lt.le s.gamma s.weight_continuous
    s.weight_pos s.weight_le_one hSupport s.leading_inactive hLevels
  -- the truncation error of the given cutoff is small, by the size of the velocity at the depth
  obtain ⟨cut, hCut⟩ := hCutoff
  have hTail := properties.cutoff_error_of_stepBudget num cut hVelocity.velocity_size
  -- the profile pulled back by the parent flow, with the tail of the same cutoff: the hypothesis
  -- of the flow lemma
  obtain ⟨hJetNonneg, hJets⟩ := b.pulledBackProfileJetBounds_of_actualLevels caps hD hCoefficient hf
    num.child_le_next properties hDepth cut hCut hTail hClevel s.activation_nonneg s.activation_lt.le
    hSupport s.leading_inactive s.gamma s.weight_continuous s.weight_pos s.weight_le_one
    (fun m hm => hLevels m (hm.trans (hDepth.trans (Nat.le_succ depth))))
  -- write the cutoff frequency in the form of the schedule and assemble the record
  have hScheduled : ∃ sc : TruncatedChildStage T
      ((μ ^ frequencyExponent P.exponentParameter q) ^ 5) dyadicMultiplierCutoff b.velocity b.residual,
    sc.CutoffBounds (b.potential properties) depth Ccutoff (cost.cutoffTail depth) ∧
    sc.PulledBackProfileJetBounds parent.flow b.profileVelocity freq ℓ width
      (profileFlowJetConstant coefficient depth Clevel) D (profileFlowJetPower r) := by
    rw [← P.frequency_step i]
    exact ⟨cut, hCut, hJets⟩
  obtain ⟨hScheduledCut, hScheduledBounds, hScheduledJets⟩ := hScheduled
  exact ⟨ScheduledPhysicalStage.of_actual_readout parent b properties num hScheduledCut hScheduledBounds
    hCcutoff hKcutoff hVelocity.velocity_size hResidual hVelocity.oscillation_size hVelocity.mean_size
    hPressure s.carrier_le hJetNonneg hJetCost hScheduledJets hVelocity.center, rfl⟩

end

end TorusEuler.SelectedPhysicalStageSeed
