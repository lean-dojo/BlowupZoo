/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/InductiveScheduledReadout.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.PhysicalVelocityBounds
public import Euler.Torus.Induction.ScheduledPhysicalStage

/-!
# From the numerical budget and the Eulerian estimates to a scheduled stage

The estimates of one expansion and of its cutoff close a step once their constants lie below the
frequencies. The definition `TorusEuler.ScheduledPhysicalStage.of_actual_readout` builds the
scheduled stage: it takes the tail, mean and step constants from a table of costs, reads their
inequalities from the numerical budget of the step, and takes the estimates themselves as
hypotheses. `Euler.Torus.Induction.MeasuredStageReadout` applies it.

## Motivation

The estimates of Section 5 of the paper have constants that depend on an order and on the depth
of the expansion. The proof of Theorem 7.1 (Section 7.2, items 4 and 5) replaces them by powers of
the frequencies, by the inequality (7.8). How is this replacement organized when the constants
are entries of a table? This module answers that for one step: it assembles the numerical
inequalities of the schedule and the Eulerian estimates of one expansion and its cutoff into the
record that closes the step.

## The idea

A step closes when the estimates of its expansion and of its cutoff hold with constants that lie
below the frequencies: a tail constant `K ≤ μ`, a mean constant `Cmean ≤ μ` and a step constant
`Γ` with `Γ D^b ≤ λ^(1/32)`, where `μ` and `λ` are the frequencies of the parent and of the new
wave and `D = μ⁹`. The record of a scheduled stage, `TorusEuler.ScheduledPhysicalStage`, lists
these facts. The constructor of this module takes the three constants from a table of costs, at
the depth of the step: the entry for the tail of the cutoff, the entry for the mean at the order
of the step, and the step entry. The numerical budget of the step says that these entries lie
below the frequencies in the way the record needs, so the inequalities are read from it. The
estimates themselves, for the same expansion and the same cutoff, are hypotheses: the bounds of
the cutoff, the size of the approximate velocity and of its residual, the oscillation, the mean,
the upper bound for the Hessian of the pressure, the bounds on the pulled-back profile and the
gradient at the origin. The only computation is the rewriting of the frequencies by the
recurrence `λ = μ^K` of the schedule.

## Main results

* **definition** `TorusEuler.ScheduledPhysicalStage.of_actual_readout`: for every parent stage of
  index `i`, every expansion over it at the depth of the step and every cutoff of its approximate
  velocity at `Λ = λ⁵`, a scheduled stage is defined from the following data: the numerical budget
  `TorusEuler.InductiveEulerParameters.StepNumericalBudget` of the step `i` for a table of costs
  and a cutoff constant `C ≥ 0`; the bounds (5.56) of the cutoff with this `C` and with the tail
  entry of the table, assumed nonnegative; the five Eulerian estimates of the expansion, in which
  the oscillation and the pressure have the constant `Γ D^b`, with the step entry `Γ` of the table
  and the exponent parameter `b` of the schedule, and the mean has the mean entry; `|k_*| ≤ D λ`;
  the bounds on the pulled-back profile with a constant `B ≥ 0` such that `1 + 40 B ≤ Γ`; and the
  bound `Γ D^b λ^(-5/12)` for the gradients at the origin of the oscillation without its leading
  wave and of the mean correction. The cutoff function of the stage is the given one.

## Relations

The constructor uses `TorusEuler.PhysicalWaveApproximationBounds.of_actual_readout`
(`Euler.Torus.Hierarchy.PhysicalVelocityBounds`) for the Eulerian estimates and the fields of the
budget (`Euler.Torus.Induction.StepNumericalBudgets`) for the inequalities.
`TorusEuler.SelectedPhysicalStageSeed.exists_scheduledPhysicalStage_of_levels`
(`Euler.Torus.Induction.MeasuredStageReadout`) applies it, with the estimates that the modules
`Euler.Torus.Induction.StageVelocityBounds` and `Euler.Torus.Induction.StageProfileFlowBounds`
prove from the bounds on the levels of the expansion.

## What stays open

All estimates are hypotheses here. The velocity, oscillation, mean and origin estimates and the
bounds on the pulled-back profile are proved in the two modules named above, the residual bound in
`Euler.Torus.Induction.StageResidualBounds`, the pressure bound in
`Euler.Torus.Induction.StagePressureBounds`, and the budget in
`Euler.Torus.Induction.StepNumericalBudgets`.
-/

@[expose] public section

open Set
open TorusEuler.HierarchyTwistedProfile
open scoped InnerProductSpace

namespace TorusEuler.ScheduledPhysicalStage

noncomputable section

variable {P : InductiveEulerParameters} {i : ℕ} {activationOld activation : ℝ}
  {k : Vec3} {hT : 0 < P.slab (i + 1) activation}

local notation "Tchild" => P.slab (i + 1) activation
local notation "D" => P.frequency i ^ (9 : ℕ)
local notation "freq" => P.frequency (i + 1)
local notation "nextFreq" => P.frequency (i + 2)
local notation "depth" => P.stepDepth i
local notation "q" => P.order (i + 1)

/-- The scheduled stage keeps the supplied cutoff on the actual approximation.
The cutoff tail and the mean and deformation prefactors are the entries
certified by the numerical budget at this order and depth.

In detail: let `parent` be a stage of index `i`, `b` an expansion over it at the depth of the
step, and `s` a truncation of its approximate velocity at the fifth power of the new frequency.
Assume the numerical budget of the step `i` for a table `cost`; the bounds of the cutoff with a
constant `C ≥ 0` and the tail entry of the table, assumed nonnegative; the size of the
approximate velocity, the residual bound, the oscillation and pressure bounds with the constant
`cost.step depth * D ^ P.exponentParameter`, and the mean bound with the constant
`cost.mean q depth`; the bound `‖k‖ ≤ D * freq` for the wave vector in labels; the bounds on the
pulled-back profile with a constant `B ≥ 0` such that `1 + 40 * B ≤ cost.step depth`; and the
bound for the two gradients at the origin. Then the definition returns a scheduled stage whose
truncation is `s` and whose cutoff function is `ψ`.

`TorusEuler.SelectedPhysicalStageSeed.exists_scheduledPhysicalStage_of_levels` uses it to close
the estimates of one step. The fields that are inequalities between constants and frequencies are
fields of the budget. The five Eulerian bounds are passed to
`TorusEuler.PhysicalWaveApproximationBounds.of_actual_readout` after the frequencies are
rewritten by the recurrence of the schedule. -/
def of_actual_readout {ι : Type*} {cost : InductiveEulerParameters.StepCosts ι}
    {a jetPower lossPower absolutePower : ℕ} {C B : ℝ} {ψ : Vec3 → ℝ}
    (parent : InductiveEulerStage P i activationOld)
    {geom : ParentGeometry hT parent.velocity parent.flow k}
    (b : PhysicalApproximationData geom parent.pressure depth)
    (properties : PhysicalApproximationProperties b)
    (numerical : P.StepNumericalBudget i a jetPower lossPower absolutePower C cost)
    (s : TruncatedChildStage Tchild
      ((P.frequency i ^ frequencyExponent P.exponentParameter q) ^ 5) ψ b.velocity b.residual)
    (hCutoff : s.CutoffBounds (b.potential properties) depth C (cost.cutoffTail depth))
    (hC : 0 ≤ C) (hK : 0 ≤ cost.cutoffTail depth)
    (hVelocity : ∀ t ∈ Icc 0 Tchild,
      1 + spatialHolderHalfNorm depth (b.velocity t) ≤ 3 * freq ^ (2 * (depth + 1)))
    (hResidual : ∀ t ∈ Icc 0 Tchild, spatialHolderHalfNorm 1 (b.residual t) ≤ nextFreq ^ (-7 / 2 : ℝ))
    (hOscillation : ∀ t ∈ Icc 0 Tchild, ∀ x,
      ‖b.oscillation t x‖ ≤ (cost.step depth * D ^ P.exponentParameter) * freq ^ (-5 / 4 : ℝ))
    (hMean : ∀ m ≤ q, ∀ t ∈ Icc 0 Tchild,
      SpatialHolderHalf m (b.meanCorrection t) ∧
        spatialHolderHalfNorm m (b.meanCorrection t) ≤
          cost.mean q depth * D ^ (P.exponentParameter * (m + 2)) * freq ^ (-5 / 2 : ℝ))
    (hPressure : ∀ t ∈ Icc 0 Tchild, ∀ x v : Vec3,
      ⟪v, fderiv ℝ (gradient (b.pressure t)) x v⟫_ℝ ≤
        ⟪v, fderiv ℝ (gradient (parent.pressure t)) x v⟫_ℝ +
          ((cost.step depth * D ^ P.exponentParameter) * freq ^ (-1 / 4 : ℝ)) * ‖v‖ ^ 2)
    (hk : ‖k‖ ≤ D * freq) (hB : 0 ≤ B) (hGamma : 1 + 40 * B ≤ cost.step depth)
    (hJets : s.PulledBackProfileJetBounds parent.flow b.profileVelocity freq
      ((D ^ a)⁻¹) (freq ^ (-1 / 2 : ℝ)) B D jetPower)
    (hCenter : ∀ t ∈ Icc activation Tchild,
      ‖fderiv ℝ (b.oscillationRemainder t) 0‖ + ‖fderiv ℝ (b.meanCorrection t) 0‖ ≤
        (cost.step depth * D ^ P.exponentParameter) * freq ^ (-5 / 12 : ℝ)) :
    ScheduledPhysicalStage parent b properties a := by
  -- the next frequency in terms of the parent frequency, by the recurrence of the schedule
  have hNext : nextFreq = (P.frequency i ^ frequencyExponent P.exponentParameter q) ^
      frequencyExponent P.exponentParameter (P.order (i + 2)) := by
    rw [P.frequency_step (i + 1), P.frequency_step i]
  have hOrderDepth : q ≤ depth + 1 :=
    (le_max_right 2 q).trans (numerical.order_le_depth.trans (Nat.le_succ depth))
  -- the constants are the table entries at this depth, and the budget gives their inequalities
  refine
    { symbol := ψ
      cutoff := s
      C := C
      K := cost.cutoffTail depth
      Cmean := cost.mean q depth
      B := B
      Γ := cost.step depth
      jetPower := jetPower
      cutoffBounds := hCutoff
      bounds := ?_
      cutoff_nonneg := hC
      tail_nonneg := hK
      tail_le_parent := numerical.cutoff_tail_le
      mean_le_parent := numerical.mean_le q hOrderDepth
      step_le_child := numerical.step_rate
      cutoff_le_next := numerical.cutoff_large
      parent_le_scale := numerical.coframe_dominates
      radius_pos := numerical.radius_pos
      jet_nonneg := hB
      radius_inv := by rw [inv_inv]
      carrier_le := hk
      flow_exponent := numerical.profile_exponent
      flow_constant := hGamma
      jets := hJets
      center := hCenter }
  -- the five Eulerian bounds, with the frequencies rewritten by the recurrence
  refine PhysicalWaveApproximationBounds.of_actual_readout (P := P) (n := i)
    (activationOld := activationOld) (activation := activation) (k := k) (hT := hT) (g := geom)
    parent b properties ?_ ?_ ?_ ?_ ?_
  · intro t ht
    simpa only [P.frequency_step i, InductiveEulerParameters.stepDepth] using hVelocity t ht
  · intro t ht
    rw [← hNext]
    exact hResidual t ht
  · intro t ht x
    rw [← P.frequency_step i]
    exact hOscillation t ht x
  · intro m hm t ht
    rw [← P.frequency_step i]
    exact hMean m hm t ht
  · intro t ht x v
    rw [← P.frequency_step i]
    exact hPressure t ht x v

end

end TorusEuler.ScheduledPhysicalStage
