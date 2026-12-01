/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/ScheduledPhysicalStage.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Induction.PhysicalWaveStageClosure
public import Euler.Torus.Induction.StepNumericalBudgets

/-!
# A scheduled stage: one truncated expansion with the bounds that close a step

A step of the induction closes when a list of bounds is known for one expansion over the parent
stage and for its frequency truncation. The record `TorusEuler.ScheduledPhysicalStage` holds that
list: the cutoff with its bounds, the sizes of the expansion, the bounds on the pulled-back profile,
the gradient at the origin, and inequalities between the constants and the frequencies. Nothing is
proved here. `Euler.Torus.Induction.ScheduledReadout` builds the record, and
`Euler.Torus.Induction.FirstStageAssembly` and `Euler.Torus.Induction.LaterStageAssembly` turn it
into the base and a step of the induction.

## Motivation

What must be known about the expansion over a parent and about its frequency cutoff, so that the
truncated field is the next approximate solution of Theorem 7.1 of the paper? This module
collects that list in one record. The record is the interface between the estimates of Section 5
(Lemmas 5.8, 5.9 and 5.10 and Proposition 5.11) and items 4 to 6 of the proof of Theorem 7.1 in
Section 7.2.

## The idea

A step has a parent `U` with frequency `μ`, a wave of frequency `λ`, the expansion `V = U + W` of
the depth `P` of (7.2), and the truncation `u = S_Λ V` with `Λ = λ⁵`. The number that bounds the
parent is `D = μ⁹`. The step closes when five groups of facts are known about these same fields.
The first is the truncation with its bounds (5.56). The second is the size, before the
truncation, of `V`, of its residual, of the oscillation and of the mean, and the upper bound for
the Hessian of the pressure. The third is the bounds on the profile of `W`, pulled back by the
flow of the parent, that the flow lemma (Lemma 5.10) asks for. The fourth is the gradient of the
corrections at the origin. The fifth is the numerical inequalities between the constants and the
frequencies, such as `C_step ≤ λ^(1/32)` of (7.8). The record has fields for each group, and it
names the constants so that they can be read from a table that is fixed before the schedule.
All estimates and the cutoff refer to one actual expansion on the common schedule.

## Main results

* **definition** `TorusEuler.ScheduledPhysicalStage`: for a parent stage of index `i`, an
  expansion over it at the depth `TorusEuler.InductiveEulerParameters.stepDepth` with its
  qualitative properties, and an exponent `a` of the envelope radius `D⁻ᵃ`, the record holds a
  cutoff function, the truncation of the approximate velocity at `Λ = λ⁵` on the time slab of the
  new stage, constants `C`, `K`, `Cmean`, `B`, `Γ` and an exponent, and the following facts, with
  `C_step = Γ D^b` and `b` the exponent parameter of the schedule:
  the bounds (5.56) for the truncation with the constants `C` and `K`;
  `1 + ‖V‖ ≤ 3 λ^(2(P+1))` in `C^{P,1/2}` and `‖R_V‖ ≤ λ₊^(-7/2)` in `C^{1,1/2}`, where `λ₊` is
  the next frequency; `|W_osc| ≤ C_step λ^(-5/4)`; `‖W̄‖ ≤ Cmean D^(b(m+2)) λ^(-5/2)` in
  `C^{m,1/2}` for `m` up to the order of the step; `D²Π ≤ D²p_U + C_step λ^(-1/4) Id`;
  `K ≤ μ`, `Cmean ≤ μ`, `C_step ≤ λ^(1/32)`, `max 2 (2C)² ≤ λ₊`, `μ ≤ D`, `|k_*| ≤ D λ`;
  the two conditions `max a 1 + (max a 1 + jetPower) + 1 ≤ b` and `1 + 40 B ≤ Γ` of the flow
  lemma, and the bounds on the pulled-back profile with the constant `B D^jetPower`;
  and `|∇(W_osc - V₁)(t, 0)| + |∇W̄(t, 0)| ≤ C_step λ^(-5/12)` from the activation time on.

## Relations

The record is built from `TorusEuler.TruncatedChildStage` and
`TorusEuler.TruncatedChildStage.CutoffBounds` (`Euler.Torus.Induction.TruncatedChildStage`), from
`TorusEuler.PhysicalWaveApproximationBounds` and
`TorusEuler.TruncatedChildStage.PulledBackProfileJetBounds`
(`Euler.Torus.Induction.PhysicalWaveStageClosure`), and from the expansion
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData`
(`Euler.Torus.Hierarchy.PhysicalApproximation`).

`TorusEuler.ScheduledPhysicalStage.of_actual_readout` (`Euler.Torus.Induction.ScheduledReadout`)
constructs a record from a numerical budget and the estimates, and
`TorusEuler.SelectedPhysicalStageSeed.exists_scheduledPhysicalStage_of_levels`
(`Euler.Torus.Induction.MeasuredStageReadout`) supplies those estimates from the bounds on the
levels of the expansion. `TorusEuler.InductiveFirstWaveSelection.exists_base` and
`TorusEuler.InductiveEulerTip.SelectedLaterInput.exists_inductiveEulerStep` turn a record into the
base and into a step of the induction. `TorusEuler.UniformPhysicalEstimates` is the statement that
every selected wave has a record, and `TorusEuler.ScheduledEulerBase` and
`TorusEuler.ScheduledEulerStep` keep the record of each step.

## What stays open

Nothing is proved in this module: the record is a list of hypotheses. Its fields are discharged
for every selected wave in `Euler.Torus.Induction.UniformStageEstimates`. The constants are not
unique, and no field says that the cutoff function is radial or has values in `[0, 1]`.
-/

@[expose] public section

open Set
open TorusEuler.HierarchyTwistedProfile

namespace TorusEuler

noncomputable section

variable {P : InductiveEulerParameters} {i : ℕ} {activationOld activation : ℝ}
  {k : Vec3} {hT : 0 < P.slab (i + 1) activation}

local notation "D" => P.frequency i ^ (9 : ℕ)
local notation "childFrequency" => P.frequency (i + 1)
local notation "r" a => ((D ^ a)⁻¹)
local notation "width" => childFrequency ^ (-1 / 2 : ℝ)

/-- The graph, pressure, and deformation estimates refer to the same
finite expansion and the same Fourier cutoff.

Let `parent` be a stage of index `i` with frequency `μ`, let `λ` and `λ₊` be the next two
frequencies, `D = μ⁹`, and let `b` be an expansion over the parent at the depth of the step, with
approximate velocity `V`, residual `R_V` and pressure `Π`. The record says that `V` has a
truncation `cutoff` at `Λ = λ⁵` with the cutoff function `symbol`, on the slab `[0, S]` of the new
stage, and that the step closes for it. With `C_step = Γ D^e`, where `e` is the exponent parameter
of the schedule, the fields are:
`cutoffBounds`, the bounds (5.56) for the truncation with the constants `C` and `K`;
`bounds`, the size of `V` at the order of the depth, `‖R_V‖ ≤ λ₊^(-7/2)` in `C^{1,1/2}`, the
oscillation at most `C_step λ^(-5/4)`, the mean at most `Cmean D^(e(m+2)) λ^(-5/2)` in `C^{m,1/2}`
for `m` up to the order of the step, and `D²Π ≤ D²p + C_step λ^(-1/4) Id` for the pressure `p` of
the parent;
`cutoff_nonneg`, `tail_nonneg` and `jet_nonneg`, which say that `C`, `K` and `B` are not negative;
`tail_le_parent`, `mean_le_parent`, `step_le_child`, `cutoff_le_next` and `parent_le_scale`, the
inequalities `K ≤ μ`, `Cmean ≤ μ`, `C_step ≤ λ^(1/32)`, `max 2 (2C)² ≤ λ₊` and `μ ≤ D`;
`radius_pos`, `radius_inv` and `carrier_le`, for the envelope radius `D⁻ᵃ` and the wave vector
`k` of the wave in labels, `‖k‖ ≤ D λ`;
`flow_exponent`, `flow_constant` and `jets`, the hypotheses of the flow lemma (Lemma 5.10 of the
paper) for the profile of the expansion pulled back by the flow of the parent, plus the tail of
the truncation;
`center`, the bound `C_step λ^(-5/12)` at the origin, from the activation time on, for the
gradient of the oscillation without its leading wave plus the gradient of the mean.

The record is what `TorusEuler.InductiveFirstWaveSelection.exists_base` and
`TorusEuler.InductiveEulerTip.SelectedLaterInput.exists_inductiveEulerStep` need in order to make
the next stage. Nothing is proved here. -/
structure ScheduledPhysicalStage (parent : InductiveEulerStage P i activationOld)
    {geom : ParentGeometry hT parent.velocity parent.flow k}
    (b : PhysicalApproximationData geom parent.pressure (P.stepDepth i))
    (properties : PhysicalApproximationProperties b) (a : ℕ) where
  symbol : Vec3 → ℝ
  cutoff : TruncatedChildStage (P.slab (i + 1) activation)
    ((P.frequency i ^ frequencyExponent P.exponentParameter (P.order (i + 1))) ^ 5)
    symbol b.velocity b.residual
  C : ℝ
  K : ℝ
  Cmean : ℝ
  B : ℝ
  Γ : ℝ
  jetPower : ℕ
  cutoffBounds : cutoff.CutoffBounds (b.potential properties) (P.stepDepth i) C K
  bounds : PhysicalWaveApproximationBounds parent activation b.velocity b.residual
    b.oscillation b.meanCorrection (b.potential properties) (Γ * D ^ P.exponentParameter) Cmean
  cutoff_nonneg : 0 ≤ C
  tail_nonneg : 0 ≤ K
  tail_le_parent : K ≤ P.frequency i
  mean_le_parent : Cmean ≤ P.frequency i
  step_le_child : Γ * D ^ P.exponentParameter ≤ childFrequency ^ (1 / 32 : ℝ)
  cutoff_le_next : max 2 ((2 * C) ^ (2 : ℕ)) ≤ P.frequency (i + 2)
  parent_le_scale : P.frequency i ≤ D
  radius_pos : 0 < r a
  jet_nonneg : 0 ≤ B
  radius_inv : (r a)⁻¹ ≤ D ^ a
  carrier_le : ‖k‖ ≤ D * childFrequency
  flow_exponent : max a 1 + (max a 1 + jetPower) + 1 ≤ P.exponentParameter
  flow_constant : 1 + 40 * B ≤ Γ
  jets : cutoff.PulledBackProfileJetBounds parent.flow b.profileVelocity childFrequency (r a) width B D jetPower
  center : ∀ t ∈ Icc activation (P.slab (i + 1) activation),
    ‖fderiv ℝ (b.oscillationRemainder t) 0‖ + ‖fderiv ℝ (b.meanCorrection t) 0‖ ≤
      (Γ * D ^ P.exponentParameter) * childFrequency ^ (-5 / 12 : ℝ)

end

end TorusEuler
