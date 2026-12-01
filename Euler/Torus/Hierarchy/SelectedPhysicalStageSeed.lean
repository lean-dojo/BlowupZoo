/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/SelectedPhysicalStageSeed.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.CenterWeight
public import Euler.Torus.Hierarchy.InductiveTransverseBudget
public import Euler.Torus.Hierarchy.SelectedLinearEstimates
public import Euler.Torus.Induction.StepNumericalBudgets

/-!
# The leading wave of a step of the induction, as one record

The first wave and every later wave of the construction are described by one record, a hypothesis of
the estimates of a step. `TorusEuler.SelectedPhysicalStageSeed` holds the wave vector and the seed
at the origin on `[t₀, T]`, the weight `γ ≤ 1`, the support of the leading input, the facts
`LeadingRelayData` and the bound `‖V_1‖_[n],γ + λ ‖𝗽_1‖_[n],γ ≤ seedCost n * D ^ 20 * λ^(-5/4)`.
Here `λ = P.frequency (i + 1)` and `D = P.frequency i ^ 9`.
`Euler.Torus.Induction.UniformStageEstimates` builds it and
`Euler.Torus.Induction.MeasuredStageReadout` uses it.

## Motivation

The first wave of the construction and the later waves are found in different ways, but the
estimates of Section 5 of the paper ask the same of each of them. What has to be known about
the leading wave of a step so that Theorem 5.6 and the estimates of Subsection 5.6 apply to its
expansion? This module states the answer once, as a record over a stage of the induction of
Theorem 7.1 as the parent: the wave at the origin with the two conditions (5.5), the weight
`γ ≤ 1`, the support of the leading term, the normalizations of level one, and the bound (5.22).
The fields of Theorem 7.1 are the approximate solutions whose limit is the solution of
Theorem 1.1.

## The idea

A step from the stage `U_i` has fixed scales: the parent bound `D = λ_i^9`, the frequency
`λ = λ_{i+1}` of the wave, the width `h = λ^(-1/2)` of the phase profile, and the radius
`ℓ = D^(-a)` of the envelope, with an exponent `a` that the record leaves free. The weight is
`γ(t) = λ^(3/4) |𝐚(t, 0)|`, where `𝐚(t, 0)` is the seed at the origin. With these scales the norms
`‖·‖_[n]` and `‖·‖_[n],γ` of Appendix D are fixed, and so is the table of the norms of the levels
of the expansion. The recurrence between the levels and every Eulerian estimate of the step are
stated for this one table, so that they can be combined.

## Main results

* **definition** `TorusEuler.SelectedPhysicalStageSeed`: for a stage of the induction on the time
  interval `[0, T]` of the next step with carrier `k`, an expansion `b` over it at the depth of
  the step, an exponent `a` and constants `seedCost n`, the record holds: a wave vector and a
  seed at the origin on `[t₀, T]`, `0 ≤ t₀ < T`, that solve their equations along the gradient
  of the stage at the origin and satisfy (5.5) with `D`; `|κ(t₀)| = λ`,
  `k = (DₐX(t₀, 0))ᵀ κ(t₀)` and `|k| ≤ D λ`; the weight `γ` is continuous and positive with
  `γ ≤ 1` on `[t₀, T]`; the leading input of `b` vanishes before `t₀` and outside the support of
  the periodized envelope of radius `ℓ`; the four facts of `LeadingRelayData`; and
  `‖V_1‖_[n],γ + λ ‖𝗽_1‖_[n],γ ≤ seedCost n · D^20 λ^(-5/4)` for every `n`.
* **definition** `TorusEuler.SelectedPhysicalStageSeed.measured`: the table of the norms of the
  levels of `b` (`actualMeasuredLevels`) at the depth of the step, with the scales `λ`, `ℓ`, `h`
  and the weight `γ` of the record.
* **family** `TorusEuler.SelectedPhysicalStageSeed.label_covector_norm`: for every such record
  the wave vector `κ(t, 0) = (DₐX(t, 0))⁻ᵀ k` transported by the flow of the stage has length
  `λ` at the time `t₀`.

## Relations

The stage on the time interval of the step is `TorusEuler.InductiveEulerStage.OnSlab`
(`Euler.Torus.Induction.ParentGeometry`), and the depth is
`TorusEuler.InductiveEulerParameters.stepDepth` (`Euler.Torus.Induction.StepNumericalBudgets`).
The wave at the origin is `TorusEuler.LocalizedAmplitude.CenterWaveOn`
(`Euler.Torus.Amplification.LocalizedSeed`), the support condition is
`TorusEuler.HierarchyTwistedProfile.PhysicalLeadingInput.Inactive`
(`Euler.Torus.Hierarchy.PhysicalApproximation`), and the normalizations of level one are
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.LeadingRelayData`
(`Euler.Torus.Hierarchy.SelectedLinearEstimates`). The identification of the wave vector at the
origin with the transported one is
`TorusEuler.InductiveEulerStage.OnSlab.centerCovector_eq_labelWaveVector`
(`Euler.Torus.Hierarchy.InductiveTransverseBudget`).

`Euler.Torus.Induction.UniformStageEstimates` builds the record for the first wave, with
`t₀ = 0`, and for every later wave. It is the hypothesis of
`TorusEuler.SelectedPhysicalStageSeed.exists_scheduledPhysicalStage_of_levels`
(`Euler.Torus.Induction.MeasuredStageReadout`), which derives the estimates of the step from the
bounds of the levels.

## What stays open

The module proves no estimate. All fields are hypotheses about the wave; they are proved for
the waves of the construction in the folder `Induction`, from the results of the folders
`Amplification` and `Launch`. The exponent `20` of `D` in the bound for the leading term is the
one that `Euler.Torus.Hierarchy.SeedDerivativeBudgets` gives; the paper has an unnamed absolute
exponent there. The normalization `max |𝐚(t, 0)| = λ^(-3/4)` of the paper enters only as `γ ≤ 1`.
-/

@[expose] public section

open Set
open TorusEuler.HierarchyTwistedProfile
open TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData

namespace TorusEuler

noncomputable section

variable {P : InductiveEulerParameters} {i : ℕ} {oldActivation activation : ℝ}
  {parent : InductiveEulerStage P i oldActivation} {k : Vec3} {hT : 0 < P.slab (i + 1) activation}

local notation "slabEnd" => P.slab (i + 1) activation
local notation "freq" => P.frequency (i + 1)
local notation "parentScale" => P.frequency i ^ (9 : ℕ)
local notation "activeSlab" => Icc activation slabEnd
local notation "radius" a => (parentScale ^ a)⁻¹
local notation "width" => freq ^ (-1 / 2 : ℝ)
local notation "weight" center => (fun t : ℝ => freq ^ (3 / 4 : ℝ) * ‖center t‖)

/-- The normalized leading term, its exact activation relay, and its
measured seminorms on the active part of the physical parent slab.

In detail: `parent` is the stage `U_i` of the induction, `d` its restriction to the time interval
`[0, T]` of the next step, `T = P.slab (i + 1) activation`, with the carrier `k`, and `b` an
expansion over it at the depth `P.stepDepth i`. Write `λ = P.frequency (i + 1)`,
`D = P.frequency i ^ 9`, `ℓ = D⁻ᵃ`, `h = λ^(-1/2)`, `t₀ = activation` and
`γ(t) = λ^(3/4) ‖center t‖`. The record holds: the functions `covector` and `center`, the wave
vector and the seed at the origin; `0 ≤ t₀ < T`; `‖covector t₀‖ = λ`; the carrier is the pull-back
`k = (DₐX(t₀, 0))ᵀ (covector t₀)`, and `‖k‖ ≤ D λ`; `center_wave`, the equations of the two
functions along the gradient of the stage at the origin on `[t₀, T]`, with the two conditions
(5.5) of the paper for the constant `D`; `γ` is continuous, positive and at most one on
`[t₀, T]`; the leading input of `b` vanishes before `t₀` and at the labels outside the support of
the periodized envelope of radius `ℓ`; `relay`, the four facts of `LeadingRelayData`; and
`seed_le`, the bound `‖V_1‖_[n],γ + λ ‖𝗽_1‖_[n],γ ≤ seedCost n * D ^ 20 * λ^(-5/4)` at every order
`n`, which is (5.22) with explicit constants. The first wave and every later wave of the
construction give such a record, and the estimates of a step are proved from it. -/
structure SelectedPhysicalStageSeed (d : parent.OnSlab hT k)
    (b : PhysicalApproximationData d.geometry parent.pressure (P.stepDepth i))
    (a : ℕ) (seedCost : ℕ → ℝ) where
  center : ℝ → Vec3
  covector : ℝ → Vec3
  activation_nonneg : 0 ≤ activation
  activation_lt : activation < slabEnd
  covector_norm : ‖covector activation‖ = freq
  carrier_eq : k = (fderiv ℝ (parent.flow 0 activation) (0 : Vec3)).adjoint (covector activation)
  carrier_le : ‖k‖ ≤ parentScale * freq
  center_wave : LocalizedAmplitude.CenterWaveOn (fun t => fderiv ℝ (parent.velocity t) 0)
    covector center activation slabEnd parentScale
  weight_continuous : ContinuousOn (weight center) activeSlab
  weight_pos : ∀ t ∈ activeSlab, 0 < (weight center) t
  weight_le_one : ∀ t ∈ activeSlab, (weight center) t ≤ 1
  leading_inactive : b.leading.Inactive activation (tsupport (periodizeCentered (radialEnvelope (radius a))))
  relay : LeadingRelayData b
  seed_le : ∀ n,
    amplitudeSeminorm False (radius a) width n hT activation_nonneg activation_lt.le
      (weight center) weight_continuous weight_pos b.leading.output.V +
      freq * amplitudeSeminorm False (radius a) width n hT activation_nonneg activation_lt.le
        (weight center) weight_continuous weight_pos b.leading.output.p ≤
    seedCost n * parentScale ^ (20 : ℕ) * freq ^ hierarchyOscExponent 1

namespace SelectedPhysicalStageSeed

variable {d : parent.OnSlab hT k}
  {b : PhysicalApproximationData d.geometry parent.pressure (P.stepDepth i)}
  {a : ℕ} {seedCost : ℕ → ℝ}

/-- The weight `γ(t) = λ^(3/4) ‖center t‖` of the record, with `λ = P.frequency (i + 1)`: the size
of the seed at the origin, normalized as in Subsection 5.1 of the paper. -/
abbrev gamma (s : SelectedPhysicalStageSeed d b a seedCost) : ℝ → ℝ := weight s.center

/-- The recurrence and every physical readout use the same measured
profiles and their same positive time weight. For `hf : 0 ≤ λ` this is the table
`actualMeasuredLevels` of the norms of the levels of `b` at the depth `P.stepDepth i`, with the
frequency `λ = P.frequency (i + 1)`, the radius `ℓ = D⁻ᵃ`, the width `h = λ^(-1/2)` and the weight
`gamma` on `[t₀, T]`. -/
abbrev measured (s : SelectedPhysicalStageSeed d b a seedCost) (hf : 0 ≤ freq) :=
  actualMeasuredLevels b.operators b.profiles (P.stepDepth i) b.leading.completionSwitch
    b.parentResidual freq hf (radius a) width hT s.activation_nonneg s.activation_lt.le
    s.gamma s.weight_continuous s.weight_pos

/-- The wave vector at the origin transported by the flow of the stage,
`labelWaveVector parent.flow 0 0 k t`, has length `λ = P.frequency (i + 1)` at the activation
time. This is the normalization `|κ(t₀, 0)| = λ` of Subsection 5.1 of the paper for the
coefficient `κ` of the expansion. The transported vector equals `covector` on `[t₀, T]` by
`InductiveEulerStage.OnSlab.centerCovector_eq_labelWaveVector`, and `‖covector t₀‖ = λ` is a
field of the record. -/
theorem label_covector_norm (s : SelectedPhysicalStageSeed d b a seedCost) :
    ‖labelWaveVector parent.flow 0 0 k activation‖ = freq := by
  have ht : activation ∈ Icc 0 slabEnd := ⟨s.activation_nonneg, s.activation_lt.le⟩
  have eq := d.centerCovector_eq_labelWaveVector ht s.carrier_eq s.center_wave.covector
    ⟨le_rfl, ht.2⟩
  rw [← eq, s.covector_norm]

end SelectedPhysicalStageSeed

end

end TorusEuler
