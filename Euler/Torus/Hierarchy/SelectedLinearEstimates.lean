/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchySelectedLinearEstimates.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.SelectedSourceIdentities
public import Euler.Torus.Hierarchy.TwistedRelayCoefficientBudget
public import Euler.Torus.Hierarchy.TwistedSelectedRelay

/-!
# The divergence corrections and the linear terms of the expansion over a parent

Over a parent, a divergence correction and the linear term it leaves gain a factor `λ⁻¹` and lose
one order. By
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.selectedLinearEstimates`, if the
coefficients satisfy `WaveRelayCoefficientBudget ℓ h n K` and `L` is at least two constants times
`K²`, then `‖C[v]‖_[n],γ ≤ L λ⁻¹ ‖v‖_[n+1],γ` for every `v` with zero phase average. It assumes
`LeadingRelayData`, the constants are `completionOrderConstant n` and `waveRelayOrderConstant n`,
and the linear term of each level `2 ≤ i ≤ P` gets the same factor.
`Euler.Torus.Hierarchy.SelectedRecurrence` uses both bounds.

## Motivation

Lemma 5.5 of the paper (Section 5.5) has two bounds in the weighted norms: (5.31) for the
divergence correction, `‖C[V]‖_[n],γ ≤ C_n D^C λ⁻¹ ‖V‖_[n+1],γ`, and (5.32) for the linear term
`(∂ₜ + M)C[V] + d𝗽` that the correction leaves. The induction of Theorem 5.6 uses the first for
the correction `C_p` of every level and the second for the linear term of the source `H_p` of
every level, which at level two has the switched form (5.25). Do both hold for the profiles of
the expansion over a parent, with one constant, and at level two with no source? This module
states them in the form that the recurrence between the norms of the levels takes. The bounds
of Theorem 5.6 make the residual of each new approximate solution in the proof of Theorem 1.1
small.

## The idea

Both bounds are proved for twisted profiles from one number `K` that bounds the coefficients of
the linear term: seven coefficients built from `(DₐX)⁻¹`, `M` and `κ / λ`. The correction then
costs `completionOrderConstant n * K ^ 2 * λ⁻¹` and the linear term
`waveRelayOrderConstant n * K ^ 2 * λ⁻¹`. For a parent, the inverse deformation and the wave
vector satisfy `∂ₜG = -G M` and `∂ₜκ = -Mᵀκ` along the flow, which is what the formula (5.33) for
the time derivative of the potential needs.

Level two needs facts about the leading wave. With a switch, `V_1 = χ̃ A_1` solves the transverse
equation with the source `χ̃' A_1`, and the linear term of `H_2` is `(∂ₜ + M)C_1 + d𝗽_1` minus the
second switching term `χ̃' C[A_1]`. This is the expression of Lemma 5.5 with source zero if the
first switching term has zero phase average and is perpendicular to `κ`, the second is the
divergence correction of the first, and the leading pressure has zero phase average. The record
`LeadingRelayData` collects these four facts. A cap `L` for both constants then gives the two
bounds with the single factor `L λ⁻¹`.

## Main results

* **definition** `TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.LeadingRelayData`:
  four facts about the leading input of an expansion: the leading pressure has zero phase
  average at every time and label; the first switching term `leadingSwitch` has zero phase
  average and is perpendicular to `κ`; and the second switching term `completionSwitch` is the
  divergence correction of the first.
* **family**
  `TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.selectedLinearEstimates`:
  for every expansion with `LeadingRelayData` over a smooth periodic parent with its label flow,
  every order `n`, `ℓ ≠ 0`, `λ > 0` and every continuous positive weight `γ` on `[t₀, T]`: if the
  coefficients satisfy `WaveRelayCoefficientBudget ℓ h n K` on `[t₀, T]` and `L` is at least
  `completionOrderConstant n * K ^ 2` and `waveRelayOrderConstant n * K ^ 2`, then
  `‖C[v]‖_[n],γ ≤ L λ⁻¹ ‖v‖_[n+1],γ` for every profile `v` with zero phase average, and for every
  level `2 ≤ i ≤ P` the linear term of `H_i` has `‖·‖_[n],γ` at most `L λ⁻¹` times the sum of the
  norms of order `n + 1` of `V_{i-1}`, of `λ 𝗽_{i-1}` and of the source `f_{i-1} + f_{i-1}^S`, which
  is zero at level one.
* **definition**
  `TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.completionOrderConstant`: the
  number `6 · 2^n · 2^(n+1)` times the numbers of sorted derivative words of order at most `n` and
  at most `n + 1`. It is the constant of (5.31) once the coefficients are bounded by `K`.

## Relations

The two bounds are `TorusEuler.HierarchyTwistedProfile.boundedWeightSeminorm_complete_le`
(`Euler.Torus.Hierarchy.TwistedRelayBounds`) and
`TorusEuler.HierarchyTwistedProfile.construct_amplitudeSeminorm_relayAtLevel_le`
(`Euler.Torus.Hierarchy.TwistedSelectedRelay`). The time equations of the coefficients are
`TorusEuler.HierarchyTwistedProfile.transportedWaveRelay_coefficient_timeEquations`
(`Euler.Torus.Hierarchy.TwistedRelayCoefficientBudget`), and the linear term of a level is
`TorusEuler.HierarchyOperators.relayAtLevel` (`Euler.Torus.Hierarchy.SourceAssembly`).

`Euler.Torus.Hierarchy.SelectedRecurrence` uses the theorem for the recurrence between the
norms of the levels. The record is a field of `TorusEuler.SelectedPhysicalStageSeed`
(`Euler.Torus.Hierarchy.SelectedPhysicalStageSeed`). Its four facts are proved for the first wave
in `Euler.Torus.Induction.FirstStageAssembly` and for the later waves in
`Euler.Torus.Induction.LaterStageAssembly`. The estimates with time derivatives are in
`Euler.Torus.Terminal.SelectedRelayTime`.

## What stays open

The bound `K` for the coefficients is a hypothesis. For a parent it holds with `K` a constant
times a fixed power of the parent bound `D`, by
`Euler.Torus.Hierarchy.TwistedRelayCoefficientBudget` and
`Euler.Torus.Hierarchy.StageCoefficientCaps`. The four facts of `LeadingRelayData` are hypotheses
about the leading wave; the module does not construct a wave that has them. The second estimate
bounds the linear term only; the products in `H_i` are bounded in
`Euler.Torus.Hierarchy.PhysicalSourceTerms`.
-/

@[expose] public section

open Set
open scoped ContDiff InnerProductSpace

namespace TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData

noncomputable section

variable {T : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3} {p : Pressure}
  {hT : 0 < T} {d : ParentGeometry hT U X k} {P : ℕ}

local notation "I" => Icc (0 : ℝ) T
local notation "J" => Set.prod I (univ : Set Vec3)
local notation "VP" => HierarchyTwistedProfile T k Vec3

/-- The leading equation and its completion give the exact linear relay
normalizations at the first correction. The record holds four facts about the leading input of
the expansion `b`: `pressure_mean`, the leading pressure `𝗽_1` has zero phase average at every
time and label; `activation_mean`, the first switching term `leadingSwitch`, in the paper
`χ̃' A_1`, has zero phase average; `activation_transverse`, it is perpendicular to the wave
vector `κ`; `completion_switch`, the second switching term `completionSwitch`, in the paper
`χ̃' C[A_1]`, is the divergence correction of the first. Under these facts the linear term of
level two is the expression of Lemma 5.5 of the paper with source zero, which is how (5.32) is
applied to the leading wave in `selectedLinearEstimates`. For a wave with no switch both
switching terms are zero. -/
structure LeadingRelayData (b : PhysicalApproximationData d p P) : Prop where
  pressure_mean : ∀ t ∈ I, ∀ a, phaseMean (fun s => b.leading.output.p.val.val.val (t,a,s)) = 0
  activation_mean : b.operators.average b.leading.leadingSwitch = 0
  activation_transverse : ∀ t ∈ I, ∀ a s,
    ⟪d.covector.val.val.val (t,a,0), b.leading.leadingSwitch.val.val.val (t,a,s)⟫_ℝ = 0
  completion_switch : b.leading.completionSwitch = b.solvers.complete b.leading.leadingSwitch

/-- Under `LeadingRelayData` the second switching term `completionSwitch` has zero phase average,
because it is the divergence correction of a profile with zero phase average. -/
theorem LeadingRelayData.completion_mean {b : PhysicalApproximationData d p P} (w : LeadingRelayData b) :
    b.operators.average b.leading.completionSwitch = 0 := by
  rw [w.completion_switch]
  exact b.solvers.average_complete _ w.activation_mean

/-- The coefficient-only factor of the exact curl estimate at finite order. It is
`6 * 2 ^ n * 2 ^ (n + 1)` times the numbers of sorted derivative words of order at most `n` and at
most `n + 1`: the constant `C_n` of the bound (5.31) of the paper once the coefficients are
bounded by a number `K`, as in `boundedWeightSeminorm_complete_le`. -/
def completionOrderConstant (n : ℕ) : ℝ :=
  6 * (hierarchyAdmissibleWords (Fin 4) n).card *
    (hierarchyAdmissibleWords (Fin 4) (n + 1)).card * (2 : ℝ) ^ n * (2 : ℝ) ^ (n + 1)

set_option maxHeartbeats 2000000 in
/-- The exact selected completion row and relay row from one common
normalized coefficient bound on the active interval.

Statement: let `b` be an expansion over a parent `U` that is smooth on the slab and periodic,
with label flow `X`, and suppose `LeadingRelayData b`. Let `ℓ ≠ 0`, `freq > 0`, `0 ≤ t₀ ≤ T`, and
let `γ` be continuous and positive on `[t₀, T]`. Suppose that the coefficients built from
`(DₐX)⁻¹`, `M` and `κ / freq` satisfy `WaveRelayCoefficientBudget ℓ h n K` on `[t₀, T]`, and that
`completionOrderConstant n * K ^ 2 ≤ L` and `waveRelayOrderConstant n * K ^ 2 ≤ L`. Then two bounds
hold in the weighted norms on `[t₀, T]`. First, for every profile `v` with zero phase average,
the norm of order `n` of its divergence correction `C[v]` is at most `L * freq⁻¹` times the norm
of order `n + 1` of `v`. Second, for every level `2 ≤ i ≤ P`, the norm of order `n` of the linear
term `relayAtLevel` of level `i` is at most `L * freq⁻¹` times the sum of the entries
`osc (n + 1) (i - 1)` and `oscSource (n + 1) (i - 1)` of the table `actualMeasuredLevels`.

These are (5.31) and (5.32) of Lemma 5.5 of the paper for the expansion over a parent, with `L`
in the place of `C_n D^C`; `selectedNormRecurrence` uses them for the corrections and for the
linear terms of the sources. The first follows from `boundedWeightSeminorm_complete_le`. The
second follows from `construct_amplitudeSeminorm_relayAtLevel_le`, with the time equations of
the coefficients from `transportedWaveRelay_coefficient_timeEquations`. -/
theorem selectedLinearEstimates (b : PhysicalApproximationData d p P) (lead : LeadingRelayData b)
    (hX : IsLabelFlowOn U X I) (hU : ContDiffOn ℝ ∞ (Function.uncurry U) J)
    (hper : ∀ t ∈ I, SpatiallyPeriodic (U t))
    (ℓ h : ℝ) (hℓ : ℓ ≠ 0) (n : ℕ) {freq K L : ℝ} (hf : 0 < freq)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Icc t₀ T)) (hpos : ∀ t ∈ Icc t₀ T, 0 < γ t)
    (hcoeff : WaveRelayCoefficientBudget ℓ h n K
      (fun (t : Icc t₀ T) a => d.inverse.val.val.val (t, a, 0))
      (fun (t : Icc t₀ T) a => d.strain.val.val.val (t, a, 0))
      (fun (t : Icc t₀ T) a => freq⁻¹ • d.covector.val.val.val (t, a, 0)))
    (hCompleteCap : completionOrderConstant n * K ^ 2 ≤ L)
    (hRelayCap : waveRelayOrderConstant n * K ^ 2 ≤ L) :
    let W : ℕ → Seminorm ℝ VP := fun j => amplitudeSeminorm False ℓ h j hT ht₀ htT γ hγ hpos
    let s := actualMeasuredLevels b.operators b.profiles P b.leading.completionSwitch b.parentResidual
      freq hf.le ℓ h hT ht₀ htT γ hγ hpos
    (∀ v, b.operators.average v = 0 → W n (b.solvers.complete v) ≤ L * freq⁻¹ * W (n+1) v) ∧
    (∀ i ∈ Finset.Icc 2 P, W n (b.operators.relayAtLevel b.profiles b.leading.completionSwitch i) ≤
      L * (freq⁻¹ * (s.osc (n+1) (i-1) + s.oscSource (n+1) (i-1)))) := by
  intro W s
  obtain ⟨B,hB⟩ := inverse_amplitude_has_bound isCompact_Icc (nonempty_Icc.mpr htT) hγ hpos
  have hGeom := transportedWaveRelay_coefficient_timeEquations hT hX (hU.of_le (by simp)) hper
    d.inverse d.strain d.covector (fun t ht a => d.inverse_value (t,a,0) ⟨ht,mem_univ _⟩)
    (fun t ht a => d.strain_value (t,a,0) ⟨ht,mem_univ _⟩)
    (fun t ht a => d.covector_value (t,a,0) ⟨ht,mem_univ _⟩)
  constructor
  · intro v hv
    have h := boundedWeightSeminorm_complete_le hT d.inverse d.covector v d.mean.inverse_independent
      d.oscillation.covector_independent d.oscillation.covector_ne_zero hv (Icc_subset_Icc_left ht₀)
      (fun t => (γ t)⁻¹) hB ℓ h hℓ n hf hcoeff.curl hcoeff.potential
    change W n (b.solvers.complete v) ≤ completionOrderConstant n * K ^ 2 * freq⁻¹ * W (n+1) v at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCompleteCap (inv_nonneg.mpr hf.le))
      (apply_nonneg _ _))
  · intro i hi
    have h := construct_amplitudeSeminorm_relayAtLevel_le hT d.inverse d.strain d.covector
      d.mean.inverse_independent (parentStrain_phaseIndependent (d := d)) d.oscillation.covector_independent
      d.oscillation.covector_ne_zero hGeom.1 hGeom.2 b.solvers (fun _ => rfl) hi
      b.leading.completionSwitch b.parentResidual b.leading.leadingSwitch b.parentResidual_average b.leading.output
      b.leading.momentum lead.completion_switch lead.activation_mean lead.activation_transverse lead.pressure_mean
      (fun f hf' => (solveTransverse hT d.inverse d.strain d.covector d.oscillation f hf').pressure_mean)
      ℓ h hℓ n hf ht₀ htT γ hγ hpos hcoeff
    change W n _ ≤ waveRelayOrderConstant n * K ^ 2 * freq⁻¹ *
      (s.osc (n+1) (i-1) + s.oscSource (n+1) (i-1)) at h
    rw [mul_assoc (waveRelayOrderConstant n * K ^ 2)] at h
    exact h.trans (mul_le_mul_of_nonneg_right hRelayCap (mul_nonneg (inv_nonneg.mpr hf.le)
      (add_nonneg (s.nonneg _ _).2.2.1 (s.nonneg _ _).1)))

end

end TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData
