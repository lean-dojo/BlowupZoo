/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchySelectedRecurrence.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.PhysicalSourceTerms
public import Euler.Torus.Hierarchy.SelectedLinearEstimates

/-!
# The recurrence between the norms of the levels, for the expansion over a parent

A list of bounds gives the recurrence between the norms of the levels of the expansion over a
parent. By `TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.selectedNormRecurrence`, if
the coefficients, the parent residual, the leading wave and the two linear solves are bounded with
constants `K`, `L` up to order `H`, then `actualMeasuredLevels` satisfies `HierarchyNormRecurrence`.
It also assumes `LeadingRelayData`, a weight `γ ≤ 1` and a leading input that vanishes before `t₀`
and outside a closed set of labels. `Euler.Torus.Induction.ProfileBounds` applies it to the stages
of the induction and then bounds every level by `TorusEuler.hierarchy_level_bounds_through_depth`.

## Motivation

The induction over the levels in Theorem 5.6 of the paper (Section 5.5) is a statement about a
table of norms: if the norms of the levels satisfy a recurrence from each level to the next,
with one constant, then every level has the size that the theorem states. Which estimates have
to be known for the expansion over an actual parent so that its norms satisfy this recurrence?
This module gives the list: the bounds for the coefficients of the parent that follow from
Proposition 5.1, the bound (5.10) for its residual, the bound (5.22) for the leading wave, and
the bounds (5.12) and (5.21) for the two linear problems. The other clauses of the recurrence
are proved from results of this folder. With the bounds of Theorem 5.6 the residual of each new
approximate solution in the proof of Theorem 1.1 is small.

## The idea

The recurrence bounds, at each level `p`, the two sources by the levels below, the mean and the
oscillation by their sources, and the divergence correction by its oscillation. The sources
are treated term by term, as in the proof of Theorem 5.6. The product estimates (5.39) bound
the label advections and the advections of the phase, at the cost of the norms of the rows of
`ℓ⁻¹ (DₐX)⁻¹` and of `h⁻¹ κ`. Lemma 5.5 bounds the corrections, by (5.31), and the linear terms of
the sources, by (5.32). Two identities are needed as well: the linear term of each level has
zero phase average, and the phase average of `H_p` is a sum of three kinds of terms with one
label derivative, after the integration by parts (5.42). By Proposition 5.4 the oscillatory
profiles vanish before the activation time `t₀`, so the weight `γ ≤ 1` can be put on either
factor of a product. One pair of constants `K`, `L` then serves all clauses: each hypothesis
asks that a constant of an estimate times a bound for a coefficient is at most `K L`.

## Main results

* **family**
  `TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.selectedNormRecurrence`: for
  every expansion of depth `P ≥ 1` with `LeadingRelayData` over a smooth periodic parent with its
  label flow, whose leading input vanishes before `t₀` and outside a closed set of labels, and
  every continuous positive weight `γ ≤ 1` on `[t₀, T]`: suppose that at the orders `n + 1 ≤ H`
  the bounds for the rows of `ℓ⁻¹ (DₐX)⁻¹`, for `h⁻¹ κ` and for the coefficients of the linear
  term, multiplied by the constants of the product rule and of Lemma 5.5, are at most `K L`
  (times `λ^(3/2)` for `h⁻¹ κ`); that `‖R_U ∘ X‖_[n] ≤ K λ^(-5/2)`; that
  `‖V_1‖_[n],γ + λ ‖𝗽_1‖_[n],γ ≤ K L λ^(-5/4)` for `n ≤ H`; that the mean solver loses one order
  with the factor `K L`; and that for `2 ≤ i ≤ P` the norms of `V_i` and `λ 𝗽_i` are at most `K L`
  times the norm of the source of level `i`. Then the table of the norms of the levels satisfies
  `HierarchyNormRecurrence` with `K` and `L`, at the depth `P` and up to the order `H`.

## Relations

The supports are `TorusEuler.HierarchyTwistedProfile.physicalConstruct_support_and_tail_on_inactive`
(`Euler.Torus.Hierarchy.PhysicalSupport`). The bounds (5.31) and (5.32) are
`selectedLinearEstimates` (`Euler.Torus.Hierarchy.SelectedLinearEstimates`), the bounds for the
terms of the sources are
`TorusEuler.HierarchyTwistedProfile.actualMeasuredLevels_sourceTermBounds`
(`Euler.Torus.Hierarchy.PhysicalSourceTerms`), and the two identities are
`average_selectedSourceBeforeMean_eq` and `average_selectedRelay_eq_zero`
(`Euler.Torus.Hierarchy.SelectedSourceIdentities`). The recurrence
`TorusEuler.HierarchyNormRecurrence` is defined in `Euler.Torus.Hierarchy.LevelBounds`, and it is
assembled by `TorusEuler.FiniteHierarchySolvers.construct_normRecurrence_from_terms`
(`Euler.Torus.Hierarchy.ConcreteRecurrence`).

The theorem is applied to the stages of the induction in `Euler.Torus.Induction.ProfileBounds`
and to every parent with the hypotheses of Subsection 5.1 in
`Euler.Torus.Paper.TruncatedHierarchyBounds`. In both the induction over the levels,
`TorusEuler.hierarchy_level_bounds`, then gives the bounds of Theorem 5.6.

## What stays open

Four bounds are hypotheses: for the residual of the parent, for the leading wave, for the mean
solve and for the transverse solve. They are proved in
`Euler.Torus.Hierarchy.ParentResidualNorm`, `Euler.Torus.Hierarchy.ParentSeedJetBudgets`,
`Euler.Torus.Hierarchy.PhysicalMeanBounds` and `Euler.Torus.Hierarchy.TransverseBudgets`. The
bounds for the coefficients are hypotheses too
(`Euler.Torus.Hierarchy.StageCoefficientCaps`). The module does not solve the recurrence, and it
does not assume the smallness condition `L⁶ λ^(-1/12) ≤ 1`, which enters only there.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData

noncomputable section

variable {T : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3} {p : Pressure}
  {hT : 0 < T} {d : ParentGeometry hT U X k} {P : ℕ}

local notation "I" => Icc (0 : ℝ) T
local notation "J" => Set.prod I (univ : Set Vec3)
local notation "VP" => HierarchyTwistedProfile T k Vec3
local notation "SP" => HierarchyTwistedProfile T k ℝ
local notation "Q²(" n ")" => hierarchyQuadraticConstant (Fin 4) n ^ (2 : ℕ)

set_option maxHeartbeats 3500000 in
/-- The exact selected physical profiles satisfy the weighted recurrence
once the primitive bounds have been estimated at the required orders.

Statement: let `b` be an expansion of depth `P ≥ 1` over a parent `U` that is smooth on the slab
and periodic, with label flow `X`. Suppose `LeadingRelayData b`, and that the leading input is
inactive before `t₀` and outside a closed set `S` of labels. Let `ℓ ≠ 0`, `h ≠ 0`, `freq > 0`,
`L ≥ 0`, `K ≥ 0`, and let `γ` be continuous and positive with `γ ≤ 1` on `[t₀, T]`. Suppose that
for every `n` with `n + 1 ≤ H`: the rows of `ℓ⁻¹ (DₐX)⁻¹` have norm `‖·‖_[n]` at most `rowCap n`
with `2 * (3 * Q²(n) * rowCap n) ≤ K * L`; `2 * Q²(n)` times `‖h⁻¹ κ‖_[n]` is at most
`K * L * freq ^ (3/2)`; and the coefficients of the linear term satisfy
`WaveRelayCoefficientBudget ℓ h n (relayCap n)` on `[t₀, T]`, with
`completionOrderConstant n * relayCap n ^ 2 ≤ K * L` and
`waveRelayOrderConstant n * relayCap n ^ 2 ≤ K * L`. Here `Q²(n)` is the square of
`hierarchyQuadraticConstant (Fin 4) n`.

Suppose also four bounds that this theorem does not prove: `‖parentResidual‖_[n]` is at most
`K * freq ^ (-5/2)` for `n + 1 ≤ H`; the leading wave has
`‖V_1‖_[n],γ + freq * ‖𝗽_1‖_[n],γ ≤ K * L * freq ^ (-5/4)` for `n ≤ H`; the mean solver satisfies
`‖B‖_[n] ≤ K * L * ‖f‖_[n+1]` on every admissible source `f`, for `n + 1 ≤ H`; and the entry
`osc n i` of each level `2 ≤ i ≤ P` is at most `K * L` times the entry `oscSource n i`, for
`n ≤ H`. Then the table `actualMeasuredLevels` of the norms of `b` satisfies
`HierarchyNormRecurrence` with `freq`, `L`, `K`, the depth `P` and the order `H`.

The recurrence is the hypothesis of the induction over the levels, `hierarchy_level_bounds`,
which gives the bounds of Theorem 5.6 of the paper. The four assumed bounds are (5.10), (5.22),
(5.12) and (5.21). The proof takes the supports from
`physicalConstruct_support_and_tail_on_inactive`, the bounds (5.31) and (5.32) from
`selectedLinearEstimates`, and the bounds for the terms of the sources from
`actualMeasuredLevels_sourceTermBounds`, with the two identities
`average_selectedSourceBeforeMean_eq` and `average_selectedRelay_eq_zero`. It concludes with
`FiniteHierarchySolvers.construct_normRecurrence_from_terms`. -/
theorem selectedNormRecurrence (b : PhysicalApproximationData d p P) (lead : LeadingRelayData b)
    {H : ℕ} (hP : 1 ≤ P) (hX : IsLabelFlowOn U X I)
    (hU : ContDiffOn ℝ ∞ (Function.uncurry U) J) (hper : ∀ t ∈ I, SpatiallyPeriodic (U t))
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T) {S : Set Vec3} (hS : IsClosed S)
    (inactive : b.leading.Inactive t₀ S)
    (ℓ h : ℝ) (hℓ : ℓ ≠ 0) (hh : h ≠ 0) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Icc t₀ T)) (hpos : ∀ t ∈ Icc t₀ T, 0 < γ t)
    (hγle : ∀ t ∈ Icc t₀ T, γ t ≤ 1) {freq L K : ℝ}
    (hf : 0 < freq) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (rowCap relayCap : ℕ → ℝ)
    (hrow : ∀ n, n + 1 ≤ H → ∀ i : Fin 3,
      unweightedSeminorm False ℓ h n hT (scaledCoframeRowProfile ℓ d.inverse i) ≤ rowCap n)
    (hRowCap : ∀ n, n + 1 ≤ H → 2 * (3 * Q²(n) * rowCap n) ≤ K * L)
    (hFastCap : ∀ n, n + 1 ≤ H →
      (2 * Q²(n)) * unweightedSeminorm False ℓ h n hT (scaledPhaseCoefficientProfile h d.covector) ≤
        K * L * freq ^ (3 / 2 : ℝ))
    (hCoeff : ∀ n, n + 1 ≤ H → WaveRelayCoefficientBudget ℓ h n (relayCap n)
      (fun (t : Icc t₀ T) a => d.inverse.val.val.val (t,a,0))
      (fun (t : Icc t₀ T) a => d.strain.val.val.val (t,a,0))
      (fun (t : Icc t₀ T) a => freq⁻¹ • d.covector.val.val.val (t,a,0)))
    (hCompleteCap : ∀ n, n + 1 ≤ H → completionOrderConstant n * relayCap n ^ 2 ≤ K * L)
    (hRelayCap : ∀ n, n + 1 ≤ H → waveRelayOrderConstant n * relayCap n ^ 2 ≤ K * L) :
    let U₀ : ℕ → Seminorm ℝ VP := fun n => unweightedSeminorm False ℓ h n hT
    let W : ℕ → Seminorm ℝ VP := fun n => amplitudeSeminorm False ℓ h n hT ht₀ htT γ hγ hpos
    let pressureNorm : ℕ → Seminorm ℝ SP := fun n => amplitudeSeminorm False ℓ h n hT ht₀ htT γ hγ hpos
    let s := actualMeasuredLevels b.operators b.profiles P b.leading.completionSwitch b.parentResidual
      freq hf.le ℓ h hT ht₀ htT γ hγ hpos
    (∀ n, n + 1 ≤ H → U₀ n b.parentResidual ≤ K * freq ^ hierarchyMeanExponent 2) →
    (∀ n ≤ H, W n b.leading.output.V + freq * pressureNorm n b.leading.output.p ≤
      K * L * freq ^ hierarchyOscExponent 1) →
    (∀ n, n+1 ≤ H → ∀ f hf', U₀ n (b.solvers.solveMean f hf').val.B ≤ K * L * U₀ (n+1) f) →
    (∀ n ≤ H, ∀ i ∈ Finset.Icc 2 P, s.osc n i ≤ K * L * s.oscSource n i) →
    HierarchyNormRecurrence s freq L K P H := by
  intro U₀ W pressureNorm s hResidual hSeed hMean hOsc
  obtain ⟨hSup, _, _⟩ := physicalConstruct_support_and_tail_on_inactive hT b.time_le_one hS
    d.inverse d.strain d.covector d.mean d.oscillation hP b.leading.completionSwitch b.parentResidual
    b.parentResidual_average b.leading.output inactive.velocity inactive.pressure inactive.completionSwitch
  have hVzero (i : ℕ) (t : ℝ) (ht : t ∈ I) (hl : t < t₀) (x : Vec3 × ℝ) :
      (b.profiles.V i).val.val.val (t,x) = 0 :=
    (hSup i).1 (x := (t,x)) ⟨⟨ht,mem_univ _⟩, Or.inl hl⟩
  have hCzero (i : ℕ) (t : ℝ) (ht : t ∈ I) (hl : t < t₀) (x : Vec3 × ℝ) :
      (b.profiles.C i).val.val.val (t,x) = 0 :=
    (hSup i).2.1 (x := (t,x)) ⟨⟨ht,mem_univ _⟩, Or.inl hl⟩
  have hLin (n : ℕ) (hn : n+1 ≤ H) := b.selectedLinearEstimates lead hX hU hper ℓ h hℓ n hf
    ht₀ htT γ hγ hpos (hCoeff n hn) (hCompleteCap n hn) (hRelayCap n hn)
  have hTerms := actualMeasuredLevels_sourceTermBounds hT d.inverse d.strain d.covector b.profiles P H
    b.leading.completionSwitch b.parentResidual hf.le ℓ h hℓ hh ht₀ htT γ hγ hpos hγle d.mean.inverse_independent
    hVzero hCzero rowCap hrow hRowCap hFastCap
    (b.solvers.construct_average_B P b.leading.completionSwitch b.parentResidual b.parentResidual_average b.leading.output)
    (fun i hi => b.average_selectedSourceBeforeMean_eq hX hU hper lead.pressure_mean lead.completion_mean hP
      (Finset.mem_Icc.mp hi).2)
    (fun i hi => b.average_selectedRelay_eq_zero lead.pressure_mean lead.completion_mean hi)
    hResidual (fun n hn => by simpa only [Real.rpow_neg_one] using (hLin n hn).2)
  refine b.solvers.construct_normRecurrence_from_terms hP b.leading.completionSwitch b.parentResidual
    b.parentResidual_average b.leading.output hf.le hL hK U₀ W pressureNorm
    (fun i j => slowLabelDivergenceProduct hT d.inverse (b.profiles.V i) (b.profiles.Y j))
    hSeed hMean ?_ hOsc hTerms
  intro n hn v hv
  have h := (hLin n hn).1 v hv
  simpa only [Real.rpow_neg_one] using h

end

end TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData
