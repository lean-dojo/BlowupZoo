/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchyPhysicalSupport.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.PhysicalSolvers
public import Euler.Torus.Hierarchy.SupportPropagation

/-!
# The supports of the correctors, for the solvers over a parent

The oscillatory profiles of the expansion over a parent inherit the support of the leading wave. By
`TorusEuler.HierarchyTwistedProfile.physicalConstruct_support_and_tail_on_inactive`, if the leading
wave, its pressure and the switching term of the completion vanish where `t < τ` or the label is
outside a closed set `S`, so do all `V_i`, `C_i` and `𝗽_i` built by `physicalSolvers`. It needs
`T ≤ 1` and depth `P ≥ 1`, and there the remainder is the sum of the products `(B_i·d)B_j` of two
means above the depth. `Euler.Torus.Hierarchy.PhysicalApproximation` reads this in the position.

## Motivation

Proposition 5.4 of the paper (Section 5.5) states that the oscillations `V_p`, their divergence
corrections `C_p`, the oscillatory pressures `𝗽_p` and the transverse sources vanish before the
activation time `t₀` and at the labels outside the support of the envelope, and that there the
remainder `R_P` consists of products of means only. Do the profiles that the endpoint inverse,
the forced amplitude equation and the curl completion produce over a parent have these
supports? This module proves it. The weighted bounds of Theorem 5.6 and the Eulerian reading of
Lemma 5.7 use these supports, and so does the statement of Theorem 7.1 that the oscillation
`O_j` vanishes on `[0, t_j]` and outside a small ball. In the proof of Theorem 1.1 that statement
gives the convergence of the sequence, in particular away from the origin.

## The idea

The propagation of the supports through the levels is proved once for abstract solvers. It
needs two facts about the solvers. The transverse solve must give a velocity and a pressure that
vanish wherever and as long as the source vanishes: the amplitude equation is a linear ordinary
differential equation at each label and phase, solved from zero data, and its pressure is a
primitive in the phase of an expression that is linear in the source and in the velocity. And
the completion must be the curl of the phase primitive, which is local in the label and in time.
Both hold for the solvers over a parent, so the general statement applies. The mean solve is
not asked to preserve any support: the means are present on the whole torus and from time zero.

## Main results

* **family** `TorusEuler.HierarchyTwistedProfile.physicalConstruct_support_and_tail_on_inactive`:
  let `0 < T ≤ 1`, let `G`, `M`, `κ` be coefficient profiles with records of mean and of
  transverse coefficients, `S` a closed set of labels, `τ` a real number and `P ≥ 1`. If the
  leading wave, its pressure and the switching term of the completion vanish at the points of
  the slab with `t < τ` or label outside `S`, then for the profiles built by `physicalSolvers`:
  every `V_i`, `C_i`, `𝗽_i` vanishes at these points, the transverse source of each level
  `2 ≤ i ≤ P` vanishes there, and there `R_P` equals the sum of the label advections
  `(B_i·d)B_j` over the pairs above the depth. The case `τ = 0` is included; then the region is
  the set of labels outside `S`.
* **family** `TorusEuler.HierarchyTwistedProfile.physicalConstruct_support_and_tail`: under the
  same hypotheses and `τ > 0`, the three conclusions hold at the points with `t ≤ τ` or label
  outside `S`, so the activation time is included.

## Relations

The two theorems are `TorusEuler.HierarchyTwistedProfile.construct_support_and_tail_on_inactive`
and `TorusEuler.HierarchyTwistedProfile.construct_support_and_tail` of
`Euler.Torus.Hierarchy.SupportPropagation`, applied to
`TorusEuler.HierarchyTwistedProfile.physicalSolvers` (`Euler.Torus.Hierarchy.PhysicalSolvers`).
The fact about the transverse solve is the field `inactive` of
`TorusEuler.HierarchyTwistedProfile.TransverseResult` (`Euler.Torus.Hierarchy.TwistedSolves`),
and the fact about the completion is
`TorusEuler.HierarchyTwistedProfile.complete_val_val_of_phaseMean_zero`
(`Euler.Torus.Hierarchy.TwistedCompletion`). The theorems are used in
`Euler.Torus.Hierarchy.PhysicalApproximation` (the oscillation vanishes outside the envelope and
through the activation time, and the residual there is the reading of the products of means), in
`Euler.Torus.Hierarchy.PhysicalPressureBounds`, `Euler.Torus.Hierarchy.TransverseNorms`,
`Euler.Torus.Hierarchy.SelectedRecurrence` and `Euler.Torus.Hierarchy.SelectedDepthTail`, and in
the folders `Induction`, `Paper` and `Terminal`.

## What stays open

That the leading wave, its pressure and the switching term vanish on the inactive region is a
hypothesis. `Euler.Torus.Launch.FirstPhysicalLeadingInput` supplies it for the first wave, with
`τ = 0`, and `Euler.Torus.Launch.LaterPhysicalLeadingInput` for the later waves. For `τ = 0`
nothing is said about the time slice `t = 0`; that case is treated in
`Euler.Torus.Hierarchy.PhysicalInitialSlice`.
-/

@[expose] public section

open Set

namespace TorusEuler.HierarchyTwistedProfile

variable {T τ : ℝ} {k : Vec3} {S : Set Vec3}

local notation "VP" => HierarchyTwistedProfile T k Vec3
local notation "MP" => HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3)

/-- The canonical physical solvers preserve support on the inactive region
for any activation time. At zero activation the region consists of the
labels outside the common envelope on the closed slab.

Statement: let `0 < T ≤ 1`, `S` closed, `τ` real and `P ≥ 1`, and let `mean` and `osc` be records
of coefficients for the profiles `G`, `M`, `κ`. If the leading velocity, the leading pressure and
the switching term of the completion vanish on `hierarchyInactiveRegion T τ S` (the points of
the slab with `t < τ` or label outside `S`), then for the profiles `u` that `physicalSolvers`
constructs at depth `P`: every `u.V i`, `u.C i` and `u.p i` vanishes on this region; the
transverse source of each level `2 ≤ i ≤ P` vanishes there; and there the remainder equals the
sum of `(B_i·d)B_j` over the pairs above the depth.

This is the support clause of Proposition 5.4 of the paper for the solvers over a parent, and the
bounds of a step are applied on the active region only because of it. The proof applies
`construct_support_and_tail_on_inactive`: the transverse solve vanishes where its source does
(field `inactive` of the solve) and the completion is the curl completion. -/
theorem physicalConstruct_support_and_tail_on_inactive
    (hT : 0 < T) (hT₁ : T ≤ 1) (hS : IsClosed S)
    (G M : MP) (κ : VP) (mean : MeanCoefficients G M) (osc : TransverseCoefficients M κ)
    {P : ℕ} (hP : 1 ≤ P) (completionSwitch parentResidual : VP)
    (hR : (twistedHierarchyOperators hT G M κ).average parentResidual = parentResidual)
    (leading : HierarchyTransverseOutput (twistedHierarchyOperators hT G M κ))
    (hLeadingV : EqOn leading.V.val.val.val 0 (hierarchyInactiveRegion T τ S))
    (hLeadingp : EqOn leading.p.val.val.val 0 (hierarchyInactiveRegion T τ S))
    (hSwitch : EqOn completionSwitch.val.val.val 0 (hierarchyInactiveRegion T τ S)) :
    let A := twistedHierarchyOperators hT G M κ
    let u := (physicalSolvers hT hT₁ G M κ mean osc).construct P completionSwitch parentResidual hR leading
    let U := hierarchyInactiveRegion T τ S
    (∀ i, EqOn (u.V i).val.val.val 0 U ∧ EqOn (u.C i).val.val.val 0 U ∧ EqOn (u.p i).val.val.val 0 U) ∧
    (∀ i ∈ Finset.Icc 2 P,
      let H := A.sourceBeforeMean u P completionSwitch i
      let f := -(H - A.average H) - hierarchyAdvectionAtLevel P 1 i (A.meanPhaseProduct u)
      EqOn f.val.val.val 0 U) ∧
    EqOn (A.remainder u P).val.val.val
      (∑ ij ∈ hierarchyTailPairs P 0, A.labelAdv (u.B ij.1) (u.B ij.2)).val.val.val U := by
  let solvers := physicalSolvers hT hT₁ G M κ mean osc
  refine construct_support_and_tail_on_inactive hT hS G M κ mean.inverse_independent osc.covector_ne_zero
    solvers hP completionSwitch parentResidual hR leading hLeadingV hLeadingp hSwitch ?_ ?_
  · intro f hf hzero
    let r := solveTransverse hT G M κ osc f hf
    have hz := r.inactive τ S (fun t ht a s hs => hzero (x := (t, a, s)) ⟨⟨ht, mem_univ _⟩, hs⟩)
    constructor
    · rintro ⟨t, a, s⟩ hx
      exact (hz t hx.1.1 a s hx.2).1
    · rintro ⟨t, a, s⟩ hx
      exact (hz t hx.1.1 a s hx.2).2
  · intro v hv
    exact complete_val_val_of_phaseMean_zero hT G κ osc.covector_independent osc.covector_ne_zero v hv

/-- The canonical physical solvers preserve the common label support and
vanish in the oscillatory components through a positive activation time.
On the inactive region their exact tail consists of slow mean products.

Statement: under the hypotheses of `physicalConstruct_support_and_tail_on_inactive` and `τ > 0`,
the three conclusions hold on `hierarchyInactiveThroughActivation T τ S`, the points of the slab
with `t ≤ τ` or label outside `S`. So the oscillatory profiles vanish at the activation time
too, as the paper states for the transverse solutions (`V = 0` for `t ≤ t₀`); the theorem
`PhysicalApproximationData.oscillation_eq_zero_through_activation` reads this on the Eulerian
graph. The proof applies `construct_support_and_tail` with the same two facts about the
solvers. -/
theorem physicalConstruct_support_and_tail
    (hT : 0 < T) (hT₁ : T ≤ 1) (hτ : 0 < τ) (hS : IsClosed S)
    (G M : MP) (κ : VP) (mean : MeanCoefficients G M) (osc : TransverseCoefficients M κ)
    {P : ℕ} (hP : 1 ≤ P) (completionSwitch parentResidual : VP)
    (hR : (twistedHierarchyOperators hT G M κ).average parentResidual = parentResidual)
    (leading : HierarchyTransverseOutput (twistedHierarchyOperators hT G M κ))
    (hLeadingV : EqOn leading.V.val.val.val 0 (hierarchyInactiveRegion T τ S))
    (hLeadingp : EqOn leading.p.val.val.val 0 (hierarchyInactiveRegion T τ S))
    (hSwitch : EqOn completionSwitch.val.val.val 0 (hierarchyInactiveRegion T τ S)) :
    let A := twistedHierarchyOperators hT G M κ
    let u := (physicalSolvers hT hT₁ G M κ mean osc).construct P completionSwitch parentResidual hR leading
    let U := hierarchyInactiveThroughActivation T τ S
    (∀ i, EqOn (u.V i).val.val.val 0 U ∧ EqOn (u.C i).val.val.val 0 U ∧ EqOn (u.p i).val.val.val 0 U) ∧
    (∀ i ∈ Finset.Icc 2 P,
      let H := A.sourceBeforeMean u P completionSwitch i
      let f := -(H - A.average H) - hierarchyAdvectionAtLevel P 1 i (A.meanPhaseProduct u)
      EqOn f.val.val.val 0 U) ∧
    EqOn (A.remainder u P).val.val.val
      (∑ ij ∈ hierarchyTailPairs P 0, A.labelAdv (u.B ij.1) (u.B ij.2)).val.val.val U := by
  let solvers := physicalSolvers hT hT₁ G M κ mean osc
  refine construct_support_and_tail hT hτ hS G M κ mean.inverse_independent osc.covector_ne_zero
    solvers hP completionSwitch parentResidual hR leading hLeadingV hLeadingp hSwitch ?_ ?_
  · intro f hf hzero
    let r := solveTransverse hT G M κ osc f hf
    have hz := r.inactive τ S (fun t ht a s hs => hzero (x := (t, a, s)) ⟨⟨ht, mem_univ _⟩, hs⟩)
    constructor
    · rintro ⟨t, a, s⟩ hx
      exact (hz t hx.1.1 a s hx.2).1
    · rintro ⟨t, a, s⟩ hx
      exact (hz t hx.1.1 a s hx.2).2
  · intro v hv
    exact complete_val_val_of_phaseMean_zero hT G κ osc.covector_independent osc.covector_ne_zero v hv

end TorusEuler.HierarchyTwistedProfile
