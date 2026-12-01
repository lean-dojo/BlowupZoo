/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchySupportPropagation.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.ConcreteCompletion
public import Euler.Torus.Hierarchy.FiniteHierarchyConstruction
public import Euler.Torus.Hierarchy.TwistedProfiles

/-!
# Supports of the oscillatory correctors, and the remainder outside the envelope

If the leading wave, its pressure and the switching term vanish for `t < τ` and outside a closed set
`S` of labels, so do the oscillatory correctors, also at `t = τ`.
`TorusEuler.HierarchyTwistedProfile.construct_support_and_tail` proves this for all `V_i`, `C_i`,
`𝗽_i` when `τ > 0`, the transverse solve preserves the vanishing and the completion is the curl
completion. It needs `G` without phase and `κ` nowhere zero, and there `R_P` is the sum of
`(B_i·d)B_j` over the pairs above the depth. `Euler.Torus.Hierarchy.PhysicalSupport` applies it to
the solvers over a parent.

## Motivation

Where do the oscillatory correctors of the expansion live? Proposition 5.4 of the paper
(Section 5.5) states that the oscillations `V_p`, their divergence corrections `C_p`, the
oscillatory pressures `𝗽_p` and the transverse sources vanish before the activation time `t₀` and
at the labels outside the support of the envelope `g`, and that there the remainder `R_P` does
not depend on the phase. This module proves these support clauses for the expansion that the
recursion of `Euler.Torus.Hierarchy.FiniteHierarchyConstruction` builds. The weighted estimates
of Lemma 5.3 and of Theorem 5.6 hold only on the envelope and after activation, and the Eulerian
reading of Lemma 5.7 needs a profile without phase outside the envelope, so the bounds for a
step of the induction behind Theorem 1.1 use these clauses.

## The idea

Call a point `(t, a, s)` of the slab inactive when `t < t₀` or the label `a` lies outside a
closed set `S`, the support of the envelope. The inactive region is relatively open in the slab
and contains, with each point, all phases at the same time and label. So a smooth profile that
vanishes on it has vanishing derivatives there, and the profiles that vanish on it form a
subspace that every local operation of the expansion preserves: `∂ₜ + M`, the label gradient,
both advections in the argument that is differentiated, the label advection in its first
argument, the phase average and the curl of the phase primitive.

The propagation through the levels is algebra and is done once for abstract operators with these
laws. Suppose the oscillatory profiles below level `p` lie in the subspace. In `H_p` every term
then lies in it, except the label advections `(B_i·d)B_j` of two means. These do not depend on
the phase, so subtracting the phase average removes them. Each supplementary term
`(B_i·κ) ∂ₛY_j` has an oscillation of a lower level in its second argument. Hence the transverse
source of level `p` lies in the subspace, and so do the transverse solution, its pressure and its
divergence correction, provided that the two solvers preserve the subspace. The same computation
for the remainder leaves the products of two means above the depth. Finally a profile that
vanishes for `t < t₀` vanishes at `t = t₀` by continuity when `t₀ > 0`.

## Main results

* **definition** `TorusEuler.HierarchySupportLaws`: for abstract operators and subspaces `E₀` of
  the velocity profiles and `F₀` of the pressure profiles, the laws just listed, together with
  the law that the label advection of two profiles fixed by the average is fixed by the average.
* **lemma** `TorusEuler.HierarchySupportLaws.construct_mem`: for all operators with these laws,
  all solvers whose transverse solve and completion preserve the subspaces, a leading pair and a
  switching term in the subspaces and every depth `P ≥ 1`: every `V_i`, `C_i` lies in `E₀`,
  every `𝗽_i` in `F₀`, and the transverse source of each level `2 ≤ i ≤ P` lies in `E₀`.
* **lemma** `TorusEuler.HierarchySupportLaws.remainder_sub_mean_mem`: under the same laws, if all
  `V_i`, `C_i`, `𝗽_i` lie in the subspaces, then `R_P` minus the sum of `(B_i·d)B_j` over the
  pairs above the depth lies in `E₀`.
* **definition** `TorusEuler.hierarchyInactiveRegion` and
  `TorusEuler.hierarchyInactiveThroughActivation`: the points of the slab with `t < τ`, or with
  `t ≤ τ` for the second set, or with label outside `S`.
* **definition** `TorusEuler.HierarchyTwistedProfile.inactiveSubmodule`: the subspace of the
  twisted profiles that vanish on the inactive region.
* **lemma** `TorusEuler.HierarchyTwistedProfile.inactiveLaws`: for a closed set `S` and an
  inverse deformation `G` that does not depend on the phase, the operators on twisted profiles
  satisfy the laws for these subspaces.
* **lemma** `TorusEuler.HierarchySmoothProfile.profileCompletion_eq_zero_on_inactive`: for a
  closed set `S` and a wave vector that is nowhere zero, the divergence correction of a smooth
  profile that vanishes on the inactive region vanishes there.
* **family** `TorusEuler.HierarchyTwistedProfile.construct_support_and_tail`: for coefficient
  profiles `G` without phase, `M` and `κ` nowhere zero, a closed set `S`, a time `τ > 0`, a depth
  `P ≥ 1`, a leading pair and a switching term that vanish on the inactive region, and solvers
  whose transverse solve preserves vanishing on the inactive region and whose completion is the
  curl completion, the expansion satisfies: all `V_i`, `C_i`, `𝗽_i` and the transverse sources
  of the levels `2 ≤ i ≤ P` vanish at the points with `t ≤ τ` or label outside `S`, and at these
  points `R_P` equals the sum of `(B_i·d)B_j` over the pairs above the depth.
  `TorusEuler.HierarchyTwistedProfile.construct_support_and_tail_on_inactive` is the same
  statement on the region `t < τ`, without the hypothesis `τ > 0`.

## Relations

The operators, the term `H_p` and the remainder are `TorusEuler.HierarchyOperators`,
`TorusEuler.HierarchyOperators.sourceBeforeMean` and `TorusEuler.HierarchyOperators.remainder`
of `Euler.Torus.Hierarchy.Cancellation`. The recursion and the facts about it that the proofs
use (`FiniteHierarchySolvers.construct_transverse_selected`,
`FiniteHierarchySolvers.construct_completion`, `FiniteHierarchySolvers.construct_average_B`) are
in `Euler.Torus.Hierarchy.FiniteHierarchyConstruction`. The curl completion
`TorusEuler.HierarchySmoothProfile.profileCompletion` is in
`Euler.Torus.Hierarchy.ConcreteCompletion`, and the operators on twisted profiles are
`TorusEuler.HierarchyTwistedProfile.twistedHierarchyOperators` of
`Euler.Torus.Hierarchy.TwistedProfiles`. `construct_support_and_tail_on_inactive` is a corollary
of `construct_mem`, `remainder_sub_mean_mem` and `inactiveLaws`, and `construct_support_and_tail`
follows from it with `eq_zero_at_activation`.

`Euler.Torus.Hierarchy.PhysicalSupport` applies the two theorems to the solvers over a parent
(`physicalConstruct_support_and_tail`), `Euler.Torus.Hierarchy.SelectedDepthTail` uses
`inactiveLaws` for the bound of the remainder, and `Euler.Torus.Hierarchy.TransverseNorms` uses
`eq_zero_at_activation`. The support clauses of Proposition 5.4 in the form of the paper are
part of `TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.paper_hierarchy_identity`
(`Euler.Torus.Paper.HierarchyIdentity`).

## What stays open

Two properties of the solvers are hypotheses here: the transverse solve maps a source that
vanishes on the inactive region to a solution and a pressure that vanish there, and the
completion is the curl completion. `Euler.Torus.Hierarchy.PhysicalSupport` supplies both for the
solvers over a parent. The means `B_p` are not claimed to vanish anywhere; in the paper they are
present on the whole torus and from time zero on. The set `S` is any closed set of labels: that
it is the support of the envelope, inside the label cell, is used only in other modules.
-/

@[expose] public section

open ContinuousLinearMap Filter Set
open scoped ContDiff Topology

namespace TorusEuler

section OrderedSupport

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Local operations preserve vanishing on the inactive region. Slow
advection of two means is again fixed by the phase average. The record states this for abstract
operators `A` and subspaces `E₀` of the velocity profiles and `F₀` of the pressure profiles:
`∂ₜ + M` maps `E₀` to itself, the label gradient maps `F₀` to `E₀`, the label advection lies in
`E₀` when either argument does, the phase advection lies in `E₀` when its second argument does,
the phase average maps `E₀` to itself, and the label advection of two profiles fixed by the
average is fixed by the average. These are the only properties of the operators that the
propagation of the supports through the levels uses; `HierarchyTwistedProfile.inactiveLaws`
proves them for the operators on twisted profiles. -/
structure HierarchySupportLaws (A : HierarchyOperators E F)
    (E₀ : Submodule ℝ E) (F₀ : Submodule ℝ F) : Prop where
  material : ∀ {u}, u ∈ E₀ → A.material u ∈ E₀
  labelGrad : ∀ {q}, q ∈ F₀ → A.labelGrad q ∈ E₀
  labelAdv_left : ∀ {u}, u ∈ E₀ → ∀ v, A.labelAdv u v ∈ E₀
  labelAdv_right : ∀ u {v}, v ∈ E₀ → A.labelAdv u v ∈ E₀
  phaseAdv_right : ∀ u {v}, v ∈ E₀ → A.phaseAdv u v ∈ E₀
  average : ∀ {u}, u ∈ E₀ → A.average u ∈ E₀
  labelAdv_mean : ∀ {u v}, A.average u = u → A.average v = v →
    A.average (A.labelAdv u v) = A.labelAdv u v

namespace HierarchySupportLaws

variable {A : HierarchyOperators E F} {E₀ : Submodule ℝ E} {F₀ : Submodule ℝ F}

private theorem labelProduct_sub_mean_mem (L : HierarchySupportLaws A E₀ F₀)
    (u : HierarchyProfiles E F) (ij : ℕ × ℕ) (hi : u.Y ij.1 ∈ E₀) (hj : u.Y ij.2 ∈ E₀) :
    A.labelProduct u ij - A.labelAdv (u.B ij.1) (u.B ij.2) ∈ E₀ := by
  have h : A.labelProduct u ij - A.labelAdv (u.B ij.1) (u.B ij.2) =
      A.labelAdv (u.Y ij.1) (u.Z ij.2) + A.labelAdv (u.B ij.1) (u.Y ij.2) := by
    unfold HierarchyOperators.labelProduct
    simp only [HierarchyProfiles.Z, map_add, LinearMap.add_apply]
    abel
  rw [h]
  exact E₀.add_mem (L.labelAdv_left hi _) (L.labelAdv_right _ hj)

/-- On the inactive region the preliminary source is a sum of mean products.
Centering removes that sum, and every supplementary term has an inactive
oscillation in its second argument. -/
theorem transverseSource_mem (L : HierarchySupportLaws A E₀ F₀)
    (u : HierarchyProfiles E F) {P p : ℕ} (hp : 2 ≤ p)
    {completionSwitch : E} (hSwitch : completionSwitch ∈ E₀)
    (hB : ∀ i, A.average (u.B i) = u.B i)
    (hprev : ∀ i < p, u.V i ∈ E₀ ∧ u.C i ∈ E₀ ∧ u.p i ∈ F₀) :
    let H := A.sourceBeforeMean u P completionSwitch p
    (-(H - A.average H) - hierarchyAdvectionAtLevel P 1 p (A.meanPhaseProduct u)) ∈ E₀ := by
  let H := A.sourceBeforeMean u P completionSwitch p
  let meanLabel (ij : ℕ × ℕ) := A.labelAdv (u.B ij.1) (u.B ij.2)
  let D := hierarchyAdvectionAtLevel P 0 p meanLabel
  have hY (i : ℕ) (hi : i < p) : u.Y i ∈ E₀ :=
    E₀.add_mem (hprev i hi).1 (hprev (i - 1) (by omega)).2.1
  have hslow : hierarchyAdvectionAtLevel P 0 p (A.labelProduct u) - D ∈ E₀ := by
    unfold D hierarchyAdvectionAtLevel
    rw [← Finset.sum_sub_distrib]
    refine Submodule.sum_mem E₀ fun ij hij => ?_
    obtain ⟨hi, hj, hsum⟩ := hierarchy_indices_of_mem_level hij
    exact L.labelProduct_sub_mean_mem u ij (hY ij.1 (by omega)) (hY ij.2 (by omega))
  have hfast (w : ℕ × ℕ → E)
      (hw : ∀ ij, u.Y ij.2 ∈ E₀ → w ij ∈ E₀) :
      hierarchyAdvectionAtLevel P 1 p w ∈ E₀ := by
    unfold hierarchyAdvectionAtLevel
    refine Submodule.sum_mem E₀ fun ij hij => ?_
    obtain ⟨hi, hj, hsum⟩ := hierarchy_indices_of_mem_level hij
    exact hw ij (hY ij.2 (by omega))
  have hC := hfast (A.completionPhaseProduct u) fun ij hYj => L.phaseAdv_right _ hYj
  have hBfast := hfast (A.meanPhaseProduct u) fun ij hYj => L.phaseAdv_right _ hYj
  have hlin : A.material (u.C (p - 1)) + A.labelGrad (u.p (p - 1)) -
      (if p = 2 then completionSwitch else 0) ∈ E₀ := by
    have hi : p - 1 < p := by omega
    refine E₀.sub_mem (E₀.add_mem (L.material (hprev _ hi).2.1) (L.labelGrad (hprev _ hi).2.2)) ?_
    by_cases hp' : p = 2 <;> simp [hp', hSwitch]
  have hH : H - D ∈ E₀ := by
    have heq : H - D =
        (A.material (u.C (p - 1)) + A.labelGrad (u.p (p - 1)) -
          (if p = 2 then completionSwitch else 0)) +
        (hierarchyAdvectionAtLevel P 0 p (A.labelProduct u) - D) +
        hierarchyAdvectionAtLevel P 1 p (A.completionPhaseProduct u) := by
      dsimp only [H, HierarchyOperators.sourceBeforeMean]
      abel
    rw [heq]
    exact E₀.add_mem (E₀.add_mem hlin hslow) hC
  have hD : A.average D = D := by
    unfold D hierarchyAdvectionAtLevel
    rw [map_sum]
    exact Finset.sum_congr rfl fun ij _ => L.labelAdv_mean (hB ij.1) (hB ij.2)
  have hcenter : H - A.average H ∈ E₀ := by
    have heq : H - A.average H = (H - D) - A.average (H - D) := by
      rw [map_sub, hD]
      abel
    rw [heq]
    exact E₀.sub_mem hH (L.average hH)
  exact E₀.sub_mem (E₀.neg_mem hcenter) hBfast

/-- The ordered selection of the means and transverse solves preserves
the inactive-region support of every oscillatory component. In detail: let the operators satisfy
`HierarchySupportLaws` for `E₀` and `F₀`, let the leading oscillation lie in `E₀`, its pressure
in `F₀` and the switching term `completionSwitch` in `E₀`, and let the solvers be such that the
transverse solve of a source in `E₀` has its velocity in `E₀` and its pressure in `F₀`, and the
completion of a profile of `E₀` with zero average lies in `E₀`. Then for every depth `P ≥ 1` the
profiles of the recursion satisfy: every `V_i` and `C_i` lies in `E₀`, every `𝗽_i` lies in `F₀`,
and the transverse source of each level `2 ≤ i ≤ P` lies in `E₀`. With the subspaces of the
profiles that vanish on the inactive region this is the support clause of Proposition 5.4 of the
paper. The proof is a strong induction on the level: `transverseSource_mem` puts the source of
level `i` in `E₀` from the levels below, and the two solver hypotheses give `V_i`, `𝗽_i` and
`C_i`. -/
theorem construct_mem (L : HierarchySupportLaws A E₀ F₀)
    (solvers : FiniteHierarchySolvers A) {P : ℕ} (hP : 1 ≤ P)
    (completionSwitch parentResidual : E) (hR : A.average parentResidual = parentResidual)
    (leading : HierarchyTransverseOutput A)
    (hLeadingV : leading.V ∈ E₀) (hLeadingp : leading.p ∈ F₀) (hSwitch : completionSwitch ∈ E₀)
    (hSolve : ∀ f (hf : A.average f = 0), f ∈ E₀ →
      (solvers.solveTransverse f hf).val.V ∈ E₀ ∧ (solvers.solveTransverse f hf).val.p ∈ F₀)
    (hComplete : ∀ v ∈ E₀, A.average v = 0 → solvers.complete v ∈ E₀) :
    let u := solvers.construct P completionSwitch parentResidual hR leading
    (∀ i, u.V i ∈ E₀ ∧ u.C i ∈ E₀ ∧ u.p i ∈ F₀) ∧
    (∀ i ∈ Finset.Icc 2 P,
      let H := A.sourceBeforeMean u P completionSwitch i
      (-(H - A.average H) - hierarchyAdvectionAtLevel P 1 i (A.meanPhaseProduct u)) ∈ E₀) := by
  let u := solvers.construct P completionSwitch parentResidual hR leading
  have hB (i : ℕ) : A.average (u.B i) = u.B i :=
    solvers.construct_average_B P completionSwitch parentResidual hR leading i
  have hall (i : ℕ) : u.V i ∈ E₀ ∧ u.C i ∈ E₀ ∧ u.p i ∈ F₀ := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases hi : i = 0 ∨ P < i
      · obtain ⟨hv, hc, _, hp, _⟩ :=
          solvers.construct_eq_zero_of_index hP hi completionSwitch parentResidual hR leading
        rw [hv, hc, hp]
        exact ⟨E₀.zero_mem, E₀.zero_mem, F₀.zero_mem⟩
      have hiP : i ∈ Finset.Icc 1 P := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hc := solvers.construct_completion hiP completionSwitch parentResidual hR leading
      have hvp : u.V i ∈ E₀ ∧ u.p i ∈ F₀ ∧ A.average (u.V i) = 0 := by
        by_cases h1 : i = 1
        · subst i
          obtain ⟨hv, hp, _, _⟩ := solvers.construct_leading P completionSwitch parentResidual hR leading
          change u.V 1 = leading.V at hv
          change u.p 1 = leading.p at hp
          rw [hv, hp]
          exact ⟨hLeadingV, hLeadingp, leading.average_V⟩
        · have hiP' : i ∈ Finset.Icc 2 P := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          obtain ⟨hf, hv, hp⟩ :=
            solvers.construct_transverse_selected hiP' completionSwitch parentResidual hR leading
          rw [hv, hp]
          obtain ⟨hV, hP⟩ := hSolve _ hf
            (L.transverseSource_mem u (P := P) (by omega) hSwitch hB ih)
          exact ⟨hV, hP, (solvers.solveTransverse _ hf).val.average_V⟩
      refine ⟨hvp.1, ?_, hvp.2.1⟩
      change u.C i = solvers.complete (u.V i) at hc
      rw [hc]
      exact hComplete _ hvp.1 hvp.2.2
  refine ⟨hall, fun i hi => ?_⟩
  exact L.transverseSource_mem u (Finset.mem_Icc.mp hi).1 hSwitch hB (fun j _ => hall j)

/-- Outside the support of the completed oscillations, exactly the slow
products of two means remain in the hierarchy tail. In detail: under `HierarchySupportLaws`, if
every `V_i` and `C_i` lies in `E₀` and every `𝗽_i` in `F₀`, then the remainder `R_P` minus the sum
of the label advections `(B_i·d)B_j` over the pairs above the depth lies in `E₀`. For the
profiles that vanish on the inactive region this says that there `R_P` is a sum of products of
two means, hence without phase, which the Eulerian reading of the remainder needs. The proof
splits each `(Z_i·d)Z_j` into the product of the means and terms with a factor `Y`, and uses the
laws term by term. -/
theorem remainder_sub_mean_mem (L : HierarchySupportLaws A E₀ F₀)
    (u : HierarchyProfiles E F) (P : ℕ)
    (h : ∀ i, u.V i ∈ E₀ ∧ u.C i ∈ E₀ ∧ u.p i ∈ F₀) :
    A.remainder u P -
      (∑ ij ∈ hierarchyTailPairs P 0, A.labelAdv (u.B ij.1) (u.B ij.2)) ∈ E₀ := by
  have hY (i : ℕ) : u.Y i ∈ E₀ := E₀.add_mem (h i).1 (h (i - 1)).2.1
  have hslow : (∑ ij ∈ hierarchyTailPairs P 0, A.labelProduct u ij) -
      (∑ ij ∈ hierarchyTailPairs P 0, A.labelAdv (u.B ij.1) (u.B ij.2)) ∈ E₀ := by
    rw [← Finset.sum_sub_distrib]
    exact Submodule.sum_mem E₀ fun ij _ => L.labelProduct_sub_mean_mem u ij (hY _) (hY _)
  have hfast : (∑ ij ∈ hierarchyTailPairs P 1,
      (A.completionPhaseProduct u ij + A.meanPhaseProduct u ij)) ∈ E₀ :=
    Submodule.sum_mem E₀ fun ij _ => E₀.add_mem (L.phaseAdv_right _ (hY ij.2))
      (L.phaseAdv_right _ (hY ij.2))
  have heq : A.remainder u P - (∑ ij ∈ hierarchyTailPairs P 0, A.labelAdv (u.B ij.1) (u.B ij.2)) =
      (A.material (u.C P) + A.labelGrad (u.p P)) +
      ((∑ ij ∈ hierarchyTailPairs P 0, A.labelProduct u ij) -
        (∑ ij ∈ hierarchyTailPairs P 0, A.labelAdv (u.B ij.1) (u.B ij.2))) +
      (∑ ij ∈ hierarchyTailPairs P 1, (A.completionPhaseProduct u ij + A.meanPhaseProduct u ij)) := by
    unfold HierarchyOperators.remainder
    abel
  rw [heq]
  exact E₀.add_mem (E₀.add_mem (E₀.add_mem (L.material (h P).2.1) (L.labelGrad (h P).2.2)) hslow) hfast

end HierarchySupportLaws

end OrderedSupport

/-- Inactive points consist of preactivation time slices and labels
outside the common envelope, with all phases at each such point: the points `(t, a, s)` of the
slab `[0, T] × ℝ³ × ℝ` with `t < τ` or `a ∉ S`. With `τ` the activation time `t₀` and `S` the
support of the envelope this is the set `𝒪` of the proof of Proposition 5.4 of the paper, taken
with all phases. The oscillatory profiles of the expansion vanish on it. -/
def hierarchyInactiveRegion (T τ : ℝ) (S : Set Vec3) : Set HierarchyProfilePoint :=
  {x | x ∈ hierarchyProfileSlab T ∧ (x.1 < τ ∨ x.2.1 ∉ S)}

namespace HierarchySmoothProfile

variable {T τ : ℝ} {S : Set Vec3}

section Locality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The full slab derivative vanishes on the relatively open inactive region. -/
theorem fderivWithin_eq_zero_on_inactive (hT : 0 < T) (hS : IsClosed S)
    (f : HierarchySmoothProfile T E)
    (hf : EqOn f.val 0 (hierarchyInactiveRegion T τ S))
    {x : HierarchyProfilePoint} (hx : x ∈ hierarchyInactiveRegion T τ S) :
    fderivWithin ℝ f.val (hierarchyProfileSlab T) x = 0 := by
  let U : Set HierarchyProfilePoint := {y | y.1 < τ ∨ y.2.1 ∉ S}
  have hU : IsOpen U :=
    (isOpen_lt continuous_fst continuous_const).union
      (hS.isOpen_compl.preimage continuous_snd.fst)
  have hN : ∀ᶠ y in 𝓝[hierarchyProfileSlab T] x, y ∈ U :=
    nhdsWithin_le_nhds (hU.mem_nhds hx.2)
  have heq : f.val =ᶠ[𝓝[hierarchyProfileSlab T] x] (fun _ => (0 : E)) := by
    filter_upwards [hN, self_mem_nhdsWithin (s := hierarchyProfileSlab T)] with y hy hs
    exact hf ⟨hs, hy⟩
  have hd := heq.fderivWithin_eq_of_mem (𝕜 := ℝ) hx.1
  exact hd.trans ((hasFDerivWithinAt_const (0 : E) x (hierarchyProfileSlab T)).fderivWithin
    (uniqueDiffOn_hierarchyProfileSlab hT x hx.1))

private theorem fderiv_labelSlice_apply (f : HierarchySmoothProfile T E)
    {t : ℝ} (ht : t ∈ Icc 0 T) (a d : Vec3) (s : ℝ) :
    fderiv ℝ (fun b => f.val (t, b, s)) a d =
      fderivWithin ℝ f.val (hierarchyProfileSlab T) (t, a, s) (0, d, 0) := by
  let L := (inr ℝ ℝ (Vec3 × ℝ)).comp (inl ℝ Vec3 ℝ)
  have hx : (t, a, s) ∈ hierarchyProfileSlab T := ⟨ht, mem_univ _⟩
  have hF := ((smooth f).differentiableOn (by simp) (t, a, s) hx).hasFDerivWithinAt
  have hI : HasFDerivAt (fun b : Vec3 => (t, b, s)) L a :=
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) t (a, s)).comp a
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) a s)
  have hmem : ∀ᶠ b : Vec3 in 𝓝 a, (t, b, s) ∈ hierarchyProfileSlab T :=
    Eventually.of_forall fun _ => ⟨ht, mem_univ _⟩
  exact DFunLike.congr_fun (hF.comp_hasFDerivAt a hI hmem).fderiv d

/-- A strictly vanishing prefix includes the positive activation time
by continuity on the closed time slab. -/
theorem eq_zero_at_activation (f : HierarchySmoothProfile T E)
    (hτ : 0 < τ) (hτT : τ ≤ T)
    (hf : EqOn f.val 0 (hierarchyInactiveRegion T τ S)) (a : Vec3) (s : ℝ) :
    f.val (τ, a, s) = 0 := by
  have hc : Continuous (fun t : ℝ => (t, a, s)) := continuous_id.prodMk continuous_const
  have hfc : ContinuousOn (fun t => f.val (t, a, s)) (Icc 0 T) :=
    (smooth f).continuousOn.comp hc.continuousOn (fun _ ht => ⟨ht, mem_univ _⟩)
  have hsmall : Ico 0 τ ⊆ Icc 0 T := fun _ hy => ⟨hy.1, hy.2.le.trans hτT⟩
  have hcl : τ ∈ closure (Ico 0 τ) := by
    rw [closure_Ico hτ.ne]
    exact ⟨hτ.le, le_rfl⟩
  exact ((hfc τ ⟨hτ.le, hτT⟩).mono hsmall).eq_const_of_mem_closure hcl
    (fun y hy => hf ⟨⟨hsmall hy, mem_univ _⟩, Or.inl hy.2⟩)

end Locality

/-- The concrete normalized potential and its slow curl preserve the
support of the input transverse velocity. In detail: for `T > 0`, a closed set `S` of labels,
smooth coefficient profiles `G` and `κ` with `κ` nowhere zero, and a smooth profile `V` that
vanishes on the inactive region, the divergence correction `profileCompletion hT G κ hκ V`, the
profile `C[V] = d × Q[V]` of (3.5), vanishes on the inactive region. This is the solver
hypothesis `hComplete` of the support theorems, and the leading waves use it for `C[A₁]`. The
proof: the potential `Q[V]` is a phase primitive at a fixed time and label, so it vanishes on the
region; the region is relatively open, so the label derivative of `Q[V]` vanishes there too. -/
theorem profileCompletion_eq_zero_on_inactive (hT : 0 < T) (hS : IsClosed S)
    (G : HierarchySmoothProfile T (Vec3 →L[ℝ] Vec3)) (κ V : HierarchySmoothProfile T Vec3)
    (hκ : ∀ t ∈ Icc 0 T, ∀ a, κ.val (t, a, 0) ≠ 0)
    (hV : EqOn V.val 0 (hierarchyInactiveRegion T τ S)) :
    EqOn (profileCompletion hT G κ hκ V).val 0 (hierarchyInactiveRegion T τ S) := by
  let Q := profileWavePotential hT κ hκ V
  have hQ : EqOn Q.val 0 (hierarchyInactiveRegion T τ S) := by
    rintro ⟨t, a, s⟩ hx
    change Q.val (t, a, s) = 0
    have hv (σ : ℝ) : V.val (t, a, σ) = 0 :=
      hV (x := (t, a, σ)) ⟨⟨hx.1.1, mem_univ _⟩, hx.2⟩
    rw [show Q.val (t, a, s) =
      wavePotential (κ.val (t, a, 0)) (fun σ => V.val (t, a, σ)) s from
      profileWavePotential_apply hT κ hκ V hx.1.1 a s]
    exact wavePotential_zero_of_profile_zero hv s
  rintro ⟨t, a, s⟩ hx
  have hD := fderivWithin_eq_zero_on_inactive hT hS Q hQ hx
  have hlabel : fderiv ℝ (fun b => Q.val (t, b, s)) a = 0 := by
    apply ContinuousLinearMap.ext
    intro d
    rw [fderiv_labelSlice_apply Q hx.1.1 a d s, hD]
    rfl
  change (profileSlowCurl hT G Q).val (t, a, s) = 0
  rw [profileSlowCurl_apply hT G Q hx.1.1, hlabel, zero_comp]
  exact curlOfDerivativeCLM.map_zero

/-- Slow advection of two phase-independent profiles stays phase independent
when the coframe is phase independent. -/
theorem labelAdv_independent (hT : 0 < T)
    (G : HierarchySmoothProfile T (Vec3 →L[ℝ] Vec3)) (u v : HierarchySmoothProfile T Vec3)
    (hG : HierarchyPeriodicProfile.PhaseIndependent G)
    (hu : HierarchyPeriodicProfile.PhaseIndependent u)
    (hv : HierarchyPeriodicProfile.PhaseIndependent v) :
    HierarchyPeriodicProfile.PhaseIndependent (advect hT (labelDirections G) u v) := by
  rintro ⟨t, a, s⟩ hx σ
  have hσ : (t, a, σ) ∈ hierarchyProfileSlab T := ⟨hx.1, mem_univ _⟩
  rw [advect_apply hT _ u v hσ, advect_apply hT _ u v hx,
    labelDirections_apply G u hσ, labelDirections_apply G u hx, hG _ hx σ, hu _ hx σ,
    ← fderiv_labelSlice_apply v hx.1 a _ σ, ← fderiv_labelSlice_apply v hx.1 a _ s]
  have heq : (fun b => v.val (t, b, σ)) = fun b => v.val (t, b, s) :=
    funext fun b => hv (t, b, s) ⟨hx.1, mem_univ _⟩ σ
  rw [heq]

end HierarchySmoothProfile

/-- Inactive points together with the activation slice: the points `(t, a, s)` of the slab with
`t ≤ τ` or `a ∉ S`. For `τ > 0` a smooth profile that vanishes on `hierarchyInactiveRegion T τ S`
vanishes on this larger set, by continuity in time. -/
def hierarchyInactiveThroughActivation (T τ : ℝ) (S : Set Vec3) : Set HierarchyProfilePoint :=
  {x | x ∈ hierarchyProfileSlab T ∧ (x.1 ≤ τ ∨ x.2.1 ∉ S)}

namespace HierarchyTwistedProfile

variable {T τ : ℝ} {k : Vec3} {S : Set Vec3}

local notation "VP" => HierarchyTwistedProfile T k Vec3
local notation "SP" => HierarchyTwistedProfile T k ℝ
local notation "MP" => HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3)

/-- Twisted profiles vanishing at each inactive point form a submodule: the profiles `f` with
`f = 0` on `hierarchyInactiveRegion T τ S`. This subspace, for velocity profiles and for pressure
profiles, is the one to which the abstract propagation `HierarchySupportLaws.construct_mem` is
applied. -/
def inactiveSubmodule (T : ℝ) (k : Vec3) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (τ : ℝ) (S : Set Vec3) :
    Submodule ℝ (HierarchyTwistedProfile T k E) where
  carrier := {f | EqOn f.val.val.val 0 (hierarchyInactiveRegion T τ S)}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro f g hf hg x hx
    change f.val.val.val x + g.val.val.val x = 0
    rw [hf hx, hg hx]
    exact zero_add 0
  smul_mem' := by
    intro c f hf x hx
    change c • f.val.val.val x = 0
    rw [hf hx]
    exact smul_zero c

/-- A twisted profile lies in `inactiveSubmodule` exactly when it vanishes at every point of the
inactive region. -/
theorem mem_inactiveSubmodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : HierarchyTwistedProfile T k E} :
    f ∈ inactiveSubmodule T k E τ S ↔ EqOn f.val.val.val 0 (hierarchyInactiveRegion T τ S) :=
  Iff.rfl

private theorem eq_zero_through_activation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : HierarchyTwistedProfile T k E} (hτ : 0 < τ)
    (hf : f ∈ inactiveSubmodule T k E τ S) :
    EqOn f.val.val.val 0 (hierarchyInactiveThroughActivation T τ S) := by
  rintro ⟨t, a, s⟩ hx
  rcases hx.2 with ht | ha
  · rcases lt_or_eq_of_le ht with hlt | rfl
    · exact hf ⟨hx.1, Or.inl hlt⟩
    · exact HierarchySmoothProfile.eq_zero_at_activation f.val.val hτ hx.1.1.2 hf a s
  · exact hf ⟨hx.1, Or.inr ha⟩

/-- The differential operators for the actual twisted hierarchy satisfy the
inactive-region laws used by the ordered recursion. In detail: for `T > 0`, a closed set `S` of
labels, any `τ`, and coefficient profiles `G`, `M`, `κ` with `G` independent of the phase, the
operators `twistedHierarchyOperators hT G M κ` satisfy `HierarchySupportLaws` for the subspaces
of the velocity and of the pressure profiles that vanish on the inactive region. The support
theorems below and the bound for the remainder use it. The proof checks the laws one by one:
a profile that vanishes on the relatively open inactive region has vanishing derivative there,
the phase average of a profile that vanishes on a full phase line is zero, and the label
advection of two profiles without phase has no phase, since `G` has none. -/
theorem inactiveLaws (hT : 0 < T) (hS : IsClosed S) (G M : MP) (κ : VP)
    (hG : HierarchyPeriodicProfile.PhaseIndependent G.val.val) :
    HierarchySupportLaws (twistedHierarchyOperators hT G M κ)
      (inactiveSubmodule T k Vec3 τ S) (inactiveSubmodule T k ℝ τ S) := by
  let A := twistedHierarchyOperators hT G M κ
  let A₀ := HierarchySmoothProfile.hierarchyConcreteOperators hT G.val.val M.val.val κ.val.val
  constructor
  -- `∂ₜ + M`
  · intro u hu x hx
    change (A₀.material u.val.val).val x = 0
    rw [HierarchySmoothProfile.hierarchyConcreteOperators_material_apply hT G.val.val M.val.val
      κ.val.val u.val.val hx.1, HierarchySmoothProfile.fderivWithin_eq_zero_on_inactive hT hS
      u.val.val hu hx, show u.val.val.val x = 0 from hu hx]
    simp
  -- the label gradient of a pressure
  · intro q hq x hx
    change (HierarchySmoothProfile.labelGradient hT G.val.val q.val.val).val x = 0
    rw [HierarchySmoothProfile.labelGradient_apply hT G.val.val q.val.val hx.1,
      HierarchySmoothProfile.fderivWithin_eq_zero_on_inactive hT hS q.val.val hq hx]
    simp
  -- the label advection, when the advecting field vanishes
  · intro u hu v x hx
    change (HierarchySmoothProfile.advect hT (HierarchySmoothProfile.labelDirections G.val.val)
      u.val.val v.val.val).val x = 0
    rw [HierarchySmoothProfile.advect_apply hT _ _ _ hx.1,
      HierarchySmoothProfile.labelDirections_apply G.val.val u.val.val hx.1,
      show u.val.val.val x = 0 from hu hx, map_zero]
    exact map_zero _
  -- the label advection, when the advected field vanishes
  · intro u v hv x hx
    change (HierarchySmoothProfile.advect hT (HierarchySmoothProfile.labelDirections G.val.val)
      u.val.val v.val.val).val x = 0
    rw [HierarchySmoothProfile.advect_apply hT _ _ _ hx.1,
      HierarchySmoothProfile.fderivWithin_eq_zero_on_inactive hT hS v.val.val hv hx]
    rfl
  -- the phase advection, when the advected field vanishes
  · intro u v hv x hx
    change (HierarchySmoothProfile.advect hT (HierarchySmoothProfile.phaseDirections κ.val.val)
      u.val.val v.val.val).val x = 0
    rw [HierarchySmoothProfile.advect_apply hT _ _ _ hx.1,
      HierarchySmoothProfile.fderivWithin_eq_zero_on_inactive hT hS v.val.val hv hx]
    rfl
  -- the phase average
  · intro u hu x hx
    change (HierarchySmoothProfile.profilePhaseAverage hT u.val.val).val x = 0
    rw [HierarchySmoothProfile.profilePhaseAverage_apply hT u.val.val hx.1]
    rw [show (fun s => u.val.val.val (x.1, x.2.1, s)) = fun _ => 0 from
      funext fun s => hu ⟨⟨hx.1.1, mem_univ _⟩, hx.2⟩]
    exact phaseMean_const 0
  -- the label advection of two profiles without phase has no phase
  · intro u v hu hv
    have hu' : HierarchyPeriodicProfile.profilePhaseAverage hT u.val = u.val :=
      congrArg Subtype.val hu
    have hv' : HierarchyPeriodicProfile.profilePhaseAverage hT v.val = v.val :=
      congrArg Subtype.val hv
    have hU := HierarchyPeriodicProfile.phaseIndependent_of_profilePhaseAverage_eq_self hT u.val hu'
    have hV := HierarchyPeriodicProfile.phaseIndependent_of_profilePhaseAverage_eq_self hT v.val hv'
    have hL := HierarchySmoothProfile.labelAdv_independent hT G.val.val u.val.val v.val.val hG hU hV
    apply Subtype.ext
    exact HierarchyPeriodicProfile.profilePhaseAverage_eq_self_of_independent hT (A.labelAdv u v).val hL

set_option maxHeartbeats 1000000 in
/-- The selected twisted hierarchy vanishes in its oscillatory components on the inactive region.
The tail there consists exactly of the retained slow mean products. In detail: let `T > 0`, let
`S` be a closed set of labels and `τ` any time, let `G`, `M`, `κ` be coefficient profiles with
`G` independent of the phase and `κ` nowhere zero, and let `P ≥ 1`. Assume that the leading
oscillation, its pressure and the switching term `completionSwitch` vanish on the inactive
region (`t < τ` or label outside `S`), that the transverse solve of a source that vanishes there
has a velocity and a pressure that vanish there, and that the completion of the solvers is the
curl completion `profileCompletion`. Then, for the profiles of the recursion: every `V_i`, `C_i`
and `𝗽_i` vanishes on the inactive region; the transverse source of each level `2 ≤ i ≤ P`
vanishes there; and there the remainder `R_P` equals the sum of the label advections
`(B_i·d)B_j` over the pairs above the depth. This is the support clause of Proposition 5.4 of
the paper. It holds for every `τ`, also for `τ = 0`, where the condition `t < τ` is empty.
`Euler.Torus.Hierarchy.PhysicalSupport` applies it to the solvers over a parent. The proof
applies `HierarchySupportLaws.construct_mem` and `HierarchySupportLaws.remainder_sub_mean_mem`
with the laws `inactiveLaws`. -/
theorem construct_support_and_tail_on_inactive
    (hT : 0 < T) (hS : IsClosed S) (G M : MP) (κ : VP)
    (hG : HierarchyPeriodicProfile.PhaseIndependent G.val.val)
    (hκ : ∀ t ∈ Icc 0 T, ∀ a, κ.val.val.val (t, a, 0) ≠ 0)
    (solvers : FiniteHierarchySolvers (twistedHierarchyOperators hT G M κ))
    {P : ℕ} (hP : 1 ≤ P) (completionSwitch parentResidual : VP)
    (hR : (twistedHierarchyOperators hT G M κ).average parentResidual = parentResidual)
    (leading : HierarchyTransverseOutput (twistedHierarchyOperators hT G M κ))
    (hLeadingV : EqOn leading.V.val.val.val 0 (hierarchyInactiveRegion T τ S))
    (hLeadingp : EqOn leading.p.val.val.val 0 (hierarchyInactiveRegion T τ S))
    (hSwitch : EqOn completionSwitch.val.val.val 0 (hierarchyInactiveRegion T τ S))
    (hSolve : ∀ f (hf : (twistedHierarchyOperators hT G M κ).average f = 0),
      EqOn f.val.val.val 0 (hierarchyInactiveRegion T τ S) →
      EqOn (solvers.solveTransverse f hf).val.V.val.val.val 0 (hierarchyInactiveRegion T τ S) ∧
      EqOn (solvers.solveTransverse f hf).val.p.val.val.val 0 (hierarchyInactiveRegion T τ S))
    (hComplete : ∀ v, (twistedHierarchyOperators hT G M κ).average v = 0 →
      (solvers.complete v).val.val =
        HierarchySmoothProfile.profileCompletion hT G.val.val κ.val.val hκ v.val.val) :
    let A := twistedHierarchyOperators hT G M κ
    let u := solvers.construct P completionSwitch parentResidual hR leading
    let U := hierarchyInactiveRegion T τ S
    (∀ i, EqOn (u.V i).val.val.val 0 U ∧ EqOn (u.C i).val.val.val 0 U ∧ EqOn (u.p i).val.val.val 0 U) ∧
    (∀ i ∈ Finset.Icc 2 P,
      let H := A.sourceBeforeMean u P completionSwitch i
      let f := -(H - A.average H) - hierarchyAdvectionAtLevel P 1 i (A.meanPhaseProduct u)
      EqOn f.val.val.val 0 U) ∧
    EqOn (A.remainder u P).val.val.val
      (∑ ij ∈ hierarchyTailPairs P 0, A.labelAdv (u.B ij.1) (u.B ij.2)).val.val.val U := by
  let A := twistedHierarchyOperators hT G M κ
  let u := solvers.construct P completionSwitch parentResidual hR leading
  let E₀ := inactiveSubmodule T k Vec3 τ S
  let F₀ := inactiveSubmodule T k ℝ τ S
  let Mtail : VP := ∑ ij ∈ hierarchyTailPairs P 0, A.labelAdv (u.B ij.1) (u.B ij.2)
  have hL : HierarchySupportLaws A E₀ F₀ := inactiveLaws hT hS G M κ hG
  have hc (v : VP) (hv : v ∈ E₀) (hvmean : A.average v = 0) : solvers.complete v ∈ E₀ := by
    change EqOn (solvers.complete v).val.val.val 0 (hierarchyInactiveRegion T τ S)
    rw [hComplete v hvmean]
    exact HierarchySmoothProfile.profileCompletion_eq_zero_on_inactive hT hS G.val.val κ.val.val
      v.val.val hκ hv
  obtain ⟨hLevels, hSources⟩ := hL.construct_mem solvers hP completionSwitch parentResidual
    hR leading hLeadingV hLeadingp hSwitch hSolve hc
  refine ⟨hLevels, hSources, fun x hx => ?_⟩
  have htail : A.remainder u P - Mtail ∈ E₀ := hL.remainder_sub_mean_mem u P hLevels
  exact sub_eq_zero.mp (htail hx)

set_option maxHeartbeats 1000000 in
/-- The selected twisted hierarchy retains the common envelope and is zero
in its oscillatory components through the positive activation time.
Its tail on this region is exactly the retained slow sum of mean products. In detail: under the
hypotheses of `construct_support_and_tail_on_inactive` and `τ > 0`, the three conclusions hold on
the larger set of the points with `t ≤ τ` or label outside `S`: every `V_i`, `C_i` and `𝗽_i`
vanishes there, the transverse source of each level `2 ≤ i ≤ P` vanishes there, and there the
remainder `R_P` equals the sum of the label advections `(B_i·d)B_j` over the pairs above the
depth. This is the same clause with the activation time included, as the paper states it for
the transverse solutions (`V = 0` for `t ≤ t₀`). `Euler.Torus.Hierarchy.PhysicalSupport` applies
it to the solvers over a parent. The proof extends each equality from `t < τ` to `t = τ` by
continuity in time. -/
theorem construct_support_and_tail
    (hT : 0 < T) (hτ : 0 < τ) (hS : IsClosed S) (G M : MP) (κ : VP)
    (hG : HierarchyPeriodicProfile.PhaseIndependent G.val.val)
    (hκ : ∀ t ∈ Icc 0 T, ∀ a, κ.val.val.val (t, a, 0) ≠ 0)
    (solvers : FiniteHierarchySolvers (twistedHierarchyOperators hT G M κ))
    {P : ℕ} (hP : 1 ≤ P) (completionSwitch parentResidual : VP)
    (hR : (twistedHierarchyOperators hT G M κ).average parentResidual = parentResidual)
    (leading : HierarchyTransverseOutput (twistedHierarchyOperators hT G M κ))
    (hLeadingV : EqOn leading.V.val.val.val 0 (hierarchyInactiveRegion T τ S))
    (hLeadingp : EqOn leading.p.val.val.val 0 (hierarchyInactiveRegion T τ S))
    (hSwitch : EqOn completionSwitch.val.val.val 0 (hierarchyInactiveRegion T τ S))
    (hSolve : ∀ f (hf : (twistedHierarchyOperators hT G M κ).average f = 0),
      EqOn f.val.val.val 0 (hierarchyInactiveRegion T τ S) →
      EqOn (solvers.solveTransverse f hf).val.V.val.val.val 0 (hierarchyInactiveRegion T τ S) ∧
      EqOn (solvers.solveTransverse f hf).val.p.val.val.val 0 (hierarchyInactiveRegion T τ S))
    (hComplete : ∀ v, (twistedHierarchyOperators hT G M κ).average v = 0 →
      (solvers.complete v).val.val =
        HierarchySmoothProfile.profileCompletion hT G.val.val κ.val.val hκ v.val.val) :
    let A := twistedHierarchyOperators hT G M κ
    let u := solvers.construct P completionSwitch parentResidual hR leading
    let U := hierarchyInactiveThroughActivation T τ S
    (∀ i, EqOn (u.V i).val.val.val 0 U ∧ EqOn (u.C i).val.val.val 0 U ∧ EqOn (u.p i).val.val.val 0 U) ∧
    (∀ i ∈ Finset.Icc 2 P,
      let H := A.sourceBeforeMean u P completionSwitch i
      let f := -(H - A.average H) - hierarchyAdvectionAtLevel P 1 i (A.meanPhaseProduct u)
      EqOn f.val.val.val 0 U) ∧
    EqOn (A.remainder u P).val.val.val
      (∑ ij ∈ hierarchyTailPairs P 0, A.labelAdv (u.B ij.1) (u.B ij.2)).val.val.val U := by
  let A := twistedHierarchyOperators hT G M κ
  let u := solvers.construct P completionSwitch parentResidual hR leading
  let Mtail : VP := ∑ ij ∈ hierarchyTailPairs P 0, A.labelAdv (u.B ij.1) (u.B ij.2)
  obtain ⟨hLevels, hSources, hTail⟩ := construct_support_and_tail_on_inactive hT hS G M κ hG hκ
    solvers hP completionSwitch parentResidual hR leading hLeadingV hLeadingp hSwitch hSolve hComplete
  refine ⟨?_, ?_, ?_⟩
  · intro i
    obtain ⟨hv, hc, hp⟩ := hLevels i
    exact ⟨eq_zero_through_activation hτ hv, eq_zero_through_activation hτ hc,
      eq_zero_through_activation hτ hp⟩
  · intro i hi
    exact eq_zero_through_activation hτ (hSources i hi)
  · have hz : A.remainder u P - Mtail ∈ inactiveSubmodule T k Vec3 τ S := by
      intro x hx
      exact sub_eq_zero.mpr (hTail hx)
    have h := eq_zero_through_activation hτ hz
    exact fun x hx => sub_eq_zero.mp (h hx)

end HierarchyTwistedProfile

end TorusEuler
