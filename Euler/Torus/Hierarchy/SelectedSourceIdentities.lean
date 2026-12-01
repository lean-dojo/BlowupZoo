/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchySelectedSourceIdentities.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.PhysicalApproximation
public import Euler.Torus.Hierarchy.TwistedSourceCancellation

/-!
# The phase averages of the sources, for the expansion over a parent

For the expansion over a parent, the phase average of the source `H_i` of a level contains no
derivative in the phase. By
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.average_selectedSourceBeforeMean_eq`,
if the leading pressure and the second switching term have zero phase average, then for `i ≤ P` it
is the sum over `j + l = i` of `⟨(Y_j·d)Y_l⟩ + ⟨(d·V_j)Y_l⟩ + (B_j·d)B_l`.
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.average_selectedRelay_eq_zero` adds
that the linear term of each level `2 ≤ i ≤ P` has zero phase average.
`Euler.Torus.Hierarchy.SelectedRecurrence` uses both identities for the recurrence between the
levels.

## Motivation

Which terms of the source `H_p` of level `p` have a phase average that is not zero? The proof of
Theorem 5.6 of the paper (Section 5.5) uses two facts about the sources (5.25) and (5.26) of the
expansion. The linear term `(∂ₜ + M)C_{p-1} + d𝗽_{p-1}` has zero phase average. And the phase
average of `H_p` is the sum over `i + j = p` of `⟨(Y_i·d)Y_j⟩ + ⟨(d·V_i)Y_j⟩ + (B_i·d)B_j`, in which
no derivative in the phase is left after the integration by parts (5.42). This module proves
both for the profiles of the expansion over a parent. They are the two identities among the
clauses of the recurrence between the norms of the levels, and the second is the reason why the
source of the mean of level two has the size `λ^(-5/2)`. The bounds of the levels that follow
control each new approximate solution in the proof of Theorem 1.1.

## The idea

Both facts are proved for twisted profiles and general coefficients in
`Euler.Torus.Hierarchy.TwistedSourceCancellation`, under these hypotheses. The coefficients
`(DₐX)⁻¹`, `M` and `κ` do not depend on the phase. They come from a change of variables: the
inverse deformation is the derivative of a map `A t` from positions to labels that is `C²` and
onto, and `κ = (DA)ᵀk`; the identity (3.6) for the divergence correction needs this. Each
correction is the divergence correction of its oscillation. Every oscillatory pressure has zero
phase average, and so has the switching term that is subtracted at level two.

For the expansion over a parent the map `A t` is the inverse of the flow map, and the first
three hypotheses hold by the definition of the coefficients and of the recursion. The pressure
of level one is the leading pressure, whose phase average is a hypothesis. The pressure of
every higher level is that of the selected solution of the transverse equation, the primitive
in the phase with zero mean of (5.16).

## Main results

The results are in the namespace `TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData`;
the full name of the first does not fit on a line.

* **family** `average_selectedSourceBeforeMean_eq`: for every expansion of depth `P ≥ 1` over a
  smooth periodic parent with its label flow: if the leading pressure has zero phase average at
  every time and label, and the second switching term `completionSwitch` has zero phase average,
  then for every level `i ≤ P` the phase average of `H_i` equals the sum over the pairs
  `j + l = i` of `⟨(Y_j·d)Y_l⟩ + ⟨(d·V_j)Y_l⟩ + (B_j·d)B_l`.
* **family** `average_selectedRelay_eq_zero`: under the same two hypotheses on the leading
  input, for every level `2 ≤ i ≤ P` the linear term `(∂ₜ + M)C_{i-1} + d𝗽_{i-1}` of `H_i`, with the
  second switching term subtracted at `i = 2`, has zero phase average.
* **family** `selected_pressure_phaseMean_zero`: if the leading pressure has zero phase average
  at every time and label, then so has the pressure `𝗽_i` of every level `1 ≤ i ≤ P`.
* **lemma** `parentStrain_phaseIndependent`: the strain profile of the coefficients of a parent
  does not depend on the phase.

## Relations

The two identities for general coefficients are
`TorusEuler.HierarchyTwistedProfile.average_construct_sourceBeforeMean_eq_slowProducts` and
`TorusEuler.HierarchyTwistedProfile.average_relayAtLevel_eq_zero`
(`Euler.Torus.Hierarchy.TwistedSourceCancellation`). That the coefficients of a parent are the
derivative and the transported wave vector of the inverse flow map is
`TorusEuler.HierarchyTwistedProfile.ParentGeometry.inverseGraph_values`
(`Euler.Torus.Hierarchy.ParentGeometry`). The source `H_p` is
`TorusEuler.HierarchyOperators.sourceBeforeMean` (`Euler.Torus.Hierarchy.Cancellation`), and its
linear term is `TorusEuler.HierarchyOperators.relayAtLevel`
(`Euler.Torus.Hierarchy.SourceAssembly`).

`Euler.Torus.Hierarchy.SelectedRecurrence` uses the two identities as the clauses `mean_exact`
and `relay_centered` of `TorusEuler.HierarchySourceTermBounds`
(`Euler.Torus.Hierarchy.ConcreteRecurrence`), and `Euler.Torus.Terminal.SelectedHierarchyTime`
uses them for the time derivatives. `parentStrain_phaseIndependent` is used in
`Euler.Torus.Hierarchy.SelectedLinearEstimates`.

## What stays open

The module proves identities and no estimate. The two hypotheses on the leading input are part
of the record `LeadingRelayData` of `Euler.Torus.Hierarchy.SelectedLinearEstimates`; they are
proved for the waves of the construction in the folder `Induction`. The residual of the parent,
which the source of the mean of level two contains in addition by (5.27), is not a term of
`H_2` and does not occur here.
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

/-- Every retained oscillatory pressure has zero phase mean, including the
prescribed pressure at level one. If the leading pressure `𝗽_1` of the expansion `b` has zero
phase average at every time of `[0, T]` and every label, then so has `𝗽_i` for every level
`1 ≤ i ≤ P`. The identities for the phase averages of the sources use this for the label
gradient `d𝗽_{i-1}` in the linear term. For `i ≥ 2` the pressure is that of the selected solution
of the transverse equation, which is the primitive with zero mean of (5.16) of the paper. -/
theorem selected_pressure_phaseMean_zero (b : PhysicalApproximationData d p P)
    (hLeading : ∀ t ∈ I, ∀ a, phaseMean (fun s => b.leading.output.p.val.val.val (t, a, s)) = 0)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 P) (t : ℝ) (ht : t ∈ I) (a : Vec3) :
    phaseMean (fun s => (b.profiles.p i).val.val.val (t,a,s)) = 0 := by
  by_cases h : i = 1
  · subst i
    have hq : b.profiles.p 1 = b.leading.output.p :=
      (b.solvers.construct_leading P b.leading.completionSwitch b.parentResidual
        b.parentResidual_average b.leading.output).2.1
    rw [hq]
    exact hLeading t ht a
  · obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hi
    have hi' : i ∈ Finset.Icc 2 P := Finset.mem_Icc.mpr ⟨by omega, hr⟩
    obtain ⟨hf, _, hq⟩ := b.solvers.construct_transverse_selected hi' b.leading.completionSwitch
      b.parentResidual b.parentResidual_average b.leading.output
    change b.profiles.p i = _ at hq
    rw [hq]
    exact (solveTransverse hT d.inverse d.strain d.covector d.oscillation _ hf).pressure_mean t ht a

/-- The strain profile `M` of the coefficients of a parent does not depend on the phase: at every
phase its value at the time `t` and the label `a` is the velocity gradient `∇U(t, X(t, a))`, by
the field `strain_value` of `ParentGeometry`. -/
theorem parentStrain_phaseIndependent : HierarchyPeriodicProfile.PhaseIndependent d.strain.val.val := by
  intro x hx s
  exact (d.strain_value (x.1,x.2.1,s) ⟨hx.1,mem_univ _⟩).trans (d.strain_value x hx).symm

/-- The phase-centered linear relay of the actual selected expansion. Suppose that the leading
pressure of the expansion `b` has zero phase average at every time of `[0, T]` and every label,
and that the second switching term `completionSwitch` has zero phase average. Then for every
level `2 ≤ i ≤ P` the linear term `relayAtLevel` of level `i`, which is
`(∂ₜ + M)C_{i-1} + d𝗽_{i-1}` with `completionSwitch` subtracted at `i = 2`, has zero phase average.

In the proof of Theorem 5.6 of the paper this is the remark that the linear terms have zero
phase average because `C_{p-1}` and `𝗽_{p-1}` do; the recurrence uses it to drop the linear term
from the source of the mean. The correction `C_{i-1}` is the divergence correction of `V_{i-1}`,
which has zero phase average, the pressure has zero phase average by
`selected_pressure_phaseMean_zero`, and `average_relayAtLevel_eq_zero` concludes. -/
theorem average_selectedRelay_eq_zero (b : PhysicalApproximationData d p P)
    (hLeading : ∀ t ∈ I, ∀ a, phaseMean (fun s => b.leading.output.p.val.val.val (t, a, s)) = 0)
    (hSwitch : b.operators.average b.leading.completionSwitch = 0)
    {i : ℕ} (hi : i ∈ Finset.Icc 2 P) :
    b.operators.average (b.operators.relayAtLevel b.profiles b.leading.completionSwitch i) = 0 := by
  obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hi
  have hiprev : i - 1 ∈ Finset.Icc 1 P := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hC : b.profiles.C (i-1) = b.solvers.complete (b.profiles.V (i-1)) :=
    b.solvers.construct_completion hiprev b.leading.completionSwitch b.parentResidual
      b.parentResidual_average b.leading.output
  have hCmean : b.operators.average (b.profiles.C (i-1)) = 0 := by
    rw [hC]
    exact average_complete hT d.inverse d.strain d.covector d.mean.inverse_independent
      d.oscillation.covector_independent d.oscillation.covector_ne_zero _
  exact average_relayAtLevel_eq_zero hT d.inverse d.strain d.covector d.mean.inverse_independent
    (parentStrain_phaseIndependent (d := d)) b.profiles b.leading.completionSwitch i hCmean
    (b.selected_pressure_phaseMean_zero hLeading hiprev) hSwitch

set_option maxHeartbeats 1500000 in
/-- Apply the three-term mean-source cancellation to the actual parent
chart and selected profiles.

Statement: let `b` be an expansion of depth `P ≥ 1` over a parent `U` that is smooth on the slab
and periodic, with label flow `X`. Suppose that the leading pressure has zero phase average at
every time of `[0, T]` and every label, and that the second switching term `completionSwitch`
has zero phase average. Then for every level `i ≤ P` the phase average of the source `H_i`
(`sourceBeforeMean`) equals the sum over the pairs `(j, l)` with `j + l = i` of
`⟨(Y_j·d)Y_l⟩ + ⟨(d·V_j)Y_l⟩ + (B_j·d)B_l`, where `(d·V_j)Y_l` is `slowLabelDivergenceProduct`.

This is the display for the mean source in the proof of Theorem 5.6 of the paper, after the
integration by parts (5.42): no derivative in the phase is left, so the source of the mean has
the size of a product of two levels with one label derivative. The proof checks that the
inverse of the flow map is a change of variables of class `C²` whose derivative and transported
wave vector are the coefficients (`ParentGeometry.inverseGraph_values`), and applies
`average_construct_sourceBeforeMean_eq_slowProducts`. -/
theorem average_selectedSourceBeforeMean_eq (b : PhysicalApproximationData d p P)
    (hX : IsLabelFlowOn U X I) (hU : ContDiffOn ℝ ∞ (Function.uncurry U) J)
    (hper : ∀ t ∈ I, SpatiallyPeriodic (U t))
    (hLeading : ∀ t ∈ I, ∀ a, phaseMean (fun s => b.leading.output.p.val.val.val (t, a, s)) = 0)
    (hSwitch : b.operators.average b.leading.completionSwitch = 0)
    (hP : 1 ≤ P) {i : ℕ} (hi : i ≤ P) :
    b.operators.average (b.operators.sourceBeforeMean b.profiles P b.leading.completionSwitch i) =
      ∑ ij ∈ hierarchyLevelPairs P 0 i,
        (b.operators.average (b.operators.labelAdv (b.profiles.Y ij.1) (b.profiles.Y ij.2)) +
          b.operators.average (slowLabelDivergenceProduct hT d.inverse (b.profiles.V ij.1) (b.profiles.Y ij.2)) +
          b.operators.labelAdv (b.profiles.B ij.1) (b.profiles.B ij.2)) := by
  obtain ⟨hsurj,hgraph⟩ := d.inverseGraph_values hX hU hper
  have hAreg := hX.contDiffOn_inverseLabelFlow hT hU hper
  have hA (t : ℝ) (ht : t ∈ I) : ContDiff ℝ 2 (X t 0) := by
    have hProj : ContDiff ℝ ∞ (fun x : Vec3 => (t,x)) := contDiff_const.prodMk contDiff_id
    exact ((hAreg.comp_contDiff hProj (fun x => ⟨ht,mem_univ x⟩)).of_le (by simp))
  exact average_construct_sourceBeforeMean_eq_slowProducts hT d.inverse d.strain d.covector
    d.mean.inverse_independent (parentStrain_phaseIndependent (d := d)) d.oscillation.covector_independent
    d.oscillation.covector_ne_zero hA hsurj (fun t ht x s => (hgraph t ht x s).1)
    (fun t ht x => (hgraph t ht x 0).2) b.solvers (fun _ => rfl) hP hi
    b.leading.completionSwitch b.parentResidual b.parentResidual_average b.leading.output hLeading
    (fun f hf => (solveTransverse hT d.inverse d.strain d.covector d.oscillation f hf).pressure_mean) hSwitch

end

end TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData
