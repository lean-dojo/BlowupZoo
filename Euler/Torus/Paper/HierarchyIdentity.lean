/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperHierarchyIdentity.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.PhysicalApproximation
public import Euler.Torus.Hierarchy.TwistedSourceCancellation

/-!
# Proposition 5.4: the profiles of the finite expansion and the identity for its residual

## Motivation

What is left after the expansion over a parent is stopped at the depth `P`? Proposition 5.4 of
the paper (Subsection 5.5.1, in the numbering of the frozen manuscript) says that the profiles
are well defined and smooth, that their sum `W` is divergence free, and that the Euler residual
of the parent plus `W`, written for profiles, is the sum of the remainder `R_P` of (5.30) and of
the switching term. So the residual of the parent is cancelled exactly, and the whole error of
the step is `R_P` plus the error of switching the wave on. The proposition also records where
the oscillatory profiles live: in the envelope and after the activation time.

## The idea

The profiles are built level by level. At level `p` the terms that the lower levels leave are
collected in `H_p`. Its phase average, with the residual of the parent at `p = 2`, is the source
of a mean equation, which gives `B_p`. Its oscillatory part, with the transport of the lower
oscillations by the means, is the source of a transverse equation, which gives `V_p` and its
pressure. A curl of a potential gives the divergence correction `C_p`. When the equations of
all levels are added, every term of level at most `P` cancels. What survives are the linear
term of level `P + 1` and the products of levels above `P`, which is `R_P`, and the two terms
with the derivative of the switch. The divergence vanishes because each `V_p + C_p` is a curl
and each mean is divergence free. A profile that is zero before the activation time and outside
the envelope has a transverse solve and a curl with the same property, and this passes from
level to level; the means are not of this kind.

## Main results

* **family**
  `TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.paper_hierarchy_identity`: for
  every expansion of depth `P ≥ 2` over a smooth, periodic, divergence-free parent with its flow
  on `[0, T]`, whose level one vanishes before `t₀` and at the labels outside a closed set `S`:
  `W = ∑ Z_i + C_P = ∑ (V_i + C_i + B_i)` and `𝖯 = ∑ (𝗽_i + q̄_i)` with `q̄_1 = 0`; `d̃·W = 0`;
  `Wₜ + MW + (W·d̃)W + d̃𝖯 + R_U∘X = R_P + R_χ̃`, which is (5.29); the oscillatory part
  `W - ⟨W⟩ = ∑ (V_i + C_i)`, every `V_i`, `C_i`, `𝗽_i` and every transverse source `f_i + f_i^S`
  vanish before `t₀` and outside `S`; `V_i` and `C_i` have phase average zero;
  `V_{P+1} = B_{P+1} = 0` and `Y_{P+1} = Z_{P+1} = C_P`; `R_P` is given by (5.30) and does not
  depend on the phase at the labels outside `S`; and `W`, `𝖯`, `R_P` are smooth on the slab.

## Relations

Each clause is a result of the folder `Hierarchy` for the profiles
`TorusEuler.FiniteHierarchySolvers.construct`
(`Euler.Torus.Hierarchy.FiniteHierarchyConstruction`): the identity (5.29) is
`TorusEuler.FiniteHierarchySolvers.construct_momentum`, the divergence
`TorusEuler.FiniteHierarchySolvers.construct_divergence_eq_zero` with
`TorusEuler.HierarchyTwistedProfile.profileTotalDivergence_completedOutput_eq_zero`
(`Euler.Torus.Hierarchy.PhysicalGraph`) for the curls and
`TorusEuler.HierarchyTwistedProfile.ParentGeometry.physicalSolvers_mean_divergence_eq_zero`
(`Euler.Torus.Hierarchy.PhysicalPiola`) for the means, and the supports
`TorusEuler.HierarchyTwistedProfile.physicalConstruct_support_and_tail_on_inactive`
(`Euler.Torus.Hierarchy.PhysicalSupport`). The remainder is
`TorusEuler.HierarchyOperators.remainder` and the operators are
`TorusEuler.HierarchyTwistedProfile.twistedHierarchyOperators`. The input
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData` is defined in
`Euler.Torus.Hierarchy.PhysicalApproximation`. No other module uses the theorem: the authors'
ledger lists it under Proposition 5.4, and the main theorems use the working results directly.

## What stays open

The level one of the expansion, with its two switching terms and its support, is an input:
`TorusEuler.HierarchyTwistedProfile.PhysicalLeadingInput.ofLaterWave` builds it from a seed.
The statement is an identity between profiles, functions of time, label and phase; reading it
on the graph `s = k·a` as the Euler residual of `U + W` is Lemma 5.8. The reflection symmetry
of the profiles, which the paper states before the proposition, is not a clause here; it is
`TorusEuler.HierarchyTwistedProfile.construct_reflectionParity`
(`Euler.Torus.Hierarchy.ParityPropagation`). No size is estimated: the bounds are Theorem 5.6.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData

variable {T : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3} {p : Pressure}
  {hT : 0 < T} {d : ParentGeometry hT U X k} {P : ℕ}

local notation "VP" => HierarchyTwistedProfile T k Vec3
local notation "I" => Icc 0 T
local notation "J" => Set.prod I (univ : Set Vec3)

set_option maxHeartbeats 2800000 in
/-- Proposition 5.4 (cc:uf:hier:prop:identity) for the physical twisted
profiles. Smoothness is encoded by the profile types at every level.

Statement. Let `b` be an expansion of depth `P ≥ 2` over a parent `U` that is smooth, periodic
and divergence free on `[0, T]`, with label flow `X`. Let `S` be a closed set of labels such that
the level one of `b`, its pressure and its two switching terms vanish at the times before `t₀`
and at the labels outside `S`. Write `W` for the velocity of the expansion, `𝖯` for its pressure
and `R` for its remainder. Then:
* `W = ∑_{i ≤ P} Z_i + C_P = ∑_{i ≤ P} (V_i + C_i + B_i)`, `𝖯 = ∑_{i ≤ P} (𝗽_i + q̄_i)`, `q̄_1 = 0`;
* the total divergence `d̃·W` vanishes;
* `(∂ₜ + M)W + (W·d)W + (W·κ)∂ₛW + d𝖯 + κ ∂ₛ𝖯 + R_U∘X = R` plus the two switching terms, which
  is (5.29);
* `W - ⟨W⟩ = ∑_{i ≤ P} (V_i + C_i)`, and it vanishes before `t₀` and outside `S`;
* every `V_i` and `C_i` has phase average zero, and every `V_i`, `C_i`, `𝗽_i` and every
  transverse source of the levels `2 ≤ i ≤ P` vanishes before `t₀` and outside `S`;
* `V_{P+1} = B_{P+1} = 0` and `Y_{P+1} = Z_{P+1} = C_P`, and `R` is the expression (5.30);
* at the labels outside `S` the remainder `R` does not depend on the phase;
* `W`, `𝖯` and `R` are smooth on the slab `[0, T] × ℝ³ × ℝ`.

Use. This is the algebraic part of one step: Lemma 5.8 reads the identity on the graph of the
phase, and Theorem 5.6 bounds `R`.

Proof. Each clause is the corresponding property of the recursive construction of the
profiles. For the last clause on `R`: outside `S` all oscillatory profiles vanish, so `R` reduces
to the products of two means, and these are equal to their phase averages. -/
theorem paper_hierarchy_identity
    (b : PhysicalApproximationData d p P) (hP : 2 ≤ P)
    (hX : IsLabelFlowOn U X I) (hU : ContDiffOn ℝ ∞ (Function.uncurry U) J)
    (hper : ∀ t ∈ I, SpatiallyPeriodic (U t))
    (hdiv : ∀ t ∈ I, ∀ x, divergence (U t) x = 0)
    {t₀ : ℝ} {S : Set Vec3} (hS : IsClosed S) (hInactive : b.leading.Inactive t₀ S) :
    let A := b.operators;
    let u := b.profiles;
    let W := u.velocity P;
    let pressure := u.pressure P;
    let R := A.remainder u P;
    let inactive := hierarchyInactiveRegion T t₀ S;
    let force : ℕ → VP := (fun i =>
      let H := A.sourceBeforeMean u P b.leading.completionSwitch i;
      -(H - A.average H) - hierarchyAdvectionAtLevel P 1 i (A.meanPhaseProduct u));
    W = (∑ i ∈ Finset.Icc 1 P, u.Z i) + u.C P ∧
    W = ∑ i ∈ Finset.Icc 1 P, (u.V i + u.C i + u.B i) ∧
    pressure = ∑ i ∈ Finset.Icc 1 P, (u.p i + u.q i) ∧ u.q 1 = 0 ∧
    HierarchySmoothProfile.profileTotalDivergence hT d.inverse.val.val d.covector.val.val W.val.val = 0 ∧
    A.material W + A.labelAdv W W + A.phaseAdv W W + A.labelGrad pressure +
      A.phaseGrad pressure + b.parentResidual = R +
        (b.leading.leadingSwitch + b.leading.completionSwitch) ∧
    W - A.average W = ∑ i ∈ Finset.Icc 1 P, (u.V i + u.C i) ∧
    EqOn (W - A.average W).val.val.val 0 inactive ∧
    (∀ i, A.average (u.V i) = 0 ∧ A.average (u.C i) = 0) ∧
    (∀ i, EqOn (u.V i).val.val.val 0 inactive ∧ EqOn (u.C i).val.val.val 0 inactive ∧
      EqOn (u.p i).val.val.val 0 inactive) ∧
    (∀ i ∈ Finset.Icc 2 P, EqOn (force i).val.val.val 0 inactive) ∧
    u.V (P + 1) = 0 ∧ u.B (P + 1) = 0 ∧ u.Y (P + 1) = u.C P ∧ u.Z (P + 1) = u.C P ∧
    R = A.material (u.C P) + A.labelGrad (u.p P) +
      (∑ ij ∈ hierarchyTailPairs P 0, A.labelAdv (u.Z ij.1) (u.Z ij.2)) +
      (∑ ij ∈ hierarchyTailPairs P 1, A.phaseAdv (u.Z ij.1) (u.Y ij.2)) ∧
    (∀ t ∈ I, ∀ x ∉ S, ∀ s s', R.val.val.val (t,x,s) = R.val.val.val (t,x,s')) ∧
    ContDiffOn ℝ ∞ W.val.val.val (hierarchyProfileSlab T) ∧
    ContDiffOn ℝ ∞ pressure.val.val.val (hierarchyProfileSlab T) ∧
    ContDiffOn ℝ ∞ R.val.val.val (hierarchyProfileSlab T) := by
  intro A u W pressure R inactive force
  have hP₁ : 1 ≤ P := by omega
  -- the profiles of index `0` and of index above `P` are zero
  have hzero i (hi : i = 0 ∨ P < i) :=
    b.solvers.construct_eq_zero_of_index hP₁ hi b.leading.completionSwitch b.parentResidual
      b.parentResidual_average b.leading.output
  have hC₀ : u.C 0 = 0 := (hzero 0 (Or.inl rfl)).2.1
  have hVlast : u.V (P + 1) = 0 := (hzero (P + 1) (Or.inr (Nat.lt_succ_self _))).1
  have hBlast : u.B (P + 1) = 0 := (hzero (P + 1) (Or.inr (Nat.lt_succ_self _))).2.2.1
  have hYlast : u.Y (P + 1) = u.C P := by simp [HierarchyProfiles.Y, hVlast]
  have hZlast : u.Z (P + 1) = u.C P := by simp [HierarchyProfiles.Z, hYlast, hBlast]
  have hq₁ : u.q 1 = 0 :=
    (b.solvers.construct_leading P b.leading.completionSwitch b.parentResidual
      b.parentResidual_average b.leading.output).2.2.2
  -- the identity (5.29) for the constructed profiles
  have hMomentum := b.solvers.construct_momentum hP b.leading.leadingSwitch b.leading.completionSwitch
    b.parentResidual b.parentResidual_average b.leading.output b.leading.momentum
  -- the oscillatory part of `W`
  have hOsc : W - A.average W = ∑ i ∈ Finset.Icc 1 P, (u.V i + u.C i) :=
    b.solvers.construct_velocity_sub_average P b.leading.completionSwitch b.parentResidual
      b.parentResidual_average b.leading.output
  -- supports: the oscillatory profiles, their pressures and their sources vanish before `t₀`
  -- and outside `S`; there the remainder is the sum of the products of two means
  obtain ⟨hSupport,hForce,hTail⟩ := physicalConstruct_support_and_tail_on_inactive (τ := t₀) hT
    b.time_le_one hS d.inverse d.strain d.covector d.mean d.oscillation hP₁
    b.leading.completionSwitch b.parentResidual b.parentResidual_average b.leading.output
    hInactive.velocity hInactive.pressure hInactive.completionSwitch
  have hWosc : EqOn (W - A.average W).val.val.val 0 inactive := by
    intro z hz
    change (u.velocity P - A.average (u.velocity P)).val.val.val z = 0
    rw [hOsc]
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_add, Pi.add_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hv : (u.V i).val.val.val z = 0 := (hSupport i).1 hz
    have hc : (u.C i).val.val.val z = 0 := (hSupport i).2.1 hz
    rw [hv, hc, add_zero]
  -- the divergence: each completed oscillation is a curl, and each mean is divergence free
  obtain ⟨hSurj, hChart⟩ := d.inverseGraph_values hX hU hper
  have hA := hX.contDiffOn_inverseLabelFlow hT hU hper
  have hCdiv (o : HierarchyTransverseOutput A) :
      HierarchySmoothProfile.profileTotalDivergence hT d.inverse.val.val d.covector.val.val
        (o.V + b.solvers.complete o.V).val.val = 0 :=
    profileTotalDivergence_completedOutput_eq_zero hT d.inverse d.strain d.covector
      d.oscillation.covector_independent d.oscillation.covector_ne_zero o
      (fun t ht => contDiffOn_univ.mp ((hA.of_le (by simp)).comp
        (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun x _ => ⟨ht, mem_univ x⟩))) hSurj
      (fun t ht x s => (hChart t ht x s).1) (fun t ht x s => (hChart t ht x s).2)
  let forget : VP →ₗ[ℝ] HierarchySmoothProfile T Vec3 :=
    (hierarchyPeriodicProfileSubmodule T Vec3).subtype.comp
      (hierarchyTwistedProfileSubmodule T k Vec3).subtype
  let D := (HierarchySmoothProfile.profileTotalDivergence hT d.inverse.val.val d.covector.val.val).comp forget
  have hWdiv : HierarchySmoothProfile.profileTotalDivergence hT d.inverse.val.val d.covector.val.val
      W.val.val = 0 :=
    b.solvers.construct_divergence_eq_zero P b.leading.completionSwitch b.parentResidual
      b.parentResidual_average b.leading.output D hCdiv
      (d.physicalSolvers_mean_divergence_eq_zero hX hU hper hdiv b.time_le_one)
  -- `V_i` and `C_i` have phase average zero, and `V_i` does not advect a phase
  have hPhaseData (i : ℕ) : A.average (u.V i) = 0 ∧ A.average (u.C i) = 0 ∧
      ∀ v, A.phaseAdv (u.V i) v = 0 :=
    b.solvers.construct_oscillatory_phase_data P b.leading.completionSwitch b.parentResidual
      b.parentResidual_average b.leading.output i
  have hav i : A.average (u.V i) = 0 ∧ A.average (u.C i) = 0 :=
    ⟨(hPhaseData i).1, (hPhaseData i).2.1⟩
  have hphase i v : A.phaseAdv (u.V i) v = 0 := (hPhaseData i).2.2 v
  -- the remainder in the form (5.30), with `Z_i` in the place of `C_{i-1} + B_i`
  have hRformula : R = A.material (u.C P) + A.labelGrad (u.p P) +
      (∑ ij ∈ hierarchyTailPairs P 0, A.labelAdv (u.Z ij.1) (u.Z ij.2)) +
      (∑ ij ∈ hierarchyTailPairs P 1, A.phaseAdv (u.Z ij.1) (u.Y ij.2)) := by
    unfold R HierarchyOperators.remainder
    congr 1
    refine Finset.sum_congr rfl fun ij _ => ?_
    change A.phaseAdv (u.C (ij.1 - 1)) (u.Y ij.2) + A.phaseAdv (u.B ij.1) (u.Y ij.2) = _
    rw [show u.Z ij.1 = u.V ij.1 + u.C (ij.1 - 1) + u.B ij.1 from rfl]
    simp only [map_add, LinearMap.add_apply, hphase, zero_add]
  -- outside `S` the remainder is a sum of products of means, which do not depend on the phase
  let meanTail := ∑ ij ∈ hierarchyTailPairs P 0, A.labelAdv (u.B ij.1) (u.B ij.2)
  have hmeanAvg i : A.average (u.B i) = u.B i :=
    b.solvers.construct_average_B P b.leading.completionSwitch b.parentResidual
      b.parentResidual_average b.leading.output i
  have hmeanTail : A.average meanTail = meanTail := by
    dsimp only [meanTail]
    rw [map_sum]
    exact Finset.sum_congr rfl fun ij _ =>
      average_labelAdv_independent_independent hT d.inverse d.strain d.covector
        (u.B ij.1) (u.B ij.2) d.mean.inverse_independent (hmeanAvg _) (hmeanAvg _)
  have hRind (t : ℝ) (ht : t ∈ I) (x : Vec3) (hx : x ∉ S) (s s' : ℝ) :
      R.val.val.val (t,x,s) = R.val.val.val (t,x,s') := by
    have hsub (a : ℝ) : (t,x,a) ∈ inactive := ⟨⟨ht,mem_univ _⟩, Or.inr hx⟩
    have hAvg (a : ℝ) : meanTail.val.val.val (t,x,a) =
        phaseMean (fun q => meanTail.val.val.val (t,x,q)) :=
      (congrArg (fun z : VP => z.val.val.val (t,x,a)) hmeanTail).symm.trans
        (average_apply_phaseMean hT d.inverse d.strain d.covector _ ht x a)
    exact (hTail (hsub s)).trans ((hAvg s).trans ((hAvg s').symm.trans (hTail (hsub s')).symm))
  exact ⟨u.velocity_eq_sum_Z_add_completion hP₁ hC₀, rfl, rfl, hq₁, hWdiv, hMomentum, hOsc, hWosc,
    hav, hSupport, hForce, hVlast, hBlast, hYlast, hZlast, hRformula, hRind,
    HierarchySmoothProfile.smooth W.val.val, HierarchySmoothProfile.smooth pressure.val.val,
    HierarchySmoothProfile.smooth R.val.val⟩

end TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData
