/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TorusLabelFlow.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Flow.PeriodicLift
public import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# The flow of a periodic velocity in particle labels

A flow of a velocity `U` has two times: `X s t a` is the position at time `t` of the particle that
is at `a` at time `s`. The definition is `TorusEuler.IsLabelFlowOn`, and if `U` is Lipschitz in
space with one constant for all times, `TorusEuler.IsLabelFlowOn.inverse` shows that `X t s` inverts
`X s t`, which recovers the label from the position. A periodic velocity gives a flow that commutes
with lattice translations, and an odd velocity an odd flow. About 70 modules use
`TorusEuler.IsLabelFlowOn`, among them `Euler.Torus.Flow.LabelFlowGeometry`.

## Motivation

What is the flow of a parent velocity, and which of its properties hold before any estimate is
made? Subsection 3.1 of the paper introduces the flow `X(t, a)` of a smooth, odd,
divergence-free periodic velocity `U`, with `X(0, a) = a`, and uses three facts without
proof. On the lift, `X(t, a + n) = X(t, a) + n` for `n ∈ ℤ³`. The flow of an odd field is odd,
so it fixes the origin, where the waves are amplified. And the label of a particle can be
recovered from its position. This module defines a flow as a family of maps between any two
times and proves these facts.

## The idea

The flow has two time arguments: `X s t a` is the position at the time `t` of the particle that
is at `a` at the time `s`. The flow of the paper is `X 0 t`, and the map from positions to
labels is `X t 0`, so no inverse function has to be constructed. All properties follow from one
principle: two solutions of `x' = U(t, x)` on a closed interval that agree at one time agree at
all times, to both sides, when `U` is Lipschitz in space. The paths `u ↦ X t u (X s t a)` and
`u ↦ X s u a` both solve the equation and agree at `u = t`. For a periodic `U` the path
`u ↦ X s u a + n` solves the equation, and for an odd `U` the path `u ↦ -X s u a` does. A
velocity that is `C¹` on a closed slab and periodic is Lipschitz in space with one constant for
all times: its spatial gradient is continuous, hence bounded on the product of the time
interval and the centered cell, and it is periodic.

## Main results

* **definition** `TorusEuler.IsLabelFlowOn`: `IsLabelFlowOn U X I` says that for every `s ∈ I`
  and every point `a`, `X s s a = a`, and `t ↦ X s t a` has the derivative `U(t, X s t a)` within
  `I` at every `t ∈ I`.
* **lemma** `TorusEuler.exists_lipschitzWith_of_contDiffOn_periodic`: a velocity that is `C¹` on
  `[l, r] × ℝ³`, `l < r`, and periodic at each time has time slices that are Lipschitz in space
  with one common constant.
* **all** `TorusEuler.IsLabelFlowOn.restart`: for every flow on `[l, r]` of a velocity whose time
  slices are Lipschitz with one constant, and `s, t, u ∈ [l, r]`: `X t u (X s t a) = X s u a`.
* **all** `TorusEuler.IsLabelFlowOn.inverse`: under the same hypotheses `X t s` is a left and a
  right inverse of `X s t`.
* **all** `TorusEuler.IsLabelFlowOn.add_latticeVector`: if in addition the velocity is periodic,
  then `X s t (a + n) = X s t a + n` for every `n ∈ ℤ³`.
* **all** `TorusEuler.IsLabelFlowOn.odd`: if in addition the velocity is odd at each time, then
  every `X s t` is odd.

## Relations

Uniqueness is Mathlib's `ODE_solution_unique_of_mem_Icc_right` and its mirror image to the
left. The Lipschitz constant uses the compact cell and the representative in the cell,
`TorusEuler.isCompact_centeredCell` and `TorusEuler.exists_sub_latticeVector_mem_centeredCell`
(`Euler.Torus.Flow.PeriodicLift`). `IsLabelFlowOn` is the notion of a flow in the whole
library: the folders `Flow`, `Amplification`, `Endpoint`, `Hierarchy`, `Launch`, `Induction`,
`Paper` and `Terminal` state their results about a parent for it. The inverse of a flow, its
compatibility with lattice translations and its oddness are used, among others, in
`Euler.Torus.Hierarchy.ParentGeometry`, `Euler.Torus.Hierarchy.PhysicalGraph` and
`Euler.Torus.Hierarchy.PrimaryPressureCenter`, and the restart in
`Euler.Torus.Flow.LabelFlowGeometry`.

The stationary shear has the explicit flow `TorusEuler.stationaryShear_isLabelFlowOn`
(`Euler.Torus.Launch.BaseParentData`). A stage of the induction carries its flow in the record
`TorusEuler.ChildFlow.DeformationOn`, and
`TorusEuler.ChildFlow.exists_childFlow_of_scaled_bounds` (`Euler.Torus.Hierarchy.ChildFlow`)
builds the flow of the next approximate solution.

## What stays open

This module does not prove that a flow exists: `IsLabelFlowOn` is a hypothesis here, and
`Euler.Torus.Launch.BaseParentData` and `Euler.Torus.Hierarchy.ChildFlow` supply the flows that
the construction uses. Differentiability of the flow in the label is not part of the
definition and is proved in `Euler.Torus.Flow.LabelVariational` and
`Euler.Torus.Flow.LabelFlowGeometry`. The statements that rest on uniqueness ask for a spatial
Lipschitz constant that is uniform in time on a closed interval.
-/

@[expose] public section

open Filter Set
open scoped NNReal

namespace TorusEuler

/-- A pointwise two-time flow on the lift. `X s t a` is the position at time `t`
of the particle at `a` at time `s`. `IsLabelFlowOn U X I` says that for every time `s ∈ I` and
every point `a` the path `t ↦ X s t a` starts at `a` at the time `s` and has the derivative
`U t (X s t a)` within `I` at every `t ∈ I`. The flow `X(t, a)` of the paper is `X 0 t a`, and
the label of the particle that is at `x` at the time `t` is `X t 0 x`. No regularity in `a` is
part of the definition. Every statement of the library about the flow of a parent takes this
predicate as a hypothesis. -/
structure IsLabelFlowOn (U : Velocity) (X : ℝ → Velocity) (I : Set ℝ) : Prop where
  initial (s : ℝ) (hs : s ∈ I) (a : Vec3) : X s s a = a
  trajectory (s : ℝ) (hs : s ∈ I) (a : Vec3) (t : ℝ) (ht : t ∈ I) :
    HasDerivWithinAt (fun r => X s r a) (U t (X s t a)) I t

private theorem labelPaths_eqOn {U : Velocity} {l r s : ℝ} {K : ℝ≥0}
    {f g : ℝ → Vec3} (hs : s ∈ Icc l r)
    (hLip : ∀ t ∈ Icc l r, LipschitzWith K (U t))
    (hf : ∀ t ∈ Icc l r, HasDerivWithinAt f (U t (f t)) (Icc l r) t)
    (hg : ∀ t ∈ Icc l r, HasDerivWithinAt g (U t (g t)) (Icc l r) t)
    (hfg : f s = g s) : EqOn f g (Icc l r) := by
  intro t ht
  rcases le_total s t with hst | hts
  · have hsub : Icc s r ⊆ Icc l r := Icc_subset_Icc_left hs.1
    exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ)
      (fun u hu => (hLip u (hsub (Ico_subset_Icc_self hu))).lipschitzOnWith)
      ((HasDerivWithinAt.continuousOn hf).mono hsub)
      (fun u hu => ((hf u (hsub (Ico_subset_Icc_self hu))).mono hsub).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hu))
      (fun _ _ => mem_univ _)
      ((HasDerivWithinAt.continuousOn hg).mono hsub)
      (fun u hu => ((hg u (hsub (Ico_subset_Icc_self hu))).mono hsub).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hu))
      (fun _ _ => mem_univ _) hfg ⟨hst, ht.2⟩
  · have hsub : Icc l s ⊆ Icc l r := Icc_subset_Icc_right hs.2
    exact ODE_solution_unique_of_mem_Icc_left (s := fun _ => univ)
      (fun u hu => (hLip u (hsub (Ioc_subset_Icc_self hu))).lipschitzOnWith)
      ((HasDerivWithinAt.continuousOn hf).mono hsub)
      (fun u hu => ((hf u (hsub (Ioc_subset_Icc_self hu))).mono hsub).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem hu))
      (fun _ _ => mem_univ _)
      ((HasDerivWithinAt.continuousOn hg).mono hsub)
      (fun u hu => ((hg u (hsub (Ioc_subset_Icc_self hu))).mono hsub).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem hu))
      (fun _ _ => mem_univ _) hfg ⟨ht.1, hts⟩

/-- A jointly (C^1) periodic velocity on a nondegenerate closed slab has a
uniform spatial Lipschitz bound, including at the temporal endpoints. Precisely, if `U` is `C¹`
on `[l, r] × ℝ³` with `l < r`, and every `U t` with `t ∈ [l, r]` is periodic, then there is one
constant `K` such that every `U t` with `t ∈ [l, r]` is Lipschitz with the constant `K`. This is
the hypothesis of the uniqueness statements for flows, so they apply to every smooth periodic
velocity. The spatial gradient is continuous on the slab, hence bounded on the compact product
of `[l, r]` and the centered cell, and it is periodic. -/
theorem exists_lipschitzWith_of_contDiffOn_periodic {U : Velocity} {l r : ℝ}
    (hlr : l < r) (hU : ContDiffOn ℝ 1 (Function.uncurry U) (Icc l r ×ˢ (univ : Set Vec3)))
    (hperiodic : ∀ t ∈ Icc l r, SpatiallyPeriodic (U t)) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc l r, LipschitzWith K (U t) := by
  let S := Icc l r ×ˢ (univ : Set Vec3)
  let space := ContinuousLinearMap.inr ℝ ℝ Vec3
  let D := fun q => (fderivWithin ℝ (Function.uncurry U) S q).comp space
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hlr).prod uniqueDiffOn_univ
  have hD : ContinuousOn D S :=
    (hU.continuousOn_fderivWithin hS (by norm_num)).clm_comp continuousOn_const
  have hspace (t : ℝ) (ht : t ∈ Icc l r) (a : Vec3) :
      HasFDerivAt (U t) (D (t, a)) a := by
    have hU' := (hU.differentiableOn (by norm_num) (t, a) ⟨ht, mem_univ a⟩).hasFDerivWithinAt
    exact hU'.comp_hasFDerivAt a (hasFDerivAt_prodMk_right (𝕜 := ℝ) t a)
      (Eventually.of_forall fun x => ⟨ht, mem_univ x⟩)
  have hc : IsCompact (Icc l r ×ˢ centeredCell) := isCompact_Icc.prod isCompact_centeredCell
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn
    (hD.mono (prod_subset_prod_right (subset_univ _)))
  refine ⟨Real.toNNReal C, fun t ht => lipschitzWith_of_nnNorm_fderiv_le
    (fun a => (hspace t ht a).differentiableAt) (fun a => ?_)⟩
  obtain ⟨n, hn⟩ := exists_sub_latticeVector_mem_centeredCell a
  have hshift : (fun x => U t (x + latticeVector n)) = U t :=
    funext (hperiodic t ht n)
  have heq := congrArg (fun f => fderiv ℝ f (a - latticeVector n)) hshift
  rw [fderiv_comp_add_right, sub_add_cancel, (hspace t ht (a - latticeVector n)).fderiv] at heq
  change ‖fderiv ℝ (U t) a‖ ≤ (Real.toNNReal C : ℝ)
  rw [heq]
  exact (hC (t, a - latticeVector n) ⟨ht, hn⟩).trans (Real.le_coe_toNNReal C)

variable {U : Velocity} {X : ℝ → Velocity} {l r : ℝ} {K : ℝ≥0}

/-- Restarting a trajectory at any intermediate time gives the same trajectory. Let `X` be a
flow on `[l, r]` of a velocity whose time slices are Lipschitz with one constant. Then
`X t u (X s t a) = X s u a` for all `s, t, u ∈ [l, r]` and all `a`. The inverse of a flow and the
transport equation of the inverse label follow from this. Both sides solve the particle
equation in `u` and agree at `u = t`, so they agree by uniqueness. -/
theorem IsLabelFlowOn.restart (hX : IsLabelFlowOn U X (Icc l r))
    (hLip : ∀ t ∈ Icc l r, LipschitzWith K (U t))
    {s t u : ℝ} (hs : s ∈ Icc l r) (ht : t ∈ Icc l r) (hu : u ∈ Icc l r) (a : Vec3) :
    X t u (X s t a) = X s u a :=
  labelPaths_eqOn ht hLip (hX.trajectory t ht (X s t a)) (hX.trajectory s hs a)
    (hX.initial t ht (X s t a)) hu

/-- The transition map is inverted by exchanging its start and end times. Under the hypotheses
of `IsLabelFlowOn.restart`, for `s, t ∈ [l, r]` the map `X t s` is a left and a right inverse of
`X s t`. So the label of a particle is a function of its position, namely `X t 0`, which the
paper writes as the inverse of the flow. This follows from `IsLabelFlowOn.restart` and
`X s s a = a`. -/
theorem IsLabelFlowOn.inverse (hX : IsLabelFlowOn U X (Icc l r))
    (hLip : ∀ t ∈ Icc l r, LipschitzWith K (U t))
    {s t : ℝ} (hs : s ∈ Icc l r) (ht : t ∈ Icc l r) :
    Function.LeftInverse (X t s) (X s t) ∧ Function.RightInverse (X t s) (X s t) := by
  exact ⟨fun a => (hX.restart hLip hs ht hs a).trans (hX.initial s hs a),
    fun a => (hX.restart hLip ht hs ht a).trans (hX.initial t ht a)⟩

/-- Periodicity of the velocity gives lattice equivariance on the lift. Under the hypotheses of
`IsLabelFlowOn.restart`, if every `U t` with `t ∈ [l, r]` is periodic, then
`X s t (a + latticeVector n) = X s t a + latticeVector n` for `s, t ∈ [l, r]` and every integer
triple `n`. This is `X(t, a + n) = X(t, a) + n` of Subsection 3.1 of the paper, and it makes a
periodic field read along the flow periodic again. The path `u ↦ X s u a + latticeVector n`
solves the particle equation from `a + latticeVector n`, and uniqueness applies. -/
theorem IsLabelFlowOn.add_latticeVector (hX : IsLabelFlowOn U X (Icc l r))
    (hLip : ∀ t ∈ Icc l r, LipschitzWith K (U t))
    (hperiodic : ∀ t ∈ Icc l r, SpatiallyPeriodic (U t))
    {s t : ℝ} (hs : s ∈ Icc l r) (ht : t ∈ Icc l r) (n : Fin 3 → ℤ) (a : Vec3) :
    X s t (a + latticeVector n) = X s t a + latticeVector n := by
  refine labelPaths_eqOn hs hLip (hX.trajectory s hs (a + latticeVector n))
    (g := fun u => X s u a + latticeVector n) (fun u hu => ?_) ?_ ht
  · simpa only [hperiodic u hu n] using (hX.trajectory s hs a u hu).add_const (latticeVector n)
  · simp only [hX.initial s hs]

/-- An odd velocity has odd transition maps. Under the hypotheses of `IsLabelFlowOn.restart`,
if every `U t` with `t ∈ [l, r]` is odd, then `X s t (-a) = -X s t a` for `s, t ∈ [l, r]`. In
particular the flow fixes the origin, where the waves of the construction are amplified, and
with periodicity every lattice point. The path `u ↦ -X s u a` solves the particle equation from
`-a`, and uniqueness applies. -/
theorem IsLabelFlowOn.odd (hX : IsLabelFlowOn U X (Icc l r))
    (hLip : ∀ t ∈ Icc l r, LipschitzWith K (U t))
    (hodd : ∀ t ∈ Icc l r, Function.Odd (U t))
    {s t : ℝ} (hs : s ∈ Icc l r) (ht : t ∈ Icc l r) : Function.Odd (X s t) := by
  intro a
  refine labelPaths_eqOn hs hLip (hX.trajectory s hs (-a))
    (g := fun u => -(X s u a)) (fun u hu => ?_) ?_ ht
  · rw [hodd u hu (X s u a)]
    exact (hX.trajectory s hs a u hu).neg
  · simp only [hX.initial s hs]

end TorusEuler
