/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/ChildFlowDeformation.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.ChildFlowDeformation

/-!
# The flow of the new velocity: the deformation bound of Lemma 5.10

We bound the deformation of the flow of the velocity `U + W♮ + v` of a step: parent, transported
wave and perturbation. `TorusEuler.ChildFlow.exists_childFlow_of_profile_jet_bounds`: if the flow
`X` of `U` has `|(D_a X)^{±1}| ≤ D` and `c = (D_a X)⁻¹ (W + v∘X)` is small in scaled coordinates,
then this velocity has a flow `Y` with `|(D_a Y)^{±1}| ≤ Γ D^b freq^{1/4}`. It needs `T ≤ 1`,
divergence-free fields, `Γ D^b freq^{-1/12} ≤ 1`, and `c` of size `freq^{-5/4}` with phase mean of
size `freq^{-5/2}`. `Euler.Torus.Paper.FlowBounds` and
`Euler.Torus.Induction.PhysicalWaveStageClosure` use it.

## Motivation

Does the velocity of a step, the parent plus the expansion plus a small perturbation, have a flow
whose deformation is not much worse than that of the parent? Lemma 5.10 of the paper (Section
5.6) says that the flow `Y` of `V + v` satisfies `sup |(D_a Y)^{±1}| ≤ C_step λ^{1/4}`, equation
(5.53). This is the bound (5.1) for the deformation of the next parent, one of the hypotheses of
the next step of the induction (Theorem 7.1) that builds the solution of Theorem 1.1. The
perturbation `v` is there to cover the change that the cutoff in frequency makes.

## The idea

A direct Gronwall estimate would put the large gradient of the new wave into an exponential.
Write `Y(t, a) = X(t, 𝒜_t(a))` with `X` the flow of the parent. Then `𝒜_t` is the flow, in the
labels, of the field `c = (D_a X)⁻¹ (W + v∘X)` read on the graph `s = k·a`. Let the label and the
phase move as independent variables: `ȧ = c(t, a, s)`, `ṡ = k·c(t, a, s)`, the system (5.54). The
quantity `s - k·a` is conserved, so the graph is invariant, and the label component of this lifted
flow on the graph is `𝒜_t`.

In the coordinates `(a/ℓ, s/h)` the lifted field has a gradient of size
`ℓ⁻¹ |∇c| + h⁻¹ |∇(k·c)|`, with gradients in the scaled variables. The first term is small because
`c` is small. For the second, the Piola identity turns the solenoidality of `W + v∘X` into
`(∇_a + k ∂ₛ)·c = 0`. So the oscillatory part of `k·c` is minus the phase primitive of a label
divergence: it costs one label derivative and not the factor `|k|`. The gradient is then at most
`C D^C λ^{-3/4}`, which the smallness condition (5.43) makes at most `1/2`. On a time interval of
length at most one, Gronwall's inequality bounds the Jacobian of the lifted flow, forward and
backward, by `2`. Returning to the graph costs the slope `ℓ⁻¹ + |k|/h ≤ C D^C λ^{3/2}` against a
displacement gradient of size `λ^{-5/4}`, so `|D𝒜_t^{±1}| ≤ 1 + C D^C λ^{1/4}`. Composing with the
flow of the parent gives the bound.

## Main results

* **definition** `TorusEuler.ChildFlow.DeformationOn`: `Y` is a two-time flow of `u` on `[0, T]`
  that commutes with the lattice translations, `Y(0, t)` and `Y(t, 0)` are inverse to each other,
  and both are differentiable with derivative of norm at most `C` at every point.
* **family** `TorusEuler.ChildFlow.exists_childFlow_of_profile_jet_bounds`: Lemma 5.10. For every
  periodic, divergence-free parent `U` of class `C²` on `[0, T]`, `T ≤ 1`, with flow `X` and
  `|(D_a X)^{±1}| ≤ D`, every smooth profile `W` that has period one in the phase, is invariant
  under the lattice shifts and has total divergence zero, and every periodic divergence-free `v`:
  if in the scaled coordinates the oscillatory part of `c` is at most `B D^p freq^{-5/4}` through
  order two and its phase mean is at most `B D^p freq^{-5/2}` through order one, with
  `ℓ⁻¹ ≤ D^a`, `h = freq^{-1/2}`, `|k| ≤ D freq`, `1 + 40 B ≤ Γ`, `b ≥ 2 max(a,1) + p + 1` and
  `Γ D^b freq^{-1/12} ≤ 1`, then `U + W♮ + v` has a flow `Y` with
  `DeformationOn (U + W♮ + v) Y T (Γ D^b freq^{1/4})`.
* **family** `TorusEuler.ChildFlow.exists_childFlow_of_scaled_bounds`: the same conclusion from
  bounds `B D^p freq^{-5/4}` for the scaled gradients of `c` and of `k·c`, a bound for the lifted
  field, and `1 + 4 B ≤ Γ`, `b ≥ max(a,1) + p + 1`.
* **definition** `TorusEuler.ChildFlow.pullbackField`: the field `c = (D_a X)⁻¹ (W + v∘X)` as a
  function of time, label and phase.
* **definition** `TorusEuler.ChildFlow.scaledField`: the right side of the lifted system (5.54)
  in the coordinates `(a/ℓ, s/h)`.
* **lemma** `TorusEuler.ChildFlow.phaseDefect_transition`: every flow of a lifted field conserves
  `s - k·a`, in both time directions.
* **all** `TorusEuler.ChildFlow.isLabelFlowOn_physicalTransition`: for every periodic parent `U`
  of class `C²` with flow `X`, Lipschitz in space uniformly in time, every `W` and `v`, and every
  flow `A` of `c` on the graph, `X(0, t) ∘ A(s, t) ∘ X(s, 0)` is a flow of `U + W♮ + v`.
* **all** `TorusEuler.ChildFlow.slope_divergence_pullbackField`: for every such parent that is
  also divergence free, the identity `d̃·(W + v∘X) = 0` at a point where the fields are
  differentiable gives `(∇_a + k ∂ₛ)·c = 0` there.

## Relations

`Euler.Torus.Hierarchy.ChildFlowDeformation` holds the inputs: the joint derivative of the label
flow in time and label, the Piola identity with a phase (`TorusEuler.divergence_phase_piola`),
the bound for the phase velocity
(`TorusEuler.phaseJetBound_scaled_longitudinal_of_slope_divergence`), the scalar inequalities
(`TorusEuler.child_flow_scaled_gradient_le`, `TorusEuler.child_flow_scaled_gradient_small`,
`TorusEuler.child_flow_deformation_scale_le`, `TorusEuler.child_flow_pullback_profile_scales_le`)
and the flow of a field with small gradient
(`TorusEuler.exists_scaledFlow_with_deformation_bounds`). `exists_childFlow_of_profile_jet_bounds`
is a corollary of `exists_childFlow_of_scaled_bounds`: it derives the two gradient bounds from the
bounds for the oscillatory part and the phase mean. It is used in `Euler.Torus.Paper.FlowBounds`
for the statement of Lemma 5.10
(`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.paperLemma510_flowBounds`) and in
`Euler.Torus.Induction.PhysicalWaveStageClosure`, where `v` is the change made by the frequency
cutoff. The stages of the induction carry their flow as a `DeformationOn`
(`Euler.Torus.Induction.TruncatedChildStage`, `Euler.Torus.Induction.StageConstruction`).

## What stays open

The bounds for `c` are hypotheses. In the paper they follow from the bounds (5.37) of Theorem
5.6, from the coefficient bounds of Proposition 5.1 and from `‖v‖_{C_t C²} ≤ λ^{-5/2}`; the users
named above derive them. The deformation bound `D` of the parent, the divergence identity for `W`
and `T ≤ 1` are inputs as well. Only the first derivatives of `Y(0, t)` and of its inverse are
bounded here.
-/

@[expose] public section

open Asymptotics ContinuousLinearMap Filter Set
open scoped ContDiff InnerProductSpace NNReal Topology

namespace TorusEuler.ChildFlow

/-- A point `(a, s)` of the lifted system: a label and a phase, as independent variables. -/
abbrev PhaseState := Vec3 × ℝ

/-- Recover the unscaled label from the first scaled coordinate. -/
noncomputable def labelProjection (ell : ℝ) : PhaseState →L[ℝ] Vec3 :=
  ell • fst ℝ Vec3 ℝ

/-- The conserved difference of phase and linear label phase. -/
noncomputable def phaseDefect (ell h : ℝ) (k : Vec3) : PhaseState →L[ℝ] ℝ :=
  h • snd ℝ Vec3 ℝ - (innerSL ℝ k).comp (labelProjection ell)

/-- The lifted particle field, with the label and phase treated independently.

For a field `c(t, a, s)` it is the right side of the system `ȧ = c`, `ṡ = k·c` of (5.54), written
in the coordinates `(a/ℓ, s/h)`: at a scaled point `z` its value is `(c/ℓ, k·c/h)` with `c`
evaluated at the unscaled point. In these coordinates its gradient is small, which is what the
Gronwall estimate of Lemma 5.10 needs. -/
noncomputable def scaledField (ell h : ℝ) (k : Vec3) (c : ℝ → PhaseState → Vec3)
    (t : ℝ) (z : PhaseState) : PhaseState :=
  let w := c t (labelPhaseScale ell h z)
  (ell⁻¹ • w, h⁻¹ * ⟪k, w⟫_ℝ)

/-- Restriction of the label field to the original phase graph. -/
noncomputable def graphField (k : Vec3) (c : ℝ → PhaseState → Vec3) : Velocity :=
  fun t a => c t (a, ⟪k, a⟫_ℝ)

/-- The label of the point of the scaled graph over `a` is `a`. -/
@[simp] theorem labelProjection_scaledGraph {ell h : ℝ} (hell : ell ≠ 0)
    (k a : Vec3) : labelProjection ell (labelPhaseSlope ell h k a) = a := by
  simp [labelProjection, labelPhaseSlope_apply, smul_smul, mul_inv_cancel₀ hell]

/-- The points of the scaled graph `s = k·a` have phase defect zero. -/
@[simp] theorem defect_scaledGraph {ell h : ℝ} (hell : ell ≠ 0) (hh : h ≠ 0)
    (k a : Vec3) : phaseDefect ell h k (labelPhaseSlope ell h k a) = 0 := by
  simp [phaseDefect, labelPhaseSlope_apply, labelProjection, ← mul_assoc,
    mul_inv_cancel₀ hell, mul_inv_cancel₀ hh]

/-- A scaled point with phase defect zero lies on the graph: it is the graph point over its own
label. -/
theorem scaledGraph_labelProjection_of_defect_eq_zero {ell h : ℝ}
    (hell : ell ≠ 0) (hh : h ≠ 0) {k : Vec3} {z : PhaseState}
    (hz : phaseDefect ell h k z = 0) :
    labelPhaseSlope ell h k (labelProjection ell z) = z := by
  have hs : h * z.2 = ⟪k, labelProjection ell z⟫_ℝ := by
    exact sub_eq_zero.mp (by simpa [phaseDefect] using hz)
  apply Prod.ext
  · simp [labelPhaseSlope_apply, labelProjection, smul_smul, mul_inv_cancel₀ hell]
  · simp [labelPhaseSlope_apply, ← hs, ← mul_assoc, inv_mul_cancel₀ hh]

/-- The lifted field has phase defect zero at every point: the phase moves with the speed
`k·c` while the label moves with the velocity `c`. This is why the defect is conserved. -/
@[simp] theorem defect_scaledField {ell h : ℝ} (hell : ell ≠ 0) (hh : h ≠ 0)
    (k : Vec3) (c : ℝ → PhaseState → Vec3) (t : ℝ) (z : PhaseState) :
    phaseDefect ell h k (scaledField ell h k c t z) = 0 := by
  simp [phaseDefect, scaledField, labelProjection, ← mul_assoc,
    mul_inv_cancel₀ hell, mul_inv_cancel₀ hh]

/-- At a point of phase defect zero, the label component of the lifted field is the field `c` read
on the graph `s = k·a` at the label of the point. -/
theorem labelProjection_scaledField {ell h : ℝ} (hell : ell ≠ 0) {k : Vec3}
    {c : ℝ → PhaseState → Vec3} {t : ℝ} {z : PhaseState}
    (hz : phaseDefect ell h k z = 0) :
    labelProjection ell (scaledField ell h k c t z) =
      graphField k c t (labelProjection ell z) := by
  have hs : h * z.2 = ⟪k, labelProjection ell z⟫_ℝ := by
    exact sub_eq_zero.mp (by simpa [phaseDefect] using hz)
  simp [labelProjection, scaledField, labelPhaseScale_apply, graphField,
    show h * z.2 = ⟪k, ell • z.1⟫_ℝ from hs, smul_smul, mul_inv_cancel₀ hell]

/-- The phase component of the scaled field is the scaled derivative of the
scalar phase speed, so the norm bound retains the phase cancellation input. -/
theorem hasFDerivAt_scaledField {ell h t : ℝ} {k : Vec3}
    {c : ℝ → PhaseState → Vec3} {z : PhaseState}
    {C : PhaseState →L[ℝ] Vec3} {G : PhaseState →L[ℝ] ℝ}
    (hC : HasFDerivAt (c t ∘ labelPhaseScale ell h) C z)
    (hG : HasFDerivAt ((fun w => ⟪k, c t w⟫_ℝ) ∘ labelPhaseScale ell h) G z) :
    HasFDerivAt (scaledField ell h k c t) ((ell⁻¹ • C).prod (h⁻¹ • G)) z := by
  exact (hC.const_smul ell⁻¹).prodMk (hG.const_smul h⁻¹)

/-- The scaled field gradient is controlled by the two scaled profile gradients
divided by their respective physical scales. -/
theorem norm_fderiv_scaledField_le {ell h t A B : ℝ} {k : Vec3}
    {c : ℝ → PhaseState → Vec3} {z : PhaseState}
    {C : PhaseState →L[ℝ] Vec3} {G : PhaseState →L[ℝ] ℝ}
    (hell : 0 < ell) (hh : 0 < h)
    (hC : HasFDerivAt (c t ∘ labelPhaseScale ell h) C z)
    (hG : HasFDerivAt ((fun w => ⟪k, c t w⟫_ℝ) ∘ labelPhaseScale ell h) G z)
    (hA : ‖C‖ ≤ A) (hB : ‖G‖ ≤ B) :
    ‖fderiv ℝ (scaledField ell h k c t) z‖ ≤ ell⁻¹ * A + h⁻¹ * B := by
  have hℓi := inv_nonneg.mpr hell.le
  have hhi := inv_nonneg.mpr hh.le
  rw [(hasFDerivAt_scaledField hC hG).fderiv, ContinuousLinearMap.opNorm_prod, Prod.norm_def,
    norm_smul, norm_smul, Real.norm_of_nonneg hℓi, Real.norm_of_nonneg hhi]
  have hA₀ := (norm_nonneg C).trans hA
  have hB₀ := (norm_nonneg G).trans hB
  exact max_le ((mul_le_mul_of_nonneg_left hA hℓi).trans
      (le_add_of_nonneg_right (mul_nonneg hhi hB₀)))
    ((mul_le_mul_of_nonneg_left hB hhi).trans
      (le_add_of_nonneg_left (mul_nonneg hℓi hA₀)))

/-- A uniform bound on the scaled label profile also bounds the lifted field. -/
theorem norm_scaledField_le_of_label_value_bound {ell h t A : ℝ} {k : Vec3}
    {c : ℝ → PhaseState → Vec3} {z : PhaseState}
    (hell : 0 < ell) (hh : 0 < h) (hA : ‖c t (labelPhaseScale ell h z)‖ ≤ A) :
    ‖scaledField ell h k c t z‖ ≤ ell⁻¹ * A + h⁻¹ * (‖k‖ * A) := by
  have hA₀ := (norm_nonneg _).trans hA
  have helli := inv_nonneg.mpr hell.le
  have hhi := inv_nonneg.mpr hh.le
  have hphase : ‖⟪k, c t (labelPhaseScale ell h z)⟫_ℝ‖ ≤ ‖k‖ * A := by
    calc
      _ ≤ ‖innerSL ℝ k‖ * ‖c t (labelPhaseScale ell h z)‖ := le_opNorm _ _
      _ ≤ _ := by rw [innerSL_apply_norm]; exact mul_le_mul_of_nonneg_left hA (norm_nonneg _)
  rw [scaledField, Prod.norm_def, norm_smul, norm_mul, Real.norm_of_nonneg helli,
    Real.norm_of_nonneg hhi]
  exact max_le ((mul_le_mul_of_nonneg_left hA helli).trans (le_add_of_nonneg_right (by positivity)))
    ((mul_le_mul_of_nonneg_left hphase hhi).trans (le_add_of_nonneg_left (by positivity)))

/-- Recovering the physical label from the scaled particle velocity removes
the reciprocal-label factor from the displacement estimate. -/
theorem hasFDerivAt_labelProjection_scaledField {ell h t : ℝ} {k : Vec3}
    {c : ℝ → PhaseState → Vec3} {z : PhaseState}
    {C : PhaseState →L[ℝ] Vec3} (hell : ell ≠ 0)
    (hC : HasFDerivAt (c t ∘ labelPhaseScale ell h) C z) :
    HasFDerivAt (labelProjection ell ∘ scaledField ell h k c t) C z := by
  have heq : labelProjection ell ∘ scaledField ell h k c t = c t ∘ labelPhaseScale ell h := by
    funext w
    simp [scaledField, labelPhaseScale_apply, labelProjection, Function.comp_apply,
      smul_smul, mul_inv_cancel₀ hell]
  rwa [heq]

variable {ell h l r : ℝ} {k : Vec3} {c : ℝ → PhaseState → Vec3}
  {Φ : ℝ → ℝ → PhaseState → PhaseState}

/-- The label of the lifted transition started on the phase graph. -/
noncomputable def labelTransition (ell h : ℝ) (k : Vec3)
    (Φ : ℝ → ℝ → PhaseState → PhaseState) : ℝ → Velocity :=
  fun s t a => labelProjection ell (Φ s t (labelPhaseSlope ell h k a))

/-- The lifted flow preserves the phase defect, in either time direction.

Statement: let `Φ` be a two-time flow on `[l, r]` of the lifted field of some `c`, with `ℓ ≠ 0` and
`h ≠ 0`. Then `s - k·a` has the same value at `Φ(s, t) z` as at `z`, for all times `s`, `t` of
`[l, r]`. So the graph `s = k·a` is invariant, and the label component of the lifted flow on the
graph is the flow of `c` read on the graph (`isLabelFlowOn_labelTransition`). The proof
differentiates the defect along a trajectory: the derivative is the defect of the lifted field,
which is zero. -/
theorem phaseDefect_transition (hell : ell ≠ 0) (hh : h ≠ 0)
    (hinit : ∀ s ∈ Icc l r, ∀ z, Φ s s z = z)
    (htraj : ∀ s ∈ Icc l r, ∀ z t, t ∈ Icc l r →
      HasDerivWithinAt (fun u => Φ s u z) (scaledField ell h k c t (Φ s t z)) (Icc l r) t)
    {s t : ℝ} (hs : s ∈ Icc l r) (ht : t ∈ Icc l r) (z : PhaseState) :
    phaseDefect ell h k (Φ s t z) = phaseDefect ell h k z := by
  have hd (u : ℝ) (hu : u ∈ Icc l r) :
      HasDerivWithinAt (fun v => phaseDefect ell h k (Φ s v z)) 0 (Icc l r) u := by
    simpa only [Function.comp_def, defect_scaledField hell hh] using
      (phaseDefect ell h k).hasFDerivAt.comp_hasDerivWithinAt u (htraj s hs z u hu)
  have hn := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun _ _ => norm_zero.le) (convex_Icc l r) hs ht
  rw [hinit s hs z, zero_mul] at hn
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))

/-- Restriction to the invariant graph is the actual two-time label flow. -/
theorem isLabelFlowOn_labelTransition (hell : ell ≠ 0) (hh : h ≠ 0)
    (hinit : ∀ s ∈ Icc l r, ∀ z, Φ s s z = z)
    (htraj : ∀ s ∈ Icc l r, ∀ z t, t ∈ Icc l r →
      HasDerivWithinAt (fun u => Φ s u z) (scaledField ell h k c t (Φ s t z)) (Icc l r) t) :
    IsLabelFlowOn (graphField k c) (labelTransition ell h k Φ) (Icc l r) := by
  refine ⟨fun s hs a => ?_, fun s hs a t ht => ?_⟩
  · simp [labelTransition, hinit s hs, hell]
  · have hd := phaseDefect_transition hell hh hinit htraj hs ht (labelPhaseSlope ell h k a)
    rw [defect_scaledGraph hell hh] at hd
    simpa only [Function.comp_def, labelTransition, labelProjection_scaledField hell hd] using
      (labelProjection ell).hasFDerivAt.comp_hasDerivWithinAt t
        (htraj s hs (labelPhaseSlope ell h k a) t ht)

/-- Deviation of the graph transition from the identity. The derivative formula
uses the displacement of the projected, unscaled label in the scaled domain. -/
theorem hasFDerivAt_labelTransition_sub_id {s t : ℝ} {a : Vec3}
    (hell : ell ≠ 0) {D : PhaseState →L[ℝ] Vec3}
    (hD : HasFDerivAt (fun z => labelProjection ell (Φ s t z) - labelProjection ell z)
      D (labelPhaseSlope ell h k a)) :
    HasFDerivAt (fun x => labelTransition ell h k Φ s t x - x)
      (D.comp (labelPhaseSlope ell h k)) a := by
  simpa only [Function.comp_def, labelTransition, labelProjection_scaledGraph hell] using
    hD.comp a (labelPhaseSlope ell h k).hasFDerivAt

/-- The slope of the scaled graph, the linear map `a ↦ (a/ℓ, k·a/h)`, has norm at most
`ℓ⁻¹ + |k|/h`. -/
theorem norm_scaledGraph_le {ell h : ℝ} (hell : 0 < ell) (hh : 0 < h) (k : Vec3) :
    ‖labelPhaseSlope ell h k‖ ≤ ell⁻¹ + ‖k‖ * h⁻¹ := by
  calc
    ‖labelPhaseSlope ell h k‖ = max (‖ell⁻¹ • ContinuousLinearMap.id ℝ Vec3‖)
        (‖h⁻¹ • innerSL ℝ k‖) := by
      have heq : labelPhaseSlope ell h k =
          (ell⁻¹ • ContinuousLinearMap.id ℝ Vec3).prod (h⁻¹ • innerSL ℝ k) := by
        ext v <;> simp [labelPhaseSlope_apply]
      rw [heq, ContinuousLinearMap.opNorm_prod, Prod.norm_def]
    _ ≤ ell⁻¹ + ‖k‖ * h⁻¹ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hell.le),
        Real.norm_of_nonneg (inv_nonneg.mpr hh.le), norm_id, mul_one, innerSL_apply_norm,
        mul_comm h⁻¹ ‖k‖]
      exact max_le (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr hh.le)))
        (le_add_of_nonneg_left (inv_nonneg.mpr hell.le))

/-- Operator norm of the derivative of the unscaled graph transition. -/
theorem norm_fderiv_labelTransition_le {s t : ℝ} {a : Vec3}
    (hell : 0 < ell) (hh : 0 < h) {D : PhaseState →L[ℝ] Vec3} {B : ℝ}
    (hD : HasFDerivAt (fun z => labelProjection ell (Φ s t z) - labelProjection ell z)
      D (labelPhaseSlope ell h k a))
    (hB : ‖D‖ ≤ B) :
    HasFDerivAt (labelTransition ell h k Φ s t)
      (D.comp (labelPhaseSlope ell h k) + ContinuousLinearMap.id ℝ Vec3) a ∧
    ‖fderiv ℝ (labelTransition ell h k Φ s t) a‖ ≤
      1 + (ell⁻¹ + ‖k‖ * h⁻¹) * B := by
  have hA : HasFDerivAt (labelTransition ell h k Φ s t)
      (D.comp (labelPhaseSlope ell h k) + ContinuousLinearMap.id ℝ Vec3) a := by
    simpa only [Pi.add_def, id_eq, sub_add_cancel] using
      (hasFDerivAt_labelTransition_sub_id hell.ne' hD).add (hasFDerivAt_id a)
  refine ⟨hA, ?_⟩
  have hB₀ := (norm_nonneg _).trans hB
  rw [hA.fderiv, add_comm 1]
  calc
    ‖D.comp (labelPhaseSlope ell h k) + ContinuousLinearMap.id ℝ Vec3‖ ≤
        ‖D.comp (labelPhaseSlope ell h k)‖ + 1 := by
        simpa only [norm_id] using norm_add_le (D.comp (labelPhaseSlope ell h k))
          (ContinuousLinearMap.id ℝ Vec3)
    _ ≤ (ell⁻¹ + ‖k‖ * h⁻¹) * B + 1 := by
      gcongr
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul hB (norm_scaledGraph_le hell hh k) (norm_nonneg _) hB₀).trans_eq
          (mul_comm _ _))


/-- Pull back the Eulerian perturbation by the inverse parent deformation.

This is the field `c = (D_a X)⁻¹ (W + v∘X)` of the proof of Lemma 5.10, as a function of the time,
the label `a` and the phase `s`: the profile `W(t, a, s)` plus the perturbation `v` at the
position `X(0, t) a` of the label, multiplied by the Jacobian of the inverse label map at that
position. Read on the graph `s = k·a` it is the velocity of the labels under the flow of
`U + W♮ + v`. -/
noncomputable def pullbackField (X : ℝ → Velocity) (W : ℝ → Vec3 → ℝ → Vec3)
    (v : Velocity) (t : ℝ) (z : PhaseState) : Vec3 :=
  (fderiv ℝ (X t 0) (X 0 t z.1)) (W t z.1 z.2 + v t (X 0 t z.1))

/-- The parent pullback preserves label–phase lattice translations. -/
theorem pullbackField_skewPeriodic {X : ℝ → Velocity} {W : ℝ → Vec3 → ℝ → Vec3}
    {v : Velocity} {k : Vec3} {t : ℝ} (n : Fin 3 → ℤ)
    (hXf : ∀ x, X 0 t (x + latticeVector n) = X 0 t x + latticeVector n)
    (hXr : ∀ x, X t 0 (x + latticeVector n) = X t 0 x + latticeVector n)
    (hW : ∀ a s, W t (a + latticeVector n) (s + ⟪k, latticeVector n⟫_ℝ) = W t a s)
    (hv : SpatiallyPeriodic (v t)) (a : Vec3) (s : ℝ) :
    pullbackField X W v t (a + latticeVector n, s + ⟪k, latticeVector n⟫_ℝ) =
      pullbackField X W v t (a, s) := by
  have heq : (fun x => X t 0 (x + latticeVector n)) =
      (fun x => X t 0 x + latticeVector n) := funext hXr
  have hD (x : Vec3) :
      fderiv ℝ (X t 0) (x + latticeVector n) = fderiv ℝ (X t 0) x := by
    rw [← fderiv_comp_add_right (latticeVector n), heq, fderiv_add_const]
  simp only [pullbackField, hXf, hD, hW, hv n]

/-- The physical label field is periodic when the profiles obey the
label–phase lattice rule and the perturbation is periodic. -/
theorem graphField_pullback_spatiallyPeriodic
    {U v : Velocity} {X : ℝ → Velocity} {W : ℝ → Vec3 → ℝ → Vec3}
    {T t : ℝ} {k : Vec3} {K : ℝ≥0}
    (hX : IsLabelFlowOn U X (Icc 0 T))
    (hK : ∀ u ∈ Icc 0 T, LipschitzWith K (U u))
    (hper : ∀ u ∈ Icc 0 T, SpatiallyPeriodic (U u))
    (h₀ : (0 : ℝ) ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hW : ∀ (n : Fin 3 → ℤ) a s,
      W t (a + latticeVector n) (s + ⟪k, latticeVector n⟫_ℝ) = W t a s)
    (hv : SpatiallyPeriodic (v t)) :
    SpatiallyPeriodic (graphField k (pullbackField X W v) t) := by
  intro n a
  simpa only [graphField, inner_add_right] using
    pullbackField_skewPeriodic n (hX.add_latticeVector hK hper h₀ ht n)
      (hX.add_latticeVector hK hper ht h₀ n) (hW n) hv a ⟪k, a⟫_ℝ

/-- The Piola identity applies to the actual inverse deformation used in the
particle field. Here the phase derivative is taken before graph evaluation.

Statement: let `U` be periodic, divergence free, of class `C²` on `[0, T]` and Lipschitz in space
uniformly in time, with flow `X`. Fix a time `t`, a label `a` at which `X(0, t)` is of class `C²`,
and a phase `s`, and let `c` and `W` be differentiable there. If the Eulerian divergence of
`W(t, X⁻¹(·), s) + v(t, ·)` at `X(0, t) a` plus `(D_a X)⁻ᵀ k · ∂ₛW` vanishes, then
`div_a c(t, ·, s)(a) + k · ∂ₛc(t, a, s) = 0` for the pulled-back field `c`. In the paper this is
the step from `d̃·(W + v∘X) = 0` to `(∇_a + k ∂ₛ)·c = 0`. It is what removes the factor `|k|` from
the phase velocity. The proof is `divergence_phase_piola` for the volume-preserving map
`X(0, t)` and its inverse. -/
theorem slope_divergence_pullbackField
    {U v : Velocity} {X : ℝ → Velocity} {W : ℝ → Vec3 → ℝ → Vec3}
    {T t s : ℝ} {a k : Vec3} {K : ℝ≥0}
    (hT : 0 < T) (ht : t ∈ Icc 0 T)
    (hX : IsLabelFlowOn U X (Icc 0 T))
    (hU : ContDiffOn ℝ 2 (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hper : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (U t))
    (hK : ∀ t ∈ Icc 0 T, LipschitzWith K (U t))
    (hUdiv : ∀ t ∈ Icc 0 T, ∀ x, divergence (U t) x = 0)
    (hX₂ : ContDiffAt ℝ 2 (X 0 t) a)
    (hc : DifferentiableAt ℝ (pullbackField X W v t) (a, s))
    (hW : DifferentiableAt ℝ (W t a) s)
    (hdiv : divergence (fun x => W t (X t 0 x) s + v t x) (X 0 t a) +
      ⟪(fderiv ℝ (X t 0) (X 0 t a)).adjoint k, deriv (W t a) s⟫_ℝ = 0) :
    divergence (fun z => pullbackField X W v t (z, s)) a +
      ⟪k, deriv (fun z => pullbackField X W v t (a, z)) s⟫_ℝ = 0 := by
  have h₀ : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  have hInv := hX.inverse hK h₀ ht
  have hA (z : Vec3) : HasFDerivAt (X t 0) (fderiv ℝ (X t 0) z) z :=
    (hX.differentiableAt_transition hT hU hper ht h₀ z).hasFDerivAt
  have hdet : ∀ᶠ z in 𝓝 a, LinearMap.det (fderiv ℝ (X 0 t) z).toLinearMap = 1 :=
    Eventually.of_forall (hX.det_labelDerivative hT hU hper hUdiv h₀ ht)
  let c (z : Vec3) (q : ℝ) := pullbackField X W v t (z, q)
  have hca := hc.hasFDerivAt.comp a (hasFDerivAt_prodMk_left (𝕜 := ℝ) a s)
  have hcs := hc.hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s a).prodMk (hasDerivAt_id s))
  have hpi := divergence_phase_piola (c := c) (k := k)
    (hX₂.differentiableAt (by simp)).hasFDerivAt
    ((hX₂.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt)
    (hX₂.isSymmSndFDerivAt (by simp)) (hA (X 0 t a))
    (Eventually.of_forall hInv.1) hdet hca hcs
  have hPush (z : Vec3) (q : ℝ) :
      (fderiv ℝ (X 0 t) z) (c z q) = W t z q + v t (X 0 t z) := by
    simpa only [c, pullbackField, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
      congrArg (fun L : Vec3 →L[ℝ] Vec3 => L (W t z q + v t (X 0 t z)))
        (hX.labelDerivative_inverse hT hU hper h₀ ht z).2
  have hspace :
      (fun x => (fderiv ℝ (X 0 t) (X t 0 x)) (c (X t 0 x) s)) =
        fun x => W t (X t 0 x) s + v t x := funext fun x => by
    rw [hPush, hInv.2]
  have hphase :
      (fun z => (fderiv ℝ (X 0 t) a) (c a z)) = fun z => W t a z + v t (X 0 t a) :=
    funext (hPush a)
  rw [hspace, hphase, (hW.hasDerivAt.add_const _).deriv, hdiv] at hpi
  exact hpi.symm

/-- The physical velocity of the perturbed child. -/
noncomputable def childVelocity (U : Velocity) (X : ℝ → Velocity) (k : Vec3)
    (W : ℝ → Vec3 → ℝ → Vec3) (v : Velocity) : Velocity :=
  fun t x => U t x + transportedProfile (fun u => X u 0) k W t x + v t x

/-- Conjugate a transition in label variables by the physical parent flow. -/
noncomputable def physicalTransition (X A : ℝ → Velocity) : ℝ → Velocity :=
  fun s t x => X 0 t (A s t (X s 0 x))

/-- From time zero, the conjugated transition is the parent flow after the label transition:
`Y(0, t) = X(0, t) ∘ A(0, t)`. -/
theorem physicalTransition_from_zero {X A : ℝ → Velocity} {U : Velocity} {T : ℝ}
    (hX : IsLabelFlowOn U X (Icc 0 T)) (h₀ : 0 ∈ Icc (0 : ℝ) T)
    (t : ℝ) (x : Vec3) : physicalTransition X A 0 t x = X 0 t (A 0 t x) := by
  simp only [physicalTransition, hX.initial 0 h₀]

/-- Back to time zero, the conjugated transition is the label transition after the inverse
parent flow: `Y(t, 0) = A(t, 0) ∘ X(t, 0)`. -/
theorem physicalTransition_to_zero {X A : ℝ → Velocity} {U : Velocity} {T : ℝ}
    (hX : IsLabelFlowOn U X (Icc 0 T)) (h₀ : 0 ∈ Icc (0 : ℝ) T)
    (t : ℝ) (x : Vec3) : physicalTransition X A t 0 x = A t 0 (X t 0 x) := by
  simp only [physicalTransition, hX.initial 0 h₀]

/-- Conjugating the actual graph field by the parent gives a physical flow
for the parent plus the transported wave and the Eulerian perturbation.

Statement: let `U` be periodic, of class `C²` on `[0, T]` and Lipschitz in space uniformly in
time, with flow `X`, and let `A` be a two-time flow on `[0, T]` of the pulled-back field read on
the graph `s = k·a`. Then
`(s, t, x) ↦ X(0, t) (A(s, t) (X(s, 0) x))` is a two-time flow of `U + W♮ + v`. This is the
formula `Y = X(t, 𝒜_t)` of the proof of Lemma 5.10. The proof differentiates `X(0, u) (a(u))` in
`u` with the joint derivative of the label flow in time and label. -/
theorem isLabelFlowOn_physicalTransition
    {U v : Velocity} {X A : ℝ → Velocity} {T : ℝ}
    {W : ℝ → Vec3 → ℝ → Vec3} {K : ℝ≥0} (hT : 0 < T)
    (hX : IsLabelFlowOn U X (Icc 0 T))
    (hU : ContDiffOn ℝ 2 (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hper : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (U t))
    (hK : ∀ t ∈ Icc 0 T, LipschitzWith K (U t))
    (hA : IsLabelFlowOn (graphField k (pullbackField X W v)) A (Icc 0 T)) :
    IsLabelFlowOn (childVelocity U X k W v) (physicalTransition X A) (Icc 0 T) := by
  have h₀ : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  refine ⟨fun s hs x => ?_, fun s hs x t ht => ?_⟩
  · exact (congrArg (X 0 s) (hA.initial s hs (X s 0 x))).trans
      ((hX.inverse hK hs h₀).1 x)
  · let a (u : ℝ) := A s u (X s 0 x)
    have ha := hA.trajectory s hs (X s 0 x) t ht
    have h := (hX.hasFDerivWithinAt_time_label_of_contDiffOn_periodic hT hU hper h₀ ht (a := a t)).comp_hasDerivWithinAt t
      ((hasDerivWithinAt_id t (Icc 0 T)).prodMk ha)
      (fun _ hu => mem_prod.mpr ⟨hu, mem_univ _⟩)
    have hInv := (hX.labelDerivative_inverse hT hU hper h₀ ht (a t)).2
    have hApply := congrArg (fun L : Vec3 →L[ℝ] Vec3 =>
      L (W t (a t) ⟪k, a t⟫_ℝ + v t (X 0 t (a t)))) hInv
    have hVel :
        (fderiv ℝ (X 0 t) (a t)) (graphField k (pullbackField X W v) t (a t)) =
          W t (a t) ⟪k, a t⟫_ℝ + v t (X 0 t (a t)) := by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        graphField, pullbackField] using hApply
    have hWave := transportedProfile_on_trajectory (A := fun u => X u 0)
      (X := X 0) k W ((hX.inverse hK h₀ ht).1 (a t))
    change HasDerivWithinAt (fun u => X 0 u (a u))
      (((toSpanSingleton ℝ (U t (X 0 t (a t)))).coprod (fderiv ℝ (X 0 t) (a t)))
        (1, graphField k (pullbackField X W v) t (a t))) (Icc 0 T) t at h
    change HasDerivWithinAt (fun u => X 0 u (a u))
      (U t (X 0 t (a t)) +
        transportedProfile (fun u => X u 0) k W t (X 0 t (a t)) +
        v t (X 0 t (a t))) (Icc 0 T) t
    simpa only [ContinuousLinearMap.coprod_apply, toSpanSingleton_apply, one_smul, hVel,
      hWave, add_assoc] using h

/-- The two physical derivatives have the parent deformation bound times the
bound for the two label transitions. -/
theorem physicalTransition_fderiv_bounds
    {U : Velocity} {X A : ℝ → Velocity} {T D B : ℝ}
    (hX : IsLabelFlowOn U X (Icc 0 T)) (h₀ : (0 : ℝ) ∈ Icc 0 T)
    {t : ℝ}
    (hXf : ∀ a, DifferentiableAt ℝ (X 0 t) a ∧ ‖fderiv ℝ (X 0 t) a‖ ≤ D)
    (hXr : ∀ a, DifferentiableAt ℝ (X t 0) a ∧ ‖fderiv ℝ (X t 0) a‖ ≤ D)
    (hAf : ∀ a, DifferentiableAt ℝ (A 0 t) a ∧ ‖fderiv ℝ (A 0 t) a‖ ≤ B)
    (hAr : ∀ a, DifferentiableAt ℝ (A t 0) a ∧ ‖fderiv ℝ (A t 0) a‖ ≤ B) :
    (∀ a, DifferentiableAt ℝ (physicalTransition X A 0 t) a ∧
      ‖fderiv ℝ (physicalTransition X A 0 t) a‖ ≤ D * B) ∧
    (∀ a, DifferentiableAt ℝ (physicalTransition X A t 0) a ∧
      ‖fderiv ℝ (physicalTransition X A t 0) a‖ ≤ D * B) := by
  have hD := (norm_nonneg _).trans (hXf 0).2
  have hB := (norm_nonneg _).trans (hAf 0).2
  constructor
  · intro a
    have hf := ((hXf (A 0 t a)).1.hasFDerivAt.comp a (hAf a).1.hasFDerivAt)
    have hf' := hf.congr_of_eventuallyEq (Eventually.of_forall fun x =>
      physicalTransition_from_zero hX h₀ t x)
    refine ⟨hf'.differentiableAt, ?_⟩
    rw [hf'.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hXf (A 0 t a)).2 (hAf a).2 (norm_nonneg _) hD)
  · intro a
    have hr := ((hAr (X t 0 a)).1.hasFDerivAt.comp a (hXr a).1.hasFDerivAt)
    have hr' := hr.congr_of_eventuallyEq (Eventually.of_forall fun x =>
      physicalTransition_to_zero hX h₀ t x)
    refine ⟨hr'.differentiableAt, ?_⟩
    rw [hr'.fderiv, mul_comm D B]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hAr (X t 0 a)).2 (hXr a).2 (norm_nonneg _) hB)


/-- A torus flow with a bound on the forward and inverse deformation from
the initial time. The operators are evaluated at all points of the lift.

`DeformationOn u Y T C` says: `Y` is a two-time flow of `u` on `[0, T]`; each `Y(s, t)` commutes
with the translations by lattice vectors; and for every `t` of `[0, T]` the maps `Y(0, t)` and
`Y(t, 0)` are inverse to each other and differentiable at every point, with derivatives of norm at
most `C`. With `C = C_step λ^{1/4}` this is the conclusion (5.53) of Lemma 5.10, and the stages of
the induction carry their flow in this form. -/
structure DeformationOn (u : Velocity) (Y : ℝ → Velocity) (T C : ℝ) : Prop where
  flow : IsLabelFlowOn u Y (Icc 0 T)
  lattice : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ (n : Fin 3 → ℤ) x,
    Y s t (x + latticeVector n) = Y s t x + latticeVector n
  bounds : ∀ t ∈ Icc 0 T, (Function.LeftInverse (Y t 0) (Y 0 t) ∧
      Function.RightInverse (Y t 0) (Y 0 t)) ∧
    (∀ x, DifferentiableAt ℝ (Y 0 t) x ∧ ‖fderiv ℝ (Y 0 t) x‖ ≤ C) ∧
    ∀ x, DifferentiableAt ℝ (Y t 0) x ∧ ‖fderiv ℝ (Y t 0) x‖ ≤ C

/-- The derivative of the inverse transition is the inverse of the forward
derivative, evaluated at the corresponding point. -/
theorem DeformationOn.fderiv_inverse {u : Velocity} {Y : ℝ → Velocity} {T C t : ℝ}
    (hY : DeformationOn u Y T C) (ht : t ∈ Icc 0 T) (x : Vec3) :
    let F := fderiv ℝ (Y 0 t) x
    let G := fderiv ℝ (Y t 0) (Y 0 t x)
    G.comp F = .id ℝ Vec3 ∧ F.comp G = .id ℝ Vec3 := by
  dsimp only
  obtain ⟨⟨hLeft, hRight⟩, hF, hG⟩ := hY.bounds t ht
  have hdF := (hF x).1.hasFDerivAt
  have hdG := (hG (Y 0 t x)).1.hasFDerivAt
  have hdF' : HasFDerivAt (Y 0 t) (fderiv ℝ (Y 0 t) x) (Y t 0 (Y 0 t x)) := by
    rwa [hLeft]
  exact ⟨((hdG.comp x hdF).congr_of_eventuallyEq
      (Eventually.of_forall fun y => (hLeft y).symm)).unique (hasFDerivAt_id x),
    ((hdF'.comp (Y 0 t x) hdG).congr_of_eventuallyEq
      (Eventually.of_forall fun y => (hRight y).symm)).unique (hasFDerivAt_id _)⟩

/-- The child velocity has a physical flow whose forward and inverse derivatives
satisfy the deformation estimate in Lemma 5.10. The two first-derivative inputs
are on the actual pulled-back label velocity and its scalar phase velocity.

Statement: let `U` be periodic and of class `C²` on `[0, T]`, `0 < T ≤ 1`, with flow `X` and
`|D X(0, t)|, |D X(t, 0)| ≤ D`. Let `D, freq ≥ 1`, `ℓ⁻¹ ≤ D^a`, `h = freq^{-1/2}`, `|k| ≤ D freq`,
`b ≥ max(a,1) + p + 1`, `1 + 4 B ≤ Γ` and `Γ D^b freq^{-1/12} ≤ 1`. Let the pulled-back field `c`
be smooth on the slab and periodic in the labels on the graph, let the lifted field be bounded,
and let the gradients of `c` and of `k·c` in the scaled coordinates be at most
`B D^p freq^{-5/4}`. Then `U + W♮ + v` has a flow `Y` with
`DeformationOn (U + W♮ + v) Y T (Γ D^b freq^{1/4})`.

This is Lemma 5.10 once the phase velocity `k·c` is under control;
`exists_childFlow_of_profile_jet_bounds` supplies that control. The proof bounds the gradient of
the lifted field by `1/2`, takes its flow with Jacobian at most `2` in both directions, restricts
it to the invariant graph, and conjugates with the flow of the parent. -/
theorem exists_childFlow_of_scaled_bounds
    {U v : Velocity} {X : ℝ → Velocity} {W : ℝ → Vec3 → ℝ → Vec3}
    {T D freq ell h B Γ : ℝ} {a p b : ℕ} {C : ℝ≥0} {k : Vec3}
    (hT : 0 < T) (hT₁ : T ≤ 1)
    (hX : IsLabelFlowOn U X (Icc 0 T))
    (hU : ContDiffOn ℝ 2 (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hper : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (U t))
    (hParent : ∀ t ∈ Icc 0 T, ∀ x : Vec3,
      ‖fderiv ℝ (X 0 t) x‖ ≤ D ∧ ‖fderiv ℝ (X t 0) x‖ ≤ D)
    (hD : 1 ≤ D) (hfreq : 1 ≤ freq) (hell : 0 < ell) (hB : 0 ≤ B)
    (hellSize : ell⁻¹ ≤ D ^ a) (hh : h = freq ^ (-1 / 2 : ℝ))
    (hk : ‖k‖ ≤ D * freq)
    (hb : max a 1 + p + 1 ≤ b) (hΓ : 1 + 4 * B ≤ Γ)
    (hsmall : Γ * D ^ b * freq ^ (-1 / 12 : ℝ) ≤ 1)
    (hc : ContDiffOn ℝ ∞ (Function.uncurry (pullbackField X W v))
      (Icc 0 T ×ˢ (univ : Set PhaseState)))
    (hMagnitude : ∀ t ∈ Icc 0 T, ∀ z,
      ‖scaledField ell h k (pullbackField X W v) t z‖ ≤ C)
    (hCper : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (graphField k (pullbackField X W v) t))
    (hLabel : ∀ t ∈ Icc 0 T, ∀ z,
      ‖fderiv ℝ (pullbackField X W v t ∘ labelPhaseScale ell h) z‖ ≤
        B * D ^ p * freq ^ (-5 / 4 : ℝ))
    (hPhase : ∀ t ∈ Icc 0 T, ∀ z,
      ‖fderiv ℝ ((fun q => ⟪k, pullbackField X W v t q⟫_ℝ) ∘ labelPhaseScale ell h) z‖ ≤
        B * D ^ p * freq ^ (-5 / 4 : ℝ)) :
    ∃ Y : ℝ → Velocity,
      DeformationOn (childVelocity U X k W v) Y T (Γ * D ^ b * freq ^ (1 / 4 : ℝ)) := by
  let c := pullbackField X W v
  let F := scaledField ell h k c
  have hh₀ : 0 < h := hh ▸ Real.rpow_pos_of_pos (zero_lt_one.trans_le hfreq) _
  have h₀ : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  let m : ℝ := B * D ^ p * freq ^ (-5 / 4 : ℝ)
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  let M : ℝ≥0 := ⟨m, hm⟩
  have hf (t : ℝ) (ht : t ∈ Icc 0 T) : Differentiable ℝ (c t ∘ labelPhaseScale ell h) := by
    apply differentiableOn_univ.mp
    exact (hc.comp (contDiff_const.prodMk (labelPhaseScale ell h).contDiff).contDiffOn
      (fun _ _ => mem_prod.mpr ⟨ht, mem_univ _⟩)).differentiableOn (by simp)
  have hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Icc 0 T ×ˢ (univ : Set PhaseState)) := by
    let L : Vec3 →L[ℝ] PhaseState :=
      (ell⁻¹ • ContinuousLinearMap.id ℝ Vec3).prod (h⁻¹ • innerSL ℝ k)
    have hc' : ContDiffOn ℝ ∞ (fun z : ℝ × PhaseState =>
        c z.1 (labelPhaseScale ell h z.2)) (Icc 0 T ×ˢ univ) :=
      hc.comp (contDiff_fst.prodMk ((labelPhaseScale ell h).contDiff.comp contDiff_snd)).contDiffOn
        (fun z hz => mem_prod.mpr ⟨(mem_prod.mp hz).1, mem_univ _⟩)
    exact L.contDiff.comp_contDiffOn hc'
  -- the gradient of the lifted field in the scaled coordinates is at most `1/2`
  have hgrad (t : ℝ) (ht : t ∈ Icc 0 T) (z : PhaseState) :
      ‖fderiv ℝ (F t) z‖ ≤ (1 / 2 : ℝ≥0) := by
    have hC := (hf t ht z).hasFDerivAt
    have hP := ((innerSL ℝ k).differentiable.comp (hf t ht) z).hasFDerivAt
    have hscale := norm_fderiv_scaledField_le hell hh₀ hC hP (hLabel t ht z) (hPhase t ht z)
    have hp : a + p ≤ b := by omega
    have hGamma : 2 * B ≤ (1 / 2 : ℝ) * Γ := by linarith
    have hupper := child_flow_scaled_gradient_le hD hfreq hellSize hh hm hm
      (le_refl m) (le_refl m)
    have hhalf := child_flow_scaled_gradient_small hD hfreq (by positivity : 0 ≤ 2 * B)
      (by norm_num : 0 ≤ (1 / 2 : ℝ)) hp hGamma hsmall (hscale.trans hupper)
    exact_mod_cast hhalf
  -- its label component, unscaled, has gradient at most `m`
  have hproj (t : ℝ) (ht : t ∈ Icc 0 T) (z : PhaseState) :
      ‖fderiv ℝ (labelProjection ell ∘ F t) z‖ ≤ M := by
    rw [(hasFDerivAt_labelProjection_scaledField (k := k) hell.ne'
      (hf t ht z).hasFDerivAt).fderiv]
    exact hLabel t ht z
  have htime : ((1 / 2 : ℝ≥0) : ℝ) * (T - 0) ≤ 1 / 2 := by
    push_cast
    linarith
  -- the lifted flow `Φ`: Jacobian at most `2`, label displacement with gradient at most `2 m`
  obtain ⟨Φ, hinit, htraj, hrestart, hdiff, hnorm⟩ :=
    exists_scaledFlow_with_deformation_bounds (labelProjection ell) hF hMagnitude hgrad hproj htime
  -- its restriction `A` to the invariant graph is the flow of `c` in the labels
  let A := labelTransition ell h k Φ
  have hA : IsLabelFlowOn (graphField k c) A (Icc 0 T) :=
    isLabelFlowOn_labelTransition hell.ne' hh₀.ne' hinit htraj
  obtain ⟨K, hK⟩ := exists_lipschitzWith_of_contDiffOn_periodic hT (hU.of_le (by norm_num)) hper
  -- conjugating with the parent flow gives the flow `Y` of the new velocity
  let Y := physicalTransition X A
  have hY : IsLabelFlowOn (childVelocity U X k W v) Y (Icc 0 T) :=
    isLabelFlowOn_physicalTransition hT hX hU hper hK hA
  -- the Jacobian of `A` differs from the identity by the slope of the graph times `2 m`
  have hAnorm {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (x : Vec3) :
      DifferentiableAt ℝ (A s t) x ∧
      ‖fderiv ℝ (A s t) x‖ ≤ 1 + (ell⁻¹ + ‖k‖ * h⁻¹) * (2 * m) := by
    let z := labelPhaseSlope ell h k x
    have hd := (((labelProjection ell).differentiable.comp (hdiff s hs t ht)).sub
      (labelProjection ell).differentiable z).hasFDerivAt
    have hdt : |t - s| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [hs.1, ht.2]⟩
    have hdnorm := (hnorm s hs t ht z).2.trans
      (mul_le_of_le_one_right (by positivity : 0 ≤ 2 * (M : ℝ)) hdt)
    obtain ⟨hderiv, hbound⟩ := norm_fderiv_labelTransition_le hell hh₀ hd hdnorm
    exact ⟨hderiv.differentiableAt, hbound⟩
  have hgraph {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (x : Vec3) :
      labelPhaseSlope ell h k (A s t x) = Φ s t (labelPhaseSlope ell h k x) := by
    have hzero := phaseDefect_transition hell.ne' hh₀.ne' hinit htraj
      hs ht (labelPhaseSlope ell h k x)
    rw [defect_scaledGraph hell.ne' hh₀.ne'] at hzero
    exact scaledGraph_labelProjection_of_defect_eq_zero hell.ne' hh₀.ne' hzero
  -- `A(0, t)` and `A(t, 0)` are inverse to each other, since `Φ` stays on the graph
  have hAi {t : ℝ} (ht : t ∈ Icc 0 T) :
      Function.LeftInverse (A t 0) (A 0 t) ∧ Function.RightInverse (A t 0) (A 0 t) := by
    constructor
    · intro x
      change labelProjection ell (Φ t 0 (labelPhaseSlope ell h k (A 0 t x))) = x
      rw [hgraph h₀ ht x, hrestart 0 h₀ t ht 0 h₀, hinit 0 h₀,
        labelProjection_scaledGraph hell.ne']
    · intro x
      change labelProjection ell (Φ 0 t (labelPhaseSlope ell h k (A t 0 x))) = x
      rw [hgraph ht h₀ x, hrestart t ht 0 h₀ t ht, hinit t ht,
        labelProjection_scaledGraph hell.ne']
  have hCLip (t : ℝ) (ht : t ∈ Icc 0 T) :
      LipschitzWith (M * ‖labelPhaseSlope ell h k‖₊) (graphField k c t) := by
    have hprojEq : (labelProjection ell ∘ F t) = c t ∘ labelPhaseScale ell h := by
      funext z
      simp [F, scaledField, labelProjection, Function.comp_apply, smul_smul, mul_inv_cancel₀ hell.ne']
    have hpl : LipschitzWith M (labelProjection ell ∘ F t) :=
      lipschitzWith_of_nnNorm_fderiv_le (hprojEq.symm ▸ hf t ht)
        (fun z => by exact_mod_cast hproj t ht z)
    have hfield : (labelProjection ell ∘ F t) ∘ labelPhaseSlope ell h k = graphField k c t := by
      funext x
      change labelProjection ell (F t (labelPhaseSlope ell h k x)) = graphField k c t x
      rw [show F = scaledField ell h k c from rfl,
        labelProjection_scaledField hell.ne' (defect_scaledGraph hell.ne' hh₀.ne' k x),
        labelProjection_scaledGraph hell.ne']
    rw [← hfield]
    exact hpl.comp (labelPhaseSlope ell h k).lipschitzWith
  -- `Y` commutes with the lattice translations
  have hYper (s : ℝ) (hs : s ∈ Icc 0 T) (t : ℝ) (ht : t ∈ Icc 0 T)
      (n : Fin 3 → ℤ) (x : Vec3) :
      Y s t (x + latticeVector n) = Y s t x + latticeVector n := by
    change X 0 t (A s t (X s 0 (x + latticeVector n))) = _
    rw [hX.add_latticeVector hK hper hs h₀, hA.add_latticeVector hCLip hCper hs ht,
      hX.add_latticeVector hK hper h₀ ht]
    rfl
  refine ⟨Y, ⟨hY, hYper, fun t ht => ?_⟩⟩
  have hP := hX.inverse hK h₀ ht
  have hAi' := hAi ht
  have hYinv : Function.LeftInverse (Y t 0) (Y 0 t) ∧
      Function.RightInverse (Y t 0) (Y 0 t) := by
    constructor
    · intro x
      change physicalTransition X A t 0 (physicalTransition X A 0 t x) = x
      rw [physicalTransition_to_zero hX h₀, physicalTransition_from_zero hX h₀, hP.1, hAi'.1]
    · intro x
      change physicalTransition X A 0 t (physicalTransition X A t 0 x) = x
      rw [physicalTransition_from_zero hX h₀, physicalTransition_to_zero hX h₀, hAi'.2, hP.2]
  -- the scalar estimate: `D (1 + (ℓ⁻¹ + |k|/h) 2 m) ≤ Γ D^b freq^{1/4}`
  have hfinal := child_flow_deformation_scale_le hD hfreq (show 0 ≤ 2 * B by positivity)
    (show 0 ≤ 2 * m by positivity) hellSize hh hk
    (show 2 * m ≤ (2 * B) * D ^ p * freq ^ (-5 / 4 : ℝ) from le_of_eq (by
      dsimp only [m]
      ring))
    hb (show 1 + 2 * (2 * B) ≤ Γ by linarith)
  obtain ⟨hYf, hYr⟩ := physicalTransition_fderiv_bounds hX h₀
    (fun x => ⟨hX.differentiableAt_transition hT hU hper h₀ ht x, (hParent t ht x).1⟩)
    (fun x => ⟨hX.differentiableAt_transition hT hU hper ht h₀ x, (hParent t ht x).2⟩)
    (hAnorm h₀ ht) (hAnorm ht h₀)
  exact ⟨hYinv, fun x => ⟨(hYf x).1, (hYf x).2.trans hfinal⟩,
    fun x => ⟨(hYr x).1, (hYr x).2.trans hfinal⟩⟩


/-- The physical child deformation from the oscillatory and mean bounds on the
pulled-back profile. The twisted Piola identity supplies the slope divergence
used to estimate the scalar phase speed.

Statement: let `U` be periodic, divergence free and of class `C²` on `[0, T]`, `0 < T ≤ 1`, with
flow `X` of class `C²` in the label and `|D X(0, t)|, |D X(t, 0)| ≤ D`. Let `W(t, ·, ·)` be smooth,
of period one in the phase, invariant under `(a, s) ↦ (a + n, s + k·n)` and of total divergence
zero, let `v` be periodic, differentiable and divergence free, and let the pulled-back field `c`
be smooth on the slab `[0, T] × ℝ³ × ℝ`. Let `D, freq ≥ 1`,
`ℓ⁻¹ ≤ D^a`, `h = freq^{-1/2}`, `|k| ≤ D freq`, `b ≥ 2 max(a,1) + p + 1`, `1 + 40 B ≤ Γ` and
`Γ D^b freq^{-1/12} ≤ 1`. If, in the scaled coordinates, the oscillatory part of the pulled-back
field `c` is at most `B D^p freq^{-5/4}` through order two and its phase mean is at most
`B D^p freq^{-5/2}` through order one, then `U + W♮ + v` has a flow `Y` with
`DeformationOn (U + W♮ + v) Y T (Γ D^b freq^{1/4})`.

This is Lemma 5.10 of the paper, with `C_step = Γ D^b` and the smallness condition (5.43). The
induction uses it to give the next parent its deformation bound. The proof turns the divergence
identity into `(∇_a + k ∂ₛ)·c = 0`, so that the oscillatory part of `k·c` is a phase primitive of
a label divergence, bounds `c` and `k·c` through order one, and applies
`exists_childFlow_of_scaled_bounds`. -/
theorem exists_childFlow_of_profile_jet_bounds
    {U v : Velocity} {X : ℝ → Velocity} {W : ℝ → Vec3 → ℝ → Vec3}
    {T D freq ell h B Γ : ℝ} {a p b : ℕ} {k : Vec3}
    (hT : 0 < T) (hT₁ : T ≤ 1)
    (hX : IsLabelFlowOn U X (Icc 0 T))
    (hU : ContDiffOn ℝ 2 (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hper : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (U t))
    (hUdiv : ∀ t ∈ Icc 0 T, ∀ x, divergence (U t) x = 0)
    (hX₂ : ∀ t ∈ Icc 0 T, ∀ x, ContDiffAt ℝ 2 (X 0 t) x)
    (hParent : ∀ t ∈ Icc 0 T, ∀ x : Vec3,
      ‖fderiv ℝ (X 0 t) x‖ ≤ D ∧ ‖fderiv ℝ (X t 0) x‖ ≤ D)
    (hD : 1 ≤ D) (hfreq : 1 ≤ freq) (hell : 0 < ell) (hB : 0 ≤ B)
    (hellSize : ell⁻¹ ≤ D ^ a) (hh : h = freq ^ (-1 / 2 : ℝ))
    (hk : ‖k‖ ≤ D * freq)
    (hb : max a 1 + (max a 1 + p) + 1 ≤ b) (hΓ : 1 + 40 * B ≤ Γ)
    (hsmall : Γ * D ^ b * freq ^ (-1 / 12 : ℝ) ≤ 1)
    (hc : ContDiffOn ℝ ∞ (Function.uncurry (pullbackField X W v))
      (Icc 0 T ×ˢ (univ : Set PhaseState)))
    (hW : ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (Function.uncurry (W t)))
    (hWp : ∀ t ∈ Icc 0 T, ∀ x, Function.Periodic (W t x) 1)
    (hWskew : ∀ t ∈ Icc 0 T, ∀ (n : Fin 3 → ℤ) x s,
      W t (x + latticeVector n) (s + ⟪k, latticeVector n⟫_ℝ) = W t x s)
    (hWdiv : ∀ t ∈ Icc 0 T, ∀ x s,
      divergence (fun y => W t (X t 0 y) s) (X 0 t x) +
        ⟪(fderiv ℝ (X t 0) (X 0 t x)).adjoint k, deriv (W t x) s⟫_ℝ = 0)
    (hvper : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (v t))
    (hvdiv : ∀ t ∈ Icc 0 T, ∀ x, DifferentiableAt ℝ (v t) x ∧ divergence (v t) x = 0)
    (hosc : ∀ t ∈ Icc 0 T,
      PhaseJetBound 2 (B * D ^ p * freq ^ (-5 / 4 : ℝ))
        (scaledPhaseProfile ell h (fun x => phaseOscillation (fun s => pullbackField X W v t (x, s)))))
    (hmean : ∀ t ∈ Icc 0 T,
      PhaseJetBound 1 (B * D ^ p * freq ^ (-5 / 2 : ℝ))
        (scaledPhaseProfile ell h (fun x _ => phaseMean (fun s => pullbackField X W v t (x, s))))) :
    ∃ Y : ℝ → Velocity,
      DeformationOn (childVelocity U X k W v) Y T (Γ * D ^ b * freq ^ (1 / 4 : ℝ)) := by
  let c (t : ℝ) := pullbackField X W v t
  let osc : ℝ := B * D ^ p * freq ^ (-5 / 4 : ℝ)
  let avg : ℝ := B * D ^ p * freq ^ (-5 / 2 : ℝ)
  let M : ℝ := 10 * B * D ^ (max a 1 + p) * freq ^ (-5 / 4 : ℝ)
  have hh₀ : 0 < h := hh ▸ Real.rpow_pos_of_pos (zero_lt_one.trans_le hfreq) _
  have h₀ : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  obtain ⟨K, hK⟩ := exists_lipschitzWith_of_contDiffOn_periodic hT (hU.of_le (by norm_num)) hper
  obtain ⟨hRate, hPhaseRate⟩ := child_flow_pullback_profile_scales_le hD hfreq hell hB
    hellSize hh hk (p := p)
  have hc' (t : ℝ) (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (c t) := by
    apply contDiffOn_univ.mp
    exact hc.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => mem_prod.mpr ⟨ht, mem_univ _⟩)
  -- the Piola identity: `(∇_a + k ∂ₛ)·c = 0`, since `v` is divergence free
  have hdiv (t : ℝ) (ht : t ∈ Icc 0 T) (x : Vec3) (s : ℝ) :
      divergence (fun y => c t (y, s)) x + ⟪k, deriv (fun q => c t (x, q)) s⟫_ℝ = 0 := by
    have hs : DifferentiableAt ℝ (W t x) s :=
      ((hW t ht).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) s
    have hwLabel : DifferentiableAt ℝ (fun y => W t y s) (X t 0 (X 0 t x)) :=
      ((hW t ht).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _
    have hwPhysical := hwLabel.comp (X 0 t x)
      (hX.differentiableAt_transition hT hU hper ht h₀ _)
    have hsum : divergence (fun y => W t (X t 0 y) s + v t y) (X 0 t x) =
        divergence (fun y => W t (X t 0 y) s) (X 0 t x) := by
      have hdv := (hvdiv t ht (X 0 t x)).1.hasFDerivAt
      have hdW := hwPhysical.hasFDerivAt
      have hsumW : fderiv ℝ (fun y => W t (X t 0 y) s + v t y) (X 0 t x) =
          fderiv ℝ (fun y => W t (X t 0 y) s) (X 0 t x) + fderiv ℝ (v t) (X 0 t x) := by
        simpa only [Function.comp_def, Pi.add_def] using (hdW.add hdv).fderiv
      rw [divergence_eq_trace_fderiv, hsumW, ContinuousLinearMap.toLinearMap_add, map_add,
        ← divergence_eq_trace_fderiv, ← divergence_eq_trace_fderiv, (hvdiv t ht _).2, add_zero]
    refine slope_divergence_pullbackField hT ht hX hU hper hK hUdiv (hX₂ t ht x)
      ((hc' t ht).differentiable (by simp) (x, s)) hs ?_
    rw [hsum]
    exact hWdiv t ht x s
  -- the scaled gradient of the phase velocity `k·c`: no factor `|k|` on the oscillatory part
  have hphase (t : ℝ) (ht : t ∈ Icc 0 T) (z : PhaseState) :
      ‖fderiv ℝ ((fun q => ⟪k, c t q⟫_ℝ) ∘ labelPhaseScale ell h) z‖ ≤ M := by
    let c' (x : Vec3) (s : ℝ) := c t (x, s)
    have hper' (x : Vec3) : Function.Periodic (c' x) 1 := by
      intro s
      simp only [c', c, pullbackField, hWp t ht x s]
    have hd := phaseJetBound_scaled_longitudinal_of_slope_divergence hell hh₀
      (c := c') (hc' t ht) hper' k (hdiv t ht) (hosc t ht) (hmean t ht) 1 le_rfl z
    rw [norm_iteratedFDeriv_one] at hd
    exact hd.trans hPhaseRate
  -- the value and the scaled gradient of `c`, as oscillatory part plus phase mean
  have hcBound (t : ℝ) (ht : t ∈ Icc 0 T) (z : PhaseState) :
      ‖c t (labelPhaseScale ell h z)‖ ≤ M ∧
      ‖fderiv ℝ (c t ∘ labelPhaseScale ell h) z‖ ≤ M := by
    let c' (x : Vec3) (s : ℝ) := c t (x, s)
    let O := scaledPhaseProfile ell h (fun x => phaseOscillation (c' x))
    let A := scaledPhaseProfile ell h (fun x _ => phaseMean (c' x))
    have hSmoothA : ContDiff ℝ ∞ (Function.uncurry (fun x (_ : ℝ) => phaseMean (c' x))) :=
      (contDiff_and_iteratedFDeriv_phaseInterval (f := c') (hc' t ht) 0 1).1.comp contDiff_fst
    have hA : ContDiff ℝ ∞ A := hSmoothA.comp (labelPhaseScale ell h).contDiff
    have hO : ContDiff ℝ ∞ O := ((hc' t ht).sub hSmoothA).comp (labelPhaseScale ell h).contDiff
    have heq : c t ∘ labelPhaseScale ell h = O + A := by
      funext z
      change c t (labelPhaseScale ell h z) =
        (c t (labelPhaseScale ell h z) - phaseMean (c' (labelPhaseScale ell h z).1)) +
          phaseMean (c' (labelPhaseScale ell h z).1)
      rw [sub_add_cancel]
    have hOjet : PhaseJetBound 2 osc O := hosc t ht
    have hAjet : PhaseJetBound 1 avg A := hmean t ht
    constructor
    · change ‖(c t ∘ labelPhaseScale ell h) z‖ ≤ M
      rw [heq, Pi.add_apply]
      exact (norm_add_le _ _).trans ((add_le_add
        (by simpa only [norm_iteratedFDeriv_zero] using hOjet 0 (by decide) z)
        (by simpa only [norm_iteratedFDeriv_zero] using hAjet 0 (by decide) z)).trans hRate)
    · rw [heq, ((hO.differentiable (by simp) z).hasFDerivAt.add
        (hA.differentiable (by simp) z).hasFDerivAt).fderiv]
      exact (norm_add_le _ _).trans ((add_le_add
        (by simpa only [norm_iteratedFDeriv_one] using hOjet 1 (by decide) z)
        (by simpa only [norm_iteratedFDeriv_one] using hAjet 1 le_rfl z)).trans hRate)
  -- a bound for the lifted field, needed for the existence of its flow
  let C := Real.toNNReal (ell⁻¹ * M + h⁻¹ * (‖k‖ * M))
  have hvel (t : ℝ) (ht : t ∈ Icc 0 T) (z : PhaseState) :
      ‖scaledField ell h k c t z‖ ≤ C :=
    (norm_scaledField_le_of_label_value_bound hell hh₀ (hcBound t ht z).1).trans
      (Real.le_coe_toNNReal _)
  exact exists_childFlow_of_scaled_bounds hT hT₁ hX hU hper hParent hD hfreq hell
    (show 0 ≤ 10 * B by positivity) hellSize hh hk hb (by linarith) hsmall hc hvel
    (fun t ht => graphField_pullback_spatiallyPeriodic hX hK hper h₀ ht (hWskew t ht) (hvper t ht))
    (fun t ht z => (hcBound t ht z).2) hphase

end TorusEuler.ChildFlow
