/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/LabelFlowGeometry.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Flow.LabelVariational
public import Euler.Torus.Flow.Piola
public import Euler.Torus.Flow.TransportedPhase
public import Mathlib.Analysis.ODE.Gronwall

/-!
# The Jacobian of the label flow, the inverse label map and the wave vector

The Jacobian `F` in the label of the flow of a `C²` periodic velocity `U` solves `F' = ∇U ∘ F` along
each path, its inverse is the Jacobian of the reverse map, and `det F = 1` if `div U = 0`. For the
wave vector `κ = F⁻ᵀ k` of a fixed `k`, `TorusEuler.IsLabelFlowOn.hasDerivWithinAt_labelWaveVector`
gives `κ' = -(∇U)ᵀ κ`. The wave vector is the definition `TorusEuler.labelWaveVector`, which more
than fifty modules use, among them `Euler.Torus.Flow.CoframeDerivativeBounds` for the bounds of its
label derivatives.

## Motivation

What does the flow `X` of a smooth periodic velocity `U` do to a small increment of the label,
and to a phase that it transports? Subsection 3.1 of the paper works with the deformation `D_aX`
and its equation `∂ₜD_aX = M D_aX`, where `M = (D_xU) ∘ X`, with the Eulerian gradient
`κ = (D_aX)⁻ᵀ k_*` of the transported phase `k_* · a`, and with `κₜ = -Mᵀκ`. Section 4 uses that
the flow preserves volume. This module proves these facts for every flow of a `C²` periodic
velocity. They say that the wave vector of a localized wave obeys, along each particle path, the
first equation of (2.1) with the local gradient `M` in the place of `D`. This is what lets the
waves of Section 2 on `ℝ³` drive a wave on the torus.

## The idea

The Jacobian of the map `X s t`, which moves particles from the time `s` to the time `t`, is
the solution of the first variational equation. The map `X t s` inverts `X s t`, so by the
chain rule the two Jacobians are inverse to each other. Liouville's formula and
`tr ∇U = div U = 0` give the determinant one. The inverse label map `A(t, x) = X t s x` gives the
label at time `s` of the particle that is at `x` at time `t`. Differentiating
`X u s = X t s ∘ X u t` in `u` at `u = t`, where `u ↦ X u t x` has the derivative `-U(t, x)`,
gives the transport equation `∂ₜA + (∇A) U = 0`. The wave vector is the transpose of the inverse
Jacobian applied to a fixed vector `k`. It is the gradient of the transported phase
`x ↦ k · A(t, x)`, and differentiating the inverse of a solution of `F' = M F` in time gives
`κ' = -Mᵀκ`.

## Main results

* **all** `TorusEuler.IsLabelFlowOn.labelDerivative_evolves`: for every flow `X` on a time
  interval `[l, r]`, `l < r`, of a velocity `U` that is `C²` on `[l, r] × ℝ³` and periodic, and
  every `s ∈ [l, r]`: the Jacobian of `X s s` is the identity, and the Jacobian `F(t)` of `X s t`
  at a label `a` satisfies `F' = ∇U(t, X s t a) ∘ F` on `[l, r]`. The next items have the same
  hypotheses on `X` and `U`, times `s, t ∈ [l, r]`, and time derivatives taken within `[l, r]`.
* **all** `TorusEuler.IsLabelFlowOn.labelDerivative_inverse`: the Jacobian of `X s t` at `a` and
  the Jacobian of `X t s` at `X s t a` are inverse to each other.
* **all** `TorusEuler.IsLabelFlowOn.det_labelDerivative`: if `div U = 0` on the slab, the
  Jacobian of `X s t` has determinant one at every label.
* **all** `TorusEuler.IsLabelFlowOn.hasDerivWithinAt_inverseLabel`: at a fixed point `x`, the
  inverse label `A(t, x) = X t s x` satisfies `∂ₜA = -(∇A) U(t, x)`.
* **definition** `TorusEuler.labelWaveVector`: `labelWaveVector X s a k t` is the transpose of the
  Jacobian of `X t s` at `X s t a`, applied to `k`. For `s = 0` and `k = k_*` it is the wave
  vector `κ(t, a)` of the paper.
* **all** `TorusEuler.IsLabelFlowOn.hasGradientAt_labelPhase`: the transported phase
  `y ↦ k · X t s y` has the gradient `labelWaveVector X s a k t` at the point `X s t a`.
* **all** `TorusEuler.IsLabelFlowOn.hasDerivWithinAt_labelWaveVector`: the wave vector
  `κ(t) = labelWaveVector X s a k t` satisfies `κ' = -(∇U(t, X s t a))ᵀ κ`.

## Relations

The Jacobian is identified with the solution of the variational equation of
`TorusEuler.IsLabelFlowOn.exists_variationalSolution_of_contDiffOn_periodic`
(`Euler.Torus.Flow.LabelVariational`). The inverse and the restart of a flow are
`TorusEuler.IsLabelFlowOn.inverse` and `TorusEuler.IsLabelFlowOn.restart`
(`Euler.Torus.Flow.TorusLabelFlow`). The determinant uses `TorusEuler.det_flow_eq_one`
(`Euler.Torus.Flow.Determinant`) and `TorusEuler.divergence_eq_trace_fderiv`
(`Euler.Torus.Flow.Piola`). The two statements about the wave vector are
`TorusEuler.hasGradientAt_transportedPhase` and
`TorusEuler.hasDerivWithinAt_transportedWaveVector` (`Euler.Torus.Flow.TransportedPhase`) for the
inverse label map.

The definition `labelWaveVector` is the wave vector of every localized wave in the folders
`Amplification`, `Endpoint`, `Hierarchy`, `Launch`, `Induction`, `Paper` and `Terminal`. The
equation of the Jacobian and the inverse Jacobian are used for the bounds of the flow
(`Euler.Torus.Flow.HigherFlowBounds`, `Euler.Torus.Flow.CoframeDerivativeBounds`), for the seed
of a wave (`Euler.Torus.Amplification.LocalizedSeed`) and for the coefficients of a step
(`Euler.Torus.Hierarchy.ParentGeometry`). The determinant one enters the Piola identity for the
mean correction (`Euler.Torus.Hierarchy.PhysicalPiola`) and the flow of the next approximate
solution (`Euler.Torus.Hierarchy.ChildFlow`). The transport equation of the inverse label gives
the time derivative of the inverse label map in `Euler.Torus.Hierarchy.PhysicalGraph`, where
profiles are read along the flow.

## What stays open

The module proves no bound: the sizes of the Jacobians and of their label derivatives are the
subject of `Euler.Torus.Flow.CoframeDerivativeBounds` and `Euler.Torus.Flow.HigherVariations`.
That a flow exists is a hypothesis (`TorusEuler.IsLabelFlowOn`). The velocity is asked to be
`C²` in time and space together on a closed slab of positive length. No continuity of the
Jacobian in time and label together is stated here.
`TorusEuler.IsLabelFlowOn.labelJets_evolve` gives it for a smooth velocity.
-/

@[expose] public section

open Asymptotics ContinuousLinearMap Filter Set
open scoped InnerProductSpace NNReal Topology

namespace TorusEuler

variable {U : Velocity} {X : ℝ → Velocity} {l r s t : ℝ}

/-- Each transition map of a jointly (C^2) periodic field is differentiable in
the label. -/
theorem IsLabelFlowOn.differentiableAt_transition (hX : IsLabelFlowOn U X (Icc l r))
    (hlr : l < r) (hU : ContDiffOn ℝ 2 (Function.uncurry U) (Icc l r ×ˢ (univ : Set Vec3)))
    (hper : ∀ u ∈ Icc l r, SpatiallyPeriodic (U u)) (hs : s ∈ Icc l r) (ht : t ∈ Icc l r)
    (a : Vec3) : DifferentiableAt ℝ (X s t) a := by
  obtain ⟨F, _, _, hF⟩ := hX.exists_variationalSolution_of_contDiffOn_periodic hlr hU hper hs a
  exact (hF t ht).differentiableAt

/-- The variational equation for the actual spatial derivative of the label flow. Let `X` be a
flow on `[l, r]`, `l < r`, of a velocity `U` that is `C²` and periodic on `[l, r] × ℝ³`, and let
`s ∈ [l, r]`. Then at every label `a` the Jacobian of `X s s` is the identity, and for
`t ∈ [l, r]` the Jacobian of `X s t` at `a` has, within `[l, r]`, the time derivative
`∇U(t, X s t a)` composed with that Jacobian. This is the equation `∂ₜD_aX = M D_aX` of
Subsection 3.1 of the paper, with `M = (D_xU) ∘ X`. The determinant of the Jacobian, the
equation of the wave vector and all bounds for the derivatives of the flow rest on it. The
proof identifies the Jacobian with the solution of the variational equation of
`IsLabelFlowOn.exists_variationalSolution_of_contDiffOn_periodic`. -/
theorem IsLabelFlowOn.labelDerivative_evolves (hX : IsLabelFlowOn U X (Icc l r))
    (hlr : l < r) (hU : ContDiffOn ℝ 2 (Function.uncurry U) (Icc l r ×ˢ (univ : Set Vec3)))
    (hper : ∀ u ∈ Icc l r, SpatiallyPeriodic (U u)) (hs : s ∈ Icc l r) (a : Vec3) :
    fderiv ℝ (X s s) a = .id ℝ Vec3 ∧
      ∀ t ∈ Icc l r, HasDerivWithinAt (fun u => fderiv ℝ (X s u) a)
        ((fderiv ℝ (U t) (X s t a)).comp (fderiv ℝ (X s t) a)) (Icc l r) t := by
  obtain ⟨F, hFs, hF, hD⟩ := hX.exists_variationalSolution_of_contDiffOn_periodic hlr hU hper hs a
  have hEq (u : ℝ) (hu : u ∈ Icc l r) : fderiv ℝ (X s u) a = F u := (hD u hu).fderiv
  refine ⟨(hEq s hs).trans hFs, fun t ht => ?_⟩
  rw [hEq t ht]
  exact (hF t ht).congr_of_mem hEq ht

/-- The Jacobians of the forward and reverse transitions are inverse linear maps. Under the
hypotheses of `IsLabelFlowOn.labelDerivative_evolves`, for `s, t ∈ [l, r]` and every label `a`,
the Jacobian `F` of `X s t` at `a` and the Jacobian `G` of `X t s` at the point `X s t a` satisfy
`G ∘ F = id` and `F ∘ G = id`. So `G` is the inverse of `D_aX`, with which the paper writes the
Eulerian gradient `(D_aX)⁻ᵀ ∇_a` and the wave vector. The proof differentiates the two
identities `X t s ∘ X s t = id` and `X s t ∘ X t s = id` by the chain rule. -/
theorem IsLabelFlowOn.labelDerivative_inverse (hX : IsLabelFlowOn U X (Icc l r))
    (hlr : l < r) (hU : ContDiffOn ℝ 2 (Function.uncurry U) (Icc l r ×ˢ (univ : Set Vec3)))
    (hper : ∀ u ∈ Icc l r, SpatiallyPeriodic (U u)) (hs : s ∈ Icc l r) (ht : t ∈ Icc l r)
    (a : Vec3) :
    let F := fderiv ℝ (X s t) a
    let G := fderiv ℝ (X t s) (X s t a)
    G.comp F = .id ℝ Vec3 ∧ F.comp G = .id ℝ Vec3 := by
  dsimp only
  obtain ⟨K, hK⟩ := exists_lipschitzWith_of_contDiffOn_periodic hlr
    (hU.of_le (by norm_num)) hper
  obtain ⟨hLeft, hRight⟩ := hX.inverse hK hs ht
  have hF := (hX.differentiableAt_transition hlr hU hper hs ht a).hasFDerivAt
  have hG := (hX.differentiableAt_transition hlr hU hper ht hs (X s t a)).hasFDerivAt
  have hF' : HasFDerivAt (X s t) (fderiv ℝ (X s t) a) (X t s (X s t a)) := by
    rwa [hLeft a]
  have hGF := (hG.comp a hF).congr_of_eventuallyEq (Eventually.of_forall fun x => (hLeft x).symm)
  have hFG := (hF'.comp (X s t a) hG).congr_of_eventuallyEq
    (Eventually.of_forall fun x => (hRight x).symm)
  exact ⟨hGF.unique (hasFDerivAt_id a), hFG.unique (hasFDerivAt_id (X s t a))⟩

/-- The label Jacobian of the divergence-free parent flow has determinant one. Under the
hypotheses of `IsLabelFlowOn.labelDerivative_evolves`, if the divergence of `U u` vanishes
everywhere for all `u ∈ [l, r]`, then the Jacobian of `X s t` has determinant one at every label,
for all `s, t ∈ [l, r]`. So the flow preserves volume. The Piola identity, and with it the
divergence-free mean correction of Section 4 of the paper, need this. The proof is Liouville's
formula `det_flow_eq_one`, since the trace of `∇U` is the divergence. -/
theorem IsLabelFlowOn.det_labelDerivative (hX : IsLabelFlowOn U X (Icc l r))
    (hlr : l < r) (hU : ContDiffOn ℝ 2 (Function.uncurry U) (Icc l r ×ˢ (univ : Set Vec3)))
    (hper : ∀ u ∈ Icc l r, SpatiallyPeriodic (U u))
    (hdiv : ∀ u ∈ Icc l r, ∀ x, divergence (U u) x = 0)
    (hs : s ∈ Icc l r) (ht : t ∈ Icc l r) (a : Vec3) :
    LinearMap.det (fderiv ℝ (X s t) a).toLinearMap = 1 := by
  obtain ⟨h₀, hd⟩ := hX.labelDerivative_evolves hlr hU hper hs a
  refine det_flow_eq_one ordConnected_Icc hs hd (fun u hu => ?_) h₀ t ht
  rw [← divergence_eq_trace_fderiv]
  exact hdiv u hu _

private theorem norm_flow_displacement_le (hX : IsLabelFlowOn U X (Icc l r))
    {C : ℝ} (hC : ∀ u ∈ Icc l r, ∀ x, ‖U u x‖ ≤ C)
    (hs : s ∈ Icc l r) (ht : t ∈ Icc l r) (x : Vec3) :
    ‖X s t x - x‖ ≤ C * ‖t - s‖ := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (hX.trajectory s hs x)
    (fun u hu => hC u hu _) (convex_Icc l r) hs ht
  simpa only [hX.initial s hs x] using h

private theorem hasDerivWithinAt_reverse_at_start (hX : IsLabelFlowOn U X (Icc l r))
    {C : ℝ} (hC : ∀ u ∈ Icc l r, ∀ x, ‖U u x‖ ≤ C)
    {K : ℝ≥0} (hK : ∀ u ∈ Icc l r, LipschitzWith K (U u))
    (ht : t ∈ Icc l r) (x : Vec3)
    (hU : ContinuousWithinAt (fun u => U u x) (Icc l r) t) :
    HasDerivWithinAt (fun u => X u t x) (-(U t x)) (Icc l r) t := by
  rw [hasDerivWithinAt_iff_isLittleO, isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, htime⟩ := Metric.continuousWithinAt_iff.mp hU (c / 2) (half_pos hc)
  have hcont : Continuous (fun u : ℝ => (K : ℝ) * C * ‖u - t‖) := by fun_prop
  have hlim : Tendsto (fun u : ℝ => (K : ℝ) * C * ‖u - t‖) (𝓝[Icc l r] t) (𝓝 0) := by
    have h := (hcont.continuousAt (x := t)).tendsto
    rw [sub_self, norm_zero, mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ),
    hlim (Iio_mem_nhds (half_pos hc))] with u hu huδ hsmall
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC t ht x)
  have hsub : uIcc u t ⊆ Icc l r := uIcc_subset_Icc hu ht
  have hnear (q : ℝ) (hq : q ∈ uIcc u t) : ‖U q (X u q x) - U t x‖ ≤ c := by
    have hqδ := (Real.dist_right_le_of_mem_uIcc hq).trans_lt (Metric.mem_ball.mp huδ)
    have htime' : ‖U q x - U t x‖ < c / 2 := by
      simpa only [dist_eq_norm] using htime (hsub hq) hqδ
    have hspace : ‖U q (X u q x) - U q x‖ ≤ (K : ℝ) * ‖X u q x - x‖ := by
      simpa only [dist_eq_norm] using (hK q (hsub hq)).dist_le_mul (X u q x) x
    have hdist : ‖q - u‖ ≤ ‖u - t‖ := by
      simpa only [dist_eq_norm, norm_sub_rev u q] using Real.dist_left_le_of_mem_uIcc hq
    have hmove := norm_flow_displacement_le hX hC hu (hsub hq) x
    have hsmall' : (K : ℝ) * C * ‖u - t‖ < c / 2 := hsmall
    calc
      ‖U q (X u q x) - U t x‖ ≤ ‖U q (X u q x) - U q x‖ + ‖U q x - U t x‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (K : ℝ) * (C * ‖u - t‖) + c / 2 :=
        add_le_add (hspace.trans (mul_le_mul_of_nonneg_left
          (hmove.trans (mul_le_mul_of_nonneg_left hdist hC₀)) K.coe_nonneg)) htime'.le
      _ ≤ c := by rw [← mul_assoc]; linarith
  let Y (q : ℝ) := X u q x - (q - u) • U t x
  have hY (q : ℝ) (hq : q ∈ uIcc u t) :
      HasDerivWithinAt Y (U q (X u q x) - U t x) (uIcc u t) q := by
    have hlinear : HasDerivWithinAt (fun v : ℝ => (v - u) • U t x) (U t x) (uIcc u t) q := by
      simpa only [one_smul, id_eq] using
        ((hasDerivWithinAt_id q (uIcc u t)).sub_const u).smul_const (U t x)
    exact ((hX.trajectory u hu x q (hsub hq)).mono hsub).sub hlinear
  have hmean := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hY hnear (convex_uIcc u t)
    left_mem_uIcc right_mem_uIcc
  have hEq : X u t x - X t t x - (u - t) • -(U t x) = Y t - Y u := by
    simp only [Y, hX.initial u hu x, hX.initial t ht x, sub_self, zero_smul, sub_zero,
      smul_neg, ← neg_smul, neg_sub]
    abel
  rw [hEq]
  simpa only [norm_sub_rev t u] using hmean

/-- At a fixed Eulerian position, the time derivative of the inverse label is
minus its spatial derivative applied to the velocity. Under the hypotheses of
`IsLabelFlowOn.labelDerivative_evolves`, for `s, t ∈ [l, r]` and a point `x`, the map
`u ↦ X u s x` has at `t`, within `[l, r]`, the derivative minus the Jacobian of `X t s` at `x`
applied to `U t x`. In the notation `A(t, x) = X t s x` for the label at time `s` of the particle
that is at `x` at time `t`, this is the transport equation `∂ₜA + (∇A) U = 0`. It is the
hypothesis of the material chain rule `transportedProfile_chainRule`, by which a profile read
along the flow has the material derivative of (3.1). The proof writes `X u s = X t s ∘ X u t`
and uses that `u ↦ X u t x` has the derivative `-U t x` at `u = t`. -/
theorem IsLabelFlowOn.hasDerivWithinAt_inverseLabel (hX : IsLabelFlowOn U X (Icc l r))
    (hlr : l < r) (hU : ContDiffOn ℝ 2 (Function.uncurry U) (Icc l r ×ˢ (univ : Set Vec3)))
    (hper : ∀ u ∈ Icc l r, SpatiallyPeriodic (U u)) (hs : s ∈ Icc l r) (ht : t ∈ Icc l r)
    (x : Vec3) :
    HasDerivWithinAt (fun u => X u s x)
      (-((fderiv ℝ (X t s) x) (U t x))) (Icc l r) t := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_of_contDiffOn_periodic hlr
    (hU.of_le (by norm_num)) hper
  have hc : IsCompact (Icc l r ×ˢ centeredCell) := isCompact_Icc.prod isCompact_centeredCell
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn
    (hU.continuousOn.mono (prod_subset_prod_right (subset_univ _)))
  have hUbound (u : ℝ) (hu : u ∈ Icc l r) (y : Vec3) : ‖U u y‖ ≤ C := by
    obtain ⟨n, hn⟩ := exists_sub_latticeVector_mem_centeredCell y
    have h := hper u hu n (y - latticeVector n)
    rw [sub_add_cancel] at h
    rw [h]
    exact hC (u, y - latticeVector n) ⟨hu, hn⟩
  have hTime : ContinuousOn (fun u => U u x) (Icc l r) :=
    hU.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hu => ⟨hu, mem_univ _⟩)
  have hBack := hasDerivWithinAt_reverse_at_start hX hUbound hK ht x (hTime t ht)
  have hOuter : HasFDerivAt (X t s) (fderiv ℝ (X t s) x) (X t t x) := by
    rw [hX.initial t ht x]
    exact (hX.differentiableAt_transition hlr hU hper ht hs x).hasFDerivAt
  have hComp := hOuter.comp_hasDerivWithinAt t hBack
  have hActual := hComp.congr_of_mem (fun u hu => (hX.restart hK hu ht hs x).symm) ht
  simpa only [map_neg] using hActual

/-- The inverse-transpose image of the prescribed label covector along a trajectory:
`labelWaveVector X s a k t` is the adjoint of the Jacobian of `X t s` at the point `X s t a`,
applied to `k`. With `s = 0` and `k = k_*` this is the wave vector `κ(t, a) = (D_aX)⁻ᵀ k_*` of
Subsection 3.1 of the paper, the Eulerian gradient of the transported phase at the particle
with label `a`. Every localized wave of the construction has this wave vector. -/
noncomputable def labelWaveVector (X : ℝ → Velocity) (s : ℝ) (a k : Vec3) (t : ℝ) : Vec3 :=
  (fderiv ℝ (X t s) (X s t a)).adjoint k

/-- The phase composed with the reverse transition has the stated spatial gradient. Under the
hypotheses of `IsLabelFlowOn.labelDerivative_evolves`, for `s, t ∈ [l, r]`, the transported phase
`y ↦ ⟪k, X t s y⟫` has the gradient `labelWaveVector X s a k t` at the point `X s t a`. This
identifies the wave vector with the gradient `∇ₓθ` of the phase `θ(t, X(t, a)) = k_* · a` of the
paper. It is `hasGradientAt_transportedPhase` for the inverse label map. -/
theorem IsLabelFlowOn.hasGradientAt_labelPhase (hX : IsLabelFlowOn U X (Icc l r))
    (hlr : l < r) (hU : ContDiffOn ℝ 2 (Function.uncurry U) (Icc l r ×ˢ (univ : Set Vec3)))
    (hper : ∀ u ∈ Icc l r, SpatiallyPeriodic (U u)) (hs : s ∈ Icc l r) (ht : t ∈ Icc l r)
    (a k : Vec3) :
    HasGradientAt (fun y => ⟪k, X t s y⟫_ℝ) (labelWaveVector X s a k t) (X s t a) :=
  hasGradientAt_transportedPhase (A := fun u => X u s)
    (hX.differentiableAt_transition hlr hU hper ht hs (X s t a)).hasFDerivAt

/-- The gradient of the transported phase satisfies the covector equation along
the actual trajectory, including the time-slab endpoints. Under the hypotheses of
`IsLabelFlowOn.labelDerivative_evolves`, for `s, t ∈ [l, r]`, a label `a` and a vector `k`, the
wave vector `κ = labelWaveVector X s a k` has at `t`, within `[l, r]`, the derivative
`-(∇U(t, X s t a))ᵀ κ(t)`. This is `κₜ = -Mᵀκ` of Subsection 3.1 of the paper: along each
particle path the wave vector solves the first equation of (2.1) with the local velocity
gradient `M` in the place of `D`, so the theory of the affine waves applies to a localized
wave. The proof differentiates the inverse of the Jacobian, which solves `F' = M F`, by
`hasDerivWithinAt_transportedWaveVector`. -/
theorem IsLabelFlowOn.hasDerivWithinAt_labelWaveVector (hX : IsLabelFlowOn U X (Icc l r))
    (hlr : l < r) (hU : ContDiffOn ℝ 2 (Function.uncurry U) (Icc l r ×ˢ (univ : Set Vec3)))
    (hper : ∀ u ∈ Icc l r, SpatiallyPeriodic (U u)) (hs : s ∈ Icc l r) (ht : t ∈ Icc l r)
    (a k : Vec3) :
    HasDerivWithinAt (labelWaveVector X s a k)
      (-((fderiv ℝ (U t) (X s t a)).adjoint (labelWaveVector X s a k t))) (Icc l r) t := by
  classical
  let F (u : ℝ) := fderiv ℝ (X s u) a
  let G (u : ℝ) := fderiv ℝ (X u s) (X s u a)
  let E (u : ℝ) : Vec3 ≃L[ℝ] Vec3 :=
    if hu : u ∈ Icc l r then
      ContinuousLinearEquiv.ofContinuousLinearMap (F u) (G u) (hX.labelDerivative_inverse hlr hU hper hs hu a).2
        (hX.labelDerivative_inverse hlr hU hper hs hu a).1
    else ContinuousLinearEquiv.refl ℝ Vec3
  have hEF (u : ℝ) (hu : u ∈ Icc l r) : (E u).toContinuousLinearMap = F u := by
    simp only [E, dite_eq_left hu]
    rfl
  have hEG (u : ℝ) (hu : u ∈ Icc l r) : (E u).symm.toContinuousLinearMap = G u := by
    simp only [E, dite_eq_left hu]
    rfl
  have hE : HasDerivWithinAt (fun u => (E u).toContinuousLinearMap)
      ((fderiv ℝ (U t) (X s t a)).comp (E t).toContinuousLinearMap) (Icc l r) t := by
    rw [hEF t ht]
    exact ((hX.labelDerivative_evolves hlr hU hper hs a).2 t ht).congr_of_mem hEF ht
  have hκ := hasDerivWithinAt_transportedWaveVector (k := k) hE
  rw [hEG t ht] at hκ
  exact hκ.congr_of_mem (fun u hu => by rw [hEG u hu]; rfl) ht

end TorusEuler
