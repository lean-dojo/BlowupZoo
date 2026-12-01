/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TransportedPhase.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Statement
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import PDE.Analysis.Calculus.SpaceTime.TimeFirst

/-!
# Profiles read along the flow: the two chain rules (3.1)

A profile `f(t, a, s)` of time, label and phase is read in positions as
`f(t, A(t, x), k · A(t, x))`, with `A(t, x)` the label of the particle at `x`.
`TorusEuler.transportedProfile_chainRule` differentiates this reading: its gradient is `∂ₐf ∘ ∇A`
plus `∂ₛf` times `κ = (∇A)ᵀ k`, and if `∂ₜA + (∇A) u = 0`, its time derivative plus its gradient
applied to `u` is `∂ₜf`. The reading is `TorusEuler.transportedProfile`.
`Euler.Torus.Hierarchy.PhysicalHierarchyResidual` uses the two rules, and 29 modules use
`TorusEuler.contDiff_spatialSlice`, the smoothness in space at a fixed time.

## Motivation

How does one differentiate a wave whose phase and envelope are carried by a flow? In
Subsection 3.1 of the paper a profile is a function `f(t, a, s)` of time, label and an
independent phase `s`, and its reading in positions is `f♮(t, X(t, a)) = f(t, a, φ(a))` with the
phase `φ(a) = k_* · a`. The two chain rules (3.1), `∇ₓ f♮ = (d̃ f)♮` with `d̃ = d + κ ∂ₛ`, and
`(∂ₜ + U · ∇ₓ) f♮ = (fₜ)♮`, separate the derivatives that fall on the amplitude of a wave from
those that fall on its phase, which cost the frequency. The identities of the expansion of
Section 5, among them the residual identity (5.29) of Proposition 5.4, are computed with these
rules. This module defines the reading and proves the two rules on the lift `ℝ³` of the torus,
together with the equation `κₜ = -Mᵀκ` of the wave vector in its algebraic form.

## The idea

Let `A(t, x)` be the label of the particle that is at `x` at the time `t`. The reading is the
composition `f♮(t, x) = f(t, A(t, x), k · A(t, x))`, so the ordinary chain rule applies. In space
it gives the label derivative of `f` composed with `∇A`, plus `∂ₛf` times the gradient of the
phase `x ↦ k · A(t, x)`, which is `κ = (∇A)ᵀ k`. In time it gives `∂ₜf`, plus the label
derivative of `f` applied to `∂ₜA`, plus `∂ₛf` times `k · ∂ₜA`. If the labels are transported by
a velocity `u`, that is `∂ₜA + (∇A) u = 0`, the terms with `∂ₜA` cancel against the advection
`u · ∇ₓ f♮` and only `∂ₜf` remains: label and phase are constant along particle paths. For the
wave vector, if the Jacobian `F` of the flow solves `F' = M F`, then `(F⁻¹)' = -F⁻¹ M`, and
transposing gives `(F⁻ᵀ k)' = -Mᵀ F⁻ᵀ k`.

## Main results

* **definition** `TorusEuler.transportedProfile`: for a map `A` from positions to labels, a
  vector `k` and a profile `f`, the field `(t, x) ↦ f(t, A(t, x), k · A(t, x))`. For the inverse
  label map of a flow it is the reading `f♮` of the paper. The phase is a real number, not a
  class modulo one.
* **lemma** `TorusEuler.hasGradientAt_transportedPhase`: if `A(t, ·)` has the derivative `∇A` at
  `x`, the phase `y ↦ k · A(t, y)` has the gradient `(∇A)ᵀ k` at `x`.
* **lemma** `TorusEuler.hasFDerivAt_transportedProfile`: the first rule of (3.1) at a fixed
  time. If `A(t, ·)` is differentiable at `x` and `f(t, ·, ·)` at the corresponding label and
  phase, then `∇ₓ f♮` is the label derivative of `f` composed with `∇A`, plus `∂ₛf` times `κ`.
* **lemma** `TorusEuler.transportedProfile_chainRule`: both rules of (3.1) at a point `(t, x)`
  with `t` in a time set `I`. If `A` and `f` are differentiable in time and space together
  within the slab over `I`, and `∂ₜA + (∇A) u = 0` for a vector `u`, then the first rule holds
  and `∂ₜf♮ + (∇ₓ f♮) u = ∂ₜf`, with the time derivative taken within `I`.
* **lemma** `TorusEuler.hasDerivWithinAt_transportedWaveVector`: if `F(r)` are invertible linear
  maps of `ℝ³` and `F' = M F(t)` at `t` within `I`, then `κ(r) = F(r)⁻ᵀ k` has the derivative
  `-Mᵀ κ(t)` at `t` within `I`.
* **lemma** `TorusEuler.contDiff_spatialSlice`: if `(t, x) ↦ f t x` is of class `Cⁿ` on `I × X` for
  a set `I` of times and a normed space `X`, then `f t` is of class `Cⁿ` on `X` for every `t ∈ I`.
* **lemma** `TorusEuler.contDiffOn_timeSlice`: under the same hypothesis, `t ↦ f t x` is of class
  `Cⁿ` on `I` for every point `x`.
* **lemma** `TorusEuler.hasFDerivAt_spatialSlice`: if `V` is differentiable on `I × X`, then at each
  `t ∈ I` the derivative of `V(t, ·)` at `x` is the derivative of `V` within `I × X` at `(t, x)`,
  applied to the directions of `X`.

## Relations

The module uses only Mathlib, the types of `Euler.Torus.Statement` and, for the proofs of the last
three lemmas, PDEAtlas' module on sections of a field of time and space,
`PDE.Analysis.Calculus.SpaceTime.TimeFirst`, imported privately: `contDiff_spatialSlice` is its
`ContDiffOn.contDiff_prodMk_right` for a field written as a function of two arguments,
`contDiffOn_timeSlice` is its `ContDiffOn.contDiffOn_prodMk_left`, and
`hasFDerivAt_spatialSlice` is its `DifferentiableWithinAt.hasFDerivAt_prodMk_right` on the whole
space. The three are stated here, in the lowest module that has the flows, so that every module of
the library that slices a field can use them. `contDiffOn_timeSlice` replaces four copies
(`Paper/PhysicalMeanStatements.lean`, `Terminal/LeadingTime.lean`, `Terminal/MixedDerivatives.lean`,
`Terminal/TimeVelocityCutoff.lean`) and `hasFDerivAt_spatialSlice` three
(`Flow/HigherVariations.lean`, `Flow/LabelVariational.lean`, `Terminal/MixedDerivatives.lean`).
`contDiff_spatialSlice` replaces sixteen statements of its fact, for particular sets of times or
spaces, in fifteen modules of the folders `Endpoint`, `Flow`, `Fourier`, `Hierarchy`, `Induction`,
`Limit`, `Paper` and `Terminal`; `Paper/GenericSwitchWeighted.lean` keeps one as a line from it.
One more, for a field written as a function of a pair, was PDEAtlas' lemma itself; the modules
`Endpoint/PhysicalMeanEstimate.lean` and `Terminal/MeanParentInverseCaps.lean` call that lemma.
`TorusEuler.IsLabelFlowOn.hasGradientAt_labelPhase` and
`TorusEuler.IsLabelFlowOn.hasDerivWithinAt_labelWaveVector`
(`Euler.Torus.Flow.LabelFlowGeometry`) are the statements on the phase and on the wave vector
for the flow of a velocity. `TorusEuler.momentumResidual_transportedHierarchy`
(`Euler.Torus.Hierarchy.PhysicalHierarchyResidual`) computes the Euler residual of a parent plus
a transported profile with the two chain rules. `TorusEuler.localizedTransportedProfile`
(`Euler.Torus.Flow.WaveDivergence`) is the periodic form of the reading, and the estimates for
readings, Lemma 5.7 of the paper, are in `Euler.Torus.Hierarchy.GraphNorms`.

## What stays open

The differentiability of the label map `A` and its transport equation are hypotheses. For the
inverse label map of a flow they are `TorusEuler.IsLabelFlowOn.differentiableAt_transition` and
`TorusEuler.IsLabelFlowOn.hasDerivWithinAt_inverseLabel`. The rules are stated at one point,
and no norm is estimated here. Since the phase is real, the reading of a profile is periodic in
`x` only after a periodic extension from the label cell (`Euler.Torus.Flow.WaveDivergence`) or
for profiles with the matching invariance in label and phase
(`Euler.Torus.Hierarchy.TwistedProfiles`).
-/

@[expose] public section

open ContinuousLinearMap Filter Set
open scoped InnerProductSpace Topology

namespace TorusEuler

variable {E : Type*}

/-- Evaluate a profile at the inverse label and the transported real phase:
`transportedProfile A k f t x = f t (A t x) ⟪k, A t x⟫`. For the inverse label map `A` of a flow
this is the reading `f♮` in positions of a profile `f(t, a, s)` of Subsection 3.1 of the paper,
with the phase `φ(a) = k · a`. The phase is a real number, not a class modulo one. The fields of
the expansion of Section 5 are profiles read in this way. -/
noncomputable def transportedProfile (A : Velocity) (k : Vec3) (f : ℝ → Vec3 → ℝ → E)
    (t : ℝ) (x : Vec3) : E :=
  f t (A t x) ⟪k, A t x⟫_ℝ

/-- At the position `X t a` of a particle with the label `a`, that is when `A t (X t a) = a`,
the reading of a profile `f` is `f t a ⟪k, a⟫`. This is the defining relation
`f♮(t, X(t, a)) = f(t, a, φ(a))` of the paper. -/
theorem transportedProfile_on_trajectory {A X : Velocity} {t : ℝ} {a : Vec3}
    (k : Vec3) (f : ℝ → Vec3 → ℝ → E) (h : A t (X t a) = a) :
    transportedProfile A k f t (X t a) = f t a ⟪k, a⟫_ℝ := by
  simp only [transportedProfile, h]

/-- The transported phase gradient is the transpose of the inverse label derivative applied
to the initial wave vector. If `A t` has the derivative `Ax` at `x`, then the phase
`y ↦ ⟪k, A t y⟫` has the gradient `Ax.adjoint k` at `x`. This is the identity `κ = ∇ₓθ` of the
paper for the wave vector, and `IsLabelFlowOn.hasGradientAt_labelPhase` is the case of the flow
of a velocity. The phase is the composition of `A t` with the linear functional `⟪k, ·⟫`. -/
theorem hasGradientAt_transportedPhase {A : Velocity} {t : ℝ} {x k : Vec3}
    {Ax : Vec3 →L[ℝ] Vec3} (hA : HasFDerivAt (A t) Ax x) :
    HasGradientAt (fun y => ⟪k, A t y⟫_ℝ) (Ax.adjoint k) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  change HasFDerivAt _ (innerSL ℝ (Ax.adjoint k)) x
  rw [← innerSL_apply_comp]
  exact (innerSL ℝ k).hasFDerivAt.comp x hA

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The spatial chain rule in (3.1) at fixed time. The first term differentiates in
the label and the second differentiates in the phase. Precisely, if `A t` has the derivative
`Ax` at `x`, and `(a, s) ↦ f t a s` has at the point `(A t x, ⟪k, A t x⟫)` the partial
derivatives `fa` in the label and `fs` in the phase, then the reading
`transportedProfile A k f t` has at `x` the derivative `v ↦ fa (Ax v) + ⟪Ax.adjoint k, v⟫ • fs`.
In the notation of the paper this is `∇ₓ f♮ = (d f)♮ + κ ⊗ (∂ₛf)♮`, and the second term carries
the large factor `|κ|`. The gradient of a wave at the origin and the residual of the expansion
are computed with this rule. It is the chain rule for the composition of `f t` with the map
`y ↦ (A t y, ⟪k, A t y⟫)`. -/
theorem hasFDerivAt_transportedProfile {t : ℝ} {x k : Vec3}
    {A : Velocity} {f : ℝ → Vec3 → ℝ → E} {Ax : Vec3 →L[ℝ] Vec3}
    {fs : E} {fa : Vec3 →L[ℝ] E}
    (hA : HasFDerivAt (A t) Ax x)
    (hf : HasFDerivAt (fun p : Vec3 × ℝ => f t p.1 p.2)
      (fa.coprod (toSpanSingleton ℝ fs)) (A t x, ⟪k, A t x⟫_ℝ)) :
    HasFDerivAt (transportedProfile A k f t)
      (fa.comp Ax + (innerSL ℝ (Ax.adjoint k)).smulRight fs) x := by
  have hphase := (hasGradientAt_transportedPhase hA (k := k)).hasFDerivAt
  have h := hf.comp x (hA.prodMk hphase)
  have hsplit : (fa.coprod (toSpanSingleton ℝ fs)).comp
      (Ax.prod (innerSL ℝ (Ax.adjoint k))) =
      fa.comp Ax + (innerSL ℝ (Ax.adjoint k)).smulRight fs := by
    ext v
    simp
  exact hsplit ▸ h

/-- Joint derivative of the graph evaluation on a time slab. -/
theorem hasFDerivWithinAt_transportedProfile {I : Set ℝ} {t : ℝ} {x k : Vec3}
    {A : Velocity} {f : ℝ → Vec3 → ℝ → E} {dA : (ℝ × Vec3) →L[ℝ] Vec3}
    {df : (ℝ × Vec3 × ℝ) →L[ℝ] E}
    (hA : HasFDerivWithinAt (Function.uncurry A) dA (I ×ˢ univ) (t, x))
    (hf : HasFDerivWithinAt (fun p : ℝ × Vec3 × ℝ => f p.1 p.2.1 p.2.2)
      df (I ×ˢ univ) (t, A t x, ⟪k, A t x⟫_ℝ)) :
    HasFDerivWithinAt (Function.uncurry (transportedProfile A k f))
      (df.comp ((fst ℝ ℝ Vec3).prod (dA.prod ((innerSL ℝ k).comp dA))))
      (I ×ˢ univ) (t, x) := by
  have hphase := (innerSL ℝ k).hasFDerivAt.comp_hasFDerivWithinAt (t, x) hA
  have hgraph := hasFDerivWithinAt_fst.prodMk (hA.prodMk hphase)
  exact hf.comp (t, x) hgraph (fun p hp => mem_prod.mpr ⟨hp.1, mem_univ _⟩)

/-- The spatial and material chain rules of (3.1). `At + Ax u = 0` is the inverse
label transport equation. The time derivative is taken within the time interval. Precisely,
let `t` be a point of a time set `I` at which derivatives within `I` are unique. Let `A` have
at `(t, x)`, within `I × ℝ³`, a derivative with the time part `At` and the space part `Ax`, and
let `f` have at `(t, A t x, ⟪k, A t x⟫)`, within the slab over `I`, the partial derivatives
`ft`, `fa` and `fs` in time, label and phase. If `At + Ax u = 0` for a vector `u`, then the
reading `transportedProfile A k f` has at `x` the spatial derivative of
`hasFDerivAt_transportedProfile`, and its time derivative within `I` plus its spatial derivative
applied to `u` equals `ft`. With `u` the velocity at `(t, x)` this is
`(∂ₜ + U · ∇ₓ) f♮ = (fₜ)♮`: along the flow the material derivative of a reading is the reading
of the time derivative. `momentumResidual_transportedHierarchy` computes the Euler residual of
the expansion with it. In the proof the chain rule gives the time derivative
`ft + fa At + ⟪k, At⟫ • fs`, and the transport equation cancels the last two terms against the
advection. -/
theorem transportedProfile_chainRule {I : Set ℝ} {t : ℝ} {x k u At : Vec3}
    {A : Velocity} {f : ℝ → Vec3 → ℝ → E} {Ax : Vec3 →L[ℝ] Vec3}
    {ft fs : E} {fa : Vec3 →L[ℝ] E}
    (ht : t ∈ I) (hI : UniqueDiffWithinAt ℝ I t)
    (hA : HasFDerivWithinAt (Function.uncurry A) ((toSpanSingleton ℝ At).coprod Ax)
      (I ×ˢ univ) (t, x))
    (hf : HasFDerivWithinAt (fun p : ℝ × Vec3 × ℝ => f p.1 p.2.1 p.2.2)
      ((toSpanSingleton ℝ ft).coprod (fa.coprod (toSpanSingleton ℝ fs)))
      (I ×ˢ univ) (t, A t x, ⟪k, A t x⟫_ℝ))
    (htransport : At + Ax u = 0) :
    HasFDerivAt (transportedProfile A k f t)
      (fa.comp Ax + (innerSL ℝ (Ax.adjoint k)).smulRight fs) x ∧
    derivWithin (fun r => transportedProfile A k f r x) I t +
      fderiv ℝ (transportedProfile A k f t) x u = ft := by
  let dA := (toSpanSingleton ℝ At).coprod Ax
  let df := (toSpanSingleton ℝ ft).coprod (fa.coprod (toSpanSingleton ℝ fs))
  let dg := df.comp ((fst ℝ ℝ Vec3).prod (dA.prod ((innerSL ℝ k).comp dA)))
  have hg := hasFDerivWithinAt_transportedProfile hA hf
  change HasFDerivWithinAt (Function.uncurry (transportedProfile A k f)) dg _ _ at hg
  have hx := hg.comp_hasFDerivAt x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
    (Eventually.of_forall fun y => mem_prod.mpr ⟨ht, mem_univ y⟩)
  have hDx : dg.comp (inr ℝ ℝ Vec3) =
      fa.comp Ax + (innerSL ℝ (Ax.adjoint k)).smulRight fs := by
    ext v
    simp [dg, dA, df, ContinuousLinearMap.adjoint_inner_left]
  have hx' : HasFDerivAt (transportedProfile A k f t)
      (fa.comp Ax + (innerSL ℝ (Ax.adjoint k)).smulRight fs) x := by
    exact hDx ▸ hx
  have ht' := hg.comp_hasDerivWithinAt t
    ((hasDerivWithinAt_id t I).prodMk (hasDerivWithinAt_const t I x))
    (fun _ hr => mem_prod.mpr ⟨hr, mem_univ x⟩)
  change HasDerivWithinAt (fun r => transportedProfile A k f r x) (dg (1, 0)) I t at ht'
  have hsum : dg (1, 0) + dg (0, u) = ft := by
    rw [← map_add]
    change dg (1 + 0, 0 + u) = ft
    simp [dg, dA, df, htransport]
  refine ⟨hx', ?_⟩
  rw [ht'.derivWithin hI, hx'.fderiv, ← hDx]
  exact hsum

/-- The inverse-transpose wave vector satisfies the covector equation preceding (3.2)
when the deformation satisfies the forward variational equation along the label. Precisely, if
`F r` are invertible linear maps of `Vec3` and `r ↦ F r` has at `t`, within a time set `I`, the
derivative `M ∘ F t`, then `r ↦ ((F r)⁻¹)ᵀ k` has at `t`, within `I`, the derivative
`-Mᵀ ((F t)⁻¹)ᵀ k`. This is `κₜ = -Mᵀκ` of the paper, the first equation of (2.1) with the
velocity gradient `M` along the path, and `IsLabelFlowOn.hasDerivWithinAt_labelWaveVector`
applies it to the Jacobian of a flow. The proof differentiates the inverse,
`(F⁻¹)' = -F⁻¹ M`, and takes adjoints. -/
theorem hasDerivWithinAt_transportedWaveVector {I : Set ℝ} {t : ℝ} {k : Vec3}
    {F : ℝ → Vec3 ≃L[ℝ] Vec3} {M : Vec3 →L[ℝ] Vec3}
    (hF : HasDerivWithinAt (fun r => (F r : Vec3 →L[ℝ] Vec3))
      (M.comp (F t : Vec3 →L[ℝ] Vec3)) I t) :
    HasDerivWithinAt (fun r => (F r).symm.toContinuousLinearMap.adjoint k)
      (-(M.adjoint ((F t).symm.toContinuousLinearMap.adjoint k))) I t := by
  have hInverse := (hasFDerivAt_ringInverse (𝕜 := ℝ) (F t).toUnit).comp_hasDerivWithinAt t hF
  have hinv_eq : (fun r => (F r).symm.toContinuousLinearMap) =
      Ring.inverse ∘ (fun r => (F r : Vec3 →L[ℝ] Vec3)) := by
    funext r
    exact (Ring.inverse_unit (F r).toUnit).symm
  rw [← hinv_eq] at hInverse
  let B := (F t).symm.toContinuousLinearMap
  have hB : HasDerivWithinAt (fun r => (F r).symm.toContinuousLinearMap)
      (-(B.comp M)) I t := by
    refine hInverse.congr_deriv ?_
    simp only [neg_apply, mulLeftRight_apply, ContinuousLinearMap.mul_def]
    change -(B.comp (M.comp (F t : Vec3 →L[ℝ] Vec3))).comp B = -(B.comp M)
    apply ContinuousLinearMap.ext
    intro v
    simp [B]
  let adj : (Vec3 →L[ℝ] Vec3) →L[ℝ] (Vec3 →L[ℝ] Vec3) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ)).toLinearIsometry.toContinuousLinearMap
  let C := (ContinuousLinearMap.apply ℝ Vec3 k).comp adj
  refine (C.hasFDerivAt.comp_hasDerivWithinAt t hB).congr_deriv ?_
  change (-(B.comp M)).adjoint k = -(M.adjoint (B.adjoint k))
  simp [ContinuousLinearMap.adjoint_comp]

/-- A slice at a fixed time of a field that is smooth jointly in time and space is smooth in
space: if `(t, x) ↦ f t x` is of class `Cⁿ` on `I × X`, for any set `I` of times and any normed space
`X`, then `f t` is of class `Cⁿ` on `X` for every `t ∈ I`. The velocities, pressures, flows and
profiles of the construction are functions of time and of a point, and their slices are
differentiated in every part of the library. It is PDEAtlas' `ContDiffOn.contDiff_prodMk_right`
for a field written as a function of two arguments. -/
theorem contDiff_spatialSlice {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞} {I : Set ℝ} {f : ℝ → X → F}
    (hf : ContDiffOn ℝ n (Function.uncurry f) (I ×ˢ (univ : Set X))) {t : ℝ} (ht : t ∈ I) :
    ContDiff ℝ n (f t) :=
  hf.contDiff_prodMk_right ht

/-- A slice at a fixed point of space of a field that is smooth jointly in time and space is
smooth in time: if `(t, x) ↦ f t x` is of class `Cⁿ` on `I × X`, for any set `I` of times and any
normed space `X`, then `t ↦ f t x` is of class `Cⁿ` on `I` for every point `x`. The time derivatives
of the fields of the construction at a fixed point are taken of such slices. It is PDEAtlas'
`ContDiffOn.contDiffOn_prodMk_left` for a field written as a function of two arguments. -/
theorem contDiffOn_timeSlice {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞} {I : Set ℝ} {f : ℝ → X → F}
    (hf : ContDiffOn ℝ n (Function.uncurry f) (I ×ˢ (univ : Set X))) (x : X) :
    ContDiffOn ℝ n (fun t => f t x) I :=
  hf.contDiffOn_prodMk_left (mem_univ x)

/-- The derivative in space of a field of time and space: if `V` is differentiable on `I × X`, for
any set `I` of times and any normed space `X`, then at each `t ∈ I` and each `x` the map `V(t, ·)` has
at `x` the derivative of `V` within `I × X` at `(t, x)`, applied to the directions of `X`. The time
`t` may be an endpoint of `I`. The spatial gradients of the velocities and of the flows are read
from the derivatives on the slab in this way. It is PDEAtlas'
`DifferentiableWithinAt.hasFDerivAt_prodMk_right` on the whole space. -/
theorem hasFDerivAt_spatialSlice {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {I : Set ℝ} {V : ℝ × X → F}
    (hV : DifferentiableOn ℝ V (I ×ˢ (univ : Set X))) {t : ℝ} (ht : t ∈ I) (x : X) :
    HasFDerivAt (fun y => V (t, y))
      ((fderivWithin ℝ V (I ×ˢ (univ : Set X)) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ X)) x :=
  (hV (t, x) ⟨ht, mem_univ x⟩).hasFDerivAt_prodMk_right isOpen_univ ⟨ht, mem_univ x⟩

end TorusEuler
