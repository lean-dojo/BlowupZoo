/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchySmoothProfiles.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.Cancellation
public import Euler.Torus.Hierarchy.OscillatoryJointRegularity
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth profiles on the time slab: the space and its basic operations

A profile of the expansion is a function `W(t, a, s)` of time, label and phase that is smooth on the
slab `[0, T] × ℝ³ × ℝ` and zero outside it. `TorusEuler.HierarchySmoothProfile` is the real vector
space of these functions, and by `TorusEuler.HierarchySmoothProfile.ext` two profiles that agree on
the slab are equal. For `T > 0`, derivatives are taken within the slab, so the time derivative is
one-sided at `t = 0` and `t = T`. `Euler.Torus.Hierarchy.ConcreteOperators` builds the differential
operators of the expansion from `TorusEuler.HierarchySmoothProfile.derivativeAlong`,
`TorusEuler.HierarchySmoothProfile.advect` and `TorusEuler.HierarchySmoothProfile.applyField`.

## Motivation

What kind of object is a profile `W(t, a, s)` of the expansion of Section 5 of the paper, and in
what sense is it differentiated at the two ends of the time interval? The paper works with
profiles that are jointly smooth in the time, the label and the phase on `[0, T] × ℝ³ × ℝ`
(Proposition 5.4). This module defines the real vector space of these profiles and the
operations from which every operator of the expansion is built. With them the equations of the
expansion are statements about elements of one vector space. Among these is the residual
identity (5.29), which makes each new velocity in the proof of Theorem 1.1 an approximate
solution.

## The idea

A profile is a function on all of `ℝ × ℝ³ × ℝ` that is smooth on the slab `[0, T] × ℝ³ × ℝ`, in the
sense of derivatives within the slab, and is zero outside it. With the zero extension two
profiles are equal as soon as they agree on the slab. So the profiles form a vector space of
functions, and an equation between profiles is checked pointwise on the slab.

For `T > 0` the slab has unique derivatives at each of its points, also at `t = 0` and `t = T`,
where the derivative in time is one-sided. The derivative of a profile within the slab is
therefore determined, and it is again a profile, with values in linear maps. The other
operations are pointwise: the composition with a fixed linear map, the application of a profile
of linear maps to a profile of vectors, and the evaluation of the derivative on a profile of
directions. The advection by a velocity `Z` is the derivative along a direction field that
depends linearly on `Z`.

## Main results

* **definition** `TorusEuler.hierarchyProfileSlab`: the set `[0, T] × ℝ³ × ℝ` of times, labels and
  phases.
* **definition** `TorusEuler.HierarchySmoothProfile`: the vector space of the functions on
  `ℝ × ℝ³ × ℝ` with values in a normed space that are smooth on the slab and vanish outside it
  (`TorusEuler.hierarchySmoothProfileSubmodule`).
* **lemma** `TorusEuler.HierarchySmoothProfile.ext`: two profiles that agree on the slab are
  equal.
* **definition** `TorusEuler.HierarchySmoothProfile.ofSmooth`: the profile of a function that is
  smooth on the slab: the function on the slab, zero outside.
* **definition** `TorusEuler.HierarchySmoothProfile.derivative`: for `T > 0`, the Fréchet
  derivative within the slab, as a linear map from profiles to profiles of linear maps.
* **definition** `TorusEuler.HierarchySmoothProfile.applyField`: the bilinear map that applies a
  profile of linear maps to a profile of vectors at each point.
* **definition** `TorusEuler.HierarchySmoothProfile.derivativeAlong`: the derivative of a profile
  in the direction given at each point by a profile of directions.
* **definition** `TorusEuler.HierarchySmoothProfile.advect`: for a linear map `D` from profiles to
  profiles of directions, the bilinear map that sends `(a, f)` to the derivative of `f` in the
  direction `D a`.

## Relations

`Euler.Torus.Hierarchy.ConcreteOperators` builds the six operators of the expansion from
`derivativeAlong`, `advect` and `applyField`: the material derivative `∂ₜ + M`, the label gradient,
the gradient in the phase, the two advections and the phase average.
`Euler.Torus.Hierarchy.PeriodicProfiles` and `Euler.Torus.Hierarchy.TwistedProfiles` pass to the
subspaces of the profiles of period one in the phase and of the profiles that are invariant
under the lattice. `Euler.Torus.Hierarchy.ConcreteMean`, `Euler.Torus.Hierarchy.ConcreteTransverse`
and `Euler.Torus.Hierarchy.ConcreteCompletion` turn the solutions of the two linear problems and
the potential of the divergence correction into profiles with `ofSmooth`, and
`Euler.Torus.Hierarchy.PhysicalGraph` reads profiles at the label and the phase of a point of
space.

## What stays open

The module contains no equation and no estimate. The period in the phase and the invariance
under the lattice are not part of the space; the two modules named above add them. The value
zero outside the slab is a convention, and nothing is said about a smooth extension beyond the
slab. Smoothness means derivatives of all orders within the slab, with no bounds.
-/

@[expose] public section

open ContinuousLinearMap Set
open scoped ContDiff

namespace TorusEuler

noncomputable section

/-- A point `(t, a, s)` of the domain of the profiles: a time, a label in `ℝ³` and a phase. -/
abbrev HierarchyProfilePoint := ℝ × Vec3 × ℝ

/-- The time, label and phase domain of the finite expansion. It is the set `[0, T] × ℝ³ × ℝ` of
the points `(t, a, s)` with `0 ≤ t ≤ T`. The profiles of the expansion are smooth on this closed
slab, and their equations are stated at its points. -/
def hierarchyProfileSlab (T : ℝ) : Set HierarchyProfilePoint :=
  Icc 0 T ×ˢ (univ : Set (Vec3 × ℝ))

/-- For `T > 0` the slab has unique derivatives at each of its points, including those with
`t = 0` and `t = T`. So the derivative of a function within the slab is determined there, with a
one-sided derivative in time at the two ends. -/
theorem uniqueDiffOn_hierarchyProfileSlab {T : ℝ} (hT : 0 < T) :
    UniqueDiffOn ℝ (hierarchyProfileSlab T) :=
  (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ

section SmoothProfiles

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth slab profile is represented by its zero extension. Values of this
representative outside the slab do not enter any derivative or equation. The carrier consists
of the functions on `ℝ × ℝ³ × ℝ` with values in `E` that are smooth on the slab
`[0, T] × ℝ³ × ℝ`, in the sense of derivatives within the slab, and vanish at every point outside
it. They form a linear subspace of the space of all functions. -/
def hierarchySmoothProfileSubmodule (T : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Submodule ℝ (HierarchyProfilePoint → E) where
  carrier := {f | ContDiffOn ℝ ∞ f (hierarchyProfileSlab T) ∧
    ∀ x ∉ hierarchyProfileSlab T, f x = 0}
  zero_mem' := ⟨contDiffOn_const, fun _ _ => rfl⟩
  add_mem' := by
    intro f g hf hg
    exact ⟨hf.1.add hg.1, fun x hx => by simp only [Pi.add_apply, hf.2 x hx, hg.2 x hx, add_zero]⟩
  smul_mem' := by
    intro c f hf
    exact ⟨contDiffOn_const.smul hf.1,
      fun x hx => by simp only [Pi.smul_apply, hf.2 x hx, smul_zero]⟩

/-- The real vector space of the smooth profiles on the slab `[0, T] × ℝ³ × ℝ` with values in
`E`: the functions of time, label and phase that are smooth on the slab and zero outside it.
The velocities, pressures and coefficients of the expansion of Section 5 of the paper are
elements of such spaces. -/
abbrev HierarchySmoothProfile (T : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  hierarchySmoothProfileSubmodule T E

namespace HierarchySmoothProfile

variable {T : ℝ}

/-- A profile is smooth on the slab, in the sense of derivatives within the slab. -/
theorem smooth (f : HierarchySmoothProfile T E) :
    ContDiffOn ℝ ∞ f.val (hierarchyProfileSlab T) :=
  f.property.1

/-- A profile vanishes at every point outside the slab. -/
theorem eq_zero_outside (f : HierarchySmoothProfile T E) {x : HierarchyProfilePoint}
    (hx : x ∉ hierarchyProfileSlab T) : f.val x = 0 :=
  f.property.2 x hx

/-- Two profiles that agree at every point of the slab are equal, because both vanish outside
it. Identities between profiles are proved in this way, pointwise on the slab. -/
theorem ext {f g : HierarchySmoothProfile T E} (h : ∀ x ∈ hierarchyProfileSlab T, f.val x = g.val x) :
    f = g := by
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ hierarchyProfileSlab T
  · exact h x hx
  · rw [eq_zero_outside f hx, eq_zero_outside g hx]

/-- Use the given smooth function on the closed slab and extend it by zero
for algebraic operations on profiles. For a function `f` that is smooth on the slab,
`ofSmooth f hf` is the profile that equals `f` on the slab and is zero outside it. The solutions
of the two linear problems and the coefficients of a parent become profiles in this way. -/
def ofSmooth (f : HierarchyProfilePoint → E) (hf : ContDiffOn ℝ ∞ f (hierarchyProfileSlab T)) :
    HierarchySmoothProfile T E := by
  classical
  refine ⟨fun x => if x ∈ hierarchyProfileSlab T then f x else 0, ?_, ?_⟩
  · exact hf.congr (fun x hx => ite_eq_left hx)
  · exact fun x hx => ite_eq_right hx

/-- At a point of the slab the profile `ofSmooth f hf` has the value of `f`. -/
theorem ofSmooth_apply {f : HierarchyProfilePoint → E}
    (hf : ContDiffOn ℝ ∞ f (hierarchyProfileSlab T)) {x : HierarchyProfilePoint}
    (hx : x ∈ hierarchyProfileSlab T) : (ofSmooth f hf).val x = f x := by
  simp [ofSmooth, hx]

/-- The actual Fréchet derivative of a profile within the closed time slab. For `T > 0` it is a
linear map from the profiles with values in `E` to the profiles with values in the linear maps
from `ℝ × ℝ³ × ℝ` to `E`: at a point of the slab its value is the derivative of the profile within
the slab. All derivatives of the expansion in time, label and phase are components of it. At
`t = 0` and `t = T` the derivative in time is one-sided. -/
def derivative (hT : 0 < T) :
    HierarchySmoothProfile T E →ₗ[ℝ] HierarchySmoothProfile T (HierarchyProfilePoint →L[ℝ] E) := by
  let B (f : HierarchySmoothProfile T E) :=
    ofSmooth (fderivWithin ℝ f.val (hierarchyProfileSlab T))
      ((smooth f).fderivWithin (uniqueDiffOn_hierarchyProfileSlab hT) (m := ∞) (by simp))
  refine { toFun := B, map_add' := ?_, map_smul' := ?_ }
  · intro f g
    apply HierarchySmoothProfile.ext
    intro x hx
    change (B (f + g)).val x = (B f).val x + (B g).val x
    simp only [B, ofSmooth_apply _ hx, Submodule.coe_add]
    exact fderivWithin_add (uniqueDiffOn_hierarchyProfileSlab hT x hx)
      ((smooth f).differentiableOn (by simp) x hx) ((smooth g).differentiableOn (by simp) x hx)
  · intro c f
    apply HierarchySmoothProfile.ext
    intro x hx
    change (B (c • f)).val x = c • (B f).val x
    simp only [B, ofSmooth_apply _ hx, Submodule.coe_smul]
    exact fderivWithin_const_smul (uniqueDiffOn_hierarchyProfileSlab hT x hx)
      ((smooth f).differentiableOn (by simp) x hx) c

/-- At a point of the slab, `derivative hT f` is the Fréchet derivative of `f` within the slab. -/
theorem derivative_apply (hT : 0 < T) (f : HierarchySmoothProfile T E)
    {x : HierarchyProfilePoint} (hx : x ∈ hierarchyProfileSlab T) :
    (derivative hT f).val x = fderivWithin ℝ f.val (hierarchyProfileSlab T) x :=
  ofSmooth_apply ((smooth f).fderivWithin (uniqueDiffOn_hierarchyProfileSlab hT) (m := ∞)
    (by simp)) hx

/-- Postcomposition with a bounded linear map. For a continuous linear map `Fmap` from `E` to
`F`, the profile `map Fmap f` has the value `Fmap (f x)` at every point `x` of the slab, and
`f ↦ map Fmap f` is linear. -/
def map (Fmap : E →L[ℝ] F) : HierarchySmoothProfile T E →ₗ[ℝ] HierarchySmoothProfile T F where
  toFun f := ofSmooth (Fmap ∘ f.val) (Fmap.contDiff.comp_contDiffOn (smooth f))
  map_add' f g := by
    apply HierarchySmoothProfile.ext
    intro x hx
    simp only [ofSmooth_apply _ hx, Function.comp_apply, Submodule.coe_add, Pi.add_apply, map_add]
  map_smul' c f := by
    apply HierarchySmoothProfile.ext
    intro x hx
    simp only [ofSmooth_apply _ hx, Function.comp_apply, Submodule.coe_smul, Pi.smul_apply,
      RingHom.id_apply, map_smul]

/-- At a point `x` of the slab, `map Fmap f` has the value `Fmap (f x)`. -/
theorem map_apply (Fmap : E →L[ℝ] F) (f : HierarchySmoothProfile T E)
    {x : HierarchyProfilePoint} (hx : x ∈ hierarchyProfileSlab T) :
    (map Fmap f).val x = Fmap (f.val x) :=
  ofSmooth_apply (Fmap.contDiff.comp_contDiffOn (smooth f)) hx

/-- Pointwise application of a smooth operator profile to a smooth vector profile. It is
bilinear: for a profile `A` of continuous linear maps from `E` to `F` and a profile `f` with
values in `E`, `applyField A f` has the value `A(x) (f(x))` at every point `x` of the slab. The
term `M V` of the material derivative `∂ₜ + M` is of this form. -/
def applyField : HierarchySmoothProfile T (E →L[ℝ] F) →ₗ[ℝ]
    HierarchySmoothProfile T E →ₗ[ℝ] HierarchySmoothProfile T F := by
  let B (A : HierarchySmoothProfile T (E →L[ℝ] F)) (f : HierarchySmoothProfile T E) :=
    ofSmooth (fun x => A.val x (f.val x)) ((smooth A).clm_apply (smooth f))
  let B₁ (A : HierarchySmoothProfile T (E →L[ℝ] F)) :
      HierarchySmoothProfile T E →ₗ[ℝ] HierarchySmoothProfile T F :=
    { toFun := B A
      map_add' := by
        intro f g
        apply HierarchySmoothProfile.ext
        intro x hx
        simp only [B, ofSmooth_apply _ hx, Submodule.coe_add, Pi.add_apply, map_add]
      map_smul' := by
        intro c f
        apply HierarchySmoothProfile.ext
        intro x hx
        simp only [B, ofSmooth_apply _ hx, Submodule.coe_smul, Pi.smul_apply, map_smul,
          RingHom.id_apply] }
  refine { toFun := B₁, map_add' := ?_, map_smul' := ?_ }
  · intro A D
    apply LinearMap.ext
    intro f
    apply HierarchySmoothProfile.ext
    intro x hx
    simp only [B₁, B, LinearMap.coe_mk, AddHom.coe_mk, ofSmooth_apply _ hx,
      Submodule.coe_add, Pi.add_apply, add_apply, LinearMap.add_apply]
  · intro c A
    apply LinearMap.ext
    intro f
    apply HierarchySmoothProfile.ext
    intro x hx
    simp only [B₁, B, LinearMap.coe_mk, AddHom.coe_mk, ofSmooth_apply _ hx,
      Submodule.coe_smul, Pi.smul_apply, smul_apply, LinearMap.smul_apply, RingHom.id_apply]

/-- At a point `x` of the slab, `applyField A f` has the value `A(x) (f(x))`. -/
theorem applyField_eval (A : HierarchySmoothProfile T (E →L[ℝ] F)) (f : HierarchySmoothProfile T E)
    {x : HierarchyProfilePoint} (hx : x ∈ hierarchyProfileSlab T) :
    (applyField A f).val x = A.val x (f.val x) :=
  ofSmooth_apply ((smooth A).clm_apply (smooth f)) hx

/-- The profile that has the constant value `a` on the slab. -/
def constant (a : E) : HierarchySmoothProfile T E :=
  ofSmooth (fun _ => a) contDiffOn_const

/-- At a point of the slab the constant profile has the value `a`. -/
theorem constant_apply (a : E) {x : HierarchyProfilePoint} (hx : x ∈ hierarchyProfileSlab T) :
    (constant (T := T) a).val x = a :=
  ofSmooth_apply contDiffOn_const hx

/-- The direction may depend smoothly on time, label and phase. For a profile `D` of directions
in `ℝ × ℝ³ × ℝ`, `derivativeAlong hT D f` is the derivative of `f` within the slab in the direction
`D(x)` at each point `x` of the slab; it is linear in `f`. With `D = (1, 0, 0)` this is the
derivative in time, with `D = (0, G e, 0)` a label derivative along a column of the inverse
deformation `G`, and with `D = (0, 0, 1)` the derivative in the phase. -/
def derivativeAlong (hT : 0 < T) (D : HierarchySmoothProfile T HierarchyProfilePoint) :
    HierarchySmoothProfile T E →ₗ[ℝ] HierarchySmoothProfile T E :=
  (applyField.flip D).comp (derivative hT)

/-- At a point `x` of the slab, `derivativeAlong hT D f` is the derivative of `f` within the slab
at `x`, applied to the direction `D(x)`. -/
theorem derivativeAlong_apply (hT : 0 < T) (D : HierarchySmoothProfile T HierarchyProfilePoint)
    (f : HierarchySmoothProfile T E) {x : HierarchyProfilePoint} (hx : x ∈ hierarchyProfileSlab T) :
    (derivativeAlong hT D f).val x = fderivWithin ℝ f.val (hierarchyProfileSlab T) x (D.val x) := by
  change (applyField (derivative hT f) D).val x = _
  rw [applyField_eval _ _ hx, derivative_apply hT f hx]

/-- A linear field of directions gives the actual bilinear advection on profiles. For a linear
map `D` from the profiles with values in `F` to the profiles of directions, `advect hT D a f` is
the derivative of `f` within the slab in the direction `(D a)(x)` at each point `x`; it is linear
in `a` and in `f`. The label advection `(Z·d) f` and the advection of the phase `(Z·κ) ∂ₛf` of the
expansion are of this form, with `D Z = (0, G Z, 0)` and `D Z = (0, 0, κ·Z)`. -/
def advect (hT : 0 < T)
    (D : HierarchySmoothProfile T F →ₗ[ℝ] HierarchySmoothProfile T HierarchyProfilePoint) :
    HierarchySmoothProfile T F →ₗ[ℝ] HierarchySmoothProfile T E →ₗ[ℝ] HierarchySmoothProfile T E :=
  ((applyField.comp (derivative hT)).flip).comp D

/-- At a point `x` of the slab, `advect hT D a f` is the derivative of `f` within the slab at
`x`, applied to the direction `(D a)(x)`. -/
theorem advect_apply (hT : 0 < T)
    (D : HierarchySmoothProfile T F →ₗ[ℝ] HierarchySmoothProfile T HierarchyProfilePoint)
    (a : HierarchySmoothProfile T F) (f : HierarchySmoothProfile T E)
    {x : HierarchyProfilePoint} (hx : x ∈ hierarchyProfileSlab T) :
    (advect hT D a f).val x = fderivWithin ℝ f.val (hierarchyProfileSlab T) x ((D a).val x) :=
  derivativeAlong_apply hT (D a) f hx

end HierarchySmoothProfile

end SmoothProfiles

end

end TorusEuler
