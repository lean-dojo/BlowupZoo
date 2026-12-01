/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchyTwistedProfiles.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.PeriodicProfiles

/-!
# Twisted profiles: the space in which the expansion is computed

Twisted profiles are functions `f(t, a, s)` of time, label and phase that are smooth on the slab, of
period one in the phase and invariant under `(a, s) ↦ (a+n, s+k·n)` for `n ∈ ℤ³`.
`TorusEuler.HierarchyTwistedProfile` is their vector space, and
`TorusEuler.HierarchyTwistedProfile.twistedHierarchyOperators` gives the six operators of the
expansion on it. They are `∂ₜ + M`, two gradients, two advections and the phase average, and for
even coefficients each has a rule of signs under `(a, s) ↦ (-a, -s)`.
`Euler.Torus.Hierarchy.TwistedSolves` and most later modules work in this space.

## Motivation

The correctors of the expansion are functions `f(t, a, s)` of time, label and an independent
phase, and they are read on the torus along the graph `s = k·a` (equation (3.1), Section 3.1 of
the paper). The phase `k·a` modulo one is periodic in the label only when the wave vector `k`
lies in `ℤ³`. Which class of profiles gives fields on the torus for every `k` and is closed
under all operations of the expansion? The paper evaluates the oscillatory profiles on one
label cell and extends them periodically. The Lean proof uses the profiles on the lift
`ℝ³ × ℝ` that are invariant under `(a, s) ↦ (a + n, s + k·n)` for `n ∈ ℤ³`. This module defines
that space, shows that the operators of Section 5.5 act on it, and records how they behave
under the reflection `(a, s) ↦ (-a, -s)`, which is the symmetry behind the oddness of the new
velocity (Section 5.5, before Proposition 5.4). Every step of the proof of Theorem 1.1 computes
its correctors in this space.

## The idea

If `f` is invariant under the twisted translations, then `a ↦ f(t, a, k·a)` is periodic in the
label, because replacing `a` by `a + n` replaces `k·a` by `k·a + k·n`. The twisted translations
are translations of the domain `ℝ × ℝ³ × ℝ` that preserve the time slab, so every derivative
commutes with them. The coefficients of a parent, the inverse deformation `G`, the strain `M`
and the wave vector `κ`, are periodic in the label and have no phase, so they are twisted
profiles themselves. Hence `∂ₜ + M`, the two gradients and the two advections map twisted
profiles to twisted profiles. The phase average integrates over a full period of the phase,
which removes the shift `k·n`: the average of a twisted profile has no phase and is periodic in
the label, as a mean correction on the torus must be.

The reflection `(t, a, s) ↦ (t, -a, -s)` preserves the slab and turns each twisted translation
into its inverse. Call `σ` the sign of a profile with `f(t, -a, -s) = σ f(t, a, s)`. A time
derivative keeps the sign and a label or phase derivative reverses it. With even coefficients
this gives the rules: `∂ₜ + M` and the phase average keep the sign, the two gradients reverse
it, and an advection of profiles with signs `σ₁` and `σ₂` has the sign `-σ₁σ₂`. So velocities of
sign `-1` and pressures of sign `+1` are consistent with every equation of the expansion.

## Main results

* **definition** `TorusEuler.HierarchyTwistedProfile`: the real vector space of the twisted
  profiles on `[0, T]` with values in `E`: smooth on the slab `[0, T] × ℝ³ × ℝ`, zero outside it,
  of period one in the phase, and invariant under every `TorusEuler.hierarchyLatticeShift`.
* **definition** `TorusEuler.HierarchyTwistedProfile.twistedHierarchyOperators`: for twisted
  coefficient profiles `G`, `M`, `κ`, the six operators of the expansion on twisted profiles:
  `∂ₜ + M`, the label gradient, the phase gradient `κ ∂ₛ`, the label advection, the phase
  advection and the phase average.
* **lemma** `TorusEuler.HierarchyTwistedProfile.average_is_mean`: the phase average of every
  twisted profile does not depend on the phase and is periodic in the label.
* **lemma** `TorusEuler.HierarchyTwistedProfile.phaseAdv_eq_zero_of_transverse`,
  `TorusEuler.HierarchyTwistedProfile.average_idempotent` and
  `TorusEuler.HierarchyTwistedProfile.average_meanPhaseAdv`: a profile perpendicular to `κ` on the
  slab advects no phase; the average of an average is the average; and if `κ` has no phase, the
  phase advection by a profile fixed by the average has zero average.
* **definition** `TorusEuler.HierarchyTwistedProfile.ofSmooth`,
  `TorusEuler.HierarchyTwistedProfile.ofPhaseIndependent` and
  `TorusEuler.HierarchyTwistedProfile.ofTwistedSlices`: a twisted profile from a function that is
  smooth on the slab with the two invariances, from a smooth profile without phase that is
  periodic in the label, and from a profile of period one that is invariant on the slab.
* **definition** `TorusEuler.HierarchyProfileReflectionParity`: a function on the domain has the
  sign `σ` when `f(t, -a, -s) = σ • f(t, a, s)` at every point.
* **lemma** `TorusEuler.HierarchyTwistedProfile.material_reflectionParity`,
  `TorusEuler.HierarchyTwistedProfile.labelGrad_reflectionParity`,
  `TorusEuler.HierarchyTwistedProfile.phaseGrad_reflectionParity`,
  `TorusEuler.HierarchyTwistedProfile.labelAdv_reflectionParity`,
  `TorusEuler.HierarchyTwistedProfile.phaseAdv_reflectionParity` and
  `TorusEuler.HierarchyTwistedProfile.average_reflectionParity`: the rules of signs above, each
  under the hypothesis that the coefficient it uses (`M`, `G` or `κ`) is even.
* **lemma** `TorusEuler.fderivWithin_hierarchyProfileReflection`: for a smooth profile of sign
  `σ` on a slab with `T > 0`, the derivative within the slab at the reflected point, in the
  reflected direction, is `σ` times the derivative at the point.

## Relations

The space is a subspace of the profiles of period one,
`TorusEuler.HierarchyPeriodicProfile` (`Euler.Torus.Hierarchy.PeriodicProfiles`), which is a
subspace of the smooth profiles `TorusEuler.HierarchySmoothProfile`
(`Euler.Torus.Hierarchy.SmoothProfiles`). The operators are the restrictions of
`TorusEuler.HierarchyPeriodicProfile.periodicHierarchyOperators`, and they form a record
`TorusEuler.HierarchyOperators` (`Euler.Torus.Hierarchy.Cancellation`), so the algebra of the
expansion, proved once for abstract operators, applies to twisted profiles.

Almost every later module of the folder works in this space. The solvers of the expansion on
it are in `Euler.Torus.Hierarchy.TwistedSolves`, `Euler.Torus.Hierarchy.TwistedCompletion` and
`Euler.Torus.Hierarchy.PhysicalSolvers`; the three laws on the average and on the phase
advection are the ones that the records `TorusEuler.FiniteHierarchySolvers` and
`TorusEuler.HierarchyTransverseOutput` ask for
(`Euler.Torus.Hierarchy.FiniteHierarchyConstruction`). The norms on the space are in
`Euler.Torus.Hierarchy.ActualNorms`, and the rules of signs are used in
`Euler.Torus.Hierarchy.ParityPropagation` and `Euler.Torus.Hierarchy.PhysicalApproximation`.

## What stays open

The module defines a space and operators and proves no equation and no estimate. That a
twisted profile defines a smooth periodic field on the torus through `s = k·a` and the flow of
a parent is proved in the modules on the Eulerian reading, not here. The paper's formulation,
with oscillatory profiles on one label cell that vanish near its boundary, is not the one used:
here every profile, oscillatory or not, lives on the whole lift.
-/

@[expose] public section

open ContinuousLinearMap Set
open scoped ContDiff InnerProductSpace Pointwise

namespace TorusEuler

noncomputable section

/-- A shift of the label lattice changes the phase by the carrier pairing: for a wave vector
`k` and `n ∈ ℤ³` it is the vector `(0, n, k·n)` of the domain of time, label and phase. Adding it
to a point is the twisted translation `(a, s) ↦ (a + n, s + k·n)`, which maps the graph
`s = k·a` to itself. The twisted profiles are the profiles that are invariant under all of
these shifts. -/
def hierarchyLatticeShift (k : Vec3) (n : Fin 3 → ℤ) : HierarchyProfilePoint :=
  (0, latticeVector n, ⟪k, latticeVector n⟫_ℝ)

/-- Adding the lattice shift of `n` to a point `(t, a, s)` gives `(t, a + n, s + k·n)`. -/
@[simp] theorem add_hierarchyLatticeShift (x : HierarchyProfilePoint)
    (k : Vec3) (n : Fin 3 → ℤ) :
    x + hierarchyLatticeShift k n =
      (x.1, x.2.1 + latticeVector n, x.2.2 + ⟪k, latticeVector n⟫_ℝ) := by
  rcases x with ⟨t, a, s⟩
  simp [hierarchyLatticeShift]

/-- A point shifted by a lattice shift lies in the slab exactly when the point does, because
the shift does not change the time. -/
@[simp] theorem add_hierarchyLatticeShift_mem_slab {T : ℝ} {x : HierarchyProfilePoint}
    {k : Vec3} {n : Fin 3 → ℤ} :
    x + hierarchyLatticeShift k n ∈ hierarchyProfileSlab T ↔ x ∈ hierarchyProfileSlab T := by
  simp [hierarchyProfileSlab]

/-- The slab `[0, T] × ℝ³ × ℝ` is mapped onto itself by every lattice shift. -/
theorem hierarchyLatticeShift_vadd_slab (T : ℝ) (k : Vec3) (n : Fin 3 → ℤ) :
    hierarchyLatticeShift k n +ᵥ hierarchyProfileSlab T = hierarchyProfileSlab T := by
  ext x
  rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  simp [hierarchyProfileSlab, hierarchyLatticeShift]

section ProfileSpace

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The actual phase-periodic profiles compatible with the label lattice: the subspace of the
profiles of period one in the phase that are invariant under every lattice shift
`hierarchyLatticeShift k n`, `n ∈ ℤ³`. Sums and scalar multiples of invariant profiles are
invariant. `HierarchyTwistedProfile` is this subspace as a type. -/
def hierarchyTwistedProfileSubmodule (T : ℝ) (k : Vec3) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : Submodule ℝ (HierarchyPeriodicProfile T E) where
  carrier := {f | ∀ n : Fin 3 → ℤ, Function.Periodic f.val.val (hierarchyLatticeShift k n)}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro f g hf hg n x
    change f.val.val (x + hierarchyLatticeShift k n) + g.val.val (x + hierarchyLatticeShift k n) =
      f.val.val x + g.val.val x
    exact congrArg₂ (· + ·) (hf n x) (hg n x)
  smul_mem' := by
    intro c f hf n x
    change c • f.val.val (x + hierarchyLatticeShift k n) = c • f.val.val x
    exact congrArg (c • ·) (hf n x)

/-- The twisted profiles on `[0, T]` with values in `E`, for a wave vector `k`: the functions
`f(t, a, s)` of time, label and phase that are smooth on the slab `[0, T] × ℝ³ × ℝ`, zero outside
it, of period one in the phase, and invariant under `(a, s) ↦ (a + n, s + k·n)` for every
`n ∈ ℤ³`. Read along the graph `s = k·a`, such a profile is periodic in the label for every `k`,
also when `k` is not in `ℤ³`. The correctors of the expansion, their pressures and the
coefficients of a parent are elements of these spaces, and the operators and norms of the
expansion are defined on them. -/
abbrev HierarchyTwistedProfile (T : ℝ) (k : Vec3) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] := hierarchyTwistedProfileSubmodule T k E

/-- The additive group structure of the twisted profiles, inherited from the profiles of period
one in the phase. -/
instance instAddCommGroupHierarchyTwistedProfile {T : ℝ} {k : Vec3} :
    AddCommGroup (HierarchyTwistedProfile T k E) :=
  @Submodule.addCommGroup ℝ (HierarchyPeriodicProfile T E) _
    (@Submodule.addCommGroup ℝ (HierarchySmoothProfile T E) _ _ _
      (hierarchyPeriodicProfileSubmodule T E)) _
    (hierarchyTwistedProfileSubmodule T k E)

/-- The real vector space structure of the twisted profiles, inherited from the profiles of
period one in the phase. -/
instance instModuleHierarchyTwistedProfile {T : ℝ} {k : Vec3} :
    Module ℝ (HierarchyTwistedProfile T k E) :=
  @Submodule.module ℝ (HierarchyPeriodicProfile T E) _ _ _
    (hierarchyTwistedProfileSubmodule T k E)

namespace HierarchyTwistedProfile

variable {T : ℝ} {k : Vec3}

/-- Genuine label periodicity, measured at phase zero on the slab. -/
def LabelPeriodic (f : HierarchySmoothProfile T E) : Prop :=
  ∀ t ∈ Icc 0 T, SpatiallyPeriodic (fun a => f.val (t, a, 0))

/-- A twisted profile is invariant under every lattice shift `hierarchyLatticeShift k n`. -/
theorem twistedPeriodic (f : HierarchyTwistedProfile T k E) (n : Fin 3 → ℤ) :
    Function.Periodic f.val.val.val (hierarchyLatticeShift k n) := f.property n

/-- The invariance of a twisted profile written at a point: `f(t, a + n, s + k·n) = f(t, a, s)`
for every time, label, phase and `n ∈ ℤ³`. -/
theorem twistedSlice (f : HierarchyTwistedProfile T k E) (t : ℝ) (a : Vec3) (s : ℝ)
    (n : Fin 3 → ℤ) :
    f.val.val.val (t, a + latticeVector n, s + ⟪k, latticeVector n⟫_ℝ) =
      f.val.val.val (t, a, s) := by
  simpa only [add_hierarchyLatticeShift] using (twistedPeriodic f n (t, a, s))

/-- Two twisted profiles that agree at every point of the slab are equal. -/
theorem ext {f g : HierarchyTwistedProfile T k E}
    (h : ∀ x ∈ hierarchyProfileSlab T, f.val.val.val x = g.val.val.val x) : f = g :=
  Subtype.ext (HierarchyPeriodicProfile.ext h)

/-- A profile of period one that is invariant under the lattice shifts at the points of the
slab is invariant at every point: outside the slab it vanishes, and the shifts preserve the
slab. -/
theorem twisted_of_onSlab (f : HierarchyPeriodicProfile T E)
    (h : ∀ (n : Fin 3 → ℤ) x, x ∈ hierarchyProfileSlab T →
      f.val.val (x + hierarchyLatticeShift k n) = f.val.val x) :
    ∀ n : Fin 3 → ℤ, Function.Periodic f.val.val (hierarchyLatticeShift k n) := by
  intro n x
  by_cases hx : x ∈ hierarchyProfileSlab T
  · exact h n x hx
  · rw [HierarchySmoothProfile.eq_zero_outside f.val
      (fun h => hx (add_hierarchyLatticeShift_mem_slab.mp h)),
      HierarchySmoothProfile.eq_zero_outside f.val hx]

/-- An actual twisted-periodic solution on each time slice belongs to the
twisted submodule with its original underlying profile. That is: a profile `f` of period one
with `f(t, a + n, s + k·n) = f(t, a, s)` at every time of `[0, T]` is a twisted profile, and the
twisted profile has `f` as its underlying profile. The solutions of the mean and of the
transverse equation are brought into the twisted space in this way. -/
def ofTwistedSlices (f : HierarchyPeriodicProfile T E)
    (h : ∀ t ∈ Icc 0 T, ∀ (a : Vec3) (s : ℝ) (n : Fin 3 → ℤ),
      f.val.val (t, a + latticeVector n, s + ⟪k, latticeVector n⟫_ℝ) = f.val.val (t, a, s)) :
    HierarchyTwistedProfile T k E :=
  ⟨f, twisted_of_onSlab f fun n x hx => by
    rw [add_hierarchyLatticeShift]
    exact h x.1 hx.1 x.2.1 x.2.2 n⟩

/-- The profile of period one under `ofTwistedSlices f h` is `f`. -/
@[simp] theorem ofTwistedSlices_val (f : HierarchyPeriodicProfile T E)
    (h : ∀ t ∈ Icc 0 T, ∀ (a : Vec3) (s : ℝ) (n : Fin 3 → ℤ),
      f.val.val (t, a + latticeVector n, s + ⟪k, latticeVector n⟫_ℝ) = f.val.val (t, a, s)) :
    (ofTwistedSlices f h).val = f := rfl

/-- A smooth function that is both phase-periodic and twisted-periodic
defines a twisted profile when restricted to the time slab. That is: if `f` is smooth on the
slab, has period one in the phase and is invariant under every lattice shift, then the function
that equals `f` on the slab and zero outside it is a twisted profile. The leading waves of the
first step and of the later steps enter the twisted space in this way. -/
def ofSmooth (f : HierarchyProfilePoint → E) (hf : ContDiffOn ℝ ∞ f (hierarchyProfileSlab T))
    (hphase : Function.Periodic f hierarchyPhasePeriod)
    (htwist : ∀ n : Fin 3 → ℤ, Function.Periodic f (hierarchyLatticeShift k n)) :
    HierarchyTwistedProfile T k E :=
  ⟨HierarchyPeriodicProfile.ofSmooth f hf hphase, twisted_of_onSlab _ fun n x hx => by
    rw [HierarchyPeriodicProfile.ofSmooth_apply hf hphase (add_hierarchyLatticeShift_mem_slab.mpr hx),
      HierarchyPeriodicProfile.ofSmooth_apply hf hphase hx, htwist n x]⟩

/-- At every point of the slab the twisted profile `ofSmooth f` takes the value of `f`. -/
theorem ofSmooth_eval {f : HierarchyProfilePoint → E} (hf : ContDiffOn ℝ ∞ f (hierarchyProfileSlab T))
    (hphase : Function.Periodic f hierarchyPhasePeriod)
    (htwist : ∀ n : Fin 3 → ℤ, Function.Periodic f (hierarchyLatticeShift k n))
    {x : HierarchyProfilePoint} (hx : x ∈ hierarchyProfileSlab T) :
    (ofSmooth f hf hphase htwist).val.val.val x = f x :=
  HierarchyPeriodicProfile.ofSmooth_apply hf hphase hx

/-- Periodic phase-independent coefficients belong to every twisted space. That is: a smooth
profile that does not depend on the phase and is periodic in the label is a twisted profile for
every wave vector `k`, because a shift of the phase does not change it. The coefficients of a
parent are entered as twisted profiles in this way. -/
def ofPhaseIndependent (f : HierarchySmoothProfile T E)
    (hf : HierarchyPeriodicProfile.PhaseIndependent f) (hper : LabelPeriodic f) :
    HierarchyTwistedProfile T k E :=
  ofTwistedSlices (HierarchyPeriodicProfile.ofPhaseIndependent f hf) fun t ht a s n => by
    have h₁ : (t, a + latticeVector n, (0 : ℝ)) ∈ hierarchyProfileSlab T := ⟨ht, mem_univ _⟩
    have h₂ : (t, a, (0 : ℝ)) ∈ hierarchyProfileSlab T := ⟨ht, mem_univ _⟩
    change f.val (t, a + latticeVector n, s + ⟪k, latticeVector n⟫_ℝ) = f.val (t, a, s)
    rw [hf _ h₁ _, hf _ h₂ _]
    exact hper t ht n a

/-- The profile of period one under `ofPhaseIndependent f` is the profile of period one that
`HierarchyPeriodicProfile.ofPhaseIndependent` builds from `f`. -/
@[simp] theorem ofPhaseIndependent_val (f : HierarchySmoothProfile T E)
    (hf : HierarchyPeriodicProfile.PhaseIndependent f) (hper : LabelPeriodic f) :
    (ofPhaseIndependent (k := k) f hf hper).val =
      HierarchyPeriodicProfile.ofPhaseIndependent f hf := rfl

/-- Restriction of an actual periodic linear operator to twisted profiles. -/
def restrict (L : HierarchyPeriodicProfile T E →ₗ[ℝ] HierarchyPeriodicProfile T F)
    (hL : ∀ (f : HierarchyTwistedProfile T k E) n,
      Function.Periodic (L f.val).val.val (hierarchyLatticeShift k n)) :
    HierarchyTwistedProfile T k E →ₗ[ℝ] HierarchyTwistedProfile T k F :=
  L.restrict fun f hf => hL ⟨f, hf⟩

/-- The restricted operator acts on a twisted profile as the original operator acts on its
underlying profile of period one. -/
@[simp] theorem restrict_val (L : HierarchyPeriodicProfile T E →ₗ[ℝ] HierarchyPeriodicProfile T F)
    (hL : ∀ (f : HierarchyTwistedProfile T k E) n,
      Function.Periodic (L f.val).val.val (hierarchyLatticeShift k n))
    (f : HierarchyTwistedProfile T k E) : (restrict L hL f).val = L f.val := rfl

/-- Restriction of an actual periodic bilinear operator in both arguments. -/
def restrictBilinear
    (L : HierarchyPeriodicProfile T E →ₗ[ℝ] HierarchyPeriodicProfile T F →ₗ[ℝ] HierarchyPeriodicProfile T G)
    (hL : ∀ (f : HierarchyTwistedProfile T k E) (g : HierarchyTwistedProfile T k F) n,
      Function.Periodic (L f.val g.val).val.val (hierarchyLatticeShift k n)) :
    HierarchyTwistedProfile T k E →ₗ[ℝ] HierarchyTwistedProfile T k F →ₗ[ℝ] HierarchyTwistedProfile T k G where
  toFun f := restrict (L f.val) (hL f)
  map_add' f g := by
    apply LinearMap.ext
    intro h
    apply Subtype.ext
    change L (f.val + g.val) h.val = L f.val h.val + L g.val h.val
    rw [L.map_add, LinearMap.add_apply]
  map_smul' c f := by
    apply LinearMap.ext
    intro h
    apply Subtype.ext
    change L (c • f.val) h.val = c • L f.val h.val
    rw [L.map_smul, LinearMap.smul_apply]

/-- The restricted bilinear operator acts on two twisted profiles as the original operator acts
on their underlying profiles of period one. -/
@[simp] theorem restrictBilinear_val
    (L : HierarchyPeriodicProfile T E →ₗ[ℝ] HierarchyPeriodicProfile T F →ₗ[ℝ] HierarchyPeriodicProfile T G)
    (hL : ∀ (f : HierarchyTwistedProfile T k E) (g : HierarchyTwistedProfile T k F) n,
      Function.Periodic (L f.val g.val).val.val (hierarchyLatticeShift k n))
    (f : HierarchyTwistedProfile T k E) (g : HierarchyTwistedProfile T k F) :
    (restrictBilinear L hL f g).val = L f.val g.val := rfl

/-- The full within-slab derivative commutes with each twisted lattice shift. -/
theorem fderivWithin_twistedPeriodic (f : HierarchyTwistedProfile T k E) (n : Fin 3 → ℤ) :
    Function.Periodic (fderivWithin ℝ f.val.val.val (hierarchyProfileSlab T)) (hierarchyLatticeShift k n) := by
  intro x
  have heq : (fun y => f.val.val.val (y + hierarchyLatticeShift k n)) = f.val.val.val :=
    funext (twistedPeriodic f n)
  have hd := fderivWithin_comp_add_right (𝕜 := ℝ) (f := f.val.val.val)
    (s := hierarchyProfileSlab T) (x := x) (hierarchyLatticeShift k n)
  rw [heq, hierarchyLatticeShift_vadd_slab] at hd
  exact hd.symm

/-- The actual slab derivative as a linear map of twisted profiles. -/
def derivative (hT : 0 < T) :
    HierarchyTwistedProfile T k E →ₗ[ℝ] HierarchyTwistedProfile T k (HierarchyProfilePoint →L[ℝ] E) :=
  restrict (HierarchyPeriodicProfile.derivative hT) fun f => twisted_of_onSlab _ fun n x hx => by
    rw [HierarchyPeriodicProfile.derivative_val,
      HierarchySmoothProfile.derivative_apply hT f.val.val (add_hierarchyLatticeShift_mem_slab.mpr hx),
      HierarchySmoothProfile.derivative_apply hT f.val.val hx, fderivWithin_twistedPeriodic f n x]

/-- The derivative of a twisted profile is the derivative of its underlying profile of period
one. -/
@[simp] theorem derivative_val (hT : 0 < T) (f : HierarchyTwistedProfile T k E) :
    (derivative hT f).val = HierarchyPeriodicProfile.derivative hT f.val := rfl

/-- Bounded linear postcomposition preserves twisted periodicity. -/
def map (L : E →L[ℝ] F) : HierarchyTwistedProfile T k E →ₗ[ℝ] HierarchyTwistedProfile T k F :=
  restrict (HierarchyPeriodicProfile.map L) fun f => twisted_of_onSlab _ fun n x hx => by
    rw [HierarchyPeriodicProfile.map_val,
      HierarchySmoothProfile.map_apply L f.val.val (add_hierarchyLatticeShift_mem_slab.mpr hx),
      HierarchySmoothProfile.map_apply L f.val.val hx, twistedPeriodic f n x]

/-- Composing a twisted profile with a bounded linear map composes its underlying profile of
period one with that map. -/
@[simp] theorem map_val (L : E →L[ℝ] F) (f : HierarchyTwistedProfile T k E) :
    (map L f).val = HierarchyPeriodicProfile.map L f.val := rfl

/-- Pointwise application preserves twisted periodicity in both arguments. -/
def applyField : HierarchyTwistedProfile T k (E →L[ℝ] F) →ₗ[ℝ]
    HierarchyTwistedProfile T k E →ₗ[ℝ] HierarchyTwistedProfile T k F :=
  restrictBilinear HierarchyPeriodicProfile.applyField fun L f =>
    twisted_of_onSlab _ fun n x hx => by
      rw [HierarchyPeriodicProfile.applyField_val,
        HierarchySmoothProfile.applyField_eval L.val.val f.val.val (add_hierarchyLatticeShift_mem_slab.mpr hx),
        HierarchySmoothProfile.applyField_eval L.val.val f.val.val hx,
        twistedPeriodic L n x, twistedPeriodic f n x]

/-- The pointwise application of a twisted operator profile to a twisted profile is the
pointwise application of their underlying profiles of period one. -/
@[simp] theorem applyField_val (L : HierarchyTwistedProfile T k (E →L[ℝ] F))
    (f : HierarchyTwistedProfile T k E) :
    (applyField L f).val = HierarchyPeriodicProfile.applyField L.val f.val := rfl

end HierarchyTwistedProfile

end ProfileSpace

namespace HierarchyTwistedProfile

variable {T : ℝ} {k : Vec3}

/-- On the slab, the pointwise application of a twisted operator profile to a twisted profile
takes the value of the operator at the value of the profile. -/
theorem applyField_eval {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : HierarchyTwistedProfile T k (E →L[ℝ] F))
    (f : HierarchyTwistedProfile T k E)
    {x : HierarchyProfilePoint} (hx : x ∈ hierarchyProfileSlab T) :
    (applyField A f).val.val.val x = A.val.val.val x (f.val.val.val x) := by
  rw [applyField_val, HierarchyPeriodicProfile.applyField_val,
    HierarchySmoothProfile.applyField_eval _ _ hx]

local notation "VP" => HierarchyTwistedProfile T k Vec3
local notation "SP" => HierarchyTwistedProfile T k ℝ
local notation "VPmap" => HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3)

private theorem phaseMean_translate {f : ℝ → Vec3} (hper : Function.Periodic f 1) (b : ℝ) :
    phaseMean (fun s => f (s + b)) = phaseMean f := by
  unfold phaseMean
  rw [intervalIntegral.integral_comp_add_right]
  simpa only [zero_add, add_comm (1 : ℝ) b] using hper.intervalIntegral_add_eq b 0

/-- Integrating over a full phase removes the twist and gives a genuinely
label-periodic field for the torus mean solver. -/
theorem average_labelPeriodic (hT : 0 < T) (f : VP) :
    LabelPeriodic (HierarchySmoothProfile.profilePhaseAverage hT f.val.val) := by
  intro t ht n a
  have h₁ : (t, a + latticeVector n, (0 : ℝ)) ∈ hierarchyProfileSlab T := ⟨ht, mem_univ _⟩
  have h₂ : (t, a, (0 : ℝ)) ∈ hierarchyProfileSlab T := ⟨ht, mem_univ _⟩
  change (HierarchySmoothProfile.profilePhaseAverage hT f.val.val).val (t, a + latticeVector n, 0) =
    (HierarchySmoothProfile.profilePhaseAverage hT f.val.val).val (t, a, 0)
  rw [HierarchySmoothProfile.profilePhaseAverage_apply hT f.val.val h₁,
    HierarchySmoothProfile.profilePhaseAverage_apply hT f.val.val h₂]
  calc
    _ = phaseMean (fun s => f.val.val.val
        (t, a + latticeVector n, s + ⟪k, latticeVector n⟫_ℝ)) :=
      (phaseMean_translate (HierarchyPeriodicProfile.phasePeriodic f.val t (a + latticeVector n))
        ⟪k, latticeVector n⟫_ℝ).symm
    _ = _ := congrArg phaseMean (funext fun s => twistedSlice f t a s n)

/-- The concrete phase average closes the twisted space. -/
def profilePhaseAverage (hT : 0 < T) : VP →ₗ[ℝ] VP :=
  restrict (HierarchyPeriodicProfile.profilePhaseAverage hT) fun f =>
    (ofPhaseIndependent (k := k) _
      (HierarchyPeriodicProfile.profilePhaseAverage_independent hT f.val.val)
      (average_labelPeriodic hT f)).property

/-- The phase average of a twisted profile is the phase average of its underlying profile of
period one. -/
@[simp] theorem profilePhaseAverage_val (hT : 0 < T) (f : VP) :
    (profilePhaseAverage hT f).val = HierarchyPeriodicProfile.profilePhaseAverage hT f.val := rfl

/-- For twisted coefficient profiles `G`, `M`, `κ` and a twisted profile `f`, the profile
`(∂ₜ + M) f`, computed among the profiles of period one, is invariant under every lattice
shift. -/
theorem material_twisted (hT : 0 < T) (G M : VPmap) (κ f : VP) :
    ∀ n : Fin 3 → ℤ, Function.Periodic
      ((HierarchyPeriodicProfile.periodicHierarchyOperators hT G.val M.val κ.val).material f.val).val.val
      (hierarchyLatticeShift k n) := by
  apply twisted_of_onSlab
  intro n x hx
  have hx' := (add_hierarchyLatticeShift_mem_slab (k := k) (n := n)).mpr hx
  rw [HierarchyPeriodicProfile.periodicHierarchyOperators_material_val,
    HierarchySmoothProfile.hierarchyConcreteOperators_material_apply hT G.val.val M.val.val κ.val.val
      f.val.val hx',
    HierarchySmoothProfile.hierarchyConcreteOperators_material_apply hT G.val.val M.val.val κ.val.val
      f.val.val hx,
    fderivWithin_twistedPeriodic f n x, twistedPeriodic M n x, twistedPeriodic f n x]

/-- For twisted coefficient profiles and a twisted pressure profile `p`, the label gradient of
`p`, computed among the profiles of period one, is invariant under every lattice shift. -/
theorem labelGradient_twisted (hT : 0 < T) (G M : VPmap) (κ : VP) (p : SP) :
    ∀ n : Fin 3 → ℤ, Function.Periodic
      ((HierarchyPeriodicProfile.periodicHierarchyOperators hT G.val M.val κ.val).labelGrad p.val).val.val
      (hierarchyLatticeShift k n) := by
  apply twisted_of_onSlab
  intro n x hx
  have hx' := (add_hierarchyLatticeShift_mem_slab (k := k) (n := n)).mpr hx
  rw [HierarchyPeriodicProfile.periodicHierarchyOperators_labelGrad_val]
  change (HierarchySmoothProfile.labelGradient hT G.val.val p.val.val).val
    (x + hierarchyLatticeShift k n) =
      (HierarchySmoothProfile.labelGradient hT G.val.val p.val.val).val x
  rw [HierarchySmoothProfile.labelGradient_apply hT G.val.val p.val.val hx',
    HierarchySmoothProfile.labelGradient_apply hT G.val.val p.val.val hx]
  simp only [fderivWithin_twistedPeriodic p n x, twistedPeriodic G n x]

/-- For twisted coefficient profiles and a twisted pressure profile `p`, the phase gradient
`κ ∂ₛp`, computed among the profiles of period one, is invariant under every lattice shift. -/
theorem phaseGradient_twisted (hT : 0 < T) (G M : VPmap) (κ : VP) (p : SP) :
    ∀ n : Fin 3 → ℤ, Function.Periodic
      ((HierarchyPeriodicProfile.periodicHierarchyOperators hT G.val M.val κ.val).phaseGrad p.val).val.val
      (hierarchyLatticeShift k n) := by
  apply twisted_of_onSlab
  intro n x hx
  have hx' := (add_hierarchyLatticeShift_mem_slab (k := k) (n := n)).mpr hx
  rw [HierarchyPeriodicProfile.periodicHierarchyOperators_phaseGrad_val]
  change (HierarchySmoothProfile.phaseGradient hT κ.val.val p.val.val).val
    (x + hierarchyLatticeShift k n) =
      (HierarchySmoothProfile.phaseGradient hT κ.val.val p.val.val).val x
  rw [HierarchySmoothProfile.phaseGradient_apply hT κ.val.val p.val.val hx',
    HierarchySmoothProfile.phaseGradient_apply hT κ.val.val p.val.val hx,
    fderivWithin_twistedPeriodic p n x, twistedPeriodic κ n x]

/-- For twisted coefficient profiles and twisted profiles `f`, `g`, the label advection
`(f·d) g`, computed among the profiles of period one, is invariant under every lattice shift. -/
theorem labelAdvection_twisted (hT : 0 < T) (G M : VPmap) (κ f g : VP) :
    ∀ n : Fin 3 → ℤ, Function.Periodic
      ((HierarchyPeriodicProfile.periodicHierarchyOperators hT G.val M.val κ.val).labelAdv f.val g.val).val.val
      (hierarchyLatticeShift k n) := by
  apply twisted_of_onSlab
  intro n x hx
  have hx' := (add_hierarchyLatticeShift_mem_slab (k := k) (n := n)).mpr hx
  rw [HierarchyPeriodicProfile.periodicHierarchyOperators_labelAdv_val]
  let D := HierarchySmoothProfile.labelDirections G.val.val
  change (HierarchySmoothProfile.advect hT D f.val.val g.val.val).val
    (x + hierarchyLatticeShift k n) = (HierarchySmoothProfile.advect hT D f.val.val g.val.val).val x
  rw [HierarchySmoothProfile.advect_apply hT D f.val.val g.val.val hx',
    HierarchySmoothProfile.advect_apply hT D f.val.val g.val.val hx]
  dsimp only [D]
  rw [HierarchySmoothProfile.labelDirections_apply G.val.val f.val.val hx',
    HierarchySmoothProfile.labelDirections_apply G.val.val f.val.val hx,
    fderivWithin_twistedPeriodic g n x, twistedPeriodic G n x, twistedPeriodic f n x]

/-- For twisted coefficient profiles and twisted profiles `f`, `g`, the phase advection
`(f·κ) ∂ₛg`, computed among the profiles of period one, is invariant under every lattice
shift. -/
theorem phaseAdvection_twisted (hT : 0 < T) (G M : VPmap) (κ f g : VP) :
    ∀ n : Fin 3 → ℤ, Function.Periodic
      ((HierarchyPeriodicProfile.periodicHierarchyOperators hT G.val M.val κ.val).phaseAdv f.val g.val).val.val
      (hierarchyLatticeShift k n) := by
  apply twisted_of_onSlab
  intro n x hx
  have hx' := (add_hierarchyLatticeShift_mem_slab (k := k) (n := n)).mpr hx
  rw [HierarchyPeriodicProfile.periodicHierarchyOperators_phaseAdv_val]
  let D := HierarchySmoothProfile.phaseDirections κ.val.val
  change (HierarchySmoothProfile.advect hT D f.val.val g.val.val).val
    (x + hierarchyLatticeShift k n) = (HierarchySmoothProfile.advect hT D f.val.val g.val.val).val x
  rw [HierarchySmoothProfile.advect_apply hT D f.val.val g.val.val hx',
    HierarchySmoothProfile.advect_apply hT D f.val.val g.val.val hx]
  dsimp only [D]
  rw [HierarchySmoothProfile.phaseDirections_apply κ.val.val f.val.val hx',
    HierarchySmoothProfile.phaseDirections_apply κ.val.val f.val.val hx,
    fderivWithin_twistedPeriodic g n x, twistedPeriodic κ n x, twistedPeriodic f n x]

/-- The actual material, pressure-gradient and advection maps act on
twisted profiles. The coframe, material matrix and wave vector can enter
from `ofPhaseIndependent` when they are periodic in the labels. For twisted coefficient
profiles `G` (the inverse deformation), `M` (the strain) and `κ` (the wave vector), this is the
record of the six operators of the expansion on twisted profiles: `material` is `∂ₜ + M`,
`labelGrad` is the label gradient `d` formed with `G`, `phaseGrad` is `κ ∂ₛ`, `labelAdv` is
`(Z, Z') ↦ (Z·d) Z'`, `phaseAdv` is `(Z, Y) ↦ (Z·κ) ∂ₛY`, and `average` is the phase average.
Each is the operator on profiles of period one, restricted to the twisted profiles. The
recursion of the expansion over a parent, its supports, its symmetry and its norms are stated
for these operators. -/
def twistedHierarchyOperators (hT : 0 < T) (G M : VPmap) (κ : VP) : HierarchyOperators VP SP :=
  let A := HierarchyPeriodicProfile.periodicHierarchyOperators hT G.val M.val κ.val
  { material := restrict A.material (material_twisted hT G M κ)
    labelGrad := restrict A.labelGrad (labelGradient_twisted hT G M κ)
    phaseGrad := restrict A.phaseGrad (phaseGradient_twisted hT G M κ)
    labelAdv := restrictBilinear A.labelAdv (labelAdvection_twisted hT G M κ)
    phaseAdv := restrictBilinear A.phaseAdv (phaseAdvection_twisted hT G M κ)
    average := profilePhaseAverage hT }

/-- The operator `∂ₜ + M` on twisted profiles is the one on profiles of period one, applied to
the underlying profile. -/
@[simp] theorem twistedHierarchyOperators_material_val (hT : 0 < T) (G M : VPmap) (κ f : VP) :
    ((twistedHierarchyOperators hT G M κ).material f).val =
      (HierarchyPeriodicProfile.periodicHierarchyOperators hT G.val M.val κ.val).material f.val := rfl

/-- The label gradient on twisted profiles is the one on profiles of period one, applied to the
underlying profile. -/
@[simp] theorem twistedHierarchyOperators_labelGrad_val (hT : 0 < T) (G M : VPmap) (κ : VP) (p : SP) :
    ((twistedHierarchyOperators hT G M κ).labelGrad p).val =
      (HierarchyPeriodicProfile.periodicHierarchyOperators hT G.val M.val κ.val).labelGrad p.val := rfl

/-- The phase gradient on twisted profiles is the one on profiles of period one, applied to the
underlying profile. -/
@[simp] theorem twistedHierarchyOperators_phaseGrad_val (hT : 0 < T) (G M : VPmap) (κ : VP) (p : SP) :
    ((twistedHierarchyOperators hT G M κ).phaseGrad p).val =
      (HierarchyPeriodicProfile.periodicHierarchyOperators hT G.val M.val κ.val).phaseGrad p.val := rfl

/-- The label advection on twisted profiles is the one on profiles of period one, applied to
the underlying profiles. -/
@[simp] theorem twistedHierarchyOperators_labelAdv_val (hT : 0 < T) (G M : VPmap) (κ f g : VP) :
    ((twistedHierarchyOperators hT G M κ).labelAdv f g).val =
      (HierarchyPeriodicProfile.periodicHierarchyOperators hT G.val M.val κ.val).labelAdv f.val g.val := rfl

/-- The phase advection on twisted profiles is the one on profiles of period one, applied to
the underlying profiles. -/
@[simp] theorem twistedHierarchyOperators_phaseAdv_val (hT : 0 < T) (G M : VPmap) (κ f g : VP) :
    ((twistedHierarchyOperators hT G M κ).phaseAdv f g).val =
      (HierarchyPeriodicProfile.periodicHierarchyOperators hT G.val M.val κ.val).phaseAdv f.val g.val := rfl

/-- The phase average on twisted profiles is the one on profiles of period one, applied to the
underlying profile. -/
@[simp] theorem twistedHierarchyOperators_average_val (hT : 0 < T) (G M : VPmap) (κ f : VP) :
    ((twistedHierarchyOperators hT G M κ).average f).val =
      (HierarchyPeriodicProfile.periodicHierarchyOperators hT G.val M.val κ.val).average f.val := rfl

/-- A hierarchy average is a phase-independent, label-periodic mean profile: for every twisted
profile `f`, the phase average of `f` does not depend on the phase on the slab, and at each
time of `[0, T]` it is periodic in the label. So the sources of the mean equations, which are
phase averages, are fields on the torus of labels, to which the endpoint problem applies. The
first part holds for every profile of period one; the second is `average_labelPeriodic`. -/
theorem average_is_mean (hT : 0 < T) (G M : VPmap) (κ f : VP) :
    let mean := ((twistedHierarchyOperators hT G M κ).average f).val.val
    HierarchyPeriodicProfile.PhaseIndependent mean ∧ LabelPeriodic mean :=
  ⟨HierarchyPeriodicProfile.profilePhaseAverage_independent hT f.val.val,
    average_labelPeriodic hT f⟩

/-- A twisted profile `u` that is perpendicular to the wave vector `κ` at every point of the
slab advects no phase: `(u·κ) ∂ₛv = 0` for every `v`. In the expansion this is why no
oscillation `V_i` appears as the advecting field of a phase advection. -/
theorem phaseAdv_eq_zero_of_transverse (hT : 0 < T) (G M : VPmap) (κ u v : VP)
    (hu : ∀ x ∈ hierarchyProfileSlab T, ⟪κ.val.val.val x, u.val.val.val x⟫_ℝ = 0) :
    (twistedHierarchyOperators hT G M κ).phaseAdv u v = 0 :=
  Subtype.ext
    (HierarchyPeriodicProfile.phaseAdv_eq_zero_of_transverse hT G.val M.val κ.val u.val v.val hu)

/-- The phase average of the phase average of a twisted profile is its phase average. -/
theorem average_idempotent (hT : 0 < T) (G M : VPmap) (κ f : VP) :
    let A := twistedHierarchyOperators hT G M κ
    A.average (A.average f) = A.average f :=
  Subtype.ext (HierarchyPeriodicProfile.average_idempotent hT G.val M.val κ.val f.val)

/-- If the wave vector `κ` does not depend on the phase and the twisted profile `B` is fixed by
the phase average, then the phase average of `(B·κ) ∂ₛY` is zero for every twisted profile `Y`:
the factor `B·κ` has no phase, and the phase derivative of a profile of period one has zero
average. In the paper this is the remark that every term of the supplementary source (5.28)
has zero phase average. -/
theorem average_meanPhaseAdv (hT : 0 < T) (G M : VPmap) (κ B Y : VP)
    (hκ : HierarchyPeriodicProfile.PhaseIndependent κ.val.val)
    (hB : (twistedHierarchyOperators hT G M κ).average B = B) :
    let A := twistedHierarchyOperators hT G M κ
    A.average (A.phaseAdv B Y) = 0 :=
  Subtype.ext (HierarchyPeriodicProfile.average_meanPhaseAdv hT G.val M.val κ.val hκ B.val Y.val
    (congrArg Subtype.val hB))

end HierarchyTwistedProfile

/-- The joint reflection fixes time and reverses both label and phase. -/
def hierarchyProfileReflection : HierarchyProfilePoint →L[ℝ] HierarchyProfilePoint :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (-(ContinuousLinearMap.id ℝ (Vec3 × ℝ)))

/-- The reflection sends the point `(t, a, s)` to `(t, -a, -s)`. -/
@[simp] theorem hierarchyProfileReflection_apply (x : HierarchyProfilePoint) :
    hierarchyProfileReflection x = (x.1, -x.2.1, -x.2.2) := rfl

/-- The reflected point lies in the slab exactly when the point does, because the reflection
does not change the time. -/
@[simp] theorem hierarchyProfileReflection_mem_slab {T : ℝ} {x : HierarchyProfilePoint} :
    hierarchyProfileReflection x ∈ hierarchyProfileSlab T ↔ x ∈ hierarchyProfileSlab T := by
  simp [hierarchyProfileSlab]

/-- The reflected profile has sign -1 for velocity and sign +1
for pressure and even label coefficients. Precisely, `f` has the sign `sign` when
`f(t, -a, -s) = sign • f(t, a, s)` at every point. In the paper the leading wave `A_1 = g 𝐚 F_h`
changes sign under this reflection and the coefficients `D_a X`, `M`, `κ` of an odd parent are
even; the expansion keeps these signs, and a velocity profile of sign `-1` is read as an odd
field on the torus. -/
def HierarchyProfileReflectionParity {E : Type*} [SMul ℝ E]
    (sign : ℝ) (f : HierarchyProfilePoint → E) : Prop :=
  ∀ x, f (hierarchyProfileReflection x) = sign • f x

/-- If `f` has the period `d` and the reflection sends `d` to `-d`, then `f` composed with the
reflection has the period `d`. This applies to the phase period and to every lattice shift, so
the reflected twisted profile is a twisted profile. -/
theorem periodic_comp_hierarchyProfileReflection {E : Type*}
    {f : HierarchyProfilePoint → E} {d : HierarchyProfilePoint}
    (hD : hierarchyProfileReflection d = -d) (hf : Function.Periodic f d) :
    Function.Periodic (fun x => f (hierarchyProfileReflection x)) d := by
  intro x
  change f (hierarchyProfileReflection (x + d)) = f (hierarchyProfileReflection x)
  rw [map_add, hD, ← sub_eq_add_neg]
  exact hf.sub_eq _

namespace HierarchyTwistedProfile

variable {T : ℝ} {k : Vec3}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Reflection is an actual linear self-map on the twisted profile space. -/
def reflection : HierarchyTwistedProfile T k E →ₗ[ℝ] HierarchyTwistedProfile T k E where
  toFun f := by
    let fR (x : HierarchyProfilePoint) := f.val.val.val (hierarchyProfileReflection x)
    have hreg : ContDiffOn ℝ ∞ fR (hierarchyProfileSlab T) :=
      (HierarchySmoothProfile.smooth f.val.val).comp hierarchyProfileReflection.contDiff.contDiffOn
        (fun _ hx => hierarchyProfileReflection_mem_slab.mpr hx)
    have hout : ∀ x ∉ hierarchyProfileSlab T, fR x = 0 := fun x hx =>
      HierarchySmoothProfile.eq_zero_outside f.val.val
        (fun hx' => hx (hierarchyProfileReflection_mem_slab.mp hx'))
    let fSmooth : HierarchySmoothProfile T E := ⟨fR, hreg, hout⟩
    let fPeriodic : HierarchyPeriodicProfile T E := ⟨fSmooth,
      periodic_comp_hierarchyProfileReflection (by simp [hierarchyPhasePeriod])
        (HierarchyPeriodicProfile.periodic f.val)⟩
    exact ⟨fPeriodic, fun n =>
      periodic_comp_hierarchyProfileReflection (by simp [hierarchyLatticeShift]) (twistedPeriodic f n)⟩
  map_add' f g := by
    apply HierarchyTwistedProfile.ext
    intro x _
    rfl
  map_smul' c f := by
    apply HierarchyTwistedProfile.ext
    intro x _
    rfl

/-- The reflected twisted profile at a point is the profile at the reflected point. -/
@[simp] theorem reflection_eval (f : HierarchyTwistedProfile T k E) (x : HierarchyProfilePoint) :
    (reflection f).val.val.val x = f.val.val.val (hierarchyProfileReflection x) := rfl

end HierarchyTwistedProfile

/-- Differentiating reflection on the closed slab preserves the time
direction and reverses every slow label and fast phase direction. In detail: let `T > 0` and
let the smooth profile `f` have the sign `sign` under the reflection. Then at every point `x`
of the slab and for every direction `d`, the derivative of `f` within the slab at the reflected
point, in the reflected direction, is `sign` times the derivative at `x` in the direction `d`.
The rules of signs for the operators of the expansion follow from it, a time direction being
fixed by the reflection and a label or phase direction being reversed. The proof differentiates
the identity `f ∘ ρ = sign • f`, where `ρ` is the reflection. -/
theorem fderivWithin_hierarchyProfileReflection {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T sign : ℝ} (hT : 0 < T)
    (f : HierarchySmoothProfile T E) (hf : HierarchyProfileReflectionParity sign f.val)
    {x : HierarchyProfilePoint} (hx : x ∈ hierarchyProfileSlab T) (d : HierarchyProfilePoint) :
    fderivWithin ℝ f.val (hierarchyProfileSlab T) (hierarchyProfileReflection x)
        (hierarchyProfileReflection d) =
      sign • fderivWithin ℝ f.val (hierarchyProfileSlab T) x d := by
  have hxR := hierarchyProfileReflection_mem_slab.mpr hx
  have hd := (HierarchySmoothProfile.smooth f).differentiableOn (by simp)
  have hUnique := uniqueDiffOn_hierarchyProfileSlab hT x hx
  have h := ((hd _ hxR).hasFDerivWithinAt.comp x hierarchyProfileReflection.hasFDerivAt.hasFDerivWithinAt
    (fun _ hy => hierarchyProfileReflection_mem_slab.mpr hy)).fderivWithin hUnique
  change fderivWithin ℝ (fun y => f.val (hierarchyProfileReflection y)) (hierarchyProfileSlab T) x =
    (fderivWithin ℝ f.val (hierarchyProfileSlab T) (hierarchyProfileReflection x)).comp
      hierarchyProfileReflection at h
  rw [funext hf] at h
  change fderivWithin ℝ (sign • f.val) (hierarchyProfileSlab T) x = _ at h
  rw [fderivWithin_const_smul hUnique (hd x hx) sign] at h
  exact (congrArg (fun A : HierarchyProfilePoint →L[ℝ] E => A d) h).symm

/-- The unreflected direction of a spatial derivative reverses the
profile sign at the reflected point. -/
theorem fderivWithin_hierarchyProfileReflection_of_reversed {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T sign : ℝ} (hT : 0 < T)
    (f : HierarchySmoothProfile T E) (hf : HierarchyProfileReflectionParity sign f.val)
    {x : HierarchyProfilePoint} (hx : x ∈ hierarchyProfileSlab T)
    {d : HierarchyProfilePoint} (hd : hierarchyProfileReflection d = -d) :
    fderivWithin ℝ f.val (hierarchyProfileSlab T) (hierarchyProfileReflection x) d =
      (-sign) • fderivWithin ℝ f.val (hierarchyProfileSlab T) x d := by
  have h := fderivWithin_hierarchyProfileReflection hT f hf hx d
  rw [hd, map_neg] at h
  simpa only [neg_neg, neg_smul] using congrArg Neg.neg h

private theorem reflectionParity_of_onSlab {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T sign : ℝ} (f : HierarchySmoothProfile T E)
    (h : ∀ x ∈ hierarchyProfileSlab T,
      f.val (hierarchyProfileReflection x) = sign • f.val x) :
    HierarchyProfileReflectionParity sign f.val := by
  intro x
  by_cases hx : x ∈ hierarchyProfileSlab T
  · exact h x hx
  · rw [HierarchySmoothProfile.eq_zero_outside f
      (fun hr => hx (hierarchyProfileReflection_mem_slab.mp hr)),
      HierarchySmoothProfile.eq_zero_outside f hx, smul_zero]

namespace HierarchyTwistedProfile

variable {T : ℝ} {k : Vec3}

local notation "VP" => HierarchyTwistedProfile T k Vec3
local notation "SP" => HierarchyTwistedProfile T k ℝ
local notation "VPmap" => HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3)

/-- The material derivative preserves the reflection sign with an even
material matrix: if `M` is even under the reflection and the twisted profile `f` has the sign
`sign`, then `(∂ₜ + M) f` has the sign `sign`. -/
theorem material_reflectionParity (hT : 0 < T) (G M : VPmap) (κ f : VP) (sign : ℝ)
    (hM : HierarchyProfileReflectionParity 1 M.val.val.val)
    (hf : HierarchyProfileReflectionParity sign f.val.val.val) :
    HierarchyProfileReflectionParity sign
      ((twistedHierarchyOperators hT G M κ).material f).val.val.val := by
  apply reflectionParity_of_onSlab
  intro x hx
  have hxR := hierarchyProfileReflection_mem_slab.mpr hx
  have htime := fderivWithin_hierarchyProfileReflection hT f.val.val hf hx (1, 0, 0)
  have hdir : hierarchyProfileReflection ((1, 0, 0) : HierarchyProfilePoint) = (1, 0, 0) := by simp
  rw [hdir] at htime
  rw [twistedHierarchyOperators_material_val, HierarchyPeriodicProfile.periodicHierarchyOperators_material_val,
    HierarchySmoothProfile.hierarchyConcreteOperators_material_apply hT G.val.val M.val.val κ.val.val
      f.val.val hxR,
    HierarchySmoothProfile.hierarchyConcreteOperators_material_apply hT G.val.val M.val.val κ.val.val
      f.val.val hx,
    htime, hM x, one_smul, hf x, map_smul, smul_add]

/-- The label pressure gradient reverses the reflection sign with an even coframe: if `G` is
even under the reflection and the pressure profile `p` has the sign `sign`, then its label
gradient has the sign `-sign`. -/
theorem labelGrad_reflectionParity (hT : 0 < T) (G M : VPmap) (κ : VP) (p : SP) (sign : ℝ)
    (hG : HierarchyProfileReflectionParity 1 G.val.val.val)
    (hp : HierarchyProfileReflectionParity sign p.val.val.val) :
    HierarchyProfileReflectionParity (-sign)
      ((twistedHierarchyOperators hT G M κ).labelGrad p).val.val.val := by
  apply reflectionParity_of_onSlab
  intro x hx
  have hxR := hierarchyProfileReflection_mem_slab.mpr hx
  rw [twistedHierarchyOperators_labelGrad_val,
    HierarchyPeriodicProfile.periodicHierarchyOperators_labelGrad_val]
  change (HierarchySmoothProfile.labelGradient hT G.val.val p.val.val).val (hierarchyProfileReflection x) =
    (-sign) • (HierarchySmoothProfile.labelGradient hT G.val.val p.val.val).val x
  rw [HierarchySmoothProfile.labelGradient_apply hT G.val.val p.val.val hxR,
    HierarchySmoothProfile.labelGradient_apply hT G.val.val p.val.val hx, hG x, one_smul,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderivWithin_hierarchyProfileReflection_of_reversed hT p.val.val hp hx (by simp)]
  exact smul_assoc _ _ _

/-- The fast pressure gradient reverses the reflection sign with an
even transported wave vector: if `κ` is even under the reflection and the pressure profile `p`
has the sign `sign`, then `κ ∂ₛp` has the sign `-sign`. -/
theorem phaseGrad_reflectionParity (hT : 0 < T) (G M : VPmap) (κ : VP) (p : SP) (sign : ℝ)
    (hκ : HierarchyProfileReflectionParity 1 κ.val.val.val)
    (hp : HierarchyProfileReflectionParity sign p.val.val.val) :
    HierarchyProfileReflectionParity (-sign)
      ((twistedHierarchyOperators hT G M κ).phaseGrad p).val.val.val := by
  apply reflectionParity_of_onSlab
  intro x hx
  have hxR := hierarchyProfileReflection_mem_slab.mpr hx
  rw [twistedHierarchyOperators_phaseGrad_val,
    HierarchyPeriodicProfile.periodicHierarchyOperators_phaseGrad_val]
  change (HierarchySmoothProfile.phaseGradient hT κ.val.val p.val.val).val (hierarchyProfileReflection x) =
    (-sign) • (HierarchySmoothProfile.phaseGradient hT κ.val.val p.val.val).val x
  rw [HierarchySmoothProfile.phaseGradient_apply hT κ.val.val p.val.val hxR,
    HierarchySmoothProfile.phaseGradient_apply hT κ.val.val p.val.val hx, hκ x, one_smul,
    fderivWithin_hierarchyProfileReflection_of_reversed hT p.val.val hp hx (by simp)]
  exact smul_assoc _ _ _

/-- Label advection has sign minus the product of the two profile signs: if `G` is even under
the reflection and the twisted profiles `f` and `g` have the signs `signF` and `signG`, then
`(f·d) g` has the sign `-(signF * signG)`. Two velocities of sign `-1` give a term of sign `-1`,
as the momentum equation needs. -/
theorem labelAdv_reflectionParity (hT : 0 < T) (G M : VPmap) (κ f g : VP) (signF signG : ℝ)
    (hG : HierarchyProfileReflectionParity 1 G.val.val.val)
    (hf : HierarchyProfileReflectionParity signF f.val.val.val)
    (hg : HierarchyProfileReflectionParity signG g.val.val.val) :
    HierarchyProfileReflectionParity (-(signF * signG))
      ((twistedHierarchyOperators hT G M κ).labelAdv f g).val.val.val := by
  apply reflectionParity_of_onSlab
  intro x hx
  have hxR := hierarchyProfileReflection_mem_slab.mpr hx
  rw [twistedHierarchyOperators_labelAdv_val, HierarchyPeriodicProfile.periodicHierarchyOperators_labelAdv_val]
  let D := HierarchySmoothProfile.labelDirections G.val.val
  change (HierarchySmoothProfile.advect hT D f.val.val g.val.val).val (hierarchyProfileReflection x) =
    (-(signF * signG)) • (HierarchySmoothProfile.advect hT D f.val.val g.val.val).val x
  rw [HierarchySmoothProfile.advect_apply hT D f.val.val g.val.val hxR,
    HierarchySmoothProfile.advect_apply hT D f.val.val g.val.val hx]
  dsimp only [D]
  rw [HierarchySmoothProfile.labelDirections_apply G.val.val f.val.val hxR,
    HierarchySmoothProfile.labelDirections_apply G.val.val f.val.val hx,
    hG x, one_smul, hf x, map_smul]
  let a := G.val.val.val x (f.val.val.val x)
  have hdir : ((0, signF • a, 0) : HierarchyProfilePoint) =
      signF • ((0, a, 0) : HierarchyProfilePoint) := by simp
  change fderivWithin ℝ g.val.val.val (hierarchyProfileSlab T) (hierarchyProfileReflection x)
      (0, signF • a, 0) =
    (-(signF * signG)) • fderivWithin ℝ g.val.val.val (hierarchyProfileSlab T) x (0, a, 0)
  rw [hdir, map_smul,
    fderivWithin_hierarchyProfileReflection_of_reversed hT g.val.val hg hx (by simp),
    smul_smul, mul_neg]

/-- Fast phase advection has sign minus the product of the profile signs: if `κ` is even under
the reflection and the twisted profiles `f` and `g` have the signs `signF` and `signG`, then
`(f·κ) ∂ₛg` has the sign `-(signF * signG)`. -/
theorem phaseAdv_reflectionParity (hT : 0 < T) (G M : VPmap) (κ f g : VP) (signF signG : ℝ)
    (hκ : HierarchyProfileReflectionParity 1 κ.val.val.val)
    (hf : HierarchyProfileReflectionParity signF f.val.val.val)
    (hg : HierarchyProfileReflectionParity signG g.val.val.val) :
    HierarchyProfileReflectionParity (-(signF * signG))
      ((twistedHierarchyOperators hT G M κ).phaseAdv f g).val.val.val := by
  apply reflectionParity_of_onSlab
  intro x hx
  have hxR := hierarchyProfileReflection_mem_slab.mpr hx
  rw [twistedHierarchyOperators_phaseAdv_val, HierarchyPeriodicProfile.periodicHierarchyOperators_phaseAdv_val]
  let D := HierarchySmoothProfile.phaseDirections κ.val.val
  change (HierarchySmoothProfile.advect hT D f.val.val g.val.val).val (hierarchyProfileReflection x) =
    (-(signF * signG)) • (HierarchySmoothProfile.advect hT D f.val.val g.val.val).val x
  rw [HierarchySmoothProfile.advect_apply hT D f.val.val g.val.val hxR,
    HierarchySmoothProfile.advect_apply hT D f.val.val g.val.val hx]
  dsimp only [D]
  rw [HierarchySmoothProfile.phaseDirections_apply κ.val.val f.val.val hxR,
    HierarchySmoothProfile.phaseDirections_apply κ.val.val f.val.val hx,
    hκ x, one_smul, hf x, real_inner_smul_right]
  let c := ⟪κ.val.val.val x, f.val.val.val x⟫_ℝ
  have hdir : ((0, 0, signF * c) : HierarchyProfilePoint) =
      signF • ((0, 0, c) : HierarchyProfilePoint) := by simp
  change fderivWithin ℝ g.val.val.val (hierarchyProfileSlab T) (hierarchyProfileReflection x)
      (0, 0, signF * c) =
    (-(signF * signG)) • fderivWithin ℝ g.val.val.val (hierarchyProfileSlab T) x (0, 0, c)
  rw [hdir, map_smul,
    fderivWithin_hierarchyProfileReflection_of_reversed hT g.val.val hg hx (by simp),
    smul_smul, mul_neg]

private theorem phaseMean_reflect {f : ℝ → Vec3} (hf : Function.Periodic f 1) :
    phaseMean (fun s => f (-s)) = phaseMean f := by
  unfold phaseMean
  rw [intervalIntegral.integral_comp_neg, neg_zero]
  simpa only [neg_add_cancel, zero_add] using hf.intervalIntegral_add_eq (-1) 0

/-- The full-period phase average preserves reflection parity: if the twisted profile `f` has
the sign `sign` under the reflection, so has its phase average. The average over a period of
`s ↦ f(t, a, -s)` equals the average of `s ↦ f(t, a, s)`. -/
theorem average_reflectionParity (hT : 0 < T) (f : VP) (sign : ℝ)
    (hf : HierarchyProfileReflectionParity sign f.val.val.val) :
    HierarchyProfileReflectionParity sign (profilePhaseAverage hT f).val.val.val := by
  apply reflectionParity_of_onSlab
  intro x hx
  have hxR := hierarchyProfileReflection_mem_slab.mpr hx
  change (HierarchySmoothProfile.profilePhaseAverage hT f.val.val).val (hierarchyProfileReflection x) =
    sign • (HierarchySmoothProfile.profilePhaseAverage hT f.val.val).val x
  rw [HierarchySmoothProfile.profilePhaseAverage_apply hT f.val.val hxR,
    HierarchySmoothProfile.profilePhaseAverage_apply hT f.val.val hx]
  simp only [hierarchyProfileReflection_apply]
  have herr (s : ℝ) :
      f.val.val.val (x.1, -x.2.1, s) = sign • f.val.val.val (x.1, x.2.1, -s) := by
    simpa only [hierarchyProfileReflection_apply, neg_neg] using hf (x.1, x.2.1, -s)
  rw [funext herr, phaseMean_const_smul,
    phaseMean_reflect (HierarchyPeriodicProfile.phasePeriodic f.val x.1 x.2.1)]

/-- A twisted profile has a reflection parity as soon as it has that parity on the profile slab. -/
theorem reflectionParity_of_onSlab {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : HierarchyTwistedProfile T k E} {sign : ℝ}
    (h : ∀ z ∈ hierarchyProfileSlab T,
      f.val.val.val (hierarchyProfileReflection z) = sign • f.val.val.val z) :
    HierarchyProfileReflectionParity sign f.val.val.val := by
  intro z
  by_cases hz : z ∈ hierarchyProfileSlab T
  · exact h z hz
  · rw [HierarchySmoothProfile.eq_zero_outside f.val.val
      (fun hz' => hz (hierarchyProfileReflection_mem_slab.mp hz')),
      HierarchySmoothProfile.eq_zero_outside f.val.val hz, smul_zero]

end HierarchyTwistedProfile

end

end TorusEuler
