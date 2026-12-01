/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchyPeriodicProfiles.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.ConcreteOperators

/-!
# Profiles of period one in the phase, and the operators of the expansion on them

We define the space `TorusEuler.HierarchyPeriodicProfile` of smooth profiles `f(t, a, s)` of period
one in the phase `s` and restrict the six operators of the expansion to it. By
`TorusEuler.HierarchyPeriodicProfile.average_meanPhaseAdv`, if the wave vector `κ` does not depend
on the phase and `B` equals its own phase average, the phase average of `(B·κ) ∂ₛY` is zero for
every periodic `Y`. `TorusEuler.HierarchyPeriodicProfile.phaseAdv_eq_zero_of_transverse` adds that
`(f·κ) ∂ₛg = 0` when `κ·f = 0`. `Euler.Torus.Hierarchy.TwistedProfiles` restricts the operators once
more, to the profiles invariant under the shifts of the label lattice.

## Motivation

A profile `f(t, a, s)` of the expansion is a function of the time, the label and the phase of
a wave. It has period one in the phase `s`, like the profile `F_h` of the wave, and the phase
average and the primitive in the phase are taken over one period (Section 3.1 of the paper).
Do the operators of the expansion keep this period, and do they satisfy the two rules for the
phase that the recursion of Section 5.5 uses?
This module defines the space of smooth profiles of period one, restricts the six operators to
it, and proves the two rules: a velocity perpendicular to the wave vector does not advect the
phase, and the advection of the phase by a mean has phase average zero.

## The idea

Period one in the phase is invariance under the translation by `(0, 0, 1)` of the point
`(t, a, s)`. The time slab is invariant under this translation, so the derivative of a periodic
profile within the slab is periodic, and with it every operator that is built from derivatives
and from periodic coefficients. The phase average of a profile does not depend on the phase, so
it is periodic. For the first rule, the phase advection of `g` by `v` is `(κ·v) ∂ₛg`, which
vanishes when `κ·v = 0`. For the second, if `B` and `κ` do not depend on the phase then
`(κ·B) ∂ₛY` is a constant in the phase times a derivative in the phase of a periodic function,
whose integral over one period is zero.

## Main results

* **definition** `TorusEuler.HierarchyPeriodicProfile`: the smooth profiles on the slab
  `[0, T] × ℝ³ × ℝ` that have period one in the phase, as a linear subspace
  (`TorusEuler.hierarchyPeriodicProfileSubmodule`).
* **definition** `TorusEuler.HierarchyPeriodicProfile.PhaseIndependent`: a profile whose values
  on the slab do not depend on the phase.
* **definition** `TorusEuler.HierarchyPeriodicProfile.periodicHierarchyOperators`: for periodic
  profiles `G`, `M`, `κ` of the inverse deformation, of the strain and of the wave vector, the
  six operators `∂ₜ + M`, `d`, `κ ∂ₛ`, `(Z·d)`, `(Z·κ) ∂ₛ` and the phase average, as maps between
  periodic profiles.
* **lemma** `TorusEuler.HierarchyPeriodicProfile.profilePhaseAverage_idempotent`: the phase
  average of a phase average is the phase average, for every periodic profile.
* **lemma** `TorusEuler.HierarchyPeriodicProfile.phaseAdv_eq_zero_of_transverse`: if `κ·f = 0`
  on the slab, then `(f·κ) ∂ₛg = 0` for every periodic profile `g`.
* **lemma** `TorusEuler.HierarchyPeriodicProfile.average_meanPhaseAdv`: if `κ` does not depend
  on the phase and `B` equals its own phase average, then the phase average of `(B·κ) ∂ₛY` is
  zero for every periodic profile `Y`.

## Relations

The smooth profiles and their derivative within the slab are from
`Euler.Torus.Hierarchy.SmoothProfiles`, and the six operators on them are
`TorusEuler.HierarchySmoothProfile.hierarchyConcreteOperators`
(`Euler.Torus.Hierarchy.ConcreteOperators`). `periodicHierarchyOperators` is their restriction.
That each operator maps periodic profiles to periodic profiles is proved in
`concrete_material_periodic`, `concrete_labelGradient_periodic`,
`concrete_phaseGradient_periodic`, `concrete_labelAdvection_periodic`,
`concrete_phaseAdvection_periodic` and `profilePhaseAverage_independent`. The integral of a
derivative over a period is `TorusEuler.phaseMean_deriv` (`Euler.Torus.Phase.Calculus`).

`Euler.Torus.Hierarchy.TwistedProfiles` restricts the operators once more, to the profiles that
are also invariant under the shifts of the label lattice, which are the profiles of the
expansion. The two rules for the phase become the laws `average_idempotent` and
`average_meanPhaseAdv` of the record `TorusEuler.FiniteHierarchySolvers` and the property
`phaseAdv_V` of a transverse output (`Euler.Torus.Hierarchy.FiniteHierarchyConstruction`). In
the paper they are the remarks that only `C_(i-1)` and `B_i` advect the phase and that every
term of (5.28) has phase average zero. `Euler.Torus.Hierarchy.PeriodicSolves` puts the solution
of the mean equation into this space.

## What stays open

The coefficients `G`, `M` and `κ` are arbitrary periodic profiles here, not those of a flow. A
profile of period one in the phase need not define a periodic field in the position: for that
it must also be invariant under the lattice shifts `(a, s) ↦ (a + n, s + k·n)`, which is the
subject of `Euler.Torus.Hierarchy.TwistedProfiles`. No estimate is proved here.
-/

@[expose] public section

open ContinuousLinearMap Set
open scoped ContDiff InnerProductSpace Pointwise

namespace TorusEuler

noncomputable section

/-- One period in the phase direction of the joint profile domain. -/
def hierarchyPhasePeriod : HierarchyProfilePoint := (0, 0, 1)

/-- Adding the phase period to a point `(t, a, s)` gives `(t, a, s + 1)`. -/
@[simp] theorem add_hierarchyPhasePeriod (x : HierarchyProfilePoint) :
    x + hierarchyPhasePeriod = (x.1, x.2.1, x.2.2 + 1) := by
  rcases x with ⟨t, a, s⟩
  simp [hierarchyPhasePeriod]

/-- A point shifted by the phase period is in the time slab exactly when the point is. -/
@[simp] theorem add_hierarchyPhasePeriod_mem_slab {T : ℝ} {x : HierarchyProfilePoint} :
    x + hierarchyPhasePeriod ∈ hierarchyProfileSlab T ↔ x ∈ hierarchyProfileSlab T := by
  simp [hierarchyProfileSlab]

/-- The time slab is invariant under the translation by the phase period. -/
theorem hierarchyPhasePeriod_vadd_slab (T : ℝ) :
    hierarchyPhasePeriod +ᵥ hierarchyProfileSlab T = hierarchyProfileSlab T := by
  ext x
  rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  simp [hierarchyProfileSlab, hierarchyPhasePeriod]

section ProfileSpace

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The smooth slab profiles that are periodic under one phase translation. -/
def hierarchyPeriodicProfileSubmodule (T : ℝ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : Submodule ℝ (HierarchySmoothProfile T E) where
  carrier := {f | Function.Periodic f.val hierarchyPhasePeriod}
  zero_mem' := fun _ => rfl
  add_mem' := by
    intro f g hf hg x
    change f.val (x + hierarchyPhasePeriod) + g.val (x + hierarchyPhasePeriod) =
      f.val x + g.val x
    exact congrArg₂ (· + ·) (hf x) (hg x)
  smul_mem' := by
    intro c f hf x
    change c • f.val (x + hierarchyPhasePeriod) = c • f.val x
    exact congrArg (c • ·) (hf x)

/-- The space of smooth profiles `f(t, a, s)` on the slab `[0, T] × ℝ³ × ℝ` with values in `E`
that have period one in the phase `s`. An element is a smooth profile together with the proof
of its periodicity. The profiles of the expansion, their pressures and the coefficients of a
parent are elements of such spaces. -/
abbrev HierarchyPeriodicProfile (T : ℝ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] := hierarchyPeriodicProfileSubmodule T E

namespace HierarchyPeriodicProfile

variable {T : ℝ}

/-- Phase independence only concerns values on the time slab. A profile is phase independent
when `f(t, a, s) = f(t, a, s')` for all times of `[0, T]`, all labels and all phases. The means
of the expansion, their pressures and the coefficients of a parent are of this kind. -/
def PhaseIndependent (f : HierarchySmoothProfile T E) : Prop :=
  ∀ x ∈ hierarchyProfileSlab T, ∀ s : ℝ, f.val (x.1, x.2.1, s) = f.val x

/-- The underlying function of a periodic profile is invariant under the translation by the
phase period. -/
theorem periodic (f : HierarchyPeriodicProfile T E) :
    Function.Periodic f.val.val hierarchyPhasePeriod := f.property

/-- At a fixed time and label a periodic profile is a function of the phase with period one. -/
theorem phasePeriodic (f : HierarchyPeriodicProfile T E) (t : ℝ) (a : Vec3) :
    Function.Periodic (fun s : ℝ => f.val.val (t, a, s)) 1 := by
  intro s
  simpa only [add_hierarchyPhasePeriod] using (periodic f (t, a, s))

/-- Two periodic profiles that agree on the time slab are equal. -/
theorem ext {f g : HierarchyPeriodicProfile T E}
    (h : ∀ x ∈ hierarchyProfileSlab T, f.val.val x = g.val.val x) : f = g :=
  Subtype.ext (HierarchySmoothProfile.ext h)

/-- A smooth profile that is invariant under the phase period at the points of the slab is
invariant at all points, because it vanishes outside the slab. -/
theorem periodic_of_onSlab (f : HierarchySmoothProfile T E)
    (h : ∀ x ∈ hierarchyProfileSlab T, f.val (x + hierarchyPhasePeriod) = f.val x) :
    Function.Periodic f.val hierarchyPhasePeriod := by
  intro x
  by_cases hx : x ∈ hierarchyProfileSlab T
  · exact h x hx
  · rw [HierarchySmoothProfile.eq_zero_outside f (fun h => hx (add_hierarchyPhasePeriod_mem_slab.mp h)),
      HierarchySmoothProfile.eq_zero_outside f hx]

/-- A smooth phase-periodic function gives a periodic profile after taking
its zero extension outside the time slab. -/
def ofSmooth (f : HierarchyProfilePoint → E)
    (hf : ContDiffOn ℝ ∞ f (hierarchyProfileSlab T))
    (hper : Function.Periodic f hierarchyPhasePeriod) : HierarchyPeriodicProfile T E :=
  ⟨HierarchySmoothProfile.ofSmooth f hf, periodic_of_onSlab _ fun x hx => by
    rw [HierarchySmoothProfile.ofSmooth_apply hf (add_hierarchyPhasePeriod_mem_slab.mpr hx),
      HierarchySmoothProfile.ofSmooth_apply hf hx, hper x]⟩

/-- On the slab the profile `ofSmooth f hf hper` has the values of `f`. -/
theorem ofSmooth_apply {f : HierarchyProfilePoint → E}
    (hf : ContDiffOn ℝ ∞ f (hierarchyProfileSlab T))
    (hper : Function.Periodic f hierarchyPhasePeriod) {x : HierarchyProfilePoint}
    (hx : x ∈ hierarchyProfileSlab T) : (ofSmooth f hf hper).val.val x = f x :=
  HierarchySmoothProfile.ofSmooth_apply hf hx

/-- Phase-independent coefficients such as the coframe and the
transported wave vector belong to the periodic space. -/
def ofPhaseIndependent (f : HierarchySmoothProfile T E)
    (hf : PhaseIndependent f) : HierarchyPeriodicProfile T E :=
  ⟨f, periodic_of_onSlab f fun x hx => by
    rw [add_hierarchyPhasePeriod]
    exact hf x hx _⟩

/-- The periodic profile made from a phase-independent profile has the same underlying smooth
profile. -/
@[simp] theorem ofPhaseIndependent_val (f : HierarchySmoothProfile T E)
    (h : PhaseIndependent f) : (ofPhaseIndependent f h).val = f := rfl

/-- A solver returning phase-periodic slices on the slab gives an
element of the periodic submodule without changing the underlying profile. -/
def ofPeriodicSlices (f : HierarchySmoothProfile T E)
    (h : ∀ t ∈ Icc 0 T, ∀ a : Vec3,
      Function.Periodic (fun s : ℝ => f.val (t, a, s)) 1) : HierarchyPeriodicProfile T E :=
  ⟨f, periodic_of_onSlab f fun x hx => by
    rw [add_hierarchyPhasePeriod]
    exact h x.1 hx.1 x.2.1 x.2.2⟩

/-- The periodic profile made from a profile with periodic phase slices has the same underlying
smooth profile. -/
@[simp] theorem ofPeriodicSlices_val (f : HierarchySmoothProfile T E)
    (h : ∀ t ∈ Icc 0 T, ∀ a : Vec3,
      Function.Periodic (fun s : ℝ => f.val (t, a, s)) 1) :
    (ofPeriodicSlices f h).val = f := rfl

/-- Restrict a concrete linear map using its phase-periodicity proof. -/
def restrict (L : HierarchySmoothProfile T E →ₗ[ℝ] HierarchySmoothProfile T F)
    (hL : ∀ f : HierarchyPeriodicProfile T E, Function.Periodic (L f.val).val hierarchyPhasePeriod) :
    HierarchyPeriodicProfile T E →ₗ[ℝ] HierarchyPeriodicProfile T F :=
  L.restrict fun f hf => hL ⟨f, hf⟩

/-- The restriction of a linear map to the periodic profiles has the values of the map. -/
@[simp] theorem restrict_val (L : HierarchySmoothProfile T E →ₗ[ℝ] HierarchySmoothProfile T F)
    (hL : ∀ f : HierarchyPeriodicProfile T E, Function.Periodic (L f.val).val hierarchyPhasePeriod)
    (f : HierarchyPeriodicProfile T E) : (restrict L hL f).val = L f.val := rfl

/-- Restrict a concrete bilinear map in both arguments and its result. -/
def restrictBilinear
    (L : HierarchySmoothProfile T E →ₗ[ℝ] HierarchySmoothProfile T F →ₗ[ℝ] HierarchySmoothProfile T G)
    (hL : ∀ (f : HierarchyPeriodicProfile T E) (g : HierarchyPeriodicProfile T F),
      Function.Periodic (L f.val g.val).val hierarchyPhasePeriod) :
    HierarchyPeriodicProfile T E →ₗ[ℝ] HierarchyPeriodicProfile T F →ₗ[ℝ] HierarchyPeriodicProfile T G where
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

/-- The restriction of a bilinear map to the periodic profiles has the values of the map. -/
@[simp] theorem restrictBilinear_val
    (L : HierarchySmoothProfile T E →ₗ[ℝ] HierarchySmoothProfile T F →ₗ[ℝ] HierarchySmoothProfile T G)
    (hL : ∀ (f : HierarchyPeriodicProfile T E) (g : HierarchyPeriodicProfile T F),
      Function.Periodic (L f.val g.val).val hierarchyPhasePeriod)
    (f : HierarchyPeriodicProfile T E) (g : HierarchyPeriodicProfile T F) :
    (restrictBilinear L hL f g).val = L f.val g.val := rfl

/-- The slab derivative, including at either time endpoint, commutes
with phase translations. -/
theorem fderivWithin_periodic (f : HierarchyPeriodicProfile T E) :
    Function.Periodic (fderivWithin ℝ f.val.val (hierarchyProfileSlab T)) hierarchyPhasePeriod := by
  intro x
  have heq : (fun y => f.val.val (y + hierarchyPhasePeriod)) = f.val.val := funext (periodic f)
  have hd := fderivWithin_comp_add_right (𝕜 := ℝ) (f := f.val.val)
    (s := hierarchyProfileSlab T) (x := x) hierarchyPhasePeriod
  rw [heq, hierarchyPhasePeriod_vadd_slab] at hd
  exact hd.symm

/-- The actual slab derivative restricted to the periodic profiles. -/
def derivative (hT : 0 < T) :
    HierarchyPeriodicProfile T E →ₗ[ℝ] HierarchyPeriodicProfile T (HierarchyProfilePoint →L[ℝ] E) :=
  restrict (HierarchySmoothProfile.derivative hT) fun f => periodic_of_onSlab _ fun x hx => by
    rw [HierarchySmoothProfile.derivative_apply hT f.val (add_hierarchyPhasePeriod_mem_slab.mpr hx),
      HierarchySmoothProfile.derivative_apply hT f.val hx]
    exact fderivWithin_periodic f x

/-- The derivative of a periodic profile is the derivative of its underlying smooth profile. -/
@[simp] theorem derivative_val (hT : 0 < T) (f : HierarchyPeriodicProfile T E) :
    (derivative hT f).val = HierarchySmoothProfile.derivative hT f.val := rfl

/-- Bounded linear postcomposition preserves phase periodicity. -/
def map (L : E →L[ℝ] F) : HierarchyPeriodicProfile T E →ₗ[ℝ] HierarchyPeriodicProfile T F :=
  restrict (HierarchySmoothProfile.map L) fun f => periodic_of_onSlab _ fun x hx => by
    rw [HierarchySmoothProfile.map_apply L f.val (add_hierarchyPhasePeriod_mem_slab.mpr hx),
      HierarchySmoothProfile.map_apply L f.val hx, periodic f x]

/-- The image of a periodic profile under a bounded linear map of the values is the image of
its underlying smooth profile. -/
@[simp] theorem map_val (L : E →L[ℝ] F) (f : HierarchyPeriodicProfile T E) :
    (map L f).val = HierarchySmoothProfile.map L f.val := rfl

/-- Pointwise multiplication by phase-periodic operator profiles. -/
def applyField : HierarchyPeriodicProfile T (E →L[ℝ] F) →ₗ[ℝ]
    HierarchyPeriodicProfile T E →ₗ[ℝ] HierarchyPeriodicProfile T F :=
  restrictBilinear HierarchySmoothProfile.applyField fun L f =>
    periodic_of_onSlab _ fun x hx => by
      rw [HierarchySmoothProfile.applyField_eval L.val f.val (add_hierarchyPhasePeriod_mem_slab.mpr hx),
        HierarchySmoothProfile.applyField_eval L.val f.val hx, periodic L x, periodic f x]

/-- The pointwise application of a periodic operator profile to a periodic profile is computed
on the underlying smooth profiles. -/
@[simp] theorem applyField_val (L : HierarchyPeriodicProfile T (E →L[ℝ] F))
    (f : HierarchyPeriodicProfile T E) :
    (applyField L f).val = HierarchySmoothProfile.applyField L.val f.val := rfl

end HierarchyPeriodicProfile

end ProfileSpace

namespace HierarchyPeriodicProfile

variable {T : ℝ}

local notation "VP" => HierarchyPeriodicProfile T Vec3
local notation "SP" => HierarchyPeriodicProfile T ℝ
local notation "VPmap" => HierarchyPeriodicProfile T (Vec3 →L[ℝ] Vec3)

/-- The smooth concrete phase average is independent of the phase. -/
theorem profilePhaseAverage_independent (hT : 0 < T) (f : HierarchySmoothProfile T Vec3) :
    PhaseIndependent (HierarchySmoothProfile.profilePhaseAverage hT f) := by
  intro x hx s
  have hs : (x.1, x.2.1, s) ∈ hierarchyProfileSlab T := ⟨hx.1, mem_univ _⟩
  rw [HierarchySmoothProfile.profilePhaseAverage_apply hT f hs,
    HierarchySmoothProfile.profilePhaseAverage_apply hT f hx]

/-- The concrete phase average acts on the periodic submodule. -/
def profilePhaseAverage (hT : 0 < T) : VP →ₗ[ℝ] VP :=
  restrict (HierarchySmoothProfile.profilePhaseAverage hT) fun f =>
    periodic (ofPhaseIndependent _ (profilePhaseAverage_independent hT f.val))

/-- The phase average of a periodic profile is the phase average of its underlying smooth
profile. -/
@[simp] theorem profilePhaseAverage_val (hT : 0 < T) (f : VP) :
    (profilePhaseAverage hT f).val = HierarchySmoothProfile.profilePhaseAverage hT f.val := rfl

/-- A periodic profile that does not depend on the phase equals its phase average. -/
theorem profilePhaseAverage_eq_self_of_independent (hT : 0 < T) (f : VP)
    (h : PhaseIndependent f.val) : profilePhaseAverage hT f = f :=
  Subtype.ext (HierarchySmoothProfile.profilePhaseAverage_eq_self_of_independent hT f.val h)

/-- A periodic profile that equals its phase average does not depend on the phase. -/
theorem phaseIndependent_of_profilePhaseAverage_eq_self (hT : 0 < T) (f : VP)
    (h : profilePhaseAverage hT f = f) : PhaseIndependent f.val := by
  rw [← h, profilePhaseAverage_val]
  exact profilePhaseAverage_independent hT f.val

/-- The phase average of the phase average of a periodic profile is the phase average:
averaging over the phase is a projection. The recursion of the expansion needs this law to
split a source into its average and its oscillating part
(`FiniteHierarchySolvers.average_idempotent`). The proof notes that a phase average does not
depend on the phase, so it equals its own average. -/
theorem profilePhaseAverage_idempotent (hT : 0 < T) (f : VP) :
    profilePhaseAverage hT (profilePhaseAverage hT f) = profilePhaseAverage hT f :=
  profilePhaseAverage_eq_self_of_independent hT _
    (profilePhaseAverage_independent hT f.val)

/-- For periodic profiles `G`, `M`, `κ` and `f`, the profile `(∂ₜ + M) f` has period one in the
phase. -/
theorem concrete_material_periodic (hT : 0 < T) (G M : VPmap) (κ f : VP) :
    Function.Periodic
      ((HierarchySmoothProfile.hierarchyConcreteOperators hT G.val M.val κ.val).material f.val).val
      hierarchyPhasePeriod := by
  apply periodic_of_onSlab
  intro x hx
  rw [HierarchySmoothProfile.hierarchyConcreteOperators_material_apply hT G.val M.val κ.val f.val
    (add_hierarchyPhasePeriod_mem_slab.mpr hx),
    HierarchySmoothProfile.hierarchyConcreteOperators_material_apply hT G.val M.val κ.val f.val hx,
    fderivWithin_periodic f x, periodic M x, periodic f x]

/-- For a periodic coefficient `G` and a periodic scalar profile `f`, the label gradient `d f`
has period one in the phase. -/
theorem concrete_labelGradient_periodic (hT : 0 < T) (G : VPmap) (f : SP) :
    Function.Periodic (HierarchySmoothProfile.labelGradient hT G.val f.val).val hierarchyPhasePeriod := by
  apply periodic_of_onSlab
  intro x hx
  rw [HierarchySmoothProfile.labelGradient_apply hT G.val f.val (add_hierarchyPhasePeriod_mem_slab.mpr hx),
    HierarchySmoothProfile.labelGradient_apply hT G.val f.val hx]
  simp only [fderivWithin_periodic f x, periodic G x]

/-- For a periodic wave vector `κ` and a periodic scalar profile `f`, the phase gradient
`κ ∂ₛf` has period one in the phase. -/
theorem concrete_phaseGradient_periodic (hT : 0 < T) (κ : VP) (f : SP) :
    Function.Periodic (HierarchySmoothProfile.phaseGradient hT κ.val f.val).val hierarchyPhasePeriod := by
  apply periodic_of_onSlab
  intro x hx
  rw [HierarchySmoothProfile.phaseGradient_apply hT κ.val f.val (add_hierarchyPhasePeriod_mem_slab.mpr hx),
    HierarchySmoothProfile.phaseGradient_apply hT κ.val f.val hx, fderivWithin_periodic f x, periodic κ x]

/-- For periodic profiles `G`, `f` and `g`, the label advection `(f·d) g` has period one in the
phase. -/
theorem concrete_labelAdvection_periodic (hT : 0 < T) (G : VPmap) (f g : VP) :
    Function.Periodic
      (HierarchySmoothProfile.advect hT (HierarchySmoothProfile.labelDirections G.val) f.val g.val).val
      hierarchyPhasePeriod := by
  apply periodic_of_onSlab
  intro x hx
  have hx' := add_hierarchyPhasePeriod_mem_slab.mpr hx
  rw [HierarchySmoothProfile.advect_apply hT _ f.val g.val hx',
    HierarchySmoothProfile.advect_apply hT _ f.val g.val hx,
    HierarchySmoothProfile.labelDirections_apply G.val f.val hx',
    HierarchySmoothProfile.labelDirections_apply G.val f.val hx,
    fderivWithin_periodic g x, periodic G x, periodic f x]

/-- For periodic profiles `κ`, `f` and `g`, the phase advection `(f·κ) ∂ₛg` has period one in
the phase. -/
theorem concrete_phaseAdvection_periodic (hT : 0 < T) (κ f g : VP) :
    Function.Periodic
      (HierarchySmoothProfile.advect hT (HierarchySmoothProfile.phaseDirections κ.val) f.val g.val).val
      hierarchyPhasePeriod := by
  apply periodic_of_onSlab
  intro x hx
  have hx' := add_hierarchyPhasePeriod_mem_slab.mpr hx
  rw [HierarchySmoothProfile.advect_apply hT _ f.val g.val hx',
    HierarchySmoothProfile.advect_apply hT _ f.val g.val hx,
    HierarchySmoothProfile.phaseDirections_apply κ.val f.val hx',
    HierarchySmoothProfile.phaseDirections_apply κ.val f.val hx,
    fderivWithin_periodic g x, periodic κ x, periodic f x]

/-- The same concrete hierarchy operators on the actual periodic profile space. For periodic
profiles `G` (the inverse deformation), `M` (the strain) and `κ` (the wave vector) the fields
are `material = ∂ₜ + M`, `labelGrad = d`, `phaseGrad = κ ∂ₛ`, `labelAdv (Z, f) = (Z·d) f`,
`phaseAdv (Z, f) = (Z·κ) ∂ₛf` and `average`, the phase average, each with values in the periodic
profiles. The identities of the expansion, which are proved for abstract operators, are
applied to these after one more restriction, to the profiles that are invariant under the
shifts of the label lattice. -/
def periodicHierarchyOperators (hT : 0 < T) (G M : VPmap) (κ : VP) : HierarchyOperators VP SP where
  material := restrict (HierarchySmoothProfile.hierarchyConcreteOperators hT G.val M.val κ.val).material
    (concrete_material_periodic hT G M κ)
  labelGrad := restrict (HierarchySmoothProfile.labelGradient hT G.val)
    (concrete_labelGradient_periodic hT G)
  phaseGrad := restrict (HierarchySmoothProfile.phaseGradient hT κ.val)
    (concrete_phaseGradient_periodic hT κ)
  labelAdv := restrictBilinear (HierarchySmoothProfile.advect hT (HierarchySmoothProfile.labelDirections G.val))
    (concrete_labelAdvection_periodic hT G)
  phaseAdv := restrictBilinear (HierarchySmoothProfile.advect hT (HierarchySmoothProfile.phaseDirections κ.val))
    (concrete_phaseAdvection_periodic hT κ)
  average := profilePhaseAverage hT

/-- The operator `∂ₜ + M` on periodic profiles is computed on the underlying smooth profiles. -/
@[simp] theorem periodicHierarchyOperators_material_val (hT : 0 < T) (G M : VPmap) (κ f : VP) :
    ((periodicHierarchyOperators hT G M κ).material f).val =
      (HierarchySmoothProfile.hierarchyConcreteOperators hT G.val M.val κ.val).material f.val := rfl

/-- The label gradient on periodic profiles is computed on the underlying smooth profiles. -/
@[simp] theorem periodicHierarchyOperators_labelGrad_val (hT : 0 < T) (G M : VPmap) (κ : VP) (f : SP) :
    ((periodicHierarchyOperators hT G M κ).labelGrad f).val =
      (HierarchySmoothProfile.hierarchyConcreteOperators hT G.val M.val κ.val).labelGrad f.val := rfl

/-- The phase gradient on periodic profiles is computed on the underlying smooth profiles. -/
@[simp] theorem periodicHierarchyOperators_phaseGrad_val (hT : 0 < T) (G M : VPmap) (κ : VP) (f : SP) :
    ((periodicHierarchyOperators hT G M κ).phaseGrad f).val =
      (HierarchySmoothProfile.hierarchyConcreteOperators hT G.val M.val κ.val).phaseGrad f.val := rfl

/-- The label advection on periodic profiles is computed on the underlying smooth profiles. -/
@[simp] theorem periodicHierarchyOperators_labelAdv_val (hT : 0 < T) (G M : VPmap) (κ f g : VP) :
    ((periodicHierarchyOperators hT G M κ).labelAdv f g).val =
      (HierarchySmoothProfile.hierarchyConcreteOperators hT G.val M.val κ.val).labelAdv f.val g.val := rfl

/-- The phase advection on periodic profiles is computed on the underlying smooth profiles. -/
@[simp] theorem periodicHierarchyOperators_phaseAdv_val (hT : 0 < T) (G M : VPmap) (κ f g : VP) :
    ((periodicHierarchyOperators hT G M κ).phaseAdv f g).val =
      (HierarchySmoothProfile.hierarchyConcreteOperators hT G.val M.val κ.val).phaseAdv f.val g.val := rfl

/-- The phase average on periodic profiles is computed on the underlying smooth profiles. -/
@[simp] theorem periodicHierarchyOperators_average_val (hT : 0 < T) (G M : VPmap) (κ f : VP) :
    ((periodicHierarchyOperators hT G M κ).average f).val =
      (HierarchySmoothProfile.hierarchyConcreteOperators hT G.val M.val κ.val).average f.val := rfl

/-- The phase average of the operators on periodic profiles is idempotent:
`average (average f) = average f`. This is `profilePhaseAverage_idempotent` in the notation of
the operators. -/
theorem average_idempotent (hT : 0 < T) (G M : VPmap) (κ f : VP) :
    let A := periodicHierarchyOperators hT G M κ
    A.average (A.average f) = A.average f :=
  profilePhaseAverage_idempotent hT f

private theorem hasDerivAt_phaseSlice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : HierarchySmoothProfile T E) {t : ℝ} (ht : t ∈ Icc 0 T) (a : Vec3) (s : ℝ) :
    HasDerivAt (fun r => f.val (t, a, r))
      (fderivWithin ℝ f.val (hierarchyProfileSlab T) (t, a, s) hierarchyPhasePeriod) s := by
  have hF := ((HierarchySmoothProfile.smooth f).differentiableOn (by simp) (t, a, s) ⟨ht, mem_univ _⟩).hasFDerivWithinAt
  have hd : HasDerivAt (fun r : ℝ => (t, a, r)) hierarchyPhasePeriod s :=
    (hasDerivAt_const (c := t) s).prodMk
      ((hasDerivAt_const (c := a) s).prodMk (hasDerivAt_id s))
  have hInside (r : ℝ) : (t, a, r) ∈ hierarchyProfileSlab T := ⟨ht, mem_univ _⟩
  exact hF.comp_hasDerivAt s hd (Filter.Eventually.of_forall hInside)

private theorem continuous_phaseSliceDerivative (hT : 0 < T)
    (f : HierarchySmoothProfile T Vec3) {t : ℝ} (ht : t ∈ Icc 0 T) (a : Vec3) :
    Continuous (fun s => fderivWithin ℝ f.val (hierarchyProfileSlab T) (t, a, s)
      hierarchyPhasePeriod) := by
  have h := (HierarchySmoothProfile.smooth f).continuousOn_fderivWithin (uniqueDiffOn_hierarchyProfileSlab hT) (by simp)
  have hline : Continuous (fun s : ℝ => (t, a, s)) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  exact (h.comp_continuous hline (fun _ => ⟨ht, mem_univ _⟩)).clm_apply continuous_const

private theorem phaseDirection_eq_smul_period (c : ℝ) :
    ((0, 0, c) : HierarchyProfilePoint) = c • hierarchyPhasePeriod := by
  simp [hierarchyPhasePeriod]

/-- A transverse advecting profile gives zero fast advection: if `κ·f = 0` at every point of
the slab, then the phase advection `(f·κ) ∂ₛg` is zero for every periodic profile `g`. This is
why the oscillations `V_p`, which are perpendicular to the wave vector, do not advect the
phase, and only the divergence corrections and the means do (Section 5.5 of the paper). In the
recursion it is the property `phaseAdv_V` of a transverse output. The proof evaluates the
advection at a point, where it is the derivative of `g` in the direction `(0, 0, κ·f)`. -/
theorem phaseAdv_eq_zero_of_transverse (hT : 0 < T) (G M : VPmap) (κ f g : VP)
    (hf : ∀ x ∈ hierarchyProfileSlab T, ⟪κ.val.val x, f.val.val x⟫_ℝ = 0) :
    (periodicHierarchyOperators hT G M κ).phaseAdv f g = 0 := by
  apply HierarchyPeriodicProfile.ext
  intro x hx
  change (HierarchySmoothProfile.advect hT (HierarchySmoothProfile.phaseDirections κ.val)
    f.val g.val).val x = 0
  rw [HierarchySmoothProfile.advect_apply hT _ f.val g.val hx,
    HierarchySmoothProfile.phaseDirections_apply κ.val f.val hx, hf x hx,
    phaseDirection_eq_smul_period, zero_smul, map_zero]

/-- Fast advection by a mean field has zero average when the covector is
phase-independent. This is the mean-source cancellation used at every grade. Statement: let the
wave vector `κ` not depend on the phase, and let `B` be a periodic profile that equals its own
phase average. Then for every periodic profile `Y` the phase average of `(B·κ) ∂ₛY` is zero.
In the paper this is the remark that every term of the source (5.28) has phase average zero,
so the transport of the oscillations by the new mean enters the transverse equation and not
the mean equation. The proof writes the advection at a fixed time and label as the constant
`κ·B` times `∂ₛY`, and the integral of a derivative of a periodic function over a period is
zero. -/
theorem average_meanPhaseAdv (hT : 0 < T) (G M : VPmap) (κ : VP)
    (hκ : PhaseIndependent κ.val) (B Y : VP)
    (hB : (periodicHierarchyOperators hT G M κ).average B = B) :
    let A := periodicHierarchyOperators hT G M κ
    A.average (A.phaseAdv B Y) = 0 := by
  let A := periodicHierarchyOperators hT G M κ
  have hB' : PhaseIndependent B.val := phaseIndependent_of_profilePhaseAverage_eq_self hT B hB
  apply HierarchyPeriodicProfile.ext
  intro x hx
  let d (s : ℝ) := fderivWithin ℝ Y.val.val (hierarchyProfileSlab T) (x.1, x.2.1, s)
    hierarchyPhasePeriod
  have hEval (s : ℝ) :
      (A.phaseAdv B Y).val.val (x.1, x.2.1, s) =
        ⟪κ.val.val x, B.val.val x⟫_ℝ • d s := by
    have hs : (x.1, x.2.1, s) ∈ hierarchyProfileSlab T := ⟨hx.1, mem_univ _⟩
    change (HierarchySmoothProfile.advect hT (HierarchySmoothProfile.phaseDirections κ.val) B.val Y.val).val
      (x.1, x.2.1, s) = _
    rw [HierarchySmoothProfile.advect_apply hT _ B.val Y.val hs,
      HierarchySmoothProfile.phaseDirections_apply κ.val B.val hs, hκ x hx s, hB' x hx s]
    rw [phaseDirection_eq_smul_period, map_smul]
  change (HierarchySmoothProfile.profilePhaseAverage hT (A.phaseAdv B Y).val).val x = 0
  rw [HierarchySmoothProfile.profilePhaseAverage_apply hT (A.phaseAdv B Y).val hx, funext hEval]
  rw [phaseMean_const_smul, phaseMean_deriv (fun s => hasDerivAt_phaseSlice Y.val hx.1 x.2.1 s)
    (continuous_phaseSliceDerivative hT Y.val hx.1 x.2.1) (phasePeriodic Y x.1 x.2.1), smul_zero]

end HierarchyPeriodicProfile

end

end TorusEuler
