/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Cover.Descent.Measure

/-!
# Descent from the cover to the cylinder

A section of the covering map picks the representative with angle in `(0, P]`. Functions on the
cover that are constant on fibers descend through it to the cylinder, with continuity and
measurability. Maps of the cover that commute with deck translations descend to continuous,
measure-preserving maps of the cylinder with descended inverses.

## Main definitions

* `sectionPoint`: the section of the covering map with angle in `(0, P]`
* `descend`: descent of a function on the cover through the section
* `descendMap`: descent of a map of the cover to a map of the cylinder

## Main results

* `coveringMap_sectionPoint`: the section is a right inverse of the covering map
* `sectionPoint_measurable`: the section is measurable
* `descend_cover`: a fiber-constant function descends to a function with the same values on the
  cover
* `descend_continuous`: a continuous fiber-constant function descends to a continuous function
* `fiber_constant_of_deck`: deck invariance implies fiber constancy
* `map_fiber_constant`: deck-equivariant maps send fibers to fibers
* `descendMap_cover`: the descended map is compatible with the covering map
* `descendMap_measurePreserving`: volume-preserving deck-equivariant maps descend to
  measure-preserving maps

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderCoverDescent

open Set Function MeasureTheory Euler.LiftedGradientSpace

variable (P : ℝ) [Fact (0 < P)]

/-- The section of the covering map with angle in `(0, P]`. -/
@[expose] def sectionPoint (q : LiftDomain P) : LiftTangent :=
  (q.1,(AddCircle.equivIoc P 0 q.2 : ℝ))

/-- The section is a right inverse of the covering map. -/
theorem coveringMap_sectionPoint (q : LiftDomain P) : coveringMap P (sectionPoint P q)=q := by
  simp only [sectionPoint,coveringMap,AddCircle.coe_equivIoc,Prod.mk.eta]

/-- The section is measurable. -/
theorem sectionPoint_measurable : Measurable (sectionPoint P) :=
  measurable_fst.prodMk ((measurable_subtype_coe.comp
    (AddCircle.measurableEquivIoc P 0).measurable).comp measurable_snd)

/-- Descent of a function on the cover through the section. -/
@[expose]
def descend {V : Type*} (f : LiftTangent → V) (q : LiftDomain P) : V := f (sectionPoint P q)

/-- A fiber-constant function descends to a function with the same values on the cover. -/
theorem descend_cover {V : Type*} (f : LiftTangent → V)
    (hf : ∀ a b, coveringMap P a = coveringMap P b → f a = f b) (z : LiftTangent) :
    descend P f (coveringMap P z)=f z :=
  hf _ _ (coveringMap_sectionPoint P (coveringMap P z))

/-- Descent preserves measurability. -/
private theorem descend_measurable {V : Type*} [MeasurableSpace V] (f : LiftTangent → V)
    (hf : Measurable f) : Measurable (descend P f) := hf.comp (sectionPoint_measurable P)

/-- A continuous fiber-constant function descends to a continuous function. -/
theorem descend_continuous {V : Type*} [TopologicalSpace V] (f : LiftTangent → V)
    (hf : Continuous f) (he : ∀ a b, coveringMap P a = coveringMap P b → f a = f b) :
    Continuous (descend P f) := by
  apply (coveringMap_isOpenQuotient P).isQuotientMap.continuous_iff.mpr
  have h : descend P f ∘ coveringMap P = f := funext (descend_cover P f he)
  rw [h]
  exact hf

omit [Fact (0 < P)] in
/-- Deck invariance implies fiber constancy. -/
theorem fiber_constant_of_deck {V : Type*} (f : LiftTangent → V)
    (hf : ∀ (c : AddSubgroup.zmultiples P) z, f (z.1, (c : ℝ) + z.2) = f z)
    (a b : LiftTangent) (h : coveringMap P a = coveringMap P b) : f a=f b := by
  have h₁ : a.1=b.1 := congrArg (fun q : LiftDomain P ↦ q.1) h
  have h₂ : (a.2 : AddCircle P)=(b.2 : AddCircle P) :=
    congrArg (fun q : LiftDomain P ↦ q.2) h
  have hm : a.2-b.2 ∈ AddSubgroup.zmultiples P := QuotientAddGroup.eq_iff_sub_mem.mp h₂
  let c : AddSubgroup.zmultiples P := ⟨a.2-b.2,hm⟩
  have hz : (b.1,(c : ℝ)+b.2)=a := by
    apply Prod.ext
    · exact h₁.symm
    · exact sub_add_cancel a.2 b.2
  rw [← hz]
  exact hf c b

/-- Descent of a map of the cover to a map of the cylinder. -/
@[expose] def descendMap (f : LiftTangent → LiftTangent) : LiftDomain P → LiftDomain P :=
  descend P (coveringMap P ∘ f)

variable (f : LiftTangent → LiftTangent)
  (hdeck : ∀ (c : AddSubgroup.zmultiples P) z,
    f (z.1, (c : ℝ) + z.2) = ((f z).1, (c : ℝ) + (f z).2))

include hdeck in
omit [Fact (0 < P)] in
/-- Deck-equivariant maps send fibers to fibers. -/
private theorem map_fiber_constant (a b : LiftTangent) (h : coveringMap P a = coveringMap P b) :
    coveringMap P (f a)=coveringMap P (f b) := by
  apply fiber_constant_of_deck P (coveringMap P ∘ f) _ a b h
  intro c z
  change coveringMap P (f (z.1,(c : ℝ)+z.2))=coveringMap P (f z)
  rw [hdeck]
  exact Euler.CylinderMeasureDescent.coveringMap_deck P c (f z)

include hdeck in
/-- The descended map is compatible with the covering map. -/
private theorem descendMap_cover (z : LiftTangent) :
    descendMap P f (coveringMap P z)=coveringMap P (f z) :=
  descend_cover P (coveringMap P ∘ f) (map_fiber_constant P f hdeck) z

include hdeck in
/-- Volume-preserving deck-equivariant maps descend to measure-preserving maps. -/
theorem descendMap_measurePreserving (hf : MeasurePreserving f volume volume) :
    MeasurePreserving (descendMap P f) (liftMeasure P) (liftMeasure P) :=
  Euler.CylinderMeasureDescent.measurePreserving_of_cover P f (descendMap P f) hf
    (descend_measurable P _
        ((coveringMap_isOpenQuotient P).continuous.measurable.comp hf.measurable))
    hdeck (fun z ↦ (descendMap_cover P f hdeck z).symm)

end Euler.CylinderCoverDescent
