/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Transport.L2.Metric
public import Euler.Analysis.Cylinder.Cover.Descent.Basic
public import CAS.CEGA
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Jets of descended cover fields

For a deck-invariant smooth function on the cover, the iterated derivatives are deck-invariant and
descend to a jet series on the cylinder. This series is the local Taylor series of the descended
field, and composition with a deck-equivariant smooth map is the Taylor composition of jet series.

## Main definitions

* `jetSeries`: the descended jet series at a cylinder point

## Main results

* `iteratedFDeriv_deck`: iterated derivatives of a deck-invariant function are deck-invariant
* `jetSeries_cover`: the jet series at a covering point is the iterated derivative there
* `localFieldLift_descend_cover`: the local lift of the descended function is the translated cover
  function
* `descend_smooth`: the descended function has smooth local lifts
* `jetSeries_comp`: the jet series of a composition is the Taylor composition of the jet series
* `comp_deck`: composition with a deck-equivariant map preserves deck invariance

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderCoverDescent

open Set Function Euler.LiftedGradientSpace Euler.MetricTransport
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (f : LiftTangent → W)
  (hperiod : ∀ (c : AddSubgroup.zmultiples P) z, f (z.1, (c : ℝ) + z.2) = f z)

include hperiod in
omit [Fact (0 < P)] in
/-- Iterated derivatives of a deck-invariant function are deck-invariant. -/
theorem iteratedFDeriv_deck (n : ℕ) (c : AddSubgroup.zmultiples P) (z : LiftTangent) :
    iteratedFDeriv ℝ n f (z.1,(c : ℝ)+z.2)=iteratedFDeriv ℝ n f z := by
  let a : LiftTangent := (0,(c : ℝ))
  have shift (w : LiftTangent) : w+a=(w.1,(c : ℝ)+w.2) := by
    apply Prod.ext <;> simp [a,add_comm]
  have he : (fun w ↦ f (w+a))=f := by cas
  rw [← shift,← iteratedFDeriv_comp_add_right n a z,he]

/-- The descended jet series at a cylinder point. -/
@[expose] def jetSeries (q : LiftDomain P) : FormalMultilinearSeries ℝ LiftTangent W :=
  fun n ↦ descend P (iteratedFDeriv ℝ n f) q

include hperiod in
/-- The jet series at a covering point is the iterated derivative there. -/
theorem jetSeries_cover (n : ℕ) (z : LiftTangent) :
    jetSeries P f (coveringMap P z) n=iteratedFDeriv ℝ n f z :=
  descend_cover P _ (fiber_constant_of_deck P _ (iteratedFDeriv_deck P f hperiod n)) z

include hperiod in
omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
/-- The local lift of the descended function is the translated cover function. -/
theorem localFieldLift_descend_cover (z : LiftTangent) :
    localFieldLift P (descend P f) (coveringMap P z)=fun h ↦ f (z+h) := by
  have h0 : localFieldLift P (descend P f) 0=f := by
    funext h
    change descend P f ((0 : ℝ^3)+h.1,(0 : AddCircle P)+(h.2 : AddCircle P))=f h
    rw [zero_add,zero_add]
    exact descend_cover P f (fiber_constant_of_deck P f hperiod) h
  rw [localFieldLift_cover,h0]

include hperiod in
/-- The descended function has smooth local lifts. -/
theorem descend_smooth (hf : ContDiff ℝ ∞ f) (q : LiftDomain P) :
    ContDiff ℝ ∞ (localFieldLift P (descend P f) q) := by
  obtain ⟨z,rfl⟩ := (coveringMap_isOpenQuotient P).surjective q
  rw [localFieldLift_descend_cover P f hperiod]
  exact hf.comp (contDiff_const.add contDiff_id)

include hperiod in
/-- The jet series of a composition is the Taylor composition of the jet series. -/
theorem jetSeries_comp (Φ : LiftTangent → LiftTangent)
    (hf : ContDiff ℝ ∞ f) (hΦ : ContDiff ℝ ∞ Φ) (q : LiftDomain P) (n : ℕ) :
    jetSeries P (f ∘ Φ) q n =
      (jetSeries P f (descendMap P Φ q)).taylorComp (jetSeries P Φ q) n := by
  have he : jetSeries P f (descendMap P Φ q) = ftaylorSeries ℝ f (Φ (sectionPoint P q)) := by
    funext j
    exact jetSeries_cover P f hperiod j (Φ (sectionPoint P q))
  rw [he]
  exact iteratedFDeriv_comp hf.contDiffAt hΦ.contDiffAt (by simp : (n : ℕ∞ω) ≤ ∞)

include hperiod in
omit [Fact (0 < P)] [NormedAddCommGroup W] [NormedSpace ℝ W] in
/-- Composition with a deck-equivariant map preserves deck invariance. -/
theorem comp_deck (Φ : LiftTangent → LiftTangent)
    (hΦ : ∀ (c : AddSubgroup.zmultiples P) z,
      Φ (z.1, (c : ℝ) + z.2) = ((Φ z).1, (c : ℝ) + (Φ z).2))
    (c : AddSubgroup.zmultiples P) (z : LiftTangent) :
    (f ∘ Φ) (z.1,(c : ℝ)+z.2)=(f ∘ Φ) z := by
  simp only [Function.comp_def,hΦ,hperiod]

end Euler.CylinderCoverDescent
