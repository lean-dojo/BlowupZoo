/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import DeGregorio.Comparator.Definitions
import PDE.Analysis.Fourier.HilbertTransform.PrincipalValue
-- Makes ℝ's operations and other definitions irreducible outside modules; Solution.lean needs it.
import CAS.Irreducible

/-!
# The principal value of the statement files and of LeanPDE

`HasHilbertTransformAt f x v` of the Comparator statement files integrates `f(y) / (x - y)` over
`|x - y| > ε`; LeanPDE's `HasHilbertPV f x v` integrates `f(x - t) / t` over `|t| > ε`. The
substitution `y = x - t` identifies the truncated integrals and their integrability, so the two
predicates agree, and the statement's principal value inherits LeanPDE's theory.

## Main results

* `DeGregorioBlowup.hasHilbertTransformAt_iff`: `HasHilbertTransformAt f x v ↔ HasHilbertPV f x v`.
-/

open Filter Set MeasureTheory PDE.Analysis

namespace DeGregorioBlowup

/-- The principal value of the statement files is LeanPDE's `HasHilbertPV`. -/
theorem hasHilbertTransformAt_iff {f : ℝ → ℝ} {x v : ℝ} :
    HasHilbertTransformAt f x v ↔ HasHilbertPV f x v := by
  have htrunc : hilbertTruncation f x =
      fun ε ↦ (1 / Real.pi) * ∫ y in {y | ε < |x - y|}, f y / (x - y) :=
    funext fun ε ↦ by rw [hilbertTruncation_eq_integral, one_div]
  have hint (ε : ℝ) : IntegrableOn (fun y ↦ f y / (x - y)) {y | ε < |x - y|} ↔
      IntegrableOn (fun t ↦ f (x - t) / t) {t | ε < |t|} := by
    have hs : MeasurableSet {y : ℝ | ε < |x - y|} :=
      measurableSet_lt measurable_const (continuous_const.sub continuous_id).abs.measurable
    have hind : ({t : ℝ | ε < |t|}.indicator fun t ↦ f (x - t) / t) =
        fun t ↦ {y : ℝ | ε < |x - y|}.indicator (fun y ↦ f y / (x - y)) (x - t) :=
      funext fun t ↦ by simp only [indicator_apply, mem_ofPred_eq, sub_sub_cancel]
    rw [← integrable_indicator_iff hs, ← integrable_indicator_iff (measurableSet_hilbertCutoff ε),
      hind]
    exact ⟨fun h ↦ h.comp_sub_left x,
      fun h ↦ by simpa only [sub_sub_cancel] using h.comp_sub_left x⟩
  unfold HasHilbertTransformAt HasHilbertPV
  rw [htrunc]
  exact and_congr (forall₂_congr fun ε _ ↦ hint ε) Iff.rfl

end DeGregorioBlowup
