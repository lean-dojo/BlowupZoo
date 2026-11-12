/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Cover.Bounded
public import Euler.Analysis.Continuous.BoundedTensor
public import Euler.Analysis.Smooth.TimeField.Paths.Joint

/-!
# Smooth time fields from paths with smooth orbits

The periodic cover of a path with smooth orbit is a smooth time field on `ℝ³ × ℝ`: each iterated
derivative tensor is a continuous path in the uniform norm. No integrability on the cover is used.

## Main definitions

* `coverJet`: the `n`-th derivative tensor of the cover, as a continuous path of bounded functions
* `ofPath`: the periodic cover of a path, as a smooth time field

## Main results

* `coverJet_eq`: the jet is the iterated derivative of the cover path
* `coverPath_smooth`: the cover path is smooth at each time

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderSmoothTimeField

open Set Euler.LiftedGradientSpace Euler.CylinderSmoothOrbit Euler.LpCylinderTranslation
  Euler.CylinderBoundedCover Euler.ContinuousBoundedTensor
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)] {K : Type} [TopologicalSpace K] [CompactSpace K]
  (p : C(K, LiftL2 P))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p))

/-- Local shortcut for the inferred `ℕ` instance. -/
private local instance (n : ℕ) : NormedAddCommGroup (LiftTangent [×n]→L[ℝ] ℝ^3) := inferInstance
/-- Local shortcut for the inferred `ℕ` instance. -/
private local instance (n : ℕ) : NormedSpace ℝ (LiftTangent [×n]→L[ℝ] ℝ^3) := inferInstance
/-- Local shortcut for the inferred `ℕ` instance. -/
private local instance (n : ℕ) : NormedAddCommGroup
    (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] ℝ^3)) := inferInstance
/-- Local shortcut for the inferred `ℕ` instance. -/
private local instance (n : ℕ) : NormedSpace ℝ
    (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] ℝ^3)) := inferInstance

/-- The `n`-th derivative tensor of the cover, as a continuous path of bounded functions. -/
@[expose] def coverJet (n : ℕ) : C(K, LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] ℝ^3)) :=
  tensorPathMap n (iteratedFDeriv ℝ n (coverOrbit P p hp) 0)

/-- The jet is the iterated derivative of the cover path. -/
theorem coverJet_eq (n : ℕ) (t : K) (x : LiftTangent) :
    coverJet P p hp n t x = iteratedFDeriv ℝ n (coverPath P p hp t : LiftTangent → ℝ^3) x := by
  rw [coverJet, tensorPath_iteratedFDeriv _ (coverOrbit_contDiff P p hp)]
  have he : (fun a ↦ coverOrbit P p hp a t x) =
      fun a ↦ coverPath P p hp t (x+a) := funext (fun a ↦ coverOrbit_apply P p hp a t x)
  rw [he, iteratedFDeriv_comp_add_left]
  simp only [add_zero]

/-- The cover path is smooth at each time. -/
theorem coverPath_smooth (t : K) :
    ContDiff ℝ ∞ (coverPath P p hp t : LiftTangent → ℝ^3) := by
  have hc := (BoundedContinuousFunction.evalCLM ℝ (0 : LiftTangent)).contDiff.comp
    ((ContinuousMap.evalCLM ℝ t).contDiff.comp (coverOrbit_contDiff P p hp))
  have he : (fun a ↦ coverOrbit P p hp a t 0) =
      (coverPath P p hp t : LiftTangent → ℝ^3) := by
    funext a
    simpa only [zero_add] using coverOrbit_apply P p hp a t 0
  exact he ▸ hc

/-- The periodic cover of a path, as a smooth time field. -/
@[expose] def ofPath : SmoothTimeField K LiftTangent ℝ^3 where
  field := coverPath P p hp
  smooth := coverPath_smooth P p hp
  jet := coverJet P p hp
  jet_eq := coverJet_eq P p hp

/-- The time field evaluates the point field at the covering point. -/
@[simp] theorem ofPath_apply (t : K) (x : LiftTangent) :
    (ofPath P p hp).field t x = pointField P p hp t (coveringMap P x) := by rfl

/-- Uniform pointwise tensor bounds give jet norm bounds for the time field. -/
theorem ofPath_jet_norm_le (n : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ (t : K) (x : LiftTangent),
      ‖iteratedFDeriv ℝ n (fun y ↦ pointField P p hp t (coveringMap P y)) x‖ ≤ C) :
    letI : NormedAddCommGroup
        (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] ℝ^3)) := inferInstance
    ‖(ofPath P p hp).jet n‖ ≤ C := by
  apply (ContinuousMap.norm_le _ hC).2
  intro t
  apply (BoundedContinuousFunction.norm_le hC).2
  intro x
  rw [(ofPath P p hp).jet_eq]
  exact hb t x

end Euler.CylinderSmoothTimeField
