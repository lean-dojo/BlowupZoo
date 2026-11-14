/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Pressure.Representatives.SmoothRepresentative
public import Euler.Analysis.Cylinder.Lp.Translation.Orbit
import Euler.Analysis.IsometricAction.Calculus
public import Euler.Analysis.Sobolev.Embedding.JointEvaluation

/-!
# Sobolev jets and smooth representatives from smooth orbits

A field in cylinder L² has a smooth orbit when its translation orbit under the `ℝ³ × ℝ` cover action
is smooth. All angular derivatives are kept. The strong derivatives of the orbit build the Sobolev
arrays and a smooth representative, without separate spatial regularity assumptions.

## Main definitions

* `SmoothOrbit`: the mixed L² translation orbit of `u` is smooth
* `orbitDerivative`: the L² derivative of the orbit at zero in a cover direction
* `spatialJet`: the strong jet of all mixed orbit derivatives up to order `q`
* `sobolev`: the Sobolev element of a field with smooth orbit
* `representative`: the smooth representative of a field with smooth orbit

## Main results

* `orbitDerivative_translation`: orbit derivatives transform by translation
* `orbitDerivative_smooth`: orbit derivatives have smooth orbits
* `orbitDerivative_hasDerivAt`: these derivatives are exactly the existing strong cylinder
  directional derivatives
* `spatialJet_norm`: the exact fixed-Hq jet sum equals the full mixed word base norm, with no
  dimension factor
* `exists_smooth_representative`: a field with smooth orbit has a smooth representative
* `representative_smooth`: the representative has smooth local lifts
* `representative_ae`: the representative represents the field

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderSmoothOrbit

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.SpatialSobolevInverse
  Euler.CylinderSobolev Euler.PressureSpatialRegularity Euler.MetricTransport
  Euler.LpCylinderTranslation Euler.CylinderSobolevSpace Euler.ParameterWordGevrey
open scoped ContDiff

variable (period : ℝ) [Fact (0 < period)]

/-- The mixed L² translation orbit of `u` is smooth. -/
abbrev SmoothOrbit (u : LiftL2 period) : Prop :=
  ContDiff ℝ ∞ (fun a : LiftTangent ↦ translate period a u)

/-- The L² derivative of the orbit at zero in a cover direction. -/
def orbitDerivative (u : LiftL2 period) (v : LiftTangent) : LiftL2 period :=
  fderiv ℝ (fun a : LiftTangent ↦ translate period a u) 0 v

/-- Orbit derivatives transform by translation. -/
theorem orbitDerivative_translation (u : LiftL2 period) (hu : SmoothOrbit period u)
    (v a : LiftTangent) :
    translate period a (orbitDerivative period u v) =
      fderiv ℝ (fun b : LiftTangent ↦ translate period b u) a v := by
  have h := Euler.IsometricAction.hasFDerivAt_all (translate period) (translate_add period) u
    (fderiv ℝ (fun b : LiftTangent ↦ translate period b u) 0)
    ((hu.differentiable (by simp) (0 : LiftTangent)).hasFDerivAt) a
  exact (congrArg (fun D : LiftTangent →L[ℝ] LiftL2 period ↦ D v) h.fderiv).symm

/-- Orbit derivatives have smooth orbits. -/
theorem orbitDerivative_smooth (u : LiftL2 period) (hu : SmoothOrbit period u) (v : LiftTangent) :
    SmoothOrbit period (orbitDerivative period u v) := by
  have he : (fun a : LiftTangent ↦ translate period a (orbitDerivative period u v)) =
      fun a : LiftTangent ↦ fderiv ℝ (fun b : LiftTangent ↦ translate period b u) a v :=
    funext (fun a ↦ orbitDerivative_translation period u hu v a)
  change ContDiff ℝ ∞ _
  rw [he]
  exact (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- These derivatives are exactly the existing strong cylinder directional derivatives. -/
private theorem orbitDerivative_hasDerivAt (u : LiftL2 period) (hu : SmoothOrbit period u)
    (v : LiftTangent) :
    HasDerivAt
    (fun t : ℝ ↦ Euler.LiftedGradientSpace.translation period (translationPath period v t) u)
      (orbitDerivative period u v) 0 := by
  have h := (hu.differentiable (by simp) (0 : LiftTangent)).hasFDerivAt
  have ht : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
    simpa only [id_eq,one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hd := h.comp_hasDerivAt_of_eq (0 : ℝ) ht (by simp)
  exact hd

/-- The strong jet of all mixed orbit derivatives up to order `q`. -/
@[expose] def spatialJet (q : ℕ) (u : LiftL2 period) (hu : SmoothOrbit period u) :
    SpatialJet period standardDirection q u :=
  match q with
  | 0 => .zero u
  | n+1 => .succ
      (fun i ↦ orbitDerivative period u (standardDirection i))
      (fun i ↦ spatialJet n (orbitDerivative period u (standardDirection i))
        (orbitDerivative_smooth period u hu (standardDirection i)))
      (fun i ↦ by exact orbitDerivative_hasDerivAt period u hu (standardDirection i))

/-- The exact fixed-Hq jet sum equals the full mixed word base norm, with no dimension factor. -/
theorem spatialJet_norm (q : ℕ) (u : LiftL2 period) (hu : SmoothOrbit period u) :
    (spatialJet period q u hu).sobolevNorm =
      baseSize standardDirection q (fun a : LiftTangent ↦ translate period a u) 0 := by
  induction q generalizing u with
  | zero => simp only [spatialJet,SpatialJet.sobolevNorm,baseSize_zero,translate_zero]
  | succ q ih =>
    rw [baseSize_succ standardDirection q _ hu]
    change ‖u‖ + ∑ i, (spatialJet period q (orbitDerivative period u (standardDirection i))
      (orbitDerivative_smooth period u hu (standardDirection i))).sobolevNorm = _
    rw [translate_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro i _hi
    rw [ih]
    congr 1
    funext a
    exact orbitDerivative_translation period u hu (standardDirection i) a

/-- The Sobolev element of a field with smooth orbit. -/
@[expose]
def sobolev (q : ℕ) (u : LiftL2 period) (hu : SmoothOrbit period u) : SobolevSpace period q :=
  ofJet period (spatialJet period q u hu)

/-- The Sobolev element has the given L² value. -/
@[simp] theorem sobolev_value (q : ℕ) (u : LiftL2 period) (hu : SmoothOrbit period u) :
    value period (sobolev period q u hu) = u := value_ofJet period _

/-- A field with smooth orbit has a smooth representative. -/
theorem exists_smooth_representative (u : LiftL2 period) (hu : SmoothOrbit period u) :
    ∃ g : LiftDomain period → ℝ^3,
      (∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) ∧
      (u : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] g :=
  Euler.SmoothPressureRepresentative.exists_smooth_representative period u
      (fun q ↦ spatialJet period q u hu)

/-- The smooth representative of a field with smooth orbit. -/
def representative (u : LiftL2 period) (hu : SmoothOrbit period u) : LiftDomain period → ℝ^3 :=
  Classical.choose (exists_smooth_representative period u hu)

/-- The representative has smooth local lifts. -/
theorem representative_smooth (u : LiftL2 period) (hu : SmoothOrbit period u)
    (x : LiftDomain period) :
    ContDiff ℝ ∞ (localFieldLift period (representative period u hu) x) :=
  (Classical.choose_spec (exists_smooth_representative period u hu)).1 x

/-- The representative represents the field. -/
theorem representative_ae (u : LiftL2 period) (hu : SmoothOrbit period u) :
    (u : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] representative period u hu :=
  (Classical.choose_spec (exists_smooth_representative period u hu)).2

end Euler.CylinderSmoothOrbit
