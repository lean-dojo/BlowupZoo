/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Cover.Derivative
public import Euler.Packets.Profile.Recursion.Basic

/-!
# Cylinder-path witnesses of packet fields

A raw packet field on `[0, T] × ℝ³ × ℝ` is represented by a continuous path in the lifted `L²`
space of `ℝ³ × ℝ/Pℤ`, with a smooth translation orbit, whose point values agree with the raw
field. Smoothness in `(x, θ)` and the first derivatives then follow from the path. A time
derivative is a second witness that is the derivative within `[0, T]` of the path in `L²`; it
gives the pointwise time derivative and the time part of the sliced jet.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.1.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.CylinderSmoothOrbit
  Euler.LpCylinderTranslation Euler.LiftedWeakDerivative Euler.PacketPointJets
  Euler.PacketProfileRecursion Euler.VolterraConvolution
open scoped ContDiff

/-- A continuous lifted `L²` path with smooth translation orbit that represents a raw packet
field. -/
structure Field (P T : ℝ) [Fact (0 < P)] (raw : VectorField) where
  /-- The continuous path in the lifted `L²` space. -/
  path : C(Icc (0 : ℝ) T, LiftL2 P)
  /-- The translation orbit of the path is smooth. -/
  orbit : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a path)
  /-- The raw field is the point field of the path. -/
  raw_eq : ∀ (t : Icc (0 : ℝ) T) x θ,
    raw (t, (x, θ)) = pointField P path orbit t (x, (θ : AddCircle P))

variable {P T : ℝ} [Fact (0 < P)] {raw raw_t : VectorField}

/-- `H` is the time derivative of `G` within `[0, T]`, as paths in the lifted `L²` space. -/
@[expose] def TimeDerivative (hT : 0 ≤ T) (G : Field P T raw) (H : Field P T raw_t) : Prop :=
  ∀ t : Icc (0 : ℝ) T, HasDerivWithinAt (extendPath T hT G.path)
    (H.path t) (Icc (0 : ℝ) T) t

namespace Field

variable (G : Field P T raw)

include G in
/-- Each time slice of the raw field is smooth in `(x, θ)`. -/
theorem raw_smooth (t : Icc (0 : ℝ) T) :
    ContDiff ℝ ∞ (fun y : ℝ^3 × ℝ ↦ raw (t, y)) := by
  have he : (fun y : ℝ^3 × ℝ ↦ raw (t, y)) =
      fun y : LiftTangent ↦ pointField P G.path G.orbit t (y.1, (y.2 : AddCircle P)) :=
    funext (fun y ↦ G.raw_eq t y.1 y.2)
  rw [he]
  exact coverField_contDiff P _ (pointField_smooth P G.path G.orbit t)

/-- The spatial derivative of the raw field is that of the point field of the path. -/
theorem raw_fderiv (t : Icc (0 : ℝ) T) (x : ℝ^3) (θ : ℝ) :
    fderiv ℝ (fun y : ℝ^3 × ℝ ↦ raw (t, y)) (x, θ) =
      fieldFDeriv P (pointField P G.path G.orbit t) (x, (θ : AddCircle P)) := by
  have he : (fun y : ℝ^3 × ℝ ↦ raw (t, y)) =
      fun y : LiftTangent ↦ pointField P G.path G.orbit t (y.1, (y.2 : AddCircle P)) :=
    funext (fun y ↦ G.raw_eq t y.1 y.2)
  rw [he, coverField_fderiv]

/-- The raw field has the pointwise time derivative given by the derivative witness. -/
theorem raw_hasDerivWithinAt (hT : 0 ≤ T) (H : Field P T raw_t)
    (h : TimeDerivative hT G H) (t : Icc (0 : ℝ) T) (x : ℝ^3) (θ : ℝ) :
    HasDerivWithinAt (fun r ↦ raw (r, (x, θ))) (raw_t (t, (x, θ))) (Icc (0 : ℝ) T) t := by
  have hd := pointField_hasDerivWithinAt P T hT G.path H.path G.orbit H.orbit h t
    (x, (θ : AddCircle P))
  rw [← H.raw_eq t x θ] at hd
  apply hd.congr_of_mem _ t.property
  intro r hr
  simpa only [projIcc_of_mem hT hr] using G.raw_eq ⟨r, hr⟩ x θ

/-- The time part of the sliced jet is the derivative witness. -/
theorem slicedJet_temporal (hT : 0 < T) (H : Field P T raw_t)
    (h : TimeDerivative hT.le G H) (t : Icc (0 : ℝ) T) (x : ℝ^3) (θ : ℝ) :
    (slicedJet (Icc (0 : ℝ) T) raw (t, (x, θ))).2 timeDirection = raw_t (t, (x, θ)) :=
  slicedJet_time_eq _ _ _ _ ((uniqueDiffOn_Icc hT) _ t.property)
    (G.raw_hasDerivWithinAt hT.le H h t x θ)

end Field
end Euler.PacketCylinderField
