/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Cylinder.Field.Basic
public import Euler.Analysis.Cylinder.Reflection.Field

/-!
# Parity of field witnesses

The raw field satisfies `raw(t, -x, -θ) = c raw(t, x, θ)` exactly when the reflection of each
path slice is `c` times the slice. The odd case `c = -1` is spelled out.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.5 and 3.6: the parity of the coefficients and of the correction.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField.Field

open Set MeasureTheory Euler.CylinderSmoothOrbit Euler.MetricTransport Euler.CylinderFieldReflection
  Euler.PacketProfileRecursion

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField} (G : Field P T raw)

/-- Raw parity gives parity of the path slice. -/
private theorem reflection_eq_of_raw_parity (c : ℝ) (t : Icc (0 : ℝ) T)
    (h : ∀ x θ, raw (t, (-x, -θ)) = c • raw (t, (x, θ))) :
    reflection P (G.path t) = c • G.path t := by
  apply reflection_of_representative P (G.path t) (pointField P G.path G.orbit t)
    (pointField_ae P G.path G.orbit t) c
  rintro ⟨x, z⟩
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective z
  have he := h x θ
  rw [G.raw_eq t (-x) (-θ), G.raw_eq t x θ] at he
  simpa only [AddCircle.coe_neg, hθ, Prod.neg_mk] using he

/-- Parity of the path slice gives raw parity. -/
private theorem raw_parity_of_reflection (c : ℝ) (t : Icc (0 : ℝ) T)
    (h : reflection P (G.path t) = c • G.path t) (x : ℝ^3) (θ : ℝ) :
    raw (t, (-x, -θ)) = c • raw (t, (x, θ)) := by
  have he := representative_of_reflection P (G.path t) (pointField P G.path G.orbit t)
    (pointField_ae P G.path G.orbit t)
    (smoothField_continuous P _ (pointField_smooth P G.path G.orbit t)) c h (x, (θ : AddCircle P))
  rw [G.raw_eq t (-x) (-θ), G.raw_eq t x θ]
  simpa only [AddCircle.coe_neg, Prod.neg_mk] using he

/-- An odd raw field has odd path slices. -/
theorem reflection_neg_of_raw_odd (t : Icc (0 : ℝ) T)
    (h : ∀ x θ, raw (t, (-x, -θ)) = -raw (t, (x, θ))) :
    reflection P (G.path t) = -G.path t := by
  have he := G.reflection_eq_of_raw_parity (-1) t (by simpa only [neg_one_smul] using h)
  simpa only [neg_one_smul] using he

/-- Odd path slices give an odd raw field. -/
theorem raw_odd_of_reflection_neg (t : Icc (0 : ℝ) T)
    (h : reflection P (G.path t) = -G.path t) (x : ℝ^3) (θ : ℝ) :
    raw (t, (-x, -θ)) = -raw (t, (x, θ)) := by
  have he := G.raw_parity_of_reflection (-1) t (by simpa only [neg_one_smul] using h) x θ
  simpa only [neg_one_smul] using he

end Euler.PacketCylinderField.Field
