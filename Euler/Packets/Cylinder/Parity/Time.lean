/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Cylinder.Parity.Basic

/-!
# Parity of time derivatives

A time derivative witness inherits the parity of the raw field, including at the endpoints of
`[0, T]`, because derivatives within the interval are unique there.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.5 and 3.6: the parity of the coefficients and of the correction.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField.Field

open Set Euler.PacketProfileRecursion

variable {P T : ℝ} [Fact (0 < P)] {raw raw_t : VectorField}
  (G : Field P T raw) (H : Field P T raw_t)

/-- The time derivative has the parity of the raw field. -/
private theorem timeDerivative_parity (hT : 0 < T) (hd : TimeDerivative hT.le G H) (c : ℝ)
    (hpar : ∀ (t : Icc (0 : ℝ) T) x θ, raw (t, (-x, -θ)) = c • raw (t, (x, θ)))
    (t : Icc (0 : ℝ) T) (x : ℝ^3) (θ : ℝ) : raw_t (t, (-x, -θ)) = c • raw_t (t, (x, θ)) := by
  have h₁ := G.raw_hasDerivWithinAt hT.le H hd t (-x) (-θ)
  have h₂ := (G.raw_hasDerivWithinAt hT.le H hd t x θ).const_smul c
  have h₂' : HasDerivWithinAt (fun r ↦ raw (r, (-x, -θ))) (c • raw_t (t, (x, θ)))
      (Icc (0 : ℝ) T) t := h₂.congr_of_mem (fun r hr ↦ hpar ⟨r, hr⟩ x θ) t.property
  exact (h₁.derivWithin ((uniqueDiffOn_Icc hT) _ t.property)).symm.trans
    (h₂'.derivWithin ((uniqueDiffOn_Icc hT) _ t.property))

/-- The time derivative of an odd field is odd. -/
theorem timeDerivative_odd (hT : 0 < T) (hd : TimeDerivative hT.le G H)
    (hpar : ∀ (t : Icc (0 : ℝ) T) x θ, raw (t, (-x, -θ)) = -raw (t, (x, θ)))
    (t : Icc (0 : ℝ) T) (x : ℝ^3) (θ : ℝ) : raw_t (t, (-x, -θ)) = -raw_t (t, (x, θ)) := by
  simpa only [neg_one_smul] using G.timeDerivative_parity H hT hd (-1)
    (by simpa only [neg_one_smul] using hpar) t x θ

end Euler.PacketCylinderField.Field
