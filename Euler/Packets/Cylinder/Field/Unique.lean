/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Cylinder.Field.Algebra.Basic

/-!
# Uniqueness of field witnesses

The path of a field witness is determined by the raw field, since the point field of a smooth
path determines the path in `L²`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.1.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField.Field

open Set MeasureTheory Euler.CylinderSmoothOrbit Euler.PacketProfileRecursion

variable {P T : ℝ} [Fact (0 < P)] {raw raw' : VectorField}

/-- Two witnesses of the same raw field have the same path. -/
theorem path_eq_of_same_raw (G H : Field P T raw) : G.path = H.path := by
  apply ContinuousMap.ext
  intro t
  apply Lp.ext
  filter_upwards [pointField_ae P G.path G.orbit t, pointField_ae P H.path H.orbit t] with z hg hh
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective z.2
  have he := (G.raw_eq t z.1 θ).symm.trans (H.raw_eq t z.1 θ)
  rw [hθ] at he
  exact hg.trans (he.trans hh.symm)

/-- Witnesses of pointwise equal raw fields have the same path. -/
theorem path_eq_of_raw_eq (G : Field P T raw) (H : Field P T raw')
    (he : ∀ (t : Icc (0 : ℝ) T) x θ, raw' (t, (x, θ)) = raw (t, (x, θ))) :
    G.path = H.path :=
  (G.congr he).path_eq_of_same_raw H

end Euler.PacketCylinderField.Field
