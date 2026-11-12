/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Cylinder.Field.Unique

public import Euler.Packets.Cylinder.Budgets.Weighted.Linear

/-!
# Transfer of word bounds

Word bounds, plain or normalized, pass between witnesses of pointwise equal raw fields.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.1.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField.Field

open Set Euler.PacketProfileRecursion

variable {P T : ℝ} [Fact (0 < P)] {raw raw' : VectorField}
  {G : Field P T raw} (H : Field P T raw')

/-- Word bounds pass to a witness of an equal raw field. -/
theorem WordBound.of_raw_eq {q d : ℕ} {R A : ℝ} (hG : G.WordBound q R A d)
    (he : ∀ (t : Icc (0 : ℝ) T) x θ, raw' (t, (x, θ)) = raw (t, (x, θ))) :
    H.WordBound q R A d :=
  hG.of_path_eq H (H.path_eq_of_raw_eq G (fun t x θ ↦ (he t x θ).symm))

/-- Normalized word bounds pass to a witness of an equal raw field. -/
theorem WordBound.normalized_of_raw_eq (hT : 0 ≤ T)
    (g : C(Icc (0 : ℝ) T, ℝ)) (hg : ∀ t, 0 < g t)
    {q d : ℕ} {R A : ℝ} (hG : (G.normalized hT g hg).WordBound q R A d)
    (he : ∀ (t : Icc (0 : ℝ) T) x θ, raw' (t, (x, θ)) = raw (t, (x, θ))) :
    (H.normalized hT g hg).WordBound q R A d := by
  apply hG.of_raw_eq
  intro t x θ
  change (g (projIcc 0 T hT t))⁻¹ • raw' (t, (x, θ)) =
    (g (projIcc 0 T hT t))⁻¹ • raw (t, (x, θ))
  rw [he t x θ]

end Euler.PacketCylinderField.Field
