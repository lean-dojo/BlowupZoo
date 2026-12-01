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
# Bounds for the high part and for zero fields

The high part `G - ⟨G⟩θ` at most doubles the word amplitude. A witness of the zero raw field has
amplitude zero, which handles the masked grades of a finite family.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5: angle averaging and the subtraction of the average are bounded.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField.Field

open Set Euler.PacketProfileRecursion

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField}

/-- A witness of the zero field has amplitude zero. -/
theorem wordBound_of_zero (G : Field P T raw)
    (hz : ∀ (t : Icc (0 : ℝ) T) x θ, raw (t, (x, θ)) = 0)
    (q : ℕ) (R : ℝ) (d : ℕ) : G.WordBound q R 0 d := by
  have hp : G.path = (Field.zero P T).path :=
    G.path_eq_of_raw_eq (Field.zero P T) (fun t x θ ↦ (hz t x θ).symm)
  exact (wordBound_zero P T q R d).of_path_eq G hp

/-- A normalized witness of the zero field has amplitude zero. -/
theorem wordBound_normalized_of_zero (G : Field P T raw)
    (hz : ∀ (t : Icc (0 : ℝ) T) x θ, raw (t, (x, θ)) = 0)
    (hT : 0 ≤ T) (g : C(Icc (0 : ℝ) T, ℝ)) (hg : ∀ t, 0 < g t)
    (q : ℕ) (R : ℝ) (d : ℕ) : (G.normalized hT g hg).WordBound q R 0 d := by
  apply wordBound_of_zero
  intro t x θ
  change (g (projIcc 0 T hT t))⁻¹ • raw (t, (x, θ)) = 0
  rw [hz t x θ, smul_zero]

variable {G : Field P T raw} {q d : ℕ} {R A : ℝ}

/-- The normalized high part at most doubles the amplitude. -/
theorem WordBound.normalized_highPart (hT : 0 ≤ T)
    (g : C(Icc (0 : ℝ) T, ℝ)) (hg : ∀ t, 0 < g t)
    (hG : (G.normalized hT g hg).WordBound q R A d) :
    (G.highPart.normalized hT g hg).WordBound q R (2*A) d := by
  have h := hG.normalized_sub hT (hG.normalized_angleMean hT)
  simpa only [Field.highPart, two_mul] using h

end Euler.PacketCylinderField.Field
