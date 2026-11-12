/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Grades.Absorption

/-!
# Absorbing linear-operator amplitudes

A single spare shift absorbs every fixed linear-operator amplitude `A ≤ R`
at the same radius, since `A M_{R,d}(n) ≤ M_{R,d+1}(n)`. Word bounds of
amplitude `A` thus become word bounds of amplitude one.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

namespace Euler.Gevrey

/-- One extra shift absorbs an amplitude `A ≤ R`: `A M_{R,d}(n) ≤ M_{R,d+1}(n)`. -/
private theorem amplitude_absorbed (A R : ℝ) (hA : 0 ≤ A) (hAR : A ≤ R) (d n : ℕ) :
    A*majorant R d n ≤ majorant R (d+1) n := by
  have hcount : 1 ≤ (d+1)^2 := by
    simpa only [one_pow] using Nat.pow_le_pow_left (by omega : 1 ≤ d+1) 2
  have h := finite_cost_absorbed A R hA hAR 1 (d+1) n (by omega) hcount
  simpa only [Nat.cast_one, mul_one, Nat.add_sub_cancel] using h

end Euler.Gevrey

namespace Euler.PacketCylinderField.Field

open Euler.Gevrey Euler.PacketProfileRecursion

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField} {G : Field P T raw}
  {q d e : ℕ} {R A : ℝ}

/-- A word bound with amplitude `A ≤ R` becomes one of amplitude one at the
next shift. -/
private theorem WordBound.absorb_amplitude (hG : G.WordBound q R A d) (hA : 0 ≤ A) (hAR : A ≤ R) :
    G.WordBound q R 1 (d+1) := by
  intro n
  simpa only [one_mul] using (hG n).trans (amplitude_absorbed A R hA hAR d n)

/-- A word bound with amplitude `A ≤ R` gives amplitude one at every shift
`e ≥ d+1`, when `R ≥ 1`. -/
theorem WordBound.absorb_amplitude_to (hG : G.WordBound q R A d)
    (hR : 1 ≤ R) (hA : 0 ≤ A) (hAR : A ≤ R) (hde : d + 1 ≤ e) : G.WordBound q R 1 e :=
  (hG.absorb_amplitude hA hAR).mono_shift hR zero_le_one hde

end Euler.PacketCylinderField.Field
