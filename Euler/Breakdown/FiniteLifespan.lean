/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Outline

/-!
# Compact support, nontriviality and the lifespan bound for the limiting datum

`EulerPacketInduction.initialDatum_blowup` (`Euler.Outline`) proves Theorem 1.1 for the limiting
initial velocity `u₀` of (6.3). Three of its conclusions are used by name in
`Euler.Comparator.Solution`: `u₀` has compact support, it is not identically zero, and its maximal
lifespan satisfies `T* ≤ 1`. This module states each of them as a projection of that theorem, so
the Comparator solution goes through the Outline.

## Main results

* `EulerPacketInduction.initialDatum_compact`: `u₀` has compact support.
* `EulerPacketInduction.initialDatum_nonzero`: `u₀ ≠ 0`.
* `EulerPacketInduction.lifespan_le_one`: `T* ≤ 1`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Theorem 1.1 and Sections 5.2, 6.1 and 6.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 15.1, 18 and 19.
-/

public section

namespace EulerPacketInduction

/-- The limiting datum has compact support. -/
theorem initialDatum_compact : HasCompactSupport initialDatum.field := initialDatum_blowup.2.1

/-- The constructed initial velocity is not identically zero: the zero field has a smooth
solution on every interval, while `initialDatum` has the finite lifespan `lifespan`. -/
theorem initialDatum_nonzero : initialDatum.field ≠ 0 := initialDatum_blowup.2.2.2.1

/-- The maximal lifespan satisfies `T* ≤ 1`. -/
theorem lifespan_le_one : lifespan.duration ≤ 1 := initialDatum_blowup.2.2.2.2.2.1

end EulerPacketInduction
