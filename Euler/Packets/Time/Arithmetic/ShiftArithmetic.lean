/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Nat.Notation

/-!
# Shift arithmetic for the coefficient induction

The derivative shifts of (3.39) in the Euler paper: `a_p = 100p - 80` for
the oscillatory coefficients and `b_p = 100p - 140` for the mean ones. The
forcing of grade `p` must have shift `a_p - 10` or `b_p - 10`. Each `_room` lemma is one row of
the table that follows (3.39): a product of known pieces of grades `i` and `j`, with two shifts
for differentiation and multiplication and a margin of eight, still fits below the force shift of
the output grade. `force_shift_dominates_grade` shows that the force shifts grow at least like
`25p`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/


public section

namespace Euler.PacketShiftArithmetic

/-- The oscillatory shift `a_p = 100p - 80` of (3.39). -/
@[expose] def highShift (p : ℕ) : ℕ := 100*p-80
/-- The mean shift `b_p = 100p - 140` of (3.39). -/
@[expose] def meanShift (p : ℕ) : ℕ := 100*p-140
/-- The shift `a_p - 10` required of the oscillatory force. -/
@[expose] def highForceShift (p : ℕ) : ℕ := highShift p-10
/-- The shift `b_p - 10` required of the mean force. -/
@[expose] def meanForceShift (p : ℕ) : ℕ := meanShift p-10

/-- A product of two oscillatory pieces with `i + j = p` fits below the mean
force shift. -/
theorem slow_high_high_room (i j p : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hp : i + j = p) :
    highShift i+highShift j+2+8 ≤ meanForceShift p := by
  dsimp only [highShift, meanShift, meanForceShift]
  omega

/-- A mean piece times an oscillatory piece with `i + j = p + 1` fits below
the high force shift. -/
theorem fast_mean_high_room (i j p : ℕ) (hi : 2 ≤ i) (hj : 1 ≤ j) (hp : i + j = p + 1) :
    meanShift i+highShift j+2+8 ≤ highForceShift p := by
  dsimp only [highShift, meanShift, highForceShift]
  omega

/-- A corrector times an oscillatory piece with `i + j = p + 1` fits below
the mean force shift. -/
theorem fast_corrector_high_room (i j p : ℕ) (hi : 2 ≤ i) (hj : 1 ≤ j) (hp : i + j = p + 1) :
    highShift (i-1)+highShift j+2+8 ≤ meanForceShift p := by
  dsimp only [highShift, meanShift, meanForceShift]
  omega

/-- The previous corrector alone fits below the mean force shift. -/
theorem previous_linear_room (p : ℕ) (hp : 2 ≤ p) :
    highShift (p-1)+2+8 ≤ meanForceShift p := by
  dsimp only [highShift, meanShift, meanForceShift]
  omega

/-- The mean force shift is at most the high force shift. -/
theorem mean_force_le_high_force (p : ℕ) : meanForceShift p ≤ highForceShift p := by
  dsimp only [highShift, meanShift, meanForceShift, highForceShift]
  omega

/-- For `p ≥ 2` both force shifts are at least `25p`. -/
theorem force_shift_dominates_grade (p : ℕ) (hp : 2 ≤ p) :
    25*p ≤ meanForceShift p ∧ 25*p ≤ highForceShift p := by
  dsimp only [highShift, meanShift, meanForceShift, highForceShift]
  omega

end Euler.PacketShiftArithmetic
