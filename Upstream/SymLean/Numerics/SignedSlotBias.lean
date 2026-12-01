/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Numerics.PackedSlots
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

/-!
# A slot of a packed number against the bias

## Motivation

A signed slot of a packed number is the slot less the bias (`signedSlot`). A kernel test of a
packed total compares a slot with the bias, or with the bias plus a cap. What does a passed
comparison say about the signed value?

## The idea

Both comparisons are comparisons of natural numbers, and the signed slot is their difference
as an integer. So the signed value is `0` exactly when the slot holds the bias, and a slot of
at most the bias plus `c` has a signed value of at most `c`. For a cap `c = D · 2 ^ g` the
division by `2 ^ g` gives a bound `D` of the value on the grid `2 ^ -g`, as a real number.

## Main results

* `signedSlot_eq_zero_iff` (all widths of a slot, all slots, all numbers): the signed value is
  `0` if and only if the slot holds the bias.
* `signedSlot_le_of_slot_le` (all widths, slots, numbers and caps `c`): a slot of at most the
  bias plus `c` has a signed value of at most `c`, an inequality between integers.
* `signedSlot_div_two_pow_le_of_slot_le` (all widths, slots, numbers, caps `D` and exponents
  `g`): its case `c = D · 2 ^ g` after the division by `2 ^ g`, as a real number.

## Relations

`slot` (`CAS/Numerics/Binary64.lean`), `slotBias`, `signedSlot` (`CAS/Numerics/PackedSlots.lean`).
`signedSlot_eq_zero_of_land` (`CAS/Numerics/PackedLinearAlgebra.lean`) and
`signedSlot_lt_of_signedGuardCheck` (`CAS/Numerics/PackedWindows.lean`) have other hypotheses.
BlowupZoo uses the first and the third statement for the tests of the total of a rule on the
ball (`NavierStokes/Nonuniqueness/ExactCert/AuxSolve/BallTotalClosing.lean`).

## What stays open

A lower bound of a signed slot is not stated.
-/

@[expose] public section

namespace CAS.Numerics

/-- **The signed value of a slot is `0` exactly when the slot holds the bias**, for every width
`w` of a slot, every slot `k` and every number `x`: the signed value is the slot less the bias
`slotBias w`. A test of a total compares the slot of a part that has to vanish with the bias,
and this is what a passed comparison gives. -/
theorem signedSlot_eq_zero_iff {w k x : ℕ} : signedSlot w k x = 0 ↔ slot w k x = slotBias w := by
  unfold signedSlot
  omega

/-- **A slot of at most the bias plus `c` has a signed value of at most `c`**, for every width
`w` of a slot, every slot `k`, every number `x` and every natural number `c`: an inequality
between integers, the signed value being the slot less the bias `slotBias w`. -/
theorem signedSlot_le_of_slot_le {w k x c : ℕ} (h : slot w k x ≤ slotBias w + c) :
    signedSlot w k x ≤ c := by
  unfold signedSlot
  omega

/-- **A slot of at most the bias plus `D · 2 ^ g` has a signed value of at most `D` after the
division by `2 ^ g`**, for every width `w` of a slot, every slot `k`, every number `x` and all
natural numbers `D`, `g`: the case `c = D · 2 ^ g` of `signedSlot_le_of_slot_le`, as a real
number. A test of a total compares a slot with a cap in this form, with `g` the binary
exponent of the unit of the slot. -/
theorem signedSlot_div_two_pow_le_of_slot_le {w k x D g : ℕ}
    (h : slot w k x ≤ slotBias w + D * 2 ^ g) : (signedSlot w k x : ℝ) / 2 ^ g ≤ D := by
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast signedSlot_le_of_slot_le h

end CAS.Numerics
