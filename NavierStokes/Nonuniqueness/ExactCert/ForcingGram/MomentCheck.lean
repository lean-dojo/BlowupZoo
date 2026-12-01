/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Moment
import CAS.Numerics.Tactic

/-!
# The moment row of the forcing rows is checked

## Motivation

The row programs of the Gram matrix of the fields `F_j^U` of (4.83) read the moments of `sin θ`
from a stored row. Is the stored row the row of its definition?

## The idea

Yes: the kernel computes the 2,417 slots of `laurentMoment 50 1209` and compares. It also adds
the stored slots up: the sizes of the moment-weighted rows need their sum.

## Main results

* `forcingMomentLit_check` (one example): the stored row is
  `packSlots 160 (2 * 1209 - 1) (laurentMoment 50 1209)`, the hypothesis `hmom` of level 8's
  `LaurentKernel.momentVal_eq` and `abs_kernelWeight_sub_le` for a program with `Wp = 160`,
  `Tp = 604` and this row.
* `forcingMomentLit_sum_le` (one example): the 2,417 stored moments add up to at most `2⁵⁰`.

## Relations

Twin of `EvenInteraction.evenMomentLit_check`
(`Profile/FiniteRank/EvenInteraction/KernelChecks.lean`).

## What stays open

Nothing here.
Written by `Computation/Exact/generate-forcing-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- **The stored moment row is the packed row of the moments** on the grid `2⁻⁵⁰`, over the
`2 · 1209 - 1` slots of the window `604`. -/
theorem forcingMomentLit_check :
    forcingMomentLit = packSlots 160 (2 * 1209 - 1) (laurentMoment 50 1209) := by
  cega

/-- **The stored moments away from the centre add up to at most `2⁵⁰`**: the sum of the 2,417
slots of the stored row. With the central moment `2⁵⁰` the absolute values of the entries of
the signed moment row add up to at most `2⁵¹`, the bound that the sizes of the moment-weighted
rows use. -/
theorem forcingMomentLit_sum_le :
    natSum 2417 (fun r ↦ slot 160 r forcingMomentLit) ≤ 2 ^ 50 := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
