/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.OddLamCheck00
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.OddLamCheck01
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.OddLamCheck10
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.OddLamCheck11
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.OddLamCheck20
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.OddLamCheck21
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.OddLamCheck30
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.OddLamCheck31
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.OddLamCheck40
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.OddLamCheck41
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.OddLamCheck50
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.OddLamCheck51

/-!
# The coefficient rows of the odd class for the forcing rows are checked

## Motivation

The program of the columns of the raw eigenfunction is sound only if its coefficient rows are
the rounded Laurent coefficients of the odd class. Do the 900 stored rows hold them?

## The idea

The twelve modules `OddLamCheck00.lean` to `OddLamCheck51.lean` let the kernel compare the rows of
each group in two halves. Here the checks are restated for every group and every row.

## Main results

* `forcingLam_check` (one example): for `g < 6` and `l < 150` the row `l` of the literal
  `forcingLamLit g` is `oddLamRowSpec g l`, and `oddLamBoundOk g l` holds.

## Relations

Twin of level 8's `EvenInteraction.evenKernel_lam_check`
(`Profile/FiniteRank/EvenInteraction/Instance.lean`). The left side is
`(eigenKernel forcingLamLit m).lam g l` for every `m`, by definition
(`Exact/Transport/NovemberPrograms.lean`).

## What stays open

That `oddLamRowSpec g l` holds the rounded Laurent coefficients of the kinds of the odd class is
not proved here.
Written by `Computation/Exact/generate-forcing-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank.Laurent

/-- **The coefficient rows of the odd class are checked**: every stored row is the row of its
definition, and every coefficient is below `2⁶⁸`. -/
theorem forcingLam_check {g l : ℕ} (hg : g < 6) (hl : l < 150) :
    slotLookup (160 * 601 * groupSize g) 0 8 (forcingLamLit g) l = oddLamRowSpec g l ∧
      oddLamBoundOk g l = true := by
  interval_cases g
  · rcases (show l < 75 ∨ (75 ≤ l ∧ l < 150) by omega) with h | h
    · exact forcingLamLit0_check0 l (by omega) (by omega)
    · exact forcingLamLit0_check1 l (by omega) (by omega)
  · rcases (show l < 75 ∨ (75 ≤ l ∧ l < 150) by omega) with h | h
    · exact forcingLamLit1_check0 l (by omega) (by omega)
    · exact forcingLamLit1_check1 l (by omega) (by omega)
  · rcases (show l < 75 ∨ (75 ≤ l ∧ l < 150) by omega) with h | h
    · exact forcingLamLit2_check0 l (by omega) (by omega)
    · exact forcingLamLit2_check1 l (by omega) (by omega)
  · rcases (show l < 75 ∨ (75 ≤ l ∧ l < 150) by omega) with h | h
    · exact forcingLamLit3_check0 l (by omega) (by omega)
    · exact forcingLamLit3_check1 l (by omega) (by omega)
  · rcases (show l < 75 ∨ (75 ≤ l ∧ l < 150) by omega) with h | h
    · exact forcingLamLit4_check0 l (by omega) (by omega)
    · exact forcingLamLit4_check1 l (by omega) (by omega)
  · rcases (show l < 75 ∨ (75 ≤ l ∧ l < 150) by omega) with h | h
    · exact forcingLamLit5_check0 l (by omega) (by omega)
    · exact forcingLamLit5_check1 l (by omega) (by omega)

end NavierStokes.Nonuniqueness.Exact.November
