/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.TableBandRows00
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.TableBandRows01
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.TableBandRows02
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.TableBandRows03
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.TableBandRows04
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.TableBandRows05
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.TableBandRows06
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.TableBandRows07
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.TableBandRows08
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.TableBandRows09
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.TableBandRows10
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.TableBandRows11
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.TableBandRows12
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.TableBandRows13
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.TableBandRows14
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.TableBandRows15
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.TableBandRows16
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.TableBandRows17
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.TableBandRows18
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.TableBandRows19
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.TableBandRows20
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.TableBandRows21
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.TableBandRows22
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.TableBandRows23
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.TableBandRows24
import Mathlib.Tactic.IntervalCases

/-!
# The exact band lists of the residual table of the November odd inverse fields as two stored rows

## Motivation

The remainder of the radial rule of the ball family of (4.78) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is bounded through tests on the sum over the 25 columns of the band
lists of their residual tables (`residualTableCaps`). Each list is a rational program on the
stored masses, and a kernel that sums 25 of them and uses the sum several times computes each
again at every use: such a test was out of reach. Which stored numbers ARE these lists for the
November odd inverse fields, so that a kernel reads them?

## The idea

A rational number is the quotient of its numerator by its denominator. Lean computes two rows,
the numerators and the denominators of the entries of the three lists, when the module is
elaborated (`nat_literal%`, with the producers `packNums`, `packDens`), and the kernel walks
each computed list once and tests that it has 34 entries and that every entry has the numerator
and the denominator of its two slots (`slotQuotientsCheck`). So each list is equal to the list
of the quotients of the slots (`eq_slotQuotients_of_slotQuotientsCheck`), and no number is
rounded. The stored numbers are data; the check is what is proved. The two stored rows and their
check are in `TableBandRows‹j›.lean`.

## Main results

For the November data (one example: the 25 stored odd inverse fields).

* `tableBandNums j`, `tableBandDens j`: the two stored rows of the field `j`.
* `tableBandRows_check`: the kernel checks of `TableBandRows‹j›.lean` for every field.

## Relations

`packNums`, `packDens`, `slotQuotientsCheck`, `slotQuotients`,
`eq_slotQuotients_of_slotQuotientsCheck` (`Upstream/SymLean/Numerics/SlotQuotients.lean`);
`residualTableCaps` (`TableBudgetRows.lean`); the stored masses of the series
(`DataSeriesMasses‹j›.lean`). The tests of the remainder on the stored lists are in
`ColumnRemainderChecks.lean`, where `residualTableCaps_eq_slotQuotients` reads a list from the
two rows.

## What stays open

Nothing beyond the check.

Written by `Computation/Exact/generate-odd-program-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open CAS.Numerics PDE.Analysis

/-- The stored row of the numerators of the band lists of the residual table of the field `j`, for
the 25 fields; `0` past the last field. -/
def tableBandNums (j : ℕ) : ℕ :=
  List.getD [tableBandNums00, tableBandNums01, tableBandNums02, tableBandNums03,
    tableBandNums04, tableBandNums05, tableBandNums06, tableBandNums07,
    tableBandNums08, tableBandNums09, tableBandNums10, tableBandNums11,
    tableBandNums12, tableBandNums13, tableBandNums14, tableBandNums15,
    tableBandNums16, tableBandNums17, tableBandNums18, tableBandNums19,
    tableBandNums20, tableBandNums21, tableBandNums22, tableBandNums23,
    tableBandNums24] j 0

/-- The stored row of the denominators of the band lists of the residual table of the field `j`, for
the 25 fields; `0` past the last field. -/
def tableBandDens (j : ℕ) : ℕ :=
  List.getD [tableBandDens00, tableBandDens01, tableBandDens02, tableBandDens03,
    tableBandDens04, tableBandDens05, tableBandDens06, tableBandDens07,
    tableBandDens08, tableBandDens09, tableBandDens10, tableBandDens11,
    tableBandDens12, tableBandDens13, tableBandDens14, tableBandDens15,
    tableBandDens16, tableBandDens17, tableBandDens18, tableBandDens19,
    tableBandDens20, tableBandDens21, tableBandDens22, tableBandDens23,
    tableBandDens24] j 0

/-- The three band lists of the residual table of every field have 34 entries with the numerators
and the denominators of the two stored rows: the kernel checks of the 25 fields. -/
theorem tableBandRows_check : ∀ j < 25,
    slotQuotientsCheck 512 3 34 (residualTableCaps 191 (seriesMasses j))
      (tableBandNums j) (tableBandDens j) = true := by
  intro j hj
  interval_cases j
  exacts [tableBandRows00_check, tableBandRows01_check, tableBandRows02_check,
    tableBandRows03_check, tableBandRows04_check, tableBandRows05_check,
    tableBandRows06_check, tableBandRows07_check, tableBandRows08_check,
    tableBandRows09_check, tableBandRows10_check, tableBandRows11_check,
    tableBandRows12_check, tableBandRows13_check, tableBandRows14_check,
    tableBandRows15_check, tableBandRows16_check, tableBandRows17_check,
    tableBandRows18_check, tableBandRows19_check, tableBandRows20_check,
    tableBandRows21_check, tableBandRows22_check, tableBandRows23_check,
    tableBandRows24_check]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
