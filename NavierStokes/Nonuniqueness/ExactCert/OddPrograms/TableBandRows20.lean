/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.TableBudgetRows
public import Upstream.SymLean.Numerics.SlotQuotients
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating the stored numbers.
meta import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.TableBudgetRows -- shake: keep
meta import Upstream.SymLean.Numerics.SlotQuotients -- shake: keep

/-!
# The exact band lists of the residual table of field `20` as two stored rows

## Motivation

The remainder of the radial rule of the ball family of (4.78) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is bounded through tests on the sum over the 25 columns of the band
lists of their residual tables (`residualTableCaps`). Each list is a rational program on the
stored masses, and a kernel that sums 25 of them and uses the sum several times computes each
again at every use: such a test was out of reach. Which stored numbers ARE these lists for field
`20`, so that a kernel reads them?

## The idea

A rational number is the quotient of its numerator by its denominator. Lean computes two rows,
the numerators and the denominators of the entries of the three lists, when the module is
elaborated (`nat_literal%`, with the producers `packNums`, `packDens`), and the kernel walks
each computed list once and tests that it has 34 entries and that every entry has the numerator
and the denominator of its two slots (`slotQuotientsCheck`). So each list is equal to the list
of the quotients of the slots (`eq_slotQuotients_of_slotQuotientsCheck`), and no number is
rounded. The stored numbers are data; the check is what is proved. The two stored rows and their
check are in this module.

## Main results

* `tableBandNums20`, `tableBandDens20`, `tableBandRows20_check` (one example, field `20`): the
  two stored rows and their kernel check.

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

/-- The numerators of the entries of the band lists of the three components of the residual table of
field `20` at the November profile and the stored eigenvalue: the slot `34 k + b` of 512 bits holds
the numerator of the band `b` of the component `k`, for the 34 bands of a component. -/
def tableBandNums20 : ℕ :=
  nat_literal% (packNums 512 3 34 (residualTableCaps 191 seriesMasses20))

/-- The denominators of the entries of the band lists of the three components of the residual table
of field `20`, slot by slot as the numerators. -/
def tableBandDens20 : ℕ :=
  nat_literal% (packDens 512 3 34 (residualTableCaps 191 seriesMasses20))

/-- Each of the three band lists of the residual table of field `20` has 34 entries, and every entry
has the numerator and the denominator of its two slots: a kernel check. -/
theorem tableBandRows20_check :
    slotQuotientsCheck 512 3 34 (residualTableCaps 191 seriesMasses20)
      tableBandNums20 tableBandDens20 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPrograms
