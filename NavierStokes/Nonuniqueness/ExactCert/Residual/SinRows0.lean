/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.TableRows
public import NavierStokes.Nonuniqueness.ExactCert.Residual.TrigTable1410Data
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.ExactCert.Residual.TableRows -- shake: keep
meta import NavierStokes.Nonuniqueness.ExactCert.Residual.TrigTable1410Data -- shake: keep

/-!
# The sines of the frequencies at the nodes in `θ`, rows 0 to 63

## Motivation

Which numbers does the residual certificate of the November profile read as the sines of the
frequencies at the nodes in `θ`, rows 0 to 63?

## The idea

Each row is one literal, computed from its definition by compiled code when this module is
elaborated (`nat_literal%`), and a balanced `cond` tree selects the row of an index. Nothing is
proved here. The kernel compares every row with its definition in the module of the checks.

## Main results

* `sinRows0` (one example, the tables of 350 angular modes and 1410 panels): the rows 0 to 63.

## Relations

The definitions of the rows are in `Residual.TableRows`. Level 8 stores its rows of 150 angular
modes and 612 panels the same way (`Profile/ThetaNodeRowTablesCos.lean`). `Residual.Instance` joins
the tables.

## What stays open

Nothing is proved here; this module only stores rows.

Written by `Computation/Exact/generate-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Residual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.CompactifiedTrig

/-- The rows `0` to `63` of the sines of the frequencies at the nodes in `θ`, one literal per row.
-/
def sinRows0 (i : ℕ) : ℕ :=
  (cond (Nat.blt i 32)
    (cond (Nat.blt i 16)
      (cond (Nat.blt i 8)
        (cond (Nat.blt i 4)
          (cond (Nat.blt i 2)
            (cond (Nat.blt i 1)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 0))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 1)))
            (cond (Nat.blt i 3)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 2))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 3))))
          (cond (Nat.blt i 6)
            (cond (Nat.blt i 5)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 4))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 5)))
            (cond (Nat.blt i 7)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 6))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 7)))))
        (cond (Nat.blt i 12)
          (cond (Nat.blt i 10)
            (cond (Nat.blt i 9)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 8))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 9)))
            (cond (Nat.blt i 11)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 10))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 11))))
          (cond (Nat.blt i 14)
            (cond (Nat.blt i 13)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 12))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 13)))
            (cond (Nat.blt i 15)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 14))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 15))))))
      (cond (Nat.blt i 24)
        (cond (Nat.blt i 20)
          (cond (Nat.blt i 18)
            (cond (Nat.blt i 17)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 16))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 17)))
            (cond (Nat.blt i 19)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 18))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 19))))
          (cond (Nat.blt i 22)
            (cond (Nat.blt i 21)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 20))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 21)))
            (cond (Nat.blt i 23)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 22))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 23)))))
        (cond (Nat.blt i 28)
          (cond (Nat.blt i 26)
            (cond (Nat.blt i 25)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 24))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 25)))
            (cond (Nat.blt i 27)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 26))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 27))))
          (cond (Nat.blt i 30)
            (cond (Nat.blt i 29)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 28))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 29)))
            (cond (Nat.blt i 31)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 30))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 31)))))))
    (cond (Nat.blt i 48)
      (cond (Nat.blt i 40)
        (cond (Nat.blt i 36)
          (cond (Nat.blt i 34)
            (cond (Nat.blt i 33)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 32))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 33)))
            (cond (Nat.blt i 35)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 34))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 35))))
          (cond (Nat.blt i 38)
            (cond (Nat.blt i 37)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 36))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 37)))
            (cond (Nat.blt i 39)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 38))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 39)))))
        (cond (Nat.blt i 44)
          (cond (Nat.blt i 42)
            (cond (Nat.blt i 41)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 40))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 41)))
            (cond (Nat.blt i 43)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 42))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 43))))
          (cond (Nat.blt i 46)
            (cond (Nat.blt i 45)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 44))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 45)))
            (cond (Nat.blt i 47)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 46))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 47))))))
      (cond (Nat.blt i 56)
        (cond (Nat.blt i 52)
          (cond (Nat.blt i 50)
            (cond (Nat.blt i 49)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 48))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 49)))
            (cond (Nat.blt i 51)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 50))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 51))))
          (cond (Nat.blt i 54)
            (cond (Nat.blt i 53)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 52))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 53)))
            (cond (Nat.blt i 55)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 54))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 55)))))
        (cond (Nat.blt i 60)
          (cond (Nat.blt i 58)
            (cond (Nat.blt i 57)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 56))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 57)))
            (cond (Nat.blt i 59)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 58))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 59))))
          (cond (Nat.blt i 62)
            (cond (Nat.blt i 61)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 60))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 61)))
            (cond (Nat.blt i 63)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 62))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 63))))))))

end NavierStokes.Nonuniqueness.Exact.Residual
