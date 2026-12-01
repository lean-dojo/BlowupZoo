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
# The cosines of the frequencies at the nodes in `θ`, rows 64 to 127

## Motivation

Which numbers does the residual certificate of the November profile read as the cosines of the
frequencies at the nodes in `θ`, rows 64 to 127?

## The idea

Each row is one literal, computed from its definition by compiled code when this module is
elaborated (`nat_literal%`), and a balanced `cond` tree selects the row of an index. Nothing is
proved here. The kernel compares every row with its definition in the module of the checks.

## Main results

* `cosRows1` (one example, the tables of 350 angular modes and 1410 panels): the rows 64 to 127.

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

/-- The rows `64` to `127` of the cosines of the frequencies at the nodes in `θ`, one literal per
row. -/
def cosRows1 (i : ℕ) : ℕ :=
  (cond (Nat.blt i 96)
    (cond (Nat.blt i 80)
      (cond (Nat.blt i 72)
        (cond (Nat.blt i 68)
          (cond (Nat.blt i 66)
            (cond (Nat.blt i 65)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 64))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 65)))
            (cond (Nat.blt i 67)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 66))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 67))))
          (cond (Nat.blt i 70)
            (cond (Nat.blt i 69)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 68))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 69)))
            (cond (Nat.blt i 71)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 70))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 71)))))
        (cond (Nat.blt i 76)
          (cond (Nat.blt i 74)
            (cond (Nat.blt i 73)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 72))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 73)))
            (cond (Nat.blt i 75)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 74))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 75))))
          (cond (Nat.blt i 78)
            (cond (Nat.blt i 77)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 76))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 77)))
            (cond (Nat.blt i 79)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 78))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 79))))))
      (cond (Nat.blt i 88)
        (cond (Nat.blt i 84)
          (cond (Nat.blt i 82)
            (cond (Nat.blt i 81)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 80))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 81)))
            (cond (Nat.blt i 83)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 82))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 83))))
          (cond (Nat.blt i 86)
            (cond (Nat.blt i 85)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 84))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 85)))
            (cond (Nat.blt i 87)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 86))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 87)))))
        (cond (Nat.blt i 92)
          (cond (Nat.blt i 90)
            (cond (Nat.blt i 89)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 88))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 89)))
            (cond (Nat.blt i 91)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 90))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 91))))
          (cond (Nat.blt i 94)
            (cond (Nat.blt i 93)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 92))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 93)))
            (cond (Nat.blt i 95)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 94))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 95)))))))
    (cond (Nat.blt i 112)
      (cond (Nat.blt i 104)
        (cond (Nat.blt i 100)
          (cond (Nat.blt i 98)
            (cond (Nat.blt i 97)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 96))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 97)))
            (cond (Nat.blt i 99)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 98))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 99))))
          (cond (Nat.blt i 102)
            (cond (Nat.blt i 101)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 100))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 101)))
            (cond (Nat.blt i 103)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 102))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 103)))))
        (cond (Nat.blt i 108)
          (cond (Nat.blt i 106)
            (cond (Nat.blt i 105)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 104))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 105)))
            (cond (Nat.blt i 107)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 106))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 107))))
          (cond (Nat.blt i 110)
            (cond (Nat.blt i 109)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 108))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 109)))
            (cond (Nat.blt i 111)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 110))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 111))))))
      (cond (Nat.blt i 120)
        (cond (Nat.blt i 116)
          (cond (Nat.blt i 114)
            (cond (Nat.blt i 113)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 112))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 113)))
            (cond (Nat.blt i 115)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 114))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 115))))
          (cond (Nat.blt i 118)
            (cond (Nat.blt i 117)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 116))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 117)))
            (cond (Nat.blt i 119)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 118))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 119)))))
        (cond (Nat.blt i 124)
          (cond (Nat.blt i 122)
            (cond (Nat.blt i 121)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 120))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 121)))
            (cond (Nat.blt i 123)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 122))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 123))))
          (cond (Nat.blt i 126)
            (cond (Nat.blt i 125)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 124))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 125)))
            (cond (Nat.blt i 127)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 126))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 127))))))))

end NavierStokes.Nonuniqueness.Exact.Residual
