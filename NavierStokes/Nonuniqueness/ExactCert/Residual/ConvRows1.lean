/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.Binomials
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.ExactCert.Residual.Binomials -- shake: keep

/-!
# The conversion numerators over `2^1400`, rows 50 to 99

## Motivation

Which numbers does the residual certificate of the November profile read as the conversion
numerators over `2^1400`, rows 50 to 99?

## The idea

Each row is one literal, computed from its definition by compiled code when this module is
elaborated (`nat_literal%`), and a balanced `cond` tree selects the row of an index. Nothing is
proved here. The kernel compares every row with its definition in the module of the checks.

## Main results

* `convRows1` (one example, the tables of 350 angular modes and 1410 panels): the rows 50 to 99.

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

/-- The rows `50` to `99` of the conversion numerators over `2^1400`, one literal per row. -/
def convRows1 (i : ℕ) : ℕ :=
  (cond (Nat.blt i 75)
    (cond (Nat.blt i 62)
      (cond (Nat.blt i 56)
        (cond (Nat.blt i 53)
          (cond (Nat.blt i 51)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 50))
            (cond (Nat.blt i 52)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 51))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 52))))
          (cond (Nat.blt i 54)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 53))
            (cond (Nat.blt i 55)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 54))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 55)))))
        (cond (Nat.blt i 59)
          (cond (Nat.blt i 57)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 56))
            (cond (Nat.blt i 58)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 57))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 58))))
          (cond (Nat.blt i 60)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 59))
            (cond (Nat.blt i 61)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 60))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 61))))))
      (cond (Nat.blt i 68)
        (cond (Nat.blt i 65)
          (cond (Nat.blt i 63)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 62))
            (cond (Nat.blt i 64)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 63))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 64))))
          (cond (Nat.blt i 66)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 65))
            (cond (Nat.blt i 67)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 66))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 67)))))
        (cond (Nat.blt i 71)
          (cond (Nat.blt i 69)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 68))
            (cond (Nat.blt i 70)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 69))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 70))))
          (cond (Nat.blt i 73)
            (cond (Nat.blt i 72)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 71))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 72)))
            (cond (Nat.blt i 74)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 73))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 74)))))))
    (cond (Nat.blt i 87)
      (cond (Nat.blt i 81)
        (cond (Nat.blt i 78)
          (cond (Nat.blt i 76)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 75))
            (cond (Nat.blt i 77)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 76))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 77))))
          (cond (Nat.blt i 79)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 78))
            (cond (Nat.blt i 80)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 79))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 80)))))
        (cond (Nat.blt i 84)
          (cond (Nat.blt i 82)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 81))
            (cond (Nat.blt i 83)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 82))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 83))))
          (cond (Nat.blt i 85)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 84))
            (cond (Nat.blt i 86)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 85))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 86))))))
      (cond (Nat.blt i 93)
        (cond (Nat.blt i 90)
          (cond (Nat.blt i 88)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 87))
            (cond (Nat.blt i 89)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 88))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 89))))
          (cond (Nat.blt i 91)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 90))
            (cond (Nat.blt i 92)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 91))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 92)))))
        (cond (Nat.blt i 96)
          (cond (Nat.blt i 94)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 93))
            (cond (Nat.blt i 95)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 94))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 95))))
          (cond (Nat.blt i 98)
            (cond (Nat.blt i 97)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 96))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 97)))
            (cond (Nat.blt i 99)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 98))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 99))))))))

end NavierStokes.Nonuniqueness.Exact.Residual
