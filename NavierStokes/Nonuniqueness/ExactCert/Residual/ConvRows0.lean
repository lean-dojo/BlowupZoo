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
# The conversion numerators over `2^1400`, rows 0 to 49

## Motivation

Which numbers does the residual certificate of the November profile read as the conversion
numerators over `2^1400`, rows 0 to 49?

## The idea

Each row is one literal, computed from its definition by compiled code when this module is
elaborated (`nat_literal%`), and a balanced `cond` tree selects the row of an index. Nothing is
proved here. The kernel compares every row with its definition in the module of the checks.

## Main results

* `convRows0` (one example, the tables of 350 angular modes and 1410 panels): the rows 0 to 49.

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

/-- The rows `0` to `49` of the conversion numerators over `2^1400`, one literal per row. -/
def convRows0 (i : ℕ) : ℕ :=
  (cond (Nat.blt i 25)
    (cond (Nat.blt i 12)
      (cond (Nat.blt i 6)
        (cond (Nat.blt i 3)
          (cond (Nat.blt i 1)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 0))
            (cond (Nat.blt i 2)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 1))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 2))))
          (cond (Nat.blt i 4)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 3))
            (cond (Nat.blt i 5)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 4))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 5)))))
        (cond (Nat.blt i 9)
          (cond (Nat.blt i 7)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 6))
            (cond (Nat.blt i 8)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 7))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 8))))
          (cond (Nat.blt i 10)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 9))
            (cond (Nat.blt i 11)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 10))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 11))))))
      (cond (Nat.blt i 18)
        (cond (Nat.blt i 15)
          (cond (Nat.blt i 13)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 12))
            (cond (Nat.blt i 14)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 13))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 14))))
          (cond (Nat.blt i 16)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 15))
            (cond (Nat.blt i 17)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 16))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 17)))))
        (cond (Nat.blt i 21)
          (cond (Nat.blt i 19)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 18))
            (cond (Nat.blt i 20)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 19))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 20))))
          (cond (Nat.blt i 23)
            (cond (Nat.blt i 22)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 21))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 22)))
            (cond (Nat.blt i 24)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 23))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 24)))))))
    (cond (Nat.blt i 37)
      (cond (Nat.blt i 31)
        (cond (Nat.blt i 28)
          (cond (Nat.blt i 26)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 25))
            (cond (Nat.blt i 27)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 26))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 27))))
          (cond (Nat.blt i 29)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 28))
            (cond (Nat.blt i 30)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 29))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 30)))))
        (cond (Nat.blt i 34)
          (cond (Nat.blt i 32)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 31))
            (cond (Nat.blt i 33)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 32))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 33))))
          (cond (Nat.blt i 35)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 34))
            (cond (Nat.blt i 36)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 35))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 36))))))
      (cond (Nat.blt i 43)
        (cond (Nat.blt i 40)
          (cond (Nat.blt i 38)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 37))
            (cond (Nat.blt i 39)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 38))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 39))))
          (cond (Nat.blt i 41)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 40))
            (cond (Nat.blt i 42)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 41))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 42)))))
        (cond (Nat.blt i 46)
          (cond (Nat.blt i 44)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 43))
            (cond (Nat.blt i 45)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 44))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 45))))
          (cond (Nat.blt i 48)
            (cond (Nat.blt i 47)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 46))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 47)))
            (cond (Nat.blt i 49)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 48))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 49))))))))

end NavierStokes.Nonuniqueness.Exact.Residual
