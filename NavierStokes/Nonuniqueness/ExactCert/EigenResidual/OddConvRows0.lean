/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.OddTableRows
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Binomials
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.OddTableRows -- shake: keep
meta import NavierStokes.Nonuniqueness.ExactCert.Residual.Binomials -- shake: keep

/-!
# The conversion numerators of the odd layout over `2^600`, rows 0 to 49

## Motivation

Which numbers does the residual certificate of the November eigenpair read as the conversion
numerators of the odd layout over `2^600`, rows 0 to 49?

## The idea

Each row is one literal, computed from its definition by compiled code when this module is
elaborated (`nat_literal%`), and a balanced `cond` tree selects the row of an index. Nothing is
proved here.

## Main results

* `oddConvRows0` (one example, the tables of 150 odd angular modes): the rows 0 to 49.

## Relations

The row programs are in `EigenResidual.OddTableRows` and `Residual.TableRows`. The (4.65)
certificate stores its rows the same way (`ExactCert/Residual/ConvRows.lean`).
`EigenResidual.Instance` joins the tables.

## What stays open

Nothing is proved here; this module only stores rows.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.Residual

/-- The rows `0` to `49` of the conversion numerators of the odd layout over `2^600`, one literal
per row. -/
def oddConvRows0 (i : ℕ) : ℕ :=
  (cond (Nat.blt i 25)
    (cond (Nat.blt i 12)
      (cond (Nat.blt i 6)
        (cond (Nat.blt i 3)
          (cond (Nat.blt i 1)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 0))
            (cond (Nat.blt i 2)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 1))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 2))))
          (cond (Nat.blt i 4)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 3))
            (cond (Nat.blt i 5)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 4))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 5)))))
        (cond (Nat.blt i 9)
          (cond (Nat.blt i 7)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 6))
            (cond (Nat.blt i 8)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 7))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 8))))
          (cond (Nat.blt i 10)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 9))
            (cond (Nat.blt i 11)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 10))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 11))))))
      (cond (Nat.blt i 18)
        (cond (Nat.blt i 15)
          (cond (Nat.blt i 13)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 12))
            (cond (Nat.blt i 14)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 13))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 14))))
          (cond (Nat.blt i 16)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 15))
            (cond (Nat.blt i 17)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 16))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 17)))))
        (cond (Nat.blt i 21)
          (cond (Nat.blt i 19)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 18))
            (cond (Nat.blt i 20)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 19))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 20))))
          (cond (Nat.blt i 23)
            (cond (Nat.blt i 22)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 21))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 22)))
            (cond (Nat.blt i 24)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 23))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 24)))))))
    (cond (Nat.blt i 37)
      (cond (Nat.blt i 31)
        (cond (Nat.blt i 28)
          (cond (Nat.blt i 26)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 25))
            (cond (Nat.blt i 27)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 26))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 27))))
          (cond (Nat.blt i 29)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 28))
            (cond (Nat.blt i 30)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 29))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 30)))))
        (cond (Nat.blt i 34)
          (cond (Nat.blt i 32)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 31))
            (cond (Nat.blt i 33)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 32))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 33))))
          (cond (Nat.blt i 35)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 34))
            (cond (Nat.blt i 36)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 35))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 36))))))
      (cond (Nat.blt i 43)
        (cond (Nat.blt i 40)
          (cond (Nat.blt i 38)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 37))
            (cond (Nat.blt i 39)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 38))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 39))))
          (cond (Nat.blt i 41)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 40))
            (cond (Nat.blt i 42)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 41))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 42)))))
        (cond (Nat.blt i 46)
          (cond (Nat.blt i 44)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 43))
            (cond (Nat.blt i 45)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 44))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 45))))
          (cond (Nat.blt i 48)
            (cond (Nat.blt i 47)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 46))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 47)))
            (cond (Nat.blt i 49)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 48))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 49))))))))

end NavierStokes.Nonuniqueness.Exact.EigenResidual
