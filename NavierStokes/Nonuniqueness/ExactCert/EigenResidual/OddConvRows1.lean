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
# The conversion numerators of the odd layout over `2^600`, rows 50 to 99

## Motivation

Which numbers does the residual certificate of the November eigenpair read as the conversion
numerators of the odd layout over `2^600`, rows 50 to 99?

## The idea

Each row is one literal, computed from its definition by compiled code when this module is
elaborated (`nat_literal%`), and a balanced `cond` tree selects the row of an index. Nothing is
proved here.

## Main results

* `oddConvRows1` (one example, the tables of 150 odd angular modes): the rows 50 to 99.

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

/-- The rows `50` to `99` of the conversion numerators of the odd layout over `2^600`, one literal
per row. -/
def oddConvRows1 (i : ℕ) : ℕ :=
  (cond (Nat.blt i 75)
    (cond (Nat.blt i 62)
      (cond (Nat.blt i 56)
        (cond (Nat.blt i 53)
          (cond (Nat.blt i 51)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 50))
            (cond (Nat.blt i 52)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 51))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 52))))
          (cond (Nat.blt i 54)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 53))
            (cond (Nat.blt i 55)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 54))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 55)))))
        (cond (Nat.blt i 59)
          (cond (Nat.blt i 57)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 56))
            (cond (Nat.blt i 58)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 57))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 58))))
          (cond (Nat.blt i 60)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 59))
            (cond (Nat.blt i 61)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 60))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 61))))))
      (cond (Nat.blt i 68)
        (cond (Nat.blt i 65)
          (cond (Nat.blt i 63)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 62))
            (cond (Nat.blt i 64)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 63))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 64))))
          (cond (Nat.blt i 66)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 65))
            (cond (Nat.blt i 67)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 66))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 67)))))
        (cond (Nat.blt i 71)
          (cond (Nat.blt i 69)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 68))
            (cond (Nat.blt i 70)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 69))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 70))))
          (cond (Nat.blt i 73)
            (cond (Nat.blt i 72)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 71))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 72)))
            (cond (Nat.blt i 74)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 73))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 74)))))))
    (cond (Nat.blt i 87)
      (cond (Nat.blt i 81)
        (cond (Nat.blt i 78)
          (cond (Nat.blt i 76)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 75))
            (cond (Nat.blt i 77)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 76))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 77))))
          (cond (Nat.blt i 79)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 78))
            (cond (Nat.blt i 80)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 79))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 80)))))
        (cond (Nat.blt i 84)
          (cond (Nat.blt i 82)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 81))
            (cond (Nat.blt i 83)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 82))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 83))))
          (cond (Nat.blt i 85)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 84))
            (cond (Nat.blt i 86)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 85))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 86))))))
      (cond (Nat.blt i 93)
        (cond (Nat.blt i 90)
          (cond (Nat.blt i 88)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 87))
            (cond (Nat.blt i 89)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 88))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 89))))
          (cond (Nat.blt i 91)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 90))
            (cond (Nat.blt i 92)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 91))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 92)))))
        (cond (Nat.blt i 96)
          (cond (Nat.blt i 94)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 93))
            (cond (Nat.blt i 95)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 94))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 95))))
          (cond (Nat.blt i 98)
            (cond (Nat.blt i 97)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 96))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 97)))
            (cond (Nat.blt i 99)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 98))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 99))))))))

end NavierStokes.Nonuniqueness.Exact.EigenResidual
