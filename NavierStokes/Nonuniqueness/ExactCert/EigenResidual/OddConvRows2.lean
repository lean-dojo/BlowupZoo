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
# The conversion numerators of the odd layout over `2^600`, rows 100 to 149

## Motivation

Which numbers does the residual certificate of the November eigenpair read as the conversion
numerators of the odd layout over `2^600`, rows 100 to 149?

## The idea

Each row is one literal, computed from its definition by compiled code when this module is
elaborated (`nat_literal%`), and a balanced `cond` tree selects the row of an index. Nothing is
proved here.

## Main results

* `oddConvRows2` (one example, the tables of 150 odd angular modes): the rows 100 to 149.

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

/-- The rows `100` to `149` of the conversion numerators of the odd layout over `2^600`, one literal
per row. -/
def oddConvRows2 (i : ℕ) : ℕ :=
  (cond (Nat.blt i 125)
    (cond (Nat.blt i 112)
      (cond (Nat.blt i 106)
        (cond (Nat.blt i 103)
          (cond (Nat.blt i 101)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 100))
            (cond (Nat.blt i 102)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 101))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 102))))
          (cond (Nat.blt i 104)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 103))
            (cond (Nat.blt i 105)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 104))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 105)))))
        (cond (Nat.blt i 109)
          (cond (Nat.blt i 107)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 106))
            (cond (Nat.blt i 108)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 107))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 108))))
          (cond (Nat.blt i 110)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 109))
            (cond (Nat.blt i 111)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 110))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 111))))))
      (cond (Nat.blt i 118)
        (cond (Nat.blt i 115)
          (cond (Nat.blt i 113)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 112))
            (cond (Nat.blt i 114)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 113))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 114))))
          (cond (Nat.blt i 116)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 115))
            (cond (Nat.blt i 117)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 116))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 117)))))
        (cond (Nat.blt i 121)
          (cond (Nat.blt i 119)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 118))
            (cond (Nat.blt i 120)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 119))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 120))))
          (cond (Nat.blt i 123)
            (cond (Nat.blt i 122)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 121))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 122)))
            (cond (Nat.blt i 124)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 123))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 124)))))))
    (cond (Nat.blt i 137)
      (cond (Nat.blt i 131)
        (cond (Nat.blt i 128)
          (cond (Nat.blt i 126)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 125))
            (cond (Nat.blt i 127)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 126))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 127))))
          (cond (Nat.blt i 129)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 128))
            (cond (Nat.blt i 130)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 129))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 130)))))
        (cond (Nat.blt i 134)
          (cond (Nat.blt i 132)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 131))
            (cond (Nat.blt i 133)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 132))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 133))))
          (cond (Nat.blt i 135)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 134))
            (cond (Nat.blt i 136)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 135))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 136))))))
      (cond (Nat.blt i 143)
        (cond (Nat.blt i 140)
          (cond (Nat.blt i 138)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 137))
            (cond (Nat.blt i 139)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 138))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 139))))
          (cond (Nat.blt i 141)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 140))
            (cond (Nat.blt i 142)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 141))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 142)))))
        (cond (Nat.blt i 146)
          (cond (Nat.blt i 144)
            (nat_literal% (oddConvRowOf 1408 binomLit 840 150 143))
            (cond (Nat.blt i 145)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 144))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 145))))
          (cond (Nat.blt i 148)
            (cond (Nat.blt i 147)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 146))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 147)))
            (cond (Nat.blt i 149)
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 148))
              (nat_literal% (oddConvRowOf 1408 binomLit 840 150 149))))))))

end NavierStokes.Nonuniqueness.Exact.EigenResidual
