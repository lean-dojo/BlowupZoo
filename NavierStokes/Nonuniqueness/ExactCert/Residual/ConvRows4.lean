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
# The conversion numerators over `2^1400`, rows 200 to 249

## Motivation

Which numbers does the residual certificate of the November profile read as the conversion
numerators over `2^1400`, rows 200 to 249?

## The idea

Each row is one literal, computed from its definition by compiled code when this module is
elaborated (`nat_literal%`), and a balanced `cond` tree selects the row of an index. Nothing is
proved here. The kernel compares every row with its definition in the module of the checks.

## Main results

* `convRows4` (one example, the tables of 350 angular modes and 1410 panels): the rows 200 to 249.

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

/-- The rows `200` to `249` of the conversion numerators over `2^1400`, one literal per row. -/
def convRows4 (i : ℕ) : ℕ :=
  (cond (Nat.blt i 225)
    (cond (Nat.blt i 212)
      (cond (Nat.blt i 206)
        (cond (Nat.blt i 203)
          (cond (Nat.blt i 201)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 200))
            (cond (Nat.blt i 202)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 201))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 202))))
          (cond (Nat.blt i 204)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 203))
            (cond (Nat.blt i 205)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 204))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 205)))))
        (cond (Nat.blt i 209)
          (cond (Nat.blt i 207)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 206))
            (cond (Nat.blt i 208)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 207))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 208))))
          (cond (Nat.blt i 210)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 209))
            (cond (Nat.blt i 211)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 210))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 211))))))
      (cond (Nat.blt i 218)
        (cond (Nat.blt i 215)
          (cond (Nat.blt i 213)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 212))
            (cond (Nat.blt i 214)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 213))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 214))))
          (cond (Nat.blt i 216)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 215))
            (cond (Nat.blt i 217)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 216))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 217)))))
        (cond (Nat.blt i 221)
          (cond (Nat.blt i 219)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 218))
            (cond (Nat.blt i 220)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 219))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 220))))
          (cond (Nat.blt i 223)
            (cond (Nat.blt i 222)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 221))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 222)))
            (cond (Nat.blt i 224)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 223))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 224)))))))
    (cond (Nat.blt i 237)
      (cond (Nat.blt i 231)
        (cond (Nat.blt i 228)
          (cond (Nat.blt i 226)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 225))
            (cond (Nat.blt i 227)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 226))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 227))))
          (cond (Nat.blt i 229)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 228))
            (cond (Nat.blt i 230)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 229))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 230)))))
        (cond (Nat.blt i 234)
          (cond (Nat.blt i 232)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 231))
            (cond (Nat.blt i 233)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 232))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 233))))
          (cond (Nat.blt i 235)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 234))
            (cond (Nat.blt i 236)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 235))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 236))))))
      (cond (Nat.blt i 243)
        (cond (Nat.blt i 240)
          (cond (Nat.blt i 238)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 237))
            (cond (Nat.blt i 239)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 238))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 239))))
          (cond (Nat.blt i 241)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 240))
            (cond (Nat.blt i 242)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 241))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 242)))))
        (cond (Nat.blt i 246)
          (cond (Nat.blt i 244)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 243))
            (cond (Nat.blt i 245)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 244))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 245))))
          (cond (Nat.blt i 248)
            (cond (Nat.blt i 247)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 246))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 247)))
            (cond (Nat.blt i 249)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 248))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 249))))))))

end NavierStokes.Nonuniqueness.Exact.Residual
