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
# The conversion numerators over `2^1400`, rows 150 to 199

## Motivation

Which numbers does the residual certificate of the November profile read as the conversion
numerators over `2^1400`, rows 150 to 199?

## The idea

Each row is one literal, computed from its definition by compiled code when this module is
elaborated (`nat_literal%`), and a balanced `cond` tree selects the row of an index. Nothing is
proved here. The kernel compares every row with its definition in the module of the checks.

## Main results

* `convRows3` (one example, the tables of 350 angular modes and 1410 panels): the rows 150 to 199.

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

/-- The rows `150` to `199` of the conversion numerators over `2^1400`, one literal per row. -/
def convRows3 (i : ℕ) : ℕ :=
  (cond (Nat.blt i 175)
    (cond (Nat.blt i 162)
      (cond (Nat.blt i 156)
        (cond (Nat.blt i 153)
          (cond (Nat.blt i 151)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 150))
            (cond (Nat.blt i 152)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 151))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 152))))
          (cond (Nat.blt i 154)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 153))
            (cond (Nat.blt i 155)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 154))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 155)))))
        (cond (Nat.blt i 159)
          (cond (Nat.blt i 157)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 156))
            (cond (Nat.blt i 158)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 157))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 158))))
          (cond (Nat.blt i 160)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 159))
            (cond (Nat.blt i 161)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 160))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 161))))))
      (cond (Nat.blt i 168)
        (cond (Nat.blt i 165)
          (cond (Nat.blt i 163)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 162))
            (cond (Nat.blt i 164)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 163))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 164))))
          (cond (Nat.blt i 166)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 165))
            (cond (Nat.blt i 167)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 166))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 167)))))
        (cond (Nat.blt i 171)
          (cond (Nat.blt i 169)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 168))
            (cond (Nat.blt i 170)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 169))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 170))))
          (cond (Nat.blt i 173)
            (cond (Nat.blt i 172)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 171))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 172)))
            (cond (Nat.blt i 174)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 173))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 174)))))))
    (cond (Nat.blt i 187)
      (cond (Nat.blt i 181)
        (cond (Nat.blt i 178)
          (cond (Nat.blt i 176)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 175))
            (cond (Nat.blt i 177)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 176))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 177))))
          (cond (Nat.blt i 179)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 178))
            (cond (Nat.blt i 180)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 179))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 180)))))
        (cond (Nat.blt i 184)
          (cond (Nat.blt i 182)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 181))
            (cond (Nat.blt i 183)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 182))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 183))))
          (cond (Nat.blt i 185)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 184))
            (cond (Nat.blt i 186)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 185))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 186))))))
      (cond (Nat.blt i 193)
        (cond (Nat.blt i 190)
          (cond (Nat.blt i 188)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 187))
            (cond (Nat.blt i 189)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 188))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 189))))
          (cond (Nat.blt i 191)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 190))
            (cond (Nat.blt i 192)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 191))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 192)))))
        (cond (Nat.blt i 196)
          (cond (Nat.blt i 194)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 193))
            (cond (Nat.blt i 195)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 194))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 195))))
          (cond (Nat.blt i 198)
            (cond (Nat.blt i 197)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 196))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 197)))
            (cond (Nat.blt i 199)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 198))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 199))))))))

end NavierStokes.Nonuniqueness.Exact.Residual
