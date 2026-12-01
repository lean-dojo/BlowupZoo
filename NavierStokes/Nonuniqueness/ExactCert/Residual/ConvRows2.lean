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
# The conversion numerators over `2^1400`, rows 100 to 149

## Motivation

Which numbers does the residual certificate of the November profile read as the conversion
numerators over `2^1400`, rows 100 to 149?

## The idea

Each row is one literal, computed from its definition by compiled code when this module is
elaborated (`nat_literal%`), and a balanced `cond` tree selects the row of an index. Nothing is
proved here. The kernel compares every row with its definition in the module of the checks.

## Main results

* `convRows2` (one example, the tables of 350 angular modes and 1410 panels): the rows 100 to 149.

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

/-- The rows `100` to `149` of the conversion numerators over `2^1400`, one literal per row. -/
def convRows2 (i : ℕ) : ℕ :=
  (cond (Nat.blt i 125)
    (cond (Nat.blt i 112)
      (cond (Nat.blt i 106)
        (cond (Nat.blt i 103)
          (cond (Nat.blt i 101)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 100))
            (cond (Nat.blt i 102)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 101))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 102))))
          (cond (Nat.blt i 104)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 103))
            (cond (Nat.blt i 105)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 104))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 105)))))
        (cond (Nat.blt i 109)
          (cond (Nat.blt i 107)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 106))
            (cond (Nat.blt i 108)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 107))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 108))))
          (cond (Nat.blt i 110)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 109))
            (cond (Nat.blt i 111)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 110))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 111))))))
      (cond (Nat.blt i 118)
        (cond (Nat.blt i 115)
          (cond (Nat.blt i 113)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 112))
            (cond (Nat.blt i 114)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 113))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 114))))
          (cond (Nat.blt i 116)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 115))
            (cond (Nat.blt i 117)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 116))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 117)))))
        (cond (Nat.blt i 121)
          (cond (Nat.blt i 119)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 118))
            (cond (Nat.blt i 120)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 119))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 120))))
          (cond (Nat.blt i 123)
            (cond (Nat.blt i 122)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 121))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 122)))
            (cond (Nat.blt i 124)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 123))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 124)))))))
    (cond (Nat.blt i 137)
      (cond (Nat.blt i 131)
        (cond (Nat.blt i 128)
          (cond (Nat.blt i 126)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 125))
            (cond (Nat.blt i 127)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 126))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 127))))
          (cond (Nat.blt i 129)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 128))
            (cond (Nat.blt i 130)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 129))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 130)))))
        (cond (Nat.blt i 134)
          (cond (Nat.blt i 132)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 131))
            (cond (Nat.blt i 133)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 132))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 133))))
          (cond (Nat.blt i 135)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 134))
            (cond (Nat.blt i 136)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 135))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 136))))))
      (cond (Nat.blt i 143)
        (cond (Nat.blt i 140)
          (cond (Nat.blt i 138)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 137))
            (cond (Nat.blt i 139)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 138))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 139))))
          (cond (Nat.blt i 141)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 140))
            (cond (Nat.blt i 142)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 141))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 142)))))
        (cond (Nat.blt i 146)
          (cond (Nat.blt i 144)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 143))
            (cond (Nat.blt i 145)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 144))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 145))))
          (cond (Nat.blt i 148)
            (cond (Nat.blt i 147)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 146))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 147)))
            (cond (Nat.blt i 149)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 148))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 149))))))))

end NavierStokes.Nonuniqueness.Exact.Residual
