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
# The conversion numerators over `2^1400`, rows 250 to 299

## Motivation

Which numbers does the residual certificate of the November profile read as the conversion
numerators over `2^1400`, rows 250 to 299?

## The idea

Each row is one literal, computed from its definition by compiled code when this module is
elaborated (`nat_literal%`), and a balanced `cond` tree selects the row of an index. Nothing is
proved here. The kernel compares every row with its definition in the module of the checks.

## Main results

* `convRows5` (one example, the tables of 350 angular modes and 1410 panels): the rows 250 to 299.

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

/-- The rows `250` to `299` of the conversion numerators over `2^1400`, one literal per row. -/
def convRows5 (i : ℕ) : ℕ :=
  (cond (Nat.blt i 275)
    (cond (Nat.blt i 262)
      (cond (Nat.blt i 256)
        (cond (Nat.blt i 253)
          (cond (Nat.blt i 251)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 250))
            (cond (Nat.blt i 252)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 251))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 252))))
          (cond (Nat.blt i 254)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 253))
            (cond (Nat.blt i 255)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 254))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 255)))))
        (cond (Nat.blt i 259)
          (cond (Nat.blt i 257)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 256))
            (cond (Nat.blt i 258)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 257))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 258))))
          (cond (Nat.blt i 260)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 259))
            (cond (Nat.blt i 261)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 260))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 261))))))
      (cond (Nat.blt i 268)
        (cond (Nat.blt i 265)
          (cond (Nat.blt i 263)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 262))
            (cond (Nat.blt i 264)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 263))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 264))))
          (cond (Nat.blt i 266)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 265))
            (cond (Nat.blt i 267)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 266))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 267)))))
        (cond (Nat.blt i 271)
          (cond (Nat.blt i 269)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 268))
            (cond (Nat.blt i 270)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 269))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 270))))
          (cond (Nat.blt i 273)
            (cond (Nat.blt i 272)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 271))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 272)))
            (cond (Nat.blt i 274)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 273))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 274)))))))
    (cond (Nat.blt i 287)
      (cond (Nat.blt i 281)
        (cond (Nat.blt i 278)
          (cond (Nat.blt i 276)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 275))
            (cond (Nat.blt i 277)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 276))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 277))))
          (cond (Nat.blt i 279)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 278))
            (cond (Nat.blt i 280)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 279))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 280)))))
        (cond (Nat.blt i 284)
          (cond (Nat.blt i 282)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 281))
            (cond (Nat.blt i 283)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 282))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 283))))
          (cond (Nat.blt i 285)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 284))
            (cond (Nat.blt i 286)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 285))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 286))))))
      (cond (Nat.blt i 293)
        (cond (Nat.blt i 290)
          (cond (Nat.blt i 288)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 287))
            (cond (Nat.blt i 289)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 288))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 289))))
          (cond (Nat.blt i 291)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 290))
            (cond (Nat.blt i 292)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 291))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 292)))))
        (cond (Nat.blt i 296)
          (cond (Nat.blt i 294)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 293))
            (cond (Nat.blt i 295)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 294))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 295))))
          (cond (Nat.blt i 298)
            (cond (Nat.blt i 297)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 296))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 297)))
            (cond (Nat.blt i 299)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 298))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 299))))))))

end NavierStokes.Nonuniqueness.Exact.Residual
