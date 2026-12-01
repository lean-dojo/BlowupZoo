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
# The conversion numerators over `2^1400`, rows 300 to 349

## Motivation

Which numbers does the residual certificate of the November profile read as the conversion
numerators over `2^1400`, rows 300 to 349?

## The idea

Each row is one literal, computed from its definition by compiled code when this module is
elaborated (`nat_literal%`), and a balanced `cond` tree selects the row of an index. Nothing is
proved here. The kernel compares every row with its definition in the module of the checks.

## Main results

* `convRows6` (one example, the tables of 350 angular modes and 1410 panels): the rows 300 to 349.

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

/-- The rows `300` to `349` of the conversion numerators over `2^1400`, one literal per row. -/
def convRows6 (i : ℕ) : ℕ :=
  (cond (Nat.blt i 325)
    (cond (Nat.blt i 312)
      (cond (Nat.blt i 306)
        (cond (Nat.blt i 303)
          (cond (Nat.blt i 301)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 300))
            (cond (Nat.blt i 302)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 301))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 302))))
          (cond (Nat.blt i 304)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 303))
            (cond (Nat.blt i 305)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 304))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 305)))))
        (cond (Nat.blt i 309)
          (cond (Nat.blt i 307)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 306))
            (cond (Nat.blt i 308)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 307))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 308))))
          (cond (Nat.blt i 310)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 309))
            (cond (Nat.blt i 311)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 310))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 311))))))
      (cond (Nat.blt i 318)
        (cond (Nat.blt i 315)
          (cond (Nat.blt i 313)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 312))
            (cond (Nat.blt i 314)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 313))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 314))))
          (cond (Nat.blt i 316)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 315))
            (cond (Nat.blt i 317)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 316))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 317)))))
        (cond (Nat.blt i 321)
          (cond (Nat.blt i 319)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 318))
            (cond (Nat.blt i 320)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 319))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 320))))
          (cond (Nat.blt i 323)
            (cond (Nat.blt i 322)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 321))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 322)))
            (cond (Nat.blt i 324)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 323))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 324)))))))
    (cond (Nat.blt i 337)
      (cond (Nat.blt i 331)
        (cond (Nat.blt i 328)
          (cond (Nat.blt i 326)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 325))
            (cond (Nat.blt i 327)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 326))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 327))))
          (cond (Nat.blt i 329)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 328))
            (cond (Nat.blt i 330)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 329))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 330)))))
        (cond (Nat.blt i 334)
          (cond (Nat.blt i 332)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 331))
            (cond (Nat.blt i 333)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 332))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 333))))
          (cond (Nat.blt i 335)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 334))
            (cond (Nat.blt i 336)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 335))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 336))))))
      (cond (Nat.blt i 343)
        (cond (Nat.blt i 340)
          (cond (Nat.blt i 338)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 337))
            (cond (Nat.blt i 339)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 338))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 339))))
          (cond (Nat.blt i 341)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 340))
            (cond (Nat.blt i 342)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 341))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 342)))))
        (cond (Nat.blt i 346)
          (cond (Nat.blt i 344)
            (nat_literal% (convRowOf 1408 binomLit 1640 350 343))
            (cond (Nat.blt i 345)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 344))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 345))))
          (cond (Nat.blt i 348)
            (cond (Nat.blt i 347)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 346))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 347)))
            (cond (Nat.blt i 349)
              (nat_literal% (convRowOf 1408 binomLit 1640 350 348))
              (nat_literal% (convRowOf 1408 binomLit 1640 350 349))))))))

end NavierStokes.Nonuniqueness.Exact.Residual
