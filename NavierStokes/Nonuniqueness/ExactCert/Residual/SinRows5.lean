/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.TableRows
public import NavierStokes.Nonuniqueness.ExactCert.Residual.TrigTable1410Data
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.ExactCert.Residual.TableRows -- shake: keep
meta import NavierStokes.Nonuniqueness.ExactCert.Residual.TrigTable1410Data -- shake: keep

/-!
# The sines of the frequencies at the nodes in `θ`, rows 320 to 383

## Motivation

Which numbers does the residual certificate of the November profile read as the sines of the
frequencies at the nodes in `θ`, rows 320 to 383?

## The idea

Each row is one literal, computed from its definition by compiled code when this module is
elaborated (`nat_literal%`), and a balanced `cond` tree selects the row of an index. Nothing is
proved here. The kernel compares every row with its definition in the module of the checks.

## Main results

* `sinRows5` (one example, the tables of 350 angular modes and 1410 panels): the rows 320 to 383.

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

/-- The rows `320` to `383` of the sines of the frequencies at the nodes in `θ`, one literal per
row. -/
def sinRows5 (i : ℕ) : ℕ :=
  (cond (Nat.blt i 352)
    (cond (Nat.blt i 336)
      (cond (Nat.blt i 328)
        (cond (Nat.blt i 324)
          (cond (Nat.blt i 322)
            (cond (Nat.blt i 321)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 320))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 321)))
            (cond (Nat.blt i 323)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 322))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 323))))
          (cond (Nat.blt i 326)
            (cond (Nat.blt i 325)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 324))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 325)))
            (cond (Nat.blt i 327)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 326))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 327)))))
        (cond (Nat.blt i 332)
          (cond (Nat.blt i 330)
            (cond (Nat.blt i 329)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 328))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 329)))
            (cond (Nat.blt i 331)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 330))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 331))))
          (cond (Nat.blt i 334)
            (cond (Nat.blt i 333)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 332))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 333)))
            (cond (Nat.blt i 335)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 334))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 335))))))
      (cond (Nat.blt i 344)
        (cond (Nat.blt i 340)
          (cond (Nat.blt i 338)
            (cond (Nat.blt i 337)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 336))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 337)))
            (cond (Nat.blt i 339)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 338))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 339))))
          (cond (Nat.blt i 342)
            (cond (Nat.blt i 341)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 340))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 341)))
            (cond (Nat.blt i 343)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 342))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 343)))))
        (cond (Nat.blt i 348)
          (cond (Nat.blt i 346)
            (cond (Nat.blt i 345)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 344))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 345)))
            (cond (Nat.blt i 347)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 346))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 347))))
          (cond (Nat.blt i 350)
            (cond (Nat.blt i 349)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 348))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 349)))
            (cond (Nat.blt i 351)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 350))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 351)))))))
    (cond (Nat.blt i 368)
      (cond (Nat.blt i 360)
        (cond (Nat.blt i 356)
          (cond (Nat.blt i 354)
            (cond (Nat.blt i 353)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 352))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 353)))
            (cond (Nat.blt i 355)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 354))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 355))))
          (cond (Nat.blt i 358)
            (cond (Nat.blt i 357)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 356))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 357)))
            (cond (Nat.blt i 359)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 358))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 359)))))
        (cond (Nat.blt i 364)
          (cond (Nat.blt i 362)
            (cond (Nat.blt i 361)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 360))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 361)))
            (cond (Nat.blt i 363)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 362))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 363))))
          (cond (Nat.blt i 366)
            (cond (Nat.blt i 365)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 364))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 365)))
            (cond (Nat.blt i 367)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 366))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 367))))))
      (cond (Nat.blt i 376)
        (cond (Nat.blt i 372)
          (cond (Nat.blt i 370)
            (cond (Nat.blt i 369)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 368))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 369)))
            (cond (Nat.blt i 371)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 370))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 371))))
          (cond (Nat.blt i 374)
            (cond (Nat.blt i 373)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 372))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 373)))
            (cond (Nat.blt i 375)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 374))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 375)))))
        (cond (Nat.blt i 380)
          (cond (Nat.blt i 378)
            (cond (Nat.blt i 377)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 376))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 377)))
            (cond (Nat.blt i 379)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 378))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 379))))
          (cond (Nat.blt i 382)
            (cond (Nat.blt i 381)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 380))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 381)))
            (cond (Nat.blt i 383)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 382))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 383))))))))

end NavierStokes.Nonuniqueness.Exact.Residual
