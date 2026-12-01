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
# The cosines of the frequencies at the nodes in `θ`, rows 320 to 383

## Motivation

Which numbers does the residual certificate of the November profile read as the cosines of the
frequencies at the nodes in `θ`, rows 320 to 383?

## The idea

Each row is one literal, computed from its definition by compiled code when this module is
elaborated (`nat_literal%`), and a balanced `cond` tree selects the row of an index. Nothing is
proved here. The kernel compares every row with its definition in the module of the checks.

## Main results

* `cosRows5` (one example, the tables of 350 angular modes and 1410 panels): the rows 320 to 383.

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

/-- The rows `320` to `383` of the cosines of the frequencies at the nodes in `θ`, one literal per
row. -/
def cosRows5 (i : ℕ) : ℕ :=
  (cond (Nat.blt i 352)
    (cond (Nat.blt i 336)
      (cond (Nat.blt i 328)
        (cond (Nat.blt i 324)
          (cond (Nat.blt i 322)
            (cond (Nat.blt i 321)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 320))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 321)))
            (cond (Nat.blt i 323)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 322))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 323))))
          (cond (Nat.blt i 326)
            (cond (Nat.blt i 325)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 324))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 325)))
            (cond (Nat.blt i 327)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 326))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 327)))))
        (cond (Nat.blt i 332)
          (cond (Nat.blt i 330)
            (cond (Nat.blt i 329)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 328))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 329)))
            (cond (Nat.blt i 331)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 330))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 331))))
          (cond (Nat.blt i 334)
            (cond (Nat.blt i 333)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 332))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 333)))
            (cond (Nat.blt i 335)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 334))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 335))))))
      (cond (Nat.blt i 344)
        (cond (Nat.blt i 340)
          (cond (Nat.blt i 338)
            (cond (Nat.blt i 337)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 336))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 337)))
            (cond (Nat.blt i 339)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 338))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 339))))
          (cond (Nat.blt i 342)
            (cond (Nat.blt i 341)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 340))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 341)))
            (cond (Nat.blt i 343)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 342))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 343)))))
        (cond (Nat.blt i 348)
          (cond (Nat.blt i 346)
            (cond (Nat.blt i 345)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 344))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 345)))
            (cond (Nat.blt i 347)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 346))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 347))))
          (cond (Nat.blt i 350)
            (cond (Nat.blt i 349)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 348))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 349)))
            (cond (Nat.blt i 351)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 350))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 351)))))))
    (cond (Nat.blt i 368)
      (cond (Nat.blt i 360)
        (cond (Nat.blt i 356)
          (cond (Nat.blt i 354)
            (cond (Nat.blt i 353)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 352))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 353)))
            (cond (Nat.blt i 355)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 354))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 355))))
          (cond (Nat.blt i 358)
            (cond (Nat.blt i 357)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 356))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 357)))
            (cond (Nat.blt i 359)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 358))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 359)))))
        (cond (Nat.blt i 364)
          (cond (Nat.blt i 362)
            (cond (Nat.blt i 361)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 360))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 361)))
            (cond (Nat.blt i 363)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 362))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 363))))
          (cond (Nat.blt i 366)
            (cond (Nat.blt i 365)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 364))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 365)))
            (cond (Nat.blt i 367)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 366))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 367))))))
      (cond (Nat.blt i 376)
        (cond (Nat.blt i 372)
          (cond (Nat.blt i 370)
            (cond (Nat.blt i 369)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 368))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 369)))
            (cond (Nat.blt i 371)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 370))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 371))))
          (cond (Nat.blt i 374)
            (cond (Nat.blt i 373)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 372))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 373)))
            (cond (Nat.blt i 375)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 374))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 375)))))
        (cond (Nat.blt i 380)
          (cond (Nat.blt i 378)
            (cond (Nat.blt i 377)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 376))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 377)))
            (cond (Nat.blt i 379)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 378))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 379))))
          (cond (Nat.blt i 382)
            (cond (Nat.blt i 381)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 380))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 381)))
            (cond (Nat.blt i 383)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 382))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 383))))))))

end NavierStokes.Nonuniqueness.Exact.Residual
