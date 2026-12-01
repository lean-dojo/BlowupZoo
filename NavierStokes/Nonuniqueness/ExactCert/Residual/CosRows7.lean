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
# The cosines of the frequencies at the nodes in `θ`, rows 448 to 511

## Motivation

Which numbers does the residual certificate of the November profile read as the cosines of the
frequencies at the nodes in `θ`, rows 448 to 511?

## The idea

Each row is one literal, computed from its definition by compiled code when this module is
elaborated (`nat_literal%`), and a balanced `cond` tree selects the row of an index. Nothing is
proved here. The kernel compares every row with its definition in the module of the checks.

## Main results

* `cosRows7` (one example, the tables of 350 angular modes and 1410 panels): the rows 448 to 511.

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

/-- The rows `448` to `511` of the cosines of the frequencies at the nodes in `θ`, one literal per
row. -/
def cosRows7 (i : ℕ) : ℕ :=
  (cond (Nat.blt i 480)
    (cond (Nat.blt i 464)
      (cond (Nat.blt i 456)
        (cond (Nat.blt i 452)
          (cond (Nat.blt i 450)
            (cond (Nat.blt i 449)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 448))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 449)))
            (cond (Nat.blt i 451)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 450))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 451))))
          (cond (Nat.blt i 454)
            (cond (Nat.blt i 453)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 452))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 453)))
            (cond (Nat.blt i 455)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 454))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 455)))))
        (cond (Nat.blt i 460)
          (cond (Nat.blt i 458)
            (cond (Nat.blt i 457)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 456))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 457)))
            (cond (Nat.blt i 459)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 458))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 459))))
          (cond (Nat.blt i 462)
            (cond (Nat.blt i 461)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 460))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 461)))
            (cond (Nat.blt i 463)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 462))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 463))))))
      (cond (Nat.blt i 472)
        (cond (Nat.blt i 468)
          (cond (Nat.blt i 466)
            (cond (Nat.blt i 465)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 464))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 465)))
            (cond (Nat.blt i 467)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 466))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 467))))
          (cond (Nat.blt i 470)
            (cond (Nat.blt i 469)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 468))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 469)))
            (cond (Nat.blt i 471)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 470))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 471)))))
        (cond (Nat.blt i 476)
          (cond (Nat.blt i 474)
            (cond (Nat.blt i 473)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 472))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 473)))
            (cond (Nat.blt i 475)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 474))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 475))))
          (cond (Nat.blt i 478)
            (cond (Nat.blt i 477)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 476))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 477)))
            (cond (Nat.blt i 479)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 478))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 479)))))))
    (cond (Nat.blt i 496)
      (cond (Nat.blt i 488)
        (cond (Nat.blt i 484)
          (cond (Nat.blt i 482)
            (cond (Nat.blt i 481)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 480))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 481)))
            (cond (Nat.blt i 483)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 482))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 483))))
          (cond (Nat.blt i 486)
            (cond (Nat.blt i 485)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 484))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 485)))
            (cond (Nat.blt i 487)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 486))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 487)))))
        (cond (Nat.blt i 492)
          (cond (Nat.blt i 490)
            (cond (Nat.blt i 489)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 488))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 489)))
            (cond (Nat.blt i 491)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 490))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 491))))
          (cond (Nat.blt i 494)
            (cond (Nat.blt i 493)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 492))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 493)))
            (cond (Nat.blt i 495)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 494))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 495))))))
      (cond (Nat.blt i 504)
        (cond (Nat.blt i 500)
          (cond (Nat.blt i 498)
            (cond (Nat.blt i 497)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 496))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 497)))
            (cond (Nat.blt i 499)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 498))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 499))))
          (cond (Nat.blt i 502)
            (cond (Nat.blt i 501)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 500))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 501)))
            (cond (Nat.blt i 503)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 502))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 503)))))
        (cond (Nat.blt i 508)
          (cond (Nat.blt i 506)
            (cond (Nat.blt i 505)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 504))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 505)))
            (cond (Nat.blt i 507)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 506))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 507))))
          (cond (Nat.blt i 510)
            (cond (Nat.blt i 509)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 508))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 509)))
            (cond (Nat.blt i 511)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 510))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 511))))))))

end NavierStokes.Nonuniqueness.Exact.Residual
