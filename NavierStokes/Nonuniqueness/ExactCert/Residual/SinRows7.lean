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
# The sines of the frequencies at the nodes in `θ`, rows 448 to 511

## Motivation

Which numbers does the residual certificate of the November profile read as the sines of the
frequencies at the nodes in `θ`, rows 448 to 511?

## The idea

Each row is one literal, computed from its definition by compiled code when this module is
elaborated (`nat_literal%`), and a balanced `cond` tree selects the row of an index. Nothing is
proved here. The kernel compares every row with its definition in the module of the checks.

## Main results

* `sinRows7` (one example, the tables of 350 angular modes and 1410 panels): the rows 448 to 511.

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

/-- The rows `448` to `511` of the sines of the frequencies at the nodes in `θ`, one literal per
row. -/
def sinRows7 (i : ℕ) : ℕ :=
  (cond (Nat.blt i 480)
    (cond (Nat.blt i 464)
      (cond (Nat.blt i 456)
        (cond (Nat.blt i 452)
          (cond (Nat.blt i 450)
            (cond (Nat.blt i 449)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 448))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 449)))
            (cond (Nat.blt i 451)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 450))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 451))))
          (cond (Nat.blt i 454)
            (cond (Nat.blt i 453)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 452))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 453)))
            (cond (Nat.blt i 455)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 454))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 455)))))
        (cond (Nat.blt i 460)
          (cond (Nat.blt i 458)
            (cond (Nat.blt i 457)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 456))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 457)))
            (cond (Nat.blt i 459)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 458))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 459))))
          (cond (Nat.blt i 462)
            (cond (Nat.blt i 461)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 460))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 461)))
            (cond (Nat.blt i 463)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 462))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 463))))))
      (cond (Nat.blt i 472)
        (cond (Nat.blt i 468)
          (cond (Nat.blt i 466)
            (cond (Nat.blt i 465)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 464))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 465)))
            (cond (Nat.blt i 467)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 466))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 467))))
          (cond (Nat.blt i 470)
            (cond (Nat.blt i 469)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 468))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 469)))
            (cond (Nat.blt i 471)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 470))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 471)))))
        (cond (Nat.blt i 476)
          (cond (Nat.blt i 474)
            (cond (Nat.blt i 473)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 472))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 473)))
            (cond (Nat.blt i 475)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 474))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 475))))
          (cond (Nat.blt i 478)
            (cond (Nat.blt i 477)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 476))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 477)))
            (cond (Nat.blt i 479)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 478))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 479)))))))
    (cond (Nat.blt i 496)
      (cond (Nat.blt i 488)
        (cond (Nat.blt i 484)
          (cond (Nat.blt i 482)
            (cond (Nat.blt i 481)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 480))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 481)))
            (cond (Nat.blt i 483)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 482))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 483))))
          (cond (Nat.blt i 486)
            (cond (Nat.blt i 485)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 484))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 485)))
            (cond (Nat.blt i 487)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 486))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 487)))))
        (cond (Nat.blt i 492)
          (cond (Nat.blt i 490)
            (cond (Nat.blt i 489)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 488))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 489)))
            (cond (Nat.blt i 491)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 490))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 491))))
          (cond (Nat.blt i 494)
            (cond (Nat.blt i 493)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 492))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 493)))
            (cond (Nat.blt i 495)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 494))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 495))))))
      (cond (Nat.blt i 504)
        (cond (Nat.blt i 500)
          (cond (Nat.blt i 498)
            (cond (Nat.blt i 497)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 496))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 497)))
            (cond (Nat.blt i 499)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 498))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 499))))
          (cond (Nat.blt i 502)
            (cond (Nat.blt i 501)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 500))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 501)))
            (cond (Nat.blt i 503)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 502))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 503)))))
        (cond (Nat.blt i 508)
          (cond (Nat.blt i 506)
            (cond (Nat.blt i 505)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 504))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 505)))
            (cond (Nat.blt i 507)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 506))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 507))))
          (cond (Nat.blt i 510)
            (cond (Nat.blt i 509)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 508))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 509)))
            (cond (Nat.blt i 511)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 510))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 511))))))))

end NavierStokes.Nonuniqueness.Exact.Residual
