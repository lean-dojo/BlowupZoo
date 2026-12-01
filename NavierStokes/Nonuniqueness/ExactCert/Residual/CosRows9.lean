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
# The cosines of the frequencies at the nodes in `θ`, rows 576 to 639

## Motivation

Which numbers does the residual certificate of the November profile read as the cosines of the
frequencies at the nodes in `θ`, rows 576 to 639?

## The idea

Each row is one literal, computed from its definition by compiled code when this module is
elaborated (`nat_literal%`), and a balanced `cond` tree selects the row of an index. Nothing is
proved here. The kernel compares every row with its definition in the module of the checks.

## Main results

* `cosRows9` (one example, the tables of 350 angular modes and 1410 panels): the rows 576 to 639.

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

/-- The rows `576` to `639` of the cosines of the frequencies at the nodes in `θ`, one literal per
row. -/
def cosRows9 (i : ℕ) : ℕ :=
  (cond (Nat.blt i 608)
    (cond (Nat.blt i 592)
      (cond (Nat.blt i 584)
        (cond (Nat.blt i 580)
          (cond (Nat.blt i 578)
            (cond (Nat.blt i 577)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 576))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 577)))
            (cond (Nat.blt i 579)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 578))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 579))))
          (cond (Nat.blt i 582)
            (cond (Nat.blt i 581)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 580))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 581)))
            (cond (Nat.blt i 583)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 582))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 583)))))
        (cond (Nat.blt i 588)
          (cond (Nat.blt i 586)
            (cond (Nat.blt i 585)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 584))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 585)))
            (cond (Nat.blt i 587)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 586))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 587))))
          (cond (Nat.blt i 590)
            (cond (Nat.blt i 589)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 588))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 589)))
            (cond (Nat.blt i 591)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 590))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 591))))))
      (cond (Nat.blt i 600)
        (cond (Nat.blt i 596)
          (cond (Nat.blt i 594)
            (cond (Nat.blt i 593)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 592))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 593)))
            (cond (Nat.blt i 595)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 594))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 595))))
          (cond (Nat.blt i 598)
            (cond (Nat.blt i 597)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 596))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 597)))
            (cond (Nat.blt i 599)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 598))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 599)))))
        (cond (Nat.blt i 604)
          (cond (Nat.blt i 602)
            (cond (Nat.blt i 601)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 600))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 601)))
            (cond (Nat.blt i 603)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 602))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 603))))
          (cond (Nat.blt i 606)
            (cond (Nat.blt i 605)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 604))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 605)))
            (cond (Nat.blt i 607)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 606))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 607)))))))
    (cond (Nat.blt i 624)
      (cond (Nat.blt i 616)
        (cond (Nat.blt i 612)
          (cond (Nat.blt i 610)
            (cond (Nat.blt i 609)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 608))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 609)))
            (cond (Nat.blt i 611)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 610))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 611))))
          (cond (Nat.blt i 614)
            (cond (Nat.blt i 613)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 612))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 613)))
            (cond (Nat.blt i 615)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 614))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 615)))))
        (cond (Nat.blt i 620)
          (cond (Nat.blt i 618)
            (cond (Nat.blt i 617)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 616))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 617)))
            (cond (Nat.blt i 619)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 618))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 619))))
          (cond (Nat.blt i 622)
            (cond (Nat.blt i 621)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 620))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 621)))
            (cond (Nat.blt i 623)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 622))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 623))))))
      (cond (Nat.blt i 632)
        (cond (Nat.blt i 628)
          (cond (Nat.blt i 626)
            (cond (Nat.blt i 625)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 624))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 625)))
            (cond (Nat.blt i 627)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 626))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 627))))
          (cond (Nat.blt i 630)
            (cond (Nat.blt i 629)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 628))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 629)))
            (cond (Nat.blt i 631)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 630))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 631)))))
        (cond (Nat.blt i 636)
          (cond (Nat.blt i 634)
            (cond (Nat.blt i 633)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 632))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 633)))
            (cond (Nat.blt i 635)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 634))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 635))))
          (cond (Nat.blt i 638)
            (cond (Nat.blt i 637)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 636))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 637)))
            (cond (Nat.blt i 639)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 638))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 639))))))))

end NavierStokes.Nonuniqueness.Exact.Residual
