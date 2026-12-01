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
# The sines of the frequencies at the nodes in `θ`, rows 640 to 701

## Motivation

Which numbers does the residual certificate of the November profile read as the sines of the
frequencies at the nodes in `θ`, rows 640 to 701?

## The idea

Each row is one literal, computed from its definition by compiled code when this module is
elaborated (`nat_literal%`), and a balanced `cond` tree selects the row of an index. Nothing is
proved here. The kernel compares every row with its definition in the module of the checks.

## Main results

* `sinRows10` (one example, the tables of 350 angular modes and 1410 panels): the rows 640 to 701.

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

/-- The rows `640` to `701` of the sines of the frequencies at the nodes in `θ`, one literal per
row. -/
def sinRows10 (i : ℕ) : ℕ :=
  (cond (Nat.blt i 671)
    (cond (Nat.blt i 655)
      (cond (Nat.blt i 647)
        (cond (Nat.blt i 643)
          (cond (Nat.blt i 641)
            (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 640))
            (cond (Nat.blt i 642)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 641))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 642))))
          (cond (Nat.blt i 645)
            (cond (Nat.blt i 644)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 643))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 644)))
            (cond (Nat.blt i 646)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 645))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 646)))))
        (cond (Nat.blt i 651)
          (cond (Nat.blt i 649)
            (cond (Nat.blt i 648)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 647))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 648)))
            (cond (Nat.blt i 650)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 649))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 650))))
          (cond (Nat.blt i 653)
            (cond (Nat.blt i 652)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 651))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 652)))
            (cond (Nat.blt i 654)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 653))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 654))))))
      (cond (Nat.blt i 663)
        (cond (Nat.blt i 659)
          (cond (Nat.blt i 657)
            (cond (Nat.blt i 656)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 655))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 656)))
            (cond (Nat.blt i 658)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 657))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 658))))
          (cond (Nat.blt i 661)
            (cond (Nat.blt i 660)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 659))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 660)))
            (cond (Nat.blt i 662)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 661))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 662)))))
        (cond (Nat.blt i 667)
          (cond (Nat.blt i 665)
            (cond (Nat.blt i 664)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 663))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 664)))
            (cond (Nat.blt i 666)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 665))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 666))))
          (cond (Nat.blt i 669)
            (cond (Nat.blt i 668)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 667))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 668)))
            (cond (Nat.blt i 670)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 669))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 670)))))))
    (cond (Nat.blt i 686)
      (cond (Nat.blt i 678)
        (cond (Nat.blt i 674)
          (cond (Nat.blt i 672)
            (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 671))
            (cond (Nat.blt i 673)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 672))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 673))))
          (cond (Nat.blt i 676)
            (cond (Nat.blt i 675)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 674))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 675)))
            (cond (Nat.blt i 677)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 676))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 677)))))
        (cond (Nat.blt i 682)
          (cond (Nat.blt i 680)
            (cond (Nat.blt i 679)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 678))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 679)))
            (cond (Nat.blt i 681)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 680))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 681))))
          (cond (Nat.blt i 684)
            (cond (Nat.blt i 683)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 682))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 683)))
            (cond (Nat.blt i 685)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 684))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 685))))))
      (cond (Nat.blt i 694)
        (cond (Nat.blt i 690)
          (cond (Nat.blt i 688)
            (cond (Nat.blt i 687)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 686))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 687)))
            (cond (Nat.blt i 689)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 688))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 689))))
          (cond (Nat.blt i 692)
            (cond (Nat.blt i 691)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 690))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 691)))
            (cond (Nat.blt i 693)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 692))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 693)))))
        (cond (Nat.blt i 698)
          (cond (Nat.blt i 696)
            (cond (Nat.blt i 695)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 694))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 695)))
            (cond (Nat.blt i 697)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 696))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 697))))
          (cond (Nat.blt i 700)
            (cond (Nat.blt i 699)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 698))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 699)))
            (cond (Nat.blt i 701)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 700))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 701))))))))

end NavierStokes.Nonuniqueness.Exact.Residual
