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
# The cosines of the frequencies at the nodes in `θ`, rows 640 to 701

## Motivation

Which numbers does the residual certificate of the November profile read as the cosines of the
frequencies at the nodes in `θ`, rows 640 to 701?

## The idea

Each row is one literal, computed from its definition by compiled code when this module is
elaborated (`nat_literal%`), and a balanced `cond` tree selects the row of an index. Nothing is
proved here. The kernel compares every row with its definition in the module of the checks.

## Main results

* `cosRows10` (one example, the tables of 350 angular modes and 1410 panels): the rows 640 to 701.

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

/-- The rows `640` to `701` of the cosines of the frequencies at the nodes in `θ`, one literal per
row. -/
def cosRows10 (i : ℕ) : ℕ :=
  (cond (Nat.blt i 671)
    (cond (Nat.blt i 655)
      (cond (Nat.blt i 647)
        (cond (Nat.blt i 643)
          (cond (Nat.blt i 641)
            (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 640))
            (cond (Nat.blt i 642)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 641))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 642))))
          (cond (Nat.blt i 645)
            (cond (Nat.blt i 644)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 643))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 644)))
            (cond (Nat.blt i 646)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 645))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 646)))))
        (cond (Nat.blt i 651)
          (cond (Nat.blt i 649)
            (cond (Nat.blt i 648)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 647))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 648)))
            (cond (Nat.blt i 650)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 649))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 650))))
          (cond (Nat.blt i 653)
            (cond (Nat.blt i 652)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 651))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 652)))
            (cond (Nat.blt i 654)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 653))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 654))))))
      (cond (Nat.blt i 663)
        (cond (Nat.blt i 659)
          (cond (Nat.blt i 657)
            (cond (Nat.blt i 656)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 655))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 656)))
            (cond (Nat.blt i 658)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 657))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 658))))
          (cond (Nat.blt i 661)
            (cond (Nat.blt i 660)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 659))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 660)))
            (cond (Nat.blt i 662)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 661))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 662)))))
        (cond (Nat.blt i 667)
          (cond (Nat.blt i 665)
            (cond (Nat.blt i 664)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 663))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 664)))
            (cond (Nat.blt i 666)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 665))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 666))))
          (cond (Nat.blt i 669)
            (cond (Nat.blt i 668)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 667))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 668)))
            (cond (Nat.blt i 670)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 669))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 670)))))))
    (cond (Nat.blt i 686)
      (cond (Nat.blt i 678)
        (cond (Nat.blt i 674)
          (cond (Nat.blt i 672)
            (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 671))
            (cond (Nat.blt i 673)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 672))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 673))))
          (cond (Nat.blt i 676)
            (cond (Nat.blt i 675)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 674))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 675)))
            (cond (Nat.blt i 677)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 676))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 677)))))
        (cond (Nat.blt i 682)
          (cond (Nat.blt i 680)
            (cond (Nat.blt i 679)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 678))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 679)))
            (cond (Nat.blt i 681)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 680))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 681))))
          (cond (Nat.blt i 684)
            (cond (Nat.blt i 683)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 682))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 683)))
            (cond (Nat.blt i 685)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 684))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 685))))))
      (cond (Nat.blt i 694)
        (cond (Nat.blt i 690)
          (cond (Nat.blt i 688)
            (cond (Nat.blt i 687)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 686))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 687)))
            (cond (Nat.blt i 689)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 688))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 689))))
          (cond (Nat.blt i 692)
            (cond (Nat.blt i 691)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 690))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 691)))
            (cond (Nat.blt i 693)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 692))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 693)))))
        (cond (Nat.blt i 698)
          (cond (Nat.blt i 696)
            (cond (Nat.blt i 695)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 694))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 695)))
            (cond (Nat.blt i 697)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 696))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 697))))
          (cond (Nat.blt i 700)
            (cond (Nat.blt i 699)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 698))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 699)))
            (cond (Nat.blt i 701)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 700))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 701))))))))

end NavierStokes.Nonuniqueness.Exact.Residual
