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
# The sines of the frequencies at the nodes in `θ`, rows 512 to 575

## Motivation

Which numbers does the residual certificate of the November profile read as the sines of the
frequencies at the nodes in `θ`, rows 512 to 575?

## The idea

Each row is one literal, computed from its definition by compiled code when this module is
elaborated (`nat_literal%`), and a balanced `cond` tree selects the row of an index. Nothing is
proved here. The kernel compares every row with its definition in the module of the checks.

## Main results

* `sinRows8` (one example, the tables of 350 angular modes and 1410 panels): the rows 512 to 575.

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

/-- The rows `512` to `575` of the sines of the frequencies at the nodes in `θ`, one literal per
row. -/
def sinRows8 (i : ℕ) : ℕ :=
  (cond (Nat.blt i 544)
    (cond (Nat.blt i 528)
      (cond (Nat.blt i 520)
        (cond (Nat.blt i 516)
          (cond (Nat.blt i 514)
            (cond (Nat.blt i 513)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 512))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 513)))
            (cond (Nat.blt i 515)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 514))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 515))))
          (cond (Nat.blt i 518)
            (cond (Nat.blt i 517)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 516))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 517)))
            (cond (Nat.blt i 519)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 518))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 519)))))
        (cond (Nat.blt i 524)
          (cond (Nat.blt i 522)
            (cond (Nat.blt i 521)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 520))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 521)))
            (cond (Nat.blt i 523)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 522))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 523))))
          (cond (Nat.blt i 526)
            (cond (Nat.blt i 525)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 524))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 525)))
            (cond (Nat.blt i 527)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 526))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 527))))))
      (cond (Nat.blt i 536)
        (cond (Nat.blt i 532)
          (cond (Nat.blt i 530)
            (cond (Nat.blt i 529)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 528))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 529)))
            (cond (Nat.blt i 531)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 530))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 531))))
          (cond (Nat.blt i 534)
            (cond (Nat.blt i 533)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 532))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 533)))
            (cond (Nat.blt i 535)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 534))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 535)))))
        (cond (Nat.blt i 540)
          (cond (Nat.blt i 538)
            (cond (Nat.blt i 537)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 536))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 537)))
            (cond (Nat.blt i 539)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 538))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 539))))
          (cond (Nat.blt i 542)
            (cond (Nat.blt i 541)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 540))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 541)))
            (cond (Nat.blt i 543)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 542))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 543)))))))
    (cond (Nat.blt i 560)
      (cond (Nat.blt i 552)
        (cond (Nat.blt i 548)
          (cond (Nat.blt i 546)
            (cond (Nat.blt i 545)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 544))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 545)))
            (cond (Nat.blt i 547)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 546))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 547))))
          (cond (Nat.blt i 550)
            (cond (Nat.blt i 549)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 548))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 549)))
            (cond (Nat.blt i 551)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 550))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 551)))))
        (cond (Nat.blt i 556)
          (cond (Nat.blt i 554)
            (cond (Nat.blt i 553)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 552))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 553)))
            (cond (Nat.blt i 555)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 554))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 555))))
          (cond (Nat.blt i 558)
            (cond (Nat.blt i 557)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 556))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 557)))
            (cond (Nat.blt i 559)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 558))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 559))))))
      (cond (Nat.blt i 568)
        (cond (Nat.blt i 564)
          (cond (Nat.blt i 562)
            (cond (Nat.blt i 561)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 560))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 561)))
            (cond (Nat.blt i 563)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 562))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 563))))
          (cond (Nat.blt i 566)
            (cond (Nat.blt i 565)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 564))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 565)))
            (cond (Nat.blt i 567)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 566))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 567)))))
        (cond (Nat.blt i 572)
          (cond (Nat.blt i 570)
            (cond (Nat.blt i 569)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 568))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 569)))
            (cond (Nat.blt i 571)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 570))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 571))))
          (cond (Nat.blt i 574)
            (cond (Nat.blt i 573)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 572))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 573)))
            (cond (Nat.blt i 575)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 574))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 575))))))))

end NavierStokes.Nonuniqueness.Exact.Residual
