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
# The sines of the frequencies at the nodes in `θ`, rows 384 to 447

## Motivation

Which numbers does the residual certificate of the November profile read as the sines of the
frequencies at the nodes in `θ`, rows 384 to 447?

## The idea

Each row is one literal, computed from its definition by compiled code when this module is
elaborated (`nat_literal%`), and a balanced `cond` tree selects the row of an index. Nothing is
proved here. The kernel compares every row with its definition in the module of the checks.

## Main results

* `sinRows6` (one example, the tables of 350 angular modes and 1410 panels): the rows 384 to 447.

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

/-- The rows `384` to `447` of the sines of the frequencies at the nodes in `θ`, one literal per
row. -/
def sinRows6 (i : ℕ) : ℕ :=
  (cond (Nat.blt i 416)
    (cond (Nat.blt i 400)
      (cond (Nat.blt i 392)
        (cond (Nat.blt i 388)
          (cond (Nat.blt i 386)
            (cond (Nat.blt i 385)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 384))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 385)))
            (cond (Nat.blt i 387)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 386))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 387))))
          (cond (Nat.blt i 390)
            (cond (Nat.blt i 389)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 388))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 389)))
            (cond (Nat.blt i 391)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 390))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 391)))))
        (cond (Nat.blt i 396)
          (cond (Nat.blt i 394)
            (cond (Nat.blt i 393)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 392))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 393)))
            (cond (Nat.blt i 395)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 394))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 395))))
          (cond (Nat.blt i 398)
            (cond (Nat.blt i 397)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 396))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 397)))
            (cond (Nat.blt i 399)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 398))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 399))))))
      (cond (Nat.blt i 408)
        (cond (Nat.blt i 404)
          (cond (Nat.blt i 402)
            (cond (Nat.blt i 401)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 400))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 401)))
            (cond (Nat.blt i 403)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 402))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 403))))
          (cond (Nat.blt i 406)
            (cond (Nat.blt i 405)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 404))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 405)))
            (cond (Nat.blt i 407)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 406))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 407)))))
        (cond (Nat.blt i 412)
          (cond (Nat.blt i 410)
            (cond (Nat.blt i 409)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 408))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 409)))
            (cond (Nat.blt i 411)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 410))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 411))))
          (cond (Nat.blt i 414)
            (cond (Nat.blt i 413)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 412))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 413)))
            (cond (Nat.blt i 415)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 414))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 415)))))))
    (cond (Nat.blt i 432)
      (cond (Nat.blt i 424)
        (cond (Nat.blt i 420)
          (cond (Nat.blt i 418)
            (cond (Nat.blt i 417)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 416))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 417)))
            (cond (Nat.blt i 419)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 418))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 419))))
          (cond (Nat.blt i 422)
            (cond (Nat.blt i 421)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 420))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 421)))
            (cond (Nat.blt i 423)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 422))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 423)))))
        (cond (Nat.blt i 428)
          (cond (Nat.blt i 426)
            (cond (Nat.blt i 425)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 424))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 425)))
            (cond (Nat.blt i 427)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 426))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 427))))
          (cond (Nat.blt i 430)
            (cond (Nat.blt i 429)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 428))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 429)))
            (cond (Nat.blt i 431)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 430))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 431))))))
      (cond (Nat.blt i 440)
        (cond (Nat.blt i 436)
          (cond (Nat.blt i 434)
            (cond (Nat.blt i 433)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 432))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 433)))
            (cond (Nat.blt i 435)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 434))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 435))))
          (cond (Nat.blt i 438)
            (cond (Nat.blt i 437)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 436))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 437)))
            (cond (Nat.blt i 439)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 438))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 439)))))
        (cond (Nat.blt i 444)
          (cond (Nat.blt i 442)
            (cond (Nat.blt i 441)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 440))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 441)))
            (cond (Nat.blt i 443)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 442))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 443))))
          (cond (Nat.blt i 446)
            (cond (Nat.blt i 445)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 444))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 445)))
            (cond (Nat.blt i 447)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 446))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 447))))))))

end NavierStokes.Nonuniqueness.Exact.Residual
