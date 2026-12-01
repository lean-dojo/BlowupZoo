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
# The cosines of the frequencies at the nodes in `θ`, rows 384 to 447

## Motivation

Which numbers does the residual certificate of the November profile read as the cosines of the
frequencies at the nodes in `θ`, rows 384 to 447?

## The idea

Each row is one literal, computed from its definition by compiled code when this module is
elaborated (`nat_literal%`), and a balanced `cond` tree selects the row of an index. Nothing is
proved here. The kernel compares every row with its definition in the module of the checks.

## Main results

* `cosRows6` (one example, the tables of 350 angular modes and 1410 panels): the rows 384 to 447.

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

/-- The rows `384` to `447` of the cosines of the frequencies at the nodes in `θ`, one literal per
row. -/
def cosRows6 (i : ℕ) : ℕ :=
  (cond (Nat.blt i 416)
    (cond (Nat.blt i 400)
      (cond (Nat.blt i 392)
        (cond (Nat.blt i 388)
          (cond (Nat.blt i 386)
            (cond (Nat.blt i 385)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 384))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 385)))
            (cond (Nat.blt i 387)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 386))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 387))))
          (cond (Nat.blt i 390)
            (cond (Nat.blt i 389)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 388))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 389)))
            (cond (Nat.blt i 391)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 390))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 391)))))
        (cond (Nat.blt i 396)
          (cond (Nat.blt i 394)
            (cond (Nat.blt i 393)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 392))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 393)))
            (cond (Nat.blt i 395)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 394))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 395))))
          (cond (Nat.blt i 398)
            (cond (Nat.blt i 397)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 396))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 397)))
            (cond (Nat.blt i 399)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 398))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 399))))))
      (cond (Nat.blt i 408)
        (cond (Nat.blt i 404)
          (cond (Nat.blt i 402)
            (cond (Nat.blt i 401)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 400))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 401)))
            (cond (Nat.blt i 403)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 402))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 403))))
          (cond (Nat.blt i 406)
            (cond (Nat.blt i 405)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 404))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 405)))
            (cond (Nat.blt i 407)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 406))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 407)))))
        (cond (Nat.blt i 412)
          (cond (Nat.blt i 410)
            (cond (Nat.blt i 409)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 408))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 409)))
            (cond (Nat.blt i 411)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 410))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 411))))
          (cond (Nat.blt i 414)
            (cond (Nat.blt i 413)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 412))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 413)))
            (cond (Nat.blt i 415)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 414))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 415)))))))
    (cond (Nat.blt i 432)
      (cond (Nat.blt i 424)
        (cond (Nat.blt i 420)
          (cond (Nat.blt i 418)
            (cond (Nat.blt i 417)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 416))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 417)))
            (cond (Nat.blt i 419)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 418))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 419))))
          (cond (Nat.blt i 422)
            (cond (Nat.blt i 421)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 420))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 421)))
            (cond (Nat.blt i 423)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 422))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 423)))))
        (cond (Nat.blt i 428)
          (cond (Nat.blt i 426)
            (cond (Nat.blt i 425)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 424))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 425)))
            (cond (Nat.blt i 427)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 426))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 427))))
          (cond (Nat.blt i 430)
            (cond (Nat.blt i 429)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 428))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 429)))
            (cond (Nat.blt i 431)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 430))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 431))))))
      (cond (Nat.blt i 440)
        (cond (Nat.blt i 436)
          (cond (Nat.blt i 434)
            (cond (Nat.blt i 433)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 432))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 433)))
            (cond (Nat.blt i 435)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 434))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 435))))
          (cond (Nat.blt i 438)
            (cond (Nat.blt i 437)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 436))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 437)))
            (cond (Nat.blt i 439)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 438))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 439)))))
        (cond (Nat.blt i 444)
          (cond (Nat.blt i 442)
            (cond (Nat.blt i 441)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 440))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 441)))
            (cond (Nat.blt i 443)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 442))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 443))))
          (cond (Nat.blt i 446)
            (cond (Nat.blt i 445)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 444))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 445)))
            (cond (Nat.blt i 447)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 446))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 447))))))))

end NavierStokes.Nonuniqueness.Exact.Residual
