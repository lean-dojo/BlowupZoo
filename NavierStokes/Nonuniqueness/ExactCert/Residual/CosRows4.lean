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
# The cosines of the frequencies at the nodes in `θ`, rows 256 to 319

## Motivation

Which numbers does the residual certificate of the November profile read as the cosines of the
frequencies at the nodes in `θ`, rows 256 to 319?

## The idea

Each row is one literal, computed from its definition by compiled code when this module is
elaborated (`nat_literal%`), and a balanced `cond` tree selects the row of an index. Nothing is
proved here. The kernel compares every row with its definition in the module of the checks.

## Main results

* `cosRows4` (one example, the tables of 350 angular modes and 1410 panels): the rows 256 to 319.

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

/-- The rows `256` to `319` of the cosines of the frequencies at the nodes in `θ`, one literal per
row. -/
def cosRows4 (i : ℕ) : ℕ :=
  (cond (Nat.blt i 288)
    (cond (Nat.blt i 272)
      (cond (Nat.blt i 264)
        (cond (Nat.blt i 260)
          (cond (Nat.blt i 258)
            (cond (Nat.blt i 257)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 256))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 257)))
            (cond (Nat.blt i 259)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 258))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 259))))
          (cond (Nat.blt i 262)
            (cond (Nat.blt i 261)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 260))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 261)))
            (cond (Nat.blt i 263)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 262))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 263)))))
        (cond (Nat.blt i 268)
          (cond (Nat.blt i 266)
            (cond (Nat.blt i 265)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 264))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 265)))
            (cond (Nat.blt i 267)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 266))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 267))))
          (cond (Nat.blt i 270)
            (cond (Nat.blt i 269)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 268))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 269)))
            (cond (Nat.blt i 271)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 270))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 271))))))
      (cond (Nat.blt i 280)
        (cond (Nat.blt i 276)
          (cond (Nat.blt i 274)
            (cond (Nat.blt i 273)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 272))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 273)))
            (cond (Nat.blt i 275)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 274))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 275))))
          (cond (Nat.blt i 278)
            (cond (Nat.blt i 277)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 276))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 277)))
            (cond (Nat.blt i 279)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 278))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 279)))))
        (cond (Nat.blt i 284)
          (cond (Nat.blt i 282)
            (cond (Nat.blt i 281)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 280))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 281)))
            (cond (Nat.blt i 283)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 282))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 283))))
          (cond (Nat.blt i 286)
            (cond (Nat.blt i 285)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 284))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 285)))
            (cond (Nat.blt i 287)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 286))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 287)))))))
    (cond (Nat.blt i 304)
      (cond (Nat.blt i 296)
        (cond (Nat.blt i 292)
          (cond (Nat.blt i 290)
            (cond (Nat.blt i 289)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 288))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 289)))
            (cond (Nat.blt i 291)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 290))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 291))))
          (cond (Nat.blt i 294)
            (cond (Nat.blt i 293)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 292))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 293)))
            (cond (Nat.blt i 295)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 294))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 295)))))
        (cond (Nat.blt i 300)
          (cond (Nat.blt i 298)
            (cond (Nat.blt i 297)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 296))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 297)))
            (cond (Nat.blt i 299)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 298))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 299))))
          (cond (Nat.blt i 302)
            (cond (Nat.blt i 301)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 300))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 301)))
            (cond (Nat.blt i 303)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 302))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 303))))))
      (cond (Nat.blt i 312)
        (cond (Nat.blt i 308)
          (cond (Nat.blt i 306)
            (cond (Nat.blt i 305)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 304))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 305)))
            (cond (Nat.blt i 307)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 306))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 307))))
          (cond (Nat.blt i 310)
            (cond (Nat.blt i 309)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 308))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 309)))
            (cond (Nat.blt i 311)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 310))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 311)))))
        (cond (Nat.blt i 316)
          (cond (Nat.blt i 314)
            (cond (Nat.blt i 313)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 312))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 313)))
            (cond (Nat.blt i 315)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 314))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 315))))
          (cond (Nat.blt i 318)
            (cond (Nat.blt i 317)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 316))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 317)))
            (cond (Nat.blt i 319)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 318))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 0 319))))))))

end NavierStokes.Nonuniqueness.Exact.Residual
