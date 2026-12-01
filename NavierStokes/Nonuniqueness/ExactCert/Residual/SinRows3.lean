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
# The sines of the frequencies at the nodes in `θ`, rows 192 to 255

## Motivation

Which numbers does the residual certificate of the November profile read as the sines of the
frequencies at the nodes in `θ`, rows 192 to 255?

## The idea

Each row is one literal, computed from its definition by compiled code when this module is
elaborated (`nat_literal%`), and a balanced `cond` tree selects the row of an index. Nothing is
proved here. The kernel compares every row with its definition in the module of the checks.

## Main results

* `sinRows3` (one example, the tables of 350 angular modes and 1410 panels): the rows 192 to 255.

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

/-- The rows `192` to `255` of the sines of the frequencies at the nodes in `θ`, one literal per
row. -/
def sinRows3 (i : ℕ) : ℕ :=
  (cond (Nat.blt i 224)
    (cond (Nat.blt i 208)
      (cond (Nat.blt i 200)
        (cond (Nat.blt i 196)
          (cond (Nat.blt i 194)
            (cond (Nat.blt i 193)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 192))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 193)))
            (cond (Nat.blt i 195)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 194))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 195))))
          (cond (Nat.blt i 198)
            (cond (Nat.blt i 197)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 196))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 197)))
            (cond (Nat.blt i 199)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 198))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 199)))))
        (cond (Nat.blt i 204)
          (cond (Nat.blt i 202)
            (cond (Nat.blt i 201)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 200))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 201)))
            (cond (Nat.blt i 203)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 202))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 203))))
          (cond (Nat.blt i 206)
            (cond (Nat.blt i 205)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 204))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 205)))
            (cond (Nat.blt i 207)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 206))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 207))))))
      (cond (Nat.blt i 216)
        (cond (Nat.blt i 212)
          (cond (Nat.blt i 210)
            (cond (Nat.blt i 209)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 208))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 209)))
            (cond (Nat.blt i 211)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 210))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 211))))
          (cond (Nat.blt i 214)
            (cond (Nat.blt i 213)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 212))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 213)))
            (cond (Nat.blt i 215)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 214))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 215)))))
        (cond (Nat.blt i 220)
          (cond (Nat.blt i 218)
            (cond (Nat.blt i 217)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 216))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 217)))
            (cond (Nat.blt i 219)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 218))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 219))))
          (cond (Nat.blt i 222)
            (cond (Nat.blt i 221)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 220))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 221)))
            (cond (Nat.blt i 223)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 222))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 223)))))))
    (cond (Nat.blt i 240)
      (cond (Nat.blt i 232)
        (cond (Nat.blt i 228)
          (cond (Nat.blt i 226)
            (cond (Nat.blt i 225)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 224))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 225)))
            (cond (Nat.blt i 227)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 226))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 227))))
          (cond (Nat.blt i 230)
            (cond (Nat.blt i 229)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 228))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 229)))
            (cond (Nat.blt i 231)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 230))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 231)))))
        (cond (Nat.blt i 236)
          (cond (Nat.blt i 234)
            (cond (Nat.blt i 233)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 232))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 233)))
            (cond (Nat.blt i 235)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 234))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 235))))
          (cond (Nat.blt i 238)
            (cond (Nat.blt i 237)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 236))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 237)))
            (cond (Nat.blt i 239)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 238))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 239))))))
      (cond (Nat.blt i 248)
        (cond (Nat.blt i 244)
          (cond (Nat.blt i 242)
            (cond (Nat.blt i 241)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 240))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 241)))
            (cond (Nat.blt i 243)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 242))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 243))))
          (cond (Nat.blt i 246)
            (cond (Nat.blt i 245)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 244))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 245)))
            (cond (Nat.blt i 247)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 246))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 247)))))
        (cond (Nat.blt i 252)
          (cond (Nat.blt i 250)
            (cond (Nat.blt i 249)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 248))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 249)))
            (cond (Nat.blt i 251)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 250))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 251))))
          (cond (Nat.blt i 254)
            (cond (Nat.blt i 253)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 252))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 253)))
            (cond (Nat.blt i 255)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 254))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 255))))))))

end NavierStokes.Nonuniqueness.Exact.Residual
