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
# The sines of the frequencies at the nodes in `θ`, rows 128 to 191

## Motivation

Which numbers does the residual certificate of the November profile read as the sines of the
frequencies at the nodes in `θ`, rows 128 to 191?

## The idea

Each row is one literal, computed from its definition by compiled code when this module is
elaborated (`nat_literal%`), and a balanced `cond` tree selects the row of an index. Nothing is
proved here. The kernel compares every row with its definition in the module of the checks.

## Main results

* `sinRows2` (one example, the tables of 350 angular modes and 1410 panels): the rows 128 to 191.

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

/-- The rows `128` to `191` of the sines of the frequencies at the nodes in `θ`, one literal per
row. -/
def sinRows2 (i : ℕ) : ℕ :=
  (cond (Nat.blt i 160)
    (cond (Nat.blt i 144)
      (cond (Nat.blt i 136)
        (cond (Nat.blt i 132)
          (cond (Nat.blt i 130)
            (cond (Nat.blt i 129)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 128))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 129)))
            (cond (Nat.blt i 131)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 130))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 131))))
          (cond (Nat.blt i 134)
            (cond (Nat.blt i 133)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 132))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 133)))
            (cond (Nat.blt i 135)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 134))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 135)))))
        (cond (Nat.blt i 140)
          (cond (Nat.blt i 138)
            (cond (Nat.blt i 137)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 136))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 137)))
            (cond (Nat.blt i 139)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 138))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 139))))
          (cond (Nat.blt i 142)
            (cond (Nat.blt i 141)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 140))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 141)))
            (cond (Nat.blt i 143)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 142))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 143))))))
      (cond (Nat.blt i 152)
        (cond (Nat.blt i 148)
          (cond (Nat.blt i 146)
            (cond (Nat.blt i 145)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 144))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 145)))
            (cond (Nat.blt i 147)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 146))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 147))))
          (cond (Nat.blt i 150)
            (cond (Nat.blt i 149)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 148))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 149)))
            (cond (Nat.blt i 151)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 150))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 151)))))
        (cond (Nat.blt i 156)
          (cond (Nat.blt i 154)
            (cond (Nat.blt i 153)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 152))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 153)))
            (cond (Nat.blt i 155)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 154))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 155))))
          (cond (Nat.blt i 158)
            (cond (Nat.blt i 157)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 156))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 157)))
            (cond (Nat.blt i 159)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 158))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 159)))))))
    (cond (Nat.blt i 176)
      (cond (Nat.blt i 168)
        (cond (Nat.blt i 164)
          (cond (Nat.blt i 162)
            (cond (Nat.blt i 161)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 160))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 161)))
            (cond (Nat.blt i 163)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 162))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 163))))
          (cond (Nat.blt i 166)
            (cond (Nat.blt i 165)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 164))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 165)))
            (cond (Nat.blt i 167)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 166))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 167)))))
        (cond (Nat.blt i 172)
          (cond (Nat.blt i 170)
            (cond (Nat.blt i 169)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 168))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 169)))
            (cond (Nat.blt i 171)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 170))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 171))))
          (cond (Nat.blt i 174)
            (cond (Nat.blt i 173)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 172))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 173)))
            (cond (Nat.blt i 175)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 174))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 175))))))
      (cond (Nat.blt i 184)
        (cond (Nat.blt i 180)
          (cond (Nat.blt i 178)
            (cond (Nat.blt i 177)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 176))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 177)))
            (cond (Nat.blt i 179)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 178))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 179))))
          (cond (Nat.blt i 182)
            (cond (Nat.blt i 181)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 180))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 181)))
            (cond (Nat.blt i 183)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 182))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 183)))))
        (cond (Nat.blt i 188)
          (cond (Nat.blt i 186)
            (cond (Nat.blt i 185)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 184))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 185)))
            (cond (Nat.blt i 187)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 186))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 187))))
          (cond (Nat.blt i 190)
            (cond (Nat.blt i 189)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 188))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 189)))
            (cond (Nat.blt i 191)
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 190))
              (nat_literal% (nodeRowOf 1410 trigTableLiteral1410 1 191))))))))

end NavierStokes.Nonuniqueness.Exact.Residual
