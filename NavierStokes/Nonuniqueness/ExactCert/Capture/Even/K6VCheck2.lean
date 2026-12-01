/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Params
public import CAS.Numerics.Tactic
public import PDE.Numerics.Certificates.CaptureCertificateChecks
public meta import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Params

/-!
# The products of the even certificate of (4.74), columns `12` to `17`

## Motivation

Are the stored products `V` of these columns close to the centre times the scaled eigenvectors?

## The idea

For each column the kernel forms the packed row of `∑_l c_kl C̃_lj - 2 ^ 62 V_kj` over all `k` and
checks that every slot is within the guard of `63` bits.

## Main results

* `evenK6V_check_2` (one example).

## Relations

`productRow`, `roundedColumn` (PDEAtlas, `CaptureCertificateChecks.lean`); `K6.lean` joins the
columns.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball

/-- The product check of the columns `12 ≤ j < 18`. -/
theorem evenK6V_check_2 : ∀ j : Fin 18, 12 ≤ j.val → j.val < 18 →
    signedGuardCheck 104 63 1257 (productRow 104 1257 4611686018427387904
      (2 ^ (40 + 50 - 28)) evenCenterRows.getNat
      (roundedColumn evenK6Cnum (fun k ↦ evenCapP k) (97 + 3) 50 j)
      (evenK6V.getNat j.val)) = true := by
  cega [fast, batch := 18]

end NavierStokes.Nonuniqueness.Exact.November
