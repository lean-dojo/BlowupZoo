/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.K6Params
public import CAS.Numerics.Tactic
public import PDE.Numerics.Certificates.CaptureCertificateChecks
public meta import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.K6Params

/-!
# The products of the odd certificate of (4.75), columns `8` to `16`

## Motivation

Are the stored products `V` of these columns close to the centre times the scaled eigenvectors?

## The idea

For each column the kernel forms the packed row of `∑_l c_kl C̃_lj - 2 ^ 62 V_kj` over all `k` and
checks that every slot is within the guard of `63` bits.

## Main results

* `oddK6V_check_1` (one example).

## Relations

`productRow`, `roundedColumn` (PDEAtlas, `CaptureCertificateChecks.lean`); `K6.lean` joins the
columns.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball

/-- The product check of the columns `8 ≤ j < 17`. -/
theorem oddK6V_check_1 : ∀ j : Fin 25, 8 ≤ j.val → j.val < 17 →
    signedGuardCheck 107 63 1260 (productRow 107 1260 4611686018427387904
      (2 ^ (40 + 50 - 28)) oddCenterRows.getNat
      (roundedColumn oddK6Cnum (fun k ↦ oddCapP k) (98 + 0) 50 j)
      (oddK6V.getNat j.val)) = true := by
  cega [fast, batch := 25]

end NavierStokes.Nonuniqueness.Exact.November
