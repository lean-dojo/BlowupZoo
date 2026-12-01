/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Compensation.TrigData
public import NavierStokes.Nonuniqueness.Exact.Compensation.Evaluation
public import CAS.Numerics.Finite
public import CAS.Numerics.Tactic
public import CAS.Numerics.TrigTable

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.Compensation.TrigData -- shake: keep

/-!
# Every pair of the trigonometric table of the compensation certificates is checked

## Motivation

The words of `TrigData.lean` were computed outside the kernel. Are they the values of
`trigPi 8192 40`, so that the bounds of SymLean hold for them?

## The idea

The kernel computes each of the 32768 values again, by the fixed-point Taylor sums of
SymLean, and compares it with the stored pair. A value of `trigPi` is within one unit of
`2 ^ 40` times the cosine and the sine of `k π / 16384`. So the pair that the lookup reads is,
at every index, since the angles are periodic in the index.

## Main results

* `trigAt_eq` (one example, the stored table): the stored pair at every index below `4 · 8192`
  is the value of `trigPi 8192 40`.
* `trigSound` (one example, the stored table; all indices): the lookup `trig` is sound for the
  mesh `8192` (`Compensation.TrigSound`).

## Relations

`CAS.Numerics.trigPi_sound`, `trigPi_mod`. `Setups.lean` uses `trigSound` for every setup.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-compensation-bands.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November.Bands

open CAS.Numerics NavierStokes.Nonuniqueness.Exact.Compensation

set_option maxHeartbeats 8000000 in
-- The kernel work of the batches is charged to this declaration: 32768 values, each by two
-- Taylor sums.
/-- The stored pair at every index below `4 · 8192` is the value of `trigPi 8192 40`. -/
theorem trigAt_eq : ∀ k : Fin (4 * 8192), trigAt k = trigPi 8192 40 k := by
  cega [fast, batch := 128]

/-- **The lookup of the certificates is sound**: the entry at any index `k` is within one unit
of `2 ^ 40` times the cosine and the sine of `k π / 16384`. -/
theorem trigSound : TrigSound trig 8192 := fun k ↦ by
  have h := trigAt_eq ⟨k % (4 * 8192), Nat.mod_lt _ (by norm_num)⟩
  have h2 : trig k = trigPi 8192 40 k := by
    rw [← trigPi_mod]
    exact h
  rw [h2]
  exact trigPi_sound 8192 40 (by norm_num) k

end NavierStokes.Nonuniqueness.Exact.November.Bands
