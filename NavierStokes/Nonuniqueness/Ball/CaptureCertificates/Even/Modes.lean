/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Tables
public import NavierStokes.Nonuniqueness.Ball.CaptureModeChecks
public import NavierStokes.Nonuniqueness.Ball.RadialModeData
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenNodeMag
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenModeBounds
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Tables
public meta import NavierStokes.Nonuniqueness.Ball.CaptureModeChecks
public meta import NavierStokes.Nonuniqueness.Ball.RadialModeData
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenNodeMag
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenModeBounds

/-!
# Per-mode checks of the even capture certificates

Each of the 1257 even modes has stored integers (frame scale, scaling exponent, mass shift, K₆
weight, energy weights) that must agree with its root interval and its squared-norm bounds.
`evenCapModes` states that the Boolean check `evenCapModeOk` holds for every mode, and
`evenCapSum0`, `evenCapSum1` and `evenCapSum2` bound three weighted sums of the squared multipliers
`r_a 2^(17 - p_a)`. The kernel runs these integer checks (`cega [fast]`, the modes in batches of
128). `NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center` turns them into real bounds.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The lower energy numerator `((n - 1)² 200 + 2 ^ 138) M_lo` of mode `a`. -/
def evenCapElo (a : ℕ) : ℕ :=
  (((evenRadialMode a).numerator - 1) ^ 2 * 200 + 2 ^ 138) * evenCapMlo a

/-- The upper energy numerator `((n + 1)² 200 + 2 ^ 138) M_hi` of mode `a`. -/
def evenCapEhi (a : ℕ) : ℕ :=
  (((evenRadialMode a).numerator + 1) ^ 2 * 200 + 2 ^ 138) * evenCapMhi a

/-- The per-mode checks of mode `a`: the frame scale (`rhoCheck`), the
multiplier and the slot fits of the packed tables, the diagonal mass shift within `356 / 2 ^ 40`,
the K₆ weight, and the lower and two-sided energy weights of the residual certificate, all
against `e_a ∈ [((α_lo / 32)² + η₂) M_lo, ((α_hi / 32)² + η₂) M_hi]` for the root interval
`[(n - 1) / 2 ^ 64, (n + 1) / 2 ^ 64]` and `σ_a² = 2 ^ (2 · 3) / 2 ^ (2 p_a)`. -/
def evenCapModeOk (a : ℕ) : Bool :=
  let p := evenCapP a
  let dg := evenCapDg a
  let w2 := 2 ^ (2 * p)
  let eh := evenCapEh a * 2 ^ 20
  rhoCheck (evenRadialMode a).kind (evenRadialMode a).numerator (evenCapR a) 62 50 &&
    Nat.ble p 17 &&
    Nat.blt (evenCapR a * 2 ^ (17 - p)) (2 ^ 82) && Nat.blt dg (2 ^ 36) && Nat.ble dg 18479738690 &&
    Nat.ble 356 dg && Nat.ble ((dg - 356) * 5000 * w2) (2 ^ (2 * 3) * evenCapMlo a) &&
    Nat.ble (2 ^ (2 * 3) * evenCapMhi a) ((dg + 356) * 5000 * w2) &&
    Nat.ble (evenCapG a * (2500 * 200) * 2 ^ 178 * w2) (1089 * 2 ^ (2 * 3 + 72) * evenCapElo a) &&
    Nat.ble (evenCapEl a * (1 * 200) * 2 ^ 178 * w2) (1 * 2 ^ (2 * 3 + 40) * evenCapElo a) &&
    Nat.ble (2 ^ (2 * 3 + 60) * evenCapEhi a) ((eh + 1969372928455) * 200 * 2 ^ 178 * w2) &&
    Nat.ble 1969372928455 eh &&
    Nat.ble ((eh - 1969372928455) * (1 * 200) * 2 ^ 178 * w2) (1 * 2 ^ (2 * 3 + 60) * evenCapElo a)

/-- All 1257 even modes satisfy the packed multiplier, mass-shift, and energy-weight
checks in `evenCapModeOk`. These are finite integer inequalities. The frame-scale check
uses 62 fractional bits and relative tolerance `2^(-50)`. -/
theorem evenCapModes : ∀ a : Fin 1257, evenCapModeOk a = true := by
  cega [fast, batch := 128]

/-- The integer sum over all 1257 even modes of `(r_a * 2^(17 - p_a))^2`,
weighted by one, is at most
`1514173947269704243462537255753624528482615109632`.
The exponent difference is natural subtraction. -/
theorem evenCapSum0 :
    natSum 1257 (fun a ↦ (evenCapR a * 2 ^ (17 - evenCapP a)) ^ 2) ≤
      1514173947269704243462537255753624528482615109632 := by
  cega [fast]

/-- The integer sum over all 1257 even modes of `(r_a * 2^(17 - p_a))^2`,
weighted by `evenNodeMag a ^ 2`, is at most
`1870075470411944475607567468088172817716480911179359223333546922855080681472`.
The exponent difference is natural subtraction. -/
theorem evenCapSum1 :
    natSum 1257 (fun a ↦ (evenCapR a * 2 ^ (17 - evenCapP a)) ^ 2 * evenNodeMag a ^ 2) ≤
      1870075470411944475607567468088172817716480911179359223333546922855080681472 := by
  cega [fast]

/-- The integer sum over all 1257 even modes of `(r_a * 2^(17 - p_a))^2`,
weighted by `evenAmp a ^ 2`, is at most
`173419005986714150092524256867098014128487897681801046386993528832`.
The exponent difference is natural subtraction. -/
theorem evenCapSum2 :
    natSum 1257 (fun a ↦ (evenCapR a * 2 ^ (17 - evenCapP a)) ^ 2 * evenAmp a ^ 2) ≤
      173419005986714150092524256867098014128487897681801046386993528832 := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
