/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Tables
public import NavierStokes.Nonuniqueness.Ball.CaptureModeChecks
public import NavierStokes.Nonuniqueness.Ball.RadialModeData
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddNodeMag
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddModeBounds
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Tables
public meta import NavierStokes.Nonuniqueness.Ball.CaptureModeChecks
public meta import NavierStokes.Nonuniqueness.Ball.RadialModeData
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddNodeMag
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddModeBounds

/-!
# Per-mode checks of the odd capture certificates

Each of the 1260 odd modes has stored integers (frame scale, scaling exponent, mass shift, K₆
weight, energy weights) that must agree with its root interval and its squared-norm bounds.
`oddCapModes` states that the Boolean check `oddCapModeOk` holds for every mode, and `oddCapSum0`,
`oddCapSum1` and `oddCapSum2` bound three weighted sums of the squared multipliers
`r_a 2^(15 - p_a)`. The kernel runs these integer checks (`cega [fast]`, the modes in batches of
128). `NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center` turns them into real bounds.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The lower energy numerator `((n - 1)² 200 + 2 ^ 138) M_lo` of mode `a`. -/
def oddCapElo (a : ℕ) : ℕ :=
  (((oddRadialMode a).numerator - 1) ^ 2 * 200 + 2 ^ 138) * oddCapMlo a

/-- The upper energy numerator `((n + 1)² 200 + 2 ^ 138) M_hi` of mode `a`. -/
def oddCapEhi (a : ℕ) : ℕ :=
  (((oddRadialMode a).numerator + 1) ^ 2 * 200 + 2 ^ 138) * oddCapMhi a

/-- The per-mode checks of mode `a`: the frame scale (`rhoCheck`, not for `e_z`), the
multiplier and the slot fits of the packed tables, the diagonal mass shift within `118 / 2 ^ 40`,
the K₆ weight, and the lower and two-sided energy weights of the residual certificate, all
against `e_a ∈ [((α_lo / 32)² + η₂) M_lo, ((α_hi / 32)² + η₂) M_hi]` for the root interval
`[(n - 1) / 2 ^ 64, (n + 1) / 2 ^ 64]` and `σ_a² = 2 ^ (2 · 0) / 2 ^ (2 p_a)`. -/
def oddCapModeOk (a : ℕ) : Bool :=
  let p := oddCapP a
  let dg := oddCapDg a
  let w2 := 2 ^ (2 * p)
  let eh := oddCapEh a * 2 ^ 20
  (a == 0 || rhoCheck (oddRadialMode a).kind (oddRadialMode a).numerator (oddCapR a) 62 50) &&
    Nat.ble p 15 &&
    Nat.blt (oddCapR a * 2 ^ (15 - p)) (2 ^ 79) && Nat.blt dg (2 ^ 36) && Nat.ble dg 29475990633 &&
    Nat.ble 118 dg && Nat.ble ((dg - 118) * 5000 * w2) (2 ^ (2 * 0) * oddCapMlo a) &&
    Nat.ble (2 ^ (2 * 0) * oddCapMhi a) ((dg + 118) * 5000 * w2) &&
    Nat.ble (oddCapG a * (2500 * 200) * 2 ^ 178 * w2) (1113 * 2 ^ (2 * 0 + 72) * oddCapElo a) &&
    Nat.ble (oddCapEl a * (1 * 200) * 2 ^ 178 * w2) (1 * 2 ^ (2 * 0 + 40) * oddCapElo a) &&
    Nat.ble (2 ^ (2 * 0 + 60) * oddCapEhi a) ((eh + 195068458213) * 200 * 2 ^ 178 * w2) &&
    Nat.ble 195068458213 eh &&
    Nat.ble ((eh - 195068458213) * (1 * 200) * 2 ^ 178 * w2) (1 * 2 ^ (2 * 0 + 60) * oddCapElo a)

/-- All 1260 odd modes satisfy the packed multiplier, mass-shift, and energy-weight
checks in `oddCapModeOk`. These are finite integer inequalities. The frame-scale check
uses 62 fractional bits and relative tolerance `2^(-50)`. Mode zero is exempt. -/
theorem oddCapModes : ∀ a : Fin 1260, oddCapModeOk a = true := by
  cega [fast, batch := 128]

/-- The integer sum over all 1260 odd modes of `(r_a * 2^(15 - p_a))^2`,
weighted by one, is at most
`120420330689751062750569812093324376785585922048`.
The exponent difference is natural subtraction. -/
theorem oddCapSum0 :
    natSum 1260 (fun a ↦ (oddCapR a * 2 ^ (15 - oddCapP a)) ^ 2) ≤
      120420330689751062750569812093324376785585922048 := by
  cega [fast]

/-- The integer sum over all 1260 odd modes of `(r_a * 2^(15 - p_a))^2`,
weighted by `oddNodeMag a ^ 2`, is at most
`8156623923400119462662354495553470803722623881888484833371920329754930012160`.
The exponent difference is natural subtraction. -/
theorem oddCapSum1 :
    natSum 1260 (fun a ↦ (oddCapR a * 2 ^ (15 - oddCapP a)) ^ 2 * oddNodeMag a ^ 2) ≤
      8156623923400119462662354495553470803722623881888484833371920329754930012160 := by
  cega [fast]

/-- The integer sum over all 1260 odd modes of `(r_a * 2^(15 - p_a))^2`,
weighted by `oddAmp a ^ 2`, is at most
`19341363592645754285756271457841386549214636833674330990807351296`.
The exponent difference is natural subtraction. -/
theorem oddCapSum2 :
    natSum 1260 (fun a ↦ (oddCapR a * 2 ^ (15 - oddCapP a)) ^ 2 * oddAmp a ^ 2) ≤
      19341363592645754285756271457841386549214636833674330990807351296 := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
