/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6Params
public import CAS.Numerics.Tactic
public import CAS.Numerics.TrigTable
public import CAS.Numerics.MatrixPositivity
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6Params
public meta import CAS.Numerics.TrigTable
public meta import CAS.Numerics.MatrixPositivity

/-!
# Bound and guard checks of the odd K₆ certificate

The packed arithmetic of the odd K₆ certificate needs tables small enough that no slot overflows,
and five of the six checks here are such size bounds. `oddK6V_guard` bounds every entry of the 25
product columns by `slotBias 32`, `oddK6Pexp_le` gives `p_a ≤ 15` for the 1260 mode exponents, and
`oddK6T_le`, `oddK6G_le` and `oddK6Cr_le` bound the weights and the rounded coefficients. The sixth,
`oddK6T_weight`, bounds each low-rank weight times its capture eigenvalue. The kernel runs them all
(`cega [fast]`), and `NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6`,
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E3` and
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E4` use them.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- All 25 odd product columns contain 1260 signed slots of width 109 and pass the
32-bit guard, bounding every decoded slot by `slotBias 32` in absolute value. -/
theorem oddK6V_guard :
    ∀ j : Fin 25, signedGuardCheck 109 32 1260 (oddK6V.getNat j.val) = true := by
  cega [fast]

/-- Each of the 25 odd nonnegative low-rank weights is at most `4194304` as an integer
numerator, before division by its binary scale. -/
theorem oddK6T_le : ∀ j : Fin 25, oddK6Tw j.val ≤ 4194304 := by
  cega [fast]

/-- Every one of the 1260 odd diagonal K₆ weight numerators is at most
`4722366482869645213696`. This integer table bound prevents carries in low-rank row combinations. -/
theorem oddK6G_le : ∀ i : Fin 1260, oddCapG i.val ≤ 4722366482869645213696 := by
  cega [fast, batch := 128]

/-- All 1260 odd mode exponents satisfy `p_a ≤ 15`. Thus the natural exponent
differences in the packed frame multipliers agree with ordinary subtraction. -/
theorem oddK6Pexp_le : ∀ k : Fin 1260, oddCapP k ≤ 15 := by
  cega [fast, batch := 128]

/-- For every odd row `l < 1260` and column `j < 25`, rounding
`Cnum l j * 2^(p_l)` right by 46 bits gives absolute integer numerator at most
`4503599627370496`. The Boolean conjunction checks rounded integer coefficients. -/
theorem oddK6Cr_le : ∀ l : Fin 1260,
    CAS.Numerics.natAll 25 (fun j ↦ if h : j < 25 then
      Nat.ble (roundShift 46 (oddK6Cnum l ⟨j, h⟩ * 2 ^ oddCapP l)).natAbs 4503599627370496
        else true) = true := by
  cega [fast, batch := 64]

/-- The 25 odd low-rank weights obey `Tw_j * Lam_j * (4*31416) ≤ 10000*2^(24+108)`.
Here `Lam_j / 2^108` is the capture eigenvalue; the inequality is checked in `ℤ`. -/
theorem oddK6T_weight : ∀ j : Fin 25, (oddK6Tw j.val : ℤ) * oddK6Lam j * (4 * 31416) ≤
    10000 * 2 ^ (24 + 108) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
