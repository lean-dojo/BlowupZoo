/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6Params
public import CAS.Numerics.Tactic
public import CAS.Numerics.TrigTable
public import CAS.Numerics.MatrixPositivity
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6Params
public meta import CAS.Numerics.TrigTable
public meta import CAS.Numerics.MatrixPositivity

/-!
# Bound and guard checks of the even K₆ certificate

The packed arithmetic of the even K₆ certificate needs tables small enough that no slot overflows,
and five of the six checks here are such size bounds. `evenK6V_guard` bounds every entry of the 19
product columns by `slotBias 30`, `evenK6Pexp_le` gives `p_a ≤ 17` for the 1257 mode exponents, and
`evenK6T_le`, `evenK6G_le` and `evenK6Cr_le` bound the weights and the rounded coefficients. The
sixth, `evenK6T_weight`, bounds each low-rank weight times its capture eigenvalue. The kernel runs
them all (`cega [fast]`), and `NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6`,
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E3` and
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E4` use them.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- All 19 even product columns contain 1257 signed slots of width 106 and pass the
30-bit guard, bounding every decoded slot by `slotBias 30` in absolute value. -/
theorem evenK6V_guard :
    ∀ j : Fin 19, signedGuardCheck 106 30 1257 (evenK6V.getNat j.val) = true := by
  cega [fast]

/-- Each of the 19 even nonnegative low-rank weights is at most `4194304` as an integer
numerator, before division by its binary scale. -/
theorem evenK6T_le : ∀ j : Fin 19, evenK6Tw j.val ≤ 4194304 := by
  cega [fast]

/-- Every one of the 1257 even diagonal K₆ weight numerators is at most
`4722366482869645213696`. This integer table bound prevents carries in low-rank row combinations. -/
theorem evenK6G_le : ∀ i : Fin 1257, evenCapG i.val ≤ 4722366482869645213696 := by
  cega [fast, batch := 128]

/-- All 1257 even mode exponents satisfy `p_a ≤ 17`. Thus the natural exponent
differences in the packed frame multipliers agree with ordinary subtraction. -/
theorem evenK6Pexp_le : ∀ k : Fin 1257, evenCapP k ≤ 17 := by
  cega [fast, batch := 128]

/-- For every even row `l < 1257` and column `j < 19`, rounding
`Cnum l j * 2^(p_l)` right by 49 bits gives absolute integer numerator at most
`4503599627370496`. The Boolean conjunction checks rounded integer coefficients. -/
theorem evenK6Cr_le : ∀ l : Fin 1257,
    CAS.Numerics.natAll 19 (fun j ↦ if h : j < 19 then
      Nat.ble (roundShift 49 (evenK6Cnum l ⟨j, h⟩ * 2 ^ evenCapP l)).natAbs 4503599627370496
        else true) = true := by
  cega [fast, batch := 64]

/-- The 19 even low-rank weights obey `Tw_j * Lam_j * (4*31416) ≤ 10000*2^(24+108)`.
Here `Lam_j / 2^108` is the capture eigenvalue; the inequality is checked in `ℤ`. -/
theorem evenK6T_weight : ∀ j : Fin 19, (evenK6Tw j.val : ℤ) * evenK6Lam j * (4 * 31416) ≤
    10000 * 2 ^ (24 + 108) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
