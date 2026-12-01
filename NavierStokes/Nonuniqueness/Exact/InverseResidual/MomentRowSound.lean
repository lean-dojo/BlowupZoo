/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.AngularRowExact
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRowMoments
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The integer moment row against the moments of the sine rule

## Motivation

The row program of the operator family of (4.77) of arXiv:2509.25116v3 (p. 43) pairs products
of angular rows with the integers `quarterMoment r₀ d`, which stand for `2^r₀` times the moment
of `cos (dθ) sin θ` on `[0, π/2]`. How far is `quarterMoment r₀ d / 2^r₀` from the moment
`ν_d` that the exact forms use, and how large is it?

## The idea

The moment is `1` for `d = 0`, `-1/(d² - 1)` for even `d ≥ 2`, `1/(d + 1)` for `d ≡ 1` and
`-1/(d - 1)` for `d ≡ 3` modulo `4`. The program writes `2^r₀` for `d = 0` and the rounded
quotient of `2^r₀` by `d² - 1`, `d + 1` or `d - 1` otherwise, so the error is at most half a
unit of the grid `2^-r₀`. For even `d` the moment is `quarterSinLaurentMoment d = 1/(1 - d²)`.
For odd `d` PDEAtlas' `quarterSinLaurentMoment d` is the moment of the even frequency `d - 1`
by its definition, which is not the moment of `cos (dθ) sin θ`: there the statement is against
the explicit quotient. A rounded quotient of `x` by a natural number has absolute value at most
`|x|`, so every entry is at most `2^r₀` in absolute value.

## Main results

* `quarterMoment_eq` (all `r₀`, `d`): the entry as the program forms it.
* `abs_quarterMoment_sub_le_of_even` (all `r₀`, all even `d`): `quarterMoment r₀ d / 2^r₀` is
  within `1 / 2^(r₀+1)` of `quarterSinLaurentMoment d`.
* `abs_quarterMoment_sub_le_of_mod_four_eq_one`, `abs_quarterMoment_sub_le_of_mod_four_eq_three`
  (all `r₀`, all `d ≡ 1`, `d ≡ 3` modulo `4`): the same distance to `1/(d + 1)` and to
  `-1/(d - 1)`.
* `natAbs_roundDiv_le` (all integers, all natural denominators), `natAbs_quarterMoment_le` (all
  `r₀`, `d`): `|quarterMoment r₀ d| ≤ 2^r₀`.
* `signedSlot_momentRow` (all widths with `2 · 2^r₀ < 2^W`, all windows, all slots `k ≤ 2 Tm`):
  the signed slot `k` of the stored moment row is the moment of the distance of `k` to the
  centre `Tm`; `abs_signedSlot_momentRow_sub_le`: at an even distance it is within
  `1 / 2^(r₀+1)` of `quarterSinLaurentMoment (k - Tm)`.

## Relations

`quarterMoment`, `momentRow`, `roundDiv` (`Exact/InverseResidual/AngularRowPrograms.lean`);
`nearestInt_roundDiv`, `abs_roundDiv_div_sub_le`
(`Exact/InverseResidual/AngularRowSound.lean`); `natAbs_le_of_nearestInt`
(`Exact/InverseResidual/AngularRowSizes.lean`); `natAbs_cond_le`, `cast_two_pow_div`
(`Exact/InverseResidual/AngularRowExact.lean`); PDEAtlas' `quarterSinLaurentMoment`
(`PDE/Analysis/SpecialFunctions/Trigonometric/QuarterSinGram.lean`) with
`quarterSinLaurentMoment_of_even` (`Exact/InverseResidual/OperatorRowMoments.lean`); level 8's
`Determinant.tDist`; SymLean's `signedSlot_biasedPack`, `fitsSlot_of_natAbs_le`.

## What stays open

The statements for odd `d` are against the explicit quotients; no integral of
`cos (dθ) sin θ` is evaluated here.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open PDE.Analysis CAS.Numerics
open CAS.Numerics.Binary64Word (beq_eq_false_of_ne)
open NavierStokes.Nonuniqueness.Determinant (tDist)

/-! ### The entry of the program -/

/-- The moment entry as the program forms it: `2^r₀` at `d = 0`; minus the rounded quotient of
`2^r₀` by `d² - 1` at the other even `d`; the rounded quotient by `d + 1` for `d ≡ 1` and minus
the rounded quotient by `d - 1` for `d ≡ 3` modulo `4`. -/
theorem quarterMoment_eq (r₀ d : ℕ) :
    quarterMoment r₀ d = cond (Nat.beq d 0) ((2 ^ r₀ : ℕ) : ℤ)
      (cond (Nat.beq (d % 2) 0) (-roundDiv ((2 ^ r₀ : ℕ) : ℤ) (d * d - 1))
        (cond (Nat.beq (d % 4) 1) (roundDiv ((2 ^ r₀ : ℕ) : ℤ) (d + 1))
          (-roundDiv ((2 ^ r₀ : ℕ) : ℤ) (d - 1)))) := rfl

/-! ### The distances to the moments -/

/-- **The moment entries at even offsets.** For every `r₀` and every even `d`,
`quarterMoment r₀ d / 2^r₀` is within `1 / 2^(r₀+1)` of the moment
`quarterSinLaurentMoment d = 1 / (1 - d²)` of the sine rule. -/
theorem abs_quarterMoment_sub_le_of_even (r₀ : ℕ) {d : ℕ} (hd : d % 2 = 0) :
    |(quarterMoment r₀ d : ℝ) / 2 ^ r₀ - quarterSinLaurentMoment (d : ℤ)| ≤
      1 / 2 ^ (r₀ + 1) := by
  have hev : Even (d : ℤ) := ⟨((d / 2 : ℕ) : ℤ), by omega⟩
  rw [quarterSinLaurentMoment_of_even hev, quarterMoment_eq, Int.cast_natCast]
  by_cases h0 : d = 0
  · rw [natBeq_true h0, Bool.cond_true, cast_two_pow_div, h0, Nat.cast_zero,
      zero_pow (by decide), sub_zero, div_one, sub_self, abs_zero]
    positivity
  · have hdd : 2 * 2 ≤ d * d := Nat.mul_le_mul (show 2 ≤ d by omega) (show 2 ≤ d by omega)
    have hy : 0 < d * d - 1 := by omega
    have hc : ((d * d - 1 : ℕ) : ℝ) = (d : ℝ) ^ 2 - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have e : (1 : ℝ) / (1 - (d : ℝ) ^ 2) = -(1 / ((d * d - 1 : ℕ) : ℝ)) := by
      rw [hc, show (1 : ℝ) - (d : ℝ) ^ 2 = -((d : ℝ) ^ 2 - 1) by ring, div_neg]
    have h := abs_roundDiv_div_sub_le ((2 ^ r₀ : ℕ) : ℤ) hy r₀ (1 / ((d * d - 1 : ℕ) : ℝ))
      (by push_cast; ring)
    rw [beq_eq_false_of_ne h0, Bool.cond_false, natBeq_true hd, Bool.cond_true, e, Int.cast_neg,
      neg_div, neg_sub_neg, abs_sub_comm]
    exact h

/-- **The moment entries at the offsets `d ≡ 1` modulo `4`.** `quarterMoment r₀ d / 2^r₀` is
within `1 / 2^(r₀+1)` of `1 / (d + 1)`. -/
theorem abs_quarterMoment_sub_le_of_mod_four_eq_one (r₀ : ℕ) {d : ℕ} (hd : d % 4 = 1) :
    |(quarterMoment r₀ d : ℝ) / 2 ^ r₀ - 1 / ((d : ℝ) + 1)| ≤ 1 / 2 ^ (r₀ + 1) := by
  rw [quarterMoment_eq, beq_eq_false_of_ne (show d ≠ 0 by omega), Bool.cond_false,
    beq_eq_false_of_ne (show d % 2 ≠ 0 by omega), Bool.cond_false, natBeq_true hd, Bool.cond_true]
  exact abs_roundDiv_div_sub_le _ (show 0 < d + 1 by omega) r₀ _ (by push_cast; ring)

/-- **The moment entries at the offsets `d ≡ 3` modulo `4`.** `quarterMoment r₀ d / 2^r₀` is
within `1 / 2^(r₀+1)` of `-1 / (d - 1)`. -/
theorem abs_quarterMoment_sub_le_of_mod_four_eq_three (r₀ : ℕ) {d : ℕ} (hd : d % 4 = 3) :
    |(quarterMoment r₀ d : ℝ) / 2 ^ r₀ - -(1 / ((d : ℝ) - 1))| ≤ 1 / 2 ^ (r₀ + 1) := by
  have hc : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h := abs_roundDiv_div_sub_le ((2 ^ r₀ : ℕ) : ℤ) (show 0 < d - 1 by omega) r₀
    (1 / ((d - 1 : ℕ) : ℝ)) (by push_cast; ring)
  rw [quarterMoment_eq, beq_eq_false_of_ne (show d ≠ 0 by omega), Bool.cond_false,
    beq_eq_false_of_ne (show d % 2 ≠ 0 by omega), Bool.cond_false,
    beq_eq_false_of_ne (show d % 4 ≠ 1 by omega), Bool.cond_false, ← hc, Int.cast_neg, neg_div,
    neg_sub_neg, abs_sub_comm]
  exact h

/-! ### The sizes -/

/-- A rounded quotient of `x` by a natural number has absolute value at most `|x|`. -/
theorem natAbs_roundDiv_le (x : ℤ) (y : ℕ) : (roundDiv x y).natAbs ≤ x.natAbs := by
  rcases Nat.eq_zero_or_pos y with hy | hy
  · rw [hy, roundDiv_eq]
    simp
  · exact natAbs_le_of_nearestInt hy (nearestInt_roundDiv x hy) (Nat.le_mul_of_pos_right _ hy)

/-- **Every moment entry is at most `2^r₀` in absolute value**, for every `r₀` and `d`. -/
theorem natAbs_quarterMoment_le (r₀ d : ℕ) : (quarterMoment r₀ d).natAbs ≤ 2 ^ r₀ := by
  have hx : ∀ y : ℕ, (roundDiv ((2 ^ r₀ : ℕ) : ℤ) y).natAbs ≤ 2 ^ r₀ := fun y ↦
    (natAbs_roundDiv_le _ y).trans (le_of_eq (Int.natAbs_natCast _))
  rw [quarterMoment_eq]
  refine natAbs_cond_le (fun _ ↦ le_of_eq (Int.natAbs_natCast _)) ?_
  refine natAbs_cond_le (fun _ ↦ ?_) ?_
  · rw [Int.natAbs_neg]
    exact hx _
  · refine natAbs_cond_le (fun _ ↦ hx _) ?_
    rw [Int.natAbs_neg]
    exact hx _

/-! ### The stored moment row -/

/-- The program's distance to a centre `T` is level 8's `tDist`. -/
theorem cond_ble_sub_eq_tDist (T t : ℕ) : cond (Nat.ble T t) (t - T) (T - t) = tDist T t := by
  unfold tDist
  by_cases h : T ≤ t
  · rw [natBle_true h, Bool.cond_true, ite_eq_left h]
  · rw [natBle_false h, Bool.cond_false, ite_eq_right h]

/-- **A signed slot of the stored moment row is the moment of its distance to the centre**, for
every width `W` with `2 · 2^r₀ < 2^W`, every window `Tm` and every slot `k ≤ 2 Tm`. -/
theorem signedSlot_momentRow {W r₀ Tm k : ℕ} (hk : k < 2 * Tm + 1) (hW : 2 * 2 ^ r₀ < 2 ^ W) :
    signedSlot W k (momentRow W r₀ Tm) = quarterMoment r₀ (tDist Tm k) := by
  have h : signedSlot W k (momentRow W r₀ Tm) =
      quarterMoment r₀ (cond (Nat.ble Tm k) (k - Tm) (Tm - k)) :=
    signedSlot_biasedPack (n := 2 * Tm + 1)
      (f := fun k ↦ quarterMoment r₀ (cond (Nat.ble Tm k) (k - Tm) (Tm - k))) hk
      (fitsSlot_of_natAbs_le (natAbs_quarterMoment_le r₀ _) hW)
  rw [cond_ble_sub_eq_tDist] at h
  exact h

/-- The moment of the sine rule depends on the absolute value of the offset only. -/
theorem quarterSinLaurentMoment_tDist (Tm k : ℕ) :
    quarterSinLaurentMoment ((tDist Tm k : ℕ) : ℤ) = quarterSinLaurentMoment ((k : ℤ) - Tm) := by
  have h : ((tDist Tm k : ℕ) : ℤ).natAbs = ((k : ℤ) - Tm).natAbs := by
    unfold tDist
    by_cases hk : Tm ≤ k
    · rw [ite_eq_left hk]
      omega
    · rw [ite_eq_right hk]
      omega
  unfold quarterSinLaurentMoment
  rw [h]

/-- **The stored moment row at an even distance from the centre.** For `2 · 2^r₀ < 2^W` and a
slot `k ≤ 2 Tm` whose distance to `Tm` is even: the signed slot over `2^r₀` is within
`1 / 2^(r₀+1)` of the moment `quarterSinLaurentMoment (k - Tm)`. -/
theorem abs_signedSlot_momentRow_sub_le {W r₀ Tm k : ℕ} (hk : k < 2 * Tm + 1)
    (hW : 2 * 2 ^ r₀ < 2 ^ W) (hev : tDist Tm k % 2 = 0) :
    |(signedSlot W k (momentRow W r₀ Tm) : ℝ) / 2 ^ r₀ -
        quarterSinLaurentMoment ((k : ℤ) - Tm)| ≤ 1 / 2 ^ (r₀ + 1) := by
  rw [signedSlot_momentRow hk hW, ← quarterSinLaurentMoment_tDist]
  exact abs_quarterMoment_sub_le_of_even r₀ hev

end NavierStokes.Nonuniqueness.Exact.InverseResidual
