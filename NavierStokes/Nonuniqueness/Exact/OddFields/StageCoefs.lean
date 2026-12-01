/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.StageSlots

/-!
# The numbers of the terms of the first stage of a stored odd field

## Motivation

The first stage of the kernel program of the mass rows of a stored odd field
(`Exact/OddFields/StagePrograms.lean`) multiplies the data row of the term `k` by the natural
number `stageCoef`, for the mass Gram matrix behind (4.81) of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 43-44). How far is this number, minus its offset and
over `2^62`, from the real number `stageMode` of the term, and how large are the two?

## The idea

Every term belongs to a column kind and a radial index `m < M`: the later columns with `m = k`,
or the first column with `m = k - M`. Its number is one of three:

* at `β = π/2`, radial component and swirl: `lastCoef`, the offset `(2M+2) 2^52` minus or plus
  `ν 2^52` with `ν = 2m+1` or `2m+2`. Over `2^62` this is `(-1)^(m+1) ν / 2^10` with no error;
* at a node, radial component and swirl: `modeCoef`, a word divided by `2^10`, within
  `2 / 2^62` of the mode over `2^10` (`abs_modeCoef_sub_le` of `StageSlots.lean`);
* at a node, polar component: `divergenceCoef`, a combination of three words with the weights
  `6`, `b`, `c`, the third word subtracted from `2^64`, divided by `2^11`, plus a multiple of
  `2^52`. Each word is `2^63` plus a number within one unit of `2^62` times its mode, so the
  combination is `(6 + b + c) 2^63` plus a number within `6 + b + c` of `2^62` times four times
  the divergence of the mode. The division by `2^11` loses at most one unit. At `β = π/2` the
  number is the offset, and the mode is zero.

All three distances are at most `stageWeight M / 2^62`, and all modes are at most
`stageWeight M = (4M+10)/2^11 + 2`.

## Main results

* `abs_stageCoef_sub_le` (all `N > 0`, all sound literals, all `M`, `a`, `last`, all components
  `c`, all terms `k < stageCount M c`): the number of a term is within `stageWeight M / 2^62`
  of `stageMode`.
* `abs_stageMode_le` (all `N`, `M`, `a`, `last`, `c`, all terms): `|stageMode| ≤ stageWeight M`.
* `natAbs_stageCoef_sub_le` (all literals, all terms): the number minus its offset is at most
  `(4M+10) 2^52` in absolute value.
* `lastCoef_sub`, `lastCoef_sub_div`, `natAbs_lastCoef_sub_le` (all `m ≤ M`): the numbers at
  `β = π/2`. `abs_divergenceCoef_sub_le`, `natAbs_divergenceCoef_sub_le` (all `m ≤ M`): the
  numbers of the polar component. `abs_threeWord_sub_le`, `natAbs_threeWord_sub_le` (all
  words, all natural weights): a number of three words.

## Relations

Uses `abs_scaledQuotient_sub_le`, `abs_natDiv_sub_le`, `abs_nodeWord_sub_le`, `nodeWord_lt`,
`abs_modeCoef_sub_le`, `natAbs_modeCoef_sub_le`, `stageCount_eq`
(`Exact/OddFields/StageSlots.lean`), the programs of `Exact/OddFields/StagePrograms.lean` and
the numbers `fourDivergence`, `stageMode`, `stageWeight` of `Exact/OddFields/StageValues.lean`.
The three joint statements are used by `Exact/OddFields/StageSound.lean` for the slots of the
first stage.

## What stays open

Nothing in the scope of this module. The hypothesis `c < 3` of the lane's first statement of
`abs_stageCoef_sub_le` is not needed and is not assumed: a component `c ≥ 3` is treated by the
program and by `stageMode` as the radial one.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (WordsSound)
open NavierStokes.SpectralProfile.Eigenpair (fourDivergence stageMode stageWeight)

/-! ### The programs with `if` -/

/-- The offset of the polar component is `(4M+10) 2^52`. -/
theorem stageOffset_true (M : ℕ) (last : Bool) :
    stageOffset M last true = (4 * M + 10) * 2 ^ 52 := rfl

/-- The offset of the radial component and the swirl at `β = π/2` is `(2M+2) 2^52`. -/
theorem stageOffset_last (M : ℕ) : stageOffset M true false = (2 * M + 2) * 2 ^ 52 := rfl

/-- The offset of the radial component and the swirl at a node is `2^53`. -/
theorem stageOffset_node (M : ℕ) : stageOffset M false false = 2 ^ 53 := by
  rw [stageOffset, Bool.cond_false, Bool.cond_false]

/-- The number of the term `k`: for the swirl the numbers of the later columns; for the polar
component the offset at `β = π/2` and else `divergenceCoef`; for the radial component the
numbers of the later columns for `k < M` and of the first column at `k - M` after that. The
program with `if` in place of `cond` on the natural numbers. -/
theorem stageCoef_eq (N M lit a : ℕ) (last : Bool) (c k : ℕ) :
    stageCoef N M lit a last c k =
      if c = 2 then cond last (lastCoef M false k) (modeCoef N lit a false k)
      else if c = 1 then
        cond last (stageOffset M last true)
          (if k < M then divergenceCoef N M lit a false k
            else divergenceCoef N M lit a true (k - M))
      else if k < M then cond last (lastCoef M false k) (modeCoef N lit a false k)
      else cond last (lastCoef M true (k - M)) (modeCoef N lit a true (k - M)) := by
  rw [stageCoef, Nat.sub_eq]
  by_cases h2 : c = 2
  · rw [ite_eq_left h2, Nat.beq_eq.mpr h2, Bool.cond_true]
  · rw [ite_eq_right h2, Bool.eq_false_iff.mpr (fun h ↦ h2 (Nat.beq_eq.mp h)), Bool.cond_false]
    by_cases h1 : c = 1
    · rw [ite_eq_left h1, Nat.beq_eq.mpr h1, Bool.cond_true]
      by_cases hk : k < M
      · rw [ite_eq_left hk, Nat.blt_eq.mpr hk, Bool.cond_true]
      · rw [ite_eq_right hk, Bool.eq_false_iff.mpr (fun h ↦ hk (Nat.blt_eq.mp h)),
          Bool.cond_false]
    · rw [ite_eq_right h1, Bool.eq_false_iff.mpr (fun h ↦ h1 (Nat.beq_eq.mp h)),
        Bool.cond_false]
      by_cases hk : k < M
      · rw [ite_eq_left hk, Nat.blt_eq.mpr hk, Bool.cond_true, Bool.cond_true]
      · rw [ite_eq_right hk, Bool.eq_false_iff.mpr (fun h ↦ hk (Nat.blt_eq.mp h)),
          Bool.cond_false, Bool.cond_false]

/-- The number of the derivative of a radial mode at `β = π/2`: the offset `(2M+2) 2^52` minus
`ν 2^52` for even `m` and plus `ν 2^52` for odd `m`. The program with `if`. -/
theorem lastCoef_eq (M : ℕ) (first : Bool) (m : ℕ) :
    lastCoef M first m =
      if m % 2 = 0 then (2 * M + 2 - cond first (2 * m + 1) (2 * m + 2)) * 2 ^ 52
      else (2 * M + 2 + cond first (2 * m + 1) (2 * m + 2)) * 2 ^ 52 := by
  rw [lastCoef, Nat.mul_eq, Nat.mul_eq, Nat.sub_eq, Nat.add_eq]
  by_cases h : m % 2 = 0
  · rw [ite_eq_left h, Nat.beq_eq.mpr h, Bool.cond_true]
  · rw [ite_eq_right h, Bool.eq_false_iff.mpr (fun h' ↦ h (Nat.beq_eq.mp h')), Bool.cond_false]

/-- The number of four times the divergence of a radial mode of the first column, written
out. -/
theorem divergenceCoef_true (N M lit a m : ℕ) :
    divergenceCoef N M lit a true m =
      (6 * nodeWord N lit a 0 (2 * m + 1) + (2 * m + 2) * nodeWord N lit a 0 (2 * m + 3) +
        2 * m * (2 ^ 64 - nodeWord N lit a 0 (2 * m - 1))) / 2 ^ 11 +
        (4 * (M - m) + 2) * 2 ^ 52 := rfl

/-- The number of four times the divergence of a radial mode of the later columns, written
out. -/
theorem divergenceCoef_false (N M lit a m : ℕ) :
    divergenceCoef N M lit a false m =
      (6 * nodeWord N lit a 1 (2 * m + 2) + (2 * m + 3) * nodeWord N lit a 1 (2 * m + 4) +
        (2 * m + 1) * (2 ^ 64 - nodeWord N lit a 1 (2 * m))) / 2 ^ 11 +
        4 * (M - m) * 2 ^ 52 := rfl

/-- Four times the divergence of a radial mode of the first column, written out. -/
theorem fourDivergence_true (m : ℕ) (β : ℝ) :
    fourDivergence true m β =
      6 * Real.cos ((2 * (m : ℝ) + 1) * β) +
          (2 * (m : ℝ) + 2) * Real.cos ((2 * (m : ℝ) + 3) * β) -
        2 * (m : ℝ) * Real.cos ((2 * (m : ℝ) - 1) * β) := by
  rw [fourDivergence, ite_eq_left (rfl : true = true)]

/-- Four times the divergence of a radial mode of the later columns, written out. -/
theorem fourDivergence_false (m : ℕ) (β : ℝ) :
    fourDivergence false m β =
      6 * Real.sin ((2 * (m : ℝ) + 2) * β) +
          (2 * (m : ℝ) + 3) * Real.sin ((2 * (m : ℝ) + 4) * β) -
        (2 * (m : ℝ) + 1) * Real.sin (2 * (m : ℝ) * β) := by
  rw [fourDivergence, ite_eq_right (by decide : ¬false = true)]

/-! ### The bound `stageWeight` -/

/-- `stageWeight M` is at least `2`. -/
theorem two_le_stageWeight (M : ℕ) : 2 ≤ stageWeight M := by
  rw [stageWeight]
  have h : (0 : ℝ) ≤ (4 * (M : ℝ) + 10) / 2 ^ 11 := by positivity
  linarith

/-- `stageWeight M / 2^62` is not negative. -/
theorem stageWeight_mul_nonneg (M : ℕ) : 0 ≤ stageWeight M * (1 / 2 ^ 62) :=
  mul_nonneg ((by norm_num : (0 : ℝ) ≤ 2).trans (two_le_stageWeight M)) (by positivity)

/-- A number of absolute value at most `2M+2`, over `2^10`, is at most `stageWeight M` in
absolute value: `(2M+2)/2^10 = (4M+4)/2^11`. -/
theorem abs_div_pow_ten_le {M : ℕ} {x : ℝ} (hx : |x| ≤ 2 * (M : ℝ) + 2) :
    |x / 2 ^ 10| ≤ stageWeight M := by
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 10), stageWeight]
  have h1 : |x| / 2 ^ 10 ≤ (2 * (M : ℝ) + 2) / 2 ^ 10 :=
    div_le_div_of_nonneg_right hx (by positivity)
  have h2 : (2 * (M : ℝ) + 2) / 2 ^ 10 = (4 * (M : ℝ) + 4) / 2 ^ 11 := by ring
  have h3 : (4 * (M : ℝ) + 4) / 2 ^ 11 ≤ (4 * (M : ℝ) + 10) / 2 ^ 11 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- A number of absolute value at most `4M+10`, over `2^11`, is at most `stageWeight M` in
absolute value. -/
theorem abs_div_pow_eleven_le {M : ℕ} {x : ℝ} (hx : |x| ≤ 4 * (M : ℝ) + 10) :
    |x / 2 ^ 11| ≤ stageWeight M := by
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 11), stageWeight]
  have h1 : |x| / 2 ^ 11 ≤ (4 * (M : ℝ) + 10) / 2 ^ 11 :=
    div_le_div_of_nonneg_right hx (by positivity)
  linarith

/-! ### The numbers at `β = π/2` -/

/-- **The number of the derivative at `β = π/2`** minus its offset `(2M+2) 2^52` is
`(-1)^(m+1) ν 2^52`, with `ν = 2m+1` for the first column and `2m+2` for the later ones, for
`m ≤ M`. By the parity of `m`; `ν ≤ 2M+2` makes the natural subtraction exact. -/
theorem lastCoef_sub {M m : ℕ} (hm : m ≤ M) (first : Bool) :
    (lastCoef M first m : ℤ) - (((2 * M + 2) * 2 ^ 52 : ℕ) : ℤ) =
      (-1) ^ (m + 1) * ((cond first (2 * m + 1) (2 * m + 2) : ℕ) : ℤ) * 2 ^ 52 := by
  have hν : cond first (2 * m + 1) (2 * m + 2) ≤ 2 * M + 2 := by
    cases first
    · rw [Bool.cond_false]
      omega
    · rw [Bool.cond_true]
      omega
  rw [lastCoef_eq]
  by_cases h : m % 2 = 0
  · rw [ite_eq_left h, (Nat.odd_iff.mpr (by omega : (m + 1) % 2 = 1)).neg_one_pow]
    omega
  · rw [ite_eq_right h, (Nat.even_iff.mpr (by omega : (m + 1) % 2 = 0)).neg_one_pow]
    omega

/-- The number of the derivative at `β = π/2` is within `(2M+2) 2^52` of its offset, for
`m ≤ M`. By the two cases of the program. -/
theorem natAbs_lastCoef_sub_le {M m : ℕ} (hm : m ≤ M) (first : Bool) :
    ((lastCoef M first m : ℤ) - (((2 * M + 2) * 2 ^ 52 : ℕ) : ℤ)).natAbs ≤
      (2 * M + 2) * 2 ^ 52 := by
  have hν : cond first (2 * m + 1) (2 * m + 2) ≤ 2 * M + 2 := by
    cases first
    · rw [Bool.cond_false]
      omega
    · rw [Bool.cond_true]
      omega
  rw [lastCoef_eq]
  split_ifs <;> omega

/-- The number of the derivative at `β = π/2`, minus its offset and over `2^62`, is the
derivative over `2^10` with no error: `(-1)^(m+1) (2m+1) / 2^10` for the first column and
`(-1)^(m+1) (2m+2) / 2^10` for the later ones, for `m ≤ M`. By `lastCoef_sub`. -/
theorem lastCoef_sub_div {M m : ℕ} (hm : m ≤ M) :
    ((lastCoef M true m : ℤ) - (((2 * M + 2) * 2 ^ 52 : ℕ) : ℤ) : ℝ) / 2 ^ 62 =
        (-1) ^ (m + 1) * (2 * (m : ℝ) + 1) / 2 ^ 10 ∧
      ((lastCoef M false m : ℤ) - (((2 * M + 2) * 2 ^ 52 : ℕ) : ℤ) : ℝ) / 2 ^ 62 =
        (-1) ^ (m + 1) * (2 * (m : ℝ) + 2) / 2 ^ 10 := by
  constructor
  · rw [← Int.cast_sub, lastCoef_sub hm true, Bool.cond_true]
    push_cast
    ring
  · rw [← Int.cast_sub, lastCoef_sub hm false, Bool.cond_false]
    push_cast
    ring

/-! ### The numbers of the radial component and the swirl -/

/-- **The number of a term of the radial component or the swirl**, minus its offset and over
`2^62`, is within `stageWeight M / 2^62` of its mode, for the first column (cosine) and the
later columns (sine), at a node and at `β = π/2`, for `m ≤ M`. At a node by
`abs_modeCoef_sub_le`, at `β = π/2` by `lastCoef_sub_div`, where the distance is zero. -/
theorem abs_radialCoef_sub_le {N M lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit) (a : ℕ)
    (last : Bool) {m : ℕ} (hm : m ≤ M) :
    |(((cond last (lastCoef M true m) (modeCoef N lit a true m) : ℕ) : ℤ) -
          (stageOffset M last false : ℤ) : ℝ) / 2 ^ 62 -
        (if last then (-1) ^ (m + 1) * (2 * (m : ℝ) + 1) / 2 ^ 10
          else Real.cos ((2 * (m : ℝ) + 1) * (a * Real.pi / (2 * N))) / 2 ^ 10)| ≤
        stageWeight M * (1 / 2 ^ 62) ∧
      |(((cond last (lastCoef M false m) (modeCoef N lit a false m) : ℕ) : ℤ) -
          (stageOffset M last false : ℤ) : ℝ) / 2 ^ 62 -
        (if last then (-1) ^ (m + 1) * (2 * (m : ℝ) + 2) / 2 ^ 10
          else Real.sin ((2 * (m : ℝ) + 2) * (a * Real.pi / (2 * N))) / 2 ^ 10)| ≤
        stageWeight M * (1 / 2 ^ 62) := by
  cases last
  · have hW : (2 : ℝ) * (1 / 2 ^ 62) ≤ stageWeight M * (1 / 2 ^ 62) :=
      mul_le_mul_of_nonneg_right (two_le_stageWeight M) (by positivity)
    have e53 : (((2 ^ 53 : ℕ) : ℤ) : ℝ) = 2 ^ 53 := by norm_num
    obtain ⟨hc, hs⟩ := abs_modeCoef_sub_le hN hlit a m
    rw [Bool.cond_false, Bool.cond_false, ite_eq_right (by decide : ¬false = true),
      ite_eq_right (by decide : ¬false = true), stageOffset_node, e53]
    exact ⟨hc.trans hW, hs.trans hW⟩
  · obtain ⟨hc, hs⟩ := lastCoef_sub_div hm
    rw [Bool.cond_true, Bool.cond_true, ite_eq_left (rfl : true = true),
      ite_eq_left (rfl : true = true), stageOffset_last]
    refine ⟨?_, ?_⟩
    · rw [hc, sub_self, abs_zero]
      exact stageWeight_mul_nonneg M
    · rw [hs, sub_self, abs_zero]
      exact stageWeight_mul_nonneg M

/-- The number of a term of the radial component or the swirl is within `(4M+10) 2^52` of its
offset, for every literal and `m ≤ M`. By `natAbs_modeCoef_sub_le` and
`natAbs_lastCoef_sub_le`. -/
theorem natAbs_radialCoef_sub_le (N lit a : ℕ) (last first : Bool) {M m : ℕ} (hm : m ≤ M) :
    (((cond last (lastCoef M first m) (modeCoef N lit a first m) : ℕ) : ℤ) -
      (stageOffset M last false : ℤ)).natAbs ≤ (4 * M + 10) * 2 ^ 52 := by
  cases last
  · have h := natAbs_modeCoef_sub_le N lit a first m
    have h2 : (2 : ℕ) ^ 53 = 2 * 2 ^ 52 := by rw [← pow_succ']
    rw [Bool.cond_false, stageOffset_node]
    refine h.trans ?_
    rw [h2]
    exact Nat.mul_le_mul_right _ (by omega)
  · have h := natAbs_lastCoef_sub_le hm first
    rw [Bool.cond_true, stageOffset_last]
    exact h.trans (Nat.mul_le_mul_right _ (by omega))

/-- The mode of a term of the radial component or the swirl is at most `stageWeight M` in
absolute value, for the first column and the later columns, at a node and at `β = π/2`, for
`m ≤ M`. A cosine or a sine is at most `1`, and the derivatives are at most `2M+2`. -/
theorem abs_radialMode_le (N M a : ℕ) (last : Bool) {m : ℕ} (hm : m ≤ M) :
    |(if last then (-1) ^ (m + 1) * (2 * (m : ℝ) + 1) / 2 ^ 10
        else Real.cos ((2 * (m : ℝ) + 1) * (a * Real.pi / (2 * N))) / 2 ^ 10)| ≤
        stageWeight M ∧
      |(if last then (-1) ^ (m + 1) * (2 * (m : ℝ) + 2) / 2 ^ 10
        else Real.sin ((2 * (m : ℝ) + 2) * (a * Real.pi / (2 * N))) / 2 ^ 10)| ≤
        stageWeight M := by
  have hmR : (m : ℝ) ≤ M := by exact_mod_cast hm
  have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  cases last
  · rw [ite_eq_right (by decide : ¬false = true), ite_eq_right (by decide : ¬false = true)]
    exact ⟨abs_div_pow_ten_le ((Real.abs_cos_le_one _).trans (by linarith)),
      abs_div_pow_ten_le ((Real.abs_sin_le_one _).trans (by linarith))⟩
  · rw [ite_eq_left (rfl : true = true), ite_eq_left (rfl : true = true)]
    refine ⟨abs_div_pow_ten_le ?_, abs_div_pow_ten_le ?_⟩
    · rw [abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (by linarith)]
      linarith

/-! ### A number of three words -/

/-- The scalar step for three words, in real numbers: if `w₁`, `w₂`, `w₀` are `2^63` plus
numbers within one unit of `2^62 τ₁`, `2^62 τ₂`, `2^62 τ₀`, and `q` is within one of
`(6 w₁ + b w₂ + c (2^64 - w₀)) / 2^11` with `b, c ≥ 0`, then `(q - (6+b+c) 2^52) / 2^62` is
within `((6+b+c)/2^11 + 1) / 2^62` of `(6 τ₁ + b τ₂ - c τ₀) / 2^11`. By
`abs_scaledQuotient_sub_le` with `e = 6 + b + c` and `d = 2^11`. -/
theorem abs_three_sub_le {w₁ w₂ w₀ b c τ₁ τ₂ τ₀ q : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (e₁ : |w₁ - 2 ^ 63 - 2 ^ 62 * τ₁| ≤ 1) (e₂ : |w₂ - 2 ^ 63 - 2 ^ 62 * τ₂| ≤ 1)
    (e₀ : |w₀ - 2 ^ 63 - 2 ^ 62 * τ₀| ≤ 1)
    (hq : |q - (6 * w₁ + b * w₂ + c * (2 ^ 64 - w₀)) / 2 ^ 11| ≤ 1) :
    |(q - (6 + b + c) * 2 ^ 52) / 2 ^ 62 - (6 * τ₁ + b * τ₂ - c * τ₀) / 2 ^ 11| ≤
      ((6 + b + c) / 2 ^ 11 + 1) * (1 / 2 ^ 62) := by
  have hX : |6 * w₁ + b * w₂ + c * (2 ^ 64 - w₀) - (6 + b + c) * 2 ^ 63 -
      2 ^ 62 * (6 * τ₁ + b * τ₂ - c * τ₀)| ≤ 6 + b + c := by
    obtain ⟨l₁, u₁⟩ := abs_le.mp e₁
    obtain ⟨l₂, u₂⟩ := abs_le.mp e₂
    obtain ⟨l₀, u₀⟩ := abs_le.mp e₀
    have b1 := mul_le_mul_of_nonneg_left l₂ hb
    have b2 := mul_le_mul_of_nonneg_left u₂ hb
    have c1 := mul_le_mul_of_nonneg_left l₀ hc
    have c2 := mul_le_mul_of_nonneg_left u₀ hc
    rw [abs_le]
    constructor <;> linarith
  have h := abs_scaledQuotient_sub_le (P := 2 ^ 62) (by positivity) (by positivity) hX hq
  rw [mul_div_cancel_left₀ (6 * τ₁ + b * τ₂ - c * τ₀) (by positivity)] at h
  have e : (6 + b + c) * (2 : ℝ) ^ 63 / 2 ^ 11 = (6 + b + c) * 2 ^ 52 := by ring
  rw [e] at h
  exact h

/-- **A number of three words.** For words `W₁`, `W₂`, `W₀ ≤ 2^64` that are `2^63` plus
numbers within one unit of `2^62 τ₁`, `2^62 τ₂`, `2^62 τ₀`, natural weights `b`, `c` and a
natural number `E` with `6 + b + c + E = 4M + 10`: the number
`(6 W₁ + b W₂ + c (2^64 - W₀)) / 2^11 + E 2^52`, minus `(4M+10) 2^52` and over `2^62`, is
within `stageWeight M / 2^62` of `(6 τ₁ + b τ₂ - c τ₀) / 2^11`. By `abs_three_sub_le` and
`abs_natDiv_sub_le`. -/
theorem abs_threeWord_sub_le {W₁ W₂ W₀ b c E M : ℕ} {τ₁ τ₂ τ₀ : ℝ} (h₀ : W₀ ≤ 2 ^ 64)
    (hE : 6 + b + c + E = 4 * M + 10)
    (e₁ : |(W₁ : ℝ) - 2 ^ 63 - 2 ^ 62 * τ₁| ≤ 1) (e₂ : |(W₂ : ℝ) - 2 ^ 63 - 2 ^ 62 * τ₂| ≤ 1)
    (e₀ : |(W₀ : ℝ) - 2 ^ 63 - 2 ^ 62 * τ₀| ≤ 1) :
    |((((6 * W₁ + b * W₂ + c * (2 ^ 64 - W₀)) / 2 ^ 11 + E * 2 ^ 52 : ℕ) : ℤ) -
          (((4 * M + 10) * 2 ^ 52 : ℕ) : ℤ) : ℝ) / 2 ^ 62 -
        (6 * τ₁ + b * τ₂ - c * τ₀) / 2 ^ 11| ≤ stageWeight M * (1 / 2 ^ 62) := by
  have hq := abs_natDiv_sub_le (6 * W₁ + b * W₂ + c * (2 ^ 64 - W₀)) (2 ^ 11)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h₀, Nat.cast_pow] at hq
  have h := abs_three_sub_le (Nat.cast_nonneg b) (Nat.cast_nonneg c) e₁ e₂ e₀ hq
  have hER : (6 : ℝ) + b + c + E = 4 * M + 10 := by exact_mod_cast hE
  have hS : (6 : ℝ) + b + c ≤ 4 * M + 10 := by
    have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg E
    linarith
  have e : ((((6 * W₁ + b * W₂ + c * (2 ^ 64 - W₀)) / 2 ^ 11 + E * 2 ^ 52 : ℕ) : ℤ) -
      (((4 * M + 10) * 2 ^ 52 : ℕ) : ℤ) : ℝ) =
      (((6 * W₁ + b * W₂ + c * (2 ^ 64 - W₀)) / 2 ^ 11 : ℕ) : ℝ) - (6 + (b : ℝ) + c) * 2 ^ 52 := by
    simp only [Int.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    linarith
  rw [e]
  refine h.trans ?_
  rw [stageWeight]
  exact mul_le_mul_of_nonneg_right
    (add_le_add (div_le_div_of_nonneg_right hS (by positivity)) (by norm_num)) (by positivity)

/-- A number of three words is within `(4M+10) 2^52` of `(4M+10) 2^52`, for words below `2^64`
and `6 + b + c + E = 4M + 10`. The three products are at most `6`, `b`, `c` times `2^64`. -/
theorem natAbs_threeWord_sub_le {W₁ W₂ W₀ b c E M : ℕ} (h₁ : W₁ < 2 ^ 64) (h₂ : W₂ < 2 ^ 64)
    (hE : 6 + b + c + E = 4 * M + 10) :
    ((((6 * W₁ + b * W₂ + c * (2 ^ 64 - W₀)) / 2 ^ 11 + E * 2 ^ 52 : ℕ) : ℤ) -
      (((4 * M + 10) * 2 ^ 52 : ℕ) : ℤ)).natAbs ≤ (4 * M + 10) * 2 ^ 52 := by
  have hP : b * W₂ ≤ b * 2 ^ 64 := Nat.mul_le_mul_left b h₂.le
  have hQ : c * (2 ^ 64 - W₀) ≤ c * 2 ^ 64 := Nat.mul_le_mul_left c (Nat.sub_le _ _)
  omega

/-! ### The numbers of the polar component -/

/-- The term of the third word of the first column: for `m = 0` the weight `2m` is zero, and
for `m ≥ 1` the natural number `2m - 1` is the real number `2m - 1`. -/
theorem two_mul_cos_pred (m : ℕ) (β : ℝ) :
    ((2 * m : ℕ) : ℝ) * Real.cos (((2 * m - 1 : ℕ) : ℝ) * β) =
      2 * (m : ℝ) * Real.cos ((2 * (m : ℝ) - 1) * β) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]

/-- **The number of the polar component at a node**, minus its offset `(4M+10) 2^52` and over
`2^62`, is within `stageWeight M / 2^62` of four times the divergence of the radial mode over
`2^11`, for the first column and the later columns, for every `N > 0`, every sound literal and
`m ≤ M`. By `abs_threeWord_sub_le` with the three words of the mode. -/
theorem abs_divergenceCoef_sub_le {N M lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit) (a : ℕ)
    {m : ℕ} (hm : m ≤ M) :
    |((divergenceCoef N M lit a true m : ℤ) - (((4 * M + 10) * 2 ^ 52 : ℕ) : ℤ) : ℝ) / 2 ^ 62 -
        fourDivergence true m (a * Real.pi / (2 * N)) / 2 ^ 11| ≤
        stageWeight M * (1 / 2 ^ 62) ∧
      |((divergenceCoef N M lit a false m : ℤ) - (((4 * M + 10) * 2 ^ 52 : ℕ) : ℤ) : ℝ) /
            2 ^ 62 -
        fourDivergence false m (a * Real.pi / (2 * N)) / 2 ^ 11| ≤
        stageWeight M * (1 / 2 ^ 62) := by
  constructor
  · have hw₁ := (abs_nodeWord_sub_le hN hlit a (2 * m + 1)).1
    have hw₂ := (abs_nodeWord_sub_le hN hlit a (2 * m + 3)).1
    have hw₀ := (abs_nodeWord_sub_le hN hlit a (2 * m - 1)).1
    simp only [Int.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      at hw₁ hw₂
    rw [Int.cast_natCast] at hw₀
    have h := abs_threeWord_sub_le (b := 2 * m + 2) (c := 2 * m) (E := 4 * (M - m) + 2)
      (M := M) (nodeWord_lt N lit a 0 (2 * m - 1)).le (by omega) hw₁ hw₂ hw₀
    have cb : ((2 * m + 2 : ℕ) : ℝ) = 2 * (m : ℝ) + 2 := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [cb, two_mul_cos_pred] at h
    rw [divergenceCoef_true, fourDivergence_true]
    exact h
  · have hw₁ := (abs_nodeWord_sub_le hN hlit a (2 * m + 2)).2
    have hw₂ := (abs_nodeWord_sub_le hN hlit a (2 * m + 4)).2
    have hw₀ := (abs_nodeWord_sub_le hN hlit a (2 * m)).2
    simp only [Int.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hw₁ hw₂ hw₀
    have h := abs_threeWord_sub_le (b := 2 * m + 3) (c := 2 * m + 1) (E := 4 * (M - m))
      (M := M) (nodeWord_lt N lit a 1 (2 * m)).le (by omega) hw₁ hw₂ hw₀
    have cb : ((2 * m + 3 : ℕ) : ℝ) = 2 * (m : ℝ) + 3 := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    have cc : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [cb, cc] at h
    rw [divergenceCoef_false, fourDivergence_false]
    exact h

/-- The number of the polar component at a node is within `(4M+10) 2^52` of its offset, for
every literal and `m ≤ M`. By `natAbs_threeWord_sub_le`: a word is below `2^64`. -/
theorem natAbs_divergenceCoef_sub_le (N lit a : ℕ) (first : Bool) {M m : ℕ} (hm : m ≤ M) :
    ((divergenceCoef N M lit a first m : ℤ) - (((4 * M + 10) * 2 ^ 52 : ℕ) : ℤ)).natAbs ≤
      (4 * M + 10) * 2 ^ 52 := by
  cases first
  · rw [divergenceCoef_false]
    exact natAbs_threeWord_sub_le (nodeWord_lt N lit a 1 (2 * m + 2))
      (nodeWord_lt N lit a 1 (2 * m + 4)) (by omega)
  · rw [divergenceCoef_true]
    exact natAbs_threeWord_sub_le (nodeWord_lt N lit a 0 (2 * m + 1))
      (nodeWord_lt N lit a 0 (2 * m + 3)) (by omega)

/-- Four times the divergence of the radial mode `m` is at most `4m + 10` in absolute value:
the weights are `6`, `2m+3`, `2m+1`, or `6`, `2m+2`, `2m`, and a cosine or a sine is at most
`1`. -/
theorem abs_fourDivergence_le (first : Bool) (m : ℕ) (β : ℝ) :
    |fourDivergence first m β| ≤ 4 * (m : ℝ) + 10 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  cases first
  · rw [fourDivergence_false]
    obtain ⟨l₁, u₁⟩ := abs_le.mp (Real.abs_sin_le_one ((2 * (m : ℝ) + 2) * β))
    obtain ⟨l₂, u₂⟩ := abs_le.mp (Real.abs_sin_le_one ((2 * (m : ℝ) + 4) * β))
    obtain ⟨l₀, u₀⟩ := abs_le.mp (Real.abs_sin_le_one (2 * (m : ℝ) * β))
    have b1 := mul_le_mul_of_nonneg_left l₂ (by linarith : (0 : ℝ) ≤ 2 * (m : ℝ) + 3)
    have b2 := mul_le_mul_of_nonneg_left u₂ (by linarith : (0 : ℝ) ≤ 2 * (m : ℝ) + 3)
    have c1 := mul_le_mul_of_nonneg_left l₀ (by linarith : (0 : ℝ) ≤ 2 * (m : ℝ) + 1)
    have c2 := mul_le_mul_of_nonneg_left u₀ (by linarith : (0 : ℝ) ≤ 2 * (m : ℝ) + 1)
    rw [abs_le]
    constructor <;> linarith
  · rw [fourDivergence_true]
    obtain ⟨l₁, u₁⟩ := abs_le.mp (Real.abs_cos_le_one ((2 * (m : ℝ) + 1) * β))
    obtain ⟨l₂, u₂⟩ := abs_le.mp (Real.abs_cos_le_one ((2 * (m : ℝ) + 3) * β))
    obtain ⟨l₀, u₀⟩ := abs_le.mp (Real.abs_cos_le_one ((2 * (m : ℝ) - 1) * β))
    have b1 := mul_le_mul_of_nonneg_left l₂ (by linarith : (0 : ℝ) ≤ 2 * (m : ℝ) + 2)
    have b2 := mul_le_mul_of_nonneg_left u₂ (by linarith : (0 : ℝ) ≤ 2 * (m : ℝ) + 2)
    have c1 := mul_le_mul_of_nonneg_left l₀ (by linarith : (0 : ℝ) ≤ 2 * (m : ℝ))
    have c2 := mul_le_mul_of_nonneg_left u₀ (by linarith : (0 : ℝ) ≤ 2 * (m : ℝ))
    rw [abs_le]
    constructor <;> linarith

/-! ### The three joint statements -/

/-- **The number of a term of the first stage** is within `stageWeight M / 2^62` of
`stageMode`: for every `N > 0`, every sound literal, every node `a` and `β = π/2` (`last`),
every component `c` and every term `k < stageCount M c`, the number `stageCoef` minus its
offset, over `2^62`, is within `stageWeight M / 2^62` of `stageMode`. By the cases of the
program: `abs_divergenceCoef_sub_le` for the polar component at a node, zero at `β = π/2`,
and `abs_radialCoef_sub_le` for the radial component and the swirl. The hypothesis `c < 3`
is not needed. -/
theorem abs_stageCoef_sub_le {N M lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit) (a : ℕ)
    (last : Bool) {c k : ℕ} (hk : k < stageCount M c) :
    |((stageCoef N M lit a last c k : ℤ) - (stageOffset M last (Nat.beq c 1) : ℤ) : ℝ) /
          2 ^ 62 -
        stageMode N M a last c k| ≤ stageWeight M * (1 / 2 ^ 62) := by
  rw [stageCount_eq] at hk
  rw [stageCoef_eq, stageMode]
  by_cases h1 : c = 1
  · have h2 : ¬c = 2 := by omega
    rw [ite_eq_right h2] at hk
    rw [ite_eq_right h2, ite_eq_left h1, ite_eq_left h1, Nat.beq_eq.mpr h1, stageOffset_true]
    cases last
    · rw [Bool.cond_false, ite_eq_right (by decide : ¬false = true)]
      by_cases hkM : k < M
      · rw [ite_eq_left hkM, ite_eq_left hkM]
        exact (abs_divergenceCoef_sub_le hN hlit a hkM.le).2
      · rw [ite_eq_right hkM, ite_eq_right hkM]
        exact (abs_divergenceCoef_sub_le hN hlit a (by omega : k - M ≤ M)).1
    · rw [Bool.cond_true, ite_eq_left (rfl : true = true), sub_self, zero_div, sub_zero,
        abs_zero]
      exact stageWeight_mul_nonneg M
  · rw [ite_eq_right h1, ite_eq_right h1,
      Bool.eq_false_iff.mpr (fun h ↦ h1 (Nat.beq_eq.mp h))]
    by_cases h2 : c = 2
    · rw [ite_eq_left h2] at hk
      rw [ite_eq_left h2, ite_eq_left (Or.inl h2 : c = 2 ∨ k < M)]
      exact (abs_radialCoef_sub_le hN hlit a last hk.le).2
    · rw [ite_eq_right h2] at hk
      rw [ite_eq_right h2]
      by_cases hkM : k < M
      · rw [ite_eq_left hkM, ite_eq_left (Or.inr hkM : c = 2 ∨ k < M)]
        exact (abs_radialCoef_sub_le hN hlit a last hkM.le).2
      · rw [ite_eq_right hkM, ite_eq_right (not_or.mpr ⟨h2, hkM⟩)]
        exact (abs_radialCoef_sub_le hN hlit a last (by omega : k - M ≤ M)).1

/-- **The numbers `stageMode` are at most `stageWeight M`** in absolute value, for every `N`,
`M`, every node `a` and `β = π/2`, every component `c` and every term `k < stageCount M c`.
By `abs_fourDivergence_le` for the polar component and `abs_radialMode_le` for the radial
component and the swirl. -/
theorem abs_stageMode_le (N M a : ℕ) (last : Bool) {c k : ℕ} (hk : k < stageCount M c) :
    |stageMode N M a last c k| ≤ stageWeight M := by
  rw [stageCount_eq] at hk
  rw [stageMode]
  by_cases h1 : c = 1
  · have h2 : ¬c = 2 := by omega
    rw [ite_eq_right h2] at hk
    rw [ite_eq_left h1]
    cases last
    · rw [ite_eq_right (by decide : ¬false = true)]
      by_cases hkM : k < M
      · rw [ite_eq_left hkM]
        have hR : (k : ℝ) ≤ M := by exact_mod_cast hkM.le
        exact abs_div_pow_eleven_le ((abs_fourDivergence_le false k _).trans (by linarith))
      · rw [ite_eq_right hkM]
        have hR : ((k - M : ℕ) : ℝ) ≤ M := by exact_mod_cast (by omega : k - M ≤ M)
        exact abs_div_pow_eleven_le
          ((abs_fourDivergence_le true (k - M) _).trans (by linarith))
    · rw [ite_eq_left (rfl : true = true), abs_zero]
      exact (by norm_num : (0 : ℝ) ≤ 2).trans (two_le_stageWeight M)
  · rw [ite_eq_right h1]
    by_cases h2 : c = 2
    · rw [ite_eq_left h2] at hk
      rw [ite_eq_left (Or.inl h2 : c = 2 ∨ k < M)]
      exact (abs_radialMode_le N M a last hk.le).2
    · rw [ite_eq_right h2] at hk
      by_cases hkM : k < M
      · rw [ite_eq_left (Or.inr hkM : c = 2 ∨ k < M)]
        exact (abs_radialMode_le N M a last hkM.le).2
      · rw [ite_eq_right (not_or.mpr ⟨h2, hkM⟩)]
        exact (abs_radialMode_le N M a last (by omega : k - M ≤ M)).1

/-- **One bound for the offset-free numbers**, for the fit of the first stage: for every
literal, every node `a` and `β = π/2`, every component `c` and every term
`k < stageCount M c`, the number `stageCoef` minus its offset is at most `(4M+10) 2^52` in
absolute value. By `natAbs_divergenceCoef_sub_le` and `natAbs_radialCoef_sub_le`. -/
theorem natAbs_stageCoef_sub_le {N M lit : ℕ} (a : ℕ) (last : Bool) {c k : ℕ}
    (hk : k < stageCount M c) :
    ((stageCoef N M lit a last c k : ℤ) - (stageOffset M last (Nat.beq c 1) : ℤ)).natAbs ≤
      (4 * M + 10) * 2 ^ 52 := by
  rw [stageCount_eq] at hk
  rw [stageCoef_eq]
  by_cases h1 : c = 1
  · have h2 : ¬c = 2 := by omega
    rw [ite_eq_right h2] at hk
    rw [ite_eq_right h2, ite_eq_left h1, Nat.beq_eq.mpr h1, stageOffset_true]
    cases last
    · rw [Bool.cond_false]
      by_cases hkM : k < M
      · rw [ite_eq_left hkM]
        exact natAbs_divergenceCoef_sub_le N lit a false hkM.le
      · rw [ite_eq_right hkM]
        exact natAbs_divergenceCoef_sub_le N lit a true (by omega : k - M ≤ M)
    · rw [Bool.cond_true]
      omega
  · rw [ite_eq_right h1, Bool.eq_false_iff.mpr (fun h ↦ h1 (Nat.beq_eq.mp h))]
    by_cases h2 : c = 2
    · rw [ite_eq_left h2] at hk
      rw [ite_eq_left h2]
      exact natAbs_radialCoef_sub_le N lit a last false hk.le
    · rw [ite_eq_right h2] at hk
      rw [ite_eq_right h2]
      by_cases hkM : k < M
      · rw [ite_eq_left hkM]
        exact natAbs_radialCoef_sub_le N lit a last false hkM.le
      · rw [ite_eq_right hkM]
        exact natAbs_radialCoef_sub_le N lit a last true (by omega : k - M ≤ M)

end NavierStokes.Nonuniqueness.Exact.OddFields
