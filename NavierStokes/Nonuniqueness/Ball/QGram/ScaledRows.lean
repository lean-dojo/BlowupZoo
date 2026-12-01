/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.TableFieldError

/-!
# Rows scaled by a power of two

`rdivSym s c` is `c / 2 ^ s` rounded to the nearest integer with ties away from zero, so it
commutes with the negation (`rdivSym_neg`) and keeps the symmetries of two-sided rows
(`isTwoSided_rdivSym`); it is within `1/2` of `c / 2 ^ s` (`abs_rdivSym_sub_le`).
`zRoundSym W n s x` rounds every slot of a packed signed row in this way with a constant number
of operations on the packed row (the rounding half up `zRound` of the row less its sign
indicators `zNegSlots`, `zRoundSym_zPack`), and the trigonometric sum of the rounded row is
within `(2K + 1) / 2` units of the sum of the row over `2 ^ s` (`abs_trigSum_rdivSym_sub_le`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open Real Finset CAS.Numerics

/-- `c / 2 ^ s` rounded to the nearest integer, ties away from zero. -/
def rdivSym (s : ℕ) (c : ℤ) : ℤ :=
  if c < 0 then -((-c + 2 ^ (s - 1)) / 2 ^ s) else (c + 2 ^ (s - 1)) / 2 ^ s

/-- Symmetric rounding of zero by a positive bit shift is exact. -/
theorem rdivSym_zero {s : ℕ} (hs : 1 ≤ s) : rdivSym s 0 = 0 := by
  unfold rdivSym
  simp only [lt_irrefl, ↓reduceIte, zero_add]
  have h1 : (0 : ℤ) ≤ 2 ^ (s - 1) := by positivity
  have h2 : (2 : ℤ) ^ (s - 1) < 2 ^ s := pow_lt_pow_right₀ (by norm_num) (by omega)
  exact Int.ediv_eq_zero_of_lt h1 h2

/-- Rounding with ties away from zero commutes with negation for a positive shift. This preserves
antisymmetry of sine coefficient rows. -/
theorem rdivSym_neg {s : ℕ} (hs : 1 ≤ s) (c : ℤ) : rdivSym s (-c) = -rdivSym s c := by
  rcases lt_trichotomy c 0 with h | h | h
  · unfold rdivSym
    simp only [show ¬(-c < 0) by omega, h, ↓reduceIte, neg_neg]
  · subst h
    rw [neg_zero, rdivSym_zero hs, neg_zero]
  · unfold rdivSym
    simp only [show -c < 0 by omega, show ¬(c < 0) by omega, ↓reduceIte, neg_neg]

/-- Symmetric rounding differs from division by `2^s` by at most half an integer, including at ties
and for negative inputs. -/
theorem abs_rdivSym_sub_le {s : ℕ} (hs : 1 ≤ s) (c : ℤ) :
    |(rdivSym s c : ℝ) - c / 2 ^ s| ≤ 1 / 2 := by
  have h2 : (0 : ℤ) < 2 ^ s := by positivity
  have hh : (2 : ℤ) ^ s = 2 * 2 ^ (s - 1) := by
    rw [← pow_succ']; congr 1; omega
  have key : ∀ d : ℤ, 0 ≤ d → |(((d + 2 ^ (s - 1)) / 2 ^ s : ℤ) : ℝ) - d / 2 ^ s| ≤ 1 / 2 := by
    intro d _
    have hdiv := Int.mul_ediv_add_emod (d + 2 ^ (s - 1)) (2 ^ s)
    have hm0 := Int.emod_nonneg (d + 2 ^ (s - 1)) h2.ne'
    have hm1 := Int.emod_lt_of_pos (d + 2 ^ (s - 1)) h2
    set Q := (d + 2 ^ (s - 1)) / 2 ^ s
    set M := (d + 2 ^ (s - 1)) % 2 ^ s
    have hR : (2 : ℝ) ^ s = ((2 ^ s : ℤ) : ℝ) := by push_cast; ring
    have hpos : (0 : ℝ) < 2 ^ s := by positivity
    have e : (Q : ℝ) - d / 2 ^ s = ((2 ^ (s - 1) : ℤ) - M : ℝ) / 2 ^ s := by
      rw [eq_div_iff hpos.ne', sub_mul, div_mul_cancel₀ _ hpos.ne']
      have : ((2 ^ s : ℤ) : ℝ) * Q + M = d + 2 ^ (s - 1) := by exact_mod_cast hdiv
      push_cast at this ⊢
      linarith
    rw [e, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    have hM0 : (0 : ℝ) ≤ M := by exact_mod_cast hm0
    have hM1 : (M : ℝ) < 2 ^ s := by exact_mod_cast hm1
    have hhR : (2 : ℝ) ^ s = 2 * 2 ^ (s - 1) := by exact_mod_cast hh
    rw [abs_le]
    push_cast
    constructor <;> nlinarith
  unfold rdivSym
  split_ifs with hc
  · have := key (-c) (by omega)
    push_cast at this ⊢
    rw [show -(((-c + 2 ^ (s - 1)) / 2 ^ s : ℤ) : ℝ) - (c : ℝ) / 2 ^ s =
      -((((-c + 2 ^ (s - 1)) / 2 ^ s : ℤ) : ℝ) - (-c : ℝ) / 2 ^ s) by ring, abs_neg]
    exact_mod_cast this
  · exact key c (by omega)

/-- The magnitude after symmetric rounding is bounded by the scaled input magnitude plus half a
unit. -/
theorem abs_rdivSym_le {s : ℕ} (hs : 1 ≤ s) (c : ℤ) :
    |(rdivSym s c : ℝ)| ≤ |(c : ℝ)| / 2 ^ s + 1 / 2 := by
  have h := abs_rdivSym_sub_le hs c
  have h2 := abs_sub_abs_le_abs_sub (rdivSym s c : ℝ) ((c : ℝ) / 2 ^ s)
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ s)] at h2
  linarith

/-- The rounded slots of a row that fits stay in the slots. -/
theorem zFits_rdivSym {W n s : ℕ} (hW : 2 ≤ W) (hs : 1 ≤ s) {c : ℕ → ℤ} (h : ZFits W n c) :
    ZFits W n fun q ↦ rdivSym s (c q) := by
  intro q hq
  have h1 := abs_rdivSym_le hs (c q)
  have hc : |(c q : ℝ)| ≤ 2 ^ (W - 1) := by
    have := h q hq
    rw [abs_le]
    constructor
    · exact_mod_cast this.1
    · exact_mod_cast this.2.le
  have hs2 : (2 : ℝ) ≤ 2 ^ s := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) hs
  have hW2 : (2 : ℝ) ≤ 2 ^ (W - 1) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (W - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : |(c q : ℝ)| / 2 ^ s ≤ 2 ^ (W - 1) / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg (c q : ℝ)]
  have h4 : |(rdivSym s (c q) : ℝ)| < 2 ^ (W - 1) := by linarith
  rw [abs_lt] at h4
  constructor
  · exact_mod_cast h4.1.le
  · exact_mod_cast h4.2

/-- The packed row of the sign indicators `[c_q < 0]` of a signed row, from the top bits of the
biased slots. -/
def zNegSlots (W n : ℕ) (x : ℤ) : ℤ :=
  let y := Int.toNat (Int.add x (zBias W n))
  Int.sub (Int.ofNat (constSlots W n 1)) (Int.ofNat (Nat.shiftRight
    (Nat.sub y (Nat.land y (constSlots W n (Nat.sub (Nat.pow 2 (Nat.sub W 1)) 1)))) (Nat.sub W 1)))

/-- The packed signed row of the slots of `x` rounded from `2 ^ s`, ties away from zero: the
rounding half up of `x` less its sign indicators. -/
def zRoundSym (W n s : ℕ) (x : ℤ) : ℤ := zRound W n s (Int.sub x (zNegSlots W n x))

/-- For a signed row fitting slots of width at least two, the packed sign extraction returns one
exactly at negative coefficient positions and zero elsewhere. -/
theorem zNegSlots_zPack {W n : ℕ} (hW : 2 ≤ W) {c : ℕ → ℤ} (h : ZFits W n c) :
    zNegSlots W n (zPack W n c) = zPack W n fun q ↦ if c q < 0 then 1 else 0 := by
  have hW0 : 0 < W := by omega
  set Y : ℕ → ℕ := fun q ↦ (c q + 2 ^ (W - 1)).toNat with hY
  have hY0 : ∀ q < n, 0 ≤ c q + 2 ^ (W - 1) := fun q hq ↦ by linarith [(h q hq).1]
  have hpowW : (2 : ℤ) ^ W = 2 * 2 ^ (W - 1) := by rw [← pow_succ']; congr 1; omega
  have hYlt : ∀ q < n, Y q < 2 ^ W := fun q hq ↦ by
    have : ((Y q : ℕ) : ℤ) < 2 ^ W := by
      rw [hY]; simp only; rw [Int.toNat_of_nonneg (hY0 q hq)]; linarith [(h q hq).2]
    exact_mod_cast this
  have hy : Int.toNat (Int.add (zPack W n c) (zBias W n)) = packSlots W n Y :=
    zPack_biased_toNat hW0 h
  have hmask : constSlots W n (Nat.sub (Nat.pow 2 (Nat.sub W 1)) 1) =
      packSlots W n fun _ ↦ 2 ^ (W - 1) - 1 := constSlots_eq hW0 n _
  have hm1 : ∀ q < n, 2 ^ (W - 1) - 1 < 2 ^ W := fun q _ ↦ by
    have : 2 ^ (W - 1) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 := Nat.one_le_two_pow (n := W - 1)
    omega
  have hland : Nat.land (packSlots W n Y) (packSlots W n fun _ ↦ 2 ^ (W - 1) - 1) =
      packSlots W n fun q ↦ Y q % 2 ^ (W - 1) := by
    rw [land_packSlots hYlt hm1]
    congr 1; funext q
    exact Nat.and_two_pow_sub_one_eq_mod (Y q) (W - 1)
  have hsplit : packSlots W n Y = packSlots W n (fun q ↦ 2 ^ (W - 1) * (Y q / 2 ^ (W - 1))) +
      packSlots W n (fun q ↦ Y q % 2 ^ (W - 1)) := by
    rw [packSlots_add]; congr 1; funext q; exact (Nat.div_add_mod (Y q) (2 ^ (W - 1))).symm
  have hsub : Nat.sub (packSlots W n Y) (packSlots W n fun q ↦ Y q % 2 ^ (W - 1)) =
      2 ^ (W - 1) * packSlots W n (fun q ↦ Y q / 2 ^ (W - 1)) := by
    rw [mul_packSlots]
    change packSlots W n Y - _ = _
    omega
  have hshr : Nat.shiftRight (2 ^ (W - 1) * packSlots W n (fun q ↦ Y q / 2 ^ (W - 1)))
      (Nat.sub W 1) = packSlots W n (fun q ↦ Y q / 2 ^ (W - 1)) := by
    change _ >>> (W - 1) = _
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (by positivity)]
  have hbit : ∀ q < n, ((Y q / 2 ^ (W - 1) : ℕ) : ℤ) = if c q < 0 then 0 else 1 := by
    intro q hq
    have hY' : ((Y q : ℕ) : ℤ) = c q + 2 ^ (W - 1) := by
      rw [hY]; simp only; rw [Int.toNat_of_nonneg (hY0 q hq)]
    have hp : (0 : ℤ) < 2 ^ (W - 1) := by positivity
    push_cast
    rw [hY']
    split_ifs with hc
    · exact Int.ediv_eq_zero_of_lt (hY0 q hq) (by linarith)
    · rw [show c q + 2 ^ (W - 1) = c q + 1 * 2 ^ (W - 1) by ring,
        Int.add_mul_ediv_right _ _ hp.ne', Int.ediv_eq_zero_of_lt (by omega) (by
          linarith [(h q hq).2, hpowW])]
      ring
  unfold zNegSlots
  simp only
  rw [hy, hmask, hland, hsub, hshr]
  simp only [Int.ofNat_eq_natCast, Int.Internal.Linear.sub_fold]
  rw [constSlots_eq hW0, packSlots_eq_sum, packSlots_eq_sum, zPack]
  push_cast
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun q hq ↦ ?_
  have := hbit q (mem_range.mp hq)
  push_cast at this
  rw [this]
  split_ifs <;> ring

/-- `rdivSym` is the rounding half up of `c` less its sign indicator. -/
theorem rdivSym_eq_shift {s : ℕ} (hs : 1 ≤ s) (c : ℤ) :
    rdivSym s c = (c - (if c < 0 then 1 else 0) + 2 ^ (s - 1)) / 2 ^ s := by
  have hh : (2 : ℤ) ^ s = 2 * 2 ^ (s - 1) := by rw [← pow_succ']; congr 1; omega
  have hp : (0 : ℤ) < 2 ^ s := by positivity
  unfold rdivSym
  split_ifs with hc
  · -- `⌊(c - 1 + h) / m⌋ = -⌊(-c + h) / m⌋` with `m = 2 h`
    have hdiv := Int.mul_ediv_add_emod (-c + 2 ^ (s - 1)) (2 ^ s)
    have hm0 := Int.emod_nonneg (-c + 2 ^ (s - 1)) hp.ne'
    have hm1 := Int.emod_lt_of_pos (-c + 2 ^ (s - 1)) hp
    set k := (-c + 2 ^ (s - 1)) / 2 ^ s
    set r := (-c + 2 ^ (s - 1)) % 2 ^ s
    have e : c - 1 + 2 ^ (s - 1) = (2 ^ s - 1 - r) + -k * 2 ^ s := by linarith
    rw [e, Int.add_mul_ediv_right _ _ hp.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    ring
  · simp

/-- The packed symmetric-rounding operation acts coefficient by coefficient when the input leaves
two guard bits and the shift fits within the slot. Subtracting the negative-slot indicators
changes half-up ties to ties away from zero. -/
theorem zRoundSym_zPack {W n s : ℕ} (hs : 1 ≤ s) (hsW : s + 2 ≤ W) {c : ℕ → ℤ}
    (h : ∀ q < n, |c q| < 2 ^ (W - 2)) :
    zRoundSym W n s (zPack W n c) = zPack W n fun q ↦ rdivSym s (c q) := by
  have hW2 : (2 : ℤ) ^ (W - 1) = 2 * 2 ^ (W - 2) := by rw [← pow_succ']; congr 1; omega
  have hsW' : (2 : ℤ) ^ (s - 1) ≤ 2 ^ (W - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hfit : ZFits W n c := fun q hq ↦ by
    have := abs_lt.mp (h q hq)
    constructor <;> nlinarith [pow_pos (by norm_num : (0 : ℤ) < 2) (W - 2)]
  unfold zRoundSym
  rw [zNegSlots_zPack (by omega) hfit, Int.Internal.Linear.sub_fold, zPack_sub,
    zRound_zPack (by omega)]
  · exact zPack_congr fun q _ ↦ (rdivSym_eq_shift hs (c q)).symm
  · intro q hq
    have := abs_lt.mp (h q hq)
    constructor
    · split_ifs <;> nlinarith [pow_pos (by norm_num : (0 : ℤ) < 2) (W - 2)]
    · split_ifs <;> nlinarith [pow_pos (by norm_num : (0 : ℤ) < 2) (W - 2),
        pow_pos (by norm_num : (0 : ℤ) < 2) (s - 1)]

/-- **Rounding keeps two-sidedness.** -/
theorem isTwoSided_rdivSym {K : ℕ} {isSin : Bool} {s : ℕ} (hs : 1 ≤ s) {c : ℕ → ℤ}
    (h : IsTwoSided K isSin fun q ↦ (c q : ℝ)) :
    IsTwoSided K isSin fun q ↦ (rdivSym s (c q) : ℝ) := by
  intro q hq
  have h1 := h q hq
  simp only at h1 ⊢
  cases isSin
  · simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    have : c (2 * K - q) = c q := by exact_mod_cast h1
    rw [this]
  · simp only [↓reduceIte] at h1 ⊢
    have : c (2 * K - q) = -c q := by exact_mod_cast h1
    rw [this, rdivSym_neg hs]
    push_cast
    ring

/-- **The trigonometric sum of a rounded row.** -/
theorem abs_trigSum_rdivSym_sub_le (K : ℕ) {s : ℕ} (hs : 1 ≤ s) (m : ℕ) (c : ℕ → ℤ)
    (isSin : Bool) (θ : ℝ) :
    |trigSum K (fun q ↦ (rdivSym s (c q) : ℝ) / 2 ^ m) isSin θ -
        trigSum K (fun q ↦ (c q : ℝ) / 2 ^ m) isSin θ / 2 ^ s| ≤ (2 * K + 1) / 2 / 2 ^ m := by
  have e : trigSum K (fun q ↦ (rdivSym s (c q) : ℝ) / 2 ^ m) isSin θ -
      trigSum K (fun q ↦ (c q : ℝ) / 2 ^ m) isSin θ / 2 ^ s =
      trigSum K (fun q ↦ ((rdivSym s (c q) : ℝ) - (c q : ℝ) / 2 ^ s) / 2 ^ m) isSin θ := by
    unfold trigSum
    rw [sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun q _ ↦ ?_
    ring
  rw [e]
  refine (abs_trigSum_le_sum_abs _ _ _ _).trans ?_
  have hpt : ∀ q ∈ range (2 * K + 1),
      |((rdivSym s (c q) : ℝ) - (c q : ℝ) / 2 ^ s) / 2 ^ m| ≤ 1 / 2 / 2 ^ m := by
    intro q _
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ m)]
    exact div_le_div_of_nonneg_right (abs_rdivSym_sub_le hs (c q)) (by positivity)
  refine (sum_le_sum hpt).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

end NavierStokes.Nonuniqueness.Ball
