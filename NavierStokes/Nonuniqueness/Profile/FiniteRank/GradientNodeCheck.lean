/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.MatrixPositivity
public import CAS.Numerics.PackedSlots

/-!
# The operator-norm test at a node

At a node the gradient matrix of a field is assembled from ten factor values and the word of
`cos θ`: with `y_v` the factor values and `c` the word,
`H = [[y₀, y₃ - y₄, -y₅], [y₁, y₆ + y₇, -⌊c y₈ / 2^62⌋], [y₂, y₉, -(y₀ + y₆ + y₇)]]`
(the last entry from the vanishing trace). `gradientNodeCheck` reads the factor values as
natural numbers with offset `2^112` and the word with offset `2^63`, forms the entries with
offset `2^114` (`gradientNodeEntry`) and the entries of `μ I - Hᵀ H` with offset `2^232`
(`gradientGramEntry`), and runs Sylvester's test on the latter. A passing test gives
`|H v|² ≤ μ |v|²` for every `v` (`sum_sq_gradientNodeMatrix_le`). All operations are natural
subtractions that never truncate, by the a priori bounds of the offset numbers; constants come
first in every sum and product, so that the kernel never unfolds an operation on a symbolic
argument through a large numeral.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank

open CAS.Numerics Finset

/-! ### The program -/

/-- The quotient `⌊(c y₈ + 2^176) / 2^62⌋` of the entry `(1, 2)`, `c = C - 2^63`,
`y₈ = Y 8 - 2^112`. -/
def gradientNodeQuot (Y : ℕ → ℕ) (C : ℕ) : ℕ :=
  Nat.shiftRight (Nat.sub (Nat.add (3 * (2 ^ 63 * 2 ^ 112)) (Nat.mul C (Y 8)))
    (Nat.add (Nat.mul (2 ^ 112) C) (Nat.mul (2 ^ 63) (Y 8)))) 62

/-- The biased entry `(i, k)` (offset `2^114`) of the scaled gradient matrix from the factor
values `Y v` (offset `2^112`) and the biased word `C` (offset `2^63`) of `cos θ`. -/
def gradientNodeEntry (Y : ℕ → ℕ) (C i k : ℕ) : ℕ :=
  cond (Nat.beq i 0)
    (cond (Nat.beq k 0) (Nat.add (2 ^ 114 - 2 ^ 112) (Y 0))
      (cond (Nat.beq k 1) (Nat.sub (Nat.add (2 ^ 114) (Y 3)) (Y 4))
        (Nat.sub (2 ^ 114 + 2 ^ 112) (Y 5))))
  (cond (Nat.beq i 1)
    (cond (Nat.beq k 0) (Nat.add (2 ^ 114 - 2 ^ 112) (Y 1))
      (cond (Nat.beq k 1) (Nat.add (2 ^ 114 - 2 ^ 113) (Nat.add (Y 6) (Y 7)))
        (Nat.sub (2 ^ 115) (gradientNodeQuot Y C))))
    (cond (Nat.beq k 0) (Nat.add (2 ^ 114 - 2 ^ 112) (Y 2))
      (cond (Nat.beq k 1) (Nat.add (2 ^ 114 - 2 ^ 112) (Y 9))
        (Nat.sub (2 ^ 114 + 3 * 2 ^ 112) (Nat.add (Nat.add (Y 0) (Y 6)) (Y 7))))))

/-- `16 B² + δ - ∑ (e_i - B)(f_i - B)` with natural operations: the entry of `δ - ∑ h h'` with
offset `16 B²` for entries `e = h + B`, `f = h' + B`. -/
def offsetGram (B δ e0 e1 e2 f0 f1 f2 : ℕ) : ℕ :=
  Nat.sub (Nat.add (Nat.add (16 * (B * B)) δ) (Nat.mul B (Nat.add (Nat.add (Nat.add e0 f0)
      (Nat.add e1 f1)) (Nat.add e2 f2))))
    (Nat.add (3 * (B * B)) (Nat.add (Nat.add (Nat.mul e0 f0) (Nat.mul e1 f1)) (Nat.mul e2 f2)))

/-- The biased entry `(k, l)` (offset `2^232`) of `μ I - Hᵀ H` from the biased entries `E`. -/
def gradientGramEntry (E : ℕ → ℕ → ℕ) (μ k l : ℕ) : ℕ :=
  offsetGram (2 ^ 114) (cond (Nat.beq k l) μ 0) (E 0 k) (E 1 k) (E 2 k) (E 0 l) (E 1 l) (E 2 l)

/-- Sylvester's test of `μ I - Hᵀ H` at a node. -/
def gradientNodeCheck (Y : ℕ → ℕ) (C μ : ℕ) : Bool :=
  sylvester3SlotCheck (16 * (2 ^ 114 * 2 ^ 114))
    (gradientGramEntry (gradientNodeEntry Y C) μ 0 0)
    (gradientGramEntry (gradientNodeEntry Y C) μ 0 1)
    (gradientGramEntry (gradientNodeEntry Y C) μ 0 2)
    (gradientGramEntry (gradientNodeEntry Y C) μ 1 1)
    (gradientGramEntry (gradientNodeEntry Y C) μ 1 2)
    (gradientGramEntry (gradientNodeEntry Y C) μ 2 2)

/-- The signed factor value `Y v - 2^112`. -/
def gradientNodeValue (Y : ℕ → ℕ) (v : ℕ) : ℤ := (Y v : ℤ) - 2 ^ 112

/-- The signed scaled gradient matrix at a node. -/
def gradientNodeMatrix (Y : ℕ → ℕ) (C : ℕ) (i k : Fin 3) : ℤ :=
  (gradientNodeEntry Y C i k : ℤ) - 2 ^ 114

/-! ### Offset arithmetic with abstract offsets -/

/-- The floor quotient by a positive number brackets the dividend. -/
theorem mul_div_le_and_lt (Q B : ℕ) (hB : 0 < B) :
    (B : ℤ) * (Q / B : ℕ) ≤ Q ∧ (Q : ℤ) < B * ((Q / B : ℕ) + 1) := by
  have h1 : B * (Q / B) ≤ Q := Nat.mul_div_le Q B
  have h2 := Nat.lt_mul_div_succ Q hB
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- The offset product: with `c = C - B₀`, `y = Y - B₁`, `C ≤ 2 B₀`, `Y ≤ 2 B₁`, the number
`3 B₀ B₁ + C Y - (B₁ C + B₀ Y)` is `c y + 2 B₀ B₁`. -/
theorem cast_offsetProduct {C Y B₀ B₁ : ℕ} (hC : C ≤ 2 * B₀) (hY : Y ≤ 2 * B₁) :
    ((Nat.sub (Nat.add (3 * (B₀ * B₁)) (Nat.mul C Y)) (Nat.add (Nat.mul B₁ C) (Nat.mul B₀ Y)) : ℕ)
      : ℤ) = ((C : ℤ) - B₀) * ((Y : ℤ) - B₁) + 2 * (B₀ * B₁) := by
  have hle : Nat.add (Nat.mul B₁ C) (Nat.mul B₀ Y) ≤ Nat.add (3 * (B₀ * B₁)) (Nat.mul C Y) := by
    simp only [Nat.add_eq, Nat.mul_eq]
    nlinarith [Nat.zero_le C, Nat.zero_le Y]
  rw [Nat.sub_eq, Nat.cast_sub hle]
  simp only [Nat.add_eq, Nat.mul_eq]
  push_cast
  ring

/-- A natural word between zero and twice its bias decodes to an integer of magnitude at most the
bias. -/
theorem abs_offset_le {C B : ℕ} (hC : C ≤ 2 * B) : |(C : ℤ) - B| ≤ B := by
  have h0 : (0 : ℤ) ≤ C := Nat.cast_nonneg C
  have h1 : (C : ℤ) ≤ 2 * B := by exact_mod_cast hC
  rw [abs_le]; constructor <;> linarith

/-- Two words bounded by twice their respective biases have a decoded product bounded by the product
of those biases. -/
theorem abs_offsetProduct_le {C Y B₀ B₁ : ℕ} (hC : C ≤ 2 * B₀) (hY : Y ≤ 2 * B₁) :
    |((C : ℤ) - B₀) * ((Y : ℤ) - B₁)| ≤ B₀ * B₁ := by
  rw [abs_mul]
  exact mul_le_mul (abs_offset_le hC) (abs_offset_le hY) (abs_nonneg _) (by positivity)

/-- The Gram entry with offsets is `δ - ∑ h h' + 16 B²` when `|∑ h h'| ≤ 16 B²`. -/
theorem cast_offsetGram {e0 e1 e2 f0 f1 f2 B δ : ℕ}
    (hs : |((e0 : ℤ) - B) * ((f0 : ℤ) - B) + ((e1 : ℤ) - B) * ((f1 : ℤ) - B) +
      ((e2 : ℤ) - B) * ((f2 : ℤ) - B)| ≤ 16 * (B * B)) :
    (offsetGram B δ e0 e1 e2 f0 f1 f2 : ℤ) =
      (δ : ℤ) - (((e0 : ℤ) - B) * ((f0 : ℤ) - B) + ((e1 : ℤ) - B) * ((f1 : ℤ) - B) +
        ((e2 : ℤ) - B) * ((f2 : ℤ) - B)) + 16 * (B * B) := by
  unfold offsetGram
  have key : ((Nat.add (3 * (B * B)) (Nat.add (Nat.add (Nat.mul e0 f0) (Nat.mul e1 f1))
      (Nat.mul e2 f2)) : ℕ) : ℤ) = ((e0 : ℤ) - B) * ((f0 : ℤ) - B) +
      ((e1 : ℤ) - B) * ((f1 : ℤ) - B) + ((e2 : ℤ) - B) * ((f2 : ℤ) - B) +
        B * ((e0 + f0 + e1 + f1 + e2 + f2 : ℕ) : ℤ) := by
    simp only [Nat.add_eq, Nat.mul_eq]; push_cast; ring
  have key2 : ((Nat.add (Nat.add (16 * (B * B)) δ) (Nat.mul B (Nat.add (Nat.add (Nat.add e0 f0)
      (Nat.add e1 f1)) (Nat.add e2 f2))) : ℕ) : ℤ) =
      (δ : ℤ) + 16 * (B * B) + B * ((e0 + f0 + e1 + f1 + e2 + f2 : ℕ) : ℤ) := by
    simp only [Nat.add_eq, Nat.mul_eq]; push_cast; ring
  have hle : Nat.add (3 * (B * B)) (Nat.add (Nat.add (Nat.mul e0 f0) (Nat.mul e1 f1))
      (Nat.mul e2 f2)) ≤ Nat.add (Nat.add (16 * (B * B)) δ) (Nat.mul B (Nat.add (Nat.add
        (Nat.add e0 f0) (Nat.add e1 f1)) (Nat.add e2 f2))) := by
    have h := (abs_le.mp hs).2
    zify
    rw [key, key2]
    nlinarith [(Nat.cast_nonneg δ : (0 : ℤ) ≤ δ)]
  rw [Nat.sub_eq, Nat.cast_sub hle, key, key2]
  ring

/-! ### The entries -/

section Entries

variable {Y : ℕ → ℕ} {C : ℕ}

/-- The quotient program is the floor of the cosine-times-factor numerator with its `2^176` offset,
divided by `2^62`. -/
theorem gradientNodeQuot_spec (hY : Y 8 < 2 ^ 113) (hC : C < 2 ^ 64) :
    (2 : ℤ) ^ 62 * gradientNodeQuot Y C ≤ ((C : ℤ) - 2 ^ 63) * ((Y 8 : ℤ) - 2 ^ 112) + 2 ^ 176 ∧
      ((C : ℤ) - 2 ^ 63) * ((Y 8 : ℤ) - 2 ^ 112) + 2 ^ 176 <
        (2 : ℤ) ^ 62 * (gradientNodeQuot Y C + 1) := by
  have hC' : C ≤ 2 * 2 ^ 63 := by omega
  have hY' : Y 8 ≤ 2 * 2 ^ 112 := by omega
  have hQ := cast_offsetProduct hC' hY'
  have hq : gradientNodeQuot Y C = (Nat.sub (Nat.add (3 * (2 ^ 63 * 2 ^ 112)) (Nat.mul C (Y 8)))
      (Nat.add (Nat.mul (2 ^ 112) C) (Nat.mul (2 ^ 63) (Y 8)))) / 2 ^ 62 := by
    rw [gradientNodeQuot, show ∀ x : ℕ, Nat.shiftRight x 62 = x >>> 62 from fun _ ↦ rfl,
      Nat.shiftRight_eq_div_pow]
  have hb := mul_div_le_and_lt (Nat.sub (Nat.add (3 * (2 ^ 63 * 2 ^ 112)) (Nat.mul C (Y 8)))
      (Nat.add (Nat.mul (2 ^ 112) C) (Nat.mul (2 ^ 63) (Y 8)))) (2 ^ 62) (by positivity)
  rw [hQ, ← hq] at hb
  have e : (2 : ℤ) * (((2 ^ 63 : ℕ) : ℤ) * ((2 ^ 112 : ℕ) : ℤ)) = 2 ^ 176 := by norm_num
  have e2 : (((2 ^ 63 : ℕ) : ℤ)) = 2 ^ 63 := by norm_num
  have e3 : (((2 ^ 112 : ℕ) : ℤ)) = 2 ^ 112 := by norm_num
  have e4 : (((2 ^ 62 : ℕ) : ℤ)) = 2 ^ 62 := by norm_num
  rw [e, e2, e3, e4] at hb
  exact hb

/-- The cast of a constant offset difference. -/
private theorem cast_pow_sub_pow {a b : ℕ} (h : b ≤ a) :
    (((2 : ℕ) ^ a - 2 ^ b : ℕ) : ℤ) = 2 ^ a - 2 ^ b := by
  rw [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) h)]
  push_cast
  ring

/-- The decoded `(0, 0)` gradient node entry is factor 0. -/
theorem gradientNodeMatrix_zero_zero : gradientNodeMatrix Y C 0 0 = gradientNodeValue Y 0 := by
  change ((Nat.add (2 ^ 114 - 2 ^ 112) (Y 0) : ℕ) : ℤ) - 2 ^ 114 = _
  rw [Nat.add_eq, Nat.cast_add, cast_pow_sub_pow (by norm_num), gradientNodeValue]
  ring

/-- The decoded `(1, 0)` gradient node entry is factor 1. -/
theorem gradientNodeMatrix_one_zero : gradientNodeMatrix Y C 1 0 = gradientNodeValue Y 1 := by
  change ((Nat.add (2 ^ 114 - 2 ^ 112) (Y 1) : ℕ) : ℤ) - 2 ^ 114 = _
  rw [Nat.add_eq, Nat.cast_add, cast_pow_sub_pow (by norm_num), gradientNodeValue]
  ring

/-- The decoded `(2, 0)` gradient node entry is factor 2. -/
theorem gradientNodeMatrix_two_zero : gradientNodeMatrix Y C 2 0 = gradientNodeValue Y 2 := by
  change ((Nat.add (2 ^ 114 - 2 ^ 112) (Y 2) : ℕ) : ℤ) - 2 ^ 114 = _
  rw [Nat.add_eq, Nat.cast_add, cast_pow_sub_pow (by norm_num), gradientNodeValue]
  ring

/-- The decoded `(2, 1)` gradient node entry is factor 9. -/
theorem gradientNodeMatrix_two_one : gradientNodeMatrix Y C 2 1 = gradientNodeValue Y 9 := by
  change ((Nat.add (2 ^ 114 - 2 ^ 112) (Y 9) : ℕ) : ℤ) - 2 ^ 114 = _
  rw [Nat.add_eq, Nat.cast_add, cast_pow_sub_pow (by norm_num), gradientNodeValue]
  ring

/-- The decoded polar diagonal entry is the sum of factors 6 and 7. -/
theorem gradientNodeMatrix_one_one :
    gradientNodeMatrix Y C 1 1 = gradientNodeValue Y 6 + gradientNodeValue Y 7 := by
  change ((Nat.add (2 ^ 114 - 2 ^ 113) (Nat.add (Y 6) (Y 7)) : ℕ) : ℤ) - 2 ^ 114 = _
  rw [Nat.add_eq, Nat.cast_add, cast_pow_sub_pow (by norm_num), Nat.add_eq, Nat.cast_add,
    gradientNodeValue, gradientNodeValue]
  ring

/-- Under the factor word bounds, the decoded `(0, 1)` entry is factor 3 minus factor 4. -/
theorem gradientNodeMatrix_zero_one (hY : ∀ v, Y v < 2 ^ 113) :
    gradientNodeMatrix Y C 0 1 = gradientNodeValue Y 3 - gradientNodeValue Y 4 := by
  change ((Nat.sub (Nat.add (2 ^ 114) (Y 3)) (Y 4) : ℕ) : ℤ) - 2 ^ 114 = _
  have h4 := hY 4
  rw [Nat.sub_eq, Nat.cast_sub (by rw [Nat.add_eq]; omega), Nat.add_eq, Nat.cast_add,
    gradientNodeValue, gradientNodeValue]
  push_cast
  ring

/-- Under the factor word bounds, the decoded `(0, 2)` entry is minus factor 5. -/
theorem gradientNodeMatrix_zero_two (hY : ∀ v, Y v < 2 ^ 113) :
    gradientNodeMatrix Y C 0 2 = -gradientNodeValue Y 5 := by
  change ((Nat.sub (2 ^ 114 + 2 ^ 112) (Y 5) : ℕ) : ℤ) - 2 ^ 114 = _
  have h5 := hY 5
  rw [Nat.sub_eq, Nat.cast_sub (by omega), gradientNodeValue]
  push_cast
  ring

/-- Under the factor word bounds, the final diagonal entry is minus the sum of factors 0, 6 and 7,
enforcing zero trace. -/
theorem gradientNodeMatrix_two_two (hY : ∀ v, Y v < 2 ^ 113) :
    gradientNodeMatrix Y C 2 2 =
      -(gradientNodeValue Y 0 + gradientNodeValue Y 6 + gradientNodeValue Y 7) := by
  change ((Nat.sub (2 ^ 114 + 3 * 2 ^ 112) (Nat.add (Nat.add (Y 0) (Y 6)) (Y 7)) : ℕ) : ℤ) -
    2 ^ 114 = _
  have h0 := hY 0; have h6 := hY 6; have h7 := hY 7
  rw [Nat.sub_eq, Nat.cast_sub (by simp only [Nat.add_eq]; omega)]
  simp only [Nat.add_eq, gradientNodeValue]
  push_cast
  ring

/-- Under the factor and cosine word bounds, the decoded `(1, 2)` entry is `2^114` minus the offset
quotient. -/
theorem gradientNodeMatrix_one_two (hY : ∀ v, Y v < 2 ^ 113) (hC : C < 2 ^ 64) :
    gradientNodeMatrix Y C 1 2 = 2 ^ 114 - (gradientNodeQuot Y C : ℤ) := by
  change ((Nat.sub (2 ^ 115) (gradientNodeQuot Y C) : ℕ) : ℤ) - 2 ^ 114 = _
  have hq := gradientNodeQuot_spec (hY 8) hC
  have hcy := abs_le.mp (abs_offsetProduct_le (show C ≤ 2 * 2 ^ 63 by omega)
    (show Y 8 ≤ 2 * 2 ^ 112 by have := hY 8; omega))
  push_cast at hcy
  have hle : (gradientNodeQuot Y C : ℤ) ≤ 2 ^ 115 := by nlinarith [hq.1]
  have hle' : gradientNodeQuot Y C ≤ 2 ^ 115 := by exact_mod_cast hle
  rw [Nat.sub_eq, Nat.cast_sub hle']
  push_cast
  ring

/-- The value bounds `-2^112 ≤ y_v < 2^112`. -/
theorem gradientNodeValue_bounds (hY : ∀ v, Y v < 2 ^ 113) (v : ℕ) :
    -(2 : ℤ) ^ 112 ≤ gradientNodeValue Y v ∧ gradientNodeValue Y v < 2 ^ 112 := by
  have h1 : (Y v : ℤ) < 2 ^ 113 := by exact_mod_cast hY v
  have h2 : (0 : ℤ) ≤ Y v := Nat.cast_nonneg _
  constructor <;> simp only [gradientNodeValue] <;> linarith

/-- Every entry is at most `3 · 2^112` in absolute value. -/
theorem abs_gradientNodeMatrix_le (hY : ∀ v, Y v < 2 ^ 113) (hC : C < 2 ^ 64) (i k : Fin 3) :
    |gradientNodeMatrix Y C i k| ≤ 3 * 2 ^ 112 := by
  have hv := gradientNodeValue_bounds hY
  have hq := gradientNodeQuot_spec (hY 8) hC
  have hcy := abs_le.mp (abs_offsetProduct_le (show C ≤ 2 * 2 ^ 63 by omega)
    (show Y 8 ≤ 2 * 2 ^ 112 by have := hY 8; omega))
  push_cast at hcy
  obtain ⟨a0, b0⟩ := hv 0; obtain ⟨a1, b1⟩ := hv 1; obtain ⟨a2, b2⟩ := hv 2
  obtain ⟨a3, b3⟩ := hv 3; obtain ⟨a4, b4⟩ := hv 4; obtain ⟨a5, b5⟩ := hv 5
  obtain ⟨a6, b6⟩ := hv 6; obtain ⟨a7, b7⟩ := hv 7; obtain ⟨a9, b9⟩ := hv 9
  rw [abs_le]
  fin_cases i <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · rw [gradientNodeMatrix_zero_zero]; constructor <;> linarith
  · rw [gradientNodeMatrix_zero_one hY]; constructor <;> linarith
  · rw [gradientNodeMatrix_zero_two hY]; constructor <;> linarith
  · rw [gradientNodeMatrix_one_zero]; constructor <;> linarith
  · rw [gradientNodeMatrix_one_one]; constructor <;> linarith
  · rw [gradientNodeMatrix_one_two hY hC]; constructor <;> nlinarith [hq.1, hq.2]
  · rw [gradientNodeMatrix_two_zero]; constructor <;> linarith
  · rw [gradientNodeMatrix_two_one]; constructor <;> linarith
  · rw [gradientNodeMatrix_two_two hY]; constructor <;> linarith

end Entries

/-! ### The test -/

section Test

variable {Y : ℕ → ℕ} {C : ℕ}

private theorem cast_cond_beq (μ : ℕ) (k l : Fin 3) :
    ((cond (Nat.beq (k : ℕ) (l : ℕ)) μ 0 : ℕ) : ℤ) = if k = l then (μ : ℤ) else 0 := by
  by_cases h : k = l
  · subst h; simp
  · have hb : Nat.beq (k : ℕ) (l : ℕ) = false :=
      Bool.eq_false_iff.mpr fun h' ↦ h (Fin.ext (Nat.eq_of_beq_eq_true h'))
    simp [hb, h]

/-- The entries of `μ I - Hᵀ H` with offset `16 · 2^228`. -/
theorem gradientGramEntry_cast (hY : ∀ v, Y v < 2 ^ 113) (hC : C < 2 ^ 64) (μ : ℕ)
    (k l : Fin 3) :
    (gradientGramEntry (gradientNodeEntry Y C) μ k l : ℤ) =
      (if k = l then (μ : ℤ) else 0) -
        ∑ i : Fin 3, gradientNodeMatrix Y C i k * gradientNodeMatrix Y C i l +
          16 * (2 ^ 114 * 2 ^ 114) := by
  have hE : ∀ i : Fin 3, ∀ k : Fin 3,
      ((gradientNodeEntry Y C i k : ℕ) : ℤ) - ((2 ^ 114 : ℕ) : ℤ) = gradientNodeMatrix Y C i k :=
    fun i k ↦ by simp [gradientNodeMatrix]
  have hb := abs_gradientNodeMatrix_le hY hC
  have hsum : |∑ i : Fin 3, gradientNodeMatrix Y C i k * gradientNodeMatrix Y C i l| ≤
      16 * (((2 ^ 114 : ℕ) : ℤ) * ((2 ^ 114 : ℕ) : ℤ)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin 3, |gradientNodeMatrix Y C i k * gradientNodeMatrix Y C i l| ≤
          ∑ _i : Fin 3, (3 * 2 ^ 112 : ℤ) * (3 * 2 ^ 112) :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]; exact mul_le_mul (hb i k) (hb i l) (abs_nonneg _) (by positivity)
      _ ≤ 16 * (((2 ^ 114 : ℕ) : ℤ) * ((2 ^ 114 : ℕ) : ℤ)) := by
          norm_num
  have hs' : |(((gradientNodeEntry Y C 0 k : ℕ) : ℤ) - ((2 ^ 114 : ℕ) : ℤ)) *
      (((gradientNodeEntry Y C 0 l : ℕ) : ℤ) - ((2 ^ 114 : ℕ) : ℤ)) +
      (((gradientNodeEntry Y C 1 k : ℕ) : ℤ) - ((2 ^ 114 : ℕ) : ℤ)) *
      (((gradientNodeEntry Y C 1 l : ℕ) : ℤ) - ((2 ^ 114 : ℕ) : ℤ)) +
      (((gradientNodeEntry Y C 2 k : ℕ) : ℤ) - ((2 ^ 114 : ℕ) : ℤ)) *
      (((gradientNodeEntry Y C 2 l : ℕ) : ℤ) - ((2 ^ 114 : ℕ) : ℤ))| ≤
      16 * (((2 ^ 114 : ℕ) : ℤ) * ((2 ^ 114 : ℕ) : ℤ)) := by
    have e0 := hE 0; have e1 := hE 1; have e2 := hE 2
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] at e0 e1 e2
    rw [e0, e0, e1, e1, e2, e2]
    simpa [Fin.sum_univ_three] using hsum
  have h := cast_offsetGram (δ := cond (Nat.beq (k : ℕ) (l : ℕ)) μ 0) hs'
  have e0 := hE 0; have e1 := hE 1; have e2 := hE 2
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] at e0 e1 e2
  rw [e0, e0, e1, e1, e2, e2, cast_cond_beq] at h
  rw [gradientGramEntry, h, Fin.sum_univ_three]
  push_cast
  ring

/-- **The test at a node.** A passing `gradientNodeCheck` gives `|H v|² ≤ μ |v|²`. -/
theorem sum_sq_gradientNodeMatrix_le {μ : ℕ} (hY : ∀ v, Y v < 2 ^ 113) (hC : C < 2 ^ 64)
    (h : gradientNodeCheck Y C μ = true) (v : Fin 3 → ℝ) :
    ∑ i : Fin 3, (∑ k : Fin 3, (gradientNodeMatrix Y C i k : ℝ) * v k) ^ 2 ≤
      (μ : ℝ) * ∑ k : Fin 3, v k ^ 2 := by
  have hpsd := quadForm_nonneg_of_sylvester3SlotCheck h v
  have hx : ∀ k l : Fin 3, ((gradientGramEntry (gradientNodeEntry Y C) μ k l : ℕ) : ℝ) -
      ((16 * (2 ^ 114 * 2 ^ 114) : ℕ) : ℝ) = (if k = l then (μ : ℝ) else 0) -
        ∑ i : Fin 3, (gradientNodeMatrix Y C i k : ℝ) * gradientNodeMatrix Y C i l := by
    intro k l
    have e := gradientGramEntry_cast hY hC μ k l
    have e' : (((gradientGramEntry (gradientNodeEntry Y C) μ k l : ℕ) : ℤ) : ℝ) =
        (((if k = l then (μ : ℤ) else 0) -
          ∑ i : Fin 3, gradientNodeMatrix Y C i k * gradientNodeMatrix Y C i l +
            16 * (2 ^ 114 * 2 ^ 114) : ℤ) : ℝ) := by rw [e]
    push_cast at e' ⊢
    rw [e']
    split_ifs <;> ring
  simp only [Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue, Matrix.vecHead] at hpsd
  have h00 := hx 0 0; have h01 := hx 0 1; have h02 := hx 0 2
  have h11 := hx 1 1; have h12 := hx 1 2; have h22 := hx 2 2
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] at h00 h01 h02 h11 h12 h22
  rw [h00, h01, h02, h11, h12, h22] at hpsd
  simp only [Fin.sum_univ_three, Fin.isValue, ite_true, Fin.reduceEq, ite_false] at hpsd ⊢
  nlinarith [hpsd]

end Test

end NavierStokes.Nonuniqueness.FiniteRank
