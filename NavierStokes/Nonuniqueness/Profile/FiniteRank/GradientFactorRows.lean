/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.GradientFactorModes
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.FactorNodes
public import CAS.Numerics.TwoStageRowBounds

/-!
# The `β` coefficients of the gradient factors and the error of a factor value

The two `β` parts of the gradient tables (`gradientRadialPart`, `gradientQuotPart`) read the
cosines of odd multiples of `β` through `gradientSqMode`, the mode of `cos² β cos (n β)`. At the
node `β_a = a π / (2N)` their multiples by `8 · 2^62` are integer combinations of the stored words
(`gradientBetaCoef`, offset `gradientOffset M`, exact by `gradientBetaCoef_sub`), bounded by
`16 (m + 1) (2^62 + 1)` and within `16 (m + 1) / 2^62` of the exact parts. The quotient part is a
running sum over the odd frequencies (`gradientQuotSum`).

`abs_sepSum_sub_twoStageRow_le` bounds the distance between a separable sum
`∑_l (∑_m c_{ml} β_m) τ_l` at the exact modes and the scaled slot of the two-stage row built
from the data rows, the biased `β` coefficients and the stored angular rows, with bounds per
coefficient of the first stage.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset

/-! ### The parts and their words -/

/-- The `β` part of the gradient factors, times `8`: the radial derivative mode (`false`) or the
quotient mode (`true`). -/
def gradientBetaPart (k : Bool) (A : Fin 2 → ℕ → ℝ) (m : ℕ) : ℝ :=
  8 * cond k (gradientQuotPart A m) (gradientRadialPart A m)

/-- The offset `2^63` of the stored words. -/
def gradientWordOffset : ℕ := 2 ^ 63

/-- The biased word of `cos (n β_a)`, offset `2^63`. -/
def cosWordAt (N lit a n : ℕ) : ℕ := slot 64 (2 * (n * a % (4 * N))) lit

/-- The biased words of `4 gradientSqMode`, offset `4 · 2^63`. -/
def gradientSqWord (N lit a n : ℕ) : ℕ :=
  Nat.add (Nat.add (cosWordAt N lit a (n + 2)) (Nat.mul 2 (cosWordAt N lit a n)))
    (cosWordAt N lit a (Nat.dist n 2))

/-- The biased radial derivative coefficient, offset `gradientOffset M`. -/
def gradientRadialCoef (N M lit a m : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.mul (2 * m + 3) (gradientSqWord N lit a (2 * m + 3)))
    (Nat.mul (2 * m + 1) (gradientSqWord N lit a (2 * m + 1))))
    (Nat.mul gradientWordOffset (16 * M - 16 * m))

/-- The running sum `∑_{i < n} 4 gradientSqWord (2 i + 1)`. -/
def gradientQuotSum (N lit a n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ) 0
    (fun i acc ↦ Nat.add acc (Nat.mul 4 (gradientSqWord N lit a (2 * i + 1)))) n

/-- The biased quotient coefficient, offset `gradientOffset M`. -/
def gradientQuotCoef (N M lit a m : ℕ) : ℕ :=
  Nat.add (gradientQuotSum N lit a (m + 1)) (Nat.mul gradientWordOffset (16 * M - 16 * m))

/-- The biased coefficients of the two `β` parts. -/
def gradientBetaCoef (k : Bool) (N M lit a m : ℕ) : ℕ :=
  cond k (gradientQuotCoef N M lit a m) (gradientRadialCoef N M lit a m)

/-- The offset `(16 M + 16) 2^63` of the biased coefficients. -/
def gradientOffset (M : ℕ) : ℕ := gradientWordOffset * (16 * M + 16)

/-- The quotient-word accumulator equals four times the sum of squared-cosine words at the first `n`
odd frequencies. -/
theorem gradientQuotSum_eq (N lit a n : ℕ) :
    gradientQuotSum N lit a n = ∑ i ∈ range n, 4 * gradientSqWord N lit a (2 * i + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Nat.add (gradientQuotSum N lit a n) _ = _
    rw [Nat.add_eq, ih, sum_range_succ]
    rfl

/-- The signed word of `cos (n β_a)`, scale `2^62`. -/
def cosWordSigned (N lit a n : ℕ) : ℤ := signedSlot 64 (2 * (n * a % (4 * N))) lit

/-- The nonnegative cosine word equals its signed version plus the common gradient word offset. -/
theorem cosWordAt_eq (N lit a n : ℕ) :
    (cosWordAt N lit a n : ℤ) = cosWordSigned N lit a n + gradientWordOffset := by
  rw [cosWordSigned, signedSlot, slotBias_succ 63, cosWordAt, gradientWordOffset]
  push_cast
  ring

/-- The cosine branch of the word modes is the signed cosine word divided by `2^62`. -/
theorem wordModes_zero (N lit a n : ℕ) :
    wordModes N lit a 0 n = (cosWordSigned N lit a n : ℝ) / 2 ^ 62 := by
  simp only [wordModes, cosWordSigned, Fin.isValue, Fin.val_zero, add_zero]

/-- The signed combination `w(n+2) + 2 w(n) + w(|n-2|)` of the words. -/
def gradientSqSigned (N lit a n : ℕ) : ℤ :=
  cosWordSigned N lit a (n + 2) + 2 * cosWordSigned N lit a n +
    cosWordSigned N lit a (Nat.dist n 2)

/-- The squared-cosine word equals its signed version plus four gradient word offsets. -/
theorem gradientSqWord_eq (N lit a n : ℕ) :
    (gradientSqWord N lit a n : ℤ) = gradientSqSigned N lit a n + 4 * gradientWordOffset := by
  simp only [gradientSqWord, gradientSqSigned, Nat.add_eq, Nat.mul_eq]
  push_cast
  rw [cosWordAt_eq, cosWordAt_eq, cosWordAt_eq]
  ring

/-- The signed coefficient of a `β` part, scale `8 · 2^62`. -/
def gradientBetaSigned (k : Bool) (N lit a m : ℕ) : ℤ :=
  cond k (∑ i ∈ range (m + 1), 4 * gradientSqSigned N lit a (2 * i + 1))
    ((2 * m + 3) * gradientSqSigned N lit a (2 * m + 3) +
      (2 * m + 1) * gradientSqSigned N lit a (2 * m + 1))

/-- Subtracting the common β-stage offset from either encoded gradient coefficient gives its signed
coefficient. -/
theorem gradientBetaCoef_eq (k : Bool) {N M lit a m : ℕ} (hm : m ≤ M) :
    (gradientBetaCoef k N M lit a m : ℤ) - gradientOffset M = gradientBetaSigned k N lit a m := by
  have h16 : 16 * m ≤ 16 * M := by omega
  cases k
  · simp only [gradientBetaCoef, gradientRadialCoef, gradientOffset, gradientBetaSigned,
      Bool.cond_false, Nat.add_eq, Nat.mul_eq]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h16,
      gradientSqWord_eq, gradientSqWord_eq]
    push_cast
    ring
  · simp only [gradientBetaCoef, gradientQuotCoef, gradientOffset, gradientBetaSigned,
      Bool.cond_true, Nat.add_eq, Nat.mul_eq, gradientQuotSum_eq]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub h16, Nat.cast_sum]
    have hs : ∀ i ∈ range (m + 1), ((4 * gradientSqWord N lit a (2 * i + 1) : ℕ) : ℤ) =
        4 * gradientSqSigned N lit a (2 * i + 1) + 16 * gradientWordOffset := fun i _ ↦ by
      rw [Nat.cast_mul, gradientSqWord_eq]
      push_cast
      ring
    rw [sum_congr rfl hs, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring

/-- The `β` parts are linear in the cosine modes. -/
theorem gradientBetaPart_smul (k : Bool) (c : ℝ) (S : Fin 2 → ℕ → ℝ) (m : ℕ) :
    gradientBetaPart k (fun i n ↦ c * S i n) m = c * gradientBetaPart k S m := by
  cases k
  · simp only [gradientBetaPart, gradientRadialPart, gradientSqMode, Bool.cond_false]
    ring
  · simp only [gradientBetaPart, gradientQuotPart, gradientSqMode, Bool.cond_true, mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring

/-- Evaluating either gradient β factor on signed cosine words gives the specified signed integer β
coefficient. -/
theorem gradientBetaPart_signed (k : Bool) (N lit a m : ℕ) :
    gradientBetaPart k (fun _ n ↦ (cosWordSigned N lit a n : ℝ)) m =
      (gradientBetaSigned k N lit a m : ℝ) := by
  cases k
  · simp only [gradientBetaPart, gradientRadialPart, gradientSqMode, gradientBetaSigned,
      gradientSqSigned, Bool.cond_false]
    push_cast
    ring
  · simp only [gradientBetaPart, gradientQuotPart, gradientSqMode, gradientBetaSigned,
      gradientSqSigned, Bool.cond_true]
    push_cast
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring

/-- The gradient β factor evaluated in word modes equals its signed integer coefficient at scale
`2^62`. -/
theorem gradientBetaPart_wordModes (k : Bool) (N lit a m : ℕ) :
    2 ^ 62 * gradientBetaPart k (wordModes N lit a) m = (gradientBetaSigned k N lit a m : ℝ) := by
  have hpart : gradientBetaPart k (wordModes N lit a) m =
      gradientBetaPart k (fun i n ↦ (2 ^ 62 : ℝ)⁻¹ * (cosWordSigned N lit a n : ℝ)) m := by
    cases k <;> simp only [gradientBetaPart, gradientRadialPart, gradientQuotPart,
      gradientSqMode, wordModes_zero, div_eq_inv_mul, Bool.cond_false, Bool.cond_true]
  rw [hpart, gradientBetaPart_smul, gradientBetaPart_signed, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

/-- After subtracting its offset, an encoded gradient β coefficient represents the word-mode factor
at scale `2^62`. -/
theorem gradientBetaCoef_sub (k : Bool) {N M lit a m : ℕ} (hm : m ≤ M) :
    ((gradientBetaCoef k N M lit a m : ℤ) - gradientOffset M : ℝ) =
      2 ^ 62 * gradientBetaPart k (wordModes N lit a) m := by
  rw [gradientBetaPart_wordModes, ← gradientBetaCoef_eq k hm]
  push_cast
  ring

/-! ### Bounds of the parts -/

/-- The squared-cosine mode preserves a uniform bound on the cosine-mode inputs. -/
theorem abs_gradientSqMode_le {A : Fin 2 → ℕ → ℝ} {c : ℝ} (hA : ∀ n, |A 0 n| ≤ c) (n : ℕ) :
    |gradientSqMode A n| ≤ c := by
  unfold gradientSqMode
  have h1 := hA (n + 2); have h2 := hA n; have h3 := hA (Nat.dist n 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
  calc |A 0 (n + 2) + 2 * A 0 n + A 0 (Nat.dist n 2)| ≤
        |A 0 (n + 2)| + |2 * A 0 n| + |A 0 (Nat.dist n 2)| := abs_add_three _ _ _
    _ ≤ c + 2 * c + c := by
        rw [abs_mul, abs_two]
        linarith
    _ = c * 4 := by ring

/-- A cosine-mode bound `c` gives the common gradient β-factor bound `16 * (m + 1) * c`. -/
theorem abs_gradientBetaPart_le {A : Fin 2 → ℕ → ℝ} {c : ℝ}
    (hA : ∀ n, |A 0 n| ≤ c) (k : Bool) (m : ℕ) :
    |gradientBetaPart k A m| ≤ 16 * ((m : ℝ) + 1) * c := by
  have hz := abs_gradientSqMode_le hA
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  cases k
  · simp only [gradientBetaPart, gradientRadialPart, Bool.cond_false]
    have h1 := hz (2 * m + 3); have h2 := hz (2 * m + 1)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have : |(2 * (m : ℝ) + 3) * gradientSqMode A (2 * m + 3) +
        (2 * (m : ℝ) + 1) * gradientSqMode A (2 * m + 1)| ≤ (2 * m + 3) * c + (2 * m + 1) * c := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul, abs_of_pos (by positivity)]
      · exact mul_le_mul_of_nonneg_left h1 (by positivity)
      · exact mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith
  · simp only [gradientBetaPart, gradientQuotPart, Bool.cond_true]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_mul, abs_two]
    have : |∑ i ∈ range (m + 1), gradientSqMode A (2 * i + 1)| ≤ (m + 1) * c := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i ∈ range (m + 1), |gradientSqMode A (2 * i + 1)| ≤ ∑ _i ∈ range (m + 1), c :=
            sum_le_sum fun i _ ↦ hz _
        _ = (m + 1) * c := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    nlinarith

/-- A uniform cosine-mode perturbation of size `ε` changes either gradient β factor by at most
`16 * (m + 1) * ε`. -/
theorem abs_gradientBetaPart_sub_le {A A' : Fin 2 → ℕ → ℝ} {ε : ℝ}
    (h : ∀ n, |A 0 n - A' 0 n| ≤ ε) (k : Bool) (m : ℕ) :
    |gradientBetaPart k A m - gradientBetaPart k A' m| ≤ 16 * ((m : ℝ) + 1) * ε := by
  have e : gradientBetaPart k A m - gradientBetaPart k A' m =
      gradientBetaPart k (fun i k ↦ A i k - A' i k) m := by
    cases k
    · simp only [gradientBetaPart, gradientRadialPart, gradientSqMode, Bool.cond_false]
      ring
    · simp only [gradientBetaPart, gradientQuotPart, gradientSqMode, Bool.cond_true]
      rw [← mul_sub, ← mul_sub, ← sum_sub_distrib]
      congr 2
      exact sum_congr rfl fun i _ ↦ by ring
  rw [e]
  exact abs_gradientBetaPart_le (fun n ↦ h n) k m

/-- The words of a sound table are at most `1 + 2^-62` in modulus. -/
theorem abs_wordModes_le {N lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit) (a : ℕ) (i : Fin 2)
    (n : ℕ) : |wordModes N lit a i n| ≤ 1 + 1 / 2 ^ 62 := by
  have h := abs_wordModes_sub_le hN hlit a i n
  have h1 : |trigMode i ((n : ℝ) * ((a : ℕ) * Real.pi / (2 * N)))| ≤ 1 := abs_trigMode_le_one _ _
  have := abs_sub_abs_le_abs_sub (wordModes N lit a i n)
    (trigMode i ((n : ℝ) * ((a : ℕ) * Real.pi / (2 * N))))
  rw [abs_sub_comm] at h
  linarith

/-- The exact `β` parts are at most `16 (m + 1)`. -/
theorem abs_gradientBetaPart_trigModes_le (k : Bool) (β : ℝ) (m : ℕ) :
    |gradientBetaPart k (trigModes β) m| ≤ 16 * ((m : ℝ) + 1) := by
  have h := abs_gradientBetaPart_le (A := trigModes β) (c := 1)
    (fun n ↦ by simp only [trigModes]; exact abs_trigMode_le_one _ _) k m
  linarith

/-- The word `β` parts are within `16 (m + 1) / 2^62` of the exact parts. -/
theorem abs_gradientBetaPart_trigModes_sub_le {N lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit)
    (k : Bool) (a m : ℕ) :
    |gradientBetaPart k (trigModes ((a : ℕ) * Real.pi / (2 * N))) m -
      gradientBetaPart k (wordModes N lit a) m| ≤ 16 * ((m : ℝ) + 1) * (1 / 2 ^ 62) :=
  abs_gradientBetaPart_sub_le (fun n ↦ by
    simpa only [trigModes] using abs_wordModes_sub_le hN hlit a 0 n) k m

/-- The biased coefficients are within `16 (m + 1) (2^62 + 1)` of the offset. -/
theorem natAbs_gradientBetaCoef_sub_le {N M lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit)
    (k : Bool) {a m : ℕ} (hm : m ≤ M) :
    ((gradientBetaCoef k N M lit a m : ℤ) - gradientOffset M).natAbs ≤
      16 * (m + 1) * (2 ^ 62 + 1) := by
  have h := abs_gradientBetaPart_le (A := wordModes N lit a) (c := 1 + 1 / 2 ^ 62)
    (fun n ↦ abs_wordModes_le hN hlit a 0 n) k m
  have e := gradientBetaCoef_sub k (lit := lit) (a := a) (N := N) hm
  have hr : |((gradientBetaCoef k N M lit a m : ℤ) - gradientOffset M : ℝ)| ≤
      16 * ((m : ℝ) + 1) * (2 ^ 62 + 1) := by
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 62)]
    calc 2 ^ 62 * |gradientBetaPart k (wordModes N lit a) m| ≤
          2 ^ 62 * (16 * ((m : ℝ) + 1) * (1 + 1 / 2 ^ 62)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = 16 * ((m : ℝ) + 1) * (2 ^ 62 + 1) := by field_simp
  have hz : ((((gradientBetaCoef k N M lit a m : ℤ) - gradientOffset M).natAbs : ℕ) : ℝ) =
      |((gradientBetaCoef k N M lit a m : ℤ) - gradientOffset M : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    push_cast
    ring_nf
  have : ((((gradientBetaCoef k N M lit a m : ℤ) - gradientOffset M).natAbs : ℕ) : ℝ) ≤
      ((16 * (m + 1) * (2 ^ 62 + 1) : ℕ) : ℝ) := by
    rw [hz]
    calc _ ≤ 16 * ((m : ℝ) + 1) * (2 ^ 62 + 1) := hr
      _ = ((16 * (m + 1) * (2 ^ 62 + 1) : ℕ) : ℝ) := by push_cast; ring
  exact_mod_cast this

/-! ### A separable sum from two packed stages -/

/-- A separable sum `∑_l (∑_m c_{ml} β_m(A)) τ_l(Θ)` at exact modes `A`, `Θ` from the two packed
stages: data rows `D m` with `c m l = D_{ml} / (λ_l 2^D)`, biased `β` coefficients `R m` with
`R m - α = 2^62 β_m(A')` for word modes `A'`, angular rows with `|τ_l - λ_l Θ_{lb} / 2^q| ≤ et`,
and bounds `ρ m` per coefficient. -/
theorem abs_sepSum_sub_twoStageRow_le {n₁ L : ℕ} (c : Fin n₁ → Fin L → ℝ)
    (βp : (Fin 2 → ℕ → ℝ) → ℕ → ℝ) (θp : (Fin 2 → ℕ → ℝ) → Fin L → ℝ)
    (A A' Θ : Fin 2 → ℕ → ℝ) (w : ℕ → ℝ)
    (hβ1 : ∀ m : Fin n₁, |βp A m| ≤ w m)
    (hβ2 : ∀ m : Fin n₁, |βp A m - βp A' m| ≤ w m * (1 / 2 ^ 62))
    {T et : ℝ} (hT : ∀ l, |θp Θ l| ≤ T)
    {w₁ D α d w₂ q₂ t q b : ℕ} (lam : Fin L → ℝ) (R Drow Θrow ρ : ℕ → ℕ)
    (hc : ∀ m l, c m l = (signedSlot w₁ l (Drow m) : ℝ) / (lam l * 2 ^ D))
    (hlam : ∀ l, lam l ≠ 0)
    (hR : ∀ m < n₁, ((R m : ℤ) - α : ℝ) = 2 ^ 62 * βp A' m)
    (het : ∀ l : Fin L, |θp Θ l - lam l * (signedSlot w₂ b (Θrow l) : ℝ) / 2 ^ q| ≤ et)
    (hD : ∀ m < n₁, Drow m < 2 ^ (w₁ * L)) (hΘ : ∀ l < L, Θrow l < 2 ^ (w₂ * q₂))
    (hRb : ∀ m < n₁, ((R m : ℤ) - α).natAbs ≤ ρ m)
    (hDb : ∀ m < n₁, ∀ l < L, (signedSlot w₁ l (Drow m)).natAbs ≤ d)
    (hΘb : ∀ l < L, ∀ n < q₂, (signedSlot w₂ n (Θrow l)).natAbs ≤ t)
    (h₁ : 2 * (∑ m ∈ range n₁, ρ m) * d < 2 ^ w₁)
    (h₂ : 2 * L * ((∑ m ∈ range n₁, ρ m) * d) * t < 2 ^ w₂) (hb : b < q₂) :
    |∑ l : Fin L, (∑ m : Fin n₁, c m l * βp A m) * θp Θ l -
        (signedSlot w₂ b (twoStageRow w₁ L n₁ α R Drow w₂ q₂ Θrow) : ℝ) / 2 ^ (D + 62 + q)| ≤
      (∑ l : Fin L, ∑ m : Fin n₁, |c m l| * w m) * (1 / 2 ^ 62 * T + (1 + 1 / 2 ^ 62) * et) := by
  rw [signedSlot_twoStageRow_le ρ hD hΘ hRb hDb hΘb h₁ h₂ hb]
  have hval : ((∑ l ∈ range L, (∑ m ∈ range n₁, ((R m : ℤ) - α) * signedSlot w₁ l (Drow m)) *
      signedSlot w₂ b (Θrow l) : ℤ) : ℝ) / 2 ^ (D + 62 + q) =
      ∑ l : Fin L, (∑ m : Fin n₁, c m l * βp A' m) *
        (lam l * (signedSlot w₂ b (Θrow l) : ℝ) / 2 ^ q) := by
    push_cast
    rw [← Fin.sum_univ_eq_sum_range (fun l ↦ (∑ m ∈ range n₁, ((R m : ℝ) - α) *
      (signedSlot w₁ l (Drow m) : ℝ)) * (signedSlot w₂ b (Θrow l) : ℝ)), sum_div]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [← Fin.sum_univ_eq_sum_range (fun m ↦ ((R m : ℝ) - α) * (signedSlot w₁ l (Drow m) : ℝ)),
      sum_mul, sum_div, sum_mul]
    refine sum_congr rfl fun m _ ↦ ?_
    have hRm := hR m m.isLt
    push_cast at hRm
    rw [hRm, hc m l]
    have := hlam l
    field_simp
    ring
  rw [hval]
  exact abs_sepSum_sub_le univ univ c (fun m : Fin n₁ ↦ βp A m) (fun m : Fin n₁ ↦ βp A' m)
    (fun m : Fin n₁ ↦ w m) (θp Θ) (fun l ↦ lam l * (signedSlot w₂ b (Θrow l) : ℝ) / 2 ^ q)
    (by norm_num) (fun m _ ↦ hβ2 m) (fun m _ ↦ hβ1 m) (fun l _ ↦ hT l) (fun l _ ↦ het l)

end NavierStokes.Nonuniqueness.FiniteRank
