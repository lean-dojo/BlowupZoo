/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.ThetaForms
public import CAS.Numerics.FactorRowError
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Support
public import Mathlib.Data.Int.Lemmas

/-!
# Error bounds for the packed factor rows

The residual program evaluates each of the 26 factors at a `β` node by a three-stage packed sum
(`factorRow`). The `β` coefficients of the six kinds, the conversion numerators and the `θ`-node
rows satisfy the size bounds that the stages need, and the general error bound
`abs_sub_signedSlot_factorRow_le` specializes to the four conversion tables that occur: the
conversion rows, the quotient rows, the swirl quotient rows and the identity rows.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset

/-- Every angular conversion numerator of an active mode is at most `2^(4L+1)`. -/
theorem conversionNumerator_le {L l : ℕ} (hl : l < L) (j : ℕ) :
    conversionNumerator L l j ≤ 2 ^ (4 * L + 1) := by
  unfold conversionNumerator
  split_ifs with hj h0
  · have h1 := Nat.centralBinom_le_four_pow (l + 1 + j)
    have h2 := Nat.centralBinom_le_four_pow (l + 1 - j)
    calc 1 * Nat.centralBinom (l + 1 + j) * Nat.centralBinom (l + 1 - j) * 2 ^ (4 * L - 4 * (l + 1))
        ≤ 2 * 4 ^ (l + 1 + j) * 4 ^ (l + 1 - j) * 2 ^ (4 * L - 4 * (l + 1)) := by
          gcongr
          omega
      _ = 2 ^ (4 * L + 1) := by
        rw [show (4 : ℕ) ^ (l + 1 + j) = 2 ^ (2 * (l + 1 + j)) by rw [pow_mul]; norm_num,
          show (4 : ℕ) ^ (l + 1 - j) = 2 ^ (2 * (l + 1 - j)) by rw [pow_mul]; norm_num,
          ← pow_succ', ← pow_add, ← pow_add]
        congr 1
        omega
  · have h1 := Nat.centralBinom_le_four_pow (l + 1 + j)
    have h2 := Nat.centralBinom_le_four_pow (l + 1 - j)
    calc 2 * Nat.centralBinom (l + 1 + j) * Nat.centralBinom (l + 1 - j) * 2 ^ (4 * L - 4 * (l + 1))
        ≤ 2 * 4 ^ (l + 1 + j) * 4 ^ (l + 1 - j) * 2 ^ (4 * L - 4 * (l + 1)) := by gcongr
      _ = 2 ^ (4 * L + 1) := by
        rw [show (4 : ℕ) ^ (l + 1 + j) = 2 ^ (2 * (l + 1 + j)) by rw [pow_mul]; norm_num,
          show (4 : ℕ) ^ (l + 1 - j) = 2 ^ (2 * (l + 1 - j)) by rw [pow_mul]; norm_num,
          ← pow_succ', ← pow_add, ← pow_add]
        congr 1
        omega
  · exact Nat.zero_le _

end NavierStokes.SpectralProfile

namespace NavierStokes.SpectralProfile

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset

/-- A real absolute-value bound on an integer gives the same natural absolute-value bound. -/
theorem natAbs_le_of_abs_le {x : ℤ} {K : ℕ} (h : |(x : ℝ)| ≤ K) : x.natAbs ≤ K := by
  have h' : |x| ≤ (K : ℤ) := by exact_mod_cast h
  rw [Int.abs_eq_natAbs] at h'
  exact_mod_cast h'

/-- Every decoded β word mode has magnitude at most two. -/
theorem abs_betaModesOf_le (N lit j : ℕ) (i : Fin 2) (k : ℕ) : |betaModesOf N lit j i k| ≤ 2 := by
  have hw := betaWord_lt (N := N) (lit := lit) i k j
  unfold betaModesOf
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 62), div_le_iff₀ (by positivity), abs_le]
  have hw' : ((betaWord N lit i k j : ℕ) : ℝ) < 2 ^ 64 := by exact_mod_cast hw
  have h0 : (0 : ℝ) ≤ (betaWord N lit i k j : ℕ) := Nat.cast_nonneg _
  constructor <;> nlinarith

/-- All active signed 352-bit cosine and sine node-row slots have magnitude at most `2^63`. -/
theorem natAbs_signedSlot_thetaRow_le {i n : ℕ} (hi : i < 302) (hn : n < 613) :
    (signedSlot 352 n (slot (352 * 613) i thetaCosLiteral)).natAbs ≤ 2 ^ 63 ∧
      (signedSlot 352 n (slot (352 * 613) i thetaSinLiteral)).natAbs ≤ 2 ^ 63 := by
  have hc := thetaCosSlot hi hn
  have hs := thetaSinSlot hi hn
  constructor
  · apply natAbs_le_of_abs_le
    have := abs_betaModesOf_le 612 trigTableLiteral612 n 0 i
    rw [← hc, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 62), div_le_iff₀ (by positivity)]
      at this
    push_cast
    linarith
  · apply natAbs_le_of_abs_le
    have := abs_betaModesOf_le 612 trigTableLiteral612 n 1 i
    rw [← hs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 62), div_le_iff₀ (by positivity)]
      at this
    push_cast
    linarith

end NavierStokes.SpectralProfile

namespace NavierStokes.SpectralProfile

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset

variable {N M lit : ℕ}

private theorem odd_le_sq {m M :
    ℕ} (hm : m ≤ M) : ((2 * m + 1 : ℕ) : ℝ) ≤ ((2 * M + 1) ^ 2 : ℕ) := by
  have : 2 * m + 1 ≤ (2 * M + 1) ^ 2 := by nlinarith
  exact_mod_cast this

private theorem sq_le_sq' {m M : ℕ} (hm : m ≤ M) :
    ((2 * m + 1 : ℕ) : ℝ) ^ 2 ≤ ((2 * M + 1) ^ 2 : ℕ) := by
  have : (2 * m + 1) ^ 2 ≤ (2 * M + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  exact_mod_cast this

/-- The bias-subtracted sine coefficient satisfies the common integer bound `(2M+1)^2 * 2^63` under
its stated degree conditions. -/
theorem natAbs_betaCoefSin_sub_le {m : ℕ} (j : ℕ) :
    ((betaCoefSin N M lit j m : ℤ) - betaBias M).natAbs ≤ (2 * M + 1) ^ 2 * 2 ^ 63 := by
  apply natAbs_le_of_abs_le
  push_cast
  rw [betaCoefSin_sub m j, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 62)]
  have h1 := abs_betaModesOf_le N lit j 1 (2 * m + 1)
  have h2 : (1 : ℝ) ≤ ((2 * M + 1 : ℕ) : ℝ) ^ 2 := by
    have : 1 ≤ (2 * M + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  push_cast at h2
  nlinarith

/-- The bias-subtracted cosine coefficient satisfies the common integer bound `(2M+1)^2 * 2^63`
under its stated degree conditions. -/
theorem natAbs_betaCoefCos_sub_le {m : ℕ} (j : ℕ) :
    ((betaCoefCos N M lit j m : ℤ) - betaBias M).natAbs ≤ (2 * M + 1) ^ 2 * 2 ^ 63 := by
  apply natAbs_le_of_abs_le
  push_cast
  rw [betaCoefCos_sub m j, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 62)]
  have h1 := abs_betaModesOf_le N lit j 0 (2 * m + 1)
  have h2 : (1 : ℝ) ≤ ((2 * M + 1 : ℕ) : ℝ) ^ 2 := by
    have : 1 ≤ (2 * M + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  push_cast at h2
  nlinarith

/-- The bias-subtracted cosine derivative coefficient satisfies the common integer bound
`(2M+1)^2 * 2^63` under its stated degree conditions. -/
theorem natAbs_betaCoefDCos_sub_le {m : ℕ} (hm : m ≤ M) (j : ℕ) :
    ((betaCoefDCos N M lit j m : ℤ) - betaBias M).natAbs ≤ (2 * M + 1) ^ 2 * 2 ^ 63 := by
  apply natAbs_le_of_abs_le
  push_cast
  rw [betaCoefDCos_sub hm j, derivModes_one, abs_mul, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 62), abs_of_nonneg (by positivity)]
  have h1 := abs_betaModesOf_le N lit j 0 (2 * m + 1)
  have h2 := odd_le_sq hm
  push_cast at h2 ⊢
  have h3 : (0 : ℝ) ≤ 2 * (m : ℝ) + 1 := by positivity
  nlinarith

/-- The bias-subtracted negative sine derivative coefficient satisfies the common integer bound
`(2M+1)^2 * 2^63` under its stated degree conditions. -/
theorem natAbs_betaCoefDSinNeg_sub_le {m : ℕ} (hm : m ≤ M) (j : ℕ) :
    ((betaCoefDSinNeg N M lit j m : ℤ) - betaBias M).natAbs ≤ (2 * M + 1) ^ 2 * 2 ^ 63 := by
  apply natAbs_le_of_abs_le
  push_cast
  rw [betaCoefDSinNeg_sub hm j, derivModes_zero, abs_mul, abs_mul, abs_neg,
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 62), abs_of_nonneg (by positivity)]
  have h1 := abs_betaModesOf_le N lit j 1 (2 * m + 1)
  have h2 := odd_le_sq hm
  push_cast at h2 ⊢
  have h3 : (0 : ℝ) ≤ 2 * (m : ℝ) + 1 := by positivity
  nlinarith

/-- The bias-subtracted second sine derivative coefficient satisfies the common integer bound
`(2M+1)^2 * 2^63` under its stated degree conditions. -/
theorem natAbs_betaCoefDDSin_sub_le {m : ℕ} (hm : m ≤ M) (j : ℕ) :
    ((betaCoefDDSin N M lit j m : ℤ) - betaBias M).natAbs ≤ (2 * M + 1) ^ 2 * 2 ^ 63 := by
  apply natAbs_le_of_abs_le
  push_cast
  rw [betaCoefDDSin_sub hm j, derivModes_one, derivModes_zero]
  have h1 := abs_betaModesOf_le N lit j 1 (2 * m + 1)
  have h2 := sq_le_sq' hm
  push_cast at h2 ⊢
  rw [show (2 : ℝ) ^ 62 * ((2 * (m : ℝ) + 1) * (-(2 * (m : ℝ) + 1) *
      betaModesOf N lit j 1 (2 * m + 1))) = -(2 ^ 62 * (2 * (m : ℝ) + 1) ^ 2 *
        betaModesOf N lit j 1 (2 * m + 1)) by ring, abs_neg, abs_mul, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 62), abs_of_nonneg (by positivity)]
  nlinarith

/-- The bias-subtracted sine quotient coefficient satisfies the common integer bound
`(2M+1)^2 * 2^63` under its stated degree conditions. -/
theorem natAbs_betaCoefQ_sub_le (hM : M < 2 ^ 14) {m : ℕ} (hm : m ≤ M) (j : ℕ) :
    ((betaCoefQ N M lit j m : ℤ) - betaBias M).natAbs ≤ (2 * M + 1) ^ 2 * 2 ^ 63 := by
  apply natAbs_le_of_abs_le
  push_cast
  rw [betaCoefQ_sub hM hm j]
  simp only [divSinModes, Fin.isValue, one_ne_zero, ↓reduceIte]
  have hsum : |∑ n ∈ range (2 * m + 1), (trigQuotientWeight n (2 * m + 1) : ℝ) *
      betaModesOf N lit j 0 n| ≤ 2 * (2 * (m : ℝ) + 1) := by
    calc _ ≤ ∑ n ∈ range (2 * m + 1), (trigQuotientWeight n (2 * m + 1) : ℝ) * 2 := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (by exact_mod_cast trigQuotientWeight_nonneg n _)]
          exact mul_le_mul_of_nonneg_left (abs_betaModesOf_le N lit j 0 n)
            (by exact_mod_cast trigQuotientWeight_nonneg n _)
      _ = 2 * (2 * (m : ℝ) + 1) := by
          rw [← sum_mul]
          have := sum_range_trigQuotientWeight (2 * m + 1)
          have h' : ∑ n ∈ range (2 * m + 1), (trigQuotientWeight n (2 * m + 1) : ℝ) =
              ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast this
          rw [h']
          push_cast
          ring
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 62)]
  have h2 := odd_le_sq hm
  push_cast at h2
  nlinarith


/-- The third-stage error sum of a factor row is at most `2 ^ -156`. -/
theorem sum_thirdStage_le {q₂ : ℕ} (hq : q₂ ≤ 151) {c G : ℕ → ℤ}
    (hc : ∀ k < q₂, (c k).natAbs ≤ 2 ^ 17) (hG : ∀ k < q₂, (G k).natAbs ≤ 2 ^ 63) :
    ∑ k ∈ range q₂, |(c k : ℝ)| * |(G k : ℝ)| / 2 ^ 244 ≤ (1 : ℝ) / 2 ^ 156 := by
  calc ∑ k ∈ range q₂, |(c k : ℝ)| * |(G k : ℝ)| / 2 ^ 244
      ≤ ∑ _k ∈ range q₂, (2 ^ 17 * 2 ^ 63 : ℝ) / 2 ^ 244 := by
        refine sum_le_sum fun k hk ↦ ?_
        have hk' := mem_range.mp hk
        have h1 : |(c k : ℝ)| ≤ 2 ^ 17 := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs]
          exact_mod_cast hc k hk'
        have h2 : |(G k : ℝ)| ≤ 2 ^ 63 := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs]
          exact_mod_cast hG k hk'
        exact div_le_div_of_nonneg_right (mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
          (by positivity)
    _ = (q₂ : ℝ) * (2 ^ 17 * 2 ^ 63) / 2 ^ 244 := by
        rw [sum_const, card_range, nsmul_eq_mul]
        ring
    _ ≤ (151 : ℝ) * (2 ^ 17 * 2 ^ 63) / 2 ^ 244 := by
        gcongr
        exact_mod_cast hq
    _ ≤ 1 / 2 ^ 156 := by norm_num

set_option exponentiation.threshold 1024 in
/-- The error of a factor row with the `conv` conversion rows: at most `2 ^ -156`. -/
theorem abs_sub_factorRow_conv_le {M' α₁ Rb Glit : ℕ} {R D cp cn g : ℕ → ℕ}
    (hGlit : Glit = thetaCosLiteral ∨ Glit = thetaSinLiteral) (hg : ∀ k < 151, g k < 302)
    (approx : ℝ) {n : ℕ} (hn : n < 613)
    (happrox : approx = ∑ m ∈ range M', ∑ l ∈ range 150,
      (signedSlot 224 l (D m) : ℝ) / 2 ^ 120 * ((((R m : ℤ) - α₁ : ℤ) : ℝ) / 2 ^ 62) *
        ∑ k ∈ range 151, (signedSlot 840 k (thetaConvRow l) : ℝ) / 2 ^ 600 *
          (((cp k : ℤ) - cn k : ℤ) : ℝ) *
            ((signedSlot 352 n (slot (352 * 613) (g k) Glit) : ℝ) / 2 ^ 62))
    (hDrow : ∀ m < M', D m < 2 ^ (224 * 150))
    (hD : ∀ m < M', ∀ l < 150, (signedSlot 224 l (D m)).natAbs ≤ 2 ^ 125)
    (hR : ∀ m < M', ((R m : ℤ) - α₁).natAbs ≤ Rb) (hRb : M' * Rb < 2 ^ 98)
    (hc : ∀ k < 151, ((cp k : ℤ) - cn k).natAbs ≤ 2 ^ 17) :
    |approx - (signedSlot 352 n (factorRow 224 150 M' α₁ R D 840 151 thetaConvRow
        600 352 613 (2 ^ 272)
        cp cn fun k ↦ slot (352 * 613) (g k) Glit) : ℝ) / 2 ^ 244| ≤
      1 / 2 ^ 156 := by
  have hG : ∀ n < 613, ∀ k < 151,
      (signedSlot 352 n (slot (352 * 613) (g k) Glit)).natAbs ≤ 2 ^ 63 := by
    intro n hn k hk
    rcases hGlit with rfl | rfl
    · exact (natAbs_signedSlot_thetaRow_le (hg k hk) hn).1
    · exact (natAbs_signedSlot_thetaRow_le (hg k hk) hn).2
  have h₁ : 2 * M' * Rb * 2 ^ 125 < 2 ^ 224 := by
    calc 2 * M' * Rb * 2 ^ 125 = M' * Rb * 2 ^ 126 := by ring
      _ < 2 ^ 98 * 2 ^ 126 := Nat.mul_lt_mul_of_pos_right hRb (by positivity)
      _ = 2 ^ 224 := by norm_num
  have h₂ : 2 * 150 * (M' * Rb * 2 ^ 125) * 2 ^ 601 < 2 ^ 840 := by
    calc 2 * 150 * (M' * Rb * 2 ^ 125) * 2 ^ 601 = M' * Rb * (300 * 2 ^ 125 * 2 ^ 601) := by ring
      _ < 2 ^ 98 * (300 * 2 ^ 125 * 2 ^ 601) := Nat.mul_lt_mul_of_pos_right hRb (by positivity)
      _ < 2 ^ 840 := by norm_num
  exact (abs_sub_signedSlot_factorRow_le (Db := 2 ^ 125) (Kb := 2 ^ 601) (cb := 2 ^ 17) approx hn
    happrox hDrow (fun l _ ↦ slot_lt _ _ _) (fun k _ ↦ slot_lt _ _ _) hD hR
    (fun l hl k hk ↦ by
      rw [show signedSlot 840 k (thetaConvRow l) = conversionNumerator 150 l k from
        signedSlot_conversionLiteral150 ⟨l, hl⟩ ⟨k, hk⟩]
      exact (Int.natAbs_natCast _).le.trans (conversionNumerator_le hl k))
    hc hG (by norm_num) h₁ h₂ (by norm_num) (by norm_num)).trans
    (sum_thirdStage_le (by norm_num) hc (hG n hn))

set_option exponentiation.threshold 1024 in
/-- The error of a factor row with the `qcn` conversion rows: at most `2 ^ -156`. -/
theorem abs_sub_factorRow_qcn_le {M' α₁ Rb Glit : ℕ} {R D cp cn g : ℕ → ℕ}
    (hGlit : Glit = thetaCosLiteral ∨ Glit = thetaSinLiteral) (hg : ∀ k < 150, g k < 302)
    (approx : ℝ) {n : ℕ} (hn : n < 613)
    (happrox : approx = ∑ m ∈ range M', ∑ l ∈ range 150,
      (signedSlot 224 l (D m) : ℝ) / 2 ^ 120 * ((((R m : ℤ) - α₁ : ℤ) : ℝ) / 2 ^ 62) *
        ∑ k ∈ range 150, (signedSlot 856 k (quotientConversionRow150 l) : ℝ) / 2 ^ 600 *
          (((cp k : ℤ) - cn k : ℤ) : ℝ) *
            ((signedSlot 352 n (slot (352 * 613) (g k) Glit) : ℝ) / 2 ^ 62))
    (hDrow : ∀ m < M', D m < 2 ^ (224 * 150))
    (hD : ∀ m < M', ∀ l < 150, (signedSlot 224 l (D m)).natAbs ≤ 2 ^ 125)
    (hR : ∀ m < M', ((R m : ℤ) - α₁).natAbs ≤ Rb) (hRb : M' * Rb < 2 ^ 98)
    (hc : ∀ k < 150, ((cp k : ℤ) - cn k).natAbs ≤ 2 ^ 17) :
    |approx - (signedSlot 352 n (factorRow 224 150 M' α₁ R D 856 150 quotientConversionRow150
        600 352 613 (2 ^ 272)
        cp cn fun k ↦ slot (352 * 613) (g k) Glit) : ℝ) / 2 ^ 244| ≤
      1 / 2 ^ 156 := by
  have hG : ∀ n < 613, ∀ k < 150,
      (signedSlot 352 n (slot (352 * 613) (g k) Glit)).natAbs ≤ 2 ^ 63 := by
    intro n hn k hk
    rcases hGlit with rfl | rfl
    · exact (natAbs_signedSlot_thetaRow_le (hg k hk) hn).1
    · exact (natAbs_signedSlot_thetaRow_le (hg k hk) hn).2
  have h₁ : 2 * M' * Rb * 2 ^ 125 < 2 ^ 224 := by
    calc 2 * M' * Rb * 2 ^ 125 = M' * Rb * 2 ^ 126 := by ring
      _ < 2 ^ 98 * 2 ^ 126 := Nat.mul_lt_mul_of_pos_right hRb (by positivity)
      _ = 2 ^ 224 := by norm_num
  have h₂ : 2 * 150 * (M' * Rb * 2 ^ 125) * 2 ^ 618 < 2 ^ 856 := by
    calc 2 * 150 * (M' * Rb * 2 ^ 125) * 2 ^ 618 = M' * Rb * (300 * 2 ^ 125 * 2 ^ 618) := by ring
      _ < 2 ^ 98 * (300 * 2 ^ 125 * 2 ^ 618) := Nat.mul_lt_mul_of_pos_right hRb (by positivity)
      _ < 2 ^ 856 := by norm_num
  exact (abs_sub_signedSlot_factorRow_le (Db := 2 ^ 125) (Kb := 2 ^ 618) (cb := 2 ^ 17) approx hn
    happrox hDrow (fun l _ ↦ slot_lt _ _ _) (fun k _ ↦ slot_lt _ _ _) hD hR
    (fun l hl k hk ↦ by
      rw [(signedSlot_quotientConversionRow150 ⟨l, hl⟩ hk).1, Int.natAbs_natCast]
      exact (signedSlot_quotientConversionRow150 ⟨l, hl⟩ hk).2.le)
    hc hG (by norm_num) h₁ h₂ (by norm_num) (by norm_num)).trans
    (sum_thirdStage_le (by norm_num) hc (hG n hn))

set_option exponentiation.threshold 1024 in
/-- The error of a factor row with the `swq` conversion rows: at most `2 ^ -156`. -/
theorem abs_sub_factorRow_swq_le {M' α₁ Rb Glit : ℕ} {R D cp cn g : ℕ → ℕ}
    (hGlit : Glit = thetaCosLiteral ∨ Glit = thetaSinLiteral) (hg : ∀ k < 150, g k < 302)
    (approx : ℝ) {n : ℕ} (hn : n < 613)
    (happrox : approx = ∑ m ∈ range M', ∑ l ∈ range 150,
      (signedSlot 224 l (D m) : ℝ) / 2 ^ 120 * ((((R m : ℤ) - α₁ : ℤ) : ℝ) / 2 ^ 62) *
        ∑ k ∈ range 150, (signedSlot 240 k (thetaSwirlRow l) : ℝ) / 2 ^ 0 *
          (((cp k : ℤ) - cn k : ℤ) : ℝ) *
            ((signedSlot 352 n (slot (352 * 613) (g k) Glit) : ℝ) / 2 ^ 62))
    (hDrow : ∀ m < M', D m < 2 ^ (224 * 150))
    (hD : ∀ m < M', ∀ l < 150, (signedSlot 224 l (D m)).natAbs ≤ 2 ^ 125)
    (hR : ∀ m < M', ((R m : ℤ) - α₁).natAbs ≤ Rb) (hRb : M' * Rb < 2 ^ 98)
    (hc : ∀ k < 150, ((cp k : ℤ) - cn k).natAbs ≤ 2 ^ 17) :
    |approx - (signedSlot 352 n (factorRow 224 150 M' α₁ R D 240 150 thetaSwirlRow
        0 352 613 (2 ^ 272)
        cp cn fun k ↦ slot (352 * 613) (g k) Glit) : ℝ) / 2 ^ 244| ≤
      1 / 2 ^ 156 := by
  have hG : ∀ n < 613, ∀ k < 150,
      (signedSlot 352 n (slot (352 * 613) (g k) Glit)).natAbs ≤ 2 ^ 63 := by
    intro n hn k hk
    rcases hGlit with rfl | rfl
    · exact (natAbs_signedSlot_thetaRow_le (hg k hk) hn).1
    · exact (natAbs_signedSlot_thetaRow_le (hg k hk) hn).2
  have h₁ : 2 * M' * Rb * 2 ^ 125 < 2 ^ 224 := by
    calc 2 * M' * Rb * 2 ^ 125 = M' * Rb * 2 ^ 126 := by ring
      _ < 2 ^ 98 * 2 ^ 126 := Nat.mul_lt_mul_of_pos_right hRb (by positivity)
      _ = 2 ^ 224 := by norm_num
  have h₂ : 2 * 150 * (M' * Rb * 2 ^ 125) * 2 < 2 ^ 240 := by
    calc 2 * 150 * (M' * Rb * 2 ^ 125) * 2 = M' * Rb * (300 * 2 ^ 125 * 2) := by ring
      _ < 2 ^ 98 * (300 * 2 ^ 125 * 2) := Nat.mul_lt_mul_of_pos_right hRb (by positivity)
      _ < 2 ^ 240 := by norm_num
  exact (abs_sub_signedSlot_factorRow_le (Db := 2 ^ 125) (Kb := 2) (cb := 2 ^ 17) approx hn
    happrox hDrow (fun l _ ↦ slot_lt _ _ _) (fun k _ ↦ slot_lt _ _ _) hD hR
    (fun l hl k hk ↦ by
      rw [thetaSwirlRow, signedSlot_swirlQuotientRow150 ⟨l, hl⟩ hk, Int.natAbs_natCast]
      unfold swirlQuotientWeight
      split_ifs <;> norm_num)
    hc hG (by norm_num) h₁ h₂ (by norm_num) (by norm_num)).trans
    (sum_thirdStage_le (by norm_num) hc (hG n hn))

set_option exponentiation.threshold 1024 in
/-- The error of a factor row with the `id` conversion rows: at most `2 ^ -156`. -/
theorem abs_sub_factorRow_id_le {M' α₁ Rb Glit : ℕ} {R D cp cn g : ℕ → ℕ}
    (hGlit : Glit = thetaCosLiteral ∨ Glit = thetaSinLiteral) (hg : ∀ k < 150, g k < 302)
    (approx : ℝ) {n : ℕ} (hn : n < 613)
    (happrox : approx = ∑ m ∈ range M', ∑ l ∈ range 150,
      (signedSlot 224 l (D m) : ℝ) / 2 ^ 120 * ((((R m : ℤ) - α₁ : ℤ) : ℝ) / 2 ^ 62) *
        ∑ k ∈ range 150, (signedSlot 240 k (thetaIdentityRow l) : ℝ) / 2 ^ 0 *
          (((cp k : ℤ) - cn k : ℤ) : ℝ) *
            ((signedSlot 352 n (slot (352 * 613) (g k) Glit) : ℝ) / 2 ^ 62))
    (hDrow : ∀ m < M', D m < 2 ^ (224 * 150))
    (hD : ∀ m < M', ∀ l < 150, (signedSlot 224 l (D m)).natAbs ≤ 2 ^ 125)
    (hR : ∀ m < M', ((R m : ℤ) - α₁).natAbs ≤ Rb) (hRb : M' * Rb < 2 ^ 98)
    (hc : ∀ k < 150, ((cp k : ℤ) - cn k).natAbs ≤ 2 ^ 17) :
    |approx - (signedSlot 352 n (factorRow 224 150 M' α₁ R D 240 150 thetaIdentityRow
        0 352 613 (2 ^ 272)
        cp cn fun k ↦ slot (352 * 613) (g k) Glit) : ℝ) / 2 ^ 244| ≤
      1 / 2 ^ 156 := by
  have hG : ∀ n < 613, ∀ k < 150,
      (signedSlot 352 n (slot (352 * 613) (g k) Glit)).natAbs ≤ 2 ^ 63 := by
    intro n hn k hk
    rcases hGlit with rfl | rfl
    · exact (natAbs_signedSlot_thetaRow_le (hg k hk) hn).1
    · exact (natAbs_signedSlot_thetaRow_le (hg k hk) hn).2
  have h₁ : 2 * M' * Rb * 2 ^ 125 < 2 ^ 224 := by
    calc 2 * M' * Rb * 2 ^ 125 = M' * Rb * 2 ^ 126 := by ring
      _ < 2 ^ 98 * 2 ^ 126 := Nat.mul_lt_mul_of_pos_right hRb (by positivity)
      _ = 2 ^ 224 := by norm_num
  have h₂ : 2 * 150 * (M' * Rb * 2 ^ 125) * 1 < 2 ^ 240 := by
    calc 2 * 150 * (M' * Rb * 2 ^ 125) * 1 = M' * Rb * (300 * 2 ^ 125 * 1) := by ring
      _ < 2 ^ 98 * (300 * 2 ^ 125 * 1) := Nat.mul_lt_mul_of_pos_right hRb (by positivity)
      _ < 2 ^ 240 := by norm_num
  exact (abs_sub_signedSlot_factorRow_le (Db := 2 ^ 125) (Kb := 1) (cb := 2 ^ 17) approx hn
    happrox hDrow (fun l _ ↦ slot_lt _ _ _) (fun k _ ↦ slot_lt _ _ _) hD hR
    (fun l hl k hk ↦ by
      rw [thetaIdentityRow, signedSlot_identityRow150 ⟨l, hl⟩ hk]
      split_ifs <;> norm_num)
    hc hG (by norm_num) h₁ h₂ (by norm_num) (by norm_num)).trans
    (sum_thirdStage_le (by norm_num) hc (hG n hn))

end NavierStokes.SpectralProfile
