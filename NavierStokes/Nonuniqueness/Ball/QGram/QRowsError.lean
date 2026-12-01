/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.QRowsSound
public import NavierStokes.Nonuniqueness.Ball.QGram.TrigVectors
public import NavierStokes.Nonuniqueness.Ball.QTables.QBudget

/-!
# The error of the compensation-entry rows

The doubled two-sided row `qHat u v s` on the grid `2 ^ (-52)` stands for the angular sum
`P_s(θ) = trigSum 300 (qHat u v s / 2 ^ 52) (entryIsSin s) θ`. It is two-sided
(`isTwoSided_qHat`) and equals `2 ∑ₙ gₙ / 2 ^ 52 · Θₙ(θ)` with the angular modes `Θₙ` of the
entry (`trigSum_qHat`). At `t = u π / (2 v)` it lies within
`εQ = qRowsError ≤ 8 · 10 ^ (-14)` of twice the entry `∑ₘ ∑ₙ qₘₙ ρₘ(t) Θₙ(θ)` for every `θ`
(`abs_trigSum_qHat_sub_le`). The error of each coefficient `gₙ` is the final rounding
`2 ^ (-53)` plus, for each radial mode, the rounding `2 ^ (-65)` of the coefficient and the error
`rhoError = 2 ^ (-49) + 2400 · 2 ^ (-72)` of the rounded radial mode; summed with the budget
`∑ₘ ∑ₙ |qₘₙ| ≤ 12` and doubled, this gives `qRowsError`. The largest parts are
`24 · 2 ^ (-49) ≈ 4.3 · 10 ^ (-14)` from the radial modes and `300 · 2 ^ (-53) ≈ 3.3 · 10 ^ (-14)`
from the final rounding.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics NavierStokes.SpectralProfile Finset

/-! ### The angular sums of the rows -/

/-- A shifted coefficient row contributes only after its offset; reindexing the weighted sum removes
the leading zeros, including the empty result when the offset exceeds the range. -/
theorem sum_shiftRow_mul (k : ℕ) (c : ℕ → ℤ) (F : ℕ → ℝ) {N : ℕ} :
    ∑ q ∈ range N, (shiftRow k c q : ℝ) * F q = ∑ x ∈ range (N - k), (c x : ℝ) * F (k + x) := by
  -- For `N < k` every shifted entry below `N` is `0` and the right side is empty.
  by_cases hk : k ≤ N
  swap
  · rw [Nat.sub_eq_zero_of_le (by omega), range_zero, sum_empty]
    exact sum_eq_zero fun q hq ↦ by
      rw [mem_range] at hq
      unfold shiftRow
      rw [ite_eq_right (by omega)]
      simp
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [sum_range_add, Nat.add_sub_cancel_left]
  have h0 : ∑ q ∈ range k, (shiftRow k c q : ℝ) * F q = 0 := sum_eq_zero fun q hq ↦ by
    rw [mem_range] at hq
    unfold shiftRow
    rw [ite_eq_right (by omega)]
    simp
  rw [h0, zero_add]
  refine sum_congr rfl fun x _ ↦ ?_
  unfold shiftRow
  rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]

/-- Any summation range reaching position 298 reduces a sparse even-position row to its 150 original
coefficients at indices `2*n`. -/
theorem sum_evenRow_mul (g : ℕ → ℤ) (F : ℕ → ℝ) {M : ℕ} (hM : 299 ≤ M) :
    ∑ x ∈ range M, (evenRow g x : ℝ) * F x = ∑ n ∈ range 150, (g n : ℝ) * F (2 * n) := by
  have hz : ∀ K, 299 ≤ K → ∑ x ∈ range K, (evenRow g x : ℝ) * F x =
      ∑ x ∈ range 299, (evenRow g x : ℝ) * F x := fun K hK ↦ by
    rw [← sum_range_add_sum_Ico _ hK]
    have h0 : ∑ x ∈ Ico 299 K, (evenRow g x : ℝ) * F x = 0 := sum_eq_zero fun x hx ↦ by
      rw [evenRow_eq_zero g (mem_Ico.mp hx).1]
      simp
    rw [h0, add_zero]
  rw [hz M hM, ← hz 300 (by norm_num), show (300 : ℕ) = 2 * 150 from rfl, sum_range_mul_eq]
  refine sum_congr rfl fun y hy ↦ ?_
  rw [mem_range] at hy
  rw [sum_range_succ, sum_range_one]
  unfold evenRow
  rw [ite_eq_left (show (0 + 2 * y) % 2 = 0 ∧ (0 + 2 * y) / 2 < 150 by omega),
    ite_eq_right (show ¬((1 + 2 * y) % 2 = 0 ∧ (1 + 2 * y) / 2 < 150) by omega),
    show (0 + 2 * y) / 2 = y by omega, zero_add]
  simp

/-- Reflection of the argument preserves cosine and negates sine, exactly cancelling the two-sided
row's reflection sign. -/
theorem trigSign_mul_neg (b : Bool) (x : ℝ) :
    (if b then (-1 : ℝ) else 1) * trigFun b (-x) = trigFun b x := by
  cases b <;> simp [trigFun, Real.sin_neg, Real.cos_neg]

/-- **The angular sum of a doubled two-sided row.** -/
theorem trigSum_twoSidedRow (b : Bool) {f0 : ℕ} (hf0 : f0 ≤ 2) (g : ℕ → ℤ) (θ : ℝ) :
    trigSum 300 (fun x ↦ (twoSidedRow b f0 g x : ℝ) / 2 ^ 52) b θ =
      2 * ∑ n ∈ range 150, (g n : ℝ) / 2 ^ 52 * trigFun b ((2 * n + f0 : ℝ) * θ) := by
  have e1 : trigSum 300 (fun x ↦ (twoSidedRow b f0 g x : ℝ) / 2 ^ 52) b θ =
      (∑ q ∈ range 601, (shiftRow (300 + f0) (evenRow g) q : ℝ) * trigFun b (trigArg 300 q θ) +
        (if b then (-1 : ℝ) else 1) * ∑ q ∈ range 601,
          (shiftRow (2 - f0) (evenRow fun n ↦ g (149 - n)) q : ℝ) *
            trigFun b (trigArg 300 q θ)) / 2 ^ 52 := by
    unfold trigSum
    rw [mul_sum, ← sum_add_distrib, sum_div]
    refine sum_congr rfl fun q _ ↦ ?_
    unfold twoSidedRow
    push_cast
    ring
  rw [e1, sum_shiftRow_mul (300 + f0) _ _,
    sum_evenRow_mul _ _ (show 299 ≤ 601 - (300 + f0) by omega),
    sum_shiftRow_mul (2 - f0) _ _,
    sum_evenRow_mul _ _ (show 299 ≤ 601 - (2 - f0) by omega)]
  have hA : ∀ n : ℕ, trigFun b (trigArg 300 (300 + f0 + 2 * n) θ) =
      trigFun b ((2 * n + f0 : ℝ) * θ) := by
    intro n
    have h : trigArg 300 (300 + f0 + 2 * n) θ = (2 * n + f0 : ℝ) * θ := by
      unfold trigArg
      push_cast
      ring
    rw [h]
  have hB : ∑ n ∈ range 150, (g (149 - n) : ℝ) * trigFun b (trigArg 300 (2 - f0 + 2 * n) θ) =
      ∑ n ∈ range 150, (g n : ℝ) * trigFun b (-((2 * n + f0 : ℝ) * θ)) := by
    conv_lhs => rw [← sum_range_reflect]
    refine sum_congr rfl fun n hn ↦ ?_
    rw [mem_range] at hn
    have hcast : ((2 - f0 + 2 * (150 - 1 - n) : ℕ) : ℝ) = 300 - (2 * n + f0) := by
      have h : 2 - f0 + 2 * (150 - 1 - n) + (2 * n + f0) = 300 := by omega
      have h' : ((2 - f0 + 2 * (150 - 1 - n) : ℕ) : ℝ) + ((2 * n + f0 : ℕ) : ℝ) = 300 := by
        exact_mod_cast h
      have h'' : ((2 * n + f0 : ℕ) : ℝ) = 2 * n + f0 := by push_cast; ring
      linarith
    have harg : trigArg 300 (2 - f0 + 2 * (150 - 1 - n)) θ = -((2 * n + f0 : ℝ) * θ) := by
      unfold trigArg
      rw [hcast]
      ring
    rw [show 149 - (150 - 1 - n) = n by omega, harg]
  have hC : (if b then (-1 : ℝ) else 1) *
      ∑ n ∈ range 150, (g n : ℝ) * trigFun b (-((2 * n + f0 : ℝ) * θ)) =
      ∑ n ∈ range 150, (g n : ℝ) * trigFun b ((2 * n + f0 : ℝ) * θ) := by
    rw [mul_sum]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [mul_left_comm, trigSign_mul_neg]
  rw [hB, hC]
  simp only [hA]
  rw [← two_mul, mul_div_assoc, sum_div]
  exact congrArg (2 * ·) (sum_congr rfl fun n _ ↦ by ring)

/-- The sine/cosine choice and frequency offset of each of the six stored entries reproduce its
compensation angular mode. -/
theorem trigFun_freq_eq (s : Fin 6) (n : ℕ) (θ : ℝ) :
    trigFun (entryIsSin s) ((2 * n + freqOffset s : ℝ) * θ) = compensationAngularMode s n θ := by
  fin_cases s <;> simp [trigFun, entryIsSin, freqOffset, compensationAngularMode]

/-- **The angular sum of a row.** `P_s(θ) = 2 ∑ₙ gₙ / 2 ^ 52 · Θₙ(θ)` with the angular modes
`Θₙ` of the entry. -/
theorem trigSum_qHat (u v : ℕ) (s : Fin 6) (θ : ℝ) :
    trigSum 300 (fun x ↦ (qHat u v s x : ℝ) / 2 ^ 52) (entryIsSin s) θ =
      2 * ∑ n ∈ range 150, (gCoeff u v s n : ℝ) / 2 ^ 52 * compensationAngularMode s n θ := by
  unfold qHat
  rw [trigSum_twoSidedRow _ (freqOffset_le s)]
  simp only [trigFun_freq_eq]

/-- **The rows are two-sided:** symmetric for the cosine entries, antisymmetric for the sine
entries. -/
theorem isTwoSided_qHat (u v : ℕ) (s : Fin 6) :
    IsTwoSided 300 (entryIsSin s) fun x ↦ (qHat u v s x : ℝ) := by
  intro q hq
  change (qHat u v s (600 - q) : ℝ) =
    if entryIsSin s then -(qHat u v s q : ℝ) else (qHat u v s q : ℝ)
  rw [qHat_reflect u v s (by omega)]
  cases entryIsSin s <;> simp

/-! ### The error -/

/-- The error of a rounded radial mode: `2 ^ (-49)` for the rounding to the grid `2 ^ (-48)` and
`2400 · 2 ^ (-72)` for the powers of the rotation. -/
def rhoError : ℝ := 1 / 2 ^ 49 + 2400 / 2 ^ 72

/-- The bound `εQ` on `|P_s(θ) - 2 Q_s(r, θ)|`. -/
def qRowsError : ℝ := 2 * (150 / 2 ^ 53 + 12 * rhoError + 45000 * (rhoError + 1) / 2 ^ 65)

/-- The combined radial, coefficient and final-row rounding budget for doubled compensation-entry
sums is at most `8 * 10^(-14)`. -/
theorem qRowsError_le : qRowsError ≤ 8 / 10 ^ 14 := by
  unfold qRowsError rhoError
  norm_num

/-- The radial-mode error budget is nonnegative, allowing its use as a uniform coefficientwise
tolerance. -/
theorem rhoError_nonneg : 0 ≤ rhoError := by
  unfold rhoError
  positivity

/-- For a positive denominator and radial index below 300, the 48-bit radial value approximates the
mode at `uπ/(2v)` within the rotation-and-rounding budget `rhoError`. -/
theorem abs_rhoVal_sub_le {u v : ℕ} (hv : 0 < v) (s : Fin 6) {m : ℕ} (hm : m < 300) :
    |(rhoVal u v s m : ℝ) / 2 ^ 48 -
        compensationRadialMode s m (u * Real.pi / (2 * v))| ≤ rhoError := by
  have h1 := abs_zShift_sub_le 24 (by norm_num) (compensationModeApprox 72 s m u v)
  have h2 := abs_compensationModeApprox_sub_le (P := 72) (by norm_num) s (m := m) (u := u) hv
    (le_trans (by omega : 8 * (2 * m + 2) ≤ 4800) (by norm_num))
  have hm' : (4 * (2 * (m : ℝ) + 2)) ≤ 2400 := by
    have : (m : ℝ) ≤ 299 := by exact_mod_cast (by omega : m ≤ 299)
    linarith
  have e : (rhoVal u v s m : ℝ) / 2 ^ 48 - compensationRadialMode s m (u * Real.pi / (2 * v)) =
      ((zShift 24 (compensationModeApprox 72 s m u v) : ℝ) -
          (compensationModeApprox 72 s m u v : ℝ) / 2 ^ 24) / 2 ^ 48 +
        ((compensationModeApprox 72 s m u v : ℝ) -
          2 ^ 72 * compensationRadialMode s m (u * Real.pi / (2 * v))) / 2 ^ 72 := by
    unfold rhoVal
    field_simp
    ring
  have hA : |((zShift 24 (compensationModeApprox 72 s m u v) : ℝ) -
      (compensationModeApprox 72 s m u v : ℝ) / 2 ^ 24) / 2 ^ 48| ≤ 1 / 2 ^ 49 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48), div_le_iff₀ (by positivity)]
    calc _ ≤ 1 / 2 := h1
      _ = 1 / 2 ^ 49 * 2 ^ 48 := by norm_num
  have hB : |((compensationModeApprox 72 s m u v : ℝ) -
      2 ^ 72 * compensationRadialMode s m (u * Real.pi / (2 * v))) / 2 ^ 72| ≤
        2400 / 2 ^ 72 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 72)]
    exact div_le_div_of_nonneg_right (h2.trans hm') (by positivity)
  rw [e, rhoError]
  exact (abs_add_le _ _).trans (add_le_add hA hB)

/-- Rounding a published coefficient from scale `2^128` to `2^64` changes its real value by at most
half a `2^(-64)` unit. -/
theorem abs_qRound_sub_le (s : Fin 6) (m n : ℕ) :
    |(qRound s m n : ℝ) / 2 ^ 64 - (qNum s m n : ℝ) / 2 ^ 128| ≤ 1 / 2 ^ 65 := by
  have h := abs_zShift_sub_le 64 (by norm_num) (qNum s m n)
  have e : (qRound s m n : ℝ) / 2 ^ 64 - (qNum s m n : ℝ) / 2 ^ 128 =
      ((zShift 64 (qNum s m n) : ℝ) - (qNum s m n : ℝ) / 2 ^ 64) / 2 ^ 64 := by
    unfold qRound
    field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64), div_le_iff₀ (by positivity)]
  calc _ ≤ 1 / 2 := h
    _ = 1 / 2 ^ 65 * 2 ^ 64 := by norm_num

/-- **The error of one coefficient.** -/
theorem abs_gCoeff_sub_le {u v : ℕ} (hv : 0 < v) (s : Fin 6) (n : ℕ) :
    |(gCoeff u v s n : ℝ) / 2 ^ 52 - ∑ m ∈ range 300, (qNum s m n : ℝ) / 2 ^ 128 *
        compensationRadialMode s m (u * Real.pi / (2 * v))| ≤
      1 / 2 ^ 53 + ∑ m ∈ range 300,
        (rhoError * (|(qNum s m n : ℝ)| / 2 ^ 128 + 1 / 2 ^ 65) + 1 / 2 ^ 65) := by
  obtain ⟨S, hS⟩ : ∃ S, ∑ m ∈ range 300, rhoVal u v s m * qRound s m n = S := ⟨_, rfl⟩
  have h1 : |(gCoeff u v s n : ℝ) / 2 ^ 52 - (S : ℝ) / 2 ^ 112| ≤ 1 / 2 ^ 53 := by
    have h := abs_zShift_sub_le 60 (by norm_num) S
    have e : (gCoeff u v s n : ℝ) / 2 ^ 52 - (S : ℝ) / 2 ^ 112 =
        ((zShift 60 S : ℝ) - (S : ℝ) / 2 ^ 60) / 2 ^ 52 := by
      unfold gCoeff
      rw [hS]
      field_simp
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 52), div_le_iff₀ (by positivity)]
    calc _ ≤ 1 / 2 := h
      _ = 1 / 2 ^ 53 * 2 ^ 52 := by norm_num
  have h2 : (S : ℝ) / 2 ^ 112 = ∑ m ∈ range 300,
      (rhoVal u v s m : ℝ) / 2 ^ 48 * ((qRound s m n : ℝ) / 2 ^ 64) := by
    rw [← hS]
    push_cast
    rw [sum_div]
    refine sum_congr rfl fun m _ ↦ ?_
    field_simp
  have h3 : |∑ m ∈ range 300, (rhoVal u v s m : ℝ) / 2 ^ 48 * ((qRound s m n : ℝ) / 2 ^ 64) -
      ∑ m ∈ range 300, (qNum s m n : ℝ) / 2 ^ 128 *
        compensationRadialMode s m (u * Real.pi / (2 * v))| ≤
      ∑ m ∈ range 300, (rhoError * (|(qNum s m n : ℝ)| / 2 ^ 128 + 1 / 2 ^ 65) + 1 / 2 ^ 65) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm ↦ ?_)
    have ha := abs_rhoVal_sub_le (u := u) hv s (mem_range.mp hm)
    have hb := abs_qRound_sub_le s m n
    have hρ := abs_compensationRadialMode_le_one s m (u * Real.pi / (2 * v))
    have hc : |(qNum s m n : ℝ) / 2 ^ 128| = |(qNum s m n : ℝ)| / 2 ^ 128 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 128)]
    have hb' : |(qRound s m n : ℝ) / 2 ^ 64| ≤ |(qNum s m n : ℝ)| / 2 ^ 128 + 1 / 2 ^ 65 := by
      have := abs_sub_abs_le_abs_sub ((qRound s m n : ℝ) / 2 ^ 64) ((qNum s m n : ℝ) / 2 ^ 128)
      linarith
    calc |(rhoVal u v s m : ℝ) / 2 ^ 48 * ((qRound s m n : ℝ) / 2 ^ 64) -
          (qNum s m n : ℝ) / 2 ^ 128 * compensationRadialMode s m (u * Real.pi / (2 * v))|
        = |((rhoVal u v s m : ℝ) / 2 ^ 48 - compensationRadialMode s m (u * Real.pi / (2 * v))) *
            ((qRound s m n : ℝ) / 2 ^ 64) + compensationRadialMode s m (u * Real.pi / (2 * v)) *
              ((qRound s m n : ℝ) / 2 ^ 64 - (qNum s m n : ℝ) / 2 ^ 128)| := by
          congr 1
          ring
      _ ≤ |(rhoVal u v s m : ℝ) / 2 ^ 48 - compensationRadialMode s m (u * Real.pi / (2 * v))| *
            |(qRound s m n : ℝ) / 2 ^ 64| +
          |compensationRadialMode s m (u * Real.pi / (2 * v))| *
            |(qRound s m n : ℝ) / 2 ^ 64 - (qNum s m n : ℝ) / 2 ^ 128| := by
          rw [← abs_mul, ← abs_mul]
          exact abs_add_le _ _
      _ ≤ rhoError * (|(qNum s m n : ℝ)| / 2 ^ 128 + 1 / 2 ^ 65) + 1 * (1 / 2 ^ 65) :=
          add_le_add (mul_le_mul ha hb' (abs_nonneg _) rhoError_nonneg)
            (mul_le_mul hρ hb (abs_nonneg _) zero_le_one)
      _ = rhoError * (|(qNum s m n : ℝ)| / 2 ^ 128 + 1 / 2 ^ 65) + 1 / 2 ^ 65 := by ring
  rw [h2] at h1
  exact (abs_sub_le _ _ _).trans (add_le_add h1 h3)

/-- The normalized published entry is its explicit 300-by-150 radial/angular expansion with
coefficients decoded from the `2^128` integer grid. -/
theorem normalizedEntry_eq_sum (s : Fin 6) (t θ : ℝ) :
    publishedCompensation.normalizedEntry s t θ = ∑ m ∈ range 300, ∑ n ∈ range 150,
      (qNum s m n : ℝ) / 2 ^ 128 * compensationRadialMode s m t *
        compensationAngularMode s n θ := by
  unfold CompensationCoefficients.normalizedEntry
  rw [Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [publishedCompensation_coefficient_qNum]

/-- **The error of the compensation-entry rows.** At `t = u π / (2 v)`, `v > 0`, the angular sum
`P_s(θ)` of row `s` lies within `qRowsError` of twice the entry at every `θ`. -/
theorem abs_trigSum_qHat_sub_le {u v : ℕ} (hv : 0 < v) (s : Fin 6) (θ : ℝ) :
    |trigSum 300 (fun x ↦ (qHat u v s x : ℝ) / 2 ^ 52) (entryIsSin s) θ -
        2 * publishedCompensation.normalizedEntry s (u * Real.pi / (2 * v)) θ| ≤
      qRowsError := by
  rw [trigSum_qHat, normalizedEntry_eq_sum]
  have hswap : ∑ m ∈ range 300, ∑ n ∈ range 150, (qNum s m n : ℝ) / 2 ^ 128 *
      compensationRadialMode s m (u * Real.pi / (2 * v)) * compensationAngularMode s n θ =
      ∑ n ∈ range 150, (∑ m ∈ range 300, (qNum s m n : ℝ) / 2 ^ 128 *
        compensationRadialMode s m (u * Real.pi / (2 * v))) * compensationAngularMode s n θ := by
    rw [sum_comm]
    exact sum_congr rfl fun n _ ↦ (sum_mul _ _ _).symm
  rw [hswap, ← mul_sub, ← sum_sub_distrib]
  have hterm : ∀ n ∈ range 150, |(gCoeff u v s n : ℝ) / 2 ^ 52 * compensationAngularMode s n θ -
      (∑ m ∈ range 300, (qNum s m n : ℝ) / 2 ^ 128 *
        compensationRadialMode s m (u * Real.pi / (2 * v))) * compensationAngularMode s n θ| ≤
      1 / 2 ^ 53 + ∑ m ∈ range 300,
        (rhoError * (|(qNum s m n : ℝ)| / 2 ^ 128 + 1 / 2 ^ 65) + 1 / 2 ^ 65) := by
    intro n _
    rw [← sub_mul, abs_mul]
    calc _ ≤ |(gCoeff u v s n : ℝ) / 2 ^ 52 - ∑ m ∈ range 300, (qNum s m n : ℝ) / 2 ^ 128 *
            compensationRadialMode s m (u * Real.pi / (2 * v))| * 1 :=
          mul_le_mul_of_nonneg_left (abs_compensationAngularMode_le_one s n θ) (abs_nonneg _)
      _ ≤ _ := by
          rw [mul_one]
          exact abs_gCoeff_sub_le hv s n
  have hK : ∑ n ∈ range 150, ∑ m ∈ range 300, |(qNum s m n : ℝ)| ≤ 12 * 2 ^ 128 := by
    rw [sum_comm]
    exact sum_abs_qNum_le s
  have e : ∀ n, ∑ m ∈ range 300,
      (rhoError * (|(qNum s m n : ℝ)| / 2 ^ 128 + 1 / 2 ^ 65) + 1 / 2 ^ 65) =
      rhoError / 2 ^ 128 * ∑ m ∈ range 300, |(qNum s m n : ℝ)| +
        ∑ _m ∈ range 300, (rhoError + 1) / 2 ^ 65 := by
    intro n
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun m _ ↦ by ring
  have hX : rhoError / 2 ^ 128 * ∑ n ∈ range 150, ∑ m ∈ range 300, |(qNum s m n : ℝ)| ≤
      12 * rhoError := by
    calc _ ≤ rhoError / 2 ^ 128 * (12 * 2 ^ 128) :=
          mul_le_mul_of_nonneg_left hK (div_nonneg rhoError_nonneg (by positivity))
      _ = 12 * rhoError := by field_simp
  calc |2 * ∑ n ∈ range 150, ((gCoeff u v s n : ℝ) / 2 ^ 52 * compensationAngularMode s n θ -
        (∑ m ∈ range 300, (qNum s m n : ℝ) / 2 ^ 128 *
          compensationRadialMode s m (u * Real.pi / (2 * v))) * compensationAngularMode s n θ)|
      = 2 * |∑ n ∈ range 150, ((gCoeff u v s n : ℝ) / 2 ^ 52 * compensationAngularMode s n θ -
        (∑ m ∈ range 300, (qNum s m n : ℝ) / 2 ^ 128 *
          compensationRadialMode s m (u * Real.pi / (2 * v))) *
            compensationAngularMode s n θ)| := by
        rw [abs_mul, abs_two]
    _ ≤ 2 * ∑ n ∈ range 150, (1 / 2 ^ 53 + ∑ m ∈ range 300,
          (rhoError * (|(qNum s m n : ℝ)| / 2 ^ 128 + 1 / 2 ^ 65) + 1 / 2 ^ 65)) := by
        gcongr
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)
    _ = 2 * (150 / 2 ^ 53 + rhoError / 2 ^ 128 *
          ∑ n ∈ range 150, ∑ m ∈ range 300, |(qNum s m n : ℝ)| +
            45000 * (rhoError + 1) / 2 ^ 65) := by
        rw [sum_add_distrib, sum_congr rfl fun n _ ↦ e n, sum_add_distrib, ← mul_sum]
        simp only [sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ qRowsError := by
        unfold qRowsError
        linarith

/-- **The size of the angular sums.** `|P_s(θ)| ≤ ∑ₓ |qHat u v s x| / 2 ^ 52` for every `θ`. -/
theorem abs_trigSum_qHat_le (u v : ℕ) (s : Fin 6) (θ : ℝ) :
    |trigSum 300 (fun x ↦ (qHat u v s x : ℝ) / 2 ^ 52) (entryIsSin s) θ| ≤
      (∑ x ∈ range 601, |(qHat u v s x : ℝ)|) / 2 ^ 52 := by
  refine (abs_trigSum_le_sum_abs _ _ _ _).trans (le_of_eq ?_)
  rw [sum_div]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 52)]

end NavierStokes.Nonuniqueness.Ball
