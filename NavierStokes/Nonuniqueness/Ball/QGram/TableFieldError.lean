/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.TableRounding
public import NavierStokes.Nonuniqueness.Ball.QGram.NodeFieldError
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The table kernel at a node against the exact fields and tables

The rows of the table kernel are `w_{iτ} = u_{iτ} - c p_{iτ}` rounded to `2 ^ (-56)` (`wCoeff`),
where `u_{iτ}` is the part of type `τ` of component `i` of `∑_I P_iI ψ_I` (`qPartCoeff`), `p` the
table rows (`601` slots on the grid `2 ^ (-48)`, frequency `0` at slot `300`) and
`c = ⌊√(2π) 2 ^ 60⌋`. A product of a two-sided entry row and a field row is the sum of their
convolution, of the type of the exclusive or of their types, so for two-sided entry rows the
cosine sum of the cosine part plus the sine sum of the sine part of component `i` is
`∑_I P_iI ψ_I` itself (`trigSum_qPartReal_add`). With `|c / 2 ^ 60 - √(2π)| ≤ 2 ^ (-60)`
(`abs_sqrtTwoPiFixed_sub_le`, from the bounds of `π` to twenty digits), component `i` of the
field of the rows `w` is within `799 / 2 ^ 56 + |T_i| / 2 ^ 60` of `∑_I P_iI ψ_I - √(2π) T_i`,
`T` the table field (`abs_wTrig_sub_le`). With the errors `εQ`, `εψ`, `εt` of the entry, field
and table rows it is within `tableRowErr εQ εψ εt α γ τ` of the exact
`X_i = 2 cψ ∑_j E_ij f_j - √(2π) t_i` (`tableTarget`, `abs_wTrig_sub_tableTarget_le`).

The rows `w` are within `1 + 3 Dp γ + 642 Dt` units of their reflections when the field rows are
within `Dp` units and the table rows within `Dt` units of theirs and `∑_x |P_s(x)| ≤ γ 2 ^ 52`
(`abs_wCoeff_reflect_le`): the convolution of a two-sided entry row with the two-sided part of a
field row is two-sided, and the convolution with the other part is at most `Dp γ / 2 ^ 57` per
slot.

Pointwise `|W^a W^b - X^a X^b| ≤ s_a |W^b| + s_b |W^a| + s_a s_b`, and `∑_i |W_i| ≤ ω` for rows
with `∑ |w| ≤ ω 2 ^ 56`; integrating against `sin θ` (`abs_integral_sum_mul_sub_le_of_sup`) and
adding the rounding errors of the kernel (`abs_tablePair_sub_integral_le`), the kernel value
`R / 2 ^ 104 + (π / 2) P / 2 ^ 112` of a pair of fields is within
`tableNodeErr = tableRoundErr ωa ωb Dw + 2 (s_a ωb + s_b ωa + 3 s_a s_b)` of
`∫₀^π ∑_i X^a_i X^b_i sin θ dθ` (`abs_tablePair_sub_le`, `abs_tablePair_sub_le_of_reflect`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open Real Finset CAS.Numerics

/-! ### The parts of the rows of a field -/

/-- The part of type `τ` of component `i` of `∑_I P_iI ψ_I` (`799` slots, grid `2 ^ (-108)`) on
the line. -/
def qPartReal (Qc : Fin 6 → ℕ → ℤ) (pc : Fin 3 → ℕ → ℤ) (i : Fin 3) (τ : Bool) (x : ℕ) : ℝ :=
  (qPartCoeff Qc pc i τ x : ℝ) / 2 ^ 108

/-- The convolution of a field row with an entry row on the line is the convolution of the
integer rows on the grid `2 ^ (-108)`. -/
theorem trigConv_fieldReal_entryReal (pc : Fin 3 → ℕ → ℤ) (Qc : Fin 6 → ℕ → ℤ) (I : Fin 3)
    (s : Fin 6) (x : ℕ) :
    trigConv 99 300 (fieldReal pc I) (entryReal Qc s) x =
      (zConv 601 199 (Qc s) (pc I) x : ℝ) / 2 ^ 108 := by
  unfold trigConv zConv fieldReal entryReal
  rw [show 2 * 99 + 1 = 199 from rfl, show 2 * 300 + 1 = 601 from rfl, sum_comm]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [sum_div]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases h : j + l = x
  · rw [ite_eq_left h, ite_eq_left (by omega)]
    ring
  · rw [ite_eq_right h, ite_eq_right (by omega), zero_div]

/-- Reversing the two trigonometric types leaves their product sign equal to the integer sign used
by the kernel. -/
theorem trigSign_comm_zSign (s t : Bool) : trigSign t s = (zSign s t : ℝ) := by
  cases s <;> cases t <;> simp [trigSign, zSign]

/-- The product of an entry row and a field row as a sum of `799` slots, with the convolution of
the entry row with the field row. -/
theorem entryTrig_mul_fieldTrig {Qc : Fin 6 → ℕ → ℤ}
    (hQ : ∀ s, IsTwoSided 300 (entryIsSin s) fun x ↦ (Qc s x : ℝ)) (pc : Fin 3 → ℕ → ℤ)
    (s : Fin 6) (I : Fin 3) (θ : ℝ) :
    entryTrig Qc s θ * fieldTrig pc I θ = trigSum 399 (fun x ↦
      ((zSign (entryIsSin s) (compIsSin I) * zConv 601 199 (Qc s) (pc I) x : ℤ) : ℝ) / 2 ^ 108)
        (entryIsSin s != compIsSin I) θ := by
  rw [mul_comm]
  unfold fieldTrig entryTrig
  rw [trigSum_mul_trigSum (isTwoSided_entryReal hQ s), const_mul_trigSum,
    show (99 + 300 : ℕ) = 399 from rfl, bne_comm]
  refine trigSum_congr (fun x _ ↦ ?_) _ θ
  rw [trigConv_fieldReal_entryReal, trigSign_comm_zSign]
  push_cast
  ring

/-- **The parts of the rows of a field.** For two-sided entry rows, the cosine sum of the cosine
part of component `i` of `∑_I P_iI ψ_I` plus the sine sum of its sine part is row `i` of the
entry rows applied to the frame components of the field. -/
theorem trigSum_qPartReal_add {Qc : Fin 6 → ℕ → ℤ}
    (hQ : ∀ s, IsTwoSided 300 (entryIsSin s) fun x ↦ (Qc s x : ℝ)) (pc : Fin 3 → ℕ → ℤ)
    (i : Fin 3) (θ : ℝ) :
    trigSum 399 (qPartReal Qc pc i false) false θ + trigSum 399 (qPartReal Qc pc i true) true θ =
      nodeRow Qc pc i θ := by
  have h : ∀ I : Fin 3, entryTrig Qc (compensationSlot i I) θ * fieldTrig pc I θ =
      ∑ τ : Bool, trigSum 399 (fun x ↦ if (entryIsSin (compensationSlot i I) != compIsSin I) = τ
        then ((zSign (entryIsSin (compensationSlot i I)) (compIsSin I) *
          zConv 601 199 (Qc (compensationSlot i I)) (pc I) x : ℤ) : ℝ) / 2 ^ 108 else 0) τ θ :=
    fun I ↦ by rw [entryTrig_mul_fieldTrig hQ, trigSum_eq_sum_bool]
  have hq : ∀ τ : Bool, ∑ I : Fin 3, trigSum 399 (fun x ↦
      if (entryIsSin (compensationSlot i I) != compIsSin I) = τ
        then ((zSign (entryIsSin (compensationSlot i I)) (compIsSin I) *
          zConv 601 199 (Qc (compensationSlot i I)) (pc I) x : ℤ) : ℝ) / 2 ^ 108 else 0) τ θ =
      trigSum 399 (qPartReal Qc pc i τ) τ θ := fun τ ↦ by
    rw [← trigSum_sum]
    congr 1
    funext x
    unfold qPartReal qPartCoeff
    push_cast
    rw [sum_div]
    refine sum_congr rfl fun I _ ↦ ?_
    split_ifs
    · rfl
    · rw [zero_div]
  unfold nodeRow
  rw [sum_congr rfl fun I _ ↦ h I, sum_comm, sum_congr rfl fun τ _ ↦ hq τ, Fintype.sum_bool,
    add_comm]

/-! ### The table rows -/

/-- Component `i` of a table field: the cosine sum of its cosine row plus the sine sum of its
sine row (`601` slots each on the grid `2 ^ (-48)`). -/
def tableTrig (tc : Fin 3 → Bool → ℕ → ℤ) (i : Fin 3) (θ : ℝ) : ℝ :=
  trigSum 300 (fun q ↦ (tc i false q : ℝ) / 2 ^ 48) false θ +
    trigSum 300 (fun q ↦ (tc i true q : ℝ) / 2 ^ 48) true θ

/-- The table rows at the slots of the rows `w` give the same sums. -/
theorem trigSum_tableShift (tc : Fin 3 → Bool → ℕ → ℤ) (i : Fin 3) (τ : Bool) (θ : ℝ) :
    trigSum 399 (fun x ↦ (tableShift tc i τ x : ℝ) / 2 ^ 48) τ θ =
      trigSum 300 (fun q ↦ (tc i τ q : ℝ) / 2 ^ 48) τ θ := by
  unfold trigSum
  rw [show 2 * 399 + 1 = 99 + (601 + 99) from rfl, sum_range_add, sum_range_add,
    show 2 * 300 + 1 = 601 from rfl]
  have h1 : ∑ x ∈ range 99, (tableShift tc i τ x : ℝ) / 2 ^ 48 * trigFun τ (trigArg 399 x θ) =
      0 := sum_eq_zero fun x hx ↦ by
    rw [mem_range] at hx
    unfold tableShift
    rw [ite_eq_right (by omega)]
    simp
  have h3 : ∑ x ∈ range 99, (tableShift tc i τ (99 + (601 + x)) : ℝ) / 2 ^ 48 *
      trigFun τ (trigArg 399 (99 + (601 + x)) θ) = 0 := sum_eq_zero fun x _ ↦ by
    unfold tableShift
    rw [ite_eq_right (by omega)]
    simp
  rw [h1, h3, zero_add, add_zero]
  refine sum_congr rfl fun q hq ↦ ?_
  rw [mem_range] at hq
  dsimp only
  unfold tableShift
  rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
  congr 2
  unfold trigArg
  push_cast
  ring

/-- `⌊√(2π) 2 ^ 60⌋ / 2 ^ 60` is within `2 ^ (-60)` of `√(2π)`. -/
theorem abs_sqrtTwoPiFixed_sub_le : |(sqrtTwoPiFixed : ℝ) / 2 ^ 60 - √(2 * π)| ≤ 1 / 2 ^ 60 := by
  have hlo : (sqrtTwoPiFixed : ℝ) / 2 ^ 60 ≤ √(2 * π) := by
    refine Real.le_sqrt_of_sq_le ?_
    calc ((sqrtTwoPiFixed : ℝ) / 2 ^ 60) ^ 2 ≤ 2 * 3.14159265358979323846 := by
          unfold sqrtTwoPiFixed
          norm_num
      _ ≤ 2 * π := by linarith [pi_gt_d20]
  have hhi : √(2 * π) ≤ ((sqrtTwoPiFixed : ℝ) + 1) / 2 ^ 60 := by
    refine Real.sqrt_le_iff.mpr ⟨by unfold sqrtTwoPiFixed; norm_num, ?_⟩
    calc 2 * π ≤ 2 * 3.14159265358979323847 := by linarith [pi_lt_d20]
      _ ≤ (((sqrtTwoPiFixed : ℝ) + 1) / 2 ^ 60) ^ 2 := by
          unfold sqrtTwoPiFixed
          norm_num
  rw [abs_le]
  constructor
  · rw [add_div] at hhi
    linarith
  · linarith [show (0 : ℝ) < 1 / 2 ^ 60 by positivity]

/-- `√(2π) ≤ 2.51`. -/
theorem sqrt_two_pi_le : √(2 * π) ≤ 251 / 100 := by
  refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
  linarith [pi_lt_d2]

/-! ### The rows `w` -/

/-- Rounding the rows `w` from `2 ^ (-108)` to `2 ^ (-56)`. -/
theorem abs_wCoeff_sub_le (Qc : Fin 6 → ℕ → ℤ) (pc : Fin 3 → ℕ → ℤ)
    (tc : Fin 3 → Bool → ℕ → ℤ) (i : Fin 3) (τ : Bool) {x : ℕ} (hx : x < 799) :
    |wReal (wCoeff Qc pc tc) i τ x - (qPartReal Qc pc i τ x -
      (sqrtTwoPiFixed : ℝ) / 2 ^ 60 * ((tableShift tc i τ x : ℝ) / 2 ^ 48))| ≤ 1 / 2 ^ 57 := by
  have h := abs_zShift_scaled_sub_le 52 56 108 57 (by norm_num) rfl rfl
    (qPartCoeff Qc pc i τ x - sqrtTwoPiFixed * tableShift tc i τ x)
  have e : qPartReal Qc pc i τ x -
      (sqrtTwoPiFixed : ℝ) / 2 ^ 60 * ((tableShift tc i τ x : ℝ) / 2 ^ 48) =
      ((qPartCoeff Qc pc i τ x - sqrtTwoPiFixed * tableShift tc i τ x : ℤ) : ℝ) / 2 ^ 108 := by
    unfold qPartReal
    push_cast
    ring
  rw [e]
  unfold wReal wCoeff
  rw [ite_eq_left hx]
  exact h

/-- Sums are linear in the coefficients. -/
theorem trigSum_sub_sub_mul (K : ℕ) (a b e : ℕ → ℝ) (c : ℝ) (s : Bool) (θ : ℝ) :
    trigSum K (fun x ↦ a x - (b x - c * e x)) s θ =
      trigSum K a s θ - (trigSum K b s θ - c * trigSum K e s θ) := by
  unfold trigSum
  rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun q _ ↦ by ring

/-- **The rows `w` against the field and the table.** Component `i` of the field of the rows
`w` is within `799 / 2 ^ 56 + |T_i| / 2 ^ 60` of `∑_I P_iI ψ_I - √(2π) T_i`, `T` the table. -/
theorem abs_wTrig_sub_le {Qc : Fin 6 → ℕ → ℤ}
    (hQ : ∀ s, IsTwoSided 300 (entryIsSin s) fun x ↦ (Qc s x : ℝ)) (pc : Fin 3 → ℕ → ℤ)
    (tc : Fin 3 → Bool → ℕ → ℤ) (i : Fin 3) (θ : ℝ) :
    |wTrig (wCoeff Qc pc tc) i θ - (nodeRow Qc pc i θ - √(2 * π) * tableTrig tc i θ)| ≤
      799 / 2 ^ 56 + |tableTrig tc i θ| / 2 ^ 60 := by
  set d : Bool → ℕ → ℝ := fun τ x ↦ wReal (wCoeff Qc pc tc) i τ x - (qPartReal Qc pc i τ x -
    (sqrtTwoPiFixed : ℝ) / 2 ^ 60 * ((tableShift tc i τ x : ℝ) / 2 ^ 48)) with hd
  have hw : ∀ τ, trigSum 399 (wReal (wCoeff Qc pc tc) i τ) τ θ = trigSum 399 (d τ) τ θ +
      (trigSum 399 (qPartReal Qc pc i τ) τ θ - (sqrtTwoPiFixed : ℝ) / 2 ^ 60 *
        trigSum 300 (fun q ↦ (tc i τ q : ℝ) / 2 ^ 48) τ θ) := fun τ ↦ by
    rw [hd, trigSum_sub_sub_mul, trigSum_tableShift]
    ring
  have hdτ : ∀ τ, |trigSum 399 (d τ) τ θ| ≤ 799 / 2 ^ 57 := fun τ ↦ by
    refine (abs_trigSum_le_sum_abs _ _ _ _).trans ?_
    calc _ ≤ ∑ _x ∈ range (2 * 399 + 1), (1 / 2 ^ 57 : ℝ) := sum_le_sum fun x hx ↦
          abs_wCoeff_sub_le Qc pc tc i τ (by simpa using hx)
      _ = 799 / 2 ^ 57 := by
          rw [sum_const, card_range, nsmul_eq_mul]
          norm_num
  have hT := mul_le_mul_of_nonneg_right abs_sqrtTwoPiFixed_sub_le (abs_nonneg (tableTrig tc i θ))
  rw [← abs_mul] at hT
  have e : wTrig (wCoeff Qc pc tc) i θ - (nodeRow Qc pc i θ - √(2 * π) * tableTrig tc i θ) =
      trigSum 399 (d false) false θ + trigSum 399 (d true) true θ -
        ((sqrtTwoPiFixed : ℝ) / 2 ^ 60 - √(2 * π)) * tableTrig tc i θ := by
    rw [← trigSum_qPartReal_add hQ, wTrig, hw, hw, tableTrig]
    ring
  rw [e]
  have h0 := hdτ false
  have h1 := hdτ true
  rw [abs_le] at h0 h1 hT ⊢
  constructor <;> nlinarith [h0.1, h0.2, h1.1, h1.2, hT.1, hT.2]

/-! ### The reflections of the rows `w` -/

/-- A centered coefficient convolution is additive in its first row, with both input windows fixed.
-/
theorem trigConv_add_left (K K' : ℕ) {u u₁ u₂ : ℕ → ℝ} (v : ℕ → ℝ)
    (h : ∀ j, u j = u₁ j + u₂ j) (q : ℕ) :
    trigConv K K' u v q = trigConv K K' u₁ v q + trigConv K K' u₂ v q := by
  unfold trigConv
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [h j]
  split_ifs <;> ring

/-- A slot of a convolution is at most the sup of the first vector times `∑ |·|` of the
second. -/
theorem abs_trigConv_le (K K' : ℕ) {a : ℕ → ℝ} (v : ℕ → ℝ) {M : ℝ}
    (ha : ∀ j < 2 * K + 1, |a j| ≤ M) (q : ℕ) :
    |trigConv K K' a v q| ≤ M * ∑ l ∈ range (2 * K' + 1), |v l| := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (ha 0 (by omega))
  unfold trigConv
  rw [sum_comm, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ ↦ ?_)
  by_cases hl : l ≤ q
  · have hc : ∀ j, (j + l = q) ↔ (q - l = j) := fun j ↦ by omega
    simp only [hc]
    rw [sum_ite_eq]
    split_ifs with hj
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (ha _ (mem_range.mp hj)) (abs_nonneg _)
    · simp only [abs_zero]
      positivity
  · rw [sum_eq_zero fun j _ ↦ ite_eq_right (by omega : ¬(j + l = q)), abs_zero]
    positivity

/-- A numerator reflection defect bounded by `Dp` gives a reflection-opposite real coefficient
bounded by `Dp*2^-57`, after normalization and halving. -/
theorem abs_antiPart_fieldReal_le' {p : Fin 3 → ℕ → ℤ} {Dp : ℝ}
    (hp : ∀ I, ∀ q < 199, |(p I q : ℝ) -
      (if compIsSin I then -(p I (198 - q) : ℝ) else (p I (198 - q) : ℝ))| ≤ Dp)
    (I : Fin 3) {q : ℕ} (hq : q < 199) :
    |antiPart 99 (compIsSin I) (fieldReal p I) q| ≤ Dp / 2 ^ 57 := by
  have e : antiPart 99 (compIsSin I) (fieldReal p I) q = ((p I q : ℝ) -
      (if compIsSin I then -(p I (198 - q) : ℝ) else (p I (198 - q) : ℝ))) / 2 ^ 57 := by
    unfold antiPart trigReflect fieldReal
    rw [show 2 * 99 - q = 198 - q by omega]
    split_ifs <;> ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 57)]
  exact div_le_div_of_nonneg_right (hp I q hq) (by positivity)

/-- An entry numerator mass bound at 52-bit precision descends to the corresponding absolute-mass
bound on its real coefficients. -/
theorem sum_abs_entryReal_le {Qc : Fin 6 → ℕ → ℤ} {γ : ℝ}
    (hγ : ∀ s, ∑ x ∈ range 601, |(Qc s x : ℝ)| ≤ γ * 2 ^ 52) (s : Fin 6) :
    ∑ x ∈ range (2 * 300 + 1), |entryReal Qc s x| ≤ γ := by
  have e : ∑ x ∈ range (2 * 300 + 1), |entryReal Qc s x| =
      (∑ x ∈ range 601, |(Qc s x : ℝ)|) / 2 ^ 52 := by
    rw [sum_div]
    exact sum_congr rfl fun x _ ↦ by
      rw [entryReal, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 52)]
  rw [e, div_le_iff₀ (by positivity)]
  exact hγ s

/-- The convolution of a two-sided entry row with a field row within `Dp` units of its
reflection is within `Dp γ / 2 ^ 56` of its reflection. -/
theorem abs_trigConv_reflect_le {Qc : Fin 6 → ℕ → ℤ}
    (hQ : ∀ s, IsTwoSided 300 (entryIsSin s) fun x ↦ (Qc s x : ℝ)) {pc : Fin 3 → ℕ → ℤ}
    {γ Dp : ℝ} (hγ : ∀ s, ∑ x ∈ range 601, |(Qc s x : ℝ)| ≤ γ * 2 ^ 52)
    (hp : ∀ I, ∀ q < 199, |(pc I q : ℝ) -
      (if compIsSin I then -(pc I (198 - q) : ℝ) else (pc I (198 - q) : ℝ))| ≤ Dp)
    (I : Fin 3) (s : Fin 6) {x : ℕ} (hx : x < 799) :
    |trigConv 99 300 (fieldReal pc I) (entryReal Qc s) x -
      (if compIsSin I != entryIsSin s then -trigConv 99 300 (fieldReal pc I) (entryReal Qc s)
        (798 - x) else trigConv 99 300 (fieldReal pc I) (entryReal Qc s) (798 - x))| ≤
      Dp * γ / 2 ^ 56 := by
  set a := antiPart 99 (compIsSin I) (fieldReal pc I) with ha_def
  have hsplit := trigConv_add_left 99 300 (u₁ := symPart 99 (compIsSin I) (fieldReal pc I))
    (u₂ := a) (entryReal Qc s) fun j ↦ (symPart_add_antiPart 99 (compIsSin I) _ j).symm
  have hsym := isTwoSided_trigConv (isTwoSided_symPart 99 (compIsSin I) (fieldReal pc I))
    (isTwoSided_entryReal hQ s) x (by omega)
  rw [show 2 * (99 + 300) - x = 798 - x by omega] at hsym
  have ha : ∀ y, |trigConv 99 300 a (entryReal Qc s) y| ≤ Dp / 2 ^ 57 * γ := fun y ↦
    (abs_trigConv_le 99 300 (entryReal Qc s) (fun j hj ↦ abs_antiPart_fieldReal_le' hp I
      (by omega)) y).trans (mul_le_mul_of_nonneg_left (sum_abs_entryReal_le hγ s)
        ((abs_nonneg _).trans (abs_antiPart_fieldReal_le' hp I (q := 0) (by norm_num))))
  rw [hsplit x, hsplit (798 - x), hsym]
  set C := trigConv 99 300 (symPart 99 (compIsSin I) (fieldReal pc I)) (entryReal Qc s) x
  set A := trigConv 99 300 a (entryReal Qc s) x
  set B := trigConv 99 300 a (entryReal Qc s) (798 - x)
  have h1 : |A| ≤ Dp / 2 ^ 57 * γ := ha x
  have h2 : |B| ≤ Dp / 2 ^ 57 * γ := ha (798 - x)
  have e : Dp * γ / 2 ^ 56 = Dp / 2 ^ 57 * γ + Dp / 2 ^ 57 * γ := by ring
  rw [e]
  split_ifs
  · rw [show C + A - -(-C + B) = A + B by ring]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · rw [show C + A - (C + B) = A - B by ring]
    exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- The part of type `τ` of a transformed field component is the sum of the matching signed
field-entry convolutions; products of the opposite type are excluded. -/
theorem qPartReal_eq_sum (Qc : Fin 6 → ℕ → ℤ) (pc : Fin 3 → ℕ → ℤ) (i : Fin 3) (τ : Bool)
    (y : ℕ) :
    qPartReal Qc pc i τ y = ∑ I : Fin 3,
      if (entryIsSin (compensationSlot i I) != compIsSin I) = τ then
        (zSign (entryIsSin (compensationSlot i I)) (compIsSin I) : ℝ) *
          trigConv 99 300 (fieldReal pc I) (entryReal Qc (compensationSlot i I)) y
      else 0 := by
  unfold qPartReal qPartCoeff
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun I _ ↦ ?_
  split_ifs
  · rw [trigConv_fieldReal_entryReal]
    ring
  · rw [zero_div]

/-- The signed reflection defect of a finite sum is the sum of the signed reflection defects, for
either reflection type. -/
theorem reflect_sum_sub {ι : Type*} (S : Finset ι) (τ : Bool) (f g : ι → ℝ) :
    ∑ I ∈ S, f I - (if τ then -∑ I ∈ S, g I else ∑ I ∈ S, g I) =
      ∑ I ∈ S, (f I - if τ then -g I else g I) := by
  cases τ
  · simp only [Bool.false_eq_true, ↓reduceIte, sum_sub_distrib]
  · simp only [↓reduceIte, sum_sub_distrib, sum_neg_distrib]

/-- The parts of `∑_I P_iI ψ_I` are within `3 Dp γ / 2 ^ 56` of their reflections. -/
theorem abs_qPartReal_reflect_le {Qc : Fin 6 → ℕ → ℤ}
    (hQ : ∀ s, IsTwoSided 300 (entryIsSin s) fun x ↦ (Qc s x : ℝ)) {pc : Fin 3 → ℕ → ℤ}
    {γ Dp : ℝ} (hγ : ∀ s, ∑ x ∈ range 601, |(Qc s x : ℝ)| ≤ γ * 2 ^ 52)
    (hp : ∀ I, ∀ q < 199, |(pc I q : ℝ) -
      (if compIsSin I then -(pc I (198 - q) : ℝ) else (pc I (198 - q) : ℝ))| ≤ Dp)
    (i : Fin 3) (τ : Bool) {x : ℕ} (hx : x < 799) :
    |qPartReal Qc pc i τ x -
      (if τ then -qPartReal Qc pc i τ (798 - x) else qPartReal Qc pc i τ (798 - x))| ≤
        3 * (Dp * γ / 2 ^ 56) := by
  rw [qPartReal_eq_sum, qPartReal_eq_sum, reflect_sum_sub]
  have hD : 0 ≤ Dp * γ / 2 ^ 56 := (abs_nonneg _).trans
    (abs_trigConv_reflect_le hQ hγ hp 0 0 (x := 0) (by norm_num))
  calc _ ≤ ∑ _I : Fin 3, Dp * γ / 2 ^ 56 := (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun I _ ↦ ?_)
    _ = 3 * (Dp * γ / 2 ^ 56) := by simp
  by_cases h : (entryIsSin (compensationSlot i I) != compIsSin I) = τ
  · rw [ite_eq_left h, ite_eq_left h]
    have hT : (compIsSin I != entryIsSin (compensationSlot i I)) = τ := by rw [bne_comm]; exact h
    have hc := abs_trigConv_reflect_le hQ hγ hp I (compensationSlot i I) hx
    rw [hT] at hc
    have hz := abs_zSign (entryIsSin (compensationSlot i I)) (compIsSin I)
    have hz' : |(zSign (entryIsSin (compensationSlot i I)) (compIsSin I) : ℝ)| = 1 := by
      rw [← Int.cast_abs, hz, Int.cast_one]
    have e : ∀ (z c c' : ℝ), z * c - (if τ then -(z * c') else z * c') =
        z * (c - if τ then -c' else c') := fun z c c' ↦ by split_ifs <;> ring
    rw [e, abs_mul, hz', one_mul]
    exact hc
  · rw [ite_eq_right h, ite_eq_right h]
    simp only [neg_zero, ite_self, sub_zero, abs_zero]
    exact hD

/-- The table rows at the slots of the rows `w` are within `Dt` units of their reflections when
the table rows are. -/
theorem abs_tableShift_reflect_le {tc : Fin 3 → Bool → ℕ → ℤ} {Dt : ℝ}
    (ht : ∀ i τ, ∀ q < 601, |(tc i τ q : ℝ) -
      (if τ then -(tc i τ (600 - q) : ℝ) else (tc i τ (600 - q) : ℝ))| ≤ Dt)
    (i : Fin 3) (τ : Bool) {x : ℕ} (hx : x < 799) :
    |(tableShift tc i τ x : ℝ) -
      (if τ then -(tableShift tc i τ (798 - x) : ℝ) else (tableShift tc i τ (798 - x) : ℝ))| ≤
        Dt := by
  have hD : 0 ≤ Dt := (abs_nonneg _).trans (ht 0 false 0 (by norm_num))
  unfold tableShift
  by_cases h : 99 ≤ x ∧ x < 700
  · rw [ite_eq_left h, ite_eq_left (show 99 ≤ 798 - x ∧ 798 - x < 700 by omega),
      show 798 - x - 99 = 600 - (x - 99) by omega]
    exact ht i τ (x - 99) (by omega)
  · rw [ite_eq_right h, ite_eq_right (show ¬(99 ≤ 798 - x ∧ 798 - x < 700) by omega)]
    simp only [Int.cast_zero, neg_zero, ite_self, sub_zero, abs_zero]
    exact hD

/-- The fixed multiplier for `√(2π)`, combined with the 48-bit table scale, is bounded by
`642*2^-56`. This is the coefficient multiplying the table reflection defect. -/
theorem sqrtTwoPiFixed_div_le : (sqrtTwoPiFixed : ℝ) / 2 ^ 60 / 2 ^ 48 ≤ 642 / 2 ^ 56 := by
  unfold sqrtTwoPiFixed
  norm_num

/-- **The reflections of the rows `w`.** For two-sided entry rows with `∑ |P_s| ≤ γ 2 ^ 52`,
field rows within `Dp` units of their reflections and table rows within `Dt` units of theirs,
the rows `w` are within `1 + 3 Dp γ + 642 Dt` units of their reflections. -/
theorem abs_wCoeff_reflect_le {Qc : Fin 6 → ℕ → ℤ}
    (hQ : ∀ s, IsTwoSided 300 (entryIsSin s) fun x ↦ (Qc s x : ℝ)) {pc : Fin 3 → ℕ → ℤ}
    {tc : Fin 3 → Bool → ℕ → ℤ} {γ Dp Dt : ℝ}
    (hγ : ∀ s, ∑ x ∈ range 601, |(Qc s x : ℝ)| ≤ γ * 2 ^ 52)
    (hp : ∀ I, ∀ q < 199, |(pc I q : ℝ) -
      (if compIsSin I then -(pc I (198 - q) : ℝ) else (pc I (198 - q) : ℝ))| ≤ Dp)
    (ht : ∀ i τ, ∀ q < 601, |(tc i τ q : ℝ) -
      (if τ then -(tc i τ (600 - q) : ℝ) else (tc i τ (600 - q) : ℝ))| ≤ Dt)
    (i : Fin 3) (τ : Bool) {x : ℕ} (hx : x < 799) :
    |(wCoeff Qc pc tc i τ x : ℝ) -
      (if τ then -(wCoeff Qc pc tc i τ (798 - x) : ℝ) else (wCoeff Qc pc tc i τ (798 - x) : ℝ))| ≤
        1 + 3 * Dp * γ + 642 * Dt := by
  have hD : 0 ≤ Dt := (abs_nonneg _).trans (ht 0 false 0 (by norm_num))
  have hq := abs_qPartReal_reflect_le hQ hγ hp i τ hx
  have hs := abs_tableShift_reflect_le ht i τ hx
  have h1 := abs_wCoeff_sub_le Qc pc tc i τ hx
  have h2 := abs_wCoeff_sub_le Qc pc tc i τ (by omega : 798 - x < 799)
  have hS : (0 : ℝ) ≤ (sqrtTwoPiFixed : ℝ) / 2 ^ 60 := by unfold sqrtTwoPiFixed; norm_num
  have hs' := mul_le_mul_of_nonneg_left hs hS
  rw [← abs_of_nonneg hS, ← abs_mul, abs_of_nonneg hS] at hs'
  have hSD : (sqrtTwoPiFixed : ℝ) / 2 ^ 60 * Dt / 2 ^ 48 ≤ 642 / 2 ^ 56 * Dt := by
    have := mul_le_mul_of_nonneg_right sqrtTwoPiFixed_div_le hD
    calc _ = (sqrtTwoPiFixed : ℝ) / 2 ^ 60 / 2 ^ 48 * Dt := by ring
      _ ≤ _ := this
  have key : |wReal (wCoeff Qc pc tc) i τ x - (if τ then -wReal (wCoeff Qc pc tc) i τ (798 - x)
      else wReal (wCoeff Qc pc tc) i τ (798 - x))| ≤ (1 + 3 * Dp * γ + 642 * Dt) / 2 ^ 56 := by
    unfold qPartReal at hq h1 h2
    cases τ
    · simp only [Bool.false_eq_true, ↓reduceIte] at hq hs' ⊢
      rw [abs_le] at hq hs' h1 h2 ⊢
      constructor <;> nlinarith [hq.1, hq.2, hs'.1, hs'.2, h1.1, h1.2, h2.1, h2.2, hSD]
    · simp only [↓reduceIte] at hq hs' ⊢
      rw [abs_le] at hq hs' h1 h2 ⊢
      constructor <;> nlinarith [hq.1, hq.2, hs'.1, hs'.2, h1.1, h1.2, h2.1, h2.2, hSD]
  have e : (wCoeff Qc pc tc i τ x : ℝ) - (if τ then -(wCoeff Qc pc tc i τ (798 - x) : ℝ)
      else (wCoeff Qc pc tc i τ (798 - x) : ℝ)) = 2 ^ 56 * (wReal (wCoeff Qc pc tc) i τ x -
        (if τ then -wReal (wCoeff Qc pc tc) i τ (798 - x)
          else wReal (wCoeff Qc pc tc) i τ (798 - x))) := by
    unfold wReal
    split_ifs <;> field_simp
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 56)]
  calc _ ≤ 2 ^ 56 * ((1 + 3 * Dp * γ + 642 * Dt) / 2 ^ 56) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by field_simp

/-! ### Pairings of approximated rows -/

/-- The total normalized absolute mass of the six table residual rows bounds the sum of magnitudes
of their three synthesized components at every angle. -/
theorem sum_abs_wTrig_le {w : Fin 3 → Bool → ℕ → ℤ} {ω : ℝ}
    (h : ∑ i : Fin 3, ∑ τ : Bool, ∑ x ∈ range 799, |(w i τ x : ℝ)| ≤ ω * 2 ^ 56) (θ : ℝ) :
    ∑ i, |wTrig w i θ| ≤ ω := by
  refine le_trans (sum_le_sum fun i _ ↦ ?_) (sum_abs_wReal_le h)
  rw [Fintype.sum_bool, add_comm]
  unfold wTrig
  exact (abs_add_le _ _).trans (add_le_add (abs_trigSum_le_sum_abs _ _ _ _)
    (abs_trigSum_le_sum_abs _ _ _ _))

/-- **Pairings of approximated rows, with sup bounds.** If on `[0, π]` the continuous rows `u_a`,
`u_b` are within `s_a`, `s_b` of the continuous rows `v_a`, `v_b` and `∑_i |u_a(i)| ≤ A`,
`∑_i |u_b(i)| ≤ B`, then `∫₀^π ∑_i u_a(i) u_b(i) sin θ dθ` is within
`2 (s_a B + s_b A + 3 s_a s_b)` of `∫₀^π ∑_i v_a(i) v_b(i) sin θ dθ`. -/
theorem abs_integral_sum_mul_sub_le_of_sup {ua ub va vb : Fin 3 → ℝ → ℝ} {sa sb A B : ℝ}
    (hua : ∀ i, Continuous (ua i)) (hub : ∀ i, Continuous (ub i))
    (hva : ∀ i, Continuous (va i)) (hvb : ∀ i, Continuous (vb i))
    (ha : ∀ i, ∀ θ ∈ Set.Icc 0 π, |ua i θ - va i θ| ≤ sa)
    (hb : ∀ i, ∀ θ ∈ Set.Icc 0 π, |ub i θ - vb i θ| ≤ sb)
    (hA : ∀ θ ∈ Set.Icc 0 π, ∑ i, |ua i θ| ≤ A) (hB : ∀ θ ∈ Set.Icc 0 π, ∑ i, |ub i θ| ≤ B) :
    |(∫ θ in (0 : ℝ)..π, (∑ i, ua i θ * ub i θ) * sin θ) -
        ∫ θ in (0 : ℝ)..π, (∑ i, va i θ * vb i θ) * sin θ| ≤
      2 * (sa * B + sb * A + 3 * sa * sb) := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 π := ⟨le_rfl, pi_pos.le⟩
  have hsa : 0 ≤ sa := (abs_nonneg _).trans (ha 0 0 h0)
  have hsb : 0 ≤ sb := (abs_nonneg _).trans (hb 0 0 h0)
  have c1 : Continuous fun θ ↦ (∑ i, ua i θ * ub i θ) * sin θ :=
    (continuous_finsetSum _ fun i _ ↦ (hua i).mul (hub i)).mul continuous_sin
  have c2 : Continuous fun θ ↦ (∑ i, va i θ * vb i θ) * sin θ :=
    (continuous_finsetSum _ fun i _ ↦ (hva i).mul (hvb i)).mul continuous_sin
  have cD : Continuous fun θ ↦
      |(∑ i, ua i θ * ub i θ) * sin θ - (∑ i, va i θ * vb i θ) * sin θ| := (c1.sub c2).abs
  have cR : Continuous fun θ ↦ (sa * B + sb * A + 3 * sa * sb) * sin θ :=
    continuous_const.mul continuous_sin
  have hpt : ∀ θ ∈ Set.Icc 0 π,
      |(∑ i, ua i θ * ub i θ) * sin θ - (∑ i, va i θ * vb i θ) * sin θ| ≤
        (sa * B + sb * A + 3 * sa * sb) * sin θ := by
    intro θ hθ
    have hs := sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    have key : |∑ i, (ua i θ * ub i θ - va i θ * vb i θ)| ≤ sa * B + sb * A + 3 * sa * sb := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ ↦
        abs_mul_sub_mul_le_abs (ha i θ hθ) (hb i θ hθ)).trans ?_)
      have e : ∑ i : Fin 3, (sa * |ub i θ| + sb * |ua i θ| + sa * sb) =
          sa * ∑ i, |ub i θ| + sb * ∑ i, |ua i θ| + 3 * sa * sb := by
        simp only [Fin.sum_univ_three]
        ring
      rw [e]
      have := mul_le_mul_of_nonneg_left (hB θ hθ) hsa
      have := mul_le_mul_of_nonneg_left (hA θ hθ) hsb
      linarith
    rw [← sub_mul, abs_mul, abs_of_nonneg hs, ← sum_sub_distrib]
    exact mul_le_mul_of_nonneg_right key hs
  rw [← intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
  refine (intervalIntegral.abs_integral_le_integral_abs pi_pos.le).trans
    ((intervalIntegral.integral_mono_on pi_pos.le (cD.intervalIntegrable _ _)
      (cR.intervalIntegrable _ _) hpt).trans (le_of_eq ?_))
  rw [intervalIntegral.integral_const_mul, integral_sin, cos_zero, cos_pi]
  ring

/-! ### The node -/

/-- Component `i` of the exact field against the exact table: `2 cψ ∑_j E_ij f_j - √(2π) t_i`. -/
def tableTarget (E : Fin 6 → ℝ → ℝ) (cψ : ℝ) (f : ℝ → Fin 3 → ℝ) (t : Fin 3 → ℝ → ℝ) (i : Fin 3)
    (θ : ℝ) : ℝ :=
  2 * cψ * ∑ j, E (compensationSlot i j) θ * f θ j - √(2 * π) * t i θ

/-- The exact transformed-field-minus-table target is continuous when its compensation entries,
field components and table components are continuous. -/
theorem continuous_tableTarget {E : Fin 6 → ℝ → ℝ} {f : ℝ → Fin 3 → ℝ} {t : Fin 3 → ℝ → ℝ}
    (hE : ∀ s, Continuous (E s)) (hf : ∀ j, Continuous fun θ ↦ f θ j)
    (ht : ∀ i, Continuous (t i)) (cψ : ℝ) (i : Fin 3) : Continuous (tableTarget E cψ f t i) :=
  (continuous_const.mul (continuous_finsetSum _ fun j _ ↦ (hE _).mul (hf j))).sub
    (continuous_const.mul (ht i))

/-- The bound of the distance of a component of the field of the rows `w` to the exact field
against the exact table: the rounding of `w`, the rounding of `√(2π)` against the size `τ + εt`
of the table, the errors of the entry and field rows, and `√(2π)` times the error of the
table. -/
def tableRowErr (εQ εψ εt α γ τ : ℝ) : ℝ :=
  799 / 2 ^ 56 + (τ + εt) / 2 ^ 60 + (εQ * α + 3 * (γ + εQ) * εψ) + √(2 * π) * εt

/-- **The rows `w` against the exact field and table.** -/
theorem abs_wTrig_sub_tableTarget_le {Qc : Fin 6 → ℕ → ℤ}
    (hQ : ∀ s, IsTwoSided 300 (entryIsSin s) fun x ↦ (Qc s x : ℝ)) {pc : Fin 3 → ℕ → ℤ}
    {tc : Fin 3 → Bool → ℕ → ℤ} {E : Fin 6 → ℝ → ℝ} {f : ℝ → Fin 3 → ℝ}
    {t : Fin 3 → ℝ → ℝ} {cψ εQ εψ εt α γ τ : ℝ} {θ : ℝ}
    (hE : ∀ s, |entryTrig Qc s θ - 2 * E s θ| ≤ εQ) (hf : ∀ I, |fieldTrig pc I θ - cψ * f θ I| ≤ εψ)
    (hα : ∑ I, |fieldTrig pc I θ| ≤ α) (hγ : ∀ s, |entryTrig Qc s θ| ≤ γ)
    (ht : ∀ i, |tableTrig tc i θ - t i θ| ≤ εt) (hτ : ∀ i, |t i θ| ≤ τ) (i : Fin 3) :
    |wTrig (wCoeff Qc pc tc) i θ - tableTarget E cψ f t i θ| ≤ tableRowErr εQ εψ εt α γ τ := by
  have h1 := abs_wTrig_sub_le hQ pc tc i θ
  have hT : |tableTrig tc i θ| ≤ τ + εt := by
    have := abs_sub_abs_le_abs_sub (tableTrig tc i θ) (t i θ)
    linarith [ht i, hτ i]
  have h1' : |tableTrig tc i θ| / 2 ^ 60 ≤ (τ + εt) / 2 ^ 60 :=
    div_le_div_of_nonneg_right hT (by positivity)
  have h2 := abs_sum_mul_sub_sum_le (P := fun I ↦ entryTrig Qc (compensationSlot i I) θ)
    (E := fun I ↦ E (compensationSlot i I) θ) (X := fun I ↦ fieldTrig pc I θ)
    (f := fun I ↦ f θ I) (fun I ↦ hE _) hf hα (fun I ↦ hγ _)
  have e2 : ∑ I : Fin 3, 2 * E (compensationSlot i I) θ * (cψ * f θ I) =
      2 * cψ * ∑ j, E (compensationSlot i j) θ * f θ j := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  rw [e2] at h2
  have h3 : |√(2 * π) * tableTrig tc i θ - √(2 * π) * t i θ| ≤ √(2 * π) * εt := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (ht i) (Real.sqrt_nonneg _)
  have e : wTrig (wCoeff Qc pc tc) i θ - tableTarget E cψ f t i θ =
      (wTrig (wCoeff Qc pc tc) i θ - (nodeRow Qc pc i θ - √(2 * π) * tableTrig tc i θ)) +
        (∑ I, entryTrig Qc (compensationSlot i I) θ * fieldTrig pc I θ -
          2 * cψ * ∑ j, E (compensationSlot i j) θ * f θ j) -
        (√(2 * π) * tableTrig tc i θ - √(2 * π) * t i θ) := by
    unfold tableTarget nodeRow
    ring
  rw [e]
  unfold tableRowErr
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- The error bound of the table kernel at a node. -/
def tableNodeErr (εQ εψ εt α β γ τa τb ωa ωb Dw : ℝ) : ℝ :=
  tableRoundErr ωa ωb Dw + 2 * (tableRowErr εQ εψ εt α γ τa * ωb +
    tableRowErr εQ εψ εt β γ τb * ωa +
      3 * tableRowErr εQ εψ εt α γ τa * tableRowErr εQ εψ εt β γ τb)

/-- The table residual coefficient row vanishes at its first excluded slot, 799. This endpoint
supplies the missing boundary term in the sine-moment difference formula. -/
theorem wCoeff_799 (Qc : Fin 6 → ℕ → ℤ) (pc : Fin 3 → ℕ → ℤ) (tc : Fin 3 → Bool → ℕ → ℤ)
    (i : Fin 3) (τ : Bool) : wCoeff Qc pc tc i τ 799 = 0 := by
  unfold wCoeff
  rw [ite_eq_right (by norm_num)]

/-- **The table kernel at a node against the exact fields and tables.** For two-sided entry
rows within `εQ` of twice the exact entries `E`, field rows within `εψ` of `cψ` times the exact
fields, table rows within `εt` of the exact tables `t`, with `∑_I |ψ^a_I| ≤ α`,
`∑_I |ψ^b_I| ≤ β`, `|P_s| ≤ γ` and `|t^a| ≤ τa`, `|t^b| ≤ τb` on `[0, π]`, sums
`∑ |w^a| ≤ ωa 2 ^ 56`, `∑ |w^b| ≤ ωb 2 ^ 56`, and rows `w^b` within `Dw` units of their
reflections, the kernel value `R / 2 ^ 104 + (π / 2) P / 2 ^ 112` is within
`tableNodeErr εQ εψ εt α β γ τa τb ωa ωb Dw` of
`∫₀^π ∑_i X^a_i X^b_i sin θ dθ`, `X_i = 2 cψ ∑_j E_ij f_j - √(2π) t_i`. -/
theorem abs_tablePair_sub_le {Qc : Fin 6 → ℕ → ℤ} {pa pb : Fin 3 → ℕ → ℤ}
    {tca tcb : Fin 3 → Bool → ℕ → ℤ} {E : Fin 6 → ℝ → ℝ} {fa fb : ℝ → Fin 3 → ℝ}
    {ta tb : Fin 3 → ℝ → ℝ} {cψ εQ εψ εt α β γ τa τb ωa ωb Dw : ℝ}
    (hQ : ∀ s, IsTwoSided 300 (entryIsSin s) fun x ↦ (Qc s x : ℝ))
    (hEc : ∀ s, Continuous (E s)) (hfac : ∀ I, Continuous fun θ ↦ fa θ I)
    (hfbc : ∀ I, Continuous fun θ ↦ fb θ I) (htac : ∀ i, Continuous (ta i))
    (htbc : ∀ i, Continuous (tb i))
    (hE : ∀ s, ∀ θ ∈ Set.Icc 0 π, |entryTrig Qc s θ - 2 * E s θ| ≤ εQ)
    (hfa : ∀ I, ∀ θ ∈ Set.Icc 0 π, |fieldTrig pa I θ - cψ * fa θ I| ≤ εψ)
    (hfb : ∀ I, ∀ θ ∈ Set.Icc 0 π, |fieldTrig pb I θ - cψ * fb θ I| ≤ εψ)
    (hα : ∀ θ ∈ Set.Icc 0 π, ∑ I, |fieldTrig pa I θ| ≤ α)
    (hβ : ∀ θ ∈ Set.Icc 0 π, ∑ I, |fieldTrig pb I θ| ≤ β)
    (hγ : ∀ s, ∀ θ ∈ Set.Icc 0 π, |entryTrig Qc s θ| ≤ γ)
    (hta : ∀ i, ∀ θ ∈ Set.Icc 0 π, |tableTrig tca i θ - ta i θ| ≤ εt)
    (htb : ∀ i, ∀ θ ∈ Set.Icc 0 π, |tableTrig tcb i θ - tb i θ| ≤ εt)
    (hτa : ∀ i, ∀ θ ∈ Set.Icc 0 π, |ta i θ| ≤ τa) (hτb : ∀ i, ∀ θ ∈ Set.Icc 0 π, |tb i θ| ≤ τb)
    (hωa : ∑ i : Fin 3, ∑ τ : Bool, ∑ x ∈ range 799, |(wCoeff Qc pa tca i τ x : ℝ)| ≤
      ωa * 2 ^ 56)
    (hωb : ∑ i : Fin 3, ∑ τ : Bool, ∑ x ∈ range 799, |(wCoeff Qc pb tcb i τ x : ℝ)| ≤
      ωb * 2 ^ 56)
    (hDw : ∀ i τ, ∀ x < 799, |(wCoeff Qc pb tcb i τ x : ℝ) -
      (if τ then -(wCoeff Qc pb tcb i τ (798 - x) : ℝ) else (wCoeff Qc pb tcb i τ (798 - x) : ℝ))| ≤
        Dw) :
    |(tablePairRat (wCoeff Qc pa tca) (wCoeff Qc pb tcb) momentFixed48 : ℝ) / 2 ^ 104 +
        π / 2 * (tablePairPi (wCoeff Qc pa tca) (wCoeff Qc pb tcb) : ℝ) / 2 ^ 112 -
      ∫ θ in (0 : ℝ)..π, (∑ i, tableTarget E cψ fa ta i θ * tableTarget E cψ fb tb i θ) *
        sin θ| ≤ tableNodeErr εQ εψ εt α β γ τa τb ωa ωb Dw := by
  have hround := abs_tablePair_sub_integral_le (fun k _ ↦ abs_momentFixed48_sub_le k)
    (wCoeff_799 Qc pb tcb) hωa hωb hDw
  have hint := abs_integral_sum_mul_sub_le_of_sup (continuous_wTrig (wCoeff Qc pa tca))
    (continuous_wTrig (wCoeff Qc pb tcb)) (continuous_tableTarget hEc hfac htac cψ)
    (continuous_tableTarget hEc hfbc htbc cψ)
    (fun i θ hθ ↦ abs_wTrig_sub_tableTarget_le hQ (fun s ↦ hE s θ hθ) (fun I ↦ hfa I θ hθ)
      (hα θ hθ) (fun s ↦ hγ s θ hθ) (fun i ↦ hta i θ hθ) (fun i ↦ hτa i θ hθ) i)
    (fun i θ hθ ↦ abs_wTrig_sub_tableTarget_le hQ (fun s ↦ hE s θ hθ) (fun I ↦ hfb I θ hθ)
      (hβ θ hθ) (fun s ↦ hγ s θ hθ) (fun i ↦ htb i θ hθ) (fun i ↦ hτb i θ hθ) i)
    (fun θ _ ↦ sum_abs_wTrig_le hωa θ) (fun θ _ ↦ sum_abs_wTrig_le hωb θ)
  unfold tableNodeErr
  calc _ ≤ _ := abs_sub_le _ (∫ θ in (0 : ℝ)..π,
        (∑ i, wTrig (wCoeff Qc pa tca) i θ * wTrig (wCoeff Qc pb tcb) i θ) * sin θ) _
    _ ≤ _ := add_le_add hround hint

/-- A normalized entry coefficient-mass bound gives a uniform pointwise bound on the synthesized
entry at every angle. -/
theorem abs_entryTrig_le_of_sum {Qc : Fin 6 → ℕ → ℤ} {γ : ℝ}
    (hγ : ∀ s, ∑ x ∈ range 601, |(Qc s x : ℝ)| ≤ γ * 2 ^ 52) (s : Fin 6) (θ : ℝ) :
    |entryTrig Qc s θ| ≤ γ :=
  (abs_trigSum_le_sum_abs _ _ _ _).trans (sum_abs_entryReal_le hγ s)

/-- **The table kernel at a node, from the reflections of the rows.** As
`abs_tablePair_sub_le`, with `∑_x |P_s(x)| ≤ γ 2 ^ 52` for the entry rows, the field rows of
the second field within `Dp` units of their reflections and its table rows within `Dt` units of
theirs, so that the rows `w^b` are within `1 + 3 Dp γ + 642 Dt` units of their reflections. -/
theorem abs_tablePair_sub_le_of_reflect {Qc : Fin 6 → ℕ → ℤ} {pa pb : Fin 3 → ℕ → ℤ}
    {tca tcb : Fin 3 → Bool → ℕ → ℤ} {E : Fin 6 → ℝ → ℝ} {fa fb : ℝ → Fin 3 → ℝ}
    {ta tb : Fin 3 → ℝ → ℝ} {cψ εQ εψ εt α β γ τa τb ωa ωb Dp Dt : ℝ}
    (hQ : ∀ s, IsTwoSided 300 (entryIsSin s) fun x ↦ (Qc s x : ℝ))
    (hEc : ∀ s, Continuous (E s)) (hfac : ∀ I, Continuous fun θ ↦ fa θ I)
    (hfbc : ∀ I, Continuous fun θ ↦ fb θ I) (htac : ∀ i, Continuous (ta i))
    (htbc : ∀ i, Continuous (tb i))
    (hE : ∀ s, ∀ θ ∈ Set.Icc 0 π, |entryTrig Qc s θ - 2 * E s θ| ≤ εQ)
    (hfa : ∀ I, ∀ θ ∈ Set.Icc 0 π, |fieldTrig pa I θ - cψ * fa θ I| ≤ εψ)
    (hfb : ∀ I, ∀ θ ∈ Set.Icc 0 π, |fieldTrig pb I θ - cψ * fb θ I| ≤ εψ)
    (hα : ∀ θ ∈ Set.Icc 0 π, ∑ I, |fieldTrig pa I θ| ≤ α)
    (hβ : ∀ θ ∈ Set.Icc 0 π, ∑ I, |fieldTrig pb I θ| ≤ β)
    (hγ : ∀ s, ∑ x ∈ range 601, |(Qc s x : ℝ)| ≤ γ * 2 ^ 52)
    (hta : ∀ i, ∀ θ ∈ Set.Icc 0 π, |tableTrig tca i θ - ta i θ| ≤ εt)
    (htb : ∀ i, ∀ θ ∈ Set.Icc 0 π, |tableTrig tcb i θ - tb i θ| ≤ εt)
    (hτa : ∀ i, ∀ θ ∈ Set.Icc 0 π, |ta i θ| ≤ τa) (hτb : ∀ i, ∀ θ ∈ Set.Icc 0 π, |tb i θ| ≤ τb)
    (hωa : ∑ i : Fin 3, ∑ τ : Bool, ∑ x ∈ range 799, |(wCoeff Qc pa tca i τ x : ℝ)| ≤
      ωa * 2 ^ 56)
    (hωb : ∑ i : Fin 3, ∑ τ : Bool, ∑ x ∈ range 799, |(wCoeff Qc pb tcb i τ x : ℝ)| ≤
      ωb * 2 ^ 56)
    (hpb : ∀ I, ∀ q < 199, |(pb I q : ℝ) -
      (if compIsSin I then -(pb I (198 - q) : ℝ) else (pb I (198 - q) : ℝ))| ≤ Dp)
    (htcb : ∀ i τ, ∀ q < 601, |(tcb i τ q : ℝ) -
      (if τ then -(tcb i τ (600 - q) : ℝ) else (tcb i τ (600 - q) : ℝ))| ≤ Dt) :
    |(tablePairRat (wCoeff Qc pa tca) (wCoeff Qc pb tcb) momentFixed48 : ℝ) / 2 ^ 104 +
        π / 2 * (tablePairPi (wCoeff Qc pa tca) (wCoeff Qc pb tcb) : ℝ) / 2 ^ 112 -
      ∫ θ in (0 : ℝ)..π, (∑ i, tableTarget E cψ fa ta i θ * tableTarget E cψ fb tb i θ) *
        sin θ| ≤ tableNodeErr εQ εψ εt α β γ τa τb ωa ωb (1 + 3 * Dp * γ + 642 * Dt) :=
  abs_tablePair_sub_le hQ hEc hfac hfbc htac htbc hE hfa hfb hα hβ
    (fun s θ _ ↦ abs_entryTrig_le_of_sum hγ s θ) hta htb hτa hτb hωa hωb
    fun i τ _ hx ↦ abs_wCoeff_reflect_le hQ hγ hpb htcb i τ hx

/-! ### The sizes of the node error -/

end NavierStokes.Nonuniqueness.Ball
