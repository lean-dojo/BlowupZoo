/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.TableModel
public import NavierStokes.Nonuniqueness.Ball.QGram.NodeRounding

/-!
# The rounding errors of the table kernel

The table kernel (`NavierStokes.Nonuniqueness.Ball.QGram.TableKernel`, coefficients in
`NavierStokes.Nonuniqueness.Ball.QGram.TableModel`) pairs the rows `w^a_{iτ}` of one field with the
rows `w^b_{iτ}` of another: `799` slots on the grid `2 ^ (-56)`, frequencies `-399, …, 399`, a
cosine part (`τ = false`) and a sine part for each component `i`. Component `i` of the field is
`W_i = ∑_x w_{i,cos}(x) cos ((x - 399) θ) + ∑_x w_{i,sin}(x) sin ((x - 399) θ)` (`wTrig`).

For a two-sided second row the product of two such sums integrates against `sin θ` to the form
`∑_{x, j} a_x b_j μ (x + j - 798)` of the moments `μ` of the type of the product (`wForm`): the
cosine moments for two parts of the same type, `π / 2` times the coefficients at the frequencies
`±1` otherwise. For any second row the integral is the form of the rows as they are minus the
form of the part of the second row that is not two-sided
(`integral_trigSum_mul_trigSum_mul_sin_eq_wForm_sub`, `integral_wTrig_mul_wTrig`).

The kernel computes the rational forms through the rows `g = (w^b ∗ μ)[798 + ·]` rounded to
`2 ^ (-48)` (`tgCoeff`), from the moment row rounded to `2 ^ (-48)`; by the evenness of the
cosine moments `g(798 - x)` stands for `∑_j b_j μ (x + j - 798)` (`abs_tgCoeff_sub_le`,
`abs_momentSum_sub_le`). Each rounding moves a slot by at most half a unit, and the sums
`∑ |w^a|` and `∑ |w^b|` propagate these moves (`abs_wRatPart_sub_le`). The part multiplying
`π / 2` is exact: against the sine moments a row gives its difference row
(`sum_mul_trigMoment_true`, `tablePairPi_eq_wForm`). For rows `w^b` within `Dw` units of their
reflections the parts that are not two-sided are at most `Dw / 2 ^ 57` per slot, and they enter
through `|wForm a v ρ| ≤ 2 (∑ |a|) (∑ |v|)`.

Altogether, for sums `∑_{i, τ, x} |w| ≤ ω 2 ^ 56` of the two fields, the kernel value
`R / 2 ^ 104 + (π / 2) P / 2 ^ 112` is within
`tableRoundErr ωa ωb Dw = ωa ((1 + ωb) / 2 ^ 49 + 3196 Dw / 2 ^ 57)` of
`∫₀^π ∑_i W^a_i W^b_i sin θ dθ` (`abs_tablePair_sub_integral_le`). Only the vanishing of `w^b` at
slot `799` is needed of the sizes of the coefficients.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open Real Finset CAS.Numerics

/-! ### The rows on the line -/

/-- The row `(i, τ)` of a table kernel (`799` slots on the grid `2 ^ (-56)`) on the line. -/
def wReal (w : Fin 3 → Bool → ℕ → ℤ) (i : Fin 3) (τ : Bool) (x : ℕ) : ℝ := (w i τ x : ℝ) / 2 ^ 56

/-- Component `i` of the field of the rows `w`: the cosine sum of its cosine part plus the sine
sum of its sine part. -/
def wTrig (w : Fin 3 → Bool → ℕ → ℤ) (i : Fin 3) (θ : ℝ) : ℝ :=
  trigSum 399 (wReal w i false) false θ + trigSum 399 (wReal w i true) true θ

/-- The form `∑_{x, j} a_x v_j μ_ρ (x + j - 798)` of two rows of `799` slots against the moments
`μ_ρ = trigMoment ρ`. -/
def wForm (a v : ℕ → ℝ) (ρ : Bool) : ℝ :=
  ∑ x ∈ range 799, ∑ j ∈ range 799, a x * v j * trigMoment ρ (((x + j : ℕ) : ℤ) - 798)

/-- The products of two rows of `799` slots integrated against `sin θ`, for a two-sided second
row. -/
theorem integral_trigSum_mul_trigSum_mul_sin_eq_wForm {s t : Bool} (a : ℕ → ℝ) {v : ℕ → ℝ}
    (hv : IsTwoSided 399 t v) :
    ∫ θ in (0 : ℝ)..π, trigSum 399 a s θ * trigSum 399 v t θ * sin θ =
      trigSign s t * wForm a v (s != t) := by
  have h : ∀ θ, trigSum 399 a s θ * trigSum 399 v t θ * sin θ =
      trigSign s t * (trigSum (399 + 399) (trigConv 399 399 a v) (s != t) θ * sin θ) :=
    fun θ ↦ by rw [trigSum_mul_trigSum hv]; ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, integral_trigSum_mul_sin, sum_trigConv_mul]
  rfl

/-- The form is linear in the second row. -/
theorem wForm_add_right (a : ℕ → ℝ) {v v₁ v₂ : ℕ → ℝ} (ρ : Bool) (h : ∀ j, v j = v₁ j + v₂ j) :
    wForm a v ρ = wForm a v₁ ρ + wForm a v₂ ρ := by
  unfold wForm
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [h j]
  ring

/-- The products of two rows of `799` slots integrated against `sin θ`: the form of the rows as
they are minus the form of the part of the second row that is not two-sided. -/
theorem integral_trigSum_mul_trigSum_mul_sin_eq_wForm_sub {s t : Bool} (a v : ℕ → ℝ) :
    ∫ θ in (0 : ℝ)..π, trigSum 399 a s θ * trigSum 399 v t θ * sin θ =
      trigSign s t * (wForm a v (s != t) - wForm a (antiPart 399 t v) (s != t)) := by
  have h : ∀ θ, trigSum 399 a s θ * trigSum 399 v t θ * sin θ =
      trigSum 399 a s θ * trigSum 399 (symPart 399 t v) t θ * sin θ :=
    fun θ ↦ by rw [trigSum_symPart]
  simp_rw [h]
  rw [integral_trigSum_mul_trigSum_mul_sin_eq_wForm a (isTwoSided_symPart 399 t v),
    wForm_add_right a (v₁ := symPart 399 t v) (v₂ := antiPart 399 t v) _
      fun j ↦ (symPart_add_antiPart 399 t v j).symm]
  ring

/-- `|∑_{x, j} a_x v_j μ_ρ| ≤ 2 (∑ |a|) (∑ |v|)`. -/
theorem abs_wForm_le (a v : ℕ → ℝ) (ρ : Bool) :
    |wForm a v ρ| ≤ 2 * (∑ x ∈ range 799, |a x|) * ∑ j ∈ range 799, |v j| := by
  unfold wForm
  calc _ ≤ ∑ x ∈ range 799, ∑ j ∈ range 799, |a x| * |v j| * 2 :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ ↦ (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun j _ ↦ by
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_left (abs_trigMoment_le _ _) (by positivity)))
    _ = _ := by
        rw [mul_assoc, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [mul_sum]
        exact sum_congr rfl fun j _ ↦ by ring

/-- A weighted sum moves by at most the weight times the bound on the moves. -/
theorem abs_sum_mul_sub_sum_mul_le (L : ℕ) (f g h : ℕ → ℝ) {e : ℝ}
    (hgh : ∀ x < L, |g x - h x| ≤ e) :
    |∑ x ∈ range L, f x * g x - ∑ x ∈ range L, f x * h x| ≤ (∑ x ∈ range L, |f x|) * e := by
  rw [← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx ↦ ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (hgh x (mem_range.mp hx)) (abs_nonneg _)

/-- The inner sum `∑_j v_j μ_ρ (x + j - 798)` of the form `wForm`. -/
theorem wForm_eq_sum_mul (a v : ℕ → ℝ) (ρ : Bool) :
    wForm a v ρ = ∑ x ∈ range 799, a x *
      ∑ j ∈ range 799, v j * trigMoment ρ (((x + j : ℕ) : ℤ) - 798) := by
  unfold wForm
  refine sum_congr rfl fun x _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ ↦ by ring

/-! ### The rational part -/

/-- Below slot 799, the moment-weighted table row is the 799-term convolution at offset 798, rounded
from 104 to 48 fractional bits. -/
theorem tgCoeff_eq_zShift (w μc : ℕ → ℤ) {x : ℕ} (hx : x < 799) :
    tgCoeff w μc x = zShift 56 (∑ j ∈ range 799, w j * μc (798 + x - j)) := by
  unfold tgCoeff
  rw [ite_eq_left hx, zConv_eq_sum_fst _ _ (by omega) (by omega)]

/-- Rounding the moment-weighted rows `g`. -/
theorem abs_tgCoeff_sub_le (w μc : ℕ → ℤ) {x : ℕ} (hx : x < 799) :
    |(tgCoeff w μc (798 - x) : ℝ) / 2 ^ 48 -
      ∑ j ∈ range 799, (w j : ℝ) / 2 ^ 56 * ((μc (1596 - x - j) : ℝ) / 2 ^ 48)| ≤ 1 / 2 ^ 49 := by
  rw [tgCoeff_eq_zShift w μc (by omega : 798 - x < 799)]
  have h := abs_zShift_scaled_sub_le 56 48 104 49 (by norm_num) rfl rfl
    (∑ j ∈ range 799, w j * μc (798 + (798 - x) - j))
  have e : ∑ j ∈ range 799, (w j : ℝ) / 2 ^ 56 * ((μc (1596 - x - j) : ℝ) / 2 ^ 48) =
      ((∑ j ∈ range 799, w j * μc (798 + (798 - x) - j) : ℤ) : ℝ) / 2 ^ 104 := by
    push_cast
    rw [sum_div]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [show 798 + (798 - x) - j = 1596 - x - j by omega]
    ring
  rw [e]
  exact h

/-- For two positions in the 799-slot window, reversing the summed moment index preserves the cosine
moment by evenness in frequency. -/
theorem trigMoment_false_reflect {x j : ℕ} (hx : x < 799) (hj : j < 799) :
    trigMoment false (((1596 - x - j : ℕ) : ℤ) - 798) =
      trigMoment false (((x + j : ℕ) : ℤ) - 798) := by
  rw [show (((1596 - x - j : ℕ) : ℤ) - 798) = -(((x + j : ℕ) : ℤ) - 798) by omega,
    trigMoment_false_neg]

/-- Rounding the moments. -/
theorem abs_momentSum_sub_le {μc : ℕ → ℤ}
    (hμ : ∀ k < 1597, |(μc k : ℝ) - 2 ^ 48 * trigMoment false ((k : ℤ) - 798)| ≤ 1 / 2)
    (v : ℕ → ℝ) {x : ℕ} (hx : x < 799) :
    |∑ j ∈ range 799, v j * ((μc (1596 - x - j) : ℝ) / 2 ^ 48) -
      ∑ j ∈ range 799, v j * trigMoment false (((x + j : ℕ) : ℤ) - 798)| ≤
        (∑ j ∈ range 799, |v j|) * (1 / 2 ^ 49) := by
  refine abs_sum_mul_sub_sum_mul_le 799 v _ _ fun j hj ↦ ?_
  rw [← trigMoment_false_reflect hx hj]
  exact abs_moment_sub_le hμ (by omega)

/-- The rational part of the row `(i, τ)`: `∑_x a_x g(798 - x)`. -/
def wRatPart (wa wb : Fin 3 → Bool → ℕ → ℤ) (μc : ℕ → ℤ) (i : Fin 3) (τ : Bool) : ℝ :=
  ∑ x ∈ range 799, wReal wa i τ x * ((tgCoeff (wb i τ) μc (798 - x) : ℝ) / 2 ^ 48)

/-- The rational table pairing normalized by `2^104` is the sum of cosine-row contractions minus
sine-row contractions, with one contribution per component. -/
theorem tablePairRat_eq_wRatPart (wa wb : Fin 3 → Bool → ℕ → ℤ) (μc : ℕ → ℤ) :
    (tablePairRat wa wb μc : ℝ) / 2 ^ 104 =
      ∑ i : Fin 3, (wRatPart wa wb μc i false - wRatPart wa wb μc i true) := by
  unfold tablePairRat wRatPart wReal
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_div, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ ↦ by ring

/-- Each rational row contraction has error bounded by the first row's absolute mass times `(1 +
mass of second row)*2^-49`. The two terms account for contraction rounding and moment rounding. -/
theorem abs_wRatPart_sub_le {μc : ℕ → ℤ}
    (hμ : ∀ k < 1597, |(μc k : ℝ) - 2 ^ 48 * trigMoment false ((k : ℤ) - 798)| ≤ 1 / 2)
    (wa wb : Fin 3 → Bool → ℕ → ℤ) (i : Fin 3) (τ : Bool) :
    |wRatPart wa wb μc i τ - wForm (wReal wa i τ) (wReal wb i τ) false| ≤
      (∑ x ∈ range 799, |wReal wa i τ x|) *
        ((1 + ∑ j ∈ range 799, |wReal wb i τ j|) / 2 ^ 49) := by
  rw [wRatPart, wForm_eq_sum_mul]
  refine abs_sum_mul_sub_sum_mul_le 799 _ _ _ fun x hx ↦ ?_
  have h1 := abs_tgCoeff_sub_le (wb i τ) μc hx
  have h2 := abs_momentSum_sub_le hμ (wReal wb i τ) hx
  have e : ∑ j ∈ range 799, (wb i τ j : ℝ) / 2 ^ 56 * ((μc (1596 - x - j) : ℝ) / 2 ^ 48) =
      ∑ j ∈ range 799, wReal wb i τ j * ((μc (1596 - x - j) : ℝ) / 2 ^ 48) := rfl
  rw [e] at h1
  have e2 : (1 + ∑ j ∈ range 799, |wReal wb i τ j|) / 2 ^ 49 =
      1 / 2 ^ 49 + (∑ j ∈ range 799, |wReal wb i τ j|) * (1 / 2 ^ 49) := by ring
  rw [e2]
  calc _ ≤ _ := abs_sub_le _ _ _
    _ ≤ _ := add_le_add h1 h2

/-! ### The part multiplying `π / 2` -/

/-- The sine moment of a table-row product is supported at total indices 799 and 797, with opposite
signs and common factor `π/2`. -/
theorem trigMoment_true_eq_ite {x j : ℕ} (hx : x < 799) :
    trigMoment true (((x + j : ℕ) : ℤ) - 798) =
      π / 2 * ((if j = 799 - x then 1 else 0) - (if x + j = 797 then 1 else 0)) := by
  unfold trigMoment
  simp only [↓reduceIte]
  rcases (by omega : j = 799 - x ∨ x + j = 797 ∨ (j ≠ 799 - x ∧ x + j ≠ 797))
    with h | h | ⟨h1, h2⟩
  · have e1 : ((x + j : ℕ) : ℤ) - 798 = 1 := by omega
    have e2 : ((x + j : ℕ) : ℤ) - 798 ≠ -1 := by omega
    have h2 : x + j ≠ 797 := by omega
    rw [ite_eq_left e1, ite_eq_right e2, ite_eq_left h, ite_eq_right h2]
    ring
  · have e1 : ((x + j : ℕ) : ℤ) - 798 ≠ 1 := by omega
    have e2 : ((x + j : ℕ) : ℤ) - 798 = -1 := by omega
    have h1 : j ≠ 799 - x := by omega
    rw [ite_eq_right e1, ite_eq_left e2, ite_eq_right h1, ite_eq_left h]
    ring
  · have e1 : ((x + j : ℕ) : ℤ) - 798 ≠ 1 := by omega
    have e2 : ((x + j : ℕ) : ℤ) - 798 ≠ -1 := by omega
    rw [ite_eq_right e1, ite_eq_right e2, ite_eq_right h1, ite_eq_right h2]
    ring

/-- Against the sine moments a row of `799` slots, zero at slot `799`, gives `π / 2` times its
difference row. -/
theorem sum_mul_trigMoment_true {w : ℕ → ℤ} (hw : w 799 = 0) {x : ℕ} (hx : x < 799) :
    ∑ j ∈ range 799, (w j : ℝ) / 2 ^ 56 * trigMoment true (((x + j : ℕ) : ℤ) - 798) =
      π / 2 * ((tdCoeff w (798 - x) : ℝ) / 2 ^ 56) := by
  simp_rw [trigMoment_true_eq_ite hx, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib]
  have h1 : ∑ j ∈ range 799, (if j = 799 - x then (w j : ℝ) / 2 ^ 56 * (π / 2) else 0) =
      (w (799 - x) : ℝ) / 2 ^ 56 * (π / 2) := by
    rw [sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [show 799 - x = 799 by simp only [mem_range] at h; omega, hw]
      simp
  have h2 : ∑ j ∈ range 799, (if x + j = 797 then (w j : ℝ) / 2 ^ 56 * (π / 2) else 0) =
      if x = 798 then 0 else (w (797 - x) : ℝ) / 2 ^ 56 * (π / 2) := by
    split_ifs with hx8
    · refine sum_eq_zero fun j _ ↦ ?_
      rw [ite_eq_right (by omega)]
    · have hc : ∀ j, (x + j = 797) ↔ (797 - x = j) := fun j ↦ by omega
      simp only [hc]
      rw [sum_ite_eq, ite_eq_left (mem_range.mpr (by omega))]
  rw [h1, h2]
  unfold tdCoeff
  rw [ite_eq_left (by omega : 798 - x < 799), show 798 - x + 1 = 799 - x by omega]
  by_cases hx8 : x = 798
  · rw [ite_eq_left hx8, ite_eq_left (by omega : 798 - x = 0)]
    push_cast
    ring
  · rw [ite_eq_right hx8, ite_eq_right (by omega : 798 - x ≠ 0),
      show 798 - x - 1 = 797 - x by omega]
    push_cast
    ring

/-- The part of the pairing multiplying `π / 2`: the forms of the cosine part of one field
against the sine part of the other against the sine moments. -/
theorem tablePairPi_eq_wForm {wb : Fin 3 → Bool → ℕ → ℤ} (hz : ∀ i τ, wb i τ 799 = 0)
    (wa : Fin 3 → Bool → ℕ → ℤ) :
    π / 2 * (tablePairPi wa wb : ℝ) / 2 ^ 112 =
      ∑ i : Fin 3, (wForm (wReal wa i false) (wReal wb i true) true +
        wForm (wReal wa i true) (wReal wb i false) true) := by
  unfold tablePairPi
  push_cast
  rw [mul_sum, sum_div]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [wForm_eq_sum_mul, wForm_eq_sum_mul, ← sum_add_distrib, mul_sum, sum_div]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [mem_range] at hx
  unfold wReal
  rw [sum_mul_trigMoment_true (hz i true) hx, sum_mul_trigMoment_true (hz i false) hx]
  ring

/-! ### The integral -/

/-- Each table residual field synthesized from its cosine and sine coefficient rows is continuous.
-/
theorem continuous_wTrig (w : Fin 3 → Bool → ℕ → ℤ) (i : Fin 3) : Continuous (wTrig w i) :=
  (continuous_trigSum _ _ _).add (continuous_trigSum _ _ _)

/-- **The pairing of two fields of rows `w` as forms.** The integral of the product of the
components against `sin θ` is the sum of the forms of the four products of parts, against the
cosine moments for parts of the same type and the sine moments otherwise, minus the forms of the
parts of the rows of the second field that are not two-sided. -/
theorem integral_wTrig_mul_wTrig (wa wb : Fin 3 → Bool → ℕ → ℤ) :
    ∫ θ in (0 : ℝ)..π, (∑ i, wTrig wa i θ * wTrig wb i θ) * sin θ = ∑ i : Fin 3,
      ((wForm (wReal wa i false) (wReal wb i false) false -
          wForm (wReal wa i false) (antiPart 399 false (wReal wb i false)) false) +
        (wForm (wReal wa i false) (wReal wb i true) true -
          wForm (wReal wa i false) (antiPart 399 true (wReal wb i true)) true) +
        (wForm (wReal wa i true) (wReal wb i false) true -
          wForm (wReal wa i true) (antiPart 399 false (wReal wb i false)) true) -
        (wForm (wReal wa i true) (wReal wb i true) false -
          wForm (wReal wa i true) (antiPart 399 true (wReal wb i true)) false)) := by
  have hc : ∀ (u v : ℕ → ℝ) (s t : Bool),
      Continuous fun θ ↦ trigSum 399 u s θ * trigSum 399 v t θ * sin θ := fun u v s t ↦
    ((continuous_trigSum _ _ _).mul (continuous_trigSum _ _ _)).mul continuous_sin
  have hpt : ∀ θ, (∑ i, wTrig wa i θ * wTrig wb i θ) * sin θ = ∑ i : Fin 3,
      (trigSum 399 (wReal wa i false) false θ * trigSum 399 (wReal wb i false) false θ * sin θ +
        trigSum 399 (wReal wa i false) false θ * trigSum 399 (wReal wb i true) true θ * sin θ +
        trigSum 399 (wReal wa i true) true θ * trigSum 399 (wReal wb i false) false θ * sin θ +
        trigSum 399 (wReal wa i true) true θ * trigSum 399 (wReal wb i true) true θ * sin θ) :=
    fun θ ↦ by
      rw [sum_mul]
      refine sum_congr rfl fun i _ ↦ ?_
      unfold wTrig
      ring
  have hs : ∀ i : Fin 3, Continuous fun θ ↦
      trigSum 399 (wReal wa i false) false θ * trigSum 399 (wReal wb i false) false θ * sin θ +
        trigSum 399 (wReal wa i false) false θ * trigSum 399 (wReal wb i true) true θ * sin θ +
        trigSum 399 (wReal wa i true) true θ * trigSum 399 (wReal wb i false) false θ * sin θ +
        trigSum 399 (wReal wa i true) true θ * trigSum 399 (wReal wb i true) true θ * sin θ :=
    fun i ↦ (((hc _ _ _ _).add (hc _ _ _ _)).add (hc _ _ _ _)).add (hc _ _ _ _)
  rw [intervalIntegral.integral_congr fun θ _ ↦ hpt θ,
    intervalIntegral.integral_finsetSum fun i _ ↦ (hs i).intervalIntegrable _ _]
  refine sum_congr rfl fun i _ ↦ ?_
  have h3 : Continuous fun θ ↦
      trigSum 399 (wReal wa i false) false θ * trigSum 399 (wReal wb i false) false θ * sin θ +
        trigSum 399 (wReal wa i false) false θ * trigSum 399 (wReal wb i true) true θ * sin θ +
        trigSum 399 (wReal wa i true) true θ * trigSum 399 (wReal wb i false) false θ * sin θ :=
    ((hc _ _ _ _).add (hc _ _ _ _)).add (hc _ _ _ _)
  have h2 : Continuous fun θ ↦
      trigSum 399 (wReal wa i false) false θ * trigSum 399 (wReal wb i false) false θ * sin θ +
        trigSum 399 (wReal wa i false) false θ * trigSum 399 (wReal wb i true) true θ * sin θ :=
    (hc _ _ _ _).add (hc _ _ _ _)
  rw [intervalIntegral.integral_add (h3.intervalIntegrable _ _)
      ((hc _ _ _ _).intervalIntegrable _ _),
    intervalIntegral.integral_add (h2.intervalIntegrable _ _)
      ((hc _ _ _ _).intervalIntegrable _ _),
    intervalIntegral.integral_add ((hc _ _ _ _).intervalIntegrable _ _)
      ((hc _ _ _ _).intervalIntegrable _ _),
    integral_trigSum_mul_trigSum_mul_sin_eq_wForm_sub,
    integral_trigSum_mul_trigSum_mul_sin_eq_wForm_sub,
    integral_trigSum_mul_trigSum_mul_sin_eq_wForm_sub,
    integral_trigSum_mul_trigSum_mul_sin_eq_wForm_sub]
  simp only [trigSign, Bool.and_false, Bool.false_and, Bool.and_self, Bool.false_eq_true,
    ↓reduceIte, Bool.bne_false, Bool.false_bne, bne_self_eq_false, one_mul, neg_one_mul]
  ring

/-! ### The sizes of the rows -/

/-- A total coefficient-numerator cap over all three components and both types becomes the same
absolute-mass cap after 56-bit normalization. -/
theorem sum_abs_wReal_le {w : Fin 3 → Bool → ℕ → ℤ} {ω : ℝ}
    (h : ∑ i : Fin 3, ∑ τ : Bool, ∑ x ∈ range 799, |(w i τ x : ℝ)| ≤ ω * 2 ^ 56) :
    ∑ i : Fin 3, ∑ τ : Bool, ∑ x ∈ range 799, |wReal w i τ x| ≤ ω := by
  have e : ∑ i : Fin 3, ∑ τ : Bool, ∑ x ∈ range 799, |wReal w i τ x| =
      (∑ i : Fin 3, ∑ τ : Bool, ∑ x ∈ range 799, |(w i τ x : ℝ)|) / 2 ^ 56 := by
    rw [sum_div]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_div]
    refine sum_congr rfl fun τ _ ↦ ?_
    rw [sum_div]
    exact sum_congr rfl fun x _ ↦ by
      rw [wReal, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 56)]
  rw [e, div_le_iff₀ (by positivity)]
  exact h

/-- The total normalized absolute-mass cap also bounds every individual component and
trigonometric-type row. -/
theorem sum_abs_wReal_row_le {w : Fin 3 → Bool → ℕ → ℤ} {ω : ℝ}
    (h : ∑ i : Fin 3, ∑ τ : Bool, ∑ x ∈ range 799, |(w i τ x : ℝ)| ≤ ω * 2 ^ 56) (i : Fin 3)
    (τ : Bool) : ∑ x ∈ range 799, |wReal w i τ x| ≤ ω := by
  refine le_trans ?_ (sum_abs_wReal_le h)
  refine le_trans ?_ (single_le_sum (f := fun i ↦ ∑ τ : Bool, ∑ x ∈ range 799, |wReal w i τ x|)
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ i))
  exact single_le_sum (f := fun τ ↦ ∑ x ∈ range 799, |wReal w i τ x|)
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ τ)

/-- The part of a row within `D` units of its reflection that is not two-sided has
`∑ |·| ≤ 799 D / 2 ^ 57`. -/
theorem sum_abs_antiPart_wReal_le {w : Fin 3 → Bool → ℕ → ℤ} {D : ℝ}
    (hD : ∀ i τ, ∀ x < 799, |(w i τ x : ℝ) -
      (if τ then -(w i τ (798 - x) : ℝ) else (w i τ (798 - x) : ℝ))| ≤ D) (i : Fin 3)
    (τ : Bool) : ∑ j ∈ range 799, |antiPart 399 τ (wReal w i τ) j| ≤ 799 * D / 2 ^ 57 := by
  have hj : ∀ j < 799, |antiPart 399 τ (wReal w i τ) j| ≤ D / 2 ^ 57 := by
    intro j hj
    have e : antiPart 399 τ (wReal w i τ) j = ((w i τ j : ℝ) -
        (if τ then -(w i τ (798 - j) : ℝ) else (w i τ (798 - j) : ℝ))) / 2 ^ 57 := by
      unfold antiPart trigReflect wReal
      rw [show 2 * 399 - j = 798 - j by omega]
      split_ifs <;> ring
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 57)]
    exact div_le_div_of_nonneg_right (hD i τ j hj) (by positivity)
  calc _ ≤ ∑ _j ∈ range 799, D / 2 ^ 57 := sum_le_sum fun j hj' ↦ hj j (mem_range.mp hj')
    _ = 799 * D / 2 ^ 57 := by
        rw [sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring

/-! ### The kernel value -/

/-- The error bound of the pairing of two fields of the table kernel: `ωa`, `ωb` bound the sums
`∑ |w| / 2 ^ 56` of the rows of the two fields and `Dw` the distance of the rows of the second
field to their reflections, in units of `2 ^ (-56)`. -/
def tableRoundErr (ωa ωb Dw : ℝ) : ℝ := ωa * ((1 + ωb) / 2 ^ 49 + 3196 * Dw / 2 ^ 57)

/-- The bound of one component: the rounding of the rational parts of the two types and the
four forms of the parts of the rows of the second field that are not two-sided. -/
theorem abs_tablePair_combine {R0 R1 F00 F11 P01 P10 G00 G01 G10 G11 A0 A1 B0 B1 Z ω : ℝ}
    (h0 : |R0 - F00| ≤ A0 * ((1 + B0) / 2 ^ 49)) (h1 : |R1 - F11| ≤ A1 * ((1 + B1) / 2 ^ 49))
    (hB0 : B0 ≤ ω) (hB1 : B1 ≤ ω) (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1)
    (g00 : |G00| ≤ 2 * A0 * Z) (g01 : |G01| ≤ 2 * A0 * Z) (g10 : |G10| ≤ 2 * A1 * Z)
    (g11 : |G11| ≤ 2 * A1 * Z) :
    |R0 - R1 + (P01 + P10) - ((F00 - G00) + (P01 - G01) + (P10 - G10) - (F11 - G11))| ≤
      (A0 + A1) * ((1 + ω) / 2 ^ 49 + 4 * Z) := by
  have k0 : A0 * ((1 + B0) / 2 ^ 49) ≤ A0 * ((1 + ω) / 2 ^ 49) :=
    mul_le_mul_of_nonneg_left (by linarith) hA0
  have k1 : A1 * ((1 + B1) / 2 ^ 49) ≤ A1 * ((1 + ω) / 2 ^ 49) :=
    mul_le_mul_of_nonneg_left (by linarith) hA1
  rw [abs_le] at h0 h1 g00 g01 g10 g11 ⊢
  constructor <;> nlinarith [h0.1, h0.2, h1.1, h1.2, g00.1, g00.2, g01.1, g01.2, g10.1, g10.2,
    g11.1, g11.2]

/-- **The rounding errors of the table kernel.** For moments within half a unit of
`2 ^ 48 ∫₀^π cos ((k - 798) θ) sin θ dθ`, rows `wb` that vanish at slot `799` and are within
`Dw` units of their reflections, and sums `∑ |wa| ≤ ωa 2 ^ 56`, `∑ |wb| ≤ ωb 2 ^ 56`, the kernel
value `R / 2 ^ 104 + (π / 2) P / 2 ^ 112` of the pairing of two fields is within
`tableRoundErr ωa ωb Dw` of `∫₀^π ∑_i W^a_i W^b_i sin θ dθ`. -/
theorem abs_tablePair_sub_integral_le {μc : ℕ → ℤ}
    (hμ : ∀ k < 1597, |(μc k : ℝ) - 2 ^ 48 * trigMoment false ((k : ℤ) - 798)| ≤ 1 / 2)
    {wa wb : Fin 3 → Bool → ℕ → ℤ} {ωa ωb Dw : ℝ} (hzb : ∀ i τ, wb i τ 799 = 0)
    (hωa : ∑ i : Fin 3, ∑ τ : Bool, ∑ x ∈ range 799, |(wa i τ x : ℝ)| ≤ ωa * 2 ^ 56)
    (hωb : ∑ i : Fin 3, ∑ τ : Bool, ∑ x ∈ range 799, |(wb i τ x : ℝ)| ≤ ωb * 2 ^ 56)
    (hDw : ∀ i τ, ∀ x < 799, |(wb i τ x : ℝ) -
      (if τ then -(wb i τ (798 - x) : ℝ) else (wb i τ (798 - x) : ℝ))| ≤ Dw) :
    |(tablePairRat wa wb μc : ℝ) / 2 ^ 104 + π / 2 * (tablePairPi wa wb : ℝ) / 2 ^ 112 -
      ∫ θ in (0 : ℝ)..π, (∑ i, wTrig wa i θ * wTrig wb i θ) * sin θ| ≤
        tableRoundErr ωa ωb Dw := by
  have hωb0 : 0 ≤ ωb := (sum_nonneg fun _ _ ↦ abs_nonneg _).trans (sum_abs_wReal_row_le hωb 0 true)
  have hD0 : 0 ≤ Dw := (abs_nonneg _).trans (hDw 0 true 0 (by norm_num))
  have hc : 0 ≤ (1 + ωb) / 2 ^ 49 + 4 * (799 * Dw / 2 ^ 57) := by positivity
  have hZ := sum_abs_antiPart_wReal_le hDw
  have hA : ∀ i τ, 0 ≤ ∑ x ∈ range 799, |wReal wa i τ x| :=
    fun i τ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _
  have hG : ∀ i τ τ' ρ, |wForm (wReal wa i τ) (antiPart 399 τ' (wReal wb i τ')) ρ| ≤
      2 * (∑ x ∈ range 799, |wReal wa i τ x|) * (799 * Dw / 2 ^ 57) := fun i τ τ' ρ ↦
    (abs_wForm_le _ _ _).trans (mul_le_mul_of_nonneg_left (hZ i τ') (by linarith [hA i τ]))
  rw [tablePairRat_eq_wRatPart, tablePairPi_eq_wForm hzb, integral_wTrig_mul_wTrig,
    ← sum_add_distrib, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ ↦ abs_tablePair_combine
    (abs_wRatPart_sub_le hμ wa wb i false) (abs_wRatPart_sub_le hμ wa wb i true)
    (sum_abs_wReal_row_le hωb i false) (sum_abs_wReal_row_le hωb i true) (hA i false)
    (hA i true) (hG i false false false) (hG i false true true) (hG i true false true)
    (hG i true true false)).trans ?_)
  rw [← sum_mul]
  have h := sum_abs_wReal_le hωa
  simp only [Fintype.sum_bool] at h
  unfold tableRoundErr
  calc _ ≤ ωa * ((1 + ωb) / 2 ^ 49 + 4 * (799 * Dw / 2 ^ 57)) := by
        refine mul_le_mul_of_nonneg_right ?_ hc
        refine le_trans (le_of_eq (sum_congr rfl fun i _ ↦ add_comm _ _)) h
    _ = _ := by ring

end NavierStokes.Nonuniqueness.Ball
