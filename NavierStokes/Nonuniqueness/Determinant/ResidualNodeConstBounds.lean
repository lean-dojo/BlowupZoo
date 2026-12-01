/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.OddBallRowsSpec
public import NavierStokes.Nonuniqueness.Determinant.ResidualStageBounds
public import NavierStokes.Nonuniqueness.Determinant.ResidualLaurent
import PDE.Analysis.Scalar.ElementaryBounds

/-!
# The node constants of the residual kernel against their real values

The node constants of the residual kernel are rounded from the stored sine `S` and cosine `C` of
the node, integers within `1` of `2^62 sin β` and `2^62 cos β`. Every constant `n < 13` is within
`ncErr n` of `2^48` times its real value `resNodeConst n β` at the node `β_j`, `j ≤ 1806`
(`abs_nodeConst_sub_le`): the rounding contributes `1/2`, the stored words at most `2^-13`,
except for the quotient `cN = -cos β / (22² sin β)` (constant `7`), whose table error grows like
`1 / sin² β` and stays below `1/2` on the nodes (`sin β_j ≥ j/1806`), and the products `8` and
`9` of two rounded constants, which add the rounding of their factors. At `j = 0` the stored
sine is `0`, and constant `7` and `coefN 22 0` are both `0` (division by zero).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics ResidualKernel
open PDE.Analysis (abs_mul_sub_mul_le_of_le)

/-- The real node constants: `0` sin β, `1` cos β, `2` sin β cos β / 22, `3` cos β / 22, `4` to `7`
the coefficients `coefU`, `coefD1`, `coefD2`, `coefN` of the field-only part at the scale `22`,
`8` and `9` the products of `2` with `1` and `0`, `10` sin β / 22, `11` sin² β / 22, `12`
`1 / 22`. -/
def resNodeConst (n : ℕ) (β : ℝ) : ℝ :=
  match n with
  | 0 => Real.sin β
  | 1 => Real.cos β
  | 2 => Real.sin β * Real.cos β / 22
  | 3 => Real.cos β / 22
  | 4 => coefU 22 β
  | 5 => coefD1 22 β
  | 6 => coefD2 22 β
  | 7 => coefN 22 β
  | 8 => Real.sin β * Real.cos β / 22 * Real.cos β
  | 9 => Real.sin β * Real.cos β / 22 * Real.sin β
  | 10 => Real.sin β / 22
  | 11 => Real.sin β ^ 2 / 22
  | _ => 1 / 22

/-- The error bounds of the node constants at `2^48`. -/
def ncErr (n : ℕ) : ℝ :=
  match n with
  | 0 => 1 / 2 + 1 / 2 ^ 14
  | 1 => 1 / 2 + 1 / 2 ^ 14
  | 2 => 1 / 2 + 1 / 2 ^ 17
  | 3 => 1 / 2 + 1 / 2 ^ 18
  | 4 => 1 / 2 + 1 / 2 ^ 13
  | 5 => 1 / 2 + 1 / 2 ^ 13
  | 6 => 1 / 2 + 1 / 2 ^ 20
  | 7 => 1
  | 8 => 1 + 1 / 32
  | 9 => 1 + 1 / 32
  | 10 => 1 / 2 + 1 / 2 ^ 18
  | 11 => 1 / 2 + 1 / 2 ^ 17
  | _ => 1 / 2

/-! ### Rounding -/

/-- Rounding an integer quotient with a positive natural denominator changes its real
value by at most one half. -/
theorem abs_rDiv_sub_le (num : ℤ) {den : ℕ} (hd : 0 < den) :
    |(rDiv num den : ℝ) - num / den| ≤ 1 / 2 := by
  have h : rDiv num den = roundDivInt num den := by
    unfold ResidualKernel.rDiv roundDivInt; push_cast; rfl
  rw [h]
  exact abs_roundDivInt_sub_le num hd

private theorem round_bound {q : ℤ} {num den t δ : ℝ} (hd : 0 < den)
    (hq : |(q : ℝ) - num / den| ≤ 1 / 2) (h : |num - t * den| ≤ δ * den) :
    |(q : ℝ) - t| ≤ 1 / 2 + δ := by
  have e : |num / den - t| ≤ δ := by
    rw [show num / den - t = (num - t * den) / den by field_simp, abs_div, abs_of_pos hd,
      div_le_iff₀ hd]
    exact h
  exact (abs_sub_le _ _ _).trans (add_le_add hq e)

private theorem abs_sub_le_add (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  rw [sub_eq_add_neg, ← abs_neg b]
  exact abs_add_le _ _

/-! ### The constants from approximate words -/

/-- Integers `S`, `C` within `1` of `2^62 s` and `2^62 c`, with `|s|, |c| ≤ 1`. -/
structure NodeWords (S C : ℤ) (s c : ℝ) : Prop where
  /-- The stored sine integer differs from `2^62 * s` by at most one. -/
  sin : |(S : ℝ) - 2 ^ 62 * s| ≤ 1
  /-- The stored cosine integer differs from `2^62 * c` by at most one. -/
  cos : |(C : ℝ) - 2 ^ 62 * c| ≤ 1
  /-- The unscaled sine value lies in `[-1, 1]`. -/
  hs : |s| ≤ 1
  /-- The unscaled cosine value lies in `[-1, 1]`. -/
  hc : |c| ≤ 1

namespace NodeWords

variable {S C : ℤ} {s c : ℝ} (h : NodeWords S C s c)
include h

/-- The exact sine word before rounding has magnitude at most `2^62`. -/
theorem abs_scale_s : |(2 : ℝ) ^ 62 * s| ≤ 2 ^ 62 := by
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 62)]
  nlinarith [h.hs]

/-- The exact cosine word before rounding has magnitude at most `2^62`. -/
theorem abs_scale_c : |(2 : ℝ) ^ 62 * c| ≤ 2 ^ 62 := by
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 62)]
  nlinarith [h.hc]

/-- A stored sine word is bounded by `2^62 + 1`, including its unit rounding error. -/
theorem abs_S : |(S : ℝ)| ≤ 2 ^ 62 + 1 := by
  have := abs_sub_abs_le_abs_sub (S : ℝ) (2 ^ 62 * s)
  linarith [h.sin, h.abs_scale_s]

/-- A stored cosine word is bounded by `2^62 + 1`, including its unit rounding error. -/
theorem abs_C : |(C : ℝ)| ≤ 2 ^ 62 + 1 := by
  have := abs_sub_abs_le_abs_sub (C : ℝ) (2 ^ 62 * c)
  linarith [h.cos, h.abs_scale_c]

/-- Multiplying the two stored words introduces at most `2^63 + 1` error relative to
the product of the exact `2^62`-scaled sine and cosine. -/
theorem eSC : |(S : ℝ) * C - (2 ^ 62 * s) * (2 ^ 62 * c)| ≤ 2 ^ 63 + 1 :=
  (abs_mul_sub_mul_le_of_le h.sin h.cos h.abs_scale_s h.abs_C).trans (by norm_num)

/-- Squaring the stored sine word introduces at most `2^63 + 1` error relative to
the square of the exact scaled sine. -/
theorem eS2 : |(S : ℝ) ^ 2 - (2 ^ 62 * s) ^ 2| ≤ 2 ^ 63 + 1 := by
  rw [sq, sq]
  exact (abs_mul_sub_mul_le_of_le h.sin h.sin h.abs_scale_s h.abs_S).trans (by norm_num)

/-- Squaring the stored cosine word introduces at most `2^63 + 1` error relative to
the square of the exact scaled cosine. -/
theorem eC2 : |(C : ℝ) ^ 2 - (2 ^ 62 * c) ^ 2| ≤ 2 ^ 63 + 1 := by
  rw [sq, sq]
  exact (abs_mul_sub_mul_le_of_le h.cos h.cos h.abs_scale_c h.abs_C).trans (by norm_num)

/-- The square of the exact scaled cosine is bounded in absolute value by `2^124`. -/
theorem abs_scale_c_sq : |((2 : ℝ) ^ 62 * c) ^ 2| ≤ 2 ^ 124 := by
  rw [abs_pow]
  calc |(2 : ℝ) ^ 62 * c| ^ 2 ≤ (2 ^ 62) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h.abs_scale_c 2
    _ = 2 ^ 124 := by norm_num

/-- The square of the exact scaled sine is bounded in absolute value by `2^124`. -/
theorem abs_scale_s_sq : |((2 : ℝ) ^ 62 * s) ^ 2| ≤ 2 ^ 124 := by
  rw [abs_pow]
  calc |(2 : ℝ) ^ 62 * s| ^ 2 ≤ (2 ^ 62) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h.abs_scale_s 2
    _ = 2 ^ 124 := by norm_num

/-- Every power of the stored cosine word is bounded using the word bound `2^62 + 1`. -/
theorem abs_C_pow (k : ℕ) : |(C : ℝ) ^ k| ≤ (2 ^ 62 + 1) ^ k := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) h.abs_C k

/-- The cubic cosine error is bounded by the quadratic error times the stored-word
bound, plus the remaining unit input error times `2^124`. -/
theorem eC3 : |(C : ℝ) ^ 3 - (2 ^ 62 * c) ^ 3| ≤ (2 ^ 63 + 1) * (2 ^ 62 + 1) + 2 ^ 124 := by
  rw [pow_succ, pow_succ (2 ^ 62 * c)]
  exact (abs_mul_sub_mul_le_of_le h.eC2 h.cos h.abs_scale_c_sq h.abs_C).trans (by norm_num)

/-- The error in the sine times the cosine cubed is controlled by the stored cubic
cosine bound and the cubic cosine error. -/
theorem eSC3 : |(S : ℝ) * C ^ 3 - (2 ^ 62 * s) * (2 ^ 62 * c) ^ 3| ≤
    (2 ^ 62 + 1) ^ 3 + 2 ^ 62 * ((2 ^ 63 + 1) * (2 ^ 62 + 1) + 2 ^ 124) :=
  (abs_mul_sub_mul_le_of_le h.sin h.eC3 h.abs_scale_s (h.abs_C_pow 3)).trans (by norm_num)

/-- The quartic cosine error is controlled by the quadratic error and the exact and
stored quadratic bounds. -/
theorem eC4 : |(C : ℝ) ^ 4 - (2 ^ 62 * c) ^ 4| ≤
    (2 ^ 63 + 1) * (2 ^ 62 + 1) ^ 2 + 2 ^ 124 * (2 ^ 63 + 1) := by
  rw [show (C : ℝ) ^ 4 = C ^ 2 * C ^ 2 by ring,
    show ((2 : ℝ) ^ 62 * c) ^ 4 = (2 ^ 62 * c) ^ 2 * (2 ^ 62 * c) ^ 2 by ring]
  exact abs_mul_sub_mul_le_of_le h.eC2 h.eC2 h.abs_scale_c_sq (h.abs_C_pow 2)

/-- The error in the product of the squared sine and cosine words is controlled by
their quadratic errors and magnitude bounds. -/
theorem eS2C2 : |(S : ℝ) ^ 2 * C ^ 2 - (2 ^ 62 * s) ^ 2 * (2 ^ 62 * c) ^ 2| ≤
    (2 ^ 63 + 1) * (2 ^ 62 + 1) ^ 2 + 2 ^ 124 * (2 ^ 63 + 1) :=
  abs_mul_sub_mul_le_of_le h.eS2 h.eC2 h.abs_scale_s_sq (h.abs_C_pow 2)

/-- Rounding the stored sine from scale `2 ^ 62` to `2 ^ 48` gives error at most
`1 / 2 + 2 ^ (-14)`. -/
theorem err0 : |(roundShift 14 S : ℝ) - 2 ^ 48 * s| ≤ 1 / 2 + 1 / 2 ^ 14 :=
  round_bound (by positivity) (abs_roundShift_sub_le 14 (by norm_num) S) (by
    rw [show 2 ^ 48 * s * 2 ^ 14 = 2 ^ 62 * s by ring]
    exact h.sin.trans (by norm_num))

/-- Rounding the stored cosine from scale `2 ^ 62` to `2 ^ 48` gives error at most
`1 / 2 + 2 ^ (-14)`. -/
theorem err1 : |(roundShift 14 C : ℝ) - 2 ^ 48 * c| ≤ 1 / 2 + 1 / 2 ^ 14 :=
  round_bound (by positivity) (abs_roundShift_sub_le 14 (by norm_num) C) (by
    rw [show 2 ^ 48 * c * 2 ^ 14 = 2 ^ 62 * c by ring]
    exact h.cos.trans (by norm_num))

/-- Residual constant 2 approximates `2^48 * s*c/22` within `1/2 + 2^-17`, including
both input-word error and quotient rounding. -/
theorem err2 : |(rDiv (S * C) (22 * 2 ^ 76) : ℝ) - 2 ^ 48 * (s * c / 22)| ≤
    1 / 2 + 1 / 2 ^ 17 := by
  have hq := abs_rDiv_sub_le (S * C) (den := 22 * 2 ^ 76) (by positivity)
  push_cast at hq
  refine round_bound (by positivity) hq ?_
  calc _ = |(S : ℝ) * C - (2 ^ 62 * s) * (2 ^ 62 * c)| := by congr 1; ring
    _ ≤ 2 ^ 63 + 1 := h.eSC
    _ ≤ _ := by norm_num

/-- Residual constant 3 approximates `2^48 * c/22` within `1/2 + 2^-18`. -/
theorem err3 : |(rDiv C (22 * 2 ^ 14) : ℝ) - 2 ^ 48 * (c / 22)| ≤ 1 / 2 + 1 / 2 ^ 18 := by
  have hq := abs_rDiv_sub_le C (den := 22 * 2 ^ 14) (by positivity)
  push_cast at hq
  refine round_bound (by positivity) hq ?_
  calc _ = |(C : ℝ) - 2 ^ 62 * c| := by congr 1; ring
    _ ≤ 1 := h.cos
    _ ≤ _ := by norm_num

/-- The rounded field coefficient `coefU` has error at most `1/2 + 2^-13` at scale
`2^48`, after combining its quadratic and quartic word products. -/
theorem err4 : |(rDiv (-242 * S * C * ((2 ^ 124 : ℕ) : ℤ) + 3 * S * C ^ 3) (484 * 2 ^ 200) : ℝ) -
    2 ^ 48 * (-(1 / 2) * (s * c) + 3 * s * c ^ 3 / 22 ^ 2)| ≤ 1 / 2 + 1 / 2 ^ 13 := by
  have hq := abs_rDiv_sub_le (-242 * S * C * ((2 ^ 124 : ℕ) : ℤ) + 3 * S * C ^ 3)
    (den := 484 * 2 ^ 200) (by positivity)
  push_cast at hq
  refine round_bound (by positivity) hq ?_
  calc _ = |-(242 * 2 ^ 124) * ((S : ℝ) * C - (2 ^ 62 * s) * (2 ^ 62 * c)) +
        3 * ((S : ℝ) * C ^ 3 - (2 ^ 62 * s) * (2 ^ 62 * c) ^ 3)| := by congr 1; ring
    _ ≤ 242 * 2 ^ 124 * (2 ^ 63 + 1) +
        3 * ((2 ^ 62 + 1) ^ 3 + 2 ^ 62 * ((2 ^ 63 + 1) * (2 ^ 62 + 1) + 2 ^ 124)) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 242 * 2 ^ 124),
          abs_of_pos (by positivity : (0 : ℝ) < 3)]
        gcongr
        · exact h.eSC
        · exact h.eSC3
    _ ≤ _ := by norm_num

/-- The rounded field coefficient `coefD1` has error at most `1/2 + 2^-13` at scale
`2^48`, including the squared sine, fourth cosine and mixed quadratic products. -/
theorem err5 : |(rDiv (-242 * S ^ 2 * ((2 ^ 124 : ℕ) : ℤ) - 2 * C ^ 4 + 2 * S ^ 2 * C ^ 2)
    (484 * 2 ^ 200) : ℝ) -
    2 ^ 48 * (-(1 / 2) * s ^ 2 - (2 * c ^ 4 - 2 * s ^ 2 * c ^ 2) / 22 ^ 2)| ≤
      1 / 2 + 1 / 2 ^ 13 := by
  have hq := abs_rDiv_sub_le (-242 * S ^ 2 * ((2 ^ 124 : ℕ) : ℤ) - 2 * C ^ 4 + 2 * S ^ 2 * C ^ 2)
    (den := 484 * 2 ^ 200) (by positivity)
  push_cast at hq
  refine round_bound (by positivity) hq ?_
  calc _ = |-(242 * 2 ^ 124) * ((S : ℝ) ^ 2 - (2 ^ 62 * s) ^ 2) +
        (-2) * ((C : ℝ) ^ 4 - (2 ^ 62 * c) ^ 4) +
        2 * ((S : ℝ) ^ 2 * C ^ 2 - (2 ^ 62 * s) ^ 2 * (2 ^ 62 * c) ^ 2)| := by congr 1; ring
    _ ≤ 242 * 2 ^ 124 * (2 ^ 63 + 1) +
        2 * ((2 ^ 63 + 1) * (2 ^ 62 + 1) ^ 2 + 2 ^ 124 * (2 ^ 63 + 1)) +
        2 * ((2 ^ 63 + 1) * (2 ^ 62 + 1) ^ 2 + 2 ^ 124 * (2 ^ 63 + 1)) := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
        · rw [abs_mul, abs_mul, abs_neg, abs_neg,
            abs_of_pos (by positivity : (0 : ℝ) < 242 * 2 ^ 124),
            abs_of_pos (by positivity : (0 : ℝ) < 2)]
          gcongr
          · exact h.eS2
          · exact h.eC4
        · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
          gcongr
          exact h.eS2C2
    _ ≤ _ := by norm_num

/-- The rounded field coefficient `coefD2` approximates `-s*c^3/22^2` at scale `2^48`
within `1/2 + 2^-20`. -/
theorem err6 : |(rDiv (-(S * C ^ 3)) (484 * 2 ^ 200) : ℝ) -
    2 ^ 48 * (-(s * c ^ 3) / 22 ^ 2)| ≤ 1 / 2 + 1 / 2 ^ 20 := by
  have hq := abs_rDiv_sub_le (-(S * C ^ 3)) (den := 484 * 2 ^ 200) (by positivity)
  push_cast at hq
  refine round_bound (by positivity) hq ?_
  calc _ = |(S : ℝ) * C ^ 3 - (2 ^ 62 * s) * (2 ^ 62 * c) ^ 3| := by
        rw [← abs_neg]; congr 1; ring
    _ ≤ _ := h.eSC3
    _ ≤ _ := by norm_num

/-- Residual constant 10 approximates `2^48 * s/22` within `1/2 + 2^-18`. -/
theorem err10 : |(rDiv S (22 * 2 ^ 14) : ℝ) - 2 ^ 48 * (s / 22)| ≤ 1 / 2 + 1 / 2 ^ 18 := by
  have hq := abs_rDiv_sub_le S (den := 22 * 2 ^ 14) (by positivity)
  push_cast at hq
  refine round_bound (by positivity) hq ?_
  calc _ = |(S : ℝ) - 2 ^ 62 * s| := by congr 1; ring
    _ ≤ 1 := h.sin
    _ ≤ _ := by norm_num

/-- Residual constant 11 approximates `2^48 * s^2/22` within `1/2 + 2^-17`. -/
theorem err11 : |(rDiv (S ^ 2) (22 * 2 ^ 76) : ℝ) - 2 ^ 48 * (s ^ 2 / 22)| ≤
    1 / 2 + 1 / 2 ^ 17 := by
  have hq := abs_rDiv_sub_le (S ^ 2) (den := 22 * 2 ^ 76) (by positivity)
  push_cast at hq
  refine round_bound (by positivity) hq ?_
  calc _ = |(S : ℝ) ^ 2 - (2 ^ 62 * s) ^ 2| := by congr 1; ring
    _ ≤ 2 ^ 63 + 1 := h.eS2
    _ ≤ _ := by norm_num

omit h in
/-- The product of the rounded constants `2` and `1` (or `0`), rounded from `2^96`. -/
theorem err_prod {c2 c1 : ℤ} {t2 t1 : ℝ} (h2 : |(c2 : ℝ) - 2 ^ 48 * t2| ≤ 1 / 2 + 1 / 2 ^ 17)
    (h1 : |(c1 : ℝ) - 2 ^ 48 * t1| ≤ 1 / 2 + 1 / 2 ^ 14) (ht2 : |t2| ≤ 1 / 22)
    (ht1 : |t1| ≤ 1) : |(roundShift 48 (c2 * c1) : ℝ) - 2 ^ 48 * (t2 * t1)| ≤ 1 + 1 / 32 := by
  have hA : |(2 : ℝ) ^ 48 * t2| ≤ 2 ^ 48 / 22 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48)]
    calc (2 : ℝ) ^ 48 * |t2| ≤ 2 ^ 48 * (1 / 22) := by gcongr
      _ = _ := by ring
  have hB : |(c1 : ℝ)| ≤ 2 ^ 48 + (1 / 2 + 1 / 2 ^ 14) := by
    have h' : |(2 : ℝ) ^ 48 * t1| ≤ 2 ^ 48 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48)]; nlinarith [ht1]
    calc |(c1 : ℝ)| = |((c1 : ℝ) - 2 ^ 48 * t1) + 2 ^ 48 * t1| := by rw [sub_add_cancel]
      _ ≤ |(c1 : ℝ) - 2 ^ 48 * t1| + |2 ^ 48 * t1| := abs_add_le _ _
      _ ≤ (1 / 2 + 1 / 2 ^ 14) + 2 ^ 48 := add_le_add h1 h'
      _ = _ := by ring
  have hr := abs_roundShift_sub_le 48 (by norm_num) (c2 * c1)
  push_cast at hr
  have e := round_bound (t := 2 ^ 48 * (t2 * t1)) (δ := 1 / 2 + 1 / 32) (by positivity) hr (by
    calc _ = |(c2 : ℝ) * c1 - (2 ^ 48 * t2) * (2 ^ 48 * t1)| := by congr 1; ring
      _ ≤ (1 / 2 + 1 / 2 ^ 17) * (2 ^ 48 + (1 / 2 + 1 / 2 ^ 14)) +
          2 ^ 48 / 22 * (1 / 2 + 1 / 2 ^ 14) := abs_mul_sub_mul_le_of_le h2 h1 hA hB
      _ ≤ _ := by norm_num)
  linarith

end NodeWords

/-- The quotient constant `7` from approximate words, when `s ≥ 1/1806`. -/
theorem NodeWords.err7 {S C : ℤ} {s c : ℝ} (h : NodeWords S C s c) (hs0 : 1 / 1806 ≤ s) :
    |(rDiv (-(C * ((2 ^ 48 : ℕ) : ℤ))) (484 * S.toNat) : ℝ) - 2 ^ 48 * -(c / (22 ^ 2 * s))| ≤
      1 := by
  have hs : 0 < s := lt_of_lt_of_le (by norm_num) hs0
  have hS0 : (2 : ℝ) ^ 62 / 1806 - 1 ≤ S := by
    have := (abs_le.mp h.sin).1
    nlinarith
  have hSpos : (0 : ℝ) < S := lt_of_lt_of_le (by norm_num) hS0
  have hSz : 0 < S := by exact_mod_cast hSpos
  have hcast : ((S.toNat : ℕ) : ℝ) = (S : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hSz.le]
  have hd : 0 < 484 * S.toNat := Nat.mul_pos (by norm_num) (by omega)
  have hq := abs_rDiv_sub_le (-(C * ((2 ^ 48 : ℕ) : ℤ))) hd
  set q := rDiv (-(C * ((2 ^ 48 : ℕ) : ℤ))) (484 * S.toNat)
  have hnd : (((-(C * ((2 ^ 48 : ℕ) : ℤ)) : ℤ) : ℝ) / ((484 * S.toNat : ℕ) : ℝ)) =
      -((C : ℝ) * 2 ^ 48) / (484 * S) := by
    rw [Nat.cast_mul, hcast]; push_cast; ring
  rw [hnd] at hq
  have key : -((C : ℝ) * 2 ^ 48) / (484 * S) - 2 ^ 48 * -(c / (22 ^ 2 * s)) =
      -(2 ^ 48 / 484 * ((((C : ℝ) - 2 ^ 62 * c) * s - c * ((S : ℝ) - 2 ^ 62 * s)) /
        (S * s))) := by
    field_simp
    ring
  have hnum : |((C : ℝ) - 2 ^ 62 * c) * s - c * ((S : ℝ) - 2 ^ 62 * s)| ≤ 1807 * s := by
    have h1 : |((C : ℝ) - 2 ^ 62 * c) * s| ≤ s := by
      rw [abs_mul, abs_of_pos hs]; nlinarith [h.cos, abs_nonneg ((C : ℝ) - 2 ^ 62 * c)]
    have h2 : |c * ((S : ℝ) - 2 ^ 62 * s)| ≤ 1 := by
      rw [abs_mul]
      nlinarith [h.hc, h.sin, abs_nonneg c, abs_nonneg ((S : ℝ) - 2 ^ 62 * s)]
    have := abs_sub_le_add (((C : ℝ) - 2 ^ 62 * c) * s) (c * ((S : ℝ) - 2 ^ 62 * s))
    nlinarith
  have e : |-((C : ℝ) * 2 ^ 48) / (484 * S) - 2 ^ 48 * -(c / (22 ^ 2 * s))| ≤ 1 / 2 := by
    rw [key, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48 / 484), abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < S * s)]
    have hS0' : (0 : ℝ) < 2 ^ 62 / 1806 - 1 := by norm_num
    calc (2 : ℝ) ^ 48 / 484 *
          (|((C : ℝ) - 2 ^ 62 * c) * s - c * ((S : ℝ) - 2 ^ 62 * s)| / ((S : ℝ) * s))
        ≤ 2 ^ 48 / 484 * (1807 * s / ((S : ℝ) * s)) := by gcongr
      _ = 2 ^ 48 / 484 * 1807 / (S : ℝ) := by field_simp
      _ ≤ 2 ^ 48 / 484 * 1807 / (2 ^ 62 / 1806 - 1) := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have := (abs_sub_le _ (-((C : ℝ) * 2 ^ 48) / (484 * S)) _).trans (add_le_add hq e)
  linarith

/-! ### The stored node words -/

/-- The residual kernel sine word is the sine row of the stored 1806-panel
trigonometric table. -/
theorem nodeSin_eq (j : ℕ) : residualKernel.nodeSin j = nodeValue 1806 resTrigLit 1 1 j := by
  unfold ResidualKernel.nodeSin nodeValue
  rw [one_mul]
  rfl

/-- The residual kernel cosine word is the cosine row of the stored 1806-panel
trigonometric table. -/
theorem nodeCos_eq (j : ℕ) : residualKernel.nodeCos j = nodeValue 1806 resTrigLit 0 1 j := by
  unfold ResidualKernel.nodeCos nodeValue
  rw [one_mul, add_zero]
  rfl

/-- At each residual node, the stored sine and cosine satisfy the unit word-error
bounds at scale `2^62` and the exact values have magnitude at most one. -/
theorem nodeWords_resBeta (j : ℕ) :
    NodeWords (residualKernel.nodeSin j) (residualKernel.nodeCos j) (Real.sin (resBeta j))
      (Real.cos (resBeta j)) := by
  have hs := nodeValue_sin_sound (by norm_num) storedTrig1806 1 j
  have hc := nodeValue_cos_sound (by norm_num) storedTrig1806 1 j
  rw [← nodeSin_eq] at hs
  rw [← nodeCos_eq] at hc
  push_cast at hs hc
  simp only [one_mul] at hs hc
  exact ⟨hs, hc, Real.abs_sin_le_one _, Real.abs_cos_le_one _⟩

/-- The stored sine at the zero residual node is exactly zero. -/
theorem nodeSin_zero : residualKernel.nodeSin 0 = 0 := by
  decide +kernel

/-- On the nodes `1 ≤ j ≤ 1806`, `sin β_j ≥ j / 1806 ≥ 1 / 1806`. -/
theorem one_div_le_sin_resBeta {j : ℕ} (hj0 : 1 ≤ j) (hj : j ≤ 1806) :
    1 / 1806 ≤ Real.sin (resBeta j) := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj0
  have hj'' : (j : ℝ) ≤ 1806 := by exact_mod_cast hj
  have hpi := Real.pi_pos
  have h := Real.mul_le_sin (x := resBeta j) (by unfold resBeta; positivity) (by
    unfold resBeta
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith)
  have e : 2 / Real.pi * resBeta j = j / 1806 := by
    unfold resBeta; field_simp
  rw [e] at h
  calc (1 : ℝ) / 1806 ≤ j / 1806 := by gcongr
    _ ≤ _ := h

/-! ### The node constants -/

/-- **The node constants.** At every node `j ≤ 1806` the node constant `n < 13` is within
`ncErr n` of `2^48` times its real value at `β_j`. -/
theorem abs_nodeConst_sub_le {j n : ℕ} (hj : j ≤ 1806) (hn : n < 13) :
    |(residualKernel.nodeConst j n : ℝ) - 2 ^ 48 * resNodeConst n (resBeta j)| ≤ ncErr n := by
  have h := nodeWords_resBeta j
  interval_cases n
  · exact h.err0
  · exact h.err1
  · exact h.err2
  · exact h.err3
  · exact h.err4
  · exact h.err5
  · exact h.err6
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have e : residualKernel.nodeConst 0 7 = 0 := by
        change rDiv _ (484 * (residualKernel.nodeSin 0).toNat) = 0
        rw [nodeSin_zero]
        unfold ResidualKernel.rDiv
        simp
      rw [e]
      simp [resNodeConst, resBeta, coefN, ncErr]
    · exact h.err7 (one_div_le_sin_resBeta hj0 hj)
  · exact NodeWords.err_prod h.err2 h.err1 (by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 22)]
      have := mul_le_mul h.hs h.hc (abs_nonneg _) zero_le_one
      linarith) h.hc
  · exact NodeWords.err_prod h.err2 h.err0 (by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 22)]
      have := mul_le_mul h.hs h.hc (abs_nonneg _) zero_le_one
      linarith) h.hs
  · exact h.err10
  · exact h.err11
  · have hq := abs_rDiv_sub_le ((2 ^ 48 : ℕ) : ℤ) (den := 22) (by norm_num)
    have e12 : residualKernel.nodeConst j 12 = rDiv ((2 ^ 48 : ℕ) : ℤ) 22 := rfl
    have e : ((((2 ^ 48 : ℕ) : ℤ) : ℝ) / ((22 : ℕ) : ℝ)) = 2 ^ 48 * (1 / 22) := by
      push_cast; ring
    rw [e, ← e12] at hq
    exact hq

end NavierStokes.Nonuniqueness.Determinant
