/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.RadialCoefficients
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Complex.ExponentialBounds
import PDE.Analysis.SpecialFunctions.SphericalBessel.Bounds
import PDE.Numerics.Certificates.TensorSplineNodes.Evaluation

/-!
# Packed evaluation of the reduced radial factors at rational points

For modes `mode 0, …, mode (n - 1)`, the rounded coefficients `radialCoeffInt E P (mode k) c p`
of all modes at one power `p` form one packed row (`radialCoeffRow`), and one packed polynomial
evaluation (`packedPowerRow`) at a point `s = u / v ∈ [0, 1]` gives every mode at once
(`radialNodeRow`).

`radialModeCheck` decides, in natural-number arithmetic, the conditions on one mode under which
the polynomial is close to the reduced radial factor at the stored root: the series condition
`α₀² ≤ 2 (K + 1)(2(l - 1) + 2K + 3)`, the tail bounds `τ_{m,K}(α₀) ≤ 2 ^ (-T)` for
`m = l - 1, l, l + 1`, and bounds `α₀ ∈ [1, 100]`, `|α₀ - (l+2)(l-1)/α₀| ≤ 2 ^ 14`,
`|β_Y| ≤ 2 ^ 19`, `l ≤ 96`. Under it the polynomial approximates every component within
`2 ^ (22 - T)` on `[0, 1]` (`abs_radialFactorReduced_sub_sum_le`), and the real coefficients are
at most `2 ^ 167` (`abs_radialCoeffReal_le`, from `|τ_{m,t}(α)| ≤ α^(m+2t)/(m+2t)!` and
`e^100 < 2^145`), so the rounded ones are at most `2 ^ (P + 168)` units
(`natAbs_radialCoeffInt_le`) and need no check.

`abs_signedSlot_radialNodeRow_sub_le` combines the three errors: the packed values are within
`2 ^ G N² + 2 ^ Pₛ N (K + 2) + 2 ^ (Pₛ + P_C) 2 ^ (22 - T)` of `2 ^ (Pₛ + P_C)` times the
reduced radial factors at `s`.

The coefficient rows of `Ball/RadialRows/` are written by `Computation/Ball/generate-radial-rows.py`
and the mode tables of `Ball/Data/RadialModes/` by `Computation/Ball/radial-modes.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open Real Finset Nat
open PDE.Analysis PDE.Analysis.SpecialFunctions PDE.Fluid.Stokes.Ball CAS.Numerics

/-! ### The tail check of one mode -/

/-- The natural-number form of `τ_{m,K}(a / 2 ^ E) ≤ 2 ^ (-T)`. -/
def tailCheck (E T a m K : ℕ) : Bool :=
  Nat.ble (Nat.mul (Nat.pow a (m + 2 * K)) (Nat.pow 2 T))
    (Nat.mul (Nat.pow 2 (E * (m + 2 * K) + K))
      (Nat.mul (natFactorial K) (oddDoubleFactorial (m + K))))

/-- `|x - y| ≤ b` for naturals, without integer arithmetic. -/
def natDistLe (x y b : ℕ) : Bool := Nat.ble (Nat.sub x y) b && Nat.ble (Nat.sub y x) b

/-- The conditions on one mode for the polynomial approximation of its reduced radial
factors. -/
def radialModeCheck (E T Kmax N : ℕ) (md : RadialMode) : Bool :=
  let l := md.degree
  let a := md.numerator
  let K := md.terms
  let Q := Nat.pow 2 E
  Nat.ble 1 l && Nat.ble l 96 && Nat.ble K Kmax && Nat.ble (l + 1 + 2 * K) N &&
  (if a = 0 then (match md.kind with | .meridional => true | .azimuthal => false) else
    Nat.ble Q a && Nat.ble a (100 * Q) &&
    Nat.ble (a * a) (Q * Q * (2 * (K + 1) * (2 * (l - 1) + 2 * K + 3))) &&
    tailCheck E T a (l - 1) K && tailCheck E T a l K && tailCheck E T a (l + 1) K &&
    natDistLe (a * a) ((l + 2) * (l - 1) * (Q * Q)) (2 ^ 14 * (a * Q)) &&
    natDistLe (a * a) (l * (l - 1) * (l + 2) * (Q * Q)) (2 ^ 19 * ((2 * l + 1) * (Q * Q))))

/-- A passing tail check bounds the spherical-Bessel series remainder by `2^-T` at the dyadic root
`a / 2^E`. -/
theorem tailBound_le_of_tailCheck {E T a m K : ℕ} (h : tailCheck E T a m K = true) :
    sphericalBesselTailBound m K ((a : ℝ) / 2 ^ E) ≤ 1 / 2 ^ T := by
  unfold tailCheck at h
  simp only [Nat.ble_eq, Nat.pow_eq, Nat.mul_eq] at h
  rw [natFactorial_eq, oddDoubleFactorial_eq,
    show 2 * (m + K) + 1 = 2 * m + 2 * K + 1 by ring] at h
  have hR : ((a ^ (m + 2 * K) * 2 ^ T : ℕ) : ℝ) ≤
      ((2 ^ (E * (m + 2 * K) + K) * (K ! * (2 * m + 2 * K + 1)‼) : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at hR
  unfold sphericalBesselTailBound
  have hf : (0 : ℝ) < K ! := by exact_mod_cast Nat.factorial_pos K
  have hd : (0 : ℝ) < ((2 * m + 2 * K + 1)‼ : ℕ) := by
    exact_mod_cast Nat.doubleFactorial_pos (2 * m + 2 * K + 1)
  have h2 : (2 : ℝ) ^ (E * (m + 2 * K) + K) = ((2 : ℝ) ^ E) ^ (m + 2 * K) * 2 ^ K := by
    rw [pow_add, pow_mul]
  rw [h2] at hR
  rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc (a : ℝ) ^ (m + 2 * K) * 2 ^ T ≤ _ := hR
    _ = _ := by ring

/-- A passing natural distance check gives the corresponding real absolute-difference bound. -/
theorem abs_sub_le_of_natDistLe {x y b : ℕ} (h : natDistLe x y b = true) :
    |(x : ℝ) - y| ≤ b := by
  unfold natDistLe at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.sub_eq] at h
  rw [abs_le]
  constructor
  · have : (y : ℝ) - x ≤ b := by
      have h' := h.2
      rcases le_total x y with hxy | hxy
      · have : ((y - x : ℕ) : ℝ) = y - x := by rw [Nat.cast_sub hxy]
        have h'' : ((y - x : ℕ) : ℝ) ≤ b := by exact_mod_cast h'
        linarith
      · have : (y : ℝ) ≤ x := by exact_mod_cast hxy
        have : (0 : ℝ) ≤ b := Nat.cast_nonneg b
        linarith
    linarith
  · rcases le_total y x with hxy | hxy
    · have : ((x - y : ℕ) : ℝ) = x - y := by rw [Nat.cast_sub hxy]
      have h'' : ((x - y : ℕ) : ℝ) ≤ b := by exact_mod_cast h.1
      linarith
    · have : (x : ℝ) ≤ y := by exact_mod_cast hxy
      have : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      linarith

private theorem sum_ite_zero_mul_pow {N : ℕ} (hN : 0 < N) (s : ℝ) :
    ∑ p ∈ range N, (if p = 0 then (1 : ℝ) else 0) * s ^ p = 1 := by
  simp only [ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq' (range N) 0 (fun p ↦ s ^ p)]
  simp [hN]

/-- Under `radialModeCheck`, the polynomial with the real coefficients approximates every
component of the reduced radial factor at the stored root within `2 ^ 22 / 2 ^ T` on
`[0, 1]`. -/
theorem abs_radialFactorReduced_sub_sum_le {E T Kmax N : ℕ} {md : RadialMode}
    (h : radialModeCheck E T Kmax N md = true) (c : ℕ) {s : ℝ} (hs₀ : 0 ≤ s)
    (hs₁ : s ≤ 1) :
    |radialFactorReduced md (md.root E) c s -
        ∑ p ∈ range N, radialCoeffReal E md c p * s ^ p| ≤ 2 ^ 22 / 2 ^ T := by
  obtain ⟨k, l, a, K⟩ := md
  unfold radialModeCheck at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨hl1, hl96⟩, hKmax⟩, hN⟩, hrest⟩ := h
  have hT : (0 : ℝ) < 2 ^ 22 / 2 ^ T := by positivity
  have hN0 : 0 < N := by omega
  by_cases ha : a = 0
  · subst ha
    cases k with
    | azimuthal => simp at hrest
    | meridional =>
      simp only [radialFactorReduced, radialCoeffReal, ↓reduceIte]
      rw [sum_ite_zero_mul_pow hN0, sub_self, abs_zero]
      exact hT.le
  simp only [ha, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hrest
  obtain ⟨⟨⟨⟨⟨⟨⟨hQa, ha100⟩, hKa⟩, ht₁⟩, ht₂⟩, ht₃⟩, hd₁⟩, hd₂⟩ := hrest
  set Q : ℕ := Nat.pow 2 E with hQ
  have hQpos : (0 : ℝ) < (Q : ℝ) := by rw [hQ, Nat.pow_eq]; push_cast; positivity
  have hQR : ((Q : ℕ) : ℝ) = (2 : ℝ) ^ E := by rw [hQ, Nat.pow_eq]; push_cast; rfl
  have haR : (Q : ℝ) ≤ a := by exact_mod_cast hQa
  have hapos : (0 : ℝ) < a := hQpos.trans_le haR
  set α : ℝ := (a : ℝ) / 2 ^ E with hα
  have hαpos : 0 < α := by rw [hα, ← hQR]; positivity
  have hαa : (a : ℝ) = α * Q := by rw [hα, hQR]; field_simp
  -- the series condition
  have hK : α ^ 2 ≤ 2 * (K + 1) * (2 * (l - 1 : ℕ) + 2 * K + 3) := by
    have h' : ((a * a : ℕ) : ℝ) ≤
        ((Q * Q * (2 * (K + 1) * (2 * (l - 1) + 2 * K + 3)) : ℕ) : ℝ) := by
      exact_mod_cast hKa
    push_cast at h'
    rw [hαa] at h'
    have hQQ : (0 : ℝ) < Q * Q := by positivity
    nlinarith
  have hτ (m : ℕ) (hm : tailCheck E T a m K = true) :
      sphericalBesselTailBound m K α ≤ 1 / 2 ^ T := tailBound_le_of_tailCheck hm
  have hτ0 (m : ℕ) : 0 ≤ sphericalBesselTailBound m K α :=
    sphericalBesselTailBound_nonneg m K hαpos.le
  -- the factor bounds
  have hf : |(α ^ 2 - (l + 2) * (l - 1)) / α| ≤ 2 ^ 14 := by
    have h' := abs_sub_le_of_natDistLe hd₁
    push_cast at h'
    rw [Nat.cast_sub hl1] at h'
    push_cast at h'
    rw [hαa] at h'
    have hq : (α ^ 2 - (l + 2) * (l - 1)) / α =
        ((α * Q) * (α * Q) - (l + 2) * (l - 1) * (Q * Q)) / ((α * Q) * Q) := by
      field_simp
    have hden : (0 : ℝ) < α * Q * Q := mul_pos (mul_pos hαpos hQpos) hQpos
    rw [hq, abs_div, abs_of_pos hden, div_le_iff₀ hden]
    norm_num at h' ⊢
    linarith
  have hbY : |radialCoeffY l α| ≤ 2 ^ 19 := by
    have h' := abs_sub_le_of_natDistLe hd₂
    push_cast at h'
    rw [Nat.cast_sub hl1] at h'
    push_cast at h'
    rw [hαa] at h'
    have h2l : (0 : ℝ) < 2 * l + 1 := by positivity
    have hq : radialCoeffY l α =
        ((α * Q) * (α * Q) - l * (l - 1) * (l + 2) * (Q * Q)) / ((2 * l + 1) * (Q * Q)) := by
      unfold radialCoeffY
      field_simp
    have hden : (0 : ℝ) < (2 * l + 1) * (Q * Q) := mul_pos h2l (mul_pos hQpos hQpos)
    rw [hq, abs_div, abs_of_pos hden, div_le_iff₀ hden]
    norm_num at h' ⊢
    linarith
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hl96R : (l : ℝ) ≤ 96 := by exact_mod_cast hl96
  have hTpos : (0 : ℝ) < 1 / 2 ^ T := by positivity
  cases k with
  | azimuthal =>
    simp only [radialFactorReduced, radialCoeffReal, RadialMode.root]
    by_cases hc0 : c = 0
    · simp only [hc0, ↓reduceIte]
      have hK' : α ^ 2 ≤ 2 * (K + 1) * (2 * l + 2 * K + 3) := hK.trans (by
        gcongr; exact_mod_cast Nat.sub_le l 1)
      refine (abs_sphericalBesselJ_mul_sub_seriesCoeff_le (by omega) hαpos.le hs₀ hs₁
        hK').trans ((hτ l ht₂).trans ?_)
      rw [div_le_div_iff_of_pos_right (by positivity)]
      norm_num
    · simp only [hc0, ↓reduceIte, zero_mul, sum_const_zero, sub_zero, abs_zero]
      exact hT.le
  | meridional =>
    simp only [radialFactorReduced, radialCoeffReal, RadialMode.root, ha, ↓reduceIte]
    by_cases hc0 : c = 0
    · simp only [hc0, ↓reduceIte]
      refine (abs_reducedRadialY_sub_sum_le hl1 (by omega) hαpos hs₀ hs₁ hK).trans ?_
      unfold reducedRadialYTail
      have e₁ := hτ (l - 1) ht₁
      have e₂ := hτ l ht₂
      have e₃ := hτ (l + 1) ht₃
      have : (l : ℝ) * (|(α ^ 2 - (l + 2) * (l - 1)) / α| * sphericalBesselTailBound l K α) ≤
          96 * (2 ^ 14 * (1 / 2 ^ T)) :=
        mul_le_mul hl96R (mul_le_mul hf e₂ (hτ0 l) (by positivity)) (by
          exact mul_nonneg (abs_nonneg _) (hτ0 l)) (by positivity)
      have : |radialCoeffY l α| * (sphericalBesselTailBound (l - 1) K α +
          sphericalBesselTailBound (l + 1) K α) ≤ 2 ^ 19 * (1 / 2 ^ T + 1 / 2 ^ T) :=
        mul_le_mul hbY (add_le_add e₁ e₃) (add_nonneg (hτ0 _) (hτ0 _)) (by positivity)
      have h22 : (96 : ℝ) * (2 ^ 14 * (1 / 2 ^ T)) + 2 ^ 19 * (1 / 2 ^ T + 1 / 2 ^ T) ≤
          2 ^ 22 / 2 ^ T := by
        rw [show (2 : ℝ) ^ 22 / 2 ^ T = 2 ^ 22 * (1 / 2 ^ T) by ring]
        nlinarith
      linarith
    · simp only [hc0, ↓reduceIte]
      refine (abs_reducedRadialX_sub_sum_le hl1 (by omega) hαpos hs₀ hs₁ hK).trans ?_
      unfold reducedRadialXTail
      have e₁ := hτ (l - 1) ht₁
      have e₂ := hτ l ht₂
      have e₃ := hτ (l + 1) ht₃
      have hl1R : (1 : ℝ) ≤ l := by exact_mod_cast hl1
      have hbX : |radialCoeffX l α| * (2 * l + 1) ≤ 2 ^ 19 * 2 := by
        unfold radialCoeffX
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < l * (l + 1)), div_mul_eq_mul_div,
          div_le_iff₀ (by positivity)]
        have := abs_nonneg (radialCoeffY l α)
        nlinarith
      have : |(α ^ 2 - (l + 2) * (l - 1)) / α| * sphericalBesselTailBound l K α ≤
          2 ^ 14 * (1 / 2 ^ T) := mul_le_mul hf e₂ (hτ0 l) (by positivity)
      have : |radialCoeffX l α| * ((l + 1) * sphericalBesselTailBound (l - 1) K α +
          l * sphericalBesselTailBound (l + 1) K α) ≤ 2 ^ 19 * 2 * (1 / 2 ^ T) := by
        calc _ ≤ |radialCoeffX l α| * ((l + 1) * (1 / 2 ^ T) + l * (1 / 2 ^ T)) := by
              gcongr
          _ = |radialCoeffX l α| * (2 * l + 1) * (1 / 2 ^ T) := by ring
          _ ≤ 2 ^ 19 * 2 * (1 / 2 ^ T) := by gcongr
      have h22 : (2 : ℝ) ^ 14 * (1 / 2 ^ T) + 2 ^ 19 * 2 * (1 / 2 ^ T) ≤ 2 ^ 22 / 2 ^ T := by
        rw [show (2 : ℝ) ^ 22 / 2 ^ T = 2 ^ 22 * (1 / 2 ^ T) by ring]
        nlinarith
      linarith

/-! ### A priori size of the coefficients -/

/-- The factorial of the series degree is bounded by the scaled spherical-Bessel term
denominator. -/
theorem factorial_le_scaledTermDen (m t : ℕ) :
    (m + 2 * t)! ≤ 2 ^ t * t ! * (2 * m + 2 * t + 1)‼ := by
  induction m with
  | zero =>
    have h := Nat.factorial_eq_mul_doubleFactorial (2 * t)
    rw [Nat.doubleFactorial_two_mul] at h
    simp only [Nat.zero_add, Nat.mul_zero]
    calc (2 * t)! ≤ (2 * t + 1)! := Nat.factorial_le (by omega)
      _ = 2 ^ t * t ! * (2 * t + 1)‼ := by rw [h]; ring
  | succ m ih =>
    rw [show 2 * (m + 1) + 2 * t + 1 = (2 * m + 2 * t + 1) + 2 by ring,
      Nat.doubleFactorial_add_two, show m + 1 + 2 * t = (m + 2 * t) + 1 by ring,
      Nat.factorial_succ]
    calc (m + 2 * t + 1) * (m + 2 * t)! ≤ (2 * m + 2 * t + 1 + 2) *
          (2 ^ t * t ! * (2 * m + 2 * t + 1)‼) := Nat.mul_le_mul (by omega) ih
      _ = _ := by ring

/-- For nonnegative root parameter, each scaled Bessel term is bounded by the corresponding
exponential-series term. -/
theorem abs_scaledTerm_le (m t : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    |sphericalBesselScaledTerm m t α| ≤ α ^ (m + 2 * t) / (m + 2 * t)! := by
  unfold sphericalBesselScaledTerm
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow, abs_of_nonneg hα]
  have hd := Nat.doubleFactorial_pos (2 * m + 2 * t + 1)
  have hf := Nat.factorial_pos t
  have hden : (0 : ℝ) < 2 ^ t * ((t ! : ℝ) * ((2 * m + 2 * t + 1)‼ : ℕ)) := by positivity
  rw [abs_of_pos hden]
  have hle : ((m + 2 * t)! : ℝ) ≤ 2 ^ t * ((t ! : ℝ) * ((2 * m + 2 * t + 1)‼ : ℕ)) := by
    have := factorial_le_scaledTermDen m t
    rw [← mul_assoc]
    exact_mod_cast this
  exact div_le_div_of_nonneg_left (pow_nonneg hα _) (by positivity) hle

/-- The absolute sum of any finite initial spherical-Bessel series is at most `exp α` for
nonnegative `α`. -/
theorem sum_abs_scaledTerm_le (l K : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    ∑ t ∈ range K, |sphericalBesselScaledTerm l t α| ≤ Real.exp α := by
  have hinj : Set.InjOn (fun t ↦ l + 2 * t) (range K) := fun a _ b _ h ↦ by
    simp only at h; omega
  calc ∑ t ∈ range K, |sphericalBesselScaledTerm l t α|
      ≤ ∑ t ∈ range K, α ^ (l + 2 * t) / (l + 2 * t)! :=
        sum_le_sum fun t _ ↦ abs_scaledTerm_le l t hα
    _ = ∑ n ∈ (range K).image (fun t ↦ l + 2 * t), α ^ n / n ! :=
        (sum_image (f := fun n ↦ α ^ n / (n ! : ℝ)) hinj).symm
    _ ≤ ∑ n ∈ range (l + 2 * K), α ^ n / n ! := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ ↦ by positivity
        intro n hn
        simp only [mem_image, mem_range] at hn ⊢
        obtain ⟨t, ht, rfl⟩ := hn
        omega
    _ ≤ Real.exp α := Real.sum_le_exp_of_nonneg hα _

/-- Each supported or zero-extended truncated series coefficient has magnitude at most `exp α` for
nonnegative `α`. -/
theorem abs_seriesCoeff_le (m K : ℕ) {α : ℝ} (hα : 0 ≤ α) (p : ℕ) :
    |seriesCoeff m K α p| ≤ Real.exp α := by
  unfold seriesCoeff
  split_ifs
  · exact (abs_scaledTerm_le m _ hα).trans (Real.pow_div_factorial_le_exp _ hα _)
  · rw [abs_zero]; exact (Real.exp_pos α).le

/-- The exponential at 100 is strictly below `2^145`. -/
theorem exp_hundred_lt : Real.exp 100 < 2 ^ 145 := by
  have h : Real.exp 100 = Real.exp 1 ^ 100 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  calc Real.exp 1 ^ 100 < 2.7182818286 ^ 100 :=
        pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
    _ < 2 ^ 145 := by norm_num

/-- Under `radialModeCheck`, the real coefficients are at most `2 ^ 167` in absolute value. -/
theorem abs_radialCoeffReal_le {E T Kmax N : ℕ} {md : RadialMode}
    (h : radialModeCheck E T Kmax N md = true) (c p : ℕ) :
    |radialCoeffReal E md c p| ≤ 2 ^ 167 := by
  obtain ⟨k, l, a, K⟩ := md
  unfold radialModeCheck at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨hl1, hl96⟩, _⟩, _⟩, hrest⟩ := h
  by_cases ha : a = 0
  · subst ha
    cases k with
    | azimuthal => simp at hrest
    | meridional =>
      simp only [radialCoeffReal, ↓reduceIte]
      split_ifs <;> norm_num
  simp only [ha, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hrest
  obtain ⟨⟨⟨⟨⟨⟨⟨hQa, ha100⟩, _⟩, _⟩, _⟩, _⟩, hd₁⟩, hd₂⟩ := hrest
  set Q : ℕ := Nat.pow 2 E with hQ
  have hQpos : (0 : ℝ) < (Q : ℝ) := by rw [hQ, Nat.pow_eq]; push_cast; positivity
  have hQR : ((Q : ℕ) : ℝ) = (2 : ℝ) ^ E := by rw [hQ, Nat.pow_eq]; push_cast; rfl
  set α : ℝ := (a : ℝ) / 2 ^ E with hα
  have hαpos : 0 < α := by
    have : (Q : ℝ) ≤ a := by exact_mod_cast hQa
    rw [hα, ← hQR]; exact div_pos (hQpos.trans_le this) hQpos
  have hα100 : α ≤ 100 := by
    have : (a : ℝ) ≤ 100 * Q := by exact_mod_cast ha100
    rw [hα, ← hQR, div_le_iff₀ hQpos]; linarith
  have hexp : Real.exp α ≤ 2 ^ 145 :=
    (Real.exp_le_exp.mpr hα100).trans exp_hundred_lt.le
  have hαa : (a : ℝ) = α * Q := by rw [hα, hQR]; field_simp
  have hf : |(α ^ 2 - (l + 2) * (l - 1)) / α| ≤ 2 ^ 14 := by
    have h' := abs_sub_le_of_natDistLe hd₁
    push_cast at h'
    rw [Nat.cast_sub hl1] at h'
    push_cast at h'
    rw [hαa] at h'
    have hq : (α ^ 2 - (l + 2) * (l - 1)) / α =
        ((α * Q) * (α * Q) - (l + 2) * (l - 1) * (Q * Q)) / ((α * Q) * Q) := by
      field_simp
    have hden : (0 : ℝ) < α * Q * Q := mul_pos (mul_pos hαpos hQpos) hQpos
    rw [hq, abs_div, abs_of_pos hden, div_le_iff₀ hden]
    norm_num at h' ⊢
    linarith
  have hbY : |radialCoeffY l α| ≤ 2 ^ 19 := by
    have h' := abs_sub_le_of_natDistLe hd₂
    push_cast at h'
    rw [Nat.cast_sub hl1] at h'
    push_cast at h'
    rw [hαa] at h'
    have h2l : (0 : ℝ) < 2 * l + 1 := by positivity
    have hq : radialCoeffY l α =
        ((α * Q) * (α * Q) - l * (l - 1) * (l + 2) * (Q * Q)) / ((2 * l + 1) * (Q * Q)) := by
      unfold radialCoeffY
      field_simp
    have hden : (0 : ℝ) < (2 * l + 1) * (Q * Q) := mul_pos h2l (mul_pos hQpos hQpos)
    rw [hq, abs_div, abs_of_pos hden, div_le_iff₀ hden]
    norm_num at h' ⊢
    linarith
  have hl96R : (l : ℝ) ≤ 96 := by exact_mod_cast hl96
  have hl1R : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have hE := Real.exp_pos α
  have hA : |radialCoeffATrunc l K α| ≤ 2 ^ 14 * Real.exp α := by
    unfold radialCoeffATrunc
    rw [show -(α ^ 2 - (l + 2) * (l - 1)) * (∑ t ∈ range K, sphericalBesselScaledTerm l t α) / α
      = -((α ^ 2 - (l + 2) * (l - 1)) / α) * (∑ t ∈ range K, sphericalBesselScaledTerm l t α) by
        ring, abs_mul, abs_neg]
    exact mul_le_mul hf ((abs_sum_le_sum_abs _ _).trans (sum_abs_scaledTerm_le l K hαpos.le))
      (abs_nonneg _) (by positivity)
  have hs (m : ℕ) := abs_seriesCoeff_le m K hαpos.le p
  have hite (x : ℝ) (b : ℝ) (hx : |x| ≤ b) (hb : 0 ≤ b) :
      |(if p = l - 1 then x else 0)| ≤ b := by
    split_ifs
    · exact hx
    · rw [abs_zero]; exact hb
  cases k with
  | azimuthal =>
    simp only [radialCoeffReal, RadialMode.root]
    split_ifs
    · exact (hs l).trans (hexp.trans (by norm_num))
    · norm_num
  | meridional =>
    simp only [radialCoeffReal, RadialMode.root, ha, ↓reduceIte]
    split_ifs
    · unfold reducedRadialYCoeff
      have h1 := hite (l * radialCoeffATrunc l K α) (96 * (2 ^ 14 * Real.exp α))
        (by rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ l)]
            exact mul_le_mul hl96R hA (abs_nonneg _) (by norm_num)) (by positivity)
      have h2 : |radialCoeffY l α * (seriesCoeff (l - 1) K α p + seriesCoeff (l + 1) K α p)| ≤
          2 ^ 19 * (Real.exp α + Real.exp α) := by
        rw [abs_mul]
        exact mul_le_mul hbY ((abs_add_le _ _).trans (add_le_add (hs _) (hs _)))
          (abs_nonneg _) (by norm_num)
      calc _ ≤ 96 * (2 ^ 14 * Real.exp α) + 2 ^ 19 * (Real.exp α + Real.exp α) :=
            (abs_add_le _ _).trans (add_le_add h1 h2)
        _ ≤ 2 ^ 22 * Real.exp α := by nlinarith
        _ ≤ 2 ^ 22 * 2 ^ 145 := by gcongr
        _ = 2 ^ 167 := by norm_num
    · unfold reducedRadialXCoeff
      have h1 := hite (radialCoeffATrunc l K α) (2 ^ 14 * Real.exp α) hA (by positivity)
      have hbX : |radialCoeffX l α| * (2 * l + 1) ≤ 2 ^ 19 * 2 := by
        unfold radialCoeffX
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < l * (l + 1)), div_mul_eq_mul_div,
          div_le_iff₀ (by positivity)]
        have := abs_nonneg (radialCoeffY l α)
        nlinarith
      have h2 : |radialCoeffX l α * ((l + 1) * seriesCoeff (l - 1) K α p -
          l * seriesCoeff (l + 1) K α p)| ≤ 2 ^ 19 * 2 * Real.exp α := by
        rw [abs_mul]
        calc _ ≤ |radialCoeffX l α| * ((l + 1) * Real.exp α + l * Real.exp α) := by
              gcongr
              refine (abs_sub _ _).trans (add_le_add ?_ ?_)
              · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < l + 1)]
                exact mul_le_mul_of_nonneg_left (hs _) (by positivity)
              · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ l)]
                exact mul_le_mul_of_nonneg_left (hs _) (by positivity)
          _ = |radialCoeffX l α| * (2 * l + 1) * Real.exp α := by ring
          _ ≤ 2 ^ 19 * 2 * Real.exp α := by gcongr
      calc _ ≤ 2 ^ 14 * Real.exp α + 2 ^ 19 * 2 * Real.exp α :=
            (abs_add_le _ _).trans (add_le_add h1 h2)
        _ ≤ 2 ^ 22 * Real.exp α := by nlinarith
        _ ≤ 2 ^ 22 * 2 ^ 145 := by gcongr
        _ = 2 ^ 167 := by norm_num

/-- Under `radialModeCheck`, every reduced radial factor at the stored root is at most `2 ^ 22`
on `[0, 1]`. -/
theorem abs_radialFactorReduced_root_le {E T Kmax N : ℕ} {md : RadialMode}
    (h : radialModeCheck E T Kmax N md = true) (c : ℕ) {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    |radialFactorReduced md (md.root E) c s| ≤ 2 ^ 22 := by
  obtain ⟨k, l, a, K⟩ := md
  unfold radialModeCheck at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨hl1, hl96⟩, _⟩, _⟩, hrest⟩ := h
  by_cases ha : a = 0
  · subst ha
    cases k with
    | azimuthal => simp at hrest
    | meridional =>
      simp only [radialFactorReduced, ↓reduceIte, abs_one]
      norm_num
  simp only [ha, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hrest
  obtain ⟨⟨⟨⟨⟨⟨⟨hQa, _⟩, _⟩, _⟩, _⟩, _⟩, hd₁⟩, hd₂⟩ := hrest
  set Q : ℕ := Nat.pow 2 E with hQ
  have hQpos : (0 : ℝ) < (Q : ℝ) := by rw [hQ, Nat.pow_eq]; push_cast; positivity
  have hQR : ((Q : ℕ) : ℝ) = (2 : ℝ) ^ E := by rw [hQ, Nat.pow_eq]; push_cast; rfl
  set α : ℝ := (a : ℝ) / 2 ^ E with hα
  have hαpos : 0 < α := by
    have : (Q : ℝ) ≤ a := by exact_mod_cast hQa
    rw [hα, ← hQR]; exact div_pos (hQpos.trans_le this) hQpos
  have hαa : (a : ℝ) = α * Q := by rw [hα, hQR]; field_simp
  have hf : |(α ^ 2 - (l + 2) * (l - 1)) / α| ≤ 2 ^ 14 := by
    have h' := abs_sub_le_of_natDistLe hd₁
    push_cast at h'
    rw [Nat.cast_sub hl1] at h'
    push_cast at h'
    rw [hαa] at h'
    have hq : (α ^ 2 - (l + 2) * (l - 1)) / α =
        ((α * Q) * (α * Q) - (l + 2) * (l - 1) * (Q * Q)) / ((α * Q) * Q) := by
      field_simp
    have hden : (0 : ℝ) < α * Q * Q := mul_pos (mul_pos hαpos hQpos) hQpos
    rw [hq, abs_div, abs_of_pos hden, div_le_iff₀ hden]
    norm_num at h' ⊢
    linarith
  have hbY : |radialCoeffY l α| ≤ 2 ^ 19 := by
    have h' := abs_sub_le_of_natDistLe hd₂
    push_cast at h'
    rw [Nat.cast_sub hl1] at h'
    push_cast at h'
    rw [hαa] at h'
    have h2l : (0 : ℝ) < 2 * l + 1 := by positivity
    have hq : radialCoeffY l α =
        ((α * Q) * (α * Q) - l * (l - 1) * (l + 2) * (Q * Q)) / ((2 * l + 1) * (Q * Q)) := by
      unfold radialCoeffY
      field_simp
    have hden : (0 : ℝ) < (2 * l + 1) * (Q * Q) := mul_pos h2l (mul_pos hQpos hQpos)
    rw [hq, abs_div, abs_of_pos hden, div_le_iff₀ hden]
    norm_num at h' ⊢
    linarith
  have hl96R : (l : ℝ) ≤ 96 := by exact_mod_cast hl96
  have hl1R : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have hA : |radialCoeffA l α| ≤ 2 ^ 14 := by
    unfold radialCoeffA
    rw [show -(α ^ 2 - (l + 2) * (l - 1)) * sphericalBesselJ l α / α =
      -((α ^ 2 - (l + 2) * (l - 1)) / α) * sphericalBesselJ l α by ring, abs_mul, abs_neg]
    calc _ ≤ 2 ^ 14 * 1 := mul_le_mul hf (abs_sphericalBesselJ_le_one l α) (abs_nonneg _)
          (by norm_num)
      _ = 2 ^ 14 := mul_one _
  have hpow : |s ^ (l - 1)| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg hs₀ _)]; exact pow_le_one₀ hs₀ hs₁
  have hj (m : ℕ) := abs_sphericalBesselJ_le_one m (α * s)
  cases k with
  | azimuthal =>
    simp only [radialFactorReduced, RadialMode.root]
    split_ifs
    · exact (hj l).trans (by norm_num)
    · norm_num
  | meridional =>
    simp only [radialFactorReduced, RadialMode.root, ha, ↓reduceIte]
    split_ifs
    · unfold reducedRadialY
      have h1 : |(l : ℝ) * radialCoeffA l α * s ^ (l - 1)| ≤ 96 * 2 ^ 14 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ l)]
        calc _ ≤ 96 * 2 ^ 14 * 1 := mul_le_mul (mul_le_mul hl96R hA (abs_nonneg _) (by norm_num))
              hpow (abs_nonneg _) (by norm_num)
          _ = 96 * 2 ^ 14 := mul_one _
      have h2 : |radialCoeffY l α * (sphericalBesselJ (l - 1) (α * s) +
          sphericalBesselJ (l + 1) (α * s))| ≤ 2 ^ 19 * 2 := by
        rw [abs_mul]
        exact mul_le_mul hbY ((abs_add_le _ _).trans (by linarith [hj (l - 1), hj (l + 1)]))
          (abs_nonneg _) (by norm_num)
      calc _ ≤ 96 * 2 ^ 14 + 2 ^ 19 * 2 := (abs_add_le _ _).trans (add_le_add h1 h2)
        _ ≤ 2 ^ 22 := by norm_num
    · unfold reducedRadialX
      have h1 : |radialCoeffA l α * s ^ (l - 1)| ≤ 2 ^ 14 := by
        rw [abs_mul]
        calc _ ≤ 2 ^ 14 * 1 := mul_le_mul hA hpow (abs_nonneg _) (by norm_num)
          _ = 2 ^ 14 := mul_one _
      have hbX : |radialCoeffX l α| * (2 * l + 1) ≤ 2 ^ 19 * 2 := by
        unfold radialCoeffX
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < l * (l + 1)), div_mul_eq_mul_div,
          div_le_iff₀ (by positivity)]
        have := abs_nonneg (radialCoeffY l α)
        nlinarith
      have h2 : |radialCoeffX l α * ((l + 1) * sphericalBesselJ (l - 1) (α * s) -
          l * sphericalBesselJ (l + 1) (α * s))| ≤ 2 ^ 19 * 2 := by
        rw [abs_mul]
        calc _ ≤ |radialCoeffX l α| * (2 * l + 1) := by
              gcongr
              refine (abs_sub _ _).trans ?_
              rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < l + 1),
                abs_of_nonneg (by positivity : (0 : ℝ) ≤ l)]
              nlinarith [hj (l - 1), hj (l + 1), abs_nonneg (sphericalBesselJ (l - 1) (α * s)),
                abs_nonneg (sphericalBesselJ (l + 1) (α * s))]
          _ ≤ 2 ^ 19 * 2 := hbX
      calc _ ≤ 2 ^ 14 + 2 ^ 19 * 2 := (abs_add_le _ _).trans (add_le_add h1 h2)
        _ ≤ 2 ^ 22 := by norm_num

/-- Under `radialModeCheck`, the rounded coefficients are at most `2 ^ (P + 168)` units. -/
theorem natAbs_radialCoeffInt_le {E P T Kmax N : ℕ} (hKP : Kmax + 2 ≤ 2 ^ (P + 167))
    {md : RadialMode} (h : radialModeCheck E T Kmax N md = true) (c p : ℕ) :
    (radialCoeffInt E P md c p).natAbs ≤ 2 ^ (P + 168) := by
  have hl : 1 ≤ md.degree := by
    unfold radialModeCheck at h
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    exact h.1.1.1.1
  have hK : md.terms ≤ Kmax := by
    unfold radialModeCheck at h
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    exact h.1.1.2
  have h1 := abs_radialCoeffInt_sub_le E P md hl c p
  have h2 := abs_radialCoeffReal_le h c p
  have hKR : (md.terms : ℝ) + 2 ≤ 2 ^ (P + 167) := by
    have : ((md.terms + 2 : ℕ) : ℝ) ≤ ((2 ^ (P + 167) : ℕ) : ℝ) := by exact_mod_cast (by omega)
    push_cast at this
    exact this
  have hR : |(radialCoeffInt E P md c p : ℝ)| ≤ 2 ^ (P + 168) := by
    calc |(radialCoeffInt E P md c p : ℝ)|
        ≤ |(radialCoeffInt E P md c p : ℝ) - 2 ^ P * radialCoeffReal E md c p| +
          |2 ^ P * radialCoeffReal E md c p| := by
          have := abs_add_le ((radialCoeffInt E P md c p : ℝ) - 2 ^ P * radialCoeffReal E md c p)
            (2 ^ P * radialCoeffReal E md c p)
          rwa [sub_add_cancel] at this
      _ ≤ 2 ^ (P + 167) + 2 ^ P * 2 ^ 167 := by
          refine add_le_add (h1.trans hKR) ?_
          rw [abs_mul, abs_of_pos (by positivity)]
          gcongr
      _ = 2 ^ (P + 168) := by ring
  rw [← Int.cast_abs, Int.abs_eq_natAbs] at hR
  exact_mod_cast hR

/-! ### Packed rows and the evaluation at a point -/

/-- The packed row of the rounded coefficients of component `c` at the power `p` of the modes
`mode 0, …, mode (n - 1)`. -/
def radialCoeffRow (E P W n : ℕ) (mode : ℕ → RadialMode) (c p : ℕ) : ℕ :=
  biasedPack W n (fun k ↦ radialCoeffInt E P (mode k) c p)

/-- The packed values of component `c` of the reduced radial factors of the modes
`mode 0, …, mode (n - 1)` at `s = u / v`. -/
def radialNodeRow (E P Ps W N n : ℕ) (mode : ℕ → RadialMode) (c u v : ℕ) : ℕ :=
  packedPowerRow W n Ps u v N (fun p ↦ radialCoeffRow E P W n mode c p)

/-- For `u ≤ v`, every fixed-point power of `u/v` is at most its scale `2^P`, including the
totalized zero-denominator case. -/
theorem powerScaled_le {P u v : ℕ} (huv : u ≤ v) (p : ℕ) : powerScaled P u v p ≤ 2 ^ P := by
  induction p with
  | zero => rw [powerScaled_zero]
  | succ p ih =>
    rw [powerScaled_succ]
    rcases Nat.eq_zero_or_pos v with hv | hv
    · simp [hv]
    · calc powerScaled P u v p * u / v ≤ powerScaled P u v p * v / v :=
            Nat.div_le_div_right (Nat.mul_le_mul_left _ huv)
        _ = powerScaled P u v p := Nat.mul_div_cancel _ hv
        _ ≤ 2 ^ P := ih

private theorem sum_range_cast_le (N : ℕ) : ∑ p ∈ range N, (p : ℝ) ≤ (N : ℝ) ^ 2 := by
  calc ∑ p ∈ range N, (p : ℝ) ≤ ∑ _p ∈ range N, (N : ℝ) :=
        sum_le_sum fun p hp ↦ by exact_mod_cast (mem_range.mp hp).le
    _ = (N : ℝ) ^ 2 := by simp [sq]

/-- The packed values approximate the reduced radial factors at the stored roots: the error of
slot `k` is at most `2 ^ G N² + 2 ^ Pₛ N (K + 2) + 2 ^ (Pₛ + P_C) 2 ^ 22 / 2 ^ T`. -/
theorem abs_signedSlot_radialNodeRow_sub_le {E P Ps W G N T Kmax n : ℕ}
    {mode : ℕ → RadialMode} (hmodes : ∀ k < n, radialModeCheck E T Kmax N (mode k) = true)
    (hKP : Kmax + 2 ≤ 2 ^ (P + 167)) (hG : P + 168 ≤ G)
    (hW : 2 * (N * 2 ^ Ps * 2 ^ G) < 2 ^ W) (c : ℕ) {u v : ℕ} (hv : 0 < v) (huv : u ≤ v)
    {k : ℕ} (hk : k < n) :
    |(signedSlot W k (radialNodeRow E P Ps W N n mode c u v) : ℝ) -
        2 ^ (Ps + P) * radialFactorReduced (mode k) ((mode k).root E) c ((u : ℝ) / v)| ≤
      2 ^ G * (N : ℝ) ^ 2 + 2 ^ Ps * (N * (Kmax + 2)) + 2 ^ (Ps + P) * (2 ^ 22 / 2 ^ T) := by
  set md := mode k with hmd
  have hcheck := hmodes k hk
  set f : ℕ → ℕ → ℤ := fun j p ↦ radialCoeffInt E P (mode j) c p with hf
  have hbound : ∀ p < N, ∀ j < n, (f j p).natAbs ≤ 2 ^ G := fun p _ j hj ↦
    (natAbs_radialCoeffInt_le hKP (hmodes j hj) c p).trans (Nat.pow_le_pow_right (by norm_num) hG)
  have hGW : 2 * 2 ^ G < 2 ^ W := by
    calc 2 * 2 ^ G ≤ 2 * (N * 2 ^ Ps * 2 ^ G) := by
          have hN : 1 ≤ N * 2 ^ Ps := by
            have : 0 < N := by
              unfold radialModeCheck at hcheck
              simp only [Bool.and_eq_true, Nat.ble_eq] at hcheck
              omega
            exact Nat.one_le_iff_ne_zero.mpr (by positivity)
          have : 2 ^ G ≤ N * 2 ^ Ps * 2 ^ G := Nat.le_mul_of_pos_left _ (by omega)
          omega
      _ < 2 ^ W := hW
  have hentry : ∀ p < N, ∀ j < n, signedSlot W j (radialCoeffRow E P W n mode c p) = f j p := by
    intro p hp j hj
    exact signedSlot_biasedPack hj (fitsSlot_of_natAbs_le (hbound p hp j hj) hGW)
  have hrowslt : ∀ p < N, radialCoeffRow E P W n mode c p < 2 ^ (W * n) :=
    fun p _ ↦ biasedPack_lt _ _ _
  have hfit : ∀ j < n, FitsSlot W (∑ p ∈ range N,
      (powerScaled Ps u v p : ℤ) * signedSlot W j (radialCoeffRow E P W n mode c p)) := by
    intro j hj
    refine fitsSlot_of_natAbs_le (m := N * 2 ^ Ps * 2 ^ G) ?_ hW
    have h : |∑ p ∈ range N, (powerScaled Ps u v p : ℤ) *
        signedSlot W j (radialCoeffRow E P W n mode c p)| ≤ (N * 2 ^ Ps * 2 ^ G : ℕ) := by
      calc _ ≤ ∑ p ∈ range N, |(powerScaled Ps u v p : ℤ) *
            signedSlot W j (radialCoeffRow E P W n mode c p)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ range N, ((2 ^ Ps * 2 ^ G : ℕ) : ℤ) := by
          refine sum_le_sum fun p hp ↦ ?_
          rw [hentry p (mem_range.mp hp) j hj, abs_mul, Int.abs_natCast]
          have h1 : (powerScaled Ps u v p : ℤ) ≤ (2 ^ Ps : ℕ) := by
            exact_mod_cast powerScaled_le huv p
          have h2 : |f j p| ≤ ((2 ^ G : ℕ) : ℤ) := by
            rw [Int.abs_eq_natAbs]; exact_mod_cast hbound p (mem_range.mp hp) j hj
          push_cast at h1 h2 ⊢
          exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = (N * 2 ^ Ps * 2 ^ G : ℕ) := by
          rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    rw [Int.abs_eq_natAbs] at h
    exact_mod_cast h
  have h₁ := abs_signedSlot_packedPowerRow_sub_le (w := W) (q := n) (P := Ps) (N := N)
    hv huv hrowslt hfit hk
  rw [show packedPowerRow W n Ps u v N (fun p ↦ radialCoeffRow E P W n mode c p) =
    radialNodeRow E P Ps W N n mode c u v from rfl] at h₁
  have hentryR : ∀ p ∈ range N, (signedSlot W k (radialCoeffRow E P W n mode c p) : ℝ) =
      radialCoeffInt E P md c p := fun p hp ↦ by
    rw [hentry p (mem_range.mp hp) k hk]
  rw [sum_congr rfl fun p hp ↦ by rw [hentryR p hp]] at h₁
  have hsum₁ : ∑ p ∈ range N, |(signedSlot W k (radialCoeffRow E P W n mode c p) : ℝ)| * p ≤
      2 ^ G * (N : ℝ) ^ 2 := by
    calc _ ≤ ∑ p ∈ range N, (2 ^ G : ℝ) * p := sum_le_sum fun p hp ↦ by
          rw [hentryR p hp]
          gcongr
          have := hbound p (mem_range.mp hp) k hk
          rw [← Int.cast_abs, Int.abs_eq_natAbs]
          exact_mod_cast this
      _ = 2 ^ G * ∑ p ∈ range N, (p : ℝ) := by rw [mul_sum]
      _ ≤ 2 ^ G * (N : ℝ) ^ 2 := by gcongr; exact sum_range_cast_le N
  have hs₀ : (0 : ℝ) ≤ (u : ℝ) / v := by positivity
  have hs₁ : (u : ℝ) / v ≤ 1 := (div_le_one (by exact_mod_cast hv)).mpr (by exact_mod_cast huv)
  have hterms : md.terms ≤ Kmax := by
    unfold radialModeCheck at hcheck
    simp only [Bool.and_eq_true, Nat.ble_eq] at hcheck
    exact hcheck.1.1.2
  have hl : 1 ≤ md.degree := by
    unfold radialModeCheck at hcheck
    simp only [Bool.and_eq_true, Nat.ble_eq] at hcheck
    exact hcheck.1.1.1.1
  have h₂ : |2 ^ Ps * ∑ p ∈ range N, (radialCoeffInt E P md c p : ℝ) * ((u : ℝ) / v) ^ p -
      2 ^ (Ps + P) * ∑ p ∈ range N, radialCoeffReal E md c p * ((u : ℝ) / v) ^ p| ≤
      2 ^ Ps * (N * (Kmax + 2)) := by
    rw [pow_add, mul_assoc, ← mul_sub, abs_mul, abs_of_pos (by positivity), mul_sum,
      ← sum_sub_distrib]
    gcongr
    calc _ ≤ ∑ p ∈ range N, |(radialCoeffInt E P md c p : ℝ) * ((u : ℝ) / v) ^ p -
          2 ^ P * (radialCoeffReal E md c p * ((u : ℝ) / v) ^ p)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ range N, ((Kmax : ℝ) + 2) := sum_le_sum fun p _ ↦ by
          rw [show (radialCoeffInt E P md c p : ℝ) * ((u : ℝ) / v) ^ p -
            2 ^ P * (radialCoeffReal E md c p * ((u : ℝ) / v) ^ p) =
            ((radialCoeffInt E P md c p : ℝ) - 2 ^ P * radialCoeffReal E md c p) *
              ((u : ℝ) / v) ^ p by ring, abs_mul, abs_of_nonneg (pow_nonneg hs₀ _)]
          calc _ ≤ ((md.terms : ℝ) + 2) * 1 :=
                mul_le_mul (abs_radialCoeffInt_sub_le E P md hl c p) (pow_le_one₀ hs₀ hs₁)
                  (by positivity) (by positivity)
            _ ≤ (Kmax : ℝ) + 2 := by
                rw [mul_one]; gcongr
      _ = N * ((Kmax : ℝ) + 2) := by simp; ring
  have h₃ := abs_radialFactorReduced_sub_sum_le hcheck c hs₀ hs₁
  have h₃' : |2 ^ (Ps + P) * ∑ p ∈ range N, radialCoeffReal E md c p * ((u : ℝ) / v) ^ p -
      2 ^ (Ps + P) * radialFactorReduced md (md.root E) c ((u : ℝ) / v)| ≤
      2 ^ (Ps + P) * (2 ^ 22 / 2 ^ T) := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity), abs_sub_comm]
    gcongr
  calc _ ≤ |(signedSlot W k (radialNodeRow E P Ps W N n mode c u v) : ℝ) -
        2 ^ Ps * ∑ p ∈ range N, (radialCoeffInt E P md c p : ℝ) * ((u : ℝ) / v) ^ p| +
      |2 ^ Ps * ∑ p ∈ range N, (radialCoeffInt E P md c p : ℝ) * ((u : ℝ) / v) ^ p -
        2 ^ (Ps + P) * ∑ p ∈ range N, radialCoeffReal E md c p * ((u : ℝ) / v) ^ p| +
      |2 ^ (Ps + P) * ∑ p ∈ range N, radialCoeffReal E md c p * ((u : ℝ) / v) ^ p -
        2 ^ (Ps + P) * radialFactorReduced md (md.root E) c ((u : ℝ) / v)| := by
        exact (abs_sub_le _ (2 ^ (Ps + P) *
          ∑ p ∈ range N, radialCoeffReal E md c p * ((u : ℝ) / v) ^ p) _).trans
          (add_le_add (abs_sub_le _ (2 ^ Ps *
            ∑ p ∈ range N, (radialCoeffInt E P md c p : ℝ) * ((u : ℝ) / v) ^ p) _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add (h₁.trans hsum₁) h₂) h₃'

/-! ### Parity of the powers and stored rows -/

/-- A passing radial-mode check forces the angular degree to be at least one. -/
theorem one_le_degree_of_radialModeCheck {E T Kmax N : ℕ} {md : RadialMode}
    (h : radialModeCheck E T Kmax N md = true) : 1 ≤ md.degree := by
  unfold radialModeCheck at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  exact h.1.1.1.1

/-- The parity of the powers of `s` in the radial factors of a mode: that of `l - 1` for a
meridional mode, of `l` for an azimuthal one, and `0` for `e_z`. -/
def RadialMode.parity (md : RadialMode) : ℕ :=
  match md.kind with
  | .meridional => if md.numerator = 0 then 0 else (md.degree - 1) % 2
  | .azimuthal => md.degree % 2

/-- The rounded coefficients vanish at powers of the other parity. -/
theorem radialCoeffInt_eq_zero_of_parity (E P : ℕ) (md : RadialMode) (hl : 1 ≤ md.degree)
    (c p : ℕ) (hp : p % 2 ≠ md.parity) : radialCoeffInt E P md c p = 0 := by
  obtain ⟨k, l, a, K⟩ := md
  simp only at hl
  have hs (m d : ℕ) (neg : Bool) (hm : p % 2 ≠ m % 2) :
      seriesRound P E l a m K p d neg = 0 := by
    unfold seriesRound
    split_ifs with h
    · obtain ⟨h1, h2, _⟩ := h
      omega
    · rfl
  cases k with
  | azimuthal =>
    simp only [RadialMode.parity] at hp
    simp only [radialCoeffInt]
    split_ifs with hc hs'
    · exfalso; obtain ⟨h1, h2, _⟩ := hs'; omega
    · rfl
    · rfl
  | meridional =>
    simp only [RadialMode.parity] at hp
    simp only [radialCoeffInt]
    by_cases ha : a = 0
    · simp only [ha, ↓reduceIte] at hp ⊢
      simp only [show ¬ p = 0 by omega, ↓reduceIte]
    · simp only [ha, ↓reduceIte] at hp ⊢
      have h1 : ¬ p = l - 1 := by omega
      have e₁ := hs (l - 1) 1 false (by omega)
      have e₂ := hs (l + 1) 1 false (by omega)
      have e₃ := hs (l - 1) l false (by omega)
      have e₄ := hs (l + 1) (l + 1) true (by omega)
      split_ifs <;> simp_all

/-- A row of powers of the other parity than every mode is the bias row. -/
theorem radialCoeffRow_eq_biasRow {E P W n : ℕ} {mode : ℕ → RadialMode}
    (hmode : ∀ k < n, 1 ≤ (mode k).degree) {c p : ℕ} (hp : ∀ k < n, p % 2 ≠ (mode k).parity) :
    radialCoeffRow E P W n mode c p = biasRow W n := by
  rw [radialCoeffRow, biasedPack, biasRow_eq_packSlots, packSlots_eq_sum, packSlots_eq_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mem_range] at hk
  have he : encodeSlot W 0 = slotBias W := by
    have := encodeSlot_of_fits (fitsSlot_of_natAbs_le (m := 0) (w := W) (c := 0) (by simp)
      (by positivity))
    omega
  rw [radialCoeffInt_eq_zero_of_parity E P (mode k) (hmode k hk) c p (hp k hk), he]

/-- Rows that agree with the coefficient rows below `N` give the same packed values. -/
theorem packedPowerRow_eq_radialNodeRow {E P Ps W N n : ℕ} {mode : ℕ → RadialMode} {c : ℕ}
    {rows : ℕ → ℕ} (h : ∀ p < N, rows p = radialCoeffRow E P W n mode c p) (u v : ℕ) :
    packedPowerRow W n Ps u v N rows = radialNodeRow E P Ps W N n mode c u v := by
  unfold radialNodeRow packedPowerRow packedRowCombination
  rw [TensorSpline.natSum_congr (fun j hj ↦ by rw [h j hj]),
    TensorSpline.natSum_congr (f := rows) (fun j hj ↦ h j hj)]

/-! ### The radial factors at the exact roots and in the frame -/

/-- The constant by which a component moves when the root moves by `δ` from `α₀`. -/
noncomputable def radialRootLipschitz (md : RadialMode) (α₀ δ : ℝ) (c : ℕ) : ℝ :=
  match md.kind with
  | .azimuthal => if c = 0 then 1 else 0
  | .meridional =>
    if md.numerator = 0 then 0
    else if c = 0 then radialLipschitzY md.degree α₀ δ else radialLipschitzX md.degree α₀ δ

/-- Moving the root by at most `δ` moves every component by at most `δ radialRootLipschitz`. -/
theorem abs_radialFactorReduced_sub_le (md : RadialMode) (hl : 1 ≤ md.degree) {α α₀ δ s : ℝ}
    (hδα : δ < α₀) (hδ : 0 ≤ δ) (hα : |α - α₀| ≤ δ) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (c : ℕ) :
    |radialFactorReduced md α c s - radialFactorReduced md α₀ c s| ≤
      δ * radialRootLipschitz md α₀ δ c := by
  obtain ⟨k, l, a, K⟩ := md
  simp only at hl
  cases k with
  | azimuthal =>
    simp only [radialFactorReduced, radialRootLipschitz]
    split_ifs
    · rw [mul_one]; exact abs_sphericalBesselJ_mul_sub_le l hα hs₀ hs₁
    · simp
  | meridional =>
    simp only [radialFactorReduced, radialRootLipschitz]
    split_ifs
    · simp
    · exact abs_reducedRadialY_sub_le l hδα hδ hα hs₀ hs₁
    · exact abs_reducedRadialX_sub_le hl hδα hδ hα hs₀ hs₁

/-- The weight of frame coefficient `j` of a basis function in terms of the reduced factors:
`√(2/π)` for the meridional coefficients `0, 1` (`1` for `e_z`), `√(2α/π)` for the azimuthal
coefficient `2`, and `0` for the vanishing coefficients. -/
noncomputable def radialFrameWeight : ModeKind → ℝ → Fin 3 → ℝ
  | .meridional, α, j => if j = 2 then 0 else if α = 0 then 1 else √(2 / π)
  | .azimuthal, α, j => if j = 2 then √(2 * α / π) else 0

/-- The component of the reduced factors behind frame coefficient `j`. -/
def radialFrameComponent : ModeKind → Fin 3 → ℕ
  | .meridional, j => j.val
  | .azimuthal, _ => 0

/-- The frame coefficients of a basis function on `B(0, 32)` are weighted reduced radial
factors, for a mode whose stored numerator vanishes exactly for `α = 0`. -/
theorem basisFrameRadial_eq_radialFactorReduced (md : RadialMode) (hl : 1 ≤ md.degree) {α : ℝ}
    (hα : md.numerator = 0 ↔ α = 0) (r : ℝ) (j : Fin 3) :
    basisFrameRadial 32 md.kind md.degree α r j =
      radialFrameWeight md.kind α j *
        radialFactorReduced md α (radialFrameComponent md.kind j) (r / 32) := by
  obtain ⟨k, l, a, K⟩ := md
  simp only at hα hl
  cases k with
  | azimuthal =>
    fin_cases j <;>
      simp [basisFrameRadial, radialFrameWeight, radialFrameComponent, radialFactorReduced,
        basisAzimuthalProfile_eq]
  | meridional =>
    by_cases h0 : α = 0
    · have ha : a = 0 := hα.mpr h0
      fin_cases j <;>
        simp [basisFrameRadial, radialFrameWeight, radialFactorReduced, h0, ha]
    · have ha : a ≠ 0 := fun h ↦ h0 (hα.mp h)
      fin_cases j <;>
        simp [basisFrameRadial, radialFrameWeight, radialFrameComponent, radialFactorReduced,
          h0, ha, basisRadialProfile_eq l h0, basisPolarProfile_eq hl h0]

end NavierStokes.Nonuniqueness.Ball
