/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FluidCompensationValues
public import NavierStokes.Nonuniqueness.Profile.FluidCompensationCheck
public import NavierStokes.Nonuniqueness.Profile.GradientMomentBounds
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Interpolation

/-!
# The cell remainders of the symmetric gradient

On a cell of the cover of the fluid compensation certificate, entry `e` of the symmetric gradient
is within `fluidInnerGradientError p a c e · 2 ^ (-73)` (inner band `p`, in `t = π r / 64` and
`θ`, with `β = arctan (κ t)`) or `fluidOuterGradientError p a c e · 2 ^ (-73)` (outer band `p`,
in `u = cot β` and `θ`) of its bilinear interpolant through the four vertices
(`fluidInner_gradient_cell`, `fluidOuter_gradient_cell`).

The interpolant is linear in the interpolated function, so the remainder of the symmetric entry
is the average of the remainders of the two gradient tables. Each of these is bounded by the cell
estimate along a reparametrization, `abs_eval_comp_sub_bilinearInterpolant_le`, with the
certified moment bounds of the derivative tables, whose sums over the two tables are at most
`fluidMomentSum` (`fluidMomentSum_bound`). On inner band `p`, `κ t ∈ [p / 44, (p + 1) / 44]` and
`κ ^ 2 π ^ 2 = 1024 / 121`; on outer band `p`, `u ∈ [p / 32, (p + 1) / 32]`; the angular part
uses `π ^ 2 ≤ 98697 / 10000`.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open PDE.Analysis PDE.Analysis.TrigPoly2 PDE.Analysis.Approximation Set Nonuniqueness

/-- The radial scale `κ = 32 / (11 π)` of the inner cover: `β = arctan (κ t)`, `t = π r / 64`. -/
def fluidInnerScale : ℝ := 32 / (11 * Real.pi)

/-- The sums of the moment bounds of orders `(1, 0)`, `(2, 0)` and `(0, 2)` of the two tables of
entry `e` are at most `fluidMomentSum e 1`, `fluidMomentSum e 2` and `fluidMomentSum e 3`. -/
theorem fluidMomentSum_bound (e : Fin 6) :
    (gradientMomentBound (fluidSixPair e).1 (fluidSixPair e).2 1 0 : ℝ) +
        gradientMomentBound (fluidSixPair e).2 (fluidSixPair e).1 1 0 ≤ fluidMomentSum e 1 ∧
    (gradientMomentBound (fluidSixPair e).1 (fluidSixPair e).2 2 0 : ℝ) +
        gradientMomentBound (fluidSixPair e).2 (fluidSixPair e).1 2 0 ≤ fluidMomentSum e 2 ∧
    (gradientMomentBound (fluidSixPair e).1 (fluidSixPair e).2 0 2 : ℝ) +
        gradientMomentBound (fluidSixPair e).2 (fluidSixPair e).1 0 2 ≤ fluidMomentSum e 3 := by
  have h : fluidMomentSum e 1 = (![500, 613, 74, 484, 110, 70] : Fin 6 → ℕ) e ∧
      fluidMomentSum e 2 = (![23612, 29410, 2349, 23168, 2587, 1622] : Fin 6 → ℕ) e ∧
      fluidMomentSum e 3 = (![7480, 14296, 874, 7718, 4594, 828] : Fin 6 → ℕ) e := by
    fin_cases e <;> exact ⟨rfl, rfl, rfl⟩
  rw [h.1, h.2.1, h.2.2]
  fin_cases e <;> norm_num [fluidSixPair, gradientMomentBound]

/-- The first `β`-derivative table of a frozen gradient table is bounded by its moment bound. -/
theorem abs_dβ_gradientTrig_le (i j : Fin 3) (β θ : ℝ) :
    |(dβ (frozenCandidate.gradientTrig i j)).eval β θ| ≤ gradientMomentBound i j 1 0 := by
  have h := abs_mixedDeriv_gradientTrig_le_bound i j 1 0 (by norm_num) β θ
  simpa only [iteratedDeriv_zero, iteratedDeriv_one, deriv_eval_β] using h

/-- The second `β`-derivative table of a frozen gradient table is bounded by its moment bound. -/
theorem abs_dβ_dβ_gradientTrig_le (i j : Fin 3) (β θ : ℝ) :
    |(dβ (dβ (frozenCandidate.gradientTrig i j))).eval β θ| ≤ gradientMomentBound i j 2 0 := by
  have h := abs_mixedDeriv_gradientTrig_le_bound i j 2 0 (by norm_num) β θ
  simpa only [iteratedDeriv_zero, iteratedDeriv_two_eval_β] using h

/-- The second `θ`-derivative table of a frozen gradient table is bounded by its moment bound. -/
theorem abs_dθ_dθ_gradientTrig_le (i j : Fin 3) (β θ : ℝ) :
    |(dθ (dθ (frozenCandidate.gradientTrig i j))).eval β θ| ≤ gradientMomentBound i j 0 2 := by
  have h := abs_mixedDeriv_gradientTrig_le_bound i j 0 2 (by norm_num) β θ
  simpa only [iteratedDeriv_zero, iteratedDeriv_two_eval_θ] using h

/-- A quotient rounded up by adding at least `d - 1` bounds the exact quotient. -/
private theorem le_ceilDiv (x d r : ℕ) (hd : 0 < d) (hr : d - 1 ≤ r) :
    (x : ℝ) / d ≤ (((x + r) / d : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hd)]
  have h := Nat.lt_div_mul_add (a := x + r) hd
  have h' : x ≤ (x + r) / d * d := by omega
  exact_mod_cast h'

/-- The cell estimate of entry `e` of the symmetric gradient along a reparametrization of the
first variable, with the sums `fluidMomentSum` of the moment bounds of the two tables. -/
theorem abs_fluidSymGrad_comp_sub_bilinearInterpolant_le (e : Fin 6) {φ φ' φ'' : ℝ → ℝ}
    {a b c d t θ P₁ P₂ : ℝ} (hab : a < b) (hcd : c < d)
    (hφ : ∀ u, HasDerivAt φ (φ' u) u) (hφ' : ∀ u, HasDerivAt φ' (φ'' u) u)
    (hP₁ : ∀ u ∈ Icc a b, φ' u ^ 2 ≤ P₁) (hP₂ : ∀ u ∈ Icc a b, |φ'' u| ≤ P₂)
    (ht : t ∈ Icc a b) (hθ : θ ∈ Icc c d) :
    |fluidSymGrad e (φ t) θ -
      bilinearInterpolant (fun u w ↦ fluidSymGrad e (φ u) w) a b c d t θ| ≤
      ((fluidMomentSum e 2 : ℝ) * P₁ + fluidMomentSum e 1 * P₂) * (b - a) ^ 2 / 16 +
        (fluidMomentSum e 3 : ℝ) * (d - c) ^ 2 / 16 := by
  have hr (k l : Fin 3) := abs_eval_comp_sub_bilinearInterpolant_le
    (frozenCandidate.gradientTrig k l) hab hcd hφ hφ' hP₁ hP₂ (abs_dβ_gradientTrig_le k l)
    (abs_dβ_dβ_gradientTrig_le k l) (abs_dθ_dθ_gradientTrig_le k l) ht hθ
  have hid : fluidSymGrad e (φ t) θ -
      bilinearInterpolant (fun u w ↦ fluidSymGrad e (φ u) w) a b c d t θ =
      (((frozenCandidate.gradientTrig (fluidSixPair e).1 (fluidSixPair e).2).eval (φ t) θ -
          bilinearInterpolant (fun u w ↦ (frozenCandidate.gradientTrig (fluidSixPair e).1
            (fluidSixPair e).2).eval (φ u) w) a b c d t θ) +
        ((frozenCandidate.gradientTrig (fluidSixPair e).2 (fluidSixPair e).1).eval (φ t) θ -
          bilinearInterpolant (fun u w ↦ (frozenCandidate.gradientTrig (fluidSixPair e).2
            (fluidSixPair e).1).eval (φ u) w) a b c d t θ)) / 2 := by
    simp only [fluidSymGrad, bilinearInterpolant, linearInterpolant]
    ring
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hP₁0 : 0 ≤ P₁ := (sq_nonneg _).trans (hP₁ a ha)
  have hP₂0 : 0 ≤ P₂ := (abs_nonneg _).trans (hP₂ a ha)
  obtain ⟨h₁, h₂, h₃⟩ := fluidMomentSum_bound e
  rw [hid, abs_div, abs_two]
  refine (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add
    (hr (fluidSixPair e).1 (fluidSixPair e).2) (hr (fluidSixPair e).2 (fluidSixPair e).1)))
    zero_le_two).trans ?_
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h₂) hP₁0) (sq_nonneg (b - a)),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h₁) hP₂0) (sq_nonneg (b - a)),
    mul_nonneg (sub_nonneg.2 h₃) (sq_nonneg (d - c))]

/-- `1 <<< (k + 2 m) = 2 ^ k (2 ^ m) ^ 2`. -/
private theorem shiftLeft_one_eq {n k m : ℕ} (h : n = k + 2 * m) :
    Nat.shiftLeft 1 n = 2 ^ k * (2 ^ m) ^ 2 := by
  change 1 <<< n = _
  rw [Nat.one_shiftLeft, h, pow_add, pow_mul']

/-- The inner cell remainder as a sum of two rounded-up quotients. -/
theorem fluidInnerGradientError_eq {p a c e : ℕ} (ha : a ≤ 5) (hc : c ≤ 5) :
    fluidInnerGradientError p a c e =
      (2 ^ 55 * (2 ^ (5 - a)) ^ 2 * (44 * fluidMomentSum e 2 + 2 * fluidMomentSum e 1 * (p + 1)) *
          85184 + (121 * ((1936 + p * p) * (1936 + p * p)) - 1)) /
        (121 * ((1936 + p * p) * (1936 + p * p))) +
      (2 ^ 45 * (2 ^ (5 - c)) ^ 2 * 98697 * fluidMomentSum e 3 + 9999) / 10000 := by
  unfold fluidInnerGradientError
  rw [shiftLeft_one_eq (k := 55) (m := 5 - a) (by change 65 - 2 * a = _; omega),
    shiftLeft_one_eq (k := 45) (m := 5 - c) (by change 55 - 2 * c = _; omega)]
  rfl

/-- The outer cell remainder as a sum of two rounded-up quotients. -/
theorem fluidOuterGradientError_eq {p a c e : ℕ} (ha : a ≤ 5) (hc : c ≤ 5) :
    fluidOuterGradientError p a c e =
      (2 ^ 49 * (2 ^ (5 - a)) ^ 2 * (32 * fluidMomentSum e 2 + 2 * fluidMomentSum e 1 * (p + 1)) *
          32768 + ((1024 + p * p) * (1024 + p * p) - 1)) /
        ((1024 + p * p) * (1024 + p * p)) +
      (2 ^ 45 * (2 ^ (5 - c)) ^ 2 * 98697 * fluidMomentSum e 3 + 9999) / 10000 := by
  unfold fluidOuterGradientError
  rw [shiftLeft_one_eq (k := 49) (m := 5 - a) (by change 59 - 2 * a = _; omega),
    shiftLeft_one_eq (k := 45) (m := 5 - c) (by change 55 - 2 * c = _; omega)]
  rfl

private theorem pi_sq_le : Real.pi ^ 2 ≤ 98697 / 10000 := by
  cega

/-- The angular part of the cell remainder. -/
theorem fluid_angular_le (S : ℕ) (c : ℕ) :
    (S : ℝ) * (2 ^ c * (Real.pi / 4096)) ^ 2 / 16 ≤
      (((2 ^ 45 * (2 ^ c) ^ 2 * 98697 * S + 9999) / 10000 : ℕ) : ℝ) / 2 ^ 73 := by
  refine le_trans ?_ (div_le_div_of_nonneg_right (le_ceilDiv _ _ _ (by norm_num) (by norm_num))
    (by positivity))
  push_cast
  have h := pi_sq_le
  have hS : (0 : ℝ) ≤ S * (2 ^ c) ^ 2 := by positivity
  calc (S : ℝ) * (2 ^ c * (Real.pi / 4096)) ^ 2 / 16 =
        (S : ℝ) * (2 ^ c) ^ 2 * Real.pi ^ 2 / 2 ^ 28 := by ring
    _ ≤ (S : ℝ) * (2 ^ c) ^ 2 * (98697 / 10000) / 2 ^ 28 := by gcongr
    _ = _ := by ring

/-- **The inner cell remainder.** On a cell of inner band `p` with `2 ^ a` radial and `2 ^ c`
angular cells per block, entry `e` of the symmetric gradient along `β = arctan (κ t)` is within
`fluidInnerGradientError p a c e · 2 ^ (-73)` of its bilinear interpolant. -/
theorem fluidInner_gradient_cell {p a c : ℕ} (_hp : p < 64) (ha : a ≤ 5) (hc : c ≤ 5) (e : Fin 6)
    {t₀ θ₀ t θ : ℝ} (ht₀ : (32 * p : ℝ) * (Real.pi / 4096) ≤ t₀)
    (ht₁ : t₀ + 2 ^ (5 - a) * (Real.pi / 4096) ≤ (32 * p + 32 : ℝ) * (Real.pi / 4096))
    (ht : t ∈ Set.Icc t₀ (t₀ + 2 ^ (5 - a) * (Real.pi / 4096)))
    (hθ : θ ∈ Set.Icc θ₀ (θ₀ + 2 ^ (5 - c) * (Real.pi / 4096))) :
    |fluidSymGrad e (Real.arctan (fluidInnerScale * t)) θ -
      bilinearInterpolant (fun u w ↦ fluidSymGrad e (Real.arctan (fluidInnerScale * u)) w)
        t₀ (t₀ + 2 ^ (5 - a) * (Real.pi / 4096)) θ₀ (θ₀ + 2 ^ (5 - c) * (Real.pi / 4096)) t θ| ≤
      (fluidInnerGradientError p a c e : ℝ) / 2 ^ 73 := by
  have hπ := Real.pi_pos
  have hκ : 0 < fluidInnerScale := by unfold fluidInnerScale; positivity
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hlo : ∀ s ∈ Icc t₀ (t₀ + 2 ^ (5 - a) * (Real.pi / 4096)),
      (p : ℝ) / 44 ≤ fluidInnerScale * s := by
    intro s hs
    have h : fluidInnerScale * ((32 * p : ℝ) * (Real.pi / 4096)) = p / 44 := by
      unfold fluidInnerScale
      field_simp
      ring
    rw [← h]
    exact mul_le_mul_of_nonneg_left (ht₀.trans hs.1) hκ.le
  have hhi : ∀ s ∈ Icc t₀ (t₀ + 2 ^ (5 - a) * (Real.pi / 4096)),
      fluidInnerScale * s ≤ ((p : ℝ) + 1) / 44 := by
    intro s hs
    have h : fluidInnerScale * ((32 * p + 32 : ℝ) * (Real.pi / 4096)) = (p + 1) / 44 := by
      unfold fluidInnerScale
      field_simp
      ring
    rw [← h]
    exact mul_le_mul_of_nonneg_left (hs.2.trans ht₁) hκ.le
  have hq : ∀ s ∈ Icc t₀ (t₀ + 2 ^ (5 - a) * (Real.pi / 4096)),
      1936 + (p : ℝ) ^ 2 ≤ 1936 * (1 + (fluidInnerScale * s) ^ 2) := by
    intro s hs
    have h1 := hlo s hs
    nlinarith
  have hP₁ : ∀ s ∈ Icc t₀ (t₀ + 2 ^ (5 - a) * (Real.pi / 4096)),
      (fluidInnerScale / (1 + (fluidInnerScale * s) ^ 2)) ^ 2 ≤
        fluidInnerScale ^ 2 * 1936 ^ 2 / (1936 + (p : ℝ) ^ 2) ^ 2 := by
    intro s hs
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    calc fluidInnerScale ^ 2 * (1936 + (p : ℝ) ^ 2) ^ 2
        ≤ fluidInnerScale ^ 2 * (1936 * (1 + (fluidInnerScale * s) ^ 2)) ^ 2 := by
          gcongr
          exact hq s hs
      _ = _ := by ring
  have hP₂ : ∀ s ∈ Icc t₀ (t₀ + 2 ^ (5 - a) * (Real.pi / 4096)),
      |-(2 * fluidInnerScale ^ 3 * s) / (1 + (fluidInnerScale * s) ^ 2) ^ 2| ≤
        2 * fluidInnerScale ^ 2 * ((p : ℝ) + 1) * 44 ^ 3 / (1936 + (p : ℝ) ^ 2) ^ 2 := by
    intro s hs
    have h2 := hhi s hs
    have h3 := hq s hs
    have hy : 0 ≤ fluidInnerScale * s := le_trans (by positivity) (hlo s hs)
    rw [show 2 * fluidInnerScale ^ 3 * s = 2 * fluidInnerScale ^ 2 * (fluidInnerScale * s) by
      ring, abs_div, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) hy),
      abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    calc 2 * fluidInnerScale ^ 2 * (fluidInnerScale * s) * (1936 + (p : ℝ) ^ 2) ^ 2
        ≤ 2 * fluidInnerScale ^ 2 * (((p : ℝ) + 1) / 44) *
            (1936 * (1 + (fluidInnerScale * s) ^ 2)) ^ 2 := by gcongr
      _ = _ := by ring
  have key := abs_fluidSymGrad_comp_sub_bilinearInterpolant_le e
    (φ := fun s ↦ Real.arctan (fluidInnerScale * s))
    (φ' := fun s ↦ fluidInnerScale / (1 + (fluidInnerScale * s) ^ 2))
    (φ'' := fun s ↦ -(2 * fluidInnerScale ^ 3 * s) / (1 + (fluidInnerScale * s) ^ 2) ^ 2)
    (lt_add_of_pos_right _ (by positivity)) (lt_add_of_pos_right _ (by positivity))
    (hasDerivAt_arctan_mul fluidInnerScale) (hasDerivAt_arctan_mul_deriv fluidInnerScale)
    hP₁ hP₂ ht hθ
  refine key.trans ?_
  rw [add_sub_cancel_left, add_sub_cancel_left, fluidInnerGradientError_eq ha hc, Nat.cast_add,
    add_div]
  refine add_le_add (le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (le_ceilDiv _ _ _ (by positivity) le_rfl) (by positivity))) (fluid_angular_le _ _)
  push_cast
  unfold fluidInnerScale
  field_simp
  ring

/-- **The outer cell remainder.** On a cell of outer band `p` with `2 ^ a` radial and `2 ^ c`
angular cells per block, entry `e` of the symmetric gradient along `β = π / 2 - arctan u` is within
`fluidOuterGradientError p a c e · 2 ^ (-73)` of its bilinear interpolant. -/
theorem fluidOuter_gradient_cell {p a c : ℕ} (_hp : p < 22) (ha : a ≤ 5) (hc : c ≤ 5) (e : Fin 6)
    {u₀ θ₀ u θ : ℝ} (hu₀ : (p : ℝ) / 32 ≤ u₀) (hu₁ : u₀ + 2 ^ (5 - a) / 1024 ≤ ((p : ℝ) + 1) / 32)
    (hu : u ∈ Set.Icc u₀ (u₀ + 2 ^ (5 - a) / 1024))
    (hθ : θ ∈ Set.Icc θ₀ (θ₀ + 2 ^ (5 - c) * (Real.pi / 4096))) :
    |fluidSymGrad e (Real.pi / 2 - Real.arctan u) θ -
      bilinearInterpolant (fun v w ↦ fluidSymGrad e (Real.pi / 2 - Real.arctan v) w)
        u₀ (u₀ + 2 ^ (5 - a) / 1024) θ₀ (θ₀ + 2 ^ (5 - c) * (Real.pi / 4096)) u θ| ≤
      (fluidOuterGradientError p a c e : ℝ) / 2 ^ 73 := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hq : ∀ s ∈ Icc u₀ (u₀ + 2 ^ (5 - a) / 1024), 1024 + (p : ℝ) ^ 2 ≤ 1024 * (1 + s ^ 2) := by
    intro s hs
    have h1 : (p : ℝ) / 32 ≤ s := hu₀.trans hs.1
    nlinarith
  have hP₁ : ∀ s ∈ Icc u₀ (u₀ + 2 ^ (5 - a) / 1024),
      (-(1 / (1 + s ^ 2))) ^ 2 ≤ 32 ^ 4 / (1024 + (p : ℝ) ^ 2) ^ 2 := by
    intro s hs
    rw [neg_sq, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    calc 1 * (1024 + (p : ℝ) ^ 2) ^ 2 ≤ 1 * (1024 * (1 + s ^ 2)) ^ 2 := by
          gcongr
          exact hq s hs
      _ = _ := by ring
  have hP₂ : ∀ s ∈ Icc u₀ (u₀ + 2 ^ (5 - a) / 1024),
      |2 * s / (1 + s ^ 2) ^ 2| ≤ 2 * ((p : ℝ) + 1) * 32 ^ 3 / (1024 + (p : ℝ) ^ 2) ^ 2 := by
    intro s hs
    have h2 : s ≤ ((p : ℝ) + 1) / 32 := hs.2.trans hu₁
    have h3 := hq s hs
    have hs0 : 0 ≤ s := le_trans (by positivity) (hu₀.trans hs.1)
    rw [abs_div, abs_of_nonneg (mul_nonneg zero_le_two hs0), abs_of_pos (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc 2 * s * (1024 + (p : ℝ) ^ 2) ^ 2
        ≤ 2 * (((p : ℝ) + 1) / 32) * (1024 * (1 + s ^ 2)) ^ 2 := by gcongr
      _ = _ := by ring
  have key := abs_fluidSymGrad_comp_sub_bilinearInterpolant_le e
    (φ := fun s ↦ Real.pi / 2 - Real.arctan s) (φ' := fun s ↦ -(1 / (1 + s ^ 2)))
    (φ'' := fun s ↦ 2 * s / (1 + s ^ 2) ^ 2)
    (lt_add_of_pos_right _ (by positivity)) (lt_add_of_pos_right _ (by positivity))
    hasDerivAt_pi_div_two_sub_arctan hasDerivAt_pi_div_two_sub_arctan_deriv hP₁ hP₂ hu hθ
  refine key.trans ?_
  rw [add_sub_cancel_left, add_sub_cancel_left, fluidOuterGradientError_eq ha hc, Nat.cast_add,
    add_div]
  refine add_le_add (le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (le_ceilDiv _ _ _ (by positivity) le_rfl) (by positivity))) (fluid_angular_le _ _)
  push_cast
  field_simp
  ring

end NavierStokes.SpectralProfile
