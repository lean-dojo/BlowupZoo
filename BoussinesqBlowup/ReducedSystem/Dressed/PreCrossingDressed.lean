/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Bounds

public import BoussinesqBlowup.ReducedSystem.Dressed.PreCrossingDressed.Existence

/-!
# The control derivatives

The derivatives of every order of the realized control are bounded uniformly over compact ranges
of the parameters (`flatRealizedControl_derivs_bounded`). The bounds take the form `K (1 + B) ^ i`,
kept by sums, products and compositions, and are proved on the ramp, the over-tilt window and the
hold. The dressed pre-crossing runs are in
`BoussinesqBlowup.ReducedSystem.Dressed.PreCrossingDressed.Existence`.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff
namespace BoussinesqBlowup
namespace ReducedSystem
open Filter Topology

/-- The derivatives of the smooth step up to order `n` are bounded on the whole line by one
constant, since the step is constant outside `[0, 1]`. -/
theorem flatRealizedControl_derivs_bounded_aux_flat (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i ≤ n, ∀ x : ℝ, ‖iteratedFDeriv ℝ i flatStep x‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := flatRealizedControl_derivs_bounded_aux_cpt isOpen_univ
    (isCompact_Icc (a := (-1 : ℝ)) (b := 2)) (subset_univ _) flatStep_contDiff.contDiffOn n
  refine ⟨max M 1, hM0.trans (le_max_left _ _), fun i hi x ↦ ?_⟩
  by_cases hx : x ∈ Icc (-1 : ℝ) 2
  · have h := hM i hi x hx
    rw [iteratedFDerivWithin_univ] at h
    exact h.trans (le_max_left _ _)
  · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    have hev : flatStep =ᶠ[𝓝 x] (fun _ ↦ flatStep x) := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with h | h
      · filter_upwards [Iio_mem_nhds (show x < 0 by linarith)] with y hy
        rw [flatStep_of_nonpos y (le_of_lt hy), flatStep_of_nonpos x (by linarith)]
      · filter_upwards [Ioi_mem_nhds (show 1 < x by linarith)] with y hy
        rw [flatStep_of_one_le y (le_of_lt hy), flatStep_of_one_le x (by linarith)]
    rw [hev.iteratedDeriv_eq, iteratedDeriv_const]
    have h01 := flatRealizedControl_smooth_step_aux x
    split_ifs
    · rw [abs_of_nonneg h01.1]; exact h01.2.trans (le_max_right _ _)
    · simp only [abs_zero]; exact zero_le_one.trans (le_max_right _ _)

/-- The norms of the derivatives of an affine function `α s + β`: `|α x + β|` at order `0`, `|α|` at
order `1` and `0` above. -/
theorem flatRealizedControl_derivs_bounded_aux_affine (α β x : ℝ) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun s : ℝ ↦ α * s + β) x‖ = if i =
      0 then |α * x + β| else if i = 1 then |α| else 0 := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  rcases i with _ | i
  · simp [iteratedDeriv_zero]
  · rw [iteratedDeriv_succ']
    have hd : deriv (fun s : ℝ ↦ α * s + β) = fun _ ↦ α := by norm_num
    rw [hd, iteratedDeriv_const]
    rcases i with _ | i
    · simp
    · simp

/-- On `[-Y, Y]` the derivatives up to order `n` of `y ↦ arctan (ψ y) / ψ` are bounded by one
constant for all `ψ ∈ (0, 1 / 100]`. The over-tilt and hold controls are this function evaluated at
a quotient by `C`. -/
theorem flatRealizedControl_derivs_bounded_aux_gpsi (n : ℕ) (Y : ℝ) (hY : 0 ≤ Y) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ψ : ℝ, 0 < ψ → ψ ≤ 1 / 100 → ∀ i ≤ n, ∀ y ∈ Icc (-Y) Y,
      ‖iteratedFDeriv ℝ i (fun y : ℝ ↦ Real.arctan (ψ * y) / ψ) y‖ ≤ A := by
  obtain ⟨M, hM0, hM⟩ := flatRealizedControl_derivs_bounded_aux_cpt isOpen_univ
    (isCompact_Icc (a := -Y) (b := Y)) (subset_univ _) Real.contDiff_arctan.contDiffOn n
  refine ⟨max M Y, hM0.trans (le_max_left _ _), fun ψ hψ hψ1 i hi y hy ↦ ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, iteratedDeriv_div_const,
    iteratedDeriv_comp_const_mul (Real.contDiff_arctan.of_le (by exact_mod_cast le_top)) ψ]
  have hψy : ψ * y ∈ Icc (-Y) Y := by
    constructor
    · nlinarith [hy.1, hy.2, hψ]
    · nlinarith [hy.1, hy.2, hψ]
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0
    simp only [pow_zero, one_mul, iteratedDeriv_zero]
    rw [abs_div, abs_of_pos hψ, div_le_iff₀ hψ]
    have harc := holdTrajectory_exists_arctan_aux (ψ * y) 0
    rw [Real.arctan_zero, sub_zero, sub_zero] at harc
    calc |Real.arctan (ψ * y)| ≤ |ψ * y| := harc
      _ = ψ * |y| := by rw [abs_mul, abs_of_pos hψ]
      _ ≤ ψ * max M Y := by gcongr; exact (abs_le.2 ⟨hy.1, hy.2⟩).trans (le_max_right _ _)
      _ = max M Y * ψ := mul_comm _ _
  · have hb := hM i hi (ψ * y) hψy
    rw [iteratedFDerivWithin_univ,
        norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at hb
    rw [abs_div, abs_mul, abs_of_pos hψ, abs_of_pos (pow_pos hψ i), div_le_iff₀ hψ]
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [pow_succ]
    have hψj : ψ ^ j ≤ 1 := pow_le_one₀ hψ.le (by linarith)
    calc ψ ^ j * ψ * |iteratedDeriv (j + 1) Real.arctan (ψ * y)| ≤ 1 * ψ * M := by
          gcongr
      _ ≤ max M Y * ψ := by
        rw [one_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hψ.le

/-- The Leibniz bound for derivatives in the format `K (1 + B) ^ i`. If `f` and `g` have `i`-th
derivative at most `Kf (1 + B) ^ i` and `Kg (1 + B) ^ i` at `x` for `i ≤ n`, the product has `i`-th
derivative at most `2 ^ n Kf Kg (1 + B) ^ i`. -/
theorem flatRealizedControl_derivs_bounded_aux_mul {f g : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ f V) (hg : ContDiffOn ℝ ∞ g V) {x : ℝ} (hx : x ∈ V) {n : ℕ} {Kf Kg B : ℝ}
    (hKf : 0 ≤ Kf) (hKg : 0 ≤ Kg) (hB : 0 ≤ B)
    (hF : ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i f V x‖ ≤ Kf * (1 + B) ^ i)
    (hG : ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i g V x‖ ≤ Kg * (1 + B) ^ i) :
    ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (fun y ↦ f y * g y) V x‖ ≤
      (2 ^ n * Kf * Kg) * (1 + B) ^ i := by
  intro i hi
  have h := norm_iteratedFDerivWithin_mul_le hf hg hV.uniqueDiffOn hx (n := i)
      (by exact_mod_cast le_top)
  refine h.trans ?_
  have hterm : ∀ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * ‖iteratedFDerivWithin ℝ j f V x‖ *
      ‖iteratedFDerivWithin ℝ (i - j) g V x‖ ≤ (i.choose j : ℝ) * (Kf * Kg * (1 + B) ^ i) := by
    intro j hj
    have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 := hF j (hji.trans hi)
    have h2 := hG (i - j) ((Nat.sub_le i j).trans hi)
    have hc0 : 0 ≤ (i.choose j : ℝ) := by positivity
    have hpow : (1 + B) ^ j * (1 + B) ^ (i - j) = (1 + B) ^ i := by
      rw [← pow_add, Nat.add_sub_cancel' hji]
    calc (i.choose j : ℝ) * ‖iteratedFDerivWithin ℝ j f V x‖ * ‖iteratedFDerivWithin
          ℝ (i - j) g V x‖
        ≤ (i.choose j : ℝ) * (Kf * (1 + B) ^ j) * (Kg * (1 + B) ^ (i - j)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hc0) h2 (norm_nonneg _) (by positivity)
      _ = (i.choose j : ℝ) * (Kf * Kg * (1 + B) ^ i) := by rw [← hpow]; ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hsum : (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ)) = 2 ^ i := by
    rw [← Nat.cast_sum, Nat.sum_range_choose]; push_cast; rfl
  rw [hsum]
  have h2 : (2 : ℝ) ^ i ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hi
  have hX : 0 ≤ Kf * Kg * (1 + B) ^ i := by positivity
  calc (2 : ℝ) ^ i * (Kf * Kg * (1 + B) ^ i) ≤
        2 ^ n * (Kf * Kg * (1 + B) ^ i) := mul_le_mul_of_nonneg_right h2 hX
    _ = 2 ^ n * Kf * Kg * (1 + B) ^ i := by ring

/-- Sums keep derivative bounds of the form `K (1 + B) ^ i`, with the constants added. -/
theorem flatRealizedControl_derivs_bounded_aux_add {f g : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ f V) (hg : ContDiffOn ℝ ∞ g V) {x : ℝ} (hx : x ∈ V) {n : ℕ} {Kf Kg B : ℝ}
    (hF : ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i f V x‖ ≤ Kf * (1 + B) ^ i)
    (hG : ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i g V x‖ ≤ Kg * (1 + B) ^ i) :
    ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (fun y ↦ f y + g y) V x‖ ≤ (Kf + Kg) * (1 + B) ^ i := by
  intro i hi
  have e : (fun y ↦ f y + g y) = f + g := rfl
  rw [e, iteratedFDerivWithin_add_apply ((hf x hx).of_le (by exact_mod_cast le_top))
    ((hg x hx).of_le (by exact_mod_cast le_top)) hV.uniqueDiffOn hx]
  refine (norm_add_le _ _).trans ?_
  rw [add_mul]; exact add_le_add (hF i hi) (hG i hi)

/-- Differences keep derivative bounds of the form `K (1 + B) ^ i`, with the constants added. -/
theorem flatRealizedControl_derivs_bounded_aux_sub {f g : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ f V) (hg : ContDiffOn ℝ ∞ g V) {x : ℝ} (hx : x ∈ V) {n : ℕ} {Kf Kg B : ℝ}
    (hF : ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i f V x‖ ≤ Kf * (1 + B) ^ i)
    (hG : ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i g V x‖ ≤ Kg * (1 + B) ^ i) :
    ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (fun y ↦ f y - g y) V x‖ ≤ (Kf + Kg) * (1 + B) ^ i := by
  intro i hi
  have e : (fun y ↦ f y - g y) = f - g := rfl
  rw [e, iteratedFDerivWithin_sub_apply ((hf x hx).of_le (by exact_mod_cast le_top))
    ((hg x hx).of_le (by exact_mod_cast le_top)) hV.uniqueDiffOn hx]
  refine (norm_sub_le _ _).trans ?_
  rw [add_mul]; exact add_le_add (hF i hi) (hG i hi)

/-- A constant `c` has derivative bounds `|c| (1 + B) ^ i` at every order. -/
theorem flatRealizedControl_derivs_bounded_aux_const (c : ℝ) (V : Set ℝ) (x : ℝ)
    {B : ℝ} (hB : 0 ≤ B) :
    ∀ i : ℕ, ‖iteratedFDerivWithin ℝ i (fun _ : ℝ ↦ c) V x‖ ≤ |c| * (1 + B) ^ i := by
  intro i
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0; rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs, pow_zero, mul_one]
  · rw [iteratedFDerivWithin_const_of_ne (by omega)]
    simp only [Pi.zero_apply, norm_zero]
    positivity

/-- The Faà di Bruno bound for `g ∘ f` in the format `K (1 + B) ^ i`. If the derivatives of `g` up
to order `n` at `f x` are at most `Cg` and those of `f` of order `1` to `n` are at most
`Kf (1 + B) ^ i` with `Kf ≥ 1`, the composition has `i`-th derivative at most
`n! Cg Kf ^ n (1 + B) ^ i`. -/
theorem flatRealizedControl_derivs_bounded_aux_comp {g f : ℝ → ℝ} {V t : Set ℝ} (hV : IsOpen V)
    (ht : IsOpen t)
    (hg : ContDiffOn ℝ ∞ g t) (hf : ContDiffOn ℝ ∞ f V) (hst : MapsTo f V t) {x : ℝ}
    (hx : x ∈ V) {n : ℕ}
    {Cg Kf B : ℝ} (hCg : 0 ≤ Cg) (hKf : 1 ≤ Kf) (hB : 0 ≤ B)
    (hC : ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i g t (f x)‖ ≤ Cg)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDerivWithin ℝ i f V x‖ ≤ Kf * (1 + B) ^ i) :
    ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (g ∘ f) V x‖ ≤ ((Nat.factorial n : ℝ) * Cg * Kf ^ n) *
      (1 + B) ^ i := by
  intro i hi
  have hD' : ∀ j, 1 ≤ j → j ≤ i → ‖iteratedFDerivWithin ℝ j f V x‖ ≤ (Kf * (1 + B)) ^ j := by
    intro j hj1 hji
    refine (hD j hj1 (hji.trans hi)).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hKf (by omega)) (by positivity)
  have h := norm_iteratedFDerivWithin_comp_le (n := i) hg hf (by exact_mod_cast le_top)
      ht.uniqueDiffOn hV.uniqueDiffOn
    hst hx (fun j hj ↦ hC j (hj.trans hi)) hD'
  refine h.trans ?_
  rw [mul_pow]
  have hfac : (Nat.factorial i : ℝ) ≤ Nat.factorial n := by exact_mod_cast Nat.factorial_le hi
  have hKp : Kf ^ i ≤ Kf ^ n := pow_le_pow_right₀ hKf hi
  have : (0 : ℝ) ≤ (1 + B) ^ i := by positivity
  calc (Nat.factorial i : ℝ) * Cg * (Kf ^ i * (1 + B) ^ i) = ((Nat.factorial i : ℝ) * Cg * Kf ^ i) *
        (1 + B) ^ i := by ring
    _ ≤ ((Nat.factorial n : ℝ) * Cg * Kf ^ n) * (1 + B) ^ i := by gcongr

/-- On an open `V ⊆ [0, smax]` where `p` agrees with `q`, the iterated derivative of `p` within
`[0, smax]` has the norm of the iterated derivative of `q` within `V`. -/
private theorem flatRealizedControl_derivs_bounded_aux_within {p q : ℝ → ℝ} {V : Set ℝ} {smax x : ℝ}
    (hV : IsOpen V)
    (hVs : V ⊆ Icc 0 smax) (hx : x ∈ V) (hpq : EqOn p q V) (i : ℕ) :
    |iteratedDerivWithin i p (Icc 0 smax) x| = ‖iteratedFDerivWithin ℝ i q V x‖ := by
  rw [← Real.norm_eq_abs, ← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
      ← iteratedFDerivWithin_inter_open hV hx,
    Set.inter_eq_right.2 hVs, iteratedFDerivWithin_congr hpq hx]

/-- Puts the bounds on the turn into the format `K (1 + B) ^ i`. If the derivatives of `Cfun` of
order `1` to `J` within `[0, smax]` are at most `B ^ i` and `|Cfun x| ≤ M` with `M ≥ 1`, then on an
open `V ⊆ [0, smax]` they are at most `(1 + B) ^ i`, and all orders up to `J` are at most
`M (1 + B) ^ i`. -/
private theorem flatRealizedControl_derivs_bounded_aux_Cbd {Cfun : ℝ → ℝ} {V : Set ℝ}
    {smax x B M : ℝ}
    {J : ℕ} (hV : IsOpen V)
    (hVs : V ⊆ Icc 0 smax) (hx : x ∈ V) (hB : 0 ≤ B) (hM : 1 ≤ M) (hCx : |Cfun x| ≤ M)
    (hCd : ∀ i, 1 ≤ i → i ≤ J →
      ∀ s ∈ Icc 0 smax, |iteratedDerivWithin i Cfun (Icc 0 smax) s| ≤ B ^ i) :
    (∀ i, 1 ≤ i → i ≤ J → ‖iteratedFDerivWithin ℝ i Cfun V x‖ ≤ 1 * (1 + B) ^ i) ∧
    (∀ i ≤ J, ‖iteratedFDerivWithin ℝ i Cfun V x‖ ≤ M * (1 + B) ^ i) := by
  have key : ∀ i, ‖iteratedFDerivWithin ℝ i Cfun V x‖ =
      |iteratedDerivWithin i Cfun (Icc 0 smax) x| := fun i ↦
    (flatRealizedControl_derivs_bounded_aux_within hV hVs hx (fun _ _ ↦ rfl) i).symm
  have hpow : ∀ i : ℕ, B ^ i ≤ (1 + B) ^ i := fun i ↦ pow_le_pow_left₀ hB (by linarith) i
  have h1 : ∀ i, 1 ≤ i → i ≤ J → ‖iteratedFDerivWithin ℝ i Cfun V x‖ ≤ 1 * (1 + B) ^ i := by grind
  refine ⟨h1, fun i hiJ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0
    rw [key, iteratedDerivWithin_zero, pow_zero, mul_one]; exact hCx
  · have := h1 i hpos hiJ
    have h1B : (1 : ℝ) ≤ (1 + B) ^ i := one_le_pow₀ (by linarith)
    nlinarith

/-- An affine function with `|α x + β| ≤ K` and `|α| ≤ K` has derivatives at most `K (1 + B) ^ i` at
`x` within an open set. -/
theorem flatRealizedControl_derivs_bounded_aux_affV {V : Set ℝ} (hV : IsOpen V) {x : ℝ}
    (hx : x ∈ V) (α β K B : ℝ)
    (hB : 0 ≤ B) (h0 : |α * x + β| ≤ K) (h1 : |α| ≤ K) :
    ∀ i : ℕ, ‖iteratedFDerivWithin ℝ i (fun s : ℝ ↦ α * s + β) V x‖ ≤ K * (1 + B) ^ i := by
  intro i
  have hK : 0 ≤ K := (abs_nonneg _).trans h1
  rw [iteratedFDerivWithin_of_isOpen i hV hx, flatRealizedControl_derivs_bounded_aux_affine]
  have h1B : (1 : ℝ) ≤ (1 + B) ^ i := one_le_pow₀ (by linarith)
  split_ifs
  · nlinarith
  · nlinarith
  · positivity

/-- A rescaled smooth step `s ↦ flatStep (a s + b)` has derivatives up to order `n` at most
`n! M (max 1 |a|) ^ n (1 + B) ^ i`, where `M` bounds the derivatives of the step. -/
theorem flatRealizedControl_derivs_bounded_aux_H {V : Set ℝ} (hV : IsOpen V) {x : ℝ} (hx : x ∈ V)
    (a b B M : ℝ) {n : ℕ}
    (hB : 0 ≤ B) (hM0 : 0 ≤ M) (hM : ∀ i ≤ n, ∀ y : ℝ, ‖iteratedFDeriv ℝ i flatStep y‖ ≤ M) :
    ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (fun s : ℝ ↦ flatStep (a * s + b)) V x‖ ≤
      ((Nat.factorial n : ℝ) * M * (max 1 |a|) ^ n) * (1 + B) ^ i := by
  have e : (fun s : ℝ ↦ flatStep (a * s + b)) = flatStep ∘ (fun s : ℝ ↦ a * s + b) := rfl
  rw [e]
  have haff : ContDiff ℝ ∞ (fun s : ℝ ↦ a * s + b) :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  refine flatRealizedControl_derivs_bounded_aux_comp (f := fun s : ℝ ↦ a * s + b) hV isOpen_univ
      flatStep_contDiff.contDiffOn
    haff.contDiffOn (fun _ _ ↦ mem_univ _) hx hM0 (le_max_left _ _) hB
    (fun i hi ↦ by rw [iteratedFDerivWithin_univ]; exact hM i hi _) ?_
  intro i hi1 _
  rw [iteratedFDerivWithin_of_isOpen i hV hx, flatRealizedControl_derivs_bounded_aux_affine]
  have h1B : (1 : ℝ) ≤ (1 + B) ^ i := one_le_pow₀ (by linarith)
  have hm : |a| ≤ max 1 |a| := le_max_right _ _
  have hm1 : (1 : ℝ) ≤ max 1 |a| := le_max_left _ _
  split_ifs
  · omega
  · nlinarith
  · positivity

/-- Removing the two points `a` and `b` from `(0, smax)` leaves a set whose closure contains
`[0, smax]`. The derivative bound passes through the two joins of the control this way. -/
private theorem flatRealizedControl_derivs_bounded_aux_dense {smax a b : ℝ} (h : 0 < smax) :
    Icc 0 smax ⊆ closure {s | s ∈ Ioo 0 smax ∧ s ≠ a ∧ s ≠ b} := by
  have hd : Dense (({a}ᶜ : Set ℝ) ∩ {b}ᶜ) :=
    (dense_compl_singleton a).inter_of_isOpen_left (dense_compl_singleton b) isOpen_compl_singleton
  have h1 : Ioo 0 smax ⊆ closure (Ioo 0 smax ∩ (({a}ᶜ : Set ℝ) ∩ {b}ᶜ)) :=
    hd.open_subset_closure_inter isOpen_Ioo
  have e : Ioo 0 smax ∩ (({a}ᶜ : Set ℝ) ∩ {b}ᶜ) = {s | s ∈ Ioo 0 smax ∧ s ≠ a ∧ s ≠ b} := by rfl
  rw [e] at h1
  rw [← closure_Ioo h.ne]
  exact closure_minimal h1 isClosed_closure

/-- An algebraic identity that rewrites `ψ₀ β / C` in the over-tilt control, with `β` the blend of
`C t / ψ₀` and `1 + b`, into a form linear in `1 / C`. -/
private theorem flatRealizedControl_derivs_bounded_aux_alg2 {ψ₀ t C H b : ℝ}
    (hψ : ψ₀ ≠ 0) (hC : C ≠ 0) :
    ψ₀ * ((C * t / ψ₀) * (1 - H) + (1 + b) * H) / C =
      ψ₀ * (t / ψ₀ * (1 - H) + (1 + b) * H * C⁻¹) := by
  field_simp

/-- The value of the argument of the arctangent in the over-tilt control lies in `[-Y, Y]`, a
step of `flatRealizedControl_derivs_bounded_aux_ot`. -/
private theorem flatRealizedControl_derivs_bounded_aux_otval {ψ₀ σv σM D DM sv Clo Y x c : ℝ}
    (hψ : 0 < ψ₀) (htanpos : 0 < Real.tan ψ₀) (hτ2 : Real.tan ψ₀ / ψ₀ ≤ 1.0001) (hσM : 1 ≤ σM)
    (hDM : 1 ≤ DM) (hσ : |σv| ≤ σM) (hD0 : 0 < D) (hDu : D ≤ DM) (hClo : 0 < Clo)
    (hY : 2 + (1 + σM * DM) / Clo + 1 / Clo ≤ Y) (hx : x ∈ Ioo sv (sv + D)) (hc : Clo ≤ c) :
    Real.tan ψ₀ / ψ₀ * (1 - flatStep (5 * x + -(5 * sv))) +
      (1 + (σv * x + -(σv * sv)) * (-(1 / D) * x + (1 + sv / D)) * (-(1 / D) * x + (1 + sv / D)) *
        (1 - flatStep (5 * x + (-(5 * (sv + D)) + 1)))) * flatStep (5 * x + -(5 * sv)) * c⁻¹ ∈
      Icc (-Y) Y := by
  have hxs : 0 < x - sv ∧ x - sv < D := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hH01 : ∀ z : ℝ, 0 ≤ flatStep z ∧ flatStep z ≤ 1 := flatRealizedControl_smooth_step_aux
  have h1 := hH01 (5 * x + -(5 * sv))
  have h2 := hH01 (5 * x + (-(5 * (sv + D)) + 1))
  have hl : 0 ≤ -(1 / D) * x + (1 + sv / D) ∧ -(1 / D) * x + (1 + sv / D) ≤ 1 := by
    have e : -(1 / D) * x + (1 + sv / D) = 1 - (x - sv) / D := by ring
    rw [e]; exact ⟨by rw [sub_nonneg, div_le_one hD0]; linarith,
        by linarith [div_nonneg hxs.1.le hD0.le]⟩
  have ha : |σv * x + -(σv * sv)| ≤ σM * DM := by
    rw [show σv * x + -(σv * sv) = σv * (x - sv) by ring, abs_mul]
    have : |x - sv| ≤ DM := by rw [abs_of_pos hxs.1]; linarith
    exact mul_le_mul hσ this (abs_nonneg _) (by linarith)
  have hbPx : |(σv * x + -(σv * sv)) * (-(1 / D) * x + (1 + sv / D)) *
      (-(1 / D) * x + (1 + sv / D))| ≤ σM * DM := by
    rw [abs_mul, abs_mul, abs_of_nonneg hl.1]
    calc |σv * x + -(σv * sv)| * (-(1 / D) * x + (1 + sv / D)) * (-(1 / D) * x + (1 + sv / D))
        ≤ σM * DM * 1 * 1 := by
          refine mul_le_mul (mul_le_mul ha hl.2 hl.1 (by positivity)) hl.2 hl.1 (by positivity)
      _ = σM * DM := by ring
  have hCx : 0 < c := hClo.trans_le hc
  have hinv : c⁻¹ ≤ 1 / Clo := by rw [one_div]; exact inv_anti₀ hClo hc
  have hinv0 : 0 ≤ c⁻¹ := by positivity
  have hT1x : |Real.tan ψ₀ / ψ₀ * (1 - flatStep (5 * x + -(5 * sv)))| ≤ 2 := by
    rw [abs_mul, abs_of_pos (by positivity), abs_of_nonneg (by linarith [h1.2])]
    have := mul_le_mul hτ2 (by linarith [h1.1] : 1 - flatStep (5 * x + -(5 * sv)) ≤ 1)
        (by linarith [h1.2]) (by norm_num)
    linarith
  have hq : |1 + (σv * x + -(σv * sv)) * (-(1 / D) * x + (1 + sv / D)) *
      (-(1 / D) * x + (1 + sv / D)) *
      (1 - flatStep (5 * x + (-(5 * (sv + D)) + 1)))| ≤ 1 + σM * DM := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_mul, abs_of_nonneg
        (by linarith [h2.2] : 0 ≤ 1 - flatStep (5 * x + (-(5 * (sv + D)) + 1)))]
    have :=
      mul_le_mul hbPx (by linarith [h2.1] : 1 - flatStep (5 * x + (-(5 * (sv + D)) + 1)) ≤ 1)
      (by linarith [h2.2]) (by positivity)
    linarith
  have hT2x : |(1 + (σv * x + -(σv * sv)) * (-(1 / D) * x + (1 + sv / D)) *
      (-(1 / D) * x + (1 + sv / D)) *
      (1 - flatStep (5 * x + (-(5 * (sv + D)) + 1)))) * flatStep (5 * x +
        -(5 * sv)) * c⁻¹| ≤
      (1 + σM * DM) / Clo := by
    rw [abs_mul, abs_mul, abs_of_nonneg h1.1, abs_of_nonneg hinv0]
    calc _ ≤ (1 + σM * DM) * 1 * (1 / Clo) :=
          mul_le_mul (mul_le_mul hq h1.2 h1.1 (by positivity)) hinv hinv0 (by positivity)
      _ = (1 + σM * DM) / Clo := by ring
  have hsum := (abs_add_le _ _).trans (add_le_add hT1x hT2x)
  have hY' : 2 + (1 + σM * DM) / Clo ≤ Y := by have := one_div_pos.2 hClo; linarith
  exact ⟨by linarith [(abs_le.mp (hsum.trans hY')).1], (abs_le.mp (hsum.trans hY')).2⟩

/-- Derivative bounds for the realized control inside the over-tilt window. Some `K ≥ 0` works
uniformly for `ψ₀ ∈ (0, 1 / 100]`, `|σv| ≤ σM`, `D ∈ [Dlo, DM]` and every smooth turn `Cfun` with
values in `[Clo, CM]` after `sv` and derivatives of order `1` to `J` at most `B ^ i`. For such data
the derivatives of order up to `J` within `[0, smax]` on `(sv, sv + D)` are at most
`K (1 + B) ^ i`. -/
private theorem flatRealizedControl_derivs_bounded_aux_ot {J : ℕ} {σM Dlo DM Clo CM Y MH A Ci : ℝ}
    (hσM : 1 ≤ σM) (hDlo : 0 < Dlo) (hDM : 1 ≤ DM) (hClo : 0 < Clo) (hCM : 1 ≤ CM)
    (hY : 2 + (1 + σM * DM) / Clo + 1 / Clo ≤ Y)
    (hMH0 : 0 ≤ MH) (hMH : ∀ i ≤ J, ∀ y : ℝ, ‖iteratedFDeriv ℝ i flatStep y‖ ≤ MH)
    (hA0 : 0 ≤ A) (hA : ∀ ψ : ℝ, 0 < ψ → ψ ≤ 1 / 100 → ∀ i ≤ J, ∀ y ∈ Icc (-Y) Y,
      ‖iteratedFDeriv ℝ i (fun y : ℝ ↦ Real.arctan (ψ * y) / ψ) y‖ ≤ A)
    (hCi0 : 0 ≤ Ci) (hCi : ∀ i ≤ J, ∀ c ∈ Icc Clo CM,
      ‖iteratedFDerivWithin ℝ i (fun c : ℝ ↦ c⁻¹) (Ioi (Clo / 2)) c‖ ≤ Ci) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ψ₀ σv D sv smax B : ℝ) (Cfun : ℝ → ℝ), 0 < ψ₀ → ψ₀ ≤ 1 / 100 → |σv| ≤ σM →
      Dlo ≤ D → D ≤ DM → 0 < sv → sv + D ≤ smax → 0 ≤ B → ContDiffOn ℝ ∞ Cfun (Icc 0 smax) →
      (∀ s ∈ Icc sv smax, Clo ≤ Cfun s ∧ Cfun s ≤ CM) →
      (∀ i, 1 ≤ i → i ≤ J → ∀ s ∈ Icc 0 smax, |iteratedDerivWithin i Cfun (Icc 0 smax) s| ≤ B ^ i) →
      ∀ x ∈ Ioo sv (sv + D), ∀ i ≤ J,
        |iteratedDerivWithin i (flatRealizedControl ψ₀ σv D sv Cfun) (Icc 0 smax) x| ≤
            K * (1 + B) ^ i := by
  refine ⟨(Nat.factorial J : ℝ) * A *
        (max 1 (2 ^ J * 2 * (1 + (Nat.factorial J : ℝ) * MH * 5 ^ J) +
          2 ^ J *
            (2 ^ J *
              (1 + 2 ^ J * (2 ^ J * (2 ^ J * (σM * (1 + DM)) * (1 + 1 / Dlo)) * (1 + 1 / Dlo)) *
            (1 + (Nat.factorial J : ℝ) * MH * 5 ^ J)) * ((Nat.factorial J : ℝ) * MH * 5 ^ J)) *
            ((Nat.factorial J : ℝ) * Ci))) ^ J, by positivity, ?_⟩
  intro ψ₀ σv D sv smax B Cfun hψ hψ1 hσ hDl hDu hsv hsD hB hCs hCI hCd x hx
  have hD0 : 0 < D := hDlo.trans_le hDl
  set V := Ioo sv (sv + D)
  have hV : IsOpen V := isOpen_Ioo
  have hVs : V ⊆ Icc 0 smax := fun s hs ↦ ⟨(hsv.trans hs.1).le, hs.2.le.trans hsD⟩
  have hVsv : ∀ s ∈ V, s ∈ Icc sv smax := fun s hs ↦ ⟨hs.1.le, hs.2.le.trans hsD⟩
  obtain ⟨htanpos, _, hτ2, -, -⟩ := flat_preCrossingRun_exists_num_aux hψ hψ1
  have hCpos : ∀ s ∈ V, 0 < Cfun s := fun s hs ↦ hClo.trans_le (hCI s (hVsv s hs)).1
  have haff : ∀ a b : ℝ, ContDiff ℝ ∞ (fun s : ℝ ↦ a * s + b) := fun a b ↦
    (contDiff_const.mul contDiff_id).add contDiff_const
  have hHs : ∀ a b : ℝ, ContDiffOn ℝ ∞ (fun s : ℝ ↦ flatStep (a * s + b)) V := fun a b ↦
    (flatStep_contDiff.comp (haff a b)).contDiffOn
  have hCV : ContDiffOn ℝ ∞ Cfun V := hCs.mono hVs
  have hicV : ContDiffOn ℝ ∞ (fun s ↦ (Cfun s)⁻¹) V := hCV.inv (fun s hs ↦ (hCpos s hs).ne')
  set KH : ℝ := (Nat.factorial J : ℝ) * MH * 5 ^ J
  set Ka : ℝ := σM * (1 + DM) with hKa
  set Kl : ℝ := 1 + 1 / Dlo with hKl
  set KbP : ℝ := 2 ^ J * (2 ^ J * Ka * Kl) * Kl
  set Kbt : ℝ := 2 ^ J * KbP * (1 + KH)
  set Kinv : ℝ := (Nat.factorial J : ℝ) * Ci
  set KT2 : ℝ := 2 ^ J * (2 ^ J * (1 + Kbt) * KH) * Kinv
  set KT1 : ℝ := 2 ^ J * 2 * (1 + KH)
  set KA : ℝ := max 1 (KT1 + KT2)
  have hKH0 : 0 ≤ KH := by positivity
  have hKa0 : 0 ≤ Ka := by positivity
  have hKl0 : 0 ≤ Kl := by positivity
  have hKbP0 : 0 ≤ KbP := by positivity
  have hKinv0 : 0 ≤ Kinv := by positivity
  have e5 : max 1 |(5 : ℝ)| = 5 := by norm_num
  have hH₁ := flatRealizedControl_derivs_bounded_aux_H hV hx 5 (-(5 * sv)) B MH hB hMH0 hMH
  have hH₂ := flatRealizedControl_derivs_bounded_aux_H hV hx 5 (-(5 * (sv + D)) + 1)
      B MH hB hMH0 hMH
  rw [e5] at hH₁ hH₂
  have hxs : 0 < x - sv ∧ x - sv < D := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hfa := flatRealizedControl_derivs_bounded_aux_affV hV hx σv (-(σv * sv)) Ka B hB
    (by
      rw [show σv * x + -(σv * sv) = σv * (x - sv) by ring, abs_mul, hKa]
      have : |x - sv| ≤ DM := by rw [abs_of_pos hxs.1]; linarith
      calc |σv| * |x - sv| ≤ σM * DM := mul_le_mul hσ this (abs_nonneg _) (by linarith)
        _ ≤ σM * (1 + DM) := by nlinarith)
    (by rw [hKa]; nlinarith)
  have hfl := flatRealizedControl_derivs_bounded_aux_affV hV hx (-(1 / D)) (1 + sv / D) Kl B hB
    (by
      have e : -(1 / D) * x + (1 + sv / D) = 1 - (x - sv) / D := by ring
      rw [e, hKl]
      have h1 : 0 ≤ 1 - (x - sv) / D := by rw [sub_nonneg, div_le_one hD0]; linarith
      have h2 : 1 - (x - sv) / D ≤ 1 := by linarith [div_nonneg hxs.1.le hD0.le]
      rw [abs_of_nonneg h1]; have := one_div_pos.2 hDlo; linarith)
    (by rw [abs_neg, abs_of_pos (one_div_pos.2 hD0), hKl]
        have := one_div_le_one_div_of_le hDlo hDl; linarith)
  have hbP1 := flatRealizedControl_derivs_bounded_aux_mul (n := J) hV (haff σv _).contDiffOn
      (haff _ _).contDiffOn hx hKa0 hKl0 hB
    (fun i _ ↦ hfa i) (fun i _ ↦ hfl i)
  have hbP := flatRealizedControl_derivs_bounded_aux_mul (n := J)
      (f := fun y ↦ (σv * y + -(σv * sv)) * (-(1 / D) * y + (1 + sv / D)))
    hV ((haff σv _).mul (haff _ _)).contDiffOn (haff _ _).contDiffOn hx (by positivity) hKl0 hB hbP1
      (fun i _ ↦ hfl i)
  have h1H₂ := flatRealizedControl_derivs_bounded_aux_sub (n := J) hV contDiffOn_const (hHs 5 _) hx
    (fun i _ ↦ flatRealizedControl_derivs_bounded_aux_const 1 V x hB i) hH₂
  rw [abs_one] at h1H₂
  have hbt := flatRealizedControl_derivs_bounded_aux_mul (n := J)
    (f := fun y ↦ (σv * y + -(σv * sv)) * (-(1 / D) * y + (1 + sv / D)) *
      (-(1 / D) * y + (1 + sv / D)))
    (g := fun y ↦ 1 - flatStep (5 * y + (-(5 * (sv + D)) + 1)))
    hV (((haff σv _).mul (haff _ _)).mul (haff _ _)).contDiffOn
      (contDiffOn_const.sub (hHs 5 _)) hx hKbP0
    (by positivity) hB hbP h1H₂
  have h1bt := flatRealizedControl_derivs_bounded_aux_add (n := J) hV contDiffOn_const
    ((((haff σv _).mul (haff _ _)).mul (haff _ _)).contDiffOn.mul
      (contDiffOn_const.sub (hHs 5 _))) hx
    (fun i _ ↦ flatRealizedControl_derivs_bounded_aux_const 1 V x hB i) hbt
  rw [abs_one] at h1bt
  have hP := flatRealizedControl_derivs_bounded_aux_mul (n := J)
    (f := fun y ↦ 1 + (σv * y + -(σv * sv)) * (-(1 / D) * y + (1 + sv / D)) *
      (-(1 / D) * y + (1 + sv / D)) *
      (1 - flatStep (5 * y + (-(5 * (sv + D)) + 1))))
    (g := fun y ↦ flatStep (5 * y + -(5 * sv)))
    hV (contDiffOn_const.add ((((haff σv _).mul (haff _ _)).mul (haff _ _)).contDiffOn.mul
      (contDiffOn_const.sub (hHs 5 _)))) (hHs 5 _) hx (by positivity) hKH0 hB h1bt hH₁
  obtain ⟨hC1, _⟩ := flatRealizedControl_derivs_bounded_aux_Cbd (J := J) hV hVs hx hB hCM
    (by rw [abs_of_pos (hCpos x hx)]; exact (hCI x (hVsv x hx)).2) hCd
  have hic := flatRealizedControl_derivs_bounded_aux_comp (n := J) (g := fun c : ℝ ↦ c⁻¹)
      (f := Cfun) hV isOpen_Ioi
    ((contDiffOn_inv ℝ).mono (fun c hc ↦ by grind))
    hCV (fun s hs ↦ by simp only [mem_Ioi]; linarith [(hCI s (hVsv s hs)).1]) hx hCi0 le_rfl hB
    (fun i hi ↦ hCi i hi (Cfun x) ⟨(hCI x (hVsv x hx)).1, (hCI x (hVsv x hx)).2⟩) hC1
  rw [one_pow, mul_one] at hic
  have hT2 := flatRealizedControl_derivs_bounded_aux_mul (n := J)
    (f := fun y ↦ (1 + (σv * y + -(σv * sv)) * (-(1 / D) * y + (1 + sv / D)) *
      (-(1 / D) * y + (1 + sv / D)) *
      (1 - flatStep (5 * y + (-(5 * (sv + D)) + 1)))) * flatStep (5 * y + -(5 * sv)))
    (g := fun y ↦ (Cfun y)⁻¹)
    hV ((contDiffOn_const.add ((((haff σv _).mul (haff _ _)).mul (haff _ _)).contDiffOn.mul
      (contDiffOn_const.sub (hHs 5 _)))).mul (hHs 5 _)) hicV hx (by positivity) hKinv0 hB hP hic
  have hτc : ∀ i : ℕ, ‖iteratedFDerivWithin ℝ i (fun _ : ℝ ↦ Real.tan ψ₀ / ψ₀) V x‖ ≤
      2 * (1 + B) ^ i := fun i ↦
    (flatRealizedControl_derivs_bounded_aux_const _ V x hB i).trans
      (mul_le_mul_of_nonneg_right (by rw [abs_of_pos (by positivity)]; linarith) (by positivity))
  have h1H₁ := flatRealizedControl_derivs_bounded_aux_sub (n := J) hV contDiffOn_const (hHs 5 _) hx
    (fun i _ ↦ flatRealizedControl_derivs_bounded_aux_const 1 V x hB i) hH₁
  rw [abs_one] at h1H₁
  have hT1 := flatRealizedControl_derivs_bounded_aux_mul (n := J)
      (f := fun _ : ℝ ↦ Real.tan ψ₀ / ψ₀)
    (g := fun y ↦ 1 - flatStep (5 * y + -(5 * sv))) hV contDiffOn_const
      (contDiffOn_const.sub (hHs 5 _)) hx
    (by norm_num) (by positivity) hB (fun i _ ↦ hτc i) h1H₁
  set Af : ℝ → ℝ := fun y ↦ Real.tan ψ₀ / ψ₀ * (1 - flatStep (5 * y + -(5 * sv))) +
    (1 + (σv * y + -(σv * sv)) * (-(1 / D) * y + (1 + sv / D)) * (-(1 / D) * y + (1 + sv / D)) *
      (1 - flatStep (5 * y + (-(5 * (sv + D)) + 1)))) * flatStep (5 * y +
        -(5 * sv)) * (Cfun y)⁻¹ with hAf
  have hAfs : ContDiffOn ℝ ∞ Af V :=
    (contDiffOn_const.mul (contDiffOn_const.sub (hHs 5 _))).add
      (((contDiffOn_const.add ((((haff σv _).mul (haff _ _)).mul (haff _ _)).contDiffOn.mul
        (contDiffOn_const.sub (hHs 5 _)))).mul (hHs 5 _)).mul hicV)
  have hAfb := flatRealizedControl_derivs_bounded_aux_add (n := J) hV
      (contDiffOn_const.mul (contDiffOn_const.sub (hHs 5 _)))
    (((contDiffOn_const.add ((((haff σv _).mul (haff _ _)).mul (haff _ _)).contDiffOn.mul
      (contDiffOn_const.sub (hHs 5 _)))).mul (hHs 5 _)).mul hicV) hx hT1 hT2
  have hH01 : ∀ z : ℝ, 0 ≤ flatStep z ∧ flatStep z ≤ 1 := flatRealizedControl_smooth_step_aux
  have hAfx : Af x ∈ Icc (-Y) Y :=
    flatRealizedControl_derivs_bounded_aux_otval hψ htanpos hτ2 hσM hDM hσ hD0 hDu hClo hY hx
      (hCI x (hVsv x hx)).1
  have hg : ContDiff ℝ ∞ (fun y : ℝ ↦ Real.arctan (ψ₀ * y) / ψ₀) :=
    (Real.contDiff_arctan.comp (contDiff_const.mul contDiff_id)).div_const ψ₀
  have hKA1 : 1 ≤ KA := le_max_left _ _
  have hcomp := flatRealizedControl_derivs_bounded_aux_comp (n := J)
      (g := fun y : ℝ ↦ Real.arctan (ψ₀ * y) / ψ₀) (f := Af)
    hV isOpen_univ hg.contDiffOn hAfs (fun _ _ ↦ mem_univ _) hx hA0 hKA1 hB
    (fun i hi ↦ by rw [iteratedFDerivWithin_univ]; exact hA ψ₀ hψ hψ1 i hi (Af x) hAfx)
    (fun i _ hi ↦ (hAfb i hi).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  have hEq : EqOn (flatRealizedControl ψ₀ σv D sv Cfun)
      ((fun y : ℝ ↦ Real.arctan (ψ₀ * y) / ψ₀) ∘ Af) V := by
    intro s hs
    have hCs0 : Cfun s ≠ 0 := (hCpos s hs).ne'
    simp only [Function.comp, hAf]
    unfold flatRealizedControl
    rw [ite_eq_right (not_le.2 hs.1), ite_eq_left hs.2.le]
    unfold flatOverTiltControl flatBeta flatHump bProfile
    have e1 : (s - sv) / u0 = 5 * s + -(5 * sv) := by unfold u0; ring
    have e2 : (s - sv - D + u0) / u0 = 5 * s + (-(5 * (sv + D)) + 1) := by unfold u0; ring
    have e3 : σv * (s - sv) * (1 - (s - sv) / D) ^ 2 =
        (σv * s + -(σv * sv)) * (-(1 / D) * s + (1 + sv / D)) *
          (-(1 / D) * s + (1 + sv / D)) := by ring
    rw [e1, e2, e3, flatRealizedControl_derivs_bounded_aux_alg2 hψ.ne' hCs0]
  intro i hi
  rw [flatRealizedControl_derivs_bounded_aux_within hV hVs hx hEq i]
  exact hcomp i hi

/-- Derivative bounds for the realized control in the hold `(sv + D, smax)`, where it is
`arctan (ψ₀ / C) / ψ₀`. Some `K ≥ 0` bounds the derivatives of order up to `J` by `K (1 + B) ^ i`,
uniformly in the same data as `flatRealizedControl_derivs_bounded_aux_ot`. -/
private theorem flatRealizedControl_derivs_bounded_aux_hold {J : ℕ} {Clo CM Y A Ci : ℝ}
    (hClo : 0 < Clo) (hCM : 1 ≤ CM)
    (hY : 1 / Clo ≤ Y) (hA0 : 0 ≤ A)
    (hA : ∀ ψ : ℝ, 0 < ψ → ψ ≤ 1 / 100 → ∀ i ≤ J, ∀ y ∈ Icc (-Y) Y,
      ‖iteratedFDeriv ℝ i (fun y : ℝ ↦ Real.arctan (ψ * y) / ψ) y‖ ≤ A)
    (hCi0 : 0 ≤ Ci) (hCi : ∀ i ≤ J, ∀ c ∈ Icc Clo CM,
      ‖iteratedFDerivWithin ℝ i (fun c : ℝ ↦ c⁻¹) (Ioi (Clo / 2)) c‖ ≤ Ci) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ψ₀ σv D sv smax B : ℝ) (Cfun : ℝ → ℝ), 0 < ψ₀ → ψ₀ ≤ 1 / 100 → 0 < D →
    0 < sv → 0 ≤ B →
      ContDiffOn ℝ ∞ Cfun (Icc 0 smax) → (∀ s ∈ Icc sv smax, Clo ≤ Cfun s ∧ Cfun s ≤ CM) →
      (∀ i, 1 ≤ i → i ≤ J → ∀ s ∈ Icc 0 smax, |iteratedDerivWithin i Cfun (Icc 0 smax) s| ≤ B ^ i) →
      ∀ x ∈ Ioo (sv + D) smax, ∀ i ≤ J,
        |iteratedDerivWithin i (flatRealizedControl ψ₀ σv D sv Cfun) (Icc 0 smax) x| ≤
            K * (1 + B) ^ i := by
  refine ⟨(Nat.factorial J : ℝ) * A * (max 1 ((Nat.factorial J : ℝ) * Ci)) ^ J, by positivity, ?_⟩
  intro ψ₀ σv D sv smax B Cfun hψ hψ1 hD0 hsv hB hCs hCI hCd x hx
  set V := Ioo (sv + D) smax
  have hV : IsOpen V := isOpen_Ioo
  have hVs : V ⊆ Icc 0 smax := fun s hs ↦ ⟨by linarith [hs.1], hs.2.le⟩
  have hVsv : ∀ s ∈ V, s ∈ Icc sv smax := fun s hs ↦ ⟨by linarith [hs.1], hs.2.le⟩
  have hCpos : ∀ s ∈ V, 0 < Cfun s := fun s hs ↦ hClo.trans_le (hCI s (hVsv s hs)).1
  have hCV : ContDiffOn ℝ ∞ Cfun V := hCs.mono hVs
  have hicV : ContDiffOn ℝ ∞ (fun s ↦ (Cfun s)⁻¹) V := hCV.inv (fun s hs ↦ (hCpos s hs).ne')
  obtain ⟨hC1, -⟩ := flatRealizedControl_derivs_bounded_aux_Cbd (J := J) hV hVs hx hB hCM
    (by rw [abs_of_pos (hCpos x hx)]; exact (hCI x (hVsv x hx)).2) hCd
  have hic := flatRealizedControl_derivs_bounded_aux_comp (n := J) (g := fun c : ℝ ↦ c⁻¹)
      (f := Cfun) hV isOpen_Ioi
    ((contDiffOn_inv ℝ).mono (fun c hc ↦ by grind))
    hCV (fun s hs ↦ by simp only [mem_Ioi]; linarith [(hCI s (hVsv s hs)).1]) hx hCi0 le_rfl hB
    (fun i hi ↦ hCi i hi (Cfun x) ⟨(hCI x (hVsv x hx)).1, (hCI x (hVsv x hx)).2⟩) hC1
  rw [one_pow, mul_one] at hic
  have hic' : ∀ i ≤ J, ‖iteratedFDerivWithin ℝ i (fun s ↦ (Cfun s)⁻¹) V x‖ ≤
      ((Nat.factorial J : ℝ) * Ci) * (1 + B) ^ i := hic
  have hg : ContDiff ℝ ∞ (fun y : ℝ ↦ Real.arctan (ψ₀ * y) / ψ₀) :=
    (Real.contDiff_arctan.comp (contDiff_const.mul contDiff_id)).div_const ψ₀
  have hrange : (Cfun x)⁻¹ ∈ Icc (-Y) Y := by
    have h0 : 0 < (Cfun x)⁻¹ := inv_pos.2 (hCpos x hx)
    have h1 : (Cfun x)⁻¹ ≤ 1 / Clo := by rw [one_div]; exact inv_anti₀ hClo (hCI x (hVsv x hx)).1
    exact ⟨by linarith, by linarith⟩
  have hcomp := flatRealizedControl_derivs_bounded_aux_comp (n := J)
      (g := fun y : ℝ ↦ Real.arctan (ψ₀ * y) / ψ₀)
    (f := fun s ↦ (Cfun s)⁻¹) hV isOpen_univ hg.contDiffOn hicV (fun _ _ ↦ mem_univ _) hx hA0
      (le_max_left _ _) hB
    (fun i hi ↦ by rw [iteratedFDerivWithin_univ]; exact hA ψ₀ hψ hψ1 i hi _ hrange)
    (fun i _ hi ↦ (hic' i hi).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  have hEq : EqOn (flatRealizedControl ψ₀ σv D sv Cfun)
      ((fun y : ℝ ↦ Real.arctan (ψ₀ * y) / ψ₀) ∘ fun s ↦ (Cfun s)⁻¹) V := by
    intro s hs
    simp only [Function.comp]
    unfold flatRealizedControl holdControl
    rw [ite_eq_right (by linarith [hs.1] : ¬ s ≤ sv), ite_eq_right (not_le.2 hs.1),
        div_eq_mul_inv ψ₀ (Cfun s)]
  intro i hi
  rw [flatRealizedControl_derivs_bounded_aux_within hV hVs hx hEq i]
  exact hcomp i hi

/-- On `(0, sv)` the realized control is the smooth step, so its derivatives up to order `J` within
`[0, smax]` are at most `MH (1 + B) ^ i` when `MH` bounds those of the step. -/
private theorem flatRealizedControl_derivs_bounded_aux_ramp {J : ℕ} {MH : ℝ} (hMH0 : 0 ≤ MH)
    (hMH : ∀ i ≤ J, ∀ y : ℝ, ‖iteratedFDeriv ℝ i flatStep y‖ ≤ MH)
    {ψ₀ σv D sv smax B : ℝ} {Cfun : ℝ → ℝ} (hsvs : sv ≤ smax) (hB : 0 ≤ B) {x : ℝ}
    (hx : x ∈ Ioo 0 sv) :
    ∀ i ≤ J, |iteratedDerivWithin i (flatRealizedControl ψ₀ σv D sv Cfun) (Icc 0 smax) x| ≤
      MH * (1 + B) ^ i := by
  have hV : IsOpen (Ioo 0 sv) := isOpen_Ioo
  have hVs : Ioo 0 sv ⊆ Icc 0 smax := fun s hs ↦ ⟨hs.1.le, hs.2.le.trans hsvs⟩
  have hEq : EqOn (flatRealizedControl ψ₀ σv D sv Cfun) flatStep (Ioo 0 sv) := by
    intro s hs
    unfold flatRealizedControl flatControl
    rw [ite_eq_left hs.2.le]
  intro i hi
  rw [flatRealizedControl_derivs_bounded_aux_within hV hVs hx hEq i,
      iteratedFDerivWithin_of_isOpen i hV hx]
  exact (hMH i hi x).trans (le_mul_of_one_le_right hMH0 (one_le_pow₀ (by linarith)))

/-- The derivatives of the realized control are bounded uniformly over compact parameter ranges. For
each order `J`, `σv ∈ [σlo, σhi]`, `D ∈ [Dlo, Dhi]` with `Dlo > 0` and turns with values in
`[Clo, Chi]`, `Clo > 0`, after the crossing, there is one constant `Cpi`. It bounds the `i`-th
derivative within `[0, smax]` by `Cpi (1 + B) ^ i` for `i ≤ J`, whenever the control is smooth on
`[0, smax]` and the derivatives of the turn of order `1` to `J` are at most `B ^ i`.

The constant does not depend on `ψ₀ ∈ (0, 1 / 100]`, `sv`, `smax` or `B`. The time regularity of the
force uses it. -/
theorem flatRealizedControl_derivs_bounded (J : ℕ) (σlo σhi Dlo Dhi Clo Chi : ℝ) (hD : 0 < Dlo)
    (hC : 0 < Clo) :
    ∃ Cpi : ℝ, 0 ≤ Cpi ∧ ∀ (ψ₀ σv D sv smax B : ℝ) (Cfun : ℝ → ℝ),
      0 < ψ₀ → ψ₀ ≤ 1 / 100 → σv ∈ Icc σlo σhi → D ∈ Icc Dlo Dhi → 0 < sv → sv + D ≤ smax → 0 ≤ B →
      ContDiffOn ℝ ∞ Cfun (Icc 0 smax) →
      (∀ s ∈ Icc sv smax, Cfun s ∈ Icc Clo Chi) →
      (∀ i, 1 ≤ i → i ≤ J → ∀ s ∈ Icc 0 smax, |iteratedDerivWithin i Cfun (Icc 0 smax) s| ≤ B ^ i) →
      ContDiffOn ℝ ∞ (flatRealizedControl ψ₀ σv D sv Cfun) (Icc 0 smax) →
      ∀ i ≤ J, ∀ s ∈ Icc 0 smax,
        |iteratedDerivWithin i (flatRealizedControl ψ₀ σv D sv Cfun) (Icc 0 smax) s| ≤
            Cpi * (1 + B) ^ i := by
  set σM : ℝ := max |σlo| |σhi| + 1 with hσM
  set DM : ℝ := max Dhi 1
  set CM : ℝ := max (max |Chi| Clo) 1
  set Y : ℝ := 2 + (1 + σM * DM) / Clo + 1 / Clo with hYdef
  have hσM1 : 1 ≤ σM := by rw [hσM]; have := le_max_left |σlo| |σhi|; linarith [abs_nonneg σlo]
  have hDM1 : 1 ≤ DM := le_max_right _ _
  have hCM1 : 1 ≤ CM := le_max_right _ _
  have hY0 : 0 ≤ Y := by rw [hYdef]; positivity
  obtain ⟨MH, hMH0, hMH⟩ := flatRealizedControl_derivs_bounded_aux_flat J
  obtain ⟨A, hA0, hA⟩ := flatRealizedControl_derivs_bounded_aux_gpsi J Y hY0
  obtain ⟨Ci, hCi0, hCi⟩ :=
    flatRealizedControl_derivs_bounded_aux_cpt (f := fun c : ℝ ↦ c⁻¹) (isOpen_Ioi (a := Clo / 2))
    (isCompact_Icc (a := Clo) (b := CM)) (fun c hc ↦ by simp only [mem_Ioi]; linarith [hc.1])
    ((contDiffOn_inv ℝ).mono (fun c hc ↦ by grind)) J
  obtain ⟨Kot, hKot0, hot⟩ :=
    flatRealizedControl_derivs_bounded_aux_ot (J := J) hσM1 hD hDM1 hC hCM1 (le_refl Y)
        hMH0 hMH hA0 hA
    hCi0 hCi
  obtain ⟨Kh, hKh0, hhold⟩ := flatRealizedControl_derivs_bounded_aux_hold (J := J) hC hCM1
    (by rw [hYdef]; exact le_add_of_nonneg_left (by positivity)) hA0 hA hCi0 hCi
  refine ⟨MH + Kot + Kh, by positivity, ?_⟩
  intro ψ₀ σv D sv smax B Cfun hψ hψ1 hσ hDm hsv hsD hB hCs hCI hCd hp i hi s hs
  have hσ' : |σv| ≤ σM := by
    rw [hσM]; have := abs_le_max_abs_abs hσ.1 hσ.2; linarith
  have hCI' : ∀ s ∈ Icc sv smax, Clo ≤ Cfun s ∧ Cfun s ≤ CM := fun s hs ↦
    ⟨(hCI s hs).1, (hCI s hs).2.trans
      ((le_abs_self _).trans ((le_max_left _ _).trans (le_max_left _ _)))⟩
  have hD0 : 0 < D := hD.trans_le hDm.1
  have h0smax : 0 < smax := by linarith
  have h1B : (0 : ℝ) ≤ (1 + B) ^ i := by positivity
  have hO : ∀ x, x ∈ Ioo 0 smax → x ≠ sv → x ≠ sv + D →
      |iteratedDerivWithin i (flatRealizedControl ψ₀ σv D sv Cfun) (Icc 0 smax) x| ≤
          (MH + Kot + Kh) * (1 + B) ^ i := by
    intro x hx h1 h2
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · have h := flatRealizedControl_derivs_bounded_aux_ramp (ψ₀ := ψ₀) (σv := σv) (D := D)
          (Cfun := Cfun) hMH0 hMH
        (by linarith : sv ≤ smax) hB ⟨hx.1, hlt⟩ i hi
      exact h.trans (by nlinarith)
    · rcases lt_or_gt_of_ne h2 with hlt2 | hgt2
      · have h := hot ψ₀ σv D sv smax B Cfun hψ hψ1 hσ' hDm.1 (hDm.2.trans (le_max_left _ _)) hsv
            hsD hB hCs hCI' hCd x
          ⟨hgt, hlt2⟩ i hi
        exact h.trans (by nlinarith)
      · have h := hhold ψ₀ σv D sv smax B Cfun hψ hψ1 hD0 hsv hB hCs hCI' hCd x ⟨hgt2, hx.2⟩ i hi
        exact h.trans (by nlinarith)
  have hcont : ContinuousOn (fun x ↦
      iteratedDerivWithin i (flatRealizedControl ψ₀ σv D sv Cfun) (Icc 0 smax) x)
      (Icc 0 smax) := hp.continuousOn_iteratedDerivWithin (by exact_mod_cast le_top)
        (uniqueDiffOn_Icc h0smax)
  have hsO := flatRealizedControl_derivs_bounded_aux_dense (a := sv) (b := sv + D) h0smax hs
  have hcw : ContinuousWithinAt (fun x ↦
      |iteratedDerivWithin i (flatRealizedControl ψ₀ σv D sv Cfun) (Icc 0 smax) x|)
      {x | x ∈ Ioo 0 smax ∧ x ≠ sv ∧ x ≠ sv + D} s :=
    ((continuous_abs.continuousAt).comp_continuousWithinAt (hcont s hs)).mono (fun x hx ↦
      ⟨hx.1.1.le, hx.1.2.le⟩)
  have : (𝓝[{x | x ∈ Ioo 0 smax ∧ x ≠ sv ∧ x ≠ sv + D}] s).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 hsO
  exact le_of_tendsto hcw.tendsto (eventually_nhdsWithin_of_forall fun x hx ↦
      hO x hx.1 hx.2.1 hx.2.2)

end ReducedSystem
end BoussinesqBlowup
