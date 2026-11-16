/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Euler.Amplification.Growth.NormalForm
public import Euler.Amplification.Stability.Cooperative
import PDE.Analysis.Evolution.Core.Gronwall
public import CAS.CEGA
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Forced scalar estimates from a positive reference

The Liouville state is divided by a positive balanced solution. Its normalized
maximum norm grows only through the forcing. One cooperative comparison supplies
the growth and difference bounds, without constructing four propagator kernels.

The original interval smallness hypothesis is retained. The coefficient
`K = (187/64) δ Θ²` is no greater than the old `20 Θ⁸ δ`.
-/

@[expose] public noncomputable section

namespace Euler.PacketPerturbation

open Set Real Euler.PacketGrowth Euler.PacketComparison PDE.Analysis.ODE.Sturm

/-- Both elementary exponential bounds needed for small relative forcing. -/
theorem exp_bounds_of_le_half {x : ℝ} (hx : 0 ≤ x) (hxhalf : x ≤ 1 / 2) :
    exp x ≤ 2 ∧ exp x - 1 ≤ 2 * x := by
  have hp := mul_le_mul_of_nonneg_left (add_one_le_exp (-x)) (exp_pos x).le
  have he : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
  rw [he] at hp
  have hsmall := mul_le_mul_of_nonneg_left hxhalf (exp_pos x).le
  have he2 : exp x ≤ 2 := by nlinarith
  exact ⟨he2, by nlinarith [mul_le_mul_of_nonneg_right he2 hx]⟩

private theorem size_normalForm_eq
    {ε t : ℝ} {W P Y Y₁ : ℝ → ℝ} (hW : 0 < W t) (hP : 0 < P t) :
    size (fun s ↦ amplitude ε Y s / W s) (fun s ↦ momentum ε Y Y₁ s / P s) t =
      normalizedSize (weight ε t) (ε ^ 4 * t ^ 3) (Y t) (Y₁ t) (W t) (P t) := by
  simp only [size, normalizedSize, amplitude_eq, momentum_eq, abs_div,
    abs_of_pos hW, abs_of_pos hP]

/-- Growth and difference estimates before rounding the initial weight to a
power of the horizon. This form also gives the stronger zero-start estimate. -/
theorem scalarODE_perturbed_reference_bounds
    {ε Θ a b δ : ℝ} {U U₁ Y Y₁ Z Z₁ f g : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4) (hΘ : 1 ≤ Θ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Θ) (hδ : 0 ≤ δ)
    (hsmall : 20 * Θ ^ 8 * δ * (b - a) ≤ 1 / 2)
    (hU : ∀ t, 0 ≤ t → HasDerivAt U (U₁ t) t)
    (hfluxU : ∀ t, 0 ≤ t →
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * U₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * U t) t)
    (hU0 : U 0 = 1) (hU₁0 : U₁ 0 = 0)
    (hY : ∀ t ∈ Icc a b, HasDerivAt Y (Y₁ t + f t) t)
    (hfluxY : ∀ t ∈ Icc a b,
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * Y₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * Y t +
          (1 + (ε ^ 2 * t ^ 2) ^ 2) * g t) t)
    (hZ : ∀ t ∈ Icc a b, HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t ∈ Icc a b,
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * Z₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * Z t) t)
    (hforcing : ∀ t ∈ Icc a b, |f t| + |g t| ≤ δ * (|Y t| + |Y₁ t|)) :
    ∀ t ∈ Icc a b,
      (|Y t| + |Y₁ t| ≤ 11 * weight ε a ^ 2 * (U t / U a) * (|Y a| + |Y₁ a|)) ∧
      |Y t - Z t| + |Y₁ t - Z₁ t| ≤
        (11 / 2) * weight ε a ^ 2 * (U t / U a) *
          ((|Y a - Z a| + |Y₁ a - Z₁ a|) + 6 * δ * Θ ^ 3 * (|Y a| + |Y₁ a|)) := by
  obtain ⟨W, P, hW, hP, hbounds⟩ :=
    scalarODE_exists_balanced_reference hε hεsmall hU hfluxU hU0 hU₁0
  let r := fun t ↦ amplitude ε Y t / W t
  let s := fun t ↦ momentum ε Y Y₁ t / P t
  let u := fun t ↦ amplitude ε Z t / W t
  let v := fun t ↦ momentum ε Z Z₁ t / P t
  let α := fun t ↦ rate ε t * P t / W t
  let β := fun t ↦ rate ε t * stiffness ε t * W t / P t
  let F := fun t ↦ weight ε t * f t / W t
  let G := fun t ↦ (ε ^ 4 * t ^ 3 / weight ε t * f t + weight ε t ^ 3 * g t) / P t
  let K : ℝ := (187 / 64) * δ * Θ ^ 2
  have href : Solves (rate ε) (stiffness ε) W P a b :=
    ⟨fun t ht ↦ hW t (ha.trans ht.1), fun t ht ↦ hP t (ha.trans ht.1)⟩
  have hWp : ∀ t ∈ Icc a b, 0 < W t := fun t ht ↦ (hbounds t (ha.trans ht.1)).1
  have hPp : ∀ t ∈ Icc a b, 0 < P t := fun t ht ↦
    (hWp t ht).trans_le (hbounds t (ha.trans ht.1)).2.1
  have hUp := scalarODE_global_positive hU hfluxU hU0 hU₁0.ge
  have hdm : ∀ t ∈ Icc a b, 4 * (ε ^ 4 * t ^ 3) ≤ weight ε t ^ 4 := fun t ht ↦
    (four_mul_le_weight_pow hε hεsmall (ha.trans ht.1)).trans (weight_pow_four ε t).ge
  have hnorm : ∀ t ∈ Icc a b,
      HasDerivAt r (α t * (s t - r t) + F t) t ∧
      HasDerivAt s (β t * (r t - s t) + G t) t := by
    intro t ht
    have hh := forced_normalForm (hY t ht) (hfluxY t ht)
    exact href.forced_ratio_derivatives
      (y := amplitude ε Y) (q := momentum ε Y Y₁)
      (f := fun x ↦ weight ε x * f x)
      (g := fun x ↦ ε ^ 4 * x ^ 3 / weight ε x * f x + weight ε x ^ 3 * g x)
      ht hh.1 hh.2 (hWp t ht).ne' (hPp t ht).ne'
  have hnormZ : ∀ t ∈ Icc a b,
      HasDerivAt u (α t * (v t - u t)) t ∧
      HasDerivAt v (β t * (u t - v t)) t := by
    intro t ht
    have hh := solves_normalForm hZ hfluxZ
    have hh' := href.forced_ratio_derivatives (f := fun _ ↦ 0) (g := fun _ ↦ 0) ht
      (by simpa only [add_zero] using hh.fst t ht)
      (by simpa only [add_zero] using hh.snd t ht) (hWp t ht).ne' (hPp t ht).ne'
    simpa only [zero_div, add_zero] using hh'
  have hα : ∀ t ∈ Icc a b, 0 ≤ α t := fun t ht ↦ by
    dsimp [α]
    exact div_nonneg (mul_nonneg (rate_pos ε t).le (hPp t ht).le) (hWp t ht).le
  have hβ : ∀ t ∈ Icc a b, 0 ≤ β t := fun t ht ↦ by
    dsimp [β]
    exact div_nonneg (mul_nonneg (mul_nonneg (rate_pos ε t).le
      (zero_le_two.trans (two_le_stiffness ε t))) (hWp t ht).le) (hPp t ht).le
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hforce : ∀ t ∈ Icc a b, max |F t| |G t| ≤ K * size r s t := by
    intro t ht
    have ht0 := ha.trans ht.1
    have hbd := hbounds t (ha.trans ht.1)
    have hf := normalizedForcing_le (Y := Y t) (Y₁ := Y₁ t)
      (one_le_weight ε t) (by positivity : 0 ≤ ε ^ 4 * t ^ 3)
      (hdm t ht) hbd.1 hbd.2.1 hbd.2.2.1 hδ (hforcing t ht)
    have hm := weight_sq_le_quadratic hε.le hεsmall hΘ (ha.trans ht.1) (ht.2.trans hb)
    have hcoef : (11 / 4) * δ * weight ε t ^ 2 ≤ K := by
      dsimp [K]
      nlinarith [mul_le_mul_of_nonneg_left hm hδ]
    calc max |F t| |G t|
        ≤ (11 / 4) * δ * weight ε t ^ 2 *
            normalizedSize (weight ε t) (ε ^ 4 * t ^ 3) (Y t) (Y₁ t) (W t) (P t) := hf
      _ ≤ K * normalizedSize (weight ε t) (ε ^ 4 * t ^ 3) (Y t) (Y₁ t) (W t) (P t) :=
        mul_le_mul_of_nonneg_right hcoef (normalizedSize_nonneg hbd.1)
      _ = K * size r s t := by rw [size_normalForm_eq (hWp t ht) (hPp t ht)]
  have hconv (A A₁ : ℝ → ℝ) (t : ℝ) (ht : t ∈ Icc a b) :
      size (fun x ↦ amplitude ε A x / W x) (fun x ↦ momentum ε A A₁ x / P x) t ≤
        weight ε t ^ 2 * (|A t| + |A₁ t|) / U t ∧
      |A t| + |A₁ t| ≤ (11 / 2) * U t *
        size (fun x ↦ amplitude ε A x / W x) (fun x ↦ momentum ε A A₁ x / P x) t := by
    rw [size_normalForm_eq (hWp t ht) (hPp t ht)]
    have ht0 := ha.trans ht.1
    have hbd := hbounds t (ha.trans ht.1)
    have hlo : weight ε t * U t ≤ W t := by
      simpa only [amplitude_eq] using hbd.2.2.2.1
    have hhi : W t ≤ 2 * weight ε t * U t := by
      simpa only [amplitude_eq, mul_assoc] using hbd.2.2.2.2
    exact ⟨normalizedSize_le_relative_state (one_le_weight ε t)
      (by positivity : 0 ≤ ε ^ 4 * t ^ 3) (hdm t ht) hbd.1 hbd.2.1
      (hUp t (ha.trans ht.1)) hlo,
      state_le_relative_normalizedSize (one_le_weight ε t)
        (by positivity : 0 ≤ ε ^ 4 * t ^ 3) (hdm t ht) hbd.1 hbd.2.1 hbd.2.2.1 hhi⟩
  have hdiff : ∀ t, size (fun x ↦ r x - u x) (fun x ↦ s x - v x) t =
      size (fun x ↦ amplitude ε (fun z ↦ Y z - Z z) x / W x)
        (fun x ↦ momentum ε (fun z ↦ Y z - Z z) (fun z ↦ Y₁ z - Z₁ z) x / P x) t := by
    intro t
    dsimp [size, r, s, u, v]
    congr 2
    · rw [amplitude_eq, amplitude_eq, amplitude_eq]
      ring
    · rw [momentum_eq, momentum_eq, momentum_eq]
      ring
  have hgrowth := size_le_exp (fun t ht ↦ (hnorm t ht).1) (fun t ht ↦ (hnorm t ht).2)
    hα hβ hforce
  have hdifference := difference_size_le_exp (fun t ht ↦ (hnorm t ht).1)
    (fun t ht ↦ (hnorm t ht).2) (fun t ht ↦ (hnormZ t ht).1)
    (fun t ht ↦ (hnormZ t ht).2) hα hβ hK hforce
  have hKold : K ≤ 20 * Θ ^ 8 * δ := by
    have hpow := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hΘ (by norm_num : 2 ≤ 8)) hδ
    dsimp [K]
    nlinarith [mul_nonneg hδ (pow_nonneg (zero_le_one.trans hΘ) 8)]
  have hKsmall : K * (b - a) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hKold (sub_nonneg.mpr hab)).trans hsmall
  have hK3 : K ≤ 3 * δ * Θ ^ 2 := by dsimp [K]; nlinarith [mul_nonneg hδ (sq_nonneg Θ)]
  have hinitY := (hconv Y Y₁ a ⟨le_rfl, hab⟩).1
  have hinitE := (hconv (fun x ↦ Y x - Z x) (fun x ↦ Y₁ x - Z₁ x) a ⟨le_rfl, hab⟩).1
  intro t ht
  have hUt := hUp t (ha.trans ht.1)
  have hUa := hUp a ha
  have hKt : 0 ≤ K * (t - a) := mul_nonneg hK (sub_nonneg.mpr ht.1)
  have hKt' : K * (t - a) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hK).trans hKsmall
  have he := exp_bounds_of_le_half hKt hKt'
  have hexp2 := he.1
  have hNa := size_nonneg r s a
  have htime : t - a ≤ Θ := by linarith [ht.2]
  have hKtime : K * (t - a) ≤ 3 * δ * Θ ^ 3 := by
    calc K * (t - a) ≤ (3 * δ * Θ ^ 2) * Θ :=
      mul_le_mul hK3 htime (sub_nonneg.mpr ht.1) (by positivity)
      _ = _ := by ring
  have hincrement : exp (K * (t - a)) - 1 ≤ 6 * δ * Θ ^ 3 := by linarith [he.2]
  constructor
  · calc |Y t| + |Y₁ t| ≤ (11 / 2) * U t * size r s t := (hconv Y Y₁ t ht).2
      _ ≤ (11 / 2) * U t * (exp (K * (t - a)) * size r s a) := by gcongr; exact hgrowth t ht
      _ ≤ (11 / 2) * U t * (2 * (weight ε a ^ 2 * (|Y a| + |Y₁ a|) / U a)) := by
        gcongr
      _ = _ := by ring
  · have hbE := (hconv (fun x ↦ Y x - Z x) (fun x ↦ Y₁ x - Z₁ x) t ht).2
    rw [← hdiff t] at hbE
    have hd := hdifference t ht
    rw [hdiff a] at hd
    calc |Y t - Z t| + |Y₁ t - Z₁ t|
        ≤ (11 / 2) * U t * size (fun x ↦ r x - u x) (fun x ↦ s x - v x) t := hbE
      _ ≤ (11 / 2) * U t *
          (size (fun x ↦ amplitude ε (fun z ↦ Y z - Z z) x / W x)
            (fun x ↦ momentum ε (fun z ↦ Y z - Z z) (fun z ↦ Y₁ z - Z₁ z) x / P x) a +
              (exp (K * (t - a)) - 1) * size r s a) := by gcongr
      _ ≤ (11 / 2) * U t *
          (weight ε a ^ 2 * (|Y a - Z a| + |Y₁ a - Z₁ a|) / U a +
            (6 * δ * Θ ^ 3) * (weight ε a ^ 2 * (|Y a| + |Y₁ a|) / U a)) := by
        gcongr
      _ = _ := by ring

/-- A compact-interval Volterra absorption estimate with an explicit factor
of two and no exponential loss. -/
theorem integral_absorb
    {g : ℝ → ℝ} {a b A K : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (hgn : ∀ t ∈ Icc a b, 0 ≤ g t) (hK : 0 ≤ K)
    (hsmall : K * (b - a) ≤ 1 / 2)
    (hineq : ∀ t ∈ Icc a b, g t ≤ A + K * ∫ s in a..t, g s) :
    ∀ t ∈ Icc a b, g t ≤ 2 * A := by
  have hA : 0 ≤ A := by
    have ha := hineq a ⟨le_rfl, hab⟩
    simpa using (hgn a ⟨le_rfl, hab⟩).trans ha
  have hbound := PDE.Analysis.Evolution.le_mul_exp_of_le_const_add_mul_intervalIntegral
    hg hK hineq
  intro t ht
  -- The smallness budget bounds Grönwall's exponential by the same factor of two.
  have hKt : 0 ≤ K * (t - a) ∧ K * (t - a) ≤ 1 / 2 :=
    ⟨mul_nonneg hK (sub_nonneg.mpr ht.1),
      (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hK).trans hsmall⟩
  have hexp : exp (K * (t - a)) ≤ 2 := by
    generalize K * (t - a) = x at hKt ⊢
    cega [enclose x in [0, 1 / 2]] (exp x)
  exact (hbound t ht).trans (by nlinarith [mul_le_mul_of_nonneg_left hexp hA])

/-- The perturbed scalar propagator has loss `12 Θ²`. A second homogeneous
solution and separate continuity of the forcing are not needed. -/
theorem scalarODE_perturbed_bound_quadratic
    {ε Θ a b δ : ℝ} {U U₁ Y Y₁ f g : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4) (hΘ : 1 ≤ Θ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Θ) (hδ : 0 ≤ δ)
    (hsmall : 20 * Θ ^ 8 * δ * (b - a) ≤ 1 / 2)
    (hU : ∀ t, 0 ≤ t → HasDerivAt U (U₁ t) t)
    (hfluxU : ∀ t, 0 ≤ t →
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * U₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * U t) t)
    (hU0 : U 0 = 1) (hU₁0 : U₁ 0 = 0)
    (hY : ∀ t ∈ Icc a b, HasDerivAt Y (Y₁ t + f t) t)
    (hfluxY : ∀ t ∈ Icc a b,
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * Y₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * Y t +
          (1 + (ε ^ 2 * t ^ 2) ^ 2) * g t) t)
    (hforcing : ∀ t ∈ Icc a b, |f t| + |g t| ≤ δ * (|Y t| + |Y₁ t|)) :
    ∀ t ∈ Icc a b,
      |Y t| + |Y₁ t| ≤ 12 * Θ ^ 2 * (U t / U a) * (|Y a| + |Y₁ a|) := by
  have hbase := scalarODE_perturbed_reference_bounds
    (Z := fun _ ↦ 0) (Z₁ := fun _ ↦ 0)
    hε hεsmall hΘ ha hab hb hδ hsmall hU hfluxU hU0 hU₁0 hY hfluxY
    (fun t _ ↦ hasDerivAt_const t 0)
    (fun t _ ↦ by simpa using hasDerivAt_const t (0 : ℝ)) hforcing
  have hm := weight_sq_le_quadratic hε.le hεsmall hΘ ha (hab.trans hb)
  have hcoef : 11 * weight ε a ^ 2 ≤ 12 * Θ ^ 2 := by nlinarith [sq_nonneg Θ]
  have hUp := scalarODE_global_positive hU hfluxU hU0 hU₁0.ge
  intro t ht
  have hUa := hUp a ha
  have hUt := hUp t (ha.trans ht.1)
  exact (hbase t ht).1.trans (by gcongr)

/-- Difference from an ideal solution with forcing loss `36 δ Θ⁵`.
The original interval-dependent smallness condition is sufficient. -/
theorem scalarODE_perturbed_difference_bound_quadratic
    {ε Θ a b δ : ℝ} {U U₁ Y Y₁ Z Z₁ f g : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4) (hΘ : 1 ≤ Θ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Θ) (hδ : 0 ≤ δ)
    (hsmall : 20 * Θ ^ 8 * δ * (b - a) ≤ 1 / 2)
    (hU : ∀ t, 0 ≤ t → HasDerivAt U (U₁ t) t)
    (hfluxU : ∀ t, 0 ≤ t →
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * U₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * U t) t)
    (hU0 : U 0 = 1) (hU₁0 : U₁ 0 = 0)
    (hY : ∀ t ∈ Icc a b, HasDerivAt Y (Y₁ t + f t) t)
    (hfluxY : ∀ t ∈ Icc a b,
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * Y₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * Y t +
          (1 + (ε ^ 2 * t ^ 2) ^ 2) * g t) t)
    (hZ : ∀ t ∈ Icc a b, HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t ∈ Icc a b,
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * Z₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * Z t) t)
    (hforcing : ∀ t ∈ Icc a b, |f t| + |g t| ≤ δ * (|Y t| + |Y₁ t|)) :
    ∀ t ∈ Icc a b,
      |Y t - Z t| + |Y₁ t - Z₁ t| ≤
        6 * Θ ^ 2 * (U t / U a) * (|Y a - Z a| + |Y₁ a - Z₁ a|) +
          36 * δ * Θ ^ 5 * (U t / U a) * (|Y a| + |Y₁ a|) := by
  have hbase := scalarODE_perturbed_reference_bounds hε hεsmall hΘ ha hab hb hδ hsmall
    hU hfluxU hU0 hU₁0 hY hfluxY hZ hfluxZ hforcing
  have hm := weight_sq_le_quadratic hε.le hεsmall hΘ ha (hab.trans hb)
  have hcoef : (11 / 2) * weight ε a ^ 2 ≤ 6 * Θ ^ 2 := by nlinarith [sq_nonneg Θ]
  have hUp := scalarODE_global_positive hU hfluxU hU0 hU₁0.ge
  intro t ht
  have hUa := hUp a ha
  have hUt := hUp t (ha.trans ht.1)
  calc |Y t - Z t| + |Y₁ t - Z₁ t| ≤ _ := (hbase t ht).2
    _ ≤ 6 * Θ ^ 2 * (U t / U a) *
        ((|Y a - Z a| + |Y₁ a - Z₁ a|) + 6 * δ * Θ ^ 3 * (|Y a| + |Y₁ a|)) := by
      gcongr
    _ = _ := by ring

/-- Starting at zero removes the initial-weight loss: the forcing error is
`33 δ Θ³`. This form is available for neighboring-packet comparisons. -/
theorem scalarODE_perturbed_difference_bound_zero
    {ε Θ b δ : ℝ} {U U₁ Y Y₁ Z Z₁ f g : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4) (hΘ : 1 ≤ Θ)
    (hb0 : 0 ≤ b) (hb : b ≤ Θ) (hδ : 0 ≤ δ)
    (hsmall : 20 * Θ ^ 8 * δ * b ≤ 1 / 2)
    (hU : ∀ t, 0 ≤ t → HasDerivAt U (U₁ t) t)
    (hfluxU : ∀ t, 0 ≤ t →
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * U₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * U t) t)
    (hU0 : U 0 = 1) (hU₁0 : U₁ 0 = 0)
    (hY : ∀ t ∈ Icc 0 b, HasDerivAt Y (Y₁ t + f t) t)
    (hfluxY : ∀ t ∈ Icc 0 b,
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * Y₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * Y t +
          (1 + (ε ^ 2 * t ^ 2) ^ 2) * g t) t)
    (hZ : ∀ t ∈ Icc 0 b, HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t ∈ Icc 0 b,
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * Z₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * Z t) t)
    (hforcing : ∀ t ∈ Icc 0 b, |f t| + |g t| ≤ δ * (|Y t| + |Y₁ t|)) :
    ∀ t ∈ Icc 0 b,
      |Y t - Z t| + |Y₁ t - Z₁ t| ≤
        U t * (6 * (|Y 0 - Z 0| + |Y₁ 0 - Z₁ 0|) +
          33 * δ * Θ ^ 3 * (|Y 0| + |Y₁ 0|)) := by
  have hbase := scalarODE_perturbed_reference_bounds hε hεsmall hΘ
    (a := 0) le_rfl hb0 hb hδ (by simpa only [sub_zero] using hsmall)
    hU hfluxU hU0 hU₁0 hY hfluxY hZ hfluxZ hforcing
  have hUp := scalarODE_global_positive hU hfluxU hU0 hU₁0.ge
  intro t ht
  have hh := (hbase t ht).2
  simp only [weight_zero, one_pow, hU0, div_one, mul_one] at hh
  have hUt := hUp t ht.1
  have hE : 0 ≤ |Y 0 - Z 0| + |Y₁ 0 - Z₁ 0| := by positivity
  nlinarith [mul_nonneg hUt.le hE]

/-- The original power-eight interface, retained as a corollary of the
quadratic bound. Its second-solution and forcing-continuity arguments are kept
for source compatibility. -/
theorem scalarODE_perturbed_bound
    {ε Θ a b δ : ℝ} {U U₁ V V₁ Y Y₁ f g : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4) (hΘ : 1 ≤ Θ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Θ) (hδ : 0 ≤ δ)
    (hsmall : 20 * Θ ^ 8 * δ * (b - a) ≤ 1 / 2)
    (hU : ∀ t, 0 ≤ t → HasDerivAt U (U₁ t) t)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V (V₁ t) t)
    (hfluxU : ∀ t, 0 ≤ t →
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * U₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * U t) t)
    (hfluxV : ∀ t, 0 ≤ t →
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * V₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * V t) t)
    (hU0 : U 0 = 1) (hU₁0 : U₁ 0 = 0) (hV₁0 : V₁ 0 = 1)
    (hY : ∀ t ∈ Icc a b, HasDerivAt Y (Y₁ t + f t) t)
    (hfluxY : ∀ t ∈ Icc a b,
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * Y₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * Y t + (1 + (ε ^ 2 * t ^ 2) ^ 2) * g t) t)
    (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b))
    (hforcing : ∀ t ∈ Icc a b, |f t| + |g t| ≤ δ * (|Y t| + |Y₁ t|)) :
    ∀ t ∈ Icc a b,
      |Y t| + |Y₁ t| ≤ 40 * Θ ^ 8 * (U t / U a) * (|Y a| + |Y₁ a|) := by
  have _ := hV
  have _ := hfluxV
  have _ := hV₁0
  have _ := hfc
  have _ := hgc
  have hbase := scalarODE_perturbed_bound_quadratic hε hεsmall hΘ ha hab hb hδ hsmall
    hU hfluxU hU0 hU₁0 hY hfluxY hforcing
  have hpow : Θ ^ 2 ≤ Θ ^ 8 := pow_le_pow_right₀ hΘ (by norm_num)
  have hcoef : 12 * Θ ^ 2 ≤ 40 * Θ ^ 8 := by nlinarith [sq_nonneg Θ]
  have hUp := scalarODE_global_positive hU hfluxU hU0 hU₁0.ge
  intro t ht
  have hUa := hUp a ha
  have hUt := hUp t (ha.trans ht.1)
  exact (hbase t ht).trans (by gcongr)

/-- The original difference estimate remains available with its exact
hypotheses and constants, now as a corollary of the stronger fifth-power bound. -/
theorem scalarODE_perturbed_difference_bound
    {ε Θ a b δ : ℝ} {U U₁ V V₁ Y Y₁ Z Z₁ f g : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4) (hΘ : 1 ≤ Θ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Θ) (hδ : 0 ≤ δ)
    (hsmall : 20 * Θ ^ 8 * δ * (b - a) ≤ 1 / 2)
    (hU : ∀ t, 0 ≤ t → HasDerivAt U (U₁ t) t)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V (V₁ t) t)
    (hfluxU : ∀ t, 0 ≤ t →
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * U₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * U t) t)
    (hfluxV : ∀ t, 0 ≤ t →
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * V₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * V t) t)
    (hU0 : U 0 = 1) (hU₁0 : U₁ 0 = 0) (hV₁0 : V₁ 0 = 1)
    (hY : ∀ t ∈ Icc a b, HasDerivAt Y (Y₁ t + f t) t)
    (hfluxY : ∀ t ∈ Icc a b,
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * Y₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * Y t + (1 + (ε ^ 2 * t ^ 2) ^ 2) * g t) t)
    (hZ : ∀ t ∈ Icc a b, HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t ∈ Icc a b,
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * Z₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * Z t) t)
    (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b))
    (hforcing : ∀ t ∈ Icc a b, |f t| + |g t| ≤ δ * (|Y t| + |Y₁ t|)) :
    ∀ t ∈ Icc a b,
      |Y t - Z t| + |Y₁ t - Z₁ t| ≤
        20 * Θ ^ 8 * (U t / U a) * (|Y a - Z a| + |Y₁ a - Z₁ a|) +
          800 * δ * Θ ^ 17 * (U t / U a) * (|Y a| + |Y₁ a|) := by
  have _ := hV
  have _ := hfluxV
  have _ := hV₁0
  have _ := hfc
  have _ := hgc
  have hbase := scalarODE_perturbed_difference_bound_quadratic hε hεsmall hΘ
    ha hab hb hδ hsmall hU hfluxU hU0 hU₁0 hY hfluxY hZ hfluxZ hforcing
  have hpow₂ : Θ ^ 2 ≤ Θ ^ 8 := pow_le_pow_right₀ hΘ (by norm_num)
  have hpow₅ : Θ ^ 5 ≤ Θ ^ 17 := pow_le_pow_right₀ hΘ (by norm_num)
  have hc₁ : 6 * Θ ^ 2 ≤ 20 * Θ ^ 8 := by nlinarith [sq_nonneg Θ]
  have hc₂ : 36 * δ * Θ ^ 5 ≤ 800 * δ * Θ ^ 17 := by
    nlinarith [mul_le_mul_of_nonneg_left hpow₅ hδ,
      mul_nonneg hδ (pow_nonneg (zero_le_one.trans hΘ) 17)]
  have hUp := scalarODE_global_positive hU hfluxU hU0 hU₁0.ge
  intro t ht
  have hUa := hUp a ha
  have hUt := hUp t (ha.trans ht.1)
  exact (hbase t ht).trans (by gcongr)

end Euler.PacketPerturbation
