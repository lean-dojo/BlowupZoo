/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Amplification.Growth.NormalForm
import Euler.Analysis.Calculus.DominantDiagonal

/-!
# A forced solution relative to the growing solution

This is the perturbation estimate of §4.5 of the Euler paper for the scalar equation (4.21), the
scalar form of (4.28). Write (4.21) as a system for a pair, `Y' = Y₁`,
`((1 + ε⁴t⁴) Y₁)' = 2 (1 - ε⁴t²) Y`. Let `(U, U₁)` solve it on `t ≥ 0` with `U(0) = 1` and
`U₁(0) ≥ 0`, let `(Z, Z₁)` solve it on `[a, b] ⊆ [0, Θ]`, and let `(Y, Y₁)` solve the forced system
`Y' = Y₁ + f`, `((1 + ε⁴t⁴) Y₁)' = 2 (1 - ε⁴t²) Y + (1 + ε⁴t⁴) g` on `[a, b]` with
`|f| + |g| ≤ δ (|Y| + |Y₁|)`. If `3 δ Θ² (b - a) ≤ 1/2`, then for `t ∈ [a, b]`

`S(Y - Z)(t) ≤ 7 m(a)² (U(t)/U(a)) (S(Y - Z)(a) + 6 δ Θ² (t - a) S(Y)(a))`, `S(A) = |A| + |A₁|`,

with `m(a)² = √(1 + ε⁴a⁴) ≤ (17/16) Θ²` (`scalarODE_perturbed_sub_le`). For `Z = 0` this bounds
`S(Y)(t)` by `14 m(a)² (U(t)/U(a)) S(Y)(a)`, and for `δ = 0` it is the relative propagator of
(4.21).

## How it works

In the normal form of `Euler.PacketGrowth` the forced equation is `w' = ρ p + F`,
`p' = ρ κ w + G` with `κ ≤ h²`, `h = √(2 + ε²/2)`. Divide by the explicit pair
`(exp (h θ), h exp (h θ))`, which solves the system with `κ` replaced by `h²`: the quotients
`r = w / exp (h θ)` and `s = p / (h exp (h θ))` satisfy

`r' = h ρ s - h ρ r + F / exp (h θ)`, `s' = (ρ κ / h) r - h ρ s + G / (h exp (h θ))`,

a system with a dominant diagonal. Its maximum norm grows only through the forcing
(`PDE.Analysis.ODE.maxNorm_le_gronwallBound`), and the forcing is at most `(11/4) δ m²` times the
maximum norm. The factor `exp (h θ)` is compared with `U` by `Euler.PacketGrowth.exp_clock_le`. No
second solution of (4.21), no variation of constants and no continuity of the forcing is used.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 4.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 4 and 5.3.
-/

public section

noncomputable section

namespace Euler.PacketPerturbation

open Set Real Euler.PacketGrowth PDE.Analysis.ODE

/-- The normal-form amplitude of `A` divided by `exp (h θ)`, `h = √(2 + ε²/2)`. -/
private def rel (ε : ℝ) (A : ℝ → ℝ) (t : ℝ) : ℝ :=
  amplitude ε A t / exp (upperRate ε * clock ε t)

/-- The normal-form momentum of `(A, A₁)` divided by `h exp (h θ)`, `h = √(2 + ε²/2)`. -/
private def rel₁ (ε : ℝ) (A A₁ : ℝ → ℝ) (t : ℝ) : ℝ :=
  momentum ε A A₁ t / upperRate ε / exp (upperRate ε * clock ε t)

/-- `1 ≤ √(2 + ε²/2)`. -/
private theorem one_le_upperRate (ε : ℝ) : 1 ≤ upperRate ε :=
  (one_le_sqrt.mpr one_le_two).trans (sqrt_two_le_upperRate ε)

/-- The quotients `rel` and `rel₁` of a forced solution solve a system with a dominant
diagonal, forced by the quotients of the forcing. -/
private theorem hasDerivAt_rel {ε t φ γ : ℝ} {A A₁ : ℝ → ℝ}
    (hA : HasDerivAt A (A₁ t + φ) t)
    (hflux : HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * A₁ s)
      (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * A t + (1 + (ε ^ 2 * t ^ 2) ^ 2) * γ) t) :
    HasDerivAt (rel ε A) (upperRate ε * rate ε t * rel₁ ε A A₁ t -
        upperRate ε * rate ε t * rel ε A t +
        weight ε t * φ / exp (upperRate ε * clock ε t)) t ∧
      HasDerivAt (rel₁ ε A A₁) (rate ε t * stiffness ε t / upperRate ε * rel ε A t -
        upperRate ε * rate ε t * rel₁ ε A A₁ t +
        (weight ε t ^ 4 * γ + ε ^ 4 * t ^ 3 * φ) / weight ε t / upperRate ε /
          exp (upperRate ε * clock ε t)) t := by
  have hh := (zero_lt_one.trans_le (one_le_upperRate ε)).ne'
  have hm := (weight_pos ε t).ne'
  have hE : HasDerivAt (fun s ↦ exp (upperRate ε * clock ε s))
      (exp (upperRate ε * clock ε t) * (upperRate ε * rate ε t)) t :=
    ((hasDerivAt_clock ε t).const_mul _).exp
  obtain ⟨h₁, h₂⟩ := forced_normalForm hA hflux
  constructor
  · refine (h₁.div hE (exp_pos _).ne').congr_deriv ?_
    simp only [rel, rel₁]
    field_simp
    ring
  · refine ((h₂.div_const _).div hE (exp_pos _).ne').congr_deriv ?_
    simp only [rel, rel₁]
    field_simp
    ring

/-- The maximum norm of the pair `(m A / E, (m⁴ A₁ + d A) / m / h / E)` against `|A| + |A₁|`, for
`m ≥ 1`, `0 ≤ 4d ≤ m⁴`, `1 ≤ h ≤ 3/2` and `E > 0`. -/
private theorem max_rel_bounds {m d h E A A₁ : ℝ} (hm : 1 ≤ m) (hd : 0 ≤ d)
    (hdm : 4 * d ≤ m ^ 4) (hh : 1 ≤ h) (hh' : h ≤ 3 / 2) (hE : 0 < E) :
    max |m * A / E| |(m ^ 4 * A₁ + d * A) / m / h / E| ≤ m ^ 3 * (|A| + |A₁|) / E ∧
      |A| + |A₁| ≤ 11 / 4 * (E / m) * max |m * A / E| |(m ^ 4 * A₁ + d * A) / m / h / E| := by
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  have hh0 : 0 < h := zero_lt_one.trans_le hh
  have hm3 : m ≤ m ^ 3 := by nlinarith [sq_nonneg (m - 1)]
  have hm4 : 0 < m ^ 4 := pow_pos hm0 4
  have hA := abs_nonneg A
  have hA₁ := abs_nonneg A₁
  have hnum : |m ^ 4 * A₁ + d * A| ≤ m ^ 4 * |A₁| + d * |A| := by
    have h := abs_add_le (m ^ 4 * A₁) (d * A)
    rwa [abs_mul, abs_mul, abs_of_pos hm4, abs_of_nonneg hd] at h
  have h₁ : |m * A / E| = m * |A| / E := by
    rw [abs_div, abs_mul, abs_of_pos hm0, abs_of_pos hE]
  have h₂ : |(m ^ 4 * A₁ + d * A) / m / h / E| = |m ^ 4 * A₁ + d * A| / m / h / E := by
    rw [abs_div, abs_div, abs_div, abs_of_pos hE, abs_of_pos hh0, abs_of_pos hm0]
  rw [h₁, h₂, max_div_div_right hE.le]
  constructor
  · refine div_le_div_of_nonneg_right (max_le ?_ ?_) hE.le
    · nlinarith [mul_le_mul_of_nonneg_right hm3 hA, mul_nonneg (pow_pos hm0 3).le hA₁]
    · rw [div_le_iff₀ hh0, div_le_iff₀ hm0]
      nlinarith [mul_le_mul_of_nonneg_right hdm hA, mul_nonneg hm4.le (add_nonneg hA hA₁),
        mul_nonneg (sub_nonneg.mpr hh) (mul_nonneg hm4.le (add_nonneg hA hA₁))]
  · obtain ⟨X, hX⟩ : ∃ X, X = max (m * |A|) (|m ^ 4 * A₁ + d * A| / m / h) := ⟨_, rfl⟩
    rw [← hX]
    have hXA : m * |A| ≤ X := hX ▸ le_max_left _ _
    have hXq : |m ^ 4 * A₁ + d * A| ≤ X * h * m :=
      (div_le_iff₀ hm0).mp ((div_le_iff₀ hh0).mp (hX ▸ le_max_right _ _))
    have hX0 : 0 ≤ X := (mul_nonneg hm0.le hA).trans hXA
    have hsub : m ^ 4 * |A₁| ≤ |m ^ 4 * A₁ + d * A| + d * |A| := by
      have h := abs_sub (m ^ 4 * A₁ + d * A) (d * A)
      rwa [add_sub_cancel_right, abs_mul, abs_mul, abs_of_pos hm4, abs_of_nonneg hd] at h
    have hA₁' : m * |A₁| ≤ 7 / 4 * X := by
      refine le_of_mul_le_mul_left ?_ (pow_pos hm0 3)
      nlinarith [mul_le_mul_of_nonneg_left hh' (mul_nonneg hX0 hm0.le),
        mul_le_mul_of_nonneg_right hdm hA, mul_le_mul_of_nonneg_left hXA (pow_pos hm0 3).le,
        mul_le_mul_of_nonneg_right hm3 hX0]
    rw [show 11 / 4 * (E / m) * (X / E) = 11 / 4 * X / m by field_simp, le_div_iff₀ hm0]
    linarith

/-- **A forced solution of (4.21) relative to the growing solution**, the scalar form of (4.28).
Let `0 < ε ≤ 1/4` and `[a, b] ⊆ [0, Θ]`. Let `U` solve (4.21) on `t ≥ 0` with `U(0) = 1` and
`U'(0) ≥ 0`. On `[a, b]` let `Y' = Y₁ + f` and `((1 + ε⁴t⁴) Y₁)' = 2 (1 - ε⁴t²) Y + (1 + ε⁴t⁴) g`
with `|f| + |g| ≤ δ (|Y| + |Y₁|)`, and let `Z' = Z₁` and `((1 + ε⁴t⁴) Z₁)' = 2 (1 - ε⁴t²) Z`. If
`3 δ Θ² (b - a) ≤ 1/2`, then for every `t ∈ [a, b]` the difference `|Y - Z| + |Y₁ - Z₁|` at `t` is
at most `7 √(1 + ε⁴a⁴) U(t)/U(a)` times the sum of its value at `a` and
`6 δ Θ² (t - a) (|Y a| + |Y₁ a|)`. For `Z = 0` this bounds `|Y t| + |Y₁ t|` by
`14 √(1 + ε⁴a⁴) (U(t)/U(a)) (|Y a| + |Y₁ a|)`. No continuity of `f` and `g` is assumed. -/
theorem scalarODE_perturbed_sub_le
    {ε Θ a b δ : ℝ} {U U₁ Y Y₁ Z Z₁ f g : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4) (hΘ : 1 ≤ Θ)
    (ha : 0 ≤ a) (hb : b ≤ Θ) (hδ : 0 ≤ δ)
    (hsmall : 3 * δ * Θ ^ 2 * (b - a) ≤ 1 / 2)
    (hU : ∀ t, 0 ≤ t → HasDerivAt U (U₁ t) t)
    (hfluxU : ∀ t, 0 ≤ t → HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * U₁ s)
      (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * U t) t)
    (hU0 : U 0 = 1) (hU₁0 : 0 ≤ U₁ 0)
    (hY : ∀ t ∈ Icc a b, HasDerivAt Y (Y₁ t + f t) t)
    (hfluxY : ∀ t ∈ Icc a b, HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * Y₁ s)
      (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * Y t + (1 + (ε ^ 2 * t ^ 2) ^ 2) * g t) t)
    (hZ : ∀ t ∈ Icc a b, HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t ∈ Icc a b, HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * Z₁ s)
      (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * Z t) t)
    (hforcing : ∀ t ∈ Icc a b, |f t| + |g t| ≤ δ * (|Y t| + |Y₁ t|)) :
    ∀ t ∈ Icc a b, |Y t - Z t| + |Y₁ t - Z₁ t| ≤ 7 * weight ε a ^ 2 * (U t / U a) *
      (|Y a - Z a| + |Y₁ a - Z₁ a| + 6 * δ * Θ ^ 2 * (t - a) * (|Y a| + |Y₁ a|)) := by
  have hh₁ := one_le_upperRate ε
  have hh₀ := zero_lt_one.trans_le hh₁
  have hbounds (A A₁ : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
      maxNorm (rel ε A) (rel₁ ε A A₁) t ≤
          weight ε t ^ 3 * (|A t| + |A₁ t|) / exp (upperRate ε * clock ε t) ∧
        |A t| + |A₁ t| ≤ 11 / 4 * (exp (upperRate ε * clock ε t) / weight ε t) *
          maxNorm (rel ε A) (rel₁ ε A A₁) t := by
    simp only [maxNorm, rel, rel₁, amplitude_eq, momentum_eq]
    exact max_rel_bounds (one_le_weight ε t) (by positivity)
      ((four_mul_le_weight_pow hε hεsmall ht).trans (weight_pow_four ε t).ge) hh₁
      (upperRate_le (by nlinarith)) (exp_pos _)
  -- The two normalized systems: `Y`, and `Y - Z` with the forcing of `Y`.
  have hsysY := fun t (ht : t ∈ Icc a b) ↦ hasDerivAt_rel (hY t ht) (hfluxY t ht)
  have hsysD := fun t (ht : t ∈ Icc a b) ↦ hasDerivAt_rel (A := fun s ↦ Y s - Z s)
    (A₁ := fun s ↦ Y₁ s - Z₁ s) (φ := f t) (γ := g t)
    (((hY t ht).sub (hZ t ht)).congr_deriv (by ring))
    (((hfluxY t ht).sub (hfluxZ t ht)).congr_deriv (by ring) |>.congr_of_eventuallyEq
      (.of_forall fun s ↦ by simp only [Pi.sub_apply]; ring))
  have hdiag : ∀ t ∈ Icc a b, |upperRate ε * rate ε t| ≤ upperRate ε * rate ε t :=
    fun t _ ↦ (abs_of_nonneg (mul_nonneg hh₀.le (rate_pos ε t).le)).le
  have hdiag' : ∀ t ∈ Icc a b,
      |rate ε t * stiffness ε t / upperRate ε| ≤ upperRate ε * rate ε t := fun t _ ↦ by
    have hκ := zero_le_two.trans (two_le_stiffness ε t)
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (rate_pos ε t).le hκ) hh₀.le), div_le_iff₀ hh₀]
    nlinarith [mul_le_mul_of_nonneg_left (stiffness_mem ε t).2 (rate_pos ε t).le]
  -- The forcing is at most `3 δ Θ²` times the maximum norm of `Y`.
  have hforce : ∀ t ∈ Icc a b,
      max |weight ε t * f t / exp (upperRate ε * clock ε t)|
        |(weight ε t ^ 4 * g t + ε ^ 4 * t ^ 3 * f t) / weight ε t / upperRate ε /
          exp (upperRate ε * clock ε t)| ≤
        3 * δ * Θ ^ 2 * maxNorm (rel ε Y) (rel₁ ε Y Y₁) t := by
    intro t ht
    have ht0 := ha.trans ht.1
    have hm := weight_pos ε t
    have hN : 0 ≤ maxNorm (rel ε Y) (rel₁ ε Y Y₁) t := (abs_nonneg _).trans (le_max_left _ _)
    calc _ ≤ weight ε t ^ 3 * (|f t| + |g t|) / exp (upperRate ε * clock ε t) :=
          (max_rel_bounds (one_le_weight ε t) (by positivity)
            ((four_mul_le_weight_pow hε hεsmall ht0).trans (weight_pow_four ε t).ge) hh₁
            (upperRate_le (by nlinarith)) (exp_pos _)).1
      _ ≤ weight ε t ^ 3 * (δ * (11 / 4 * (exp (upperRate ε * clock ε t) / weight ε t) *
            maxNorm (rel ε Y) (rel₁ ε Y Y₁) t)) / exp (upperRate ε * clock ε t) := by
          gcongr
          exact (hforcing t ht).trans (mul_le_mul_of_nonneg_left (hbounds Y Y₁ ht0).2 hδ)
      _ = 11 / 4 * δ * weight ε t ^ 2 * maxNorm (rel ε Y) (rel₁ ε Y Y₁) t := by
          field_simp
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hN
          nlinarith [mul_le_mul_of_nonneg_left
            (weight_sq_le hε.le hεsmall hΘ ht0 (ht.2.trans hb)) hδ, mul_nonneg hδ (sq_nonneg Θ)]
  intro t ht
  obtain ⟨NY, hNY⟩ : ∃ N, N = maxNorm (rel ε Y) (rel₁ ε Y Y₁) a := ⟨_, rfl⟩
  have hNY0 : 0 ≤ NY := hNY ▸ (abs_nonneg _).trans (le_max_left _ _)
  have hK : 0 ≤ 3 * δ * Θ ^ 2 := by positivity
  -- The maximum norm of `Y` at most doubles.
  have hgrow : ∀ τ ∈ Icc a b, maxNorm (rel ε Y) (rel₁ ε Y Y₁) τ ≤ 2 * NY := by
    intro τ hτ
    have h := maxNorm_le_gronwallBound (ε := 0) (fun s hs ↦ (hsysY s hs).1)
      (fun s hs ↦ (hsysY s hs).2) hdiag hdiag' hNY.ge
      (fun s hs ↦ by simpa only [add_zero] using hforce s hs) τ hτ
    rw [gronwallBound_ε0] at h
    have hx : 3 * δ * Θ ^ 2 * (τ - a) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hτ.2 a) hK).trans hsmall
    have hexp : exp (3 * δ * Θ ^ 2 * (τ - a)) ≤ 2 := by
      have h1 := add_one_le_exp (-(3 * δ * Θ ^ 2 * (τ - a)))
      have h2 : exp (3 * δ * Θ ^ 2 * (τ - a)) * exp (-(3 * δ * Θ ^ 2 * (τ - a))) = 1 := by
        rw [← exp_add, add_neg_cancel, exp_zero]
      nlinarith [mul_nonneg (exp_pos (3 * δ * Θ ^ 2 * (τ - a))).le
        (show (0 : ℝ) ≤ exp (-(3 * δ * Θ ^ 2 * (τ - a))) - 1 / 2 by linarith)]
    exact h.trans (by nlinarith)
  -- The maximum norm of `Y - Z` grows at most linearly.
  have hdiff := maxNorm_le_gronwallBound (K := 0) (ε := 3 * δ * Θ ^ 2 * (2 * NY))
    (fun s hs ↦ (hsysD s hs).1) (fun s hs ↦ (hsysD s hs).2) hdiag hdiag' le_rfl
    (fun s hs ↦ by
      rw [zero_mul, zero_add]
      exact (hforce s hs).trans (mul_le_mul_of_nonneg_left (hgrow s hs) hK)) t ht
  rw [gronwallBound_K0] at hdiff
  -- Back to `Y - Z`, with `exp (h θ)` compared to `U`.
  have hUa := scalarODE_global_positive hU hfluxU hU0 hU₁0 a ha
  have hma := weight_pos ε a
  have hmt := weight_pos ε t
  have hexp := exp_clock_le hU hfluxU hU0 hU₁0 hε hεsmall ha ht.1
  rw [mul_sub, exp_sub, amplitude_eq, amplitude_eq] at hexp
  have hD := hbounds (fun s ↦ Y s - Z s) (fun s ↦ Y₁ s - Z₁ s) (ha.trans ht.1)
  have hDa := (hbounds (fun s ↦ Y s - Z s) (fun s ↦ Y₁ s - Z₁ s) ha).1
  have hYa := (hbounds Y Y₁ ha).1
  rw [← hNY] at hYa
  obtain ⟨Ea, hEa⟩ : ∃ E, E = exp (upperRate ε * clock ε a) := ⟨_, rfl⟩
  obtain ⟨Et, hEt⟩ : ∃ E, E = exp (upperRate ε * clock ε t) := ⟨_, rfl⟩
  rw [← hEa, ← hEt] at hexp
  rw [← hEt] at hD
  rw [← hEa] at hDa hYa
  have hEa0 : 0 < Ea := hEa ▸ exp_pos _
  have hEt0 : 0 < Et := hEt ▸ exp_pos _
  -- `Et / m(t) ≤ (32/13) (U(t) / (m(a) U(a))) Ea`
  have hratio : Et / weight ε t ≤ 32 / 13 * (U t / (weight ε a * U a)) * Ea := by
    rw [div_le_iff₀ hmt]
    have h := (div_le_iff₀ hEa0).mp hexp
    calc Et ≤ 32 / 13 * (weight ε t * U t / (weight ε a * U a)) * Ea := h
      _ = _ := by ring
  have hS : 0 ≤ |Y a - Z a| + |Y₁ a - Z₁ a| := by positivity
  have hS' : 0 ≤ |Y a| + |Y₁ a| := by positivity
  have hta : 0 ≤ t - a := sub_nonneg.mpr ht.1
  have hUt := scalarODE_global_positive hU hfluxU hU0 hU₁0 t (ha.trans ht.1)
  -- the maximum norm of `Y - Z` at `t`, in terms of the data at `a`
  have hN : maxNorm (rel ε fun s ↦ Y s - Z s) (rel₁ ε (fun s ↦ Y s - Z s) fun s ↦ Y₁ s - Z₁ s) t ≤
      weight ε a ^ 3 * (|Y a - Z a| + |Y₁ a - Z₁ a| +
        6 * δ * Θ ^ 2 * (t - a) * (|Y a| + |Y₁ a|)) / Ea := by
    refine hdiff.trans ?_
    have h1 : 3 * δ * Θ ^ 2 * (2 * NY) * (t - a) ≤
        6 * δ * Θ ^ 2 * (t - a) * (weight ε a ^ 3 * (|Y a| + |Y₁ a|) / Ea) := by
      have := mul_le_mul_of_nonneg_left hYa (mul_nonneg (mul_nonneg hK hta) zero_le_two)
      linarith
    calc _ ≤ weight ε a ^ 3 * (|Y a - Z a| + |Y₁ a - Z₁ a|) / Ea +
          6 * δ * Θ ^ 2 * (t - a) * (weight ε a ^ 3 * (|Y a| + |Y₁ a|) / Ea) := add_le_add hDa h1
      _ = _ := by ring
  have hpos : 0 ≤ U t / (weight ε a * U a) := by positivity
  calc |Y t - Z t| + |Y₁ t - Z₁ t|
      ≤ 11 / 4 * (Et / weight ε t) * maxNorm (rel ε fun s ↦ Y s - Z s)
          (rel₁ ε (fun s ↦ Y s - Z s) fun s ↦ Y₁ s - Z₁ s) t := hD.2
    _ ≤ 11 / 4 * (32 / 13 * (U t / (weight ε a * U a)) * Ea) *
          (weight ε a ^ 3 * (|Y a - Z a| + |Y₁ a - Z₁ a| +
            6 * δ * Θ ^ 2 * (t - a) * (|Y a| + |Y₁ a|)) / Ea) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hratio (by norm_num)) hN
          ((abs_nonneg _).trans (le_max_left _ _)) (by positivity)
    _ = 88 / 13 * (weight ε a ^ 2 * (U t / U a) * (|Y a - Z a| + |Y₁ a - Z₁ a| +
          6 * δ * Θ ^ 2 * (t - a) * (|Y a| + |Y₁ a|))) := by
        field_simp
        ring
    _ ≤ 7 * (weight ε a ^ 2 * (U t / U a) * (|Y a - Z a| + |Y₁ a - Z₁ a| +
          6 * δ * Θ ^ 2 * (t - a) * (|Y a| + |Y₁ a|))) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

end Euler.PacketPerturbation
