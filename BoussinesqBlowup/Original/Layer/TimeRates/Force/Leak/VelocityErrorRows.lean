/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Original.Analysis.DiffToolkit
import BoussinesqBlowup.Original.Layer.Iteration.ExactEquation

public import BoussinesqBlowup.Original.Layer.TimeRates.Force.Corrector
import CAS.CEGA

/-!
# Time rows of the velocity error

Bounds the time derivatives of the ingredients of the leak terms of the good force of a piece:
advections `u · ∇g` (`time_rates_force_good_leak_aux_advect_rows`), the remainder of the local
velocity expansion (`time_rates_force_good_leak_aux_Hrows`) and the velocity error of a
presentation written as a Biot–Savart velocity (`time_rates_force_good_leak_aux_Drows`). One leak
term `u · ∇g` then has time rows from those of `u` and `g`
(`time_rates_force_good_leak_aux_term`), with the power counting
`time_rates_force_good_leak_aux_Npow` and the domination of the envelope sizes by one geometric
row (`time_rates_force_good_leak_aux_Adom`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup
namespace Layer

open PDE

/-- A function that vanishes outside the closed ball of radius `r`, contained in `V`, and whose
derivatives of order at most `m` are at most `A` on `V` has `C^m` norm at most `A`. -/
private theorem time_rates_force_good_leak_aux_ext {F : R2 → ℝ} {r : ℝ} {V : Set R2}
    (hrV : Metric.closedBall (0 : R2) r ⊆ V) (hz : ∀ y, y ∉ Metric.closedBall (0 : R2) r → F y = 0)
    {m : ℕ} {A : ℝ}
    (hA : 0 ≤ A) (hb : ∀ w : List (Fin 2), w.length ≤ m →
      ∀ y ∈ V, |iteratedPartialDeriv w F y| ≤ A) :
    Analysis.cnorm m F ≤ ENNReal.ofReal A := by
  refine Analysis.cnorm_le_of_forall_le fun w hw y ↦ ?_
  by_cases hy : y ∈ V
  · exact hb w hw y hy
  · have hy' : y ∈ (Metric.closedBall (0 : R2) r)ᶜ := fun h ↦ hy (hrV h)
    have h0 : ∀ z ∈ (Metric.closedBall (0 : R2) r)ᶜ, F z = (fun x ↦ (0 : ℝ) * F x) z :=
      fun z hzc ↦ by
      grind
    rw [iteratedPartialDeriv_congr_of_eqOn Metric.isClosed_closedBall.isOpen_compl h0 w y hy',
        Analysis.iterPartial_const_mul]
    simpa using hA

/-- Time rows of an advection `u · ∇g`. If the components of `u` and the function `g` are jointly
smooth, and at time `t` the `i`-th time derivatives have `C^k` norms at most `U i` for `u` and
`C^(k+1)` norms at most `T i` for `g`, then the advection is jointly smooth and its `j'`-th time
derivative has `C^k` norm at most `2 Σ_i C(j', i) 2^k U i T(j' - i)`. -/
private theorem time_rates_force_good_leak_aux_advect_rows {a b : ℝ} (hab : a < b) (u : ℝ → R2 → R2)
    (g : ℝ → R2 → ℝ)
    (hu : ∀ c : Fin 2, EnvSmooth (Icc a b) (fun s y ↦ u s y c)) (hg : EnvSmooth (Icc a b) g)
    (jm k : ℕ) (U T : ℕ → ℝ)
    (hU : ∀ i, 0 ≤ U i) (hT : ∀ i, 0 ≤ T i) (t : ℝ) (ht : t ∈ Icc a b)
    (hub : ∀ c : Fin 2, ∀ i ≤ jm,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ u s x c) (Icc a b) t) ≤
        ENNReal.ofReal (U i))
    (hgb : ∀ i ≤ jm, Analysis.cnorm (k + 1) (fun x ↦
      iteratedDerivWithin i (fun s ↦ g s x) (Icc a b) t) ≤ ENNReal.ofReal (T i)) :
    EnvSmooth (Icc a b) (fun s x ↦ advect (u s) (g s) x) ∧
    ∀ j' ≤ jm, Analysis.cnorm k (fun x ↦
      iteratedDerivWithin j' (fun s ↦ advect (u s) (g s) x) (Icc a b) t) ≤
      ENNReal.ofReal (2 * ∑ i ∈ Finset.range (j' + 1),
        (j'.choose i : ℝ) * 2 ^ k * U i * T (j' - i)) := by
  have hU' : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hpd : ∀ c : Fin 2, EnvSmooth (Icc a b) (fun s x ↦ pd c (g s) x) :=
    fun c ↦ timeRows_recip_aux_pd g hg c
  have hprod : ∀ c : Fin 2, EnvSmooth (Icc a b) (fun s x ↦ u s x c * pd c (g s) x) :=
    fun c ↦ (hu c).mul (hpd c)
  have hadv : (fun s x ↦ advect (u s) (g s) x) = fun s x ↦
      u s x 0 * pd 0 (g s) x + u s x 1 * pd 1 (g s) x := rfl
  refine ⟨by rw [hadv]; exact (hprod 0).add (hprod 1), ?_⟩
  intro j' hj'
  have hpdb : ∀ c : Fin 2, ∀ i ≤ jm,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ pd c (g s) x) (Icc a b) t) ≤
        ENNReal.ofReal (T i) := by
    intro c i hi
    have hfun : (fun x ↦ iteratedDerivWithin i (fun s ↦ pd c (g s) x) (Icc a b) t) =
        ∂[c] (fun y ↦ iteratedDerivWithin i (fun s ↦ g s y) (Icc a b) t) := by
      funext x; exact (timeRows_recip_aux_comm hab c i g hg t ht x).symm
    rw [hfun, ← Analysis.cnormOn_univ]
    refine (BoussinesqBlowup.Evolution.cnormOn_partialDeriv_le k _ c).trans ?_
    rw [Analysis.cnormOn_univ]; exact hgb i hi
  have hc : ∀ c : Fin 2, Analysis.cnorm k (fun x ↦
      iteratedDerivWithin j' (fun s ↦ u s x c * pd c (g s) x) (Icc a b) t) ≤
      ENNReal.ofReal (∑ i ∈ Finset.range (j' + 1),
        (j'.choose i : ℝ) * 2 ^ k * U i * T (j' - i)) := fun c ↦
    cnorm_iteratedDerivWithin_mul_le hab (fun s x ↦ u s x c) (fun s x ↦ pd c (g s) x) (hu c)
      (hpd c) jm k U T hU hT
      t ht (hub c) (hpdb c) j' hj'
  have hS0 : 0 ≤ ∑ i ∈ Finset.range (j' + 1), (j'.choose i : ℝ) * 2 ^ k * U i * T (j' - i) :=
    Finset.sum_nonneg fun i _ ↦ by have := hU i; have := hT (j' - i); positivity
  have hsplit :
      (fun x ↦ iteratedDerivWithin j' (fun s ↦ advect (u s) (g s) x) (Icc a b) t) = fun x ↦
      iteratedDerivWithin j' (fun s ↦ u s x 0 * pd 0 (g s) x) (Icc a b) t +
        iteratedDerivWithin j' (fun s ↦ u s x 1 * pd 1 (g s) x) (Icc a b) t := by
    funext x
    have h0 : ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦ u s x 0 * pd 0 (g s) x) (Icc a b) t :=
      ((timeRows_mul_fun_aux_tslice hab _ (hprod 0) x) t ht).of_le (by exact_mod_cast le_top)
    have h1 : ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦ u s x 1 * pd 1 (g s) x) (Icc a b) t :=
      ((timeRows_mul_fun_aux_tslice hab _ (hprod 1) x) t ht).of_le (by exact_mod_cast le_top)
    rw [← iteratedDerivWithin_fun_add ht hU' h0 h1]; rfl
  rw [hsplit, ← Analysis.cnormOn_univ, two_mul]
  refine BoussinesqBlowup.Evolution.cnormOn_add_le isOpen_univ ?_ ?_ hS0 hS0 ?_ ?_
  · exact (timeRows_mul_fun_aux_xsmooth hab _ (hprod 0) j' t ht).contDiffOn
  · exact (timeRows_mul_fun_aux_xsmooth hab _ (hprod 1) j' t ht).contDiffOn
  · rw [Analysis.cnormOn_univ]; exact hc 0
  · rw [Analysis.cnormOn_univ]; exact hc 1

/-- If `g` vanishes outside the closed ball of radius `ρ` at every time, every time derivative of
the advection `u · ∇g` vanishes outside that ball. -/
private theorem time_rates_force_good_leak_aux_advect_zero {a b : ℝ} (u : ℝ → R2 → R2)
    (g : ℝ → R2 → ℝ) (ρ : ℝ)
    (hz : ∀ s ∈ Icc a b, ∀ y, y ∉ Metric.closedBall (0 : R2) ρ → g s y = 0) (n : ℕ) (t : ℝ)
    (ht : t ∈ Icc a b)
    (y : R2) (hy : y ∉ Metric.closedBall (0 : R2) ρ) :
    iteratedDerivWithin n (fun s ↦ advect (u s) (g s) y) (Icc a b) t = 0 := by
  refine iteratedDerivWithin_eq_zero_of_eqOn_zero ht n (fun s hs ↦ ?_)
  have hpd : ∀ c : Fin 2, pd c (g s) y = 0 := by
    intro c
    have h0 : ∀ z ∈ (Metric.closedBall (0 : R2) ρ)ᶜ, g s z = (fun x ↦ (0 : ℝ) * g s x) z :=
      fun z hzc ↦ by
      grind
    have := iteratedPartialDeriv_congr_of_eqOn Metric.isClosed_closedBall.isOpen_compl h0 [c] y hy
    rw [Analysis.iterPartial_const_mul] at this
    have hpd' : pd c (g s) y = iteratedPartialDeriv [c] (g s) y := rfl
    rw [hpd', this]; simp
  simp [advect, hpd]

/-- A convolution bound: if `f i ≤ A r^i` for `i ≤ n`, then
`Σ_a s^a f(n - a) ≤ (n + 1) A (s + r)^n`. -/
private theorem time_rates_force_good_leak_aux_geo1 (n : ℕ) (f : ℕ → ℝ) (A r s : ℝ) (hA : 0 ≤ A)
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hf : ∀ i ≤ n, f i ≤ A * r ^ i) :
    ∑ a ∈ Finset.range (n + 1), s ^ a * f (n - a) ≤ ((n : ℝ) + 1) * A * (s + r) ^ n := by
  have hterm : ∀ a ∈ Finset.range (n + 1), s ^ a * f (n - a) ≤ A * (s + r) ^ n := by
    intro a ha
    have ha' : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    calc s ^ a * f (n - a) ≤ s ^ a * (A * r ^ (n - a)) := mul_le_mul_of_nonneg_left
          (hf _ (Nat.sub_le n a)) (pow_nonneg hs a)
      _ ≤ (s + r) ^ a * (A * (s + r) ^ (n - a)) := by gcongr <;> linarith
      _ = A * (s + r) ^ n := by rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' ha']
  calc ∑ a ∈ Finset.range (n + 1), s ^ a * f (n - a) ≤ ∑ _ ∈ Finset.range (n + 1),
        A * (s + r) ^ n := Finset.sum_le_sum hterm
    _ = ((n : ℝ) + 1) * A * (s + r) ^ n := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- The phase convolution of geometric rows: if `G i t ≤ A r^i` for `i ≤ n`, then
`phaseConv G R n t ≤ (n + 1) A (r + R)^n`. -/
private theorem time_rates_force_good_leak_aux_geo2 (n : ℕ) (G : ℕ → ℝ → ℝ)
    (t A r R : ℝ) (hA : 0 ≤ A)
    (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hG : ∀ i ≤ n, G i t ≤ A * r ^ i) : phaseConv G R n t ≤ ((n : ℝ) + 1) * A * (r + R) ^ n := by
  unfold phaseConv
  have hterm : ∀ i ∈ Finset.range (n + 1), G i t * R ^ (n - i) ≤ A * (r + R) ^ n := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    calc G i t * R ^ (n - i) ≤ (A * r ^ i) * R ^ (n - i) := mul_le_mul_of_nonneg_right (hG i hi')
          (pow_nonneg hR _)
      _ ≤ (A * (r + R) ^ i) * (r + R) ^ (n - i) := by gcongr <;> linarith
      _ = A * (r + R) ^ n := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hi']
  calc ∑ i ∈ Finset.range (n + 1), G i t * R ^ (n - i) ≤ ∑ _ ∈ Finset.range (n + 1),
        A * (r + R) ^ n := Finset.sum_le_sum hterm
    _ = ((n : ℝ) + 1) * A * (r + R) ^ n := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- Time rows of a product `c D F` in `C^m`, where `F` vanishes outside the ball of radius `ℓ'`, the
derivatives of `∂_t^n' F` on the ball of radius `2ℓ'` are at most `A phaseConv G R n' t λ^|w|` and
those of `∂_t^n' D` at most `Wc R^n' λ^|w|`. The `n`-th time derivative is at most
`|c| 2^m (n + 1) 2^n A Wc phaseConv G R n t λ^m`. -/
private theorem time_rates_force_good_leak_aux_Hcore {a b : ℝ} (hab : a < b) (D F : ℝ → R2 → ℝ)
    (hD : EnvSmooth (Icc a b) D)
    (hF : EnvSmooth (Icc a b) F) (c ℓ' lam R A Wc : ℝ) (hℓ : 0 < ℓ') (hlam : 1 ≤ lam)
    (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hWc : 0 ≤ Wc) (G : ℕ → ℝ → ℝ) (n m : ℕ) (t : ℝ) (ht : t ∈ Icc a b) (hG : ∀ i ≤ n, 0 ≤ G i t)
    (hz : ∀ s ∈ Icc a b, ∀ y, y ∉ Metric.ball (0 : R2) ℓ' → F s y = 0)
    (hFb : ∀ n' ≤ n, ∀ w : List (Fin 2), w.length ≤ m → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n' (fun s ↦ F s x) (Icc a b) t) y| ≤
        (A * phaseConv G R n' t) * lam ^ w.length)
    (hDb : ∀ n' ≤ n, ∀ w : List (Fin 2), w.length ≤ m → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n' (fun s ↦ D s x) (Icc a b) t) y| ≤
          (Wc * R ^ n') * lam ^ w.length) :
    Analysis.cnorm m (fun x ↦ iteratedDerivWithin n (fun s ↦ c * (D s x * F s x)) (Icc a b) t) ≤
      ENNReal.ofReal (|c| * 2 ^ m *
          (((n : ℝ) + 1) * 2 ^ n * A * Wc * phaseConv G R n t) * lam ^ m) := by
  have hlam0 : 0 ≤ lam := by linarith
  have hPC : ∀ i ≤ n, 0 ≤ phaseConv G R i t := fun i hi ↦ Finset.sum_nonneg fun j hj ↦
    mul_nonneg (hG j ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans hi)) (pow_nonneg hR _)
  have hleib := timeRows_quad_pres_aux_leib2 hab Metric.isOpen_ball F D hF hD n m (fun i ↦
      A * phaseConv G R i t)
    (fun i ↦ Wc * R ^ i) lam t ht hFb hDb
  have hconv := timeRows_parA_aux_convGeo n (fun i ↦ A * phaseConv G R i t) (fun i ↦ Wc * R ^ i) G A
      Wc R t hG hA hWc hR
    (fun i _ ↦ le_rfl) (fun i _ ↦ le_rfl) (fun i hi ↦ mul_nonneg hA (hPC i hi))
      (fun i _ ↦ by positivity)
  have hK0 : 0 ≤ ((n : ℝ) + 1) * 2 ^ n * A * Wc * phaseConv G R n t := by
    have := hPC n le_rfl; positivity
  refine time_rates_force_good_leak_aux_ext
    (Metric.closedBall_subset_ball (by linarith : ℓ' < 2 * ℓ')) (fun y hy ↦ ?_) (by positivity)
      (fun w hw y hy ↦ ?_)
  · refine iteratedDerivWithin_eq_zero_of_eqOn_zero ht n (fun s hs ↦ ?_)
    have : F s y = 0 := hz s hs y (fun h ↦ hy (Metric.ball_subset_closedBall h))
    simp [this]
  · rw [timeRows_parA_aux_cmul c (fun s x ↦ D s x * F s x) n t w y]
    have hfun : (fun x ↦ iteratedDerivWithin n (fun s ↦ D s x * F s x) (Icc a b) t) =
        fun x ↦ iteratedDerivWithin n (fun s ↦ F s x * D s x) (Icc a b) t := by grind
    rw [hfun, abs_mul]
    have h1 :=
      (hleib w hw y hy).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hconv (by positivity))
      (by positivity))
    have h2 : (2 : ℝ) ^ w.length ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hw
    have h3 : lam ^ w.length ≤ lam ^ m := pow_le_pow_right₀ hlam hw
    calc |c| * |iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin n (fun s ↦ F s x * D s x) (Icc a b) t) y|
        ≤ |c| *
          (2 ^ w.length * (((n : ℝ) + 1) * 2 ^ n * A * Wc * phaseConv G R n t) * lam ^ w.length) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
      _ ≤ |c| * (2 ^ m * (((n : ℝ) + 1) * 2 ^ n * A * Wc * phaseConv G R n t) * lam ^ m) := by
        gcongr
      _ = _ := by ring

/-- Time rows of the remainder of the local velocity expansion. There are constants `C` and `e` such
that, for a phase `X` with `PhaseHyp` at every time and phase time rows `(Ξ₀, μ, Θ)`, and an
envelope `g` of harmonic `l ≥ 1` with envelope time rows `G` and inverse scale `λ ≥ μ`, the real and
imaginary parts of `N² |∇(lX)|² a_(M+1)` are jointly smooth and supported in the support of `g`.

For `n ≤ jm` and `m + 2M + 2 ≤ imax`, their `n`-th time derivatives have `C^m` norm at most
`C (γ + CX + Ξ₀)^e phaseConv G (μΘ) n t (λ/(Nl))^(M+1) λ^m`. -/
private theorem time_rates_force_good_leak_aux_Hrows (jm imax M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ {a b : ℝ}, a < b → ∀ (X : ℝ → R2 → ℝ) (γ CX ℓ' Ξ₀ μ Θ : ℝ),
      (∀ t ∈ Icc a b, PhaseHyp (X t) M γ CX ℓ') → PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : ℝ → R2 → ℝ) (G : ℕ → ℝ → ℝ) (lam : ℝ),
      EnvTimeRows (Icc a b) g ℓ' G lam (N * l) jm imax → μ ≤ lam →
      (EnvSmooth (Icc a b) (fun s x ↦
        N ^ 2 * gradSq (phiL l (X s)) x * (parA N (phiL l (X s)) (g s) (M + 1) x).re) ∧
        EnvSmooth (Icc a b) (fun s x ↦
          N ^ 2 * gradSq (phiL l (X s)) x * (parA N (phiL l (X s)) (g s) (M + 1) x).im)) ∧
      (∀ t ∈ Icc a b,
        tsupport (fun x ↦ N ^ 2 * gradSq (phiL l (X t)) x *
          (parA N (phiL l (X t)) (g t) (M + 1) x).re) ⊆ tsupport (g t) ∧
        tsupport (fun x ↦ N ^ 2 * gradSq (phiL l (X t)) x *
          (parA N (phiL l (X t)) (g t) (M + 1) x).im) ⊆ tsupport (g t)) ∧
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ (m : ℕ), m + 2 * M + 2 ≤ imax →
        Analysis.cnorm m (fun x ↦ iteratedDerivWithin n
            (fun s ↦ N ^ 2 * gradSq (phiL l (X s)) x * (parA N (phiL l (X s)) (g s) (M + 1) x).re)
              (Icc a b) t) ≤
          ENNReal.ofReal (C * (γ + CX + Ξ₀) ^ e * phaseConv G (μ * Θ) n t *
            (lam / (N * l)) ^ (M + 1) * lam ^ m) ∧
        Analysis.cnorm m (fun x ↦ iteratedDerivWithin n
            (fun s ↦ N ^ 2 * gradSq (phiL l (X s)) x * (parA N (phiL l (X s)) (g s) (M + 1) x).im)
              (Icc a b) t) ≤
          ENNReal.ofReal (C * (γ + CX + Ξ₀) ^ e * phaseConv G (μ * Θ) n t *
            (lam / (N * l)) ^ (M + 1) * lam ^ m) := by
  obtain ⟨Ca, hCa0, ea, hCa⟩ := timeRows_parA_aux_ind jm imax (M + 1)
  refine ⟨2 ^ imax * (((jm : ℝ) + 1) * 2 ^ jm * Ca * (2 ^ (imax + 1) * 2 ^ jm * 4)),
      by positivity, ea + 2, ?_⟩
  intro a b hab X γ CX ℓ' Ξ₀ μ Θ hX hXr N hN l hl g G lam hg hμlam
  obtain ⟨hgsm, hlam1, _, _, hG0, _, _⟩ := timeRows_parA_aux_grows hab hg
  have hXs := hXr.1
  have hΞ := hXr.2.1
  have hμ := hXr.2.2.1
  have hΘ := hXr.2.2.2.1
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hγ := (hX a ha).one_le_γ
  have hCX := (hX a ha).CX_pos
  have hℓ := (hX a ha).ℓ'_pos
  have hμ0 : 0 ≤ μ := by linarith
  have hsupp : ∀ t ∈ Icc a b, tsupport (g t) ⊆ Metric.ball (0 : R2) ℓ' :=
    fun t ht ↦ (timeRows_parA_aux_gslice hg t ht).2
  obtain ⟨hRe, hIm, hsuppA⟩ :=
    timeRows_parA_smooth hab X M γ CX ℓ' hX hXs N hN l hl g hgsm hsupp (M + 1)
  obtain ⟨hgs, hgsr⟩ := PhaseRows0.rows_gs hab X γ CX ℓ' Ξ₀ μ Θ jm
      (PhaseRows0.of_phaseHyp hab.le hX) hXr
  have hgsl : ∀ s ∈ Icc a b, ∀ x, gradSq (phiL l (X s)) x = (l : ℝ) ^ 2 * gradSq (X s) x := by
    intro s hs x
    have hd : Differentiable ℝ (X s) :=
      (contDiff_of_phaseHyp (X s) M γ CX ℓ' (hX s hs)).differentiable (by simp)
    obtain ⟨hpd, -⟩ := timeRows_parA_aux_phiL l (X s) hd x
    unfold gradSq; rw [hpd 0, hpd 1]; ring
  have key : ∀ (F : ℝ → R2 → ℝ), EnvSmooth (Icc a b) F →
      (∀ t ∈ Icc a b, tsupport (F t) ⊆ tsupport (g t)) →
      (∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length + 2 * (M + 1) ≤ imax →
        ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦ F s x) (Icc a b) t) y| ≤
          Ca * (γ + CX + Ξ₀) ^ ea *
            (phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ (M + 1)) * lam ^ w.length) →
      EnvSmooth (Icc a b) (fun s x ↦ N ^ 2 * gradSq (phiL l (X s)) x * F s x) ∧
      (∀ t ∈ Icc a b, tsupport (fun x ↦ N ^ 2 * gradSq (phiL l (X t)) x * F t x) ⊆ tsupport (g t)) ∧
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ (m : ℕ), m + 2 * M + 2 ≤ imax →
        Analysis.cnorm m (fun x ↦ iteratedDerivWithin n (fun s ↦
            N ^ 2 * gradSq (phiL l (X s)) x * F s x) (Icc a b) t) ≤
          ENNReal.ofReal (2 ^ imax *
            (((jm : ℝ) + 1) * 2 ^ jm * Ca * (2 ^ (imax + 1) * 2 ^ jm * 4)) *
            (γ + CX + Ξ₀) ^ (ea + 2) *
            phaseConv G (μ * Θ) n t * (lam / (N * l)) ^ (M + 1) * lam ^ m) := by
    intro F hFs hFT hFb
    have hfun : ∀ s ∈ Icc a b, ∀ x, N ^ 2 * gradSq (phiL l (X s)) x * F s x =
        (N ^ 2 * (l : ℝ) ^ 2) * (gradSq (X s) x * F s x) := by grind
    have hsm : EnvSmooth (Icc a b) (fun s x ↦ N ^ 2 * gradSq (phiL l (X s)) x * F s x) := by
      refine ((contDiffOn_const (c := N ^ 2 * (l : ℝ) ^ 2)).mul (hgs.mul hFs)).congr ?_
      rintro ⟨s, x⟩ ⟨hs, -⟩; exact hfun s hs x
    refine ⟨hsm, fun t ht ↦ (tsupport_mul_subset_right
      (f := fun x ↦ N ^ 2 * gradSq (phiL l (X t)) x) (g := fun x ↦ F t x)).trans (hFT t ht), ?_⟩
    intro n hn t ht m hm
    set A : ℝ := Ca * (γ + CX + Ξ₀) ^ ea / (N * l) ^ 2 * (lam / (N * l)) ^ (M + 1) with hA
    set Wc : ℝ := 2 ^ (imax + 1) * 2 ^ jm * (2 * γ + CX + Ξ₀) ^ 2 with hWc
    have hA0 : 0 ≤ A := by positivity
    have hWc0 : 0 ≤ Wc := by positivity
    have hR0 : 0 ≤ μ * Θ := by nlinarith
    have hz : ∀ s ∈ Icc a b, ∀ y, y ∉ Metric.ball (0 : R2) ℓ' → F s y = 0 := fun s hs y hy ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hy (hsupp s hs (hFT s hs h))
    have hFb' : ∀ n' ≤ n, ∀ w : List (Fin 2), w.length ≤ m → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n' (fun s ↦ F s x) (Icc a b) t) y| ≤
          (A * phaseConv G (μ * Θ) n' t) * lam ^ w.length := by
      intro n' hn' w hw y hy
      have h := hFb n' (hn'.trans hn) t ht w (by omega) y hy
      have heq : Ca * (γ + CX + Ξ₀) ^ ea *
          (phaseConv G (μ * Θ) n' t / (N * l) ^ 2 * (lam / (N * l)) ^ (M + 1)) *
          lam ^ w.length = (A * phaseConv G (μ * Θ) n' t) * lam ^ w.length := by rw [hA]; ring
      rw [heq] at h; exact h
    have hDb : ∀ n' ≤ n, ∀ w : List (Fin 2), w.length ≤ m → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin n' (fun s ↦ gradSq (X s) x) (Icc a b) t) y| ≤
          (Wc * (μ * Θ) ^ n') * lam ^ w.length := by
      intro n' hn' w hw y hy
      refine (hgsr n' (hn'.trans hn) t ht w y hy).trans ?_
      have h1 : (2 : ℝ) ^ (w.length + 1) ≤ 2 ^ (imax + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ n' ≤ 2 ^ jm := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : μ ^ w.length ≤ lam ^ w.length := pow_le_pow_left₀ hμ0 hμlam _
      calc 2 ^ (w.length + 1) * 2 ^ n' * (2 * γ + CX + Ξ₀) ^ 2 * μ ^ w.length * (μ * Θ) ^ n'
          ≤ 2 ^ (imax + 1) * 2 ^ jm * (2 * γ + CX + Ξ₀) ^ 2 * lam ^ w.length * (μ * Θ) ^
            n' := by gcongr
        _ = (Wc * (μ * Θ) ^ n') * lam ^ w.length := by rw [hWc]; ring
    have hcore := time_rates_force_good_leak_aux_Hcore hab (fun s x ↦ gradSq (X s) x) F hgs hFs
        (N ^ 2 * (l : ℝ) ^ 2) ℓ'
      lam (μ * Θ) A Wc hℓ hlam1 hR0 hA0 hWc0 G n m t ht (fun i hi ↦
        hG0 i (hi.trans hn) t ht) hz hFb' hDb
    have hfe :
        (fun x ↦ iteratedDerivWithin n (fun s ↦
          N ^ 2 * gradSq (phiL l (X s)) x * F s x) (Icc a b) t) =
        fun x ↦ iteratedDerivWithin n (fun s ↦ (N ^ 2 * (l : ℝ) ^ 2) * (gradSq (X s) x * F s x))
          (Icc a b) t := by
      funext x; exact iteratedDerivWithin_congr (fun s hs ↦ hfun s hs x) ht
    rw [hfe]
    refine hcore.trans (ENNReal.ofReal_le_ofReal ?_)
    have hPCn : 0 ≤ phaseConv G (μ * Θ) n t := Finset.sum_nonneg fun j hj ↦
      mul_nonneg (hG0 j ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans hn) t ht)
        (pow_nonneg hR0 _)
    have habs : |N ^ 2 * (l : ℝ) ^ 2| = N ^ 2 * (l : ℝ) ^ 2 := abs_of_nonneg (by positivity)
    have hcanc : N ^ 2 * (l : ℝ) ^ 2 * A = Ca * (γ + CX + Ξ₀) ^ ea * (lam / (N * l)) ^ (M + 1) := by
      rw [hA]; field_simp
    have h2γ : (2 * γ + CX + Ξ₀) ^ 2 ≤ 4 * (γ + CX + Ξ₀) ^ 2 := by nlinarith
    have hn1 : (n : ℝ) + 1 ≤ (jm : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
    have h2n : (2 : ℝ) ^ n ≤ 2 ^ jm := pow_le_pow_right₀ (by norm_num) hn
    have h2m : (2 : ℝ) ^ m ≤ 2 ^ imax := pow_le_pow_right₀ (by norm_num) (by omega)
    calc |N ^ 2 * (l : ℝ) ^ 2| * 2 ^ m *
          (((n : ℝ) + 1) * 2 ^ n * A * Wc * phaseConv G (μ * Θ) n t) * lam ^ m
        = 2 ^ m * (((n : ℝ) + 1) * 2 ^ n * (N ^ 2 * (l : ℝ) ^ 2 * A) * Wc *
          phaseConv G (μ * Θ) n t) * lam ^ m := by
          rw [habs]; ring
      _ = 2 ^ m * (((n : ℝ) + 1) * 2 ^ n * Ca * (2 ^ (imax + 1) * 2 ^ jm * (2 * γ + CX + Ξ₀) ^ 2)) *
          (γ + CX + Ξ₀) ^ ea *
            phaseConv G (μ * Θ) n t * (lam / (N * l)) ^ (M + 1) * lam ^ m := by
              rw [hcanc, hWc]; ring
      _ ≤ 2 ^ imax * (((jm : ℝ) + 1) * 2 ^ jm * Ca *
          (2 ^ (imax + 1) * 2 ^ jm * (4 * (γ + CX + Ξ₀) ^ 2))) * (γ + CX + Ξ₀) ^ ea *
            phaseConv G (μ * Θ) n t * (lam / (N * l)) ^ (M + 1) * lam ^ m := by gcongr
      _ = _ := by ring
  obtain ⟨h1, h2, h3⟩ := key _ hRe (fun t ht ↦ (hsuppA t ht).1)
    (fun n hn t ht w hw y hy ↦
      (hCa hab X M γ CX ℓ' Ξ₀ μ Θ hX hXr N hN l hl g G lam hg hμlam n hn t ht w hw y hy).1)
  obtain ⟨h1', h2', h3'⟩ := key _ hIm (fun t ht ↦ (hsuppA t ht).2)
    (fun n hn t ht w hw y hy ↦
      (hCa hab X M γ CX ℓ' Ξ₀ μ Θ hX hXr N hN l hl g G lam hg hμlam n hn t ht w hw y hy).2)
  exact ⟨⟨h1, h1'⟩, fun t ht ↦ ⟨h2 t ht, h2' t ht⟩, fun n hn t ht m hm ↦
      ⟨h3 n hn t ht m hm, h3' n hn t ht m hm⟩⟩

/-- The geometric form of `time_rates_force_good_leak_aux_Hrows`: when the envelope rows are
`G i t ≤ G0(t) ρ^i`, the `n`-th time derivative of the remainder coefficients has `C^m` norm at most
`C (γ + CX + Ξ₀)^e (jm + 1) G0(t) (ρ + μΘ)^n (λ/(Nl))^(M+1) λ^m`. -/
private theorem time_rates_force_good_leak_aux_Hrows_geo (jm imax M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ {a b : ℝ}, a < b → ∀ (X : ℝ → R2 → ℝ) (γ CX ℓ' Ξ₀ μ Θ : ℝ),
      (∀ t ∈ Icc a b, PhaseHyp (X t) M γ CX ℓ') → PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : ℝ → R2 → ℝ) (G : ℕ → ℝ → ℝ) (lam : ℝ),
      EnvTimeRows (Icc a b) g ℓ' G lam (N * l) jm imax → μ ≤ lam →
    ∀ (G0 : ℝ → ℝ) (ρ : ℝ), 0 ≤ ρ → (∀ t, 0 ≤ G0 t) →
    (∀ i ≤ jm, ∀ t ∈ Icc a b, G i t ≤ G0 t * ρ ^ i) →
      (EnvSmooth (Icc a b) (fun s x ↦
        N ^ 2 * gradSq (phiL l (X s)) x * (parA N (phiL l (X s)) (g s) (M + 1) x).re) ∧
        EnvSmooth (Icc a b) (fun s x ↦
          N ^ 2 * gradSq (phiL l (X s)) x * (parA N (phiL l (X s)) (g s) (M + 1) x).im)) ∧
      (∀ t ∈ Icc a b,
        tsupport (fun x ↦ N ^ 2 * gradSq (phiL l (X t)) x *
          (parA N (phiL l (X t)) (g t) (M + 1) x).re) ⊆ tsupport (g t) ∧
        tsupport (fun x ↦ N ^ 2 * gradSq (phiL l (X t)) x *
          (parA N (phiL l (X t)) (g t) (M + 1) x).im) ⊆ tsupport (g t)) ∧
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ (m : ℕ), m + 2 * M + 2 ≤ imax →
        Analysis.cnorm m (fun x ↦ iteratedDerivWithin n
            (fun s ↦ N ^ 2 * gradSq (phiL l (X s)) x * (parA N (phiL l (X s)) (g s) (M + 1) x).re)
              (Icc a b) t) ≤
          ENNReal.ofReal (C * (γ + CX + Ξ₀) ^ e * (((jm : ℝ) + 1) * G0 t * (ρ + μ * Θ) ^ n) *
            (lam / (N * l)) ^ (M + 1) * lam ^ m) ∧
        Analysis.cnorm m (fun x ↦ iteratedDerivWithin n
            (fun s ↦ N ^ 2 * gradSq (phiL l (X s)) x * (parA N (phiL l (X s)) (g s) (M + 1) x).im)
              (Icc a b) t) ≤
          ENNReal.ofReal (C * (γ + CX + Ξ₀) ^ e * (((jm : ℝ) + 1) * G0 t * (ρ + μ * Θ) ^ n) *
            (lam / (N * l)) ^ (M + 1) * lam ^ m) := by
  obtain ⟨C, hC0, e, hC⟩ := time_rates_force_good_leak_aux_Hrows jm imax M
  refine ⟨C, hC0, e, ?_⟩
  intro a b hab X γ CX ℓ' Ξ₀ μ Θ hX hXr N hN l hl g G lam hg hμlam G0 ρ hρ hG0 hGle
  obtain ⟨h1, h2, h3⟩ := hC hab X γ CX ℓ' Ξ₀ μ Θ hX hXr N hN l hl g G lam hg hμlam
  refine ⟨h1, h2, fun n hn t ht m hm ↦ ?_⟩
  obtain ⟨_, hlam1, _, _, _, -, -⟩ := timeRows_parA_aux_grows hab hg
  have hμ := hXr.2.2.1
  have hΘ := hXr.2.2.2.1
  have hR0 : 0 ≤ μ * Θ := mul_nonneg (by linarith) (by linarith)
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hγ := (hX a ha).one_le_γ
  have hCX := (hX a ha).CX_pos
  have hΞ := hXr.2.1
  have hb0 : 0 ≤ γ + CX + Ξ₀ := by linarith
  have hN0 : 0 < N := by linarith
  have hl0 : 0 < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hpc : phaseConv G (μ * Θ) n t ≤ ((n : ℝ) + 1) * G0 t * (ρ + μ * Θ) ^ n :=
    time_rates_force_good_leak_aux_geo2 n G t (G0 t) ρ (μ * Θ) (hG0 t) hρ hR0 (fun i hi ↦
      hGle i (hi.trans hn) t ht)
  have hn1 : (n : ℝ) + 1 ≤ (jm : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
  have hpow0 : 0 ≤ (ρ + μ * Θ) ^ n := pow_nonneg (add_nonneg hρ hR0) _
  have hpc' : phaseConv G (μ * Θ) n t ≤ ((jm : ℝ) + 1) * G0 t * (ρ + μ * Θ) ^ n :=
    hpc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn1 (hG0 t)) hpow0)
  have hq0 : 0 ≤ (lam / (N * l)) ^ (M + 1) :=
    pow_nonneg (div_nonneg (by linarith) (mul_pos hN0 hl0).le) _
  have hkey : C * (γ + CX + Ξ₀) ^ e * phaseConv G (μ * Θ) n t * (lam / (N * l)) ^
      (M + 1) * lam ^ m ≤
      C * (γ + CX + Ξ₀) ^ e * (((jm : ℝ) + 1) * G0 t * (ρ + μ * Θ) ^ n) * (lam / (N * l)) ^
        (M + 1) * lam ^ m :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpc'
      (mul_nonneg hC0 (pow_nonneg hb0 _))) hq0) (pow_nonneg (by linarith) _)
  obtain ⟨hr, hi⟩ := h3 n hn t ht m hm
  exact ⟨hr.trans (ENNReal.ofReal_le_ofReal hkey), hi.trans (ENNReal.ofReal_le_ofReal hkey)⟩

/-- The phase of harmonic 0 is constant, so its squared gradient vanishes. -/
private theorem time_rates_force_good_leak_aux_gs_band0 (X : R2 → ℝ) (x : R2) :
    gradSq (phiL 0 X) x = 0 := by
  have hφ : phiL 0 X = fun _ ↦ 0 := by funext y; simp [phiL]
  simp [gradSq, hφ, pd]

/-- The remainder `rK` of the local velocity expansion vanishes in harmonic 0. -/
private theorem time_rates_force_good_leak_aux_rK_band0 (N : ℝ) (X : R2 → ℝ) (ϑ : ℝ)
    (g : R2 → ℝ) (K : ℕ) :
    rK N (phiL 0 X) ϑ g K = fun _ ↦ 0 := by
  have hgs : ∀ x, gradSq (phiL 0 X) x = 0 := time_rates_force_good_leak_aux_gs_band0 X
  funext x
  change (Complex.exp (Complex.I * ((N * phiL 0 X x + ϑ : ℝ) : ℂ)) *
      ((N ^ 2 * gradSq (phiL 0 X) x : ℝ) : ℂ) *
    parA N (phiL 0 X) g (K + 1) x).re = 0
  rw [hgs x]; simp

/-- The velocity error as a Biot–Savart velocity. At a time where the vorticity of `Q` has no
harmonic 0 and smooth coefficients supported in the ball of radius `ℓ'`, the sum of the remainders
`rK` over harmonics and slots is smooth and supported in that ball, and the exact minus the
approximate velocity of `Q` is minus the Biot–Savart velocity of this sum. -/
private theorem time_rates_force_good_leak_aux_identity
    (Xf : ℝ → R2 → ℝ) (t : ℝ)
    (M : ℕ) (γ CX ℓ' : ℝ)
    (h : PhaseHyp (Xf t) M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N) (Q : Pres2)
    (hzero : ∀ q : Fin 2, Q.om.g 0 q t = fun _ ↦ 0)
    (hsm : ∀ l, 1 ≤ l → l ≤ Q.om.L → ∀ q : Fin 2, ContDiff ℝ ∞ (Q.om.g l q t))
    (hsupp : ∀ l, 1 ≤ l → l ≤ Q.om.L → ∀ q : Fin 2, tsupport (Q.om.g l q t) ⊆
      Metric.ball (0 : R2) ℓ') :
    ContDiff ℝ ∞ (fun x ↦ ∑ l ∈ Finset.range (Q.om.L + 1), ∑ q : Fin 2,
        rK N (phiL l (Xf t)) (Analysis.slotPhase q) (Q.om.g l q t) M x) ∧
    tsupport (fun x ↦ ∑ l ∈ Finset.range (Q.om.L + 1), ∑ q : Fin 2,
        rK N (phiL l (Xf t)) (Analysis.slotPhase q) (Q.om.g l q t) M x) ⊆ Metric.ball (0 : R2) ℓ' ∧
    HasCompactSupport (fun x ↦ ∑ l ∈ Finset.range (Q.om.L + 1), ∑ q : Fin 2,
        rK N (phiL l (Xf t)) (Analysis.slotPhase q) (Q.om.g l q t) M x) ∧
    ∀ y, biotSavart (Pres2.realOm Xf N Q t) y - uMfun M Xf N Q.om t y =
      -biotSavart (fun x ↦ ∑ l ∈ Finset.range (Q.om.L + 1), ∑ q : Fin 2,
        rK N (phiL l (Xf t)) (Analysis.slotPhase q) (Q.om.g l q t) M x) y := by
  set X := Xf t with hXdef
  set L := Q.om.L with hL
  set Fl : ℕ → R2 → ℝ := fun l x ↦
      ∑ q : Fin 2, packet N l X (Analysis.slotPhase q) (Q.om.g l q t) x with hFl
  set Rl : ℕ → R2 → ℝ := fun l x ↦
      ∑ q : Fin 2, rK N (phiL l X) (Analysis.slotPhase q) (Q.om.g l q t) M x with hRl
  have hpk : ∀ l, 1 ≤ l → l ≤ L → ∀ q : Fin 2,
      ContDiff ℝ ∞ (packet N l X (Analysis.slotPhase q) (Q.om.g l q t)) ∧
      tsupport (packet N l X (Analysis.slotPhase q) (Q.om.g l q t)) ⊆ Metric.ball (0 : R2) ℓ' ∧
      HasCompactSupport (packet N l X (Analysis.slotPhase q) (Q.om.g l q t)) := fun l hl1 hlL q ↦
    contDiff_packet_tsupport_subset X M γ CX ℓ' h N l _ (hsm l hl1 hlL q) (hsupp l hl1 hlL q) _
  have hrk : ∀ l, 1 ≤ l → l ≤ L → ∀ q : Fin 2,
      ContDiff ℝ ∞ (rK N (phiL l X) (Analysis.slotPhase q) (Q.om.g l q t) M) ∧
      tsupport (rK N (phiL l X) (Analysis.slotPhase q) (Q.om.g l q t) M) ⊆ Metric.ball (0 : R2) ℓ' ∧
      HasCompactSupport (rK N (phiL l X) (Analysis.slotPhase q) (Q.om.g l q t) M) := by
    intro l hl1 hlL q
    obtain ⟨h1, h2⟩ := contDiff_rK_tsupport_subset X M γ CX ℓ' h N hN l hl1 _ (hsm l hl1 hlL q)
        (hsupp l hl1 hlL q) M _
    have h3 := h2.trans (hsupp l hl1 hlL q)
    exact ⟨h1, h3, (isCompact_closedBall (0 : R2) ℓ').of_isClosed_subset (isClosed_tsupport _)
      (h3.trans Metric.ball_subset_closedBall)⟩
  have hFl0 : Fl 0 = fun _ ↦ 0 := by
    funext x; simp [hFl, packet, hzero]
  have hRl0 : Rl 0 = fun _ ↦ 0 := by
    funext x; simp [hRl, time_rates_force_good_leak_aux_rK_band0]
  have hFl2 : ∀ l, Fl l = fun x ↦ packet N l X (Analysis.slotPhase 0) (Q.om.g l 0 t) x +
      packet N l X (Analysis.slotPhase 1) (Q.om.g l 1 t) x := by
    intro l; funext x; simp [hFl, Fin.sum_univ_two]
  have hRl2 : ∀ l, Rl l = fun x ↦ rK N (phiL l X) (Analysis.slotPhase 0) (Q.om.g l 0 t) M x +
      rK N (phiL l X) (Analysis.slotPhase 1) (Q.om.g l 1 t) M x := by
    intro l; funext x; simp [hRl, Fin.sum_univ_two]
  have hFl_reg : ∀ l < L + 1, ContDiff ℝ ∞ (Fl l) ∧ HasCompactSupport (Fl l) := by
    intro l hl
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · subst h0; rw [hFl0]; exact ⟨contDiff_const, HasCompactSupport.zero⟩
    · have hlL : l ≤ L := by omega
      rw [hFl2 l]
      exact ⟨(hpk l hpos hlL 0).1.add (hpk l hpos hlL 1).1,
          (hpk l hpos hlL 0).2.2.add (hpk l hpos hlL 1).2.2⟩
  have hRl_reg : ∀ l < L + 1, ContDiff ℝ ∞ (Rl l) ∧ HasCompactSupport (Rl l) := by
    intro l hl
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · subst h0; rw [hRl0]; exact ⟨contDiff_const, HasCompactSupport.zero⟩
    · have hlL : l ≤ L := by omega
      rw [hRl2 l]
      exact ⟨(hrk l hpos hlL 0).1.add (hrk l hpos hlL 1).1,
          (hrk l hpos hlL 0).2.2.add (hrk l hpos hlL 1).2.2⟩
  have hRl_ts : ∀ l < L + 1, tsupport (Rl l) ⊆ Metric.ball (0 : R2) ℓ' := by
    intro l hl
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · subst h0; rw [hRl0]; intro x hx; simp at hx
    · have hlL : l ≤ L := by omega
      exact tsupport_finset_sum_subset Finset.univ _ _ (fun q _ ↦ (hrk l hpos hlL q).2.1)
  have hRsum : (fun x ↦ ∑ l ∈ Finset.range (Q.om.L + 1), ∑ q : Fin 2,
      rK N (phiL l (Xf t)) (Analysis.slotPhase q) (Q.om.g l q t) M x) = fun x ↦
        ∑ l ∈ Finset.range (L + 1), Rl l x := by
    rfl
  obtain ⟨hRc, hRbs⟩ := biotSavart_sum_range Rl (L + 1) hRl_reg
  have hRsm : ContDiff ℝ ∞ (fun x ↦ ∑ l ∈ Finset.range (L + 1), Rl l x) :=
    ContDiff.sum fun l hl ↦ (hRl_reg l (Finset.mem_range.mp hl)).1
  have hRts : tsupport (fun x ↦ ∑ l ∈ Finset.range (L + 1), Rl l x) ⊆ Metric.ball (0 : R2) ℓ' :=
    tsupport_finset_sum_subset _ _ _ (fun l hl ↦ hRl_ts l (Finset.mem_range.mp hl))
  rw [hRsum]
  refine ⟨hRsm, hRts, hRc, fun y ↦ ?_⟩
  have hreal : Pres2.realOm Xf N Q t = fun x ↦ ∑ l ∈ Finset.range (L + 1), Fl l x := by
    funext x
    simp only [Pres2.realOm, hFl, packet, phaseΦ, phiL, Pres2.phase, ← hL, ← hXdef, mul_assoc]
  obtain ⟨-, hbs⟩ := biotSavart_sum_range Fl (L + 1) hFl_reg
  have hband : ∀ l < L + 1, biotSavart (Fl l) y - ∑ q : Fin 2,
      uK N (phiL l X) (Analysis.slotPhase q) (Q.om.g l q t) M y =
      -biotSavart (Rl l) y := by
    intro l hl
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · subst h0
      rw [hFl0, hRl0, biotSavart_zero]
      simp [hzero, uK_zero_envelope]
    · have hlL : l ≤ L := by omega
      have hid : ∀ q : Fin 2, biotSavart (packet N l X (Analysis.slotPhase q) (Q.om.g l q t)) y -
          uK N (phiL l X) (Analysis.slotPhase q) (Q.om.g l q t) M y =
          -biotSavart (rK N (phiL l X) (Analysis.slotPhase q) (Q.om.g l q t) M) y := fun q ↦
        biotSavart_packet_sub_uK X M γ CX ℓ' h N hN l hpos _ (hsm l hpos hlL q)
          (hsupp l hpos hlL q) M _ y
      rw [hFl2 l, hRl2 l, biotSavart_add _ _ (hpk l hpos hlL 0).1 (hpk l hpos hlL 0).2.2
        (hpk l hpos hlL 1).1 (hpk l hpos hlL 1).2.2,
          biotSavart_add _ _ (hrk l hpos hlL 0).1
        (hrk l hpos hlL 0).2.2 (hrk l hpos hlL 1).1 (hrk l hpos hlL 1).2.2]
      simp only [Fin.sum_univ_two]
      have h0 := hid 0
      have h1 := hid 1
      rw [sub_eq_iff_eq_add] at h0 h1
      rw [h0, h1, neg_add]; abel
  rw [hreal, hbs, hRbs]
  change (∑ l ∈ Finset.range (L + 1), biotSavart (Fl l) y) - uMfun M Xf N Q.om t y =
    -(∑ l ∈ Finset.range (L + 1), biotSavart (Rl l) y)
  have huM : uMfun M Xf N Q.om t y =
      ∑ l ∈ Finset.range (L + 1), ∑ q : Fin 2,
        uK N (phiL l X) (Analysis.slotPhase q) (Q.om.g l q t) M y := rfl
  rw [huM, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l hl ↦ hband l (Finset.mem_range.mp hl)

/-- The realized vorticity and temperature of a presentation with jointly smooth coefficients and
phase are jointly smooth, and they vanish outside the ball of radius `r` when all coefficients are
supported in it. -/
theorem time_rates_force_good_leak_aux_real_smooth {a b : ℝ} (Xf : ℝ → R2 → ℝ)
    (hX : EnvSmooth (Icc a b) Xf) (N : ℝ) (P : Pres2)
    (hP : ∀ (l : ℕ) (q : Fin 2), EnvSmooth (Icc a b) (P.th.g l q) ∧
      EnvSmooth (Icc a b) (P.om.g l q)) :
    (EnvSmooth (Icc a b) (Pres2.realOm Xf N P) ∧ EnvSmooth (Icc a b) (Pres2.realTh Xf N P)) ∧
    ∀ (r : ℝ), (∀ (l : ℕ) (q : Fin 2), ∀ s ∈ Icc a b, tsupport (P.th.g l q s) ⊆
      Metric.ball (0 : R2) r ∧
        tsupport (P.om.g l q s) ⊆ Metric.ball (0 : R2) r) →
      ∀ s ∈ Icc a b, ∀ y, y ∉ Metric.ball (0 : R2) r → Pres2.realOm Xf N P s y = 0 ∧
      Pres2.realTh Xf N P s y = 0 := by
  refine ⟨(time_rates_force_ends_aux_real_smooth Xf N P hX hP).symm, fun r hr s hs y hy ↦ ?_⟩
  have h0 : ∀ (l : ℕ) (q : Fin 2), P.om.g l q s y = 0 ∧ P.th.g l q s y = 0 := fun l q ↦
    ⟨image_eq_zero_of_notMem_tsupport fun h ↦ hy ((hr l q s hs).2 h),
      image_eq_zero_of_notMem_tsupport fun h ↦ hy ((hr l q s hs).1 h)⟩
  simp [Pres2.realOm, Pres2.realTh, h0]

/-- Rewrites the sum of the remainders `rK` as a realized presentation `H`: its vorticity
coefficients are the real parts and its temperature coefficients minus the imaginary parts of
`N² |∇(lX)|² a_(M+1)`, and the sum is the realized vorticity plus the realized temperature of
`H`. -/
private theorem time_rates_force_good_leak_aux_rsum_eq (Xf : ℝ → R2 → ℝ) (N : ℝ) (Q H : Pres2)
    (M : ℕ) (s : ℝ)
    (hL1 : H.om.L = Q.om.L) (hL2 : H.th.L = Q.om.L)
    (hom : ∀ (l : ℕ) (q : Fin 2) (x : R2),
      H.om.g l q s x = N ^ 2 * gradSq (phiL l (Xf s)) x *
        (parA N (phiL l (Xf s)) (Q.om.g l q s) (M + 1) x).re)
    (hth : ∀ (l : ℕ) (q : Fin 2) (x : R2),
      H.th.g l q s x = (-1 : ℝ) *
        (N ^ 2 * gradSq (phiL l (Xf s)) x * (parA N (phiL l (Xf s)) (Q.om.g l q s) (M + 1) x).im))
    (x : R2) :
    ∑ l ∈ Finset.range (Q.om.L + 1), ∑ q : Fin 2,
      rK N (phiL l (Xf s)) (Analysis.slotPhase q) (Q.om.g l q s) M x =
      Pres2.realOm Xf N H s x + Pres2.realTh Xf N H s x := by
  simp only [Pres2.realOm, Pres2.realTh, hL1, hL2, ← Finset.sum_add_distrib, hom, hth]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  have hph : Pres2.phase Xf N l q s x = N * phiL l (Xf s) x + Analysis.slotPhase q := by
    simp only [Pres2.phase, phiL]; ring
  rw [shearDecomp_nonlocal_rows_aux_rK_re, hph]; ring

/-- Time rows of minus a Biot–Savart velocity. If `ω` is jointly smooth and vanishes outside the
ball of radius `ℓ'`, and `D = -BS(ω)` at every time, then the components of `D` are jointly smooth,
and a bound `A` on the `C^m` norm of `∂_t^n ω` gives `2 · 2(ℓ' + 1) A` for each component of
`∂_t^n D`. -/
private theorem time_rates_force_good_leak_aux_Dcomp
    {a b : ℝ} (hab : a < b)
    (om : ℝ → R2 → ℝ)
    (hom : EnvSmooth (Icc a b) om) (ℓ' : ℝ) (hℓ : 0 < ℓ')
    (hsupp : ∀ s ∈ Icc a b, ∀ y, y ∉ Metric.ball (0 : R2) ℓ' → om s y = 0)
    (D : ℝ → R2 → R2) (hD : ∀ s ∈ Icc a b, ∀ y, D s y = -biotSavart (om s) y) :
    (∀ c : Fin 2, EnvSmooth (Icc a b) (fun s y ↦ D s y c)) ∧
    ∀ (n m : ℕ) (t : ℝ), t ∈ Icc a b → ∀ (A : ℝ), 0 ≤ A →
      Analysis.cnorm m (fun x ↦ iteratedDerivWithin n (fun s ↦ om s x) (Icc a b) t) ≤
        ENNReal.ofReal A →
      ∀ c : Fin 2, Analysis.cnorm m (fun y ↦ iteratedDerivWithin n (fun s ↦ D s y c) (Icc a b) t) ≤
        ENNReal.ofReal (2 * (2 * (ℓ' + 1) * A)) := by
  have hsuppC : ∀ s ∈ Icc a b, tsupport (om s) ⊆ Metric.closedBall (0 : R2) ℓ' := by
    intro s hs
    refine closure_minimal (fun y hy ↦ Metric.ball_subset_closedBall ?_) Metric.isClosed_closedBall
    by_contra hy'
    exact hy (hsupp s hs y hy')
  have hK := fun n ↦ biotSavart_iteratedDerivWithin_comm hab om hom ℓ' hsuppC n
  refine ⟨fun c ↦ ?_, fun n m t ht A hA hrow c ↦ ?_⟩
  · refine ((hK 0).1 c).neg.congr ?_
    rintro ⟨s, y⟩ ⟨hs, -⟩
    change D s y c = -(biotSavart (om s) y c)
    rw [hD s hs y, PiLp.neg_apply]
  · set F : R2 → ℝ := fun x ↦ iteratedDerivWithin n (fun s ↦ om s x) (Icc a b) t
    have hFs : ContDiff ℝ ∞ F := timeRows_mul_fun_aux_xsmooth hab om hom n t ht
    have hFz : ∀ y, y ∉ Metric.closedBall (0 : R2) ℓ' → F y = 0 := fun y hy ↦
      iteratedDerivWithin_eq_zero_of_eqOn_zero ht n
        (fun s hs ↦ hsupp s hs y fun h ↦ hy (Metric.ball_subset_closedBall h))
    have hFT : tsupport F ⊆ Metric.ball (0 : R2) (ℓ' + 1) := by
      refine (closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall).trans
        (Metric.closedBall_subset_ball (by linarith : ℓ' < ℓ' + 1))
      by_contra hy'
      exact hy (hFz y hy')
    have hvel := velCnorm_biotSavart_le F hFs (ℓ' + 1) (by linarith) hFT m A hA hrow
    have hfun : (fun y ↦ iteratedDerivWithin n (fun s ↦ D s y c) (Icc a b) t) = fun y ↦
        (-1 : ℝ) * biotSavart F y c := by
      funext y
      have hcongr : iteratedDerivWithin n (fun s ↦ D s y c) (Icc a b) t =
          iteratedDerivWithin n (fun s ↦ -(biotSavart (om s) y c)) (Icc a b) t :=
        iteratedDerivWithin_congr (fun s hs ↦ by
          show D s y c = _; rw [hD s hs y, PiLp.neg_apply]) ht
      rw [hcongr, iteratedDerivWithin_fun_neg, ((hK n).2 t ht y c)]
      ring
    rw [hfun, ← Analysis.cnormOn_univ]
    have hcomp : Analysis.cnorm m (fun y ↦ biotSavart F y c) ≤
        ENNReal.ofReal (2 * (2 * (ℓ' + 1) * A)) := by
      refine le_trans ?_ hvel
      unfold velCnorm
      fin_cases c
      · exact le_self_add
      · exact le_add_self
    have h := BoussinesqBlowup.Evolution.cnormOn_const_mul_le (S := univ) (-1 : ℝ)
      (by rw [Analysis.cnormOn_univ]; exact hcomp)
    simpa using h

/-- Arithmetic for `time_rates_force_good_leak_aux_Drows`: collects the realized packet bound of the
remainder, with the phase rate `rowG c (j + 1) (L + P²)` and gauge-bounded constants, into one
constant times powers of the gauge `Γ` and of `LQ1`, times `G0 N^m qM (N12 L + ρ)^n`. -/
private theorem time_rates_force_good_leak_aux_Darith (m n imax jtop eHs j : ℕ) (hn : n ≤ jtop)
    (hj : j + 1 ≤ jtop) (hm : m ≤ imax)
    (Crp : ℕ → ℝ) (hCrp1 : ∀ n, 1 ≤ Crp n) (hCrpm : ∀ n n', n ≤ n' → Crp n ≤ Crp n')
    (c : ℝ) (hc1 : 1 ≤ c)
    (CHs : ℝ) (hCHs0 : 0 ≤ CHs) (Γ : ℝ) (hΓ1 : 1 ≤ Γ) (LQ1 : ℝ) (hLQ1 : 1 ≤ LQ1) (N : ℝ)
    (hN : 0 < N) (N12 : ℝ)
    (hN12 : 1 ≤ N12) (L : ℝ) (hL1 : 1 ≤ L) (P : ℝ) (hP1 : 1 ≤ P) (hPΓ : P ≤ Γ) (hP2L : P ^ 2 ≤ L)
    (γ : ℝ) (hγ0 : 0 ≤ γ)
    (hγΓ : γ ≤ Γ) (ρ : ℝ) (hρ : 0 ≤ ρ) (G0 : ℝ) (hG0 : 0 ≤ G0) (qM : ℝ) (hqM : 0 ≤ qM) (Bγ : ℝ)
    (hBγ0 : 0 ≤ Bγ)
    (hBγle : Bγ ≤ (2 + 2 * c) * Γ ^ 2) (ℓ' : ℝ) (hℓ1 : ℓ' ≤ 1)
    (Θ : ℝ) (hΘ : Θ = rowG c (j + 1) * (L + P ^ 2))
    (A' : ℝ) (hA' : A' = CHs * Bγ ^ eHs * ((jtop : ℝ) + 1) * G0 * LQ1 * qM)
    (Tph : ℝ) (hTph : Tph = N12 * LQ1 * γ * (Γ ^ 2 + 1) * (L + P ^ 2))
    (RP : ℝ) (hRP : RP = Crp (n + m) * LQ1 * (N * LQ1 * (Γ ^ 2 + 1)) ^ m *
      (((n : ℝ) + 1) * A' * (Tph + (ρ + P * Θ)) ^ n)) :
    2 * (2 * (ℓ' + 1) * (RP + RP)) ≤
      (16 * Crp (jtop + imax) * 2 ^ imax * ((jtop : ℝ) + 1) ^ 2 * CHs * (2 + 2 * c) ^ eHs *
        (6 * rowG c jtop) ^ jtop) *
        Γ ^ (3 * imax + 2 * eHs + 4 * jtop + 2) * LQ1 ^ (3 * imax + 2 * eHs + 4 * jtop + 2) *
          G0 * N ^ m * qM *
        (N12 * L + ρ) ^ n := by
  have hc0 : 0 ≤ c := by linarith
  have hLQ0 : 0 ≤ LQ1 := by linarith
  have hrow1 : (1 : ℝ) ≤ rowG c jtop := one_le_pow₀ hc1
  have hrow0 : (0 : ℝ) ≤ rowG c jtop := by linarith
  have hrowj : rowG c (j + 1) ≤ rowG c jtop :=
    pow_le_pow_right₀ hc1 (Nat.pow_le_pow_left (by omega) 2)
  have hΘ0 : 0 ≤ Θ := by rw [hΘ]; have : 0 ≤ rowG c (j + 1) := pow_nonneg hc0 _; positivity
  have hA'0 : 0 ≤ A' := by rw [hA']; positivity
  have hTph0 : 0 ≤ Tph := by rw [hTph]; positivity
  have hC0 : 0 ≤ Crp (n + m) := le_trans zero_le_one (hCrp1 _)
  have hRP0 : 0 ≤ RP := by rw [hRP]; positivity
  have h16 : 2 * (2 * (ℓ' + 1) * (RP + RP)) ≤ 16 * RP := by
    have hl2 : ℓ' + 1 ≤ 2 := by linarith
    calc 2 * (2 * (ℓ' + 1) * (RP + RP)) = 8 * (ℓ' + 1) * RP := by ring
      _ ≤ 8 * 2 * RP :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl2 (by norm_num)) hRP0
      _ = 16 * RP := by ring
  refine h16.trans ?_
  have h1 : Crp (n + m) ≤ Crp (jtop + imax) := hCrpm _ _ (by omega)
  have hΓ21 : 1 ≤ Γ ^ 2 := one_le_pow₀ hΓ1
  have h2 : (N * LQ1 * (Γ ^ 2 + 1)) ^ m ≤ N ^ m * (2 * LQ1 * Γ ^ 2) ^ imax := by
    rw [show N * LQ1 * (Γ ^ 2 + 1) = N * (LQ1 * (Γ ^ 2 + 1)) by ring, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hN.le _)
    have hb : LQ1 * (Γ ^ 2 + 1) ≤ 2 * LQ1 * Γ ^ 2 := by
      have : Γ ^ 2 + 1 ≤ 2 * Γ ^ 2 := by linarith
      calc LQ1 * (Γ ^ 2 + 1) ≤ LQ1 * (2 * Γ ^ 2) := mul_le_mul_of_nonneg_left this hLQ0
        _ = 2 * LQ1 * Γ ^ 2 := by ring
    have h1b : 1 ≤ 2 * LQ1 * Γ ^ 2 := by linarith
    calc (LQ1 * (Γ ^ 2 + 1)) ^ m ≤ (2 * LQ1 * Γ ^ 2) ^ m := pow_le_pow_left₀ (by positivity) hb m
      _ ≤ (2 * LQ1 * Γ ^ 2) ^ imax := pow_le_pow_right₀ h1b hm
  have h3 : (n : ℝ) + 1 ≤ (jtop : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
  have h4 : A' ≤ CHs * ((2 + 2 * c) * Γ ^ 2) ^ eHs * ((jtop : ℝ) + 1) * G0 * LQ1 * qM := by
    rw [hA']
    have hB : Bγ ^ eHs ≤ ((2 + 2 * c) * Γ ^ 2) ^ eHs := pow_le_pow_left₀ hBγ0 hBγle _
    gcongr
  set W : ℝ := 6 * rowG c jtop * Γ ^ 3 * LQ1 with hW
  have hΓ3 : Γ ≤ Γ ^ 3 := le_self_pow₀ hΓ1 (by norm_num)
  have hW1 : 1 ≤ W := by
    have h6 : (1 : ℝ) ≤ 6 * rowG c jtop := by linarith
    have : (1 : ℝ) ≤ Γ ^ 3 := le_trans hΓ1 hΓ3
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ 6 * rowG c jtop * Γ ^ 3 * LQ1 := by gcongr
  have hL2 : L + P ^ 2 ≤ 2 * L := by linarith
  have h5a : Tph ≤ 4 * rowG c jtop * Γ ^ 3 * LQ1 * (N12 * L) := by
    rw [hTph]
    calc N12 * LQ1 * γ * (Γ ^ 2 + 1) * (L + P ^ 2) ≤
          N12 * LQ1 * Γ * (2 * Γ ^ 2) * (2 * L) := by gcongr; linarith
      _ = 4 * 1 * Γ ^ 3 * LQ1 * (N12 * L) := by ring
      _ ≤ 4 * rowG c jtop * Γ ^ 3 * LQ1 * (N12 * L) := by gcongr
  have h5b : P * Θ ≤ 2 * rowG c jtop * Γ ^ 3 * LQ1 * (N12 * L) := by
    rw [hΘ]
    calc P * (rowG c (j + 1) * (L + P ^ 2)) ≤ Γ ^ 3 * (rowG c jtop * (2 * L)) :=
          mul_le_mul (hPΓ.trans hΓ3) (mul_le_mul hrowj hL2 (by positivity) hrow0)
            (mul_nonneg (pow_nonneg hc0 _) (by positivity)) (by positivity)
      _ = 2 * rowG c jtop * Γ ^ 3 * 1 * (1 * L) := by ring
      _ ≤ 2 * rowG c jtop * Γ ^ 3 * LQ1 * (N12 * L) := by gcongr
  have h5c : Tph + (ρ + P * Θ) ≤ W * (N12 * L + ρ) := by
    have hρW : ρ ≤ W * ρ := le_mul_of_one_le_left hρ hW1
    calc Tph + (ρ + P * Θ) ≤ 4 * rowG c jtop * Γ ^ 3 * LQ1 * (N12 * L) +
          (W * ρ + 2 * rowG c jtop * Γ ^ 3 * LQ1 * (N12 * L)) :=
          add_le_add h5a (add_le_add hρW h5b)
      _ = W * (N12 * L + ρ) := by rw [hW]; ring
  have hX0 : 0 ≤ N12 * L + ρ := by positivity
  have h5 : (Tph + (ρ + P * Θ)) ^ n ≤ W ^ jtop * (N12 * L + ρ) ^ n := by
    calc (Tph + (ρ + P * Θ)) ^ n ≤ (W * (N12 * L + ρ)) ^ n := pow_le_pow_left₀ (by positivity) h5c n
      _ = W ^ n * (N12 * L + ρ) ^ n := mul_pow _ _ _
      _ ≤ W ^ jtop * (N12 * L + ρ) ^ n :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hW1 hn) (pow_nonneg hX0 _)
  have hCtop0 : 0 ≤ Crp (jtop + imax) := le_trans zero_le_one (hCrp1 _)
  obtain ⟨c2, hc2⟩ : ∃ x : ℝ, x = 2 + 2 * c := ⟨_, rfl⟩
  have hc20 : 0 ≤ c2 := by rw [hc2]; linarith
  rw [← hc2] at hBγle h4 ⊢
  calc 16 * RP = 16 * (Crp (n + m) * LQ1 * (N * LQ1 * (Γ ^ 2 + 1)) ^ m *
        (((n : ℝ) + 1) * A' * (Tph + (ρ + P * Θ)) ^ n)) := by
        linarith
    _ ≤ 16 * (Crp (jtop + imax) * LQ1 * (N ^ m * (2 * LQ1 * Γ ^ 2) ^ imax) *
        (((jtop : ℝ) + 1) * (CHs * (c2 * Γ ^ 2) ^ eHs * ((jtop : ℝ) + 1) * G0 * LQ1 * qM) *
          (W ^ jtop * (N12 * L + ρ) ^ n))) := by gcongr
    _ = (16 * Crp (jtop + imax) * 2 ^ imax * ((jtop : ℝ) + 1) ^ 2 * CHs * c2 ^ eHs *
        (6 * rowG c jtop) ^ jtop) *
          Γ ^ (2 * imax + 2 * eHs + 3 * jtop) * LQ1 ^ (imax + jtop + 2) * G0 * N ^ m * qM *
            (N12 * L + ρ) ^ n := by
        ring
    _ ≤ _ := by
        have e1 : Γ ^ (2 * imax + 2 * eHs + 3 * jtop) ≤ Γ ^ (3 * imax + 2 * eHs + 4 * jtop + 2) :=
          pow_le_pow_right₀ hΓ1 (by omega)
        have e2 : LQ1 ^ (imax + jtop + 2) ≤ LQ1 ^ (3 * imax + 2 * eHs + 4 * jtop + 2) :=
          pow_le_pow_right₀ hLQ1 (by omega)
        gcongr

/-- Makes the remainder rows uniform in the harmonic `l ≤ LQ1`: the bound for harmonic `l` with
constants `CH1 ≤ CHs`, `e1 ≤ es` and `j1 ≤ jtop1` is at most the same bound with the larger
constants, `LQ1` in place of `l` and `(λ/N)^M1` in place of `(λ/(Nl))^M1`. -/
private theorem time_rates_force_good_leak_aux_Hunif (CH1 CHs B : ℝ) (e1 es : ℕ) (hCH : CH1 ≤ CHs)
    (hCHs0 : 0 ≤ CHs) (hB1 : 1 ≤ B)
    (he : e1 ≤ es) (j1 jtop1 : ℝ) (hj0 : 0 ≤ j1) (hj : j1 ≤ jtop1) (G0 l LQ1 : ℝ) (hG0 : 0 ≤ G0)
    (hl1 : 1 ≤ l) (hlL : l ≤ LQ1)
    (R : ℝ) (hR : 0 ≤ R) (i : ℕ) (lam N : ℝ) (hlam0 : 0 ≤ lam) (hN : 0 < N) (M1 m : ℕ) :
    CH1 * B ^ e1 * (j1 * (G0 * l) * R ^ i) * (lam / (N * l)) ^ M1 * lam ^ m ≤
      (CHs * B ^ es * jtop1 * G0 * LQ1 * (lam / N) ^ M1 * R ^ i) * lam ^ m := by
  have hB0 : 0 ≤ B := by linarith
  have hl0 : 0 < l := by linarith
  have hLQ0 : 0 ≤ LQ1 := by linarith
  have hjtop0 : 0 ≤ jtop1 := hj0.trans hj
  have h12 : CH1 * B ^ e1 ≤ CHs * B ^ es :=
    mul_le_mul hCH (pow_le_pow_right₀ hB1 he) (pow_nonneg hB0 _) hCHs0
  have h3 : j1 * (G0 * l) * R ^ i ≤ jtop1 * (G0 * LQ1) * R ^ i :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul hj (mul_le_mul_of_nonneg_left hlL hG0) (by positivity) (hj0.trans hj))
      (pow_nonneg hR _)
  have hq : lam / (N * l) ≤ lam / N :=
    div_le_div_of_nonneg_left hlam0 hN (le_mul_of_one_le_right hN.le hl1)
  have hq0 : 0 ≤ lam / (N * l) := div_nonneg hlam0 (mul_pos hN hl0).le
  have h4 : (lam / (N * l)) ^ M1 ≤ (lam / N) ^ M1 := pow_le_pow_left₀ hq0 hq _
  have h123 : CH1 * B ^ e1 * (j1 * (G0 * l) * R ^ i) ≤
      CHs * B ^ es * (jtop1 * (G0 * LQ1) * R ^ i) :=
    mul_le_mul h12 h3 (by positivity) (by positivity)
  have h1234 : CH1 * B ^ e1 * (j1 * (G0 * l) * R ^ i) * (lam / (N * l)) ^ M1 ≤
      CHs * B ^ es * (jtop1 * (G0 * LQ1) * R ^ i) * (lam / N) ^ M1 :=
    mul_le_mul h123 h4 (pow_nonneg hq0 _) (by positivity)
  calc CH1 * B ^ e1 * (j1 * (G0 * l) * R ^ i) * (lam / (N * l)) ^ M1 * lam ^ m
      ≤ CHs * B ^ es * (jtop1 * (G0 * LQ1) * R ^ i) * (lam / N) ^ M1 * lam ^ m :=
        mul_le_mul_of_nonneg_right h1234 (pow_nonneg hlam0 _)
    _ = _ := by ring

/-- Time rows of the velocity error of a presentation. There are constants `CD`, `eD` and a
threshold such that, for a layer above it with `M = Mq`, the gauge, stage and amplitude hypotheses,
potential theory and background time data of order `j` with `j + 1 ≤ jtop`, the following holds for
any presentation `Q` whose vorticity has no harmonic 0 and envelope time rows `Gq i t · l` on the
ball of radius `γ* ℓ`, with `Gq i t ≤ G0(t) ρ^i`. The exact minus the approximate velocity of `Q` is
jointly smooth, and for `n ≤ j + 1` and `m + 2Mq + 2 ≤ imax` the `n`-th time derivative of each
component has `C^m` norm at most
`CD gauge^eD (Q.om.L + 1)^eD G0(t) N^m (N^(2β)/N)^(Mq+1) (N^(1-2β) L + ρ)^n`. -/
theorem time_rates_force_good_leak_aux_Drows (β Cg : ℝ) (imax Mq jtop : ℕ) :
    ∃ CD : ℝ, 0 ≤ CD ∧ ∃ eD : ℕ, ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N → p.M = Mq →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R → PotentialTheoryR2 →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L → j + 1 ≤ jtop →
      ∀ (Q : Pres2) (Gq : ℕ → ℝ → ℝ) (G0 : ℝ → ℝ) (ρ : ℝ), 0 ≤ ρ → (∀ t, 0 ≤ G0 t) →
      (∀ i t, 0 ≤ Gq i t) → (∀ i ≤ j + 1, ∀ t ∈ Icc B.tIn B.τ, Gq i t ≤ G0 t * ρ ^ i) →
      (∀ (q : Fin 2) (s : ℝ), Q.om.g 0 q s = fun _ ↦ 0) →
      (∀ (l : ℕ), 1 ≤ l → ∀ (q : Fin 2),
        EnvTimeRows (Icc B.tIn B.τ) (Q.om.g l q) (p.gammaStar * p.ell)
        (fun i t ↦ Gq i t * l) (p.N ^ (2 * p.β)) (p.N * l) (j + 1) imax) →
      (∀ c : Fin 2, EnvSmooth (Icc B.tIn B.τ) (fun s y ↦
        (Def46.uEx R p.N Q s y - Def46.uMf R p.N Q s y) c)) ∧
      ∀ n ≤ j + 1, ∀ (m : ℕ), m + 2 * Mq + 2 ≤ imax → ∀ t ∈ Icc B.tIn B.τ, ∀ c : Fin 2,
        Analysis.cnorm m (fun y ↦ iteratedDerivWithin n (fun s ↦
          (Def46.uEx R p.N Q s y - Def46.uMf R p.N Q s y) c)
            (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (CD * p.gauge Cg ^ eD * ((Q.om.L : ℝ) + 1) ^ eD * G0 t * p.N ^ m *
            (p.N ^ (2 * p.β) / p.N) ^ (Mq + 1) * (p.N ^ (1 - 2 * p.β) * L + ρ) ^ n) := by
  classical
  by_cases hβ0 : 0 < β
  swap
  · exact ⟨0, le_rfl, 0, 0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ0⟩
  obtain ⟨Crp, hCrp1, hCrpm, N₂, hrp⟩ := timeRows_realPacket β Cg
  obtain ⟨c, hc1, N₃, hpf⟩ := timeRows_phaseFactors β Cg
  obtain ⟨N₁, hphase⟩ := phaseHyp_of_gaugeHyp β Cg
  choose CH hCH0 eH hCH using fun jm ↦ time_rates_force_good_leak_aux_Hrows_geo jm imax Mq
  obtain ⟨N₄, habs⟩ := polylog_absorb 1 (max Cg 0) (2 * β) (by linarith)
  obtain ⟨CHs, hCHs⟩ : ∃ x : ℝ, x = ∑ jm ∈ Finset.range (jtop + 1), CH jm := ⟨_, rfl⟩
  obtain ⟨eHs, heHs⟩ : ∃ x : ℕ, x = ∑ jm ∈ Finset.range (jtop + 1), eH jm := ⟨_, rfl⟩
  have hCHs0 : 0 ≤ CHs := by rw [hCHs]; exact Finset.sum_nonneg fun jm _ ↦ hCH0 jm
  have hc0 : 0 ≤ c := by linarith
  have hrowtop0 : 0 ≤ rowG c jtop := pow_nonneg hc0 _
  refine ⟨16 * Crp (jtop + imax) * 2 ^ imax * ((jtop : ℝ) + 1) ^ 2 * CHs * (2 + 2 * c) ^ eHs *
      (6 * rowG c jtop) ^ jtop,
    by have := hCrp1 (jtop + imax); positivity,
    3 * imax + 2 * eHs + 4 * jtop + 2, max (max N₁ N₂) (max N₃ N₄), ?_⟩
  intro p hpβ hpN hpM κ B R K Nprev hG hS hA hP j L hBg hjt Q Gq G0 ρ hρ hG0 _ hGqle hzero hEnv
  have hN1 : N₁ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hpN
  have hN2 : N₂ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hpN
  have hN3 : N₃ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hpN
  have hN4 : N₄ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hpN
  have hab : B.tIn < B.τ := hS.wf.tIn_lt
  have hNpos := p.N_pos
  have hN1' : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog : 1 ≤ Real.log p.N := by
    have := Real.log_le_log (Real.exp_pos 1) hG.N_ge
    rwa [Real.log_exp] at this
  have hΓ1 : 1 ≤ p.gauge Cg := le_trans hG.Aflat.1 hG.Aflat.2
  have hΓG : p.gauge Cg ≤ Real.log p.N ^ (max Cg 0) :=
    Real.rpow_le_rpow_of_exponent_le hlog (le_max_left _ _)
  have hP1 : 1 ≤ K.P := K.P_one
  have hP0 : 0 ≤ K.P := le_trans zero_le_one hP1
  have hPΓ : K.P ≤ p.gauge Cg := hG.P
  have hPL : K.P ≤ L := hBg.P_le
  have hP2L : K.P ^ 2 ≤ L := hBg.P2_le
  have hL1 : 1 ≤ L := le_trans hP1 hPL
  have hL0 : 0 ≤ L := le_trans zero_le_one hL1
  have hlam1 : 1 ≤ p.N ^ (2 * p.β) := Real.one_le_rpow hN1' (by have := p.β_pos; positivity)
  have hlamN : p.N ^ (2 * p.β) ≤ p.N := by
    have h := Real.rpow_le_rpow_of_exponent_le hN1' (show 2 * p.β ≤ 1 by have := p.β_le; linarith)
    rwa [Real.rpow_one] at h
  have hlam0 : 0 ≤ p.N ^ (2 * p.β) := le_trans zero_le_one hlam1
  have hN12 : 1 ≤ p.N ^ (1 - 2 * p.β) := Real.one_le_rpow hN1' (by have := p.β_le; linarith)
  have hPlam : K.P ≤ p.N ^ (2 * p.β) := by grind
  have hPh : ∀ s ∈ Icc B.tIn B.τ, PhaseHyp (R.X s) Mq p.gammaStar K.CX (p.gammaStar * p.ell) :=
    fun s hs ↦
    (congrArg (fun n ↦ PhaseHyp (R.X s) n p.gammaStar K.CX (p.gammaStar * p.ell)) hpM).mp
      (hphase p hpβ hN1 R K Nprev hG hS s hs)
  clear hphase
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hab.le
  have hγ1 : 1 ≤ p.gammaStar := (hPh B.tIn htIn).one_le_γ
  have hγ0 : 0 ≤ p.gammaStar := le_trans zero_le_one hγ1
  have hγΓ : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have hCX0 : 0 < K.CX := K.CX_pos
  have hCXΓ : K.CX ≤ p.gauge Cg := hG.CX
  have hℓ : 0 < p.gammaStar * p.ell := (hPh B.tIn htIn).ℓ'_pos
  have hℓ1 : p.gammaStar * p.ell ≤ 1 := (hPh B.tIn htIn).ℓ'_le.trans (min_le_left _ _)
  have hMX : ∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ p.gauge Cg ^ 2 := Xt_le_gauge p R K hS hG
  have hMX0 : 0 ≤ p.gauge Cg ^ 2 := by positivity
  obtain ⟨Ξ₀, hΞ⟩ : ∃ x : ℝ, x = c * (1 + |p.gauge Cg ^ 2|) := ⟨_, rfl⟩
  obtain ⟨Θ, hΘ⟩ : ∃ x : ℝ, x = rowG c (j + 1) * (L + K.P ^ 2) := ⟨_, rfl⟩
  have hXr : PhaseTimeRows (Icc B.tIn B.τ) R.X (2 * (p.gammaStar * p.ell)) (j + 1) Ξ₀ K.P Θ := by
    rw [hΞ, hΘ]; exact hpf p hpβ hN3 R K Nprev hG hS hA j L hBg _ hMX hL1
  have hrp' := hrp p hpβ hN2 R K Nprev hG hS hA j L hBg _ hMX
  clear hrp hpf
  obtain ⟨Bγ, hBγ⟩ : ∃ x : ℝ, x = p.gammaStar + K.CX + Ξ₀ := ⟨_, rfl⟩
  have hrow1 : 1 ≤ rowG c (j + 1) := one_le_pow₀ hc1
  have hΞ0 : 0 ≤ Ξ₀ := by rw [hΞ]; positivity
  have hΘ0 : 0 ≤ Θ := by rw [hΘ]; positivity
  have hR0 : 0 ≤ K.P * Θ := mul_nonneg hP0 hΘ0
  have hBγ1 : 1 ≤ Bγ := by rw [hBγ]; linarith only [hγ1, hCX0, hΞ0]
  have hBγ0 : 0 ≤ Bγ := le_trans zero_le_one hBγ1
  have hBγle : Bγ ≤ (2 + 2 * c) * p.gauge Cg ^ 2 := by
    have h1 : |p.gauge Cg ^ 2| = p.gauge Cg ^ 2 := abs_of_nonneg hMX0
    have hΓ21 : 1 ≤ p.gauge Cg ^ 2 := one_le_pow₀ hΓ1
    have hΓ2 : p.gauge Cg ≤ p.gauge Cg ^ 2 := le_self_pow₀ hΓ1 (by norm_num)
    have hcΓ : c ≤ c * p.gauge Cg ^ 2 := le_mul_of_one_le_right hc0 hΓ21
    rw [hBγ, hΞ, h1]; linarith only [hγΓ, hCXΓ, hΓ2, hcΓ, hΓ21]
  obtain ⟨H, hHL1, hHL2, hHom, hHth⟩ : ∃ H : Pres2, H.om.L = Q.om.L ∧ H.th.L = Q.om.L ∧
      (∀ (l : ℕ) (q : Fin 2) (s : ℝ) (x : R2), H.om.g l q s x =
        p.N ^ 2 * gradSq (phiL l (R.X s)) x *
          (parA p.N (phiL l (R.X s)) (Q.om.g l q s) (Mq + 1) x).re) ∧
      (∀ (l : ℕ) (q : Fin 2) (s : ℝ) (x : R2), H.th.g l q s x =
        (-1 : ℝ) * (p.N ^ 2 * gradSq (phiL l (R.X s)) x *
          (parA p.N (phiL l (R.X s)) (Q.om.g l q s) (Mq + 1) x).im)) :=
    ⟨⟨⟨Q.om.L, fun l q s x ↦
        (-1 : ℝ) * (p.N ^ 2 * gradSq (phiL l (R.X s)) x *
          (parA p.N (phiL l (R.X s)) (Q.om.g l q s) (Mq + 1) x).im)⟩,
      ⟨Q.om.L, fun l q s x ↦
        p.N ^ 2 * gradSq (phiL l (R.X s)) x *
          (parA p.N (phiL l (R.X s)) (Q.om.g l q s) (Mq + 1) x).re⟩⟩,
      rfl, rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
  have hH1 : ∀ (l : ℕ), 1 ≤ l → ∀ (q : Fin 2), _ := fun l (hl : 1 ≤ l) q ↦
    hCH (j + 1) hab R.X p.gammaStar K.CX (p.gammaStar * p.ell) Ξ₀ K.P Θ hPh hXr p.N hN1' l
      hl (Q.om.g l q)
      (fun i t ↦ Gq i t * l) (p.N ^ (2 * p.β)) (hEnv l hl q) hPlam (fun t ↦ G0 t * l) ρ hρ
      (fun t ↦ mul_nonneg (hG0 t) (Nat.cast_nonneg l))
      (fun i hi t ht ↦ by
        calc Gq i t * l ≤ G0 t * ρ ^ i * l := mul_le_mul_of_nonneg_right (hGqle i hi t ht)
              (Nat.cast_nonneg l)
          _ = G0 t * l * ρ ^ i := by ring)
  clear hCH
  have hgsl : ∀ (l : ℕ), 1 ≤ l → ∀ (q : Fin 2), ∀ s ∈ Icc B.tIn B.τ,
      ContDiff ℝ ∞ (Q.om.g l q s) ∧ tsupport (Q.om.g l q s) ⊆
        Metric.ball (0 : R2) (p.gammaStar * p.ell) :=
    fun l hl q s hs ↦ timeRows_parA_aux_gslice (hEnv l hl q) s hs
  have hHom0 : ∀ (q : Fin 2), H.om.g 0 q = fun _ _ ↦ 0 := by
    intro q; funext s x; rw [hHom, time_rates_force_good_leak_aux_gs_band0]; ring
  have hHth0 : ∀ (q : Fin 2), H.th.g 0 q = fun _ _ ↦ 0 := by
    intro q; funext s x; rw [hHth, time_rates_force_good_leak_aux_gs_band0]; ring
  have hHomf : ∀ (l : ℕ) (q : Fin 2), H.om.g l q = fun s x ↦
      p.N ^ 2 * gradSq (phiL l (R.X s)) x *
        (parA p.N (phiL l (R.X s)) (Q.om.g l q s) (Mq + 1) x).re := by
    intro l q; funext s x; exact hHom l q s x
  have hHthf : ∀ (l : ℕ) (q : Fin 2), H.th.g l q = fun s x ↦
      (-1 : ℝ) * (p.N ^ 2 * gradSq (phiL l (R.X s)) x *
        (parA p.N (phiL l (R.X s)) (Q.om.g l q s) (Mq + 1) x).im) := by
    intro l q; funext s x; exact hHth l q s x
  have hHsm : ∀ (l : ℕ) (q : Fin 2), EnvSmooth (Icc B.tIn B.τ) (H.th.g l q) ∧
      EnvSmooth (Icc B.tIn B.τ) (H.om.g l q) := by
    intro l q
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · subst h0; rw [hHom0, hHth0]; exact ⟨contDiffOn_const, contDiffOn_const⟩
    · rw [hHomf, hHthf]
      exact ⟨(contDiffOn_const (c := (-1 : ℝ))).mul (hH1 l hpos q).1.2, (hH1 l hpos q).1.1⟩
  have hHsupp : ∀ (l : ℕ) (q : Fin 2), ∀ t ∈ Icc B.tIn B.τ,
      tsupport (H.th.g l q t) ⊆ Metric.ball 0 (p.gammaStar * p.ell) ∧
        tsupport (H.om.g l q t) ⊆ Metric.ball 0 (p.gammaStar * p.ell) := by
    intro l q t ht
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · subst h0; rw [hHom0, hHth0]
      constructor <;> · intro x hx; simp at hx
    · obtain ⟨hs1, hs2⟩ := (hH1 l hpos q).2.1 t ht
      have hg := (hgsl l hpos q t ht).2
      rw [hHomf, hHthf]
      refine ⟨?_, hs1.trans hg⟩
      exact (tsupport_mul_subset_right (f := fun _ ↦ (-1 : ℝ))
        (g := fun x ↦ p.N ^ 2 * gradSq (phiL l (R.X t)) x *
          (parA p.N (phiL l (R.X t)) (Q.om.g l q t) (Mq + 1) x).im)).trans
        (hs2.trans hg)
  obtain ⟨⟨hOmS, hThS⟩, hvan⟩ := time_rates_force_good_leak_aux_real_smooth R.X hXr.1 p.N H hHsm
  obtain ⟨om, homdef⟩ : ∃ om : ℝ → R2 → ℝ, om = fun s x ↦
      Pres2.realOm R.X p.N H s x + Pres2.realTh R.X p.N H s x := ⟨_, rfl⟩
  have homS : EnvSmooth (Icc B.tIn B.τ) om := by rw [homdef]; exact hOmS.add hThS
  have homz : ∀ s ∈ Icc B.tIn B.τ, ∀ y, y ∉ Metric.ball (0 : R2) (p.gammaStar * p.ell) →
      om s y = 0 := by
    intro s hs y hy
    obtain ⟨h1, h2⟩ := hvan _ hHsupp s hs y hy
    rw [homdef]; change Pres2.realOm R.X p.N H s y + Pres2.realTh R.X p.N H s y = 0
    rw [h1, h2, add_zero]
  have hDid : ∀ s ∈ Icc B.tIn B.τ, ∀ y,
      (fun s y ↦ Def46.uEx R p.N Q s y - Def46.uMf R p.N Q s y) s y = -biotSavart (om s) y := by
    intro s hs y
    have huM : uMfun p.M R.X p.N Q.om s = uMfun Mq R.X p.N Q.om s :=
      congrArg (fun n ↦ uMfun n R.X p.N Q.om s) hpM
    obtain ⟨-, -, -, hid⟩ := time_rates_force_good_leak_aux_identity R.X s Mq p.gammaStar K.CX
        (p.gammaStar * p.ell)
      (hPh s hs) p.N hN1' Q (fun q ↦ hzero q s) (fun l hl _ q ↦ (hgsl l hl q s hs).1)
        (fun l hl _ q ↦ (hgsl l hl q s hs).2)
    have hfun : (fun x ↦ ∑ l ∈ Finset.range (Q.om.L + 1), ∑ q : Fin 2,
        rK p.N (phiL l (R.X s)) (Analysis.slotPhase q) (Q.om.g l q s) Mq x) = om s := by
      rw [homdef]
      exact funext fun x ↦ time_rates_force_good_leak_aux_rsum_eq R.X p.N Q H Mq s hHL1 hHL2
          (fun l q x ↦ hHom l q s x)
        (fun l q x ↦ hHth l q s x) x
    change biotSavart (Pres2.realOm R.X p.N Q s) y - uMfun p.M R.X p.N Q.om s y = _
    rw [huM, hid y, hfun]
  obtain ⟨hDsm, hDrows⟩ := time_rates_force_good_leak_aux_Dcomp hab om homS
      (p.gammaStar * p.ell) hℓ homz
    (fun s y ↦ Def46.uEx R p.N Q s y - Def46.uMf R p.N Q s y) hDid
  refine ⟨hDsm, ?_⟩
  intro n hn m hm t ht cc
  have hkmax : 2 * Mq + 2 ≤ imax := by omega
  have hmk : m ≤ imax - (2 * Mq + 2) := by omega
  obtain ⟨aH, haH⟩ : ∃ aH : ℕ → ℝ → ℝ, ∀ i t', aH i t' = CHs * Bγ ^ eHs * ((jtop : ℝ) + 1) * G0 t' *
      ((Q.om.L : ℝ) + 1) *
      (p.N ^ (2 * p.β) / p.N) ^ (Mq + 1) * (ρ + K.P * Θ) ^ i := ⟨fun i t' ↦ _, fun _ _ ↦ rfl⟩
  have haH0 : ∀ i t', 0 ≤ aH i t' := by intro i t'; rw [haH]; have := hG0 t'; positivity
  have hjmem : j + 1 ∈ Finset.range (jtop + 1) := Finset.mem_range.mpr (by omega)
  have hCHle : CH (j + 1) ≤ CHs := by rw [hCHs]; exact Finset.single_le_sum (fun k _ ↦ hCH0 k) hjmem
  have heHle : eH (j + 1) ≤ eHs := by
    rw [heHs]; exact Finset.single_le_sum (fun k _ ↦ Nat.zero_le (eH k)) hjmem
  have hHrows : ∀ i ≤ j + 1, ∀ m' ≤ imax - (2 * Mq + 2), ∀ t' ∈ Icc B.tIn B.τ,
      ∀ (l : ℕ) (q : Fin 2),
      (l ≤ H.th.L → Analysis.cnorm m' (fun x ↦
        iteratedDerivWithin i (fun s ↦ H.th.g l q s x) (Icc B.tIn B.τ) t') ≤
        ENNReal.ofReal (aH i t' * (p.N ^ (2 * p.β)) ^ m')) ∧
      (l ≤ H.om.L → Analysis.cnorm m' (fun x ↦
        iteratedDerivWithin i (fun s ↦ H.om.g l q s x) (Icc B.tIn B.τ) t') ≤
        ENNReal.ofReal (aH i t' * (p.N ^ (2 * p.β)) ^ m')) := by
    intro i hi m' hm' t' ht' l q
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · subst h0
      have hz : Analysis.cnorm m' (fun _ : R2 ↦
          iteratedDerivWithin i (fun _ : ℝ ↦ (0 : ℝ)) (Icc B.tIn B.τ) t') ≤
          ENNReal.ofReal (aH i t' * (p.N ^ (2 * p.β)) ^ m') := by
        have : (fun _ : R2 ↦ iteratedDerivWithin i (fun _ : ℝ ↦ (0 : ℝ)) (Icc B.tIn B.τ) t') =
            fun _ ↦ 0 := by
          norm_num
        rw [this, Analysis.cnorm_zero]; exact bot_le
      rw [hHom0, hHth0]; exact ⟨fun _ ↦ hz, fun _ ↦ hz⟩
    · have hrows := (hH1 l hpos q).2.2 i hi t' ht' m' (by omega)
      rw [← hBγ] at hrows
      have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hpos
      have hb : ∀ (_ : l ≤ Q.om.L),
          CH (j + 1) * Bγ ^ eH (j + 1) *
            ((((j + 1 : ℕ) : ℝ) + 1) * (G0 t' * l) * (ρ + K.P * Θ) ^ i) *
            (p.N ^ (2 * p.β) / (p.N * l)) ^ (Mq + 1) * (p.N ^ (2 * p.β)) ^ m' ≤
              aH i t' * (p.N ^ (2 * p.β)) ^ m' := by
        intro hlL
        rw [haH]
        exact time_rates_force_good_leak_aux_Hunif (CH (j + 1)) CHs Bγ (eH (j + 1)) eHs hCHle
            hCHs0 hBγ1 heHle _ _
          (by positivity) (by exact_mod_cast Nat.succ_le_succ hjt) (G0 t') l
            ((Q.om.L : ℝ) + 1) (hG0 t') hl1
          ((show (l : ℝ) ≤ Q.om.L by exact_mod_cast hlL).trans (le_add_of_nonneg_right zero_le_one))
            (ρ + K.P * Θ)
          (add_nonneg hρ hR0) i (p.N ^ (2 * p.β)) p.N hlam0 hNpos (Mq + 1) m'
      constructor
      · intro hlL
        rw [hHL2] at hlL
        rw [hHthf]
        have hfun : (fun x ↦ iteratedDerivWithin i (fun s ↦ (-1 : ℝ) *
            (p.N ^ 2 * gradSq (phiL l (R.X s)) x *
              (parA p.N (phiL l (R.X s)) (Q.om.g l q s) (Mq + 1) x).im)) (Icc B.tIn B.τ) t') =
            fun x ↦ (-1 : ℝ) * iteratedDerivWithin i (fun s ↦
              p.N ^ 2 * gradSq (phiL l (R.X s)) x *
                (parA p.N (phiL l (R.X s)) (Q.om.g l q s) (Mq + 1) x).im) (Icc B.tIn B.τ) t' :=
          funext fun x ↦ iteratedDerivWithin_const_mul_field (-1 : ℝ) _
        rw [hfun, ← Analysis.cnormOn_univ]
        have h := BoussinesqBlowup.Evolution.cnormOn_const_mul_le (S := univ) (-1 : ℝ)
          (by rw [Analysis.cnormOn_univ]; exact hrows.2.trans (ENNReal.ofReal_le_ofReal (hb hlL)))
        simpa using h
      · intro hlL
        rw [hHL1] at hlL
        rw [hHomf]
        exact hrows.1.trans (ENNReal.ofReal_le_ofReal (hb hlL))
  obtain ⟨A', hA'⟩ : ∃ x : ℝ, x = CHs * Bγ ^ eHs * ((jtop : ℝ) + 1) * G0 t * ((Q.om.L : ℝ) + 1) *
      (p.N ^ (2 * p.β) / p.N) ^ (Mq + 1) := ⟨_, rfl⟩
  have hLQ0 : 0 ≤ (Q.om.L : ℝ) + 1 :=
    le_trans zero_le_one (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hqM0 : 0 ≤ (p.N ^ (2 * p.β) / p.N) ^ (Mq + 1) := pow_nonneg (div_nonneg hlam0 hNpos.le) _
  have hjtop0 : (0 : ℝ) ≤ (jtop : ℝ) + 1 := by positivity
  have hA'0 : 0 ≤ A' := by
    rw [hA']; exact mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCHs0 (pow_nonneg hBγ0 _)) hjtop0) (hG0 t))
      hLQ0) hqM0
  obtain ⟨Tph, hTph⟩ : ∃ x : ℝ, x = p.N ^ (1 - 2 * p.β) * ((Q.om.L : ℝ) + 1) * p.gammaStar *
      (p.gauge Cg ^ 2 + 1) * (L + K.P ^ 2) :=
    ⟨_, rfl⟩
  have hTph0 : 0 ≤ Tph := by
    rw [hTph]; exact mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (le_trans zero_le_one hN12) hLQ0) hγ0)
      (add_nonneg hMX0 zero_le_one)) (add_nonneg hL0 (pow_nonneg hP0 _))
  have hsumle : ∑ a ∈ Finset.range (n + 1), Tph ^ a * aH (n - a) t ≤
      ((n : ℝ) + 1) * A' * (Tph + (ρ + K.P * Θ)) ^ n :=
    time_rates_force_good_leak_aux_geo1 n (fun i ↦ aH i t) A' (ρ + K.P * Θ) Tph hA'0
      (add_nonneg hρ hR0) hTph0
      (fun i _ ↦ by rw [haH, hA'])
  have hC0 : 0 ≤ Crp (n + m) := le_trans zero_le_one (hCrp1 _)
  have hpre0 : 0 ≤ Crp (n + m) * (((Q.om.L : ℝ) + 1)) *
      (p.N * ((Q.om.L : ℝ) + 1) * (p.gauge Cg ^ 2 + 1)) ^ m :=
    mul_nonneg (mul_nonneg hC0 hLQ0)
      (pow_nonneg (mul_nonneg (mul_nonneg hNpos.le hLQ0) (add_nonneg hMX0 zero_le_one)) _)
  obtain ⟨RP, hRP⟩ : ∃ x : ℝ, x =
      Crp (n + m) * (((Q.om.L : ℝ) + 1)) * (p.N * ((Q.om.L : ℝ) + 1) * (p.gauge Cg ^ 2 + 1)) ^ m *
      (((n : ℝ) + 1) * A' * (Tph + (ρ + K.P * Θ)) ^ n) := ⟨_, rfl⟩
  have hn10 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have hRP0 : 0 ≤ RP := by
    rw [hRP]; exact mul_nonneg hpre0
        (mul_nonneg (mul_nonneg hn10 hA'0) (pow_nonneg (add_nonneg hTph0 (add_nonneg hρ hR0)) _))
  have hfinal := time_rates_force_good_leak_aux_Darith m n imax jtop eHs j (hn.trans hjt) hjt
      (by omega) Crp hCrp1 hCrpm c hc1
    CHs hCHs0 (p.gauge Cg) hΓ1 ((Q.om.L : ℝ) + 1) (le_add_of_nonneg_left (Nat.cast_nonneg _)) p.N
      hNpos (p.N ^ (1 - 2 * p.β))
    hN12 L hL1 K.P hP1 hPΓ hP2L p.gammaStar hγ0 hγΓ ρ hρ (G0 t) (hG0 t)
      ((p.N ^ (2 * p.β) / p.N) ^ (Mq + 1)) hqM0 Bγ hBγ0 hBγle
    (p.gammaStar * p.ell) hℓ1 Θ hΘ A' hA' Tph hTph RP hRP
  obtain ⟨hTh, hOm⟩ := hrp' H (imax - (2 * Mq + 2)) (p.N ^ (2 * p.β)) aH aH hlam1 hlamN haH0 haH0
      hHsm hHrows hHsupp n hn m hmk t ht
  clear hrp' hHrows
  rw [hHL1] at hOm
  rw [hHL2] at hTh
  have hOm' : Analysis.cnorm m (fun x ↦
      iteratedDerivWithin n (fun s ↦ Pres2.realOm R.X p.N H s x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal RP := by
    refine hOm.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hRP, ← hTph]; exact mul_le_mul_of_nonneg_left hsumle hpre0
  have hTh' : Analysis.cnorm m (fun x ↦
      iteratedDerivWithin n (fun s ↦ Pres2.realTh R.X p.N H s x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal RP := by
    refine hTh.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hRP, ← hTph]; exact mul_le_mul_of_nonneg_left hsumle hpre0
  have homrow : Analysis.cnorm m (fun x ↦
      iteratedDerivWithin n (fun s ↦ om s x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (RP + RP) := by
    have hsplit : (fun x ↦ iteratedDerivWithin n (fun s ↦ om s x) (Icc B.tIn B.τ) t) = fun x ↦
        iteratedDerivWithin n (fun s ↦ Pres2.realOm R.X p.N H s x) (Icc B.tIn B.τ) t +
          iteratedDerivWithin n (fun s ↦ Pres2.realTh R.X p.N H s x) (Icc B.tIn B.τ) t := by
      funext x
      have h0 : ContDiffWithinAt ℝ (n : ℕ) (fun s ↦ Pres2.realOm R.X p.N H s x) (Icc B.tIn B.τ) t :=
        ((timeRows_mul_fun_aux_tslice hab _ hOmS x) t ht).of_le (by exact_mod_cast le_top)
      have h1 : ContDiffWithinAt ℝ (n : ℕ) (fun s ↦ Pres2.realTh R.X p.N H s x) (Icc B.tIn B.τ) t :=
        ((timeRows_mul_fun_aux_tslice hab _ hThS x) t ht).of_le (by exact_mod_cast le_top)
      rw [homdef, ← iteratedDerivWithin_fun_add ht (uniqueDiffOn_Icc hab) h0 h1]
    rw [hsplit, ← Analysis.cnormOn_univ]
    refine BoussinesqBlowup.Evolution.cnormOn_add_le isOpen_univ ?_ ?_ hRP0 hRP0 ?_ ?_
    · exact (timeRows_mul_fun_aux_xsmooth hab _ hOmS n t ht).contDiffOn
    · exact (timeRows_mul_fun_aux_xsmooth hab _ hThS n t ht).contDiffOn
    · rw [Analysis.cnormOn_univ]; exact hOm'
    · rw [Analysis.cnormOn_univ]; exact hTh'
  exact (hDrows n m t ht (RP + RP) (add_nonneg hRP0 hRP0) homrow cc).trans
      (ENNReal.ofReal_le_ofReal hfinal)

/-- Time rows of one leak term `u · ∇g`: if the `i`-th time derivatives of `u` have `C^m` norm at
most `U X^i` and those of `g` have `C^(m+1)` norm at most `T X^i` for `i ≤ n`, the `n`-th time
derivative of the advection has `C^m` norm at most `2^(m+n+1) U T X^n`. When `g` vanishes outside
the closed ball of radius `ρ`, the velocity norm of its Biot–Savart velocity is at most `4(ρ + 1)`
times that. -/
theorem time_rates_force_good_leak_aux_term {a b : ℝ} (hab : a < b)
    (u : ℝ → R2 → R2)
    (g : ℝ → R2 → ℝ) (hu : ∀ c : Fin 2, EnvSmooth (Icc a b) (fun s y ↦ u s y c))
    (hg : EnvSmooth (Icc a b) g) (n m : ℕ)
    (U T X : ℝ) (hU : 0 ≤ U) (hT : 0 ≤ T) (hX : 0 ≤ X) (t : ℝ) (ht : t ∈ Icc a b)
    (hub : ∀ c : Fin 2, ∀ i ≤ n,
      Analysis.cnorm m (fun x ↦ iteratedDerivWithin i (fun s ↦ u s x c) (Icc a b) t) ≤
        ENNReal.ofReal (U * X ^ i))
    (hgb : ∀ i ≤ n, Analysis.cnorm (m + 1) (fun x ↦
      iteratedDerivWithin i (fun s ↦ g s x) (Icc a b) t) ≤
      ENNReal.ofReal (T * X ^ i)) :
    Analysis.cnorm m (fun x ↦ iteratedDerivWithin n (fun s ↦ advect (u s) (g s) x) (Icc a b) t) ≤
      ENNReal.ofReal (1 * (2 ^ (m + n + 1) * U * T * X ^ n)) ∧
    ∀ (ρ : ℝ), 0 ≤ ρ → (∀ s ∈ Icc a b, ∀ y, y ∉ Metric.closedBall (0 : R2) ρ → g s y = 0) →
      velCnorm m (biotSavart (fun x ↦
        iteratedDerivWithin n (fun s ↦ advect (u s) (g s) x) (Icc a b) t)) ≤
        ENNReal.ofReal ((4 * (ρ + 1)) * (2 ^ (m + n + 1) * U * T * X ^ n)) := by
  obtain ⟨hsm, hrows⟩ := time_rates_force_good_leak_aux_advect_rows hab u g hu hg n m
      (fun i ↦ U * X ^ i) (fun i ↦ T * X ^ i)
    (fun i ↦ by positivity) (fun i ↦ by positivity) t ht hub hgb
  have hsum : 2 * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * 2 ^ m * (U * X ^ i) *
      (T * X ^ (n - i)) =
      2 ^ (m + n + 1) * U * T * X ^ n := by
    have hterm : ∀ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * 2 ^ m * (U * X ^ i) *
        (T * X ^ (n - i)) =
        (2 ^ m * U * T * X ^ n) * (n.choose i : ℝ) := by
      intro i hi
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have : X ^ i * X ^ (n - i) = X ^ n := by rw [← pow_add, Nat.add_sub_cancel' hi']
      calc (n.choose i : ℝ) * 2 ^ m * (U * X ^ i) * (T * X ^ (n - i)) =
            2 ^ m * U * T * (X ^ i * X ^ (n - i)) * (n.choose i : ℝ) := by
            linarith
        _ = _ := by rw [this]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hbin : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) = 2 ^ n := by
      exact_mod_cast Nat.sum_range_choose n
    rw [hbin, pow_add, pow_add]; ring
  have h1 := hrows n le_rfl
  rw [hsum] at h1
  refine ⟨by rw [one_mul]; exact h1, fun ρ hρ hz ↦ ?_⟩
  have hFs : ContDiff ℝ ∞ (fun x ↦
      iteratedDerivWithin n (fun s ↦ advect (u s) (g s) x) (Icc a b) t) :=
    timeRows_mul_fun_aux_xsmooth hab _ hsm n t ht
  have hFz : ∀ y, y ∉ Metric.closedBall (0 : R2) ρ →
      iteratedDerivWithin n (fun s ↦ advect (u s) (g s) y) (Icc a b) t = 0 :=
    fun y hy ↦ time_rates_force_good_leak_aux_advect_zero u g ρ hz n t ht y hy
  have hFT : tsupport (fun x ↦ iteratedDerivWithin n (fun s ↦ advect (u s) (g s) x) (Icc a b) t) ⊆
      Metric.ball (0 : R2) (ρ + 1) := by
    refine (closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_ball (by linarith : ρ < ρ + 1))
    by_contra hy'
    exact hy (hFz y hy')
  have h := velCnorm_biotSavart_le _ hFs (ρ + 1) (by linarith) hFT m _ (by positivity) h1
  refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)); ring

/-- Arithmetic for the rows of a realized packet with geometric envelope rows `a i' t ≤ A0 ρ^i'`:
the bound `Crp(i + k) LT (N LT (Γ² + 1))^k Σ_c (N12 LT γ (Γ² + 1)(L + P2))^c a(i - c) t` is at most
a constant depending on `itop`, `ktop`, `LT` and `Γ` times `N^k (N12 L + ρ)^i`. -/
theorem time_rates_force_good_leak_aux_rp_bound (Crp : ℕ → ℝ) (hCrp1 : ∀ n, 1 ≤ Crp n)
    (hCrpm : ∀ n n', n ≤ n' → Crp n ≤ Crp n') (a : ℕ → ℝ → ℝ) (A0 ρ t : ℝ) (i k itop ktop : ℕ)
    (hi : i ≤ itop) (hk : k ≤ ktop)
    (N N12 LT γ Γ L P2 : ℝ) (hN : 0 < N) (hN12 : 1 ≤ N12) (hLT : 1 ≤ LT) (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ Γ) (hΓ : 1 ≤ Γ)
    (hL : 1 ≤ L) (hP2 : 0 ≤ P2) (hP2L : P2 ≤ L) (hρ : 0 ≤ ρ) (hA0 : 0 ≤ A0) (ha0 : ∀ i', 0 ≤ a i' t)
    (ha : ∀ i' ≤ i, a i' t ≤ A0 * ρ ^ i') :
    Crp (i + k) * LT * (N * LT * (Γ ^ 2 + 1)) ^ k *
        ∑ c ∈ Finset.range (i + 1), (N12 * LT * γ * (Γ ^ 2 + 1) * (L + P2)) ^ c * a (i - c) t ≤
      (Crp (itop + ktop) * LT * (2 * LT * Γ ^ 2) ^ k * ((itop : ℝ) + 1) * A0 *
        (4 * Γ ^ 3 * LT) ^ itop) * N ^ k * (N12 * L + ρ) ^ i := by
  have hTph0 : 0 ≤ N12 * LT * γ * (Γ ^ 2 + 1) * (L + P2) := by positivity
  have hsum := time_rates_force_good_leak_aux_geo1 i (fun c ↦ a c t) A0 ρ
      (N12 * LT * γ * (Γ ^ 2 + 1) * (L + P2)) hA0 hρ hTph0 ha
  have hW1 : 1 ≤ 4 * Γ ^ 3 * LT := by
    have h3 : 1 ≤ Γ ^ 3 := one_le_pow₀ hΓ
    have : 1 ≤ Γ ^ 3 * LT := one_le_mul_of_one_le_of_one_le h3 hLT
    linarith
  have hTph : N12 * LT * γ * (Γ ^ 2 + 1) * (L + P2) + ρ ≤ (4 * Γ ^ 3 * LT) * (N12 * L + ρ) := by
    have hΓ21 : 1 ≤ Γ ^ 2 := one_le_pow₀ hΓ
    have h1 : N12 * LT * γ * (Γ ^ 2 + 1) * (L + P2) ≤ N12 * LT * Γ * (2 * Γ ^ 2) * (2 * L) := by
      gcongr
      · linarith
      · linarith
    have h2 : ρ ≤ (4 * Γ ^ 3 * LT) * ρ := le_mul_of_one_le_left hρ hW1
    calc N12 * LT * γ * (Γ ^ 2 + 1) * (L + P2) + ρ ≤ N12 * LT * Γ * (2 * Γ ^ 2) * (2 * L) +
          (4 * Γ ^ 3 * LT) * ρ := add_le_add h1 h2
      _ = (4 * Γ ^ 3 * LT) * (N12 * L + ρ) := by ring
  have hX0 : 0 ≤ N12 * L + ρ := by positivity
  have hpow : (N12 * LT * γ * (Γ ^ 2 + 1) * (L + P2) + ρ) ^ i ≤
      (4 * Γ ^ 3 * LT) ^ itop * (N12 * L + ρ) ^ i :=
    calc (N12 * LT * γ * (Γ ^ 2 + 1) * (L + P2) + ρ) ^ i ≤ ((4 * Γ ^ 3 * LT) * (N12 * L + ρ)) ^ i :=
          pow_le_pow_left₀ (by positivity) hTph i
      _ = (4 * Γ ^ 3 * LT) ^ i * (N12 * L + ρ) ^ i := mul_pow _ _ _
      _ ≤ (4 * Γ ^ 3 * LT) ^ itop * (N12 * L + ρ) ^ i :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hW1 hi) (pow_nonneg hX0 _)
  have hk : (N * LT * (Γ ^ 2 + 1)) ^ k ≤ (2 * LT * Γ ^ 2) ^ k * N ^ k := by
    rw [← mul_pow]; apply pow_le_pow_left₀ (by positivity)
    have hΓ21 : 1 ≤ Γ ^ 2 := one_le_pow₀ hΓ
    have : Γ ^ 2 + 1 ≤ 2 * Γ ^ 2 := by linarith
    calc N * LT * (Γ ^ 2 + 1) ≤
          N * LT * (2 * Γ ^ 2) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 2 * LT * Γ ^ 2 * N := by ring
  have hC : Crp (i + k) ≤ Crp (itop + ktop) := hCrpm _ _ (by omega)
  have hi1 : (i : ℝ) + 1 ≤ (itop : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hi
  have hC0 : 0 ≤ Crp (itop + ktop) := le_trans zero_le_one (hCrp1 _)
  calc Crp (i + k) * LT * (N * LT * (Γ ^ 2 + 1)) ^ k *
        ∑ c ∈ Finset.range (i + 1), (N12 * LT * γ * (Γ ^ 2 + 1) * (L + P2)) ^ c * a (i - c) t
      ≤ Crp (itop + ktop) * LT * ((2 * LT * Γ ^ 2) ^ k * N ^ k) *
          (((itop : ℝ) + 1) * A0 * ((4 * Γ ^ 3 * LT) ^ itop * (N12 * L + ρ) ^ i)) := by
        have h0 : 0 ≤ ∑ c ∈ Finset.range (i + 1), (N12 * LT * γ * (Γ ^ 2 + 1) * (L + P2)) ^ c *
            a (i - c) t := by
          exact Finset.sum_nonneg fun c _ ↦ mul_nonneg (pow_nonneg hTph0 _) (ha0 _)
        gcongr
        exact hsum.trans (by gcongr)
    _ = _ := by ring

/-- Power counting for the leak terms: when `m + j' = m₀ ≤ 1/(8β)` and `M + 1 ≥ 1/β²`, the product
`N^m (N^(2β)/N)^(M+1) N^(m+1) N^j' (N N^(-1+β))²` is at most `N^(-3)`. -/
theorem time_rates_force_good_leak_aux_Npow (β : ℝ) (hβ0 : 0 < β) (hβ : β ≤ 1 / 80) (m0 M m j' : ℕ)
    (hmj : m + j' = m0)
    (hm0 : (m0 : ℝ) ≤ 1 / (8 * β)) (hM : 1 / β ^ 2 ≤ (M : ℝ) + 1) (N : ℝ) (hN : 1 ≤ N) :
    N ^ m * (N ^ (2 * β) / N) ^ (M + 1) * N ^ (m + 1) * N ^ j' * (N * N ^ (-1 + β)) *
      (N * N ^ (-1 + β)) ≤ N ^ (-3 : ℝ) := by
  have hN0 : 0 < N := by linarith
  have hexpo := two_m0_add_one_sub_le β hβ0 hβ m0 M hm0 hM
  have hq : N ^ (2 * β) / N = N ^ (2 * β - 1) := by rw [Real.rpow_sub_one hN0.ne']
  have hNb : N * N ^ (-1 + β) = N ^ β := by cas
  rw [hNb, hq, ← Real.rpow_mul_natCast hN0.le, ← Real.rpow_natCast N m,
      ← Real.rpow_natCast N (m + 1),
    ← Real.rpow_natCast N j', ← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0,
      ← Real.rpow_add hN0,
    ← Real.rpow_add hN0]
  apply Real.rpow_le_rpow_of_exponent_le hN
  have hmr : (m : ℝ) + (j' : ℝ) = m0 := by exact_mod_cast hmj
  push_cast
  linarith

/-- Dominates the envelope sizes of the pieces by one geometric row:
`pre (Cωi G^Cωi B^i ϑ N^(2βi)) ≤ pre (Cωm G^Cωm ϑ) (B N^(2β))^i` when `Cωi ≤ Cωm` and `G ≥ 1`. -/
theorem time_rates_force_good_leak_aux_Adom (p : LayerParams) (pre Cωi Cωm G B ϑ : ℝ) (i : ℕ)
    (hpre : 0 ≤ pre) (hC0 : 0 ≤ Cωi)
    (hC : Cωi ≤ Cωm) (hG : 1 ≤ G) (hB : 0 ≤ B) (hϑ : 0 ≤ ϑ) :
    pre * (Cωi * G ^ Cωi * B ^ i * ϑ * lamPow p i) ≤
      pre * (Cωm * G ^ Cωm * ϑ) * (B * p.N ^ (2 * p.β)) ^ i := by
  have hN0 := p.N_pos.le
  have hlam : lamPow p i = (p.N ^ (2 * p.β)) ^ i := by
    unfold lamPow; rw [← Real.rpow_mul_natCast hN0]
  have hGe : G ^ Cωi ≤ G ^ Cωm := Real.rpow_le_rpow_of_exponent_le hG hC
  rw [hlam, mul_pow]
  have h1 : Cωi * G ^ Cωi ≤ Cωm * G ^ Cωm :=
    mul_le_mul hC hGe (Real.rpow_nonneg (by linarith) _) (hC0.trans hC)
  have h2 : Cωi * G ^ Cωi * B ^ i * ϑ * (p.N ^ (2 * p.β)) ^ i ≤
      Cωm * G ^ Cωm * B ^ i * ϑ * (p.N ^ (2 * p.β)) ^ i :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (pow_nonneg hB _)) hϑ)
      (pow_nonneg (Real.rpow_nonneg hN0 _) _)
  calc pre * (Cωi * G ^ Cωi * B ^ i * ϑ * (p.N ^ (2 * p.β)) ^ i) ≤
        pre * (Cωm * G ^ Cωm * B ^ i * ϑ * (p.N ^ (2 * p.β)) ^ i) :=
        mul_le_mul_of_nonneg_left h2 hpre
    _ = pre * (Cωm * G ^ Cωm * ϑ) * (B ^ i * (p.N ^ (2 * p.β)) ^ i) := by ring

/-- Under the gauge hypotheses the growth rate `σ` of the background lies between 0 and the gauge
`(log N)^Cg`. -/
theorem time_rates_force_good_leak_aux_sigma {κ : ℝ} (p : LayerParams) (B : Background)
    (K : S4Const) (Nprev Cg : ℝ)
    (hG : GaugeHyp κ p B K Nprev Cg) : 0 ≤ B.sigma κ ∧ B.sigma κ ≤ p.gauge Cg := by
  obtain ⟨_, hκ, -⟩ := hG.kappa
  obtain ⟨hA1, hA⟩ := hG.Aflat
  have hΓ0 : 0 ≤ p.gauge Cg := le_trans zero_le_one (le_trans hA1 hA)
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  unfold Background.sigma
  calc Real.sqrt (κ * B.Aflat) ≤ Real.sqrt (p.gauge Cg * p.gauge Cg) :=
        Real.sqrt_le_sqrt (mul_le_mul hκ hA (le_trans zero_le_one hA1) hΓ0)
    _ = p.gauge Cg := Real.sqrt_mul_self hΓ0

end Layer
end BoussinesqBlowup
