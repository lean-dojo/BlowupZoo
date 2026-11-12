/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Analysis.DiffToolkit
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

public import BoussinesqBlowup.Original.Layer.TimeRates.T3.PhaseRows.Leibniz

/-!
# Time rows of the velocity amplitudes

For a phase satisfying `PhaseRows0`, the derivatives `∂ⱼ X`, the Laplacian `Δ X`, the squared
gradient `gradSq X` and a smooth family equal to its reciprocal near the origin have time rows
(`PhaseRows0.rows_pdX`, `PhaseRows0.rows_lapX`, `PhaseRows0.rows_gs`, `PhaseRows0.qrows`). By
induction on `k` from the first amplitude `parA 0 = -g / (N² |∇(l X)|²)`, every amplitude of the
local expansion of the velocity has time rows (`timeRows_parA`), the time version of
`exists_cnormOnC_parA_le`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace BoussinesqBlowup
namespace Layer

open PDE

/-- Time rows of `∂ⱼ X` for a phase satisfying `PhaseRows0`. -/
theorem PhaseRows0.rows_pdX {a b : ℝ} (hab : a < b) (X : ℝ → R2 → ℝ) (γ CX ℓ' Ξ₀ μ Θ : ℝ) (jm : ℕ)
    (hX : PhaseRows0 X a b γ CX ℓ')
    (hXr : PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ) (j : Fin 2) :
    ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ (w : List (Fin 2)), ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin n (fun s ↦ pd j (X s) x) (Icc a b) t) y| ≤
        (2 * γ + CX + Ξ₀) * μ ^ w.length * (μ * Θ) ^ n := fun n hn t ht w y hy ↦
  (PhaseRows0.frozen_rowsP hab X γ CX ℓ' Ξ₀ μ Θ jm hX hXr j n hn t ht w y hy).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [hXr.2.2.2.1])
        (le_mul_of_one_le_left (by linarith [hXr.2.2.2.1]) hXr.2.2.1) n)
      (mul_nonneg (by linarith [hX.one_le_γ, hX.CX_pos, hXr.2.1])
          (pow_nonneg (by linarith [hXr.2.2.1]) _)))

/-- Time rows of `Δ X` for a phase satisfying `PhaseRows0`. -/
theorem PhaseRows0.rows_lapX {a b : ℝ} (hab : a < b) (X : ℝ → R2 → ℝ) (γ CX ℓ' Ξ₀ μ Θ : ℝ) (jm : ℕ)
    (hX : PhaseRows0 X a b γ CX ℓ') (hXr : PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ) :
    ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ (w : List (Fin 2)), ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦ lap (X s) x) (Icc a b) t) y| ≤
        2 * (2 * γ + CX + Ξ₀) * μ * μ ^ w.length * (μ * Θ) ^ n := by
  obtain ⟨hXs, hΞ₀, hμ, hΘ, hrows⟩ := hXr
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  intro n hn t ht w y hy
  have hγ := hX.one_le_γ
  have hCX := hX.CX_pos
  have h00 := timeRows_parA_aux_pdw X hXs [0, 0]
  have h11 := timeRows_parA_aux_pdw X hXs [1, 1]
  have hsum : (fun x ↦ iteratedDerivWithin n (fun s ↦ lap (X s) x) (Icc a b) t) =
      fun x ↦ iteratedDerivWithin n (fun s ↦ iteratedPartialDeriv [0, 0] (X s) x) (Icc a b) t +
        iteratedDerivWithin n (fun s ↦ iteratedPartialDeriv [1, 1] (X s) x) (Icc a b) t := by
    funext x
    have hl : (fun s ↦ lap (X s) x) = fun s ↦
        iteratedPartialDeriv [0, 0] (X s) x + iteratedPartialDeriv [1, 1] (X s) x := by
      rfl
    rw [hl]
    exact iteratedDerivWithin_fun_add ht hU
      (((timeRows_mul_fun_aux_tslice hab _ h00 x) t ht).of_le (by exact_mod_cast le_top))
      (((timeRows_mul_fun_aux_tslice hab _ h11 x) t ht).of_le (by exact_mod_cast le_top))
  have c00 : ContDiff ℝ (w.length : ℕ) (fun x ↦
      iteratedDerivWithin n (fun s ↦ iteratedPartialDeriv [0, 0] (X s) x) (Icc a b) t) :=
    (timeRows_mul_fun_aux_xsmooth hab _ h00 n t ht).of_le (by exact_mod_cast le_top)
  have c11 : ContDiff ℝ (w.length : ℕ) (fun x ↦
      iteratedDerivWithin n (fun s ↦ iteratedPartialDeriv [1, 1] (X s) x) (Icc a b) t) :=
    (timeRows_mul_fun_aux_xsmooth hab _ h11 n t ht).of_le (by exact_mod_cast le_top)
  rw [hsum, Analysis.iterPartial_add c00 c11 w le_rfl]
  simp only []
  rw [timeRows_parA_aux_appw hab n t ht w [0, 0] X hXs y,
      timeRows_parA_aux_appw hab n t ht w [1, 1] X hXs y]
  have hone : ∀ (v : List (Fin 2)), v.length = w.length + 2 →
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n (fun s ↦ X s x) (Icc a b) t) y| ≤
        (2 * γ + CX + Ξ₀) * μ * μ ^ w.length * (μ * Θ) ^ n := by
    intro v hv
    have hμw : 1 ≤ μ * μ ^ w.length := one_le_mul_of_one_le_of_one_le hμ (one_le_pow₀ hμ)
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · subst hn0
      have h0 : (fun x ↦ iteratedDerivWithin 0 (fun s ↦ X s x) (Icc a b) t) = X t := by rfl
      rw [h0]
      have hb := (hX.phase0 t ht).2.1 v (by omega) y hy
      calc |iteratedPartialDeriv v (X t) y| ≤ 2 * γ + CX := hb
        _ ≤ (2 * γ + CX + Ξ₀) * 1 * 1 := by linarith
        _ ≤ (2 * γ + CX + Ξ₀) * (μ * μ ^ w.length) * (μ * Θ) ^ 0 := by rw [pow_zero]; gcongr
        _ = _ := by ring
    · have hb := hrows n hnpos hn t ht v y hy
      rw [hv, show w.length + 2 - 1 = w.length + 1 from rfl] at hb
      calc _ ≤ Ξ₀ * μ ^ (w.length + 1) * Θ ^ n := hb
        _ ≤ (2 * γ + CX + Ξ₀) * μ ^ (w.length + 1) * (μ * Θ) ^ n := by
            have h1 : Ξ₀ ≤ 2 * γ + CX + Ξ₀ := by linarith
            have h2 : Θ ^ n ≤ (μ * Θ) ^ n := pow_le_pow_left₀ (by linarith) (by nlinarith) n
            gcongr
        _ = _ := by ring
  calc |iteratedPartialDeriv (w ++ [0, 0]) (fun x ↦
        iteratedDerivWithin n (fun s ↦ X s x) (Icc a b) t) y +
        iteratedPartialDeriv (w ++ [1, 1]) (fun x ↦
          iteratedDerivWithin n (fun s ↦ X s x) (Icc a b) t) y|
      ≤ (2 * γ + CX + Ξ₀) * μ * μ ^ w.length * (μ * Θ) ^ n + (2 * γ + CX + Ξ₀) * μ * μ ^
        w.length * (μ * Θ) ^ n :=
        (abs_add_le _ _).trans (add_le_add (hone _ (by simp)) (hone _ (by simp)))
    _ = _ := by ring

/-- Time rows of `gradSq X` with the frozen rate `Θ ^ n`. -/
theorem PhaseRows0.frozen_rowsGs {a b : ℝ} (hab : a < b) (X : ℝ → R2 → ℝ)
    (γ CX ℓ' Ξ₀ μ Θ : ℝ) (jm : ℕ)
    (hX : PhaseRows0 X a b γ CX ℓ') (hXr : PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ) :
    EnvSmooth (Icc a b) (fun s x ↦ gradSq (X s) x) ∧
    ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ (w : List (Fin 2)), ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin n (fun s ↦ gradSq (X s) x) (Icc a b) t) y| ≤
        2 ^ (w.length + 1) * 2 ^ n * (2 * γ + CX + Ξ₀) ^ 2 * μ ^ w.length * Θ ^ n := by
  have hXs := hXr.1
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hp0 := timeRows_recip_aux_pd X hXs 0
  have hp1 := timeRows_recip_aux_pd X hXs 1
  have hpp0 : EnvSmooth (Icc a b) (fun s x ↦ pd 0 (X s) x * pd 0 (X s) x) := hp0.mul hp0
  have hpp1 : EnvSmooth (Icc a b) (fun s x ↦ pd 1 (X s) x * pd 1 (X s) x) := hp1.mul hp1
  have hgs : (fun s x ↦ gradSq (X s) x) = fun s x ↦
      pd 0 (X s) x * pd 0 (X s) x + pd 1 (X s) x * pd 1 (X s) x := by
    funext s x; unfold gradSq; ring
  refine ⟨by rw [hgs]; exact hpp0.add hpp1, ?_⟩
  intro n hn t ht w y hy
  have hsq : ∀ j : Fin 2, ∀ w' : List (Fin 2), w'.length ≤ w.length →
      |iteratedPartialDeriv w' (fun x ↦ iteratedDerivWithin n
      (fun s ↦ pd j (X s) x * pd j (X s) x) (Icc a b) t) y| ≤
        2 ^ n * 2 ^ w'.length * (2 * γ + CX + Ξ₀) * (2 * γ + CX + Ξ₀) * μ ^ w'.length * Θ ^ n := by
    intro j w' hw'
    have hrow := PhaseRows0.frozen_rowsP hab X γ CX ℓ' Ξ₀ μ Θ jm hX hXr j
    exact timeRows_recip_aux_leib hab Metric.isOpen_ball (fun s x ↦ pd j (X s) x)
        (fun s x ↦ pd j (X s) x)
      (timeRows_recip_aux_pd X hXs j) (timeRows_recip_aux_pd X hXs j) n w.length
      (2 * γ + CX + Ξ₀) (2 * γ + CX + Ξ₀) μ Θ t ht
      (fun n' hn' v _ z hz ↦ hrow n' (hn'.trans hn) t ht v z hz)
      (fun n' hn' v _ z hz ↦ hrow n' (hn'.trans hn) t ht v z hz) w' hw' y hy
  have hsum : (fun x ↦ iteratedDerivWithin n (fun s ↦ gradSq (X s) x) (Icc a b) t) =
      fun x ↦ iteratedDerivWithin n (fun s ↦ pd 0 (X s) x * pd 0 (X s) x) (Icc a b) t +
        iteratedDerivWithin n (fun s ↦ pd 1 (X s) x * pd 1 (X s) x) (Icc a b) t := by
    funext x
    have hl : (fun s ↦ gradSq (X s) x) = fun s ↦
        pd 0 (X s) x * pd 0 (X s) x + pd 1 (X s) x * pd 1 (X s) x := by
      funext s; unfold gradSq; ring
    rw [hl]
    exact iteratedDerivWithin_fun_add ht hU
      (((timeRows_mul_fun_aux_tslice hab _ hpp0 x) t ht).of_le (by exact_mod_cast le_top))
      (((timeRows_mul_fun_aux_tslice hab _ hpp1 x) t ht).of_le (by exact_mod_cast le_top))
  have c0 : ContDiff ℝ (w.length : ℕ) (fun x ↦
      iteratedDerivWithin n (fun s ↦ pd 0 (X s) x * pd 0 (X s) x) (Icc a b) t) :=
    (timeRows_mul_fun_aux_xsmooth hab _ hpp0 n t ht).of_le (by exact_mod_cast le_top)
  have c1 : ContDiff ℝ (w.length : ℕ) (fun x ↦
      iteratedDerivWithin n (fun s ↦ pd 1 (X s) x * pd 1 (X s) x) (Icc a b) t) :=
    (timeRows_mul_fun_aux_xsmooth hab _ hpp1 n t ht).of_le (by exact_mod_cast le_top)
  rw [hsum, Analysis.iterPartial_add c0 c1 w le_rfl]
  calc |iteratedPartialDeriv w (fun x ↦
        iteratedDerivWithin n (fun s ↦ pd 0 (X s) x * pd 0 (X s) x) (Icc a b) t) y +
        iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin n (fun s ↦ pd 1 (X s) x * pd 1 (X s) x) (Icc a b) t) y|
      ≤ 2 ^ n * 2 ^ w.length * (2 * γ + CX + Ξ₀) * (2 * γ + CX + Ξ₀) * μ ^ w.length * Θ ^ n +
        2 ^ n * 2 ^ w.length * (2 * γ + CX + Ξ₀) * (2 * γ + CX + Ξ₀) * μ ^ w.length * Θ ^ n :=
        (abs_add_le _ _).trans (add_le_add (hsq 0 w le_rfl) (hsq 1 w le_rfl))
    _ = 2 ^ (w.length + 1) * 2 ^ n * (2 * γ + CX + Ξ₀) ^ 2 * μ ^ w.length * Θ ^ n := by
      rw [pow_succ]; ring

/-- Time rows of `gradSq X` for a phase satisfying `PhaseRows0`. -/
theorem PhaseRows0.rows_gs {a b : ℝ} (hab : a < b) (X : ℝ → R2 → ℝ) (γ CX ℓ' Ξ₀ μ Θ : ℝ) (jm : ℕ)
    (hX : PhaseRows0 X a b γ CX ℓ') (hXr : PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ) :
    EnvSmooth (Icc a b) (fun s x ↦ gradSq (X s) x) ∧
    ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ (w : List (Fin 2)), ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin n (fun s ↦ gradSq (X s) x) (Icc a b) t) y| ≤
        2 ^ (w.length + 1) * 2 ^ n * (2 * γ + CX + Ξ₀) ^ 2 * μ ^ w.length * (μ * Θ) ^ n := by
  obtain ⟨hs, hb⟩ := PhaseRows0.frozen_rowsGs hab X γ CX ℓ' Ξ₀ μ Θ jm hX hXr
  refine ⟨hs, fun n hn t ht w y hy ↦ (hb n hn t ht w y hy).trans ?_⟩
  have hμ := hXr.2.2.1
  have hΘ := hXr.2.2.2.1
  exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) hμ) n)
    (mul_nonneg (by positivity) (pow_nonneg (by linarith) _))

/-- A smooth family equal to `(gradSq X)⁻¹` near the origin. -/
theorem PhaseRows0.qfam {a b : ℝ} (X : ℝ → R2 → ℝ) (γ CX ℓ' : ℝ)
    (hX : PhaseRows0 X a b γ CX ℓ') (hXs : EnvSmooth (Icc a b) X) :
    ∃ q : ℝ → R2 → ℝ, EnvSmooth (Icc a b) q ∧
      (∀ t ∈ Icc a b, ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), q t y = (gradSq (X t) y)⁻¹) ∧
      (∀ t ∈ Icc a b, ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), q t y * gradSq (X t) y = 1) ∧
      (∀ t ∈ Icc a b, ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), |q t y| ≤ 9) := by
  have hℓ : 0 < ℓ' := hX.ℓ'_pos
  let χ : ContDiffBump (0 : R2) := ⟨3 / 2 * ℓ', 7 / 4 * ℓ', by positivity, by linarith⟩
  have hp0 := timeRows_recip_aux_pd X hXs 0
  have hp1 := timeRows_recip_aux_pd X hXs 1
  have hgsS : EnvSmooth (Icc a b) (fun s x ↦ gradSq (X s) x) := by
    have : (fun s x ↦ gradSq (X s) x) = fun s x ↦ pd 0 (X s) x ^ 2 + pd 1 (X s) x ^ 2 := by rfl
    rw [this]; exact (hp0.pow 2).add (hp1.pow 2)
  have hpos : ∀ t ∈ Icc a b, ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'), 1 / 9 ≤ gradSq (X t) y :=
    fun t ht ↦ (hX.phase0 t ht).2.2
  refine ⟨fun t y ↦ χ y * (gradSq (X t) y)⁻¹, ?_, ?_, ?_, ?_⟩
  · intro z hz
    by_cases hin : z.2 ∈ Metric.ball (0 : R2) (2 * ℓ')
    · have hsub : Icc a b ×ˢ Metric.ball (0 : R2) (2 * ℓ') ⊆ Icc a b ×ˢ (univ : Set R2) :=
        prod_mono le_rfl (subset_univ _)
      have hsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ χ z.2 * (gradSq (X z.1) z.2)⁻¹)
          (Icc a b ×ˢ Metric.ball (0 : R2) (2 * ℓ')) := by
        refine ((χ.contDiff.comp contDiff_snd).contDiffOn).mul ((hgsS.mono hsub).inv ?_)
        rintro ⟨s, x⟩ ⟨hs, hx⟩
        have := hpos s hs x hx
        change gradSq (X s) x ≠ 0
        linarith
      have hnhds : Icc a b ×ˢ Metric.ball (0 : R2) (2 * ℓ') ∈ 𝓝[Icc a b ×ˢ univ] z := by
        have h1 : (univ : Set ℝ) ×ˢ Metric.ball (0 : R2) (2 * ℓ') ∈ 𝓝 z :=
          (isOpen_univ.prod Metric.isOpen_ball).mem_nhds ⟨mem_univ _, hin⟩
        have h2 : Icc a b ×ˢ (univ : Set R2) ∈ 𝓝[Icc a b ×ˢ univ] z := self_mem_nhdsWithin
        filter_upwards [nhdsWithin_le_nhds h1, h2] with w hw1 hw2
        exact ⟨hw2.1, hw1.2⟩
      exact (hsm z ⟨hz.1, hin⟩).mono_of_mem_nhdsWithin hnhds
    · have hfar : 7 / 4 * ℓ' < ‖z.2‖ := by
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hin; linarith
      have hopen : IsOpen {p : ℝ × R2 | 7 / 4 * ℓ' < ‖p.2‖} :=
        isOpen_lt continuous_const (continuous_norm.comp continuous_snd)
      have hev : (fun z : ℝ × R2 ↦ χ z.2 * (gradSq (X z.1) z.2)⁻¹) =ᶠ[𝓝[Icc a b ×ˢ univ] z]
          fun _ ↦ 0 := by
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hfar)] with p hp
        have hχ : χ p.2 = 0 := by
          have : p.2 ∉ Function.support χ := by
            rw [χ.support_eq, Metric.mem_ball, dist_zero_right, not_lt]
            exact le_of_lt hp
          simpa [Function.mem_support] using this
        simp [hχ]
      have hz0 : χ z.2 * (gradSq (X z.1) z.2)⁻¹ = 0 := by
        have : z.2 ∉ Function.support χ := by
          rw [χ.support_eq, Metric.mem_ball, dist_zero_right, not_lt]; exact le_of_lt hfar
        have hχ : χ z.2 = 0 := by simpa [Function.mem_support] using this
        simp [hχ]
      exact (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev hz0
  · intro t _ y hy
    have h1 : χ y = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    simp only [h1, one_mul]
  · intro t ht y hy
    have h1 : χ y = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    have hp := hpos t ht y (Metric.ball_subset_ball (by linarith) hy)
    have hne : gradSq (X t) y ≠ 0 := by linarith
    simp only [h1, one_mul]
    exact inv_mul_cancel₀ hne
  · intro t ht y hy
    have h1 : χ y = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    have hp := hpos t ht y (Metric.ball_subset_ball (by linarith) hy)
    have hgp : 0 < gradSq (X t) y := by linarith
    simp only [h1, one_mul]
    rw [abs_of_nonneg (inv_nonneg.mpr hgp.le), inv_le_comm₀ hgp (by norm_num)]
    linarith

/-- Time rows of a smooth family equal to `(gradSq X)⁻¹` near the origin. -/
theorem PhaseRows0.qrows (jm m : ℕ) : ∃ Q : ℝ, 0 ≤ Q ∧ ∃ e : ℕ,
    ∀ {a b : ℝ}, a < b → ∀ (X : ℝ → R2 → ℝ) (γ CX ℓ' Ξ₀ μ Θ : ℝ),
      PhaseRows0 X a b γ CX ℓ' → PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ →
      ∃ q : ℝ → R2 → ℝ, EnvSmooth (Icc a b) q ∧
        (∀ t ∈ Icc a b, ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), q t y = (gradSq (X t) y)⁻¹) ∧
        ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ m →
        ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
          |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦ q s x) (Icc a b) t) y| ≤
            Q * (9 * 2 ^ (m + 1) * 2 ^ jm * (2 * γ + CX + Ξ₀) ^ 2) ^ e * μ ^ w.length *
              (μ * Θ) ^ n := by
  obtain ⟨Q, hQ0, e, hQ⟩ := timeRows_recip jm m
  refine ⟨Q, hQ0, e, ?_⟩
  intro a b hab X γ CX ℓ' Ξ₀ μ Θ hX hXr
  have hXs := hXr.1
  have hΞ := hXr.2.1
  have hμ := hXr.2.2.1
  have hΘ := hXr.2.2.2.1
  obtain ⟨q, hqs, hqV, hq1, hq9⟩ := PhaseRows0.qfam X γ CX ℓ' hX hXs
  obtain ⟨hgsS, hgsR⟩ := PhaseRows0.rows_gs hab X γ CX ℓ' Ξ₀ μ Θ jm hX hXr
  refine ⟨q, hqs, hqV, ?_⟩
  have hγ := hX.one_le_γ
  have hCX := hX.CX_pos
  set B : ℝ := 9 * 2 ^ (m + 1) * 2 ^ jm * (2 * γ + CX + Ξ₀) ^ 2 with hB
  have hBφ1 : 1 ≤ 2 * γ + CX + Ξ₀ := by linarith
  have hB9 : 9 ≤ B := by
    have h1 : (1 : ℝ) ≤ 2 ^ (m + 1) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ 2 ^ jm := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ (2 * γ + CX + Ξ₀) ^ 2 := one_le_pow₀ hBφ1
    have : (1 : ℝ) ≤ 2 ^ (m + 1) * 2 ^ jm * (2 * γ + CX + Ξ₀) ^ 2 := by
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ 2 ^ (m + 1) * 2 ^ jm * (2 * γ + CX + Ξ₀) ^ 2 := by gcongr
    rw [hB]
    have h9 := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 9)
    linarith only [h9]
  have hB1 : 1 ≤ B := by linarith
  have hVS : Metric.ball (0 : R2) (3 / 2 * ℓ') ⊆ Metric.ball (0 : R2) (2 * ℓ') :=
    Metric.ball_subset_ball (by
    have := hX.ℓ'_pos; linarith)
  have hfB : ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ m →
      ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
      |iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin n (fun s ↦ gradSq (X s) x) (Icc a b) t) y| ≤
        B * μ ^ w.length * (μ * Θ) ^ n := by
    intro n hn t ht w hw y hy
    refine (hgsR n hn t ht w y (hVS hy)).trans ?_
    have h1 : (2 : ℝ) ^ (w.length + 1) ≤ 2 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ n ≤ 2 ^ jm := pow_le_pow_right₀ (by norm_num) hn
    have hr : 0 ≤ (2 * γ + CX + Ξ₀) ^ 2 * μ ^ w.length * (μ * Θ) ^ n := by positivity
    calc 2 ^ (w.length + 1) * 2 ^ n * (2 * γ + CX + Ξ₀) ^ 2 * μ ^ w.length * (μ * Θ) ^ n
        = (2 ^ (w.length + 1) * 2 ^ n) *
          ((2 * γ + CX + Ξ₀) ^ 2 * μ ^ w.length * (μ * Θ) ^ n) := by ring
      _ ≤ (2 ^ (m + 1) * 2 ^ jm) * ((2 * γ + CX + Ξ₀) ^ 2 * μ ^ w.length * (μ * Θ) ^ n) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity)) hr
      _ ≤ B * μ ^ w.length * (μ * Θ) ^ n := by
          rw [hB]
          have h0 : 0 ≤ 2 ^ (m + 1) * 2 ^ jm * (2 * γ + CX + Ξ₀) ^ 2 * μ ^ w.length * (μ * Θ) ^
              n := by positivity
          linarith only [h0]
  have hq9' : ∀ t ∈ Icc a b, ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), |q t y| ≤ B :=
    fun t ht y hy ↦ (hq9 t ht y hy).trans hB9
  intro n hn t ht w hw y hy
  exact hQ hab q (fun s x ↦ gradSq (X s) x) (Metric.ball (0 : R2) (3 / 2 * ℓ')) B μ (μ * Θ)
      Metric.isOpen_ball
    hqs hgsS hB1 hμ (one_le_mul_of_one_le_of_one_le hμ hΘ) hq1 hq9' hfB n hn t ht w hw y hy

/-- Unpacks envelope time rows: `g` is jointly smooth, `1 ≤ λ ≤ Nl`, `λ ℓ' ≥ 1`, the sizes `G i t`
are nonnegative, every time derivative of order `i ≤ jm` is supported in the ball of radius `ℓ'` and
its space derivatives of order at most `imax` are at most `G i t λ ^ |w|` everywhere. -/
theorem timeRows_parA_aux_grows {a b : ℝ} (hab : a < b) {g : ℝ → R2 → ℝ} {ℓ' : ℝ}
    {G : ℕ → ℝ → ℝ} {lam Nl : ℝ}
    {jm imax : ℕ} (hg : EnvTimeRows (Icc a b) g ℓ' G lam Nl jm imax) :
    EnvSmooth (Icc a b) g ∧ 1 ≤ lam ∧ lam ≤ Nl ∧ 1 ≤ lam * ℓ' ∧
    (∀ i ≤ jm, ∀ t ∈ Icc a b, 0 ≤ G i t) ∧
    (∀ i ≤ jm, ∀ t ∈ Icc a b,
      tsupport (fun x ↦ iteratedDerivWithin i (fun s ↦ g s x) (Icc a b) t) ⊆
        Metric.ball (0 : R2) ℓ') ∧
    (∀ i ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ imax → ∀ z : R2,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin i (fun s ↦ g s x) (Icc a b) t) z| ≤
          G i t * lam ^ w.length) := by
  obtain ⟨hgs, hE⟩ := hg
  have h0 := hE 0 (Nat.zero_le _) a (left_mem_Icc.mpr hab.le)
  refine ⟨hgs, h0.one_le_lam, h0.lam_le, h0.lam_ell, fun i hi t ht ↦ (hE i hi t ht).G0_nonneg,
    fun i hi t ht ↦ (hE i hi t ht).supp, ?_⟩
  intro i hi t ht w hw z
  have hb := (hE i hi t ht).bound w.length hw
  exact Analysis.abs_iterPartial_le_of_cnorm_le
      (by have := (hE i hi t ht).G0_nonneg; have := h0.one_le_lam; positivity) hb w le_rfl z

/-- An envelope family with time rows is, at each time, smooth and supported in the ball of radius
`ℓ'`. -/
theorem timeRows_parA_aux_gslice {a b : ℝ} {g : ℝ → R2 → ℝ} {ℓ' : ℝ} {G : ℕ → ℝ → ℝ} {lam Nl : ℝ}
    {jm imax : ℕ} (hg : EnvTimeRows (Icc a b) g ℓ' G lam Nl jm imax) (t : ℝ) (ht : t ∈ Icc a b) :
    ContDiff ℝ ∞ (g t) ∧ tsupport (g t) ⊆ Metric.ball (0 : R2) ℓ' := by
  have h0 := hg.2 0 (Nat.zero_le _) t ht
  have hfun : (fun x ↦ iteratedDerivWithin 0 (fun s ↦ g s x) (Icc a b) t) = g t := by rfl
  have h1 := h0.smooth; have h2 := h0.supp
  rw [hfun] at h1 h2
  exact ⟨h1, h2⟩

/-- If a family vanishes outside the ball of radius `ℓ'` at all times, every space derivative of
every time derivative of it vanishes outside the ball of radius `3ℓ'/2`. -/
theorem timeRows_parA_aux_offV {a b : ℝ} (h : ℝ → R2 → ℝ) (ℓ' : ℝ) (hℓ : 0 < ℓ')
    (hz : ∀ s ∈ Icc a b, ∀ x : R2, x ∉ Metric.ball (0 : R2) ℓ' → h s x = 0) (n : ℕ) (t : ℝ)
    (ht : t ∈ Icc a b)
    (w : List (Fin 2)) (y : R2) (hy : y ∉ Metric.ball (0 : R2) (3 / 2 * ℓ')) :
    iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦ h s x) (Icc a b) t) y = 0 := by
  set U : Set R2 := {x | ℓ' < ‖x‖} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hyU : y ∈ U := by
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hy
    change ℓ' < ‖y‖; linarith
  have hEq : EqOn (fun x ↦ iteratedDerivWithin n (fun s ↦ h s x) (Icc a b) t)
      (fun _ ↦ (0 : ℝ)) U := by
    intro x hx
    have hxb : x ∉ Metric.ball (0 : R2) ℓ' := by
      rw [Metric.mem_ball, dist_zero_right, not_lt]; exact le_of_lt hx
    change iteratedDerivWithin n (fun s ↦ h s x) (Icc a b) t = 0
    rw [iteratedDerivWithin_congr (f := fun s ↦ h s x)
        (g := fun _ ↦ (0 : ℝ)) (fun s hs ↦ hz s hs x hxb) ht]
    simp
  rw [Evolution.iterPartial_congr hUo hEq w hyU, Analysis.iterPartial_zero]

/-- Two families that agree on an open set `V` at all times have the same mixed time and space
derivatives on `V`. -/
theorem timeRows_parA_aux_onV {a b : ℝ} {V : Set R2} (hV : IsOpen V) (h h' : ℝ → R2 → ℝ)
    (heq : ∀ s ∈ Icc a b, ∀ x ∈ V, h s x = h' s x) (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b)
    (w : List (Fin 2)) (y : R2) (hy : y ∈ V) :
    iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦ h s x) (Icc a b) t) y =
      iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦ h' s x) (Icc a b) t) y := by
  have hEq : EqOn (fun x ↦ iteratedDerivWithin n (fun s ↦ h s x) (Icc a b) t)
      (fun x ↦ iteratedDerivWithin n (fun s ↦ h' s x) (Icc a b) t) V :=
    fun x hx ↦ iteratedDerivWithin_congr (fun s hs ↦ heq s hs x hx) ht
  exact Evolution.iterPartial_congr hV hEq w hy

/-- At each time, the amplitude `parA k` of a phase with `PhaseHyp` and a smooth envelope supported
in the ball of radius `ℓ'` is smooth, so are its real and imaginary parts, both vanish outside that
ball, and `|∇(l X)|² = l² |∇X|²`. -/
private theorem timeRows_parA_aux_slicefacts {a b : ℝ} (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ)
    (hX : ∀ t ∈ Icc a b, PhaseHyp (X t) M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (hl : 1 ≤ l)
    (g : ℝ → R2 → ℝ) (hgs : ∀ t ∈ Icc a b, ContDiff ℝ ∞ (g t))
    (hgsupp : ∀ t ∈ Icc a b, tsupport (g t) ⊆ Metric.ball (0 : R2) ℓ')
    (k : ℕ) (s : ℝ) (hs : s ∈ Icc a b) :
    ContDiff ℝ ∞ (parA N (phiL l (X s)) (g s) k) ∧
    ContDiff ℝ ∞ (fun x ↦ (parA N (phiL l (X s)) (g s) k x).re) ∧
    ContDiff ℝ ∞ (fun x ↦ (parA N (phiL l (X s)) (g s) k x).im) ∧
    (∀ x : R2, x ∉ Metric.ball (0 : R2) ℓ' →
      (parA N (phiL l (X s)) (g s) k x).re = 0 ∧ (parA N (phiL l (X s)) (g s) k x).im = 0) ∧
    (∀ z, gradSq (phiL l (X s)) z = (l : ℝ) ^ 2 * gradSq (X s) z) := by
  obtain ⟨hre, him, hreT, himT⟩ :=
    contDiff_parA_re_im (X s) M γ CX ℓ' (hX s hs) N hN l hl (g s) (hgs s hs) (hgsupp s hs) k
  have hak : ContDiff ℝ ∞ (parA N (phiL l (X s)) (g s) k) := by
    have h' : ContDiff ℝ ∞ (fun x ↦ (((parA N (phiL l (X s)) (g s) k x).re : ℝ) : ℂ) +
        (((parA N (phiL l (X s)) (g s) k x).im : ℝ) : ℂ) * Complex.I) :=
      (Complex.ofRealCLM.contDiff.comp hre).add
        ((Complex.ofRealCLM.contDiff.comp him).mul contDiff_const)
    have : parA N (phiL l (X s)) (g s) k = fun x ↦
        (((parA N (phiL l (X s)) (g s) k x).re : ℝ) : ℂ) +
        (((parA N (phiL l (X s)) (g s) k x).im : ℝ) : ℂ) * Complex.I :=
          funext fun x ↦ (Complex.re_add_im _).symm
    rw [this]; exact h'
  have hXd : Differentiable ℝ (X s) :=
    (timeRows_parA_aux_phase0 X M γ CX ℓ' hX s hs).1.differentiable (by simp)
  refine ⟨hak, hre, him, fun x hx ↦ ?_, fun z ↦ ?_⟩
  · have hx' : x ∉ tsupport (g s) := fun h ↦ hx (hgsupp s hs h)
    exact ⟨image_eq_zero_of_notMem_tsupport (f := fun x ↦ (parA N (phiL l (X s)) (g s) k x).re)
        (fun h ↦ hx' (hreT h)),
      image_eq_zero_of_notMem_tsupport (f := fun x ↦ (parA N (phiL l (X s)) (g s) k x).im)
        (fun h ↦ hx' (himT h))⟩
  · unfold gradSq pd phiL
    rw [fderiv_const_mul (hXd z) (l : ℝ)]
    simp only [smul_apply, smul_eq_mul]; ring

/-- Time rows of the first amplitude `parA 0 = -g / (N² |∇(l X)|²)`: the space derivatives of order
`|w| ≤ imax` of the `n`-th time derivatives of its real and imaginary parts are at most
`C (γ + CX + Ξ₀) ^ e phaseConv G (μ Θ) n t / (N l)² λ ^ |w|` on the ball of radius `2ℓ'`. -/
private theorem timeRows_parA_aux_k0 (jm imax : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ {a b : ℝ}, a < b → ∀ (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' Ξ₀ μ Θ : ℝ),
      (∀ t ∈ Icc a b, PhaseHyp (X t) M γ CX ℓ') → PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : ℝ → R2 → ℝ) (G : ℕ → ℝ → ℝ) (lam : ℝ),
      EnvTimeRows (Icc a b) g ℓ' G lam (N * l) jm imax → μ ≤ lam →
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ imax →
      ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin n (fun s ↦ (parA N (phiL l (X s)) (g s) 0 x).re) (Icc a b) t) y| ≤
          C * (γ + CX + Ξ₀) ^ e * (phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ 0) *
            lam ^ w.length ∧
        |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin n (fun s ↦ (parA N (phiL l (X s)) (g s) 0 x).im) (Icc a b) t) y| ≤
          C * (γ + CX + Ξ₀) ^ e * (phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ 0) *
            lam ^ w.length := by
  obtain ⟨Qr, hQr0, er, hrec⟩ := PhaseRows0.qrows jm imax
  refine ⟨2 ^ imax * (((jm : ℝ) + 1) * 2 ^ jm) * Qr * (36 * 2 ^ (imax + 1) * 2 ^ jm) ^ er,
      by positivity, 2 * er, ?_⟩
  intro a b hab X M γ CX ℓ' Ξ₀ μ Θ hX hXr N hN l hl g G lam hg hμlam n hn t ht w hw y _
  obtain ⟨q, hqs, hqV, hqrows⟩ := hrec hab X γ CX ℓ' Ξ₀ μ Θ (PhaseRows0.of_phaseHyp hab.le hX) hXr
  obtain ⟨hgs, hlam1, _, _, hG0, _, hGrows⟩ := timeRows_parA_aux_grows hab hg
  have hΞ := hXr.2.1
  have hμ := hXr.2.2.1
  have hΘ := hXr.2.2.2.1
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hℓ : 0 < ℓ' := (hX a ha).ℓ'_pos
  have hγ := (hX a ha).one_le_γ
  have hCX := (hX a ha).CX_pos
  have hR0 : 0 ≤ μ * Θ := by nlinarith
  have hgsl := fun s hs ↦ (timeRows_parA_aux_gslice hg s hs)
  have hfacts := fun s hs ↦
      timeRows_parA_aux_slicefacts X M γ CX ℓ' hX N hN l hl g (fun s hs ↦ (hgsl s hs).1)
    (fun s hs ↦ (hgsl s hs).2) 0 s hs
  set V : Set R2 := Metric.ball (0 : R2) (3 / 2 * ℓ')
  have hVo : IsOpen V := Metric.isOpen_ball
  have hpos : ∀ s ∈ Icc a b, ∀ z ∈ V, 0 < gradSq (X s) z := by
    intro s hs z hz
    have := (timeRows_parA_aux_phase0 X M γ CX ℓ' hX s hs).2.2 z
        (Metric.ball_subset_ball (by linarith) hz)
    linarith
  have hGn : ∀ i ≤ n, 0 ≤ G i t := fun i hi ↦ hG0 i (hi.trans hn) t ht
  have hPC0 : 0 ≤ phaseConv G (μ * Θ) n t :=
    Finset.sum_nonneg fun i hi ↦
      mul_nonneg (hGn i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) (pow_nonneg hR0 _)
  have hRHS : 0 ≤ 2 ^ imax * (((jm : ℝ) + 1) * 2 ^ jm) * Qr * (36 * 2 ^ (imax + 1) * 2 ^ jm) ^ er *
      (γ + CX + Ξ₀) ^ (2 * er) *
      (phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ 0) * lam ^ w.length := by
        positivity
  have hv0 :
      (fun x ↦ iteratedDerivWithin n (fun s ↦ (parA N (phiL l (X s)) (g s) 0 x).im) (Icc a b) t) =
      fun _ ↦ (0 : ℝ) := by
    funext x
    have : (fun s ↦ (parA N (phiL l (X s)) (g s) 0 x).im) = fun _ ↦ (0 : ℝ) := by
      funext s
      change (-((g s x : ℂ) / ((N ^ 2 * gradSq (phiL l (X s)) x : ℝ) : ℂ))).im = 0
      rw [← Complex.ofReal_div, ← Complex.ofReal_neg, Complex.ofReal_im]
    rw [this]; simp
  refine ⟨?_, by rw [hv0, Analysis.iterPartial_zero, abs_zero]; exact hRHS⟩
  by_cases hyV : y ∈ V
  swap
  · rw [timeRows_parA_aux_offV _ ℓ' hℓ (fun s hs x hx ↦ ((hfacts s hs).2.2.2.1 x hx).1) n t
        ht w y hyV, abs_zero]
    exact hRHS
  have hid : ∀ s ∈ Icc a b, ∀ z ∈ V, (parA N (phiL l (X s)) (g s) 0 z).re =
      (-(1 / (N * l) ^ 2)) * (g s z * q s z) := by
    intro s hs z hz
    have hne : gradSq (X s) z ≠ 0 := (hpos s hs z hz).ne'
    change (-((g s z : ℂ) / ((N ^ 2 * gradSq (phiL l (X s)) z : ℝ) : ℂ))).re = _
    rw [← Complex.ofReal_div, ← Complex.ofReal_neg, Complex.ofReal_re,
        (hfacts s hs).2.2.2.2 z, hqV s hs z hz]
    field_simp
  rw [timeRows_parA_aux_onV hVo _ _ hid n t ht w y hyV]
  have hgq : EnvSmooth (Icc a b) (fun s x ↦ g s x * q s x) := hgs.mul hqs
  have hcm : ∀ x, iteratedDerivWithin n (fun s ↦
      (-(1 / (N * l) ^ 2)) * (g s x * q s x)) (Icc a b) t =
      (-(1 / (N * l) ^ 2)) * iteratedDerivWithin n (fun s ↦ g s x * q s x) (Icc a b) t := by
    intro x
    exact iteratedDerivWithin_const_mul ht (uniqueDiffOn_Icc hab) _
      (((timeRows_mul_fun_aux_tslice hab _ hgq x) t ht).of_le (by exact_mod_cast le_top))
  rw [show (fun x ↦ iteratedDerivWithin n (fun s ↦
      (-(1 / (N * l) ^ 2)) * (g s x * q s x)) (Icc a b) t) =
      fun x ↦ (-(1 / (N * l) ^ 2)) * iteratedDerivWithin n (fun s ↦ g s x * q s x) (Icc a b)
        t from funext hcm,
    Analysis.iterPartial_const_mul, abs_mul, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N * l) ^ 2)]
  set B : ℝ := 9 * 2 ^ (imax + 1) * 2 ^ jm * (2 * γ + CX + Ξ₀) ^ 2 with hB
  have hL := timeRows_quad_pres_aux_leib2 hab hVo g q hgs hqs n w.length (fun i ↦ G i t) (fun i ↦
      Qr * B ^ er * (μ * Θ) ^ i) lam
    t ht
    (fun n' hn' v hv z _ ↦ hGrows n' (hn'.trans hn) t ht v (hv.trans hw) z)
    (fun n' hn' v hv z hz ↦ by
      have h := hqrows n' (hn'.trans hn) t ht v (hv.trans hw) z hz
      refine h.trans ?_
      have : μ ^ v.length ≤ lam ^ v.length := pow_le_pow_left₀ (by linarith) hμlam _
      calc Qr * B ^ er * μ ^ v.length * (μ * Θ) ^ n' ≤ Qr * B ^ er * lam ^ v.length * (μ * Θ) ^
            n' := by gcongr
        _ = Qr * B ^ er * (μ * Θ) ^ n' * lam ^ v.length := by ring)
    w le_rfl y hyV
  have hconv := timeRows_parA_aux_convGeo n (fun i ↦ G i t) (fun i ↦ Qr * B ^ er * (μ * Θ) ^ i) G 1
      (Qr * B ^ er) (μ * Θ) t
    hGn zero_le_one (by positivity) hR0
    (fun i hi ↦ by
      show G i t ≤ 1 * phaseConv G (μ * Θ) i t
      rw [one_mul]; unfold phaseConv
      have := Finset.single_le_sum (f := fun j ↦ G j t * (μ * Θ) ^ (i - j))
        (fun j hj ↦
          mul_nonneg (hGn j ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans hi))
          (pow_nonneg hR0 _))
        (Finset.mem_range.mpr (Nat.lt_succ_self i))
      simpa using this)
    (fun i _ ↦ le_rfl) hGn (fun i _ ↦ by positivity)
  have h1 : (2 : ℝ) ^ w.length ≤ 2 ^ imax := pow_le_pow_right₀ (by norm_num) hw
  have h2 : ((n : ℝ) + 1) * 2 ^ n ≤ ((jm : ℝ) + 1) * 2 ^ jm :=
    mul_le_mul (by exact_mod_cast Nat.succ_le_succ hn) (pow_le_pow_right₀ (by norm_num) hn)
      (by positivity) (by positivity)
  have h3 : B ^ er ≤ (36 * 2 ^ (imax + 1) * 2 ^ jm) ^ er * (γ + CX + Ξ₀) ^ (2 * er) := by
    have hB' : B ≤ (36 * 2 ^ (imax + 1) * 2 ^ jm) * (γ + CX + Ξ₀) ^ 2 := by
      have hsq : (2 * γ + CX + Ξ₀) ^ 2 ≤ (2 * (γ + CX + Ξ₀)) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hγ, hCX, hΞ]) (by linarith only [hCX, hΞ]) 2
      calc B = 9 * 2 ^ (imax + 1) * 2 ^ jm * (2 * γ + CX + Ξ₀) ^ 2 := hB
        _ ≤ 9 * 2 ^ (imax + 1) * 2 ^ jm * (2 * (γ + CX + Ξ₀)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (36 * 2 ^ (imax + 1) * 2 ^ jm) * (γ + CX + Ξ₀) ^ 2 := by ring
    calc B ^ er ≤ ((36 * 2 ^ (imax + 1) * 2 ^ jm) * (γ + CX + Ξ₀) ^ 2) ^ er :=
          pow_le_pow_left₀ (by positivity) hB' er
      _ = _ := by rw [mul_pow, ← pow_mul]
  calc 1 / (N * l) ^ 2 * |iteratedPartialDeriv w (fun x ↦
        iteratedDerivWithin n (fun s ↦ g s x * q s x) (Icc a b) t) y|
      ≤ 1 / (N * l) ^ 2 * (2 ^ w.length *
        (((n : ℝ) + 1) * 2 ^ n * 1 * (Qr * B ^ er) * phaseConv G (μ * Θ) n t) *
          lam ^ w.length) := by
        refine mul_le_mul_of_nonneg_left (hL.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hconv (by positivity))
            (by positivity)
    _ = (2 ^ w.length * (((n : ℝ) + 1) * 2 ^ n) * Qr * B ^ er) *
          (phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ 0 * lam ^ w.length) := by ring
    _ ≤ (2 ^ imax * (((jm : ℝ) + 1) * 2 ^ jm) * Qr *
        ((36 * 2 ^ (imax + 1) * 2 ^ jm) ^ er * (γ + CX + Ξ₀) ^ (2 * er))) *
          (phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ 0 * lam ^ w.length) := by
        have : 0 ≤ phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ 0 * lam ^
            w.length := by positivity
        gcongr
    _ = _ := by ring

/-- Time rows of one real component of the operator `parT` applied to an amplitude `p + i q`, the
combination `Δp + c₁ N (∇q · ∇φ) + c₂ N q Δφ` with `|c₁| ≤ 2` and `|c₂| ≤ 1`. If `p` and `q` have
rows `A phaseConv G R i t λ ^ |v|` and the derivatives of the phase have rows `lr Bφ μ ^ |v| R ^ i`,
its `n`-th time derivative is at most
`A (N lr) λ (8 2 ^ kk (n + 1) 2 ^ n Bφ) phaseConv G R n t λ ^ |v|` on the open set `S`. -/
theorem timeRows_parA_aux_T {a b : ℝ} (hab : a < b) {S : Set R2} (hS : IsOpen S) (n kk : ℕ)
    (N lr lam μ R A Bφ c₁ c₂ : ℝ)
    (p q φ0 φ1 Lφ : ℝ → R2 → ℝ) (G : ℕ → ℝ → ℝ) (t : ℝ) (ht : t ∈ Icc a b)
    (hp : EnvSmooth (Icc a b) p) (hq : EnvSmooth (Icc a b) q) (hφ0 : EnvSmooth (Icc a b) φ0)
    (hφ1 : EnvSmooth (Icc a b) φ1) (hL : EnvSmooth (Icc a b) Lφ)
    (hN : 1 ≤ N) (hlr : 1 ≤ lr) (hlamN : lam ≤ N * lr) (hμ : 1 ≤ μ)
    (hμlam : μ ≤ lam) (hR : 0 ≤ R)
    (hA : 0 ≤ A) (hBφ : 1 ≤ Bφ) (hGn : ∀ i ≤ n, 0 ≤ G i t) (hc₁ : |c₁| ≤ 2) (hc₂ : |c₂| ≤ 1)
    (hpb : ∀ i ≤ n, ∀ v : List (Fin 2), v.length ≤ kk + 2 → ∀ z ∈ S,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin i (fun s ↦ p s x) (Icc a b) t) z| ≤
          A * phaseConv G R i t * lam ^ v.length)
    (hqb : ∀ i ≤ n, ∀ v : List (Fin 2), v.length ≤ kk + 1 → ∀ z ∈ S,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin i (fun s ↦ q s x) (Icc a b) t) z| ≤
          A * phaseConv G R i t * lam ^ v.length)
    (hφ0b : ∀ i ≤ n, ∀ v : List (Fin 2), v.length ≤ kk → ∀ z ∈ S,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin i (fun s ↦ φ0 s x) (Icc a b) t) z| ≤
          lr * Bφ * μ ^ v.length * R ^ i)
    (hφ1b : ∀ i ≤ n, ∀ v : List (Fin 2), v.length ≤ kk → ∀ z ∈ S,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin i (fun s ↦ φ1 s x) (Icc a b) t) z| ≤
          lr * Bφ * μ ^ v.length * R ^ i)
    (hLb : ∀ i ≤ n, ∀ v : List (Fin 2), v.length ≤ kk → ∀ z ∈ S,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin i (fun s ↦ Lφ s x) (Icc a b) t) z| ≤
          2 * lr * Bφ * μ * μ ^ v.length * R ^ i) :
    ∀ v : List (Fin 2), v.length ≤ kk → ∀ z ∈ S,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n (fun s ↦
          lap (p s) x + c₁ * N * (pd 0 (q s) x * φ0 s x + pd 1 (q s) x * φ1 s x) +
            c₂ * N * (q s x * Lφ s x)) (Icc a b) t) z| ≤
        A * (N * lr) * lam * (8 * 2 ^ kk * (((n : ℝ) + 1) * 2 ^ n) * Bφ) * phaseConv G R n t *
          lam ^ v.length := by
  have hlam : 1 ≤ lam := by linarith
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  intro v hv z hz
  have hN0 : 0 ≤ N := by linarith
  have hlam0 : 0 ≤ lam := by linarith
  have hμ0 : 0 ≤ μ := by linarith
  have hPC : ∀ i ≤ n, 0 ≤ phaseConv G R i t := fun i hi ↦
    Finset.sum_nonneg fun j hj ↦
      mul_nonneg (hGn j ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans hi)) (pow_nonneg hR _)
  have hp00 := timeRows_parA_aux_pdw p hp [0, 0]
  have hp11 := timeRows_parA_aux_pdw p hp [1, 1]
  have hq0 := timeRows_recip_aux_pd q hq 0
  have hq1 := timeRows_recip_aux_pd q hq 1
  have hF2 : EnvSmooth (Icc a b) (fun s x ↦ pd 0 (q s) x * φ0 s x) := hq0.mul hφ0
  have hF3 : EnvSmooth (Icc a b) (fun s x ↦ pd 1 (q s) x * φ1 s x) := hq1.mul hφ1
  have hF4 : EnvSmooth (Icc a b) (fun s x ↦ q s x * Lφ s x) := hq.mul hL
  have sl : ∀ {h : ℝ → R2 → ℝ}, EnvSmooth (Icc a b) h →
      ∀ x, ContDiffWithinAt ℝ (n : ℕ) (fun s ↦ h s x) (Icc a b) t :=
    fun hh x ↦ ((timeRows_mul_fun_aux_tslice hab _ hh x) t ht).of_le (by exact_mod_cast le_top)
  have hsplit : (fun x ↦ iteratedDerivWithin n (fun s ↦
        lap (p s) x + c₁ * N * (pd 0 (q s) x * φ0 s x + pd 1 (q s) x * φ1 s x) +
          c₂ * N * (q s x * Lφ s x)) (Icc a b) t) =
      fun x ↦ (iteratedDerivWithin n (fun s ↦ iteratedPartialDeriv [0, 0] (p s) x) (Icc a b) t +
          iteratedDerivWithin n (fun s ↦ iteratedPartialDeriv [1, 1] (p s) x) (Icc a b) t) +
        ((c₁ * N) * iteratedDerivWithin n (fun s ↦ pd 0 (q s) x * φ0 s x) (Icc a b) t +
          ((c₁ * N) * iteratedDerivWithin n (fun s ↦ pd 1 (q s) x * φ1 s x) (Icc a b) t +
            (c₂ * N) * iteratedDerivWithin n (fun s ↦ q s x * Lφ s x) (Icc a b) t)) := by
    funext x
    have hfun : (fun s ↦ lap (p s) x + c₁ * N * (pd 0 (q s) x * φ0 s x + pd 1 (q s) x * φ1 s x) +
        c₂ * N * (q s x * Lφ s x)) =
        fun s ↦ (iteratedPartialDeriv [0, 0] (p s) x + iteratedPartialDeriv [1, 1] (p s) x) +
          ((c₁ * N) * (pd 0 (q s) x * φ0 s x) +
            ((c₁ * N) * (pd 1 (q s) x * φ1 s x) + (c₂ * N) * (q s x * Lφ s x))) := by
      funext s; rw [show lap (p s) x = iteratedPartialDeriv [0, 0] (p s) x +
          iteratedPartialDeriv [1, 1] (p s) x from rfl]; ring
    rw [hfun]
    have s00 := sl hp00 x; have s11 := sl hp11 x; have s2 := sl hF2 x; have s3 :=
      sl hF3 x; have s4 := sl hF4 x
    rw [iteratedDerivWithin_fun_add ht hU (s00.add s11)
        (((contDiffWithinAt_const (c := c₁ * N)).mul s2).add
          (((contDiffWithinAt_const (c := c₁ * N)).mul s3).add
            ((contDiffWithinAt_const (c := c₂ * N)).mul s4))),
      iteratedDerivWithin_fun_add ht hU s00 s11,
      iteratedDerivWithin_fun_add ht hU ((contDiffWithinAt_const (c := c₁ * N)).mul s2)
        (((contDiffWithinAt_const (c := c₁ * N)).mul s3).add
          ((contDiffWithinAt_const (c := c₂ * N)).mul s4)),
      iteratedDerivWithin_fun_add ht hU ((contDiffWithinAt_const (c := c₁ * N)).mul s3)
        ((contDiffWithinAt_const (c := c₂ * N)).mul s4),
      iteratedDerivWithin_const_mul ht hU _ s2, iteratedDerivWithin_const_mul ht hU _ s3,
        iteratedDerivWithin_const_mul ht hU _ s4]
  have xs : ∀ {h : ℝ → R2 → ℝ}, EnvSmooth (Icc a b) h →
      ContDiff ℝ (v.length : ℕ) (fun x ↦ iteratedDerivWithin n (fun s ↦ h s x) (Icc a b) t) :=
    fun hh ↦ (timeRows_mul_fun_aux_xsmooth hab _ hh n t ht).of_le (by exact_mod_cast le_top)
  have x00 := xs hp00; have x11 := xs hp11; have x2 := xs hF2; have x3 := xs hF3; have x4 := xs hF4
  rw [hsplit, Analysis.iterPartial_add (x00.add x11)
      (((contDiff_const.mul x2)).add ((contDiff_const.mul x3).add (contDiff_const.mul x4)))
      v le_rfl,
    Analysis.iterPartial_add x00 x11 v le_rfl,
    Analysis.iterPartial_add (contDiff_const.mul x2)
      ((contDiff_const.mul x3).add (contDiff_const.mul x4)) v le_rfl,
    Analysis.iterPartial_add (contDiff_const.mul x3) (contDiff_const.mul x4) v le_rfl]
  simp only [Analysis.iterPartial_const_mul]
  rw [timeRows_parA_aux_appw hab n t ht v [0, 0] p hp z,
      timeRows_parA_aux_appw hab n t ht v [1, 1] p hp z]
  have b1 : |iteratedPartialDeriv (v ++ [0, 0]) (fun x ↦
      iteratedDerivWithin n (fun s ↦ p s x) (Icc a b) t) z| ≤
      A * phaseConv G R n t * lam ^ (v.length + 2) := by
    have := hpb n le_rfl (v ++ [0, 0]) (by simp; omega) z hz; simpa using this
  have b2 : |iteratedPartialDeriv (v ++ [1, 1]) (fun x ↦
      iteratedDerivWithin n (fun s ↦ p s x) (Icc a b) t) z| ≤
      A * phaseConv G R n t * lam ^ (v.length + 2) := by
    have := hpb n le_rfl (v ++ [1, 1]) (by simp; omega) z hz; simpa using this
  have hgr : ∀ (j : Fin 2), ∀ i ≤ n, ∀ u : List (Fin 2), u.length ≤ kk → ∀ y ∈ S,
      |iteratedPartialDeriv u (fun x ↦
          iteratedDerivWithin i (fun s ↦ pd j (q s) x) (Icc a b) t) y| ≤
        (A * lam * phaseConv G R i t) * lam ^ u.length := by
    intro j i hi u hu y hy
    have happ := timeRows_parA_aux_appw hab i t ht u [j] q hq y
    have hpd : (fun x ↦ iteratedDerivWithin i (fun s ↦ pd j (q s) x) (Icc a b) t) =
        fun x ↦ iteratedDerivWithin i (fun s ↦ iteratedPartialDeriv [j] (q s) x) (Icc a b) t := rfl
    rw [hpd, happ]
    have := hqb i hi (u ++ [j]) (by simp; omega) y hy
    simp only [List.length_append, List.length_singleton, pow_succ] at this
    calc _ ≤ A * phaseConv G R i t * (lam ^ u.length * lam) := this
      _ = A * lam * phaseConv G R i t * lam ^ u.length := by ring
  have hprod : ∀ (u₁ u₂ : ℝ → R2 → ℝ) (A₁ W₁ : ℝ), EnvSmooth (Icc a b) u₁ → EnvSmooth (Icc a b) u₂ →
      0 ≤ A₁ → 0 ≤ W₁ →
      (∀ i ≤ n, ∀ u : List (Fin 2), u.length ≤ kk → ∀ y ∈ S,
        |iteratedPartialDeriv u (fun x ↦ iteratedDerivWithin i (fun s ↦ u₁ s x) (Icc a b) t) y| ≤
            (A₁ * phaseConv G R i t) * lam ^ u.length) →
      (∀ i ≤ n, ∀ u : List (Fin 2), u.length ≤ kk → ∀ y ∈ S,
        |iteratedPartialDeriv u (fun x ↦ iteratedDerivWithin i (fun s ↦ u₂ s x) (Icc a b) t) y| ≤
            (W₁ * R ^ i) * lam ^ u.length) →
      |iteratedPartialDeriv v (fun x ↦
          iteratedDerivWithin n (fun s ↦ u₁ s x * u₂ s x) (Icc a b) t) z| ≤
        2 ^ kk * (((n : ℝ) + 1) * 2 ^ n) * A₁ * W₁ * phaseConv G R n t * lam ^ v.length := by
    intro u₁ u₂ A₁ W₁ hu₁ hu₂ hA₁ hW₁ hb₁ hb₂
    have hL := timeRows_quad_pres_aux_leib2 hab hS u₁ u₂ hu₁ hu₂ n kk (fun i ↦
        A₁ * phaseConv G R i t) (fun i ↦ W₁ * R ^ i) lam
      t ht hb₁ hb₂ v hv z hz
    have hconv := timeRows_parA_aux_convGeo n (fun i ↦ A₁ * phaseConv G R i t)
        (fun i ↦ W₁ * R ^ i) G A₁ W₁ R t
      hGn hA₁ hW₁ hR (fun i _ ↦ le_rfl) (fun i _ ↦ le_rfl) (fun i hi ↦ mul_nonneg hA₁ (hPC i hi))
        (fun i _ ↦ by positivity)
    have h2v : (2 : ℝ) ^ v.length ≤ 2 ^ kk := pow_le_pow_right₀ (by norm_num) hv
    calc _ ≤ 2 ^ v.length * (∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * (A₁ * phaseConv G R i t) * (W₁ * R ^ (n - i))) *
          lam ^ v.length := hL
      _ ≤ 2 ^ kk * (((n : ℝ) + 1) * 2 ^ n * A₁ * W₁ * phaseConv G R n t) * lam ^ v.length := by
          have hs0 : 0 ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (A₁ * phaseConv G R i t) *
              (W₁ * R ^ (n - i)) :=
            Finset.sum_nonneg fun i hi ↦ by
              have := hPC i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)); positivity
          gcongr
      _ = _ := by ring
  have hμR : ∀ i ≤ n, ∀ u : List (Fin 2), u.length ≤ kk → μ ^ u.length ≤ lam ^ u.length :=
    fun i _ u _ ↦ pow_le_pow_left₀ hμ0 hμlam _
  have b3 := hprod (fun s x ↦ pd 0 (q s) x) φ0 (A * lam) (lr * Bφ) hq0 hφ0 (by positivity)
      (by positivity) (hgr 0)
    (fun i hi u hu y hy ↦ (hφ0b i hi u hu y hy).trans (by
      have := hμR i hi u hu
      calc lr * Bφ * μ ^ u.length * R ^ i ≤ lr * Bφ * lam ^ u.length * R ^ i := by gcongr
        _ = lr * Bφ * R ^ i * lam ^ u.length := by ring))
  have b4 := hprod (fun s x ↦ pd 1 (q s) x) φ1 (A * lam) (lr * Bφ) hq1 hφ1 (by positivity)
      (by positivity) (hgr 1)
    (fun i hi u hu y hy ↦ (hφ1b i hi u hu y hy).trans (by
      have := hμR i hi u hu
      calc lr * Bφ * μ ^ u.length * R ^ i ≤ lr * Bφ * lam ^ u.length * R ^ i := by gcongr
        _ = lr * Bφ * R ^ i * lam ^ u.length := by ring))
  have b5 := hprod q Lφ A (2 * lr * Bφ * μ) hq hL hA (by positivity)
    (fun i hi u hu y hy ↦ (hqb i hi u (by omega) y hy).trans (le_of_eq (by ring)))
    (fun i hi u hu y hy ↦ (hLb i hi u hu y hy).trans (by
      have := hμR i hi u hu
      calc 2 * lr * Bφ * μ * μ ^ u.length * R ^ i ≤
            2 * lr * Bφ * μ * lam ^ u.length * R ^ i := by gcongr
        _ = 2 * lr * Bφ * μ * R ^ i * lam ^ u.length := by ring))
  have hcN : |c₁ * N| ≤ 2 * N := by
    rw [abs_mul, abs_of_nonneg hN0]; exact mul_le_mul_of_nonneg_right hc₁ hN0
  have hcN' : |c₂ * N| ≤ N := by
    rw [abs_mul, abs_of_nonneg hN0]; exact (mul_le_mul_of_nonneg_right hc₂ hN0).trans
        (le_of_eq (one_mul N))
  set K : ℝ := 2 ^ kk * (((n : ℝ) + 1) * 2 ^ n) with hK
  have hK1 : 1 ≤ K := by
    have h1 : (1 : ℝ) ≤ 2 ^ kk := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ ((n : ℝ) + 1) * 2 ^ n :=
      one_le_mul_of_one_le_of_one_le (by norm_cast; omega) (one_le_pow₀ (by norm_num))
    exact one_le_mul_of_one_le_of_one_le h1 h2
  set W : ℝ := A * (N * lr) * lam * K * Bφ * phaseConv G R n t * lam ^ v.length with hW
  have hPn := hPC n le_rfl
  have t1 : A * phaseConv G R n t * lam ^ (v.length + 2) ≤ W := by
    have hlam2 : lam ^ (v.length + 2) ≤ (N * lr) * lam * lam ^ v.length := by
      rw [pow_add, pow_two]
      have : 0 ≤ lam ^ v.length := by positivity
      calc lam ^ v.length * (lam * lam) ≤ lam ^ v.length * ((N * lr) * lam) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlamN hlam0) this
        _ = _ := by ring
    calc A * phaseConv G R n t * lam ^ (v.length + 2) ≤
          A * phaseConv G R n t * ((N * lr) * lam * lam ^ v.length) :=
          mul_le_mul_of_nonneg_left hlam2 (by positivity)
      _ = A * (N * lr) * lam * 1 * 1 * phaseConv G R n t * lam ^ v.length := by ring
      _ ≤ W := by rw [hW]; gcongr
  have e3 : |c₁ * N * iteratedPartialDeriv v (fun x ↦
      iteratedDerivWithin n (fun s ↦ pd 0 (q s) x * φ0 s x) (Icc a b) t) z| ≤ 2 * W := by
    rw [abs_mul]
    calc |c₁ * N| * _ ≤ (2 * N) *
          (K * (A * lam) * (lr * Bφ) * phaseConv G R n t * lam ^ v.length) :=
          mul_le_mul hcN (b3.trans (le_of_eq (by rw [hK]))) (abs_nonneg _) (by positivity)
      _ = 2 * W := by rw [hW]; ring
  have e4 : |c₁ * N * iteratedPartialDeriv v (fun x ↦
      iteratedDerivWithin n (fun s ↦ pd 1 (q s) x * φ1 s x) (Icc a b) t) z| ≤ 2 * W := by
    rw [abs_mul]
    calc |c₁ * N| * _ ≤ (2 * N) *
          (K * (A * lam) * (lr * Bφ) * phaseConv G R n t * lam ^ v.length) :=
          mul_le_mul hcN (b4.trans (le_of_eq (by rw [hK]))) (abs_nonneg _) (by positivity)
      _ = 2 * W := by rw [hW]; ring
  have e5 : |c₂ * N * iteratedPartialDeriv v (fun x ↦
      iteratedDerivWithin n (fun s ↦ q s x * Lφ s x) (Icc a b) t) z| ≤ 2 * W := by
    rw [abs_mul]
    calc |c₂ * N| * _ ≤ N * (K * A * (2 * lr * Bφ * μ) * phaseConv G R n t * lam ^ v.length) :=
          mul_le_mul hcN' (b5.trans (le_of_eq (by rw [hK]))) (abs_nonneg _) (by positivity)
      _ = 2 * (A * (N * lr) * μ * K * Bφ * phaseConv G R n t * lam ^ v.length) := by ring
      _ ≤ 2 * W := by rw [hW]; gcongr
  have hRHS : A * (N * lr) * lam * (8 * 2 ^ kk * (((n : ℝ) + 1) * 2 ^ n) * Bφ) * phaseConv G R n t *
      lam ^ v.length = 8 * W := by
    linarith
  rw [hRHS]
  refine (abs_add_five_le _ _ _ _ _).trans ?_
  linarith [b1, b2, e3, e4, e5, t1]

/-- A constant factor comes out of the mixed time and space derivatives of a family. -/
theorem timeRows_parA_aux_cmul {a b : ℝ} (c : ℝ) (h : ℝ → R2 → ℝ) (n : ℕ) (t : ℝ)
    (w : List (Fin 2)) (y : R2) :
    iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦ c * h s x) (Icc a b) t) y =
      c * iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦ h s x) (Icc a b) t) y := by
  have hfun : (fun x ↦ iteratedDerivWithin n (fun s ↦ c * h s x) (Icc a b) t) =
      fun x ↦ c * iteratedDerivWithin n (fun s ↦ h s x) (Icc a b) t :=
    funext fun x ↦ iteratedDerivWithin_const_mul_field c _
  rw [hfun, Analysis.iterPartial_const_mul]

/-- The phase `l X` of harmonic `l` has partial derivatives `l ∂ⱼX` and Laplacian `l ΔX`. -/
theorem timeRows_parA_aux_phiL (l : ℕ) (X : R2 → ℝ) (hX : Differentiable ℝ X) (z : R2) :
    (∀ j : Fin 2, pd j (phiL l X) z = (l : ℝ) * pd j X z) ∧
    lap (phiL l X) z = (l : ℝ) * lap X z := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · unfold pd phiL
    rw [fderiv_const_mul (hX z) (l : ℝ)]
    simp only [smul_apply, smul_eq_mul]
  · change iteratedPartialDeriv [0, 0] (fun y ↦ (l : ℝ) * X y) z +
        iteratedPartialDeriv [1, 1] (fun y ↦ (l : ℝ) * X y) z =
      (l : ℝ) * (iteratedPartialDeriv [0, 0] X z + iteratedPartialDeriv [1, 1] X z)
    rw [Analysis.iterPartial_const_mul, Analysis.iterPartial_const_mul]; ring

/-- The induction step of the amplitude time rows. If `parA k` has time rows
`CC (γ + CX + Ξ₀) ^ EE phaseConv G (μ Θ) n t / (N l)² (λ / (N l)) ^ k λ ^ |w|` on the ball of radius
`2ℓ'` for `|w| + 2k ≤ imax`, then `parA (k + 1)` has rows of the same shape with one more factor
`λ / (N l)` for `|w| + 2(k + 1) ≤ imax`. The step divides `parT (parA k)` by `N² |∇(l X)|²` with
`timeRows_parA_aux_T` and `PhaseRows0.qrows`. -/
private theorem timeRows_parA_aux_step (jm imax k : ℕ) (CC : ℝ) (hCC0 : 0 ≤ CC) (EE : ℕ)
    (hC : ∀ {a b : ℝ}, a < b → ∀ (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' Ξ₀ μ Θ : ℝ),
      (∀ t ∈ Icc a b, PhaseHyp (X t) M γ CX ℓ') → PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : ℝ → R2 → ℝ) (G : ℕ → ℝ → ℝ) (lam : ℝ),
      EnvTimeRows (Icc a b) g ℓ' G lam (N * l) jm imax → μ ≤ lam →
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length + 2 * k ≤ imax →
      ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin n (fun s ↦ (parA N (phiL l (X s)) (g s) k x).re) (Icc a b) t) y| ≤
          CC * (γ + CX + Ξ₀) ^ EE * (phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ k) *
            lam ^ w.length ∧
        |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin n (fun s ↦ (parA N (phiL l (X s)) (g s) k x).im) (Icc a b) t) y| ≤
          CC * (γ + CX + Ξ₀) ^ EE * (phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ k) *
            lam ^ w.length) :
    ∃ CC' : ℝ, 0 ≤ CC' ∧ ∃ EE' : ℕ, ∀ {a b : ℝ}, a < b →
            ∀ (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' Ξ₀ μ Θ : ℝ),
      (∀ t ∈ Icc a b, PhaseHyp (X t) M γ CX ℓ') → PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : ℝ → R2 → ℝ) (G : ℕ → ℝ → ℝ) (lam : ℝ),
      EnvTimeRows (Icc a b) g ℓ' G lam (N * l) jm imax → μ ≤ lam →
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length + 2 * (k + 1) ≤ imax →
            ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin n (fun s ↦
              (parA N (phiL l (X s)) (g s) (k + 1) x).re) (Icc a b) t) y| ≤
          CC' * (γ + CX + Ξ₀) ^ EE' *
            (phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ (k + 1)) * lam ^ w.length ∧
        |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin n (fun s ↦
              (parA N (phiL l (X s)) (g s) (k + 1) x).im) (Icc a b) t) y| ≤
          CC' * (γ + CX + Ξ₀) ^ EE' *
            (phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ (k + 1)) *
            lam ^ w.length := by
  obtain ⟨Qr, hQr0, er, hrec⟩ := PhaseRows0.qrows jm imax
  set Cf : ℝ := 16 * 2 ^ imax * 2 ^ imax * (((jm : ℝ) + 1) * 2 ^ jm) ^ 2 * CC * Qr *
      (36 * 2 ^ (imax + 1) * 2 ^ jm) ^ er
  refine ⟨Cf, by positivity, EE + 2 * er + 1, ?_⟩
  intro a b hab X M γ CX ℓ' Ξ₀ μ Θ hX hXr N hN l hl g G lam hg hμlam n hn t ht w hw y hy
  have hX0 := PhaseRows0.of_phaseHyp hab.le hX
  obtain ⟨q, hqs, hqV, hqrows⟩ := hrec hab X γ CX ℓ' Ξ₀ μ Θ hX0 hXr
  obtain ⟨hgs, hlam1, hlamN, _, hG0, _, _⟩ := timeRows_parA_aux_grows hab hg
  have hXs := hXr.1
  have hΞ := hXr.2.1
  have hμ := hXr.2.2.1
  have hΘ := hXr.2.2.2.1
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hℓ : 0 < ℓ' := (hX a ha).ℓ'_pos
  have hγ := (hX a ha).one_le_γ
  have hCX := (hX a ha).CX_pos
  have hN0 : 0 < N := by linarith
  have hNne : N ≠ 0 := hN0.ne'
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < l := by linarith
  have hlne : (l : ℝ) ≠ 0 := hl0.ne'
  have hR0 : 0 ≤ μ * Θ := by nlinarith
  have hBφ : (1 : ℝ) ≤ 2 * γ + CX + Ξ₀ := by linarith
  set B : ℝ := 9 * 2 ^ (imax + 1) * 2 ^ jm * (2 * γ + CX + Ξ₀) ^ 2 with hB
  have h1 : (2 : ℝ) ^ w.length ≤ 2 ^ imax := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : ((n : ℝ) + 1) * 2 ^ n ≤ ((jm : ℝ) + 1) * 2 ^ jm :=
    mul_le_mul (by exact_mod_cast Nat.succ_le_succ hn) (pow_le_pow_right₀ (by norm_num) hn)
      (by positivity) (by positivity)
  have h3 : B ^ er ≤ (36 * 2 ^ (imax + 1) * 2 ^ jm) ^ er * (γ + CX + Ξ₀) ^ (2 * er) := by
    have hB' : B ≤ (36 * 2 ^ (imax + 1) * 2 ^ jm) * (γ + CX + Ξ₀) ^ 2 := by
      have hsq : (2 * γ + CX + Ξ₀) ^ 2 ≤ (2 * (γ + CX + Ξ₀)) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hγ, hCX, hΞ]) (by linarith only [hCX, hΞ]) 2
      calc B = 9 * 2 ^ (imax + 1) * 2 ^ jm * (2 * γ + CX + Ξ₀) ^ 2 := hB
        _ ≤ 9 * 2 ^ (imax + 1) * 2 ^ jm * (2 * (γ + CX + Ξ₀)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (36 * 2 ^ (imax + 1) * 2 ^ jm) * (γ + CX + Ξ₀) ^ 2 := by ring
    calc B ^ er ≤ ((36 * 2 ^ (imax + 1) * 2 ^ jm) * (γ + CX + Ξ₀) ^ 2) ^ er :=
          pow_le_pow_left₀ (by positivity) hB' er
      _ = _ := by rw [mul_pow, ← pow_mul]
  have hX1 : 2 ^ w.length * 2 ^ w.length * (((n : ℝ) + 1) * 2 ^ n) ^ 2 * (8 * CC * Qr) ≤
      2 ^ imax * 2 ^ imax * (((jm : ℝ) + 1) * 2 ^ jm) ^ 2 * (8 * CC * Qr) := by
    have hM : (((n : ℝ) + 1) * 2 ^ n) ^ 2 ≤ (((jm : ℝ) + 1) * 2 ^ jm) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    have h11 : (2 : ℝ) ^ w.length * 2 ^ w.length ≤ 2 ^ imax * 2 ^ imax :=
      mul_le_mul h1 h1 (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul h11 hM (by positivity) (by positivity))
        (by positivity)
  have hX2 : B ^ er * (2 * γ + CX + Ξ₀) ≤ (36 * 2 ^ (imax + 1) * 2 ^ jm) ^ er * (γ + CX + Ξ₀) ^
      (2 * er) * (2 * (γ + CX + Ξ₀)) :=
    mul_le_mul h3 (by linarith only [hCX, hΞ]) (by positivity) (by positivity)
  have hgsl := fun s hs ↦ timeRows_parA_aux_gslice hg s hs
  have hfacts := fun s hs ↦
      timeRows_parA_aux_slicefacts X M γ CX ℓ' hX N hN l hl g (fun s hs ↦ (hgsl s hs).1)
    (fun s hs ↦ (hgsl s hs).2) k s hs
  have hfacts1 := fun s hs ↦
      timeRows_parA_aux_slicefacts X M γ CX ℓ' hX N hN l hl g (fun s hs ↦ (hgsl s hs).1)
    (fun s hs ↦ (hgsl s hs).2) (k + 1) s hs
  set S : Set R2 := Metric.ball (0 : R2) (2 * ℓ')
  set V : Set R2 := Metric.ball (0 : R2) (3 / 2 * ℓ')
  have hSo : IsOpen S := Metric.isOpen_ball
  have hVo : IsOpen V := Metric.isOpen_ball
  have hVS : V ⊆ S := Metric.ball_subset_ball (by linarith)
  have hpos : ∀ s ∈ Icc a b, ∀ z ∈ V, 0 < gradSq (X s) z := by
    intro s hs z hz
    have := (timeRows_parA_aux_phase0 X M γ CX ℓ' hX s hs).2.2 z (hVS hz)
    linarith
  have hGn : ∀ i ≤ n, 0 ≤ G i t := fun i hi ↦ hG0 i (hi.trans hn) t ht
  have hPC : ∀ i ≤ n, 0 ≤ phaseConv G (μ * Θ) i t := fun i hi ↦
    Finset.sum_nonneg fun j hj ↦
      mul_nonneg (hGn j ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans hi)) (pow_nonneg hR0 _)
  have hPCn := hPC n le_rfl
  obtain ⟨huks, hvks, -⟩ :=
    timeRows_parA_smooth hab X M γ CX ℓ' hX hXs N hN l hl g hgs (fun s hs ↦ (hgsl s hs).2) k
  set uk : ℝ → R2 → ℝ := fun s x ↦ (parA N (phiL l (X s)) (g s) k x).re
  set vk : ℝ → R2 → ℝ := fun s x ↦ (parA N (phiL l (X s)) (g s) k x).im
  set φ0 : ℝ → R2 → ℝ := fun s x ↦ pd 0 (phiL l (X s)) x
  set φ1 : ℝ → R2 → ℝ := fun s x ↦ pd 1 (phiL l (X s)) x
  set Lφ : ℝ → R2 → ℝ := fun s x ↦ lap (phiL l (X s)) x
  have hXl : EnvSmooth (Icc a b) (fun s ↦ phiL l (X s)) := by
    change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (l : ℝ) * X z.1 z.2) (Icc a b ×ˢ univ)
    exact contDiffOn_const.mul hXs
  have hφ0s : EnvSmooth (Icc a b) φ0 := timeRows_recip_aux_pd _ hXl 0
  have hφ1s : EnvSmooth (Icc a b) φ1 := timeRows_recip_aux_pd _ hXl 1
  have hlapE : ∀ {h : ℝ → R2 → ℝ}, EnvSmooth (Icc a b) h →
      EnvSmooth (Icc a b) (fun s x ↦ lap (h s) x) :=
    fun hh ↦ (timeRows_parA_aux_pdw _ hh [0, 0]).add (timeRows_parA_aux_pdw _ hh [1, 1])
  have hLs : EnvSmooth (Icc a b) Lφ := hlapE hXl
  have hphi : ∀ s ∈ Icc a b, ∀ z : R2,
      (∀ j : Fin 2, pd j (phiL l (X s)) z = (l : ℝ) * pd j (X s) z) ∧
      lap (phiL l (X s)) z = (l : ℝ) * lap (X s) z := fun s hs z ↦
    timeRows_parA_aux_phiL l (X s)
      ((timeRows_parA_aux_phase0 X M γ CX ℓ' hX s hs).1.differentiable (by simp)) z
  have hφb : ∀ (j : Fin 2), ∀ i ≤ n, ∀ v : List (Fin 2), v.length ≤ w.length → ∀ z ∈ S,
      |iteratedPartialDeriv v (fun x ↦
          iteratedDerivWithin i (fun s ↦ pd j (phiL l (X s)) x) (Icc a b) t) z| ≤
        l * (2 * γ + CX + Ξ₀) * μ ^ v.length * (μ * Θ) ^ i := by
    intro j i hi v _ z hz
    have hid : ∀ s ∈ Icc a b, ∀ x ∈ S, pd j (phiL l (X s)) x = (l : ℝ) * pd j (X s) x :=
      fun s hs x _ ↦ (hphi s hs x).1 j
    rw [timeRows_parA_aux_onV hSo _ _ hid i t ht v z hz, timeRows_parA_aux_cmul, abs_mul,
        abs_of_nonneg hl0.le]
    calc (l : ℝ) * _ ≤ l * ((2 * γ + CX + Ξ₀) * μ ^ v.length * (μ * Θ) ^ i) :=
          mul_le_mul_of_nonneg_left
            (PhaseRows0.rows_pdX hab X γ CX ℓ' Ξ₀ μ Θ jm hX0 hXr j i
              (hi.trans hn) t ht v z hz) hl0.le
      _ = _ := by ring
  have hLb : ∀ i ≤ n, ∀ v : List (Fin 2), v.length ≤ w.length → ∀ z ∈ S,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin i (fun s ↦ Lφ s x) (Icc a b) t) z| ≤
        2 * l * (2 * γ + CX + Ξ₀) * μ * μ ^ v.length * (μ * Θ) ^ i := by
    intro i hi v _ z hz
    have hid : ∀ s ∈ Icc a b, ∀ x ∈ S, Lφ s x = (l : ℝ) * lap (X s) x :=
      fun s hs x _ ↦ (hphi s hs x).2
    rw [timeRows_parA_aux_onV hSo _ _ hid i t ht v z hz, timeRows_parA_aux_cmul, abs_mul,
        abs_of_nonneg hl0.le]
    calc (l : ℝ) * _ ≤ l * (2 * (2 * γ + CX + Ξ₀) * μ * μ ^ v.length * (μ * Θ) ^ i) :=
          mul_le_mul_of_nonneg_left
            (PhaseRows0.rows_lapX hab X γ CX ℓ' Ξ₀ μ Θ jm hX0 hXr i
              (hi.trans hn) t ht v z hz) hl0.le
      _ = _ := by ring
  set A : ℝ := CC * (γ + CX + Ξ₀) ^ EE / (N * l) ^ 2 * (lam / (N * l)) ^ k with hA
  have hA0 : 0 ≤ A := by positivity
  have IH := hC hab X M γ CX ℓ' Ξ₀ μ Θ hX hXr N hN l hl g G lam hg hμlam
  have hub : ∀ i ≤ n, ∀ v : List (Fin 2), v.length ≤ w.length + 2 → ∀ z ∈ S,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin i (fun s ↦ uk s x) (Icc a b) t) z| ≤
        A * phaseConv G (μ * Θ) i t * lam ^ v.length := by
    intro i hi v hv z hz
    exact (IH i (hi.trans hn) t ht v (by omega) z hz).1.trans (le_of_eq (by rw [hA]; ring))
  have hvb : ∀ i ≤ n, ∀ v : List (Fin 2), v.length ≤ w.length + 2 → ∀ z ∈ S,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin i (fun s ↦ vk s x) (Icc a b) t) z| ≤
        A * phaseConv G (μ * Θ) i t * lam ^ v.length := by
    intro i hi v hv z hz
    exact (IH i (hi.trans hn) t ht v (by omega) z hz).2.trans (le_of_eq (by rw [hA]; ring))
  set RT : ℝ → R2 → ℝ := fun s z ↦
      lap (uk s) z + (-2) * N * (pd 0 (vk s) z * φ0 s z + pd 1 (vk s) z * φ1 s z)
      + (-1) * N * (vk s z * Lφ s z) with hRT
  set IT : ℝ → R2 → ℝ := fun s z ↦
      lap (vk s) z + 2 * N * (pd 0 (uk s) z * φ0 s z + pd 1 (uk s) z * φ1 s z)
      + 1 * N * (uk s z * Lφ s z) with hIT
  have hRTeq : ∀ s ∈ Icc a b, ∀ z, (parT N (phiL l (X s)) (parA N (phiL l (X s)) (g s) k) z).re =
      RT s z := by
    intro s hs z
    rw [(parT_re_im N (phiL l (X s)) (hfacts s hs).1 z).1, hRT]
    ring
  have hITeq : ∀ s ∈ Icc a b, ∀ z, (parT N (phiL l (X s)) (parA N (phiL l (X s)) (g s) k) z).im =
      IT s z := by
    intro s hs z
    rw [(parT_re_im N (phiL l (X s)) (hfacts s hs).1 z).2, hIT]
    ring
  have hRTs : EnvSmooth (Icc a b) RT :=
    ((hlapE huks).add (contDiffOn_const.mul (((timeRows_recip_aux_pd _ hvks 0).mul hφ0s).add
      ((timeRows_recip_aux_pd _ hvks 1).mul hφ1s)))).add (contDiffOn_const.mul (hvks.mul hLs))
  have hITs : EnvSmooth (Icc a b) IT :=
    ((hlapE hvks).add (contDiffOn_const.mul (((timeRows_recip_aux_pd _ huks 0).mul hφ0s).add
      ((timeRows_recip_aux_pd _ huks 1).mul hφ1s)))).add (contDiffOn_const.mul (huks.mul hLs))
  have hRTb : ∀ n' ≤ n, ∀ v : List (Fin 2), v.length ≤ w.length → ∀ z ∈ S,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n' (fun s ↦ RT s x) (Icc a b) t) z| ≤
        A * (N * l) * lam * (8 * 2 ^ w.length * (((n' : ℝ) + 1) * 2 ^ n') * (2 * γ + CX + Ξ₀)) *
          phaseConv G (μ * Θ) n' t * lam ^ v.length := by
    intro n' hn' v hv z hz
    exact timeRows_parA_aux_T hab hSo n' w.length N l lam μ (μ * Θ) A (2 * γ + CX + Ξ₀) (-2) (-1)
      uk vk φ0 φ1 Lφ G t ht huks hvks hφ0s hφ1s hLs hN hl1 hlamN hμ hμlam hR0 hA0 hBφ
      (fun i hi ↦ hGn i (hi.trans hn')) (by norm_num) (by norm_num)
      (fun i hi v hv z hz ↦ hub i (hi.trans hn') v hv z hz)
      (fun i hi v hv z hz ↦ hvb i (hi.trans hn') v (by omega) z hz)
      (fun i hi v hv z hz ↦ hφb 0 i (hi.trans hn') v hv z hz)
      (fun i hi v hv z hz ↦ hφb 1 i (hi.trans hn') v hv z hz)
      (fun i hi v hv z hz ↦ hLb i (hi.trans hn') v hv z hz) v hv z hz
  have hITb : ∀ n' ≤ n, ∀ v : List (Fin 2), v.length ≤ w.length → ∀ z ∈ S,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n' (fun s ↦ IT s x) (Icc a b) t) z| ≤
        A * (N * l) * lam * (8 * 2 ^ w.length * (((n' : ℝ) + 1) * 2 ^ n') * (2 * γ + CX + Ξ₀)) *
          phaseConv G (μ * Θ) n' t * lam ^ v.length := by
    intro n' hn' v hv z hz
    exact timeRows_parA_aux_T hab hSo n' w.length N l lam μ (μ * Θ) A (2 * γ + CX + Ξ₀) 2 1
      vk uk φ0 φ1 Lφ G t ht hvks huks hφ0s hφ1s hLs hN hl1 hlamN hμ hμlam hR0 hA0 hBφ
      (fun i hi ↦ hGn i (hi.trans hn')) (by norm_num) (by norm_num)
      (fun i hi v hv z hz ↦ hvb i (hi.trans hn') v hv z hz)
      (fun i hi v hv z hz ↦ hub i (hi.trans hn') v (by omega) z hz)
      (fun i hi v hv z hz ↦ hφb 0 i (hi.trans hn') v hv z hz)
      (fun i hi v hv z hz ↦ hφb 1 i (hi.trans hn') v hv z hz)
      (fun i hi v hv z hz ↦ hLb i (hi.trans hn') v hv z hz) v hv z hz
  have hreV : ∀ s ∈ Icc a b, ∀ z ∈ V,
      (parA N (phiL l (X s)) (g s) (k + 1) z).re = (1 / (N * l) ^ 2) * (RT s z * q s z) := by
    intro s hs z hz
    have hne : gradSq (X s) z ≠ 0 := (hpos s hs z hz).ne'
    change (parT N (phiL l (X s)) (parA N (phiL l (X s)) (g s) k) z /
        ((N ^ 2 * gradSq (phiL l (X s)) z : ℝ) : ℂ)).re = _
    rw [Complex.div_ofReal_re, hRTeq s hs z, (hfacts s hs).2.2.2.2 z, hqV s hs z hz]
    field_simp
  have himV : ∀ s ∈ Icc a b, ∀ z ∈ V,
      (parA N (phiL l (X s)) (g s) (k + 1) z).im = (1 / (N * l) ^ 2) * (IT s z * q s z) := by
    intro s hs z hz
    have hne : gradSq (X s) z ≠ 0 := (hpos s hs z hz).ne'
    change (parT N (phiL l (X s)) (parA N (phiL l (X s)) (g s) k) z /
        ((N ^ 2 * gradSq (phiL l (X s)) z : ℝ) : ℂ)).im = _
    rw [Complex.div_ofReal_im, hITeq s hs z, (hfacts s hs).2.2.2.2 z, hqV s hs z hz]
    field_simp
  set A' : ℝ := A * (N * l) * lam *
      (8 * 2 ^ w.length * (((n : ℝ) + 1) * 2 ^ n) * (2 * γ + CX + Ξ₀)) with hA'
  have hA'0 : 0 ≤ A' := by positivity
  have hRHS : 0 ≤ Cf * (γ + CX + Ξ₀) ^ (EE + 2 * er + 1) *
      (phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ (k + 1)) * lam ^ w.length := by
        positivity
  have hfin : 1 / (N * l) ^ 2 *
      (2 ^ w.length * (((n : ℝ) + 1) * 2 ^ n * A' * (Qr * B ^ er) * phaseConv G (μ * Θ) n t) *
      lam ^ w.length) ≤ Cf * (γ + CX + Ξ₀) ^ (EE + 2 * er + 1) *
        (phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ (k + 1)) * lam ^ w.length := by
    have heq : 1 / (N * l) ^ 2 *
        (2 ^ w.length * (((n : ℝ) + 1) * 2 ^ n * A' * (Qr * B ^ er) * phaseConv G (μ * Θ) n t) *
        lam ^ w.length) = (2 ^ w.length * 2 ^ w.length * (((n : ℝ) + 1) * 2 ^ n) ^ 2 *
          (8 * CC * Qr)) *
          (B ^ er * (2 * γ + CX + Ξ₀)) * (γ + CX + Ξ₀) ^ EE *
          (phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ (k + 1)) * lam ^ w.length := by
      rw [hA', pow_succ (lam / (N * l)) k]
      set rk : ℝ := (lam / (N * l)) ^ k
      have hcore : 1 / (N * l) ^ 2 * (A * (N * l) * lam) =
          CC * (γ + CX + Ξ₀) ^ EE * (1 / (N * l) ^ 2 * (rk * (lam / (N * l)))) := by
        rw [hA]
        field_simp
      calc 1 / (N * l) ^ 2 * (2 ^ w.length * (((n : ℝ) + 1) * 2 ^ n *
            (A * (N * l) * lam * (8 * 2 ^ w.length * (((n : ℝ) + 1) * 2 ^ n) * (2 * γ + CX + Ξ₀))) *
            (Qr * B ^ er) * phaseConv G (μ * Θ) n t) * lam ^ w.length)
          = (1 / (N * l) ^ 2 * (A * (N * l) * lam)) * (2 ^ w.length * (((n : ℝ) + 1) * 2 ^ n) *
              (8 * 2 ^ w.length * (((n : ℝ) + 1) * 2 ^ n) * (2 * γ + CX + Ξ₀)) * (Qr * B ^ er) *
              phaseConv G (μ * Θ) n t * lam ^ w.length) := by ring
        _ = (CC * (γ + CX + Ξ₀) ^ EE * (1 / (N * l) ^ 2 * (rk * (lam / (N * l))))) *
            (2 ^ w.length * (((n : ℝ) + 1) * 2 ^ n) *
              (8 * 2 ^ w.length * (((n : ℝ) + 1) * 2 ^ n) * (2 * γ + CX + Ξ₀)) * (Qr * B ^ er) *
              phaseConv G (μ * Θ) n t * lam ^ w.length) := by rw [hcore]
        _ = _ := by ring
    rw [heq]
    have htail : 0 ≤ (γ + CX + Ξ₀) ^ EE *
        (phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ (k + 1)) * lam ^ w.length := by
      positivity
    calc (2 ^ w.length * 2 ^ w.length * (((n : ℝ) + 1) * 2 ^ n) ^ 2 * (8 * CC * Qr)) *
          (B ^ er * (2 * γ + CX + Ξ₀)) *
          (γ + CX + Ξ₀) ^ EE * (phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ (k + 1)) *
            lam ^ w.length
        = (2 ^ w.length * 2 ^ w.length * (((n : ℝ) + 1) * 2 ^ n) ^ 2 * (8 * CC * Qr)) *
          (B ^ er * (2 * γ + CX + Ξ₀)) *
          ((γ + CX + Ξ₀) ^ EE * (phaseConv G (μ * Θ) n t / (N * l) ^ 2 *
            (lam / (N * l)) ^ (k + 1)) * lam ^ w.length) := by ring
      _ ≤ (2 ^ imax * 2 ^ imax * (((jm : ℝ) + 1) * 2 ^ jm) ^ 2 * (8 * CC * Qr)) *
          ((36 * 2 ^ (imax + 1) * 2 ^ jm) ^ er * (γ + CX + Ξ₀) ^ (2 * er) * (2 * (γ + CX + Ξ₀))) *
          ((γ + CX + Ξ₀) ^ EE * (phaseConv G (μ * Θ) n t / (N * l) ^ 2 *
            (lam / (N * l)) ^ (k + 1)) * lam ^ w.length) := by
          have h0X2 : 0 ≤ B ^ er * (2 * γ + CX + Ξ₀) := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul hX1 hX2 h0X2 (by positivity)) htail
      _ = Cf * (γ + CX + Ξ₀) ^ (EE + 2 * er + 1) *
          (phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ (k + 1)) * lam ^ w.length := by
          ring
  have key : ∀ (F P : ℝ → R2 → ℝ), EnvSmooth (Icc a b) P →
      (∀ s ∈ Icc a b, ∀ x : R2, x ∉ Metric.ball (0 : R2) ℓ' → F s x = 0) →
      (∀ s ∈ Icc a b, ∀ z ∈ V, F s z = (1 / (N * l) ^ 2) * (P s z * q s z)) →
      (∀ n' ≤ n, ∀ v : List (Fin 2), v.length ≤ w.length → ∀ z ∈ S,
        |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n' (fun s ↦ P s x) (Icc a b) t) z| ≤
          A * (N * l) * lam * (8 * 2 ^ w.length * (((n' : ℝ) + 1) * 2 ^ n') * (2 * γ + CX + Ξ₀)) *
            phaseConv G (μ * Θ) n' t * lam ^ v.length) →
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦ F s x) (Icc a b) t) y| ≤
        Cf * (γ + CX + Ξ₀) ^ (EE + 2 * er + 1) *
          (phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ (k + 1)) * lam ^ w.length := by
    intro F P hPs hF0 hFV hPb
    by_cases hyV : y ∈ V
    swap
    · rw [timeRows_parA_aux_offV F ℓ' hℓ hF0 n t ht w y hyV, abs_zero]; exact hRHS
    rw [timeRows_parA_aux_onV hVo _ _ hFV n t ht w y hyV, timeRows_parA_aux_cmul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N * l) ^ 2)]
    have hL := timeRows_quad_pres_aux_leib2 hab hVo P q hPs hqs n w.length
      (fun i ↦ A * (N * l) * lam *
        (8 * 2 ^ w.length * (((i : ℝ) + 1) * 2 ^ i) * (2 * γ + CX + Ξ₀)) * phaseConv G (μ * Θ) i t)
      (fun i ↦ Qr * B ^ er * (μ * Θ) ^ i) lam
      t ht
      (fun n' hn' v hv z hz ↦ hPb n' hn' v hv z (hVS hz))
      (fun n' hn' v hv z hz ↦ by
        have h := hqrows n' (hn'.trans hn) t ht v (by omega) z hz
        refine h.trans ?_
        have : μ ^ v.length ≤ lam ^ v.length := pow_le_pow_left₀ (by linarith only [hμ]) hμlam _
        calc Qr * B ^ er * μ ^ v.length * (μ * Θ) ^ n' ≤ Qr * B ^ er * lam ^ v.length * (μ * Θ) ^
              n' := by gcongr
          _ = Qr * B ^ er * (μ * Θ) ^ n' * lam ^ v.length := by ring)
      w le_rfl y hyV
    have hconv := timeRows_parA_aux_convGeo n
      (fun i ↦ A * (N * l) * lam *
        (8 * 2 ^ w.length * (((i : ℝ) + 1) * 2 ^ i) * (2 * γ + CX + Ξ₀)) * phaseConv G (μ * Θ) i t)
      (fun i ↦ Qr * B ^ er * (μ * Θ) ^ i) G A' (Qr * B ^ er) (μ * Θ) t hGn hA'0 (by positivity) hR0
      (fun i hi ↦ by
        have h2' : ((i : ℝ) + 1) * 2 ^ i ≤ ((n : ℝ) + 1) * 2 ^ n :=
          mul_le_mul (by exact_mod_cast Nat.succ_le_succ hi) (pow_le_pow_right₀ (by norm_num) hi)
            (by positivity) (by positivity)
        change _ ≤ A * (N * l) * lam *
            (8 * 2 ^ w.length * (((n : ℝ) + 1) * 2 ^ n) * (2 * γ + CX + Ξ₀)) *
            phaseConv G (μ * Θ) i t
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h2' (by positivity)) (by positivity))
            (by positivity)) (hPC i hi))
      (fun i _ ↦ le_rfl) (fun i hi ↦ mul_nonneg (by positivity) (hPC i hi))
            (fun i _ ↦ by positivity)
    calc 1 / (N * l) ^ 2 * |iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin n (fun s ↦ P s x * q s x) (Icc a b) t) y|
        ≤ 1 / (N * l) ^ 2 * (2 ^ w.length *
          (((n : ℝ) + 1) * 2 ^ n * A' * (Qr * B ^ er) * phaseConv G (μ * Θ) n t) *
            lam ^ w.length) := by
          refine mul_le_mul_of_nonneg_left (hL.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hconv (by positivity))
              (by positivity)
      _ ≤ _ := hfin
  exact ⟨key _ RT hRTs (fun s hs x hx ↦ ((hfacts1 s hs).2.2.2.1 x hx).1) hreV hRTb,
    key _ IT hITs (fun s hs x hx ↦ ((hfacts1 s hs).2.2.2.1 x hx).2) himV hITb⟩

/-- Time rows of every amplitude `parA k`, by induction on `k` from `timeRows_parA_aux_k0` and
`timeRows_parA_aux_step`: for `|w| + 2k ≤ imax` the real and imaginary parts have rows
`CC (γ + CX + Ξ₀) ^ EE phaseConv G (μ Θ) n t / (N l)² (λ / (N l)) ^ k λ ^ |w|` on the ball of radius
`2ℓ'`. -/
theorem timeRows_parA_aux_ind (jm imax : ℕ) : ∀ k : ℕ, ∃ CC : ℝ, 0 ≤ CC ∧ ∃ EE : ℕ,
    ∀ {a b : ℝ}, a < b → ∀ (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' Ξ₀ μ Θ : ℝ),
      (∀ t ∈ Icc a b, PhaseHyp (X t) M γ CX ℓ') → PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : ℝ → R2 → ℝ) (G : ℕ → ℝ → ℝ) (lam : ℝ),
      EnvTimeRows (Icc a b) g ℓ' G lam (N * l) jm imax → μ ≤ lam →
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length + 2 * k ≤ imax →
      ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin n (fun s ↦ (parA N (phiL l (X s)) (g s) k x).re) (Icc a b) t) y| ≤
          CC * (γ + CX + Ξ₀) ^ EE * (phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ k) *
            lam ^ w.length ∧
        |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin n (fun s ↦ (parA N (phiL l (X s)) (g s) k x).im) (Icc a b) t) y| ≤
          CC * (γ + CX + Ξ₀) ^ EE * (phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ k) *
            lam ^ w.length
  | 0 => by
      obtain ⟨C, hC0, e, hC⟩ := timeRows_parA_aux_k0 jm imax
      refine ⟨C, hC0, e, ?_⟩
      intro a b hab X M γ CX ℓ' Ξ₀ μ Θ hX hXr N hN l hl g G lam hg hμlam n hn t ht w hw y hy
      exact hC hab X M γ CX ℓ' Ξ₀ μ Θ hX hXr N hN l hl g G lam hg hμlam n hn t ht w (by omega) y hy
  | k + 1 => by
      obtain ⟨C, hC0, e, hC⟩ := timeRows_parA_aux_ind jm imax k
      exact timeRows_parA_aux_step jm imax k C hC0 e hC

/-- A cnorm bound with the uniform constant `(∑ Cf) Bc ^ (∑ ef)` from pointwise rows with the
constant `Cf k Bc ^ ef k` of one order `k ≤ imax`, when `1 ≤ Bc` and `1 ≤ lam`. -/
theorem cnormOn_le_uniform_of_rows {S : Set R2} {f : R2 → ℝ} {imax k j : ℕ}
    (hk : k ≤ imax) {Cf : ℕ → ℝ}
    {ef : ℕ → ℕ} (hCf0 : ∀ k, 0 ≤ Cf k) {Bc Z lam : ℝ} (hb1 : 1 ≤ Bc) (hZ : 0 ≤ Z) (hlam1 : 1 ≤ lam)
    (h : ∀ w : List (Fin 2), w.length ≤ j → ∀ y ∈ S, |iteratedPartialDeriv w f y| ≤
      Cf k * Bc ^ ef k * Z * lam ^ w.length) :
    Analysis.cnormOn S j f ≤ ENNReal.ofReal ((∑ k ∈ Finset.range (imax + 1), Cf k) *
      Bc ^ (∑ k ∈ Finset.range (imax + 1), ef k) * (Z * lam ^ j)) := by
  have hCs0 : 0 ≤ ∑ k ∈ Finset.range (imax + 1), Cf k := Finset.sum_nonneg fun k _ ↦ hCf0 k
  have hkm : k ∈ Finset.range (imax + 1) := Finset.mem_range.mpr (by omega)
  have hle : Cf k * Bc ^ ef k ≤ (∑ k ∈ Finset.range (imax + 1), Cf k) * Bc ^
      (∑ k ∈ Finset.range (imax + 1), ef k) :=
    mul_le_mul (Finset.single_le_sum (fun k _ ↦ hCf0 k) hkm)
      (pow_le_pow_right₀ hb1 (Finset.single_le_sum (fun k _ ↦ Nat.zero_le (ef k)) hkm))
        (by positivity) hCs0
  refine Analysis.cnormOn_le_of_forall fun w hw y hy ↦ (h w hw y hy).trans ?_
  calc Cf k * Bc ^ ef k * Z * lam ^ w.length
      ≤ (∑ k ∈ Finset.range (imax + 1), Cf k) * Bc ^
        (∑ k ∈ Finset.range (imax + 1), ef k) * Z * lam ^ j :=
        mul_le_mul (mul_le_mul_of_nonneg_right hle hZ) (pow_le_pow_right₀ hlam1 hw) (by positivity)
          (by positivity)
    _ = _ := by ring

/-- Time rows of the amplitudes of the local velocity, the time version of
`exists_cnormOnC_parA_le`. For a phase family with `PhaseHyp` and phase time rows `Ξ₀, μ, Θ`, and an
envelope family with time rows `G` and `μ ≤ λ`, the `n`-th time derivatives of the real and
imaginary parts of `parA k` have `C^j` norm on the ball of radius `2ℓ'` at most
`C (γ + CX + Ξ₀) ^ e phaseConv G (μ Θ) n t / (N l)² (λ / (N l)) ^ k λ ^ j`, for `n ≤ jm` and
`j + 2k ≤ imax`. The constants depend only on `jm` and `imax`. -/
theorem timeRows_parA : ∀ jm imax : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ {a b : ℝ}, a < b → ∀ (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' Ξ₀ μ Θ : ℝ),
      (∀ t ∈ Icc a b, PhaseHyp (X t) M γ CX ℓ') → PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : ℝ → R2 → ℝ) (G : ℕ → ℝ → ℝ) (lam : ℝ),
      EnvTimeRows (Icc a b) g ℓ' G lam (N * l) jm imax → μ ≤ lam →
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ j k : ℕ, j + 2 * k ≤ imax →
        Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) j
            (fun x ↦ iteratedDerivWithin n (fun s ↦
              (parA N (phiL l (X s)) (g s) k x).re) (Icc a b) t) ≤
          ENNReal.ofReal (C * (γ + CX + Ξ₀) ^ e *
            (phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ j)) ∧
        Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) j
            (fun x ↦ iteratedDerivWithin n (fun s ↦
              (parA N (phiL l (X s)) (g s) k x).im) (Icc a b) t) ≤
          ENNReal.ofReal (C * (γ + CX + Ξ₀) ^ e *
            (phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ j)) := by
  intro jm imax
  choose Cf hCf0 ef hCf using timeRows_parA_aux_ind jm imax
  refine ⟨∑ k ∈ Finset.range (imax + 1), Cf k, Finset.sum_nonneg fun k _ ↦
      hCf0 k, ∑ k ∈ Finset.range (imax + 1), ef k, ?_⟩
  intro a b hab X M γ CX ℓ' Ξ₀ μ Θ hX hXr N hN l hl g G lam hg hμlam n hn t ht j k hjk
  obtain ⟨_, hlam1, _, _, hG0, _, _⟩ := timeRows_parA_aux_grows hab hg
  have hγ := (hX a (left_mem_Icc.mpr hab.le)).one_le_γ
  have hCX := (hX a (left_mem_Icc.mpr hab.le)).CX_pos
  have hR0 : 0 ≤ μ * Θ := by nlinarith [hXr.2.2.1, hXr.2.2.2.1]
  have hPC : 0 ≤ phaseConv G (μ * Θ) n t := Finset.sum_nonneg fun i hi ↦
    mul_nonneg (hG0 i ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hn) t ht)
      (pow_nonneg hR0 _)
  have hZ : 0 ≤ phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ k := by positivity
  have hrow := hCf k hab X M γ CX ℓ' Ξ₀ μ Θ hX hXr N hN l hl g G lam hg hμlam n hn t ht
  have hb1 : 1 ≤ γ + CX + Ξ₀ := by linarith [hXr.2.1]
  exact ⟨cnormOn_le_uniform_of_rows (by omega) hCf0 hb1 hZ hlam1 fun w hw y hy ↦
      (hrow w (by omega) y hy).1,
    cnormOn_le_uniform_of_rows (by omega) hCf0 hb1 hZ hlam1 fun w hw y hy ↦
      (hrow w (by omega) y hy).2⟩

/-- A linear combination `α u + β v` of jointly smooth families is jointly smooth, and pointwise
rows `A λ ^ |w|` and `B λ ^ |w|` of `u` and `v` on a set give it the rows `(|α| A + |β| B) λ ^ |w|`
there. -/
theorem timeRows_quad_pres_aux_lin2 {a b : ℝ} (hab : a < b) {S : Set R2} (u v : ℝ → R2 → ℝ)
    (hu : EnvSmooth (Icc a b) u) (hv : EnvSmooth (Icc a b) v) (α β : ℝ) (n k : ℕ) (A B lam : ℝ)
    (t : ℝ) (ht : t ∈ Icc a b)
    (hub : ∀ w : List (Fin 2), w.length ≤ k → ∀ y ∈ S,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦ u s x) (Icc a b) t) y| ≤
          A * lam ^ w.length)
    (hvb : ∀ w : List (Fin 2), w.length ≤ k → ∀ y ∈ S,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦ v s x) (Icc a b) t) y| ≤
          B * lam ^ w.length) :
    EnvSmooth (Icc a b) (fun s x ↦ α * u s x + β * v s x) ∧
    ∀ w : List (Fin 2), w.length ≤ k → ∀ y ∈ S,
      |iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin n (fun s ↦ α * u s x + β * v s x) (Icc a b) t) y| ≤
        (|α| * A + |β| * B) * lam ^ w.length := by
  refine ⟨(contDiffOn_const.mul hu).add (contDiffOn_const.mul hv), fun w hw y hy ↦ ?_⟩
  have hUq : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hus := timeRows_mul_fun_aux_xsmooth hab u hu n t ht
  have hvs := timeRows_mul_fun_aux_xsmooth hab v hv n t ht
  have hfun : (fun x ↦ iteratedDerivWithin n (fun s ↦ α * u s x + β * v s x) (Icc a b) t) =
      fun x ↦ α * iteratedDerivWithin n (fun s ↦ u s x) (Icc a b) t +
        β * iteratedDerivWithin n (fun s ↦ v s x) (Icc a b) t := by
    funext x
    have hcu : ContDiffWithinAt ℝ (n : ℕ) (fun s ↦ α * u s x) (Icc a b) t :=
      (contDiffWithinAt_const.mul ((timeRows_mul_fun_aux_tslice hab u hu x) t ht)).of_le
        (by exact_mod_cast le_top)
    have hcv : ContDiffWithinAt ℝ (n : ℕ) (fun s ↦ β * v s x) (Icc a b) t :=
      (contDiffWithinAt_const.mul ((timeRows_mul_fun_aux_tslice hab v hv x) t ht)).of_le
        (by exact_mod_cast le_top)
    rw [iteratedDerivWithin_fun_add ht hUq hcu hcv, iteratedDerivWithin_const_mul_field,
      iteratedDerivWithin_const_mul_field]
  rw [hfun]
  have hsplit := Analysis.iterPartial_add (f := fun x ↦
      α * iteratedDerivWithin n (fun s ↦ u s x) (Icc a b) t)
    (g := fun x ↦ β * iteratedDerivWithin n (fun s ↦ v s x) (Icc a b) t) (n := w.length)
    ((contDiff_const.mul hus).of_le (by exact_mod_cast le_top))
    ((contDiff_const.mul hvs).of_le (by exact_mod_cast le_top)) w le_rfl
  rw [hsplit]
  dsimp only
  rw [Analysis.iterPartial_const_mul α _ w, Analysis.iterPartial_const_mul β _ w, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hub w hw y hy) (abs_nonneg _)
  · rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hvb w hw y hy) (abs_nonneg _)

/-- A finite sum of jointly smooth families with rows `A i λ ^ |w|` is jointly smooth with rows
`(∑ A i) λ ^ |w|`. -/
theorem timeRows_quad_pres_aux_linSum {a b : ℝ} (hab : a < b) (u : ℕ → ℝ → R2 → ℝ) (n k : ℕ)
    (A : ℕ → ℝ) (lam : ℝ)
    (t : ℝ) (ht : t ∈ Icc a b) : ∀ (M : ℕ), (∀ i < M, EnvSmooth (Icc a b) (u i)) →
    (∀ i < M, 0 ≤ A i) →
    (∀ i < M, ∀ w : List (Fin 2), w.length ≤ k → ∀ y : R2,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦ u i s x) (Icc a b) t) y| ≤
          A i * lam ^ w.length) →
    EnvSmooth (Icc a b) (fun s x ↦ ∑ i ∈ Finset.range M, u i s x) ∧
    ∀ w : List (Fin 2), w.length ≤ k → ∀ y : R2,
      |iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin n (fun s ↦ ∑ i ∈ Finset.range M, u i s x) (Icc a b) t) y| ≤
        (∑ i ∈ Finset.range M, A i) * lam ^ w.length := by
  intro M
  induction M with
  | zero =>
    intro _ _ _
    simp only [Finset.range_zero, Finset.sum_empty, zero_mul]
    refine ⟨contDiffOn_const, fun w _ y ↦ ?_⟩
    have h0 : (fun _ : R2 ↦ iteratedDerivWithin n (fun _ : ℝ ↦ (0 : ℝ)) (Icc a b) t) =
        fun _ ↦ 0 := by
      norm_num
    rw [h0, Analysis.iterPartial_zero w]
    simp
  | succ M ih =>
    intro hs hA hb
    obtain ⟨ihs, ihb⟩ := ih (fun i hi ↦ hs i (by omega)) (fun i hi ↦ hA i (by omega))
        (fun i hi ↦ hb i (by omega))
    obtain ⟨h1, h2⟩ := timeRows_quad_pres_aux_lin2 hab (S := univ) _ _ ihs (hs M (by omega)) 1 1
        n k _ _ lam t ht
      (fun w hw y _ ↦ ihb w hw y) (fun w hw y _ ↦ hb M (by omega) w hw y)
    have hfun : (fun s x ↦ ∑ i ∈ Finset.range (M + 1), u i s x) =
        fun s x ↦ 1 * (∑ i ∈ Finset.range M, u i s x) + 1 * u M s x := by
      funext s x; rw [Finset.sum_range_succ]; ring
    have hfun2 :
        (fun x ↦ iteratedDerivWithin n (fun s ↦ ∑ i ∈ Finset.range (M + 1), u i s x) (Icc a b) t) =
        fun x ↦ iteratedDerivWithin n (fun s ↦ 1 * (∑ i ∈ Finset.range M, u i s x) + 1 * u M s x)
          (Icc a b) t := by
      funext x; congr 1; funext s; rw [Finset.sum_range_succ]; ring
    refine ⟨by rw [hfun]; exact h1, fun w hw y ↦ ?_⟩
    rw [hfun2]
    refine (h2 w hw y (mem_univ _)).trans (le_of_eq ?_)
    rw [Finset.sum_range_succ, abs_one]; ring

end Layer
end BoussinesqBlowup
