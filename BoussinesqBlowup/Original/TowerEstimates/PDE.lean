/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Analysis.LinearComp
import BoussinesqBlowup.Original.Basic
import BoussinesqBlowup.Original.TowerEstimates.Reduced
import PDE.FDeriv.PartialDeriv.Support.Iterated

public import BoussinesqBlowup.Original.TowerEstimates.PDE.SiteJet
import BoussinesqBlowup.Original.Lit.PotentialTheory
public import BoussinesqBlowup.Original.TowerData.Threshold

/-!
# Discharging the analytic rows of the layer estimates

The stage argument in `BoussinesqBlowup.Tower` takes three analytic inputs as hypotheses on the
constants: the background gauge rows `Tower.BackgroundGaugeRows`, the site jet row
`Tower.R1primeRow` and the Taylor rows `Tower.TaylorRows`. `pde_rows_discharge` proves all three for
suitable gauge exponents `Cg`, error exponents `Cε` and frequency thresholds `Nrow`.
`backgroundRows_above` bounds the derivatives of the background seen by layer `m`, the stirring flow
plus the base and the older layers, by powers of the frequency, using `C^k` bounds of wave packets
and of the Biot-Savart velocity. The site jet row `R1primeRow_above` is in
`BoussinesqBlowup.TowerEstimates.PDE.SiteJet`.

## The step: the tower estimates

The fifth step of the construction proves the estimates on a tower that the stage step takes as
inputs: the analytic rows, which bound the backgrounds that the layers see, and Theorem R, which
bounds the tower quantities at the origin along a partial run of a stage.

### Main results of the step

* `BoussinesqBlowup.TowerEstimates.pde_rows_discharge`: for every `E₀` there are a gauge exponent
  `Cg ≥ E₀`, an error exponent `Cε ≥ Cg` and thresholds such that the background gauge rows
  `BoussinesqBlowup.Tower.BackgroundGaugeRows`, the site jet row `BoussinesqBlowup.Tower.R1primeRow`
  and the Taylor rows `BoussinesqBlowup.Tower.TaylorRows` hold.
* `BoussinesqBlowup.TowerEstimates.R1primeRow_above`: the site jet row, for every gauge exponent
  `Cg ≥ 1` and every large threshold.
* `BoussinesqBlowup.TowerEstimates.TowerData.reduced_amplitude_exact`: once the ramp is over, the
  amplitudes of a layer solve the reduced equations `Θ' = -(ξ^⊥ · G) Ω / |ξ|^2` and
  `Ω' = κ ξ₀ Θ`.
* Theorem R, on the inputs `BoussinesqBlowup.TowerEstimates.TowerData.RInputs` of a partial run of
  stage `k` up to `t`:
  `BoussinesqBlowup.TowerEstimates.TowerData.RInputs.angles` bounds the relative angles and the
  tilts of the layers, `BoussinesqBlowup.TowerEstimates.TowerData.RInputs.orr` keeps the gradient
  amplitude of every layer within a factor `exp 0.008` of its flat value,
  `BoussinesqBlowup.TowerEstimates.TowerData.RInputs.h1m_of_isKinOn` gives Hypothesis H1 for every
  layer `1 ≤ m ≤ k` with the constant `1.05 C m`, and
  `BoussinesqBlowup.TowerEstimates.TowerData.RInputs.closed` gives the stage condition on the
  whole closed interval `[T.t k, t]`.

### How the step works

The background of layer `m` is the stirring flow plus the base and the older layers, so its
derivatives are bounded by powers of the frequency through the `C^k` bounds of wave packets and
of the Biot-Savart velocity (`BoussinesqBlowup.TowerEstimates.backgroundRows_above`). The site jet
row holds because every built layer vanishes at the origin with its velocity and vorticity
gradient: the Biot-Savart velocity of a smooth, compactly supported, even vorticity vanishes
there. Theorem R compares the site gradients of the layers with the model gradients built from the
amplitudes and unit wave vectors
(`BoussinesqBlowup.TowerEstimates.TowerData.site_coefficients_perturbed`), and integrates the rates
of the feed, of the kinematic coefficients, of `log A_m` and of the relative angles along the run.

### Place in the proof

The step uses the layers (`BoussinesqBlowup/Layer/`) and the tower data
(`BoussinesqBlowup/TowerData/`). The evolution reads the reduced equations off a tower, the stage
step runs Theorem R inside its bootstrap, and the tower and the solution read its results.
-/

public section

noncomputable section
open Real Set MeasureTheory Finset
namespace BoussinesqBlowup
namespace TowerEstimates
open Layer Tower PDE

/-- `c sin(ξ · x) + d cos(ξ · x)` is smooth. -/
private theorem backgroundRows_above_aux_trig_smooth (ξ : R2) (c d : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : R2 ↦ c * Real.sin (inner ℝ ξ x) + d * Real.cos (inner ℝ ξ x)) := by
  have hI : ContDiff ℝ (⊤ : ℕ∞) (fun x : R2 ↦ inner ℝ ξ x) := (innerSL ℝ ξ).contDiff
  exact (contDiff_const.mul (Real.contDiff_sin.comp hI)).add
      (contDiff_const.mul (Real.contDiff_cos.comp hI))

/-- Every iterated partial of `c₀ sin(ξ · x) + d₀ cos(ξ · x)` has the same form with
`|c| + |d| ≤ (|c₀| + |d₀|) |ξ|^|w|`. -/
theorem backgroundRows_above_aux_iter_trig (ξ : R2) (c₀ d₀ : ℝ) :
    ∀ w : List (Fin 2), ∃ c d : ℝ, |c| + |d| ≤ (|c₀| + |d₀|) * ‖ξ‖ ^ w.length ∧
      iteratedPartialDeriv w (fun x : R2 ↦
        c₀ * Real.sin (inner ℝ ξ x) + d₀ * Real.cos (inner ℝ ξ x)) =
        fun x ↦ c * Real.sin (inner ℝ ξ x) + d * Real.cos (inner ℝ ξ x)
  | [] => ⟨c₀, d₀, by simp, rfl⟩
  | i :: w => by
      obtain ⟨c, d, hcd, heq⟩ := backgroundRows_above_aux_iter_trig ξ c₀ d₀ w
      refine ⟨-(d * ξ i), c * ξ i, ?_, ?_⟩
      · have hξi : |ξ i| ≤ ‖ξ‖ := by
          have := PiLp.norm_apply_le ξ i
          simpa [Real.norm_eq_abs] using this
        simp only [List.length_cons, pow_succ]
        calc |-(d * ξ i)| + |c * ξ i| = (|c| + |d|) * |ξ i| := by
              rw [abs_neg, abs_mul, abs_mul]; ring
          _ ≤ (|c₀| + |d₀|) * ‖ξ‖ ^ w.length * ‖ξ‖ :=
              mul_le_mul hcd hξi (abs_nonneg _) (by positivity)
          _ = _ := by ring
      · change PDE.partialDeriv i (iteratedPartialDeriv w _) = _
        rw [heq, backgroundRows_above_aux_pd_trig]

/-- `‖c₀ sin(ξ · x) + d₀ cos(ξ · x)‖_{C^k} ≤ (|c₀| + |d₀|) max(1, |ξ|)^k`. -/
private theorem backgroundRows_above_aux_cn_trig (ξ : R2) (c₀ d₀ : ℝ) (k : ℕ) :
    Analysis.cnorm k (fun x : R2 ↦ c₀ * Real.sin (inner ℝ ξ x) + d₀ * Real.cos (inner ℝ ξ x)) ≤
      ENNReal.ofReal ((|c₀| + |d₀|) * (max 1 ‖ξ‖) ^ k) := by
  refine Analysis.cnorm_le_of_forall_le fun w hw x ↦ ?_
  obtain ⟨c, d, hcd, heq⟩ := backgroundRows_above_aux_iter_trig ξ c₀ d₀ w
  rw [heq]
  have h0 : 0 ≤ |c₀| + |d₀| := by positivity
  calc |c * Real.sin (inner ℝ ξ x) + d * Real.cos (inner ℝ ξ x)| ≤ |c| + |d| := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]; nlinarith [Real.abs_sin_le_one (inner ℝ ξ x), abs_nonneg c,
            abs_nonneg (Real.sin (inner ℝ ξ x))]
        · rw [abs_mul]; nlinarith [Real.abs_cos_le_one (inner ℝ ξ x), abs_nonneg d,
            abs_nonneg (Real.cos (inner ℝ ξ x))]
    _ ≤ (|c₀| + |d₀|) * ‖ξ‖ ^ w.length := hcd
    _ ≤ (|c₀| + |d₀|) * (max 1 ‖ξ‖) ^ w.length := by
        gcongr; exact le_max_right _ _
    _ ≤ (|c₀| + |d₀|) * (max 1 ‖ξ‖) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left _ _) hw) h0

/-- If the entries of `A` are at most `1` and the partials of `g` up to order `n` are bounded by
`C`, then the iterated partials of `g ∘ A` up to order `n` are bounded by `2^n C`. -/
private theorem backgroundRows_above_aux_iter_comp_clm (A : R2 →L[ℝ] R2)
    (hA : ∀ i j, |A (EuclideanSpace.single i (1 : ℝ)) j| ≤ 1) :
    ∀ (n : ℕ) (g : R2 → ℝ), ContDiff ℝ (⊤ : ℕ∞) g → ∀ C : ℝ,
      (∀ w : List (Fin 2), w.length ≤ n → ∀ y, |iteratedPartialDeriv w g y| ≤ C) →
      ∀ w : List (Fin 2), w.length ≤ n →
      ∀ x, |iteratedPartialDeriv w (fun x ↦ g (A x)) x| ≤ 2 ^ n * C
  | 0, g, _, C, hC, w, hw, x => by
      have : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hw)
      subst this
      simpa [iteratedPartialDeriv_word] using hC [] (by simp) (A x)
  | n + 1, g, hg, C, hC, w, hw, x => by
      have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC [] (by simp) 0)
      rcases List.eq_nil_or_concat w with rfl | ⟨w', j, rfl⟩
      · have h1 := hC [] (by simp) (A x)
        simp only [iteratedPartialDeriv_word] at h1 ⊢
        calc |g (A x)| ≤ C := h1
          _ ≤ 2 ^ (n + 1) * C := le_mul_of_one_le_left hC0 (one_le_pow₀ (by norm_num))
      · simp only [List.concat_eq_append] at hw ⊢
        have hw' : w'.length ≤ n := by simpa using hw
        have hdg : Differentiable ℝ g := hg.differentiable (by simp)
        rw [Analysis.iterPartial_append]
        have hpd : iteratedPartialDeriv [j] (fun x ↦ g (A x)) = fun x ↦
            (A (EuclideanSpace.single j (1 : ℝ))) 0 * ∂[0] g (A x) +
              (A (EuclideanSpace.single j (1 : ℝ))) 1 * ∂[1] g (A x) :=
          Evolution.cnorm_compLinear_le_aux_chain hdg A j
        rw [hpd]
        have hs : ∀ l : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (∂[l] g) := fun l ↦
          contDiff_top_iteratedPartialDeriv hg [l]
        have hc : ∀ l : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦
            (A (EuclideanSpace.single j (1 : ℝ))) l * ∂[l] g (A x)) :=
          fun l ↦ contDiff_const.mul ((hs l).comp A.contDiff)
        rw [Analysis.iterPartial_add (contDiff_infty.1 (hc 0) w'.length)
            (contDiff_infty.1 (hc 1) w'.length) w' le_rfl]
        simp only [Analysis.iterPartial_const_mul]
        have hIH : ∀ l : Fin 2, |iteratedPartialDeriv w' (fun x ↦ ∂[l] g (A x)) x| ≤ 2 ^ n * C := by
          intro l
          refine backgroundRows_above_aux_iter_comp_clm A hA n (∂[l] g) (hs l) C ?_ w' hw' x
          intro v hv y
          have : iteratedPartialDeriv v (∂[l] g) = iteratedPartialDeriv (v ++ [l]) g := by
            rw [Analysis.iterPartial_append]; rfl
          rw [this]
          exact hC _ (by simp; omega) y
        calc |(A (EuclideanSpace.single j (1 : ℝ))) 0 * iteratedPartialDeriv w'
              (fun x ↦ ∂[0] g (A x)) x +
              (A (EuclideanSpace.single j (1 : ℝ))) 1 * iteratedPartialDeriv w'
                (fun x ↦ ∂[1] g (A x)) x|
            ≤ |(A (EuclideanSpace.single j (1 : ℝ))) 0| * |iteratedPartialDeriv w'
              (fun x ↦ ∂[0] g (A x)) x| +
              |(A (EuclideanSpace.single j (1 : ℝ))) 1| * |iteratedPartialDeriv w'
                  (fun x ↦ ∂[1] g (A x)) x| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ 1 * (2 ^ n * C) + 1 * (2 ^ n * C) := by
              gcongr
              · exact hA j 0
              · exact hIH 0
              · exact hA j 1
              · exact hIH 1
          _ = 2 ^ (n + 1) * C := by ring

/-- A rotation is a linear isometry with entries at most `1`. -/
private theorem backgroundRows_above_aux_rot_clm (a : ℝ) :
    ∃ A : R2 →L[ℝ] R2, (∀ x, rot a x = A x) ∧ (∀ i j, |A (EuclideanSpace.single i (1 : ℝ)) j| ≤ 1) ∧
    (∀ x, ‖A x‖ = ‖x‖) := by
  refine ⟨Real.cos a • ContinuousLinearMap.id ℝ R2 + Real.sin a • Jop, ?_, ?_, ?_⟩
  · intro x
    ext k
    fin_cases k <;>
      simp [rot, Jop, e, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        EuclideanSpace.inner_single_left] <;> ring
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Jop, e, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        EuclideanSpace.inner_single_left, Real.abs_cos_le_one, Real.abs_sin_le_one]
  · intro x
    have h1 :=
      BoussinesqBlowup.normSq_coord
        ((Real.cos a • ContinuousLinearMap.id ℝ R2 + Real.sin a • Jop) x)
    have h2 := BoussinesqBlowup.normSq_coord x
    have hc : ((Real.cos a • ContinuousLinearMap.id ℝ R2 + Real.sin a • Jop) x) 0 =
        Real.cos a * x 0 - Real.sin a * x 1 ∧
        ((Real.cos a • ContinuousLinearMap.id ℝ R2 + Real.sin a • Jop) x) 1 =
          Real.sin a * x 0 + Real.cos a * x 1 := by
      constructor <;>
        simp [Jop, e, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
          EuclideanSpace.inner_single_left] <;> ring
    rw [hc.1, hc.2] at h1
    have hsq : ‖(Real.cos a • ContinuousLinearMap.id ℝ R2 + Real.sin a • Jop) x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [h1, h2]; nlinarith [Real.cos_sq_add_sin_sq a]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- A smooth cutoff `χ` composed with a rotation is smooth, with derivative bounds and support
bounds that do not depend on the angle. -/
private theorem backgroundRows_above_aux_comp_rot (χ : R2 → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (a : ℝ)
    (k : ℕ) (C : ℝ)
    (hC : ∀ w : List (Fin 2), w.length ≤ k → ∀ y, |iteratedPartialDeriv w χ y| ≤ C) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ χ (rot a x)) ∧
    (∀ w : List (Fin 2), w.length ≤ k →
      ∀ x, |iteratedPartialDeriv w (fun x ↦ χ (rot a x)) x| ≤ 2 ^ k * C) ∧
    (∀ R : ℝ, tsupport χ ⊆ Metric.closedBall (0 : R2) R →
      tsupport (fun x ↦ χ (rot a x)) ⊆ Metric.closedBall (0 : R2) R) := by
  obtain ⟨A, hrot, hA, hnorm⟩ := backgroundRows_above_aux_rot_clm a
  have hfun : (fun x ↦ χ (rot a x)) = fun x ↦ χ (A x) := funext fun x ↦ by rw [hrot]
  rw [hfun]
  refine ⟨hχ.comp A.contDiff, backgroundRows_above_aux_iter_comp_clm A hA k χ hχ C hC, ?_⟩
  intro R hR
  refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
  have hAx : A x ∈ tsupport χ := subset_tsupport _ hx
  have := hR hAx
  rw [Metric.mem_closedBall, dist_zero_right] at this ⊢
  rwa [hnorm] at this

/-- The Biot–Savart velocity of a smooth vorticity supported in the ball of radius `ρ` has iterated
partials up to order `k` bounded by `2ρ M` when those of the vorticity are bounded by `M`. -/
private theorem backgroundRows_above_aux_biot (ζ : R2 → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (ρ : ℝ) (hρ : 0 < ρ) (hs : tsupport ζ ⊆ Metric.ball (0 : R2) ρ) (k : ℕ) (M : ℝ)
    (hM : ∀ w : List (Fin 2), w.length ≤ k → ∀ y, |iteratedPartialDeriv w ζ y| ≤ M) (j : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ biotSavart ζ x j) ∧
    ∀ w : List (Fin 2), w.length ≤ k → ∀ x, |iteratedPartialDeriv w (fun x ↦ biotSavart ζ x j) x| ≤
      2 * ρ * M := by
  have hP := Lit.potential_theory_R2
  have hc : HasCompactSupport ζ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) ρ) (isClosed_tsupport ζ)
      (hs.trans Metric.ball_subset_closedBall)
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (biotSavart ζ) := biotSavart_contDiff hP ζ hζ hc
  refine ⟨contDiff_euclidean.1 hsm j, fun w hw x ↦ ?_⟩
  rw [biotSavart_iterPartial_comm hP ζ hζ hc w j]
  have hζ' : ContDiff ℝ (⊤ : ℕ∞) (iteratedPartialDeriv w ζ) := by
    exact contDiff_top_iteratedPartialDeriv hζ w
  have hs' : tsupport (iteratedPartialDeriv w ζ) ⊆ Metric.ball (0 : R2) ρ := by
    exact (tsupport_iteratedPartialDeriv_subset w _).trans hs
  have hM' : ∀ y, |iteratedPartialDeriv w ζ y| ≤ M := by grind
  have hb := biotSavart_sup hP ρ hρ _ hζ' hs' M hM' x
  have hcoord : |biotSavart (iteratedPartialDeriv w ζ) x j| ≤
      ‖biotSavart (iteratedPartialDeriv w ζ) x‖ := by
    have := PiLp.norm_apply_le (biotSavart (iteratedPartialDeriv w ζ) x) j
    simpa [Real.norm_eq_abs] using this
  exact hcoord.trans hb

/-- A wave packet `(c₀ sin(ξ · x) + d₀ cos(ξ · x)) χ(rot a x)` is smooth, supported in the ball of
`χ`, and its partials up to order `k` are bounded by `2^k (|c₀| + |d₀|) max(1, |ξ|)^k 2^K Cχ`. -/
theorem backgroundRows_above_aux_packet (χ : R2 → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (Rχ : ℝ)
    (hsuppχ : tsupport χ ⊆ Metric.closedBall (0 : R2) Rχ) (K : ℕ) (Cχ : ℝ)
    (hCχ : ∀ w : List (Fin 2), w.length ≤ K → ∀ y, |iteratedPartialDeriv w χ y| ≤ Cχ) (ξ : R2)
    (c₀ d₀ a : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : R2 ↦
      (c₀ * Real.sin (inner ℝ ξ x) + d₀ * Real.cos (inner ℝ ξ x)) * χ (rot a x)) ∧
    tsupport (fun x : R2 ↦
      (c₀ * Real.sin (inner ℝ ξ x) + d₀ * Real.cos (inner ℝ ξ x)) * χ (rot a x)) ⊆
      Metric.closedBall (0 : R2) Rχ ∧
    HasCompactSupport (fun x : R2 ↦
      (c₀ * Real.sin (inner ℝ ξ x) + d₀ * Real.cos (inner ℝ ξ x)) * χ (rot a x)) ∧
    ∀ k ≤ K, ∀ w : List (Fin 2), w.length ≤ k → ∀ x,
      |iteratedPartialDeriv w (fun x : R2 ↦
          (c₀ * Real.sin (inner ℝ ξ x) + d₀ * Real.cos (inner ℝ ξ x)) * χ (rot a x)) x| ≤
        2 ^ k * ((|c₀| + |d₀|) * (max 1 ‖ξ‖) ^ k) * (2 ^ K * Cχ) := by
  obtain ⟨hgs, hgb, hgsupp⟩ := backgroundRows_above_aux_comp_rot χ hχ a K Cχ hCχ
  have hfs := backgroundRows_above_aux_trig_smooth ξ c₀ d₀
  have hsupp : tsupport (fun x : R2 ↦
      (c₀ * Real.sin (inner ℝ ξ x) + d₀ * Real.cos (inner ℝ ξ x)) * χ (rot a x)) ⊆
      Metric.closedBall (0 : R2) Rχ :=
    (tsupport_mul_subset_right (f := fun x : R2 ↦
      c₀ * Real.sin (inner ℝ ξ x) + d₀ * Real.cos (inner ℝ ξ x))
      (g := fun x ↦ χ (rot a x))).trans (hgsupp Rχ hsuppχ)
  have hcs : HasCompactSupport (fun x : R2 ↦
      (c₀ * Real.sin (inner ℝ ξ x) + d₀ * Real.cos (inner ℝ ξ x)) * χ (rot a x)) :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) Rχ) (isClosed_tsupport _) hsupp
  have hcsg : HasCompactSupport (fun x ↦ χ (rot a x)) :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) Rχ) (isClosed_tsupport _)
      (hgsupp Rχ hsuppχ)
  have hC0 : 0 ≤ Cχ := (abs_nonneg _).trans (hCχ [] (by simp) 0)
  refine ⟨hfs.mul hgs, hsupp, hcs, fun k hk w hw x ↦ ?_⟩
  have hprod_ne : Analysis.cnorm k (fun x : R2 ↦
      (c₀ * Real.sin (inner ℝ ξ x) + d₀ * Real.cos (inner ℝ ξ x)) * χ (rot a x)) ≠ ⊤ :=
    (Analysis.cnorm_lt_top (contDiff_infty.1 (hfs.mul hgs) k) hcs).ne
  have hf_le := backgroundRows_above_aux_cn_trig ξ c₀ d₀ k
  have hf_ne : Analysis.cnorm k (fun x : R2 ↦
      c₀ * Real.sin (inner ℝ ξ x) + d₀ * Real.cos (inner ℝ ξ x)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf_le
  have hg_ne : Analysis.cnorm k (fun x ↦ χ (rot a x)) ≠ ⊤ :=
    (Analysis.cnorm_lt_top (contDiff_infty.1 hgs k) hcsg).ne
  have hf_cn : Analysis.cn k (fun x : R2 ↦
      c₀ * Real.sin (inner ℝ ξ x) + d₀ * Real.cos (inner ℝ ξ x)) ≤
      (|c₀| + |d₀|) * (max 1 ‖ξ‖) ^ k :=
        (Analysis.cnorm_le_ofReal_iff hf_ne (by positivity)).1 hf_le
  have hg_cn : Analysis.cn k (fun x ↦ χ (rot a x)) ≤ 2 ^ K * Cχ :=
    Analysis.cn_le_of_forall_le (by positivity) fun v hv y ↦ hgb v (hv.trans hk) y
  calc |iteratedPartialDeriv w (fun x : R2 ↦
        (c₀ * Real.sin (inner ℝ ξ x) + d₀ * Real.cos (inner ℝ ξ x)) * χ (rot a x)) x|
      ≤ Analysis.cn k (fun x : R2 ↦
        (c₀ * Real.sin (inner ℝ ξ x) + d₀ * Real.cos (inner ℝ ξ x)) * χ (rot a x)) :=
        Analysis.abs_iterPartial_le_cn hprod_ne w hw x
    _ ≤ 2 ^ k * Analysis.cn k (fun x : R2 ↦
        c₀ * Real.sin (inner ℝ ξ x) + d₀ * Real.cos (inner ℝ ξ x)) *
          Analysis.cn k (fun x ↦ χ (rot a x)) :=
        Analysis.cn_mul_le (contDiff_infty.1 hfs k) (contDiff_infty.1 hgs k) hf_ne hg_ne
    _ ≤ 2 ^ k * ((|c₀| + |d₀|) * (max 1 ‖ξ‖) ^ k) * (2 ^ K * Cχ) := by
        gcongr
        exact Analysis.cn_nonneg _ _

/-- A power of a logarithm is absorbed by the variable: `|c| (a log L + b)^S ≤ L` for large `L`. -/
theorem backgroundRows_above_aux_log_absorb (c a b : ℝ) (S : ℕ) :
    ∃ L₁ : ℝ, ∀ L : ℝ, L₁ ≤ L → |c| * (a * Real.log L + b) ^ S ≤ L := by
  have hc : 0 ≤ |c| := abs_nonneg c
  set c' : ℝ := |c| * (|a| + |b|) ^ S with hc'
  have hlo := (Real.isLittleO_pow_log_id_atTop (n := S)).def (show (0 : ℝ) <
      1 / (c' + 1) by positivity)
  rw [Filter.eventually_atTop] at hlo
  obtain ⟨L₀, hL₀⟩ := hlo
  refine ⟨max L₀ (Real.exp 1), fun L hL ↦ ?_⟩
  have hL0 : L₀ ≤ L := (le_max_left _ _).trans hL
  have hLe : Real.exp 1 ≤ L := (le_max_right _ _).trans hL
  have hLpos : 0 < L := (Real.exp_pos 1).trans_le hLe
  have hlog1 : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hLe
  have hlog0 : 0 ≤ Real.log L := zero_le_one.trans hlog1
  have h1 := hL₀ L hL0
  simp only [id, Real.norm_eq_abs, abs_pow, abs_of_nonneg hlog0, abs_of_nonneg hLpos.le] at h1
  have hab : |a * Real.log L + b| ≤ (|a| + |b|) * Real.log L := by
    calc |a * Real.log L + b| ≤ |a| * Real.log L + |b| := by
          refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
          rw [abs_mul, abs_of_nonneg hlog0]
      _ ≤ |a| * Real.log L + |b| * Real.log L := by nlinarith [abs_nonneg b]
      _ = (|a| + |b|) * Real.log L := by ring
  calc |c| * (a * Real.log L + b) ^ S ≤ |c| * |a * Real.log L + b| ^ S :=
        mul_le_mul_of_nonneg_left (by rw [← abs_pow]; exact le_abs_self _) hc
    _ ≤ |c| * ((|a| + |b|) * Real.log L) ^ S := by gcongr
    _ = c' * Real.log L ^ S := by rw [hc', mul_pow]; ring
    _ ≤ c' * (1 / (c' + 1) * L) := by gcongr
    _ ≤ L := by
        rw [← mul_assoc]
        have : c' * (1 / (c' + 1)) ≤ 1 := by
          rw [mul_one_div, div_le_one (by positivity)]; linarith
        nlinarith

/-- Along a chain of frequencies with `e ≤ N i` and `N i^2 ≤ N (i + 1)`, the number of layers is at
most `log N m` and every older frequency is at most `N m`. -/
theorem backgroundRows_above_aux_chain (N : ℕ → ℝ) (m : ℕ) (hm : 1 ≤ m)
    (h : ∀ i, 1 ≤ i → i < m → Real.exp 1 ≤ N i ∧ N i ^ 2 ≤ N (i + 1)) (hL : 2 ≤ Real.log (N m)) :
    (m : ℝ) ≤ Real.log (N m) ∧
    ∀ i, 1 ≤ i → i < m → N i ≤ N m ∧ 1 ≤ Real.log (N i) ∧ Real.log (N i) ≤ Real.log (N m) := by
  have hlog : ∀ i, 1 ≤ i → i < m → (2 : ℝ) ^ (i - 1) ≤ Real.log (N i) := by
    intro i hi him
    induction i with
    | zero => omega
    | succ j ih =>
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · simp only [zero_add, Nat.sub_self, pow_zero]
          have := (h 1 hi him).1
          rw [← Real.log_exp 1]
          exact Real.log_le_log (Real.exp_pos 1) this
        · have hjm : j < m := by omega
          have ihj := ih hj hjm
          have hNj : 0 < N j := (Real.exp_pos 1).trans_le (h j hj hjm).1
          have hsq := (h j hj hjm).2
          have : Real.log (N j ^ 2) ≤ Real.log (N (j + 1)) := Real.log_le_log (by positivity) hsq
          rw [Real.log_pow] at this
          calc (2 : ℝ) ^ (j + 1 - 1) = 2 * 2 ^ (j - 1) := by cas
            _ ≤ 2 * Real.log (N j) := by linarith
            _ ≤ Real.log (N (j + 1)) := by exact_mod_cast this
  have hmono : ∀ i, 1 ≤ i → i < m → N i ≤ N (i + 1) := by
    intro i hi him
    have hNi : 1 ≤ N i := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) (h i hi him).1
    calc N i ≤ N i ^ 2 := by nlinarith
      _ ≤ N (i + 1) := (h i hi him).2
  have hle : ∀ d i, 1 ≤ i → i + d ≤ m → N i ≤ N (i + d) := by
    intro d
    induction d with
    | zero => intro i _ _; simp
    | succ d ih =>
        intro i hi hid
        calc N i ≤ N (i + d) := ih i hi (by omega)
          _ ≤ N (i + d + 1) := hmono (i + d) (by omega) (by omega)
  have hNm : ∀ i, 1 ≤ i → i < m → N i ≤ N m := by
    intro i hi him
    have := hle (m - i) i hi (by omega)
    rwa [show i + (m - i) = m by omega] at this
  refine ⟨?_, fun i hi him ↦ ⟨hNm i hi him, ?_, ?_⟩⟩
  · rcases Nat.lt_or_ge m 2 with hm1 | hm2
    · have : m = 1 := by omega
      subst this; norm_num; linarith
    · have hm1 : 1 ≤ m - 1 := by omega
      have hlt : m - 1 < m := by omega
      have h2 := hlog (m - 1) hm1 hlt
      have hN : 0 < N (m - 1) := (Real.exp_pos 1).trans_le (h _ hm1 hlt).1
      have hsq := (h _ hm1 hlt).2
      rw [show m - 1 + 1 = m by omega] at hsq
      have hl : Real.log (N (m - 1) ^ 2) ≤ Real.log (N m) := Real.log_le_log (by positivity) hsq
      rw [Real.log_pow] at hl
      have hpow : (m : ℝ) ≤ 2 * 2 ^ (m - 1 - 1) := by
        have : (m : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by
          have h' : m ≤ 2 ^ (m - 1) := by
            have := Nat.lt_two_pow_self (n := m - 1)
            omega
          exact_mod_cast h'
        rw [show m - 1 = (m - 1 - 1) + 1 by omega, pow_succ] at this
        linarith
      push_cast at hl
      linarith
  · have h1 := hlog i hi him
    exact le_trans (one_le_pow₀ (by norm_num)) h1
  · have hN : 0 < N i := (Real.exp_pos 1).trans_le (h i hi him).1
    exact Real.log_le_log hN (hNm i hi him)

/-- If `βi = 2^h β ≤ 1/80`, then `β ≤ βi` and `h` is at most `⌈1/(80β)⌉`. -/
theorem backgroundRows_above_aux_dyadic (β βi : ℝ) (h : ℕ) (hβ : 0 < β) (hβi : βi = 2 ^ h * β)
    (hβi' : βi ≤ 1 / 80) : β ≤ βi ∧ h < Nat.ceil (1 / (80 * β)) + 1 := by
  have h2 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  refine ⟨by rw [hβi]; nlinarith, ?_⟩
  have hlt : (h : ℝ) < 2 ^ h := by exact_mod_cast Nat.lt_two_pow_self
  have hle : (2 : ℝ) ^ h ≤ 1 / (80 * β) := by
    rw [le_div_iff₀ (by positivity)]; rw [hβi] at hβi'; nlinarith
  have hceil : 1 / (80 * β) ≤ (Nat.ceil (1 / (80 * β)) : ℝ) := Nat.le_ceil _
  have : (h : ℝ) < (Nat.ceil (1 / (80 * β)) : ℝ) + 1 := by linarith
  exact_mod_cast this

/-- The size bound of an older layer, `Csz (log Ni)^Csz Ni^{βi - 1} Ni^k`, is at most a fixed power
of `L / (2β)` times a logarithmic factor, uniformly over the dyadic `βi ≥ β`. -/
theorem backgroundRows_above_aux_older (β βi βn L Ni Csz r : ℝ) (S k : ℕ)
    (hβ : 0 < β) (hβi : β ≤ βi)
    (hβi1 : βi ≤ 1) (hβn : β ≤ βn) (hβn' : βn ≤ 1 / 80) (hL : 2 ≤ L) (hNe : Real.exp 1 ≤ Ni)
    (hNi : Ni ≤ (L / (2 * βn)) ^ (4 / βi)) (hCsz : Csz ≤ S) (hS : 1 ≤ S) (hr : 0 ≤ r) :
    Csz * Real.log Ni ^ Csz * Ni ^ (-1 + βi) * Ni ^ (k : ℝ) ≤
      S * ((4 / β) * Real.log L + (4 / β) * Real.log (1 / (2 * β))) ^ S *
        (L / (2 * β)) ^ (4 * k / β) ∧
    Csz * Real.log Ni ^ Csz * (Ni * r) * Ni ^ (-1 + βi) * Ni ^ (k : ℝ) ≤
      S * ((4 / β) * Real.log L + (4 / β) * Real.log (1 / (2 * β))) ^ S * r * (L / (2 * β)) ^
        (4 * (k + 1) / β) := by
  have he1 : (1 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hNi1 : 1 ≤ Ni := he1.trans hNe
  have hNi0 : 0 < Ni := one_pos.trans_le hNi1
  have hlog1 : 1 ≤ Real.log Ni := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hNe
  have hlog0 : 0 ≤ Real.log Ni := zero_le_one.trans hlog1
  have hβi0 : 0 < βi := hβ.trans_le hβi
  have hβn0 : 0 < βn := hβ.trans_le hβn
  have hB1 : 1 ≤ L / (2 * βn) := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have hBB' : L / (2 * βn) ≤ L / (2 * β) :=
    div_le_div_of_nonneg_left (by linarith) (by positivity) (by nlinarith)
  have hB'1 : 1 ≤ L / (2 * β) := hB1.trans hBB'
  have hB0 : 0 < L / (2 * βn) := one_pos.trans_le hB1
  have hlogNi : Real.log Ni ≤ (4 / βi) * Real.log (L / (2 * βn)) := by
    have := Real.log_le_log hNi0 hNi
    rwa [Real.log_rpow hB0] at this
  have h4 : Real.log (L / (2 * β)) = Real.log L + Real.log (1 / (2 * β)) := by cas
  have hℓ : Real.log Ni ≤ (4 / β) * Real.log L + (4 / β) * Real.log (1 / (2 * β)) := by
    have h1 : Real.log (L / (2 * βn)) ≤ Real.log (L / (2 * β)) := Real.log_le_log hB0 hBB'
    have h2 : (0 : ℝ) ≤ Real.log (L / (2 * βn)) := Real.log_nonneg hB1
    have h3 : 4 / βi ≤ 4 / β := div_le_div_of_nonneg_left (by norm_num) hβ hβi
    calc Real.log Ni ≤ (4 / βi) * Real.log (L / (2 * βn)) := hlogNi
      _ ≤ (4 / β) * Real.log (L / (2 * βn)) := mul_le_mul_of_nonneg_right h3 h2
      _ ≤ (4 / β) * Real.log (L / (2 * β)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (4 / β) * Real.log L + (4 / β) * Real.log (1 / (2 * β)) := by rw [h4]; ring
  set ℓ := (4 / β) * Real.log L + (4 / β) * Real.log (1 / (2 * β))
  have hℓ0 : 0 ≤ ℓ := hlog0.trans hℓ
  have hpow : Real.log Ni ^ Csz ≤ ℓ ^ S := by
    calc Real.log Ni ^ Csz ≤ Real.log Ni ^
          ((S : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hlog1 hCsz
      _ = Real.log Ni ^ S := Real.rpow_natCast _ _
      _ ≤ ℓ ^ S := pow_le_pow_left₀ hlog0 hℓ S
  have hθ : Ni ^ (-1 + βi) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hNi1 (by linarith)
  have hθ0 : 0 ≤ Ni ^ (-1 + βi) := Real.rpow_nonneg hNi0.le _
  have hNpow : ∀ j J : ℕ, j ≤ J → Ni ^ (j : ℝ) ≤ (L / (2 * β)) ^ (4 * J / β) := by
    intro j J hjJ
    have hjJ' : (j : ℝ) ≤ J := by exact_mod_cast hjJ
    calc Ni ^ (j : ℝ) ≤ ((L / (2 * βn)) ^ (4 / βi)) ^ (j : ℝ) := Real.rpow_le_rpow hNi0.le hNi
          (Nat.cast_nonneg j)
      _ = (L / (2 * βn)) ^ (4 / βi * j) := by rw [← Real.rpow_mul hB0.le]
      _ ≤ (L / (2 * β)) ^ (4 / βi * j) := Real.rpow_le_rpow hB0.le hBB' (by positivity)
      _ ≤ (L / (2 * β)) ^ (4 * J / β) := by
          refine Real.rpow_le_rpow_of_exponent_le hB'1 ?_
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hβi0 hβ]
          have : (4 * j) * β ≤ (4 * J) * β := by nlinarith
          have : (4 * J) * β ≤ (4 * J) * βi := by nlinarith
          linarith
  have hA0 : 0 ≤ Real.log Ni ^ Csz := Real.rpow_nonneg hlog0 _
  have hNk0 : 0 ≤ Ni ^ (k : ℝ) := Real.rpow_nonneg hNi0.le _
  by_cases hC : 0 ≤ Csz
  · constructor
    · calc Csz * Real.log Ni ^ Csz * Ni ^ (-1 + βi) * Ni ^ (k : ℝ)
          ≤ S * ℓ ^ S * 1 * (L / (2 * β)) ^ (4 * k / β) := by
            gcongr
            exact hNpow k k le_rfl
        _ = _ := by ring
    · have hNb : Ni * Ni ^ (-1 + βi) ≤ Ni := by cas
      have hNk1 : Ni * Ni ^ (k : ℝ) ≤ (L / (2 * β)) ^ (4 * (k + 1) / β) := by
        have : Ni * Ni ^ (k : ℝ) = Ni ^ ((k + 1 : ℕ) : ℝ) := by
          rw [Real.rpow_natCast, Real.rpow_natCast, pow_succ]; ring
        rw [this]
        have := hNpow (k + 1) (k + 1) le_rfl
        exact_mod_cast this
      calc Csz * Real.log Ni ^ Csz * (Ni * r) * Ni ^ (-1 + βi) * Ni ^ (k : ℝ)
          = Csz * Real.log Ni ^ Csz * r * ((Ni * Ni ^ (-1 + βi)) * Ni ^ (k : ℝ)) := by ring
        _ ≤ S * ℓ ^ S * r * (Ni * Ni ^ (k : ℝ)) := by
            gcongr
        _ ≤ S * ℓ ^ S * r * (L / (2 * β)) ^ (4 * (k + 1) / β) := by
            gcongr
  · push Not at hC
    have hneg : Csz * Real.log Ni ^ Csz ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC.le hA0
    have hR1 : 0 ≤ S * ℓ ^ S * (L / (2 * β)) ^ (4 * k / β) := by positivity
    have hR2 : 0 ≤ S * ℓ ^ S * r * (L / (2 * β)) ^ (4 * (k + 1) / β) := by positivity
    constructor
    · have : Csz * Real.log Ni ^ Csz * Ni ^ (-1 + βi) * Ni ^ (k : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hneg hθ0) hNk0
      linarith
    · have : Csz * Real.log Ni ^ Csz * (Ni * r) * Ni ^ (-1 + βi) * Ni ^ (k : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hneg (by positivity)) hθ0) hNk0
      linarith

/-- The coordinates of `∇^⊥ g` are `-∂₁ g` and `∂₀ g`. -/
private theorem backgroundRows_above_aux_perp_coord (g : R2 → ℝ) :
    (fun x ↦ perpGrad g x 0) = (fun x ↦ (-1) * ∂[1] g x) ∧
    (fun x ↦ perpGrad g x 1) = ∂[0] g := by
  constructor
  · funext x; simp [perpGrad, e, pd_eq_partialDeriv]
  · funext x; simp [perpGrad, e, pd_eq_partialDeriv]

/-- `curl ∇^⊥ g = Δ g`. -/
private theorem backgroundRows_above_aux_curl_perp (g : R2 → ℝ) :
    curl2 (perpGrad g) = fun x ↦
      iteratedPartialDeriv [0, 0] g x + iteratedPartialDeriv [1, 1] g x := by
  obtain ⟨h0, h1⟩ := backgroundRows_above_aux_perp_coord g
  funext x
  unfold curl2
  rw [h0, h1, pd_eq_partialDeriv, pd_eq_partialDeriv, Analysis.partialDeriv_const_mul]
  simp only [iteratedPartialDeriv_word]
  ring

/-- The support of a sum of functions supported in a closed set `T` lies in `T`. -/
theorem backgroundRows_above_aux_tsupp_add (f g : R2 → ℝ) (T : Set R2) (hT : IsClosed T)
    (hf : tsupport f ⊆ T) (hg : tsupport g ⊆ T) : tsupport (fun x ↦ f x + g x) ⊆ T := by
  refine closure_minimal (fun x hx ↦ ?_) hT
  have : x ∈ Function.support f ∪ Function.support g := Function.support_add f g hx
  rcases this with h | h
  · exact hf (subset_tsupport _ h)
  · exact hg (subset_tsupport _ h)

/-- The stirring flow `a ∇^⊥H` and its vorticity `a ΔH` are smooth, supported in a fixed ball, and
have derivatives up to order `K` bounded by `|a| CH`. -/
private theorem backgroundRows_above_aux_steer (H : R2 → ℝ) (hH : IsSteeringProfile H) (K : ℕ) :
    ∃ CH RH : ℝ, 0 ≤ CH ∧ 0 ≤ RH ∧ ∀ a : ℝ,
      (∀ j : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (a • perpGrad H x) j) ∧
        ∀ k ≤ K, ∀ w : List (Fin 2), w.length ≤ k → ∀ x,
          |iteratedPartialDeriv w (fun x ↦ (a • perpGrad H x) j) x| ≤ |a| * CH) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ a * Layer.lap H x) ∧
      tsupport (fun x ↦ a * Layer.lap H x) ⊆ Metric.closedBall (0 : R2) RH ∧
      ∀ k ≤ K, ∀ w : List (Fin 2), w.length ≤ k → ∀ x,
        |iteratedPartialDeriv w (fun x ↦ a * Layer.lap H x) x| ≤ |a| * CH := by
  have hsm : ContDiff ℝ (⊤ : ℕ∞) H := hH.smooth
  have hcs : HasCompactSupport H := hH.compact
  obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : R2)
  have hne : Analysis.cnorm (K + 2) H ≠ ⊤ :=
    (Analysis.cnorm_lt_top (contDiff_infty.1 hsm (K + 2)) hcs).ne
  set C := Analysis.cn (K + 2) H
  have hC0 : 0 ≤ C := Analysis.cn_nonneg _ _
  have hbd : ∀ v : List (Fin 2), v.length ≤ K + 2 → ∀ y, |iteratedPartialDeriv v H y| ≤ C :=
    fun v hv y ↦ Analysis.abs_iterPartial_le_cn hne v hv y
  have hsmi : ∀ v : List (Fin 2), ContDiff ℝ (⊤ : ℕ∞) (iteratedPartialDeriv v H) := fun v ↦
    contDiff_top_iteratedPartialDeriv hsm v
  refine ⟨2 * C, max R 0, by positivity, le_max_right _ _, fun a ↦ ⟨fun j ↦ ?_, ?_, ?_, ?_⟩⟩
  · have hform : ∃ (c : ℝ) (i : Fin 2), |c| = |a| ∧
        (fun x ↦ (a • perpGrad H x) j) = fun x ↦ c * iteratedPartialDeriv [i] H x := by
      fin_cases j
      · refine ⟨-a, 1, abs_neg a, ?_⟩
        funext x; simp [perpGrad, e, pd_eq_partialDeriv, iteratedPartialDeriv_word]
      · refine ⟨a, 0, rfl, ?_⟩
        funext x; simp [perpGrad, e, pd_eq_partialDeriv, iteratedPartialDeriv_word]
    obtain ⟨c, i, hca, hfun⟩ := hform
    rw [hfun]
    refine ⟨contDiff_const.mul (hsmi [i]), fun k hk w hw x ↦ ?_⟩
    rw [Analysis.iterPartial_const_mul, ← Analysis.iterPartial_append, abs_mul, hca]
    have h1 := hbd (w ++ [i]) (by simp; omega) x
    nlinarith [abs_nonneg a]
  · have : (fun x ↦ a * Layer.lap H x) = fun x ↦
        a * (iteratedPartialDeriv [0, 0] H x + iteratedPartialDeriv [1, 1] H x) := by
      rfl
    rw [this]
    exact contDiff_const.mul ((hsmi _).add (hsmi _))
  · have : (fun x ↦ a * Layer.lap H x) = fun x ↦
        a * iteratedPartialDeriv [0, 0] H x + a * iteratedPartialDeriv [1, 1] H x := by
      funext x; simp [Layer.lap, pd_eq_partialDeriv, iteratedPartialDeriv_word]; ring
    rw [this]
    have hsub : ∀ v : List (Fin 2), tsupport (fun x ↦ a * iteratedPartialDeriv v H x) ⊆
        Metric.closedBall (0 : R2) (max R 0) :=
      fun v ↦ (tsupport_mul_subset_right (f := fun _ : R2 ↦ a)
        (g := iteratedPartialDeriv v H)).trans
        ((tsupport_iteratedPartialDeriv_subset v _).trans
          (hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))))
    exact backgroundRows_above_aux_tsupp_add _ _ _ Metric.isClosed_closedBall (hsub _) (hsub _)
  · intro k hk w hw x
    have : (fun x ↦ a * Layer.lap H x) = fun x ↦
        a * iteratedPartialDeriv [0, 0] H x + a * iteratedPartialDeriv [1, 1] H x := by
      funext x; simp [Layer.lap, pd_eq_partialDeriv, iteratedPartialDeriv_word]; ring
    rw [this]
    have hs1 : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ a * iteratedPartialDeriv [0, 0] H x) :=
      contDiff_const.mul (hsmi _)
    have hs2 : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ a * iteratedPartialDeriv [1, 1] H x) :=
      contDiff_const.mul (hsmi _)
    rw [Analysis.iterPartial_add (contDiff_infty.1 hs1 w.length)
        (contDiff_infty.1 hs2 w.length) w le_rfl]
    simp only [Analysis.iterPartial_const_mul]
    rw [← Analysis.iterPartial_append, ← Analysis.iterPartial_append]
    have h1 := hbd (w ++ [0, 0]) (by simp; omega) x
    have h2 := hbd (w ++ [1, 1]) (by simp; omega) x
    calc |a * iteratedPartialDeriv (w ++ [0, 0]) H x + a * iteratedPartialDeriv (w ++ [1, 1]) H x|
        ≤ |a| * |iteratedPartialDeriv (w ++ [0, 0]) H x| +
          |a| * |iteratedPartialDeriv (w ++ [1, 1]) H x| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |a| * C + |a| * C := by gcongr
      _ = |a| * (2 * C) := by ring

/-- The base layer at time `u` is smooth and supported in a fixed ball, and its derivatives of order
`k ≤ K` are bounded by `Cb L^{k+1}` in temperature and `Cb L^{k+3}` in vorticity and velocity, for
`L` above the base frequency, amplitude and rate. -/
private theorem backgroundRows_above_aux_base (Pr : Profiles) (K : ℕ) :
    ∃ Cb Rb : ℝ, 0 ≤ Cb ∧ 0 ≤ Rb ∧ ∀ {κ : ℝ} (T' : Tower.TowerData κ Pr), T'.BaseOK →
      ∀ (u L : ℝ), 0 ≤ u → 1 ≤ L → T'.base.N0 ≤ L → T'.base.A0 ≤ L →
      Real.sqrt (κ * T'.base.A0) ≤ L → |T'.Om0 u| ≤ 3.3 * Real.sqrt (κ * T'.base.A0) →
      (ContDiff ℝ (⊤ : ℕ∞) (T'.θL 0 u) ∧ tsupport (T'.θL 0 u) ⊆ Metric.closedBall (0 : R2) Rb ∧
        ∀ k ≤ K, ∀ w : List (Fin 2), w.length ≤ k → ∀ x,
          |iteratedPartialDeriv w (T'.θL 0 u) x| ≤ Cb * L ^ (k + 1)) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (T'.omL 0 u) ∧ tsupport (T'.omL 0 u) ⊆ Metric.closedBall (0 : R2) Rb ∧
        ∀ k ≤ K, ∀ w : List (Fin 2), w.length ≤ k → ∀ x,
          |iteratedPartialDeriv w (T'.omL 0 u) x| ≤ Cb * L ^ (k + 3)) ∧
      (∀ j : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ T'.uL 0 u x j) ∧
        ∀ k ≤ K, ∀ w : List (Fin 2), w.length ≤ k → ∀ x,
          |iteratedPartialDeriv w (fun x ↦ T'.uL 0 u x j) x| ≤ Cb * L ^ (k + 3)) := by
  have hχs : ContDiff ℝ (⊤ : ℕ∞) Pr.χ0 := Pr.hχ.smooth
  have hχc : HasCompactSupport Pr.χ0 := Pr.hχ.compact
  obtain ⟨R, hR⟩ := hχc.isCompact.isBounded.subset_closedBall (0 : R2)
  have hRχ : tsupport Pr.χ0 ⊆ Metric.closedBall (0 : R2) (max R 0) :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hne : Analysis.cnorm (K + 2) Pr.χ0 ≠ ⊤ :=
    (Analysis.cnorm_lt_top (contDiff_infty.1 hχs (K + 2)) hχc).ne
  set Cχ := Analysis.cn (K + 2) Pr.χ0
  have hCχ0 : 0 ≤ Cχ := Analysis.cn_nonneg _ _
  have hCχ : ∀ v : List (Fin 2), v.length ≤ K + 2 → ∀ y, |iteratedPartialDeriv v Pr.χ0 y| ≤ Cχ :=
    fun v hv y ↦ Analysis.abs_iterPartial_le_cn hne v hv y
  refine ⟨7 * 4 ^ (K + 2) * Cχ, max R 0, by positivity, le_max_right _ _, ?_⟩
  intro κ T' hB u L hu hL1 hN0L hA0L hσL hOm
  have hN0pos : 0 < T'.base.N0 := T'.base.N0_pos
  have hA0 : 1 ≤ T'.base.A0 := T'.base.A0_ge
  have hN01 : 1 ≤ T'.base.N0 := by
    have h1 := hB.N0_ge
    rw [hB.normalisation] at h1
    have : (300 : ℝ) ≤ Real.sqrt 1e5 := by cega
    linarith
  have hxi : ‖T'.xi 0 u‖ = T'.base.N0 := by
    have : T'.xi 0 u = T'.base.N0 • frameE2 (T'.ψ u) := by rfl
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hN0pos,
        TowerData.siteJets_base_aux_norm_frameE2, mul_one]
  have hmax : max 1 ‖T'.xi 0 u‖ ≤ L := by rw [hxi]; exact max_le hL1 hN0L
  have hmax0 : 0 ≤ max 1 ‖T'.xi 0 u‖ := zero_le_one.trans (le_max_left _ _)
  have hmaxpow : ∀ n : ℕ, max 1 ‖T'.xi 0 u‖ ^ n ≤ L ^ n := fun n ↦ pow_le_pow_left₀ hmax0 hmax n
  have hΘ : |T'.base.Theta0| ≤ L := by
    rw [Tower.BaseParams.Theta0, abs_neg, abs_of_pos (div_pos (by linarith) hN0pos)]
    calc T'.base.A0 / T'.base.N0 ≤ T'.base.A0 := div_le_self (by linarith) hN01
      _ ≤ L := hA0L
  have hc : |-(T'.Om0 u / T'.base.N0 ^ 2)| ≤ 3.3 * L := by
    rw [abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < T'.base.N0 ^ 2)]
    have hN2 : 1 ≤ T'.base.N0 ^ 2 := one_le_pow₀ hN01
    calc |T'.Om0 u| / T'.base.N0 ^ 2 ≤ |T'.Om0 u| := div_le_self (abs_nonneg _) hN2
      _ ≤ 3.3 * Real.sqrt (κ * T'.base.A0) := hOm
      _ ≤ 3.3 * L := by nlinarith
  have hθfun : T'.θL 0 u = fun x : R2 ↦
      (T'.base.Theta0 * Real.sin (inner ℝ (T'.xi 0 u) x) + 0 * Real.cos (inner ℝ (T'.xi 0 u) x)) *
        Pr.χ0 (rot (-(T'.ψ u)) x) := by
    funext x; rw [hB.theta0 u hu x]; ring
  have hΨfun : T'.basePsi u = fun x : R2 ↦
      (0 * Real.sin (inner ℝ (T'.xi 0 u) x) + (-(T'.Om0 u / T'.base.N0 ^ 2)) *
        Real.cos (inner ℝ (T'.xi 0 u) x)) *
        Pr.χ0 (rot (-(T'.ψ u)) x) := by
    funext x; rw [Tower.TowerData.basePsi]; ring
  obtain ⟨hθs, hθsupp, _, hθb⟩ :=
    backgroundRows_above_aux_packet Pr.χ0 hχs (max R 0) hRχ (K + 2) Cχ hCχ
    (T'.xi 0 u) T'.base.Theta0 0 (-(T'.ψ u))
  obtain ⟨hΨs, hΨsupp, _, hΨb⟩ :=
    backgroundRows_above_aux_packet Pr.χ0 hχs (max R 0) hRχ (K + 2) Cχ hCχ
    (T'.xi 0 u) 0 (-(T'.Om0 u / T'.base.N0 ^ 2)) (-(T'.ψ u))
  rw [← hθfun] at hθs hθsupp hθb
  rw [← hΨfun] at hΨs hΨsupp hΨb
  have h4 : (4 : ℝ) ^ (K + 2) = 2 ^ (K + 2) * 2 ^ (K + 2) := by rw [← mul_pow]; norm_num
  have hΨb' : ∀ k' ≤ K + 2, ∀ v : List (Fin 2), v.length ≤ k' → ∀ y,
      |iteratedPartialDeriv v (T'.basePsi u) y| ≤ 3.3 * 4 ^ (K + 2) * Cχ * L ^ (k' + 1) := by
    intro k' hk' v hv y
    refine (hΨb k' hk' v hv y).trans ?_
    rw [abs_zero, zero_add]
    calc 2 ^ k' * (|-(T'.Om0 u / T'.base.N0 ^ 2)| * max 1 ‖T'.xi 0 u‖ ^ k') * (2 ^ (K + 2) * Cχ)
        ≤ 2 ^ (K + 2) * ((3.3 * L) * L ^ k') * (2 ^ (K + 2) * Cχ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (pow_le_pow_right₀ (by norm_num) hk')
              (mul_le_mul hc (hmaxpow k') (by positivity) (by positivity)) (by positivity)
                (by positivity))
            (by positivity)
      _ = 3.3 * 4 ^ (K + 2) * Cχ * L ^ (k' + 1) := by rw [h4, pow_succ]; ring
  have hΨsm : ∀ v : List (Fin 2),
      ContDiff ℝ (⊤ : ℕ∞) (iteratedPartialDeriv v (T'.basePsi u)) := fun v ↦
    contDiff_top_iteratedPartialDeriv hΨs v
  have hufun : T'.uL 0 u = perpGrad (T'.basePsi u) := funext fun x ↦ hB.u0 u hu x
  have homfun : T'.omL 0 u = fun x ↦ iteratedPartialDeriv [0, 0] (T'.basePsi u) x +
      iteratedPartialDeriv [1, 1] (T'.basePsi u) x := by
    have h1 : T'.omL 0 u = curl2 (T'.uL 0 u) := funext fun x ↦ hB.om0 u hu x
    rw [h1, hufun, backgroundRows_above_aux_curl_perp]
  have hLpow : ∀ a b : ℕ, a ≤ b → L ^ a ≤ L ^ b := fun a b hab ↦ pow_le_pow_right₀ hL1 hab
  refine ⟨⟨hθs, hθsupp, fun k hk w hw x ↦ ?_⟩, ⟨?_, ?_, fun k hk w hw x ↦ ?_⟩, fun j ↦ ?_⟩
  · refine (hθb k (by omega) w hw x).trans ?_
    rw [abs_zero, add_zero]
    calc 2 ^ k * (|T'.base.Theta0| * max 1 ‖T'.xi 0 u‖ ^ k) * (2 ^ (K + 2) * Cχ)
        ≤ 2 ^ (K + 2) * (L * L ^ k) * (2 ^ (K + 2) * Cχ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
              (mul_le_mul hΘ (hmaxpow k) (by positivity) (by positivity)) (by positivity)
                (by positivity))
            (by positivity)
      _ = 4 ^ (K + 2) * Cχ * L ^ (k + 1) := by rw [h4, pow_succ]; ring
      _ = 1 * (4 ^ (K + 2) * Cχ * L ^ (k + 1)) := by ring
      _ ≤ 7 * (4 ^ (K + 2) * Cχ * L ^ (k + 1)) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 7 * 4 ^ (K + 2) * Cχ * L ^ (k + 1) := by ring
  · rw [homfun]; exact (hΨsm _).add (hΨsm _)
  · rw [homfun]
    exact backgroundRows_above_aux_tsupp_add _ _ _ Metric.isClosed_closedBall
      ((tsupport_iteratedPartialDeriv_subset _ _).trans hΨsupp)
        ((tsupport_iteratedPartialDeriv_subset _ _).trans hΨsupp)
  · rw [homfun, Analysis.iterPartial_add (contDiff_infty.1 (hΨsm _) w.length)
        (contDiff_infty.1 (hΨsm _) w.length) w le_rfl]
    rw [← Analysis.iterPartial_append, ← Analysis.iterPartial_append]
    have h1 := hΨb' (k + 2) (by omega) (w ++ [0, 0]) (by simp; omega) x
    have h2 := hΨb' (k + 2) (by omega) (w ++ [1, 1]) (by simp; omega) x
    calc |iteratedPartialDeriv (w ++ [0, 0]) (T'.basePsi u) x +
          iteratedPartialDeriv (w ++ [1, 1]) (T'.basePsi u) x|
        ≤ 3.3 * 4 ^ (K + 2) * Cχ * L ^ (k + 2 + 1) + 3.3 * 4 ^ (K + 2) * Cχ * L ^ (k + 2 + 1) :=
          (abs_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ 7 * 4 ^ (K + 2) * Cχ * L ^ (k + 3) := by
          rw [show k + 2 + 1 = k + 3 by omega]
          have hX : 0 ≤ 4 ^ (K + 2) * Cχ * L ^ (k + 3) := by positivity
          linarith [hX]
  · have hform : ∃ (c : ℝ) (i : Fin 2), |c| ≤ 1 ∧
        (fun x ↦ T'.uL 0 u x j) = fun x ↦ c * iteratedPartialDeriv [i] (T'.basePsi u) x := by
      fin_cases j
      · refine ⟨-1, 1, by norm_num, ?_⟩
        funext x; simp [hufun, perpGrad, e, pd_eq_partialDeriv, iteratedPartialDeriv_word]
      · refine ⟨1, 0, by norm_num, ?_⟩
        funext x; simp [hufun, perpGrad, e, pd_eq_partialDeriv, iteratedPartialDeriv_word]
    obtain ⟨c, i, hc1, hfun⟩ := hform
    rw [hfun]
    refine ⟨contDiff_const.mul (hΨsm [i]), fun k hk w hw x ↦ ?_⟩
    rw [Analysis.iterPartial_const_mul, ← Analysis.iterPartial_append, abs_mul]
    have h1 := hΨb' (k + 1) (by omega) (w ++ [i]) (by simp; omega) x
    calc |c| * |iteratedPartialDeriv (w ++ [i]) (T'.basePsi u) x| ≤
          1 * (3.3 * 4 ^ (K + 2) * Cχ * L ^ (k + 1 + 1)) := by
          gcongr
      _ ≤ 7 * 4 ^ (K + 2) * Cχ * L ^ (k + 3) := by
          have hX0 : 0 ≤ 4 ^ (K + 2) * Cχ := by positivity
          have h1 : 4 ^ (K + 2) * Cχ * L ^ (k + 1 + 1) ≤ 4 ^ (K + 2) * Cχ * L ^ (k + 3) :=
            mul_le_mul_of_nonneg_left (hLpow (k + 1 + 1) (k + 3) (by omega)) hX0
          have h2 : 0 ≤ 4 ^ (K + 2) * Cχ * L ^ (k + 3) := by positivity
          linarith [h1, h2]

/-- The arithmetic step `c X ≤ L^E / 3` from `3c ≤ L`, `X ≤ L^e` and `e + 1 ≤ E`. -/
private theorem backgroundRows_above_aux_third (L E e X c : ℝ) (hL : 1 ≤ L)
    (hE : e + 1 ≤ E) (hc : 0 ≤ c)
    (hcL : 3 * c ≤ L) (hX : X ≤ L ^ e) : c * X ≤ L ^ E / 3 := by
  have hL0 : 0 < L := one_pos.trans_le hL
  have h1 : L ^ e * L ≤ L ^ E := by
    calc L ^ e * L = L ^ (e + 1) := by rw [Real.rpow_add hL0, Real.rpow_one]
      _ ≤ L ^ E := Real.rpow_le_rpow_of_exponent_le hL hE
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
  calc c * X * 3 = X * (3 * c) := by ring
    _ ≤ L ^ e * L := mul_le_mul hX hcL (by positivity) (Real.rpow_nonneg hL0.le _)
    _ ≤ L ^ E := h1

/-- The arithmetic of the background rows: the sums of the stirring, base and older layer bounds, in
the three forms used for temperature, vorticity and velocity, are at most `L^{Cg (k + 1)}`. -/
theorem backgroundRows_above_aux_total (β L CH Cb ℓ D κ' sκ a Cgβ : ℝ) (S K k m : ℕ)
    (hβ : 0 < β) (hβ1 : β ≤ 1 / 80) (hL : 2 ≤ L) (hCH : 0 ≤ CH) (hCb : 0 ≤ Cb) (hℓ : 0 ≤ ℓ)
    (hD : D = (1 / (2 * β)) ^ (4 / β)) (hκ' : 1 ≤ κ') (hsκ0 : 0 ≤ sκ) (hsκ : sκ ≤ κ') (ha : |a| ≤ L)
    (hS : 1 ≤ S) (hk : k ≤ K) (hm : (m : ℝ) ≤ L)
    (hCHL : 3 * CH + 1 ≤ L) (hCbL : 3 * Cb + 1 ≤ L)
    (habs : |12 * (S : ℝ) * κ' * D ^ (K + 1)| * ℓ ^ S ≤ L) (hCg : 4 / β + 20 ≤ Cgβ) :
    Cb * L ^ (k + 1) + (m : ℝ) * (S * ℓ ^ S * (L / (2 * β)) ^ (4 * (k : ℝ) / β)) ≤
      L ^ (Cgβ * ((k : ℝ) + 1)) ∧
    |a| * CH + Cb * L ^ (k + 3) +
        (m : ℝ) * (S * ℓ ^ S * sκ * (L / (2 * β)) ^ (4 * ((k : ℝ) + 1) / β)) ≤
      L ^ (Cgβ * ((k : ℝ) + 1)) ∧
    |a| * CH + Cb * L ^ (k + 3) +
        (m : ℝ) * (2 * (L + 1) * (S * ℓ ^ S * sκ * (L / (2 * β)) ^ (4 * ((k : ℝ) + 1) / β))) ≤
      L ^ (Cgβ * ((k : ℝ) + 1)) := by
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have h2β : 0 < 2 * β := by linarith
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hS0 : 0 ≤ (S : ℝ) := Nat.cast_nonneg S
  have hκ0 : 0 ≤ κ' := zero_le_one.trans hκ'
  have h4β : 320 ≤ 4 / β := by rw [le_div_iff₀ hβ]; linarith
  have hβk : 0 ≤ 4 / β * k := by positivity
  set E : ℝ := Cgβ * ((k : ℝ) + 1) with hEdef
  have hE0 : (4 / β + 20) * ((k : ℝ) + 1) ≤ E := mul_le_mul_of_nonneg_right hCg (by linarith)
  have hLE0 : 0 ≤ L ^ E := Real.rpow_nonneg hL0 _
  have hD0 : 0 ≤ 1 / (2 * β) := by positivity
  have hD1 : 1 ≤ D := by
    rw [hD]; exact Real.one_le_rpow ((one_le_div h2β).2 (by linarith)) (by positivity)
  have hDk : D ^ k ≤ D ^ (K + 1) := pow_le_pow_right₀ hD1 (by omega)
  have hDk1 : D ^ (k + 1) ≤ D ^ (K + 1) := pow_le_pow_right₀ hD1 (by omega)
  have hDK0 : 0 ≤ D ^ (K + 1) := pow_nonneg (zero_le_one.trans hD1) _
  have hsplit : ∀ (x : ℝ) (n : ℕ), x = 4 / β * (n : ℝ) →
      (L / (2 * β)) ^ x = L ^ x * D ^ n := by
    intro x n hx
    have hDn : D ^ n = (1 / (2 * β)) ^ x := by rw [hD, hx, Real.rpow_mul_natCast hD0]
    rw [hDn, Real.div_rpow hL0 h2β.le, Real.div_rpow zero_le_one h2β.le,
        Real.one_rpow, div_eq_mul_one_div]
  have hx1 : (4 * ((k : ℝ) + 1) / β) = 4 / β * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  have hx0 : (4 * (k : ℝ) / β) = 4 / β * ((k : ℕ) : ℝ) := by ring
  have hsp1 := hsplit _ _ hx1
  have hsp0 := hsplit _ _ hx0
  have hY1 : 0 ≤ L ^ (4 * ((k : ℝ) + 1) / β) := Real.rpow_nonneg hL0 _
  have hY0 : 0 ≤ L ^ (4 * (k : ℝ) / β) := Real.rpow_nonneg hL0 _
  set c : ℝ := 4 * S * ℓ ^ S * κ' * D ^ (K + 1) with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hc3 : 3 * c ≤ L := by
    have hnn : 0 ≤ 12 * (S : ℝ) * κ' * D ^ (K + 1) := by positivity
    rw [abs_of_nonneg hnn] at habs
    calc 3 * c = 12 * (S : ℝ) * κ' * D ^ (K + 1) * ℓ ^ S := by rw [hcdef]; ring
      _ ≤ L := habs
  have hA : |a| * CH ≤ L ^ E / 3 := by
    rw [mul_comm]
    exact backgroundRows_above_aux_third L E 1 |a| CH hL1 (by linarith) hCH (by linarith)
      (by rw [Real.rpow_one]; exact ha)
  have hnat : ∀ n : ℕ, L ^ n = L ^ (n : ℝ) := fun n ↦ (Real.rpow_natCast L n).symm
  have hB3 : Cb * L ^ (k + 3) ≤ L ^ E / 3 :=
    backgroundRows_above_aux_third L E ((k : ℝ) + 3) _ Cb hL1 (by linarith) hCb (by linarith)
      (by rw [hnat]; push_cast; exact le_rfl)
  have hB1 : Cb * L ^ (k + 1) ≤ L ^ E / 3 :=
    backgroundRows_above_aux_third L E ((k : ℝ) + 1) _ Cb hL1 (by linarith) hCb (by linarith)
      (by rw [hnat]; push_cast; exact le_rfl)
  have hC3 : (m : ℝ) * (2 * (L + 1) * (S * ℓ ^ S * sκ * (L / (2 * β)) ^ (4 * ((k : ℝ) + 1) / β))) ≤
      L ^ E / 3 := by
    rw [hsp1]
    have hle :
        (m : ℝ) * (2 * (L + 1) * (S * ℓ ^ S * sκ * (L ^ (4 * ((k : ℝ) + 1) / β) * D ^ (k + 1)))) ≤
        c * (L ^ 2 * L ^ (4 * ((k : ℝ) + 1) / β)) := by
      have h1 : (m : ℝ) * (2 * (L + 1)) ≤ L * (4 * L) :=
        mul_le_mul hm (by linarith) (by linarith) hL0
      have h2 : S * ℓ ^ S * sκ * (L ^ (4 * ((k : ℝ) + 1) / β) * D ^ (k + 1)) ≤
          S * ℓ ^ S * κ' * (L ^ (4 * ((k : ℝ) + 1) / β) * D ^ (K + 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsκ (by positivity))
          (mul_le_mul_of_nonneg_left hDk1 hY1)
          (by positivity) (by positivity)
      calc (m : ℝ) * (2 * (L + 1) * (S * ℓ ^ S * sκ * (L ^ (4 * ((k : ℝ) + 1) / β) * D ^ (k + 1))))
          = ((m : ℝ) * (2 * (L + 1))) *
            (S * ℓ ^ S * sκ * (L ^ (4 * ((k : ℝ) + 1) / β) * D ^ (k + 1))) := by ring
        _ ≤ (L * (4 * L)) * (S * ℓ ^ S * κ' * (L ^ (4 * ((k : ℝ) + 1) / β) * D ^ (K + 1))) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = c * (L ^ 2 * L ^ (4 * ((k : ℝ) + 1) / β)) := by rw [hcdef]; ring
    refine hle.trans (backgroundRows_above_aux_third L E (2 + 4 * ((k : ℝ) + 1) / β)
        _ c hL1 ?_ hc0 hc3 ?_)
    · have : (2 + 4 * ((k : ℝ) + 1) / β) + 1 = 4 / β * k + 4 / β + 3 := by ring
      have : (4 / β + 20) * ((k : ℝ) + 1) = 4 / β * k + 4 / β + 20 * k + 20 := by ring
      linarith
    · rw [Real.rpow_add hLpos, Real.rpow_two]
  have hC2 : (m : ℝ) * (S * ℓ ^ S * sκ * (L / (2 * β)) ^ (4 * ((k : ℝ) + 1) / β)) ≤
      (m : ℝ) * (2 * (L + 1) * (S * ℓ ^ S * sκ * (L / (2 * β)) ^ (4 * ((k : ℝ) + 1) / β))) := by
    have hT : 0 ≤ S * ℓ ^ S * sκ * (L / (2 * β)) ^ (4 * ((k : ℝ) + 1) / β) := by positivity
    refine mul_le_mul_of_nonneg_left ?_ hm0
    calc S * ℓ ^ S * sκ * (L / (2 * β)) ^ (4 * ((k : ℝ) + 1) / β)
        = 1 * (S * ℓ ^ S * sκ * (L / (2 * β)) ^ (4 * ((k : ℝ) + 1) / β)) := (one_mul _).symm
      _ ≤ 2 * (L + 1) * (S * ℓ ^ S * sκ * (L / (2 * β)) ^ (4 * ((k : ℝ) + 1) / β)) :=
          mul_le_mul_of_nonneg_right (by linarith) hT
  have hC1 : (m : ℝ) * (S * ℓ ^ S * (L / (2 * β)) ^ (4 * (k : ℝ) / β)) ≤ L ^ E / 3 := by
    rw [hsp0]
    have hle : (m : ℝ) * (S * ℓ ^ S * (L ^ (4 * (k : ℝ) / β) * D ^ k)) ≤
        c * (L * L ^ (4 * (k : ℝ) / β)) := by
      have h2 : S * ℓ ^ S * (L ^ (4 * (k : ℝ) / β) * D ^ k) ≤
          (4 * S * ℓ ^ S * κ') * (L ^ (4 * (k : ℝ) / β) * D ^ (K + 1)) := by
        have h3 : S * ℓ ^ S ≤ 4 * S * ℓ ^ S * κ' := by
          have : S * ℓ ^ S * 1 ≤ S * ℓ ^ S * (4 * κ') :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
        exact mul_le_mul h3 (mul_le_mul_of_nonneg_left hDk hY0) (by positivity) (by positivity)
      calc (m : ℝ) * (S * ℓ ^ S * (L ^ (4 * (k : ℝ) / β) * D ^ k))
          ≤ L * ((4 * S * ℓ ^ S * κ') * (L ^ (4 * (k : ℝ) / β) * D ^ (K + 1))) :=
            mul_le_mul hm h2 (by positivity) hL0
        _ = c * (L * L ^ (4 * (k : ℝ) / β)) := by rw [hcdef]; ring
    refine hle.trans (backgroundRows_above_aux_third L E (1 + 4 * (k : ℝ) / β)
        _ c hL1 ?_ hc0 hc3 ?_)
    · have : (1 + 4 * (k : ℝ) / β) + 1 = 4 / β * k + 2 := by ring
      have : (4 / β + 20) * ((k : ℝ) + 1) = 4 / β * k + 4 / β + 20 * k + 20 := by ring
      linarith
    · rw [Real.rpow_add hLpos, Real.rpow_one]
  refine ⟨by linarith, by linarith, by linarith⟩

/-- `|∑_{i<m} f i| ≤ a + m b` when `|f 0| ≤ a` and `|f i| ≤ b` for `1 ≤ i < m`. -/
theorem backgroundRows_above_aux_sum_split (m : ℕ) (hm : 1 ≤ m) (f : ℕ → ℝ) (a b : ℝ)
    (h0 : |f 0| ≤ a) (h : ∀ i, 1 ≤ i → i < m → |f i| ≤ b) (hb : 0 ≤ b) :
    |∑ i ∈ Finset.range m, f i| ≤ a + (m : ℝ) * b := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Finset.sum_range_succ']
  have h1 : ∑ i ∈ Finset.range n, |f (i + 1)| ≤ ∑ _ ∈ Finset.range n, b :=
    Finset.sum_le_sum fun i hi ↦ h (i + 1) (by omega) (by simp at hi; omega)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  push_cast
  nlinarith

/-- A coordinate of the background velocity of layer `m` is the stirring flow plus the sum of the
velocities of layers `0` to `m - 1`. -/
private theorem backgroundRows_above_aux_U_coord {κ : ℝ} {Pr : Profiles}
    (T' : Tower.TowerData κ Pr) (m : ℕ)
    (t' u : ℝ) (hu : u ≤ t') (j : Fin 2) :
    (fun x ↦ (T'.bg m t').U u x j) =
      fun x ↦ (deriv T'.ψ u • perpGrad Pr.H x) j + ∑ i ∈ Finset.range m, T'.uL i u x j := by
  funext x
  simp [Tower.TowerData.bg, Tower.TowerData.Ult, Tower.TowerData.uSt, min_eq_left hu,
      WithLp.ofLp_sum,
    Finset.sum_apply]

/-- The older layers `1 ≤ i < m`, with sizes bounded by the stage estimates and frequencies on the
dyadic chain, contribute at most a fixed power of `L / (2β)` to each derivative of the background.
-/
private theorem backgroundRows_above_aux_holder {κ : ℝ} {Pr : Profiles} (hκ : 0 < κ) (Cg : ℝ → ℝ)
    (T' : Tower.TowerData κ Pr) (m : ℕ) (t' β L : ℝ) (K Hn S : ℕ)
    (hβ : (T'.P m).β = β) (hβ0' : 0 < β) (hβ1' : β ≤ 1 / 80) (hL2 : 2 ≤ L) (hS1 : 1 ≤ S)
    (hHn : Hn = Nat.ceil (1 / (80 * β)) + 1)
    (hSge : (∑ h ∈ Finset.range Hn, ∑ k ∈ Finset.range (K + 1),
      |CszOf Pr (2 ^ h * β) (Cg (2 ^ h * β)) k|) ≤ (S : ℝ))
    (hold : ∀ i, 1 ≤ i → i < m → ∀ u ∈ Icc (T'.tIn m) t',
      1 ≤ (T'.bg i u).Aflat ∧
      ∀ k ≤ K,
        Analysis.cnorm k (T'.θL i u) ≤ ENNReal.ofReal
          (CszOf Pr (T'.P i).β (Cg (T'.P i).β) k * Real.log (T'.N i) ^ CszOf Pr (T'.P i).β
            (Cg (T'.P i).β) k *
            (T'.P i).thetaPark * T'.N i ^ (k : ℝ)) ∧
        Analysis.cnorm k (T'.omL i u) ≤ ENNReal.ofReal
          (CszOf Pr (T'.P i).β (Cg (T'.P i).β) k * Real.log (T'.N i) ^ CszOf Pr (T'.P i).β
            (Cg (T'.P i).β) k *
            (T'.bg i u).nu κ (T'.N i) * (T'.P i).thetaPark * T'.N i ^ (k : ℝ)))
    (hsch : ∀ i, 1 ≤ i → i < m → Real.exp 1 ≤ T'.N i ∧
      T'.N i ≤ (L / (2 * (T'.P (i + 1)).β)) ^ (4 / (T'.P i).β) ∧
      0 < (T'.P i).β ∧ (T'.P i).β ≤ 1 / 80 ∧ ∃ h : ℕ, (T'.P i).β = 2 ^ h * (T'.P m).β) :
    ∀ i, 1 ≤ i → i < m → ∀ u ∈ Icc (T'.tIn m) t', ∀ k ≤ K, ∀ w : List (Fin 2), w.length ≤ k → ∀ x,
      |iteratedPartialDeriv w (T'.θL i u) x| ≤
        S * ((4 / β) * Real.log L + (4 / β) * Real.log (1 / (2 * β))) ^ S * (L / (2 * β)) ^
          (4 * (k : ℝ) / β) ∧
      |iteratedPartialDeriv w (T'.omL i u) x| ≤
        S * ((4 / β) * Real.log L + (4 / β) * Real.log (1 / (2 * β))) ^ S * Real.sqrt κ *
          (L / (2 * β)) ^ (4 * ((k : ℝ) + 1) / β) := by
  intro i hi him u hu k hk w hw x
  have hL0 : 0 < L := by linarith
  set ℓ : ℝ := (4 / β) * Real.log L + (4 / β) * Real.log (1 / (2 * β)) with hℓdef
  have hB1 : 1 ≤ L / (2 * β) := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have hℓ0 : 0 ≤ ℓ := by
    have h4 : ℓ = (4 / β) * Real.log (L / (2 * β)) := by
      rw [hℓdef, Real.log_div hL0.ne' (by positivity), one_div, Real.log_inv]; ring
    rw [h4]; exact mul_nonneg (by positivity) (Real.log_nonneg hB1)
  have hY1 : 0 ≤ S * ℓ ^ S * (L / (2 * β)) ^ (4 * (k : ℝ) / β) := by positivity
  have hY2 : 0 ≤ S * ℓ ^ S * Real.sqrt κ * (L / (2 * β)) ^ (4 * ((k : ℝ) + 1) / β) := by positivity
  obtain ⟨hAf, hsz⟩ := hold i hi him u hu
  obtain ⟨hθ, hω⟩ := hsz k hk
  obtain ⟨hNe, hNi, hβi0, hβi1, h, hh⟩ := hsch i hi him
  rw [hβ] at hh
  obtain ⟨hββi, hhH⟩ := backgroundRows_above_aux_dyadic β _ h hβ0' hh hβi1
  have hβn : β ≤ (T'.P (i + 1)).β ∧ (T'.P (i + 1)).β ≤ 1 / 80 := by
    rcases Nat.lt_or_ge (i + 1) m with hlt | hge
    · obtain ⟨-, -, -, hb1, h', hh'⟩ := hsch (i + 1) (by omega) hlt
      rw [hβ] at hh'
      exact ⟨(backgroundRows_above_aux_dyadic β _ h' hβ0' hh' hb1).1, hb1⟩
    · have : i + 1 = m := by omega
      rw [this, hβ]; exact ⟨le_rfl, hβ1'⟩
  have hCsz : CszOf Pr (T'.P i).β (Cg (T'.P i).β) k ≤ S := by
    rw [hh]
    have h1 : |CszOf Pr (2 ^ h * β) (Cg (2 ^ h * β)) k| ≤
        ∑ h ∈ Finset.range Hn, ∑ k ∈ Finset.range (K + 1),
          |CszOf Pr (2 ^ h * β) (Cg (2 ^ h * β)) k| := by
      have hin : h ∈ Finset.range Hn := Finset.mem_range.2 (hHn ▸ hhH)
      have hkin : k ∈ Finset.range (K + 1) := Finset.mem_range.2 (by omega)
      refine le_trans ?_ (Finset.single_le_sum (f := fun h ↦ ∑ k ∈ Finset.range (K + 1),
        |CszOf Pr (2 ^ h * β) (Cg (2 ^ h * β)) k|) (fun _ _ ↦ by positivity) hin)
      exact Finset.single_le_sum (f := fun k ↦ |CszOf Pr (2 ^ h * β) (Cg (2 ^ h * β)) k|)
        (fun _ _ ↦ abs_nonneg _) hkin
    exact le_trans (le_abs_self _) (h1.trans hSge)
  have hi0 : i ≠ 0 := by omega
  have hNi' : T'.N i = (T'.P i).N := by simp [Tower.TowerData.N, hi0]
  have hpark : (T'.P i).thetaPark = T'.N i ^ (-1 + (T'.P i).β) := by
    rw [LayerParams.thetaPark, hNi']
  have hnu : (T'.bg i u).nu κ (T'.N i) = T'.N i * Real.sqrt (κ / (T'.bg i u).Aflat) := rfl
  have hr0 : 0 ≤ Real.sqrt (κ / (T'.bg i u).Aflat) := Real.sqrt_nonneg _
  have hrκ : Real.sqrt (κ / (T'.bg i u).Aflat) ≤ Real.sqrt κ :=
    Real.sqrt_le_sqrt (div_le_self hκ.le hAf)
  obtain ⟨ha, hb⟩ := backgroundRows_above_aux_older β (T'.P i).β (T'.P (i + 1)).β L (T'.N i)
    (CszOf Pr (T'.P i).β (Cg (T'.P i).β) k) (Real.sqrt (κ / (T'.bg i u).Aflat)) S k hβ0' hββi
    (by linarith) hβn.1 hβn.2 hL2 hNe hNi (by exact_mod_cast hCsz) hS1 hr0
  rw [hpark] at hθ hω
  rw [hnu] at hω
  constructor
  · exact Analysis.abs_iterPartial_le_of_cnorm_le hY1
        (hθ.trans (ENNReal.ofReal_le_ofReal ha)) w hw x
  · refine Analysis.abs_iterPartial_le_of_cnorm_le hY2
        (hω.trans (ENNReal.ofReal_le_ofReal ?_)) w hw x
    refine hb.trans ?_
    gcongr

/-- The background rows hold. For every `E₀` there is a gauge exponent `Cg ≥ max E₀ 1`, above the
phase lower bound `Tower.CgLower`, and a threshold `N₂` such that `Tower.BackgroundGaugeRows` and
`Tower.TaylorRows` hold for every `Nrow ≥ N₂`. -/
theorem backgroundRows_above {κ : ℝ} {Pr : Profiles} (hκ : 0 < κ)
    (E₀ : ℝ → ℝ) :
    ∃ Cg : ℝ → ℝ, (∀ β, E₀ β ≤ Cg β) ∧ (∀ β, 1 ≤ Cg β) ∧
      (∀ β, 0 < β → β ≤ 1 / 80 → Tower.CgLower (fun β ↦ 4 / β + 20) β ≤ Cg β) ∧
      ∃ N₂ : ℝ → ℝ, ∀ Nrow : ℝ → ℝ, (∀ β, N₂ β ≤ Nrow β) →
        Tower.BackgroundGaugeRows (κ := κ) (Pr := Pr) Cg Nrow ∧
        Tower.TaylorRows (κ := κ) (Pr := Pr) Cg (fun β ↦ 4 / β + 20) Nrow := by
  classical
  set Cg : ℝ → ℝ := fun β ↦
      max (max (max (E₀ β) 1) (4 / β + 20)) (Tower.CgLower (fun β ↦ 4 / β + 20) β)
  have hCgE : ∀ β, E₀ β ≤ Cg β :=
    fun β ↦ ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hCg1 : ∀ β, 1 ≤ Cg β :=
    fun β ↦ ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hCg4 : ∀ β, 4 / β + 20 ≤ Cg β := fun β ↦ (le_max_right _ _).trans (le_max_left _ _)
  have hCgL : ∀ β, 0 < β → β ≤ 1 / 80 → Tower.CgLower (fun β ↦ 4 / β + 20) β ≤ Cg β :=
    fun β _ _ ↦ le_max_right _ _
  suffices key : ∀ β : ℝ, ∃ Nβ : ℝ, ∀ Nrow : ℝ → ℝ, Nβ ≤ Nrow β →
      ∀ (T' : Tower.TowerData κ Pr) (m : ℕ) (t' : ℝ), (T'.P m).β = β → 1 ≤ m → T'.BaseOK →
    let kmax := (T'.P m).m0 + 2 + ((T'.P m).M + 1) * (2 * (T'.P m).M + 2)
    let L := Real.log (T'.N m)
    Nrow (T'.P m).β ≤ T'.N m → 0 < (T'.P m).β → (T'.P m).β ≤ 1 / 80 → 0 ≤ T'.tIn m →
    (2 ≤ L ∧ T'.base.N0 ≤ L ∧ T'.base.A0 ≤ L ∧ Real.sqrt (κ * T'.base.A0) ≤ L ∧
      ∀ u ∈ Icc (T'.tIn m) t', |T'.Om0 u| ≤ 3.3 * Real.sqrt (κ * T'.base.A0)) →
    (∀ u ∈ Icc (T'.tIn m) t', |deriv T'.ψ u| ≤ L) →
    (∀ i, 1 ≤ i → i < m → ∀ u ∈ Icc (T'.tIn m) t',
      1 ≤ (T'.bg i u).Aflat ∧
      tsupport (T'.θL i u) ⊆ Metric.closedBall (0 : R2) L ∧ tsupport (T'.omL i u) ⊆
        Metric.closedBall (0 : R2) L ∧
      ∀ k ≤ kmax,
        Analysis.cnorm k (T'.θL i u) ≤ ENNReal.ofReal
          (CszOf Pr (T'.P i).β (Cg (T'.P i).β) k * Real.log (T'.N i) ^ CszOf Pr (T'.P i).β
            (Cg (T'.P i).β) k *
            (T'.P i).thetaPark * T'.N i ^ (k : ℝ)) ∧
        Analysis.cnorm k (T'.omL i u) ≤ ENNReal.ofReal
          (CszOf Pr (T'.P i).β (Cg (T'.P i).β) k * Real.log (T'.N i) ^ CszOf Pr (T'.P i).β
            (Cg (T'.P i).β) k *
            (T'.bg i u).nu κ (T'.N i) * (T'.P i).thetaPark * T'.N i ^ (k : ℝ))) →
    (∀ i, 1 ≤ i → i < m → ∀ u ∈ Icc (T'.tIn m) t',
      T'.uL i u = biotSavart (T'.omL i u) ∧ ContDiff ℝ (⊤ : ℕ∞) (T'.omL i u) ∧
      ContDiff ℝ (⊤ : ℕ∞) (T'.θL i u)) →
    PotentialTheoryR2 →
    (∀ i, 1 ≤ i → i < m → Real.exp 1 ≤ T'.N i ∧ Nrow (T'.P i).β ≤ T'.N i ∧
      T'.N i ≤ (L / (2 * (T'.P (i + 1)).β)) ^ (4 / (T'.P i).β) ∧ T'.N i ^ 2 ≤ T'.N (i + 1) ∧
      0 < (T'.P i).β ∧ (T'.P i).β ≤ 1 / 80 ∧ ∃ h : ℕ, (T'.P i).β = 2 ^ h * (T'.P m).β) →
    ((∀ u ∈ Icc (T'.tIn m) t', ∀ k ≤ kmax,
      (∀ i : Fin 2, Analysis.cnormOn (Metric.ball (0 : R2) 2) k (fun x ↦ (T'.bg m t').U u x i) ≤
        ENNReal.ofReal ((L ^ Cg (T'.P m).β) ^ (k + 1))) ∧
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k ((T'.bg m t').Th u) ≤
        ENNReal.ofReal ((L ^ Cg (T'.P m).β) ^ (k + 1))) ∧
    (∀ K : S4Const, K.P = L ^ Cg (T'.P m).β → Layer.S4GlobalHyp (T'.bg m t') (T'.P m) K)) ∧
    (∀ u ∈ Icc (T'.tIn m) t', ∀ k ≤ kmax,
      (∀ i : Fin 2, Analysis.cnormOn (Metric.ball (0 : R2) 2) k (fun x ↦ (T'.bg m t').U u x i) ≤
        ENNReal.ofReal ((L ^ (4 / (T'.P m).β + 20)) ^ (k + 1))) ∧
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k ((T'.bg m t').Th u) ≤
        ENNReal.ofReal ((L ^ (4 / (T'.P m).β + 20)) ^ (k + 1))) by
    choose Nf hNf using key
    refine ⟨Cg, hCgE, hCg1, hCgL, Nf, fun Nrow hN ↦
        ⟨fun T' m t' hm hB ↦ ?_, fun T' m t' hm hB ↦ ?_⟩⟩
    · intro kmax L a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
      exact (hNf _ Nrow (hN _) T' m t' rfl hm hB a1 a2 a3 a4 a5 a6 a7 a8 a9 a10).1
    · intro kmax L a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
      exact (hNf _ Nrow (hN _) T' m t' rfl hm hB a1 a2 a3 a4 a5 a6 a7 a8 a9 a10).2
  intro β
  set K : ℕ := Nat.floor (1 / (8 * β)) - 10 + 2 + (Nat.ceil (1 / β ^ 2) + 1) *
      (2 * Nat.ceil (1 / β ^ 2) + 2) with hKdef
  set Hn : ℕ := Nat.ceil (1 / (80 * β)) + 1 with hHndef
  set S : ℕ := Nat.ceil (∑ h ∈ Finset.range Hn, ∑ k ∈ Finset.range (K + 1),
    |CszOf Pr (2 ^ h * β) (Cg (2 ^ h * β)) k|) + 1 with hSdef
  obtain ⟨Cb, Rb, hCb0, _, hbase⟩ := backgroundRows_above_aux_base Pr K
  obtain ⟨CH, RH, hCH0, _, hsteer⟩ := backgroundRows_above_aux_steer Pr.H Pr.hH K
  set D : ℝ := (1 / (2 * β)) ^ (4 / β) with hDdef
  set κ' : ℝ := max 1 (Real.sqrt κ)
  obtain ⟨L₁, hL₁⟩ := backgroundRows_above_aux_log_absorb (12 * S * κ' * D ^ (K + 1)) (4 / β)
    ((4 / β) * Real.log (1 / (2 * β))) S
  set L₀ : ℝ := max (max (max 2 L₁) (max (3 * CH + 1) (3 * Cb + 1))) (max Rb RH) with hL₀def
  refine ⟨Real.exp L₀, ?_⟩
  intro Nrow hNrow T' m t' hβ hm hB kmax L hNm hβ0 hβ1 htIn hbs hψ hold hreal _ hsch
  have hβ0' : 0 < β := hβ ▸ hβ0
  have hβ1' : β ≤ 1 / 80 := hβ ▸ hβ1
  have hNm' : Real.exp L₀ ≤ T'.N m := by
    have := hNrow; rw [← hβ] at this; exact this.trans hNm
  have hL₀L : L₀ ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hNm'
    rwa [Real.log_exp] at this
  have hL2 : 2 ≤ L := hbs.1
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hL₁L : L₁ ≤ L := le_trans (by simp [hL₀def]) hL₀L
  have hCHL : 3 * CH + 1 ≤ L := le_trans (by simp [hL₀def]) hL₀L
  have hCbL : 3 * Cb + 1 ≤ L := le_trans (by simp [hL₀def]) hL₀L
  have hRbL : Rb ≤ L := le_trans (by simp [hL₀def]) hL₀L
  have hRHL : RH ≤ L := le_trans (by simp [hL₀def]) hL₀L
  have hK : kmax = K := by
    change (T'.P m).m0 + 2 + ((T'.P m).M + 1) * (2 * (T'.P m).M + 2) = K
    rw [hKdef, LayerParams.m0, LayerParams.M, hβ]
  have hS1 : 1 ≤ S := by rw [hSdef]; omega
  have hPpow : ∀ k : ℕ, (L ^ Cg (T'.P m).β) ^ (k + 1) = L ^ (Cg β * ((k : ℝ) + 1)) := by
    intro k; rw [hβ, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; push_cast; ring_nf
  have hPge : L ≤ L ^ Cg (T'.P m).β := by
    rw [hβ]; conv_lhs => rw [← Real.rpow_one L]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (hCg1 β)
  obtain ⟨hmL, _⟩ := backgroundRows_above_aux_chain T'.N m hm
    (fun i hi him ↦ ⟨(hsch i hi him).1, (hsch i hi him).2.2.2.1⟩) hL2
  set ℓ : ℝ := (4 / β) * Real.log L + (4 / β) * Real.log (1 / (2 * β)) with hℓdef
  set Yθ : ℕ → ℝ := fun k ↦ S * ℓ ^ S * (L / (2 * β)) ^ (4 * (k : ℝ) / β) with hYθdef
  set Yω : ℕ → ℝ := fun k ↦
      S * ℓ ^ S * Real.sqrt κ * (L / (2 * β)) ^ (4 * ((k : ℝ) + 1) / β) with hYωdef
  have hB1 : 1 ≤ L / (2 * β) := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have hℓ0 : 0 ≤ ℓ := by
    have h4 : ℓ = (4 / β) * Real.log (L / (2 * β)) := by
      rw [hℓdef, Real.log_div hL0.ne' (by positivity), one_div, Real.log_inv]; ring
    rw [h4]; exact mul_nonneg (by positivity) (Real.log_nonneg hB1)
  have hYθ0 : ∀ k, 0 ≤ Yθ k := fun k ↦ by positivity
  have hYω0 : ∀ k, 0 ≤ Yω k := fun k ↦ by positivity
  have holder : ∀ i, 1 ≤ i → i < m → ∀ u ∈ Icc (T'.tIn m) t', ∀ k ≤ K,
      ∀ w : List (Fin 2), w.length ≤ k →
      ∀ x, |iteratedPartialDeriv w (T'.θL i u) x| ≤ Yθ k ∧
      |iteratedPartialDeriv w (T'.omL i u) x| ≤ Yω k := by
    have hSge : (∑ h ∈ Finset.range Hn, ∑ k ∈ Finset.range (K + 1),
        |CszOf Pr (2 ^ h * β) (Cg (2 ^ h * β)) k|) ≤
        (S : ℝ) := by
      rw [hSdef]; push_cast
      exact le_trans (Nat.le_ceil _) (by linarith)
    exact backgroundRows_above_aux_holder hκ Cg T' m t' β L K Hn S hβ hβ0' hβ1' hL2 hS1 hHndef hSge
      (fun i hi him u hu ↦ ⟨(hold i hi him u hu).1, fun k hk ↦
        (hold i hi him u hu).2.2.2 k (hK ▸ hk)⟩)
      (fun i hi him ↦ ⟨(hsch i hi him).1, (hsch i hi him).2.2.1, (hsch i hi him).2.2.2.2.1,
        (hsch i hi him).2.2.2.2.2.1, (hsch i hi him).2.2.2.2.2.2⟩)
  have hK' : (T'.P m).m0 + 2 + ((T'.P m).M + 1) * (2 * (T'.P m).M + 2) = K := hK
  have hsκ0 : 0 ≤ Real.sqrt κ := Real.sqrt_nonneg κ
  have hsκ : Real.sqrt κ ≤ κ' := le_max_right _ _
  have hκ'1 : 1 ≤ κ' := le_max_left _ _
  have heraE : ∀ E : ℝ, 4 / β + 20 ≤ E → ∀ u ∈ Icc (T'.tIn m) t',
      (ContDiff ℝ (⊤ : ℕ∞) ((T'.bg m t').Th u) ∧ tsupport ((T'.bg m t').Th u) ⊆
        Metric.closedBall (0 : R2) L ∧
        ∀ k ≤ K, ∀ w : List (Fin 2), w.length ≤ k → ∀ x,
          |iteratedPartialDeriv w ((T'.bg m t').Th u) x| ≤ L ^ (E * ((k : ℝ) + 1))) ∧
      (ContDiff ℝ (⊤ : ℕ∞) ((T'.bg m t').Om u) ∧ tsupport ((T'.bg m t').Om u) ⊆
              Metric.closedBall (0 : R2) L ∧
        ∀ k ≤ K, ∀ w : List (Fin 2), w.length ≤ k → ∀ x,
          |iteratedPartialDeriv w ((T'.bg m t').Om u) x| ≤ L ^ (E * ((k : ℝ) + 1))) ∧
      (∀ j : Fin 2, ∀ k ≤ K, ∀ w : List (Fin 2), w.length ≤ k → ∀ x,
          |iteratedPartialDeriv w (fun x ↦ (T'.bg m t').U u x j) x| ≤ L ^ (E * ((k : ℝ) + 1))) := by
    intro E hE4 u hu
    have hu0 : 0 ≤ u := htIn.trans hu.1
    have hut : u ≤ t' := hu.2
    obtain ⟨⟨hθ0s, hθ0supp, hθ0b⟩, ⟨hω0s, hω0supp, hω0b⟩, hu0f⟩ :=
      hbase T' hB u L hu0 hL1 hbs.2.1 hbs.2.2.1 hbs.2.2.2.1 (hbs.2.2.2.2 u hu)
    obtain ⟨hus, hωSs, hωSsupp, hωSb⟩ := hsteer (deriv T'.ψ u)
    have ha : |deriv T'.ψ u| ≤ L := hψ u hu
    have htot : ∀ k ≤ K,
        Cb * L ^ (k + 1) + (m : ℝ) * (S * ℓ ^ S * (L / (2 * β)) ^ (4 * (k : ℝ) / β)) ≤
          L ^ (E * ((k : ℝ) + 1)) ∧
        |deriv T'.ψ u| * CH + Cb * L ^ (k + 3) +
            (m : ℝ) * (S * ℓ ^ S * Real.sqrt κ * (L / (2 * β)) ^ (4 * ((k : ℝ) + 1) / β)) ≤
          L ^ (E * ((k : ℝ) + 1)) ∧
        |deriv T'.ψ u| * CH + Cb * L ^ (k + 3) +
          (m : ℝ) *
            (2 * (L + 1) * (S * ℓ ^ S * Real.sqrt κ * (L / (2 * β)) ^ (4 * ((k : ℝ) + 1) / β))) ≤
          L ^ (E * ((k : ℝ) + 1)) := fun k hk ↦
      backgroundRows_above_aux_total β L CH Cb ℓ D κ' (Real.sqrt κ) (deriv T'.ψ u) E S K k
            m hβ0' hβ1' hL2
        hCH0 hCb0 hℓ0 hDdef hκ'1 hsκ0 hsκ ha hS1 hk hmL hCHL hCbL (hL₁ L hL₁L) hE4
    have hθs : ∀ i ∈ Finset.range m, ContDiff ℝ (⊤ : ℕ∞) (T'.θL i u) := by
      intro i hi; rw [Finset.mem_range] at hi
      rcases Nat.eq_zero_or_pos i with rfl | hip
      · exact hθ0s
      · exact (hreal i hip hi u hu).2.2
    have hωs : ∀ i ∈ Finset.range m, ContDiff ℝ (⊤ : ℕ∞) (T'.omL i u) := by
      intro i hi; rw [Finset.mem_range] at hi
      rcases Nat.eq_zero_or_pos i with rfl | hip
      · exact hω0s
      · exact (hreal i hip hi u hu).2.1
    have hub : ∀ j : Fin 2, ∀ i, 1 ≤ i → i < m → ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ T'.uL i u x j) ∧
        ∀ k ≤ K, ∀ w : List (Fin 2), w.length ≤ k → ∀ x,
          |iteratedPartialDeriv w (fun x ↦ T'.uL i u x j) x| ≤
            2 * (L + 1) * (S * ℓ ^ S * Real.sqrt κ * (L / (2 * β)) ^ (4 * ((k : ℝ) + 1) / β)) := by
      intro j i hi him
      obtain ⟨huEq, hωsm, -⟩ := hreal i hi him u hu
      obtain ⟨-, -, hsuppω, -⟩ := hold i hi him u hu
      have hball : tsupport (T'.omL i u) ⊆ Metric.ball (0 : R2) (L + 1) :=
        hsuppω.trans (Metric.closedBall_subset_ball (by linarith))
      have hfun : (fun x ↦ T'.uL i u x j) = fun x ↦ biotSavart (T'.omL i u) x j := by rw [huEq]
      rw [hfun]
      refine ⟨(backgroundRows_above_aux_biot (T'.omL i u) hωsm (L + 1)
          (by linarith) hball 0 (Yω 0)
        (fun w hw y ↦ (holder i hi him u hu 0 (Nat.zero_le _) w hw y).2) j).1, fun k hk w hw x ↦ ?_⟩
      have :=
        (backgroundRows_above_aux_biot (T'.omL i u) hωsm (L + 1) (by linarith) hball k (Yω k)
        (fun w hw y ↦ (holder i hi him u hu k hk w hw y).2) j).2 w hw x
      simpa [hYωdef] using this
    have hujs : ∀ j : Fin 2, ∀ i ∈ Finset.range m, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ T'.uL i u x j) := by
      intro j i hi; rw [Finset.mem_range] at hi
      rcases Nat.eq_zero_or_pos i with rfl | hip
      · exact (hu0f j).1
      · exact (hub j i hip hi).1
    have hThfun : (T'.bg m t').Th u = fun x ↦ ∑ i ∈ Finset.range m, T'.θL i u x := by
      funext x; simp [Tower.TowerData.bg, Tower.TowerData.Thlt, min_eq_left hut]
    have hOmfun : (T'.bg m t').Om u = fun x ↦
        deriv T'.ψ u * Layer.lap Pr.H x + ∑ i ∈ Finset.range m,
        T'.omL i u x := by
      funext x; simp [Tower.TowerData.bg, Tower.TowerData.Omlt,
          Tower.TowerData.omSt, min_eq_left hut]
    have hThs : ContDiff ℝ (⊤ : ℕ∞) ((T'.bg m t').Th u) := by rw [hThfun]; exact ContDiff.sum hθs
    have hSums : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ∑ i ∈ Finset.range m, T'.omL i u x) :=
      ContDiff.sum hωs
    have hOms : ContDiff ℝ (⊤ : ℕ∞) ((T'.bg m t').Om u) := by rw [hOmfun]; exact hωSs.add hSums
    refine ⟨⟨hThs, ?_, fun k hk w hw x ↦ ?_⟩, ⟨hOms, ?_, fun k hk w hw x ↦ ?_⟩,
        fun j k hk w hw x ↦ ?_⟩
    · rw [hThfun]
      refine tsupport_finset_sum_subset _ _ _ fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rcases Nat.eq_zero_or_pos i with rfl | hip
      · exact hθ0supp.trans (Metric.closedBall_subset_closedBall hRbL)
      · exact (hold i hip hi u hu).2.1
    · rw [hThfun, Analysis.iterPartial_finset_sum _ _ hθs w]
      refine le_trans (backgroundRows_above_aux_sum_split m hm (fun i ↦
          iteratedPartialDeriv w (T'.θL i u) x)
        (Cb * L ^ (k + 1)) (Yθ k) (hθ0b k hk w hw x) (fun i hi him ↦
          (holder i hi him u hu k hk w hw x).1) (hYθ0 k)) ?_
      have := (htot k hk).1
      simpa [hYθdef] using this
    · rw [hOmfun]
      refine backgroundRows_above_aux_tsupp_add _ _ _ Metric.isClosed_closedBall
        (hωSsupp.trans (Metric.closedBall_subset_closedBall hRHL)) ?_
      refine tsupport_finset_sum_subset _ _ _ fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rcases Nat.eq_zero_or_pos i with rfl | hip
      · exact hω0supp.trans (Metric.closedBall_subset_closedBall hRbL)
      · exact (hold i hip hi u hu).2.2.1
    · rw [hOmfun, Analysis.iterPartial_add (contDiff_infty.1 hωSs w.length)
          (contDiff_infty.1 hSums w.length) w le_rfl]
      dsimp only
      rw [Analysis.iterPartial_finset_sum _ _ hωs w]
      have h1 := hωSb k hk w hw x
      have h2 := backgroundRows_above_aux_sum_split m hm (fun i ↦
          iteratedPartialDeriv w (T'.omL i u) x)
        (Cb * L ^ (k + 3)) (Yω k) (hω0b k hk w hw x) (fun i hi him ↦
          (holder i hi him u hu k hk w hw x).2) (hYω0 k)
      have h3 := (htot k hk).2.1
      rw [hYωdef] at h2
      exact (abs_add_le _ _).trans (by linarith)
    · have hUfun := backgroundRows_above_aux_U_coord T' m t' u hut j
      have hSus : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ∑ i ∈ Finset.range m, T'.uL i u x j) :=
        ContDiff.sum (hujs j)
      rw [hUfun, Analysis.iterPartial_add (contDiff_infty.1 (hus j).1 w.length)
          (contDiff_infty.1 hSus w.length) w le_rfl]
      dsimp only
      rw [Analysis.iterPartial_finset_sum _ _ (hujs j) w]
      have h1 := (hus j).2 k hk w hw x
      have h2 := backgroundRows_above_aux_sum_split m hm (fun i ↦
          iteratedPartialDeriv w (fun x ↦ T'.uL i u x j) x)
        (Cb * L ^ (k + 3)) (2 * (L + 1) *
          (S * ℓ ^ S * Real.sqrt κ * (L / (2 * β)) ^ (4 * ((k : ℝ) + 1) / β)))
        ((hu0f j).2 k hk w hw x) (fun i hi him ↦ (hub j i hi him).2 k hk w hw x) (by positivity)
      have h3 := (htot k hk).2.2
      exact (abs_add_le _ _).trans (by linarith)
  have hera := heraE (Cg β) (hCg4 β)
  have hPpow' : ∀ k : ℕ, (L ^ (4 / (T'.P m).β + 20)) ^ (k + 1) =
      L ^ ((4 / β + 20) * ((k : ℝ) + 1)) := by
    intro k; rw [hβ, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; push_cast; ring_nf
  refine ⟨⟨fun u hu k hk ↦ ?_, fun Kc hKP ↦ ?_⟩, fun u hu k hk ↦ ?_⟩
  rotate_left 2
  · obtain ⟨⟨-, -, hThb⟩, -, hUb⟩ := heraE (4 / β + 20) le_rfl u hu
    have hk' : k ≤ K := hK ▸ hk
    refine ⟨fun j ↦ ?_, ?_⟩
    · rw [hPpow' k]
      calc Analysis.cnormOn (Metric.ball (0 : R2) 2) k (fun x ↦ (T'.bg m t').U u x j)
          ≤ Analysis.cnormOn Set.univ k (fun x ↦ (T'.bg m t').U u x j) :=
            Analysis.cnormOn_mono_set (Set.subset_univ _) k _
        _ = Analysis.cnorm k (fun x ↦ (T'.bg m t').U u x j) := Analysis.cnormOn_univ k _
        _ ≤ ENNReal.ofReal (L ^ ((4 / β + 20) * ((k : ℝ) + 1))) :=
            Analysis.cnorm_le_of_forall_le fun w hw x ↦ hUb j k hk' w hw x
    · rw [hPpow' k]
      calc Analysis.cnormOn (Metric.ball (0 : R2) 2) k ((T'.bg m t').Th u)
          ≤ Analysis.cnormOn Set.univ k ((T'.bg m t').Th u) :=
            Analysis.cnormOn_mono_set (Set.subset_univ _) k _
        _ = Analysis.cnorm k ((T'.bg m t').Th u) := Analysis.cnormOn_univ k _
        _ ≤ ENNReal.ofReal (L ^ ((4 / β + 20) * ((k : ℝ) + 1))) :=
            Analysis.cnorm_le_of_forall_le fun w hw x ↦ hThb k hk' w hw x
  · obtain ⟨⟨-, -, hThb⟩, -, hUb⟩ := hera u hu
    have hk' : k ≤ K := hK ▸ hk
    refine ⟨fun j ↦ ?_, ?_⟩
    · rw [hPpow k]
      calc Analysis.cnormOn (Metric.ball (0 : R2) 2) k (fun x ↦ (T'.bg m t').U u x j)
          ≤ Analysis.cnormOn Set.univ k (fun x ↦ (T'.bg m t').U u x j) :=
            Analysis.cnormOn_mono_set (Set.subset_univ _) k _
        _ = Analysis.cnorm k (fun x ↦ (T'.bg m t').U u x j) := Analysis.cnormOn_univ k _
        _ ≤ ENNReal.ofReal (L ^ (Cg β * ((k : ℝ) + 1))) :=
            Analysis.cnorm_le_of_forall_le fun w hw x ↦ hUb j k hk' w hw x
    · rw [hPpow k]
      calc Analysis.cnormOn (Metric.ball (0 : R2) 2) k ((T'.bg m t').Th u)
          ≤ Analysis.cnormOn Set.univ k ((T'.bg m t').Th u) :=
            Analysis.cnormOn_mono_set (Set.subset_univ _) k _
        _ = Analysis.cnorm k ((T'.bg m t').Th u) := Analysis.cnormOn_univ k _
        _ ≤ ENNReal.ofReal (L ^ (Cg β * ((k : ℝ) + 1))) :=
            Analysis.cnorm_le_of_forall_le fun w hw x ↦ hThb k hk' w hw x
  · have hPK : L ≤ Kc.P := hKP ▸ hPge
    have hKpow : ∀ k : ℕ, Kc.P ^ (k + 1) = L ^ (Cg β * ((k : ℝ) + 1)) := fun k ↦ by
      rw [hKP, hPpow k]
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht k hk ↦ ?_, fun t ht k hk ↦
        ?_, fun t ht i k hk ↦ ?_⟩
    · exact (hera t ht).1.2.1.trans (Metric.closedBall_subset_closedBall hPK)
    · exact (hera t ht).2.1.2.1.trans (Metric.closedBall_subset_closedBall hPK)
    · rw [hKpow k]
      exact Analysis.cnorm_le_of_forall_le fun w hw x ↦ (hera t ht).1.2.2 k (hK' ▸ hk) w hw x
    · rw [hKpow k]
      exact Analysis.cnorm_le_of_forall_le fun w hw x ↦ (hera t ht).2.1.2.2 k (hK' ▸ hk) w hw x
    · rw [hKpow k]
      exact Analysis.cnorm_le_of_forall_le fun w hw x ↦ (hera t ht).2.2 i k (hK' ▸ hk) w hw x

/-- The analytic rows are discharged. For every `E₀` there are `Cg ≥ E₀`, `Cε ≥ Cg`, `Nrow` and `Ct`
with `Tower.CgLower Ct ≤ Cg` such that the background gauge rows, the site jet row and the Taylor
rows all hold. -/
theorem pde_rows_discharge {κ : ℝ} {Pr : Profiles} (hκ : 0 < κ)
    (E₀ : ℝ → ℝ) :
    ∃ Cg : ℝ → ℝ, (∀ β, E₀ β ≤ Cg β) ∧ ∃ Cε : ℝ → ℝ, (∀ β, Cg β ≤ Cε β) ∧ ∃ Nrow : ℝ → ℝ,
      Tower.BackgroundGaugeRows (κ := κ) (Pr := Pr) Cg Nrow ∧ Tower.R1primeRow (κ := κ)
      (Pr := Pr) Cg Cε Nrow ∧
      ∃ Ct : ℝ → ℝ, (∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 0 ≤ Ct β ∧ Tower.CgLower Ct β ≤ Cg β) ∧
        Tower.TaylorRows (κ := κ) (Pr := Pr) Cg Ct Nrow := by
  obtain ⟨Cg, hE, h1, hL, N₂, hbg⟩ := backgroundRows_above (κ := κ) (Pr := Pr) hκ E₀
  obtain ⟨Cε, hCε, N₁, hR1⟩ := R1primeRow_above (κ := κ) (Pr := Pr) Cg h1
  refine ⟨Cg, hE, Cε, hCε, fun β ↦ max (N₁ β) (N₂ β), ?_, ?_, fun β ↦ 4 / β + 20,
    fun β hβ hβ1 ↦ ⟨by positivity, hL β hβ hβ1⟩, ?_⟩
  · exact (hbg _ fun β ↦ le_max_right _ _).1
  · exact hR1 _ fun β ↦ le_max_left _ _
  · exact (hbg _ fun β ↦ le_max_right _ _).2

end TowerEstimates
end BoussinesqBlowup
