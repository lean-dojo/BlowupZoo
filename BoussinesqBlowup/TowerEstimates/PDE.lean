/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.LinearComp
import BoussinesqBlowup.Basic
import BoussinesqBlowup.TowerEstimates.Reduced
import PDE.FDeriv.PartialDeriv.Support.Iterated

public import BoussinesqBlowup.TowerEstimates.PDE.SiteJet
import BoussinesqBlowup.Lit.PotentialTheory
public import BoussinesqBlowup.TowerData.Threshold

/-!
# Discharging the analytic rows of the layer estimates

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `backgroundRows_above_aux_iter_trig`: Every iterated partial of `c₀ sin(ξ · x) + d₀ cos(ξ · x)`
  has the same form with `|c| + |d| ≤ (|c₀| + |d₀|) |ξ|^|w|`.
* `backgroundRows_above_aux_packet`: A wave packet `(c₀ sin(ξ · x) + d₀ cos(ξ · x)) χ(rot a x)` is
  smooth, supported in the ball of `χ`, and its partials up to order `k` are bounded by `2^k (|c₀| +
  |d₀|) max(1, |ξ|)^k 2^K Cχ`.
* `backgroundRows_above_aux_log_absorb`: A power of a logarithm is absorbed by the variable: `|c| (a
  log L + b)^S ≤ L` for large `L`.
* `backgroundRows_above_aux_chain`: Along a chain of frequencies with `e ≤ N i` and `N i^2 ≤ N (i +
  1)`, the number of layers is at most `log N m` and every older frequency is at most `N m`.
* `backgroundRows_above_aux_dyadic`: If `βi = 2^h β ≤ 1/80`, then `β ≤ βi` and `h` is at most
  `⌈1/(80β)⌉`.
* `backgroundRows_above_aux_older`: The size bound of an older layer, `Csz (log Ni)^Csz Ni^{βi - 1}
  Ni^k`, is at most a fixed power of `L / (2β)` times a logarithmic factor, uniformly over the
  dyadic `βi ≥ β`.
* `backgroundRows_above_aux_tsupp_add`: The support of a sum of functions supported in a closed set
  `T` lies in `T`.
* `backgroundRows_above_aux_total`: The arithmetic of the background rows: the sums of the stirring,
  base and older layer bounds, in the three forms used for temperature, vorticity and velocity, are
  at most `L^{Cg (k + 1)}`.
* `backgroundRows_above_aux_sum_split`: `|∑_{i<m} f i| ≤ a + m b` when `|f 0| ≤ a` and `|f i| ≤ b`
  for `1 ≤ i < m`.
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

/-- The support of a sum of functions supported in a closed set `T` lies in `T`. -/
theorem backgroundRows_above_aux_tsupp_add (f g : R2 → ℝ) (T : Set R2) (hT : IsClosed T)
    (hf : tsupport f ⊆ T) (hg : tsupport g ⊆ T) : tsupport (fun x ↦ f x + g x) ⊆ T := by
  refine closure_minimal (fun x hx ↦ ?_) hT
  have : x ∈ Function.support f ∪ Function.support g := Function.support_add f g hx
  rcases this with h | h
  · exact hf (subset_tsupport _ h)
  · exact hg (subset_tsupport _ h)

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

end TowerEstimates
end BoussinesqBlowup
