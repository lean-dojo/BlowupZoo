/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import PDE.FDeriv.PartialDeriv.Support.Iterated

public import BoussinesqBlowup.Original.Hypotheses
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# A global `C^k` bound for the Biot-Savart law

`biotSavart_cnorm_global`: for a vorticity smooth and supported in the disc of radius `R`, each
component of the Biot-Savart velocity has `C^k` norm at most `C M` when the vorticity has `C^(k+1)`
norm at most `M`, with `C` depending only on `R` and `k`. The velocity is the convolution of the
vorticity with the kernel `Kker`, whose size is at most `1 / (2π |z|)`, derivatives fall on the
vorticity, and the integral of `1 / |t|` over a disc of radius `R` is bounded explicitly.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup.Kit

open PDE

/-- Each component of the Biot-Savart kernel `Kker` is locally integrable and bounded by
`1 / (2π |z|)`. -/
theorem biotSavart_cnorm_global_aux_kernel (i : Fin 2) :
    LocallyIntegrable (fun z : R2 ↦ Kker z i) volume ∧ ∀ z : R2, |Kker z i| ≤
      (2 * π)⁻¹ * ‖z‖⁻¹ := by
  have hK : ∀ z : R2, |Kker z i| ≤ (2 * π)⁻¹ * ‖z‖⁻¹ := by
    intro z
    calc |Kker z i| = ‖(Kker z) i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖Kker z‖ := PiLp.norm_apply_le (Kker z) i
      _ = (2 * π)⁻¹ * ‖z‖⁻¹ := by rw [Kker, biotSavart_kernel_aux5, biotSavart_kernel_aux4]
  refine ⟨?_, hK⟩
  have h1 : Measurable Kker := by unfold Kker Jrot gradG; fun_prop
  have hm : Measurable (fun z : R2 ↦ Kker z i) :=
    (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).measurable.comp h1
  refine biotSavart_kernel_aux6.2.mono hm.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (hK z).trans (le_of_eq (by rw [Kker, biotSavart_kernel_aux5, biotSavart_kernel_aux4]))

/-- Each component of the Biot-Savart velocity of a smooth compactly supported vorticity is the
convolution of the vorticity with that component of `Kker`. -/
theorem biotSavart_cnorm_global_aux_repr (hP : PotentialTheoryR2) (ζ : R2 → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (hc : HasCompactSupport ζ) (i : Fin 2) :
    (fun x ↦ biotSavart ζ x i) =
      MeasureTheory.convolution (fun z ↦ Kker z i) ζ (ContinuousLinearMap.mul ℝ ℝ) volume := by
  funext x
  rw [biotSavart_kernel hP ζ hζ hc x]
  have hint : Integrable (fun y ↦ ζ y • Kker (x - y)) volume :=
    (hc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] R2 →L[ℝ] R2)
      hζ.continuous biotSavart_kernel_aux6.2 x).integrable
  have h2 : (∫ y, ζ y • Kker (x - y)) i = ∫ y, ζ y * Kker (x - y) i := by
    have := ((EuclideanSpace.proj i : R2 →L[ℝ] ℝ).integral_comp_comm hint).symm
    simpa using this
  rw [h2]
  unfold MeasureTheory.convolution
  simp only [ContinuousLinearMap.mul_apply']
  have h := MeasureTheory.integral_sub_left_eq_self (fun t ↦ Kker t i * ζ (x - t)) volume x
  simp only [sub_sub_cancel] at h
  rw [← h]
  congr 1
  funext y
  ring

/-- Iterated partials of the convolution of a smooth compactly supported function with a component
of `Kker` fall on the function. -/
theorem biotSavart_cnorm_global_aux_deriv (i : Fin 2) (ζ : R2 → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (hc : HasCompactSupport ζ) : ∀ w : List (Fin 2),
    iteratedPartialDeriv w (MeasureTheory.convolution (fun z ↦ Kker z i) ζ
      (ContinuousLinearMap.mul ℝ ℝ) volume) =
      MeasureTheory.convolution (fun z ↦ Kker z i) (iteratedPartialDeriv w ζ)
        (ContinuousLinearMap.mul ℝ ℝ) volume := by
  have hf := (biotSavart_cnorm_global_aux_kernel i).1
  intro w
  induction w with
  | nil => rfl
  | cons j w ih =>
    have hg : ContDiff ℝ ∞ (iteratedPartialDeriv w ζ) := contDiff_top_iteratedPartialDeriv hζ w
    have hcg : HasCompactSupport (iteratedPartialDeriv w ζ) :=
      IsCompact.of_isClosed_subset hc (isClosed_tsupport _)
        (tsupport_iteratedPartialDeriv_subset w _)
    change PDE.partialDeriv j (iteratedPartialDeriv w _) =
        MeasureTheory.convolution _ (∂[j] (iteratedPartialDeriv w ζ)) _ _
    rw [ih]
    funext x
    unfold PDE.partialDeriv
    rw [(hcg.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf
        (hg.of_le (by simp)) x).fderiv,
      convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℝ) hf (hcg.fderiv ℝ)
        (hg.continuous_fderiv (by simp)) x (EuclideanSpace.single j (1 : ℝ))]

/-- The function `1 / |t|` is integrable on every disc of radius `R`, with integral at most
`6 π R + |B_R| / R`. -/
private theorem biotSavart_cnorm_global_aux_mass (R : ℝ) (hR : 0 < R) (x : R2) :
    IntegrableOn (fun t : R2 ↦ ‖t‖⁻¹) (ball x R) volume ∧
    ∫ t in ball x R, ‖t‖⁻¹ ≤ 6 * π * R + R⁻¹ * (volume (ball (0 : R2) R)).toReal := by
  have hV : 0 ≤ R⁻¹ * (volume (ball (0 : R2) R)).toReal := by positivity
  have hπR : 0 ≤ 6 * π * R := by positivity
  have hint : ∀ (y : R2) (ρ : ℝ), IntegrableOn (fun t : R2 ↦ ‖t‖⁻¹) (ball y ρ) volume := fun y ρ ↦
    (biotSavart_kernel_aux3.integrableOn_isCompact (isCompact_closedBall y ρ)).mono_set
      ball_subset_closedBall
  refine ⟨hint x R, ?_⟩
  by_cases hx : ‖x‖ ≤ 2 * R
  · have hsub : ball x R ⊆ ball (0 : R2) (3 * R) := by
      intro t ht
      rw [mem_ball, dist_eq_norm] at ht
      rw [mem_ball, dist_zero_right]
      calc ‖t‖ = ‖(t - x) + x‖ := by rw [sub_add_cancel]
        _ ≤ ‖t - x‖ + ‖x‖ := norm_add_le _ _
        _ < R + 2 * R := add_lt_add_of_lt_of_le ht hx
        _ = 3 * R := by ring
    have h1 : ∫ t in ball x R, ‖t‖⁻¹ ≤ ∫ t in ball (0 : R2) (3 * R), ‖t‖⁻¹ :=
      setIntegral_mono_set (hint 0 (3 * R)) (ae_of_all _ (fun t ↦ inv_nonneg.2 (norm_nonneg t)))
        hsub.eventuallySubset
    have h2 : ∫ t in ball (0 : R2) (3 * R), ‖t‖⁻¹ ≤ 3 * R * (2 * π) := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun t ↦ inv_nonneg.2 (norm_nonneg t)))
        (measurable_norm.inv).aestronglyMeasurable]
      apply ENNReal.toReal_le_of_le_ofReal (by positivity)
      calc ∫⁻ t in ball (0 : R2) (3 * R), ENNReal.ofReal ‖t‖⁻¹
          ≤ ENNReal.ofReal (3 * R) * ENNReal.ofReal (2 * π) := biotSavart_kernel_aux2 (3 * R)
        _ = ENNReal.ofReal (3 * R * (2 * π)) := (ENNReal.ofReal_mul (by positivity)).symm
    linarith
  · push Not at hx
    have hpt : ∀ t ∈ ball x R, ‖t‖⁻¹ ≤ R⁻¹ := by
      intro t ht
      rw [mem_ball, dist_eq_norm] at ht
      apply inv_anti₀ hR
      have : ‖x‖ ≤ ‖x - t‖ + ‖t‖ := by
        calc ‖x‖ = ‖(x - t) + t‖ := by rw [sub_add_cancel]
          _ ≤ ‖x - t‖ + ‖t‖ := norm_add_le _ _
      rw [norm_sub_rev] at this
      linarith
    have hfin : volume (ball x R) ≠ ⊤ := measure_ball_lt_top.ne
    have h1 : ∫ t in ball x R, ‖t‖⁻¹ ≤ ∫ _ in ball x R, R⁻¹ :=
      setIntegral_mono_on (hint x R) (integrableOn_const hfin) measurableSet_ball hpt
    rw [setIntegral_const, smul_eq_mul, measureReal_def,
        Measure.addHaar_ball_center volume x R] at h1
    nlinarith [h1, hV, hπR, mul_comm ((volume (ball (0 : R2) R)).toReal) R⁻¹]

/-- For `g` bounded by `S` and supported in the disc of radius `R`, the convolution with a component
of `Kker` is bounded by `(2π)⁻¹ (6 π R + |B_R| / R) S` everywhere. -/
theorem biotSavart_cnorm_global_aux_bound (R : ℝ) (hR : 0 < R) (i : Fin 2) (g : R2 → ℝ)
    (hsupp : tsupport g ⊆ ball (0 : R2) R) (S : ℝ) (hS : 0 ≤ S) (hg : ∀ y, |g y| ≤ S) (x : R2) :
    |MeasureTheory.convolution (fun z ↦ Kker z i) g (ContinuousLinearMap.mul ℝ ℝ) volume x| ≤
      (2 * π)⁻¹ * (6 * π * R + R⁻¹ * (volume (ball (0 : R2) R)).toReal) * S := by
  obtain ⟨hint, hmass⟩ := biotSavart_cnorm_global_aux_mass R hR x
  obtain ⟨-, hK⟩ := biotSavart_cnorm_global_aux_kernel i
  unfold MeasureTheory.convolution
  simp only [ContinuousLinearMap.mul_apply']
  have hzero : ∀ t, t ∉ ball x R → Kker t i * g (x - t) = 0 := by
    intro t ht
    have hxt : x - t ∉ tsupport g := by
      intro h
      have h' := hsupp h
      rw [mem_ball, dist_zero_right] at h'
      apply ht
      rw [mem_ball, dist_eq_norm, ← norm_neg, neg_sub]
      exact h'
    rw [image_eq_zero_of_notMem_tsupport hxt, mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have hbound : ∀ t ∈ ball x R, ‖Kker t i * g (x - t)‖ ≤ (2 * π)⁻¹ * S * ‖t‖⁻¹ := by
    intro t _
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |Kker t i| * |g (x - t)| ≤ ((2 * π)⁻¹ * ‖t‖⁻¹) * S :=
        mul_le_mul (hK t) (hg _) (abs_nonneg _) (by positivity)
      _ = (2 * π)⁻¹ * S * ‖t‖⁻¹ := by ring
  have h1 : ‖∫ t in ball x R, Kker t i * g (x - t)‖ ≤ ∫ t in ball x R, (2 * π)⁻¹ * S * ‖t‖⁻¹ :=
    norm_integral_le_of_norm_le (hint.const_mul ((2 * π)⁻¹ * S))
      ((ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ hbound))
  rw [integral_const_mul] at h1
  rw [← Real.norm_eq_abs]
  calc ‖∫ t in ball x R, Kker t i * g (x - t)‖ ≤ (2 * π)⁻¹ * S * ∫ t in ball x R, ‖t‖⁻¹ := h1
    _ ≤ (2 * π)⁻¹ * S * (6 * π * R + R⁻¹ * (volume (ball (0 : R2) R)).toReal) :=
        mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = (2 * π)⁻¹ * (6 * π * R + R⁻¹ * (volume (ball (0 : R2) R)).toReal) * S := by ring

/-- The global `C^k` bound for the Biot-Savart law: there is `C ≥ 0` such that for every smooth
vorticity supported in the disc of radius `R` with `C^(k+1)` norm at most `M`, each component of
its velocity has `C^k` norm at most `C M`. -/
theorem biotSavart_cnorm_global (hP : PotentialTheoryR2) (R : ℝ) (hR : 0 < R) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ : R2 → ℝ, IsSmoothSupportedIn (ball (0 : R2) R) ζ →
      ∀ M : ℝ, 0 ≤ M → Analysis.cnorm (k + 1) ζ ≤ ENNReal.ofReal M →
        ∀ i : Fin 2, Analysis.cnorm k (fun x ↦ biotSavart ζ x i) ≤ ENNReal.ofReal (C * M) := by
  refine ⟨(2 * π)⁻¹ * (6 * π * R + R⁻¹ * (volume (ball (0 : R2) R)).toReal), by positivity, ?_⟩
  intro ζ hζ M hM hcn i
  obtain ⟨hsm, hc, hsupp⟩ := hζ
  rw [biotSavart_cnorm_global_aux_repr hP ζ hsm hc i]
  apply Analysis.cnorm_le_of_forall_le
  intro w hw x
  rw [biotSavart_cnorm_global_aux_deriv i ζ hsm hc w]
  have hg : ∀ y, |iteratedPartialDeriv w ζ y| ≤ M := fun y ↦
    Analysis.abs_iterPartial_le_of_cnorm_le hM hcn w (by omega) y
  have hgs : tsupport (iteratedPartialDeriv w ζ) ⊆ ball 0 R :=
    (tsupport_iteratedPartialDeriv_subset w _).trans hsupp
  exact biotSavart_cnorm_global_aux_bound R hR i _ hgs M hM hg x

end BoussinesqBlowup.Kit
