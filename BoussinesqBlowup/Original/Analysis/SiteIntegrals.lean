/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import PDE.FDeriv.PartialDeriv.Support.Iterated

import BoussinesqBlowup.Analysis.Kit
import BoussinesqBlowup.Original.Hypotheses
public import BoussinesqBlowup.Original.Analysis.Family
import BoussinesqBlowup.Original.Lit.PotentialTheory
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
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
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Integrals of compactly supported families

Elementary facts about integrals over the plane used by the layer estimates. An integral of a
function supported in a ball is bounded by the area of the ball times a pointwise bound
(`abs_integral_le_of_support`) and depends continuously on a parameter
(`continuousOn_integral_fam`). The Biot–Savart velocity of a smooth vorticity supported in a ball
has derivatives bounded by `2ρ` times the `C^n` norm (`biotSavart_iterPartial_bound`), and the
Biot–Savart law keeps continuous families of smooth functions (`smoothFam_biotSavart`).
-/

public section

noncomputable section
open Real Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Evolution

open PDE

/-- If `f` vanishes outside the ball of radius `ρ` and `|f| ≤ b`, then `|∫ f| ≤ |B_ρ| b`. -/
theorem abs_integral_le_of_support (f : R2 → ℝ) (ρ b : ℝ)
    (hsupp : ∀ x : R2, ρ < ‖x‖ → f x = 0) (hb : ∀ x : R2, |f x| ≤ b) :
    |∫ x, f x| ≤ (volume (Metric.closedBall (0 : R2) ρ)).toReal * b := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.closedBall (0 : R2) ρ)
    (fun x hx ↦ hsupp x (by rwa [Metric.mem_closedBall, dist_zero_right, not_le] at hx)),
    ← Real.norm_eq_abs, mul_comm]
  exact norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top
    fun x _ ↦ (Real.norm_eq_abs _).trans_le (hb x)

/-- The integral of a continuous family of smooth functions that vanish outside a fixed ball is
continuous in the parameter. -/
theorem continuousOn_integral_fam {α : Type*} [TopologicalSpace α] {P : Set α}
    {f : α → R2 → ℝ} (ρ : ℝ)
    (hf : SmoothFam P univ f) (hsupp : ∀ p ∈ P, ∀ x : R2, ρ < ‖x‖ → f p x = 0) :
    ContinuousOn (fun p ↦ ∫ x, f p x) P := by
  refine continuousOn_integral_of_compact_support (k := Metric.closedBall (0 : R2) ρ)
    (isCompact_closedBall _ _) ?_ (fun p x hp hx ↦ hsupp p hp x ?_)
  · exact (by simpa [iteratedPartialDeriv_word] using hf.joint [] :
      ContinuousOn (fun q : α × R2 ↦ f q.1 q.2) (P ×ˢ univ))
  · rwa [Metric.mem_closedBall, dist_zero_right, not_le] at hx

/-- For a smooth vorticity `ζ` supported in the ball of radius `ρ` with `C^n` norm at most `b`,
every iterated partial derivative of order at most `n` of each Biot–Savart velocity component is
bounded by `2 ρ b`. -/
theorem biotSavart_iterPartial_bound (ζ : R2 → ℝ) (ρ b : ℝ) (n : ℕ)
    (hζ : ContDiff ℝ ∞ ζ) (hsupp : tsupport ζ ⊆ Metric.ball (0 : R2) ρ) (hρ : 0 < ρ) (hb0 : 0 ≤ b)
    (hb : Analysis.cnorm n ζ ≤ ENNReal.ofReal b) :
    ∀ w : List (Fin 2), w.length ≤ n → ∀ (x : R2) (i : Fin 2),
      |iteratedPartialDeriv w (fun y ↦ biotSavart ζ y i) x| ≤ 2 * ρ * b := by
  have hP := Lit.potential_theory_R2
  intro w hw x i
  have hc : HasCompactSupport ζ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) ρ) (isClosed_tsupport ζ)
      (hsupp.trans Metric.ball_subset_closedBall)
  rw [biotSavart_iterPartial_comm hP ζ hζ hc w i]
  have hζw : ContDiff ℝ ∞ (iteratedPartialDeriv w ζ) := contDiff_top_iteratedPartialDeriv hζ w
  have hsw : tsupport (iteratedPartialDeriv w ζ) ⊆ Metric.ball (0 : R2) ρ :=
    (tsupport_iteratedPartialDeriv_subset w _).trans hsupp
  have hbw : ∀ y, |iteratedPartialDeriv w ζ y| ≤ b := fun y ↦
    Analysis.abs_iterPartial_le_of_cnorm_le hb0 hb w hw y
  exact (abs_apply_le_norm _ i).trans (biotSavart_sup hP ρ hρ _ hζw hsw b hbw x)

/-- The Biot–Savart law keeps continuous families of smooth functions supported in a fixed ball. -/
theorem smoothFam_biotSavart {α : Type*} [TopologicalSpace α] {P : Set α}
    {ζ : α → R2 → ℝ} (ρ : ℝ) (hζ : SmoothFam P univ ζ)
    (hsupp : ∀ p ∈ P, tsupport (ζ p) ⊆ Metric.ball (0 : R2) ρ) :
    ∀ i : Fin 2, SmoothFam P univ (fun p x ↦ biotSavart (ζ p) x i) := by
  have hP := Lit.potential_theory_R2
  intro i
  have hc : ∀ p ∈ P, HasCompactSupport (ζ p) := fun p hp ↦
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) ρ) (isClosed_tsupport _)
      ((hsupp p hp).trans Metric.ball_subset_closedBall)
  have hsm : ∀ p ∈ P, ContDiff ℝ ∞ (ζ p) := fun p hp ↦ contDiffOn_univ.1 (hζ.smooth p hp)
  refine ⟨fun p hp ↦ ?_, fun w ↦ ?_⟩
  · exact ((EuclideanSpace.proj i : R2 →L[ℝ] ℝ).contDiff.comp
      (biotSavart_contDiff hP (ζ p) (hsm p hp) (hc p hp))).contDiffOn
  · have hr : ∀ p ∈ P, ContDiff ℝ ∞ (iteratedPartialDeriv w (ζ p)) := fun p hp ↦
      contDiff_top_iteratedPartialDeriv (hsm p hp) w
    have hrc : ∀ p ∈ P, HasCompactSupport (iteratedPartialDeriv w (ζ p)) := fun p hp ↦
      HasCompactSupport.iteratedPartialDeriv (hc p hp) w
    have hgs : ∀ p x, p ∈ P → x ∉ Metric.closedBall (0 : R2) ρ →
        iteratedPartialDeriv w (ζ p) x = 0 :=
      fun p x hp hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦
        hx (Metric.ball_subset_closedBall
          ((hsupp p hp) ((tsupport_iteratedPartialDeriv_subset w _) h)))
    have hconv := continuousOn_convolution_right_with_param (μ := (volume : Measure R2))
      (L := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] R2 →L[ℝ] R2).flip) (f := Kker)
      (g := fun p ↦ iteratedPartialDeriv w (ζ p)) (isCompact_closedBall 0 ρ) hgs
      biotSavart_kernel_aux6.2 (hζ.joint w)
    refine ((EuclideanSpace.proj i : R2 →L[ℝ] ℝ).continuous.comp_continuousOn hconv).congr
      fun q hq ↦ ?_
    change iteratedPartialDeriv w (fun x ↦ biotSavart (ζ q.1) x i) q.2
      = (MeasureTheory.convolution Kker ((fun p ↦ iteratedPartialDeriv w (ζ p)) q.1)
          (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] R2 →L[ℝ] R2).flip volume q.2) i
    rw [biotSavart_iterPartial_comm hP (ζ q.1) (hsm q.1 hq.1) (hc q.1 hq.1) w i]
    dsimp only
    rw [convolution_flip, biotSavart_kernel hP _ (hr q.1 hq.1) (hrc q.1 hq.1) q.2, convolution_def]
    rfl

end Evolution
end BoussinesqBlowup
