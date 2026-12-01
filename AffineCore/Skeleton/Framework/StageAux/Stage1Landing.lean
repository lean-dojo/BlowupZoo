/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Linear
public import AffineCore.Skeleton.Framework.StageAux.Stage1Dip
import CAS.CEGA
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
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
import Mathlib.Tactic.Echelon.Zsqrtd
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
# The landing of the first stage

Along the kick of the first stage, written as `Theta' = a Omega`, `Omega' = b Theta` with the dip
hypotheses `Stage1Dip.Hyp`, the normalised slope `w = a Omega / Theta` decreases by the integral of
`-a b` plus the integral of `w^2` (`w_increment`). With a strong enough kick `Omega` ends positive
(`landing_pos_at_max`), and at the landing root, where `Omega` vanishes at the end, `w` stays in
`[0, w(td)]`, `-Theta` grows by at most the factor `1 + w(td) δ` (`P_window_at_root`), and the kick
integral lies in `[w(td) - δ w(td)^2, w(td)]` (`intQ_window_at_root`). These give the ranges of the
first-stage kick and log gain in Lemma S.
-/

public section

noncomputable section

open Set MeasureTheory

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1Landing

/-- Where `b = 0`, `Omega` is constant. -/
theorem Omega_const_of_b_zero {Θ Ω b : ℝ → ℝ} {td te : ℝ} (hΩc : ContinuousOn Ω (Icc td te))
    (hΩ : ∀ t ∈ Ioo td te, HasDerivAt Ω (b t * Θ t) t) (hb : ∀ t ∈ Ioo td te, b t = 0) :
    ∀ t ∈ Icc td te, Ω t = Ω td := by
  apply ODE.eq_of_hasDerivAt_zero hΩc
  intro t ht
  have := hΩ t ht
  rwa [hb t ht, zero_mul] at this

/-- Where `b = 0`, a negative `Omega` stays negative. -/
theorem landing_neg_of_b_zero {Θ Ω b : ℝ → ℝ} {td te : ℝ} (hle : td ≤ te)
    (hΩc : ContinuousOn Ω (Icc td te)) (hΩ : ∀ t ∈ Ioo td te, HasDerivAt Ω (b t * Θ t) t)
    (hb : ∀ t ∈ Ioo td te, b t = 0) (hΩd : Ω td < 0) : Ω te < 0 := by
  rw [Omega_const_of_b_zero hΩc hΩ hb te ⟨hle, le_rfl⟩]
  exact hΩd

/-- If the kick integral `∫ -a b` exceeds `c Γ` with `c > 1` and `w(td) ≤ Γ`, then `w` ends
negative. -/
theorem w_final_neg_at_max {Θ Ω b : ℝ → ℝ} {a td δ Γ c : ℝ} (h : Stage1Dip.Hyp Θ Ω b a td δ)
    (hneg : ∀ t ∈ Icc td (td + δ), Θ t < 0) (hΓ : 0 < Γ) (hwd : a * Ω td / Θ td ≤ Γ)
    (hc : 1 < c) (hQ : Γ * c ≤ ∫ s in td..(td + δ), -(a * b s)) :
    a * Ω (td + δ) / Θ (td + δ) < 0 := by
  have h1 := Stage1Dip.w_final_le h hneg
  have h2 : Γ < Γ * c := lt_mul_of_one_lt_right hΓ hc
  linarith

/-- Under the same conditions `Omega` ends positive. -/
theorem landing_pos_at_max {Θ Ω b : ℝ → ℝ} {a td δ Γ c : ℝ} (h : Stage1Dip.Hyp Θ Ω b a td δ)
    (hneg : ∀ t ∈ Icc td (td + δ), Θ t < 0) (hΓ : 0 < Γ) (hwd : a * Ω td / Θ td ≤ Γ)
    (hc : 1 < c) (hQ : Γ * c ≤ ∫ s in td..(td + δ), -(a * b s)) :
    0 < Ω (td + δ) := by
  have hw := w_final_neg_at_max h hneg hΓ hwd hc hQ
  have hΘ := hneg (td + δ) ⟨by linarith [h.δ_pos], le_rfl⟩
  have haΩ : 0 < a * Ω (td + δ) := by
    rcases div_neg_iff.mp hw with ⟨hpos, _⟩ | ⟨_, hpos⟩
    · exact hpos
    · linarith
  exact lt_of_mul_lt_mul_left (by rwa [mul_zero]) h.a_pos.le

/-- At a root of the landing function, `w` ends at `0`. -/
private theorem w_final_zero_of_root {Θ Ω : ℝ → ℝ} {a td δ : ℝ} (hroot : Ω (td + δ) = 0) :
    a * Ω (td + δ) / Θ (td + δ) = 0 := by grind

/-- At a root, `w` stays in `[0, w(td)]` during the kick. -/
theorem w_window_at_root {Θ Ω b : ℝ → ℝ} {a td δ : ℝ} (h : Stage1Dip.Hyp Θ Ω b a td δ)
    (hneg : ∀ t ∈ Icc td (td + δ), Θ t < 0) (hroot : Ω (td + δ) = 0) :
    ∀ t ∈ Icc td (td + δ), 0 ≤ a * Ω t / Θ t ∧ a * Ω t / Θ t ≤ a * Ω td / Θ td := by
  intro t ht
  refine ⟨?_, Stage1Dip.w_le_init h hneg t ht⟩
  have hw := Stage1Dip.w_antitoneOn h hneg ht ⟨by linarith [h.δ_pos], le_rfl⟩ ht.2
  dsimp only at hw
  rwa [w_final_zero_of_root hroot] at hw

/-- At a root, `a Omega ≤ 0` during the kick. -/
private theorem aOmega_nonpos_at_root {Θ Ω b : ℝ → ℝ} {a td δ : ℝ} (h : Stage1Dip.Hyp Θ Ω b a td δ)
    (hneg : ∀ t ∈ Icc td (td + δ), Θ t < 0) (hroot : Ω (td + δ) = 0) :
    ∀ t ∈ Icc td (td + δ), a * Ω t ≤ 0 := by
  intro t ht
  have hw := (w_window_at_root h hneg hroot t ht).1
  have hΘ := hneg t ht
  rcases (div_nonneg_iff).mp hw with ⟨_, hbad⟩ | ⟨hle, _⟩
  · linarith
  · exact hle

/-- At a root, `-Theta` is nondecreasing during the kick. -/
theorem P_monotoneOn_at_root {Θ Ω b : ℝ → ℝ} {a td δ : ℝ} (h : Stage1Dip.Hyp Θ Ω b a td δ)
    (hneg : ∀ t ∈ Icc td (td + δ), Θ t < 0) (hroot : Ω (td + δ) = 0) :
    MonotoneOn (fun s ↦ -(Θ s)) (Icc td (td + δ)) := by
  apply monotoneOn_of_deriv_nonneg (f := fun s ↦ -(Θ s)) (convex_Icc td (td + δ)) h.Θ_cont.neg
  · rw [interior_Icc]
    intro t ht
    have hd : HasDerivAt (fun s ↦ -(Θ s)) (-(a * Ω t)) t := (h.Θ_deriv t ht).neg
    exact hd.differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    have hd : HasDerivAt (fun s ↦ -(Θ s)) (-(a * Ω t)) t := (h.Θ_deriv t ht).neg
    rw [hd.deriv]
    have := aOmega_nonpos_at_root h hneg hroot t (Ioo_subset_Icc_self ht)
    linarith

/-- At a root, `-Theta (td) ≤ -Theta (td + δ) ≤ -Theta (td) (1 + w(td) δ)`. -/
theorem P_window_at_root {Θ Ω b : ℝ → ℝ} {a td δ : ℝ} (h : Stage1Dip.Hyp Θ Ω b a td δ)
    (hneg : ∀ t ∈ Icc td (td + δ), Θ t < 0) (hroot : Ω (td + δ) = 0) :
    -(Θ td) ≤ -(Θ (td + δ)) ∧ -(Θ (td + δ)) ≤ -(Θ td) * (1 + a * Ω td / Θ td * δ) := by
  have hδ : td ≤ td + δ := by linarith [h.δ_pos]
  refine ⟨P_monotoneOn_at_root h hneg hroot ⟨le_rfl, hδ⟩ ⟨hδ, le_rfl⟩ hδ, ?_⟩
  have hχ := Stage1Dip.chi_le h hneg (td + δ) ⟨hδ, le_rfl⟩
  rw [div_le_iff_of_neg h.Θ_init] at hχ
  linarith

/-- The change of `w` over the kick is `-∫ -a b - ∫ w^2`. -/
private theorem w_increment {Θ Ω b : ℝ → ℝ} {a td δ : ℝ} (h : Stage1Dip.Hyp Θ Ω b a td δ)
    (hneg : ∀ t ∈ Icc td (td + δ), Θ t < 0) :
    a * Ω (td + δ) / Θ (td + δ) - a * Ω td / Θ td =
      -(∫ s in td..(td + δ), -(a * b s)) - ∫ s in td..(td + δ), (a * Ω s / Θ s) ^ 2 := by
  have hδ : td ≤ td + δ := by linarith [h.δ_pos]
  have hend : td + δ ∈ Icc td (td + δ) := ⟨hδ, le_rfl⟩
  have hbc : ContinuousOn (fun s ↦ a * b s) (Icc td (td + δ)) := continuousOn_const.mul h.b_cont
  have hw2c : ContinuousOn (fun s ↦ (a * Ω s / Θ s) ^ 2) (Icc td (td + δ)) :=
    (Stage1Dip.w_cont h hneg).pow _
  have hw'c : ContinuousOn (fun s ↦ a * b s - (a * Ω s / Θ s) ^ 2) (Icc td (td + δ)) :=
    hbc.sub hw2c
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hδ (Stage1Dip.w_cont h hneg)
    (Stage1Dip.w_hasDerivAt h hneg) (Stage1Dip.intInt_of_cont hw'c hend)
  rw [intervalIntegral.integral_sub (Stage1Dip.intInt_of_cont hbc hend)
      (Stage1Dip.intInt_of_cont hw2c hend)]
    at hftc
  have hnegI : ∫ s in td..(td + δ), a * b s = -∫ s in td..(td + δ), -(a * b s) := by norm_num
  rw [hnegI] at hftc
  linarith

/-- At a root, `w(td) = ∫ -a b + ∫ w^2`. -/
theorem wd_eq_at_root {Θ Ω b : ℝ → ℝ} {a td δ : ℝ} (h : Stage1Dip.Hyp Θ Ω b a td δ)
    (hneg : ∀ t ∈ Icc td (td + δ), Θ t < 0) (hroot : Ω (td + δ) = 0) :
    a * Ω td / Θ td =
      (∫ s in td..(td + δ), -(a * b s)) + ∫ s in td..(td + δ), (a * Ω s / Θ s) ^ 2 := by
  have := w_increment h hneg
  rw [w_final_zero_of_root hroot] at this
  linarith

/-- At a root, `w(td) - δ w(td)^2 ≤ ∫ -a b ≤ w(td)`. -/
theorem intQ_window_at_root {Θ Ω b : ℝ → ℝ} {a td δ : ℝ} (h : Stage1Dip.Hyp Θ Ω b a td δ)
    (hneg : ∀ t ∈ Icc td (td + δ), Θ t < 0) (hroot : Ω (td + δ) = 0) :
    a * Ω td / Θ td - δ * (a * Ω td / Θ td) ^ 2 ≤ ∫ s in td..(td + δ), -(a * b s) ∧
      (∫ s in td..(td + δ), -(a * b s)) ≤ a * Ω td / Θ td := by
  have hδ : td ≤ td + δ := by linarith [h.δ_pos]
  have hend : td + δ ∈ Icc td (td + δ) := ⟨hδ, le_rfl⟩
  have hid := wd_eq_at_root h hneg hroot
  have hw2c : ContinuousOn (fun s ↦ (a * Ω s / Θ s) ^ 2) (Icc td (td + δ)) :=
    (Stage1Dip.w_cont h hneg).pow _
  have hlo : 0 ≤ ∫ s in td..(td + δ), (a * Ω s / Θ s) ^ 2 :=
    intervalIntegral.integral_nonneg hδ fun s _ ↦ sq_nonneg _
  have hhi : ∫ s in td..(td + δ), (a * Ω s / Θ s) ^ 2 ≤
      ∫ s in td..(td + δ), (a * Ω td / Θ td) ^ 2 := by
    apply intervalIntegral.integral_mono_on hδ (Stage1Dip.intInt_of_cont hw2c hend)
      (Stage1Dip.intInt_of_cont continuousOn_const hend)
    intro s hs
    obtain ⟨h0, h1⟩ := w_window_at_root h hneg hroot s hs
    exact pow_le_pow_left₀ h0 h1 2
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hhi
  constructor
  · linarith
  · linarith

/-- For `1/2 ≤ v ≤ 1` and `Λ ≥ 2`, `Λ/2 - 1/4 ≤ Λ v - v^2` and `Λ v ≤ Λ`. -/
theorem root_window_arith (v Λ : ℝ) (hv : 1 / 2 ≤ v) (hv1 : v ≤ 1) (hΛ : 2 ≤ Λ) :
    Λ / 2 - 1 / 4 ≤ Λ * v - v ^ 2 ∧ Λ * v ≤ Λ := by
  constructor
  · have h1 : 0 ≤ v - 1 / 2 := by linarith
    have h2 : 0 ≤ Λ - v - 1 / 2 := by linarith
    nlinarith [mul_nonneg h1 h2]
  · nlinarith

/-- If `log (Pd / P1) ∈ [lo, hi]` and `Pd ≤ Pe ≤ Pd (1 + x)`, then `log (Pe / P1) ∈ [lo, hi + x]`,
with `hi + log (1 + x)` as the sharper upper bound. -/
theorem gain_at_root (P1 Pd Pe x lo hi : ℝ) (hP1 : 0 < P1) (hPd : 0 < Pd)
    (hlo : lo ≤ Real.log (Pd / P1)) (hhi : Real.log (Pd / P1) ≤ hi)
    (hmono : Pd ≤ Pe) (hup : Pe ≤ Pd * (1 + x)) (hx : 0 ≤ x) :
    lo ≤ Real.log (Pe / P1) ∧ Real.log (Pe / P1) ≤ hi + Real.log (1 + x) ∧
      Real.log (Pe / P1) ≤ hi + x := by
  have hPe : 0 < Pe := hPd.trans_le hmono
  have hsplit : Real.log (Pe / P1) = Real.log (Pe / Pd) + Real.log (Pd / P1) := by cas
  have hq0 : 0 ≤ Real.log (Pe / Pd) := Real.log_nonneg ((one_le_div hPd).mpr hmono)
  have hq1 : Real.log (Pe / Pd) ≤ Real.log (1 + x) := by
    apply Real.log_le_log (div_pos hPe hPd)
    rwa [div_le_iff₀ hPd, mul_comm]
  have hq2 : Real.log (1 + x) ≤ x := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + x by linarith)
    linarith
  rw [hsplit]
  exact ⟨by linarith, by linarith, by linarith⟩

end Stage1Landing
end StageAux
end Skeleton
end AffineCore
