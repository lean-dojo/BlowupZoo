/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.Stage1SteerFirst
public import AffineCore.Skeleton.Framework.StageAux.Stage1Dip
public import AffineCore.Skeleton.Framework.StageAux.Stage1Angles
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Real.Pi.Bounds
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# From the first clock unit to the kick

Hands the first clock unit of the steer over to the kick. Under `SteerFirst`, `Theta` stays between
`Theta (t₀) e^{Γ (t - t₀)}` and `Theta (t₀)`, and at one clock unit the slope lies in `[Γ/2, Γ]` and
`|Theta|` between `2` and `e` times its start value. Together with the equations of the kick this
gives the dip hypotheses (`dipHyp_of_handoff`). The last lemmas read the first-layer covector inside
the angle window `0 ≤ psi ≤ s + 6 z / 5`.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1SteerGlue

/-- `Theta (t₀) e^{Γ (t - t₀)} ≤ Theta ≤ Theta (t₀)`. -/
theorem Theta_sandwich {Θ Ω b : ℝ → ℝ} {a Γ w₀ t₀ t₁ : ℝ}
    (h : Stage1SteerFirst.SteerFirst Θ Ω b a Γ w₀ t₀ t₁) :
    ∀ t ∈ Icc t₀ t₁, Θ t₀ * Real.exp (Γ * (t - t₀)) ≤ Θ t ∧ Θ t ≤ Θ t₀ := by
  intro t ht
  refine ⟨?_, h.Theta_le t ht⟩
  have hΘ0 := h.Theta_init
  have hratio : 0 < Θ t / Θ t₀ := div_pos_of_neg_of_neg (h.neg t ht).1 hΘ0
  have hle : Θ t / Θ t₀ ≤ Real.exp (Γ * (t - t₀)) := by
    calc Θ t / Θ t₀ = Real.exp (Real.log (Θ t / Θ t₀)) := (Real.exp_log hratio).symm
      _ ≤ Real.exp (Γ * (t - t₀)) := Real.exp_le_exp.mpr (h.logGain_le t ht)
  calc Θ t₀ * Real.exp (Γ * (t - t₀)) = Real.exp (Γ * (t - t₀)) * Θ t₀ := mul_comm _ _
    _ ≤ Θ t := (div_le_iff_of_neg hΘ0).mp hle

/-- `|Theta (t₀)| ≤ |Theta| ≤ e^{Γ (t - t₀)} |Theta (t₀)|`. -/
theorem abs_Theta_sandwich {Θ Ω b : ℝ → ℝ} {a Γ w₀ t₀ t₁ : ℝ}
    (h : Stage1SteerFirst.SteerFirst Θ Ω b a Γ w₀ t₀ t₁) :
    ∀ t ∈ Icc t₀ t₁, |Θ t₀| ≤ |Θ t| ∧ |Θ t| ≤ Real.exp (Γ * (t - t₀)) * |Θ t₀| := by
  intro t ht
  obtain ⟨hlow, hup⟩ := Theta_sandwich h t ht
  rw [abs_of_neg (h.neg t ht).1, abs_of_neg h.Theta_init]
  constructor
  · linarith
  · linarith

/-- `Theta < 0` and `Omega ≤ 0` at every time of the first clock unit. -/
theorem handoff_init {Θ Ω b : ℝ → ℝ} {a Γ w₀ t₀ t₁ : ℝ}
    (h : Stage1SteerFirst.SteerFirst Θ Ω b a Γ w₀ t₀ t₁) {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    Θ t < 0 ∧ Ω t ≤ 0 :=
  ⟨(h.neg t ht).1, (h.neg t ht).2.le⟩

/-- With `w₀ = Γ`, at one clock unit the slope lies in `[Γ/2, Γ]`. -/
private theorem handoff_slope {Θ Ω b : ℝ → ℝ} {a Γ w₀ t₀ t₁ : ℝ}
    (h : Stage1SteerFirst.SteerFirst Θ Ω b a Γ w₀ t₀ t₁) (he : w₀ = Γ) {t : ℝ} (ht : t ∈ Icc t₀ t₁)
    (hτ : Γ * (t - t₀) = 1) :
    Γ / 2 ≤ a * Ω t / Θ t ∧ a * Ω t / Θ t ≤ Γ :=
  ⟨(h.at_unit_time he ht hτ).1, (h.at_unit_time he ht hτ).2.1⟩

/-- With `w₀ = Γ`, at one clock unit `2 |Theta (t₀)| ≤ |Theta| ≤ e |Theta (t₀)|`. -/
theorem handoff_size {Θ Ω b : ℝ → ℝ} {a Γ w₀ t₀ t₁ : ℝ}
    (h : Stage1SteerFirst.SteerFirst Θ Ω b a Γ w₀ t₀ t₁) (he : w₀ = Γ) {t : ℝ} (ht : t ∈ Icc t₀ t₁)
    (hτ : Γ * (t - t₀) = 1) :
    2 * |Θ t₀| ≤ |Θ t| ∧ |Θ t| ≤ Real.exp 1 * |Θ t₀| := by
  obtain ⟨_, _, hg_low, hg_up⟩ := h.at_unit_time he ht hτ
  have hΘ : Θ t < 0 := (h.neg t ht).1
  have hΘ0 := h.Theta_init
  have hratio : 0 < Θ t / Θ t₀ := div_pos_of_neg_of_neg hΘ hΘ0
  have hlow : 2 ≤ Θ t / Θ t₀ := by
    have := Real.exp_le_exp.mpr hg_low
    rwa [Real.exp_log two_pos, Real.exp_log hratio] at this
  have hup : Θ t / Θ t₀ ≤ Real.exp 1 := by
    have := Real.exp_le_exp.mpr hg_up
    rwa [Real.exp_log hratio] at this
  have habs : |Θ t| = Θ t / Θ t₀ * |Θ t₀| := by
    rw [abs_of_neg hΘ, abs_of_neg hΘ0, mul_neg, div_mul_eq_mul_div, mul_div_assoc, div_self hΘ0.ne,
      mul_one]
  rw [habs]
  exact ⟨mul_le_mul_of_nonneg_right hlow (abs_nonneg _),
    mul_le_mul_of_nonneg_right hup (abs_nonneg _)⟩

/-- At a time of the first clock unit, the kick equations with `a bd ≤ 0` give the dip
hypotheses. -/
private theorem dipHyp_of_steerFirst {Θ Ω b bd : ℝ → ℝ} {a Γ w₀ t₀ t₁ td δ : ℝ}
    (h : Stage1SteerFirst.SteerFirst Θ Ω b a Γ w₀ t₀ t₁) (htd : td ∈ Icc t₀ t₁) (hδ : 0 < δ)
    (hΘc : ContinuousOn Θ (Icc td (td + δ))) (hΩc : ContinuousOn Ω (Icc td (td + δ)))
    (hbc : ContinuousOn bd (Icc td (td + δ)))
    (hΘd : ∀ t ∈ Ioo td (td + δ), HasDerivAt Θ (a * Ω t) t)
    (hΩd : ∀ t ∈ Ioo td (td + δ), HasDerivAt Ω (bd t * Θ t) t)
    (hab : ∀ t ∈ Icc td (td + δ), a * bd t ≤ 0) :
    Stage1Dip.Hyp Θ Ω bd a td δ :=
  { δ_pos := hδ
    a_pos := h.a_pos
    Θ_cont := hΘc
    Ω_cont := hΩc
    b_cont := hbc
    Θ_deriv := hΘd
    Ω_deriv := hΩd
    Q_nonneg := fun t ht ↦ neg_nonneg.mpr (hab t ht)
    Θ_init := (handoff_init h htd).1
    Ω_init := (handoff_init h htd).2 }

/-- At one clock unit, the dip hypotheses hold with the slope in `[Γ/2, Γ]` and `|Theta|` between
`2` and `e` times its start value. -/
theorem dipHyp_of_handoff {Θ Ω b bd : ℝ → ℝ} {a Γ w₀ t₀ t₁ td δ : ℝ}
    (h : Stage1SteerFirst.SteerFirst Θ Ω b a Γ w₀ t₀ t₁) (he : w₀ = Γ) (htd : td ∈ Icc t₀ t₁)
    (hτ : Γ * (td - t₀) = 1) (hδ : 0 < δ)
    (hΘc : ContinuousOn Θ (Icc td (td + δ))) (hΩc : ContinuousOn Ω (Icc td (td + δ)))
    (hbc : ContinuousOn bd (Icc td (td + δ)))
    (hΘd : ∀ t ∈ Ioo td (td + δ), HasDerivAt Θ (a * Ω t) t)
    (hΩd : ∀ t ∈ Ioo td (td + δ), HasDerivAt Ω (bd t * Θ t) t)
    (hab : ∀ t ∈ Icc td (td + δ), a * bd t ≤ 0) :
    Stage1Dip.Hyp Θ Ω bd a td δ ∧ (Γ / 2 ≤ a * Ω td / Θ td ∧ a * Ω td / Θ td ≤ Γ) ∧
      (2 * |Θ t₀| ≤ |Θ td| ∧ |Θ td| ≤ Real.exp 1 * |Θ t₀|) :=
  ⟨dipHyp_of_steerFirst h htd hδ hΘc hΩc hbc hΘd hΩd hab, handoff_slope h he htd hτ,
    handoff_size h he htd hτ⟩

/-- For `0 ≤ ψ ≤ s + 6z/5` with `s ≤ 1/8` and `z ≤ 1/4`, `|s - ψ| < π/2`. -/
private theorem abs_sub_lt_pi_div_two {s ψ z p : ℝ} (hψ : 0 ≤ ψ) (hψp : ψ ≤ p) (hs : s ≤ 1 / 8)
    (hz : z ≤ 1 / 4) (hp : p = s + 6 / 5 * z) : |s - ψ| < Real.pi / 2 := by
  have hπ := Real.pi_gt_three
  rw [abs_lt]
  constructor
  · linarith
  · linarith

/-- With `M = rot psi` and `|s - psi| ≤ π/2`, the tilt of the first layer is `s - psi`. -/
private theorem arcsin_ehat_eq {P : Planting 1} {x : StageState 1} {s : ℝ}
    (hp : P.p 0 = Mat2.unitAt s) (hM : x.M 0 = Mat2.rot x.psi) (hb : |s - x.psi| ≤ Real.pi / 2) :
    Real.arcsin ((Readings.ehat P x 0) 0) = s - x.psi :=
  eq_sub_of_add_eq (Stage1Angles.arcsin_ehat_add hp hM hb)

/-- With `M = rot psi`, the vertical covector component is `cos (s - psi)`. -/
theorem zeta_snd_eq {P : Planting 1} {x : StageState 1} {s : ℝ} (hp : P.p 0 = Mat2.unitAt s)
    (hM : x.M 0 = Mat2.rot x.psi) : (Readings.zeta P x 0) 1 = Real.cos (s - x.psi) :=
  (Stage1Angles.zeta_coord hp hM).2

/-- In the angle window, `|s - psi| < π/2`, the tilt is `s - psi` and the vertical component is
`cos (s - psi)`. -/
theorem readouts_of_letters {P : Planting 1} {x : StageState 1} {s z p : ℝ}
    (hp : P.p 0 = Mat2.unitAt s) (hM : x.M 0 = Mat2.rot x.psi) (hψ : 0 ≤ x.psi) (hψp : x.psi ≤ p)
    (hs : s ≤ 1 / 8) (hz : z ≤ 1 / 4) (hpz : p = s + 6 / 5 * z) :
    |s - x.psi| < Real.pi / 2 ∧ Real.arcsin ((Readings.ehat P x 0) 0) = s - x.psi ∧
      (Readings.zeta P x 0) 1 = Real.cos (s - x.psi) :=
  have hb := abs_sub_lt_pi_div_two hψ hψp hs hz hpz
  ⟨hb, arcsin_ehat_eq hp hM hb.le, zeta_snd_eq hp hM⟩

end Stage1SteerGlue
end StageAux
end Skeleton
end AffineCore
