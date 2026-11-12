/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Hitting
public import AffineCore.Framework.ODE.Sturm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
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
import Mathlib.Order.CompletePartialOrder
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# The kick of the first stage

During the kick of the first stage the amplitudes obey `Theta' = a Omega`, `Omega' = b Theta` with
`a > 0` and a kick coefficient `b ≤ 0`, written `Q = -a b ≥ 0`, starting from `Theta < 0` and
`Omega ≤ 0` (`Hyp`). We bound this system on the kick window `[td, td + δ]`. `Theta` stays between
the tangent line and a parabola, so it stays negative when `Kq (1 + w(td) δ) δ^2 < 2`
(`Theta_neg_of_small`). The normalised slope `w = a Omega / Theta` satisfies the Riccati equation
`w' = a b - w^2`, decreases (`w_antitoneOn`), ends below `w(td) - ∫ Q` (`w_final_le`), and stays
bounded (`abs_w_le`). The kick bump rescaled to the window has mass `1 / (Lam Gam)`.
-/

public section

noncomputable section

open Set MeasureTheory

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1Dip

/-- The hypotheses of the kick: `δ > 0`, `a > 0`, continuous `Theta`, `Omega`, `b`, the equations
`Theta' = a Omega` and `Omega' = b Theta`, `Q = -a b ≥ 0`, `Theta (td) < 0` and `Omega (td) ≤ 0`. -/
structure Hyp (Θ Ω b : ℝ → ℝ) (a td δ : ℝ) : Prop where

  /-- The kick window has positive length. -/
  δ_pos : 0 < δ

  /-- The coefficient `a` is positive. -/
  a_pos : 0 < a

  /-- `Theta` is continuous on the window. -/
  Θ_cont : ContinuousOn Θ (Icc td (td + δ))

  /-- `Omega` is continuous on the window. -/
  Ω_cont : ContinuousOn Ω (Icc td (td + δ))

  /-- `b` is continuous on the window. -/
  b_cont : ContinuousOn b (Icc td (td + δ))

  /-- `Theta' = a Omega`. -/
  Θ_deriv : ∀ t ∈ Ioo td (td + δ), HasDerivAt Θ (a * Ω t) t

  /-- `Omega' = b Theta`. -/
  Ω_deriv : ∀ t ∈ Ioo td (td + δ), HasDerivAt Ω (b t * Θ t) t

  /-- `Q = -a b ≥ 0`. -/
  Q_nonneg : ∀ t ∈ Icc td (td + δ), 0 ≤ -(a * b t)

  /-- `Theta (td) < 0`. -/
  Θ_init : Θ td < 0

  /-- `Omega (td) ≤ 0`. -/
  Ω_init : Ω td ≤ 0

/-- The initial normalised slope `w(td)` is nonnegative. -/
private theorem wd_nonneg {Θ Ω b : ℝ → ℝ} {a td δ : ℝ} (h : Hyp Θ Ω b a td δ) :
    0 ≤ a * Ω td / Θ td :=
  div_nonneg_of_nonpos (mul_nonpos_of_nonneg_of_nonpos h.a_pos.le h.Ω_init) h.Θ_init.le

/-- `a Omega (td) ≤ 0`. -/
private theorem aOmega_init_nonpos {Θ Ω b : ℝ → ℝ} {a td δ : ℝ} (h : Hyp Θ Ω b a td δ) :
    a * Ω td ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos h.a_pos.le h.Ω_init

/-- `-Theta (td) - a Omega (td) δ = -Theta (td) (1 + w(td) δ)`. -/
private theorem ceiling_eq {Θ Ω b : ℝ → ℝ} {a td δ : ℝ} (h : Hyp Θ Ω b a td δ) :
    -(Θ td) - a * Ω td * δ = -(Θ td) * (1 + a * Ω td / Θ td * δ) := by
  field_simp [h.Θ_init.ne]
  ring

/-- `b ≤ 0` on the window. -/
private theorem b_nonpos {Θ Ω b : ℝ → ℝ} {a td δ : ℝ} (h : Hyp Θ Ω b a td δ) :
    ∀ t ∈ Icc td (td + δ), b t ≤ 0 := by
  intro t ht
  have h1 := h.Q_nonneg t ht
  by_contra hb
  push Not at hb
  have := mul_pos h.a_pos hb
  linarith

/-- `a Omega / Theta (td)` has derivative `-Q Theta / Theta (td)`. -/
private theorem chi'_hasDerivAt {Θ Ω b : ℝ → ℝ} {a td δ : ℝ} (h : Hyp Θ Ω b a td δ) :
    ∀ t ∈ Ioo td (td + δ),
      HasDerivAt (fun s ↦ a * Ω s / Θ td) (-(-(a * b t) * (Θ t / Θ td))) t := by
  intro t ht
  have := ((h.Ω_deriv t ht).const_mul a).div_const (Θ td)
  exact this.congr_deriv (by ring)

/-- `Theta / Theta (td)` is continuous on the window. -/
private theorem chi_cont {Θ Ω b : ℝ → ℝ} {a td δ : ℝ} (h : Hyp Θ Ω b a td δ) :
    ContinuousOn (fun s ↦ Θ s / Θ td) (Icc td (td + δ)) :=
  h.Θ_cont.div_const _

/-- `a Omega / Theta (td)` is continuous on the window. -/
private theorem chi'_cont {Θ Ω b : ℝ → ℝ} {a td δ : ℝ} (h : Hyp Θ Ω b a td δ) :
    ContinuousOn (fun s ↦ a * Ω s / Θ td) (Icc td (td + δ)) :=
  (continuousOn_const.mul h.Ω_cont).div_const _

/-- While `Theta ≤ 0`, `a Omega` is nondecreasing. -/
private theorem aOmega_monotoneOn_of_nonpos {Θ Ω b : ℝ → ℝ} {a td δ r : ℝ} (h : Hyp Θ Ω b a td δ)
    (hr : r ≤ td + δ) (hΘ : ∀ t ∈ Ioo td r, Θ t ≤ 0) :
    MonotoneOn (fun s ↦ a * Ω s) (Icc td r) := by
  have hsub : Icc td r ⊆ Icc td (td + δ) := Icc_subset_Icc le_rfl hr
  have hsubo : Ioo td r ⊆ Ioo td (td + δ) := Ioo_subset_Ioo le_rfl hr
  have hcont : ContinuousOn (fun s ↦ a * Ω s) (Icc td r) :=
    (continuousOn_const.mul h.Ω_cont).mono hsub
  apply monotoneOn_of_deriv_nonneg (f := fun s ↦ a * Ω s) (convex_Icc td r) hcont
  · rw [interior_Icc]
    exact fun t ht ↦ ((h.Ω_deriv t (hsubo ht)).const_mul a).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [((h.Ω_deriv t (hsubo ht)).const_mul a).deriv]
    have hb := b_nonpos h t (Ioo_subset_Icc_self (hsubo ht))
    have hΘt := hΘ t ht
    have ha := h.a_pos
    have : 0 ≤ b t * Θ t := mul_nonneg_of_nonpos_of_nonpos hb hΘt
    positivity

/-- While `Theta ≤ 0`, `Theta` stays above its tangent line `Theta (td) + a Omega (td) (s - td)`. -/
private theorem tangent_of_nonpos {Θ Ω b : ℝ → ℝ} {a td δ r : ℝ} (h : Hyp Θ Ω b a td δ)
    (hr : r ≤ td + δ) (hΘ : ∀ t ∈ Ioo td r, Θ t ≤ 0) :
    ∀ s ∈ Icc td r, Θ td + a * Ω td * (s - td) ≤ Θ s := by
  have hsub : Icc td r ⊆ Icc td (td + δ) := Icc_subset_Icc le_rfl hr
  have hsubo : Ioo td r ⊆ Ioo td (td + δ) := Ioo_subset_Ioo le_rfl hr
  have hmono := aOmega_monotoneOn_of_nonpos h hr hΘ
  set G : ℝ → ℝ := fun s ↦ Θ s - a * Ω td * (s - td) with hG
  have hGc : ContinuousOn G (Icc td r) := by
    apply (h.Θ_cont.mono hsub).sub
    fun_prop
  have hGd : ∀ t ∈ Ioo td r, HasDerivAt G (a * Ω t - a * Ω td) t := by
    intro t ht
    have hd : HasDerivAt G (a * Ω t - a * Ω td * 1) t :=
      (h.Θ_deriv t (hsubo ht)).sub (((hasDerivAt_id t).sub_const td).const_mul (a * Ω td))
    exact hd.congr_deriv (by ring)
  have hGmono : MonotoneOn G (Icc td r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc td r) hGc
    · rw [interior_Icc]
      exact fun t ht ↦ (hGd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hGd t ht).deriv]
      have := hmono ⟨le_rfl, ht.1.le.trans ht.2.le⟩ (Ioo_subset_Icc_self ht) ht.1.le
      linarith
  intro s hs
  have := hGmono ⟨le_rfl, hs.1.trans hs.2⟩ hs hs.1
  simp only [hG, sub_self, mul_zero, sub_zero] at this
  linarith

/-- While `Theta ≤ 0` and `Q ≤ Kq`, `Theta` stays below the parabola
`Theta (td) + Kq (-Theta (td) - a Omega (td) δ)(s - td)^2 / 2`. -/
private theorem parabola_of_nonpos {Θ Ω b : ℝ → ℝ} {a td δ r Kq : ℝ} (h : Hyp Θ Ω b a td δ)
    (hKq : ∀ t ∈ Icc td (td + δ), -(a * b t) ≤ Kq)
    (hr : r ≤ td + δ) (hΘ : ∀ t ∈ Icc td r, Θ t ≤ 0) :
    ∀ s ∈ Icc td r, Θ s ≤ Θ td + Kq * (-(Θ td) - a * Ω td * δ) * (s - td) ^ 2 / 2 := by
  have hsub : Icc td r ⊆ Icc td (td + δ) := Icc_subset_Icc le_rfl hr
  have hsubo : Ioo td r ⊆ Ioo td (td + δ) := Ioo_subset_Ioo le_rfl hr
  have hΘo : ∀ t ∈ Ioo td r, Θ t ≤ 0 := fun t ht ↦ hΘ t (Ioo_subset_Icc_self ht)
  have htan := tangent_of_nonpos h hr hΘo
  set M : ℝ := -(Θ td) - a * Ω td * δ with hM
  set H : ℝ → ℝ := fun s ↦ a * Ω s - Kq * M * (s - td) with hH
  have hHc : ContinuousOn H (Icc td r) := by
    apply ((continuousOn_const.mul h.Ω_cont).mono hsub).sub
    fun_prop
  have hHd : ∀ t ∈ Ioo td r, HasDerivAt H (a * (b t * Θ t) - Kq * M) t := by
    intro t ht
    have hd : HasDerivAt H (a * (b t * Θ t) - Kq * M * 1) t :=
      ((h.Ω_deriv t (hsubo ht)).const_mul a).sub
        (((hasDerivAt_id t).sub_const td).const_mul (Kq * M))
    exact hd.congr_deriv (by ring)
  have hHanti : AntitoneOn H (Icc td r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc td r) hHc
    · rw [interior_Icc]
      exact fun t ht ↦ (hHd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hHd t ht).deriv]
      have hQ0 := h.Q_nonneg t (hsub (Ioo_subset_Icc_self ht))
      have hQK := hKq t (hsub (Ioo_subset_Icc_self ht))
      have hP0 : 0 ≤ -(Θ t) := by linarith [hΘo t ht]
      have hPM : -(Θ t) ≤ M := by
        have h1 := htan t (Ioo_subset_Icc_self ht)
        have h2 : a * Ω td * δ ≤ a * Ω td * (t - td) :=
          mul_le_mul_of_nonpos_left (by linarith [ht.2, hr]) (aOmega_init_nonpos h)
        simp only [hM]; linarith
      have : -(a * b t) * -(Θ t) ≤ Kq * M :=
        mul_le_mul hQK hPM hP0 (hQ0.trans hQK)
      nlinarith
  set J : ℝ → ℝ := fun s ↦ Θ s - a * Ω td * (s - td) - Kq * M * (s - td) ^ 2 / 2 with hJ
  have hJc : ContinuousOn J (Icc td r) := by
    apply ((h.Θ_cont.mono hsub).sub _).sub
    · fun_prop
    · fun_prop
  have hJd : ∀ t ∈ Ioo td r, HasDerivAt J (H t - a * Ω td) t := by
    intro t ht
    have h2 : HasDerivAt (fun s ↦ Kq * M * (s - td) ^ 2 / 2) (Kq * M * (2 * (t - td)) / 2) t := by
      have := ((hasDerivAt_id t).sub_const td).pow 2
      simpa using (this.const_mul (Kq * M)).div_const 2
    have hd := ((h.Θ_deriv t (hsubo ht)).sub
      (((hasDerivAt_id t).sub_const td).const_mul (a * Ω td))).sub h2
    refine hd.congr_deriv ?_
    simp only [hH]
    ring
  have hJanti : AntitoneOn J (Icc td r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc td r) hJc
    · rw [interior_Icc]
      exact fun t ht ↦ (hJd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hJd t ht).deriv]
      have := hHanti ⟨le_rfl, ht.1.le.trans ht.2.le⟩ (Ioo_subset_Icc_self ht) ht.1.le
      simp only [hH, sub_self, mul_zero, sub_zero] at this
      linarith
  intro s hs
  have hJs := hJanti ⟨le_rfl, hs.1.trans hs.2⟩ hs hs.1
  simp only [hJ, sub_self, mul_zero, sub_zero, zero_pow two_ne_zero, zero_div] at hJs
  have h3 : a * Ω td * (s - td) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (aOmega_init_nonpos h) (by linarith [hs.1])
  simp only [hM] at hJs ⊢
  linarith

/-- If `Q ≤ Kq` and `Kq (1 + w(td) δ) δ^2 < 2`, `Theta` stays negative on the window. -/
private theorem Theta_neg_of_small {Θ Ω b : ℝ → ℝ} {a td δ Kq : ℝ} (h : Hyp Θ Ω b a td δ)
    (hKq : ∀ t ∈ Icc td (td + δ), -(a * b t) ≤ Kq)
    (hsmall : Kq * (1 + a * Ω td / Θ td * δ) * δ ^ 2 < 2) :
    ∀ t ∈ Icc td (td + δ), Θ t < 0 := by
  intro s hs
  by_contra hcon
  push Not at hcon
  obtain ⟨hrmem, hreq, hbefore⟩ :=
    ODE.hitTime_spec (P := Θ) (c := 0) hs.1 (h.Θ_cont.mono (Icc_subset_Icc le_rfl hs.2))
      h.Θ_init hcon
  set r := ODE.hitTime Θ 0 td s
  have hr : r ≤ td + δ := hrmem.2.trans hs.2
  have hΘle : ∀ t ∈ Icc td r, Θ t ≤ 0 := by grind
  have hpar := parabola_of_nonpos h hKq hr hΘle r ⟨hrmem.1.le, le_rfl⟩
  rw [hreq, ceiling_eq h] at hpar
  have hKq0 : 0 ≤ Kq := (h.Q_nonneg td ⟨le_rfl, by linarith [h.δ_pos]⟩).trans
    (hKq td ⟨le_rfl, by linarith [h.δ_pos]⟩)
  have hc0 : 0 ≤ 1 + a * Ω td / Θ td * δ := by
    have := mul_nonneg (wd_nonneg h) h.δ_pos.le; linarith
  have hsq : (r - td) ^ 2 ≤ δ ^ 2 :=
    pow_le_pow_left₀ (by linarith [hrmem.1]) (by linarith) 2
  have hX : Kq * (1 + a * Ω td / Θ td * δ) * (r - td) ^ 2 ≤
      Kq * (1 + a * Ω td / Θ td * δ) * δ ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (mul_nonneg hKq0 hc0)
  have hΘd := h.Θ_init
  nlinarith

/-- Under the same smallness, `Theta / Theta (td) ≥ 1 - Kq (1 + w(td) δ)(t - td)^2 / 2`. -/
private theorem chi_lower_parabola {Θ Ω b : ℝ → ℝ} {a td δ Kq : ℝ} (h : Hyp Θ Ω b a td δ)
    (hKq : ∀ t ∈ Icc td (td + δ), -(a * b t) ≤ Kq)
    (hsmall : Kq * (1 + a * Ω td / Θ td * δ) * δ ^ 2 < 2) :
    ∀ t ∈ Icc td (td + δ),
      1 - Kq * (1 + a * Ω td / Θ td * δ) * (t - td) ^ 2 / 2 ≤ Θ t / Θ td := by
  intro t ht
  have hneg := Theta_neg_of_small h hKq hsmall
  have hpar := parabola_of_nonpos h hKq le_rfl (fun s hs ↦ (hneg s hs).le) t ht
  rw [ceiling_eq h] at hpar
  rw [le_div_iff_of_neg h.Θ_init]
  linarith

/-- Under the same smallness, `Theta / Theta (td) ≥ 1 - Kq (1 + w(td) δ) δ^2 / 2`. -/
private theorem chi_lower_parabola_unif {Θ Ω b : ℝ → ℝ} {a td δ Kq : ℝ} (h : Hyp Θ Ω b a td δ)
    (hKq : ∀ t ∈ Icc td (td + δ), -(a * b t) ≤ Kq)
    (hsmall : Kq * (1 + a * Ω td / Θ td * δ) * δ ^ 2 < 2) :
    ∀ t ∈ Icc td (td + δ),
      1 - Kq * (1 + a * Ω td / Θ td * δ) * δ ^ 2 / 2 ≤ Θ t / Θ td := by
  intro t ht
  have h1 := chi_lower_parabola h hKq hsmall t ht
  have hKq0 : 0 ≤ Kq := (h.Q_nonneg td ⟨le_rfl, by linarith [h.δ_pos]⟩).trans
    (hKq td ⟨le_rfl, by linarith [h.δ_pos]⟩)
  have hc0 : 0 ≤ 1 + a * Ω td / Θ td * δ := by
    have := mul_nonneg (wd_nonneg h) h.δ_pos.le; linarith
  have hsq : (t - td) ^ 2 ≤ δ ^ 2 :=
    pow_le_pow_left₀ (by linarith [ht.1]) (by linarith [ht.2]) 2
  have hX := mul_le_mul_of_nonneg_left hsq (mul_nonneg hKq0 hc0)
  linarith

/-- The smallness quantity `Kq (1 + w(td) δ) δ^2` is monotone in `δ`. -/
private theorem small_mono {Θ Ω b : ℝ → ℝ} {a td δ Kq δ' : ℝ} (h : Hyp Θ Ω b a td δ)
    (hKq : ∀ t ∈ Icc td (td + δ), -(a * b t) ≤ Kq) (hδ' : δ ≤ δ') :
    Kq * (1 + a * Ω td / Θ td * δ) * δ ^ 2 ≤ Kq * (1 + a * Ω td / Θ td * δ') * δ' ^ 2 := by
  have hKq0 : 0 ≤ Kq := (h.Q_nonneg td ⟨le_rfl, by linarith [h.δ_pos]⟩).trans
    (hKq td ⟨le_rfl, by linarith [h.δ_pos]⟩)
  have hwd := wd_nonneg h
  have hc0 : 0 ≤ 1 + a * Ω td / Θ td * δ := by
    have := mul_nonneg hwd h.δ_pos.le; linarith
  have h1 : 1 + a * Ω td / Θ td * δ ≤ 1 + a * Ω td / Θ td * δ' := by nlinarith
  have h2 : δ ^ 2 ≤ δ' ^ 2 := pow_le_pow_left₀ h.δ_pos.le hδ' 2
  have h3 := mul_le_mul h1 h2 (sq_nonneg δ) (hc0.trans h1)
  have := mul_le_mul_of_nonneg_left h3 hKq0
  simpa only [mul_assoc] using this

/-- The negativity of `Theta` from the smallness at a larger `δ'`. -/
theorem Theta_neg_of_small_of_le {Θ Ω b : ℝ → ℝ} {a td δ Kq δ' : ℝ} (h : Hyp Θ Ω b a td δ)
    (hKq : ∀ t ∈ Icc td (td + δ), -(a * b t) ≤ Kq) (hδ' : δ ≤ δ')
    (hsmall' : Kq * (1 + a * Ω td / Θ td * δ') * δ' ^ 2 < 2) :
    ∀ t ∈ Icc td (td + δ), Θ t < 0 :=
  Theta_neg_of_small h hKq ((small_mono h hKq hδ').trans_lt hsmall')

/-- The lower bound on `Theta / Theta (td)` from the smallness at a larger `δ'`. -/
theorem chi_lower_of_le {Θ Ω b : ℝ → ℝ} {a td δ Kq δ' : ℝ} (h : Hyp Θ Ω b a td δ)
    (hKq : ∀ t ∈ Icc td (td + δ), -(a * b t) ≤ Kq) (hδ' : δ ≤ δ')
    (hsmall' : Kq * (1 + a * Ω td / Θ td * δ') * δ' ^ 2 < 2) :
    ∀ t ∈ Icc td (td + δ), 1 - Kq * (1 + a * Ω td / Θ td * δ') * δ' ^ 2 / 2 ≤ Θ t / Θ td := by
  intro t ht
  have hsmall := (small_mono h hKq hδ').trans_lt hsmall'
  have h1 := chi_lower_parabola_unif h hKq hsmall t ht
  have h2 := small_mono h hKq hδ'
  linarith

/-- While `Theta < 0`, `Theta / Theta (td) ≤ 1 + w(td)(t - td)`. -/
theorem chi_le_tangent {Θ Ω b : ℝ → ℝ} {a td δ : ℝ} (h : Hyp Θ Ω b a td δ)
    (hneg : ∀ t ∈ Icc td (td + δ), Θ t < 0) :
    ∀ t ∈ Icc td (td + δ), Θ t / Θ td ≤ 1 + (a * Ω td / Θ td) * (t - td) := by
  intro t ht
  have htan := tangent_of_nonpos h le_rfl (fun s hs ↦ (hneg s (Ioo_subset_Icc_self hs)).le) t ht
  rw [div_le_iff_of_neg h.Θ_init]
  have e : (1 + a * Ω td / Θ td * (t - td)) * Θ td = Θ td + a * Ω td * (t - td) := by grind
  rw [e]; exact htan

/-- While `Theta < 0`, `Theta / Theta (td) ≤ 1 + w(td) δ`. -/
theorem chi_le {Θ Ω b : ℝ → ℝ} {a td δ : ℝ} (h : Hyp Θ Ω b a td δ)
    (hneg : ∀ t ∈ Icc td (td + δ), Θ t < 0) :
    ∀ t ∈ Icc td (td + δ), Θ t / Θ td ≤ 1 + (a * Ω td / Θ td) * δ := by
  intro t ht
  have h1 := chi_le_tangent h hneg t ht
  have h2 : (a * Ω td / Θ td) * (t - td) ≤ (a * Ω td / Θ td) * δ :=
    mul_le_mul_of_nonneg_left (by linarith [ht.2]) (wd_nonneg h)
  linarith

/-- While `Theta < 0`, `w = a Omega / Theta` has derivative `a b - w^2`. -/
theorem w_hasDerivAt {Θ Ω b : ℝ → ℝ} {a td δ : ℝ} (h : Hyp Θ Ω b a td δ)
    (hneg : ∀ t ∈ Icc td (td + δ), Θ t < 0) :
    ∀ t ∈ Ioo td (td + δ),
      HasDerivAt (fun s ↦ a * Ω s / Θ s) (a * b t - (a * Ω t / Θ t) ^ 2) t := by
  intro t ht
  have hΘ : Θ t ≠ 0 := (hneg t (Ioo_subset_Icc_self ht)).ne
  have := ((h.Ω_deriv t ht).const_mul a).fun_div (h.Θ_deriv t ht) hΘ
  refine this.congr_deriv ?_
  field_simp

/-- While `Theta < 0`, `w` is continuous. -/
theorem w_cont {Θ Ω b : ℝ → ℝ} {a td δ : ℝ} (h : Hyp Θ Ω b a td δ)
    (hneg : ∀ t ∈ Icc td (td + δ), Θ t < 0) :
    ContinuousOn (fun s ↦ a * Ω s / Θ s) (Icc td (td + δ)) :=
  (continuousOn_const.mul h.Ω_cont).div h.Θ_cont fun t ht ↦ (hneg t ht).ne

/-- While `Theta < 0`, `w` is nonincreasing. -/
theorem w_antitoneOn {Θ Ω b : ℝ → ℝ} {a td δ : ℝ} (h : Hyp Θ Ω b a td δ)
    (hneg : ∀ t ∈ Icc td (td + δ), Θ t < 0) :
    AntitoneOn (fun s ↦ a * Ω s / Θ s) (Icc td (td + δ)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc td (td + δ)) (w_cont h hneg)
  · rw [interior_Icc]
    exact fun t ht ↦ (w_hasDerivAt h hneg t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [(w_hasDerivAt h hneg t ht).deriv]
    have hQ := h.Q_nonneg t (Ioo_subset_Icc_self ht)
    nlinarith [sq_nonneg (a * Ω t / Θ t)]

/-- While `Theta < 0`, `w ≤ w(td)`. -/
theorem w_le_init {Θ Ω b : ℝ → ℝ} {a td δ : ℝ} (h : Hyp Θ Ω b a td δ)
    (hneg : ∀ t ∈ Icc td (td + δ), Θ t < 0) :
    ∀ t ∈ Icc td (td + δ), a * Ω t / Θ t ≤ a * Ω td / Θ td :=
  fun t ht ↦ w_antitoneOn h hneg ⟨le_rfl, by linarith [h.δ_pos]⟩ ht ht.1

/-- A function continuous on the window is integrable on each subinterval. -/
theorem intInt_of_cont {f : ℝ → ℝ} {td δ t : ℝ} (hf : ContinuousOn f (Icc td (td + δ)))
    (ht : t ∈ Icc td (td + δ)) : IntervalIntegrable f volume td t :=
  (hf.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1

/-- `w (td + δ) ≤ w(td) - ∫ Q`. -/
theorem w_final_le {Θ Ω b : ℝ → ℝ} {a td δ : ℝ} (h : Hyp Θ Ω b a td δ)
    (hneg : ∀ t ∈ Icc td (td + δ), Θ t < 0) :
    a * Ω (td + δ) / Θ (td + δ) ≤
      a * Ω td / Θ td - ∫ s in td..(td + δ), -(a * b s) := by
  have hδ : td ≤ td + δ := by linarith [h.δ_pos]
  have hend : td + δ ∈ Icc td (td + δ) := ⟨hδ, le_rfl⟩
  have hbc : ContinuousOn (fun s ↦ a * b s) (Icc td (td + δ)) := continuousOn_const.mul h.b_cont
  have hw'c : ContinuousOn (fun s ↦ a * b s - (a * Ω s / Θ s) ^ 2) (Icc td (td + δ)) :=
    hbc.sub ((w_cont h hneg).pow _)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hδ (w_cont h hneg)
    (w_hasDerivAt h hneg) (intInt_of_cont hw'c hend)
  have hmono : ∫ s in td..(td + δ), (a * b s - (a * Ω s / Θ s) ^ 2) ≤
      ∫ s in td..(td + δ), a * b s := by
    apply intervalIntegral.integral_mono_on hδ (intInt_of_cont hw'c hend) (intInt_of_cont hbc hend)
    intro s _
    nlinarith [sq_nonneg (a * Ω s / Θ s)]
  have hnegI : ∫ s in td..(td + δ), a * b s = -∫ s in td..(td + δ), -(a * b s) := by norm_num
  rw [hftc, hnegI] at hmono
  linarith

/-- `w · Theta / Theta (td) ≥ w(td) - (1 + w(td) δ) ∫_td^t Q`. -/
private theorem wchi_lower {Θ Ω b : ℝ → ℝ} {a td δ : ℝ} (h : Hyp Θ Ω b a td δ)
    (hneg : ∀ t ∈ Icc td (td + δ), Θ t < 0) :
    ∀ t ∈ Icc td (td + δ),
      a * Ω td / Θ td - (1 + (a * Ω td / Θ td) * δ) * ∫ s in td..t, -(a * b s) ≤
        (a * Ω t / Θ t) * (Θ t / Θ td) := by
  intro t ht
  have hΘt : Θ t ≠ 0 := (hneg t ht).ne
  have hprod : (a * Ω t / Θ t) * (Θ t / Θ td) = a * Ω t / Θ td := by grind
  rw [hprod]
  have hsub : Icc td t ⊆ Icc td (td + δ) := Icc_subset_Icc le_rfl ht.2
  have hsubo : Ioo td t ⊆ Ioo td (td + δ) := Ioo_subset_Ioo le_rfl ht.2
  have hic : ContinuousOn (fun s ↦ -(-(a * b s) * (Θ s / Θ td))) (Icc td (td + δ)) :=
    ((continuousOn_const.mul h.b_cont).neg.mul (chi_cont h)).neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 ((chi'_cont h).mono hsub)
    (fun s hs ↦ chi'_hasDerivAt h s (hsubo hs)) (intInt_of_cont hic ht)
  have hlc : ContinuousOn (fun s ↦ -((1 + (a * Ω td / Θ td) * δ) * -(a * b s)))
      (Icc td (td + δ)) :=
    (continuousOn_const.mul (continuousOn_const.mul h.b_cont).neg).neg
  have hmono : ∫ s in td..t, -((1 + (a * Ω td / Θ td) * δ) * -(a * b s)) ≤
      ∫ s in td..t, -(-(a * b s) * (Θ s / Θ td)) := by
    apply intervalIntegral.integral_mono_on ht.1 (intInt_of_cont hlc ht) (intInt_of_cont hic ht)
    intro s hs
    have hQ := h.Q_nonneg s (hsub hs)
    have hχ := chi_le h hneg s (hsub hs)
    nlinarith
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hmono
  rw [hftc] at hmono
  linarith

/-- With `∫ Q ≤ Iq`, `1 + w(td) δ ≤ C` and `Theta / Theta (td) ≥ c > 0`, `w` stays above
`min 0 ((w(td) - C Iq) / c)`. -/
private theorem w_lower_min {Θ Ω b : ℝ → ℝ} {a td δ c Iq C : ℝ} (h : Hyp Θ Ω b a td δ)
    (hneg : ∀ t ∈ Icc td (td + δ), Θ t < 0)
    (hIq : (∫ s in td..(td + δ), -(a * b s)) ≤ Iq) (hC : 1 + (a * Ω td / Θ td) * δ ≤ C)
    (hc : 0 < c) (hfloor : ∀ t ∈ Icc td (td + δ), c ≤ Θ t / Θ td) :
    ∀ t ∈ Icc td (td + δ), min 0 ((a * Ω td / Θ td - C * Iq) / c) ≤ a * Ω t / Θ t := by
  intro t ht
  by_cases hw : 0 ≤ a * Ω t / Θ t
  · exact (min_le_left _ _).trans hw
  push Not at hw
  refine (min_le_right _ _).trans ?_
  have hQc : ContinuousOn (fun s ↦ -(a * b s)) (Icc td (td + δ)) :=
    (continuousOn_const.mul h.b_cont).neg
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (intInt_of_cont hQc ht)
    (((hQc.mono (Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable_of_Icc ht.2))
  have htail : 0 ≤ ∫ s in t..(td + δ), -(a * b s) :=
    intervalIntegral.integral_nonneg ht.2 fun s hs ↦ h.Q_nonneg s ⟨ht.1.trans hs.1, hs.2⟩
  have hhead : 0 ≤ ∫ s in td..t, -(a * b s) :=
    intervalIntegral.integral_nonneg ht.1 fun s hs ↦ h.Q_nonneg s ⟨hs.1, hs.2.trans ht.2⟩
  have hpart : (∫ s in td..t, -(a * b s)) ≤ Iq := by linarith
  have hcoef : 0 ≤ 1 + (a * Ω td / Θ td) * δ := by
    have := mul_nonneg (wd_nonneg h) h.δ_pos.le
    linarith
  have hprod : (1 + (a * Ω td / Θ td) * δ) * (∫ s in td..t, -(a * b s)) ≤ C * Iq :=
    mul_le_mul hC hpart hhead (hcoef.trans hC)
  have hwχ := wchi_lower h hneg t ht
  have hχ := hfloor t ht
  have hwc : a * Ω t / Θ t * (Θ t / Θ td) ≤ a * Ω t / Θ t * c :=
    mul_le_mul_of_nonpos_left hχ hw.le
  rw [div_le_iff₀ hc]
  linarith

/-- Under the same bounds, `|w| ≤ max (w(td)) ((C Iq - w(td)) / c)`. -/
theorem abs_w_le {Θ Ω b : ℝ → ℝ} {a td δ c Iq C : ℝ} (h : Hyp Θ Ω b a td δ)
    (hneg : ∀ t ∈ Icc td (td + δ), Θ t < 0)
    (hIq : (∫ s in td..(td + δ), -(a * b s)) ≤ Iq) (hC : 1 + (a * Ω td / Θ td) * δ ≤ C)
    (hc : 0 < c) (hfloor : ∀ t ∈ Icc td (td + δ), c ≤ Θ t / Θ td) :
    ∀ t ∈ Icc td (td + δ),
      |a * Ω t / Θ t| ≤ max (a * Ω td / Θ td) ((C * Iq - a * Ω td / Θ td) / c) := by
  intro t ht
  have hlo := w_lower_min h hneg hIq hC hc hfloor t ht
  have hhi := w_le_init h hneg t ht
  rw [abs_le]
  constructor
  · have hB : (a * Ω td / Θ td - C * Iq) / c = -((C * Iq - a * Ω td / Θ td) / c) := by ring
    have h2 : -max (a * Ω td / Θ td) ((C * Iq - a * Ω td / Θ td) / c) ≤
        min 0 ((a * Ω td / Θ td - C * Iq) / c) := by grind
    exact h2.trans hlo
  · exact hhi.trans (le_max_left _ _)

/-- For a bump `eta2` of mass `1` supported in `(0, 1)`, the rescaled bump `eta2 (Lam Gam (t - td))`
has mass `1 / (Lam Gam)` on its window. -/
theorem integral_eta2_rescaled (eta2 : ℝ → ℝ) (Lam Gam td : ℝ) (hLam : 0 < Lam) (hGam : 0 < Gam)
    (hsupp : tsupport eta2 ⊆ Ioo 0 1) (hmass : ∫ y, eta2 y = 1) :
    ∫ t in td..(td + 1 / (Lam * Gam)), eta2 (Lam * Gam * (t - td)) = 1 / (Lam * Gam) := by
  have hc : Lam * Gam ≠ 0 := (mul_pos hLam hGam).ne'
  have hfun : (fun t ↦ eta2 (Lam * Gam * (t - td))) =
      fun t ↦ eta2 (Lam * Gam * t - Lam * Gam * td) := by
    funext t; rw [mul_sub]
  rw [hfun, intervalIntegral.integral_comp_mul_sub (f := eta2) hc]
  have hlo : Lam * Gam * td - Lam * Gam * td = 0 := sub_self _
  have hhi : Lam * Gam * (td + 1 / (Lam * Gam)) - Lam * Gam * td = 1 := by grind
  rw [hlo, hhi, intervalIntegral.integral_eq_integral_of_support_subset, hmass,
      smul_eq_mul, mul_one,
    one_div]
  exact (subset_tsupport eta2).trans (hsupp.trans Ioo_subset_Ioc_self)

/-- For a continuous nonnegative bump of mass `1`, the integral of the rescaled bump up to any `c'`
is at most `1 / (Lam Gam)`. -/
theorem integral_eta2_rescaled_le (eta2 : ℝ → ℝ) (Lam Gam td c' : ℝ) (hLam : 0 < Lam)
    (hGam : 0 < Gam) (hcont : Continuous eta2) (hnonneg : ∀ y, 0 ≤ eta2 y)
    (hsupp : tsupport eta2 ⊆ Ioo 0 1) (hmass : ∫ y, eta2 y = 1) :
    (∫ t in td..c', eta2 (Lam * Gam * (t - td))) ≤ 1 / (Lam * Gam) := by
  have hLG : 0 < Lam * Gam := mul_pos hLam hGam
  have hfull := integral_eta2_rescaled eta2 Lam Gam td hLam hGam hsupp hmass
  have hfc : Continuous fun t ↦ eta2 (Lam * Gam * (t - td)) := by fun_prop
  set T := td + 1 / (Lam * Gam) with hT
  rcases le_total c' T with hle | hle
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hfc.intervalIntegrable (μ := volume) td c')
      (hfc.intervalIntegrable (μ := volume) c' T)
    have htail : 0 ≤ ∫ t in c'..T, eta2 (Lam * Gam * (t - td)) :=
      intervalIntegral.integral_nonneg hle fun t _ ↦ hnonneg _
    rw [hfull] at hsplit
    linarith
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hfc.intervalIntegrable (μ := volume) td T)
      (hfc.intervalIntegrable (μ := volume) T c')
    have htail : ∫ t in T..c', eta2 (Lam * Gam * (t - td)) = 0 := by
      rw [← intervalIntegral.integral_zero (a := T) (b := c')]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hle] at ht
      have h1 : 1 ≤ Lam * Gam * (t - td) := by
        have h2 : 1 / (Lam * Gam) ≤ t - td := by rw [hT] at ht; linarith [ht.1]
        have := mul_le_mul_of_nonneg_left h2 hLG.le
        rwa [mul_one_div, div_self hLG.ne'] at this
      exact image_eq_zero_of_notMem_tsupport fun hm ↦ absurd (hsupp hm).2 (not_lt.2 h1)
    rw [hfull, htail, add_zero] at hsplit
    exact hsplit.symm.le

end Stage1Dip
end StageAux
end Skeleton
end AffineCore
