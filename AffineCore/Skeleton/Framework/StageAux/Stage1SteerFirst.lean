/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Framework.ODE.Comparison
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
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
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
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
# The first clock unit of the first steer

`SteerFirst` is the system `Theta' = a Omega`, `Omega' = b Theta` with `0 ≤ a b ≤ Γ^2` on
`[t₀, t₁]`, starting from `Theta < 0` on the line `a Omega = w₀ Theta` with `0 < w₀ ≤ Γ`, the first
clock unit of the first steer, when the layer is being turned down. The normalised slope
`w = a Omega / Theta` obeys `w' = a b - w^2`, stays between `w₀ / (1 + w₀ (t - t₀))` and `Γ`, and
the log gain of `Theta` lies between `log (1 + w₀ (t - t₀))` and `Γ (t - t₀)`. At one clock unit,
with `w₀ = Γ`, `w ∈ [Γ/2, Γ]` and the log gain lies in `[log 2, 1]` (`at_unit_time`).
-/

public section

noncomputable section

open Set Filter Topology

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1SteerFirst

/-- The hypotheses of the first clock unit of the first steer. -/
structure SteerFirst (Θ Ω b : ℝ → ℝ) (a Γ w₀ t₀ t₁ : ℝ) : Prop where

  /-- `Theta` is continuous. -/
  cont_Theta : ContinuousOn Θ (Icc t₀ t₁)

  /-- `Omega` is continuous. -/
  cont_Omega : ContinuousOn Ω (Icc t₀ t₁)

  /-- `Theta' = a Omega`. -/
  deriv_Theta : ∀ t ∈ Ioo t₀ t₁, HasDerivAt Θ (a * Ω t) t

  /-- `Omega' = b Theta`. -/
  deriv_Omega : ∀ t ∈ Ioo t₀ t₁, HasDerivAt Ω (b t * Θ t) t

  /-- `a > 0`. -/
  a_pos : 0 < a

  /-- `Γ > 0`. -/
  rate_pos : 0 < Γ

  /-- `b ≥ 0`. -/
  b_nonneg : ∀ t ∈ Ioo t₀ t₁, 0 ≤ b t

  /-- `a b ≤ Γ^2`. -/
  ab_le : ∀ t ∈ Ioo t₀ t₁, a * b t ≤ Γ ^ 2

  /-- `Theta (t₀) < 0`. -/
  Theta_init : Θ t₀ < 0

  /-- `a Omega (t₀) = w₀ Theta (t₀)`. -/
  slope_init : a * Ω t₀ = w₀ * Θ t₀

  /-- `w₀ > 0`. -/
  slope_pos : 0 < w₀

  /-- `w₀ ≤ Γ`. -/
  slope_le : w₀ ≤ Γ

namespace SteerFirst

/-- `Theta` and `Omega` stay negative. -/
theorem neg {Θ Ω b : ℝ → ℝ} {a Γ w₀ t₀ t₁ : ℝ} (h : SteerFirst Θ Ω b a Γ w₀ t₀ t₁) :
    ∀ t ∈ Icc t₀ t₁, Θ t < 0 ∧ Ω t < 0 := by
  have hΩ0 : Ω t₀ < 0 := by
    have h1 : a * Ω t₀ < 0 := by
      rw [h.slope_init]; exact mul_neg_of_pos_of_neg h.slope_pos h.Theta_init
    rcases lt_trichotomy (Ω t₀) 0 with hlt | heq | hgt
    · exact hlt
    · exact absurd h1 (by rw [heq, mul_zero]; exact lt_irrefl 0)
    · exact absurd h1 (not_lt.2 (mul_pos h.a_pos hgt).le)
  exact ODE.quadrant_invariant_neg (ac := fun _ ↦ a) h.cont_Theta h.cont_Omega h.deriv_Theta
    h.deriv_Omega (fun _ _ ↦ h.a_pos) h.b_nonneg h.Theta_init hΩ0

/-- `w = a Omega / Theta` has derivative `a b - w^2`. -/
private theorem hasDerivAt_w {Θ Ω b : ℝ → ℝ} {a Γ w₀ t₀ t₁ : ℝ} (h : SteerFirst Θ Ω b a Γ w₀ t₀ t₁)
    {t : ℝ} (ht : t ∈ Ioo t₀ t₁) :
    HasDerivAt (fun s ↦ a * Ω s / Θ s) (a * b t - (a * Ω t / Θ t) ^ 2) t := by
  have hΘ : Θ t ≠ 0 := (h.neg t (Ioo_subset_Icc_self ht)).1.ne
  have hd := ((h.deriv_Omega t ht).const_mul a).div (h.deriv_Theta t ht) hΘ
  refine hd.congr_deriv ?_
  field_simp

/-- `w` is continuous. -/
theorem continuousOn_w {Θ Ω b : ℝ → ℝ} {a Γ w₀ t₀ t₁ : ℝ} (h : SteerFirst Θ Ω b a Γ w₀ t₀ t₁) :
    ContinuousOn (fun s ↦ a * Ω s / Θ s) (Icc t₀ t₁) :=
  (continuousOn_const.mul h.cont_Omega).div h.cont_Theta (fun t ht ↦ (h.neg t ht).1.ne)

/-- `w (t₀) = w₀`. -/
private theorem w_init {Θ Ω b : ℝ → ℝ} {a Γ w₀ t₀ t₁ : ℝ} (h : SteerFirst Θ Ω b a Γ w₀ t₀ t₁) :
    a * Ω t₀ / Θ t₀ = w₀ := by
  rw [h.slope_init, mul_div_assoc, div_self h.Theta_init.ne, mul_one]

/-- `w` stays positive with `1/w ≤ 1/w₀ + (t - t₀)`. -/
theorem w_pos_inv_le {Θ Ω b : ℝ → ℝ} {a Γ w₀ t₀ t₁ : ℝ} (h : SteerFirst Θ Ω b a Γ w₀ t₀ t₁) :
    ∀ t ∈ Icc t₀ t₁, 0 < a * Ω t / Θ t ∧ (a * Ω t / Θ t)⁻¹ ≤ w₀⁻¹ + (t - t₀) := by
  have key := ODE.inv_le_of_deriv_ge_neg_sq (κ := 1) (v := fun s ↦ a * Ω s / Θ s)
    (v' := fun s ↦ a * b s - (a * Ω s / Θ s) ^ 2) zero_le_one h.continuousOn_w
    (fun t ht ↦ h.hasDerivAt_w ht) ?_ ?_
  · intro t ht
    obtain ⟨h1, h2⟩ := key t ht
    rw [h.w_init, one_mul] at h2
    exact ⟨h1, h2⟩
  · intro t ht _
    have hab : 0 ≤ a * b t := mul_nonneg h.a_pos.le (h.b_nonneg t ht)
    linarith
  · rw [h.w_init]; exact h.slope_pos

/-- `w ≤ Γ`. -/
theorem w_le {Θ Ω b : ℝ → ℝ} {a Γ w₀ t₀ t₁ : ℝ} (h : SteerFirst Θ Ω b a Γ w₀ t₀ t₁) :
    ∀ t ∈ Icc t₀ t₁, a * Ω t / Θ t ≤ Γ := by
  have htrap := ODE.trap_Icc (r := fun s ↦ a * Ω s / Θ s)
    (r' := fun s ↦ a * b s - (a * Ω s / Θ s) ^ 2) (α := 0) (β := Γ) (ε := Γ) h.rate_pos
    h.continuousOn_w (fun t ht ↦ h.hasDerivAt_w ht) ?_ ?_ ?_
  · exact fun t ht ↦ (htrap t ht).2
  · rw [h.w_init]; exact ⟨h.slope_pos.le, h.slope_le⟩
  · intro t ht hgt _
    have hab := h.ab_le t ht
    have hsq : Γ ^ 2 < (a * Ω t / Θ t) ^ 2 := by nlinarith
    change a * b t - (a * Ω t / Θ t) ^ 2 ≤ 0
    linarith
  · intro t ht _ hlt
    exact absurd hlt (not_lt.2 (h.w_pos_inv_le t (Ioo_subset_Icc_self ht)).1.le)

/-- `w ≥ w₀ / (1 + w₀ (t - t₀))`. -/
private theorem w_ge {Θ Ω b : ℝ → ℝ} {a Γ w₀ t₀ t₁ : ℝ} (h : SteerFirst Θ Ω b a Γ w₀ t₀ t₁) :
    ∀ t ∈ Icc t₀ t₁, w₀ / (1 + w₀ * (t - t₀)) ≤ a * Ω t / Θ t := by
  intro t ht
  obtain ⟨hpos, hinv⟩ := h.w_pos_inv_le t ht
  have hw := h.slope_pos
  have hden : 0 < 1 + w₀ * (t - t₀) := by cas
  have hw0 : w₀ ≠ 0 := hw.ne'
  have h1 : (a * Ω t / Θ t)⁻¹ ≤ (1 + w₀ * (t - t₀)) / w₀ := by
    have hre : (1 + w₀ * (t - t₀)) / w₀ = w₀⁻¹ + (t - t₀) := by grind
    rw [hre]
    exact hinv
  have h2 := inv_anti₀ (inv_pos.2 hpos) h1
  rwa [inv_inv, inv_div] at h2

/-- `log (Theta / Theta (t₀))` has derivative `w`. -/
theorem hasDerivAt_logGain {Θ Ω b : ℝ → ℝ} {a Γ w₀ t₀ t₁ : ℝ} (h : SteerFirst Θ Ω b a Γ w₀ t₀ t₁)
    {t : ℝ} (ht : t ∈ Ioo t₀ t₁) :
    HasDerivAt (fun s ↦ Real.log (Θ s / Θ t₀)) (a * Ω t / Θ t) t := by
  have hΘ0 : Θ t₀ ≠ 0 := h.Theta_init.ne
  have hΘt : Θ t < 0 := (h.neg t (Ioo_subset_Icc_self ht)).1
  have hratio : Θ t / Θ t₀ ≠ 0 := (div_pos_of_neg_of_neg hΘt h.Theta_init).ne'
  have hd := ((h.deriv_Theta t ht).div_const (Θ t₀)).log hratio
  refine hd.congr_deriv ?_
  field_simp

/-- The log gain of `Theta` is continuous. -/
theorem continuousOn_logGain {Θ Ω b : ℝ → ℝ} {a Γ w₀ t₀ t₁ : ℝ}
    (h : SteerFirst Θ Ω b a Γ w₀ t₀ t₁) :
    ContinuousOn (fun s ↦ Real.log (Θ s / Θ t₀)) (Icc t₀ t₁) :=
  (h.cont_Theta.div_const (Θ t₀)).log
    (fun t ht ↦ (div_pos_of_neg_of_neg (h.neg t ht).1 h.Theta_init).ne')

/-- The log gain of `Theta` is at most `Γ (t - t₀)`. -/
theorem logGain_le {Θ Ω b : ℝ → ℝ} {a Γ w₀ t₀ t₁ : ℝ} (h : SteerFirst Θ Ω b a Γ w₀ t₀ t₁) :
    ∀ t ∈ Icc t₀ t₁, Real.log (Θ t / Θ t₀) ≤ Γ * (t - t₀) := by
  intro t ht
  have hderiv : ∀ s ∈ Ioo t₀ t₁,
      HasDerivAt (fun r ↦ Real.log (Θ r / Θ t₀) - Γ * (r - t₀)) (a * Ω s / Θ s - Γ * 1) s :=
    fun s hs ↦ (h.hasDerivAt_logGain hs).sub (((hasDerivAt_id s).sub_const t₀).const_mul Γ)
  have hanti : AntitoneOn (fun r ↦ Real.log (Θ r / Θ t₀) - Γ * (r - t₀)) (Icc t₀ t₁) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁)
    · exact h.continuousOn_logGain.sub
          (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    · rw [interior_Icc]
      exact fun s hs ↦ (hderiv s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hderiv s hs).deriv]
      have := h.w_le s (Ioo_subset_Icc_self hs)
      linarith
  have h0 := hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  simp only [sub_self, mul_zero, div_self h.Theta_init.ne, Real.log_one] at h0
  linarith

/-- The log gain of `Theta` is at least `log (1 + w₀ (t - t₀))`. -/
private theorem le_logGain {Θ Ω b : ℝ → ℝ} {a Γ w₀ t₀ t₁ : ℝ} (h : SteerFirst Θ Ω b a Γ w₀ t₀ t₁) :
    ∀ t ∈ Icc t₀ t₁, Real.log (1 + w₀ * (t - t₀)) ≤ Real.log (Θ t / Θ t₀) := by
  intro t ht
  have hw := h.slope_pos
  have hden : ∀ s ∈ Icc t₀ t₁, 0 < 1 + w₀ * (s - t₀) := by
    intro s hs
    have : 0 ≤ w₀ * (s - t₀) := mul_nonneg hw.le (by linarith [hs.1])
    linarith
  have hderiv : ∀ s ∈ Ioo t₀ t₁,
      HasDerivAt (fun r ↦ Real.log (Θ r / Θ t₀) - Real.log (1 + w₀ * (r - t₀)))
        (a * Ω s / Θ s - w₀ * 1 / (1 + w₀ * (s - t₀))) s :=
    fun s hs ↦ (h.hasDerivAt_logGain hs).sub
      ((((hasDerivAt_id s).sub_const t₀).const_mul w₀).const_add 1 |>.log
        (hden s (Ioo_subset_Icc_self hs)).ne')
  have hmono : MonotoneOn (fun r ↦ Real.log (Θ r / Θ t₀) - Real.log (1 + w₀ * (r - t₀)))
      (Icc t₀ t₁) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc t₀ t₁)
    · exact h.continuousOn_logGain.sub
        ((continuousOn_const.add (continuousOn_const.mul
          (continuousOn_id.sub continuousOn_const))).log
          (fun s hs ↦ (hden s hs).ne'))
    · rw [interior_Icc]
      exact fun s hs ↦ (hderiv s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hderiv s hs).deriv, mul_one]
      have := h.w_ge s (Ioo_subset_Icc_self hs)
      linarith
  have h0 := hmono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  simp only [sub_self, mul_zero, add_zero, div_self h.Theta_init.ne, Real.log_one] at h0
  linarith

/-- `Theta` does not increase: `Theta ≤ Theta (t₀)`. -/
theorem Theta_le {Θ Ω b : ℝ → ℝ} {a Γ w₀ t₀ t₁ : ℝ} (h : SteerFirst Θ Ω b a Γ w₀ t₀ t₁) :
    ∀ t ∈ Icc t₀ t₁, Θ t ≤ Θ t₀ := by
  intro t ht
  have hgain := h.le_logGain t ht
  have h1 : 0 ≤ Real.log (1 + w₀ * (t - t₀)) := by
    apply Real.log_nonneg
    have : 0 ≤ w₀ * (t - t₀) := mul_nonneg h.slope_pos.le (by linarith [ht.1])
    linarith
  have hratio : 0 < Θ t / Θ t₀ := div_pos_of_neg_of_neg (h.neg t ht).1 h.Theta_init
  have h2 : 1 ≤ Θ t / Θ t₀ := (Real.log_nonneg_iff hratio).1 (h1.trans hgain)
  have h3 := (le_div_iff_of_neg h.Theta_init).1 h2
  linarith

/-- `Γ Theta ≤ a Omega ≤ w₀ Theta / (1 + w₀ (t - t₀))`. -/
theorem Omega_bounds {Θ Ω b : ℝ → ℝ} {a Γ w₀ t₀ t₁ : ℝ} (h : SteerFirst Θ Ω b a Γ w₀ t₀ t₁) :
    ∀ t ∈ Icc t₀ t₁, Γ * Θ t ≤ a * Ω t ∧ a * Ω t ≤ w₀ / (1 + w₀ * (t - t₀)) * Θ t := by
  intro t ht
  have hΘ : Θ t < 0 := (h.neg t ht).1
  exact ⟨(div_le_iff_of_neg hΘ).1 (h.w_le t ht), (le_div_iff_of_neg hΘ).1 (h.w_ge t ht)⟩

/-- With `w₀ = Γ`, at one clock unit `w ∈ [Γ/2, Γ]` and the log gain lies in `[log 2, 1]`. -/
theorem at_unit_time {Θ Ω b : ℝ → ℝ} {a Γ w₀ t₀ t₁ : ℝ} (h : SteerFirst Θ Ω b a Γ w₀ t₀ t₁)
    (he : w₀ = Γ) {t : ℝ} (ht : t ∈ Icc t₀ t₁) (hτ : Γ * (t - t₀) = 1) :
    Γ / 2 ≤ a * Ω t / Θ t ∧ a * Ω t / Θ t ≤ Γ ∧
      Real.log 2 ≤ Real.log (Θ t / Θ t₀) ∧ Real.log (Θ t / Θ t₀) ≤ 1 := by
  have h1 := h.w_ge t ht
  have h2 := h.le_logGain t ht
  have h3 := h.logGain_le t ht
  rw [he, hτ, one_add_one_eq_two] at h1 h2
  rw [hτ] at h3
  exact ⟨h1, h.w_le t ht, h2, h3⟩
end SteerFirst

end Stage1SteerFirst
end StageAux
end Skeleton
end AffineCore
