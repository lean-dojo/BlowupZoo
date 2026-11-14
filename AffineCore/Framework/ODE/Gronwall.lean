/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Layer.Propagator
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
# Scalar Grönwall inequalities

A differential inequality `f' ≤ k f` on `(a, b)`, with `f` continuous on `[a, b]` and a continuous
rate `k`, gives `f b ≤ exp(∫_a^b k) f a` (`scalar_gronwall`): `exp(-∫_a^t k) f t` is antitone. The
reverse inequality `k f ≤ f'` gives `exp(∫_a^b k) f a ≤ f b` (`scalar_gronwall_lower`), by applying
the first to `-f`. No sign of `f` is needed, and the derivative is only asked for inside the
interval. For a constant rate and right derivatives on `[a, b)`, Mathlib's
`le_gronwallBound_of_liminf_deriv_right_le` is the same bound.
-/

public section

noncomputable section

open Real Set MeasureTheory intervalIntegral

namespace AffineCore
namespace ODE

/-- Scalar Grönwall: `f' ≤ k f` on `(a, b)` gives `f b ≤ exp(∫ k) f a`. -/
theorem scalar_gronwall {f f' k : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfc : ContinuousOn f (Icc a b)) (hf : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hk : ContinuousOn k (Icc a b)) (hle : ∀ t ∈ Ioo a b, f' t ≤ k t * f t) :
    f b ≤ Real.exp (∫ u in a..b, k u) * f a := by
  set Λ : ℝ → ℝ := fun t ↦ ∫ u in a..t, k u with hΛ
  have hΛd : ∀ t ∈ Icc a b, HasDerivWithinAt Λ (k t) (Icc a b) t :=
    BoussinesqBlowup.Layer.linProp_gronwall_prim_aux hk ⟨le_rfl, hab⟩
  have hΛc : ContinuousOn Λ (Icc a b) := fun t ht ↦ (hΛd t ht).continuousWithinAt
  set g : ℝ → ℝ := fun t ↦ Real.exp (-Λ t) * f t with hg
  have hgc : ContinuousOn g (Icc a b) :=
    (Real.continuous_exp.comp_continuousOn hΛc.neg).mul hfc
  have hgd : ∀ t ∈ Ioo a b,
      HasDerivAt g (Real.exp (-Λ t) * -k t * f t + Real.exp (-Λ t) * f' t) t := by
    intro t ht
    have h1 : HasDerivAt Λ (k t) t :=
      (hΛd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    exact h1.neg.exp.mul (hf t ht)
  have hanti : AntitoneOn g (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hgc
    · rw [interior_Icc]
      exact fun t ht ↦ (hgd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hgd t ht).deriv]
      have h1 := hle t ht
      have h2 := Real.exp_pos (-Λ t)
      nlinarith
  have hmono := hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hΛa : Λ a = 0 := by simp [hΛ]
  have key : Real.exp (-Λ b) * f b ≤ f a := by
    simpa only [hg, hΛa, neg_zero, Real.exp_zero, one_mul] using hmono
  have hfin : f b ≤ Real.exp (Λ b) * f a :=
    calc f b = Real.exp (Λ b) * (Real.exp (-Λ b) * f b) := by cas
      _ ≤ Real.exp (Λ b) * f a := mul_le_mul_of_nonneg_left key (Real.exp_pos _).le
  simpa only [hΛ] using hfin

/-- Scalar Grönwall from below: `k f ≤ f'` on `(a, b)` gives `exp(∫ k) f a ≤ f b`. -/
theorem scalar_gronwall_lower {f f' k : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfc : ContinuousOn f (Icc a b)) (hf : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hk : ContinuousOn k (Icc a b)) (hge : ∀ t ∈ Ioo a b, k t * f t ≤ f' t) :
    Real.exp (∫ u in a..b, k u) * f a ≤ f b := by
  have h := scalar_gronwall (f := fun t ↦ -f t) (f' := fun t ↦ -f' t) (k := k) hab hfc.neg
    (fun t ht ↦ (hf t ht).neg) hk (fun t ht ↦ by have := hge t ht; linarith)
  rw [mul_neg] at h
  linarith

end ODE
end AffineCore
