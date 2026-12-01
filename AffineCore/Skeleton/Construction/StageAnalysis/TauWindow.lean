/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Windows
public import AffineCore.Framework.ODE.HittingWindow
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Growth time windows in relative form

We restate the hitting window of `AffineCore.Framework.ODE.HittingWindow` in the relative form Lemma
S uses. If `log P` grows at a rate within `(1 ± δ) Γ` and has to climb `L ≥ 2`, the growth time
`t_a - t_in` lies within relative `2 δ` of `L / Γ` and is at least `1 / Γ` (`hitTime_relTol`).
`gexp_hitTau_of_rate` is the same with `δ = K_g εs`, for the growth expansion of the stage skeleton.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace StageAnalysis

open AffineCore.ODE
namespace TauWindow

/-- An interval `[L / ((1 + δ) Γ), L / ((1 - δ) Γ)]` with `δ ≤ 1/2` lies within relative `2 δ` of
`L / Γ`. -/
private theorem memScaled_relTol_of_window {τ L Γ δ : ℝ} (hΓ : 0 < Γ) (hL : 0 ≤ L) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 2) (hτ : τ ∈ Icc (L / ((1 + δ) * Γ)) (L / ((1 - δ) * Γ))) :
    (Window.relTol (2 * δ)).MemScaled (L / Γ) τ := by
  have h1 : 0 < 1 + δ := by linarith
  have h2 : 0 < 1 - δ := by linarith
  have hLΓ : 0 ≤ L / Γ := div_nonneg hL hΓ.le
  constructor
  · change (1 - 2 * δ) * (L / Γ) ≤ τ
    have hlow : L / ((1 + δ) * Γ) = (1 + δ)⁻¹ * (L / Γ) := by
      field_simp
    have hinv : 1 - 2 * δ ≤ (1 + δ)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ h1]
      nlinarith
    calc (1 - 2 * δ) * (L / Γ) ≤ (1 + δ)⁻¹ * (L / Γ) := mul_le_mul_of_nonneg_right hinv hLΓ
      _ = L / ((1 + δ) * Γ) := hlow.symm
      _ ≤ τ := hτ.1
  · change τ ≤ (1 + 2 * δ) * (L / Γ)
    have hup : L / ((1 - δ) * Γ) = (1 - δ)⁻¹ * (L / Γ) := by
      field_simp
    have hinv : (1 - δ)⁻¹ ≤ 1 + 2 * δ := by
      rw [inv_le_iff_one_le_mul₀ h2]
      nlinarith
    calc τ ≤ L / ((1 - δ) * Γ) := hτ.2
      _ = (1 - δ)⁻¹ * (L / Γ) := hup
      _ ≤ (1 + 2 * δ) * (L / Γ) := mul_le_mul_of_nonneg_right hinv hLΓ

/-- With `L ≥ 2` and `δ ≤ 1`, any `τ ≥ L / ((1 + δ) Γ)` is at least `1 / Γ`. -/
private theorem inv_Gam_le_of_window {τ L Γ δ : ℝ} (hΓ : 0 < Γ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1)
    (hL : 2 ≤ L) (hτ : L / ((1 + δ) * Γ) ≤ τ) : Γ⁻¹ ≤ τ := by
  refine le_trans ?_ hτ
  rw [inv_eq_one_div, div_le_div_iff₀ hΓ (by positivity)]
  nlinarith

/-- Hitting time in relative form: if `log P` has rate within `(1 ± δ) Γ`, `δ ≤ 1/2`, the climb
`log (c / P a) = L ≥ 2` fits in `[a, b]`, then `P` reaches `c` at a hitting time in `(a, b]`, the
growth time is within relative `2 δ` of `L / Γ` and at least `1 / Γ`, and `P` is strictly
increasing. -/
private theorem hitTime_relTol (P : ℝ → ℝ) (a b c Γ δ L : ℝ) (hΓ : 0 < Γ) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 2) (hc : 0 < c) (hP : ContinuousOn P (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < P t)
    (hlog : ∀ t ∈ Ioo a b, ∃ d, HasDerivAt (fun s ↦ Real.log (P s)) d t ∧
      (1 - δ) * Γ ≤ d ∧ d ≤ (1 + δ) * Γ)
    (hL : Real.log (c / P a) = L) (hL2 : 2 ≤ L) (hfit : a + L / ((1 - δ) * Γ) ≤ b) :
    c ≤ P b ∧ hitTime P c a b ∈ Ioc a b ∧ P (hitTime P c a b) = c ∧
      (Window.relTol (2 * δ)).MemScaled (L / Γ) (hitTime P c a b - a) ∧
      a + Γ⁻¹ ≤ hitTime P c a b ∧ StrictMonoOn P (Icc a b) := by
  have hα : 0 < 1 - δ := by linarith
  obtain ⟨hreach, hT, heq, hwin, hmono⟩ :=
    hitTime_window_of_fit P a b c (1 - δ) (1 + δ) Γ L hα hΓ hc hP hpos hlog hL (by linarith) hfit
  refine ⟨hreach, hT, heq, memScaled_relTol_of_window hΓ (by linarith) hδ0 hδ hwin, ?_, hmono⟩
  have := inv_Gam_le_of_window hΓ hδ0 (by linarith) hL2 hwin.1
  linarith

/-- The growth-expansion form of `hitTime_relTol`, with `δ = K_g εs ≤ 1/2`: the growth time lies
between `(1 - 2 K_g εs) L / Γ` and `(1 + 2 K_g εs) L / Γ`. -/
theorem gexp_hitTau_of_rate (P : ℝ → ℝ) (a b c Γ Kg εs L : ℝ) (hΓ : 0 < Γ) (hK0 : 0 ≤ Kg * εs)
    (hK : Kg * εs ≤ 1 / 2) (hc : 0 < c) (hP : ContinuousOn P (Icc a b))
    (hpos : ∀ t ∈ Icc a b, 0 < P t)
    (hrate : ∀ t ∈ Ioo a b, ∃ r, HasDerivAt (fun s ↦ Real.log (P s)) r t ∧
      (1 - Kg * εs) * Γ ≤ r ∧ r ≤ (1 + Kg * εs) * Γ)
    (hL : Real.log (c / P a) = L) (hL2 : 2 ≤ L) (hfit : a + L / ((1 - Kg * εs) * Γ) ≤ b) :
    c ≤ P b ∧ hitTime P c a b ∈ Ioc a b ∧ P (hitTime P c a b) = c ∧
      ((1 - 2 * Kg * εs) * (L / Γ) ≤ hitTime P c a b - a ∧
        hitTime P c a b - a ≤ (1 + 2 * Kg * εs) * (L / Γ)) ∧
      Γ⁻¹ ≤ hitTime P c a b - a ∧ StrictMonoOn P (Icc a b) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    hitTime_relTol P a b c Γ (Kg * εs) L hΓ hK0 hK hc hP hpos hrate hL hL2 hfit
  refine ⟨h1, h2, h3, ?_, by linarith, h6⟩
  simp only [Window.MemScaled, Window.relTol] at h4
  rw [show 2 * Kg * εs = 2 * (Kg * εs) by ring]
  exact h4

end TauWindow
end StageAnalysis
end AffineCore
