/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.TopPairSign

public import AffineCore.Skeleton.Framework.StageAux.SlopeSurrogate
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
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# The slope box of growth

Along a solution of a stage field during growth, step G keeps the slope of a layer within `1 ± μ` of
the growing-mode slope `ustar` (`slope_band_of_stepG`). Given bounds on `ustar` relative to its
initial value, this puts the slope ratio `slopeRatio` in the box `[rLo, rHi]`.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace RecoverGSlope

open TopPairSign HitsGrowth SlopeSurrogate SlopeRatio

/-- With the slope within `1 ± μ` of `ustar` and `ustar` in `[usLo, usHi]`, the slope ratio lies in
`[rLo, rHi]` when `rLo ≤ (1 - μ) usLo / us0` and `(1 + μ) usHi / us0 ≤ rHi`. -/
private theorem slopeRatio_mem_of_stepG {m : ℕ} {eta : ℝ → ℝ} {P : Planting m}
    {uc : ℝ → StageState m → ℝ} {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P uc) U a b x) (i : Fin m)
    {μ aLo aHi usLo usHi us0 S0 rLo rHi : ℝ} {ell : ℝ → ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (husLo : 0 < usLo)
    (hus0 : 0 < us0) (hS0 : 0 < S0)
    (G : SlopeReadings eta P x i a b μ aLo aHi usLo usHi ell) (haLo : 0 < aLo)
    (hbc : ∀ t ∈ Ioo a b, 0 ≤ Readings.bcoef P (x t) i)
    (hΘa : (x a).Theta i = -S0) (hua : Readings.slope (x a) i = us0)
    (husa : Readings.ustar eta P a (x a) i = us0)
    (hrLo : rLo ≤ (1 - μ) * usLo / us0) (hrHi : (1 + μ) * usHi / us0 ≤ rHi) :
    ∀ t ∈ Icc a b, rLo ≤ slopeRatio us0 S0 i (x t) ∧ slopeRatio us0 S0 i (x t) ≤ rHi := by
  have hΘ0 : (x a).Theta i < 0 := by rw [hΘa]; linarith
  have hΩ0 : (x a).Omega i < 0 := Omega_neg_of_slope_pos (x a) i hΘ0 (by rw [hua]; exact hus0)
  have h0 : Readings.slope (x a) i / Readings.ustar eta P a (x a) i ∈ Icc (1 - μ) (1 + μ) := by
    rw [hua, husa, div_self hus0.ne']
    constructor <;> linarith
  have hac : ∀ t ∈ Ioo a b, 0 < Readings.acoef eta P t (x t) i :=
    fun t ht ↦ haLo.trans_le (G.acoef_lo t ht)
  have hmono := Pamp_monotoneOn hx i hac hbc hΘ0 hΩ0
  have hPa : Readings.Pamp (x a) i = S0 := by unfold Readings.Pamp; rw [hΘa, neg_neg]
  have hP : ∀ t ∈ Icc a b, S0 ≤ Readings.Pamp (x t) i :=
    fun t ht ↦ hPa ▸ hmono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  have hwin := slopeRatio_window hx i hμ0 hμ1 husLo hus0 hS0 G haLo hbc hΘ0 hΩ0 h0 hP
  intro t ht
  exact ⟨hrLo.trans (hwin t ht).1, (hwin t ht).2.trans hrHi⟩

/-- The same with `ustar` within `1 ± δ` of its initial value: the slope ratio lies in `[rLo, rHi]`
when `rLo ≤ (1 - μ)(1 - δ)` and `(1 + μ)(1 + δ) ≤ rHi`. -/
theorem slopeRatio_box_of_stepG {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {uc : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P uc) U a b x) (i : Fin m)
    {μ δ aLo aHi us0 S0 rLo rHi : ℝ} {ell : ℝ → ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hδ : δ < 1)
    (hus0 : 0 < us0) (hS0 : 0 < S0)
    (G : SlopeReadings eta P x i a b μ aLo aHi ((1 - δ) * us0) ((1 + δ) * us0) ell) (haLo : 0 < aLo)
    (hbc : ∀ t ∈ Ioo a b, 0 ≤ Readings.bcoef P (x t) i)
    (hΘa : (x a).Theta i = -S0) (hua : Readings.slope (x a) i = us0)
    (husa : Readings.ustar eta P a (x a) i = us0)
    (hrLo : rLo ≤ (1 - μ) * (1 - δ)) (hrHi : (1 + μ) * (1 + δ) ≤ rHi) :
    ∀ t ∈ Icc a b, rLo ≤ slopeRatio us0 S0 i (x t) ∧ slopeRatio us0 S0 i (x t) ≤ rHi := by
  have husLo : 0 < (1 - δ) * us0 := mul_pos (by linarith) hus0
  refine slopeRatio_mem_of_stepG hx i hμ0 hμ1 husLo hus0 hS0 G haLo hbc hΘa hua husa ?_ ?_
  · rw [show (1 - μ) * ((1 - δ) * us0) / us0 = (1 - μ) * (1 - δ) by field_simp]; exact hrLo
  · rw [show (1 + μ) * ((1 + δ) * us0) / us0 = (1 + μ) * (1 + δ) by field_simp]; exact hrHi

/-- Under the hypotheses of step G, a layer that starts on its growing mode keeps its slope within
`1 ± μ` of `ustar`. -/
theorem slope_band_of_stepG {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {uc : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P uc) U a b x) (i : Fin m)
    {μ aLo aHi usLo usHi us0 S0 : ℝ} {ell : ℝ → ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (husLo : 0 < usLo)
    (hus0 : 0 < us0) (hS0 : 0 < S0)
    (G : SlopeReadings eta P x i a b μ aLo aHi usLo usHi ell) (haLo : 0 < aLo)
    (hbc : ∀ t ∈ Ioo a b, 0 ≤ Readings.bcoef P (x t) i)
    (hΘa : (x a).Theta i = -S0) (hua : Readings.slope (x a) i = us0)
    (husa : Readings.ustar eta P a (x a) i = us0) :
    ∀ t ∈ Icc a b, (1 - μ) * Readings.ustar eta P t (x t) i ≤ Readings.slope (x t) i ∧
      Readings.slope (x t) i ≤ (1 + μ) * Readings.ustar eta P t (x t) i := by
  have hΘ0 : (x a).Theta i < 0 := by rw [hΘa]; linarith
  have hΩ0 : (x a).Omega i < 0 := Omega_neg_of_slope_pos (x a) i hΘ0 (by rw [hua]; exact hus0)
  have h0 : Readings.slope (x a) i / Readings.ustar eta P a (x a) i ∈ Icc (1 - μ) (1 + μ) := by
    rw [hua, husa, div_self hus0.ne']
    constructor <;> linarith
  have hac : ∀ t ∈ Ioo a b, 0 < Readings.acoef eta P t (x t) i :=
    fun t ht ↦ haLo.trans_le (G.acoef_lo t ht)
  have hsg := pair_neg_of_solvesOn hx i hac hbc hΘ0 hΩ0
  exact band_of_stepG hx i hμ0 hμ1 husLo G haLo (fun t ht ↦ (hsg t ht).1.ne) hbc h0

end RecoverGSlope
end StageAux
end Skeleton
end AffineCore
