/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Along
import AffineCore.Framework.ODE.Comparison

import AffineCore.Skeleton.Framework.StageAux.TopPairSign
public import AffineCore.Skeleton.Framework.StageAux.HitsGrowth
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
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
# The slope band during growth

During growth the slope of a layer stays within `1 ± μ` of its growing-mode slope `ustar` once it
starts there, given the step G hypotheses (`band_of_stepG`). Where `Pamp ≥ S0` the slope ratio is
the slope over `us0` (`slopeRatio_eq_of_le`), so it stays in
`[(1 - μ) usLo / us0, (1 + μ) usHi / us0]` (`slopeRatio_window`).
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace SlopeSurrogate

open TopPairSign HitsGrowth SlopeRatio

/-- Under the step G hypotheses with `bcoef ≥ 0`, a slope that starts within `1 ± μ` of `ustar`
stays there. -/
theorem band_of_stepG {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {uc : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P uc) U a b x) (i : Fin m)
    {μ aLo aHi usLo usHi : ℝ} {ell : ℝ → ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (husLo : 0 < usLo)
    (G : StepGReadings eta P x i a b μ aLo aHi usLo usHi ell) (haLo : 0 < aLo)
    (hΘ : ∀ t ∈ Icc a b, (x t).Theta i ≠ 0)
    (hbc : ∀ t ∈ Ioo a b, 0 ≤ Readings.bcoef P (x t) i)
    (h0 : Readings.slope (x a) i / Readings.ustar eta P a (x a) i ∈ Icc (1 - μ) (1 + μ)) :
    ∀ t ∈ Icc a b, (1 - μ) * Readings.ustar eta P t (x t) i ≤ Readings.slope (x t) i ∧
      Readings.slope (x t) i ≤ (1 + μ) * Readings.ustar eta P t (x t) i := by
  have hac : ∀ t ∈ Ioo a b, 0 < Readings.acoef eta P t (x t) i :=
    fun t ht ↦ haLo.trans_le (G.acoef_lo t ht)
  have hpos : ∀ t ∈ Icc a b, 0 < Readings.ustar eta P t (x t) i :=
    fun t ht ↦ husLo.trans_le (G.ustar_lo t ht)
  have huc' : ContinuousOn (fun t ↦ Readings.slope (x t) i) (Icc a b) := by
    unfold Readings.slope
    exact ((StageState.continuous_Omega _).comp_continuousOn hx.cont).div
      ((StageState.continuous_Theta _).comp_continuousOn hx.cont) hΘ
  have hu : ∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ Readings.slope (x s) i)
      (Readings.bcoef P (x t) i - Readings.acoef eta P t (x t) i * Readings.slope (x t) i ^ 2) t :=
    fun t ht ↦ Along.hasDerivAt_slope hx ht i (hΘ t (Ioo_subset_Icc_self ht))
  have hrel : ∀ t ∈ Ioo a b, Readings.acoef eta P t (x t) i * Readings.ustar eta P t (x t) i ^ 2 =
      Readings.bcoef P (x t) i := by
    intro t ht
    unfold Readings.ustar
    rw [Real.sq_sqrt (div_nonneg (hbc t ht) (hac t ht).le)]
    field_simp [(hac t ht).ne']
  intro t ht
  have h := ODE.riccati_tracking hμ0 hμ1 huc' G.ustar_cont hu G.ustar_deriv hpos hac hrel
      G.ell_le h0 t ht
  have hp := hpos t ht
  rw [mem_Icc, le_div_iff₀ hp, div_le_iff₀ hp] at h
  exact h

/-- Where `Theta i ≤ -S0/2`, the slope ratio is `slope / us0`. -/
theorem slopeRatio_eq_of_le {m : ℕ} {us0 S0 : ℝ} (i : Fin m) {x : StageState m}
    (hΘ : x.Theta i ≤ -(S0 / 2)) :
    slopeRatio us0 S0 i x = Readings.slope x i / us0 := by
  unfold Readings.slope
  exact SlopeRatio.slopeRatio_eq_div hΘ

/-- Under the step G hypotheses with `Pamp ≥ S0`, the slope ratio stays in
`[(1 - μ) usLo / us0, (1 + μ) usHi / us0]`. -/
theorem slopeRatio_window {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {uc : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P uc) U a b x) (i : Fin m)
    {μ aLo aHi usLo usHi us0 S0 : ℝ} {ell : ℝ → ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (husLo : 0 < usLo)
    (hus0 : 0 < us0) (hS0 : 0 < S0)
    (G : StepGReadings eta P x i a b μ aLo aHi usLo usHi ell) (haLo : 0 < aLo)
    (hbc : ∀ t ∈ Ioo a b, 0 ≤ Readings.bcoef P (x t) i)
    (hΘ0 : (x a).Theta i < 0) (hΩ0 : (x a).Omega i < 0)
    (h0 : Readings.slope (x a) i / Readings.ustar eta P a (x a) i ∈ Icc (1 - μ) (1 + μ))
    (hP : ∀ t ∈ Icc a b, S0 ≤ Readings.Pamp (x t) i) :
    ∀ t ∈ Icc a b, (1 - μ) * usLo / us0 ≤ slopeRatio us0 S0 i (x t) ∧
      slopeRatio us0 S0 i (x t) ≤ (1 + μ) * usHi / us0 := by
  have hac : ∀ t ∈ Ioo a b, 0 < Readings.acoef eta P t (x t) i :=
    fun t ht ↦ haLo.trans_le (G.acoef_lo t ht)
  have hsg := pair_neg_of_solvesOn hx i hac hbc hΘ0 hΩ0
  have hband := band_of_stepG hx i hμ0 hμ1 husLo G haLo (fun t ht ↦ (hsg t ht).1.ne) hbc h0
  intro t ht
  have hΘ : (x t).Theta i ≤ -(S0 / 2) := by
    have := hP t ht
    unfold Readings.Pamp at this
    linarith
  rw [slopeRatio_eq_of_le i hΘ]
  obtain ⟨ hlo, hhi ⟩ := hband t ht
  have h1 : (1 - μ) * usLo ≤ Readings.slope (x t) i :=
    (mul_le_mul_of_nonneg_left (G.ustar_lo t ht) (by linarith)).trans hlo
  have h2 : Readings.slope (x t) i ≤ (1 + μ) * usHi :=
    hhi.trans (mul_le_mul_of_nonneg_left (G.ustar_hi t ht) (by linarith))
  exact ⟨div_le_div_of_nonneg_right h1 hus0.le, div_le_div_of_nonneg_right h2 hus0.le⟩

end SlopeSurrogate
end StageAux
end Skeleton
end AffineCore
