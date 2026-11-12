/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Protocol.Instance
public import AffineCore.Skeleton.Framework.Regularity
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
import Mathlib.Topology.Sheaves.Init

/-!
# Facts about the protocol instance

Basic facts about `protocolData`, the protocol built from a design: its thresholds
`thresholdsOfRecord` are nonnegative, its steer profiles are `(eta, eta2)` of the design, and for an
admissible design these profiles have the properties `Regularity.ProfileFacts` that the smoothness
of the stage field needs.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Protocol

/-- The thresholds of the protocol instance are nonnegative. -/
theorem thresholdsOfRecord_nonneg : thresholdsOfRecord.Nonneg :=
  ⟨by norm_num [thresholdsOfRecord], by norm_num [thresholdsOfRecord],
    by norm_num [thresholdsOfRecord]⟩

/-- A function whose support lies in `(0, 1)` vanishes on `(-∞, δ]` for some `δ > 0`. -/
private theorem exists_left_vanish {g : ℝ → ℝ} (hsupp : tsupport g ⊆ Ioo 0 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : ℝ, y ≤ δ → g y = 0 := by
  have hclosed : IsClosed (tsupport g) := isClosed_tsupport g
  have h0 : (0 : ℝ) ∉ tsupport g := fun h ↦ absurd (hsupp h).1 (lt_irrefl 0)
  have hopen : IsOpen (tsupport g)ᶜ := hclosed.isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0 h0
  refine ⟨ε / 2, by positivity, fun y hy ↦ ?_⟩
  apply image_eq_zero_of_notMem_tsupport
  by_cases hy0 : y ≤ 0
  · exact fun h ↦ absurd (hsupp h).1 (not_lt.2 hy0)
  · push Not at hy0
    have : y ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy0]
      linarith
    exact hball this

/-- For an admissible design, the steer profiles `eta` and `eta2` are smooth, `eta` vanishes on
`(-∞, 0]` and `eta2` vanishes near and left of `0`. -/
theorem profileFacts_of_admissible {P : DesignParams} (hP : P.Admissible) :
    Regularity.ProfileFacts (⟨P.eta, P.eta2⟩ : SteerProfiles) :=
  { eta_smooth := hP.eta_smooth
    eta2_smooth := hP.eta2_smooth
    eta_left := hP.eta_zero
    eta2_left := exists_left_vanish hP.eta2_support }

/-- The steer profiles of `protocolData` are `(P.eta, P.eta2)`. -/
theorem protocolData_pr (CS : ℝ) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (protocolData CS P N1 k).pr = ⟨P.eta, P.eta2⟩ := by rfl

/-- The thresholds of `protocolData` are `thresholdsOfRecord`. -/
theorem protocolData_th (CS : ℝ) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (protocolData CS P N1 k).th = thresholdsOfRecord := by rfl

end Protocol
end AffineCore
