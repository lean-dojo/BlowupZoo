/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Hypothesis
import AffineCore.Skeleton.Framework.StageAnalysis.SchedFacets
import AffineCore.Skeleton.Framework.StageAux.Bridge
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
# Schedule facts from `HypH`

From the induction hypothesis `HypH` with the constants chosen from the letters: the clock law at
stage `m - 1` (`clockLaw_of_hypH`) and `sin s_i ≤ εs` for the tilts of stages `2 ≤ i ≤ m`
(`sin_sTilt_le`).
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GenSchedGlue

/-- `HypH` at stage `m` gives the clock law at stage `m - 1`. -/
theorem clockLaw_of_hypH (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams)
    (εs N1 : ℝ) (k : ℕ → ℕ) {m : ℕ}
    (hH : StageAnalysis.HypH (StageAnalysis.HypConsts.ofLetters W L P εs) P N1 k
        (Protocol.readout W P N1 k) m) :
    SchedClockLaw W P N1 (Protocol.readout W P N1 k).sigma (m - 1) := by
  refine ⟨Bridge.readout_sigma_zero W P N1 k, fun j hj hjm ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hH.clock_all j hj hjm
  exact ⟨hH.sigma_pos j (by omega), h1, h2⟩

/-- The readout tilt `sTilt` is `tiltAlong` of the schedule. -/
theorem sTilt_eq_tiltAlong (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (j : ℕ) :
    (Protocol.readout W P N1 k).sTilt P N1 k j =
      tiltAlong P N1 k (Protocol.readout W P N1 k).sigma j := by rfl

/-- `HypH` at stage `m` and the schedule facts give `sin s_i ≤ εs` for `2 ≤ i ≤ m`. -/
theorem sin_sTilt_le (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams)
    (εs N1 : ℝ) (k : ℕ → ℕ) {m : ℕ}
    (hH : StageAnalysis.HypH (StageAnalysis.HypConsts.ofLetters W L P εs) P N1 k
        (Protocol.readout W P N1 k) m)
    (hSF : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma) :
    ∀ i : ℕ, 2 ≤ i → i ≤ m → Real.sin ((Protocol.readout W P N1 k).sTilt P N1 k i) ≤ εs := by
  intro i hi him
  have hS3 := hSF.S3 (clockLaw_of_hypH W L P εs N1 k hH)
  have hpos := hS3.s_pos hi him
  have hle := hS3.s_le hi him
  rw [sTilt_eq_tiltAlong]
  exact (Real.sin_le hpos.le).trans hle

end GenSchedGlue
end StageAux
end Skeleton
end AffineCore
