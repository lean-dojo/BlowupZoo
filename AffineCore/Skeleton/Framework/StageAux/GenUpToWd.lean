/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Induction
import AffineCore.Skeleton.Statement.StageAnalysis.HypShape
import AffineCore.Skeleton.Framework.StageAnalysis.SchedFacets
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
import Mathlib.Topology.Sheaves.Init

/-!
# Helpers for Lemma S (d) across a stage

Small facts for the continuation of part (d): extending a property from `[a, T)` and `[T, T']` to
`[a, T')`, the clock law from `HypH` when the clock constants are those of the windows, and the
schedule bounds on the tilts and on the sum of the clock sizes.
-/

public section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GenUpToWd

open StageAnalysis

/-- A property on `[a, T)` and on `[T, T']` holds on `[a, T')`. -/
theorem d_forall_Ico_extend {p : ℝ → Prop} {a T T' : ℝ} (h1 : ∀ t ∈ Ico a T, p t)
    (h2 : ∀ t ∈ Icc T T', p t) : ∀ t ∈ Ico a T', p t := fun t ht ↦
  (lt_or_ge t T).elim (fun h ↦ h1 t ⟨ht.1, h⟩) (fun h ↦ h2 t ⟨h, ht.2.le⟩)

/-- From `HypH` at stage `j + 1` with clock constants `cSig` and `CSig`, the clock law at stage
`j`. -/
theorem d_clockLaw {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {C : HypConsts}
    {S : SkeletonReadout} {j : ℕ} (hH : HypH C P N1 k S (j + 1))
    (hclk : C.clockLo = W.cSig ∧ C.clockHi = W.CSig) : SchedClockLaw W P N1 S.sigma j := by
  refine ⟨hH.sigma_zero, fun i hi hij ↦ ⟨hH.sigma_pos i (by omega), ?_⟩⟩
  obtain ⟨h1, h2⟩ := hH.clock_all i hi (by omega)
  rw [hclk.1] at h1
  rw [hclk.2] at h2
  exact ⟨h1, h2⟩

/-- From the schedule facts and the clock law: the tilts of stages `2 ≤ i ≤ j + 1` lie in `[0, εs]`
and `Σ_{i < j} σ_i ≤ (1 + 2ε) σ_{j-1}`. -/
theorem d_sched {W : StageWindows} {P : DesignParams} {ε εs N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {j : ℕ} (hj : 1 ≤ j) (hεs0 : 0 ≤ εs) (hεs2 : εs ≤ 1 / 2) (hεsε : εs ≤ ε)
    (hschedF : ScheduleFacts W P εs N1 k S.sigma) (hclk : SchedClockLaw W P N1 S.sigma j) :
    (∀ i, 2 ≤ i → i ≤ j + 1 → 0 ≤ S.sTilt P N1 k i ∧ S.sTilt P N1 k i ≤ εs) ∧
      ∑ i ∈ Finset.Icc 1 (j - 1), S.sigma i ≤ (1 + 2 * ε) * S.sigma (j - 1) := by
  have hc : SchedClockLaw W P N1 S.sigma (j + 1 - 1) := by rw [Nat.add_sub_cancel]; exact hclk
  have hS3 := hschedF.S3 hc
  have hS1 := hschedF.S1 hc
  refine ⟨fun i hi hij ↦ ?_, ?_⟩
  · have e : tiltAlong P N1 k S.sigma i = S.sTilt P N1 k i := rfl
    rw [← e]
    exact ⟨(hS3.s_pos hi hij).le, hS3.s_le hi hij⟩
  · have hsum := hS1.sum_sigma (q := j - 1) (by omega)
    have hσ0 : ∀ p ∈ Finset.range (j - 1 + 1), 0 ≤ S.sigma p := fun p hp ↦
      zero_le_one.trans (hS1.one_le (by have := Finset.mem_range.mp hp; omega))
    have hsub : Finset.Icc 1 (j - 1) ⊆ Finset.range (j - 1 + 1) := fun i hi ↦ by grind
    have hle : ∑ i ∈ Finset.Icc 1 (j - 1), S.sigma i ≤ ∑ p ∈ Finset.range (j - 1 + 1), S.sigma p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ hσ0 p hp
    have hσq : 0 ≤ S.sigma (j - 1) := hσ0 _ (Finset.mem_range.mpr (by omega))
    have h1 : (1 - εs) * ∑ i ∈ Finset.Icc 1 (j - 1), S.sigma i ≤ S.sigma (j - 1) :=
      (mul_le_mul_of_nonneg_left hle (by linarith)).trans hsum
    have h2 : S.sigma (j - 1) ≤ (1 - εs) * ((1 + 2 * ε) * S.sigma (j - 1)) := by
      have : 1 ≤ (1 - εs) * (1 + 2 * ε) := by nlinarith
      nlinarith
    exact le_of_mul_le_mul_left (h1.trans h2) (by linarith)

end GenUpToWd
end StageAux
end Skeleton
end AffineCore
