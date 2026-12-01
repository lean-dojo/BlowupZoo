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
import AffineCore.Skeleton.Framework.StageSchema
import AffineCore.Skeleton.Framework.StageAux.CloseTimes
import AffineCore.Skeleton.Framework.StageAux.CloseCarry
import AffineCore.Skeleton.Framework.StageAux.ReadoutNumbering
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
# Which layers are planted before a time

Under `HypH` at stage `m` the planting times increase, so exactly the layers `n < m` are planted
before `tIn m` (`plantedBefore_tIn_iff_of_hypH`), and with the times of stage `m` ordered exactly
the layers `n ≤ m` are planted before `tB m`.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace UpToGlue

open StageAnalysis

/-- If `T ≤ tIn i` for some `1 ≤ i ≤ n`, the first `n` layers are not all planted before `T`. -/
private theorem not_plantedBefore_of_le {S : SkeletonReadout} {T : ℝ} {n i : ℕ} (hi : 1 ≤ i)
    (hin : i ≤ n) (hT : T ≤ S.tIn i) : ¬ PlantedBefore S T n :=
  fun h ↦ absurd (h i hi hin) (not_lt.mpr hT)

/-- Strictly increasing consecutive planting times are strictly increasing up to `M`. -/
theorem tIn_lt_tIn_of_chain {S : SkeletonReadout} {M : ℕ}
    (hch : ∀ n, 1 ≤ n → n < M → S.tIn n < S.tIn (n + 1)) :
    ∀ i j, 1 ≤ i → i < j → j ≤ M → S.tIn i < S.tIn j := by
  intro i j hi hij hjM
  induction j with
  | zero => exact absurd hij (Nat.not_lt_zero i)
  | succ n ih =>
    rcases Nat.lt_or_ge i n with h | h
    · exact (ih h (Nat.le_of_succ_le hjM)).trans (hch n (by omega) (by omega))
    · have : i = n := by omega
      subst this
      exact hch i hi (by omega)

/-- With increasing planting times up to `M`, the first `n` layers are planted before `tIn m`
exactly when `n < m`. -/
private theorem plantedBefore_tIn_iff {S : SkeletonReadout} {M m : ℕ} (hm : 1 ≤ m) (hmM : m ≤ M)
    (hch : ∀ n, 1 ≤ n → n < M → S.tIn n < S.tIn (n + 1)) {n : ℕ} :
    PlantedBefore S (S.tIn m) n ↔ n < m := by
  constructor
  · intro h
    by_contra hmn
    exact not_plantedBefore_of_le hm (not_lt.mp hmn) le_rfl h
  · intro hnm i hi hin
    exact tIn_lt_tIn_of_chain hch i m hi (by omega) hmM

/-- Under `HypH` at `m`, the first `n` layers are planted before `tIn m` exactly when `n < m`. -/
theorem plantedBefore_tIn_iff_of_hypH {C : HypConsts} {P : DesignParams} {N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} (H : HypH C P N1 k S m) {n : ℕ} :
    PlantedBefore S (S.tIn m) n ↔ n < m :=
  plantedBefore_tIn_iff (M := m) (by have := H.two_le; omega) le_rfl
    (fun j hj hjm ↦ CloseCarry.tIn_lt_succ H j hj hjm)

/-- Under `HypH` at `m` with the times of stage `m` ordered, the first `n` layers are planted before
`tB m` exactly when `n ≤ m`. -/
theorem plantedBefore_tB_iff_of_hypH {C : HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} (H : HypH C P N1 k S m)
    (hnew : S.tIn m < S.tA m ∧ S.tA m < S.tOne m ∧ S.tOne m < S.tB m ∧ S.tB m = S.tIn (m + 1))
    {n : ℕ} : PlantedBefore S (S.tB m) n ↔ n ≤ m := by
  have hch : ∀ j, 1 ≤ j → j < m + 1 → S.tIn j < S.tIn (j + 1) := by
    intro j hj hjm
    obtain ⟨h1, h2, h3, h4⟩ := CloseTimes.times_succ H hnew j hj hjm
    rw [← h4]
    exact h1.trans (h2.trans h3)
  rw [hnew.2.2.2, plantedBefore_tIn_iff (M := m + 1) (by omega) le_rfl hch]
  exact Nat.lt_succ_iff

/-- Under the same hypotheses, layers planted before `tB m` are planted before `tIn m` or
`n = m`. -/
theorem plantedBefore_tB_cases {C : HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} (H : HypH C P N1 k S m)
    (hnew : S.tIn m < S.tA m ∧ S.tA m < S.tOne m ∧ S.tOne m < S.tB m ∧ S.tB m = S.tIn (m + 1))
    {n : ℕ} (h : PlantedBefore S (S.tB m) n) : PlantedBefore S (S.tIn m) n ∨ n = m := by
  rcases Nat.lt_or_ge n m with hnm | hnm
  · exact Or.inl ((plantedBefore_tIn_iff_of_hypH H).mpr hnm)
  · exact Or.inr (le_antisymm ((plantedBefore_tB_iff_of_hypH H hnew).mp h) hnm)

end UpToGlue
end StageAux
end Skeleton
end AffineCore
