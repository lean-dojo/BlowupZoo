/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Closure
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
# The extra clauses of `hypH` at the next stage

`hypH_extra_succ` passes the extra clauses `StageAnalysis.HypHExtra` of the induction hypothesis
(increments of `Ω` and `ρ` since landing, `log Pamp` drift and the tail mass of the coefficients)
from stage `m` to stage `m + 1`, using the hold steps `HoldOlderLayers` and `HoldTails`.
-/

public section

noncomputable section

open Set MeasureTheory

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace CloseExtra

open StageAnalysis

/-- From `HypHExtra` at stage `m`, the hold steps `HoldOlderLayers` and `HoldTails`, and the times
of the window, `HypHExtra` holds at stage `m + 1`. -/
theorem hypH_extra_succ {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} (hε : 0 ≤ ε) (hσ : 0 ≤ S.sigma (m - 1))
    (htBprev : S.tB (m - 1) = S.tIn m) (htB : S.tB m = S.tIn (m + 1)) (hwin : S.tIn m ≤ S.tB m)
    (hOld : HypHExtra L P ε N1 k S m) (hII : HoldOlderLayers W L P ε εs N1 k S m)
    (hVII : HoldTails L P N1 k S m) : HypHExtra L P ε N1 k S (m + 1) := by
  have htb_mem : S.tB m ∈ S.Wwin m := ⟨hwin, le_rfl⟩
  obtain ⟨hIIa, hIIb, -, -⟩ := hII
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj hjm
    rw [← htB]
    rcases Nat.lt_or_ge j (m - 1) with hlt | hge
    · exact ((hIIa j hj (by omega)).2.2 (S.tB m) htb_mem).2.2
    · have hjeq : j + 1 = m := by omega
      rw [hjeq, sub_self]
      have : j = m - 1 := by omega
      subst this
      exact mul_nonneg hε hσ
  · intro j hj hjm
    rw [← htB]
    exact ((hIIb j hj (by omega)).2 (S.tB m) htb_mem).2.2.1
  · intro j hj hjm t ht
    rcases le_or_gt (S.tIn m) t with hnew | hold
    · have htW : t ∈ S.Wwin m := ⟨hnew, by rw [htB]; exact ht.2⟩
      exact ((hIIb j hj (by omega)).2 t htW).2.2.2.2.2.2.2.1
    · rcases Nat.lt_or_ge j (m - 1) with hlt | hge
      · exact hOld.logP_eps j hj (by omega) t ⟨ht.1, hold.le⟩
      · have : j = m - 1 := by omega
        subst this
        exact absurd (ht.1.trans_lt hold) (by rw [htBprev]; exact lt_irrefl _)
  · intro j hj hjm
    rw [← htB]
    obtain ⟨hint, -, -, hcum⟩ := hVII j hj (by omega)
    exact ⟨hint, hcum⟩

end CloseExtra
end StageAux
end Skeleton
end AffineCore
