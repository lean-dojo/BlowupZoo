/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Statement.TimeRegularity.OrderZero
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Ring.Star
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Order zero size Z1: the angle gaps

On the window of stage `l`, each angle gap `ϑ_q` with `2 ≤ q ≤ l` lies between `c_ϑ s_q` and
`C_ϑ s_q` (`SizesZ1Closed.proof`). The bound comes from Lemma S (e) on the window of layer `q`,
which contains the later windows.
-/

public section

noncomputable section
open Set
open AffineCore.StageAnalysis

namespace AffineCore

namespace TimeRegularity

namespace SizesZ1Closed

/-- Under Lemma S (b), planting times increase: `t_in(m) ≤ t_in(m + 1)`. -/
private theorem tIn_step (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (hb : Timeline W P ε N1 k S) (m : ℕ) (hm : 1 ≤ m) :
    S.tIn m ≤ S.tIn (m + 1) := by
  obtain ⟨-, -, hstage, -⟩ := hb
  obtain ⟨h1, h2, h3, h4, -⟩ := hstage m hm
  rw [← h4]
  linarith

/-- Planting times are monotone in the stage. -/
theorem tIn_mono (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (hb : Timeline W P ε N1 k S) (j l : ℕ) (hj : 1 ≤ j)
    (hjl : j ≤ l) : S.tIn j ≤ S.tIn l := by
  induction l, hjl using Nat.le_induction with
  | base => exact le_rfl
  | succ n hjn ih => exact ih.trans (tIn_step W P ε N1 k S hb n (hj.trans hjn))

/-- The window of stage `l` lies in the window of every earlier layer `j ≤ l`. -/
theorem Wwin_subset_Iwin (W : StageWindows) (P : DesignParams) (ε N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (hb : Timeline W P ε N1 k S) (j l : ℕ)
    (hj : 1 ≤ j) (hjl : j ≤ l) : S.Wwin l ⊆ S.Iwin j := by
  intro t ht
  have hmono := tIn_mono W P ε N1 k S hb j l hj hjl
  obtain ⟨-, -, hstage, -⟩ := hb
  obtain ⟨-, -, -, -, h5, -⟩ := hstage l (hj.trans hjl)
  exact ⟨hmono.trans ht.1, lt_of_le_of_lt ht.2 h5⟩

/-- Z1 at stage `l` from Lemma S (b), (e). -/
theorem core (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (hb : Timeline W P ε N1 k S) (he : AngleBounds W P ε N1 k S)
    (l : ℕ) : SizesZ1 W P N1 k S l := by
  intro q hq hql t ht
  have htI : t ∈ S.Iwin q :=
    Wwin_subset_Iwin W P ε N1 k S hb q l (le_trans (by norm_num) hq) hql ht
  obtain ⟨-, he2, -⟩ := he
  obtain ⟨h1, h2, -⟩ := he2 q hq t htI
  exact ⟨h1, h2⟩

end SizesZ1Closed

/-- Z1 at every stage for every readout in standing. -/
theorem SizesZ1Closed.proof : SizesZ1Closed := by
  intro W P B ε _ _ _ _
  refine ⟨0, fun N1 _ k S h l _ ↦ ?_⟩
  have hS : ReadoutFacts W P ε N1 k S := h.facts
  exact TimeRegularity.SizesZ1Closed.core W P ε N1 k S hS.b hS.e l

end TimeRegularity

end AffineCore
