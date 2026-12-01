/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Main
public import AffineCore.Interface.Statement.Hypotheses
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
# The full standing hypotheses

We extend `StdHyp` by the cascade tier: the letters, constants and level coefficients of the cascade
together with Proposition 6.1, the cascade lemma, the largeness of `N1` and the existence statement
of Proposition 5.7 at every stage. The final induction of Theorem 1 runs under these hypotheses.
-/

public section

noncomputable section

namespace AffineCore

/-- `StdHyp` together with the cascade tier. There are cascade letters `Lc`, constants `Cprime`
and `cj`, level coefficients `LC` and a sequence `rfrak` such that Proposition 6.1 holds with the
master constant `masterK` built from them, the cascade lemma holds, `N1` meets the largeness
conditions, the master constant dominates and is selected by `k`, and the existence statement of
Proposition 5.7 holds at every stage `m ≥ 1`. -/
structure StdHypFull (W : StageWindows) (A : TimeRegularity.Letters) (C : ℕ → ℝ) (P : DesignParams)
    (B : ProfileBounds) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) : Prop
    extends StdHyp W A C P B ε N1 k S where

  /-- The cascade letters, constants and level coefficients, with the facts of Proposition 6.1,
  the cascade lemma, largeness, master selection and Proposition 5.7 that they satisfy. -/
  cascadeTier : ∃ (Lc : Cascade.CascadeLetters) (Cprime cj : ℕ → ℝ)
      (LC : Cascade.LevelTableCoeffs) (rfrak : ℕ → ℝ),
    Interface.DeliveredHyps W Lc C P B ε N1 k S Cprime cj
      (Cascade.masterK Lc.cK (Interface.CRcOf P) (Cascade.Cbar C) rfrak LC) ∧
    Cascade.CascadeLemmaWith W Lc A C Cprime cj (Interface.CRcOf P) LC rfrak P B ε N1 k S ∧
    Interface.Largeness W P ε N1
      (Cascade.masterK Lc.cK (Interface.CRcOf P) (Cascade.Cbar C) rfrak LC) ∧
    Lc.Valid ∧ LC.CoeffsNonneg ∧ (∀ j : ℕ, 0 ≤ rfrak j) ∧
    Interface.MasterDominates (Interface.CRcOf P)
      (Cascade.masterK Lc.cK (Interface.CRcOf P) (Cascade.Cbar C) rfrak LC) ∧
    Interface.MasterSelected P N1 k
      (Cascade.masterK Lc.cK (Interface.CRcOf P) (Cascade.Cbar C) rfrak LC) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ (Kf : ℝ) (Km : ℕ → ℝ) (L : Cascade.LayerCoeffs) (Minv : ℝ → Mat2)
        (ah bh : ℝ → ℝ) (Sc : CascadeClasses.Scales),
      Cascade.StageLevelsExist W Lc P B ε N1 k S m C Cprime cj (Interface.CRcOf P) Kf Km L Minv
        ah bh Sc)

end AffineCore
