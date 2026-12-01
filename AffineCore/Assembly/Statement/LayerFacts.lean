/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Assembly.Statement.Fields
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
# The cascade facts for the assembled layers

`CascadeFactsClosed` states that the facts of the cascade lemma hold for every layer of the
assembly, on the background made by the base and the layers below it.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace AffineCore

open BoussinesqBlowup

namespace Assembly

/-- For every readout satisfying `StdHypFull` and layer fields in `LayersOf`, every layer `m ≥ 1`
satisfies `Cascade.CascadeFacts`, the conclusions of Lemma 5.3 for any coefficients, scales and
levels in the layer setting, on the background `thetaBelow`, `PsiBelow` of the base and the layers
below `m`. -/
@[expose] def CascadeFactsClosed : Prop :=
  ∀ (W : StageWindows) (A : TimeRegularity.Letters) (C : ℕ → ℝ) (P : DesignParams)
      (B : ProfileBounds)
    (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout), StdHypFull W A C P B ε N1 k S →
    ∀ θL ψL : ℕ → ℝ → R2 → ℝ, Fields.LayersOf W P ε N1 k S θL ψL →
    ∀ m : ℕ, 1 ≤ m →
      ∀ (L : Cascade.LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ) (Sc : CascadeClasses.Scales)
        (Y : ℕ → Cascade.LevelPair),
        Cascade.CascadeFacts W P N1 k S m (Fields.thetaBelow P S θL m) (Fields.PsiBelow P S ψL m)
          L Minv ah bh Sc Y

end Assembly

end AffineCore
