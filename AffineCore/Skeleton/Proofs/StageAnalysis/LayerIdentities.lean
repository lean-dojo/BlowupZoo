/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Identities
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
# Lemma 4.1

We prove `LayerIdentitiesStatement`, the six identities of Lemma 4.1 along every readout with the
facts of Lemma S, by putting together its parts (i) to (vi).
-/

public section

noncomputable section

namespace AffineCore
namespace StageAnalysis

/-- Lemma 4.1 holds for every readout with the facts of Lemma S, valid windows and an admissible
design. Derived from its six parts. -/
theorem LayerIdentitiesStatement.proof (h1 : CovectorTransportStatement) (h2 : TiltRatesStatement)
    (h3 : PolarLawsStatement) (h4 : FeedbackFormsStatement) (h5 : WedgeConservationStatement)
    (h6 : RelTiltLawsStatement) : LayerIdentitiesStatement :=
  fun W P ε N1 k S hW hP hS ↦
    ⟨h1 W P ε N1 k S hW hP hS, h2 W P ε N1 k S hW hP hS, h3 W P ε N1 k S hW hP hS,
      h4 W P ε N1 k S hW hP hS, h5 W P ε N1 k S hW hP hS,
      h6 W P ε N1 k S hW hP hS (h1 W P ε N1 k S hW hP hS) (h2 W P ε N1 k S hW hP hS)
        (h3 W P ε N1 k S hW hP hS) (h4 W P ε N1 k S hW hP hS) (h5 W P ε N1 k S hW hP hS)⟩

end StageAnalysis
end AffineCore
