/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Assembly.Proofs.Fields.LayersOfInhabitedClosed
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
# An assembled solution exists

Every readout in full standing has an assembled solution: take layer fields in `LayersOf`, which
exist by `LayersOfInhabitedClosed.proof`, and let the temperature, velocity, pressure and forces be
the totals and residuals of `Fields` (`IsAssembledInhabitedClosed.proof`).
-/

public section

noncomputable section

namespace AffineCore.Fields

/-- Every readout in full standing has an assembled solution, built from its layer fields. -/
theorem IsAssembledInhabitedClosed.proof : IsAssembledInhabitedClosed := by
  intro W A C P B ε N1 k S hStd
  obtain ⟨θL, ψL, hL⟩ := LayersOfInhabitedClosed.proof W A C P B ε N1 k S hStd
  exact ⟨thetaTot P S θL, pressure P S θL ψL, forceTheta P S θL ψL, uTot P S ψL, forceU P S θL ψL,
    θL, ψL, hL, rfl, rfl, rfl, rfl, rfl⟩

end AffineCore.Fields
