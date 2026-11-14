/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Assembly.Statement.Data
import AffineCore.Assembly.Construction.LipschitzClassAux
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
# The assembled solution is in the Lipschitz class

Every assembled solution built on a readout in full standing lies in `InLipschitzClass 1 T'` for
every `0 < T' < T*` (`LipschitzClassBelowStatement.proof`). Its fields are smooth and supported in
a fixed ball on each `[0, T']`, by Theorem 7.2 (o) and Proposition 3.3 (a), (b).
-/

public section

noncomputable section
open Set

namespace AffineCore.Assembly

open Planar AffineCore.Construction.Assembly.LipschitzClassAux

/-- The Lipschitz class clause of Proposition 7.3: every assembled solution on a readout in full
standing lies in the Lipschitz class up to every time before `T_*`, given Theorem 7.2 (o) and
Proposition 3.3 (b). -/
theorem LipschitzClassBelowStatement.proof (h72o : AssembledSolutionStatement)
    (h33b : SubstForcesStatement) : LipschitzClassBelowStatement := by
  intro W A C P B ε N1 k S hStd θ p fθ u fu hA
  obtain ⟨θL, ψL, hL, rfl, rfl, rfl, rfl, rfl⟩ := hA
  obtain ⟨-, -, -, -, -, -, -, -, -, hD, hCB, -⟩ := h72o W A C P B ε N1 k S hStd θL ψL hL
  exact inLipschitzClass_of_substData h33b hD hCB

end AffineCore.Assembly
