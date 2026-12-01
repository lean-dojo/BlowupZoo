/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Proofs.TimeRegularity.AngleFormSums
import AffineCore.Gauge.Proofs.TimeRegularity.AngleFormGapRate
import AffineCore.Gauge.Proofs.TimeRegularity.AngleFormLogLengthRate
import AffineCore.Gauge.Proofs.TimeRegularity.AngleFormAmplitudeRate
import AffineCore.Gauge.Proofs.TimeRegularity.AngleFormVorticityRate
import AffineCore.Gauge.Proofs.TimeRegularity.AngleFormTilts
import AffineCore.Gauge.Proofs.TimeRegularity.AngleFormStirring
import AffineCore.Gauge.Proofs.TimeRegularity.AngleFormTopPair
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
# Lemma 4.17, assembled

Lemma 4.17, the angle form of the stage equations along the readout, from its eight parts
(`AngleFormStatement.proof`).
-/

public section

namespace AffineCore

namespace TimeRegularity

/-- Lemma 4.17 for every readout in standing: its eight parts at every stage. -/
theorem AngleFormStatement.proof : AngleFormStatement := by
  intro W P B ε N1 k S hS l hl
  exact ⟨AngleFormSumsStatement.proof W P B ε N1 k S hS l hl,
    AngleFormGapRateStatement.proof W P B ε N1 k S hS l hl,
    AngleFormLogLengthRateStatement.proof W P B ε N1 k S hS l hl,
    AngleFormAmplitudeRateStatement.proof W P B ε N1 k S hS l hl,
    AngleFormVorticityRateStatement.proof W P B ε N1 k S hS l hl,
    AngleFormTiltsStatement.proof W P B ε N1 k S hS l hl,
    AngleFormStirringStatement.proof W P B ε N1 k S hS l hl,
    AngleFormTopPairStatement.proof W P B ε N1 k S hS l hl⟩

end TimeRegularity

end AffineCore
