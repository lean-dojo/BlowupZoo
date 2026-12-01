/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Layer.Objects
import BoussinesqBlowup.Layer.Propagator
public import BoussinesqBlowup.Layer.Strain
public import AffineCore.Design.Statement.Protocol.Mat2
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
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
# Matching `Mat2` with the Boussinesq library

We identify the 2×2 matrix vocabulary of `AffineCore.Mat2` with the one of `BoussinesqBlowup.Layer`
and `BoussinesqBlowup.Tower`: the rotation `perp`, the determinant `det2`, the trace `tr2` and the
antidiagonal amplitude generator `ampGen`. The lemmas let AffineCore reuse Boussinesq results on
linear flows.
-/

public section

noncomputable section

open BoussinesqBlowup BoussinesqBlowup.Layer BoussinesqBlowup.Tower

namespace AffineCore
namespace Mat2

/-- `Mat2.perp` is the rotation `Layer.perp` of the Boussinesq library, by definition. -/
theorem perp_eq (v : R2) : Mat2.perp v = Layer.perp v := by rfl

/-- The determinant of a matrix is the `det2` of its two columns `M e₀` and `M e₁`. -/
theorem det_eq_det2 (M : Mat2) : Mat2.det M = det2 (M (e 0)) (M (e 1)) := by
  simp only [Mat2.det, det2, Mat2.entry]
  ring

/-- `Mat2.tr` is the Boussinesq trace `tr2`, by definition. -/
theorem tr_eq_tr2 (M : Mat2) : Mat2.tr M = tr2 M := by rfl

/-- The antidiagonal matrix with entries `a` (top right) and `b` (bottom left) is `ampGen a b`. -/
theorem ofEntries_antidiag (a b : ℝ) : ofEntries 0 a b 0 = ampGen a b := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨h0, h1⟩ := ofEntries_apply 0 a b 0 v
  obtain ⟨g0, g1⟩ := ampGen_opNorm_apply_aux a b v
  apply ext_coord
  · rw [h0, g0]; ring
  · rw [h1, g1]; ring

end Mat2
end AffineCore
