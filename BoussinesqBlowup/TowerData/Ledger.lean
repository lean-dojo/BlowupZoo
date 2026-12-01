/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Main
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
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# The ledger of the layer residuals

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `omegaLt`: The vorticity of layers `0` to `m - 1` plus the stirrer vorticity `omSt`.
* `velLt`: The velocity of layers `0` to `m - 1` plus the stirrer velocity `uSt`.
* `sum_triangle_add_sum_triangle`: Splitting the square `range n × range n` into the parts `i ≤ m`
  and `i > m`, the reindexing step of the telescoping identities.
-/

public section

noncomputable section
open Real Set Finset

namespace BoussinesqBlowup
namespace Tower

/-- The vorticity of layers `0` to `m - 1` plus the stirrer vorticity `omSt`. -/
@[expose] def omegaLt (omSt : ℝ → R2 → ℝ) (om : ℕ → ℝ → R2 → ℝ) (m : ℕ) (t : ℝ) (x : R2) : ℝ :=
  omSt t x + ∑ i ∈ range m, om i t x

/-- The velocity of layers `0` to `m - 1` plus the stirrer velocity `uSt`. -/
@[expose] def velLt (uSt : ℝ → R2 → R2) (u : ℕ → ℝ → R2 → R2) (m : ℕ) (t : ℝ) (x : R2) : R2 :=
  uSt t x + ∑ i ∈ range m, u i t x

/-- Splitting the square `range n × range n` into the parts `i ≤ m` and `i > m`, the reindexing step
of the telescoping identities. -/
theorem sum_triangle_add_sum_triangle (a : ℕ → ℕ → ℝ) (n : ℕ) :
    ∑ m ∈ range n, ∑ i ∈ range (m + 1), a i m + ∑ m ∈ range n, ∑ i ∈ range m, a m i =
      ∑ m ∈ range n, ∑ i ∈ range n, a i m := by
  induction n with
  | zero => simp
  | succ n ih =>
    have s1 : ∑ m ∈ range (n + 1), ∑ i ∈ range (m + 1), a i m =
        ∑ m ∈ range n, ∑ i ∈ range (m + 1), a i m + ∑ i ∈ range (n + 1), a i n :=
      Finset.sum_range_succ _ _
    have s2 : ∑ m ∈ range (n + 1), ∑ i ∈ range m, a m i =
        ∑ m ∈ range n, ∑ i ∈ range m, a m i + ∑ i ∈ range n, a n i :=
      Finset.sum_range_succ _ _
    have s3 : ∑ m ∈ range (n + 1), ∑ i ∈ range (n + 1), a i m =
        ∑ m ∈ range n, ∑ i ∈ range (n + 1), a i m + ∑ i ∈ range (n + 1), a i n :=
      Finset.sum_range_succ _ _
    have s4 : ∀ m, ∑ i ∈ range (n + 1), a i m = ∑ i ∈ range n, a i m + a n m :=
      fun m ↦ Finset.sum_range_succ _ _
    rw [s1, s2, s3, Finset.sum_congr rfl (fun m _ ↦ s4 m), Finset.sum_add_distrib, ← ih]
    ring

end Tower
end BoussinesqBlowup
