/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Num.OverTiltCert
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Ring.Star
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
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# The factored over-tilt field

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `otGE`: The factored over-tilt `G = T (1 - H1) + (1 + hump) H1 / C` as a formula.
* `otWE`: The factor `W = 1 / √(1 + e G²)` as a formula.
* `ot_factored_eq`: For `C > 0` the window equations `otPhiDot` and `otRDot` equal their factored
  forms.
-/

public section

noncomputable section
open Real Set

namespace BoussinesqBlowup.Num
open ReducedSystem

/-- The factored over-tilt `G = T (1 - H1) + (1 + hump) H1 / C` as a formula. -/
@[expose] def otGE : Expr :=
  Expr.add (Expr.mul (Expr.var 4) (Expr.sub (Expr.const 1) (Expr.var 8)))
    (Expr.mul (Expr.div (Expr.add (Expr.const 1) otBtE) (Expr.var 0)) (Expr.var 8))

/-- The factor `W = 1 / √(1 + e G²)` as a formula. -/
@[expose] def otWE : Expr :=
  Expr.div (Expr.const 1) (Expr.sqrt
    (Expr.add (Expr.const 1) (Expr.mul (Expr.var 3) (Expr.sqr otGE))))

/-- For `C > 0` the window equations `otPhiDot` and `otRDot` equal their factored forms. -/
theorem ot_factored_eq (e T σv D u C r H1 H2 : ℝ) (hC : 0 < C) :
    otPhiDot e T σv D u C H1 H2 =
      (T * (1 - H1) + (1 + σv * u * (1 - u / D) ^ 2 * (1 - H2)) / C * H1) *
        (1 /
          Real.sqrt (1 + e * (T * (1 - H1) +
            (1 + σv * u * (1 - u / D) ^ 2 * (1 - H2)) / C * H1) ^ 2)) ∧
    otRDot e T σv D u C r H1 H2 =
      -(((C * T - 1) * (1 - H1) + σv * u * (1 - u / D) ^ 2 * (1 - H2) * H1) *
          (1 /
            Real.sqrt (1 + e * (T * (1 - H1) +
              (1 + σv * u * (1 - u / D) ^ 2 * (1 - H2)) / C * H1) ^ 2)))
        - r ^ 2 / (e + C ^ 2) := by
  set bt := σv * u * (1 - u / D) ^ 2 * (1 - H2) with hbt
  set G := T * (1 - H1) + (1 + bt) / C * H1 with hG
  have hC' : C ≠ 0 := hC.ne'
  have hβ : otBeta T σv D u C H1 H2 = C * G := by
    rw [hG]
    unfold otBeta
    rw [← hbt]
    field_simp
  have hden : otDenNF e C (otBeta T σv D u C H1 H2) = C * Real.sqrt (1 + e * G ^ 2) := by
    unfold otDenNF
    rw [hβ, show C ^ 2 + e * (C * G) ^ 2 = C ^ 2 * (1 + e * G ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC.le]
  have hE : 1 - C * G = -((C * T - 1) * (1 - H1) + bt * H1) := by
    rw [hG]
    field_simp
    ring
  constructor
  · unfold otPhiDot
    rw [hden, hβ, mul_div_mul_left _ _ hC', mul_one_div]
  · unfold otRDot
    rw [hden, hβ]
    congr 1
    rw [mul_div_mul_left _ _ hC', hE, mul_one_div, neg_div]

end BoussinesqBlowup.Num
