/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Kit.ODE
import CAS.CEGA
public import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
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
import Mathlib.Tactic.Inclusion.Core.Elab
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.Core.Init
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Monotonicity.Lemmas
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
# The gap equation and its growing mode

Theorem 3.1 of the manuscript follows the system `z' = Ω_r`, `Θ' = W / (1 + z^2)`, `W' = Θ`, a
layer fed with unit torque while its turn `z` drifts at the shear rate `Ω_r` (the case
`p = 1 / (1 + z^2)`, `q = 1` of `Fan.SolvesGapPert`). With `z` frozen the ratio `W / Θ` is attracted
to the growing-mode slope `eigenSlope z = sqrt(1 + z^2)`, and Theorem 3.1 keeps it within
`Ωp sqrt(1 + X^2)` of that slope while `|z| ≤ X`.

Besides the definitions, we prove the elementary facts that the trap arguments of
`BoussinesqBlowup.Fan.GapPerturbed` use: the boundary inequality `trap_boundary_le`, the derivative
of the slope along `z` (`eigenSlope_deriv`), bounds on the rate `gapRate z = 1 / sqrt(1 + z^2)`
(`gapRate_mem`), and the enclosure `1.7627 ≤ 2 arsinh 1 ≤ 1.7628` (`two_arsinh_one`) that
`BoussinesqBlowup.StageStep.Window` uses for the growth across a window.
-/

public section

noncomputable section
open Real Set

namespace BoussinesqBlowup.Fan

/-- The rate `1 / sqrt(1 + z^2)` at which the ratio `W / Θ` relaxes to the growing mode at turn
`z`. -/
@[expose] def gapRate (z : ℝ) : ℝ := 1 / Real.sqrt (1 + z ^ 2)

/-- The growing-mode slope `sqrt(1 + z^2)`, the attracting value of `W / Θ` when the turn `z` stands
still. -/
@[expose] def eigenSlope (z : ℝ) : ℝ := Real.sqrt (1 + z ^ 2)

/-- Boundary inequality of the trap in Theorem 3.1. For `0 < lmin ≤ λ ≤ 1` and `0 ≤ η < 2`,
`-2 λ η + λ^2 η^2 ≤ -lmin η (2 - η)`. -/
theorem trap_boundary_le (lam lmin η : ℝ) (hlmin : 0 < lmin) (hmin : lmin ≤ lam)
    (hone : lam ≤ 1) (hη0 : 0 ≤ η) (hη2 : η < 2) :
    -2 * lam * η + lam ^ 2 * η ^ 2 ≤ -lmin * η * (2 - η) := by
  have hlam0 : 0 ≤ lam := le_trans hlmin.le hmin
  have h1 : lam ^ 2 * η ^ 2 ≤ lam * η ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg hlam0 (sq_nonneg η)) (sub_nonneg.mpr hone)]
  have h2 : 0 ≤ η * (2 - η) := mul_nonneg hη0 (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hmin h2]

/-- Chain rule for the growing-mode slope along a differentiable `z`: its derivative is
`z z' / sqrt(1 + z^2)`, of absolute value at most `|z'|`. -/
theorem eigenSlope_deriv (z : ℝ → ℝ) (z' t : ℝ) (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s ↦ eigenSlope (z s)) (z t * z' / eigenSlope (z t)) t ∧
      |z t * z' / eigenSlope (z t)| ≤ |z'| := by
  have hρpos : 0 < eigenSlope (z t) := by cas
  have hzle : |z t| ≤ eigenSlope (z t) := by
    unfold eigenSlope
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  constructor
  · have h1 : HasDerivAt (fun s ↦ 1 + z s ^ 2) (2 * z t * z') t := by
      have h := (hz.pow 2).const_add 1
      exact h.congr_deriv (by ring)
    have h2 := h1.sqrt (by positivity : (1 + z t ^ 2) ≠ 0)
    unfold eigenSlope
    exact h2.congr_deriv (by rw [mul_assoc, mul_div_mul_left _ _ (two_ne_zero)])
  · rw [abs_div, abs_mul, abs_of_pos hρpos, div_le_iff₀ hρpos]
    calc |z t| * |z'| ≤ eigenSlope (z t) * |z'| := mul_le_mul_of_nonneg_right hzle (abs_nonneg _)
      _ = |z'| * eigenSlope (z t) := mul_comm _ _

/-- For `|z| ≤ X`, `gapRate X ≤ gapRate z ≤ 1` and `gapRate X > 0`. -/
theorem gapRate_mem (z X : ℝ) (hz : |z| ≤ X) :
    gapRate X ≤ gapRate z ∧ gapRate z ≤ 1 ∧ 0 < gapRate X := by
  have hsq : z ^ 2 ≤ X ^ 2 := by
    rw [← sq_abs z]
    exact pow_le_pow_left₀ (abs_nonneg z) hz 2
  have hsz : 0 < Real.sqrt (1 + z ^ 2) := by positivity
  have hone : (1 : ℝ) ≤ Real.sqrt (1 + z ^ 2) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + z ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg z])
  unfold gapRate
  refine ⟨?_, ?_, by positivity⟩
  · exact one_div_le_one_div_of_le hsz (Real.sqrt_le_sqrt (by linarith))
  · rw [div_le_one hsz]
    exact hone

/-- The numerical bound `exp 0.88135 ≤ 2.41421`, certified by `cega`. -/
private theorem two_arsinh_one_aux1 : Real.exp (0.88135 : ℝ) ≤ 2.41421 := by cega

/-- The numerical bound `2.414214 ≤ exp 0.8814`, certified by `cega`. -/
private theorem two_arsinh_one_aux2 : (2.414214 : ℝ) ≤ Real.exp 0.8814 := by cega

/-- The enclosure `1.7627 ≤ 2 arsinh 1 ≤ 1.7628`, from `arsinh 1 = log(1 + sqrt 2)`. -/
theorem two_arsinh_one : 1.7627 ≤ 2 * arsinh 1 ∧ 2 * arsinh 1 ≤ 1.7628 := by
  have hs2l : (1.41421 : ℝ) ≤ Real.sqrt 2 := by cega
  have hs2u : Real.sqrt 2 ≤ 1.414214 := by cas
  have e : arsinh 1 = Real.log (1 + Real.sqrt 2) := by
    unfold arsinh
    norm_num
  have hpos : (0 : ℝ) < 1 + Real.sqrt 2 := by positivity
  rw [e]
  constructor
  · have h : (0.88135 : ℝ) ≤ Real.log (1 + Real.sqrt 2) := by
      rw [Real.le_log_iff_exp_le hpos]
      linarith [two_arsinh_one_aux1]
    linarith
  · have h : Real.log (1 + Real.sqrt 2) ≤ 0.8814 := by
      rw [Real.log_le_iff_le_exp hpos]
      linarith [two_arsinh_one_aux2]
    linarith

end BoussinesqBlowup.Fan
