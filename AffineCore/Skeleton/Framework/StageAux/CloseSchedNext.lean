/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.Bridge
public import AffineCore.Skeleton.Framework.Step
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Real.Pi.Bounds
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
# The schedule facts at the next stage

From the positivity of the new clock (`Step.ClockPos d`) for leaf data in standing, the clock law of
the schedule and the schedule facts `SchedFacts` hold at stage `j + 1`.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace CloseSchedNext

open Protocol Leaves

/-- For leaf data in standing with a positive new clock, the clock law holds at stage `j + 1`. -/
private theorem clockLaw_of_clockPos {d : LeafData} (hst : GenStanding d) (hcp : Step.ClockPos d) :
    SchedClockLaw d.W d.P d.N1 d.S.sigma (d.j + 1) := by
  refine ⟨Bridge.readout_sigma_zero d.W d.P d.N1 d.k, fun i hi1 hij ↦ ?_⟩
  rcases Nat.lt_or_ge i (d.j + 1) with h | h
  · have hc := hst.hH.clock_all i hi1 (by omega)
    rw [hst.hCdef] at hc
    exact ⟨hst.hH.sigma_pos i (by omega), hc.1, hc.2⟩
  · obtain rfl : i = d.j + 1 := by omega
    exact hcp

/-- For leaf data in standing with a positive new clock, the schedule facts hold at stage
`j + 1`. -/
theorem schedFacts_of_clockPos {d : LeafData} (hst : GenStanding d) (hcp : Step.ClockPos d) :
    SchedFacts d.P d.N1 d.k d.S (d.j + 1) := by
  have hall := hst.hschedF (d.j + 2) (by
    have := clockLaw_of_clockPos hst hcp
    simpa using this)
  obtain ⟨-, -, h3, -, h5, -, -, -, -, h10, -⟩ := hall
  have hj2 : 2 ≤ d.j + 2 := by omega
  obtain ⟨hs_pos, hs_le, -, -, -, -, -⟩ := h3.1 (d.j + 2) hj2 le_rfl
  have hL_pos := (h5.1 (d.j + 2) (by omega) le_rfl).1
  have hG_pos := (h10.2 (d.j + 2) (by omega) le_rfl).1
  have hεs := hst.hsmall.epss_le_half
  have hs_lt : tiltAlong d.P d.N1 d.k d.S.sigma (d.j + 2) < Real.pi / 2 := by
    have := Real.pi_gt_three; linarith
  have hsin : 0 < Real.sin (tiltAlong d.P d.N1 d.k d.S.sigma (d.j + 2)) :=
    Real.sin_pos_of_pos_of_lt_pi hs_pos (by have := Real.pi_gt_three; linarith)
  refine ⟨hL_pos, hs_pos, hs_lt, hG_pos, ?_, ?_⟩
  · change 0 < steerRate d.P (d.j + 1 + 1) (logGain d.P d.N1 d.k (d.j + 1 + 1))
    unfold steerRate
    rw [ite_eq_right (by omega)]
    exact hL_pos
  · change 0 < steerRange d.P (d.j + 1 + 1) (logGain d.P d.N1 d.k (d.j + 1 + 1))
        (d.S.sigma (d.j + 1 + 1 - 2))
      (d.S.sigma (d.j + 1 + 1 - 1))
    unfold steerRange
    rw [ite_eq_right (by omega)]
    exact mul_pos (mul_pos hst.hP.cLam_pos hL_pos) hsin

end CloseSchedNext
end StageAux
end Skeleton
end AffineCore
