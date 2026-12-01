/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.SteerPampFactsBOfStanding
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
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
# The squared dip bound of the steer

The kick enters the top slope through `N lamMax lenHiA H2`, and the steer bootstrap needs the
product of this with the ceiling `acoefHiSteer` of the top coefficient to stay below
`(4/5)^2 (Lam Γ)^2`. `spf_dip_sq_le_of_standing` proves it in standing from the smallness
`dipB_small` of `εs`.
-/

public section

noncomputable section

open Set

namespace AffineCore.Skeleton.StageAux.SteerPampDipSq

open AffineCore.Leaves AffineCore.Protocol AffineCore.Skeleton.StageAux.GrowthPlanting
  AffineCore.Skeleton.StageAux.BoxesGeneric AffineCore.Skeleton.StageAux.SteerAcoefState
  AffineCore.Skeleton.StageAux.SteerPampFactsBOfStanding

/-- In the pre-standing with valid dominating letters and the box constants `ofLetters`, if
`εs (3 + 2 aOldTolA) < (1 - aPrevTolA) vthTopLoA (2/π)`, then
`acoefHiSteer · N lamMax lenHiA H2 ≤ (4/5)^2 (Lam Γ)^2`. -/
private theorem spf_dip_sq_le_of_letters2 {d : LeafData} (hst : PreStanding d) (hL : d.L.Valid)
    (hDom : d.L.Dominates d.W d.P) (hε : 0 ≤ d.eps)
    (hcBeq : d.cB = BlendBoxConsts.ofLetters d.W d.L d.eps d.epsS)
    (hcSeq : d.cS = SteerBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS)
    (hlet : d.epsS * (3 + 2 * d.cS.carried.aOldTolA) <
      (1 - d.cS.carried.aPrevTolA) * d.cS.vthTopLoA * (2 / Real.pi)) :
    acoefHiSteer d.cS d.pd d.j *
        ((Readout.stageSetup d.pd d.j).inp.Nlay *
          ((Readout.stageSetup d.pd d.j).inp.lamMax * d.cS.lenHiA * d.P.H2)) ≤
      (4 / 5) ^ 2 *
        ((Readout.stageSetup d.pd d.j).inp.Lam * (Readout.stageSetup d.pd d.j).inp.Gam) ^ 2 := by
  obtain ⟨hv, ha0, ha1, hao, -, -, _, -⟩ := spf_values hst hL hDom hε hcBeq hcSeq
  have hCv : 0 < d.W.Cvth := lt_trans zero_lt_one hst.hW.Cvth_gt
  refine spf_dip_sq_le_of_dipB_small hst hcSeq (by rw [hv]; norm_num) (by rw [hv]; norm_num) hao ha0
    ha1 hlet (zero_le_one.trans hst.hP.one_le_H2) ?_
  have hd := hst.hsmall.dipB_small
  have hπ := Real.pi_pos
  have hεs := hst.hεs
  rw [hv]
  have h1 : (1 + d.cS.carried.aPrevTolA) * 2 * d.W.Cvth ≤ 4 * d.W.Cvth := by nlinarith
  have h2 : 2 * Real.pi * ((1 + d.cS.carried.aPrevTolA) * 2 * d.W.Cvth + 1 / 2) * d.epsS ≤
      2 * Real.pi * (4 * d.W.Cvth + 1 / 2) * d.epsS := by
    apply mul_le_mul_of_nonneg_right _ hεs.le
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h3 : 2 * Real.pi * (4 * d.W.Cvth + 1 / 2) * d.epsS ≤ 16 / 25 := by
    have hπ4 : Real.pi < 3.15 := Real.pi_lt_d2
    have : 32 / Real.pi * (4 * d.W.Cvth + 1 / 2) * d.epsS ≤ 1 := hd
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_one hπ] at this
    nlinarith
  linarith

/-- The same bound in standing. -/
theorem spf_dip_sq_le_of_standing (d : LeafData) (hst : GenStanding d)
    (hlet : d.epsS * (3 + 2 * d.cS.carried.aOldTolA) <
      (1 - d.cS.carried.aPrevTolA) * d.cS.vthTopLoA * (2 / Real.pi)) :
    acoefHiSteer d.cS d.pd d.j *
        ((Readout.stageSetup d.pd d.j).inp.Nlay *
          ((Readout.stageSetup d.pd d.j).inp.lamMax * d.cS.lenHiA * d.P.H2)) ≤
      (4 / 5) ^ 2 *
        ((Readout.stageSetup d.pd d.j).inp.Lam * (Readout.stageSetup d.pd d.j).inp.Gam) ^ 2 :=
  spf_dip_sq_le_of_letters2 (PreStanding.of hst) hst.hL hst.hDom
    (le_trans hst.hεs.le hst.hsmall.epss_le_eps) hst.hcBeq hst.hcSeq hlet

end AffineCore.Skeleton.StageAux.SteerPampDipSq
