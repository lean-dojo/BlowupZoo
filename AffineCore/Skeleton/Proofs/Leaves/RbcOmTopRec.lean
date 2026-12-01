/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.RecoverBSlots
import AffineCore.Skeleton.Framework.ReadoutDict
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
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
import Mathlib.RingTheory.WittVector.IsPoly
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The top vorticity slot of the blend compact recovery

We prove `RbcOmTopRec`: at a generic stage `j + 1` the largest vorticity of the newest layer that
the blend boxes allow, `(1 + slopeMu) u* max(pTopHiA · target, seed/2)`, is at most the vorticity
cap `omegaCap` of the compact set.
-/

public section

namespace AffineCore.Leaves

open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Skeleton
  AffineCore.Skeleton.StageAux AffineCore.Skeleton.StageAux.BoxesGeneric

/-- At every generic stage the top vorticity allowed by the blend boxes is below its cap. -/
theorem RbcOmTopRec.proof : RbcOmTopRec := by
  intro d j hj hst
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j'⟩ := d
  cases hj
  set pd := Protocol.protocolData W.CS P N1 k
  change (1 + cB.slopeMu) * ustarAt pd (j + 1) *
      max (cB.pTopHiA * (setupAt pd (j + 1)).inp.target) (seedAmpAt pd (j + 1) / 2) ≤
    omegaCap cB.conf pd (j + 1) (Fin.last (j + 1))
  have hcB : cB = BlendBoxConsts.ofLetters W L eps epsS := hst.hcBeq
  have hμ : cB.slopeMu = 2 * eps := by rw [hcB]; rfl
  have hA : cB.pTopHiA = Real.exp W.GallHi + 1 := by rw [hcB]; rfl
  have hL : cB.pTopLoR = 1 := by rw [hcB]; rfl
  have hK : cB.conf.omTopK = 2 * (Real.exp (W.GallHi + steerPTopExp W) + 1) * (4 + 6 * W.Cphi) := by
    rw [hcB]; rfl
  have hε4 : eps ≤ 1 / 4 := le_trans hst.hεle ((min_le_left _ _).trans (min_le_left _ _))
  have hg : L.kGyr * epsS ≤ 1 / 2 := hst.hsmall.gyr_small
  have hg0 : 0 ≤ L.kGyr * epsS := (mul_pos hst.hL.kGyr_pos hst.hεs).le
  have hφ : 0 < W.Cphi :=
    lt_of_le_of_lt (mul_pos hst.hP.cLam_pos (lt_of_lt_of_le zero_lt_one hst.hP.one_le_H2)).le
      hst.hPW.Cphi_gt
  have hKP : 0 ≤ steerPTopExp W := by
    unfold steerPTopExp
    have := hst.hW.Cvth_gt; positivity
  have hexp : Real.exp W.GallHi ≤ Real.exp (W.GallHi + steerPTopExp W) :=
    Real.exp_le_exp.2 (by linarith)
  have hexp0 : 0 ≤ Real.exp W.GallHi := (Real.exp_pos _).le
  have hsc := hst.boxFacts.scales
  have hu0 : 0 ≤ ustarAt pd (j + 1) := hsc.ustar_pos.le
  have hseed0 : 0 ≤ seedAmpAt pd (j + 1) := hsc.seedAmp_pos.le
  have hσ : 0 < sigAt pd (j + 1 - 1) := hsc.sig (j + 1 - 1) (by change j + 1 - 1 + 1 ≤ j + 1; omega)
  have hN : (setupAt pd (j + 1)).inp.Nlay = N P N1 (j + 1 + 1) :=
    ReadoutDict.inputs_Nlay W P N1 k (j + 1)
  have hus : ustarAt pd (j + 1) ≤ (1 + 4 * L.kGyr * epsS / 4) *
      (N P N1 (j + 1 + 1) / sigAt pd (j + 1 - 1)) := hst.us0.us0_hi
  have hclamp : seedAmpAt pd (j + 1) / 2 ≤ cB.pTopLoR * (setupAt pd (j + 1)).inp.target :=
    hst.steerData.clamp
  rw [hL, one_mul] at hclamp
  set T := (setupAt pd (j + 1)).inp.target
  have hT0 : 0 ≤ T := by linarith
  set q := N P N1 (j + 1 + 1) / sigAt pd (j + 1 - 1) with hq
  have hq0 : 0 ≤ q := by
    have h1 : 0 < 1 + 4 * L.kGyr * epsS / 4 := by linarith
    exact (mul_nonneg_iff_of_pos_left h1).1 (hu0.trans hus)
  have hA1 : 1 ≤ cB.pTopHiA := by rw [hA]; linarith
  have hmax : max (cB.pTopHiA * T) (seedAmpAt pd (j + 1) / 2) ≤ cB.pTopHiA * T :=
    max_le le_rfl (hclamp.trans (by nlinarith))
  have hus' : ustarAt pd (j + 1) ≤ 3 / 2 * q := hus.trans (by rw [hq]; nlinarith)
  have hμ' : 1 + cB.slopeMu ≤ 3 / 2 := by rw [hμ]; linarith
  unfold omegaCap
  rw [ite_eq_left (by simp), hK, hN]
  have hrhs : 2 * (Real.exp (W.GallHi + steerPTopExp W) + 1) * (4 + 6 * W.Cphi) *
      N P N1 (j + 1 + 1) * T / sigAt pd (j + 1 - 1) =
      2 * (Real.exp (W.GallHi + steerPTopExp W) + 1) * (4 + 6 * W.Cphi) * q * T := by ring
  rw [hrhs]
  have hmax0 : 0 ≤ max (cB.pTopHiA * T) (seedAmpAt pd (j + 1) / 2) :=
    le_max_of_le_left (mul_nonneg (zero_le_one.trans hA1) hT0)
  calc (1 + cB.slopeMu) * ustarAt pd (j + 1) * max (cB.pTopHiA * T) (seedAmpAt pd (j + 1) / 2)
      ≤ (3 / 2) * (3 / 2 * q) * (cB.pTopHiA * T) :=
        mul_le_mul (mul_le_mul hμ' hus' hu0 (by norm_num)) hmax hmax0 (by positivity)
    _ = 9 / 4 * (Real.exp W.GallHi + 1) * q * T := by rw [hA]; ring
    _ ≤ 2 * (Real.exp (W.GallHi + steerPTopExp W) + 1) * (4 + 6 * W.Cphi) * q * T := by
        have h1 : 9 / 4 * (Real.exp W.GallHi + 1) ≤
            2 * (Real.exp (W.GallHi + steerPTopExp W) + 1) * (4 + 6 * W.Cphi) := by nlinarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hq0) hT0

end AffineCore.Leaves
