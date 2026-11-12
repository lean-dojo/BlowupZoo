/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.RecoverGTop.CoefficientRates
import CAS.CEGA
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
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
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
# The covector input of the growth-rate expansion

The fourth input `I4` of the expansion, the covector length of the new layer near one, from the
recovered growth boxes along the run (`gexp_I4_of_rec`), with the constant `2 kGrowthDrift` for the
edges chosen from the letters (`gexp_I4_of_letters`).
-/

public section

noncomputable section

open Set

namespace AffineCore.Skeleton.StageAux.GExpansionLeaves

open AffineCore.Leaves AffineCore.Protocol AffineCore.Skeleton.StageAux.BoxesGrowth
  AffineCore.Skeleton.StageAux.RecoverGTop

/-- If the growth boxes are recovered along the run and the covector length box lies in
`[e^{-K εs}, e^{K εs}]`, the covector length of the new layer stays there. -/
private theorem gexp_I4_of_rec (d : LeafData) {c : ℝ} {x : ℝ → StageState (d.j + 1)}
    (hR : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c, GrowthRecAt d (x t))
    {K : ℝ} (hlo : Real.exp (-(K * d.epsS)) ≤ d.cG.box.chiLoR)
    (hhi : d.cG.box.chiHiR ≤ Real.exp (K * d.epsS)) :
    ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      Real.exp (-(K * d.epsS)) ≤
          ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)‖ ∧
        ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)‖ ≤
          Real.exp (K * d.epsS) := by
  intro t ht
  obtain ⟨h1, h2⟩ := (hR t ht).chi
  exact ⟨hlo.trans h1, h2.trans hhi⟩

/-- For `0 ≤ y ≤ 1/2`, `e^{-2y} ≤ 1 - y` and `1 + 2y ≤ e^{2y}`. -/
private theorem gexp_exp_box {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) :
    Real.exp (-(2 * y)) ≤ 1 - y ∧ 1 + 2 * y ≤ Real.exp (2 * y) := by
  have h2 : 1 + 2 * y ≤ Real.exp (2 * y) := by cega
  refine ⟨?_, h2⟩
  have hpos : 0 < 1 + 2 * y := by linarith
  rw [Real.exp_neg]
  calc (Real.exp (2 * y))⁻¹ ≤ (1 + 2 * y)⁻¹ := inv_anti₀ hpos h2
    _ ≤ 1 - y := by
        rw [inv_le_iff_one_le_mul₀ hpos]
        nlinarith

/-- With the growth edges chosen from the letters, the covector length of the new layer stays in
`[e^{-2 kGrowthDrift εs}, e^{2 kGrowthDrift εs}]` along a recovered run. -/
theorem gexp_I4_of_letters (d : LeafData) {c : ℝ} {x : ℝ → StageState (d.j + 1)}
    (hR : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c, GrowthRecAt d (x t))
    (hloR : d.cG.box.chiLoR = 1 - d.L.kGrowthDrift * d.epsS)
    (hhiR : d.cG.box.chiHiR = 1 + 2 * (d.L.kGrowthDrift * d.epsS))
    (hk0 : 0 ≤ d.L.kGrowthDrift * d.epsS) (hk : d.L.kGrowthDrift * d.epsS ≤ 1 / 2) :
    ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      Real.exp (-(2 * d.L.kGrowthDrift * d.epsS)) ≤
          ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)‖ ∧
        ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)‖ ≤
          Real.exp (2 * d.L.kGrowthDrift * d.epsS) := by
  obtain ⟨h1, h2⟩ := gexp_exp_box hk0 hk
  have e : 2 * d.L.kGrowthDrift * d.epsS = 2 * (d.L.kGrowthDrift * d.epsS) := by ring
  refine gexp_I4_of_rec d hR ?_ ?_
  · rw [e, hloR]; exact h1
  · rw [e, hhiR]; exact h2

end AffineCore.Skeleton.StageAux.GExpansionLeaves
