/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Statement.StageAnalysis.Steps
public import AffineCore.Skeleton.Framework.StageAux.GExpansion
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
public import AffineCore.Skeleton.Framework.StageAux.RecoverGTop.CoefficientRates
import AffineCore.Skeleton.Framework.StageAux.GenRowsH4
public import AffineCore.Skeleton.Construction.StageAnalysis.GrowthGoals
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
import Mathlib.Topology.Sheaves.Init

/-!
# The growth coefficient clauses read back into the family readout

The growth step of Lemma S states its coefficient clauses (positivity of `a` and `b`, the rate
`sqrt (a b)` near `Γ`, the slope and the eigen ratio windows) on the family readout `famR d l`. This
module identifies the readout's `Γ`, `N`, covector and coefficients with those of the family
trajectory of stage `j` (`member_*`), and transfers the windows proved on the state
(`coeff_conjuncts_of_state`).
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GCoeffReadback

open GrowthReadings RecoverGTop GExpansion Leaves Protocol StageAnalysis

/-- The family trajectory of stage `j` at kick `l` and time `t`. -/
@[expose] def stateAt (d : LeafData) (l t : ℝ) : StageState (d.j + 1) :=
  (Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th l t

/-- The rate `Γ` of the family readout at stage `j + 1` is `GamTopG d`. -/
private theorem member_Gam (d : LeafData) (l : ℝ) :
    (Construction.StageAnalysis.GrowthGoals.famR d l).Gam d.P d.N1 d.k (d.j + 1) = GamTopG d := rfl

/-- The frequency of stage `j + 1` is `NTopG d`. -/
private theorem N_eq_NTopG (d : LeafData) : N d.P d.N1 (d.j + 1) = NTopG d := rfl

/-- On the stage window, the family readout covector of layer `j + 1` is the top covector of the
family trajectory. -/
private theorem member_zeta (d : LeafData) (l : ℝ) {t : ℝ}
    (hw : Readout.tIn d.pd d.j ≤ t ∧ t ≤ Readout.tB d.pd d.j) :
    (Construction.StageAnalysis.GrowthGoals.famR d l).zeta (d.j + 1) t =
      Readings.zeta (Readout.stageSetup d.pd d.j).P (stateAt d l t) (Fin.last d.j) := by
  have h := Bridge.familyReadout_zeta_eq d.W d.P d.N1 d.k l hw (Fin.last d.j)
  rw [Fin.val_last] at h
  exact h

/-- On the stage window, the family readout `bcoef` of layer `j + 1` is that of the family
trajectory. -/
private theorem member_bcoef (d : LeafData) (l : ℝ) {t : ℝ}
    (hw : Readout.tIn d.pd d.j ≤ t ∧ t ≤ Readout.tB d.pd d.j) :
    (Construction.StageAnalysis.GrowthGoals.famR d l).bcoef d.P d.N1 (d.j + 1) t =
      Readings.bcoef (Readout.stageSetup d.pd d.j).P (stateAt d l t) (Fin.last d.j) := by
  have h := ReadoutAlong.familyReadout_bcoef_eq d.W d.P d.N1 d.k l hw (Fin.last d.j)
  rw [Fin.val_last] at h
  exact h

/-- On the stage window, with the covectors pointing upwards, the family readout `acoef` of layer
`j + 1` is that of the family trajectory. -/
private theorem member_acoef (d : LeafData) (l : ℝ) {t : ℝ}
    (hw : Readout.tIn d.pd d.j ≤ t ∧ t ≤ Readout.tB d.pd d.j)
    (hchart : ∀ i : Fin (d.j + 1), i < Fin.last d.j →
      0 < Readings.zeta (Readout.stageSetup d.pd d.j).P (stateAt d l t) i 1) :
    (Construction.StageAnalysis.GrowthGoals.famR d l).acoef d.P d.N1 d.k (d.j + 1) t =
      Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (stateAt d l t)
        (Fin.last d.j) := by
  have h := ReadoutAlong.familyReadout_acoef_eq d.W d.P d.N1 d.k l hw (Fin.last d.j) (by
    intro i' hi'
    have hlt : i' < Fin.last d.j := by omega
    have hz := Bridge.familyReadout_zeta_eq d.W d.P d.N1 d.k l hw i'
    change 0 < (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).zeta (i'.val + 1) t 1
    rw [hz]
    exact hchart i' hlt)
  rw [Fin.val_last] at h
  exact h

/-- The coefficient clauses of the growth step at time `t` on the family readout (positive `a` and
`b`, the rate, slope and eigen ratio windows with tolerance `kEigen εs`), from the same facts on the
state. -/
theorem coeff_conjuncts_of_state (d : LeafData) (l : ℝ) {t : ℝ}
    (hw : Readout.tIn d.pd d.j ≤ t ∧ t ≤ Readout.tB d.pd d.j)
    (hchart : ∀ i : Fin (d.j + 1), i < Fin.last d.j →
      0 < Readings.zeta (Readout.stageSetup d.pd d.j).P (stateAt d l t) i 1)
    (hεs : 0 ≤ d.epsS) {Kγ Ku Ke : ℝ}
    (ha : 0 < Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (stateAt d l t)
      (Fin.last d.j))
    (hb : 0 < Readings.bcoef (Readout.stageSetup d.pd d.j).P (stateAt d l t) (Fin.last d.j))
    (hσ : 0 ≤ sigJ d) (hsin : 0 ≤ Real.sin (sAngG d)) (hN : 0 ≤ NTopG d)
    (hγ : (1 - Kγ * d.epsS) * (sigJ d * Real.sin (sAngG d)) ≤
        Real.sqrt (Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (stateAt d l t)
            (Fin.last d.j) *
          Readings.bcoef (Readout.stageSetup d.pd d.j).P (stateAt d l t) (Fin.last d.j)) ∧
      Real.sqrt (Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (stateAt d l t)
            (Fin.last d.j) *
          Readings.bcoef (Readout.stageSetup d.pd d.j).P (stateAt d l t) (Fin.last d.j)) ≤
        (1 + Kγ * d.epsS) * (sigJ d * Real.sin (sAngG d)))
    (hu : (1 - Ku * d.epsS) * (NTopG d * ‖Readings.zeta (Readout.stageSetup d.pd d.j).P
        (stateAt d l t) (Fin.last d.j)‖ / sigJ d) ≤
        Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (stateAt d l t)
          (Fin.last d.j) ∧
      Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (stateAt d l t) (Fin.last d.j) ≤
        (1 + Ku * d.epsS) * (NTopG d * ‖Readings.zeta (Readout.stageSetup d.pd d.j).P
          (stateAt d l t) (Fin.last d.j)‖ / sigJ d))
    (he : 1 - Ke * d.epsS ≤ (NTopG d / sigJ d) /
        Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (stateAt d l t)
          (Fin.last d.j) ∧
      (NTopG d / sigJ d) /
        Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (stateAt d l t)
          (Fin.last d.j) ≤
        1 + Ke * d.epsS)
    (hKγ : Kγ ≤ d.L.kGamma) (hKu : Ku ≤ d.L.kEigen) (hKe : Ke ≤ d.L.kEigen) :
    0 < (Construction.StageAnalysis.GrowthGoals.famR d l).acoef d.P d.N1 d.k (d.j + 1) t ∧
    0 < (Construction.StageAnalysis.GrowthGoals.famR d l).bcoef d.P d.N1 (d.j + 1) t ∧
    (Window.relTol (d.L.kGamma * d.epsS)).MemScaled
      ((Construction.StageAnalysis.GrowthGoals.famR d l).Gam d.P d.N1 d.k (d.j + 1))
      (Real.sqrt ((Construction.StageAnalysis.GrowthGoals.famR d l).acoef d.P d.N1 d.k (d.j + 1) t *
        (Construction.StageAnalysis.GrowthGoals.famR d l).bcoef d.P d.N1 (d.j + 1) t)) ∧
    (Window.relTol (d.L.kEigen * d.epsS)).MemScaled
      (N d.P d.N1 (d.j + 1) * Real.exp
        ((Construction.StageAnalysis.GrowthGoals.famR d l).rho (d.j + 1) t) /
        (Construction.StageAnalysis.GrowthGoals.famR d l).sigma (d.j + 1 - 1))
      (Real.sqrt ((Construction.StageAnalysis.GrowthGoals.famR d l).bcoef d.P d.N1 (d.j + 1) t /
        (Construction.StageAnalysis.GrowthGoals.famR d l).acoef d.P d.N1 d.k (d.j + 1) t)) ∧
    (Window.relTol (d.L.kEigen * d.epsS)).Mem
      ((N d.P d.N1 (d.j + 1) / (Construction.StageAnalysis.GrowthGoals.famR d l).sigma
          (d.j + 1 - 1)) /
        Real.sqrt ((Construction.StageAnalysis.GrowthGoals.famR d l).bcoef d.P d.N1 (d.j + 1) t /
          (Construction.StageAnalysis.GrowthGoals.famR d l).acoef d.P d.N1 d.k (d.j + 1) t)) := by
  have hA := member_acoef d l hw hchart
  have hB := member_bcoef d l hw
  have hZ := member_zeta d l hw
  have hσ' : (Construction.StageAnalysis.GrowthGoals.famR d l).sigma (d.j + 1 - 1) = sigJ d := by
    rw [Nat.add_sub_cancel]; rfl
  have hχ : Real.exp ((Construction.StageAnalysis.GrowthGoals.famR d l).rho (d.j + 1) t) =
      ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (stateAt d l t) (Fin.last d.j)‖ := by
    unfold SkeletonReadout.rho
    rw [hZ]
    refine Real.exp_log (norm_pos_iff.2 fun h0 ↦ ?_)
    have hb' := hb
    unfold Readings.bcoef at hb'
    rw [h0] at hb'
    simp at hb'
  have hust : Real.sqrt
      ((Construction.StageAnalysis.GrowthGoals.famR d l).bcoef d.P d.N1 (d.j + 1) t /
      (Construction.StageAnalysis.GrowthGoals.famR d l).acoef d.P d.N1 d.k (d.j + 1) t) =
      Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (stateAt d l t)
        (Fin.last d.j) := by
    rw [hA, hB]; rfl
  refine ⟨by rw [hA]; exact ha, by rw [hB]; exact hb, ?_, ?_, ?_⟩
  · rw [member_Gam, GamTopG_eq, hA, hB]
    exact GenRowsH4.relTol_memScaled_mono (mul_le_mul_of_nonneg_right hKγ hεs)
        (mul_nonneg hσ hsin) hγ
  · rw [hust, hσ', hχ, N_eq_NTopG]
    exact GenRowsH4.relTol_memScaled_mono (mul_le_mul_of_nonneg_right hKu hεs)
      (div_nonneg (mul_nonneg hN (norm_nonneg _)) hσ) hu
  · rw [hust, hσ', N_eq_NTopG]
    exact GenRowsH4.relTol_mem_mono (mul_le_mul_of_nonneg_right hKe hεs) he

end GCoeffReadback
end StageAux
end Skeleton
end AffineCore
