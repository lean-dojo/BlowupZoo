/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.StageAux.InitGeneric
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.Conclusions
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
# The selected family readout at the end of a stage

`Rsel d` is the family readout of stage `j + 1` at the selected kick. At `tB` its top covector is
that of the stage trajectory at `tb` (`Rsel_top_at_tB`), and `tB = tOne + (1 + 1/Λ) / Γ`. Used to
read the log gain of the stage.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GainAtFamily

open Protocol Protocol.StageSetup Leaves StageAnalysis

/-- The protocol data of leaf data `d` is `protocolData W.CS P N1 k`. -/
theorem pd_eq (d : LeafData) : d.pd = protocolData d.W.CS d.P d.N1 d.k := by rfl

/-- With positive rates `Γ` and `Λ`, `ta ≤ tb` for stage `j`. -/
theorem ta_le_tb_inst (d : LeafData) (hΓ : 0 < (Readout.inputs d.pd d.j).Gam)
    (hΛ : 0 < (Readout.inputs d.pd d.j).Lam) :
    (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th ≤
      (Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th := by
  have hb : 1 ≤ (Readout.stageSetup d.pd d.j).inp.blendLen := by rfl
  have hs : 0 ≤ (Readout.stageSetup d.pd d.j).inp.steerLen := by
    change 0 ≤ (Readout.inputs (protocolData d.W.CS d.P d.N1 d.k) d.j).steerLen
    rw [ReadoutDict.inputs_steerLen]
    have : 0 < (Readout.inputs (protocolData d.W.CS d.P d.N1 d.k) d.j).Lam := hΛ
    positivity
  exact (ta_le_t1_of_nonneg _ _ _ (div_nonneg (zero_le_one.trans hb) hΓ.le)).trans
    (t1_le_tb_of_nonneg _ _ _ (div_nonneg hs hΓ.le))

/-- The family readout of stage `j + 1` at the selected kick. -/
abbrev Rsel (d : LeafData) : SkeletonReadout :=
  familyReadout d.W d.P d.N1 d.k (d.j + 1) (Readout.lam d.pd d.j)

/-- The readout end time is `tB = tOne + (1 + 1/Λ) / Γ`. -/
theorem tB_eq_tOne_add (d : LeafData) :
    d.S.tB (d.j + 1) =
      d.S.tOne (d.j + 1) + (1 + (SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1))⁻¹) /
        d.S.Gam d.P d.N1 d.k (d.j + 1) := by
  have hb : d.S.tB (d.j + 1) = (Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th := by rfl
  have h1 : d.S.tOne (d.j + 1) = (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th := by rfl
  have hd := ReadoutDict.tb_sub_t1 d.W d.P d.N1 d.k d.j
  have hΓ : d.S.Gam d.P d.N1 d.k (d.j + 1) = (Readout.inputs d.pd d.j).Gam :=
    ReadoutDict.readout_Gam_succ d.W d.P d.N1 d.k d.j
  have hΛ : SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1) = (Readout.inputs d.pd d.j).Lam :=
    ReadoutDict.readout_Lam_succ d.W d.P d.N1 d.k d.j
  rw [hb, h1, hΓ, hΛ, inv_eq_one_div]
  change (Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th -
      (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th =
      (1 + 1 / (Readout.inputs d.pd d.j).Lam) / (Readout.inputs d.pd d.j).Gam at hd
  linarith

/-- At `tB` the top covector of `Rsel d` is the top covector of the stage trajectory at `tb`. -/
theorem Rsel_top_at_tB (d : LeafData) {D : StageRunData d.j}
    (hΓ : 0 < (Readout.inputs d.pd d.j).Gam) (hΛ : 0 < (Readout.inputs d.pd d.j).Lam)
    (hC : StageSetup.StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j) D) :
    (Rsel d).Omega (d.j + 1) (d.S.tB (d.j + 1)) =
        ((Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th
          ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)).Omega (Fin.last d.j) ∧
      (Rsel d).Theta (d.j + 1) (d.S.tB (d.j + 1)) =
        ((Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th
          ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)).Theta (Fin.last d.j) ∧
      (Rsel d).zeta (d.j + 1) (d.S.tB (d.j + 1)) =
        Readings.zeta (Readout.stageSetup d.pd d.j).P
          ((Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th
            ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)) (Fin.last d.j) := by
  have htB : d.S.tB (d.j + 1) = Readout.tB d.pd d.j := by rfl
  have hw :
      Readout.tIn d.pd d.j ≤ Readout.tB d.pd d.j ∧ Readout.tB d.pd d.j ≤ Readout.tB d.pd d.j :=
    ⟨((tin_lt_ta hC).le.trans (ta_le_tb_inst d hΓ hΛ)), le_rfl⟩
  simp only [pd_eq] at hC hw htB ⊢
  have h1 := Bridge.familyReadout_Omega_eq d.W d.P d.N1 d.k
    (Readout.lam (protocolData d.W.CS d.P d.N1 d.k) d.j) hw (Fin.last d.j)
  have h2 := Bridge.familyReadout_Theta_eq d.W d.P d.N1 d.k
    (Readout.lam (protocolData d.W.CS d.P d.N1 d.k) d.j) hw (Fin.last d.j)
  have h3 := Bridge.familyReadout_zeta_eq d.W d.P d.N1 d.k
    (Readout.lam (protocolData d.W.CS d.P d.N1 d.k) d.j) hw (Fin.last d.j)
  rw [Fin.val_last] at h1 h2 h3
  rw [InitGeneric.stageOut_P_eq] at h3
  unfold Rsel
  simp only [pd_eq]
  rw [htB, h1, h2, h3, hC.traj_eq]
  exact ⟨rfl, rfl, rfl⟩

end GainAtFamily
end StageAux
end Skeleton
end AffineCore
