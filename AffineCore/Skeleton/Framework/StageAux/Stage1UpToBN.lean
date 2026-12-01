/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.Stage1UpToB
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
# Lemma S (b) up to the second planting

`b_upTo_two`: with the times of the first stage ordered, a positive first rate and Proposition 4.7,
Lemma S (b) holds up to `tIn 2`.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1UpToBN

/-- Lemma S (b) up to `tIn 2`, from the order of the first stage times, `Gam 1 > 0` and Proposition
4.7. -/
theorem b_upTo_two (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (hP : P.Admissible)
    (htimes : (Protocol.readout W P N1 k).tIn 1 < (Protocol.readout W P N1 k).tA 1 ∧
      (Protocol.readout W P N1 k).tA 1 < (Protocol.readout W P N1 k).tOne 1 ∧
      (Protocol.readout W P N1 k).tOne 1 < (Protocol.readout W P N1 k).tB 1 ∧
      (Protocol.readout W P N1 k).tB 1 = (Protocol.readout W P N1 k).tIn 2)
    (hΓ : 0 < (Protocol.readout W P N1 k).Gam P N1 k 1)
    (h47 : StageAnalysis.FirstStageGrowth P N1 k (Protocol.readout W P N1 k)) :
    StageAnalysis.TimelineUpTo W P ε N1 k (Protocol.readout W P N1 k)
      ((Protocol.readout W P N1 k).tIn 2) := by
  have hT1 : (Protocol.readout W P N1 k).tIn 1 = 1 := Bridge.readout_tIn_one W P N1 k
  have eΓ : (Protocol.readout W P N1 k).Gam P N1 k 1 =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).inp.Gam :=
    ReadoutDict.readout_Gam_succ W P N1 k 0
  have eΛ : SkeletonReadout.Lam P N1 k 1 = P.Lambda1 := by rfl
  have hbl : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).inp.blendLen = 1 :=
    ReadoutDict.inputs_blendLen W P N1 k 0
  have hsl : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).inp.steerLen =
      1 + 1 / (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).inp.Lam :=
    ReadoutDict.inputs_steerLen W P N1 k 0
  have hΛ0 : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).inp.Lam =
      P.Lambda1 := Stage1Run.inp0_Lam W P N1 k
  have eA : (Protocol.readout W P N1 k).tA 1 =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).ta
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th := by
    rw [Bridge.readout_tA_succ]; rfl
  have eO : (Protocol.readout W P N1 k).tOne 1 =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th := by
    rw [Bridge.readout_tOne_succ]; rfl
  have eB : (Protocol.readout W P N1 k).tB 1 =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th :=
    Bridge.readout_tB_succ W P N1 k 0
  refine ⟨hT1, fun m hm hpb ↦ ?_, fun _ ↦ ?_, fun m hm hpb ↦
      (Stage1UpToB.not_plantedBefore_two _ hm hpb).elim⟩
  · rcases Nat.lt_or_ge m 2 with hm1 | hm2
    swap
    · exact (Stage1UpToB.not_plantedBefore_two _ hm2 hpb).elim
    have hm_eq : m = 1 := by omega
    subst hm_eq
    refine ⟨htimes.1, htimes.2.1, htimes.2.2.1, htimes.2.2.2, hΓ,
        by rw [eΛ]; exact hP.Lambda1_pos, ?_, ?_⟩
    · rw [eO, eA, eΓ]
      change (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).ta
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th +
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).inp.blendLen /
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).inp.Gam = _
      rw [hbl, one_div]
    · rw [eB, eO, eΓ, eΛ]
      change (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th +
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).inp.steerLen /
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).inp.Gam = _
      rw [hsl, hΛ0, div_eq_mul_inv, one_div, mul_comm]
  · rw [h47.2.1, hT1]

end Stage1UpToBN
end StageAux
end Skeleton
end AffineCore
