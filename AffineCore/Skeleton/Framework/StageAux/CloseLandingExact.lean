/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.SteerAlong
public import AffineCore.Skeleton.Framework.StageAux.Conclusions
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
public import AffineCore.Skeleton.Framework.ReadoutDict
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
# The new layer lands exactly flat

At the end of the steer the horizontal component of the top covector equals the prescribed value
`Zsteer` (`zeta1_top_landed_eq_Zsteer`), because the steer control is built to track it. At `tb` the
blend step `η` has reached one and the kick bump has ended, so `Zsteer (tb) = 0` and the layer lands
with `ζ 0 = 0` (`zeta1_top_landed`).
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace CloseLandingExact

open Protocol Protocol.StageSetup

/-- From the stage conclusions and the profile facts, the horizontal component of the top covector
at `tb` equals the steer prescription `Zsteer` there. -/
private theorem zeta1_top_landed_eq_Zsteer {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} {D : StageRunData m} (hC : StageConclusions pr th S D)
    (hpr : Regularity.ProfileFacts pr) (hη1 : ∀ s : ℝ, 1 ≤ s → pr.eta s = 1)
    (hΓ : 0 < S.inp.Gam) (hΛ : 0 ≤ S.inp.Lam) (hz2 : 0 ≤ th.z2Lo) (hblend : 1 ≤ S.inp.blendLen)
    (hsteer : 0 ≤ S.inp.steerLen) :
    Readings.zeta S.P (S.traj pr th (S.tb pr th)) (Fin.last m) 0 =
      StageField.Zsteer pr S.clock (S.frozenAt pr th (S.lam pr th)) (S.tb pr th) := by
  have hl := lam_mem_Icc hC
  have hta_t1 : S.ta pr th ≤ S.t1 pr th :=
    ta_le_t1_of_nonneg pr th S (div_nonneg (zero_le_one.trans hblend) hΓ.le)
  have ht1_tb : S.t1 pr th ≤ S.tb pr th := t1_le_tb_of_nonneg pr th S (div_nonneg hsteer hΓ.le)
  have htin_t1 : S.tin ≤ S.t1 pr th := (tin_lt_ta hC).le.trans hta_t1
  have hx : ODE.SolvesOn (S.fieldAt pr th (S.lam pr th)) (S.U th) (S.t1 pr th) (S.tb pr th)
      (S.family pr th (S.lam pr th)) :=
    (hC.family_solves _ hl).mono htin_t1 le_rfl
  have h0 : S.family pr th (S.lam pr th) (S.t1 pr th) = S.preSteer pr th (S.t1 pr th) :=
    hC.family_eq_pre _ hl ⟨htin_t1, le_rfl⟩
  have hω : ∀ t ∈ Ioo (S.t1 pr th) (S.tb pr th),
      StageField.omega1 pr S.clock (S.frozenAt pr th (S.lam pr th)) t = 0 := by
    intro t ht
    refine SteerAlong.omega1_eq_zero_steer hη1 (c := S.clock) hΓ ?_
    change S.ta pr th + 1 / S.inp.Gam ≤ t
    have h1 : S.ta pr th + 1 / S.inp.Gam ≤ S.t1 pr th := by
      change S.ta pr th + 1 / S.inp.Gam ≤ S.ta pr th + S.inp.blendLen / S.inp.Gam
      have := div_le_div_of_nonneg_right hblend hΓ.le
      linarith
    exact h1.trans ht.1.le
  rw [hC.traj_eq]
  exact SteerAlong.zeta1_eq_Zsteer hpr hΓ.le hΛ hz2 hx h0 hω (S.tb pr th) ⟨ht1_tb, le_rfl⟩

/-- For an admissible design, the horizontal component of the top covector of every stage is zero at
the end `tb` of the stage. -/
theorem zeta1_top_landed (W : LemmaSWindows) {P : DesignParams} (hP : P.Admissible) (N1 : ℝ)
    (k : ℕ → ℕ) (j : ℕ) {D : StageRunData j}
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) j) D)
    (hΓ : 0 < (Readout.inputs (protocolData W.CS P N1 k) j).Gam)
    (hΛ : 0 < (Readout.inputs (protocolData W.CS P N1 k) j).Lam) :
    Readings.zeta (Readout.stageSetup (protocolData W.CS P N1 k) j).P
      ((Readout.stageSetup (protocolData W.CS P N1 k) j).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) j).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)) (Fin.last j) 0 = 0 := by
  have hz2 : 0 ≤ (protocolData W.CS P N1 k).th.z2Lo :=
    (ReadoutAlong.thresholds_protocolData W.CS P N1 k).z2
  have hblend : 1 ≤ (Readout.stageSetup (protocolData W.CS P N1 k) j).inp.blendLen := by rfl
  have hsteer : 0 ≤ (Readout.stageSetup (protocolData W.CS P N1 k) j).inp.steerLen := by
    change 0 ≤ (Readout.inputs (protocolData W.CS P N1 k) j).steerLen
    rw [ReadoutDict.inputs_steerLen]
    positivity
  rw [zeta1_top_landed_eq_Zsteer hC (ReadoutAlong.profileFacts_protocolData hP N1 k) hP.eta_one hΓ
    hΛ.le hz2 hblend hsteer]
  exact ReadoutDict.Zsteer_at_tb W P N1 k j hP.eta_one hP.eta2_support hΓ hΛ _

end CloseLandingExact
end StageAux
end Skeleton
end AffineCore
