/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.PlantBridge
import AffineCore.Skeleton.Framework.PlantFacts

public import AffineCore.Skeleton.Framework.StageAux.Junction
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.StageAux.Bridge
public import AffineCore.Skeleton.Framework.StageAux.Conclusions
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Framework.ODE.Root
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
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
# Smoothness of the readout across a junction

At the end `tb` of stage `n` the readout switches from the trajectory of stage `n` to the old layers
of stage `n + 1`. `glue` is the curve that follows the first up to `tb` and the restriction of the
second after. Without defaults it solves the hold field on an interval around `tb`
(`junction_of_noDefault`), so it is smooth there, and the readout fields `M`, `Minv`, `Θ`, `Ω`, `ζ`
and `phi` are `C^∞` across the junction (`readout_smooth_across`).
-/

public section

noncomputable section

open Set
open BoussinesqBlowup
open scoped ContDiff

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace JunctionInstance

/-- The curve equal to the trajectory of stage `n` up to its end and to the old layers of the
trajectory of stage `n + 1` after. -/
def glue (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) (t : ℝ) :
    StageState (n + 1) :=
  if t ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
    (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th then
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).traj
     (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t
  else StageState.restrict (n + 1) (Nat.le_succ _)
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t)

/-- Without default, the trajectory of stage `n` solves the field at the selected kick on
`[tin, tb]`. -/
private theorem traj_solves_of_noDefault (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (hP : P.Admissible) (hN : ∀ j : ℕ, 1 ≤ j → N P N1 j ≠ 0) (n : ℕ)
    (hlamMax : 0 ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.lamMax)
    (hND : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).NoDefault
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) :
    ODE.SolvesOn ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).fieldAt
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).lam
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th))
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).U
        (Protocol.protocolData W.CS P N1 k).th)
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) := by
  obtain ⟨-, -, -, hsolv, -⟩ := hND
  have hlam : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).lam
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ∈
      Icc 0 (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.lamMax :=
    ODE.leastRoot_mem hlamMax
  exact ODE.flow_solvesOn (ReadoutAlong.uniqueSolutions_protocolData W hP N1 k hN n _ _ _)
      (hsolv _ hlam)

/-- Without defaults at stages `n` and `n + 1`, there is an interval `[a, b]` around `tb` on which
`glue` solves the hold field and stays in the open set of stage `n`. -/
private theorem junction_of_noDefault (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (n : ℕ) (hP : P.Admissible) (hN : ∀ j : ℕ, 1 ≤ j → N P N1 j ≠ 0)
    (hND : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).NoDefault
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      (hlamMax : 0 ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.lamMax)
      (hta : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin ≤
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).ta
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
    (hΓ : 0 < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Gam)
    (hΛ : 0 < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Lam)
    (hND2 : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).NoDefault
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      (hlamMax2 : 0 ≤
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.lamMax)
    (hta2 : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tin <
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).ta
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      (hΓ2 : 0 < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.Gam)
      (hΛ2 : 0 ≤
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.Lam) :
    ∃ a b : ℝ, (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).t1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th < a ∧
      a < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ∧
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th < b ∧
      b ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).ta
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ∧
      ContDiffOn ℝ ∞ (glue W P N1 k n) (Icc a b) ∧
      (∀ t ∈ Ioo a b, HasDerivAt (glue W P N1 k n)
        (StageField.holdField (Protocol.protocolData W.CS P N1 k).pr
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P
          t (glue W P N1 k n t)) t) ∧
      (∀ t ∈ Icc a b, glue W P N1 k n t ∈
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).U
        (Protocol.protocolData W.CS P N1 k).th) ∧
      (∀ t, a ≤ t → ∀ x, (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).lam
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) t x =
        StageField.holdField (Protocol.protocolData W.CS P N1 k).pr
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P t x) := by
  have hpf := ReadoutAlong.profileFacts_protocolData (CS := W.CS) hP N1 k
  have hth := ReadoutAlong.thresholds_protocolData W.CS P N1 k
  have hrpf : Junction.RightProfileFacts (Protocol.protocolData W.CS P N1 k).pr :=
    Junction.rightProfileFacts_of_admissible hP
  have hN1 : ∀ i : Fin (n + 1),
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P.Nlay i ≠ 0 := by
    intro i; rw [ReadoutAlong.stageSetup_P_Nlay]; exact hN _ (Nat.succ_le_succ (Nat.zero_le _))
  have hbl : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.blendLen = 1 :=
    ReadoutDict.inputs_blendLen W P N1 k n
  have hsl : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.steerLen =
      1 + 1 / (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Lam :=
    ReadoutDict.inputs_steerLen W P N1 k n
  have ht1 : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).t1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).ta
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th +
      1 / (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Gam := by
    rfl
  have htb : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).t1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th +
      (1 + 1 / (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Lam) /
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Gam := by
    rfl
  obtain ⟨δ, hδ, hδ1, hZ⟩ :=
    Junction.Zsteer_eq_zero_after_dip hrpf
        (c := (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).clock) hΓ hΛ
    ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).frozenAt
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).lam
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th))
  set T : ℝ := (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).t1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th +
      (1 + (1 - δ) / (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Lam) /
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Gam with hT
  have hTlt : T < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th := by
    rw [hT, htb]
    have :
        (1 +
          (1 - δ) / (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Lam) /
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Gam <
        (1 + 1 / (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Lam) /
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Gam := by
      apply div_lt_div_of_pos_right _ hΓ
      have : (1 - δ) / (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Lam <
          1 / (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Lam :=
        div_lt_div_of_pos_right (by linarith) hΛ
      linarith
    linarith
  have hT1 : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).t1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ≤ T := by
    rw [hT]
    have :
        0 ≤
        (1 +
          (1 - δ) / (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Lam) /
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Gam :=
      div_nonneg (by have := div_nonneg (by linarith : (0 : ℝ) ≤ 1 - δ) hΛ.le; linarith) hΓ.le
    linarith
  set a : ℝ :=
    (T + (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) / 2 with ha
  have haT : T < a := by rw [ha]; linarith
  have hab : a < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th := by
    rw [ha]; linarith
  have hsol1 := traj_solves_of_noDefault W P N1 k hP hN n hlamMax hND
  have hleft :
      ODE.SolvesOn (StageField.holdField (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).U
        (Protocol.protocolData W.CS P N1 k).th) a
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) := by
    refine (hsol1.mono (by linarith [hta, ht1, one_div_pos.2 hΓ]) le_rfl).congr_field
        (fun t ht ↦ ?_)
    exact Junction.field_eq_holdField_after hrpf.eta_one
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P hΓ _ hZ
        (haT.trans ht.1)
      (by change (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).ta
           (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th +
           1 / (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Gam ≤
           t; rw [← ht1]; linarith [ht.1]) _
  have hP2 : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P.plant
      (Mat2.unitAt (Protocol.Readout.stageSetup
        (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.sAngle)
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.Nlay
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1))
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.Gam :=
        Protocol.stageSetup_succ_P (Protocol.protocolData W.CS P N1 k) n
  have hN2 : ∀ i : Fin (n + 2),
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P.Nlay i ≠ 0 := by
    intro i; rw [ReadoutAlong.stageSetup_P_Nlay]; exact hN _ (Nat.succ_le_succ (Nat.zero_le _))
  have hR2 : Protocol.StageSetup.RegularInputs (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)) :=
    { profiles := hpf, thresholds := hth, freq := hN2, Gam_nonneg := hΓ2.le, Lam_nonneg := hΛ2,
      blend_nonneg := by
        have hbl2 :
            (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.blendLen =
            1 := ReadoutDict.inputs_blendLen W P N1 k (n + 1)
        rw [hbl2]; exact div_nonneg zero_le_one hΓ2.le }
  have htatb2 : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).ta
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ≤
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tb
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th := by
    have hsl2 :
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.steerLen =
        1 + 1 / (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.Lam :=
      ReadoutDict.inputs_steerLen W P N1 k (n + 1)
    refine (Protocol.StageSetup.ta_le_t1_of hR2).trans ?_
    change (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ≤
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th +
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.steerLen /
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.Gam
    rw [hsl2]
    have :
        0 ≤
        (1 +
          1 / (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.Lam) /
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.Gam :=
      div_nonneg (by have := one_div_nonneg.2 hΛ2; linarith) hΓ2.le
    linarith
  have hgrow :
      ODE.SolvesOn (StageField.growthField (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).U
        (Protocol.protocolData W.CS P N1 k).th)
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).ta
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) :=
    ((traj_solves_of_noDefault W P N1 k hP hN (n + 1) hlamMax2 hND2).mono le_rfl htatb2).congr_field
      (fun t ht ↦ Protocol.StageSetup.agree_growth_of hR2 _ t _ ht.2.le)
  have hpush :
      ODE.SolvesOn (StageField.holdField (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P) univ
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).ta
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      (fun t ↦ StageState.restrict (n + 1) (Nat.le_succ _)
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t)) := by
    have h := Junction.solvesOn_map (U' := (univ : Set (StageState (n + 1))))
      (w := StageField.holdField (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P)
      (Junction.restrictL (n + 1) (Nat.le_succ _)) hgrow (fun t _ z _ ↦ ?_) (fun _ _ ↦ mem_univ _)
    · simpa only [Junction.restrictL_apply] using h
    · rw [Junction.restrictL_apply, Junction.restrictL_apply, hP2,
          Junction.restrict_growthField_plant]
  have hstart : StageState.restrict (n + 1) (Nat.le_succ _)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tin) =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) := by
    rw [Protocol.traj_tin, Protocol.stageSetup_succ_x0, Protocol.restrict_plantState]
  have hmem_tb : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).traj
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) ∈
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).U
      (Protocol.protocolData W.CS P N1 k).th :=
    hsol1.mem _ ⟨by linarith [hta, ht1, one_div_pos.2 hΓ, hT1, hTlt], le_rfl⟩
  obtain ⟨b, hb, hbU⟩ : ∃ b,
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tin < b ∧
      b ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).ta
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ∧
      ∀ t ∈ Icc (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tin b,
        StageState.restrict (n + 1) (Nat.le_succ _)
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t) ∈
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).U
          (Protocol.protocolData W.CS P N1 k).th := by
    have hcont : ContinuousWithinAt (fun t ↦
        StageState.restrict (n + 1) (Nat.le_succ _)
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t))
        (Icc (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tin
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).ta
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th))
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tin :=
      (hpush.cont _ ⟨le_rfl, hta2.le⟩)
    have hopen :
        IsOpen ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).U
          (Protocol.protocolData W.CS P N1 k).th) := Regularity.isOpen_Uopen hth
    have hev := hcont.preimage_mem_nhdsWithin (hopen.mem_nhds (by rw [hstart]; exact hmem_tb))
    rw [nhdsWithin_Icc_eq_nhdsGE hta2] at hev
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 hev
    refine ⟨min u ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).ta
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
        lt_min hu hta2, min_le_right _ _, fun t ht ↦ ?_⟩
    exact hsub ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  obtain ⟨hb2, hbU⟩ := hbU
  have hright :
      ODE.SolvesOn (StageField.holdField (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).U
        (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) b
      (fun t ↦ StageState.restrict (n + 1) (Nat.le_succ _)
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t)) := by
    have h := hpush.mono le_rfl hb2
    exact { cont := h.cont, derivAt := h.derivAt, mem := fun t ht ↦ hbU t ht }
  have hmatch : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).traj
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) =
      (fun t ↦ StageState.restrict (n + 1) (Nat.le_succ _)
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t))
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) := by
    exact hstart.symm
  have hv : ContDiffOn ℝ ∞ (fun p : ℝ × StageState (n + 1) ↦
      StageField.holdField (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P p.1 p.2)
      (Icc a b ×ˢ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).U
        (Protocol.protocolData W.CS P N1 k).th) :=
    (Regularity.contDiffOn_holdField hth hpf.eta_smooth hN1).mono (fun p hp ↦
      Regularity.mem_W.2 hp.2)
  have happ := hleft.append hright hab.le hb.le hmatch hv.continuousOn
  have hglue :
      (fun t ↦ if t ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th then
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).traj
         (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t
      else StageState.restrict (n + 1) (Nat.le_succ _)
            ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).traj
              (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t)) =
            glue W P N1 k n := rfl
  rw [hglue] at happ
  refine ⟨a, b, hT1.trans_lt haT, hab, hb, hb2, happ.contDiffOn hv, fun t ht ↦ happ.derivAt t ht,
    fun t ht ↦ happ.mem t ht, fun t hat x ↦ ?_⟩
  exact Junction.field_eq_holdField_after hrpf.eta_one
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P hΓ _ hZ
      (haT.trans_le hat)
    (by change (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).ta
         (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th +
         1 / (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Gam ≤
         t; rw [← ht1]; linarith [hT1, haT]) x

/-- The transpose of a `C^∞` matrix curve is `C^∞`. -/
theorem contDiffOn_transpose {s : Set ℝ} {N : ℝ → Mat2} (hN : ContDiffOn ℝ ∞ N s) :
    ContDiffOn ℝ ∞ (fun t ↦ Mat2.transpose (N t)) s := by
  rw [contDiffOn_clm_apply]
  intro v
  rw [contDiffOn_euclidean]
  intro i
  have h : (fun t ↦ (Mat2.transpose (N t)) v i) = fun t ↦
      v 0 * (N t) (e i) 0 + v 1 * (N t) (e i) 1 :=
    funext fun t ↦ Mat2.adjoint_coord (N t) v i
  rw [h]
  have hNe : ContDiffOn ℝ ∞ (fun t ↦ (N t) (e i)) s := (contDiffOn_clm_apply.1 hN) (e i)
  have h0 := (contDiffOn_euclidean.1 hNe) 0
  have h1 := (contDiffOn_euclidean.1 hNe) 1
  exact (contDiffOn_const.mul h0).add (contDiffOn_const.mul h1)

/-- The cotransform of a `C^∞` curve of invertible matrices is `C^∞`. -/
theorem contDiffOn_cotrans_curve {s : Set ℝ} {N : ℝ → Mat2} (hN : ContDiffOn ℝ ∞ N s)
    (hdet : ∀ t ∈ s, Mat2.det (N t) ≠ 0) : ContDiffOn ℝ ∞ (fun t ↦ Mat2.cotrans (N t)) s := by
  rw [contDiffOn_clm_apply]
  intro v
  exact hN.mat2_cotrans contDiffOn_const hdet

/-- Without defaults, the readout fields of the old layers are `C^∞` on an interval around the
junction. -/
private theorem readout_smooth_across_of_noDefault (W : LemmaSWindows) (P : DesignParams)
    (N1 : ℝ) (k : ℕ → ℕ)
    (n : ℕ) (hP : P.Admissible) (hN : ∀ j : ℕ, 1 ≤ j → N P N1 j ≠ 0)
    (hND : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).NoDefault
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      (hlamMax : 0 ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.lamMax)
      (hta : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin ≤
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).ta
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
    (hΓ : 0 < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Gam)
    (hΛ : 0 < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Lam)
    (hND2 : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).NoDefault
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      (hlamMax2 : 0 ≤
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.lamMax)
    (hta2 : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tin <
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).ta
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      (hΓ2 : 0 < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.Gam)
      (hΛ2 : 0 ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.Lam)
    (h0n : (Protocol.protocolData W.CS P N1 k).H0.tin ≤
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
    (hidxL : ∀ t ∈ Ico (Protocol.Readout.tIn
      (Protocol.protocolData W.CS P N1 k) n)
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1)),
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = n)
    (hidxR : ∀ t ∈ Ico (Protocol.Readout.tIn
      (Protocol.protocolData W.CS P N1 k) (n + 1))
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 2)),
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = n + 1) :
    ∃ a b : ℝ, (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).t1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th < a ∧
      a < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ∧
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th < b ∧
      b ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).ta
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ∧
      ContDiffOn ℝ ∞ (Protocol.readout W P N1 k).psi (Icc a b) ∧
      ContDiffOn ℝ ∞ (Protocol.readout W P N1 k).psidot (Icc a b) ∧
      (∀ t ∈ Icc a b, (Protocol.readout W P N1 k).psidot t =
        (StageField.holdField (Protocol.protocolData W.CS P N1 k).pr
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P
          t (glue W P N1 k n t)).psi) ∧
      (∀ t ∈ Ioo a b, HasDerivAt (Protocol.readout W P N1 k).psi
        ((Protocol.readout W P N1 k).psidot t) t) ∧
      ∀ i : Fin (n + 1),
        ContDiffOn ℝ ∞ ((Protocol.readout W P N1 k).M (i.val + 1)) (Icc a b) ∧
        ContDiffOn ℝ ∞ ((Protocol.readout W P N1 k).Minv (i.val + 1)) (Icc a b) ∧
        ContDiffOn ℝ ∞ ((Protocol.readout W P N1 k).Theta (i.val + 1)) (Icc a b) ∧
        ContDiffOn ℝ ∞ ((Protocol.readout W P N1 k).Omega (i.val + 1)) (Icc a b) ∧
        ContDiffOn ℝ ∞ ((Protocol.readout W P N1 k).zeta (i.val + 1)) (Icc a b) := by
  obtain ⟨a, b, h1a, hab, hbb, hb2, hsm, hder, hU, hfield⟩ :=
    junction_of_noDefault W P N1 k n hP hN hND hlamMax hta hΓ hΛ hND2 hlamMax2 hta2 hΓ2 hΛ2
  have hpf := ReadoutAlong.profileFacts_protocolData (CS := W.CS) hP N1 k
  have hth := ReadoutAlong.thresholds_protocolData W.CS P N1 k
  have hN1 : ∀ i : Fin (n + 1),
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P.Nlay i ≠ 0 := by
    intro i; rw [ReadoutAlong.stageSetup_P_Nlay]; exact hN _ (Nat.succ_le_succ (Nat.zero_le _))
  have hN2 : ∀ i : Fin (n + 2),
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P.Nlay i ≠ 0 := by
    intro i; rw [ReadoutAlong.stageSetup_P_Nlay]; exact hN _ (Nat.succ_le_succ (Nat.zero_le _))
  obtain ⟨etIn1, -, -, _, -, etraj1, eP1⟩ :=
    Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) n
  obtain ⟨etIn2, -, -, etB2, -, etraj2, eP2⟩ :=
    Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) (n + 1)
  have hP2 : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P.plant
      (Mat2.unitAt (Protocol.Readout.stageSetup
        (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.sAngle)
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.Nlay
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1))
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.Gam :=
        Protocol.stageSetup_succ_P (Protocol.protocolData W.CS P N1 k) n
  have hR2 : Protocol.StageSetup.RegularInputs (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)) :=
    { profiles := hpf, thresholds := hth, freq := hN2, Gam_nonneg := hΓ2.le, Lam_nonneg := hΛ2,
      blend_nonneg := by
        have hbl2 :
            (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.blendLen =
            1 := ReadoutDict.inputs_blendLen W P N1 k (n + 1)
        rw [hbl2]; exact div_nonneg zero_le_one hΓ2.le }
  have hstart : StageState.restrict (n + 1) (Nat.le_succ _)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tin) =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) := by
    rw [Protocol.traj_tin, Protocol.stageSetup_succ_x0, Protocol.restrict_plantState]
  have hzr : ∀ (x : StageState (n + 2)) (i : Fin (n + 1)),
      Readings.zeta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P
        (StageState.restrict (n + 1) (Nat.le_succ _) x) i =
        Readings.zeta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P x
          i.castSucc := by
    intro x i
    have h := Readings.zeta_restrict (n + 1) (Nat.le_succ _)
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P x i
    rw [hP2, Planting.restrictTo_plant] at h
    rw [hP2]
    exact h
  have hbl : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.blendLen = 1 :=
    ReadoutDict.inputs_blendLen W P N1 k n
  have ht1 : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).t1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).ta
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th +
      1 / (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Gam := by
    rfl
  have htin_a : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n < a := by
    rw [etIn1]; have := one_div_pos.2 hΓ; linarith
  have hta_tb2 : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).ta
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th <
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tb
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th := by
    have hbl2 :
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.blendLen =
        1 := ReadoutDict.inputs_blendLen W P N1 k (n + 1)
    have hsl2 :
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.steerLen =
        1 + 1 / (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.Lam :=
      ReadoutDict.inputs_steerLen W P N1 k (n + 1)
    change (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).ta
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th <
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).ta
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th +
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.blendLen /
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.Gam +
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.steerLen /
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.Gam
    rw [hbl2, hsl2]
    have h1 :
        0 < 1 / (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.Gam :=
      one_div_pos.2 hΓ2
    have h2 :
        0 ≤
        (1 +
          1 / (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.Lam) /
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.Gam :=
      div_nonneg (by have := one_div_nonneg.2 hΛ2; linarith) hΓ2.le
    linarith
  have hdict : ∀ t ∈ Icc a b,
      (Protocol.readout W P N1 k).psi t = (glue W P N1 k n t).psi ∧
      (Protocol.readout W P N1 k).psidot t =
        (StageField.holdField (Protocol.protocolData W.CS P N1 k).pr
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P
          t (glue W P N1 k n t)).psi ∧
      ∀ i : Fin (n + 1), (Protocol.readout W P N1 k).M (i.val + 1) t = (glue W P N1 k n t).M i ∧
        (Protocol.readout W P N1 k).Theta (i.val + 1) t = (glue W P N1 k n t).Theta i ∧
        (Protocol.readout W P N1 k).Omega (i.val + 1) t = (glue W P N1 k n t).Omega i ∧
        (Protocol.readout W P N1 k).zeta (i.val + 1) t =
          Readings.zeta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P
          (glue W P N1 k n t) i := by
    intro t ht
    have hH0 : (Protocol.protocolData W.CS P N1 k).H0.tin ≤ t := h0n.trans (htin_a.le.trans ht.1)
    rcases lt_or_ge t ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
        (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.protocolData W.CS P N1 k).th) with hlt | hge
    · have hg : glue W P N1 k n t =
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
          t := ite_eq_left hlt.le
      have hidx := hidxL t ⟨htin_a.le.trans ht.1, by rw [etIn2]; exact hlt⟩
      rw [hg]
      refine ⟨by rw [← etraj1]; exact Bridge.readout_psi_eq W P N1 k hH0 hidx, ?_, fun i ↦ ?_⟩
      · rw [Bridge.readout_psidot_eq W P N1 k hH0 hidx, etraj1, hfield t ht.1]
      · rw [← etraj1, ← eP1]
        exact ⟨Bridge.readout_M_eq W P N1 k hidx i, Bridge.readout_Theta_eq W P N1 k hidx i,
          Bridge.readout_Omega_eq W P N1 k hidx i, Bridge.readout_zeta_eq W P N1 k hidx i⟩
    · have hg : glue W P N1 k n t =
          StageState.restrict (n + 1) (Nat.le_succ _)
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).traj
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t) := by
        by_cases h : t ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        · have heq : t = (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
              (Protocol.protocolData W.CS P N1 k).pr
              (Protocol.protocolData W.CS P N1 k).th := le_antisymm h hge
          change (if t ≤ _ then _ else _) = _
          rw [ite_eq_left h, heq]
          exact hstart.symm
        · exact ite_eq_right h
      have hidx := hidxR t ⟨by rw [etIn2]; exact hge, by
        rw [Protocol.tIn_succ, etB2]
        exact lt_of_le_of_lt (ht.2.trans hb2) hta_tb2⟩
      rw [hg]
      refine ⟨by rw [← etraj2]; exact Bridge.readout_psi_eq W P N1 k hH0 hidx, ?_, fun i ↦ ?_⟩
      · rw [Bridge.readout_psidot_eq W P N1 k hH0 hidx, etraj2,
          Protocol.StageSetup.agree_growth_of hR2 _ t _ (ht.2.trans hb2), hP2,
          ← Junction.restrict_growthField_plant, StageState.psi_restrict]
      · rw [← etraj2, hzr]
        have hz := Bridge.readout_zeta_eq W P N1 k hidx i.castSucc
        rw [Fin.val_castSucc, eP2] at hz
        exact ⟨Bridge.readout_M_eq W P N1 k hidx i.castSucc,
            Bridge.readout_Theta_eq W P N1 k hidx i.castSucc,
          Bridge.readout_Omega_eq W P N1 k hidx i.castSucc, hz⟩
  have hgraph : ContDiffOn ℝ ∞ (fun t ↦ (t, glue W P N1 k n t)) (Icc a b) :=
    contDiffOn_id.prodMk hsm
  have hmaps : MapsTo (fun t ↦ (t, glue W P N1 k n t)) (Icc a b)
      (Regularity.W (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P
        (Protocol.protocolData W.CS P N1 k).th) :=
    fun t ht ↦ Regularity.mem_W.2 (hU t ht)
  have hhold :=
    (Regularity.contDiffOn_holdField (pr := (Protocol.protocolData W.CS P N1 k).pr)
        hth hpf.eta_smooth hN1).comp hgraph hmaps
  refine ⟨a, b, h1a, hab, hbb, hb2, ?_, ?_, fun t ht ↦ (hdict t ht).2.1, fun t ht ↦ ?_,
    fun i ↦ ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (Regularity.contDiff_psi.comp_contDiffOn hgraph).congr (fun t ht ↦ (hdict t ht).1)
  · exact (contDiff_fst.comp_contDiffOn hhold).congr (fun t ht ↦ (hdict t ht).2.1)
  · have hd := StageState.hasDerivAt_psi (hder t ht)
    have hev : (Protocol.readout W P N1 k).psi =ᶠ[nhds t] fun s ↦ (glue W P N1 k n s).psi :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ (hdict s ⟨hs.1.le, hs.2.le⟩).1
    rw [(hdict t ⟨ht.1.le, ht.2.le⟩).2.1]
    exact hd.congr_of_eventuallyEq hev
  · exact ((Regularity.contDiff_M i).comp_contDiffOn hgraph).congr (fun t ht ↦
        ((hdict t ht).2.2 i).1)
  · have hM : ContDiffOn ℝ ∞ ((Protocol.readout W P N1 k).M (i.val + 1)) (Icc a b) :=
      ((Regularity.contDiff_M i).comp_contDiffOn hgraph).congr (fun t ht ↦ ((hdict t ht).2.2 i).1)
    have hdet : ∀ t ∈ Icc a b, Mat2.det ((Protocol.readout W P N1 k).M (i.val + 1) t) ≠ 0 := by
      intro t ht
      rw [((hdict t ht).2.2 i).1]
      exact Regularity.det_ne hth (hmaps ht) i
    exact contDiffOn_transpose (contDiffOn_cotrans_curve hM hdet)
  · exact ((Regularity.contDiff_Theta i).comp_contDiffOn hgraph).congr (fun t ht ↦
        ((hdict t ht).2.2 i).2.1)
  · exact ((Regularity.contDiff_Omega i).comp_contDiffOn hgraph).congr (fun t ht ↦
        ((hdict t ht).2.2 i).2.2.1)
  · exact ((Regularity.contDiffOn_zeta hth i).comp hgraph hmaps).congr (fun t ht ↦
        ((hdict t ht).2.2 i).2.2.2)

/-- Where the readout covector is `C^∞` with nonzero vertical component, its tilt `phi` is `C^∞`. -/
theorem readout_phi_smooth (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (j : ℕ)
    {s : Set ℝ} (hζ : ContDiffOn ℝ ∞ ((Protocol.readout W P N1 k).zeta j) s)
    (hz2 : ∀ t ∈ s, ((Protocol.readout W P N1 k).zeta j t) 1 ≠ 0) :
      ContDiffOn ℝ ∞ ((Protocol.readout W P N1 k).phi j) s := by
  have hne : ∀ t ∈ s, (Protocol.readout W P N1 k).zeta j t ≠ 0 :=
    fun t ht h ↦ hz2 t ht (by rw [h]; rfl)
  have hu : ContDiffOn ℝ ∞ (fun t ↦ (Mat2.unitVec ((Protocol.readout W P N1 k).zeta j t)) 0) s :=
    (hζ.mat2_unitVec hne).r2_coord 0
  intro t ht
  have hnorm : ‖Mat2.unitVec ((Protocol.readout W P N1 k).zeta j t)‖ = 1 :=
    ReadoutDict.norm_unitVec_of_ne_zero (hne t ht)
  have h1 : (Mat2.unitVec ((Protocol.readout W P N1 k).zeta j t)) 1 ≠ 0 := by
    rw [ReadoutDict.unitVec_apply]
    exact div_ne_zero (hz2 t ht) (norm_ne_zero_iff.2 (hne t ht))
  have hsq : (Mat2.unitVec ((Protocol.readout W P N1 k).zeta j t)) 0 ^ 2 < 1 := by
    have h := normSq_coord (Mat2.unitVec ((Protocol.readout W P N1 k).zeta j t))
    rw [hnorm, one_pow] at h
    have : 0 < (Mat2.unitVec ((Protocol.readout W P N1 k).zeta j t)) 1 ^ 2 := by positivity
    linarith
  have hlt : (Mat2.unitVec ((Protocol.readout W P N1 k).zeta j t)) 0 ≠ 1 := fun h ↦ by
    rw [h] at hsq; norm_num at hsq
  have hgt : (Mat2.unitVec ((Protocol.readout W P N1 k).zeta j t)) 0 ≠ -1 := fun h ↦ by
    rw [h] at hsq; norm_num at hsq
  have h := (Real.contDiffAt_arcsin hgt hlt (n := ∞)).comp_contDiffWithinAt t (hu t ht)
  change ContDiffWithinAt ℝ ∞ (fun t ↦
      Real.arcsin ((Mat2.unitVec ((Protocol.readout W P N1 k).zeta j t)) 0)) s t
  exact h

/-- From the stage conclusions, the readout fields of the old layers are `C^∞` on an interval around
the junction. -/
theorem readout_smooth_across (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ)
    {D : Protocol.StageSetup.StageRunData (n + 1)} (hP : P.Admissible)
    (hN : ∀ j : ℕ, 1 ≤ j → N P N1 j ≠ 0)
    (hND : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).NoDefault
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      (hlamMax : 0 ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.lamMax)
      (hta : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin ≤
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).ta
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
    (hΓ : 0 < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Gam)
    (hΛ : 0 < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Lam)
    (hC : Protocol.StageSetup.StageConclusions (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)) D)
    (hΓ2 : 0 < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.Gam)
    (hΛ2 : 0 ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.Lam)
    (h0n : (Protocol.protocolData W.CS P N1 k).H0.tin ≤
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
    (hidxL : ∀ t ∈ Ico (Protocol.Readout.tIn
      (Protocol.protocolData W.CS P N1 k) n)
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1)),
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = n)
    (hidxR : ∀ t ∈ Ico (Protocol.Readout.tIn
      (Protocol.protocolData W.CS P N1 k) (n + 1))
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 2)),
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = n + 1) :
    ∃ a b : ℝ, (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).t1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th < a ∧
      a < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ∧
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th < b ∧
      b ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).ta
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ∧
      ContDiffOn ℝ ∞ (Protocol.readout W P N1 k).psi (Icc a b) ∧
      ContDiffOn ℝ ∞ (Protocol.readout W P N1 k).psidot (Icc a b) ∧
      (∀ t ∈ Icc a b, (Protocol.readout W P N1 k).psidot t =
        (StageField.holdField (Protocol.protocolData W.CS P N1 k).pr
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P
          t (glue W P N1 k n t)).psi) ∧
      (∀ t ∈ Ioo a b, HasDerivAt (Protocol.readout W P N1 k).psi
        ((Protocol.readout W P N1 k).psidot t) t) ∧
      ∀ i : Fin (n + 1),
        ContDiffOn ℝ ∞ ((Protocol.readout W P N1 k).M (i.val + 1)) (Icc a b) ∧
        ContDiffOn ℝ ∞ ((Protocol.readout W P N1 k).Minv (i.val + 1)) (Icc a b) ∧
        ContDiffOn ℝ ∞ ((Protocol.readout W P N1 k).Theta (i.val + 1)) (Icc a b) ∧
        ContDiffOn ℝ ∞ ((Protocol.readout W P N1 k).Omega (i.val + 1)) (Icc a b) ∧
        ContDiffOn ℝ ∞ ((Protocol.readout W P N1 k).zeta (i.val + 1)) (Icc a b) :=
  readout_smooth_across_of_noDefault W P N1 k n hP hN hND hlamMax hta hΓ hΛ hC.noDefault
    (hC.lam_mem.1.le.trans hC.lam_mem.2) (tin_lt_ta hC) hΓ2 hΛ2 h0n hidxL hidxR

end JunctionInstance
end StageAux
end Skeleton
end AffineCore
