/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.ClosureGlue
import AffineCore.Skeleton.Framework.StageAux.HypHTransport
import AffineCore.Skeleton.Framework.StageAux.RunGlue
import AffineCore.Skeleton.Framework.StageAux.SteerWedgeGlue
import AffineCore.Skeleton.Framework.InstanceFacts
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
# The head of the steer step

The facts that every clause of step S uses at a family member of stage `n + 2`, collected in
`HeadKit` and proved by `headKit_of`: (H) on the protocol readout, regular inputs, the order of the
times, the kick in its range, positive rates and tilts, the solution of the stage field at the kick,
its agreement with the pre-steer up to `t1`, and a nonzero top covector with positive vertical
component. The lemmas before it transport (H) from the family member to the protocol readout.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace SteerPrescriptionHead

open Protocol Protocol.StageSetup StageAnalysis

/-- (H) at stage `n + 2` on a family member gives the clock law of the protocol up to `n + 1`. -/
private theorem clockLaw_of_member (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) (lam : ℝ)
    (hH : hypH W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 2) lam) (n + 2)) :
    SchedClockLaw W P N1 (Protocol.readout W P N1 k).sigma (n + 1) := by
  have hHH := hH.1
  refine ⟨hHH.sigma_zero, fun j hj1 hjn ↦ ⟨hHH.sigma_pos j (by omega), ?_, ?_⟩⟩
  · exact (hHH.clock_all j hj1 (by omega)).1
  · exact (hHH.clock_all j hj1 (by omega)).2

/-- (H) on a family member, with valid windows and the schedule, gives `tIn < tB` at layer
`n + 2`. -/
private theorem tIn_lt_tB_of_member (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) (lam : ℝ) (hW : W.Valid)
    (hsched : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma)
    (hH : hypH W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 2) lam) (n + 2)) :
    (Protocol.readout W P N1 k).tIn (n + 2) < (Protocol.readout W P N1 k).tB (n + 2) := by
  set S := Protocol.readout W P N1 k
  set pd := Protocol.protocolData W.CS P N1 k
  have hσpos : ∀ j : ℕ, j < n + 2 → 0 < S.sigma j := fun j hj ↦ hH.1.sigma_pos j hj
  obtain ⟨-, -, -, -, hS5, -, -, -, -, hS10, -⟩ :=
    hsched (n + 2) (clockLaw_of_member W L P ε εs N1 k n lam hH)
  have hGam0 : 0 < S.Gam P N1 k (n + 2) := (hS10.2 (n + 2) (by omega) le_rfl).1
  have hLam : 0 < SkeletonReadout.Lam P N1 k (n + 2) := by
    have hL5 := hS5.1 (n + 2) (by omega) le_rfl
    unfold SkeletonReadout.Lam steerRate
    rw [ite_eq_right (by omega)]
    exact hL5.1
  have hinpGam : (Protocol.Readout.inputs pd (n + 1)).Gam = S.Gam P N1 k (n + 2) :=
    (ReadoutDict.readout_Gam_succ W P N1 k (n + 1)).symm
  have hinpBl : (Protocol.Readout.inputs pd (n + 1)).blendLen = 1 := by rfl
  have hinpSt : (Protocol.Readout.inputs pd (n + 1)).steerLen =
      1 + 1 / steerRate P (n + 2) (logGain P N1 k (n + 2)) := by rfl
  have hinpHor : (Protocol.Readout.inputs pd (n + 1)).horizon = W.CS / S.sigma n := by
    rw [ReadoutDict.inputs_eq_scheduleOf]
    unfold Protocol.scheduleOf
    dsimp only
    rw [ite_eq_right (by omega), Nat.add_sub_cancel]
  have hsteerRate :
      steerRate P (n + 2) (logGain P N1 k (n + 2)) = SkeletonReadout.Lam P N1 k (n + 2) := rfl
  have hhor' : 0 ≤ (Protocol.Readout.inputs pd (n + 1)).horizon := by
    rw [hinpHor]
    exact div_nonneg (by linarith [hW.CS_gt]) (hσpos n (by omega)).le
  have hbl' : 0 ≤ (Protocol.Readout.inputs pd (n + 1)).blendLen /
      (Protocol.Readout.inputs pd (n + 1)).Gam := by
    rw [hinpBl, hinpGam]; exact div_nonneg zero_le_one hGam0.le
  have hst : 0 < (Protocol.Readout.inputs pd (n + 1)).steerLen /
      (Protocol.Readout.inputs pd (n + 1)).Gam := by
    rw [hinpSt, hinpGam, hsteerRate]; positivity
  have hwin := Bridge.tIn_le_tB pd (n + 1) hhor' hbl' hst.le
  rw [← Bridge.readout_tIn_succ, ← Bridge.readout_tA_succ, ← Bridge.readout_tOne_succ,
    ← Bridge.readout_tB_succ] at hwin
  have htb : S.tB (n + 2) = S.tOne (n + 2) +
      (Protocol.Readout.inputs pd (n + 1)).steerLen / (Protocol.Readout.inputs pd (n + 1)).Gam := by
    rfl
  rw [htb]
  linarith [hwin.1, hwin.2.1]

/-- (H) on a family member gives `tIn (n + 2) ≥ 1`. -/
private theorem one_le_tIn_of_member (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) (lam : ℝ)
    (h : hypH W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 2) lam) (n + 2)) :
    1 ≤ (Protocol.readout W P N1 k).tIn (n + 2) := by
  have H := h.1
  have tIn_lt : ∀ j, 1 ≤ j → j < n + 2 →
      (Protocol.readout W P N1 k).tIn j < (Protocol.readout W P N1 k).tIn (j + 1) := by
    intro j hj hjm
    obtain ⟨a, b, c, d⟩ := H.times j hj hjm
    have d' : (Protocol.readout W P N1 k).tB j = (Protocol.readout W P N1 k).tIn (j + 1) := d
    rw [← d']; exact a.trans (b.trans c)
  have tIn_le : ∀ m : ℕ, 1 ≤ m → m ≤ n + 2 →
      (Protocol.readout W P N1 k).tIn 1 ≤ (Protocol.readout W P N1 k).tIn m := by
    intro m hm hmn
    induction m with
    | zero => omega
    | succ m ih =>
        rcases Nat.lt_or_ge 1 (m + 1) with hlt | hge
        · exact (ih (by omega) (by omega)).trans (tIn_lt m (by omega) (by omega)).le
        · rw [show m + 1 = 1 by omega]
  have h1 : (Protocol.readout W P N1 k).tIn 1 = 1 := H.tIn_one
  rw [← h1]
  exact tIn_le (n + 2) (by omega) le_rfl

/-- (H) on a family member with `tIn < tB` puts `tIn (n + 2)` in protocol stage `n + 1`. -/
private theorem stageIndex_tIn_of_member (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) (lam : ℝ)
    (h : hypH W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 2) lam) (n + 2))
    (hlt : (Protocol.readout W P N1 k).tIn (n + 2) < (Protocol.readout W P N1 k).tB (n + 2)) :
    Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      ((Protocol.readout W P N1 k).tIn (n + 2)) =
      n + 1 := by
  have H := h.1
  have tIn_lt : ∀ j, 1 ≤ j → j < n + 2 →
      (Protocol.readout W P N1 k).tIn j < (Protocol.readout W P N1 k).tIn (j + 1) := by
    intro j hj hjm
    obtain ⟨a, b, c, d⟩ := H.times j hj hjm
    have d' : (Protocol.readout W P N1 k).tB j = (Protocol.readout W P N1 k).tIn (j + 1) := d
    rw [← d']; exact a.trans (b.trans c)
  have tIn_le : ∀ i l : ℕ, 1 ≤ i → i ≤ l → l ≤ n + 2 →
      (Protocol.readout W P N1 k).tIn i ≤ (Protocol.readout W P N1 k).tIn l := by
    intro i l hi hil hl
    induction l with
    | zero => omega
    | succ l ih =>
        rcases Nat.lt_or_ge i (l + 1) with hlt' | hge
        · exact (ih (by omega) (by omega)).trans (tIn_lt l (by omega) (by omega)).le
        · rw [le_antisymm hil hge]
  refine stageIndex_eq_of_chain (Protocol.protocolData W.CS P N1 k) (fun i hi ↦ ?_) ?_
  · rw [← Bridge.readout_tIn_succ]
    exact tIn_le (i + 1) (n + 2) (by omega) (by omega) le_rfl
  · rw [← Bridge.readout_tIn_succ, ← Bridge.readout_tB_eq_tIn_succ]
    exact hlt

/-- (H) at stage `n + 2` on a family member gives (H) on the protocol readout. -/
private theorem hypH_loop_of_member (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) (lam : ℝ) (hW : W.Valid)
    (hsched : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma)
    (hH : hypH W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 2) lam) (n + 2)) :
    hypH W L P ε εs N1 k (Protocol.readout W P N1 k) (n + 2) :=
  HypHTransport.hypH_readout_of_familyReadout W L P ε εs N1 k (by omega) lam
    (by rw [show n + 2 - 1 = n + 1 from rfl]
        exact stageIndex_tIn_of_member W L P ε εs N1 k n lam hH
          (tIn_lt_tB_of_member W L P ε εs N1 k n lam hW hsched hH))
    (one_le_tIn_of_member W L P ε εs N1 k n lam hH) hH

/-- With regular inputs and no default in the runs, every member of the landing family agrees with
the pre-steer on `[tin, t1]`. -/
private theorem family_eqOn_preSteer_of_runs {pr : SteerProfiles} {th : StageField.Thresholds}
    {m : ℕ} {S : StageSetup m} (H : RegularInputs pr th S) (hnd : NoDefaultRuns pr th S)
    (h1b : S.t1 pr th ≤ S.tb pr th) {l : ℝ} (hl : l ∈ Icc 0 S.inp.lamMax) :
    EqOn (S.family pr th l) (S.preSteer pr th) (Icc S.tin (S.t1 pr th)) := by
  have hsol : ODE.SolvesOn (S.fieldAt pr th l) (S.U th) S.tin (S.tb pr th) (S.family pr th l) :=
    ODE.flow_solvesOn (RunGlue.uniqueSolutions_fieldAt H l _ _) (hnd.2.2.2 l hl)
  have hfam : ODE.SolvesOn (S.preField pr th) (S.U th) S.tin (S.t1 pr th) (S.family pr th l) :=
    (hsol.mono le_rfl h1b).congr_field (fun t ht ↦ agree_free_of H l t _ ht.2.le)
  have h0 : S.family pr th l S.tin = S.x0 := ODE.flow_self
  intro t ht
  exact (ODE.flow_eqOn (RunGlue.uniqueSolutions_preField H S.tin (S.t1 pr th)) hfam h0 ht).symm

/-- Along a solution of the stage field at `lam`, the newest covector of the family readout is
nonzero with positive vertical component on `[tIn, tB]`. -/
private theorem zeta_top_facts (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ)
    (lam : ℝ)
    (hsol : ODE.SolvesOn
      ((Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th lam)
      ((Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).U
        (Protocol.protocolData W.CS P N1 k).th)
      (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tin
      ((Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th lam)) :
    ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn (n + 2)) ((Protocol.readout W P N1 k).tB (n + 2)),
      (Protocol.familyReadout W P N1 k (n + 2) lam).zeta (n + 2) t ≠ 0 ∧
        0 < ((Protocol.familyReadout W P N1 k (n + 2) lam).zeta (n + 2) t) 1 := by
  set pd := Protocol.protocolData W.CS P N1 k
  intro t ht
  have ht' : t ∈ Icc (Readout.stageSetup pd (n + 1)).tin
      ((Readout.stageSetup pd (n + 1)).tb pd.pr pd.th) := by
    rw [Bridge.readout_tIn_succ, Bridge.readout_tB_succ, (Bridge.stage_times_eq pd (n + 1)).1,
      (Bridge.stage_times_eq pd (n + 1)).2.2.2.1] at ht
    exact ht
  have hw : Readout.tIn pd (n + 1) ≤ t ∧ t ≤ Readout.tB pd (n + 1) := by
    rw [Bridge.readout_tIn_succ, Bridge.readout_tB_succ] at ht; exact ht
  have hz : (Protocol.familyReadout W P N1 k (n + 2) lam).zeta (n + 2) t =
      Readings.zeta (Readout.stageSetup pd (n + 1)).P
        ((Readout.stageSetup pd (n + 1)).family pd.pr pd.th lam t) (Fin.last (n + 1)) := by
    have h := Bridge.familyReadout_zeta_eq W P N1 k lam hw (Fin.last (n + 1))
    rw [Fin.val_last] at h
    exact h
  have hth := Protocol.thresholdsOfRecord_nonneg
  have hU := SteerWedgeGlue.det_ne_and_chart_of_mem_U (hsol.mem t ht') hth.det hth.z2
      (Fin.last (n + 1))
  have hlen : 0 < ‖Readings.zeta (Readout.stageSetup pd (n + 1)).P
      ((Readout.stageSetup pd (n + 1)).family pd.pr pd.th lam t) (Fin.last (n + 1))‖ :=
    hth.len.trans_lt ((hsol.mem t ht') (Fin.last (n + 1))).2.1
  refine ⟨?_, ?_⟩
  · rw [hz]; exact norm_pos_iff.1 hlen
  · rw [hz]; exact hU.2 (by simp [Fin.val_last])

/-- The common facts of step S at a family member with kick `lam`, up to `t'` in its steer. -/
structure HeadKit (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs N1 : ℝ)
    (k : ℕ → ℕ) (n : ℕ) (lam t' : ℝ) : Prop where
  /-- (H) at stage `n + 2` on the protocol readout. -/
  hHS : hypH W L P ε εs N1 k (Protocol.readout W P N1 k) (n + 2)
  /-- The inputs of stage `n + 1` are regular. -/
  H : RegularInputs (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
    (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1))
  /-- The input growth rate is positive. -/
  hΓinp : 0 < (Readout.inputs (Protocol.protocolData W.CS P N1 k) (n + 1)).Gam
  /-- The blend length is at least `1`. -/
  hbl : 1 ≤ (Readout.inputs (Protocol.protocolData W.CS P N1 k) (n + 1)).blendLen
  /-- The steer starts before it ends. -/
  h1b : (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).t1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ≤
    (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tb
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
  /-- `tIn ≤ tOne ≤ tB` for the protocol stage. -/
  hordR : Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1) ≤
      Readout.tOne (Protocol.protocolData W.CS P N1 k) (n + 1) ∧
    Readout.tOne (Protocol.protocolData W.CS P N1 k) (n + 1) ≤
      Readout.tB (Protocol.protocolData W.CS P N1 k) (n + 1)
  /-- `tIn ≤ tA ≤ tOne < tB` on the readout. -/
  hord : (Protocol.readout W P N1 k).tIn (n + 2) ≤ (Protocol.readout W P N1 k).tA (n + 2) ∧
    (Protocol.readout W P N1 k).tA (n + 2) ≤ (Protocol.readout W P N1 k).tOne (n + 2) ∧
    (Protocol.readout W P N1 k).tOne (n + 2) < (Protocol.readout W P N1 k).tB (n + 2)
  /-- The kick lies in `[0, lamMax]` of the readout. -/
  hlamS : lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 2))
  /-- The kick lies in `[0, lamMax]` of the inputs. -/
  hlamI : lam ∈ Icc 0 (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.lamMax
  /-- The growth rate is positive. -/
  hGam : 0 < (Protocol.readout W P N1 k).Gam P N1 k (n + 2)
  /-- The steering rate is positive. -/
  hLam : 0 < SkeletonReadout.Lam P N1 k (n + 2)
  /-- The tilt lies in `(0, 1/2]`. -/
  hsTilt : 0 < (Protocol.readout W P N1 k).sTilt P N1 k (n + 2) ∧
    (Protocol.readout W P N1 k).sTilt P N1 k (n + 2) ≤ 1 / 2
  /-- `sin s > 0`. -/
  hsin : 0 < sinTilt P N1 k (Protocol.readout W P N1 k) (n + 2)
  /-- The clock `σ_{n+1}` is positive. -/
  hσ : 0 < (Protocol.readout W P N1 k).sigma (n + 1)
  /-- The family member solves the stage field at `lam` on `[tin, tb]`. -/
  hsol : ODE.SolvesOn
      ((Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th lam)
      ((Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).U
        (Protocol.protocolData W.CS P N1 k).th)
      (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tin
      ((Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th lam)
  /-- The family member agrees with the pre-steer on `[tin, t1]`. -/
  hpre : EqOn
      ((Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th lam)
      ((Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).preSteer
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      (Icc (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tin
        ((Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).t1
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th))
  /-- The newest covector is nonzero with positive vertical component on `[tIn, tB]`. -/
  hzeta :
    ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn (n + 2)) ((Protocol.readout W P N1 k).tB (n + 2)),
      (Protocol.familyReadout W P N1 k (n + 2) lam).zeta (n + 2) t ≠ 0 ∧
        0 < ((Protocol.familyReadout W P N1 k (n + 2) lam).zeta (n + 2) t) 1
  /-- `t'` lies in the steer `[tOne, tB]`. -/
  ht' : (Protocol.readout W P N1 k).tOne (n + 2) ≤ t' ∧ t' ≤ (Protocol.readout W P N1 k).tB (n + 2)

/-- The head kit at a family member, from valid windows, an admissible design, small `εs`, the
schedule, no default, (H) on the family member, `t' ∈ [tOne, tB]` and the kick in range. -/
theorem headKit_of (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs N1 : ℝ)
    (k : ℕ → ℕ) (n : ℕ) (lam t' : ℝ) (hW : W.Valid) (hP : P.Admissible)
    (hsmall : SmallEnough W L P ε εs)
    (hsched : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma)
    (hnd : NoDefaultRuns (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)))
    (hH : hypH W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 2) lam) (n + 2))
    (ht1 : (Protocol.familyReadout W P N1 k (n + 2) lam).tOne (n + 2) ≤ t')
    (ht2 : t' ≤ (Protocol.familyReadout W P N1 k (n + 2) lam).tB (n + 2))
    (hlam : lam ∈ Icc 0 ((Protocol.familyReadout W P N1 k (n + 2) lam).lamMax P N1 k (n + 2))) :
    HeadKit W L P ε εs N1 k n lam t' := by
  set pd := Protocol.protocolData W.CS P N1 k
  have hHS := hypH_loop_of_member W L P ε εs N1 k n lam hW hsched hH
  obtain ⟨hσ1, hΓ, hs, hsin, hLam, hord1, hord2, hord3, hord4⟩ :=
    ClosureGlue.stage_kit W L P ε εs N1 k n hsmall hsched hHS
  obtain ⟨H, hΓinp, h1b, -, -, _⟩ :=
    ClosureGlue.stage_setup_kit W L P ε εs N1 k n hW hP hsmall hsched hHS
  have hlamS : lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 2)) := hlam
  have hlamI : lam ∈ Icc 0 (Readout.stageSetup pd (n + 1)).inp.lamMax := by
    change lam ∈ Icc 0 (Readout.inputs pd (n + 1)).lamMax
    rw [← ReadoutDict.readout_lamMax_succ W P N1 k (n + 1)]; exact hlamS
  have hbl : (Readout.inputs pd (n + 1)).blendLen = 1 := by rfl
  have hsol : ODE.SolvesOn ((Readout.stageSetup pd (n + 1)).fieldAt pd.pr pd.th lam)
      ((Readout.stageSetup pd (n + 1)).U pd.th) (Readout.stageSetup pd (n + 1)).tin
      ((Readout.stageSetup pd (n + 1)).tb pd.pr pd.th)
        ((Readout.stageSetup pd (n + 1)).family pd.pr pd.th lam) :=
    ODE.flow_solvesOn (RunGlue.uniqueSolutions_fieldAt H lam _ _) (hnd.2.2.2 lam hlamI)
  have hordR : Readout.tIn pd (n + 1) ≤ Readout.tOne pd (n + 1) ∧
      Readout.tOne pd (n + 1) ≤ Readout.tB pd (n + 1) := by
    rw [← Bridge.readout_tIn_succ, ← Bridge.readout_tOne_succ, ← Bridge.readout_tB_succ]
    exact ⟨hord1.trans hord2, (hord3.trans hord4).le⟩
  exact
    { hHS := hHS
      H := H
      hΓinp := hΓinp
      hbl := by rw [hbl]
      h1b := h1b
      hordR := hordR
      hord := ⟨hord1, hord2, hord3.trans hord4⟩
      hlamS := hlamS
      hlamI := hlamI
      hGam := hΓ
      hLam := hLam
      hsTilt := hs
      hsin := hsin
      hσ := hσ1
      hsol := hsol
      hpre := family_eqOn_preSteer_of_runs H hnd h1b hlamI
      hzeta := zeta_top_facts W P N1 k n lam hsol
      ht' := ⟨ht1, ht2⟩ }

end SteerPrescriptionHead
end StageAux
end Skeleton
end AffineCore
