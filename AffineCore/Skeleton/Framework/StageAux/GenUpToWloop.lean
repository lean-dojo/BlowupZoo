/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Along
import AffineCore.Skeleton.Construction.OrderChoice
import AffineCore.Skeleton.Framework.StageAux.CloseTimes
import AffineCore.Skeleton.Framework.StageAux.FamilyAtLam

import AffineCore.Skeleton.Leaves.R05
import AffineCore.Skeleton.Statement.StageAnalysis.Induction
import AffineCore.Skeleton.Framework.StageAux.CloseStep
import AffineCore.Skeleton.Framework.StageAux.UpToGlue
public import AffineCore.Skeleton.Framework.StageAux.FrameBelow
import AffineCore.Skeleton.Framework.StageAux.PsidotWindow
import AffineCore.Skeleton.Framework.StageAux.JunctionInstance
import AffineCore.Skeleton.Framework.StageAux.ClosureGlue
import AffineCore.Skeleton.Framework.StageAux.GenUpToWwPoint
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.PlantFacts
import AffineCore.Skeleton.Framework.PlantBridge
import AffineCore.Skeleton.Framework.InstanceFacts
import AffineCore.Skeleton.Framework.Regularity
import AffineCore.Skeleton.Framework.StageAux.GenUpToWramp
import AffineCore.Skeleton.Proofs.StageAnalysis.HoldTimeline
import AffineCore.Skeleton.Framework.StageAux.GenUpToB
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
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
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
# Lemma S (loop) across a generic stage

The loop part of Lemma S states the stage equations along the readout: each flow map solves
`M' = Dbelow M` from the identity, `ζ = M^{-T} p`, `Θ' = a Ω`, `Ω' = b Θ`, the seed and the planted
direction, and the control laws for `psidot` on the growth, blend, steer and hold windows, with
`σ² = |Gbelow|` at each landing. `loop_continue` extends its induction form `LoopEquationsUpTo`
across stage `j + 1`. The control laws come from the definition of the control and the selected
family (`law_G`, `law_Bl`, `law_S`, `law_hold`), and the derivative laws from the stage trajectory,
glued across the planting time of the new stage (`hjunc_of_standing`, `derivs_win_of_pieces`).
-/

public section

noncomputable section

open Set Topology
open BoussinesqBlowup
open scoped ContDiff

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GenUpToWloop

open Protocol Protocol.StageSetup Leaves StageAnalysis

/-- The loop clauses of layer `j` on `[tIn j, T)`: `M' = Dbelow M`, `ζ = M^{-T} p`, `Θ' = a Ω` and
`Ω' = b Θ` within the window. -/
def LayerWin (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (T : ℝ) (j : ℕ) :
    Prop :=
  (∀ t ∈ Ico (S.tIn j) T,
      HasDerivWithinAt (S.M j) ((S.Dbelow P N1 k j t).comp (S.M j t)) (Ico (S.tIn j) T) t ∧
      S.zeta j t = Mat2.transpose (S.Minv j t) (S.p j) ∧
      HasDerivWithinAt (S.Theta j) (S.acoef P N1 k j t * S.Omega j t) (Ico (S.tIn j) T) t ∧
      HasDerivWithinAt (S.Omega j) (S.bcoef P N1 j t * S.Theta j t) (Ico (S.tIn j) T) t) ∧
  (S.tIn j ≤ T ∧
    ContinuousOn (fun t ↦ S.Dbelow P N1 k j t) (Icc (S.tIn j) T) ∧
    ContinuousOn (S.M j) (Icc (S.tIn j) T) ∧
    (∀ t ∈ Ioo (S.tIn j) T, HasDerivAt (S.M j) ((S.Dbelow P N1 k j t).comp (S.M j t)) t) ∧
    S.M j (S.tIn j) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))

/-- `LoopEquationsUpTo` up to `tB m` from the clauses of the layers, the planting data, the control
laws on the four windows of stage `m` and `σ_m² = |Gbelow (tB m)|`. -/
private theorem loop_upTo_tB_of_parts {C : HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} (H : HypH C P N1 k S m)
    (hnew : S.tIn m < S.tA m ∧ S.tA m < S.tOne m ∧ S.tOne m < S.tB m ∧ S.tB m = S.tIn (m + 1))
    (hprev : LoopEquationsUpTo P N1 k S (S.tIn m))
    (hMid : S.M m (S.tIn m) = ContinuousLinearMap.id ℝ R2)
    (hseed : S.Theta m (S.tIn m) = thetaSeed P N1 k m)
    (hp : S.p m = Mat2.unitAt (S.sTilt P N1 k m))
    (hwin : ∀ j : ℕ, 1 ≤ j → j ≤ m → LayerWin P N1 k S (S.tB m) j)
    (hG : ∀ t ∈ S.Gwin m, S.psidot t = S.feedback P N1 k (m - 1) t)
    (hBl : ∀ t ∈ S.Blwin m, S.psidot t =
      (1 - S.etaBlend P N1 k m t) * S.feedback P N1 k (m - 1) t +
        S.etaBlend P N1 k m t * S.feedback P N1 k m t)
    (hSw : ∀ t ∈ S.Swin m, S.psidot t = S.feedback P N1 k m t - S.Zdot P N1 k m t / (S.zeta m t) 1)
    (hhold : ∀ n : ℕ, n + 1 = m →
      ∀ t ∈ Icc (S.tB n) (S.tA (n + 1)), S.psidot t = S.feedback P N1 k n t)
    (hclock : S.sigma m ^ 2 = ‖S.Gbelow P N1 k (m + 1) (S.tB m)‖) :
    LoopEquationsUpTo P N1 k S (S.tB m) := by
  obtain ⟨hL, hψ, hS⟩ := hprev
  refine ⟨fun j hj hpb ↦ ?_, hψ, fun n hn hpb ↦ ?_⟩
  · have hjm : j ≤ m := (UpToGlue.plantedBefore_tB_iff_of_hypH H hnew).1 hpb
    rcases Nat.lt_or_ge j m with hlt | hge
    · obtain ⟨h1, -, h3, h4, -⟩ := hL j hj ((UpToGlue.plantedBefore_tIn_iff_of_hypH H).2 hlt)
      exact ⟨h1, (hwin j hj hjm).1, h3, h4, (hwin j hj hjm).2⟩
    · obtain rfl : j = m := le_antisymm hjm hge
      exact ⟨hMid, (hwin j hj le_rfl).1, hseed, hp, (hwin j hj le_rfl).2⟩
  · have hnm : n ≤ m := (UpToGlue.plantedBefore_tB_iff_of_hypH H hnew).1 hpb
    rcases Nat.lt_or_ge n m with hlt | hge
    · obtain ⟨g1, g2, g3, g4, g5⟩ := hS n hn ((UpToGlue.plantedBefore_tIn_iff_of_hypH H).2 hlt)
      refine ⟨g1, g2, g3, fun hpb1 ↦ ?_, g5⟩
      have hn1 : n + 1 ≤ m := (UpToGlue.plantedBefore_tB_iff_of_hypH H hnew).1 hpb1
      rcases Nat.lt_or_ge (n + 1) m with hlt1 | hge1
      · exact g4 ((UpToGlue.plantedBefore_tIn_iff_of_hypH H).2 hlt1)
      · exact hhold n (le_antisymm hn1 hge1)
    · obtain rfl : n = m := le_antisymm hnm hge
      refine ⟨hG, hBl, hSw, fun hpb1 ↦ ?_, hclock⟩
      have := (UpToGlue.plantedBefore_tB_iff_of_hypH H hnew).1 hpb1
      omega

/-- `LoopEquationsUpTo` up to `T` gives the frame hypotheses `FramesUpTo` for the layers planted
before `T`. -/
private theorem framesUpTo_of_loop {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    {T : ℝ} {n : ℕ} (h : LoopEquationsUpTo P N1 k S T) (hpb : PlantedBefore S T n) :
    FramesUpTo S P N1 k n T :=
  fun j hj hjn ↦ (h.1 j hj (GenUpToB.plantedBefore_of_le hpb hjn)).2.2.2.2

/-- `FramesUpTo` gives for each layer the continuity of `Dbelow` and `M`, `M' = Dbelow M` and
`M (tIn j) = id`. -/
private theorem frameWin_of_frames {S : SkeletonReadout} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {n : ℕ} {T : ℝ} (h : FramesUpTo S P N1 k n T) {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    (∀ t ∈ Ico (S.tIn j) T,
      HasDerivWithinAt (S.M j) ((S.Dbelow P N1 k j t).comp (S.M j t)) (Ico (S.tIn j) T) t) ∧
    (S.tIn j ≤ T ∧
      ContinuousOn (fun t ↦ S.Dbelow P N1 k j t) (Icc (S.tIn j) T) ∧
      ContinuousOn (S.M j) (Icc (S.tIn j) T) ∧
      (∀ t ∈ Ioo (S.tIn j) T, HasDerivAt (S.M j) ((S.Dbelow P N1 k j t).comp (S.M j t)) t) ∧
      S.M j (S.tIn j) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨hT, hD, hM, hderiv, h0⟩ := h j hj hjn
  refine ⟨fun t ht ↦ ?_, hT, hD, hM, hderiv, h0⟩
  rcases eq_or_lt_of_le ht.1 with heq | hlt
  · subst heq
    have hD' : ContinuousWithinAt (fun s ↦ (S.Dbelow P N1 k j s).comp (S.M j s)) (Ioo (S.tIn j) T)
        (S.tIn j) :=
      (((hD _ (left_mem_Icc.2 hT)).clm_comp (hM _ (left_mem_Icc.2 hT))).mono
        Ioo_subset_Icc_self)
    exact (FrameBelow.hasDerivWithinAt_Ici_of_Ioo ht.2
      ((hM _ (left_mem_Icc.2 hT)).mono Ioo_subset_Icc_self) hD' hderiv).mono (fun s hs ↦ hs.1)
  · exact (hderiv t ⟨hlt, ht.2⟩).hasDerivWithinAt

/-- For leaf data in standing with the facts up to `tIn (j + 1)`, the selected kick and the root,
`FramesUpTo` holds up to `tB (j + 1)` with the new layer. -/
private theorem frames_new (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j))
    (hSch : SchedFacts d.P d.N1 d.k d.S (d.j + 1))
    (hidxB : Readout.stageIndex d.pd (Readout.tIn d.pd (d.j + 1)) = d.j + 1)
    (hF : ReadoutFactsUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tIn (d.j + 1)))
    (sel : CloseInstancesC.SelectedAt d (d.j + 1))
    (hroot : Root d.W d.L d.P d.epsS d.N1 d.k (d.j + 1)) :
    FramesUpTo d.S d.P d.N1 d.k (d.j + 1) (d.S.tB (d.j + 1)) := by
  have hm : 2 ≤ d.j + 1 := by have := hst.one_le; omega
  have hreg : RegularInputs d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j) := by
    have h := CloseInstancesC.regularInputs_at d hst hm le_rfl
    rwa [Nat.add_sub_cancel] at h
  have hσ : 0 < d.S.sigma d.j := hst.hH.sigma_pos d.j (by omega)
  have hCS0 : 0 < d.W.CS := zero_lt_one.trans hst.hW.CS_gt
  have hΓ' : 0 ≤ (Readout.inputs d.pd (d.j + 1)).Gam := by
    have h := ReadoutDict.readout_Gam_succ d.W d.P d.N1 d.k (d.j + 1)
    exact le_of_lt (h ▸ hSch.Gam_pos)
  have hΛ' : 0 ≤ (Readout.inputs d.pd (d.j + 1)).Lam := by
    have h := ReadoutDict.readout_Lam_succ d.W d.P d.N1 d.k (d.j + 1)
    exact le_of_lt (h ▸ hSch.Lam_pos)
  have hh' : 0 ≤ (Readout.inputs d.pd (d.j + 1)).horizon := by
    have h := StageAnalysis.HoldTimelineStatement.inputs_horizon d.W d.P d.N1 d.k d.j
    rw [show Readout.inputs d.pd (d.j + 1) =
      Readout.inputs (protocolData d.W.CS d.P d.N1 d.k) (d.j + 1) from rfl, h]
    exact div_nonneg hCS0.le hσ.le
  have hpsidot := PsidotWindow.psidot_continuousOn_window d hst hC hidxB hreg hΓ' hΛ' hh'
  have hprevF : FramesUpTo d.S d.P d.N1 d.k d.j (d.S.tIn (d.j + 1)) :=
    framesUpTo_of_loop hF.loop
      ((UpToGlue.plantedBefore_tIn_iff_of_hypH hst.hH).2 (Nat.lt_succ_self d.j))
  exact FrameBelow.framesUpTo_extend d hst hC sel hroot hpsidot hprevF

/-- The readout covector is `ζ_j = Minv_jᵀ p_j` at every time. -/
private theorem coherence (d : LeafData) (j : ℕ) (t : ℝ) :
    d.S.zeta j t = Mat2.transpose (d.S.Minv j t) (d.S.p j) := by
  change Mat2.cotrans _ _ = Mat2.transpose (Mat2.transpose (Mat2.cotrans _)) _
  unfold Mat2.transpose
  rw [ContinuousLinearMap.adjoint_adjoint]
  rfl

/-- The planted unit vector of the new layer is `unitAt s` for its tilt. -/
private theorem new_p (d : LeafData) :
    d.S.p (d.j + 1) = Mat2.unitAt (d.S.sTilt d.P d.N1 d.k (d.j + 1)) := by
  change (Protocol.readout d.W d.P d.N1 d.k).p (d.j + 1) =
    Mat2.unitAt ((Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k (d.j + 1))
  rw [Bridge.readout_p_succ, ReadoutDict.readout_sTilt_succ]
  unfold Readout.pCov Readout.inputs
  rw [(Bridge.stage_times_eq _ _).2.2.2.2.2.2]
  rcases Nat.eq_zero_or_eq_succ_pred d.j with h | h <;> rw [h]
  · rw [stageSetup_zero_P, Planting.p_plant_last]
  · rw [stageSetup_succ_P, Planting.p_plant_last]

/-- For leaf data in standing the flow map of the new layer is the identity at its planting time. -/
private theorem new_M_tIn (d : LeafData) (hst : GenStanding d) :
    d.S.M (d.j + 1) (d.S.tIn (d.j + 1)) = ContinuousLinearMap.id ℝ R2 := by
  obtain ⟨j', e⟩ : ∃ j', d.j = j' + 1 := ⟨d.j - 1, by have := hst.one_le; omega⟩
  have hidx : Readout.stageIndex (protocolData d.W.CS d.P d.N1 d.k)
      (Readout.tIn (protocolData d.W.CS d.P d.N1 d.k) d.j) = d.j :=
    (hst.idx d.j (Nat.lt_succ_self _)).2
  change (Protocol.readout d.W d.P d.N1 d.k).M (d.j + 1)
    ((Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1)) = _
  rw [Bridge.readout_tIn_succ]
  have h := Bridge.readout_M_eq d.W d.P d.N1 d.k hidx (Fin.last d.j)
  rw [Fin.val_last] at h
  rw [h, (Bridge.stage_times_eq _ _).2.2.2.2.2.1, ← stageSetup_tin,
    traj_tin]
  revert hidx h
  rw [e]
  intro _ _
  rw [stageSetup_succ_x0, M_plantState_last]

/-- For leaf data in standing the new layer starts with `Θ = thetaSeed`. -/
private theorem new_Theta_tIn (d : LeafData) (hst : GenStanding d) :
    d.S.Theta (d.j + 1) (d.S.tIn (d.j + 1)) = thetaSeed d.P d.N1 d.k (d.j + 1) := by
  obtain ⟨j', e⟩ : ∃ j', d.j = j' + 1 := ⟨d.j - 1, by have := hst.one_le; omega⟩
  have hidx : Readout.stageIndex (protocolData d.W.CS d.P d.N1 d.k)
      (Readout.tIn (protocolData d.W.CS d.P d.N1 d.k) d.j) = d.j :=
    (hst.idx d.j (Nat.lt_succ_self _)).2
  change (Protocol.readout d.W d.P d.N1 d.k).Theta (d.j + 1)
    ((Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1)) = _
  rw [Bridge.readout_tIn_succ]
  have h := Bridge.readout_Theta_eq d.W d.P d.N1 d.k hidx (Fin.last d.j)
  rw [Fin.val_last] at h
  rw [h, (Bridge.stage_times_eq _ _).2.2.2.2.2.1, ← stageSetup_tin,
    traj_tin, ← GenUpToWramp.inp_seed_eq d.W d.P d.N1 d.k d.j]
  revert hidx h
  rw [e]
  intro _ _
  rw [stageSetup_succ_x0, Theta_plantState_last]

/-- At the selected kick, on the growth window `psidot` is the feedback of layer `j`. -/
private theorem law_G (d : LeafData) (sel : CloseInstancesC.SelectedAt d (d.j + 1)) :
    ∀ t ∈ d.S.Gwin (d.j + 1), d.S.psidot t = d.S.feedback d.P d.N1 d.k (d.j + 1 - 1) t :=
  sel.control_sel

/-- At the selected kick, on the hold `[tB j, tA (j + 1)]` `psidot` is the feedback of layer `j`. -/
private theorem law_hold (d : LeafData) (hst : GenStanding d)
    (sel : CloseInstancesC.SelectedAt d (d.j + 1)) :
    ∀ t ∈ Icc (d.S.tB d.j) (d.S.tA (d.j + 1)), d.S.psidot t = d.S.feedback d.P d.N1 d.k d.j t := by
  obtain ⟨j', e⟩ : ∃ j', d.j = j' + 1 := ⟨d.j - 1, by have := hst.one_le; omega⟩
  have h := sel.control_sel
  rw [Nat.add_sub_cancel] at h
  intro t ht
  refine h t ⟨?_, ht.2⟩
  have eb : d.S.tB d.j = d.S.tIn (d.j + 1) := by
    change (Protocol.readout d.W d.P d.N1 d.k).tB d.j =
      (Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1)
    rw [e, Bridge.readout_tB_eq_tIn_succ]
  exact eb ▸ ht.1

/-- From the upper instances, `σ_{j+1}² = |Gbelow|` at `tB (j + 1)`. -/
private theorem clock_new (d : LeafData) (up : CloseInstancesB.UpperAt d (d.j + 1)) :
    d.S.sigma (d.j + 1) ^ 2 = ‖d.S.Gbelow d.P d.N1 d.k (d.j + 1 + 1) (d.S.tB (d.j + 1))‖ := by
  have h := up.clockStep
  simp only [ClockStep] at h
  exact h.2.2.2.2.1.1

/-- For leaf data in standing the derivative of the steer prescription vanishes at `tB`. -/
private theorem gl_Zdot_tB (d : LeafData) (hst : GenStanding d) :
    d.S.Zdot d.P d.N1 d.k (d.j + 1) (d.S.tB (d.j + 1)) = 0 := by
  unfold LeafData.S
  have hΓ : 0 < (Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k (d.j + 1) := hst.sched.Gam_pos
  have hΛ : 0 < SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1) := hst.sched.Lam_pos
  have hGam := ReadoutDict.readout_Gam_succ d.W d.P d.N1 d.k d.j
  have htb : (Protocol.readout d.W d.P d.N1 d.k).tB (d.j + 1) -
      (Protocol.readout d.W d.P d.N1 d.k).tOne (d.j + 1) =
      (1 + 1 / SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1)) /
        (Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k (d.j + 1) := by
    rw [StageAnalysis.HoldTimelineStatement.tB d.W d.P d.N1 d.k d.j, ← hGam]
    unfold SkeletonReadout.Lam
    ring
  have h1 : (Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k (d.j + 1) *
      ((Protocol.readout d.W d.P d.N1 d.k).tB (d.j + 1) -
        (Protocol.readout d.W d.P d.N1 d.k).tOne (d.j + 1)) =
      1 + (SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1))⁻¹ := by grind
  have h2 : SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1) *
      (Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k (d.j + 1) *
      ((Protocol.readout d.W d.P d.N1 d.k).tB (d.j + 1) -
        (Protocol.readout d.W d.P d.N1 d.k).tOne (d.j + 1) -
        ((Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k (d.j + 1))⁻¹) = 1 := by grind
  have hη : deriv d.P.eta (1 + (SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1))⁻¹) = 0 := by
    have hy : (1 : ℝ) < 1 + (SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1))⁻¹ :=
      lt_add_of_pos_right _ (inv_pos.2 hΛ)
    have hev : d.P.eta =ᶠ[nhds (1 + (SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1))⁻¹)]
        fun _ ↦ (1 : ℝ) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hy) fun y hy ↦ hst.hP.eta_one y (le_of_lt hy)
    rw [hev.deriv_eq, deriv_const]
  have hη2 : deriv d.P.eta2 1 = 0 := by
    have h1' : (1 : ℝ) ∉ tsupport d.P.eta2 := fun h ↦ by
      have := hst.hP.eta2_support h
      exact absurd this.2 (lt_irrefl _)
    rw [(notMem_tsupport_iff_eventuallyEq.mp h1').deriv_eq]
    exact deriv_const 1 0
  unfold SkeletonReadout.Zdot SkeletonReadout.ZdotAt
  rw [h1, h2, hη, hη2]
  ring

/-- On the steer window, `psidot = feedback - Zdot / ζ_1` for the new layer. -/
private theorem law_S (d : LeafData) (hst : GenStanding d) (hCS : CloseStatements)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j))
    (hT : CloseStep.TimesFacts d.C d.P d.N1 d.k d.S (d.j + 1))
    (hSch : SchedFacts d.P d.N1 d.k d.S (d.j + 1))
    (hidxB : Readout.stageIndex d.pd (Readout.tIn d.pd (d.j + 1)) = d.j + 1)
    (lv : CloseInstancesB.LiveAt d (d.j + 1)) (lo : CloseInstances.LowerAt d (d.j + 1))
    (up : CloseInstancesB.UpperAt d (d.j + 1)) (hfal : FamilyAtLam d.W d.P d.N1 d.k (d.j + 1)) :
    ∀ t ∈ d.S.Swin (d.j + 1), d.S.psidot t =
      d.S.feedback d.P d.N1 d.k (d.j + 1) t -
        d.S.Zdot d.P d.N1 d.k (d.j + 1) t / (d.S.zeta (d.j + 1) t) 1 := by
  intro t ht
  rcases eq_or_lt_of_le ht.2 with heq | hlt
  · rw [heq, GenUpToWwPoint.psidot_tB_eq_feedback_of_standing d hst hCS hC hT
      hSch hidxB, gl_Zdot_tB d hst, zero_div, sub_zero]
  obtain ⟨n, e⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by have := hst.one_le; omega⟩
  obtain ⟨hA, hOne, hB, -⟩ := hT.times_new
  have hND := lv.noDefault
  have hH := CloseInstances.hypH_top d hst
  have hclo := lo.clos
  have hroot := up.root
  rw [e] at hND hH hclo hroot hfal ht hlt hA hOne hB ⊢
  rw [show n + 1 + 1 - 1 = n + 1 from rfl] at hND
  have hfam := (ClosureGlue.controls_of_head_family d.W d.L d.P d.eps d.epsS d.N1 d.k n hst.hW
    hst.hP hst.hsmall hst.hschedF hND hH hclo hroot).1 t ht
  have hIcc : t ∈ Icc (d.S.tIn (n + 1 + 1)) (d.S.tB (n + 1 + 1)) :=
    ⟨(hA.trans hOne).le.trans ht.1, ht.2⟩
  have hOneIcc : d.S.tOne (n + 1 + 1) ∈ Icc (d.S.tIn (n + 1 + 1)) (d.S.tB (n + 1 + 1)) :=
    ⟨(hA.trans hOne).le, hB.le⟩
  have hzOne : (Protocol.familyReadout d.W d.P d.N1 d.k (n + 2)
      ((Protocol.readout d.W d.P d.N1 d.k).lam (n + 2))).zeta (n + 2)
      ((Protocol.familyReadout d.W d.P d.N1 d.k (n + 2)
        ((Protocol.readout d.W d.P d.N1 d.k).lam (n + 2))).tOne (n + 2)) =
      (Protocol.readout d.W d.P d.N1 d.k).zeta (n + 2)
        ((Protocol.readout d.W d.P d.N1 d.k).tOne (n + 2)) :=
    FamilyAtLam.atLam_zeta_eq hfal hOneIcc (by omega) le_rfl
  have hz : (Protocol.familyReadout d.W d.P d.N1 d.k (n + 2)
      ((Protocol.readout d.W d.P d.N1 d.k).lam (n + 2))).ZdotAt d.P d.N1 d.k (n + 2)
      ((Protocol.readout d.W d.P d.N1 d.k).lam (n + 2)) t =
      d.S.Zdot d.P d.N1 d.k (n + 1 + 1) t := by
    unfold SkeletonReadout.Zdot SkeletonReadout.ZdotAt
    rw [hzOne]
    rfl
  rw [FamilyAtLam.atLam_psidot_eq hfal ⟨hIcc.1, hlt⟩,
    StageAnalysis.HoldTimelineStatement.feedback_agree _ _ _ _ hfal (by omega) le_rfl hIcc,
    FamilyAtLam.atLam_zeta_eq hfal hIcc (by omega) le_rfl, hz] at hfam
  exact hfam

/-- Before `t1` the steering control is the blend `(1 - η) feedback (m - 1) + η feedback m`. -/
private theorem gl_control_blend {m : ℕ} {pr : SteerProfiles} (hpr : Regularity.ProfileFacts pr)
    (P : Planting m) (c : StageClock) (hΓ : 0 ≤ c.Gam) (hΛ : 0 ≤ c.Lam) (F : StageFrozen) {t : ℝ}
    (ht : t ≤ F.t1) (x : StageState m) :
    StageField.control pr P c F t x =
      (1 - pr.eta (c.Gam * (t - F.ta))) * Readings.feedback pr.eta P t x (m - 1) +
        pr.eta (c.Gam * (t - F.ta)) * Readings.feedback pr.eta P t x m := by
  unfold StageField.control StageField.omega1
  rw [Regularity.Zdot_eq_zero hpr (c := c) (F := F) hΓ hΛ ht, zero_div, sub_zero]
  ring

/-- On the blend window, `psidot` is the blend of the feedback of the top two layers with weight
`etaBlend`. -/
private theorem law_Bl (d : LeafData) (hst : GenStanding d)
    (hT : CloseStep.TimesFacts d.C d.P d.N1 d.k d.S (d.j + 1))
    (sel : CloseInstancesC.SelectedAt d (d.j + 1)) :
    ∀ t ∈ d.S.Blwin (d.j + 1), d.S.psidot t =
      (1 - d.S.etaBlend d.P d.N1 d.k (d.j + 1) t) * d.S.feedback d.P d.N1 d.k (d.j + 1 - 1) t +
        d.S.etaBlend d.P d.N1 d.k (d.j + 1) t * d.S.feedback d.P d.N1 d.k (d.j + 1) t := by
  intro t ht
  have hj := hst.one_le
  obtain ⟨hA, _, hB, -⟩ := hT.times_new
  have eIn : d.S.tIn (d.j + 1) = Readout.tIn d.pd d.j :=
    Bridge.readout_tIn_succ d.W d.P d.N1 d.k d.j
  have eB : d.S.tB (d.j + 1) = Readout.tIn d.pd (d.j + 1) := by rfl
  have hidx : Readout.stageIndex d.pd t = d.j :=
    (hst.idx d.j (Nat.lt_succ_self _)).1 t
      ⟨by rw [← eIn]; exact hA.le.trans ht.1, by rw [← eB]; exact ht.2.trans_lt hB⟩
  have ht0 : d.pd.H0.tin ≤ t :=
    (PsidotWindow.H0_tin_le_tIn hst).trans (by rw [← eIn]; exact hA.le.trans ht.1)
  have hpr : Regularity.ProfileFacts d.pd.pr := profileFacts_of_admissible hst.hP
  have eΓ : d.S.Gam d.P d.N1 d.k (d.j + 1) = (Readout.stageSetup d.pd d.j).clock.Gam :=
    ReadoutDict.readout_Gam_succ d.W d.P d.N1 d.k d.j
  have eΛ : SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1) = (Readout.stageSetup d.pd d.j).clock.Lam :=
    ReadoutDict.readout_Lam_succ d.W d.P d.N1 d.k d.j
  have hΓ : 0 ≤ (Readout.stageSetup d.pd d.j).clock.Gam := by
    rw [← eΓ]; exact hst.sched.Gam_pos.le
  have hΛ : 0 ≤ (Readout.stageSetup d.pd d.j).clock.Lam := by
    rw [← eΛ]; exact hst.sched.Lam_pos.le
  have eOne : d.S.tOne (d.j + 1) = (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th :=
    ReadoutDict.readout_tOne_succ_eq d.W d.P d.N1 d.k d.j
  have eA : d.S.tA (d.j + 1) = (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th := by rfl
  have ht1 : t ≤ ((Readout.stageSetup d.pd d.j).frozenAt d.pd.pr d.pd.th
      ((Readout.stageSetup d.pd d.j).lam d.pd.pr d.pd.th)).t1 := by
    change t ≤ (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th
    rw [← eOne]
    exact ht.2
  have hboot := ((sel.bootB_sel _ le_rfl).2 t ⟨hA.le.trans ht.1, ht.2.trans hB.le⟩).2.1
  have hsign : ∀ i : Fin (d.j + 1), i < Fin.last d.j →
      0 < (Readings.zeta (Readout.stageOut d.pd d.j).P
        ((Readout.stageOut d.pd d.j).traj t) i) 1 := by
    intro i hi
    have hi' := Fin.lt_def.1 hi
    rw [Fin.val_last] at hi'
    have hz : d.S.zeta (i.val + 1) t =
        Readings.zeta (Readout.stageOut d.pd d.j).P ((Readout.stageOut d.pd d.j).traj t) i :=
      Bridge.readout_zeta_eq d.W d.P d.N1 d.k hidx i
    rw [← hz]
    exact lt_trans (by norm_num) (hboot (i.val + 1) (by omega) (by omega)).2.2
  have hFtop : d.S.feedback d.P d.N1 d.k (d.j + 1) t =
      Readings.feedback d.pd.pr.eta (Readout.stageOut d.pd d.j).P t
        ((Readout.stageOut d.pd d.j).traj t) (d.j + 1) := by
    have h := (ReadoutDict.readout_feedback_succ d.W d.P d.N1 d.k hidx (Fin.last d.j) hsign).2
    rw [Fin.val_last] at h
    exact h
  have hFpar : d.S.feedback d.P d.N1 d.k (d.j + 1 - 1) t =
      Readings.feedback d.pd.pr.eta (Readout.stageOut d.pd d.j).P t
        ((Readout.stageOut d.pd d.j).traj t) (d.j + 1 - 1) := by
    have h := (ReadoutDict.readout_feedback_succ d.W d.P d.N1 d.k hidx ⟨d.j - 1, by omega⟩
      (fun i hi ↦ hsign i (by grind))).2
    rw [show d.j + 1 - 1 = d.j - 1 + 1 by omega]
    exact h
  have hctl : d.S.psidot t = StageField.control d.pd.pr (Readout.stageOut d.pd d.j).P
      (Readout.stageSetup d.pd d.j).clock ((Readout.stageSetup d.pd d.j).frozenAt d.pd.pr d.pd.th
        ((Readout.stageSetup d.pd d.j).lam d.pd.pr d.pd.th)) t
      ((Readout.stageOut d.pd d.j).traj t) :=
    ReadoutDict.readout_psidot_eq_control d.W d.P d.N1 d.k ht0 hidx
  rw [gl_control_blend hpr _ _ hΓ hΛ _ ht1] at hctl
  have hη : d.pd.pr.eta ((Readout.stageSetup d.pd d.j).clock.Gam *
        (t - ((Readout.stageSetup d.pd d.j).frozenAt d.pd.pr d.pd.th
          ((Readout.stageSetup d.pd d.j).lam d.pd.pr d.pd.th)).ta)) =
      d.S.etaBlend d.P d.N1 d.k (d.j + 1) t := by
    change d.P.eta ((Readout.stageSetup d.pd d.j).clock.Gam *
        (t - (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th)) = _
    rw [← eΓ, ← eA]
    rfl
  rw [hη, ← hFtop, ← hFpar] at hctl
  exact hctl

/-- `LoopEquationsUpTo` up to `tB (j + 1)` from the facts up to `tIn (j + 1)`, the frames, the
planting data, the control laws and the new clock. -/
private theorem loop_continue_of_parts (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j))
    (hT : CloseStep.TimesFacts d.C d.P d.N1 d.k d.S (d.j + 1))
    (hSch : SchedFacts d.P d.N1 d.k d.S (d.j + 1))
    (hidxB : Readout.stageIndex d.pd (Readout.tIn d.pd (d.j + 1)) = d.j + 1)
    (hF : ReadoutFactsUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tIn (d.j + 1)))
    (sel : CloseInstancesC.SelectedAt d (d.j + 1))
    (hroot : Root d.W d.L d.P d.epsS d.N1 d.k (d.j + 1))
    (hMid : d.S.M (d.j + 1) (d.S.tIn (d.j + 1)) = ContinuousLinearMap.id ℝ R2)
    (hseed : d.S.Theta (d.j + 1) (d.S.tIn (d.j + 1)) = thetaSeed d.P d.N1 d.k (d.j + 1))
    (hp : d.S.p (d.j + 1) = Mat2.unitAt (d.S.sTilt d.P d.N1 d.k (d.j + 1)))
    (hcoh : ∀ j : ℕ, ∀ t : ℝ, d.S.zeta j t = Mat2.transpose (d.S.Minv j t) (d.S.p j))
    (hder : ∀ i : ℕ, 1 ≤ i → i ≤ d.j + 1 → ∀ t ∈ Ico (d.S.tIn i) (d.S.tB (d.j + 1)),
      HasDerivWithinAt (d.S.Theta i) (d.S.acoef d.P d.N1 d.k i t * d.S.Omega i t)
        (Ico (d.S.tIn i) (d.S.tB (d.j + 1))) t ∧
      HasDerivWithinAt (d.S.Omega i) (d.S.bcoef d.P d.N1 i t * d.S.Theta i t)
        (Ico (d.S.tIn i) (d.S.tB (d.j + 1))) t)
    (hG : ∀ t ∈ d.S.Gwin (d.j + 1), d.S.psidot t = d.S.feedback d.P d.N1 d.k (d.j + 1 - 1) t)
    (hBl : ∀ t ∈ d.S.Blwin (d.j + 1), d.S.psidot t =
      (1 - d.S.etaBlend d.P d.N1 d.k (d.j + 1) t) * d.S.feedback d.P d.N1 d.k (d.j + 1 - 1) t +
        d.S.etaBlend d.P d.N1 d.k (d.j + 1) t * d.S.feedback d.P d.N1 d.k (d.j + 1) t)
    (hSw : ∀ t ∈ d.S.Swin (d.j + 1), d.S.psidot t =
      d.S.feedback d.P d.N1 d.k (d.j + 1) t -
        d.S.Zdot d.P d.N1 d.k (d.j + 1) t / (d.S.zeta (d.j + 1) t) 1)
    (hhold : ∀ t ∈ Icc (d.S.tB d.j) (d.S.tA (d.j + 1)),
      d.S.psidot t = d.S.feedback d.P d.N1 d.k d.j t)
    (hclock :
      d.S.sigma (d.j + 1) ^ 2 = ‖d.S.Gbelow d.P d.N1 d.k (d.j + 1 + 1) (d.S.tB (d.j + 1))‖) :
    LoopEquationsUpTo d.P d.N1 d.k d.S (d.S.tB (d.j + 1)) := by
  have hFr := frames_new d hst hC hSch hidxB hF sel hroot
  refine loop_upTo_tB_of_parts hst.hH hT.times_new hF.loop hMid hseed hp (fun j hj hjm ↦ ?_)
    hG hBl hSw (fun n hn ↦ ?_) hclock
  · obtain ⟨hwin, hset⟩ := frameWin_of_frames hFr hj hjm
    exact ⟨fun t ht ↦ ⟨hwin t ht, hcoh j t, (hder j hj hjm t ht).1, (hder j hj hjm t ht).2⟩, hset⟩
  · obtain rfl : n = d.j := by omega
    exact hhold

/-- The readout start time of the new stage is the planting time of protocol stage `j`. -/
private theorem gl_tIn_new (d : LeafData) :
    d.S.tIn (d.j + 1) = Readout.tIn (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j :=
  Bridge.readout_tIn_succ d.W d.P d.N1 d.k d.j

/-- The readout end time of the new stage is the end time of protocol stage `j`. -/
private theorem gl_tB_new (d : LeafData) :
    d.S.tB (d.j + 1) = Readout.tB (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j :=
  Bridge.readout_tB_succ d.W d.P d.N1 d.k d.j

/-- At the selected kick, the family readout covectors below the top point upwards on the stage
window. -/
private theorem gl_chart_fam (d : LeafData)
    (sel : CloseInstancesC.SelectedAt d (d.j + 1)) {t : ℝ}
    (ht : t ∈ Icc (d.S.tIn (d.j + 1)) (d.S.tB (d.j + 1))) :
    ∀ i' : Fin (d.j + 1), i'.val + 1 < (Fin.last d.j).val + 1 →
      0 < (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) (d.S.lam (d.j + 1))).zeta
        (i'.val + 1) t 1 := by
  intro i' hi'
  rw [Fin.val_last] at hi'
  have hB2 := ((sel.bootB_fam _ le_rfl).2 t ht).2.1 (i'.val + 1) (by omega) (by omega)
  exact lt_trans (by norm_num) hB2.2.2

/-- For leaf data in standing with the stage conclusions, `Θ`, `Ω`, `a` and `b` of the new layer are
continuous on its window. -/
private theorem gl_continuousOn_new (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j))
    (sel : CloseInstancesC.SelectedAt d (d.j + 1)) (hfal : FamilyAtLam d.W d.P d.N1 d.k (d.j + 1)) :
    ContinuousOn (d.S.Theta (d.j + 1)) (Icc (d.S.tIn (d.j + 1)) (d.S.tB (d.j + 1))) ∧
    ContinuousOn (d.S.Omega (d.j + 1)) (Icc (d.S.tIn (d.j + 1)) (d.S.tB (d.j + 1))) ∧
    ContinuousOn (d.S.acoef d.P d.N1 d.k (d.j + 1)) (Icc (d.S.tIn (d.j + 1)) (d.S.tB (d.j + 1))) ∧
    ContinuousOn (d.S.bcoef d.P d.N1 (d.j + 1)) (Icc (d.S.tIn (d.j + 1)) (d.S.tB (d.j + 1))) := by
  have hm : 2 ≤ d.j + 1 := by have := hst.one_le; omega
  have hsol := FrameSlotTop.hsol_top d hst hC sel
  have hreg : RegularInputs d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j) := by
    have h := CloseInstancesC.regularInputs_at d hst hm le_rfl
    rwa [Nat.add_sub_cancel] at h
  have htin := gl_tIn_new d
  have htb := gl_tB_new d
  obtain ⟨etin, -, -, etb, -⟩ :=
    Bridge.stage_times_eq (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j
  obtain ⟨hΩR, hΘR⟩ :=
    ReadoutAlong.familyReadout_continuousOn_Omega d.W d.P d.N1 d.k _ hsol (Fin.last d.j)
  rw [Fin.val_last, ← htin, ← htb] at hΩR hΘR
  have hmem := hsol.mem
  have haS := Along.continuousOn_acoef hsol hreg.profiles.eta_smooth.continuous (Fin.last d.j)
    (fun k' _ s hs ↦ Along.det_ne_zero_of_mem_Uopen hreg.thresholds.det (hmem s hs) k')
    (fun s hs ↦ Along.zeta_ne_zero_of_mem_Uopen hreg.thresholds.len (hmem s hs) _) (hreg.freq _)
  have hbS := Along.continuousOn_bcoef hsol (Fin.last d.j)
    (fun s hs ↦ Along.det_ne_zero_of_mem_Uopen hreg.thresholds.det (hmem s hs) _)
  rw [← etin, ← etb, ← htin, ← htb] at haS hbS
  refine ⟨hΘR.congr fun s hs ↦ ?_, hΩR.congr fun s hs ↦ ?_, haS.congr fun s hs ↦ ?_,
    hbS.congr fun s hs ↦ ?_⟩
  · exact (FamilyAtLam.atLam_Theta_eq hfal hs (by omega) le_rfl).symm
  · exact (FamilyAtLam.atLam_Omega_eq hfal hs (by omega) le_rfl).symm
  · have h := ReadoutAlong.familyReadout_acoef_eq d.W d.P d.N1 d.k (d.S.lam (d.j + 1))
      ⟨htin ▸ hs.1, htb ▸ hs.2⟩ (Fin.last d.j) (gl_chart_fam d sel hs)
    rw [Fin.val_last] at h
    exact (CloseInstancesC.atLam_acoef_eq hfal hs (by omega) le_rfl).symm.trans h
  · have h := ReadoutAlong.familyReadout_bcoef_eq d.W d.P d.N1 d.k (d.S.lam (d.j + 1))
      ⟨htin ▸ hs.1, htb ▸ hs.2⟩ (Fin.last d.j)
    rw [Fin.val_last] at h
    exact (CloseInstancesC.atLam_bcoef_eq hfal hs (by omega) le_rfl).symm.trans h

/-- Inside the window, `Θ' = a Ω` and `Ω' = b Θ` for the new layer. -/
private theorem gl_hasDerivAt_new (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j))
    (sel : CloseInstancesC.SelectedAt d (d.j + 1)) (hfal : FamilyAtLam d.W d.P d.N1 d.k (d.j + 1))
    {t : ℝ} (ht : t ∈ Ioo (d.S.tIn (d.j + 1)) (d.S.tB (d.j + 1))) :
    HasDerivAt (d.S.Theta (d.j + 1))
        (d.S.acoef d.P d.N1 d.k (d.j + 1) t * d.S.Omega (d.j + 1) t) t ∧
      HasDerivAt (d.S.Omega (d.j + 1))
        (d.S.bcoef d.P d.N1 (d.j + 1) t * d.S.Theta (d.j + 1) t) t := by
  have hsol := FrameSlotTop.hsol_top d hst hC sel
  have ht' : t ∈ Ioo (Readout.tIn (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j)
      (Readout.tB (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j) :=
    ⟨gl_tIn_new d ▸ ht.1, gl_tB_new d ▸ ht.2⟩
  have htI : t ∈ Icc (d.S.tIn (d.j + 1)) (d.S.tB (d.j + 1)) := Ioo_subset_Icc_self ht
  have h1 := ReadoutAlong.familyReadout_hasDerivAt_Theta d.W d.P d.N1 d.k _ hsol (Fin.last d.j) ht'
    (gl_chart_fam d sel htI)
  have h2 := ReadoutAlong.familyReadout_hasDerivAt_Omega d.W d.P d.N1 d.k _ hsol (Fin.last d.j) ht'
  rw [Fin.val_last] at h1 h2
  rw [CloseInstancesC.atLam_acoef_eq hfal htI (by omega) le_rfl,
    FamilyAtLam.atLam_Omega_eq hfal htI (by omega) le_rfl] at h1
  rw [CloseInstancesC.atLam_bcoef_eq hfal htI (by omega) le_rfl,
    FamilyAtLam.atLam_Theta_eq hfal htI (by omega) le_rfl] at h2
  exact ⟨ReadoutAlong.hasDerivAt_of_eqOn_Icc
      (fun s hs ↦ (FamilyAtLam.atLam_Theta_eq hfal hs (by omega) le_rfl).symm) ht h1,
    ReadoutAlong.hasDerivAt_of_eqOn_Icc
      (fun s hs ↦ (FamilyAtLam.atLam_Omega_eq hfal hs (by omega) le_rfl).symm) ht h2⟩

/-- `Θ' = a Ω` and `Ω' = b Θ` for the new layer within `[tIn, tB)`. -/
private theorem derivs_win_new (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j))
    (sel : CloseInstancesC.SelectedAt d (d.j + 1)) (hfal : FamilyAtLam d.W d.P d.N1 d.k (d.j + 1)) :
    ∀ t ∈ Ico (d.S.tIn (d.j + 1)) (d.S.tB (d.j + 1)),
      HasDerivWithinAt (d.S.Theta (d.j + 1))
        (d.S.acoef d.P d.N1 d.k (d.j + 1) t * d.S.Omega (d.j + 1) t)
        (Ico (d.S.tIn (d.j + 1)) (d.S.tB (d.j + 1))) t ∧
      HasDerivWithinAt (d.S.Omega (d.j + 1))
        (d.S.bcoef d.P d.N1 (d.j + 1) t * d.S.Theta (d.j + 1) t)
        (Ico (d.S.tIn (d.j + 1)) (d.S.tB (d.j + 1))) t := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h0 | hpos
  · have hbc : d.S.tIn (d.j + 1) < d.S.tB (d.j + 1) := ht.1.trans_lt ht.2
    obtain ⟨hΘ, hΩ, ha, hb⟩ := gl_continuousOn_new d hst hC sel hfal
    have hl : d.S.tIn (d.j + 1) ∈ Icc (d.S.tIn (d.j + 1)) (d.S.tB (d.j + 1)) := ⟨le_rfl, hbc.le⟩
    have cw : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc (d.S.tIn (d.j + 1)) (d.S.tB (d.j + 1))) →
        ContinuousWithinAt f (Ioo (d.S.tIn (d.j + 1)) (d.S.tB (d.j + 1))) (d.S.tIn (d.j + 1)) :=
      fun hf ↦ (hf _ hl).mono Ioo_subset_Icc_self
    have hint : ∀ s ∈ Ioo (d.S.tIn (d.j + 1)) (d.S.tB (d.j + 1)),
        HasDerivAt (d.S.Theta (d.j + 1))
            (d.S.acoef d.P d.N1 d.k (d.j + 1) s * d.S.Omega (d.j + 1) s) s ∧
          HasDerivAt (d.S.Omega (d.j + 1))
            (d.S.bcoef d.P d.N1 (d.j + 1) s * d.S.Theta (d.j + 1) s) s :=
      fun s hs ↦ gl_hasDerivAt_new d hst hC sel hfal hs
    subst h0
    refine ⟨(FrameBelow.hasDerivWithinAt_Ici_of_Ioo hbc (cw hΘ) ((cw ha).mul (cw hΩ))
        (fun s hs ↦ (hint s hs).1)).mono Ico_subset_Ici_self,
      (FrameBelow.hasDerivWithinAt_Ici_of_Ioo hbc (cw hΩ) ((cw hb).mul (cw hΘ))
        (fun s hs ↦ (hint s hs).2)).mono Ico_subset_Ici_self⟩
  · obtain ⟨h1, h2⟩ := gl_hasDerivAt_new d hst hC sel hfal ⟨hpos, ht.2⟩
    exact ⟨h1.hasDerivWithinAt, h2.hasDerivWithinAt⟩

/-- Inside the window of the new stage, `Θ' = a Ω` and `Ω' = b Θ` for every layer `i ≤ j + 1`. -/
private theorem gl_derivs_interior (d : LeafData)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j))
    (sel : CloseInstancesC.SelectedAt d (d.j + 1))
    (hfal : FamilyAtLam d.W d.P d.N1 d.k (d.j + 1))
    {i : ℕ} (hi : 1 ≤ i) (hij : i ≤ d.j + 1) {t : ℝ}
    (ht : t ∈ Ioo (d.S.tIn (d.j + 1)) (d.S.tB (d.j + 1))) :
    HasDerivAt (d.S.Theta i) (d.S.acoef d.P d.N1 d.k i t * d.S.Omega i t) t ∧
      HasDerivAt (d.S.Omega i) (d.S.bcoef d.P d.N1 i t * d.S.Theta i t) t := by
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  set S : SkeletonReadout := Protocol.readout d.W d.P d.N1 d.k with hSdef
  have hSd : d.S = S := rfl
  rw [hSd] at ht ⊢
  have htI : t ∈ Icc (S.tIn (d.j + 1)) (S.tB (d.j + 1)) := Ioo_subset_Icc_self ht
  obtain ⟨-, -, -, -, elam, -, -⟩ := Bridge.stage_times_eq d.pd d.j
  have hlam : S.lam (d.j + 1) = (Readout.stageSetup d.pd d.j).lam d.pd.pr d.pd.th := by rfl
  have hsol := hC.family_solves _ (lam_mem_Icc hC)
  rw [← hlam] at hsol
  have e1 : S.tIn (d.j + 1) = Readout.tIn d.pd d.j := by rfl
  have e2 : S.tB (d.j + 1) = Readout.tB d.pd d.j := by rfl
  have ht' : t ∈ Ioo (Readout.tIn d.pd d.j) (Readout.tB d.pd d.j) := by grind
  let ii : Fin (d.j + 1) := ⟨i', by omega⟩
  have hi1 : 1 ≤ ii.val + 1 := by omega
  have him : ii.val + 1 ≤ d.j + 1 := by change i' + 1 ≤ d.j + 1; omega
  have hchart : ∀ i₀ : Fin (d.j + 1), i₀.val + 1 < ii.val + 1 →
      0 < (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) (S.lam (d.j + 1))).zeta
        (i₀.val + 1) t 1 := by
    intro i₀ hi₀
    have hii : ii.val = i' := rfl
    have hB2 := ((sel.bootB_fam _ le_rfl).2 t htI).2.1 (i₀.val + 1) (by omega) (by omega)
    exact lt_trans (by norm_num) hB2.2.2
  have hΘ := ReadoutAlong.familyReadout_hasDerivAt_Theta d.W d.P d.N1 d.k (S.lam (d.j + 1)) hsol
    ii ht' hchart
  have hΩ := ReadoutAlong.familyReadout_hasDerivAt_Omega d.W d.P d.N1 d.k (S.lam (d.j + 1)) hsol
    ii ht'
  rw [hSdef] at hΘ hΩ htI
  rw [CloseInstancesC.atLam_acoef_eq hfal htI hi1 him,
    FamilyAtLam.atLam_Omega_eq hfal htI hi1 him] at hΘ
  rw [CloseInstancesC.atLam_bcoef_eq hfal htI hi1 him,
    FamilyAtLam.atLam_Theta_eq hfal htI hi1 him] at hΩ
  rw [hSdef] at ht
  refine ⟨ReadoutAlong.hasDerivAt_of_eqOn_Icc (fun s hs ↦ ?_) ht hΘ,
    ReadoutAlong.hasDerivAt_of_eqOn_Icc (fun s hs ↦ ?_) ht hΩ⟩
  · exact (FamilyAtLam.atLam_Theta_eq hfal hs hi1 him).symm
  · exact (FamilyAtLam.atLam_Omega_eq hfal hs hi1 him).symm

/-- The old amplitudes `Θ_i` and `Ω_i` are `C^∞` on an interval around the planting time of the new
stage. -/
private theorem gl_junction_smooth (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j)) :
    ∃ a b : ℝ, a < d.S.tIn (d.j + 1) ∧ d.S.tIn (d.j + 1) < b ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ d.j →
        ContDiffOn ℝ ∞ (d.S.Theta i) (Icc a b) ∧ ContDiffOn ℝ ∞ (d.S.Omega i) (Icc a b) := by
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j⟩ := d
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by have h : 1 ≤ j := hst.one_le; omega⟩
  dsimp only [LeafData.S, LeafData.pd] at hC ⊢
  have hN1 : 1 < N1 := hst.hN1
  have hN : ∀ i : ℕ, 1 ≤ i → N P N1 i ≠ 0 := by
    suffices h : ∀ i : ℕ, 0 < N P N1 (i + 1) from
      fun i hi ↦ by obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩; exact (h i).ne'
    intro i
    induction i with
    | zero => change 0 < N1; linarith
    | succ i ih =>
      change 0 < N P N1 (i + 1) ^ Q P (i + 2)
      exact pow_pos ih _
  have hSb := hst.schedBelow n (Nat.lt_succ_self n)
  have hΓ : 0 < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Gam := by
    have := hSb.Gam_pos; dsimp only [LeafData.S] at this
    rwa [Skeleton.ReadoutDict.readout_Gam_succ] at this
  have hΛ : 0 < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Lam := by
    have := hSb.Lam_pos; dsimp only [LeafData.S] at this
    rwa [Skeleton.ReadoutDict.readout_Lam_succ] at this
  have hlamMax :
      0 ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.lamMax := by
    have := hSb.lamMax_pos; dsimp only [LeafData.S] at this
    rw [Skeleton.ReadoutDict.readout_lamMax_succ] at this; exact this.le
  have htimes := hst.hH.times (n + 1) (by omega) (Nat.lt_succ_self (n + 1))
  dsimp only [LeafData.S] at htimes
  have hta : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin ≤
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).ta
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th := by
    have h := htimes.1.le
    rwa [Bridge.readout_tIn_succ, Bridge.readout_tA_succ] at h
  have hS := hst.sched
  have hΓ2 :
      0 < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.Gam := by
    have := hS.Gam_pos; dsimp only [LeafData.S] at this
    rwa [Skeleton.ReadoutDict.readout_Gam_succ] at this
  have hΛ2 :
      0 ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.Lam := by
    have := hS.Lam_pos; dsimp only [LeafData.S] at this
    rw [Skeleton.ReadoutDict.readout_Lam_succ] at this; exact this.le
  have h0n : (Protocol.protocolData W.CS P N1 k).H0.tin ≤
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n := by
    rw [← Bridge.readout_tIn_succ W P N1 k n]
    change Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 0 ≤ _
    rw [← Bridge.readout_tIn_succ W P N1 k 0]
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0]
    · have h := CloseTimes.tIn_lt_tIn_of_lt hst.hH 1 (n + 1) le_rfl (by omega) (Nat.le_succ (n + 1))
      dsimp only [LeafData.S] at h
      exact h.le
  have hidxL := (hst.idx n ((Nat.lt_succ_self n).trans (Nat.lt_succ_self (n + 1)))).1
  have hidxR := (hst.idx (n + 1) (Nat.lt_succ_self (n + 1))).1
  dsimp only [LeafData.pd] at hidxL hidxR
  obtain ⟨a, b, -, hab, hbb, -, -, -, -, -, hlayers⟩ :=
    JunctionInstance.readout_smooth_across W P N1 k n hst.hP hN
      (hst.noDefaultBelow n (Nat.lt_succ_self n)) hlamMax hta hΓ hΛ hC hΓ2 hΛ2 h0n hidxL hidxR
  obtain ⟨-, -, -, etB, -⟩ := Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) n
  have hT0 : (Protocol.readout W P N1 k).tIn (n + 1 + 1) =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th := by rfl
  refine ⟨a, b, by rw [hT0]; exact hab, by rw [hT0]; exact hbb, fun i hi hin ↦ ?_⟩
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  obtain ⟨-, -, hΘ, hΩ, -⟩ := hlayers ⟨i', by omega⟩
  exact ⟨hΘ, hΩ⟩

/-- A derivative law within `[a, T₀)`, at `T₀` and on `(T₀, T₁)` gives it within `[a, T₁)`. -/
private theorem gl_within_of_pieces {f f' : ℝ → ℝ} {a T₀ T₁ : ℝ} (ha : a < T₀)
    (hleft : ∀ t ∈ Ico a T₀, HasDerivWithinAt f (f' t) (Ico a T₀) t)
    (hmid : HasDerivAt f (f' T₀) T₀) (hright : ∀ t ∈ Ioo T₀ T₁, HasDerivAt f (f' t) t) :
    ∀ t ∈ Ico a T₁, HasDerivWithinAt f (f' t) (Ico a T₁) t := by
  intro t ht
  rcases lt_trichotomy t T₀ with hlt | heq | hgt
  · refine (hleft t ⟨ht.1, hlt⟩).mono_of_mem_nhdsWithin ?_
    exact Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds hlt))
      fun s hs ↦ ⟨hs.1.1, hs.2⟩
  · subst heq; exact hmid.hasDerivWithinAt
  · exact (hright t ⟨hgt, ht.2⟩).hasDerivWithinAt

/-- From the facts up to `tIn (j + 1)`, the old layers satisfy `Θ' = a Ω` and `Ω' = b Θ` within
`[tIn i, tIn (j + 1))`. -/
private theorem gl_old_left_within (d : LeafData) (hst : GenStanding d)
    (hF : ReadoutFactsUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tIn (d.j + 1))) :
    ∀ i : ℕ, 1 ≤ i → i ≤ d.j → ∀ t ∈ Ico (d.S.tIn i) (d.S.tIn (d.j + 1)),
      HasDerivWithinAt (d.S.Theta i) (d.S.acoef d.P d.N1 d.k i t * d.S.Omega i t)
        (Ico (d.S.tIn i) (d.S.tIn (d.j + 1))) t ∧
      HasDerivWithinAt (d.S.Omega i) (d.S.bcoef d.P d.N1 i t * d.S.Theta i t)
        (Ico (d.S.tIn i) (d.S.tIn (d.j + 1))) t := by
  intro i hi hij t ht
  have hpb : PlantedBefore d.S (d.S.tIn (d.j + 1)) i :=
    (UpToGlue.plantedBefore_tIn_iff_of_hypH hst.hH).2 (Nat.lt_succ_of_le hij)
  have h := (hF.loop.1 i hi hpb).2.1 t ht
  exact ⟨h.2.2.1, h.2.2.2⟩

/-- The old layers satisfy `Θ' = a Ω` and `Ω' = b Θ` within `[tIn i, tB (j + 1))`. -/
private theorem derivs_win_of_pieces (d : LeafData) (hst : GenStanding d)
    (hF : ReadoutFactsUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tIn (d.j + 1)))
    (hjunc : ∀ i : ℕ, 1 ≤ i → i ≤ d.j →
      HasDerivAt (d.S.Theta i) (d.S.acoef d.P d.N1 d.k i (d.S.tIn (d.j + 1)) *
        d.S.Omega i (d.S.tIn (d.j + 1))) (d.S.tIn (d.j + 1)) ∧
      HasDerivAt (d.S.Omega i) (d.S.bcoef d.P d.N1 i (d.S.tIn (d.j + 1)) *
        d.S.Theta i (d.S.tIn (d.j + 1))) (d.S.tIn (d.j + 1)))
    (hinter : ∀ i : ℕ, 1 ≤ i → i ≤ d.j → ∀ t ∈ Ioo (d.S.tIn (d.j + 1)) (d.S.tB (d.j + 1)),
      HasDerivAt (d.S.Theta i) (d.S.acoef d.P d.N1 d.k i t * d.S.Omega i t) t ∧
      HasDerivAt (d.S.Omega i) (d.S.bcoef d.P d.N1 i t * d.S.Theta i t) t)
    (hnew : ∀ t ∈ Ico (d.S.tIn (d.j + 1)) (d.S.tB (d.j + 1)),
      HasDerivWithinAt (d.S.Theta (d.j + 1))
        (d.S.acoef d.P d.N1 d.k (d.j + 1) t * d.S.Omega (d.j + 1) t)
        (Ico (d.S.tIn (d.j + 1)) (d.S.tB (d.j + 1))) t ∧
      HasDerivWithinAt (d.S.Omega (d.j + 1))
        (d.S.bcoef d.P d.N1 (d.j + 1) t * d.S.Theta (d.j + 1) t)
        (Ico (d.S.tIn (d.j + 1)) (d.S.tB (d.j + 1))) t) :
    ∀ i : ℕ, 1 ≤ i → i ≤ d.j + 1 → ∀ t ∈ Ico (d.S.tIn i) (d.S.tB (d.j + 1)),
      HasDerivWithinAt (d.S.Theta i) (d.S.acoef d.P d.N1 d.k i t * d.S.Omega i t)
        (Ico (d.S.tIn i) (d.S.tB (d.j + 1))) t ∧
      HasDerivWithinAt (d.S.Omega i) (d.S.bcoef d.P d.N1 i t * d.S.Theta i t)
        (Ico (d.S.tIn i) (d.S.tB (d.j + 1))) t := by
  intro i hi hij
  rcases Nat.lt_or_ge i (d.j + 1) with hlt | hge
  · have hij' : i ≤ d.j := Nat.lt_succ_iff.1 hlt
    have ha : d.S.tIn i < d.S.tIn (d.j + 1) :=
      (UpToGlue.plantedBefore_tIn_iff_of_hypH hst.hH).2 hlt i hi le_rfl
    have hl := gl_old_left_within d hst hF i hi hij'
    intro t ht
    exact ⟨gl_within_of_pieces
        (f' := fun s ↦ d.S.acoef d.P d.N1 d.k i s * d.S.Omega i s) ha
        (fun s hs ↦ (hl s hs).1) (hjunc i hi hij').1 (fun s hs ↦ (hinter i hi hij' s hs).1) t ht,
      gl_within_of_pieces (f' := fun s ↦ d.S.bcoef d.P d.N1 i s * d.S.Theta i s) ha
        (fun s hs ↦ (hl s hs).2) (hjunc i hi hij').2 (fun s hs ↦ (hinter i hi hij' s hs).2) t ht⟩
  · obtain rfl : i = d.j + 1 := le_antisymm hij hge
    exact hnew

/-- At the planting time of the new stage, for leaf data in standing, the old amplitudes are
differentiable with `Θ' = a Ω` and `Ω' = b Θ`. -/
theorem hjunc_of_standing (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j))
    (sel : CloseInstancesC.SelectedAt d (d.j + 1))
    (hfal : FamilyAtLam d.W d.P d.N1 d.k (d.j + 1)) :
    ∀ i : ℕ, 1 ≤ i → i ≤ d.j →
      HasDerivAt (d.S.Theta i)
          (d.S.acoef d.P d.N1 d.k i (d.S.tIn (d.j + 1)) * d.S.Omega i (d.S.tIn (d.j + 1)))
          (d.S.tIn (d.j + 1)) ∧
        HasDerivAt (d.S.Omega i)
          (d.S.bcoef d.P d.N1 i (d.S.tIn (d.j + 1)) * d.S.Theta i (d.S.tIn (d.j + 1)))
          (d.S.tIn (d.j + 1)) := by
  intro i hi hij
  have hinter := fun t (ht : t ∈ Ioo (d.S.tIn (d.j + 1)) (d.S.tB (d.j + 1))) ↦
    gl_derivs_interior d hC sel hfal hi (by omega) ht
  obtain ⟨a, b, ha, hb, hsm⟩ := gl_junction_smooth d hst hC
  obtain ⟨hcΘ, hcΩ⟩ := hsm i hi hij
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  set S : SkeletonReadout := Protocol.readout d.W d.P d.N1 d.k with hSdef
  have hSd : d.S = S := rfl
  rw [hSd] at hinter hcΘ hcΩ ha hb ⊢
  have hT01 : S.tIn (d.j + 1) < S.tB (d.j + 1) :=
    sel.times.1.trans (sel.times.2.1.trans sel.times.2.2)
  obtain ⟨etIn, -, -, etB, elam, -, -⟩ := Bridge.stage_times_eq d.pd d.j
  have hlam : S.lam (d.j + 1) = (Readout.stageSetup d.pd d.j).lam d.pd.pr d.pd.th := by
    rw [← elam, hSdef]; exact Bridge.readout_lam_succ d.W d.P d.N1 d.k d.j
  have hsol := hC.family_solves _ (lam_mem_Icc hC)
  rw [← hlam] at hsol
  have e1 : S.tIn (d.j + 1) = Readout.tIn d.pd d.j := by
    rw [hSdef]; exact Bridge.readout_tIn_succ d.W d.P d.N1 d.k d.j
  have e2 : S.tB (d.j + 1) = Readout.tB d.pd d.j := by
    rw [hSdef]; exact Bridge.readout_tB_succ d.W d.P d.N1 d.k d.j
  have e1' : (Readout.stageSetup d.pd d.j).tin = S.tIn (d.j + 1) := by rw [e1, etIn]
  have e2' : (Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th = S.tB (d.j + 1) := by rw [e2, etB]
  rw [e1', e2'] at hsol
  let ii : Fin (d.j + 1) := ⟨i', by omega⟩
  have hi1 : 1 ≤ ii.val + 1 := by omega
  have him : ii.val + 1 ≤ d.j + 1 := by change i' + 1 ≤ d.j + 1; omega
  have heta : Continuous d.pd.pr.eta :=
    (ReadoutAlong.profileFacts_protocolData (CS := d.W.CS) hst.hP d.N1 d.k).eta_smooth.continuous
  have hdet : ∀ k' : Fin (d.j + 1), k' ≤ ii → ∀ s ∈ Icc (S.tIn (d.j + 1)) (S.tB (d.j + 1)),
      Mat2.det (((Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th (S.lam (d.j + 1)) s).M k')
        ≠ 0 :=
    fun k' _ s hs ↦ Along.det_ne_zero_of_mem_Uopen hst.thNonneg.det (hsol.mem s hs) k'
  have hζne : ∀ s ∈ Icc (S.tIn (d.j + 1)) (S.tB (d.j + 1)),
      Readings.zeta (Readout.stageSetup d.pd d.j).P
        ((Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th (S.lam (d.j + 1)) s) ii ≠ 0 :=
    fun s hs ↦ Along.zeta_ne_zero_of_mem_Uopen hst.thNonneg.len (hsol.mem s hs) ii
  have hNl : (Readout.stageSetup d.pd d.j).P.Nlay ii ≠ 0 := by
    rw [show d.pd = Protocol.protocolData d.W.CS d.P d.N1 d.k from rfl,
      ReadoutAlong.stageSetup_P_Nlay]
    exact (AffineCore.Construction.Cascade.OrderChoice.N_pos d.P
        (zero_lt_one.trans hst.hN1) _ hi1).ne'
  have hchart : ∀ s ∈ Icc (S.tIn (d.j + 1)) (S.tB (d.j + 1)), ∀ i₀ : Fin (d.j + 1),
      i₀.val + 1 < ii.val + 1 →
      0 < (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) (S.lam (d.j + 1))).zeta
        (i₀.val + 1) s 1 := by
    intro s hs i₀ hi₀
    have hii : ii.val = i' := rfl
    have hB2 := ((sel.bootB_fam _ le_rfl).2 s hs).2.1 (i₀.val + 1) (by omega) (by omega)
    exact lt_trans (by norm_num) hB2.2.2
  have hGa := (Along.continuousOn_acoef hsol heta ii hdet hζne hNl).mul
    (Along.continuousOn_Omega hsol ii)
  have hGb := (Along.continuousOn_bcoef hsol ii (hdet ii le_rfl)).mul
    (Along.continuousOn_Theta hsol ii)
  have hw : ∀ s ∈ Icc (S.tIn (d.j + 1)) (S.tB (d.j + 1)),
      Readout.tIn d.pd d.j ≤ s ∧ s ≤ Readout.tB d.pd d.j := fun s hs ↦ by
    rw [← e1, ← e2]; exact hs
  have hagreeA : ∀ s ∈ Icc (S.tIn (d.j + 1)) (S.tB (d.j + 1)),
      S.acoef d.P d.N1 d.k (i' + 1) s * S.Omega (i' + 1) s =
        Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s
          ((Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th (S.lam (d.j + 1)) s) ii *
        ((Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th (S.lam (d.j + 1)) s).Omega ii := by
    intro s hs
    rw [hSdef, ← CloseInstancesC.atLam_acoef_eq hfal hs hi1 him,
      ← FamilyAtLam.atLam_Omega_eq hfal hs hi1 him]
    rw [← hSdef]
    rw [ReadoutAlong.familyReadout_acoef_eq d.W d.P d.N1 d.k _ (hw s hs) ii (hchart s hs),
      Bridge.familyReadout_Omega_eq d.W d.P d.N1 d.k _ (hw s hs) ii]
    rfl
  have hagreeB : ∀ s ∈ Icc (S.tIn (d.j + 1)) (S.tB (d.j + 1)),
      S.bcoef d.P d.N1 (i' + 1) s * S.Theta (i' + 1) s =
        Readings.bcoef (Readout.stageSetup d.pd d.j).P
          ((Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th (S.lam (d.j + 1)) s) ii *
        ((Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th (S.lam (d.j + 1)) s).Theta ii := by
    intro s hs
    rw [hSdef, ← CloseInstancesC.atLam_bcoef_eq hfal hs hi1 him,
      ← FamilyAtLam.atLam_Theta_eq hfal hs hi1 him]
    rw [← hSdef]
    rw [ReadoutAlong.familyReadout_bcoef_eq d.W d.P d.N1 d.k _ (hw s hs) ii,
      Bridge.familyReadout_Theta_eq d.W d.P d.N1 d.k _ (hw s hs) ii]
    rfl
  have h0mem : S.tIn (d.j + 1) ∈ Icc (S.tIn (d.j + 1)) (S.tB (d.j + 1)) := ⟨le_rfl, hT01.le⟩
  have hgcA : ContinuousWithinAt (fun s ↦ S.acoef d.P d.N1 d.k (i' + 1) s * S.Omega (i' + 1) s)
      (Ioo (S.tIn (d.j + 1)) (S.tB (d.j + 1))) (S.tIn (d.j + 1)) :=
    ((hGa _ h0mem).congr (fun y hy ↦ hagreeA y hy) (hagreeA _ h0mem)).mono Ioo_subset_Icc_self
  have hgcB : ContinuousWithinAt (fun s ↦ S.bcoef d.P d.N1 (i' + 1) s * S.Theta (i' + 1) s)
      (Ioo (S.tIn (d.j + 1)) (S.tB (d.j + 1))) (S.tIn (d.j + 1)) :=
    ((hGb _ h0mem).congr (fun y hy ↦ hagreeB y hy) (hagreeB _ h0mem)).mono Ioo_subset_Icc_self
  have hnhd : Icc a b ∈ 𝓝 (S.tIn (d.j + 1)) := Icc_mem_nhds ha hb
  have hdΘ : DifferentiableAt ℝ (S.Theta (i' + 1)) (S.tIn (d.j + 1)) :=
    (hcΘ.differentiableOn (by simp)).differentiableAt hnhd
  have hdΩ : DifferentiableAt ℝ (S.Omega (i' + 1)) (S.tIn (d.j + 1)) :=
    (hcΩ.differentiableOn (by simp)).differentiableAt hnhd
  have hfcΘ : ContinuousWithinAt (S.Theta (i' + 1)) (Ioo (S.tIn (d.j + 1)) (S.tB (d.j + 1)))
      (S.tIn (d.j + 1)) := (hcΘ.continuousOn.continuousAt hnhd).continuousWithinAt
  have hfcΩ : ContinuousWithinAt (S.Omega (i' + 1)) (Ioo (S.tIn (d.j + 1)) (S.tB (d.j + 1)))
      (S.tIn (d.j + 1)) := (hcΩ.continuousOn.continuousAt hnhd).continuousWithinAt
  have hRΘ := FrameBelow.hasDerivWithinAt_Ici_of_Ioo hT01 hfcΘ hgcA (fun t ht ↦ (hinter t ht).1)
  have hRΩ := FrameBelow.hasDerivWithinAt_Ici_of_Ioo hT01 hfcΩ hgcB (fun t ht ↦ (hinter t ht).2)
  have huq := uniqueDiffWithinAt_Ici (S.tIn (d.j + 1))
  have heΘ := UniqueDiffWithinAt.eq_deriv _ huq hdΘ.hasDerivAt.hasDerivWithinAt hRΘ
  have heΩ := UniqueDiffWithinAt.eq_deriv _ huq hdΩ.hasDerivAt.hasDerivWithinAt hRΩ
  exact ⟨heΘ ▸ hdΘ.hasDerivAt, heΩ ▸ hdΩ.hasDerivAt⟩

/-- Extends `LoopEquationsUpTo` from `tIn (j + 1)` to `tB (j + 1)` for leaf data in standing, from
the closing instances. -/
theorem loop_continue (d : LeafData) (hst : GenStanding d) (hCS : CloseStatements)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j))
    (hT : CloseStep.TimesFacts d.C d.P d.N1 d.k d.S (d.j + 1))
    (hSch : SchedFacts d.P d.N1 d.k d.S (d.j + 1))
    (hidxB : Readout.stageIndex d.pd (Readout.tIn d.pd (d.j + 1)) = d.j + 1)
    (hF : ReadoutFactsUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tIn (d.j + 1)))
    (lv : CloseInstancesB.LiveAt d (d.j + 1)) (lo : CloseInstances.LowerAt d (d.j + 1))
    (up : CloseInstancesB.UpperAt d (d.j + 1)) (sel : CloseInstancesC.SelectedAt d (d.j + 1)) :
    LoopEquationsUpTo d.P d.N1 d.k d.S (d.S.tB (d.j + 1)) :=
  have hfal : FamilyAtLam d.W d.P d.N1 d.k (d.j + 1) := up.root.2.2.2.2.2.2
  loop_continue_of_parts d hst hC hT hSch hidxB hF sel up.root (new_M_tIn d hst)
    (new_Theta_tIn d hst) (new_p d) (coherence d)
    (derivs_win_of_pieces d hst hF (hjunc_of_standing d hst hC sel hfal)
      (fun _ hi hij _ ht ↦ gl_derivs_interior d hC sel hfal hi (Nat.le_succ_of_le hij) ht)
      (derivs_win_new d hst hC sel hfal))
    (law_G d sel) (law_Bl d hst hT sel) (law_S d hst hCS hC hT hSch hidxB lv lo up hfal)
    (law_hold d hst sel) (clock_new d up)

end GenUpToWloop
end StageAux
end Skeleton
end AffineCore
