/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Hitting
import Mathlib.Analysis.Complex.ExponentialBounds

public import AffineCore.Skeleton.Leaves.R05Rec
import AffineCore.Skeleton.Leaves.ConstsOfLetters
import AffineCore.Design.Statement.Protocol.CurveReadout
import AffineCore.Skeleton.Statement.StageAnalysis.Hypothesis
import AffineCore.Skeleton.Statement.StageAnalysis.OldStrain
import AffineCore.Skeleton.Framework.StageAnalysis.SchedFacets
import AffineCore.Skeleton.Framework.Regularity
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.StageAux.InitGeneric
import AffineCore.Skeleton.Framework.StageAux.InitGrowth
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.StageAux.LandingSigns
import AffineCore.Skeleton.Framework.StageAux.RecoverSAngles
import AffineCore.Skeleton.Framework.StageAux.BoxesGeneric
import AffineCore.Skeleton.Framework.StageAux.BoxesGrowth
import AffineCore.Skeleton.Framework.StageAux.GrowthStanding
import AffineCore.Skeleton.Framework.StageAux.SteerCharts
public import AffineCore.Skeleton.Proofs.StageAnalysis.OldStrainDrift
import AffineCore.Skeleton.Framework.StageAux.BootBReadback
import CAS.CEGA
import AffineCore.Skeleton.Framework.StageAux.PsidotWindow
import AffineCore.Skeleton.Framework.StageAux.RecoverGParent.Covectors

/-!
# Upper recovery of the carried steer boxes

We prove `SteerOlderLayersUpperStatement`, the stage-schema leaf for the upper edges of all steer
boxes from index 13 on, the carried boxes of the older layers. A steer run in the assumed bands is
glued to the pre-steer run before `t₁`, read off as a skeleton readout (`c3_R_*_succ`), and the
recovery of the older layers in Lemma 4.13(d), `OlderLayersDriftAlongStatement`, gives the bands.
The schedule facts `v9t_sched_*` place the times and scales of the stage in the setting of that
lemma.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Leaves
namespace SteerOlderLayersUpperStatement

open Skeleton Skeleton.StageAux Skeleton.StageAux.BoxesGeneric Protocol Protocol.StageSetup
open StageAnalysis

/-- Every steer box from index 13 on is one of the carried boxes. -/
private theorem stC_get_mem_carried (c : SteerBoxConsts) (pd : ProtocolData) (j n : ℕ)
    (hn0 : 13 ≤ n) (hn : n < (steerList c pd j).length) :
    (steerList c pd j).get ⟨n, hn⟩ ∈ carriedSegments c.carried pd j := by
  unfold steerList at hn ⊢
  rw [List.get_eq_getElem, List.getElem_append_right (by simp; omega)]
  exact List.getElem_mem _

/-- A carried box is an older vorticity box, an older gradient ratio box or a relative tilt box. -/
theorem stC_mem_carried_cases (c : CarriedConsts) (pd : ProtocolData) (j : ℕ) {b : Boxes.BoxSpec j}
    (hb : b ∈ carriedSegments c pd j) :
    (∃ i : Fin (j - 1), b = spec_OmegaOld c pd j i) ∨
    (∃ i : Fin (j - 1), b = spec_AratioOld c pd j i) ∨
      (∃ i : Fin j, b = specVarthetaAll c pd j i) := by
  unfold carriedSegments at hb
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hb
  rcases hb with (⟨i, hi⟩ | ⟨i, hi⟩) | ⟨i, hi⟩
  · exact Or.inl ⟨i, hi.symm⟩
  · exact Or.inr (Or.inl ⟨i, hi.symm⟩)
  · exact Or.inr (Or.inr ⟨i, hi.symm⟩)

/-- Under generic standing the carried edges built from the letters are: for the steer boxes the
assumed tolerance `2ε` and vorticity edges `c_W/2`, `2 C_W`, the recovered tolerance `ε`, vorticity
edges `c_W`, `C_W` and tilt edges `c_ϑ`, `C_ϑ`. For the blend boxes the recovered vorticity edges
are `c_W`, `C_W` with tolerance `ε`, and for the growth boxes `c_W`, `C_W` with
`aOldR = kAmpHold εs`. -/
private theorem stC_letters (d : LeafData) (hst : GenStanding d) :
    d.cS.carried.aOldTolA = 2 * d.eps ∧ d.cS.carried.aOldTolR = d.eps ∧
    d.cS.carried.omOldLoA = d.W.cW / 2 ∧ d.cS.carried.omOldHiA = 2 * d.W.CW ∧
    d.cS.carried.omOldLoR = d.W.cW ∧ d.cS.carried.omOldHiR = d.W.CW ∧
    d.cS.carried.vthOldLoR = d.W.cvth ∧ d.cS.carried.vthOldHiR = d.W.Cvth ∧
    d.cB.carried.omOldLoR = d.W.cW ∧ d.cB.carried.omOldHiR = d.W.CW ∧
    d.cB.carried.aOldTolR = d.eps ∧
    d.cG.box.OmOldLoR = d.W.cW ∧ d.cG.box.OmOldHiR = d.W.CW ∧
    d.cG.box.aOldR = d.L.kAmpHold * d.epsS := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | (rw [hst.hcSeq]; rfl)
      | (rw [hst.hcBeq]; rfl)
      | (rw [hst.hcGeq]; rfl)

section Dict
open Skeleton Skeleton.StageAux Skeleton.StageAux.BoxesGeneric Protocol Protocol.StageSetup
open StageAnalysis

/-- The readout of a curve has gradient scale `σ_{i+1} = sigAt i`. -/
theorem c3_R_sigma_succ (P : DesignParams) (pd : ProtocolData) {m : ℕ} (Pl : Planting m)
    (X : ℝ → StageState m) (i : ℕ) :
    (readoutOfCurve (frameOf P pd) Pl X).sigma (i + 1) = sigAt pd i := by rfl

/-- The readout of a curve has stage tilt `s_{i+1} = tiltScaleAt i`. -/
theorem c3_R_sTilt_succ (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {m : ℕ}
    (Pl : Planting m) (X : ℝ → StageState m) (i : ℕ) :
    (readoutOfCurve (frameOf P (protocolData W.CS P N1 k)) Pl X).sTilt P N1 k (i + 1) =
      tiltScaleAt (protocolData W.CS P N1 k) i := by
  change (Protocol.readout W P N1 k).sTilt P N1 k (i + 1) = _
  rw [ReadoutDict.readout_sTilt_succ]
  rfl

/-- The readout of a curve has vorticity `Ω_{i+1}(t)` equal to that of the state at `t`. -/
theorem c3_R_Omega_succ (fr : CurveFrame) {m : ℕ} (Pl : Planting (m + 1))
    (X : ℝ → StageState (m + 1))
    (i : Fin (m + 1)) (t : ℝ) : (readoutOfCurve fr Pl X).Omega (i.val + 1) t = (X t).Omega i :=
  readoutOfCurve_Omega fr Pl X _ i t

/-- The readout of a curve has gradient amplitude `Aamp_{i+1}(t)` equal to that of the state at
`t`. -/
private theorem c3_R_Aamp_succ (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ)
    (X : ℝ → StageState (n + 1)) (i : Fin (n + 1)) (t : ℝ) :
    (readoutOfCurve (frameOf P (protocolData W.CS P N1 k))
      (Readout.stageSetup (protocolData W.CS P N1 k) n).P X).Aamp
        P N1 (i.val + 1) t =
      Readings.Aamp (Readout.stageSetup (protocolData W.CS P N1 k) n).P (X t) i := by
  unfold SkeletonReadout.Aamp SkeletonReadout.Pamp Readings.Aamp Readings.Pamp
  rw [ite_eq_right (Nat.succ_ne_zero _), readoutOfCurve_zeta, readoutOfCurve_Theta,
    ReadoutAlong.stageSetup_P_Nlay W P N1 k n i]

/-- The readout of a curve has relative tilt `ϑ_{i+1}(t)` equal to that of the state at `t`. -/
theorem c3_R_vartheta_succ (fr : CurveFrame) {m : ℕ} (Pl : Planting (m + 1))
    (X : ℝ → StageState (m + 1))
    (i : Fin (m + 1)) (t : ℝ) :
    (readoutOfCurve fr Pl X).vartheta (i.val + 1) t = varthetaIdx Pl (X t) i := by
  unfold SkeletonReadout.vartheta SkeletonReadout.tilt varthetaIdx tiltIdx
  rw [ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel, readoutOfCurve_phi]
  by_cases hi : i.val = 0
  · rw [ite_eq_left hi, dite_eq_left hi, readoutOfCurve_psi]
    rfl
  · have e : i.val = (⟨i.val - 1, by omega⟩ : Fin (m + 1)).val + 1 := by simp; omega
    rw [ite_eq_right hi, dite_eq_right hi]
    conv_lhs => rw [e, readoutOfCurve_phi]
    rfl

/-- The readout of a curve has angle `φ_{i+1}(t)` equal to the tilt of the state at `t`. -/
private theorem c3_R_phi_succ (fr : CurveFrame) {m : ℕ} (Pl : Planting (m + 1))
    (X : ℝ → StageState (m + 1))
    (i : Fin (m + 1)) (t : ℝ) : (readoutOfCurve fr Pl X).phi (i.val + 1) t = tiltIdx Pl (X t) i :=
  readoutOfCurve_phi fr Pl X _ i t

/-- The box items of a readout at time `t` that Lemma 4.13(d) needs at stage `n`: for the layers
`1 ≤ j ≤ n - 1` the vorticity `Ω_j` in `[c_W σ_j/2, 2 C_W σ_j]` and the gradient ratio
`Aamp_j / σ_j²` within `2ε` of `1`, for `1 ≤ j ≤ n` the relative tilt `ϑ_j` in
`[c_ϑ s_j/2, 2 C_ϑ s_j]`, and for `n ≥ 2` the angle bound `|φ_n| ≤ c_ϑ s_n / 4`. -/
@[expose] def C3BoxItems (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (R : SkeletonReadout) (n : ℕ) (t : ℝ) : Prop :=
  (∀ j : ℕ, 1 ≤ j → j ≤ n + 1 - 2 →
    1 / 2 * W.cW * R.sigma j ≤ R.Omega j t ∧ R.Omega j t ≤ 2 * W.CW * R.sigma j ∧
    (Window.relTol (2 * ε)).Mem (R.Aamp P N1 j t / R.sigma j ^ 2)) ∧
  (∀ j : ℕ, 1 ≤ j → j ≤ n + 1 - 1 →
    1 / 2 * W.cvth * R.sTilt P N1 k j ≤ R.vartheta j t ∧
    R.vartheta j t ≤ 2 * W.Cvth * R.sTilt P N1 k j) ∧
  (2 ≤ n → |R.phi (n + 1 - 1) t| ≤ W.cvth / 4 * R.sTilt P N1 k (n + 1 - 1))

/-- The readout box items hold at a time once the stage coordinates there obey the matching bounds.
-/
theorem c3_boxItems_of_coords (W : StageWindows) (P : DesignParams) (eps N1 : ℝ) (k : ℕ → ℕ)
    (n : ℕ) (hn : 1 ≤ n) (X : ℝ → StageState (n + 1)) (t : ℝ)
    (hOm : ∀ i (hi : i + 1 ≤ n - 1),
      1 / 2 * W.cW * sigAt (protocolData W.CS P N1 k) i ≤ (X t).Omega ⟨i, by omega⟩ ∧
      (X t).Omega ⟨i, by omega⟩ ≤ 2 * W.CW * sigAt (protocolData W.CS P N1 k) i ∧
      (Window.relTol (2 * eps)).Mem
        (Readings.Aamp (Readout.stageSetup (protocolData W.CS P N1 k) n).P (X t)
        ⟨i, by omega⟩ / sigAt (protocolData W.CS P N1 k) i ^ 2))
    (hV : ∀ i (hi : i + 1 ≤ n),
      1 / 2 * W.cvth * tiltScaleAt (protocolData W.CS P N1 k) i ≤
        varthetaIdx (Readout.stageSetup (protocolData W.CS P N1 k) n).P (X t) ⟨i, by omega⟩ ∧
      varthetaIdx (Readout.stageSetup (protocolData W.CS P N1 k) n).P (X t) ⟨i, by omega⟩ ≤
        2 * W.Cvth * tiltScaleAt (protocolData W.CS P N1 k) i)
    (hphi : 2 ≤ n → |tiltIdx (Readout.stageSetup (protocolData W.CS P N1 k) n).P
      (X t) (prevIdx n)| ≤
      W.cvth / 4 * tiltScaleAt (protocolData W.CS P N1 k) (n - 1)) :
    C3BoxItems W P eps N1 k
      (readoutOfCurve (frameOf P (protocolData W.CS P N1 k))
        (Readout.stageSetup (protocolData W.CS P N1 k) n).P X) n t := by
  set pd := protocolData W.CS P N1 k
  set Pl := (Readout.stageSetup pd n).P
  set R := readoutOfCurve (frameOf P pd) Pl X
  have hpv : (prevIdx n).val + 1 = n := by simp [prevIdx]; omega
  have ephiP : R.phi n t = tiltIdx Pl (X t) (prevIdx n) := by
    have := c3_R_phi_succ (frameOf P pd) Pl X (prevIdx n) t; rwa [hpv] at this
  have esP : R.sTilt P N1 k n = tiltScaleAt pd (n - 1) := by
    have := c3_R_sTilt_succ W P N1 k Pl X (n - 1); rwa [show n - 1 + 1 = n by omega] at this
  unfold C3BoxItems
  rw [Nat.add_sub_cancel, show n + 1 - 2 = n - 1 from by omega, ephiP, esP]
  refine ⟨fun j hj hjn ↦ ?_, fun j hj hjn ↦ ?_, hphi⟩
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = i + 1 := ⟨j - 1, by omega⟩
    have eOm : R.Omega (i + 1) t = (X t).Omega ⟨i, by omega⟩ := by
      simpa only [Fin.val_mk] using c3_R_Omega_succ (frameOf P pd) Pl X ⟨i, by omega⟩ t
    have eA : R.Aamp P N1 (i + 1) t = Readings.Aamp Pl (X t) ⟨i, by omega⟩ := by
      simpa only [Fin.val_mk] using c3_R_Aamp_succ W P N1 k n X ⟨i, by omega⟩ t
    have esig : R.sigma (i + 1) = sigAt pd i := c3_R_sigma_succ P pd Pl X i
    rw [eOm, eA, esig]
    exact hOm i hjn
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = i + 1 := ⟨j - 1, by omega⟩
    have eV : R.vartheta (i + 1) t = varthetaIdx Pl (X t) ⟨i, by omega⟩ := by
      simpa only [Fin.val_mk] using c3_R_vartheta_succ (frameOf P pd) Pl X ⟨i, by omega⟩ t
    have es : R.sTilt P N1 k (i + 1) = tiltScaleAt pd i := c3_R_sTilt_succ W P N1 k Pl X i
    rw [eV, es]
    exact hV i hjn

/-- A state in the assumed steer bands gives the box items of its readout, provided the previous
tilt cap `2 (C_φ + C_ϑ) ϖ_n` is at most `c_ϑ s_{n-1} / 4`. -/
private theorem c3_boxItems_of_steerAssumed (W : StageWindows) (L : StageLetters)
    (P : DesignParams) (eps epsS N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) (hn : 1 ≤ n)
    (hcap : 2 ≤ n → 2 * (W.Cphi + W.Cvth) * varpiAt (protocolData W.CS P N1 k) n ≤
      W.cvth / 4 * tiltScaleAt (protocolData W.CS P N1 k) (n - 1))
    (X : ℝ → StageState (n + 1)) (t : ℝ)
    (hIn : (steerBoxes (SteerBoxConsts.ofLetters W L P eps epsS)
      (protocolData W.CS P N1 k) n).InAssumed (X t)) :
    C3BoxItems W P eps N1 k
      (readoutOfCurve (frameOf P (protocolData W.CS P N1 k))
        (Readout.stageSetup (protocolData W.CS P N1 k) n).P X) n t := by
  set pd := protocolData W.CS P N1 k
  set cS := SteerBoxConsts.ofLetters W L P eps epsS
  set Pl := (Readout.stageSetup pd n).P
  have bphiP := bound_of_inAssumed_steer hIn (spec_phiPrevS_mem cS pd n)
  change -(2 * (W.Cphi + W.Cvth) * varpiAt pd n) ≤ tiltIdx Pl (X t) (prevIdx n) ∧
    tiltIdx Pl (X t) (prevIdx n) ≤ 2 * (W.Cphi + W.Cvth) * varpiAt pd n at bphiP
  refine c3_boxItems_of_coords W P eps N1 k n hn X t (fun i hi ↦ ?_) (fun i hi ↦ ?_)
    (fun h2 ↦ (abs_le.2 ⟨bphiP.1, bphiP.2⟩).trans (hcap h2))
  · have bOm := bound_of_inAssumed_steer hIn (spec_OmegaOld_mem_steer cS pd n ⟨i, by omega⟩)
    have bA := bound_of_inAssumed_steer hIn (spec_AratioOld_mem_steer cS pd n ⟨i, by omega⟩)
    change W.cW / 2 * sigAt pd i ≤ (X t).Omega ⟨i, _⟩ ∧ (X t).Omega ⟨i, _⟩ ≤
        2 * W.CW * sigAt pd i at bOm
    change 1 - 2 * eps ≤ Readings.Aamp Pl (X t) ⟨i, _⟩ / sigAt pd i ^ 2 ∧
      Readings.Aamp Pl (X t) ⟨i, _⟩ / sigAt pd i ^ 2 ≤ 1 + 2 * eps at bA
    exact ⟨by linarith [bOm.1], bOm.2, bA.1, bA.2⟩
  · have bV := bound_of_inAssumed_steer hIn (spec_varthetaAll_mem_steer cS pd n ⟨i, by omega⟩)
    change W.cvth / 2 * tiltScaleAt pd i ≤ varthetaIdx Pl (X t) (Fin.castSucc ⟨i, _⟩) ∧
      varthetaIdx Pl (X t) (Fin.castSucc ⟨i, _⟩) ≤ 2 * W.Cvth * tiltScaleAt pd i at bV
    have hcast : (Fin.castSucc (⟨i, by omega⟩ : Fin n) : Fin (n + 1)) = ⟨i, by omega⟩ := rfl
    rw [hcast] at bV
    exact ⟨by linarith [bV.1], bV.2⟩

/-- A state in the recovered blend bands gives the box items of its readout, provided the previous
tilt cap `e kF εs s_n` is at most `c_ϑ s_{n-1} / 4`. -/
private theorem c3_boxItems_of_blendRecovered (W : StageWindows) (L : StageLetters)
    (P : DesignParams)
    (eps epsS N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) (hn : 1 ≤ n) (hW : W.Valid) (heps : 0 ≤ eps)
    (hsig : ∀ i : ℕ, i + 1 ≤ n → 0 ≤ sigAt (protocolData W.CS P N1 k) i)
    (hs : ∀ i : ℕ, i + 1 ≤ n → 0 ≤ tiltScaleAt (protocolData W.CS P N1 k) i)
    (hcap : 2 ≤ n → Real.exp 1 * L.kF * epsS * tiltScaleAt (protocolData W.CS P N1 k) n ≤
      W.cvth / 4 * tiltScaleAt (protocolData W.CS P N1 k) (n - 1))
    (X : ℝ → StageState (n + 1)) (t : ℝ)
    (hIn : (blendBoxes (BlendBoxConsts.ofLetters W L eps epsS)
      (protocolData W.CS P N1 k) n).InRecovered (X t)) :
    C3BoxItems W P eps N1 k
      (readoutOfCurve (frameOf P (protocolData W.CS P N1 k))
        (Readout.stageSetup (protocolData W.CS P N1 k) n).P X) n t := by
  set pd := protocolData W.CS P N1 k
  set cB := BlendBoxConsts.ofLetters W L eps epsS
  set Pl := (Readout.stageSetup pd n).P
  have bphiP := SteerCharts.bound_of_inRecovered_blend hIn (spec_phiPrevB_mem cB pd n)
  change -(Real.exp 1 * L.kF * epsS * tiltScaleAt pd n) ≤ tiltIdx Pl (X t) (prevIdx n) ∧
    tiltIdx Pl (X t) (prevIdx n) ≤ Real.exp 1 * L.kF * epsS * tiltScaleAt pd n at bphiP
  refine c3_boxItems_of_coords W P eps N1 k n hn X t (fun i hi ↦ ?_) (fun i hi ↦ ?_)
    (fun h2 ↦ (abs_le.2 ⟨bphiP.1, bphiP.2⟩).trans (hcap h2))
  · have bOm := SteerCharts.bound_of_inRecovered_blend hIn
        (spec_OmegaOld_mem_blend cB pd n ⟨i, by omega⟩)
    have bA := SteerCharts.bound_of_inRecovered_blend hIn
        (spec_AratioOld_mem_blend cB pd n ⟨i, by omega⟩)
    change W.cW * sigAt pd i ≤ (X t).Omega ⟨i, _⟩ ∧ (X t).Omega ⟨i, _⟩ ≤ W.CW * sigAt pd i at bOm
    change 1 - eps ≤ Readings.Aamp Pl (X t) ⟨i, _⟩ / sigAt pd i ^ 2 ∧
      Readings.Aamp Pl (X t) ⟨i, _⟩ / sigAt pd i ^ 2 ≤ 1 + eps at bA
    have hσ := hsig i (by omega)
    have hcW := hW.cW_pos
    exact ⟨by nlinarith [bOm.1], by nlinarith [bOm.2], show 1 - 2 * eps ≤ _ by linarith [bA.1],
      show _ ≤ 1 + 2 * eps by linarith [bA.2]⟩
  · have bV := SteerCharts.bound_of_inRecovered_blend hIn
        (spec_varthetaAll_mem_blend cB pd n ⟨i, by omega⟩)
    change W.cvth * tiltScaleAt pd i ≤ varthetaIdx Pl (X t) (Fin.castSucc ⟨i, _⟩) ∧
      varthetaIdx Pl (X t) (Fin.castSucc ⟨i, _⟩) ≤ W.Cvth * tiltScaleAt pd i at bV
    have hcast : (Fin.castSucc (⟨i, by omega⟩ : Fin n) : Fin (n + 1)) = ⟨i, by omega⟩ := rfl
    rw [hcast] at bV
    have hsc := hs i (by omega)
    have hcv := hW.cvth_pos
    exact ⟨by nlinarith [bV.1], by nlinarith [bV.2]⟩

/-- A state in the recovered growth bands gives the box items of its readout. -/
theorem c3_boxItems_of_growthRecovered (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (eps epsS N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) (hn : 1 ≤ n) (hW : W.Valid)
    (hAold : L.kAmpHold * epsS ≤ 2 * eps)
    (hsig : ∀ i : ℕ, i + 1 ≤ n → 0 ≤ sigAt (protocolData W.CS P N1 k) i)
    (hs : ∀ i : ℕ, i ≤ n → 0 ≤ tiltScaleAt (protocolData W.CS P N1 k) i)
    (X : ℝ → StageState (n + 1)) (t : ℝ)
    (hIn : (Boxes.ofList (BoxesGrowth.growthList
      (BoxesGrowth.GrowthBoxConsts.ofLetters W L P eps epsS)
        (protocolData W.CS P N1 k) n)
      (BoxesGrowth.growthC (BoxesGrowth.GrowthBoxConsts.ofLetters W L P eps epsS)
        (protocolData W.CS P N1 k) n)).InRecovered
        (X t)) :
    C3BoxItems W P eps N1 k
      (readoutOfCurve (frameOf P (protocolData W.CS P N1 k))
        (Readout.stageSetup (protocolData W.CS P N1 k) n).P X) n t := by
  set pd := protocolData W.CS P N1 k
  set cG := BoxesGrowth.GrowthBoxConsts.ofLetters W L P eps epsS
  set Pl := (Readout.stageSetup pd n).P
  set F := BoxesGrowth.Frozen.ofStage cG.cap pd n
  have h' : ∀ b ∈ BoxesGrowth.specs cG.box Pl F, b.lo' ≤ b.f (X t) ∧ b.f (X t) ≤ b.hi' :=
    ((Boxes.ofList_inRecovered _ _ (X t)).1 hIn).2
  have bphiP := h' _ (BoxesGrowth.mem_specs.2 (Or.inl (Or.inl rfl)))
  change -(cG.box.phiPrevR * F.varpi) ≤ BoxesGrowth.tiltChart Pl (X t) (BoxesGrowth.prevIdx n) ∧
    BoxesGrowth.tiltChart Pl (X t) (BoxesGrowth.prevIdx n) ≤ cG.box.phiPrevR * F.varpi at bphiP
  have ephiR : cG.box.phiPrevR = 0 := rfl
  rw [ephiR, zero_mul, neg_zero] at bphiP
  refine c3_boxItems_of_coords W P eps N1 k n hn X t (fun i hi ↦ ?_) (fun i hi ↦ ?_) (fun _ ↦ ?_)
  · have bOm := h' _ (BoxesGrowth.mem_specs.2
      (Or.inr (Or.inr ⟨⟨i, by omega⟩, BoxesGrowth.mem_oldLayers.2 (by simp; omega), Or.inl rfl⟩)))
    have bA := h' _ (BoxesGrowth.mem_specs.2
      (Or.inr (Or.inr ⟨⟨i, by omega⟩, BoxesGrowth.mem_oldLayers.2 (by simp; omega), Or.inr rfl⟩)))
    change cG.box.OmOldLoR * F.sig ⟨i, _⟩ ≤ (X t).Omega ⟨i, _⟩ ∧ (X t).Omega ⟨i, _⟩ ≤
        cG.box.OmOldHiR * F.sig ⟨i, _⟩ at bOm
    change 1 - cG.box.aOldR ≤ Readings.Aamp Pl (X t) ⟨i, _⟩ / (F.sig ⟨i, _⟩) ^ 2 ∧
      Readings.Aamp Pl (X t) ⟨i, _⟩ / (F.sig ⟨i, _⟩) ^ 2 ≤ 1 + cG.box.aOldR at bA
    have eFsig : F.sig ⟨i, by omega⟩ = sigAt pd i := rfl
    have eLo : cG.box.OmOldLoR = W.cW := rfl
    have eHi : cG.box.OmOldHiR = W.CW := rfl
    have eAo : cG.box.aOldR = L.kAmpHold * epsS := rfl
    rw [eFsig, eLo, eHi] at bOm
    rw [eFsig, eAo] at bA
    have hσ := hsig i (by omega)
    have hcW := hW.cW_pos
    exact ⟨by nlinarith [bOm.1], by nlinarith [bOm.2], show 1 - 2 * eps ≤ _ by linarith [bA.1],
      show _ ≤ 1 + 2 * eps by linarith [bA.2]⟩
  · have bV :=
      h' _ (BoxesGrowth.mem_specs.2
          (Or.inr (Or.inl ⟨⟨i, by omega⟩, BoxesGrowth.mem_lowerLayers.2 (by simp; omega), rfl⟩)))
    change cG.box.vthOldLoR * F.s ⟨i, _⟩ ≤ BoxesGrowth.relTilt Pl (X t) ⟨i, _⟩ ∧
      BoxesGrowth.relTilt Pl (X t) ⟨i, _⟩ ≤ cG.box.vthOldHiR * F.s ⟨i, _⟩ at bV
    have eFs : F.s ⟨i, by omega⟩ = tiltScaleAt pd i := rfl
    have eLo : cG.box.vthOldLoR = W.cvth := rfl
    have eHi : cG.box.vthOldHiR = W.Cvth := rfl
    rw [eFs, eLo, eHi] at bV
    have eV : varthetaIdx Pl (X t) ⟨i, by omega⟩ = BoxesGrowth.relTilt Pl (X t) ⟨i, by omega⟩ := by
      unfold varthetaIdx BoxesGrowth.relTilt
      by_cases h0 : (⟨i, by omega⟩ : Fin (n + 1)).val = 0
      · rw [dite_eq_left h0, dite_eq_left h0]; change BoxesGrowth.tiltChart Pl (X t) _ -
            -(X t).psi = _; ring
      · rw [dite_eq_right h0, dite_eq_right h0]; rfl
    rw [eV]
    have hsc := hs i (by omega)
    have hcv := hW.cvth_pos
    exact ⟨by nlinarith [bV.1], by nlinarith [bV.2]⟩
  · have hsP := hs (n - 1) (by omega)
    have hcv := hW.cvth_pos
    have h0 : |tiltIdx Pl (X t) (BoxesGrowth.prevIdx n)| ≤ 0 := by
      change |BoxesGrowth.tiltChart Pl (X t) (BoxesGrowth.prevIdx n)| ≤ 0
      exact abs_le.2 ⟨by linarith [bphiP.1], bphiP.2⟩
    exact h0.trans (by positivity)

end Dict

section Glue
open AffineCore.Protocol AffineCore.Protocol.StageSetup

/-- Gluing the pre-steer run up to `t₁` to a steer solution after it gives a solution of the stage
field from the planted state that agrees with each piece on its interval. -/
private theorem c3_gluedSteer_solvesOn_fieldAt {pr : SteerProfiles} {th : StageField.Thresholds}
    {m : ℕ} {S : StageSetup m} (H : RegularInputs pr th S) {x : ℝ → StageState (m + 1)} {c : ℝ}
    (ht1 : S.tin ≤ S.t1 pr th)
    (hpre : ODE.SolvesOn (S.preField pr th) (S.U th) S.tin (S.t1 pr th) (S.preSteer pr th))
    (l : ℝ) (hc : S.t1 pr th ≤ c)
    (hx : ODE.SolvesOn (S.fieldAt pr th l) (S.U th) (S.t1 pr th) c x)
    (hx1 : x (S.t1 pr th) = S.preSteer pr th (S.t1 pr th)) :
    ODE.SolvesOn (S.fieldAt pr th l) (S.U th) S.tin c
        (fun t ↦ if t ≤ S.t1 pr th then S.preSteer pr th t else x t) ∧
      (fun t ↦ if t ≤ S.t1 pr th then S.preSteer pr th t else x t) S.tin = S.x0 ∧
      EqOn (fun t ↦ if t ≤ S.t1 pr th then S.preSteer pr th t else x t) x (Icc (S.t1 pr th) c) ∧
      EqOn (fun t ↦ if t ≤ S.t1 pr th then S.preSteer pr th t else x t) (S.preSteer pr th)
        (Icc S.tin (S.t1 pr th)) := by
  have hpre' : ODE.SolvesOn (S.fieldAt pr th l) (S.U th) S.tin (S.t1 pr th) (S.preSteer pr th) :=
    hpre.congr_field fun t ht ↦ (agree_free_of H l t _ ht.2.le).symm
  have hcont : ContinuousOn (fun p : ℝ × StageState (m + 1) ↦ S.fieldAt pr th l p.1 p.2)
      (Icc S.tin c ×ˢ S.U th) :=
    (smooth_fieldAt H l).continuousOn.mono (Set.prod_mono (subset_univ _) le_rfl)
  refine ⟨ODE.SolvesOn.append hpre' hx ht1 hc hx1.symm hcont, ?_, ?_, ?_⟩
  · change (if S.tin ≤ S.t1 pr th then S.preSteer pr th S.tin else x S.tin) = S.x0
    rw [ite_eq_left ht1]
    exact ODE.flow_self
  · intro t ht
    change (if t ≤ S.t1 pr th then S.preSteer pr th t else x t) = x t
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [ite_eq_left h.symm.le, ← h, hx1]
    · rw [ite_eq_right (not_le.2 h)]
  · intro t ht
    change (if t ≤ S.t1 pr th then S.preSteer pr th t else x t) = S.preSteer pr th t
    rw [ite_eq_left ht.2]

/-- For an admissible design with `N₁ ≥ 1`, positive rates `Γ` and `Λ` and a nonnegative blend
length, the setup of stage `j` of the protocol has `RegularInputs`. -/
private theorem c3_regularInputs_of (W : StageWindows) {P : DesignParams} (hP : P.Admissible)
    {N1 : ℝ} (hN1 : 1 ≤ N1) (k : ℕ → ℕ) (j : ℕ)
    (hΓ : 0 < (Readout.stageSetup (protocolData W.CS P N1 k) j).inp.Gam)
    (hΛ : 0 < (Readout.stageSetup (protocolData W.CS P N1 k) j).inp.Lam)
    (hbl : 0 ≤ (Readout.stageSetup (protocolData W.CS P N1 k) j).inp.blendLen) :
    RegularInputs (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) j) :=
  Skeleton.StageAux.ReadoutAlong.regularInputs_protocolData W hP N1 k j
    (fun j _ ↦ (Skeleton.StageAux.LandingSigns.signs_N_pos hP hN1 j).ne') hΓ.le hΛ.le
    (div_nonneg hbl hΓ.le)

end Glue

section Premises
open AffineCore.StageAnalysis AffineCore.Protocol AffineCore.Protocol.StageSetup
    AffineCore.Skeleton.StageAux

/-- In standing the induction hypothesis (H) holds at stage `j + 1`. -/
theorem c3_hypH_of (d : LeafData) (hst : GenStanding d) :
    StageAnalysis.hypH d.W d.L d.P d.eps d.epsS d.N1 d.k d.S (d.j + 1) :=
  ⟨hst.hCdef ▸ hst.hH, hst.hExtra⟩

end Premises

section Sched
open Protocol

/-- In standing the schedule facts (S1) to (S4) hold at stage `j + 1`. -/
private theorem v9t_sched_facts (d : LeafData) (hst : GenStanding d) :
    SchedS1 d.epsS d.S.sigma (d.j + 1) ∧ SchedS2 d.W d.P d.N1 d.S.sigma (d.j + 1) ∧
      SchedS3 d.W d.P d.epsS d.N1 d.k (tiltAlong d.P d.N1 d.k d.S.sigma)
        (tiltAmpAlong d.P d.N1 d.k d.S.sigma) (d.j + 1) ∧
      SchedS4 d.epsS (tiltAlong d.P d.N1 d.k d.S.sigma) (d.j + 1) := by
  have h := hst.hschedF (d.j + 1) (BootBReadback.ctx_clockLaw d hst)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- From the schedule, `σ_{q-1} ≤ εs σ_q` for `1 ≤ q ≤ j`. -/
theorem v9t_sched_sigma_sep (d : LeafData) (hst : GenStanding d) (q : ℕ) (h1 : 1 ≤ q)
    (hq : q ≤ d.j) :
    d.S.sigma (q - 1) ≤ d.epsS * d.S.sigma q :=
  SchedS1.ratio (v9t_sched_facts d hst).1 h1 (by omega)

/-- From the schedule, `0 < s_q ≤ εs` and `C_S s_q ≤ εs` for `2 ≤ q ≤ j + 1`. -/
theorem v9t_sched_sTilt (d : LeafData) (hst : GenStanding d) (q : ℕ) (h2 : 2 ≤ q)
    (hq : q ≤ d.j + 1) :
    0 < d.S.sTilt d.P d.N1 d.k q ∧ d.S.sTilt d.P d.N1 d.k q ≤ d.epsS ∧
      d.W.CS * d.S.sTilt d.P d.N1 d.k q ≤ d.epsS := by
  have h3 := (v9t_sched_facts d hst).2.2.1
  exact ⟨SchedS3.s_pos h3 h2 hq, SchedS3.s_le h3 h2 hq, SchedS3.CS_s_le h3 h2 hq⟩

/-- From the schedule, `ϖ_q ≤ εs s_{q-1}` for `3 ≤ q ≤ j + 1`. -/
theorem v9t_sched_varpi_le (d : LeafData) (hst : GenStanding d) (q : ℕ) (h3 : 3 ≤ q)
    (hq : q ≤ d.j + 1) :
    d.S.varpi d.P d.N1 d.k q ≤ d.epsS * d.S.sTilt d.P d.N1 d.k (q - 1) :=
  SchedS3.varpi_le_s_prev (v9t_sched_facts d hst).2.2.1 h3 hq

/-- From the schedule, the tilts after stage `q` up to `n` sum to at most `εs s_q`. -/
theorem v9t_sched_sTilt_tail (d : LeafData) (hst : GenStanding d) (q n : ℕ)
    (h1 : 1 ≤ q) (hqn : q ≤ n)
    (hn : n ≤ d.j + 1) :
    ∑ l ∈ Finset.Ioc q n, d.S.sTilt d.P d.N1 d.k l ≤ d.epsS * d.S.sTilt d.P d.N1 d.k q :=
  SchedS4.tail (v9t_sched_facts d hst).2.2.2 h1 hqn hn

/-- From the schedule, `∑_{p ≤ i ≤ n} 1/σ_i ≤ 1/((1 - εs) σ_p)`. -/
theorem v9t_sched_inv_sigma_sum (d : LeafData) (hst : GenStanding d) (p n : ℕ) (hpn : p ≤ n)
    (hn : n ≤ d.j) :
    ∑ i ∈ Finset.Ico p (n + 1), 1 / d.S.sigma i ≤ 1 / ((1 - d.epsS) * d.S.sigma p) := by
  have hε1 : d.epsS < 1 := by linarith [hst.hsmall.epss_le_half]
  have hε0 : 0 ≤ d.epsS := hst.hεs.le
  have key : ∀ t : ℕ, p + t ≤ d.j →
      (1 - d.epsS) * ∑ i ∈ Finset.Ico p (p + t + 1),
        1 / d.S.sigma i + d.epsS * (1 / d.S.sigma (p + t)) ≤
        1 / d.S.sigma p := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [add_zero]
      rw [Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add]
      linarith
    | succ t ih =>
      intro ht
      have ih' := ih (by omega)
      have hσ : 0 < d.S.sigma (p + t) := hst.sigma_pos (by omega)
      have hσ' : 0 < d.S.sigma (p + t + 1) := hst.sigma_pos (by omega)
      have hsep : d.S.sigma (p + t) ≤ d.epsS * d.S.sigma (p + t + 1) := by
        have := v9t_sched_sigma_sep d hst (p + t + 1) (by omega) (by omega)
        simpa using this
      rw [show p + (t + 1) = p + t + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
      have hstep : 1 / d.S.sigma (p + t + 1) ≤ d.epsS * (1 / d.S.sigma (p + t)) := by
        rw [mul_one_div, div_le_div_iff₀ hσ' hσ, one_mul]
        exact hsep
      nlinarith
  obtain ⟨t, rfl⟩ : ∃ t, n = p + t := ⟨n - p, by omega⟩
  have h := key t hn
  have hσn : 0 < d.S.sigma (p + t) := hst.sigma_pos (by omega)
  have hcn : 0 ≤ d.epsS * (1 / d.S.sigma (p + t)) := mul_nonneg hε0 (by positivity)
  rw [mul_comm (1 - d.epsS), ← div_div, le_div_iff₀ (by linarith)]
  linarith

/-- For `a ≥ 2` and `a + t ≤ j + 1` the start times of the stages satisfy
`tIn (a + t) - tIn a ≤ C_S ∑_{a-2 ≤ i < a-2+t} 1/σ_i`. -/
theorem v9t_sched_tIn_sub_le (d : LeafData) (hst : GenStanding d) (a : ℕ) (ha : 2 ≤ a) :
    ∀ t : ℕ, a + t ≤ d.j + 1 →
      d.S.tIn (a + t) - d.S.tIn a ≤ d.W.CS * ∑ i ∈ Finset.Ico (a - 2) (a - 2 + t),
        1 / d.S.sigma i :=
  StageAnalysis.OldStrainDriftStatement.c3s_tIn_sub_le (c3_hypH_of d hst) a ha

/-- In standing `εs ≤ 1/4`. -/
theorem v9t_sched_epss_le (d : LeafData) (hst : GenStanding d) : d.epsS ≤ 1 / 4 := by
  have h1 := hst.hsmall.epss_le_eps
  have h2 : d.eps ≤ 1 / 4 := le_trans hst.hεle (le_trans (min_le_left _ _) (min_le_left _ _))
  linarith

/-- For `2 ≤ a ≤ j + 1`, the time from `tIn a` to the start `tIn (j + 1)` of the current stage plus
two stage horizons is at most `C_T / σ_{a-2}`. -/
theorem v9t_sched_elapsed_two (d : LeafData) (hst : GenStanding d) (a : ℕ) (ha : 2 ≤ a)
    (hab : a ≤ d.j + 1) :
    (d.S.tIn (d.j + 1) - d.S.tIn a) + 2 * (Readout.stageSetup d.pd d.j).inp.horizon ≤
      d.W.CT / d.S.sigma (a - 2) := by
  have hj := hst.one_le
  have hhor : (Readout.stageSetup d.pd d.j).inp.horizon = d.W.CS / d.S.sigma (d.j - 1) := by
    change (Readout.inputs d.pd d.j).horizon = _
    unfold LeafData.pd LeafData.S
    rw [Skeleton.ReadoutDict.inputs_eq_scheduleOf]
    change (if d.j + 1 ≤ 1 then
        _ else d.W.CS / (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j - 1)) = _
    rw [ite_eq_right (by omega)]
  have hCS : 0 ≤ d.W.CS := by linarith [hst.hW.CS_gt]
  have hε0 : 0 ≤ d.epsS := hst.hεs.le
  have hε4 := v9t_sched_epss_le d hst
  have hσa : 0 < d.S.sigma (a - 2) := hst.sigma_pos (by omega)
  have hσj : 0 < d.S.sigma (d.j - 1) := hst.sigma_pos (by omega)
  rcases Nat.lt_or_ge (a - 2) (d.j - 1) with hlt | hge
  · obtain ⟨t, ht⟩ : ∃ t, d.j + 1 = a + t := ⟨d.j + 1 - a, by omega⟩
    have htel := v9t_sched_tIn_sub_le d hst a ha t (by omega)
    rw [← ht] at htel
    have e : a - 2 + t = d.j - 1 := by omega
    rw [e] at htel
    have hsum := v9t_sched_inv_sigma_sum d hst (a - 2) (d.j - 2) (by omega) (by omega)
    have e2 : d.j - 2 + 1 = d.j - 1 := by omega
    rw [e2] at hsum
    have hlast : 1 / d.S.sigma (d.j - 1) ≤ d.epsS * (1 / d.S.sigma (a - 2)) := by
      have hsep := v9t_sched_sigma_sep d hst (d.j - 1) (by omega) (by omega)
      have hmono : d.S.sigma (a - 2) ≤ d.S.sigma (d.j - 1 - 1) := by
        have key : ∀ u : ℕ, a - 2 + u ≤ d.j - 2 → d.S.sigma (a - 2) ≤ d.S.sigma (a - 2 + u) := by
          intro u
          induction u with
          | zero => intro _; simp
          | succ u ih =>
            intro hu
            have h1 := ih (by omega)
            have hs := v9t_sched_sigma_sep d hst (a - 2 + u + 1) (by omega) (by omega)
            have hp : 0 < d.S.sigma (a - 2 + u + 1) := hst.sigma_pos (by omega)
            rw [show a - 2 + u + 1 - 1 = a - 2 + u by omega] at hs
            rw [show a - 2 + (u + 1) = a - 2 + u + 1 by omega]
            nlinarith
        have := key (d.j - 2 - (a - 2)) (by omega)
        rwa [show a - 2 + (d.j - 2 - (a - 2)) = d.j - 1 - 1 by omega] at this
      rw [mul_one_div, div_le_div_iff₀ hσj hσa, one_mul]
      calc d.S.sigma (a - 2) ≤ d.S.sigma (d.j - 1 - 1) := hmono
        _ ≤ d.epsS * d.S.sigma (d.j - 1) := hsep
    calc (d.S.tIn (d.j + 1) - d.S.tIn a) + 2 * (Readout.stageSetup d.pd d.j).inp.horizon
        ≤ d.W.CS * ∑ i ∈ Finset.Ico (a - 2) (d.j - 1),
          1 / d.S.sigma i + 2 * (d.W.CS / d.S.sigma (d.j - 1)) := by
          linarith
      _ ≤ d.W.CS * (1 / ((1 - d.epsS) * d.S.sigma (a - 2))) +
          2 * (d.W.CS * (d.epsS * (1 / d.S.sigma (a - 2)))) := by
          have := mul_le_mul_of_nonneg_left hsum hCS
          have := mul_le_mul_of_nonneg_left hlast hCS
          have e3 : d.W.CS / d.S.sigma (d.j - 1) = d.W.CS * (1 / d.S.sigma (d.j - 1)) := by ring
          rw [e3]; linarith
      _ ≤ d.W.CT / d.S.sigma (a - 2) := by
          change _ ≤ 2 * d.W.CS / d.S.sigma (a - 2)
          rw [div_mul_eq_div_div]
          have hε1 : 0 < 1 - d.epsS := by linarith
          have hcoef : 1 / (1 - d.epsS) + 2 * d.epsS ≤ 2 := by cega
          have hx : 0 ≤ d.W.CS / d.S.sigma (a - 2) := div_nonneg hCS hσa.le
          calc d.W.CS * (1 / (1 - d.epsS) / d.S.sigma (a - 2)) +
                2 * (d.W.CS * (d.epsS * (1 / d.S.sigma (a - 2))))
              = (d.W.CS / d.S.sigma (a - 2)) * (1 / (1 - d.epsS) + 2 * d.epsS) := by ring
            _ ≤ (d.W.CS / d.S.sigma (a - 2)) * 2 := mul_le_mul_of_nonneg_left hcoef hx
            _ = 2 * d.W.CS / d.S.sigma (a - 2) := by ring
  · have haj : a = d.j + 1 := by omega
    subst haj
    have e : d.j + 1 - 2 = d.j - 1 := by omega
    rw [sub_self, zero_add, hhor, e]
    change 2 * (d.W.CS / d.S.sigma (d.j - 1)) ≤ 2 * d.W.CS / d.S.sigma (d.j - 1)
    rw [mul_div_assoc]

/-- In standing `taMax` is positive and `taMax` plus the blend and steer lengths fit in the
horizon. -/
theorem v9t_sched_windows_fit (d : LeafData) (hst : GenStanding d) :
    0 < Skeleton.StageAux.BoxesGrowth.taMaxG d.cG d.pd d.j ∧
      Skeleton.StageAux.BoxesGrowth.taMaxG d.cG d.pd d.j +
          (Readout.stageSetup d.pd d.j).inp.blendLen / (Readout.stageSetup d.pd d.j).inp.Gam +
          (Readout.stageSetup d.pd d.j).inp.steerLen / (Readout.stageSetup d.pd d.j).inp.Gam ≤
        (Readout.stageSetup d.pd d.j).inp.horizon := by
  obtain ⟨ε, hε, hrate, hcoef⟩ := hst.growthFacts.fit
  exact Skeleton.StageAux.BoxesGrowth.fit_taMaxG hst.one_le d.cG hst.hcG.taMaxCoef_pos hε
      hst.sched.logGain_pos
    hst.sched.Gam_pos (hst.sigma_pos (by have := hst.one_le; omega)) hrate hcoef

end Sched

/-- The readout's `σ_{i+1}` is `sigAt i`. -/
theorem stC_sigma_eq (d : LeafData) (i : ℕ) : d.S.sigma (i + 1) = sigAt d.pd i := by rfl

/-- The readout's stage tilt `s_{i+1}` is `tiltScaleAt i`. -/
theorem stC_sTilt_eq (d : LeafData) (i : ℕ) : d.S.sTilt d.P d.N1 d.k (i + 1) =
    tiltScaleAt d.pd i := by
  unfold LeafData.S LeafData.pd tiltScaleAt
  exact InitGrowth.readout_sTilt_eq_tiltS d.W d.P d.N1 d.k i

/-- The readout's tilt amplitude `ϖ_{n+1}` is `varpiAt n` for `n ≥ 1`. -/
private theorem stC_varpi_eq (d : LeafData) {n : ℕ} (hn : 1 ≤ n) : d.S.varpi d.P d.N1 d.k (n + 1) =
    varpiAt d.pd n := by
  unfold LeafData.pd LeafData.S
  rw [RecoverSAngles.varpiAt_eq d.W d.P d.N1 d.k hn,
      show tiltScaleAt (protocolData d.W.CS d.P d.N1 d.k) n =
    (Protocol.readout d.W d.P d.N1 d.k).sTilt d.P d.N1 d.k
      (n + 1) from (InitGrowth.readout_sTilt_eq_tiltS d.W d.P d.N1 d.k n).symm]
  change tiltAmplitude d.P (n + 1) (logGain d.P d.N1 d.k (n + 1)) _ _ = _
  unfold tiltAmplitude
  rw [ite_eq_right (by omega)]
  rfl

/-- The tilt scale of the first stage is `s_*`. -/
private theorem stC_tiltScale_zero (d : LeafData) : tiltScaleAt d.pd 0 = d.P.sStar := by rfl

/-- In standing the horizon of the stage is `C_S / σ_{j-1}`. -/
theorem stC_horizon_eq (d : LeafData) (hst : GenStanding d) :
    (Readout.stageSetup d.pd d.j).inp.horizon = d.W.CS / d.S.sigma (d.j - 1) := by
  have hj := hst.one_le
  change (Readout.inputs d.pd d.j).horizon = _
  unfold LeafData.pd LeafData.S
  rw [ReadoutDict.inputs_eq_scheduleOf]
  change (if d.j + 1 ≤ 1 then
      _ else d.W.CS / (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j - 1)) = _
  rw [ite_eq_right (by omega)]

/-- Under generic standing the tilt caps are small against `c_ϑ`: `2 (C_φ + C_ϑ) εs ≤ c_ϑ/4`,
`εs ≤ c_ϑ/8`, `e kF εs² ≤ c_ϑ/4` and `blendScale · εs ≤ c_ϑ/4`. -/
private theorem stC_caps_letters (d : LeafData) (hst : GenStanding d) :
    2 * (d.W.Cphi + d.W.Cvth) * d.epsS ≤ d.W.cvth / 4 ∧ d.epsS ≤ d.W.cvth / 8 ∧
      Real.exp 1 * d.L.kF * d.epsS * d.epsS ≤ d.W.cvth / 4 ∧ blendScale d.W * d.epsS ≤
        d.W.cvth / 4 := by
  have hot := hst.hsmall.oldTilt_neg
  have hCv := hst.hW.Cvth_gt
  have hcv := hst.hW.cvth_pos
  have hεs := hst.hεs.le
  have hCphi : 0 < d.W.Cphi := by
    have h := hst.hPW.Cphi_gt
    have := mul_pos hst.hP.cLam_pos (zero_lt_one.trans_le hst.hP.one_le_H2)
    linarith
  have hkF : d.K.kF * d.epsS ≤ 1 / 2 := hst.boxFacts.blend.phiPrev_small
  have hkF' : d.L.kF * d.epsS ≤ 1 / 2 := by rw [hst.hKeq] at hkF; exact hkF
  have he : Real.exp 1 < 3 := Real.exp_one_lt_three
  have h1 : 2 * (d.W.Cphi + d.W.Cvth) * d.epsS ≤ d.W.cvth / 4 := by nlinarith
  have h2 : d.epsS ≤ d.W.cvth / 8 := by nlinarith
  refine ⟨h1, h2, ?_, ?_⟩
  · calc Real.exp 1 * d.L.kF * d.epsS * d.epsS = Real.exp 1 * (d.L.kF * d.epsS) * d.epsS := by ring
      _ ≤ 3 * (1 / 2) * (d.W.cvth / 8) :=
        mul_le_mul (mul_le_mul he.le hkF' (mul_nonneg hst.hL.kF_pos.le hεs) (by norm_num)) h2 hεs
          (by positivity)
      _ ≤ d.W.cvth / 4 := by nlinarith
  · unfold blendScale
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith

/-- On a steering curve inside the assumed steer boxes, every carried old-layer reading stays
between its two steer bounds. -/
theorem carriedS_bounds_of_steerAssumed (hrec : OlderLayersDriftAlongStatement) (n : ℕ)
    (hn0 : 13 ≤ n) (d : LeafData)
    (hst : GenStanding d) :
    let pd := d.pd
    let Sset := Readout.stageSetup pd d.j
    ∀ hn : n < ((recordOf d).steer pd d.j).length,
    (∀ t ∈ Icc Sset.tin Sset.thor,
      ((recordOf d).gBoxes pd d.j).InRecovered (Sset.virtualGrowth pd.pr pd.th t)) →
    ODE.SolvesOn (StageField.growthField pd.pr Sset.P) (Sset.U pd.th) Sset.tin Sset.thor
      (Sset.virtualGrowth pd.pr pd.th) →
    Sset.growthAmp pd.pr pd.th (Sset.ta pd.pr pd.th) = Sset.inp.target →
    EqOn (Sset.preSteer pd.pr pd.th) (Sset.virtualGrowth pd.pr pd.th)
      (Icc Sset.tin (Sset.ta pd.pr pd.th)) →
    ODE.SolvesOn (Sset.preField pd.pr pd.th) (Sset.U pd.th) Sset.tin (Sset.t1 pd.pr pd.th)
      (Sset.preSteer pd.pr pd.th) →
    (∀ t ∈ Icc (Sset.ta pd.pr pd.th) (Sset.t1 pd.pr pd.th),
      ((recordOf d).bBoxes pd d.j).InRecovered (Sset.preSteer pd.pr pd.th t)) →
    ∀ l ∈ Icc 0 Sset.inp.lamMax,
    ∀ c ∈ Icc (Sset.t1 pd.pr pd.th) (Sset.tb pd.pr pd.th), ∀ x : ℝ → StageState (d.j + 1),
      ODE.SolvesOn (Sset.fieldAt pd.pr pd.th l) (Sset.U pd.th) (Sset.t1 pd.pr pd.th) c x →
      x (Sset.t1 pd.pr pd.th) = Sset.preSteer pd.pr pd.th (Sset.t1 pd.pr pd.th) →
      (∀ t ∈ Icc (Sset.t1 pd.pr pd.th) c, ((recordOf d).sBoxes pd d.j).InAssumed (x t)) →
      ∀ t ∈ Icc (Sset.t1 pd.pr pd.th) c, (((recordOf d).steer pd d.j).get ⟨n, hn⟩).lo' ≤
        (((recordOf d).steer pd d.j).get ⟨n, hn⟩).f (x t) ∧
        (((recordOf d).steer pd d.j).get ⟨n, hn⟩).f (x t) ≤
          (((recordOf d).steer pd d.j).get ⟨n, hn⟩).hi' := by
  have hj := hst.one_le
  have hletters := stC_letters d hst
  have hcaps := stC_caps_letters d hst
  have hhor := stC_horizon_eq d hst
  have hfit := v9t_sched_windows_fit d hst
  have hhyp := c3_hypH_of d hst
  have hidx := RecoverGParent.idx_at_tIn d hst
  have htin := @PsidotWindow.H0_tin_le_tIn d hst
  have hvarpi : 3 ≤ d.j + 1 → d.S.varpi d.P d.N1 d.k (d.j + 1) ≤
      d.epsS * d.S.sTilt d.P d.N1 d.k d.j :=
    fun h3 ↦ v9t_sched_varpi_le d hst (d.j + 1) h3 le_rfl
  have hstail : d.S.sTilt d.P d.N1 d.k (d.j + 1) ≤ d.epsS * d.S.sTilt d.P d.N1 d.k d.j := by
    have h := v9t_sched_sTilt_tail d hst d.j (d.j + 1) hj (Nat.le_succ _) le_rfl
    rwa [Finset.sum_Ioc_succ_top (Nat.le_refl _), Finset.Ioc_self, Finset.sum_empty, zero_add] at h
  have hs_pos : ∀ i : ℕ, i ≤ d.j → 0 < tiltScaleAt d.pd i := hst.boxFacts.scales.tilt
  have hσ_pos : ∀ i : ℕ, i + 1 ≤ d.j → 0 < sigAt d.pd i := hst.boxFacts.scales.sig
  have hvEq := fun (hn : 1 ≤ d.j) ↦ stC_varpi_eq d hn
  have hsEq := stC_sTilt_eq d
  have hσEq := stC_sigma_eq d
  have hs0 := stC_tiltScale_zero d
  have hGam : 0 < (Readout.stageSetup d.pd d.j).inp.Gam := by
    have := hst.sched.Gam_pos; unfold LeafData.S at this; rwa [ReadoutDict.readout_Gam_succ] at this
  have hLam : 0 < (Readout.stageSetup d.pd d.j).inp.Lam := by
    have := hst.sched.Lam_pos; rwa [ReadoutDict.readout_Lam_succ] at this
  have hlamMax : (Readout.stageSetup d.pd d.j).inp.lamMax = d.S.lamMax d.P d.N1 d.k (d.j + 1) := by
    unfold LeafData.S LeafData.pd; rw [ReadoutDict.readout_lamMax_succ]; rfl
  have hbl : (Readout.stageSetup (protocolData d.W.CS d.P d.N1 d.k) d.j).inp.blendLen = 1 :=
    ReadoutDict.inputs_blendLen d.W d.P d.N1 d.k d.j
  have htIn : d.S.tIn (d.j + 1) = (Readout.stageSetup d.pd d.j).tin := by rfl
  have hframe := StageAnalysis.OldStrainDriftStatement.c3_frame_eqs d.W d.P d.N1 d.k
  have hvth_anchor : ∀ q, 2 ≤ q → q ≤ d.j + 1 - 1 →
      d.S.vartheta q (d.S.tIn (d.j + 1)) ≤ (1 + d.C.varthetaUpTol) * d.S.sTilt d.P d.N1 d.k q :=
    fun q h2 hq ↦ (InitGrowth.vartheta_at_tIn hst.hH q h2 hq).2
  have hsw := hst.hsmall
  have hW := hst.hW
  have hε := hst.hε
  have hεle : d.eps ≤ 1 / 4 := hst.hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεs := hst.hεs
  have hkVF := hst.hL.kVarthetaFloor_pos
  have hkOI := hst.hL.kOmegaIncr_pos
  have hCdef := hst.hCdef
  have hreg := c3_regularInputs_of d.W hst.hP hst.hN1.le d.k d.j hGam hLam
      (by rw [hbl]; exact zero_le_one)
  have hta_mem : (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th ∈
      Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor :=
    ODE.hitTime_mem hst.initBS.b_tin_le_thor
  have hta1 := hst.initBS.s_ta_le_t1
  have hcSeq := hst.hcSeq
  have hcBeq := hst.hcBeq
  have hcGeq := hst.hcGeq
  have helapsed := fun a ha hab ↦ v9t_sched_elapsed_two d hst a ha hab
  have v9t_sTilt := fun q h2 hq ↦ v9t_sched_sTilt d hst q h2 hq
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, jj⟩ := d
  obtain ⟨m, rfl⟩ : ∃ m, jj = m + 1 := ⟨jj - 1, by simp at hj; omega⟩
  dsimp only [LeafData.pd, LeafData.S] at hletters hcaps hhor hfit hhyp hidx htin hvarpi hstail
                                          hs_pos hσ_pos hvEq hsEq hσEq hs0 hGam hLam hlamMax hbl
                                          htIn hvth_anchor hreg hta_mem hta1 hcSeq hcBeq hcGeq
                                          helapsed v9t_sTilt hCdef ⊢
  intro hn hG _ _ hEq hsolPre hB l hl c hc x hx hx0 hIn t ht
  have ht1 : (Readout.stageSetup (protocolData W.CS P N1 k) (m + 1)).tin ≤
      (Readout.stageSetup (protocolData W.CS P N1 k) (m + 1)).t1 (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th := hta_mem.1.trans hta1
  obtain ⟨hy, hy0, hyx, hypre⟩ := c3_gluedSteer_solvesOn_fieldAt hreg ht1 hsolPre l hc.1 hx hx0
  generalize hydef : (fun s ↦
      if s ≤ (Readout.stageSetup
        (protocolData W.CS P N1 k) (m + 1)).t1 (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th then
      (Readout.stageSetup (protocolData W.CS P N1 k) (m + 1)).preSteer (protocolData W.CS P N1 k).pr
       (protocolData W.CS P N1 k).th s else x s) = y at hy hy0 hyx hypre
  have hrec' := hrec W L P eps epsS N1 k hst.hW hst.hL hst.hDom hst.hP hst.hPW hst.hε
      hst.hεle hst.hεs
    hst.hsmall hst.hk hst.hschedF (m + 1)
  have hmem : (steerList cS (protocolData W.CS P N1 k) (m + 1)).get ⟨n, hn⟩ ∈
      carriedSegments cS.carried (protocolData W.CS P N1 k) (m + 1) :=
    stC_get_mem_carried cS _ (m + 1) n hn0 hn
  have hty0 : y ((Protocol.readout W P N1 k).tIn (m + 1 + 1)) =
      (Readout.stageSetup (protocolData W.CS P N1 k) (m + 1)).x0 := by rw [htIn]; exact hy0
  have hhzn : c - (Protocol.readout W P N1 k).tIn (m + 1 + 1) ≤
      2 * (W.CS / (Protocol.readout W P N1 k).sigma (m + 1 + 1 - 2)) := by
    rw [htIn, show m + 1 + 1 - 2 = m + 1 - 1 from by omega, ← hhor]
    have htb : (Readout.stageSetup (protocolData W.CS P N1 k) (m + 1)).tb
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th =
        (Readout.stageSetup (protocolData W.CS P N1 k) (m + 1)).ta (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th +
        (Readout.stageSetup (protocolData W.CS P N1 k) (m + 1)).inp.blendLen /
        (Readout.stageSetup (protocolData W.CS P N1 k) (m + 1)).inp.Gam +
        (Readout.stageSetup (protocolData W.CS P N1 k) (m + 1)).inp.steerLen /
        (Readout.stageSetup (protocolData W.CS P N1 k) (m + 1)).inp.Gam := rfl
    have hthor : (Readout.stageSetup (protocolData W.CS P N1 k) (m + 1)).thor =
        (Readout.stageSetup (protocolData W.CS P N1 k) (m + 1)).tin +
        (Readout.stageSetup (protocolData W.CS P N1 k) (m + 1)).inp.horizon := rfl
    have h2 := hta_mem.2
    linarith only [htb, hthor, h2, hc.2, hfit.1, hfit.2]
  have hbox : ∀ s ∈ Icc ((Protocol.readout W P N1 k).tIn (m + 1 + 1)) c,
      C3BoxItems W P eps N1 k (readoutOfCurve (frameOf P (protocolData W.CS P N1 k))
        (Readout.stageSetup (protocolData W.CS P N1 k) (m + 1)).P y) (m + 1) s := by
    intro s hs
    rw [htIn] at hs
    rcases le_or_gt s ((Readout.stageSetup (protocolData W.CS P N1 k) (m + 1)).t1
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th) with hs1 | hs1
    · have hys : y s = (Readout.stageSetup (protocolData W.CS P N1 k) (m + 1)).preSteer
          (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th s := hypre ⟨hs.1, hs1⟩
      rcases le_or_gt s ((Readout.stageSetup (protocolData W.CS P N1 k) (m + 1)).ta
          (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th) with hsa | hsa
      · have hyg : y s = (Readout.stageSetup (protocolData W.CS P N1 k) (m + 1)).virtualGrowth
            (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th s := by
          rw [hys]; exact hEq ⟨hs.1, hsa⟩
        have hGs := hG s ⟨hs.1, hsa.trans hta_mem.2⟩
        rw [← hyg, hcGeq] at hGs
        exact c3_boxItems_of_growthRecovered W L P eps epsS N1 k (m + 1) (by omega) hW
          (by linarith only [hsw.ampHold_eps, hε]) (fun i hi ↦ (hσ_pos i hi).le)
            (fun i hi ↦ (hs_pos i hi).le) y s hGs
      · have hBs := hB s ⟨hsa.le, hs1⟩
        rw [← hys, hcBeq] at hBs
        refine c3_boxItems_of_blendRecovered W L P eps epsS N1 k (m + 1) (by omega) hW hε.le
          (fun i hi ↦ (hσ_pos i hi).le) (fun i hi ↦ (hs_pos i (by omega)).le) (fun _ ↦ ?_) y s hBs
        rw [Nat.add_sub_cancel, ← hsEq (m + 1), ← hsEq m]
        calc Real.exp 1 * L.kF * epsS * (Protocol.readout W P N1 k).sTilt P N1 k (m + 1 + 1)
            ≤ Real.exp 1 * L.kF * epsS *
              (epsS * (Protocol.readout W P N1 k).sTilt P N1 k (m + 1)) :=
              mul_le_mul_of_nonneg_left hstail (by have := hst.hL.kF_pos; positivity)
          _ = (Real.exp 1 * L.kF * epsS * epsS) * (Protocol.readout W P N1 k).sTilt P N1 k
              (m + 1) := by ring
          _ ≤ W.cvth / 4 * (Protocol.readout W P N1 k).sTilt P N1 k (m + 1) :=
              mul_le_mul_of_nonneg_right hcaps.2.2.1
                (by rw [hsEq m]; exact (hs_pos m (by omega)).le)
    · have hIs := hIn s ⟨hs1.le, hs.2⟩
      rw [← hyx ⟨hs1.le, hs.2⟩, hcSeq] at hIs
      refine c3_boxItems_of_steerAssumed W L P eps epsS N1 k (m + 1) (by omega)
          (fun h2 ↦ ?_) y s hIs
      rw [Nat.add_sub_cancel, ← hvEq (by omega), ← hsEq m]
      calc 2 * (W.Cphi + W.Cvth) * (Protocol.readout W P N1 k).varpi P N1 k (m + 1 + 1)
          ≤ 2 * (W.Cphi + W.Cvth) * (epsS * (Protocol.readout W P N1 k).sTilt P N1 k (m + 1)) := by
            apply mul_le_mul_of_nonneg_left (hvarpi (by omega))
            have := mul_pos hst.hP.cLam_pos (zero_lt_one.trans_le hst.hP.one_le_H2)
            linarith only [this, hst.hPW.Cphi_gt, hW.Cvth_gt]
        _ = (2 * (W.Cphi + W.Cvth) * epsS) * (Protocol.readout W P N1 k).sTilt P N1 k
            (m + 1) := by ring
        _ ≤ W.cvth / 4 * (Protocol.readout W P N1 k).sTilt P N1 k (m + 1) :=
            mul_le_mul_of_nonneg_right hcaps.1 (by rw [hsEq m]; exact (hs_pos m (by omega)).le)
  have hagree := StageAnalysis.OldStrainDriftStatement.c3_agree_tIn W P N1 k (m + 1) hidx htin hty0
  have hR := hrec' l ⟨hl.1, by rw [← hlamMax]; exact hl.2⟩ y c (by omega) hframe.1
      hframe.2.1 hframe.2.2.1
    hframe.2.2.2.1 hframe.2.2.2.2 hty0 hagree.1 hagree.2 (by rw [htIn]; exact hy) hhyp
    (by rw [htIn]; exact ht1.trans hc.1) hhzn hbox t ⟨by rw [htIn]; exact ht1.trans ht.1, ht.2⟩
  have hyt : y t = x t := hyx ⟨ht.1, ht.2⟩
  obtain ⟨hΩA, _, hϑ, hϑ1⟩ := hR
  obtain ⟨_, e2, _, _, e5, e6, e7, e8, -, -, -, -, -, -⟩ := hletters
  have hloΩ : ∀ i : Fin (m + 1 - 1), cS.carried.omOldLoR * sigAt (protocolData W.CS P N1 k) i ≤
      (x t).Omega ⟨i.val, by omega⟩ := by
    intro i
    have h := (hΩA (i.val + 1) (by omega) (by omega)).2.2.1
    rw [c3_R_Omega_succ (frameOf P (protocolData W.CS P N1 k))
        (Readout.stageSetup (protocolData W.CS P N1 k) (m + 1)).P y ⟨i.val, by omega⟩ t,
        hyt, hσEq] at h
    rw [e5]
    have hm : (L.kOmegaLand + L.kOmegaIncr) * epsS ≤
        max L.kWitness (L.kOmegaLand + L.kOmegaIncr) * epsS :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hεs.le
    have hσ := (hσ_pos i (by omega)).le
    have hcw : W.cW ≤ 1 / 3 - L.kOmegaLand * epsS := by
      nlinarith only [hsw.omega_window.1, hm, hkOI, hεs]
    exact (mul_le_mul_of_nonneg_right hcw hσ).trans h
  have hloA : ∀ i : Fin (m + 1 - 1),
      1 - cS.carried.aOldTolR ≤
        Readings.Aamp (Readout.stageSetup (protocolData W.CS P N1 k) (m + 1)).P (x t)
        ⟨i.val, by omega⟩ / sigAt (protocolData W.CS P N1 k) i ^ 2 := by
    intro i
    have h := (hΩA (i.val + 1) (by omega) (by omega)).2.2.2.2.1
    rw [c3_R_Aamp_succ W P N1 k (m + 1) y ⟨i.val, by omega⟩ t, hyt, hσEq] at h
    rw [e2]
    linarith only [h, hsw.ampHold_eps]
  have hloV : ∀ i : Fin (m + 1), cS.carried.vthOldLoR * tiltScaleAt (protocolData W.CS P N1 k) i ≤
      varthetaIdx (Readout.stageSetup (protocolData W.CS P N1 k) (m + 1)).P (x t) i.castSucc := by
    intro i
    rw [e7]
    have hcast : (i.castSucc : Fin (m + 1 + 1)) = ⟨i.val, by omega⟩ := rfl
    rw [hcast, ← hyt, ← c3_R_vartheta_succ (frameOf P (protocolData W.CS P N1 k))
        (Readout.stageSetup (protocolData W.CS P N1 k) (m + 1)).P y ⟨i.val, by omega⟩ t]
    rcases Nat.eq_zero_or_pos i.val with hi0 | hi0
    · simp only [hi0, zero_add]
      rw [hϑ1, show tiltScaleAt (protocolData W.CS P N1 k) 0 = P.sStar from hs0]
      have hcv : W.cvth ≤ 1 := by
        have h := hsw.vartheta_window.1
        have : 0 ≤ max L.kVarthetaFloor L.kVarthetaLand * epsS :=
          mul_nonneg (hkVF.le.trans (le_max_left _ _)) hεs.le
        linarith only [h, this]
      exact (mul_le_mul_of_nonneg_right hcv hst.hP.sStar_pos.le).trans_eq (one_mul _)
    · have h := (hϑ (i.val + 1) (by omega) (by omega)).1
      rw [hsEq] at h
      have hm : L.kVarthetaFloor * epsS ≤ max L.kVarthetaFloor L.kVarthetaLand * epsS :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hεs.le
      have hcv : W.cvth ≤ 2 / 3 - L.kVarthetaFloor * epsS := by
        linarith only [hsw.vartheta_window.1, hm]
      exact (mul_le_mul_of_nonneg_right hcv (hs_pos i (by omega)).le).trans h
  have hwinΩ : ∀ i : Fin (m + 1 - 1), (x t).Omega ⟨i.val, by omega⟩ ≤
      cS.carried.omOldHiR * sigAt (protocolData W.CS P N1 k) i := by
    intro i
    have h := (hΩA (i.val + 1) (by omega) (by omega)).2.2.2.1
    rw [c3_R_Omega_succ (frameOf P (protocolData W.CS P N1 k))
        (Readout.stageSetup (protocolData W.CS P N1 k) (m + 1)).P y ⟨i.val, by omega⟩ t,
      hyt, hσEq, hsEq, Bridge.readout_tB_eq_tIn_succ] at h
    rw [e6]
    have hel := helapsed (i.val + 3) (by omega) (by omega)
    rw [show i.val + 3 - 2 = i.val + 1 from by omega, hσEq] at hel
    have hσ := hσ_pos i (by omega)
    have hs := (v9t_sTilt (i.val + 2) (by omega) (by omega))
    rw [hsEq] at hs
    have htt : t - (Protocol.readout W P N1 k).tIn (i.val + 1 + 2) ≤
        W.CT / sigAt (protocolData W.CS P N1 k) i := by
      have h1 : t - (Readout.stageSetup (protocolData W.CS P N1 k) (m + 1)).tin ≤
          2 * (Readout.stageSetup (protocolData W.CS P N1 k) (m + 1)).inp.horizon := by
        have htb : (Readout.stageSetup (protocolData W.CS P N1 k) (m + 1)).tb
            (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th =
            (Readout.stageSetup (protocolData W.CS P N1 k) (m + 1)).ta (protocolData W.CS P N1 k).pr
              (protocolData W.CS P N1 k).th +
              (Readout.stageSetup (protocolData W.CS P N1 k) (m + 1)).inp.blendLen /
                (Readout.stageSetup (protocolData W.CS P N1 k) (m + 1)).inp.Gam +
              (Readout.stageSetup (protocolData W.CS P N1 k) (m + 1)).inp.steerLen /
                (Readout.stageSetup (protocolData W.CS P N1 k) (m + 1)).inp.Gam := rfl
        have hthor : (Readout.stageSetup (protocolData W.CS P N1 k) (m + 1)).thor =
            (Readout.stageSetup (protocolData W.CS P N1 k) (m + 1)).tin +
              (Readout.stageSetup (protocolData W.CS P N1 k) (m + 1)).inp.horizon := rfl
        linarith only [htb, hthor, hta_mem.2, hc.2, ht.2, hfit.1, hfit.2]
      rw [show i.val + 1 + 2 = i.val + 3 from by omega]
      rw [← htIn] at h1
      linarith only [h1, hel]
    have hincr : L.kOmRate * sigAt (protocolData W.CS P N1 k) i ^ 2 *
        tiltScaleAt (protocolData W.CS P N1 k) (i.val + 1) *
        (t - (Protocol.readout W P N1 k).tIn (i.val + 1 + 2)) ≤
          L.kOmegaIncr * epsS * sigAt (protocolData W.CS P N1 k) i := by
      have hkR := hst.hL.kOmRate_pos
      have hCT : 0 ≤ W.CT := by unfold StageWindows.CT; linarith only [hW.CS_gt]
      have h2 : sigAt (protocolData W.CS P N1 k) i *
          (t - (Protocol.readout W P N1 k).tIn (i.val + 1 + 2)) ≤ W.CT := by
        rcases le_or_gt 0 (t - (Protocol.readout W P N1 k).tIn (i.val + 1 + 2)) with _ | hneg
        · calc sigAt (protocolData W.CS P N1 k) i * (t -
              (Protocol.readout W P N1 k).tIn (i.val + 1 + 2))
              ≤ sigAt (protocolData W.CS P N1 k) i * (W.CT / sigAt (protocolData W.CS P N1 k) i) :=
                mul_le_mul_of_nonneg_left htt hσ.le
            _ = W.CT := by rw [← mul_div_assoc]; exact mul_div_cancel_left₀ _ hσ.ne'
        · have : sigAt (protocolData W.CS P N1 k) i *
              (t - (Protocol.readout W P N1 k).tIn (i.val + 1 + 2)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hσ.le hneg.le
          linarith only [this, hCT]
      have h3 : L.kOmRate * sigAt (protocolData W.CS P N1 k) i ^ 2 *
          tiltScaleAt (protocolData W.CS P N1 k) (i.val + 1) *
          (t - (Protocol.readout W P N1 k).tIn (i.val + 1 + 2)) =
          (L.kOmRate * sigAt (protocolData W.CS P N1 k) i *
            tiltScaleAt (protocolData W.CS P N1 k) (i.val + 1)) *
            (sigAt (protocolData W.CS P N1 k) i *
              (t - (Protocol.readout W P N1 k).tIn (i.val + 1 + 2))) := by ring
      rw [h3]
      calc (L.kOmRate * sigAt (protocolData W.CS P N1 k) i *
            tiltScaleAt (protocolData W.CS P N1 k) (i.val + 1)) *
            (sigAt (protocolData W.CS P N1 k) i *
              (t - (Protocol.readout W P N1 k).tIn (i.val + 1 + 2)))
          ≤ (L.kOmRate * sigAt (protocolData W.CS P N1 k) i *
            tiltScaleAt (protocolData W.CS P N1 k) (i.val + 1)) * W.CT :=
            mul_le_mul_of_nonneg_left h2 (by have := hs.1; positivity)
        _ = (L.kOmRate * W.CT) * tiltScaleAt (protocolData W.CS P N1 k) (i.val + 1) *
            sigAt (protocolData W.CS P N1 k) i := by ring
        _ ≤ L.kOmegaIncr * epsS * sigAt (protocolData W.CS P N1 k) i := by
            apply mul_le_mul_of_nonneg_right _ hσ.le
            exact mul_le_mul hst.hDom.kOmegaIncr_dom2 hs.2.1 hs.1.le hkOI.le
    have hCW : (1 + W.vbar + L.kOmegaLand * epsS) * sigAt (protocolData W.CS P N1 k) i +
        L.kOmegaIncr * epsS * sigAt (protocolData W.CS P N1 k) i ≤
        W.CW * sigAt (protocolData W.CS P N1 k) i := by
      have := mul_le_mul_of_nonneg_right hsw.omega_window.2 hσ.le
      linarith only [this]
    linarith only [h, hincr, hCW]
  have hwinA : ∀ i : Fin (m + 1 - 1),
      Readings.Aamp (Readout.stageSetup (protocolData W.CS P N1 k) (m + 1)).P (x t)
        ⟨i.val, by omega⟩ / sigAt (protocolData W.CS P N1 k) i ^ 2 ≤
        1 + cS.carried.aOldTolR := by
    intro i
    have h := (hΩA (i.val + 1) (by omega) (by omega)).2.2.2.2.2.1
    rw [c3_R_Aamp_succ W P N1 k (m + 1) y ⟨i.val, by omega⟩ t, hyt, hσEq] at h
    rw [e2]
    linarith only [h, hsw.ampHold_eps]
  have hwinV : ∀ i : Fin (m + 1),
      varthetaIdx (Readout.stageSetup (protocolData W.CS P N1 k) (m + 1)).P (x t) i.castSucc ≤
      cS.carried.vthOldHiR * tiltScaleAt (protocolData W.CS P N1 k) i := by
    intro i
    rw [e8]
    have hcast : (i.castSucc : Fin (m + 1 + 1)) = ⟨i.val, by omega⟩ := rfl
    rw [hcast, ← hyt, ← c3_R_vartheta_succ (frameOf P (protocolData W.CS P N1 k))
        (Readout.stageSetup (protocolData W.CS P N1 k) (m + 1)).P y ⟨i.val, by omega⟩ t]
    rcases Nat.eq_zero_or_pos i.val with hi0 | hi0
    · simp only [hi0, zero_add]
      rw [hϑ1, show tiltScaleAt (protocolData W.CS P N1 k) 0 = P.sStar from hs0]
      have hCv : 1 ≤ W.Cvth := hW.Cvth_gt.le
      exact (one_mul P.sStar).symm.trans_le (mul_le_mul_of_nonneg_right hCv hst.hP.sStar_pos.le)
    · have h := (hϑ (i.val + 1) (by omega) (by omega)).2
      have ha := hvth_anchor (i.val + 1) (by omega) (by omega)
      rw [hsEq, hCdef] at ha
      change (Protocol.readout W P N1 k).vartheta (i.val + 1)
          ((Protocol.readout W P N1 k).tIn (m + 1 + 1)) ≤
        (1 + L.kVarthetaHi * epsS) * tiltScaleAt (protocolData W.CS P N1 k) i at ha
      have hw := mul_le_mul_of_nonneg_right hsw.vartheta_window.2 (hs_pos i (by omega)).le
      exact h.trans (ha.trans hw)
  change ((steerList cS (protocolData W.CS P N1 k) (m + 1)).get ⟨n, hn⟩).lo' ≤
      ((steerList cS (protocolData W.CS P N1 k) (m + 1)).get ⟨n, hn⟩).f (x t) ∧
    ((steerList cS (protocolData W.CS P N1 k) (m + 1)).get ⟨n, hn⟩).f (x t) ≤
      ((steerList cS (protocolData W.CS P N1 k) (m + 1)).get ⟨n, hn⟩).hi'
  rcases stC_mem_carried_cases cS.carried (protocolData W.CS P N1 k) (m + 1) hmem with ⟨i, hi⟩ |
      ⟨i, hi⟩ | ⟨i, hi⟩ <;> rw [hi]
  · exact ⟨hloΩ i, hwinΩ i⟩
  · exact ⟨hloA i, hwinA i⟩
  · exact ⟨hloV i, hwinV i⟩

end SteerOlderLayersUpperStatement

open Leaves.SteerOlderLayersUpperStatement AffineCore.StageAnalysis in
/-- For every steer box index `n ≥ 13`, every generic stage and every kick `λ ∈ [0, λ_max]`, a
steer-phase solution in the assumed bands keeps the carried observable `n` below its recovered upper
edge. Derived from `OlderLayersDriftAlongStatement`. -/
theorem SteerOlderLayersUpperStatement.proof (hrec : OlderLayersDriftAlongStatement) :
    SteerOlderLayersUpperStatement := by
  intro n hn0 d hst hn hG hsolG hAmp hEq hsolPre hB l hl c hc x hx hx0 hIn t ht
  exact (carriedS_bounds_of_steerAssumed hrec n hn0 d hst hn hG hsolG hAmp hEq hsolPre hB l hl c
      hc x hx hx0 hIn t ht).2

end Leaves
end AffineCore
