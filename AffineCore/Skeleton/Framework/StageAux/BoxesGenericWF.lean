/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.BoxesGeneric
public import AffineCore.Skeleton.Framework.StageAux.BoxesWF
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# The blend and steer boxes are well formed

We prove `Boxes.WellFormed` for the generic blend and steer boxes of `BoxesGeneric`
(`blendBoxes_wellFormed`, `steerBoxes_wellFormed`), the three well-formedness fields `wfB` and `wfS`
of the stage leaves. The compact set `confine` sits inside `confiningCore` and is compact, it lies
in the open set of the stage when `ConfineInside` holds, every observable of the two lists is
continuous there, and the strictness bundles `BlendStrict` and `SteerStrict` give strictly nested
bands for positive scales.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace BoxesGenericWF

open Protocol Protocol.StageSetup BoxesGeneric BoxesWF

/-- `confine` lies in the compact core `confiningCore` with the caps of `ConfineConsts`. -/
private theorem confine_subset_confiningCore (cc : ConfineConsts) (pd : ProtocolData) (j : ℕ) :
    confine cc pd j ⊆ confiningCore cc.psiMax (fun i ↦ cc.frameK / tiltScaleAt pd i)
      (thetaCap cc pd j) (omegaCap cc pd j) := by
  intro x hx
  exact ⟨hx.1, fun i ↦ ⟨(hx.2 i).1, (hx.2 i).2.1, (hx.2 i).2.2.1, (hx.2 i).2.2.2.1⟩⟩

/-- The set `confine` is closed. -/
private theorem isClosed_confine (cc : ConfineConsts) (pd : ProtocolData) (j : ℕ) :
    IsClosed (confine cc pd j) := by
  set A := confiningCore (m := j + 1) cc.psiMax (fun i ↦ cc.frameK / tiltScaleAt pd i)
    (thetaCap cc pd j) (omegaCap cc pd j)
  set P := (setupAt pd j).P
  have hAc : IsClosed A := isClosed_confiningCore _ _ _ _
  have hzc : ∀ i : Fin (j + 1),
      ContinuousOn (fun x : StageState (j + 1) ↦ Readings.zeta P x i) A :=
    fun i ↦ (continuousOn_zeta_det_ne P i).mono (confiningCore_subset_det_ne _ _ _ _ i)
  have h1 : ∀ i : Fin (j + 1),
      IsClosed (A ∩ (fun x ↦ ‖Readings.zeta P x i‖) ⁻¹' Icc cc.lenLo cc.lenHi) :=
    fun i ↦ (hzc i).norm.preimage_isClosed_of_isClosed hAc isClosed_Icc
  have h2 : ∀ i : Fin (j + 1),
      IsClosed (A ∩ (fun x ↦ (Readings.zeta P x i) 1) ⁻¹' Ici (1 / 8 : ℝ)) := fun i ↦
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).continuous.comp_continuousOn
      (hzc i)).preimage_isClosed_of_isClosed (t := Ici (1 / 8 : ℝ)) hAc isClosed_Ici
  have h3 : ∀ i : Fin (j + 1),
      IsClosed (A ∩ {x | j ≤ i.val + 1 → cc.z2Lo ≤ (Readings.zeta P x i) 1}) := fun i ↦ by
    by_cases hji : j ≤ i.val + 1
    · have hset : {x : StageState (j + 1) | j ≤ i.val + 1 → cc.z2Lo ≤ (Readings.zeta P x i) 1} =
          (fun x ↦ (Readings.zeta P x i) 1) ⁻¹' Ici cc.z2Lo := by
        ext x; simp only [mem_ofPred_eq, mem_preimage, mem_Ici]; exact ⟨fun h ↦ h hji, fun h _ ↦ h⟩
      rw [hset]
      exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).continuous.comp_continuousOn
        (hzc i)).preimage_isClosed_of_isClosed (t := Ici cc.z2Lo) hAc isClosed_Ici
    · have hset : {x : StageState (j + 1) | j ≤ i.val + 1 → cc.z2Lo ≤ (Readings.zeta P x i) 1} =
          univ := by cas
      rw [hset, inter_univ]; exact hAc
  have hEq : confine cc pd j = A ∩ ⋂ i : Fin (j + 1),
      ((A ∩ (fun x ↦ ‖Readings.zeta P x i‖) ⁻¹' Icc cc.lenLo cc.lenHi) ∩
        ((A ∩ (fun x ↦ (Readings.zeta P x i) 1) ⁻¹' Ici (1 / 8 : ℝ)) ∩
          (A ∩ {x | j ≤ i.val + 1 → cc.z2Lo ≤ (Readings.zeta P x i) 1}))) := by
    ext x
    simp only [mem_inter_iff, mem_iInter, mem_preimage, mem_Icc, mem_Ici, mem_ofPred_eq]
    constructor
    · intro hx
      have hxA : x ∈ A := confine_subset_confiningCore cc pd j hx
      exact ⟨hxA, fun i ↦ ⟨⟨hxA, (hx.2 i).2.2.2.2.1, (hx.2 i).2.2.2.2.2.1⟩,
        ⟨hxA, (hx.2 i).2.2.2.2.2.2.1⟩, hxA, (hx.2 i).2.2.2.2.2.2.2⟩⟩
    · rintro ⟨hxA, h⟩
      refine ⟨hxA.1, fun i ↦ ?_⟩
      obtain ⟨hd, hM, hT, hO⟩ := hxA.2 i
      exact ⟨hd, hM, hT, hO, (h i).1.2.1, (h i).1.2.2, (h i).2.1.2, (h i).2.2.2⟩
  rw [hEq]
  exact hAc.inter (isClosed_iInter (fun i ↦ (h1 i).inter ((h2 i).inter (h3 i))))

/-- The set `confine` is compact. -/
private theorem isCompact_confine (cc : ConfineConsts) (pd : ProtocolData) (j : ℕ) :
    IsCompact (confine cc pd j) :=
  (isCompact_confiningCore _ _ _ _).of_isClosed_subset (isClosed_confine cc pd j)
    (confine_subset_confiningCore cc pd j)

/-- `confine` lies in the open set `U` of stage `j` when `detLo < 1` and the thresholds for the
length and the vertical component are below those of `confine`. -/
private theorem confine_subset_U (cc : ConfineConsts) (pd : ProtocolData) (j : ℕ)
    (hdet : pd.th.detLo < 1) (hlen : pd.th.lenLo < cc.lenLo) (hz2 : pd.th.z2Lo < cc.z2Lo) :
    confine cc pd j ⊆ (setupAt pd j).U pd.th := by
  intro x hx i
  obtain ⟨hd, -, -, -, hlo, -, -, h2⟩ := hx.2 i
  refine ⟨?_, hlen.trans_le hlo, fun hi ↦ hz2.trans_le (h2 (by omega))⟩
  rw [hd]; exact hdet

/-- The tilt `tiltIdx` of a layer is continuous on `Uopen` for nonnegative thresholds. -/
private theorem continuousOn_tiltIdx {m : ℕ} {th : StageField.Thresholds} (hth : th.Nonneg)
    (P : Planting (m + 1)) (i : Fin (m + 1)) :
    ContinuousOn (fun x : StageState (m + 1) ↦ tiltIdx P x i) (StageField.Uopen th P) :=
  continuousOn_Uopen_arcsinTilt hth P i

/-- The relative tilt `varthetaIdx` of a layer is continuous on `Uopen` for nonnegative
thresholds. -/
private theorem continuousOn_varthetaIdx {m : ℕ} {th : StageField.Thresholds} (hth : th.Nonneg)
    (P : Planting (m + 1)) (i : Fin (m + 1)) :
    ContinuousOn (fun x : StageState (m + 1) ↦ varthetaIdx P x i) (StageField.Uopen th P) := by
  unfold varthetaIdx
  by_cases h : i.val = 0
  · simp only [h, dite_eq_left]
    exact (continuousOn_tiltIdx hth P i).sub (continuousOn_Uopen_psi th P).neg
  · simp only [h, dite_eq_right, not_false_eq_true]
    exact (continuousOn_tiltIdx hth P i).sub (continuousOn_tiltIdx hth P _)

/-- Every observable of the carried boxes is continuous on `Uopen` of stage `j`. -/
private theorem continuousOn_carried {th : StageField.Thresholds} (hth : th.Nonneg)
    (c : CarriedConsts) (pd : ProtocolData) (j : ℕ) :
    ∀ b ∈ carriedSegments c pd j,
      ContinuousOn b.f (StageField.Uopen th (setupAt pd j).P) := by
  intro b hb
  simp only [carriedSegments, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hb
  rcases hb with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
  · exact continuousOn_Uopen_Omega th _ _
  · exact (continuousOn_Uopen_Aamp hth _ _).div_const _
  · exact continuousOn_varthetaIdx hth _ _

/-- Every observable of the steer list is continuous on `Uopen` of stage `j`. -/
private theorem continuousOn_steerList {th : StageField.Thresholds} (hth : th.Nonneg)
    (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) :
    ∀ b ∈ steerList c pd j, ContinuousOn b.f (StageField.Uopen th (setupAt pd j).P) := by
  intro b hb
  simp only [steerList, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hb
  rcases hb with
    (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hb
  · exact continuousOn_tiltIdx hth _ _
  · exact continuousOn_tiltIdx hth _ _
  · exact continuousOn_varthetaIdx hth _ _
  · exact continuousOn_Uopen_Omega th _ _
  · exact continuousOn_Uopen_zetaNorm hth _ _
  · exact (continuousOn_Uopen_rho hth _ _).sub continuousOn_const
  · exact (continuousOn_Uopen_Aamp hth _ _).div_const _
  · exact (continuousOn_Uopen_zetaNorm hth _ _).div_const _
  · exact (continuousOn_Uopen_Omega th _ _).div_const _
  · exact (continuousOn_Uopen_zetaNorm hth _ _).div_const _
  · exact (continuousOn_Uopen_Omega th _ _).div_const _
  · exact (continuousOn_Uopen_Pamp th _ _).div_const _
  · exact continuousOn_Uopen_psi th _
  · exact continuousOn_carried hth _ pd j b hb

/-- Every observable of the blend list is continuous on `Uopen` of stage `j`, given positive scales
(the slope ratio needs `u* > 0` and a positive seed amplitude). -/
private theorem continuousOn_blendList {th : StageField.Thresholds} (hth : th.Nonneg)
    (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) (hp : ScalesPos pd j) :
    ∀ b ∈ blendList c pd j, ContinuousOn b.f (StageField.Uopen th (setupAt pd j).P) := by
  intro b hb
  simp only [blendList, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hb
  rcases hb with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hb
  · exact continuousOn_tiltIdx hth _ _
  · exact continuousOn_tiltIdx hth _ _
  · exact continuousOn_varthetaIdx hth _ _
  · exact continuousOn_Uopen_Omega th _ _
  · exact (continuousOn_Uopen_rho hth _ _).sub continuousOn_const
  · exact (continuousOn_Uopen_rho hth _ _).sub continuousOn_const
  · exact (continuousOn_Uopen_Aamp hth _ _).div_const _
  · exact (continuousOn_Uopen_Pamp th _ _).div_const _
  · exact (SlopeRatio.continuous_slopeRatio hp.ustar_pos.ne' hp.seedAmp_pos _).continuousOn
  · exact continuousOn_Uopen_psi th _
  · exact continuousOn_carried hth _ pd j b hb

/-- `CarriedStrict` and positive scales make every carried box strictly nested. -/
private theorem carried_strict {c : CarriedConsts} (hc : CarriedStrict c) {pd : ProtocolData}
    {j : ℕ} (hp : ScalesPos pd j) :
    ∀ b ∈ carriedSegments c pd j, b.lo < b.lo' ∧ b.hi' < b.hi := by
  intro b hb
  simp only [carriedSegments, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hb
  rcases hb with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
  · have hσ : 0 < sigAt pd i := hp.sig i (by omega)
    exact ⟨mul_lt_mul_of_pos_right hc.omOldLo hσ, mul_lt_mul_of_pos_right hc.omOldHi hσ⟩
  · have := hc.aOld
    exact ⟨by dsimp only [spec_AratioOld]; linarith, by dsimp only [spec_AratioOld]; linarith⟩
  · have hs : 0 < tiltScaleAt pd i := hp.tilt i (by omega)
    exact ⟨mul_lt_mul_of_pos_right hc.vthOldLo hs, mul_lt_mul_of_pos_right hc.vthOldHi hs⟩

/-- `SteerStrict` and positive scales make every steer box strictly nested, for `j ≥ 1`. -/
private theorem steer_strict {c : SteerBoxConsts} (hc : SteerStrict c) {pd : ProtocolData} {j : ℕ}
    (hp : ScalesPos pd j) (hj : 1 ≤ j) :
    ∀ b ∈ steerList c pd j, b.lo < b.lo' ∧ b.hi' < b.hi := by
  intro b hb
  have hs : 0 < tiltScaleAt pd j := hp.tilt j le_rfl
  have hσ : 0 < sigAt pd (j - 1) := hp.sig (j - 1) (by omega)
  have hϖ : 0 < varpiAt pd j := hp.varpi
  simp only [steerList, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hb
  have hss : 0 < sStarAt pd := hp.sStar_pos
  rcases hb with
    (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hb
  · have := hc.phiPrev
    exact ⟨by dsimp only [specPhiPrevS]; nlinarith, by dsimp only [specPhiPrevS]; nlinarith⟩
  · have h1 := hc.phiTopVarpi; have h2 := hc.phiTopS
    exact ⟨by dsimp only [specPhiTopS]; nlinarith, by dsimp only [specPhiTopS]; nlinarith⟩
  · exact ⟨mul_lt_mul_of_pos_right hc.vthTopLo hs, mul_lt_mul_of_pos_right hc.vthTopHi hs⟩
  · exact ⟨mul_lt_mul_of_pos_right hc.omPrevLo hσ, mul_lt_mul_of_pos_right hc.omPrevHi hσ⟩
  · exact ⟨hc.lenLo, hc.lenHi⟩
  · have := hc.carried.rhoDriftPrev
    exact ⟨by dsimp only [specRhoDriftPrev]; linarith, by dsimp only [specRhoDriftPrev]; linarith⟩
  · have := hc.carried.aPrev
    exact ⟨by dsimp only [specAratioPrev]; linarith, by dsimp only [specAratioPrev]; linarith⟩
  · exact ⟨hc.chiRatLo, hc.chiRatHi⟩
  · exact ⟨hc.wLo, hc.wHi⟩
  · exact ⟨hc.chiSharpLo, hc.chiSharpHi⟩
  · exact ⟨hc.wSharpLo, hc.wHi⟩
  · exact ⟨hc.pTopLo, hc.pTopHi⟩
  · have := hc.psiTol
    exact ⟨by dsimp only [specPsiS, psiSpec]; nlinarith,
      by dsimp only [specPsiS, psiSpec]; nlinarith⟩
  · exact carried_strict hc.carried hp b hb

/-- `BlendStrict` and positive scales make every blend box strictly nested, for `j ≥ 1`. -/
theorem blend_strict {c : BlendBoxConsts} (hc : BlendStrict c) {pd : ProtocolData} {j : ℕ}
    (hp : ScalesPos pd j) (hj : 1 ≤ j) :
    ∀ b ∈ blendList c pd j, b.lo < b.lo' ∧ b.hi' < b.hi := by
  intro b hb
  have hs : 0 < tiltScaleAt pd j := hp.tilt j le_rfl
  have hσ : 0 < sigAt pd (j - 1) := hp.sig (j - 1) (by omega)
  have hϖ : 0 < varpiAt pd j := hp.varpi
  simp only [blendList, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hb
  have hss : 0 < sStarAt pd := hp.sStar_pos
  rcases hb with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hb
  · exact ⟨by dsimp only [specPhiPrevB]; nlinarith [hc.phiPrev],
      by dsimp only [specPhiPrevB]; nlinarith [hc.phiPrev]⟩
  · have h0 := hc.phiTopVarpiA_nonneg; have h1 := hc.phiTopLo; have h2 := hc.phiTopHi
    exact ⟨by dsimp only [specPhiTopB]; nlinarith, by dsimp only [specPhiTopB]; nlinarith⟩
  · have h := mul_lt_mul_of_pos_right hc.vthTopDrift hs
    exact ⟨by dsimp only [specVarthetaTopB]; linarith, by dsimp only [specVarthetaTopB]; linarith⟩
  · exact ⟨by dsimp only [specOmegaPrevB]; nlinarith [hc.omPrev],
      by dsimp only [specOmegaPrevB]; nlinarith [hc.omPrev]⟩
  · have := hc.rhoTopDrift
    exact ⟨by dsimp only [specRhoDriftTopB]; linarith, by dsimp only [specRhoDriftTopB]; linarith⟩
  · have := hc.carried.rhoDriftPrev
    exact ⟨by dsimp only [specRhoDriftPrev]; linarith, by dsimp only [specRhoDriftPrev]; linarith⟩
  · have := hc.carried.aPrev
    exact ⟨by dsimp only [specAratioPrev]; linarith, by dsimp only [specAratioPrev]; linarith⟩
  · exact ⟨hc.pTopLo, hc.pTopHi⟩
  · exact ⟨hc.slopeLo, hc.slopeHi⟩
  · have := hc.psiTol
    exact ⟨by dsimp only [specPsiB, psiSpec]; nlinarith,
      by dsimp only [specPsiB, psiSpec]; nlinarith⟩
  · exact carried_strict hc.carried hp b hb

/-- The steer boxes of stage `j ≥ 1` are well formed on the open set of the stage. -/
theorem steerBoxes_wellFormed (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) (hj : 1 ≤ j)
    (hth : pd.th.Nonneg) (hin : ConfineInside pd.th c.conf) (hc : SteerStrict c)
    (hp : ScalesPos pd j) :
    (steerBoxes c pd j).WellFormed ((setupAt pd j).U pd.th) :=
  Boxes.ofList_wellFormed _ _ (continuousOn_steerList hth c pd j)
    (fun b hb ↦ (steer_strict hc hp hj b hb).1) (fun b hb ↦ (steer_strict hc hp hj b hb).2)
    (isCompact_confine _ _ _) (confine_subset_U _ _ _ hin.det hin.len hin.z2)

/-- The blend boxes of stage `j ≥ 1` are well formed on the open set of the stage. -/
theorem blendBoxes_wellFormed (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) (hj : 1 ≤ j)
    (hth : pd.th.Nonneg) (hin : ConfineInside pd.th c.conf) (hc : BlendStrict c)
    (hp : ScalesPos pd j) :
    (blendBoxes c pd j).WellFormed ((setupAt pd j).U pd.th) :=
  Boxes.ofList_wellFormed _ _ (continuousOn_blendList hth c pd j hp)
    (fun b hb ↦ (blend_strict hc hp hj b hb).1) (fun b hb ↦ (blend_strict hc hp hj b hb).2)
    (isCompact_confine _ _ _) (confine_subset_U _ _ _ hin.det hin.len hin.z2)

end BoxesGenericWF
end StageAux
end Skeleton
end AffineCore
