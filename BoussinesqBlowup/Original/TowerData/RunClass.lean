/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.TowerData.RunClass.Basic

/-!
# Congruence of stage runs

A layer depends only on its kinematic data and its background on the interval in question: two
recipes that match layer `m` up to `τ` give the same temperature, vorticity, velocity and forces up
to `τ` (`layer_congr_of_isKinOn`), and recipes on backgrounds that agree up to `t₁` give the same
fields (`isPartialRun_of_isStageRun_auxCongr`). Hence a complete run of a stage is a partial run up
to every time (`isPartialRun_of_isStageRun`). The control schemes, the run classes and the records
are defined in `BoussinesqBlowup.TowerData.RunClass.Basic`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace BoussinesqBlowup
namespace Tower
open Layer ReducedSystem

/-- Partial sums respect agreement on `J`: if each `Z i` and `Z' i` have the same number of bands
and the same amplitudes at every time of `J`, in the temperature and in the vorticity part, then so
do the partial sums `Def46.sumTo Z n` and `Def46.sumTo Z' n`. -/
theorem sumTo_congr_on (J : Set ℝ) (Z Z' : ℕ → Pres2)
    (hZ : ∀ i, ((Z i).th.L = (Z' i).th.L ∧ ∀ t ∈ J, ∀ l s, (Z i).th.g l s t = (Z' i).th.g l s t) ∧
      ((Z i).om.L = (Z' i).om.L ∧ ∀ t ∈ J, ∀ l s, (Z i).om.g l s t = (Z' i).om.g l s t)) (n : ℕ) :
    ((Def46.sumTo Z n).th.L = (Def46.sumTo Z' n).th.L ∧
        ∀ t ∈ J, ∀ l s, (Def46.sumTo Z n).th.g l s t = (Def46.sumTo Z' n).th.g l s t) ∧
      ((Def46.sumTo Z n).om.L = (Def46.sumTo Z' n).om.L ∧
        ∀ t ∈ J, ∀ l s, (Def46.sumTo Z n).om.g l s t = (Def46.sumTo Z' n).om.g l s t) := by
  unfold Def46.sumTo
  induction n with
  | zero => exact ⟨⟨rfl, fun _ _ _ _ ↦ rfl⟩, ⟨rfl, fun _ _ _ _ ↦ rfl⟩⟩
  | succ n ih =>
    simp only [Pres2.sum, Pres2.add]
    exact ⟨layer_congr_of_isKinOn_auxC_add J _ _ _ _ ih.1.1 ih.1.2 (hZ (n + 1)).1.1
        (hZ (n + 1)).1.2,
      layer_congr_of_isKinOn_auxC_add J _ _ _ _ ih.2.1 ih.2.2 (hZ (n + 1)).2.1 (hZ (n + 1)).2.2⟩

/-- The velocity presentation `uMpres` built from phases and presentations that agree on `J` agrees
on `J`. -/
private theorem layer_congr_of_isKinOn_aux_uMpres (J : Set ℝ) (M : ℕ) (X X' : ℝ → R2 → ℝ)
    (N : ℝ) (m : Fin 2)
    (P P' : Analysis.Pres) (hX : ∀ t ∈ J, X' t = X t) (hL : P.L = P'.L)
    (hg : ∀ t ∈ J, ∀ l s, P.g l s t = P'.g l s t) :
    (uMpres M X N P m).L = (uMpres M X' N P' m).L ∧
      ∀ t ∈ J, ∀ l s, (uMpres M X N P m).g l s t = (uMpres M X' N P' m).g l s t :=
  ⟨by simp [uMpres, hL], fun t ht l s ↦ by funext x; simp [uMpres, hg t ht, hX t ht]⟩

/-- The gradient presentation `presGrad` built from agreeing phases and presentations agrees on `J`.
-/
theorem layer_congr_of_isKinOn_aux_presGrad (J : Set ℝ) (X X' : ℝ → R2 → ℝ) (N : ℝ) (i : Fin 2)
    (P P' : Analysis.Pres)
    (hX : ∀ t ∈ J, X' t = X t) (hL : P.L = P'.L) (hg : ∀ t ∈ J, ∀ l s, P.g l s t = P'.g l s t) :
    (presGrad X N i P).L = (presGrad X' N i P').L ∧
      ∀ t ∈ J, ∀ l s, (presGrad X N i P).g l s t = (presGrad X' N i P').g l s t :=
  ⟨by simp [presGrad, hL], fun t ht l s ↦ by funext x; simp [presGrad, hg t ht, hX t ht]⟩

/-- The frozen velocity presentation `uFrPres` built from agreeing wave vectors and presentations
agrees on `J`. -/
theorem layer_congr_of_isKinOn_aux_uFrPres (J : Set ℝ) (ξ ξ' : ℝ → R2) (m : Fin 2)
    (P P' : Analysis.Pres)
    (hξ : ∀ t ∈ J, ξ' t = ξ t) (hL : P.L = P'.L) (hg : ∀ t ∈ J, ∀ l s, P.g l s t = P'.g l s t) :
    (uFrPres ξ P m).L = (uFrPres ξ' P' m).L ∧
      ∀ t ∈ J, ∀ l s, (uFrPres ξ P m).g l s t = (uFrPres ξ' P' m).g l s t :=
  ⟨by simp [uFrPres, hL], fun t ht l s ↦ by funext x; simp [uFrPres, hg t ht, hξ t ht]⟩

/-- The transport force `Def46.Ft` of two recipes with the same phase, wave vector and background
jets on `J`, applied to agreeing families, agrees on `J`. -/
private theorem layer_congr_of_isKinOn_aux_Ft {κ : ℝ} {M : ℕ} {B B' : Background} (J : Set ℝ)
    (R : RecipeKin κ M B)
    (R' : RecipeKin κ M B') (N : ℝ) (Z Z' : ℕ → Pres2) (j : ℕ) (hX : ∀ t ∈ J, R'.X t = R.X t)
    (hxi : ∀ t ∈ J, R'.xi N t = R.xi N t)
    (hPMTh : ∀ t ∈ J, ∀ n, B'.PMTh n t = B.PMTh n t) (hPMU : ∀ t ∈ J, ∀ n, B'.PMU n t = B.PMU n t)
    (hPMOm : ∀ t ∈ J, ∀ n, B'.PMOm n t = B.PMOm n t) (hG : ∀ t ∈ J, B'.G t = B.G t)
    (hZ : ∀ i, ((Z i).th.L = (Z' i).th.L ∧ ∀ t ∈ J, ∀ l s, (Z i).th.g l s t = (Z' i).th.g l s t) ∧
      ((Z i).om.L = (Z' i).om.L ∧ ∀ t ∈ J, ∀ l s, (Z i).om.g l s t = (Z' i).om.g l s t)) :
    ((Def46.Ft R N Z j).th.L = (Def46.Ft R' N Z' j).th.L ∧
        ∀ t ∈ J, ∀ l s, (Def46.Ft R N Z j).th.g l s t = (Def46.Ft R' N Z' j).th.g l s t) ∧
      ((Def46.Ft R N Z j).om.L = (Def46.Ft R' N Z' j).om.L ∧
        ∀ t ∈ J, ∀ l s, (Def46.Ft R N Z j).om.g l s t = (Def46.Ft R' N Z' j).om.g l s t) := by
  have hsum := sumTo_congr_on J Z Z' hZ
  have huM : ∀ (P P' : Analysis.Pres), P.L = P'.L →
      (∀ t ∈ J, ∀ l s, P.g l s t = P'.g l s t) → ∀ m : Fin 2,
      (uMpres M R.X N P m).L = (uMpres M R'.X N P' m).L ∧
        ∀ t ∈ J, ∀ l s, (uMpres M R.X N P m).g l s t = (uMpres M R'.X N P' m).g l s t := by
    intro P P' hL hg m; exact layer_congr_of_isKinOn_aux_uMpres J M R.X R'.X N m P P' hX hL hg
  have hpG : ∀ (P P' : Analysis.Pres), P.L = P'.L →
      (∀ t ∈ J, ∀ l s, P.g l s t = P'.g l s t) → ∀ i : Fin 2,
      (presGrad R.X N i P).L = (presGrad R'.X N i P').L ∧
        ∀ t ∈ J, ∀ l s, (presGrad R.X N i P).g l s t = (presGrad R'.X N i P').g l s t := by
    intro P P' hL hg i; exact layer_congr_of_isKinOn_aux_presGrad J R.X R'.X N i P P' hX hL hg
  have huF : ∀ (P P' : Analysis.Pres), P.L = P'.L →
      (∀ t ∈ J, ∀ l s, P.g l s t = P'.g l s t) → ∀ m : Fin 2,
      (uFrPres (R.xi N) P m).L = (uFrPres (R'.xi N) P' m).L ∧
        ∀ t ∈ J, ∀ l s, (uFrPres (R.xi N) P m).g l s t = (uFrPres (R'.xi N) P' m).g l s t := by
    intro P P' hL hg m; exact layer_congr_of_isKinOn_aux_uFrPres J (R.xi N) (R'.xi N)
        m P P' hxi hL hg
  obtain ⟨⟨hjL, hjg⟩, ⟨hjLo, hjgo⟩⟩ := hZ j
  have hpm : ((Def46.sumTo Z (j - 1)).om.L = (Def46.sumTo Z' (j - 1)).om.L ∧
      ∀ t ∈ J, ∀ l s, (Def46.sumTo Z (j - 1)).om.g l s t =
        (Def46.sumTo Z' (j - 1)).om.g l s t) := (hsum (j - 1)).2
  have ha1 : ∀ i : Fin 2, ∀ t ∈ J, (fun x ↦ pd i (B.PMTh M t) x - pd i (B.PMTh 1 t) x) =
      fun x ↦ pd i (B'.PMTh M t) x - pd i (B'.PMTh 1 t) x := by
    intro i t ht; funext x; simp only [hPMTh t ht]
  have ha2 : ∀ i : Fin 2, ∀ t ∈ J, (fun _ : R2 ↦ B.G t i) = fun _ : R2 ↦ B'.G t i := by
    intro i t ht; funext _; simp only [hG t ht]
  have ha3 : ∀ i : Fin 2, ∀ t ∈ J, (fun x ↦ B.PMU M t x i - B.PMU 1 t x i) =
      fun x ↦ B'.PMU M t x i - B'.PMU 1 t x i := by
    intro i t ht; funext x; simp only [hPMU t ht]
  have ha4 : ∀ i : Fin 2, ∀ t ∈ J, (fun x ↦ pd i (B.PMOm M t) x) = fun x ↦
      pd i (B'.PMOm M t) x := by
    intro i t ht; funext x; simp only [hPMOm t ht]
  have hT1 : (Def46.FtTh_quad R N Z j).L = (Def46.FtTh_quad R' N Z' j).L ∧
      ∀ t ∈ J, ∀ l s, (Def46.FtTh_quad R N Z j).g l s t = (Def46.FtTh_quad R' N Z' j).g l s t := by
    unfold Def46.FtTh_quad Def46.quadTh
    have d1 := layer_congr_of_isKinOn_auxC_dot J _ _ _ _ (fun m ↦ (huM _ _ hjLo hjgo m).1) (fun m ↦
        (huM _ _ hjLo hjgo m).2)
      (fun m ↦ (hpG _ _ (hsum j).1.1 (hsum j).1.2 m).1) (fun m ↦
        (hpG _ _ (hsum j).1.1 (hsum j).1.2 m).2)
    have d2 := layer_congr_of_isKinOn_auxC_dot J _ _ _ _ (fun m ↦ (huM _ _ hpm.1 hpm.2 m).1)
        (fun m ↦ (huM _ _ hpm.1 hpm.2 m).2)
      (fun m ↦ (hpG _ _ hjL hjg m).1) (fun m ↦ (hpG _ _ hjL hjg m).2)
    have d := layer_congr_of_isKinOn_auxC_add J _ _ _ _ d1.1 d1.2 d2.1 d2.2
    exact layer_congr_of_isKinOn_auxC_Ppos J _ _ d.1 d.2
  have hT2 : (Def46.FtTh_taylor R N Z j).L = (Def46.FtTh_taylor R' N Z' j).L ∧
      ∀ t ∈ J, ∀ l s, (Def46.FtTh_taylor R N Z j).g l s t =
        (Def46.FtTh_taylor R' N Z' j).g l s t := by
    unfold Def46.FtTh_taylor
    have s0 := layer_congr_of_isKinOn_auxC_smulFun J _ _ (ha1 0) _ _ (huM _ _ hjLo hjgo 0).1
        (huM _ _ hjLo hjgo 0).2
    have s1 := layer_congr_of_isKinOn_auxC_smulFun J _ _ (ha1 1) _ _ (huM _ _ hjLo hjgo 1).1
        (huM _ _ hjLo hjgo 1).2
    exact layer_congr_of_isKinOn_auxC_add J _ _ _ _ s0.1 s0.2 s1.1 s1.2
  have hT3 : (Def46.FtTh_frozen R N Z j).L = (Def46.FtTh_frozen R' N Z' j).L ∧
      ∀ t ∈ J, ∀ l s, (Def46.FtTh_frozen R N Z j).g l s t =
        (Def46.FtTh_frozen R' N Z' j).g l s t := by
    unfold Def46.FtTh_frozen
    have n0 := layer_congr_of_isKinOn_auxC_neg J _ _ (huF _ _ hjLo hjgo 0).1 (huF _ _ hjLo hjgo 0).2
    have n1 := layer_congr_of_isKinOn_auxC_neg J _ _ (huF _ _ hjLo hjgo 1).1 (huF _ _ hjLo hjgo 1).2
    have i0 := layer_congr_of_isKinOn_auxC_add J _ _ _ _ (huM _ _ hjLo hjgo 0).1
        (huM _ _ hjLo hjgo 0).2 n0.1 n0.2
    have i1 := layer_congr_of_isKinOn_auxC_add J _ _ _ _ (huM _ _ hjLo hjgo 1).1
        (huM _ _ hjLo hjgo 1).2 n1.1 n1.2
    have s0 := layer_congr_of_isKinOn_auxC_smulFun J _ _ (ha2 0) _ _ i0.1 i0.2
    have s1 := layer_congr_of_isKinOn_auxC_smulFun J _ _ (ha2 1) _ _ i1.1 i1.2
    exact layer_congr_of_isKinOn_auxC_add J _ _ _ _ s0.1 s0.2 s1.1 s1.2
  have hT4 : (Def46.FtTh_transport R N Z j).L = (Def46.FtTh_transport R' N Z' j).L ∧
      ∀ t ∈ J, ∀ l s, (Def46.FtTh_transport R N Z j).g l s t =
        (Def46.FtTh_transport R' N Z' j).g l s t := by
    unfold Def46.FtTh_transport
    have g0 := layer_congr_of_isKinOn_auxC_presGradCoeff J 0 _ _ hjL hjg
    have g1 := layer_congr_of_isKinOn_auxC_presGradCoeff J 1 _ _ hjL hjg
    have s0 := layer_congr_of_isKinOn_auxC_smulFun J _ _ (ha3 0) _ _ g0.1 g0.2
    have s1 := layer_congr_of_isKinOn_auxC_smulFun J _ _ (ha3 1) _ _ g1.1 g1.2
    exact layer_congr_of_isKinOn_auxC_add J _ _ _ _ s0.1 s0.2 s1.1 s1.2
  have hTh : (Def46.FtTh R N Z j).L = (Def46.FtTh R' N Z' j).L ∧
      ∀ t ∈ J, ∀ l s, (Def46.FtTh R N Z j).g l s t = (Def46.FtTh R' N Z' j).g l s t := by
    unfold Def46.FtTh
    have a1 := layer_congr_of_isKinOn_auxC_add J _ _ _ _ hT1.1 hT1.2 hT2.1 hT2.2
    have a2 := layer_congr_of_isKinOn_auxC_add J _ _ _ _ a1.1 a1.2 hT3.1 hT3.2
    exact layer_congr_of_isKinOn_auxC_add J _ _ _ _ a2.1 a2.2 hT4.1 hT4.2
  have hjo := layer_congr_of_isKinOn_auxC_omToTrig J _ _ hjLo hjgo
  have hso := layer_congr_of_isKinOn_auxC_omToTrig J _ _ (hsum j).2.1 (hsum j).2.2
  have hO1 : (Def46.FtOm_quad R N Z j).L = (Def46.FtOm_quad R' N Z' j).L ∧
      ∀ t ∈ J, ∀ l s, (Def46.FtOm_quad R N Z j).g l s t = (Def46.FtOm_quad R' N Z' j).g l s t := by
    unfold Def46.FtOm_quad Def46.quadOm
    have d1 := layer_congr_of_isKinOn_auxC_dot J _ _ _ _ (fun m ↦ (huM _ _ hjLo hjgo m).1) (fun m ↦
        (huM _ _ hjLo hjgo m).2)
      (fun m ↦ (hpG _ _ hso.1 hso.2 m).1) (fun m ↦ (hpG _ _ hso.1 hso.2 m).2)
    have d2 := layer_congr_of_isKinOn_auxC_dot J _ _ _ _ (fun m ↦ (huM _ _ hpm.1 hpm.2 m).1)
        (fun m ↦ (huM _ _ hpm.1 hpm.2 m).2)
      (fun m ↦ (hpG _ _ hjo.1 hjo.2 m).1) (fun m ↦ (hpG _ _ hjo.1 hjo.2 m).2)
    have d := layer_congr_of_isKinOn_auxC_add J _ _ _ _ d1.1 d1.2 d2.1 d2.2
    exact layer_congr_of_isKinOn_auxC_Ppos J _ _ d.1 d.2
  have hO2 : (Def46.FtOm_taylor R N Z j).L = (Def46.FtOm_taylor R' N Z' j).L ∧
      ∀ t ∈ J, ∀ l s, (Def46.FtOm_taylor R N Z j).g l s t =
        (Def46.FtOm_taylor R' N Z' j).g l s t := by
    unfold Def46.FtOm_taylor
    have s0 := layer_congr_of_isKinOn_auxC_smulFun J _ _ (ha4 0) _ _ (huM _ _ hjLo hjgo 0).1
        (huM _ _ hjLo hjgo 0).2
    have s1 := layer_congr_of_isKinOn_auxC_smulFun J _ _ (ha4 1) _ _ (huM _ _ hjLo hjgo 1).1
        (huM _ _ hjLo hjgo 1).2
    exact layer_congr_of_isKinOn_auxC_add J _ _ _ _ s0.1 s0.2 s1.1 s1.2
  have hO3 : (Def46.FtOm_transport R N Z j).L = (Def46.FtOm_transport R' N Z' j).L ∧
      ∀ t ∈ J, ∀ l s, (Def46.FtOm_transport R N Z j).g l s t =
        (Def46.FtOm_transport R' N Z' j).g l s t := by
    unfold Def46.FtOm_transport
    have g0 := layer_congr_of_isKinOn_auxC_presGradCoeff J 0 _ _ hjo.1 hjo.2
    have g1 := layer_congr_of_isKinOn_auxC_presGradCoeff J 1 _ _ hjo.1 hjo.2
    have s0 := layer_congr_of_isKinOn_auxC_smulFun J _ _ (ha3 0) _ _ g0.1 g0.2
    have s1 := layer_congr_of_isKinOn_auxC_smulFun J _ _ (ha3 1) _ _ g1.1 g1.2
    exact layer_congr_of_isKinOn_auxC_add J _ _ _ _ s0.1 s0.2 s1.1 s1.2
  have hO4 : (Def46.FtOm_torqueCurv R N Z j).L = (Def46.FtOm_torqueCurv R' N Z' j).L ∧
      ∀ t ∈ J, ∀ l s, (Def46.FtOm_torqueCurv R N Z j).g l s t =
        (Def46.FtOm_torqueCurv R' N Z' j).g l s t :=
    ⟨by simp [Def46.FtOm_torqueCurv, hjL], fun t ht l s ↦ by
      funext x; simp [Def46.FtOm_torqueCurv, hX t ht, hjg t ht]⟩
  have hO5 : (Def46.FtOm_torqueEnv R N Z j).L = (Def46.FtOm_torqueEnv R' N Z' j).L ∧
      ∀ t ∈ J, ∀ l s, (Def46.FtOm_torqueEnv R N Z j).g l s t =
        (Def46.FtOm_torqueEnv R' N Z' j).g l s t :=
    ⟨by simp [Def46.FtOm_torqueEnv, hjL], fun t ht l s ↦ by
      funext x; simp [Def46.FtOm_torqueEnv, hjg t ht]⟩
  have hOmT : (Def46.FtOmTrig R N Z j).L = (Def46.FtOmTrig R' N Z' j).L ∧
      ∀ t ∈ J, ∀ l s, (Def46.FtOmTrig R N Z j).g l s t = (Def46.FtOmTrig R' N Z' j).g l s t := by
    unfold Def46.FtOmTrig
    have a1 := layer_congr_of_isKinOn_auxC_add J _ _ _ _ hO1.1 hO1.2 hO2.1 hO2.2
    have a2 := layer_congr_of_isKinOn_auxC_add J _ _ _ _ a1.1 a1.2 hO3.1 hO3.2
    have a3 := layer_congr_of_isKinOn_auxC_add J _ _ _ _ a2.1 a2.2 hO4.1 hO4.2
    exact layer_congr_of_isKinOn_auxC_add J _ _ _ _ a3.1 a3.2 hO5.1 hO5.2
  have hOm := layer_congr_of_isKinOn_auxC_trigToOm J _ _ hOmT.1 hOmT.2
  exact ⟨hTh, hOm⟩

/-- The solution operator of two recipes with the same propagators on `J` maps agreeing sources to
agreeing presentations. -/
private theorem layer_congr_of_isKinOn_aux_solOp {κ : ℝ} {M : ℕ} {B : Background} (J : Set ℝ)
    (R R' : RecipeKin κ M B)
    (N : ℝ) (hPhi : ∀ s ∈ J, ∀ t ∈ J, R'.Phi t s = R.Phi t s)
    (hRhat : ∀ s ∈ J, ∀ t ∈ J, R'.Rhat t s = R.Rhat t s)
    (H H' : Pres2) (s : ℝ) (hs : s ∈ J)
    (hH : (H.th.L = H'.th.L ∧ ∀ t ∈ J, ∀ l q, H.th.g l q t = H'.th.g l q t) ∧
      (H.om.L = H'.om.L ∧ ∀ t ∈ J, ∀ l q, H.om.g l q t = H'.om.g l q t)) :
    ((solOp R N s H).th.L = (solOp R' N s H').th.L ∧
        ∀ t ∈ J, ∀ l q, (solOp R N s H).th.g l q t = (solOp R' N s H').th.g l q t) ∧
      ((solOp R N s H).om.L = (solOp R' N s H').om.L ∧
        ∀ t ∈ J, ∀ l q, (solOp R N s H).om.g l q t = (solOp R' N s H').om.g l q t) := by
  obtain ⟨⟨hL, hg⟩, ⟨hLo, hgo⟩⟩ := hH
  refine ⟨⟨by simp [solOp, hL, hLo], fun t ht l q ↦ ?_⟩,
      ⟨by simp [solOp, hL, hLo], fun t ht l q ↦ ?_⟩⟩ <;>
  · funext x
    simp [solOp, solOpPair, Analysis.Pres.coef, RecipeKin.backLabel, hPhi t ht s hs,
        hRhat s hs t ht,
        hL, hLo, hg s hs,
      hgo s hs]

/-- The Duhamel integrals of two recipes with the same propagators up to `t₁` agree up to `t₁` on
agreeing sources. -/
private theorem layer_congr_of_isKinOn_aux_duhamel {κ : ℝ} {M : ℕ} {B : Background} (t₁ : ℝ)
    (R R' : RecipeKin κ M B)
    (N : ℝ) (hPhi : ∀ s ∈ Icc B.tIn t₁, ∀ t ∈ Icc B.tIn t₁, R'.Phi t s = R.Phi t s)
    (hRhat : ∀ s ∈ Icc B.tIn t₁, ∀ t ∈ Icc B.tIn t₁, R'.Rhat t s = R.Rhat t s) (H H' : Pres2)
    (hH : (H.th.L = H'.th.L ∧ ∀ t ∈ Icc B.tIn t₁, ∀ l q, H.th.g l q t = H'.th.g l q t) ∧
      (H.om.L = H'.om.L ∧ ∀ t ∈ Icc B.tIn t₁, ∀ l q, H.om.g l q t = H'.om.g l q t)) :
    ((duhamel R N H).th.L = (duhamel R' N H').th.L ∧
        ∀ t ∈ Icc B.tIn t₁, ∀ l q, (duhamel R N H).th.g l q t = (duhamel R' N H').th.g l q t) ∧
      ((duhamel R N H).om.L = (duhamel R' N H').om.L ∧
        ∀ t ∈ Icc B.tIn t₁, ∀ l q, (duhamel R N H).om.g l q t = (duhamel R' N H').om.g l q t) := by
  have hsol : ∀ s ∈ Icc B.tIn t₁, ∀ t ∈ Icc B.tIn t₁, ∀ l q,
      (solOp R N s H).th.g l q t = (solOp R' N s H').th.g l q t ∧
      (solOp R N s H).om.g l q t = (solOp R' N s H').om.g l q t := fun s hs t ht l q ↦
    ⟨(layer_congr_of_isKinOn_aux_solOp (Icc B.tIn t₁) R R' N hPhi hRhat H H' s hs hH).1.2 t ht l q,
      (layer_congr_of_isKinOn_aux_solOp (Icc B.tIn t₁) R R' N hPhi hRhat H H' s hs hH).2.2 t ht l q⟩
  refine ⟨⟨by simp [duhamel, hH.1.1, hH.2.1], fun t ht l q ↦ ?_⟩,
    ⟨by simp [duhamel, hH.1.1, hH.2.1], fun t ht l q ↦ ?_⟩⟩
  · funext x
    change (∫ s in B.tIn..t, (solOp R N s H).th.g l q t x) = ∫ s in B.tIn..t,
        (solOp R' N s H').th.g l q t x
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact congrFun (hsol s ⟨hs.1, hs.2.trans ht.2⟩ t ht l q).1 x
  · funext x
    change (∫ s in B.tIn..t, (solOp R N s H).om.g l q t x) = ∫ s in B.tIn..t,
        (solOp R' N s H').om.g l q t x
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact congrFun (hsol s ⟨hs.1, hs.2.trans ht.2⟩ t ht l q).2 x

/-- Two recipes with the same phase and propagators up to `t₁` have the same layer pieces up to
`t₁`. -/
private theorem layer_congr_of_isKinOn_aux_pieces {κ : ℝ} (Pr : Profiles) (p : LayerParams)
    {B : Background} (t₁ : ℝ)
    (R R' : RecipeKin κ p.M B) (hXt : ∀ t ∈ Icc B.tIn t₁, R'.Xt t = R.Xt t)
    (hPhi : ∀ s ∈ Icc B.tIn t₁, ∀ t ∈ Icc B.tIn t₁, R'.Phi t s = R.Phi t s)
    (hRhat : ∀ s ∈ Icc B.tIn t₁, ∀ t ∈ Icc B.tIn t₁, R'.Rhat t s = R.Rhat t s) (Nprev : ℝ) :
    ∀ j i, (((pieceFam Pr p R Nprev j i).th.L = (pieceFam Pr p R' Nprev j i).th.L ∧
        ∀ t ∈ Icc B.tIn t₁, ∀ l s, (pieceFam Pr p R Nprev j i).th.g l s t =
          (pieceFam Pr p R' Nprev j i).th.g l s t) ∧
      ((pieceFam Pr p R Nprev j i).om.L = (pieceFam Pr p R' Nprev j i).om.L ∧
        ∀ t ∈ Icc B.tIn t₁, ∀ l s, (pieceFam Pr p R Nprev j i).om.g l s t =
          (pieceFam Pr p R' Nprev j i).om.g l s t)) := by
  have hX : ∀ t ∈ Icc B.tIn t₁, R'.X t = R.X t := fun t ht ↦ by
    funext x; unfold RecipeKin.X; rw [hXt t ht]
  have hxi : ∀ N, ∀ t ∈ Icc B.tIn t₁, R'.xi N t = R.xi N t := fun N t ht ↦ by
    unfold RecipeKin.xi RecipeKin.xiN Layer.xiN; rw [hXt t ht]
  have hPMTh : ∀ t ∈ Icc B.tIn t₁, ∀ n, B.PMTh n t = B.PMTh n t := fun _ _ _ ↦ rfl
  have hPMU : ∀ t ∈ Icc B.tIn t₁, ∀ n, B.PMU n t = B.PMU n t := fun _ _ _ ↦ rfl
  have hPMOm : ∀ t ∈ Icc B.tIn t₁, ∀ n, B.PMOm n t = B.PMOm n t := fun _ _ _ ↦ rfl
  have hG : ∀ t ∈ Icc B.tIn t₁, B.G t = B.G t := fun _ _ ↦ rfl
  have hzero : ((Pres2.zero).th.L = (Pres2.zero).th.L ∧
      ∀ t ∈ Icc B.tIn t₁, ∀ l s, (Pres2.zero).th.g l s t = (Pres2.zero).th.g l s t) ∧
      ((Pres2.zero).om.L = (Pres2.zero).om.L ∧
      ∀ t ∈ Icc B.tIn t₁, ∀ l s, (Pres2.zero).om.g l s t = (Pres2.zero).om.g l s t) :=
    ⟨⟨rfl, fun _ _ _ _ ↦ rfl⟩, ⟨rfl, fun _ _ _ _ ↦ rfl⟩⟩
  intro j
  induction j with
  | zero => intro _; exact hzero
  | succ j ih =>
    intro i
    simp only [pieceFam]
    split_ifs with h1 h2 h3
    · exact ih i
    · subst h3
      by_cases ht₁ : B.tIn ≤ t₁
      · have hseed : (((seedMode Pr p).th.L = (seedMode Pr p).th.L ∧
            ∀ t ∈ Icc B.tIn t₁, ∀ l q, (seedMode Pr p).th.g l q t = (seedMode Pr p).th.g l q t) ∧
            ((seedMode Pr p).om.L = (seedMode Pr p).om.L ∧
            ∀ t ∈ Icc B.tIn t₁, ∀ l q, (seedMode Pr p).om.g l q t = (seedMode Pr p).om.g l q t)) :=
          ⟨⟨rfl, fun _ _ _ _ ↦ rfl⟩, ⟨rfl, fun _ _ _ _ ↦ rfl⟩⟩
        have hs := layer_congr_of_isKinOn_aux_solOp (Icc B.tIn t₁) R R' p.N hPhi hRhat _ _ B.tIn
            ⟨le_rfl, ht₁⟩ hseed
        have hramp : ∀ t ∈ Icc B.tIn t₁, (fun _ : R2 ↦ ramp Pr B Nprev t) = fun _ : R2 ↦
            ramp Pr B Nprev t :=
          fun _ _ ↦ rfl
        unfold mainPiece Pres2.smulTime
        exact ⟨layer_congr_of_isKinOn_auxC_smulFun (Icc B.tIn t₁) _ _ hramp _ _ hs.1.1
            (fun t ht l s ↦ hs.1.2 t ht l s),
          layer_congr_of_isKinOn_auxC_smulFun (Icc B.tIn t₁) _ _ hramp _ _ hs.2.1
            (fun t ht l s ↦ hs.2.2 t ht l s)⟩
      · have hem : ∀ t, t ∉ Icc B.tIn t₁ := fun t ht ↦ ht₁ (ht.1.trans ht.2)
        refine ⟨⟨?_, fun t ht ↦ (hem t ht).elim⟩, ⟨?_, fun t ht ↦ (hem t ht).elim⟩⟩ <;>
          simp [mainPiece, Pres2.smulTime, Analysis.Pres.smulFun, solOp]
    · have hF := layer_congr_of_isKinOn_aux_Ft (Icc B.tIn t₁) R R' p.N _ _ j hX (hxi p.N) hPMTh
          hPMU hPMOm hG ih
      have hnegF : ((Pres2.neg (Def46.Ft R p.N (pieceFam Pr p R Nprev j) j)).th.L =
            (Pres2.neg (Def46.Ft R' p.N (pieceFam Pr p R' Nprev j) j)).th.L ∧
          ∀ t ∈ Icc B.tIn t₁, ∀ l s,
            (Pres2.neg (Def46.Ft R p.N (pieceFam Pr p R Nprev j) j)).th.g l s t =
            (Pres2.neg (Def46.Ft R' p.N (pieceFam Pr p R' Nprev j) j)).th.g l s t) ∧
          ((Pres2.neg (Def46.Ft R p.N (pieceFam Pr p R Nprev j) j)).om.L =
            (Pres2.neg (Def46.Ft R' p.N (pieceFam Pr p R' Nprev j) j)).om.L ∧
          ∀ t ∈ Icc B.tIn t₁, ∀ l s,
            (Pres2.neg (Def46.Ft R p.N (pieceFam Pr p R Nprev j) j)).om.g l s t =
            (Pres2.neg (Def46.Ft R' p.N (pieceFam Pr p R' Nprev j) j)).om.g l s t) := by
        unfold Pres2.neg
        exact ⟨layer_congr_of_isKinOn_auxC_neg _ _ _ hF.1.1 hF.1.2,
            layer_congr_of_isKinOn_auxC_neg _ _ _ hF.2.1 hF.2.2⟩
      unfold Def46.nextPiece
      exact layer_congr_of_isKinOn_aux_duhamel t₁ R R' p.N hPhi hRhat _ _ hnegF
    · exact hzero

/-- Two recipes with the same phase and propagators up to `t₁` give the same temperature, vorticity
pieces, mean correction, vorticity and velocity up to `t₁`. -/
private theorem layer_congr_of_isKinOn_aux_fields {κ : ℝ} (Pr : Profiles) (p : LayerParams)
    {B : Background} (t₁ : ℝ)
    (R R' : RecipeKin κ p.M B) (hXt : ∀ t ∈ Icc B.tIn t₁, R'.Xt t = R.Xt t)
    (hPhi : ∀ s ∈ Icc B.tIn t₁, ∀ t ∈ Icc B.tIn t₁, R'.Phi t s = R.Phi t s)
    (hRhat : ∀ s ∈ Icc B.tIn t₁, ∀ t ∈ Icc B.tIn t₁, R'.Rhat t s = R.Rhat t s) (Nprev : ℝ) :
    ∀ t ∈ Icc B.tIn t₁,
      (∀ x, thetaLayer Pr p R Nprev t x = thetaLayer Pr p R' Nprev t x) ∧
      (∀ x, omegaPieces Pr p R Nprev t x = omegaPieces Pr p R' Nprev t x) ∧
      corrCoeff Pr p R Nprev t = corrCoeff Pr p R' Nprev t ∧
      omegaLayer Pr p R Nprev t = omegaLayer Pr p R' Nprev t ∧
      uLayer Pr p R Nprev t = uLayer Pr p R' Nprev t := by
  have hX : ∀ t ∈ Icc B.tIn t₁, R'.X t = R.X t := fun t ht ↦ by
    funext x; unfold RecipeKin.X; rw [hXt t ht]
  have hP := layer_congr_of_isKinOn_aux_pieces Pr p t₁ R R' hXt hPhi hRhat Nprev
  intro t ht
  have hθ : ∀ x, thetaLayer Pr p R Nprev t x = thetaLayer Pr p R' Nprev t x := by
    intro x
    unfold thetaLayer Pres2.realTh piece Pres2.phase
    rw [hX t ht]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    obtain ⟨⟨hL, hg⟩, -⟩ := hP j j
    rw [hL]
    refine Finset.sum_congr rfl (fun l _ ↦ Finset.sum_congr rfl (fun q _ ↦ ?_))
    rw [hg t ht l q]
  have hωp : ∀ x, omegaPieces Pr p R Nprev t x = omegaPieces Pr p R' Nprev t x := by
    intro x
    unfold omegaPieces Pres2.realOm piece Pres2.phase
    rw [hX t ht]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    obtain ⟨-, ⟨hL, hg⟩⟩ := hP j j
    rw [hL]
    refine Finset.sum_congr rfl (fun l _ ↦ Finset.sum_congr rfl (fun q _ ↦ ?_))
    rw [hg t ht l q]
  have hc : corrCoeff Pr p R Nprev t = corrCoeff Pr p R' Nprev t := by
    unfold corrCoeff
    rw [show (fun x ↦ omegaPieces Pr p R Nprev t x) = fun x ↦
        omegaPieces Pr p R' Nprev t x from funext hωp]
  have hω : omegaLayer Pr p R Nprev t = omegaLayer Pr p R' Nprev t := by
    funext x; unfold omegaLayer; rw [hωp x, hc]
  refine ⟨hθ, hωp, hc, hω, ?_⟩
  unfold uLayer
  rw [hω]

/-- The realised temperature of agreeing presentations under agreeing phases agrees at `t`. -/
theorem layer_congr_of_isKinOn_aux_frealTh (X X' : ℝ → R2 → ℝ) (N : ℝ) (P P' : Pres2) (t : ℝ)
    (hX : X' t = X t) (hL : P.th.L = P'.th.L) (hg : ∀ l q, P.th.g l q t = P'.th.g l q t) :
    Pres2.realTh X N P t = Pres2.realTh X' N P' t := by
  funext x
  unfold Pres2.realTh Pres2.phase
  rw [hL, hX]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun q _ ↦ by rw [hg l q]

/-- The realised vorticity of agreeing presentations under agreeing phases agrees at `t`. -/
theorem layer_congr_of_isKinOn_aux_frealOm (X X' : ℝ → R2 → ℝ) (N : ℝ) (P P' : Pres2) (t : ℝ)
    (hX : X' t = X t) (hL : P.om.L = P'.om.L) (hg : ∀ l q, P.om.g l q t = P'.om.g l q t) :
    Pres2.realOm X N P t = Pres2.realOm X' N P' t := by
  funext x
  unfold Pres2.realOm Pres2.phase
  rw [hL, hX]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun q _ ↦ by rw [hg l q]

/-- The realised velocity `uMfun` of agreeing presentations under agreeing phases agrees at `t`. -/
private theorem layer_congr_of_isKinOn_aux_fuMfun (M : ℕ) (X X' : ℝ → R2 → ℝ) (N : ℝ)
    (P P' : Analysis.Pres) (t : ℝ)
    (hX : X' t = X t) (hL : P.L = P'.L) (hg : ∀ l q, P.g l q t = P'.g l q t) :
    uMfun M X N P t = uMfun M X' N P' t := by
  funext x
  unfold uMfun
  rw [hL, hX]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun q _ ↦ by rw [hg l q]

/-- The good forces `Def46.FgTh` and `Def46.FgOm` of two recipes with the same phase on `J`, applied
to agreeing families, agree on `J`. -/
private theorem layer_congr_of_isKinOn_aux_fFg {κ : ℝ} {M : ℕ} {B : Background} (J : Set ℝ)
    (R R' : RecipeKin κ M B)
    (N : ℝ) (Z Z' : ℕ → Pres2) (j : ℕ) (hX : ∀ t ∈ J, R'.X t = R.X t)
    (hZ : ∀ i, ((Z i).th.L = (Z' i).th.L ∧ ∀ t ∈ J, ∀ l s, (Z i).th.g l s t = (Z' i).th.g l s t) ∧
      ((Z i).om.L = (Z' i).om.L ∧ ∀ t ∈ J, ∀ l s, (Z i).om.g l s t = (Z' i).om.g l s t)) :
    ∀ t ∈ J, ∀ x, Def46.FgTh R N Z j t x = Def46.FgTh R' N Z' j t x ∧ Def46.FgOm R N Z j t x =
      Def46.FgOm R' N Z' j t x := by
  intro t ht x
  have hS := sumTo_congr_on J Z Z' hZ
  obtain ⟨⟨hjL, hjg⟩, ⟨hjLo, hjgo⟩⟩ := hZ j
  obtain ⟨⟨hsL, hsg⟩, ⟨hsLo, hsgo⟩⟩ := hS j
  obtain ⟨⟨_, _⟩, ⟨hpLo, hpgo⟩⟩ := hS (j - 1)
  have hXt : R'.X t = R.X t := hX t ht
  have huEx : ∀ (P P' : Pres2), P.om.L = P'.om.L → (∀ l q, P.om.g l q t = P'.om.g l q t) →
      Def46.uEx R N P t = Def46.uEx R' N P' t := fun P P' hL hg ↦ by
    unfold Def46.uEx; rw [layer_congr_of_isKinOn_aux_frealOm R.X R'.X N P P' t hXt hL hg]
  have huMf : ∀ (P P' : Pres2), P.om.L = P'.om.L → (∀ l q, P.om.g l q t = P'.om.g l q t) →
      Def46.uMf R N P t = Def46.uMf R' N P' t := fun P P' hL hg ↦ by
    unfold Def46.uMf; exact layer_congr_of_isKinOn_aux_fuMfun M R.X R'.X N P.om P'.om t hXt hL hg
  have hEj := huEx (Z j) (Z' j) hjLo (hjgo t ht)
  have hMj := huMf (Z j) (Z' j) hjLo (hjgo t ht)
  have hEp := huEx _ _ hpLo (hpgo t ht)
  have hMp := huMf _ _ hpLo (hpgo t ht)
  have hTj := layer_congr_of_isKinOn_aux_frealTh R.X R'.X N (Z j) (Z' j) t hXt hjL (hjg t ht)
  have hTs := layer_congr_of_isKinOn_aux_frealTh R.X R'.X N _ _ t hXt hsL (hsg t ht)
  have hOj := layer_congr_of_isKinOn_aux_frealOm R.X R'.X N (Z j) (Z' j) t hXt hjLo (hjgo t ht)
  have hOs := layer_congr_of_isKinOn_aux_frealOm R.X R'.X N _ _ t hXt hsLo (hsgo t ht)
  have hRX : R'.RX t = R.RX t := by funext y; unfold RecipeKin.RX; rw [hXt]
  have huM : ∀ (P P' : Analysis.Pres), P.L = P'.L →
      (∀ t ∈ J, ∀ l s, P.g l s t = P'.g l s t) → ∀ m : Fin 2,
      (uMpres M R.X N P m).L = (uMpres M R'.X N P' m).L ∧
        ∀ t ∈ J, ∀ l s, (uMpres M R.X N P m).g l s t = (uMpres M R'.X N P' m).g l s t :=
    fun P P' hL hg m ↦ layer_congr_of_isKinOn_aux_uMpres J M R.X R'.X N m P P' hX hL hg
  have hpG : ∀ (P P' : Analysis.Pres), P.L = P'.L →
      (∀ t ∈ J, ∀ l s, P.g l s t = P'.g l s t) → ∀ i : Fin 2,
      (presGrad R.X N i P).L = (presGrad R'.X N i P').L ∧
        ∀ t ∈ J, ∀ l s, (presGrad R.X N i P).g l s t = (presGrad R'.X N i P').g l s t :=
    fun P P' hL hg i ↦ layer_congr_of_isKinOn_aux_presGrad J R.X R'.X N i P P' hX hL hg
  have hqTh := layer_congr_of_isKinOn_auxC_add J _ _ _ _
    (layer_congr_of_isKinOn_auxC_dot J _ _ _ _ (fun m ↦ (huM _ _ hjLo hjgo m).1) (fun m ↦
      (huM _ _ hjLo hjgo m).2)
      (fun m ↦ (hpG _ _ hsL hsg m).1) (fun m ↦ (hpG _ _ hsL hsg m).2)).1
    (layer_congr_of_isKinOn_auxC_dot J _ _ _ _ (fun m ↦ (huM _ _ hjLo hjgo m).1) (fun m ↦
      (huM _ _ hjLo hjgo m).2)
      (fun m ↦ (hpG _ _ hsL hsg m).1) (fun m ↦ (hpG _ _ hsL hsg m).2)).2
    (layer_congr_of_isKinOn_auxC_dot J _ _ _ _ (fun m ↦ (huM _ _ hpLo hpgo m).1) (fun m ↦
      (huM _ _ hpLo hpgo m).2)
      (fun m ↦ (hpG _ _ hjL hjg m).1) (fun m ↦ (hpG _ _ hjL hjg m).2)).1
    (layer_congr_of_isKinOn_auxC_dot J _ _ _ _ (fun m ↦ (huM _ _ hpLo hpgo m).1) (fun m ↦
      (huM _ _ hpLo hpgo m).2)
      (fun m ↦ (hpG _ _ hjL hjg m).1) (fun m ↦ (hpG _ _ hjL hjg m).2)).2
  have hoS := layer_congr_of_isKinOn_auxC_omToTrig J _ _ hsLo hsgo
  have hoj := layer_congr_of_isKinOn_auxC_omToTrig J _ _ hjLo hjgo
  have hqOm := layer_congr_of_isKinOn_auxC_add J _ _ _ _
    (layer_congr_of_isKinOn_auxC_dot J _ _ _ _ (fun m ↦ (huM _ _ hjLo hjgo m).1) (fun m ↦
      (huM _ _ hjLo hjgo m).2)
      (fun m ↦ (hpG _ _ hoS.1 hoS.2 m).1) (fun m ↦ (hpG _ _ hoS.1 hoS.2 m).2)).1
    (layer_congr_of_isKinOn_auxC_dot J _ _ _ _ (fun m ↦ (huM _ _ hjLo hjgo m).1) (fun m ↦
      (huM _ _ hjLo hjgo m).2)
      (fun m ↦ (hpG _ _ hoS.1 hoS.2 m).1) (fun m ↦ (hpG _ _ hoS.1 hoS.2 m).2)).2
    (layer_congr_of_isKinOn_auxC_dot J _ _ _ _ (fun m ↦ (huM _ _ hpLo hpgo m).1) (fun m ↦
      (huM _ _ hpLo hpgo m).2)
      (fun m ↦ (hpG _ _ hoj.1 hoj.2 m).1) (fun m ↦ (hpG _ _ hoj.1 hoj.2 m).2)).1
    (layer_congr_of_isKinOn_auxC_dot J _ _ _ _ (fun m ↦ (huM _ _ hpLo hpgo m).1) (fun m ↦
      (huM _ _ hpLo hpgo m).2)
      (fun m ↦ (hpG _ _ hoj.1 hoj.2 m).1) (fun m ↦ (hpG _ _ hoj.1 hoj.2 m).2)).2
  constructor
  · change Def46.FgTh_quad R N Z j t x + Def46.FgTh_leakSelf R N Z j t x +
        Def46.FgTh_leakOlder R N Z j t x +
        Def46.FgTh_brace R N Z j t x + Def46.FgTh_transport R N Z j t x +
          Def46.FgTh_RX R N Z j t x =
      Def46.FgTh_quad R' N Z' j t x + Def46.FgTh_leakSelf R' N Z' j t x +
        Def46.FgTh_leakOlder R' N Z' j t x +
        Def46.FgTh_brace R' N Z' j t x + Def46.FgTh_transport R' N Z' j t x +
          Def46.FgTh_RX R' N Z' j t x
    have e1 : Def46.FgTh_quad R N Z j t x = Def46.FgTh_quad R' N Z' j t x := by
      unfold Def46.FgTh_quad Analysis.Pres.P0; change (Def46.quadTh R N Z j).g 0 1 t x =
          (Def46.quadTh R' N Z' j).g 0 1 t x
      unfold Def46.quadTh; rw [hqTh.2 t ht 0 1]
    have e2 : Def46.FgTh_leakSelf R N Z j t x = Def46.FgTh_leakSelf R' N Z' j t x := by
      unfold Def46.FgTh_leakSelf; rw [hEj, hMj, hTs]
    have e3 : Def46.FgTh_leakOlder R N Z j t x = Def46.FgTh_leakOlder R' N Z' j t x := by
      unfold Def46.FgTh_leakOlder; rw [hEp, hMp, hTj]
    have e4 : Def46.FgTh_brace R N Z j t x = Def46.FgTh_brace R' N Z' j t x := by
      unfold Def46.FgTh_brace; rw [hEj, hMj]
    have e5 : Def46.FgTh_transport R N Z j t x = Def46.FgTh_transport R' N Z' j t x := by
      unfold Def46.FgTh_transport; rw [hTj]
    have e6 : Def46.FgTh_RX R N Z j t x = Def46.FgTh_RX R' N Z' j t x := by
      unfold Def46.FgTh_RX Pres2.phase; rw [hjL, hRX, hXt]
      exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun q _ ↦ by rw [hjg t ht l q]
    rw [e1, e2, e3, e4, e5, e6]
  · change Def46.FgOm_quad R N Z j t x + Def46.FgOm_leakSelf R N Z j t x +
        Def46.FgOm_leakOlder R N Z j t x +
        Def46.FgOm_brace R N Z j t x + Def46.FgOm_transport R N Z j t x +
          Def46.FgOm_RX R N Z j t x =
      Def46.FgOm_quad R' N Z' j t x + Def46.FgOm_leakSelf R' N Z' j t x +
        Def46.FgOm_leakOlder R' N Z' j t x +
        Def46.FgOm_brace R' N Z' j t x + Def46.FgOm_transport R' N Z' j t x +
          Def46.FgOm_RX R' N Z' j t x
    have e1 : Def46.FgOm_quad R N Z j t x = Def46.FgOm_quad R' N Z' j t x := by
      unfold Def46.FgOm_quad Analysis.Pres.P0; change (Def46.quadOm R N Z j).g 0 1 t x =
          (Def46.quadOm R' N Z' j).g 0 1 t x
      unfold Def46.quadOm; rw [hqOm.2 t ht 0 1]
    have e2 : Def46.FgOm_leakSelf R N Z j t x = Def46.FgOm_leakSelf R' N Z' j t x := by
      unfold Def46.FgOm_leakSelf; rw [hEj, hMj, hOs]
    have e3 : Def46.FgOm_leakOlder R N Z j t x = Def46.FgOm_leakOlder R' N Z' j t x := by
      unfold Def46.FgOm_leakOlder; rw [hEp, hMp, hOj]
    have e4 : Def46.FgOm_brace R N Z j t x = Def46.FgOm_brace R' N Z' j t x := by
      unfold Def46.FgOm_brace; rw [hEj, hMj]
    have e5 : Def46.FgOm_transport R N Z j t x = Def46.FgOm_transport R' N Z' j t x := by
      unfold Def46.FgOm_transport; rw [hOj]
    have e6 : Def46.FgOm_RX R N Z j t x = Def46.FgOm_RX R' N Z' j t x := by
      unfold Def46.FgOm_RX Pres2.phase; rw [hjLo, hRX, hXt]
      congr 1
      exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun q _ ↦ by rw [hjgo t ht l q]
    rw [e1, e2, e3, e4, e5, e6]

/-- Two recipes with the same phase and propagators on the stage give the same layer forces
`FlayerTh` and `FlayerOm`. -/
private theorem layer_congr_of_isKinOn_aux_forces {κ : ℝ} (Pr : Profiles) (p : LayerParams)
    {B : Background}
    (R R' : RecipeKin κ p.M B) (hXt : ∀ t ∈ Icc B.tIn B.τ, R'.Xt t = R.Xt t)
    (hPhi : ∀ s ∈ Icc B.tIn B.τ, ∀ t ∈ Icc B.tIn B.τ, R'.Phi t s = R.Phi t s)
    (hRhat : ∀ s ∈ Icc B.tIn B.τ, ∀ t ∈ Icc B.tIn B.τ, R'.Rhat t s = R.Rhat t s) (Nprev : ℝ) :
    ∀ t ∈ Icc B.tIn B.τ, ∀ x,
      FlayerTh Pr p R Nprev t x = FlayerTh Pr p R' Nprev t x ∧ FlayerOm Pr p R Nprev t x =
        FlayerOm Pr p R' Nprev t x := by
  intro t ht x
  have hX : ∀ t ∈ Icc B.tIn B.τ, R'.X t = R.X t := fun t ht ↦ funext fun y ↦ by
    change Analysis.Poly.eval (R'.Xt t) y = Analysis.Poly.eval (R.Xt t) y; rw [hXt t ht]
  have hxi : ∀ t ∈ Icc B.tIn B.τ, R'.xi p.N t = R.xi p.N t := fun t ht ↦ by
    unfold RecipeKin.xi RecipeKin.xiN Layer.xiN; rw [hXt t ht]
  have hP := layer_congr_of_isKinOn_aux_pieces Pr p B.τ R R' hXt hPhi hRhat Nprev
  obtain ⟨hθ, hωp, hc, _, hu⟩ :=
    layer_congr_of_isKinOn_aux_fields Pr p B.τ R R' hXt hPhi hRhat Nprev t ht
  have hFg : ∀ j, FgoodTh Pr p R Nprev j t x = FgoodTh Pr p R' Nprev j t x ∧
      FgoodOm Pr p R Nprev j t x = FgoodOm Pr p R' Nprev j t x := by
    intro j
    by_cases hj : j = 0
    · have hseed : ((seedMode Pr p).th.L = (seedMode Pr p).th.L ∧
          ∀ t ∈ Icc B.tIn B.τ, ∀ l q, (seedMode Pr p).th.g l q t = (seedMode Pr p).th.g l q t) ∧
          ((seedMode Pr p).om.L = (seedMode Pr p).om.L ∧
          ∀ t ∈ Icc B.tIn B.τ, ∀ l q, (seedMode Pr p).om.g l q t = (seedMode Pr p).om.g l q t) :=
        ⟨⟨rfl, fun _ _ _ _ ↦ rfl⟩, ⟨rfl, fun _ _ _ _ ↦ rfl⟩⟩
      have hsol := layer_congr_of_isKinOn_aux_solOp (Icc B.tIn B.τ) R R' p.N hPhi hRhat
          (seedMode Pr p) (seedMode Pr p) B.tIn
        ⟨le_rfl, ht.1.trans ht.2⟩ hseed
      have hins : ((insertionForce Pr p R Nprev).th.L = (insertionForce Pr p R' Nprev).th.L ∧
            ∀ t ∈ Icc B.tIn B.τ, ∀ l q, (insertionForce Pr p R Nprev).th.g l q t =
              (insertionForce Pr p R' Nprev).th.g l q t) ∧
          ((insertionForce Pr p R Nprev).om.L = (insertionForce Pr p R' Nprev).om.L ∧
            ∀ t ∈ Icc B.tIn B.τ, ∀ l q, (insertionForce Pr p R Nprev).om.g l q t =
              (insertionForce Pr p R' Nprev).om.g l q t) := by
        unfold insertionForce Pres2.smulTime
        exact ⟨layer_congr_of_isKinOn_auxC_smulFun (Icc B.tIn B.τ) _ _ (fun _ _ ↦ rfl) _ _
            hsol.1.1 hsol.1.2,
          layer_congr_of_isKinOn_auxC_smulFun (Icc B.tIn B.τ) _ _ (fun _ _ ↦ rfl) _ _
            hsol.2.1 hsol.2.2⟩
      subst hj
      unfold FgoodTh FgoodOm
      simp only [ite_true]
      exact ⟨congrFun (layer_congr_of_isKinOn_aux_frealTh R.X R'.X p.N _ _ t (hX t ht)
          hins.1.1 (hins.1.2 t ht)) x,
        congrFun (layer_congr_of_isKinOn_aux_frealOm R.X R'.X p.N _ _ t (hX t ht)
          hins.2.1 (hins.2.2 t ht)) x⟩
    · unfold FgoodTh FgoodOm
      simp only [ite_eq_right hj]
      exact layer_congr_of_isKinOn_aux_fFg (Icc B.tIn B.τ) R R' p.N (pieceFam Pr p R Nprev j)
          (pieceFam Pr p R' Nprev j) j hX
        (hP j) t ht x
  have hFt : ∀ j, Pres2.realTh R.X p.N (Ftilde Pr p R Nprev j) t =
      Pres2.realTh R'.X p.N (Ftilde Pr p R' Nprev j) t ∧
      Pres2.realOm R.X p.N (Ftilde Pr p R Nprev j) t =
        Pres2.realOm R'.X p.N (Ftilde Pr p R' Nprev j) t := by
    intro j
    have h := layer_congr_of_isKinOn_aux_Ft (Icc B.tIn B.τ) R R' p.N (pieceFam Pr p R Nprev j)
        (pieceFam Pr p R' Nprev j) j hX hxi
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (hP j)
    unfold Ftilde
    exact ⟨layer_congr_of_isKinOn_aux_frealTh R.X R'.X p.N _ _ t (hX t ht) h.1.1 (h.1.2 t ht),
      layer_congr_of_isKinOn_aux_frealOm R.X R'.X p.N _ _ t (hX t ht) h.2.1 (h.2.2 t ht)⟩
  have hTh : forceThUpTo Pr p R Nprev p.M t x = forceThUpTo Pr p R' Nprev p.M t x := by
    unfold forceThUpTo
    rw [(hFt p.M).1, Finset.sum_congr rfl (fun j _ ↦ (hFg j).1)]
  have hOm : forceOmUpTo Pr p R Nprev p.M t x = forceOmUpTo Pr p R' Nprev p.M t x := by
    unfold forceOmUpTo
    rw [(hFt p.M).2, Finset.sum_congr rfl (fun j _ ↦ (hFg j).2)]
  have hθf : (fun y ↦ B.Th t y + thetaLayer Pr p R Nprev t y) = fun y ↦
      B.Th t y + thetaLayer Pr p R' Nprev t y :=
    funext fun y ↦ by rw [hθ y]
  have hωf : (fun y ↦ B.Om t y + omegaPieces Pr p R Nprev t y) = fun y ↦
      B.Om t y + omegaPieces Pr p R' Nprev t y :=
    funext fun y ↦ by rw [hωp y]
  have hcEra : EqOn (corrCoeff Pr p R Nprev) (corrCoeff Pr p R' Nprev) (Icc B.tIn B.τ) := fun s hs ↦
    (layer_congr_of_isKinOn_aux_fields Pr p B.τ R R' hXt hPhi hRhat Nprev s hs).2.2.1
  have hcTh : corrResTh Pr p R Nprev t x = corrResTh Pr p R' Nprev t x := by
    unfold corrResTh; rw [hc, hθf]
  have hcOm : corrResOm Pr p R Nprev t x = corrResOm Pr p R' Nprev t x := by
    unfold corrResOm
    rw [derivWithin_congr hcEra (hcEra ht), hc, hu, hωf]
  exact ⟨by unfold FlayerTh; rw [hTh, hcTh], by unfold FlayerOm; rw [hOm, hcOm]⟩

/-- Two recipes that both match layer `m` of `T'` up to `τ` give the same temperature, vorticity,
velocity and forces up to `τ`. -/
theorem layer_congr_of_isKinOn {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr) (m : ℕ) (τ Nprev : ℝ)
    (R R' : RecipeKin κ (T'.P m).M (T'.bg m τ)) (hR : T'.IsKinOn m τ R) (hR' : T'.IsKinOn m τ R') :
    ∀ t' ∈ Icc (T'.tIn m) τ, ∀ x,
      Layer.thetaLayer Pr (T'.P m) R Nprev t' x = Layer.thetaLayer Pr (T'.P m) R' Nprev t' x ∧
      Layer.omegaLayer Pr (T'.P m) R Nprev t' x = Layer.omegaLayer Pr (T'.P m) R' Nprev t' x ∧
      Layer.uLayer Pr (T'.P m) R Nprev t' x = Layer.uLayer Pr (T'.P m) R' Nprev t' x ∧
      Layer.FlayerTh Pr (T'.P m) R Nprev t' x = Layer.FlayerTh Pr (T'.P m) R' Nprev t' x ∧
      Layer.FlayerOm Pr (T'.P m) R Nprev t' x = Layer.FlayerOm Pr (T'.P m) R' Nprev t' x := by
  have hXt : ∀ t ∈ Icc (T'.bg m τ).tIn (T'.bg m τ).τ, R'.Xt t = R.Xt t := by
    intro t ht
    have hev : R'.X t = R.X t := by
      funext x; rw [hR'.X_eq t ht x, hR.X_eq t ht x]
    have h1 := Analysis.D3_1_jet_eval _ (R.Xt t)
    have h2 := Analysis.D3_1_jet_eval _ (R'.Xt t)
    have hX1 : Analysis.Poly.eval (R.Xt t) = R.X t := rfl
    have hX2 : Analysis.Poly.eval (R'.Xt t) = R'.X t := rfl
    rw [← h2, ← h1, hX1, hX2, hev]
  have hPhi : ∀ s ∈ Icc (T'.bg m τ).tIn (T'.bg m τ).τ, ∀ t ∈ Icc (T'.bg m τ).tIn (T'.bg m τ).τ,
      R'.Phi t s = R.Phi t s := fun s hs t ht ↦ by rw [hR'.Phi_eq s hs t ht, hR.Phi_eq s hs t ht]
  have hRhat : ∀ s ∈ Icc (T'.bg m τ).tIn (T'.bg m τ).τ, ∀ t ∈ Icc (T'.bg m τ).tIn (T'.bg m τ).τ,
      R'.Rhat t s = R.Rhat t s := fun s hs t ht ↦ by
        rw [hR'.Rhat_eq s hs t ht, hR.Rhat_eq s hs t ht]
  intro t' ht' x
  obtain ⟨hθ, -, -, hω, hu⟩ :=
    layer_congr_of_isKinOn_aux_fields Pr (T'.P m) τ R R' hXt hPhi hRhat Nprev t' ht'
  obtain ⟨hFθ, hFω⟩ := layer_congr_of_isKinOn_aux_forces Pr (T'.P m) R R' hXt hPhi
      hRhat Nprev t' ht' x
  exact ⟨hθ x, congrFun hω x, congrFun hu x, hFθ, hFω⟩

/-- The solution operators of two recipes on different backgrounds with the same propagators and the
same `ν` map agreeing sources to agreeing presentations. -/
private theorem isPartialRun_of_isStageRun_auxCongr_solOp {κ : ℝ} {M : ℕ}
    {B B' : Background} (J : Set ℝ)
    (R : RecipeKin κ M B)
    (R' : RecipeKin κ M B') (N : ℝ) (hPhi : R'.Phi = R.Phi) (hRhat : R'.Rhat = R.Rhat)
    (hnu : B'.nu κ N = B.nu κ N)
    (H H' : Pres2) (s : ℝ) (hs : s ∈ J)
    (hH : (H.th.L = H'.th.L ∧ ∀ t ∈ J, ∀ l q, H.th.g l q t = H'.th.g l q t) ∧
      (H.om.L = H'.om.L ∧ ∀ t ∈ J, ∀ l q, H.om.g l q t = H'.om.g l q t)) :
    ((solOp R N s H).th.L = (solOp R' N s H').th.L ∧
        ∀ t l q, (solOp R N s H).th.g l q t = (solOp R' N s H').th.g l q t) ∧
      ((solOp R N s H).om.L = (solOp R' N s H').om.L ∧
        ∀ t l q, (solOp R N s H).om.g l q t = (solOp R' N s H').om.g l q t) := by
  obtain ⟨⟨hL, hg⟩, ⟨hLo, hgo⟩⟩ := hH
  refine ⟨⟨by simp [solOp, hL, hLo], fun t l q ↦ ?_⟩,
      ⟨by simp [solOp, hL, hLo], fun t l q ↦ ?_⟩⟩ <;>
  · funext x
    simp [solOp, solOpPair, Analysis.Pres.coef, RecipeKin.backLabel, hPhi, hRhat, hnu, hL,
        hLo, hg s hs, hgo s hs]

/-- The Duhamel integrals of two recipes on backgrounds with the same entry time and `ν` and the
same propagators agree up to `t₁`. -/
private theorem isPartialRun_of_isStageRun_auxCongr_duhamel {κ : ℝ} {M : ℕ}
    {B B' : Background} (t₁ : ℝ)
    (hT : B'.tIn = B.tIn)
    (R : RecipeKin κ M B) (R' : RecipeKin κ M B') (N : ℝ) (hPhi : R'.Phi = R.Phi)
    (hRhat : R'.Rhat = R.Rhat)
    (hnu : B'.nu κ N = B.nu κ N) (H H' : Pres2)
    (hH : (H.th.L = H'.th.L ∧ ∀ t ∈ Icc B.tIn t₁, ∀ l q, H.th.g l q t = H'.th.g l q t) ∧
      (H.om.L = H'.om.L ∧ ∀ t ∈ Icc B.tIn t₁, ∀ l q, H.om.g l q t = H'.om.g l q t)) :
    ((duhamel R N H).th.L = (duhamel R' N H').th.L ∧
        ∀ t ∈ Icc B.tIn t₁, ∀ l q, (duhamel R N H).th.g l q t = (duhamel R' N H').th.g l q t) ∧
      ((duhamel R N H).om.L = (duhamel R' N H').om.L ∧
        ∀ t ∈ Icc B.tIn t₁, ∀ l q, (duhamel R N H).om.g l q t = (duhamel R' N H').om.g l q t) := by
  have hsol : ∀ s ∈ Icc B.tIn t₁, ∀ t l q,
      (solOp R N s H).th.g l q t = (solOp R' N s H').th.g l q t ∧
      (solOp R N s H).om.g l q t = (solOp R' N s H').om.g l q t := fun s hs t l q ↦
    ⟨((isPartialRun_of_isStageRun_auxCongr_solOp (Icc B.tIn t₁) R R' N hPhi
      hRhat hnu H H' s hs hH).1.2 t l q),
      ((isPartialRun_of_isStageRun_auxCongr_solOp (Icc B.tIn t₁) R R' N hPhi
        hRhat hnu H H' s hs hH).2.2 t l q)⟩
  refine ⟨⟨by simp [duhamel, hH.1.1, hH.2.1], fun t ht l q ↦ ?_⟩,
    ⟨by simp [duhamel, hH.1.1, hH.2.1], fun t ht l q ↦ ?_⟩⟩
  · funext x
    change (∫ s in B.tIn..t, (solOp R N s H).th.g l q t x) = ∫ s in B'.tIn..t,
        (solOp R' N s H').th.g l q t x
    rw [hT]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact congrFun (hsol s ⟨hs.1, hs.2.trans ht.2⟩ t l q).1 x
  · funext x
    change (∫ s in B.tIn..t, (solOp R N s H).om.g l q t x) = ∫ s in B'.tIn..t,
        (solOp R' N s H').om.g l q t x
    rw [hT]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact congrFun (hsol s ⟨hs.1, hs.2.trans ht.2⟩ t l q).2 x

/-- Backgrounds with the same entry time and fields up to `t₁` have the same Taylor polynomials,
temperature gradient and scale `ν` up to `t₁`. -/
private theorem isPartialRun_of_isStageRun_auxCongr_bg (κ : ℝ) (B B' : Background) (t₁ : ℝ)
    (hT : B'.tIn = B.tIn) (ht₁ : B.tIn ≤ t₁)
    (hU : ∀ t ∈ Icc B.tIn t₁, B'.U t = B.U t) (hTh : ∀ t ∈ Icc B.tIn t₁, B'.Th t = B.Th t)
    (hOm : ∀ t ∈ Icc B.tIn t₁, B'.Om t = B.Om t) (N : ℝ) :
    (∀ t ∈ Icc B.tIn t₁, ∀ n, B'.PMTh n t = B.PMTh n t) ∧
    (∀ t ∈ Icc B.tIn t₁, ∀ n, B'.PMU n t = B.PMU n t) ∧
    (∀ t ∈ Icc B.tIn t₁, ∀ n, B'.PMOm n t = B.PMOm n t) ∧ (∀ t ∈ Icc B.tIn t₁, B'.G t = B.G t) ∧
    B'.nu κ N = B.nu κ N := by
  have hG : ∀ t ∈ Icc B.tIn t₁, B'.G t = B.G t := fun t ht ↦ by unfold Background.G; rw [hTh t ht]
  have hA : B'.Aflat = B.Aflat := by unfold Background.Aflat; rw [hT, hG _ ⟨le_rfl, ht₁⟩]
  exact ⟨fun t ht n ↦ by unfold Background.PMTh; rw [hTh t ht], fun t ht n ↦ by
    unfold Background.PMU; rw [hU t ht],
    fun t ht n ↦ by unfold Background.PMOm; rw [hOm t ht], hG, by unfold Background.nu; rw [hA]⟩

/-- Recipes with the same kinematics on backgrounds that agree up to `t₁` have the same layer pieces
up to `t₁`. -/
private theorem isPartialRun_of_isStageRun_auxCongr_pieces {κ : ℝ} (Pr : Profiles) (p : LayerParams)
    {B B' : Background} (t₁ : ℝ)
    (hT : B'.tIn = B.tIn) (hU : ∀ t ∈ Icc B.tIn t₁, B'.U t = B.U t)
    (hTh : ∀ t ∈ Icc B.tIn t₁, B'.Th t = B.Th t)
    (hOm : ∀ t ∈ Icc B.tIn t₁, B'.Om t = B.Om t) (R : RecipeKin κ p.M B) (R' : RecipeKin κ p.M B')
    (hXt : R'.Xt = R.Xt) (hPhi : R'.Phi = R.Phi) (hRhat : R'.Rhat = R.Rhat) (Nprev : ℝ) :
    ∀ j i, (((pieceFam Pr p R Nprev j i).th.L = (pieceFam Pr p R' Nprev j i).th.L ∧
        ∀ t ∈ Icc B.tIn t₁, ∀ l s, (pieceFam Pr p R Nprev j i).th.g l s t =
          (pieceFam Pr p R' Nprev j i).th.g l s t) ∧
      ((pieceFam Pr p R Nprev j i).om.L = (pieceFam Pr p R' Nprev j i).om.L ∧
        ∀ t ∈ Icc B.tIn t₁, ∀ l s, (pieceFam Pr p R Nprev j i).om.g l s t =
          (pieceFam Pr p R' Nprev j i).om.g l s t)) := by
  have hX : R'.X = R.X := by funext t x; unfold RecipeKin.X; rw [hXt]
  have hxi : ∀ N, R'.xi N = R.xi N := fun N ↦ by
    funext t; unfold RecipeKin.xi RecipeKin.xiN; rw [hXt]
  have hzero : ((Pres2.zero).th.L = (Pres2.zero).th.L ∧
      ∀ t ∈ Icc B.tIn t₁, ∀ l s, (Pres2.zero).th.g l s t = (Pres2.zero).th.g l s t) ∧
      ((Pres2.zero).om.L = (Pres2.zero).om.L ∧
      ∀ t ∈ Icc B.tIn t₁, ∀ l s, (Pres2.zero).om.g l s t = (Pres2.zero).om.g l s t) :=
    ⟨⟨rfl, fun _ _ _ _ ↦ rfl⟩, ⟨rfl, fun _ _ _ _ ↦ rfl⟩⟩
  intro j
  induction j with
  | zero => intro _; exact hzero
  | succ j ih =>
    intro i
    simp only [pieceFam]
    split_ifs with h1 h2 h3
    · exact ih i
    · subst h3
      by_cases ht₁ : B.tIn ≤ t₁
      · obtain ⟨-, -, -, -, hnu⟩ := isPartialRun_of_isStageRun_auxCongr_bg κ B B' t₁ hT
            ht₁ hU hTh hOm p.N
        have hseed : (((seedMode Pr p).th.L = (seedMode Pr p).th.L ∧
            ∀ t ∈ Icc B.tIn t₁, ∀ l q, (seedMode Pr p).th.g l q t = (seedMode Pr p).th.g l q t) ∧
            ((seedMode Pr p).om.L = (seedMode Pr p).om.L ∧
            ∀ t ∈ Icc B.tIn t₁, ∀ l q, (seedMode Pr p).om.g l q t = (seedMode Pr p).om.g l q t)) :=
          ⟨⟨rfl, fun _ _ _ _ ↦ rfl⟩, ⟨rfl, fun _ _ _ _ ↦ rfl⟩⟩
        have hs := isPartialRun_of_isStageRun_auxCongr_solOp (Icc B.tIn t₁) R R' p.N hPhi hRhat hnu
            _ _ B.tIn ⟨le_rfl, ht₁⟩ hseed
        have hramp : ∀ t ∈ Icc B.tIn t₁, (fun _ : R2 ↦ ramp Pr B Nprev t) = fun _ : R2 ↦
            ramp Pr B' Nprev t := by
          intro t _; funext _; unfold ramp; rw [hT]
        unfold mainPiece Pres2.smulTime
        rw [hT]
        exact ⟨layer_congr_of_isKinOn_auxC_smulFun (Icc B.tIn t₁) _ _ hramp _ _ hs.1.1
            (fun t _ l s ↦ hs.1.2 t l s),
          layer_congr_of_isKinOn_auxC_smulFun (Icc B.tIn t₁) _ _ hramp _ _ hs.2.1
            (fun t _ l s ↦ hs.2.2 t l s)⟩
      · have hem : ∀ t, t ∉ Icc B.tIn t₁ := fun t ht ↦ ht₁ (ht.1.trans ht.2)
        refine ⟨⟨?_, fun t ht ↦ (hem t ht).elim⟩, ⟨?_, fun t ht ↦ (hem t ht).elim⟩⟩ <;>
          simp [mainPiece, Pres2.smulTime, Analysis.Pres.smulFun, solOp]
    · by_cases ht₁ : B.tIn ≤ t₁
      · obtain ⟨hPMTh, hPMU, hPMOm, hG, hnu⟩ := isPartialRun_of_isStageRun_auxCongr_bg κ B B' t₁ hT
            ht₁ hU hTh hOm p.N
        have hF := layer_congr_of_isKinOn_aux_Ft (Icc B.tIn t₁) R R' p.N _ _ j
            (fun t _ ↦ congrFun hX t)
          (fun t _ ↦ congrFun (hxi p.N) t) hPMTh hPMU hPMOm hG ih
        have hnegF : ((Pres2.neg (Def46.Ft R p.N (pieceFam Pr p R Nprev j) j)).th.L =
              (Pres2.neg (Def46.Ft R' p.N (pieceFam Pr p R' Nprev j) j)).th.L ∧
            ∀ t ∈ Icc B.tIn t₁, ∀ l s,
              (Pres2.neg (Def46.Ft R p.N (pieceFam Pr p R Nprev j) j)).th.g l s t =
              (Pres2.neg (Def46.Ft R' p.N (pieceFam Pr p R' Nprev j) j)).th.g l s t) ∧
            ((Pres2.neg (Def46.Ft R p.N (pieceFam Pr p R Nprev j) j)).om.L =
              (Pres2.neg (Def46.Ft R' p.N (pieceFam Pr p R' Nprev j) j)).om.L ∧
            ∀ t ∈ Icc B.tIn t₁, ∀ l s,
              (Pres2.neg (Def46.Ft R p.N (pieceFam Pr p R Nprev j) j)).om.g l s t =
              (Pres2.neg (Def46.Ft R' p.N (pieceFam Pr p R' Nprev j) j)).om.g l s t) := by
          unfold Pres2.neg
          exact ⟨layer_congr_of_isKinOn_auxC_neg _ _ _ hF.1.1 hF.1.2,
              layer_congr_of_isKinOn_auxC_neg _ _ _ hF.2.1 hF.2.2⟩
        unfold Def46.nextPiece
        exact isPartialRun_of_isStageRun_auxCongr_duhamel t₁ hT R R' p.N hPhi hRhat hnu _ _ hnegF
      · have hem : ∀ t, t ∉ Icc B.tIn t₁ := fun t ht ↦ ht₁ (ht.1.trans ht.2)
        have hPMTh : ∀ t ∈ Icc B.tIn t₁, ∀ n, B'.PMTh n t = B.PMTh n t := fun t ht ↦ (hem t ht).elim
        have hPMU : ∀ t ∈ Icc B.tIn t₁, ∀ n, B'.PMU n t = B.PMU n t := fun t ht ↦ (hem t ht).elim
        have hPMOm : ∀ t ∈ Icc B.tIn t₁, ∀ n, B'.PMOm n t = B.PMOm n t := fun t ht ↦ (hem t ht).elim
        have hG : ∀ t ∈ Icc B.tIn t₁, B'.G t = B.G t := fun t ht ↦ (hem t ht).elim
        have hF := layer_congr_of_isKinOn_aux_Ft (Icc B.tIn t₁) R R' p.N _ _ j
            (fun t _ ↦ congrFun hX t)
          (fun t _ ↦ congrFun (hxi p.N) t) hPMTh hPMU hPMOm hG ih
        refine ⟨⟨?_, fun t ht ↦ (hem t ht).elim⟩, ⟨?_, fun t ht ↦ (hem t ht).elim⟩⟩ <;>
          simp [Def46.nextPiece, duhamel, Pres2.neg, Analysis.Pres.neg, hF.1.1, hF.2.1]
    · exact hzero

/-- Recipes with the same kinematics on backgrounds that agree up to `t₁` give the same temperature,
vorticity and velocity up to `t₁`, the step of `isPartialRun_of_isStageRun` that moves the realised
layers to the shorter background. -/
private theorem isPartialRun_of_isStageRun_auxCongr {κ : ℝ} (Pr : Profiles) (p : LayerParams)
    {B B' : Background} (t₁ : ℝ)
    (hT : B'.tIn = B.tIn) (hU : ∀ t ∈ Icc B.tIn t₁, B'.U t = B.U t)
    (hTh : ∀ t ∈ Icc B.tIn t₁, B'.Th t = B.Th t)
    (hOm : ∀ t ∈ Icc B.tIn t₁, B'.Om t = B.Om t) (R : RecipeKin κ p.M B) (R' : RecipeKin κ p.M B')
    (hXt : R'.Xt = R.Xt) (hPhi : R'.Phi = R.Phi) (hRhat : R'.Rhat = R.Rhat) (Nprev : ℝ) :
    ∀ t ∈ Icc B.tIn t₁, ∀ x,
      thetaLayer Pr p R Nprev t x = thetaLayer Pr p R' Nprev t x ∧
      omegaLayer Pr p R Nprev t x = omegaLayer Pr p R' Nprev t x ∧
      uLayer Pr p R Nprev t x = uLayer Pr p R' Nprev t x := by
  have hX : R'.X = R.X := by funext t x; unfold RecipeKin.X; rw [hXt]
  have hP := isPartialRun_of_isStageRun_auxCongr_pieces Pr p t₁ hT hU hTh hOm R R' hXt
      hPhi hRhat Nprev
  intro t ht
  have hθ : ∀ x, thetaLayer Pr p R Nprev t x = thetaLayer Pr p R' Nprev t x := by
    intro x
    unfold thetaLayer Pres2.realTh piece
    rw [hX]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    obtain ⟨⟨hL, hg⟩, -⟩ := hP j j
    rw [hL]
    refine Finset.sum_congr rfl (fun l _ ↦ Finset.sum_congr rfl (fun q _ ↦ ?_))
    rw [hg t ht l q]
  have hωp : ∀ x, omegaPieces Pr p R Nprev t x = omegaPieces Pr p R' Nprev t x := by
    intro x
    unfold omegaPieces Pres2.realOm piece
    rw [hX]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    obtain ⟨-, ⟨hL, hg⟩⟩ := hP j j
    rw [hL]
    refine Finset.sum_congr rfl (fun l _ ↦ Finset.sum_congr rfl (fun q _ ↦ ?_))
    rw [hg t ht l q]
  have hc : corrCoeff Pr p R Nprev t = corrCoeff Pr p R' Nprev t := by
    unfold corrCoeff
    rw [show (fun x ↦ omegaPieces Pr p R Nprev t x) = fun x ↦
        omegaPieces Pr p R' Nprev t x from funext hωp]
  have hω : omegaLayer Pr p R Nprev t = omegaLayer Pr p R' Nprev t := by
    funext x; unfold omegaLayer; rw [hωp x, hc]
  intro x
  refine ⟨hθ x, congrFun hω x, ?_⟩
  unfold uLayer
  rw [hω]

/-- The excursion of a stage run forces a nonzero slow rate. -/
theorem isPartialRun_of_isStageRun_aux_varpi {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr) (k : ℕ)
    (D : ℝ) (ψref : ℝ → ℝ)
    (hinit : ψref (T'.manStart (k + 1)) = T'.ψ (T'.manStart (k + 1)))
    (hexc : flatScheme.IsExcursion (T'.psi0 (k + 1)) D
      (fun s ↦ T'.ψ (T'.ofSlow k s) - ψref (T'.ofSlow k s)) (fun s ↦ T'.childC k (T'.ofSlow k s))
      (T'.slow k (T'.t (k + 1)))) :
    T'.varpiS k ≠ 0 := by
  intro hϖ
  obtain ⟨sv, σv, hsv, -, hcross, -, hpe, -⟩ := hexc
  have hof : ∀ s, T'.ofSlow k s = T'.manStart (k + 1) := fun s ↦ by
    unfold TowerData.ofSlow; rw [hϖ, div_zero, add_zero]
  have hψ0 : T'.psi0 (k + 1) ≠ 0 := by
    intro h0; rw [h0] at hcross; simp [overTilt] at hcross
  have hs0 : 0 < flatStep (sv / 2) := flatOverTiltField_lipschitz_step_pos_aux (by linarith)
  have hpe0 : (fun s ↦ T'.ψ (T'.ofSlow k s) - ψref (T'.ofSlow k s)) (sv / 2) = 0 := by grind
  have h := hpe (sv / 2) (by linarith)
  rw [hpe0] at h
  have hfr : flatRealizedControl (T'.psi0 (k + 1)) σv D sv (fun s ↦
      T'.childC k (T'.ofSlow k s)) (sv / 2) =
      flatStep (sv / 2) := by
    unfold flatRealizedControl flatControl; rw [ite_eq_left (by linarith)]
  rw [hfr] at h
  exact hψ0 ((mul_eq_zero.1 h.symm).resolve_right hs0.ne')

/-- A complete run of stage `k` is a partial run up to every time `t₁ ∈ [t k, t' (k + 1)]`. -/
theorem isPartialRun_of_isStageRun {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr) (k : ℕ)
    (c : ControlMember flatScheme)
    (βnext : ℝ) (hrun : T.IsStageRun flatScheme T' k c βnext) (ht0 : 0 ≤ T.t k) (t₁ : ℝ)
    (ht₁ : t₁ ∈ Icc (T.t k) (T'.t (k + 1))) :
    IsPartialRun T T' k c βnext t₁ := by
  obtain ⟨hkt, ht1⟩ := ht₁
  refine ⟨hrun.agrees, hrun.beta, hrun.sched.1, hkt, hrun.win_pos, hrun.slope_in, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hk t' ht' hlt
    exact hrun.slope_first hk t' ⟨ht'.1, hlt⟩
  · intro _
    exact hrun.slope_out
  · intro t' ht'
    have hsub : Icc (T.t k) (min t₁ (T'.manStart (k + 1))) ⊆ Icc (T.t k) (T'.manStart (k + 1)) :=
      Icc_subset_Icc le_rfl (min_le_right _ _)
    exact (hrun.window_law t' (hsub ht')).mono hsub
  · exact hrun.smooth.mono (Icc_subset_Icc le_rfl ht1)
  · refine ⟨hrun.smooth_ends.1, ?_, hrun.smooth_ends.2.2⟩
    rcases eq_or_lt_of_le ht1 with h | h
    · rw [h]; exact hrun.smooth_ends.2.1
    · rcases eq_or_lt_of_le hkt with h' | h'
      · rw [← h']; exact hrun.smooth_ends.1
      · have h0 : 0 < t₁ := lt_of_le_of_lt ht0 h'
        exact ((hrun.smooth.differentiableOn (by simp)) t₁ ⟨h0.le, ht1⟩).differentiableAt
            (Icc_mem_nhds h0 h)
  · intro m hm1 hm2
    obtain ⟨hc1, hc2, hc3⟩ := hrun.kin_cont m hm1 hm2
    have hsub1 : Icc (T'.tIn m) t₁ ⊆ Icc (T'.tIn m) (T'.t (k + 1)) := Icc_subset_Icc le_rfl ht1
    exact ⟨hc1.mono (Set.prod_mono hsub1 hsub1), hc2.mono (Set.prod_mono hsub1 hsub1),
      fun s hs t' ht' ↦ hc3 s (hsub1 hs) t' (hsub1 ht')⟩
  · intro _
    refine ⟨hrun.sched.2, ?_⟩
    obtain ⟨ψref, hinit, hder, hexc⟩ := hrun.manoeuvre
    have hϖ : T'.varpiS k ≠ 0 := isPartialRun_of_isStageRun_aux_varpi T' k c.D ψref hinit hexc
    have hinv : ∀ t', T'.ofSlow k (T'.slow k t') = t' := by
      intro t'
      have hϖ' := hϖ
      unfold TowerData.varpiS at hϖ'
      unfold TowerData.ofSlow TowerData.slow TowerData.varpiS
      rw [mul_div_cancel_left₀ _ hϖ']
      ring
    refine ⟨ψref, fun s ↦ T'.ψ (T'.ofSlow k s) - ψref (T'.ofSlow k s), fun s ↦
        T'.childC k (T'.ofSlow k s),
      T'.slow k (T'.t (k + 1)), hinit, ?_, hexc, ?_⟩
    · intro t' ht'
      exact (hder t' ⟨ht'.1, ht'.2.trans ht1⟩).mono (Icc_subset_Icc le_rfl ht1)
    · intro t' _
      change T'.childC k (T'.ofSlow k (T'.slow k t')) = T'.childC k t' ∧
        T'.ψ t' = ψref t' + (T'.ψ (T'.ofSlow k (T'.slow k t')) - ψref (T'.ofSlow k (T'.slow k t')))
      rw [hinv]
      exact ⟨rfl, by ring⟩
  · intro m hm1 hm2
    obtain ⟨R, hR⟩ := hrun.kin m hm1 hm2
    have hreal := hrun.realised m hm1 hm2 R hR
    by_cases htin : T'.tIn m ≤ t₁
    · obtain ⟨R', hR', hXt, hPhi, hRhat⟩ := isKinOn_restrict T' m (T'.t (k + 1)) t₁ ⟨htin, ht1⟩ R hR
      refine ⟨R', hR', fun t' ht' x ↦ ?_⟩
      obtain ⟨h1, h2, h3⟩ := hreal t' ⟨ht'.1, ht'.2.trans ht1⟩ x
      have hU : ∀ t ∈ Icc (T'.bg m (T'.t (k + 1))).tIn t₁, (T'.bg m t₁).U t =
          (T'.bg m (T'.t (k + 1))).U t := by
        intro t ht
        change T'.Ult m (min t t₁) = T'.Ult m (min t (T'.t (k + 1)))
        have ht' : t ≤ t₁ := ht.2
        rw [min_eq_left ht', min_eq_left (ht'.trans ht1)]
      have hTh : ∀ t ∈ Icc (T'.bg m (T'.t (k + 1))).tIn t₁, (T'.bg m t₁).Th t =
          (T'.bg m (T'.t (k + 1))).Th t := by
        intro t ht
        change T'.Thlt m (min t t₁) = T'.Thlt m (min t (T'.t (k + 1)))
        have ht' : t ≤ t₁ := ht.2
        rw [min_eq_left ht', min_eq_left (ht'.trans ht1)]
      have hOm : ∀ t ∈ Icc (T'.bg m (T'.t (k + 1))).tIn t₁, (T'.bg m t₁).Om t =
          (T'.bg m (T'.t (k + 1))).Om t := by
        intro t ht
        change T'.Omlt m (min t t₁) = T'.Omlt m (min t (T'.t (k + 1)))
        have ht' : t ≤ t₁ := ht.2
        rw [min_eq_left ht', min_eq_left (ht'.trans ht1)]
      obtain ⟨e1, e2, e3⟩ := isPartialRun_of_isStageRun_auxCongr (B := T'.bg m (T'.t (k + 1)))
          (B' := T'.bg m t₁) Pr (T'.P m) t₁ rfl
        hU hTh hOm R R' hXt hPhi hRhat
        (T'.N (m - 1)) t' ht' x
      exact ⟨h1.trans e1, h2.trans e2, h3.trans e3⟩
    · have hem : ∀ t, t ∉ Icc (T'.tIn m) t₁ := fun t ht ↦ htin (ht.1.trans ht.2)
      refine ⟨⟨fun _ ↦ phaseDatum (T'.bg m t₁) (T'.P m).M, fun _ _ ↦ ContinuousLinearMap.id ℝ R2,
        fun _ _ ↦ ContinuousLinearMap.id ℝ R2, ⟨fun t ht ↦ (hem t ht).elim, rfl⟩,
        ⟨fun s _ ↦ rfl, fun s hs ↦ (hem s hs).elim⟩, ⟨fun s _ ↦ rfl, fun s hs ↦ (hem s hs).elim⟩⟩,
        ⟨fun t' ht' ↦ (hem t' ht').elim, fun s hs ↦ (hem s hs).elim, fun s hs ↦ (hem s hs).elim⟩,
        fun t' ht' ↦ (hem t' ht').elim⟩

end Tower
end BoussinesqBlowup
