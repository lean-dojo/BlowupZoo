/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Composition
import AffineCore.Cascade.Construction.LayerResidualSymmetry
import AffineCore.Cascade.Construction.LiftChainRuleFacts
import AffineCore.Cascade.Construction.LevelsOfLayerAux
import AffineCore.Cascade.Construction.LayerHypsOfAux
import AffineCore.Cascade.Construction.HypFacets
import AffineCore.Cascade.Construction.LevelSettingFacets
import AffineCore.Cascade.Construction.LayerResidualEarly
import AffineCore.Cascade.Construction.LayerResidualLocal
import AffineCore.Cascade.Construction.LayerResidualIntegral
import AffineCore.Cascade.Construction.CascIOwnedGlueAux
import AffineCore.Cascade.Proofs.LevelParity
public import AffineCore.Cascade.Construction.LevelsOfLayerAux

/-!
# Lemma 5.8 (a): the dictionary and the vorticity force

Two facts about a layer under the cascade hypotheses. The dictionary `LiftChainRule`: in a hatted
frame, spatial derivatives and the time derivative of a lift are the lifts of `XiAt` and `X0At` from
Lemma 2.3. And `LayerResidualShape`: on the window, the vorticity force `layerE` is even, vanishes
off the tube, the tube lies in the ball of radius `1/4`, and `layerE` is integrable with mean zero
(`LayerCompositionStatement.proof`). The mean zero property uses Proposition 2.7.
-/

public section

noncomputable section
open Real Set MeasureTheory
open scoped ContDiff Topology

namespace AffineCore.Cascade
namespace LayerCompositionStatement

open BoussinesqBlowup AffineCore.TwoScale AffineCore.Planar
open AffineCore.Construction.Cascade
open AffineCore.Construction.Cascade.LayerResidualSymmetry
    AffineCore.Construction.Cascade.LiftChainRuleFacts
open AffineCore.Construction.Cascade.LevelsOfLayerAux AffineCore.Construction.Cascade.LayerHypsOfAux
open AffineCore.Construction.Cascade.ParityCalculus (LevPar)

/-- The dictionary of Lemma 5.8 (a) at stage `m`, from Lemma 2.3 (Xi) and (X0). -/
private theorem dict_58 (hXi : PartialDerivLiftStatement) (hX0 : TimeDerivLiftStatement)
    {W : StageWindows}
    {Lc : CascadeLetters}
    {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (hbase : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) (M Minv : ℝ → Mat2) :
    LiftChainRule P N1 k S m M Minv := by
  intro hHat Φ U hU hΦ t ht x hx
  obtain ⟨-, -, hinv, hMd, hMinvd, hpin⟩ := hHat
  have ht' : t ∈ Ioo 0 S.Tstar := ⟨hbase.tIn_pos.trans_le ht.1, ht.2⟩
  have hdet : Mat2.det (M t) = 1 := by rw [(hpin t ht).1]; exact hbase.det ht
  exact ⟨fun i ↦ dict_pd_58 hXi hU hΦ (hinv t ht') hdet hx i,
    dict_pdt_58 hX0 hU hΦ ht' hinv (hbase.tr_dbelow ht) (hMd t ht') (hMinvd t ht') hx⟩

/-- In the level setting, the vorticity force of the layer is even in space. -/
private theorem even_58 {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Sc : CascadeClasses.Scales} {L : LayerCoeffs} {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ}
    {Y : ℕ → LevelPair}
    (hLS : LevelSetting Sc.toFrame L (S.M m) Minv (S.zeta m) (S.Gbelow P N1 k m) (S.ramp P N1 k m)
      (S.Theta m) (S.OmegaHat P N1 m) (fun t ↦ S.ramp P N1 k m t * S.Theta m t)
      (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) P.F P.fBump ah bh (J k m) Y)
    (t : ℝ) (x : R2) : layerE P N1 k S m L Y t (-x) = layerE P N1 k S m L Y t x :=
  layerE_even_LP (Cascade.LevelParityStatement.levPar_56A hLS) t x

/-- Under the cascade hypotheses, the vorticity force vanishes off the tube of the layer. -/
private theorem offTube_58 (h52f : ClassAlgebraStatement) {W : StageWindows} {Lc : CascadeLetters}
    {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ} {Sc : CascadeClasses.Scales}
    {L : LayerCoeffs} {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ} {Y : ℕ → LevelPair} (hW : W.Valid)
    (hbase : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster)
    (hSc : IsLayerScales P N1 S m Sc) (hpins : LayerPins P N1 k S m L Minv ah bh)
    (hY : Sc.Ystar ≤ thetaStar P N1 W.CTheta m)
    (hLS : LevelSetting Sc.toFrame L (S.M m) Minv (S.zeta m) (S.Gbelow P N1 k m) (S.ramp P N1 k m)
      (S.Theta m) (S.OmegaHat P N1 m) (fun t ↦ S.ramp P N1 k m t * S.Theta m t)
      (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) P.F P.fBump ah bh (J k m) Y)
    {t : ℝ} {x : R2} (hx : x ∉ TwoScale.tube (S.Minv m t) (ell P N1 m)) :
    layerE P N1 k S m L Y t x = 0 := by
  have H := layerHyps_of hW hbase hSc hpins hY hLS
  have hJ := CascIOwnedGlueAux.casc_i_own_g_budget k m
  have hOK := levelOK_of h52f CRc H (by omega) (levelEqs_h0 hLS) (levelEqs_hsol hLS)
  have hell : (dataOf CRc H).D.ell = ell P N1 m := by
    have e1 : (dataOf CRc H).D.ell = Sc.ell := rfl
    rw [e1]
    exact hSc.1.2.2.2.1
  have hr : (dataOf CRc H).rstar = rStar k m := rfl
  exact layerE_zero_off_tube_of_levelOK_LP hell (hr ▸ hJ) hOK hx

/-- Under the cascade hypotheses, the tube of layer `m` lies in the closed ball of radius `1/4`
during its window. -/
private theorem quarter_58 {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ}
    {Kmaster : ℕ → ℝ} {Θb Ψb : ℝ → R2 → ℝ}
    (h : CascadeHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster Θb Ψb) {t : ℝ}
    (ht : t ∈ S.Iwin m) :
    TwoScale.tube (S.Minv m t) (ell P N1 m) ⊆ Metric.closedBall (0 : R2) (1 / 4) :=
  tube_subset_quarter h t ht

/-- The stream lift `Psi L W` of a smooth `W` is smooth on the slab when `1/κ` is smooth. -/
private theorem psiL_contDiffOn_58 {D : CascadeClasses.Frame} (L : LayerCoeffs) {W : ℝ × ℝ × R2 → ℝ}
    (hk : ContDiffOn ℝ ∞ L.kinv D.cdom) (hW : ContDiffOn ℝ ∞ W D.slab) :
    ContDiffOn ℝ ∞ (Psi L W) D.slab :=
  contDiffOn_const.mul ((CascadeClasses.contDiffOn_tlift hk).mul
    (CascadeClasses.contDiffOn_sAnti D.isOpen_slab D.sCyl_slab hW))

/-- A finite sum of smooth level functions is smooth. -/
private theorem sumUpTo_contDiffOn_58 {U : Set (ℝ × ℝ × R2)} {Jm : ℕ} {V : ℕ → ℝ × ℝ × R2 → ℝ}
    (h : ∀ n, n ≤ Jm → ContDiffOn ℝ ∞ (V n) U) : ContDiffOn ℝ ∞ (Fields.sumUpTo Jm V) U := by
  unfold Fields.sumUpTo
  exact ContDiffOn.sum (fun n hn ↦ h n (by have := Finset.mem_range.1 hn; omega))

/-- From Proposition 2.7: under the cascade hypotheses the vorticity force is integrable with
integral zero at every time of the window. -/
private theorem mean_58 (h52f : ClassAlgebraStatement) (h27t : OwnedThetaNaturalStatement)
    (h27o : OwnedOmegaNaturalStatement)
    {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    {Θb Ψb : ℝ → R2 → ℝ} {Sc : CascadeClasses.Scales} {L : LayerCoeffs} {Minv : ℝ → Mat2}
    {ah bh : ℝ → ℝ} {Y : ℕ → LevelPair} (hW : W.Valid)
    (h : CascadeHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster Θb Ψb)
    (hSc : IsLayerScales P N1 S m Sc) (hpins : LayerPins P N1 k S m L Minv ah bh)
    (hY : Sc.Ystar ≤ thetaStar P N1 W.CTheta m)
    (hLS : LevelSetting Sc.toFrame L (S.M m) Minv (S.zeta m) (S.Gbelow P N1 k m) (S.ramp P N1 k m)
      (S.Theta m) (S.OmegaHat P N1 m) (fun t ↦ S.ramp P N1 k m t * S.Theta m t)
      (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) P.F P.fBump ah bh (J k m) Y)
    {t : ℝ} (ht : t ∈ S.Iwin m) :
    Integrable (layerE P N1 k S m L Y t) ∧ ∫ x, layerE P N1 k S m L Y t x = 0 := by
  have hbase := h.base
  have H := layerHyps_of hW hbase hSc hpins hY hLS
  have h0 := levelEqs_h0 hLS
  have hsol := levelEqs_hsol hLS
  have hJ := CascIOwnedGlueAux.casc_i_own_g_budget k m
  have hOK := levelOK_of h52f CRc H (by omega) h0 hsol
  have htin : (dataOf CRc H).D.tin = S.tIn m := hSc.1.2.1
  have hell : (dataOf CRc H).D.ell = ell P N1 m := hSc.1.2.2.2.1
  have hr : (dataOf CRc H).rstar = rStar k m := rfl
  rcases eq_or_lt_of_le ht.1 with heq | hlt
  · have hz : layerE P N1 k S m L Y t = fun _ ↦ 0 := by
      funext x
      refine LayerResidualEarly.layerE_early (tin := S.tIn m) (fun n hn ↦ ?_)
          (fun n hn ↦ ?_) heq.ge x
      · exact fun z hz ↦ ((hOK n hn).memV 0 (by rw [hr]; omega)).vanish z (by rw [htin]; exact hz)
      · exact fun z hz ↦ ((hOK n hn).memW 0 (by rw [hr]; omega)).vanish z (by rw [htin]; exact hz)
    rw [hz]; simp
  · have ht' : t ∈ Ioo (S.tIn m) S.Tstar := ⟨hlt, ht.2⟩
    have hMs : ContDiffOn ℝ ∞ Minv Sc.toFrame.cdom := Minv_smooth hLS
    have hzI : ∀ τ ∈ Sc.toFrame.I, S.zeta m τ = TwoScale.covec (Minv τ) L.p :=
      fun τ hτ ↦ hLS.data.zeta_eq hτ
    have hball := tube_subset_quarter h
    have hI := LayerResidualIntegral.layer_Etilde_integral h52f CRc H h0 hsol hMs hzI hball
      (S.Dbelow P N1 k m t) (hbase.tr_dbelow ht) (t := t) ⟨(hbase.tIn_pos.trans hlt).le, ht.2⟩
    have hV3 : ContDiffOn ℝ 3 (Fields.sumUpTo (J k m) (lvV Y))
        {z : ℝ × ℝ × R2 | 0 < z.1 ∧ z.1 < S.Tstar} := by
      have hs : (dataOf CRc H).D.slab = {z : ℝ × ℝ × R2 | 0 < z.1 ∧ z.1 < S.Tstar} := by
        have h1 : (dataOf CRc H).D.t0 = 0 := hSc.1.1
        have h2 : (dataOf CRc H).D.Tstar = S.Tstar := hSc.1.2.2.1
        ext z; simp only [CascadeClasses.Frame.slab, h1, h2, Set.mem_ofPred_eq]
      rw [← hs]
      exact (sumUpTo_contDiffOn_58 (fun n hn ↦
        ((hOK n hn).memV 0 (by rw [hr]; omega)).smooth)).of_le (WithTop.coe_le_coe.mpr le_top)
    have hΨ3 : ContDiffOn ℝ 3 (Fields.sumUpTo (J k m) (PsiLv L Y))
        {z : ℝ × ℝ × R2 | 0 < z.1 ∧ z.1 < S.Tstar} := by
      have hs : (dataOf CRc H).D.slab = {z : ℝ × ℝ × R2 | 0 < z.1 ∧ z.1 < S.Tstar} := by
        have h1 : (dataOf CRc H).D.t0 = 0 := hSc.1.1
        have h2 : (dataOf CRc H).D.Tstar = S.Tstar := hSc.1.2.2.1
        ext z; simp only [CascadeClasses.Frame.slab, h1, h2, Set.mem_ofPred_eq]
      rw [← hs]
      have hk : ContDiffOn ℝ ∞ L.kinv (dataOf CRc H).D.cdom := hLS.data.kinv_smooth
      exact (sumUpTo_contDiffOn_58 (V := PsiLv L Y) (fun n hn ↦
        psiL_contDiffOn_58 L hk ((hOK n hn).memW 0 (by rw [hr]; omega)).smooth)).of_le
        (WithTop.coe_le_coe.mpr le_top)
    have hpt := LayerResidualIntegral.layer_pointwise_reg
      (LayerResidualIntegral.reg_e4 h52f CRc H h0 hsol hMs hzI) ht' hbase.tIn_pos
    have hKl : ∀ τ ∈ S.Iwin m, TwoScale.tube (S.Minv m τ) (ell P N1 m)
        ⊆ Metric.closedBall (0 : R2) (K * ell P N1 m) := fun τ hτ ↦ (h.h6.nesting τ hτ).1
    have hae : ∀ x : R2, ‖x‖ ≠ K * ell P N1 m → layerE P N1 k S m L Y t x
        = LayerResidualMean.Etil (S.Dbelow P N1 k m) (layerTheta P N1 k S m Y)
            (layerPsi P N1 k S m L Y) t x := by
      intro x hx
      rcases lt_or_gt_of_ne hx with hlt' | hgt
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hpt x
        exact LayerResidualLocal.layerE_eq_Etil_ball h27t h27o hbase h.h6.affine hV3 hΨ3 ht' hlt'
          h1 h2 h3 h4 h5
      · have hxt : x ∉ TwoScale.tube (S.Minv m t) (ell P N1 m) := fun hxin ↦ by
          have := hKl t ht hxin
          simp only [Metric.mem_closedBall, dist_zero_right] at this
          linarith
        rw [offTube_58 h52f hW hbase hSc hpins hY hLS hxt]
        refine (LayerResidualMean.Etil_layer_zero_far (fun n hn ↦ ?_) (fun n hn ↦ ?_) hKl ht'
          hgt).symm
        · exact hell ▸ (vanOut_of_levelOK_LP (hOK n hn) (by rw [hr]; omega)).1
        · exact hell ▸ (vanOut_of_levelOK_LP (hOK n hn) (by rw [hr]; omega)).2
    obtain ⟨hiff, hint⟩ := LayerResidualMean.integral_eq_of_eq_off_sphere hae
    exact ⟨hiff.mpr hI.1, hint.trans hI.2⟩

end LayerCompositionStatement

open BoussinesqBlowup AffineCore.TwoScale AffineCore.Planar in
/-- Lemma 5.8 (a), from Lemma 2.3 (Xi), (X0), Lemma 5.2 (f) and Proposition 2.7. Beyond the
threshold, under the cascade hypotheses and the level setting, the dictionary holds and `layerE` is
even, supported in the tube inside the ball of radius `1/4`, and of mean zero on the window. -/
theorem LayerCompositionStatement.proof (hXi : PartialDerivLiftStatement)
    (hX0 : TimeDerivLiftStatement) (h52f : ClassAlgebraStatement)
    (h27t : OwnedThetaNaturalStatement) (h27o : OwnedOmegaNaturalStatement) :
      LayerCompositionStatement := by
  intro W Lc A Cb P B ε Cprime cj CRc
  refine ⟨0, ?_⟩
  intro N1 k S hStd _ _ m _ K Kmaster Θb Ψb L M Minv ah bh Sc Y h hSc hpins hY hLS
  refine ⟨Cascade.LayerCompositionStatement.dict_58 hXi hX0 h.base M Minv, ?_⟩
  intro t ht
  exact ⟨fun x ↦ Cascade.LayerCompositionStatement.even_58 hLS t x,
    fun x hx ↦ Cascade.LayerCompositionStatement.offTube_58 h52f hStd.skel.valid h.base hSc
      hpins hY hLS hx,
    Cascade.LayerCompositionStatement.quarter_58 h ht,
    Cascade.LayerCompositionStatement.mean_58 h52f h27t h27o hStd.skel.valid h hSc hpins hY hLS ht⟩

end AffineCore.Cascade
