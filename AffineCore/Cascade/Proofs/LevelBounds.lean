/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Construction.LevelSourcesAux

public import AffineCore.Cascade.Statement.Induction
import AffineCore.Cascade.Construction.LevelBoundsGlue
import AffineCore.Cascade.Construction.LevelsOfLayerAux
import AffineCore.Cascade.Construction.HypFacets
import AffineCore.Cascade.Proofs.ClassAlgebra

/-!
# Proposition 5.7 (i): uniform bounds on the levels

Part (i) of Proposition 5.7 in closed form: there are table coefficients `LC` and a threshold such
that under the standing and cascade hypotheses every truncated level family of stage `m` satisfies
the uniform class bounds `LevelBounds`, with gain `levelGain` and order `k_m`
(`LevelBoundsStatement.proof`). These bounds feed the sup bound and the force estimates of the
cascade lemma.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Cascade

namespace LevelBoundsStatement

open AffineCore.Framework.Cascade AffineCore.CascadeClasses AffineCore.Construction.Cascade

/-- Side facts from the standing hypotheses: the profile bounds hold, `ζ_lo > 0` and the propagator
constant `CRdef W ε` is nonnegative. -/
private theorem side {W : StageWindows}
    {A : TimeRegularity.Letters} {Cb : ℕ → ℝ}
    {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    (hStd : StdHypA W A Cb P B ε N1 k S) : B.Holds P ∧ 0 < W.zetaLo ∧ 0 ≤ CRdef W ε := by
  refine ⟨hStd.skel.holds, hStd.skel.valid.zetaLo_pos, ?_⟩
  have hCh : 0 < 1 + W.Ch := by
    have := hStd.skel.compatible.Ch_gt
    have := hStd.skel.admissible.sStar_pos
    linarith
  unfold CRdef
  positivity

end LevelBoundsStatement

open Cascade.LevelBoundsStatement AffineCore.Framework.Cascade AffineCore.CascadeClasses
    AffineCore.Construction.Cascade in
/-- Proposition 5.7 (i), from Lemma 5.2 (f). There exist nonnegative table coefficients and a
threshold beyond which every stage `m ≥ 1` with the cascade and level hypotheses has the uniform
level bounds. -/
theorem LevelBoundsStatement.proof : LevelBoundsStatement := by
  have h52f : ClassAlgebraStatement := ClassAlgebraStatement.proof
  intro W Lc A Cb P B ε Cprime cj CRc
  by_cases hside : B.Holds P ∧ 0 < W.zetaLo ∧ 0 ≤ CRdef W ε
  swap
  · refine ⟨⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩,
      ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩, 0, ?_⟩
    intro N1 k S hStd
    exact absurd (side hStd) hside
  obtain ⟨hB, hz, hCR⟩ := hside
  let U : UniversalData := LevelsOfLayerAux.universalOfLayer W P B hB Cb Cprime cj CRc ε hCR hz
  let kap : ℕ → ℝ := kapRec (W.zetaLo ^ 2)⁻¹ (W.zetaHi ^ 2) U.Cbar
  have hkap : ∀ r, 0 ≤ kap r :=
    LevelDataOfAux.ldo_kapRec_nonneg (inv_nonneg.2 (sq_nonneg _)) (sq_nonneg _)
      (fun b ↦ U.Cbar_nonneg b)
  let LCl : LeafConsts := FamilyLeavesAux.leafConstsOf kap U.Cbar U.Ybr hkap
    (fun r ↦ U.Cbar_nonneg r) U.Ybr_nonneg
  refine ⟨TableTranslation.tableOf (CascadeCoeffs.ofLeaf U LCl), TableTranslation.tableOf_nonneg _,
    0, ?_⟩
  intro N1 k S _ _ _ m _ K Kmaster L Minv ah bh Sc Y hbase hSc hpins hYst hset
  have hH := hbase.1
  have hH2 := hH.2.2.1
  have hH4 := hH.2.2.2.2.1
  have hrb := hbase.ramp_facts
  obtain ⟨hd, hlev, hregY⟩ := hset
  have hF := hSc.1
  have hd7 := hd.2.2.2.2.2.2.1
  have hI17 := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hIeq : Sc.toFrame.I = S.Iwin m := by
    change Ico Sc.toFrame.tin Sc.toFrame.Tstar = Ico (S.tIn m) S.Tstar
    rw [hF.2.1, hF.2.2.1]
  have H : LevelsOfLayerAux.LayerHyps W P B ε N1 k S m Cb Cprime cj Sc L Minv ah bh :=
    { hSc := hSc, hB := hB
      hF := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hFodd := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hFper := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hf := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hfev := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hf1 := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hf0 := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      hH2c := hH2.2.2.1, hH2z := hH2.2.2.2.2.2.1, hH2A := hH2.2.2.2.2.2.2, hramp := hH2.2.2.2.1
      hH4p := hH4.1, hYsm := hH4.2.1, hYb := hH4.2.2, hY := hYst
      hrampS := hrb.1, hramp0 := hrb.2.1, hPΘ := hrb.2.2.2.2.1, hPΩ := hrb.2.2.2.2.2.1
      hz := hz, hCR := hCR
      hkap := hd.2.2.2.2.1, hkinv := hd.2.2.2.2.2.1
      hcp := fun j ↦ (hd7 j).1, hCm := fun j l ↦ (hd7 j).2.2.2 l
      hGt := fun j ↦ (hd7 j).2.1, he1 := fun j ↦ (hd7 j).2.2.1
      hah := hd.2.2.2.2.2.2.2.2.2.1, hbh := hd.2.2.2.2.2.2.2.2.2.2.1
      hone := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hkapI := fun t ht ↦ (hI17 t ht).2.1
      hcpI := fun t ht j ↦ ((hI17 t ht).2.2.1 j).1
      hCmI := fun t ht j l ↦ ((hI17 t ht).2.2.1 j).2.2.2 l
      hGtI := fun t ht j ↦ ((hI17 t ht).2.2.1 j).2.1
      he1I := fun t ht j ↦ ((hI17 t ht).2.2.1 j).2.2.1
      hN := hpins.1, hsig := hpins.2.1, hp := hpins.2.2.1
      hMinv := fun t ht ↦ (hpins.2.2.2 t (hIeq ▸ ht)).1
      haI := fun t ht ↦ (hpins.2.2.2 t (hIeq ▸ ht)).2.1
      hbI := fun t ht ↦ (hpins.2.2.2 t (hIeq ▸ ht)).2.2 }
  set C := LevelsOfLayerAux.dataOf CRc H
  have hleaf := LevelsOfLayerAux.leaves_of h52f CRc H
  have hcm := LevelsOfLayerAux.coeffMem_of h52f CRc H
  have hJ1 : 2 * J k m ≤ rStar k m + 1 := by unfold J rStar; omega
  have hJr : 2 * J k m + 1 ≤ rStar k m := by unfold J rStar; omega
  have h0 : Y 0 = (LevelsOfLayerAux.V0of P N1 k S m Sc,
      LevelsOfLayerAux.W0of P N1 k S m Sc) :=
    Prod.ext hlev.1 hlev.2.1
  have hY : ∀ n, n ≤ J k m → Y n = C.levels n :=
    LevelsOfLayerAux.levels_of h52f CRc H hJ1 h0 hlev.2.2
  have hNm : L.N = Sc.N := hpins.1.trans hSc.2.1.symm
  have hsm : L.sigma = Sc.sigma := hpins.2.1.trans hSc.2.2.1.symm
  have hpm : L.p = Sc.p := hpins.2.2.1.trans hSc.2.2.2.2.symm
  have hagree : Decomp.CoeffsAgree C.D C.S L (Decomp.fieldsOf L) :=
    Decomp.coeffsAgree_fieldsOf hNm hsm hpm H.hone Sc.N_pos.ne'
      Sc.sigma_pos.ne'
  have hreg : Decomp.CoeffsRegular C.D L := ⟨H.hkinv, H.hkap, hd7⟩
  have hgood := GoodFunctions.niceFamily_trunc ⟨hd, hlev, hregY⟩
  have hFR := LevelBoundsGlue.familyRegular_trunc C hleaf.1 hleaf.2.1 hleaf.2.2 hY hJr hgood
  have hte := LevelBoundsGlue.trunc_eq C hY
  have hK : C.K = CascadeCoeffs.ofLeaf U LCl := rfl
  refine LevelBoundsGlue.glue_good C hleaf.1 hleaf.2.1 hleaf.2.2 L
    (GoodFunctions.coeffsOK_of_setting ⟨hd, hlev, hregY⟩) _ (pfrak W Cb) (levelGain P N1 m) Sc.Ystar
    (J k m) (rStar k m) (k m) Y hgood (LevelBoundsGlue.delta_eq hSc) rfl rfl hJr
    (by rw [hNm, hsm]; rfl) (by rw [hK]; exact TableTranslation.table_agree _)
    (LevelsOfLayerAux.kap_of_nonneg CRc H) hcm.fl_kinv (fun r ↦ ?_)
    (fun X ↦ Decomp.Psi_eq hagree X) hY ?_ ?_ ?_
  · rw [TableTranslation.pfrak_eq]; rfl
  · intro n _; rw [← hte]; exact LevelSourcesAux.Stheta_eqOn hagree hreg.1 hFR n
  · intro n hn; rw [← hte]
    exact LevelSourcesAux.Stomega_eqOn hagree hreg.1 (fun k ↦ (hreg.2.2 k).1)
      (fun k l ↦ (hreg.2.2 k).2.2.2 l) hFR hn
  · intro q; rw [← hte]; exact Decomp.calZ_eq hagree _ q

end AffineCore.Cascade
