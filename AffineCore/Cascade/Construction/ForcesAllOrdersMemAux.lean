/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Construction.LevelSourcesAux
import AffineCore.Cascade.Construction.Prop57iSupportAux

public import AffineCore.Cascade.Statement.Main
public import AffineCore.Cascade.Construction.LevelDataAllOrders
import AffineCore.Cascade.Construction.AllOrderHypsOfAux
import AffineCore.Cascade.Construction.LayerHypsOfAux
import AffineCore.Cascade.Construction.HypFacets
import AffineCore.Cascade.Construction.Prop57iUniformGlueAux

/-!
# The sources lie in a bounded class at every order

`sources_mem_allOrders` shows that under the cascade lemma hypotheses the temperature and vorticity
sources of every level `n ≥ 1` of the truncated family lie in the class `YMem` with unit weight at
every order `kk`, with some amplitude. The proof builds level data of a high enough order with
`allOrders_datum''` and moves the leaf bounds back to the layer frame. This feeds the force
regularity part of the cascade lemma.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.Construction.Cascade.ForcesAllOrdersMemAux

open AffineCore AffineCore.Cascade AffineCore.Framework.Cascade AffineCore.CascadeClasses
open AffineCore.Construction.Cascade.LevelsOfLayerAux


open AffineCore.Construction.Cascade.Decomp
open AffineCore.Construction.Cascade.LevelDataAllOrders

/-- A class bound for the unit weight scales is a class bound with weight 1 in the original frame.
-/
private theorem fa_ymem_frame (S : Scales) {A : ℝ} {n : ℕ} {φ : P3 → ℝ}
    (h : YMem (ldoUnitWt S).toFrame (ldoUnitWt S).wt A n φ) :
    YMem S.toFrame (fun _ ↦ 1) A n φ :=
  ⟨⟨h.smooth, h.periodic, h.bound⟩, h.suppA, h.vanish⟩

/-- The regularity `Good` of Lemma 5.5 passes to the unit weight frame. -/
private theorem fa_good_frame (Sc : CascadeClasses.Scales) {φ : P3 → ℝ}
    (h : GoodFunctions.Good Sc.toFrame φ) : GoodFunctions.Good (ldoUnitWt Sc).toFrame φ :=
  ⟨h.smooth, h.periodic, h.early⟩

/-- The coefficient regularity `CoeffsOK` of Lemma 5.5 passes to the unit weight frame. -/
private theorem fa_coeffsOK_frame (Sc : CascadeClasses.Scales) {L : LayerCoeffs}
    (h : GoodFunctions.CoeffsOK Sc.toFrame L) : GoodFunctions.CoeffsOK (ldoUnitWt
        Sc).toFrame L :=
  h

/-- For level data with unit weight whose levels are `Y` up to `J`, with `2J + 1 ≤ rstar` and the
three leaves, the statement sources of each level `n ≥ 1` with `kk + 2n + 1 ≤ rstar` lie in the
class `YMem` at order `kk` with some amplitude. -/
private theorem fa_sources_core (C : LevelData) (Sc : CascadeClasses.Scales)
    (hS : C.S = ldoUnitWt Sc) (hZ : C.LeafZ) (hθ : C.LeafTheta) (hω : C.LeafOmega) (L : LayerCoeffs)
    (hSθ : C.Stheta = Construction.Cascade.Stheta C.S (fieldsOf L))
    (hSω : C.Stomega = Construction.Cascade.Stomega C.S (fieldsOf L))
    {J : ℕ} {Y : ℕ → LevelPair} (hY : ∀ n, n ≤ J → Y n = C.levels n) (hJr : 2 * J + 1 ≤ C.rstar)
    (hagree : CoeffsAgree C.S.toFrame C.S L (fieldsOf L)) (hreg : CoeffsRegular C.S.toFrame L)
    (hL : GoodFunctions.CoeffsOK C.S.toFrame L)
    (hgood : ∀ j, GoodFunctions.Good C.S.toFrame (lvV (truncLv Y (J + 1)) j) ∧
      GoodFunctions.Good C.S.toFrame (lvW (truncLv Y (J + 1)) j))
    {n kk : ℕ} (hn : 1 ≤ n) (hkk : kk + 2 * n + 1 ≤ C.rstar) :
    (∃ A : ℝ, 0 ≤ A ∧ CascadeClasses.YMem Sc.toFrame (fun _ ↦ 1) A kk
        (AffineCore.Cascade.Stheta L (truncLv Y (J + 1)) n)) ∧
      ∃ A : ℝ, 0 ≤ A ∧ CascadeClasses.YMem Sc.toFrame (fun _ ↦ 1) A kk
        (AffineCore.Cascade.Stomega L (truncLv Y (J + 1)) n) := by
  have hFR := LevelBoundsGlue.familyRegular_trunc C hZ hθ hω hY hJr hgood
  have hoff := LevelBoundsGlue.offTube_levels C hZ hθ hω hY hJr
  have hte := LevelBoundsGlue.trunc_eq C hY
  have gS := GoodFunctions.Good.Stheta hL hgood n
  have gO := GoodFunctions.Good.Stomega hL hgood n
  have h1 : YMem C.S.toFrame C.S.wt
      (C.K.sfrak n kk * C.S.Ystar * C.S.delta ^ n * (C.S.piL ^ 2)⁻¹) kk
      (AffineCore.Cascade.Stheta L (truncLv Y (J + 1)) n) := by
    refine LevelBoundsGlue.yMem_transfer
      (C.remainder_theta_mem hZ hθ hω C.levels_isCascade (J + 1) n kk hn hkk) ?_ gS.periodic
      (SourcesOffTube.OffTube.Stheta L hoff n) gS.early
    rw [← hte, hSθ]
    exact LevelSourcesAux.Stheta_eqOn hagree hreg.1 hFR n
  have h2 : YMem C.S.toFrame C.S.wt
      (C.K.sfrak n kk * C.S.Ystar * C.S.delta ^ n * (C.S.piL ^ 2)⁻¹) kk
      (AffineCore.Cascade.Stomega L (truncLv Y (J + 1)) n) := by
    refine LevelBoundsGlue.yMem_transfer
      (C.remainder_omega_mem hZ hθ hω C.levels_isCascade (J + 1) n kk hn hkk) ?_ gO.periodic
      (SourcesOffTube.OffTube.Stomega L hoff n) gO.early
    rw [← hte, hSω]
    exact LevelSourcesAux.Stomega_eqOn hagree hreg.1 (fun k ↦ (hreg.2.2 k).1)
      (fun k l ↦ (hreg.2.2 k).2.2.2 l) hFR hn
  have hA : 0 ≤ C.K.sfrak n kk * C.S.Ystar * C.S.delta ^ n * (C.S.piL ^ 2)⁻¹ :=
    h1.amp_nonneg C.S.toFrame.weight_wt
  revert h1 h2 hA
  rw [hS]
  intro h1 h2 hA
  exact ⟨⟨_, hA, (fa_ymem_frame Sc h1)⟩, ⟨_, hA, (fa_ymem_frame Sc
      h2)⟩⟩

/-- Under the cascade lemma hypotheses for valid windows, the statement sources of every level
`n ≥ 1` of the truncated level family lie in the class `YMem` with weight 1 at every order `kk`,
with some nonnegative amplitude. -/
theorem sources_mem_allOrders (h52f : ClassAlgebraStatement) :
    ∀ (W : LemmaSWindows) (Lc : CascadeLetters) (P : DesignParams) (B : ProfileBounds) (ε N1 : ℝ)
      (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (Cb Cprime cj CRc : ℕ → ℝ) (K : ℝ)
      (Θb Ψb : ℝ → R2 → ℝ) (LC : LevelTableCoeffs) (rfrak : ℕ → ℝ) (L : LayerCoeffs)
      (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ) (Sc : CascadeClasses.Scales) (Y : ℕ → LevelPair), W.Valid →
      CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc Y →
      ∀ kk n : ℕ, 1 ≤ n →
        (∃ A : ℝ, 0 ≤ A ∧ CascadeClasses.YMem Sc.toFrame (fun _ ↦ 1) A kk
            (AffineCore.Cascade.Stheta L (truncLv Y (J k m + 1)) n)) ∧
          ∃ A : ℝ, 0 ≤ A ∧ CascadeClasses.YMem Sc.toFrame (fun _ ↦ 1) A kk
            (AffineCore.Cascade.Stomega L (truncLv Y (J k m + 1)) n) := by
  intro W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc Y hW h kk n hn
  have hbase := h.1.base
  obtain ⟨-, -, hSc, hpins, hYst, hLS⟩ := h
  have H := LayerHypsOfAux.layerHyps_of hW hbase hSc hpins hYst hLS
  obtain ⟨C, hS, hR, hY, -, -, hSθ, hSω, -, hl, -, -, -, -⟩ :=
    allOrders_datum'' h52f CRc H (AllOrderHypsOfAux.allOrderHyps_of hW hbase)
      (LayerHypsOfAux.levelEqs_h0 hLS) (LayerHypsOfAux.levelEqs_hsol hLS)
      (kk + 2 * n + 2 * J k m + 1) (by omega)
  obtain ⟨-, -, -, -, -, -, hScN, hScσ, -⟩ := LayerHypsOfAux.scales_split hSc
  have hN : L.N = C.S.N := by rw [hS]; exact H.hN.trans hScN.symm
  have hσ : L.sigma = C.S.sigma := by rw [hS]; exact H.hsig.trans hScσ.symm
  have hp : L.p = C.S.p := by rw [hS]; exact H.hp.trans hSc.2.2.2.2.symm
  have hN0 : C.S.N ≠ 0 := C.S.N_pos.ne'
  have hs0 : C.S.sigma ≠ 0 := C.S.sigma_pos.ne'
  have hone : ∀ t ∈ C.S.toFrame.cdom, L.kap t * L.kinv t = 1 := by rw [hS]; exact H.hone
  have hagree : CoeffsAgree C.S.toFrame C.S L (fieldsOf L) := coeffsAgree_fieldsOf hN hσ hp hone
      hN0 hs0
  have hreg : CoeffsRegular C.S.toFrame L := by
    rw [hS]; exact ⟨H.hkinv, H.hkap, fun j ↦ ⟨H.hcp j, H.hGt j, H.he1 j, fun l ↦ H.hCm j l⟩⟩
  have hL : GoodFunctions.CoeffsOK C.S.toFrame L := by
    rw [hS]; exact fa_coeffsOK_frame Sc (GoodFunctions.coeffsOK_of_setting hLS)
  have hgood : ∀ j, GoodFunctions.Good C.S.toFrame (lvV (truncLv Y (J k m + 1)) j) ∧
      GoodFunctions.Good C.S.toFrame (lvW (truncLv Y (J k m + 1)) j) := by
    rw [hS]
    exact fun j ↦ ⟨fa_good_frame Sc (GoodFunctions.niceFamily_trunc hLS j).1,
      fa_good_frame Sc (GoodFunctions.niceFamily_trunc hLS j).2⟩
  exact fa_sources_core C Sc hS hl.1 hl.2.1 hl.2.2 L hSθ hSω hY (by rw [hR]; omega) hagree hreg hL
    hgood hn (by rw [hR]; omega)

end AffineCore.Construction.Cascade.ForcesAllOrdersMemAux
