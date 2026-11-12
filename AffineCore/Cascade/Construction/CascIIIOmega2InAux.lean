/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Main
public import AffineCore.Cascade.Construction.LayerHypsOfAux
import AffineCore.Cascade.Construction.HypFacets

/-!
# Inputs of the level two mean

The constants `casc_iii_o2in_APsi` and `casc_iii_o2in_Acp` bound the stream function of level zero
and the mixed coefficients `cp` of a layer, and `casc_iii_o2in_inputs` proves these bounds under the
cascade lemma hypotheses, together with the zero `s` mean of the level temperatures, as inputs of
`CascIIIOmega2Aux.casc_iii_o2_of`.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.Construction.Cascade
namespace casc_iii_o2in_aux

open AffineCore.Framework.Cascade AffineCore.CascadeClasses

/-- The class amplitude constant of the stream function of level zero at order `kk + 3`, built from
the bound on `kinv`, the profile norms and the running maxima of the letters. -/
def casc_iii_o2in_APsi (W : LemmaSWindows) (B : ProfileBounds) (Cb Cprime : ℕ → ℝ) (kk : ℕ) : ℝ :=
  π / 2 * 2 ^ (kk + 3)
    * AffineCore.Cascade.kapRec (W.zetaLo ^ 2)⁻¹ (W.zetaHi ^ 2)
      (AffineCore.Cascade.Cbar Cb) (kk + 3)
    * (2 ^ (kk + 3) * B.etaN (kk + 3) * AffineCore.Cascade.Cbar Cprime (kk + 3) * B.FN (kk + 3)
      * B.fN (kk + 3))

/-- The time class amplitude constant of the mixed coefficients at order `kk + 3`. -/
def casc_iii_o2in_Acp (Cb : ℕ → ℝ) (kk : ℕ) : ℝ := AffineCore.Cascade.Cbar Cb (kk + 3)

/-- `casc_iii_o2in_Acp` is nonnegative. -/
theorem casc_iii_o2in_Acp_nonneg (Cb : ℕ → ℝ) (kk : ℕ) : 0 ≤ casc_iii_o2in_Acp Cb kk :=
  zero_le_one.trans (AffineCore.Cascade.one_le_Cbar Cb _)

/-- `casc_iii_o2in_APsi` is nonnegative when the profile bounds hold. -/
private theorem casc_iii_o2in_APsi_nonneg (W : LemmaSWindows) {P : DesignParams} {B : ProfileBounds}
    (hB : B.Holds P) (Cb Cprime : ℕ → ℝ) (kk : ℕ) : 0 ≤ casc_iii_o2in_APsi W B Cb Cprime kk := by
  have hk := LevelDataOfAux.ldo_kapRec_nonneg (inv_nonneg.2 (sq_nonneg W.zetaLo))
    (sq_nonneg W.zetaHi) (fun b ↦ zero_le_one.trans (AffineCore.Cascade.one_le_Cbar Cb b)) (kk + 3)
  have h1 := (UniversalOfAux.profOf P B hB).eta_nonneg (kk + 3)
  have h2 := (UniversalOfAux.profOf P B hB).F_nonneg (kk + 3)
  have h3 := (UniversalOfAux.profOf P B hB).f_nonneg (kk + 3)
  have h4 := zero_le_one.trans (AffineCore.Cascade.one_le_Cbar Cprime (kk + 3))
  unfold casc_iii_o2in_APsi
  change 0 ≤ B.etaN (kk + 3) at h1
  change 0 ≤ B.FN (kk + 3) at h2
  change 0 ≤ B.fN (kk + 3) at h3
  positivity

/-- `casc_iii_o2in_APsi` written with the level data constants of the layer. -/
private theorem casc_iii_o2in_APsi_eq {W : LemmaSWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj : ℕ → ℝ}
    {Sc : AffineCore.CascadeClasses.Scales} {L : AffineCore.Cascade.LayerCoeffs} {Minv : ℝ → Mat2}
    {ah bh : ℝ → ℝ} (CRc : ℕ → ℝ)
    (H : LevelsOfLayerAux.LayerHyps W P B ε N1 k S m Cb Cprime cj Sc L Minv ah bh) (kk : ℕ) :
    casc_iii_o2in_APsi W B Cb Cprime kk = π / 2 * 2 ^ (kk + 3)
      * LevelsOfLayerAux.kapOf CRc H (kk + 3) * (LevelsOfLayerAux.U_of CRc H).Eseq (kk + 3) :=
  rfl

/-- The cascade lemma hypotheses give the base hypotheses with the master thresholds, the layer
scales, the pins, `Ystar ≤ thetaStar` and the level setting of layer `m`. -/
theorem casc_iii_o2in_hyp_split {W : LemmaSWindows} {Lc : AffineCore.Cascade.CascadeLetters}
    {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Θb Ψb : ℝ → R2 → ℝ}
    {LC : AffineCore.Cascade.LevelTableCoeffs} {rfrak : ℕ → ℝ} {L : AffineCore.Cascade.LayerCoeffs}
    {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ} {Sc : AffineCore.CascadeClasses.Scales}
    {Y : ℕ → AffineCore.Cascade.LevelPair}
    (h : AffineCore.Cascade.CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak
      L Minv ah bh Sc Y) :
    AffineCore.Cascade.CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K
        (AffineCore.Cascade.masterK Lc.cK CRc (AffineCore.Cascade.Cbar Cb) rfrak LC)
      ∧ AffineCore.Cascade.IsLayerScales P N1 S m Sc
      ∧ AffineCore.Cascade.LayerPins P N1 k S m L Minv ah bh
      ∧ Sc.Ystar ≤ thetaStar P N1 W.CTheta m
      ∧ AffineCore.Cascade.LevelSetting Sc.toFrame L (S.M m) Minv (S.zeta m) (S.Gbelow P N1 k m)
          (S.ramp P N1 k m) (S.Theta m) (S.OmegaHat P N1 m)
          (fun t ↦ S.ramp P N1 k m t * S.Theta m t)
          (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) P.F P.fBump ah bh (AffineCore.J k m)
          Y :=
  ⟨h.1.base, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- Under the cascade lemma hypotheses, the stream function of level zero lies in `YMem` at order
`kk + 3` with amplitude `APsi Ystar (N σ)⁻¹`, the coefficients `cp` lie in the time class with
amplitude `Acp piL`, and the level temperatures `1 ≤ n ≤ J` have zero `s` mean. -/
theorem casc_iii_o2in_inputs (h52f : AffineCore.Cascade.ClassAlgebraStatement) {W : LemmaSWindows}
    {Lc : AffineCore.Cascade.CascadeLetters} {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ}
    {Θb Ψb : ℝ → R2 → ℝ} {LC : AffineCore.Cascade.LevelTableCoeffs} {rfrak : ℕ → ℝ}
    {L : AffineCore.Cascade.LayerCoeffs} {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ}
    {Sc : AffineCore.CascadeClasses.Scales} {Y : ℕ → AffineCore.Cascade.LevelPair} (hW : W.Valid)
    (h : AffineCore.Cascade.CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak
      L Minv ah bh Sc Y) (kk : ℕ) (hkk : kk ≤ k m) :
    0 ≤ casc_iii_o2in_APsi W B Cb Cprime kk
      ∧ YMem Sc.toFrame (fun _ ↦ 1)
          (casc_iii_o2in_APsi W B Cb Cprime kk * (Sc.Ystar * (Sc.N * Sc.sigma)⁻¹)) (kk + 3)
          (AffineCore.Cascade.Psi L
            (AffineCore.Cascade.lvW (AffineCore.Cascade.truncLv Y (AffineCore.J k m + 1)) 0))
      ∧ (∀ j : Fin 2, TMem Sc.toFrame (fun _ ↦ 1)
          (casc_iii_o2in_Acp Cb kk * Sc.toFrame.piL) (kk + 3) (L.cp j))
      ∧ ∀ n : ℕ, 1 ≤ n → n ≤ AffineCore.J k m → ∀ z ∈ Sc.toFrame.slab,
          AffineCore.CascadeClasses.smean (AffineCore.Cascade.lvV Y n) z = 0 := by
  obtain ⟨hbase, hSc, hpins, hY, hLS⟩ := casc_iii_o2in_hyp_split h
  have H := LayerHypsOfAux.layerHyps_of hW hbase hSc hpins hY hLS
  have hm := LevelsOfLayerAux.coeffMem_of h52f CRc H
  have hr : kk + 3 ≤ (LevelsOfLayerAux.dataOf CRc H).rstar := by
    change kk + 3 ≤ AffineCore.Cascade.rStar k m
    unfold AffineCore.Cascade.rStar; omega
  obtain ⟨-, -, -, -, -, -, hScN, hScσ, -⟩ := LayerHypsOfAux.scales_split hSc
  have hN : L.N = Sc.N := H.hN.trans hScN.symm
  have hσ : L.sigma = Sc.sigma := H.hsig.trans hScσ.symm
  refine ⟨casc_iii_o2in_APsi_nonneg W H.hB Cb Cprime kk, ?_, fun j ↦ hm.fl_cp (kk + 3) hr j, ?_⟩
  · have h0 := LayerHypsOfAux.levelEqs_h0 hLS
    have eW : AffineCore.Cascade.lvW (AffineCore.Cascade.truncLv Y (AffineCore.J k m + 1)) 0
        = (LevelsOfLayerAux.dataOf CRc H).W0 := by
      change (AffineCore.Cascade.truncLv Y (AffineCore.J k m + 1) 0).2 = _
      rw [show AffineCore.Cascade.truncLv Y (AffineCore.J k m + 1) 0 = Y 0 from
        trunc_of_lt (Nat.succ_pos _), h0]
      rfl
    have eΨ : AffineCore.Cascade.Psi L
        (AffineCore.Cascade.lvW (AffineCore.Cascade.truncLv Y (AffineCore.J k m + 1)) 0)
        = (LevelsOfLayerAux.dataOf CRc H).Psi L.kinv (LevelsOfLayerAux.dataOf CRc H).W0 := by
      funext x
      simp only [AffineCore.Cascade.Psi, LevelGeom.Psi, eW, hN, hσ]
      rfl
    have hW0 := (LevelsOfLayerAux.dataOf CRc H).hW0 (kk + 3) (by
      change kk + 3 + 1 ≤ AffineCore.Cascade.rStar k m
      unfold AffineCore.Cascade.rStar; omega)
    have hΨ := ((LevelsOfLayerAux.dataOf CRc H).psi_mem (hm.fl_kinv (kk + 3) hr)
      (hm.fl_kap (kk + 3)) hW0).toYMem.toSharp
    rw [eΨ]
    refine hΨ.mono (fun _ _ ↦ zero_le_one) (le_of_eq ?_) le_rfl
    rw [casc_iii_o2in_APsi_eq CRc H kk]
    change π / 2 * 2 ^ (kk + 3) * LevelsOfLayerAux.kapOf CRc H (kk + 3)
        * ((LevelsOfLayerAux.U_of CRc H).Eseq (kk + 3) * Sc.Ystar) / (Sc.N * Sc.sigma) = _
    ring
  · intro n hn1 hn z hz
    have hJ : 2 * AffineCore.J k m ≤ AffineCore.Cascade.rStar k m + 1 := by
      unfold AffineCore.J AffineCore.Cascade.rStar; omega
    have hOK := LevelsOfLayerAux.levelOK_of h52f CRc H hJ (LayerHypsOfAux.levelEqs_h0 hLS)
      (LayerHypsOfAux.levelEqs_hsol hLS) n hn
    exact (hOK.memV 0 (by
      change 0 + 2 * n + 1 ≤ AffineCore.Cascade.rStar k m
      unfold AffineCore.J at hn; unfold AffineCore.Cascade.rStar; omega)).mean_zero z hz

end casc_iii_o2in_aux
end AffineCore.Construction.Cascade
