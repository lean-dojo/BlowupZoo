/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Construction.CascIOwnedGlueAux
import AffineCore.Cascade.Construction.CascIOwnedVanishAux
import AffineCore.Cascade.Construction.CascIOwnedInteriorAux
public import AffineCore.Cascade.Construction.CascIOwnedFlatPointAux

/-!
# The owned-force part of the cascade lemma

`casc_i_own_r_root` proves `cascadeLemma_i_owned_closed`. A point `(t, x)` is either where the layer
is absent (before planting or outside the core ball), inside the core after planting, or on the edge
(`casc_i_own_r_split`). Where the layer is absent both sides vanish (`casc_i_own_r_absent`), inside
the core Proposition 2.7 applies (`casc_i_own_r_interior`), and on the edge the levels are flat
(`CascIOwnedFlatPointAux`).
-/

public section

noncomputable section
open Set Filter Topology Laplacian
open scoped ContDiff

namespace AffineCore.Construction.Cascade.CascIOwnedRootAux

open BoussinesqBlowup AffineCore.Cascade AffineCore.TwoScale AffineCore.Planar
open AffineCore.Construction.Cascade.CascIOwnedGlueAux
open AffineCore.Construction.Cascade.CascIOwnedVanishAux
open AffineCore.Construction.Cascade.CascIOwnedInteriorAux
open AffineCore.Construction.Cascade.CascIOwnedFlatPointAux

/-- Before planting or outside the ball of radius `K ℓ`, the layer forces and the owned residuals
both vanish, given the vanishing of the summed levels and bounded flow maps. -/
private theorem casc_i_own_r_absent (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (m : ℕ) (Θb Ψb : ℝ → R2 → ℝ) (L : LayerCoeffs) (Y : ℕ → LevelPair) {K : ℝ}
    (hearlyV : ∀ z : ℝ × ℝ × R2, z.1 ≤ S.tIn m → Fields.sumUpTo (J k m) (lvV Y) z = 0)
    (hearlyΨ : ∀ z : ℝ × ℝ × R2, z.1 ≤ S.tIn m → Fields.sumUpTo (J k m) (PsiLv L Y) z = 0)
    (houtV : ∀ z : ℝ × ℝ × R2, ell P N1 m < ‖z.2.2‖ → Fields.sumUpTo (J k m) (lvV Y) z = 0)
    (houtΨ : ∀ z : ℝ × ℝ × R2, ell P N1 m < ‖z.2.2‖ → Fields.sumUpTo (J k m) (PsiLv L Y) z = 0)
    (hframe : ∀ τ ∈ S.Iwin m, S.M m τ ∘L S.Minv m τ = 1 ∧ ‖S.M m τ‖ ≤ K)
    {t : ℝ} (ht : t ∈ Ico 0 S.Tstar) {x : R2} (hb : t < S.tIn m ∨ K * ell P N1 m < ‖x‖) :
    layerFTheta P N1 k S m L Y t x
        = ownedTheta Θb Ψb (layerTheta P N1 k S m Y) (layerPsi P N1 k S m L Y) t x ∧
      layerE P N1 k S m L Y t x
        = ownedOmega Θb Ψb (layerTheta P N1 k S m Y) (layerPsi P N1 k S m L Y) t x := by
  obtain ⟨U, hU, hmem, hθ0, hψ0⟩ : ∃ U : Set (ℝ × R2), IsOpen U ∧ (t, x) ∈ U ∧
      (∀ q ∈ U, layerTheta P N1 k S m Y q.1 q.2 = 0) ∧
      (∀ q ∈ U, layerPsi P N1 k S m L Y q.1 q.2 = 0) := by
    rcases hb with hb | hb
    · exact ⟨{q | q.1 < S.tIn m}, casc_i_own_g_isOpen_early _, hb,
        casc_i_own_g_lift_zero_early hearlyV, casc_i_own_g_lift_zero_early hearlyΨ⟩
    · exact ⟨{q | q.1 < S.Tstar ∧ K * ell P N1 m < ‖q.2‖}, casc_i_own_g_isOpen_outer _ _,
        ⟨ht.2, hb⟩, casc_i_own_g_lift_zero_outer hearlyV houtV hframe,
        casc_i_own_g_lift_zero_outer hearlyΨ houtΨ hframe⟩
  obtain ⟨hθt, hθx, -⟩ := casc_i_own_g_sections_of_open hU hmem hθ0
  obtain ⟨-, hψx, hψ⟩ := casc_i_own_g_sections_of_open hU hmem hψ0
  have r1 := casc_i_own_ownedTheta_eq_zero_of_eventually Θb Ψb (layerTheta P N1 k S m Y)
    (layerPsi P N1 k S m L Y) t x hθt hθx hψx
  have r2 := casc_i_own_ownedOmega_eq_zero_of_eventually Θb Ψb (layerTheta P N1 k S m Y)
    (layerPsi P N1 k S m L Y) t x ht.1 hθx hψ
  set z : ℝ × ℝ × R2 := (t, N P N1 m * inner ℝ (S.zeta m t) x, S.Minv m t x)
  obtain ⟨U3, hU3, hmem3, hV0, hΨ0⟩ : ∃ U3 : Set (ℝ × ℝ × R2), IsOpen U3 ∧ z ∈ U3 ∧
      (∀ q ∈ U3, Fields.sumUpTo (J k m) (lvV Y) q = 0) ∧
      (∀ q ∈ U3, Fields.sumUpTo (J k m) (PsiLv L Y) q = 0) := by
    rcases lt_or_ge t (S.tIn m) with h1 | h1
    · exact ⟨{q | q.1 < S.tIn m}, casc_i_own_g_isOpen_early3 _, h1,
        fun q hq ↦ hearlyV q (le_of_lt hq), fun q hq ↦ hearlyΨ q (le_of_lt hq)⟩
    · have hb' : K * ell P N1 m < ‖x‖ := hb.resolve_left (not_lt.2 h1)
      obtain ⟨hinv, hM⟩ := hframe t ⟨h1, ht.2⟩
      exact ⟨{q | ell P N1 m < ‖q.2.2‖}, casc_i_own_g_isOpen_outer3 _,
        casc_i_own_g_lt_norm_Minv hinv hM hb',
        fun q hq ↦ houtV q hq, fun q hq ↦ houtΨ q hq⟩
  have hfV := casc_i_own_g_fderiv_eq_zero_on hU3 hV0 hmem3
  have hfΨ := casc_i_own_g_fderiv_eq_zero_on hU3 hΨ0 hmem3
  have l1 := casc_i_own_Etheta_eq_zero (N P N1 m) (S.M m) (S.Minv m) (S.p m) (S.Gbelow P N1 k m)
    _ _ z hfV hfΨ
  have l2 := casc_i_own_Eomega_eq_zero (N P N1 m) (S.Minv m) (S.p m) _ _ z hfV hfΨ
    (casc_i_own_g_fderiv_eq_zero_on hU3
      (casc_i_own_g_DeltaNMAt_eq_zero_on hU3 hΨ0 (N P N1 m) (S.Minv m) (S.p m)) hmem3)
  refine ⟨?_, ?_⟩
  · rw [casc_i_own_g_layerFTheta_eq, casc_i_own_g_natural_apply, r1]; exact l1
  · rw [casc_i_own_g_layerE_eq, casc_i_own_g_natural_apply, r2]; exact l2

/-- Inside the core after planting the layer forces are the owned residuals, by Proposition 2.7. -/
private theorem casc_i_own_r_interior (h27θ : OwnedThetaNaturalStatement)
    (h27ω : OwnedOmegaNaturalStatement)
    {W : LemmaSWindows} {Lc : CascadeLetters} {B : ProfileBounds} {ε : ℝ}
    (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (Θb Ψb : ℝ → R2 → ℝ) (L : LayerCoeffs) (Y : ℕ → LevelPair) {K : ℝ}
    (htin : 0 < S.tIn m) (h2 : FrameRelations P N1 k S m) (h8 : CascadeHypH8 W Lc P B ε N1 k S m)
    (haff : CascadeHypH6Affine P N1 k S m K Θb Ψb)
    (hVs : ContDiffOn ℝ ∞ (Fields.sumUpTo (J k m) (lvV Y))
      {z : ℝ × ℝ × R2 | 0 < z.1 ∧ z.1 < S.Tstar})
    (hΨs : ContDiffOn ℝ ∞ (Fields.sumUpTo (J k m) (PsiLv L Y))
      {z : ℝ × ℝ × R2 | 0 < z.1 ∧ z.1 < S.Tstar})
    {t : ℝ} (ht : t ∈ Ioo (S.tIn m) S.Tstar) {x : R2} (hx : ‖x‖ < K * ell P N1 m) :
    layerFTheta P N1 k S m L Y t x
        = ownedTheta Θb Ψb (layerTheta P N1 k S m Y) (layerPsi P N1 k S m L Y) t x ∧
      layerE P N1 k S m L Y t x
        = ownedOmega Θb Ψb (layerTheta P N1 k S m Y) (layerPsi P N1 k S m L Y) t x := by
  obtain ⟨e1, e2⟩ := casc_i_own_i_main h27θ h27ω htin h2 h8 haff hVs hΨs ht hx
  exact casc_i_own_g_interior P N1 k S m Θb Ψb L Y h2 ht e1 e2

/-- Every `(t, r)` is outside, inside or on the edge of the region `t ≥ tin`, `r ≤ K ℓ`. -/
private theorem casc_i_own_r_split {tin Kl t r : ℝ} :
    (t < tin ∨ Kl < r) ∨ (tin < t ∧ r < Kl) ∨ ((t = tin ∧ r ≤ Kl) ∨ (tin < t ∧ r = Kl)) := by grind

/-- Under the cascade lemma hypotheses the pointwise identities hold at points away from the edge.
-/
private theorem casc_i_own_r_pointwise (h27θ : OwnedThetaNaturalStatement)
    (h27ω : OwnedOmegaNaturalStatement)
    {W : LemmaSWindows} {Lc : CascadeLetters} {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ}
    {Θb Ψb : ℝ → R2 → ℝ} {LC : LevelTableCoeffs} {rfrak : ℕ → ℝ} {L : LayerCoeffs}
    {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ} {Sc : CascadeClasses.Scales} {Y : ℕ → LevelPair}
    (hhyp :
      CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc Y)
    (h57m : LevelBounds Sc.toFrame L (levelGain P N1 m) Sc.Ystar (J k m) (rStar k m)
      (k m) LC (pfrak W Cb) (truncLv Y (J k m + 1)))
    (hflat : ∀ (t : ℝ), t ∈ Ico 0 S.Tstar → ∀ (x : R2),
      (t = S.tIn m ∧ ‖x‖ ≤ K * ell P N1 m) ∨ (S.tIn m < t ∧ ‖x‖ = K * ell P N1 m) →
      layerFTheta P N1 k S m L Y t x
          = ownedTheta Θb Ψb (layerTheta P N1 k S m Y) (layerPsi P N1 k S m L Y) t x ∧
        layerE P N1 k S m L Y t x
          = ownedOmega Θb Ψb (layerTheta P N1 k S m Y) (layerPsi P N1 k S m L Y) t x) :
    ∀ t ∈ Ico 0 S.Tstar, ∀ x : R2,
      layerFTheta P N1 k S m L Y t x
          = ownedTheta Θb Ψb (layerTheta P N1 k S m Y) (layerPsi P N1 k S m L Y) t x ∧
        layerE P N1 k S m L Y t x
          = ownedOmega Θb Ψb (layerTheta P N1 k S m Y) (layerPsi P N1 k S m L Y) t x := by
  obtain ⟨_, -, haff, -, -, -, -, ⟨ht0, htin, hTs, hell⟩, ⟨htin0, -⟩, h2, h8, hfr⟩ :=
    casc_i_own_g_data hhyp
  obtain ⟨⟨hVs, hΨs⟩, hearly, hout⟩ := casc_i_own_g_sum_facts h57m (casc_i_own_g_budget k m)
  have hslab : Sc.toFrame.slab = {z : ℝ × ℝ × R2 | 0 < z.1 ∧ z.1 < S.Tstar} := by
    ext z; simp only [CascadeClasses.Frame.slab, ht0, hTs, Set.mem_ofPred_eq]
  rw [hslab] at hVs hΨs
  rw [htin] at hearly
  rw [hell] at hout
  have hframe : ∀ τ ∈ S.Iwin m, S.M m τ ∘L S.Minv m τ = 1 ∧ ‖S.M m τ‖ ≤ K :=
    fun τ hτ ↦ ⟨(h2 τ hτ).1.2, (hfr.2.2.1 τ hτ).1⟩
  intro t ht x
  rcases casc_i_own_r_split (tin := S.tIn m) (Kl := K * ell P N1 m) (t := t) (r := ‖x‖) with
    hb | ha | hc
  · exact casc_i_own_r_absent P N1 k S m Θb Ψb L Y (fun z hz ↦ (hearly z hz).1)
      (fun z hz ↦ (hearly z hz).2) (fun z hz ↦ (hout z hz).1) (fun z hz ↦ (hout z hz).2)
      hframe ht hb
  · exact casc_i_own_r_interior h27θ h27ω P N1 k S m Θb Ψb L Y htin0 h2 h8 haff hVs hΨs
      ⟨ha.1, ht.2⟩ ha.2
  · exact hflat t ht x hc

/-- Under the cascade lemma hypotheses the pointwise identities hold at every point of
`[0, T*) × ℝ²`. -/
private theorem casc_i_own_r_all (h27θ : OwnedThetaNaturalStatement)
    (h27ω : OwnedOmegaNaturalStatement) (hI3 : LaplacianLiftStatement)
    {W : LemmaSWindows} {Lc : CascadeLetters} {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ}
    {Θb Ψb : ℝ → R2 → ℝ} {LC : LevelTableCoeffs} {rfrak : ℕ → ℝ} {L : LayerCoeffs}
    {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ} {Sc : CascadeClasses.Scales} {Y : ℕ → LevelPair}
    (hhyp :
      CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc Y)
    (h57m : LevelBounds Sc.toFrame L (levelGain P N1 m) Sc.Ystar (J k m) (rStar k m)
      (k m) LC (pfrak W Cb) (truncLv Y (J k m + 1))) :
    ∀ t ∈ Ico 0 S.Tstar, ∀ x : R2,
      layerFTheta P N1 k S m L Y t x
          = ownedTheta Θb Ψb (layerTheta P N1 k S m Y) (layerPsi P N1 k S m L Y) t x ∧
        layerE P N1 k S m L Y t x
          = ownedOmega Θb Ψb (layerTheta P N1 k S m Y) (layerPsi P N1 k S m L Y) t x := by
  obtain ⟨hbase, -, haff, -, hpins, -, hset, ⟨ht0, htin, hTs, hell⟩, -⟩ := casc_i_own_g_data hhyp
  obtain ⟨⟨hVs, hΨs⟩, hearly, hout⟩ := casc_i_own_g_sum_facts h57m (casc_i_own_g_budget k m)
  have hslab : Sc.toFrame.slab = {z : ℝ × ℝ × R2 | 0 < z.1 ∧ z.1 < S.Tstar} := by
    ext z; simp only [CascadeClasses.Frame.slab, ht0, hTs, Set.mem_ofPred_eq]
  rw [hslab] at hVs hΨs
  rw [htin] at hearly
  rw [hell] at hout
  exact casc_i_own_r_pointwise h27θ h27ω hhyp h57m (fun t ht x hc ↦
    casc_i_own_c_layer_closed hI3 hbase haff hset hpins ht0 htin hTs hVs hΨs hearly hout ht hc)

/-- The owned-force part of the cascade lemma, from Proposition 5.7 (i), Proposition 2.7 and Lemma
2.3 (I3). -/
theorem casc_i_own_r_root (h57 : LevelBoundsStatement) (h27θ : OwnedThetaNaturalStatement)
    (h27ω : OwnedOmegaNaturalStatement) (hI3 : LaplacianLiftStatement) :
      cascadeLemma_i_owned_closed :=
  casc_i_own_g_rootOf h57
    (fun _ _ _ _ P _ _ N1 k S m _ _ _ _ Θb Ψb _ _ L _ _ _ _ Y _ _ hhyp h57m ↦
    casc_i_own_r_all (P := P) (N1 := N1) (k := k) (S := S) (m := m) (Θb := Θb) (Ψb := Ψb)
      (L := L) (Y := Y) h27θ h27ω hI3 hhyp h57m)

end AffineCore.Construction.Cascade.CascIOwnedRootAux
