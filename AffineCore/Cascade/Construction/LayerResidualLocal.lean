/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Construction.OwnedOmegaLinear

import AffineCore.Cascade.Construction.CascIOwnedInteriorAux
import AffineCore.Cascade.Construction.ResidualLocality
public import AffineCore.Cascade.Construction.LayerResidualMean
import AffineCore.Cascade.Construction.HypFacets

/-!
# The vorticity residual of a layer near the core

On the ball where the background is affine (hypothesis `H6`), the vorticity residual `layerE` of the
layer, computed in natural coordinates, equals `Etil (Dbelow) θ ψ`, the residual
`∂_t Δψ + (D x + ∇⊥ψ) · ∇Δψ - ∂_0 θ` of the layer on the linear background velocity `D x`
(`layerE_eq_Etil_ball`). The conversion uses Proposition 2.7 for the temperature and the vorticity
(`OwnedThetaNaturalStatement`, `OwnedOmegaNaturalStatement`).
-/

public section

noncomputable section
open Real Set Filter Topology InnerProductSpace Laplacian
open scoped ContDiff

namespace AffineCore.Construction.Cascade.LayerResidualLocal

open BoussinesqBlowup AffineCore.Planar AffineCore.TwoScale AffineCore.Cascade
open AffineCore.CascadeClasses (dd dirA natural dperp Js brA)
open AffineCore.Construction.Cascade.OwnedOmegaLinear
    AffineCore.Construction.Cascade.LayerResidualMean
open AffineCore.Construction.Cascade.ResidualLocality

/-- The owned vorticity residual at `(t, x)` only depends on the layer near `(t, x)`. -/
private theorem ownedOmega_congr_layers {Θ Ψ θ₁ ψ₁ θ₂ ψ₂ : ℝ → R2 → ℝ} {t : ℝ} {x : R2}
    (hθ : ∀ᶠ q in 𝓝 ((t, x) : ℝ × R2), θ₁ q.1 q.2 = θ₂ q.1 q.2)
    (hψ : ∀ᶠ q in 𝓝 ((t, x) : ℝ × R2), ψ₁ q.1 q.2 = ψ₂ q.1 q.2) :
    ownedOmega Θ Ψ θ₁ ψ₁ t x = ownedOmega Θ Ψ θ₂ ψ₂ t x := by
  unfold ownedOmega
  rw [Romega_congr (Θ₁ := fun τ y ↦ Θ τ y + θ₁ τ y) (Θ₂ := fun τ y ↦ Θ τ y + θ₂ τ y)
    (Ψ₁ := fun τ y ↦ Ψ τ y + ψ₁ τ y) (Ψ₂ := fun τ y ↦ Ψ τ y + ψ₂ τ y)
    (hθ.mono (fun q hq ↦ by simp only [hq])) (hψ.mono (fun q hq ↦ by simp only [hq]))]

/-- Given Proposition 2.7, the vorticity residual `layerE` of layer `m` at a time of the window
equals `Etil (Dbelow) θ ψ` of the layer temperature and stream function, under the base cascade
hypotheses, the affine background `H6` and `C³` regularity of the summed levels. -/
theorem layerE_eq_Etil_ball (h27θ : OwnedThetaNaturalStatement) (h27ω : OwnedOmegaNaturalStatement)
    {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ}
    {Kmaster : ℕ → ℝ} {Θb Ψb : ℝ → R2 → ℝ} {L : LayerCoeffs} {Y : ℕ → LevelPair}
    (hbase : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster)
    (haff : CascadeHypH6Affine P N1 k S m K Θb Ψb)
    (hV : ContDiffOn ℝ 3 (Fields.sumUpTo (J k m) (lvV Y))
      {z : ℝ × ℝ × R2 | 0 < z.1 ∧ z.1 < S.Tstar})
    (hΨ : ContDiffOn ℝ 3 (Fields.sumUpTo (J k m) (PsiLv L Y))
      {z : ℝ × ℝ × R2 | 0 < z.1 ∧ z.1 < S.Tstar})
    {t : ℝ} (ht : t ∈ Ioo (S.tIn m) S.Tstar) {x : R2} (hx : ‖x‖ < K * ell P N1 m)
    (hψ2 : ∀ᶠ τ in 𝓝 t, ContDiffAt ℝ 2 (layerPsi P N1 k S m L Y τ) x)
    (hψ2x : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 (layerPsi P N1 k S m L Y t) y)
    (hds : DifferentiableAt ℝ (fun τ ↦ Δ (layerPsi P N1 k S m L Y τ) x) t)
    (hΔψ : DifferentiableAt ℝ (fun y ↦ Δ (layerPsi P N1 k S m L Y t) y) x)
    (hθd : DifferentiableAt ℝ (layerTheta P N1 k S m Y t) x) :
    layerE P N1 k S m L Y t x
      = Etil (S.Dbelow P N1 k m) (layerTheta P N1 k S m Y) (layerPsi P N1 k S m L Y) t x := by
  have ht' : t ∈ S.Iwin m := ⟨ht.1.le, ht.2⟩
  have hζ : S.zeta m t = covec (S.Minv m t) (S.p m) := hbase.zeta_eq ht'
  have e1 : layerE P N1 k S m L Y t x = Eomega (N P N1 m) (S.Minv m) (S.p m)
      (Fields.sumUpTo (J k m) (lvV Y)) (Fields.sumUpTo (J k m) (PsiLv L Y))
      (t, N P N1 m * inner ℝ (covec (S.Minv m t) (S.p m)) x, S.Minv m t x) := by
    simp only [layerE, CascadeClasses.natural, hζ]
  have e2 := (CascIOwnedInteriorAux.casc_i_own_i_E12 h27θ h27ω hbase.tIn_pos
    (fun τ hτ ↦ hbase.inv hτ) (fun τ hτ ↦ hbase.det hτ) (fun τ hτ ↦ hbase.tr_dbelow hτ)
    (fun τ hτ ↦ hbase.frame_ode hτ) hbase.smooth_frameMinv.1 hbase.gbelow_smooth_open
    hbase.dbelow_smooth_open haff hV hΨ ht hx).2
  have hnear : ∀ᶠ q in 𝓝 ((t, x) : ℝ × R2), q.1 ∈ S.Iwin m :=
    Filter.mem_of_superset ((isOpen_Ioo.preimage continuous_fst).mem_nhds (by exact ht))
      (fun q hq ↦ ⟨hq.1.le, hq.2⟩)
  have e3 : ownedOmega Θb Ψb
      (fun τ y ↦ natural (N P N1 m) (fun τ' ↦ covec (S.Minv m τ') (S.p m)) (S.Minv m)
        (Fields.sumUpTo (J k m) (lvV Y)) (τ, y))
      (fun τ y ↦ natural (N P N1 m) (fun τ' ↦ covec (S.Minv m τ') (S.p m)) (S.Minv m)
        (Fields.sumUpTo (J k m) (PsiLv L Y)) (τ, y)) t x
      = ownedOmega Θb Ψb (layerTheta P N1 k S m Y) (layerPsi P N1 k S m L Y) t x := by
    refine ownedOmega_congr_layers ?_ ?_
    · filter_upwards [hnear] with q hq
      simp only [layerTheta, Fields.thetaOfLevels, CascadeClasses.natural, hbase.zeta_eq hq]
    · filter_upwards [hnear] with q hq
      simp only [layerPsi, Fields.psiOfLevels, CascadeClasses.natural, hbase.zeta_eq hq]
  have hc : DifferentiableAt ℝ
      (fun τ ↦ 2 * S.psidot τ + ∑ j ∈ Finset.Ico 1 m, S.ramp P N1 k j τ * S.Omega j τ) t := by
    have e : (fun τ ↦ 2 * S.psidot τ + ∑ j ∈ Finset.Ico 1 m, S.ramp P N1 k j τ * S.Omega j τ)
        = fun τ ↦ CascIOwnedInteriorAux.casc_i_own_i_curlF (S.Dbelow P N1 k m τ) :=
      funext (fun τ ↦ (CascIOwnedInteriorAux.casc_i_own_i_curl_Dbelow S P N1 k m τ).symm)
    rw [e]
    have hD : DifferentiableAt ℝ (S.Dbelow P N1 k m) t :=
      (hbase.dbelow_smooth_open.differentiableOn (by simp)).differentiableAt
        (isOpen_Ioo.mem_nhds ⟨hbase.tIn_pos.trans ht.1, ht.2⟩)
    exact (CascIOwnedInteriorAux.casc_i_own_i_curlF).differentiableAt.comp t hD
  obtain ⟨hΘ, hΨ2, hΨ2x, hub, hconst, hdb⟩ := child_inputs_of_H6 haff ht hx hc
  have e4 := ownedOmega_child_58 (hbase.tIn_pos.trans ht.1) hΘ hθd hΨ2 hψ2 hΨ2x hψ2x hub hconst
    hdb hds hΔψ
  rw [e1, ← e2, e3, e4]
  rfl

end AffineCore.Construction.Cascade.LayerResidualLocal
