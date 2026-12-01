/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Main

/-!
# Glue for the owned-force part of the cascade lemma

The owned-force part `cascadeLemma_i_owned` says that the temperature force, the vorticity residual
and the velocity force of a layer are the owned residuals: background plus layer minus background.
The common steps of its proof: the layer forces are lifts of `Etheta` and `Eomega` of the summed
levels (`casc_i_own_g_layerFTheta_eq`, `casc_i_own_g_layerE_eq`), the residuals only depend on the
fields near the point, the lifts vanish on the open regions before planting and outside the core
ball (`casc_i_own_g_lift_zero_early`, `casc_i_own_g_lift_zero_outer`), the interior identity follows
from Proposition 2.7 (`casc_i_own_g_interior`), and `casc_i_own_g_rootOf` reduces the closed
statement to a pointwise identity.
-/

public section

noncomputable section
open Set Filter Topology Laplacian
open scoped ContDiff

namespace AffineCore.Construction.Cascade.CascIOwnedGlueAux

open BoussinesqBlowup AffineCore.Cascade AffineCore.TwoScale AffineCore.Planar
open AffineCore.CascadeClasses (dd dirA natural dperp Js brA)

/-- The temperature force of the layer is the lift of the temperature residual `Etheta` of the
summed levels. -/
theorem casc_i_own_g_layerFTheta_eq (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (m : ℕ) (L : LayerCoeffs) (Y : ℕ → LevelPair) (t : ℝ) (x : R2) :
    layerFTheta P N1 k S m L Y t x
      = natural (N P N1 m) (S.zeta m) (S.Minv m)
          (Etheta (N P N1 m) (S.M m) (S.Minv m) (S.p m) (S.Gbelow P N1 k m)
            (Fields.sumUpTo (J k m) (lvV Y)) (Fields.sumUpTo (J k m) (PsiLv L Y))) (t, x) :=
  by rfl

/-- The vorticity residual of the layer is the lift of `Eomega` of the summed levels. -/
theorem casc_i_own_g_layerE_eq (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (m : ℕ) (L : LayerCoeffs) (Y : ℕ → LevelPair) (t : ℝ) (x : R2) :
    layerE P N1 k S m L Y t x
      = natural (N P N1 m) (S.zeta m) (S.Minv m)
          (Eomega (N P N1 m) (S.Minv m) (S.p m)
            (Fields.sumUpTo (J k m) (lvV Y)) (Fields.sumUpTo (J k m) (PsiLv L Y))) (t, x) :=
  by rfl

/-- The velocity force of the layer is `Rc phi0` of its vorticity residual. -/
private theorem casc_i_own_g_layerFu_eq (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) (L : LayerCoeffs) (Y : ℕ → LevelPair) (t : ℝ) (x : R2) :
    layerFu P N1 k S m L Y t x = Rc P.phi0 (layerE P N1 k S m L Y t) x :=
  rfl

/-- `natural N ζ Minv Φ (t, x) = Φ(t, N ⟨ζ t, x⟩, Minv t x)`. -/
theorem casc_i_own_g_natural_apply (Nf : ℝ) (ζ : ℝ → R2) (Minv : ℝ → Mat2)
    (Φ : ℝ × ℝ × R2 → ℝ) (t : ℝ) (x : R2) :
    natural Nf ζ Minv Φ (t, x) = Φ (t, Nf * inner ℝ (ζ t) x, Minv t x) :=
  by rfl

/-- The lift at time `t` only depends on `ζ t`. -/
private theorem casc_i_own_g_natural_congr_zeta {Nf : ℝ} {ζ ζ' : ℝ → R2} {Minv : ℝ → Mat2}
    {Φ : ℝ × ℝ × R2 → ℝ} {t : ℝ} (h : ζ t = ζ' t) (x : R2) :
    natural Nf ζ Minv Φ (t, x) = natural Nf ζ' Minv Φ (t, x) := by
  simp only [casc_i_own_g_natural_apply, h]

/-- The temperature residual `Rtheta` at `(t, x)` only depends on `Θ` near `t` in `[0, ∞)` and on
`Ψ` at `t`. -/
private theorem casc_i_own_g_Rtheta_congr {Θ₁ Ψ₁ Θ₂ Ψ₂ : ℝ → R2 → ℝ} {t : ℝ} {x : R2} {T : Set ℝ}
    (hT : T ∈ 𝓝[Ici 0] t) (ht : t ∈ T) (hΘ : ∀ τ ∈ T, Θ₁ τ = Θ₂ τ) (hΨ : Ψ₁ t = Ψ₂ t) :
    Rtheta Θ₁ Ψ₁ t x = Rtheta Θ₂ Ψ₂ t x := by
  have hev : (fun τ ↦ Θ₁ τ x) =ᶠ[𝓝[Ici 0] t] (fun τ ↦ Θ₂ τ x) :=
    Filter.mem_of_superset hT (fun τ hτ ↦ by simp only [Set.mem_ofPred_eq, hΘ τ hτ])
  unfold Rtheta pdt
  rw [hev.derivWithin_eq (by simp only [hΘ t ht]), hΘ t ht, hΨ]

/-- The vorticity residual `Romega` at `(t, x)` only depends on `Ψ` near `t` in `[0, ∞)` and on `Θ`
at `t`. -/
private theorem casc_i_own_g_Romega_congr {Θ₁ Ψ₁ Θ₂ Ψ₂ : ℝ → R2 → ℝ} {t : ℝ} {x : R2} {T : Set ℝ}
    (hT : T ∈ 𝓝[Ici 0] t) (ht : t ∈ T) (hΨ : ∀ τ ∈ T, Ψ₁ τ = Ψ₂ τ) (hΘ : Θ₁ t = Θ₂ t) :
    Romega Θ₁ Ψ₁ t x = Romega Θ₂ Ψ₂ t x := by
  have hev : (fun τ ↦ Δ (Ψ₁ τ) x) =ᶠ[𝓝[Ici 0] t] (fun τ ↦ Δ (Ψ₂ τ) x) :=
    Filter.mem_of_superset hT (fun τ hτ ↦ by simp only [Set.mem_ofPred_eq, hΨ τ hτ])
  unfold Romega pdt
  rw [hev.derivWithin_eq (by simp only [hΨ t ht]), hΨ t ht, hΘ]

/-- The owned temperature residual only depends on the layer near `t`. -/
private theorem casc_i_own_g_ownedTheta_congr {Θ Ψ θ₁ ψ₁ θ₂ ψ₂ : ℝ → R2 → ℝ} {t : ℝ} {x : R2}
    {T : Set ℝ} (hT : T ∈ 𝓝[Ici 0] t) (ht : t ∈ T) (hθ : ∀ τ ∈ T, θ₁ τ = θ₂ τ)
    (hψ : ∀ τ ∈ T, ψ₁ τ = ψ₂ τ) :
    ownedTheta Θ Ψ θ₁ ψ₁ t x = ownedTheta Θ Ψ θ₂ ψ₂ t x := by
  unfold ownedTheta
  rw [casc_i_own_g_Rtheta_congr (Θ₂ := fun τ y ↦ Θ τ y + θ₂ τ y)
    (Ψ₂ := fun τ y ↦ Ψ τ y + ψ₂ τ y) hT ht
    (fun τ hτ ↦ by simp only [hθ τ hτ]) (by simp only [hψ t ht])]

/-- The owned vorticity residual only depends on the layer near `t`. -/
private theorem casc_i_own_g_ownedOmega_congr {Θ Ψ θ₁ ψ₁ θ₂ ψ₂ : ℝ → R2 → ℝ} {t : ℝ} {x : R2}
    {T : Set ℝ} (hT : T ∈ 𝓝[Ici 0] t) (ht : t ∈ T) (hθ : ∀ τ ∈ T, θ₁ τ = θ₂ τ)
    (hψ : ∀ τ ∈ T, ψ₁ τ = ψ₂ τ) :
    ownedOmega Θ Ψ θ₁ ψ₁ t x = ownedOmega Θ Ψ θ₂ ψ₂ t x := by
  unfold ownedOmega
  rw [casc_i_own_g_Romega_congr (Θ₂ := fun τ y ↦ Θ τ y + θ₂ τ y)
    (Ψ₂ := fun τ y ↦ Ψ τ y + ψ₂ τ y) hT ht
    (fun τ hτ ↦ by simp only [hψ τ hτ]) (by simp only [hθ t ht])]

/-- `Rc phi0` only depends on its argument pointwise. -/
private theorem casc_i_own_g_Rc_congr (φ₀ : R2 → ℝ) {E₁ E₂ : R2 → ℝ} (h : ∀ y, E₁ y = E₂ y)
    (x : R2) :
    Rc φ₀ E₁ x = Rc φ₀ E₂ x := by
  rw [funext h]

/-- An open set containing `t` is a neighbourhood of `t` within `[0, ∞)`. -/
private theorem casc_i_own_g_mem_nhdsWithin_of_isOpen {T : Set ℝ} {t : ℝ} (hT : IsOpen T)
    (ht : t ∈ T) :
    T ∈ 𝓝[Ici 0] t :=
  mem_nhdsWithin_of_mem_nhds (hT.mem_nhds ht)

/-- The cascade lemma hypotheses give everything the owned-force part uses: the base hypotheses, the
nesting and the affine background of `H6`, the layer scales and pins, `Ystar ≤ thetaStar`, the level
setting, the times and radius of the layer frame, the frame facts of Section 2, `H8` and the frame
part of `H2`. -/
theorem casc_i_own_g_data {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Θb Ψb : ℝ → R2 → ℝ} {LC : LevelTableCoeffs}
    {rfrak : ℕ → ℝ} {L : LayerCoeffs} {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ}
    {Sc : CascadeClasses.Scales} {Y : ℕ → LevelPair}
    (hhyp :
      CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc Y) :
    CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K (masterK Lc.cK CRc (Cbar Cb) rfrak LC)
      ∧ CascadeHypH6Nesting P N1 S m K ∧ CascadeHypH6Affine P N1 k S m K Θb Ψb
      ∧ IsLayerScales P N1 S m Sc ∧ LayerPins P N1 k S m L Minv ah bh
      ∧ Sc.Ystar ≤ thetaStar P N1 W.CTheta m
      ∧ LevelSetting Sc.toFrame L (S.M m) Minv (S.zeta m) (S.Gbelow P N1 k m) (S.ramp P N1 k m)
          (S.Theta m) (S.OmegaHat P N1 m) (fun t ↦ S.ramp P N1 k m t * S.Theta m t)
          (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) P.F P.fBump ah bh (J k m) Y
      ∧ (Sc.t0 = 0 ∧ Sc.tin = S.tIn m ∧ Sc.Tstar = S.Tstar ∧ Sc.ell = ell P N1 m)
      ∧ (0 < S.tIn m ∧ S.tIn m < S.Tstar)
      ∧ FrameRelations P N1 k S m ∧ CascadeHypH8 W Lc P B ε N1 k S m
      ∧ CascadeHypH2Frame P N1 k S m Cb K := by
  obtain ⟨⟨hbase, hnest, haff⟩, -, hSc, hpins, hYs, hset⟩ := hhyp
  refine ⟨hbase, hnest, haff, hSc, hpins, hYs, hset,
    ⟨hSc.1.1, hSc.1.2.1, hSc.1.2.2.1, hSc.1.2.2.2.1⟩,
    ⟨hbase.1.1.2.2.2.2.2.1.1, hbase.1.1.2.2.2.2.2.1.2.1⟩, hbase.2.2.2, hbase.2.2.1,
    hbase.1.2.2.1.1⟩

/-- On the window the covector is `ζ = Minvᵀ p`. -/
private theorem casc_i_own_g_zeta_eq_covec {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} (h2 : FrameRelations P N1 k S m) {t : ℝ} (ht : t ∈ S.Iwin m) :
    S.zeta m t = covec (S.Minv m t) (S.p m) :=
  (h2 t ht).2.2.1

/-- Truncation at `M` keeps the levels below `M`. -/
theorem casc_i_own_g_truncLv_of_lt (Y : ℕ → LevelPair) {M j : ℕ} (h : j < M) :
    truncLv Y M j = Y j := by
  simp [truncLv, h]

/-- From the uniform bounds of Proposition 5.7 (i), the summed levels are smooth on the slab, vanish
before planting and vanish for `|a| > ℓ`. -/
theorem casc_i_own_g_sum_facts {D : CascadeClasses.Frame} {L : LayerCoeffs} {δ Ystar : ℝ}
    {Jl rstar km : ℕ} {LC : LevelTableCoeffs} {pf : ℕ → ℝ} {Y : ℕ → LevelPair}
    (h : LevelBounds D L δ Ystar Jl rstar km LC pf (truncLv Y (Jl + 1)))
    (hJ : 2 * Jl + 1 ≤ rstar) :
    (ContDiffOn ℝ ∞ (Fields.sumUpTo Jl (lvV Y)) D.slab
        ∧ ContDiffOn ℝ ∞ (Fields.sumUpTo Jl (PsiLv L Y)) D.slab)
      ∧ (∀ z : CascadeClasses.P3, z.1 ≤ D.tin →
          Fields.sumUpTo Jl (lvV Y) z = 0 ∧ Fields.sumUpTo Jl (PsiLv L Y) z = 0)
      ∧ (∀ z : CascadeClasses.P3, D.ell < ‖z.2.2‖ →
          Fields.sumUpTo Jl (lvV Y) z = 0 ∧ Fields.sumUpTo Jl (PsiLv L Y) z = 0) := by
  have hV : ∀ j, j ≤ Jl → CascadeClasses.YMem D D.wt (LC.calC j 0 * Ystar * δ ^ j) 0 (lvV Y j) := by
    intro j hj
    have := (h.1 j 0 hj (by omega)).1
    rwa [show lvV (truncLv Y (Jl + 1)) j = lvV Y j by
      simp [lvV, casc_i_own_g_truncLv_of_lt Y (Nat.lt_succ_of_le hj)]] at this
  have hΨ : ∀ j, j ≤ Jl → CascadeClasses.YMem D D.wt
      (pf 0 * LC.calC j 0 * (Ystar / (L.N * L.sigma)) * δ ^ j) 0 (PsiLv L Y j) := by
    intro j hj
    have := (h.1 j 0 hj (by omega)).2.2.toYMem
    rwa [show PsiLv L (truncLv Y (Jl + 1)) j = PsiLv L Y j by
      simp [PsiLv, lvW, casc_i_own_g_truncLv_of_lt Y (Nat.lt_succ_of_le hj)]] at this
  have hmem : ∀ j, j ∈ Finset.range (Jl + 1) → j ≤ Jl :=
    fun j hj ↦ Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  refine ⟨⟨?_, ?_⟩, fun z hz ↦ ⟨?_, ?_⟩, fun z hz ↦ ⟨?_, ?_⟩⟩
  · exact ContDiffOn.sum (fun j hj ↦ (hV j (hmem j hj)).smooth)
  · exact ContDiffOn.sum (fun j hj ↦ (hΨ j (hmem j hj)).smooth)
  · exact Finset.sum_eq_zero (fun j hj ↦ (hV j (hmem j hj)).vanish z hz)
  · exact Finset.sum_eq_zero (fun j hj ↦ (hΨ j (hmem j hj)).vanish z hz)
  · exact Finset.sum_eq_zero (fun j hj ↦ (hV j (hmem j hj)).suppA z hz)
  · exact Finset.sum_eq_zero (fun j hj ↦ (hΨ j (hmem j hj)).suppA z hz)

/-- `2 J k m + 1 ≤ rStar k m`. -/
theorem casc_i_own_g_budget (k : ℕ → ℕ) (m : ℕ) : 2 * J k m + 1 ≤ rStar k m := by
  unfold J rStar; omega

/-- The lift of the summed level temperatures with the covector `Minvᵀ p`. -/
@[expose]
def casc_i_own_g_liftTheta (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (Y : ℕ → LevelPair) : ℝ → R2 → ℝ :=
  fun τ y ↦ natural (N P N1 m) (fun τ' ↦ covec (S.Minv m τ') (S.p m)) (S.Minv m)
    (Fields.sumUpTo (J k m) (lvV Y)) (τ, y)

/-- The lift of the summed level stream functions with the covector `Minvᵀ p`. -/
@[expose]
def casc_i_own_g_liftPsi (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (L : LayerCoeffs) (Y : ℕ → LevelPair) : ℝ → R2 → ℝ :=
  fun τ y ↦ natural (N P N1 m) (fun τ' ↦ covec (S.Minv m τ') (S.p m)) (S.Minv m)
    (Fields.sumUpTo (J k m) (PsiLv L Y)) (τ, y)

/-- The layer temperature equals `casc_i_own_g_liftTheta` at a time where `ζ = Minvᵀ p`. -/
private theorem casc_i_own_g_layerTheta_eq_lift_of_zeta (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) (Y : ℕ → LevelPair) {τ : ℝ}
    (hζ : S.zeta m τ = covec (S.Minv m τ) (S.p m)) (y : R2) :
    layerTheta P N1 k S m Y τ y = casc_i_own_g_liftTheta P N1 k S m Y τ y :=
  casc_i_own_g_natural_congr_zeta (ζ' := fun τ' ↦ covec (S.Minv m τ') (S.p m)) hζ y

/-- The layer stream function equals `casc_i_own_g_liftPsi` at a time where `ζ = Minvᵀ p`. -/
private theorem casc_i_own_g_layerPsi_eq_lift_of_zeta (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) (L : LayerCoeffs) (Y : ℕ → LevelPair) {τ : ℝ}
    (hζ : S.zeta m τ = covec (S.Minv m τ) (S.p m)) (y : R2) :
    layerPsi P N1 k S m L Y τ y = casc_i_own_g_liftPsi P N1 k S m L Y τ y :=
  casc_i_own_g_natural_congr_zeta (ζ' := fun τ' ↦ covec (S.Minv m τ') (S.p m)) hζ y

/-- The temperature force identity passes from the lifts with covector `Minvᵀ p` to the layer fields
when they agree near `t`. -/
private theorem casc_i_own_g_transfer_theta (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) (Θb Ψb : ℝ → R2 → ℝ) (L : LayerCoeffs) (Y : ℕ → LevelPair)
    {t : ℝ} {x : R2} {T : Set ℝ} (hT : T ∈ 𝓝[Ici 0] t) (ht : t ∈ T)
    (hθ : ∀ τ ∈ T, ∀ y : R2, layerTheta P N1 k S m Y τ y = casc_i_own_g_liftTheta P N1 k S m Y τ y)
    (hψ : ∀ τ ∈ T, ∀ y : R2,
      layerPsi P N1 k S m L Y τ y = casc_i_own_g_liftPsi P N1 k S m L Y τ y)
    (hζ : S.zeta m t = covec (S.Minv m t) (S.p m))
    (h27 : ownedTheta Θb Ψb (casc_i_own_g_liftTheta P N1 k S m Y)
        (casc_i_own_g_liftPsi P N1 k S m L Y) t x
      = Etheta (N P N1 m) (S.M m) (S.Minv m) (S.p m) (S.Gbelow P N1 k m)
          (Fields.sumUpTo (J k m) (lvV Y)) (Fields.sumUpTo (J k m) (PsiLv L Y))
          (t, N P N1 m * inner ℝ (covec (S.Minv m t) (S.p m)) x, S.Minv m t x)) :
    layerFTheta P N1 k S m L Y t x
      = ownedTheta Θb Ψb (layerTheta P N1 k S m Y) (layerPsi P N1 k S m L Y) t x := by
  rw [casc_i_own_g_layerFTheta_eq, casc_i_own_g_natural_apply, hζ, ← h27]
  exact (casc_i_own_g_ownedTheta_congr hT ht (fun τ hτ ↦ funext (hθ τ hτ))
    (fun τ hτ ↦ funext (hψ τ hτ))).symm

/-- The vorticity residual identity passes from the lifts to the layer fields when they agree near
`t`. -/
private theorem casc_i_own_g_transfer_omega (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) (Θb Ψb : ℝ → R2 → ℝ) (L : LayerCoeffs) (Y : ℕ → LevelPair)
    {t : ℝ} {x : R2} {T : Set ℝ} (hT : T ∈ 𝓝[Ici 0] t) (ht : t ∈ T)
    (hθ : ∀ τ ∈ T, ∀ y : R2, layerTheta P N1 k S m Y τ y = casc_i_own_g_liftTheta P N1 k S m Y τ y)
    (hψ : ∀ τ ∈ T, ∀ y : R2,
      layerPsi P N1 k S m L Y τ y = casc_i_own_g_liftPsi P N1 k S m L Y τ y)
    (hζ : S.zeta m t = covec (S.Minv m t) (S.p m))
    (h27 : ownedOmega Θb Ψb (casc_i_own_g_liftTheta P N1 k S m Y)
        (casc_i_own_g_liftPsi P N1 k S m L Y) t x
      = Eomega (N P N1 m) (S.Minv m) (S.p m)
          (Fields.sumUpTo (J k m) (lvV Y)) (Fields.sumUpTo (J k m) (PsiLv L Y))
          (t, N P N1 m * inner ℝ (covec (S.Minv m t) (S.p m)) x, S.Minv m t x)) :
    layerE P N1 k S m L Y t x
      = ownedOmega Θb Ψb (layerTheta P N1 k S m Y) (layerPsi P N1 k S m L Y) t x := by
  rw [casc_i_own_g_layerE_eq, casc_i_own_g_natural_apply, hζ, ← h27]
  exact (casc_i_own_g_ownedOmega_congr hT ht (fun τ hτ ↦ funext (hθ τ hτ))
    (fun τ hτ ↦ funext (hψ τ hτ))).symm

/-- A function that vanishes on an open set has zero derivative there. -/
theorem casc_i_own_g_fderiv_eq_zero_on {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U) {g : E → F}
    (h0 : ∀ q ∈ U, g q = 0) {q : E} (hq : q ∈ U) : fderiv ℝ g q = 0 := by
  have : g =ᶠ[𝓝 q] fun _ ↦ (0 : F) := Filter.eventuallyEq_of_mem (hU.mem_nhds hq) h0
  rw [this.fderiv_eq, fderiv_const_apply]

/-- A function that vanishes on an open set has zero directional derivatives there. -/
theorem casc_i_own_g_dd_eq_zero_on {U : Set (ℝ × ℝ × R2)} (hU : IsOpen U) {Φ : ℝ × ℝ × R2 → ℝ}
    (h0 : ∀ q ∈ U, Φ q = 0) (v : ℝ × ℝ × R2) : ∀ q ∈ U, CascadeClasses.dd v Φ q = 0 := by
  intro q hq
  simp only [CascadeClasses.dd, casc_i_own_g_fderiv_eq_zero_on hU h0 hq, zero_apply]

/-- A function that vanishes on an open set has zero Laplacian in natural coordinates there. -/
theorem casc_i_own_g_DeltaNMAt_eq_zero_on {U : Set (ℝ × ℝ × R2)} (hU : IsOpen U)
    {Ψ : ℝ × ℝ × R2 → ℝ} (h0 : ∀ q ∈ U, Ψ q = 0) (Nf : ℝ) (Minv : ℝ → Mat2) (p : R2) :
    ∀ q ∈ U, DeltaNMAt Nf (Minv q.1) p Ψ q = 0 := by
  intro q hq
  have h2 : ∀ v w, CascadeClasses.dd v (CascadeClasses.dd w Ψ) q = 0 :=
    fun v w ↦ casc_i_own_g_dd_eq_zero_on hU (casc_i_own_g_dd_eq_zero_on hU h0 w) v q hq
  simp only [DeltaNMAt, D1At, DeltaMAt, dS, dA, h2, mul_zero, Finset.sum_const_zero, add_zero]

/-- A function of `(t, x)` that vanishes on an open set containing `(t, x)` vanishes near `t` at
`x`, near `x` at `t`, and near both. -/
theorem casc_i_own_g_sections_of_open {U : Set (ℝ × R2)} (hU : IsOpen U) {t : ℝ} {x : R2}
    (h : (t, x) ∈ U) {g : ℝ → R2 → ℝ} (h0 : ∀ q ∈ U, g q.1 q.2 = 0) :
    (∀ᶠ τ in 𝓝[Ici 0] t, g τ x = 0) ∧ (∀ᶠ y in 𝓝 x, g t y = 0)
      ∧ (∀ᶠ τ in 𝓝[Ici 0] t, ∀ᶠ y in 𝓝 x, g τ y = 0) := by
  obtain ⟨V, W, hV, hW, htV, hxW, hsub⟩ := isOpen_prod_iff.1 hU t x h
  have hVW : ∀ τ ∈ V, ∀ y ∈ W, g τ y = 0 := fun τ hτ y hy ↦ h0 (τ, y) (hsub ⟨hτ, hy⟩)
  refine ⟨?_, ?_, ?_⟩
  · exact mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset (hV.mem_nhds htV)
      (fun τ hτ ↦ hVW τ hτ x hxW))
  · exact Filter.mem_of_superset (hW.mem_nhds hxW) (fun y hy ↦ hVW t htV y hy)
  · exact mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset (hV.mem_nhds htV)
      (fun τ hτ ↦ Filter.mem_of_superset (hW.mem_nhds hxW) (fun y hy ↦ hVW τ hτ y hy)))

/-- The lift of a function that vanishes before planting vanishes on the open set `t < tin`. -/
theorem casc_i_own_g_lift_zero_early {Nf : ℝ} {ζ : ℝ → R2} {Minv : ℝ → Mat2}
    {Φ : ℝ × ℝ × R2 → ℝ} {tin : ℝ} (hearly : ∀ z : ℝ × ℝ × R2, z.1 ≤ tin → Φ z = 0) :
    ∀ q ∈ {q : ℝ × R2 | q.1 < tin}, natural Nf ζ Minv Φ (q.1, q.2) = 0 :=
  fun _ hq ↦ hearly _ (le_of_lt hq)

/-- The set `t < tin` of the plane times time is open. -/
theorem casc_i_own_g_isOpen_early (tin : ℝ) : IsOpen {q : ℝ × R2 | q.1 < tin} :=
  isOpen_lt continuous_fst continuous_const

/-- The set `t < tin` of `P3` is open. -/
theorem casc_i_own_g_isOpen_early3 (tin : ℝ) : IsOpen {q : ℝ × ℝ × R2 | q.1 < tin} :=
  isOpen_lt continuous_fst continuous_const

/-- The set `|a| > ℓ` of `P3` is open. -/
theorem casc_i_own_g_isOpen_outer3 (ℓ : ℝ) : IsOpen {q : ℝ × ℝ × R2 | ℓ < ‖q.2.2‖} :=
  isOpen_lt continuous_const (continuous_norm.comp (continuous_snd.comp continuous_snd))

/-- The set `t < T*`, `|x| > r` is open. -/
theorem casc_i_own_g_isOpen_outer (Tstar r : ℝ) : IsOpen {q : ℝ × R2 | q.1 < Tstar ∧ r < ‖q.2‖} :=
  (isOpen_lt continuous_fst continuous_const).inter
    (isOpen_lt continuous_const (continuous_norm.comp continuous_snd))

/-- If `M Minv = 1` and `‖M‖ ≤ K`, then `|y| > K ℓ` implies `|Minv y| > ℓ`. -/
theorem casc_i_own_g_lt_norm_Minv {M Minv : Mat2} {K ℓ : ℝ} (hinv : M ∘L Minv = 1) (hM : ‖M‖ ≤ K)
    {y : R2} (hy : K * ℓ < ‖y‖) : ℓ < ‖Minv y‖ := by
  have hy' : ‖y‖ ≤ K * ‖Minv y‖ := by
    calc ‖y‖ = ‖M (Minv y)‖ := by rw [← ContinuousLinearMap.comp_apply, hinv]; rfl
      _ ≤ ‖M‖ * ‖Minv y‖ := M.le_opNorm _
      _ ≤ K * ‖Minv y‖ := mul_le_mul_of_nonneg_right hM (norm_nonneg _)
  have hK : 0 ≤ K := (norm_nonneg _).trans hM
  have hlt : K * ℓ < K * ‖Minv y‖ := lt_of_lt_of_le hy hy'
  rcases hK.eq_or_lt with hK0 | hKpos
  · rw [← hK0] at hlt; simp at hlt
  · exact lt_of_mul_lt_mul_left hlt hKpos.le

/-- The lift of a function that vanishes before planting and for `|a| > ℓ` vanishes on the open set
`t < T*`, `|x| > K ℓ`, when the flow maps are bounded by `K` on the window. -/
theorem casc_i_own_g_lift_zero_outer {Nf : ℝ} {ζ : ℝ → R2} {M Minv : ℝ → Mat2}
    {Φ : ℝ × ℝ × R2 → ℝ} {tin Tstar K ℓ : ℝ}
    (hearly : ∀ z : ℝ × ℝ × R2, z.1 ≤ tin → Φ z = 0)
    (hout : ∀ z : ℝ × ℝ × R2, ℓ < ‖z.2.2‖ → Φ z = 0)
    (hframe : ∀ τ ∈ Ico tin Tstar, M τ ∘L Minv τ = 1 ∧ ‖M τ‖ ≤ K) :
    ∀ q ∈ {q : ℝ × R2 | q.1 < Tstar ∧ K * ℓ < ‖q.2‖}, natural Nf ζ Minv Φ (q.1, q.2) = 0 := by
  intro q hq
  rcases le_or_gt q.1 tin with h1 | h1
  · exact hearly _ h1
  · obtain ⟨hinv, hM⟩ := hframe q.1 ⟨h1.le, hq.1⟩
    exact hout _ (casc_i_own_g_lt_norm_Minv hinv hM hq.2)

/-- If the vorticity residual is the owned residual at time `t`, the velocity force is `Rc phi0` of
the owned residual. -/
private theorem casc_i_own_g_layerFu_of_layerE (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) (Θb Ψb : ℝ → R2 → ℝ) (L : LayerCoeffs) (Y : ℕ → LevelPair)
    {t : ℝ} (hE : ∀ y : R2, layerE P N1 k S m L Y t y
      = ownedOmega Θb Ψb (layerTheta P N1 k S m Y) (layerPsi P N1 k S m L Y) t y) (x : R2) :
    layerFu P N1 k S m L Y t x
      = Rc P.phi0 (ownedOmega Θb Ψb (layerTheta P N1 k S m Y) (layerPsi P N1 k S m L Y) t) x := by
  rw [casc_i_own_g_layerFu_eq]
  exact casc_i_own_g_Rc_congr P.phi0 hE x

/-- The owned-force part follows from the identities for the temperature force and the vorticity
residual at every point. -/
private theorem casc_i_own_g_assemble (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (m : ℕ) (Θb Ψb : ℝ → R2 → ℝ) (L : LayerCoeffs) (Y : ℕ → LevelPair)
    (h : ∀ t ∈ Ico 0 S.Tstar, ∀ x : R2,
      layerFTheta P N1 k S m L Y t x
          = ownedTheta Θb Ψb (layerTheta P N1 k S m Y) (layerPsi P N1 k S m L Y) t x ∧
        layerE P N1 k S m L Y t x
          = ownedOmega Θb Ψb (layerTheta P N1 k S m Y) (layerPsi P N1 k S m L Y) t x) :
    cascadeLemma_i_owned P N1 k S m Θb Ψb L Y :=
  fun t ht x ↦ ⟨(h t ht x).1, (h t ht x).2,
    casc_i_own_g_layerFu_of_layerE P N1 k S m Θb Ψb L Y (fun y ↦ (h t ht y).2) x⟩

/-- Inside the core after planting, the owned residuals of the lifts are the lifts of `Etheta` and
`Eomega` (Proposition 2.7), and so equal the layer forces. -/
theorem casc_i_own_g_interior (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (m : ℕ) (Θb Ψb : ℝ → R2 → ℝ) (L : LayerCoeffs) (Y : ℕ → LevelPair)
    (h2 : FrameRelations P N1 k S m) {t : ℝ} (ht : t ∈ Ioo (S.tIn m) S.Tstar) {x : R2}
    (h27θ : ownedTheta Θb Ψb (casc_i_own_g_liftTheta P N1 k S m Y)
        (casc_i_own_g_liftPsi P N1 k S m L Y) t x
      = Etheta (N P N1 m) (S.M m) (S.Minv m) (S.p m) (S.Gbelow P N1 k m)
          (Fields.sumUpTo (J k m) (lvV Y)) (Fields.sumUpTo (J k m) (PsiLv L Y))
          (t, N P N1 m * inner ℝ (covec (S.Minv m t) (S.p m)) x, S.Minv m t x))
    (h27ω : ownedOmega Θb Ψb (casc_i_own_g_liftTheta P N1 k S m Y)
        (casc_i_own_g_liftPsi P N1 k S m L Y) t x
      = Eomega (N P N1 m) (S.Minv m) (S.p m)
          (Fields.sumUpTo (J k m) (lvV Y)) (Fields.sumUpTo (J k m) (PsiLv L Y))
          (t, N P N1 m * inner ℝ (covec (S.Minv m t) (S.p m)) x, S.Minv m t x)) :
    layerFTheta P N1 k S m L Y t x
        = ownedTheta Θb Ψb (layerTheta P N1 k S m Y) (layerPsi P N1 k S m L Y) t x ∧
      layerE P N1 k S m L Y t x
        = ownedOmega Θb Ψb (layerTheta P N1 k S m Y) (layerPsi P N1 k S m L Y) t x := by
  have hT : Ioo (S.tIn m) S.Tstar ∈ 𝓝[Ici 0] t :=
    casc_i_own_g_mem_nhdsWithin_of_isOpen isOpen_Ioo ht
  have hI : ∀ τ ∈ Ioo (S.tIn m) S.Tstar, τ ∈ S.Iwin m := fun τ hτ ↦ ⟨hτ.1.le, hτ.2⟩
  have hθ : ∀ τ ∈ Ioo (S.tIn m) S.Tstar, ∀ y : R2,
      layerTheta P N1 k S m Y τ y = casc_i_own_g_liftTheta P N1 k S m Y τ y :=
    fun τ hτ y ↦ casc_i_own_g_layerTheta_eq_lift_of_zeta P N1 k S m Y
      (casc_i_own_g_zeta_eq_covec h2 (hI τ hτ)) y
  have hψ : ∀ τ ∈ Ioo (S.tIn m) S.Tstar, ∀ y : R2,
      layerPsi P N1 k S m L Y τ y = casc_i_own_g_liftPsi P N1 k S m L Y τ y :=
    fun τ hτ y ↦ casc_i_own_g_layerPsi_eq_lift_of_zeta P N1 k S m L Y
      (casc_i_own_g_zeta_eq_covec h2 (hI τ hτ)) y
  have hζ := casc_i_own_g_zeta_eq_covec h2 (hI t ht)
  exact ⟨casc_i_own_g_transfer_theta P N1 k S m Θb Ψb L Y hT ht hθ hψ hζ h27θ,
    casc_i_own_g_transfer_omega P N1 k S m Θb Ψb L Y hT ht hθ hψ hζ h27ω⟩

/-- The closed owned-force part from Proposition 5.7 (i) and the pointwise identities at every stage
`m ≥ 1` under the standing hypotheses. -/
theorem casc_i_own_g_rootOf (h57 : LevelBoundsStatement)
    (hpt : ∀ (W : StageWindows) (Lc : CascadeLetters) (A : TimeRegularity.Letters) (Cb : ℕ → ℝ)
      (P : DesignParams) (B : ProfileBounds) (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
      (Cprime cj CRc : ℕ → ℝ) (K : ℝ) (Θb Ψb : ℝ → R2 → ℝ) (LC : LevelTableCoeffs)
      (rfrak : ℕ → ℝ) (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ)
      (Sc : CascadeClasses.Scales) (Y : ℕ → LevelPair),
      StdHypA W A Cb P B ε N1 k S → 1 ≤ m →
      CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc Y →
      LevelBounds Sc.toFrame L (levelGain P N1 m) Sc.Ystar (J k m) (rStar k m) (k m) LC
        (pfrak W Cb) (truncLv Y (J k m + 1)) →
      ∀ t ∈ Ico 0 S.Tstar, ∀ x : R2,
        layerFTheta P N1 k S m L Y t x
            = ownedTheta Θb Ψb (layerTheta P N1 k S m Y) (layerPsi P N1 k S m L Y) t x ∧
          layerE P N1 k S m L Y t x
            = ownedOmega Θb Ψb (layerTheta P N1 k S m Y) (layerPsi P N1 k S m L Y) t x) :
    cascadeLemma_i_owned_closed := by
  intro W Lc A Cb P B ε Cprime cj CRc
  obtain ⟨LC, hLC, Nstar, H⟩ := h57 W Lc A Cb P B ε Cprime cj CRc
  refine ⟨LC, hLC, fun _ ↦ 0, fun _ ↦ le_rfl, Nstar, ?_⟩
  intro N1 k S hStd hLcV _ hN1 m hm K Θb Ψb L Minv ah bh Sc Y hhyp
  obtain ⟨hbase, -, -, hSc, hpins, hYs, hset, -⟩ := casc_i_own_g_data hhyp
  have h57m := H N1 k S hStd hLcV hN1 m hm K _ L Minv ah bh Sc Y hbase hSc hpins hYs hset
  exact casc_i_own_g_assemble P N1 k S m Θb Ψb L Y
    (hpt W Lc A Cb P B ε N1 k S m Cprime cj CRc K Θb Ψb LC _ L Minv ah bh Sc Y hStd hm hhyp h57m)

end AffineCore.Construction.Cascade.CascIOwnedGlueAux
