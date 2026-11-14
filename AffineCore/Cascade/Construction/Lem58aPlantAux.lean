/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Composition
public import AffineCore.Cascade.Construction.LevelSourcesAux

/-!
# The layer vorticity residual vanishes before planting

Vanishing before the planting time passes through the operators of the natural coordinates, so the
residual `Planar.Eomega` of levels that vanish before planting vanishes then, and so does the layer
residual `layerE` (`layerE_early`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.LayerResidualEarly

open AffineCore.CascadeClasses
open AffineCore.CascadeClasses (Early)
open AffineCore.Cascade

/-- Vanishing before planting passes to the time derivative. -/
theorem early_dT {tin : ℝ} {φ : P3 → ℝ} (h : Early tin φ) : Early tin (TwoScale.dT φ) := h.dd _
/-- Vanishing before planting passes to the `s` derivative. -/
theorem early_dS {tin : ℝ} {φ : P3 → ℝ} (h : Early tin φ) : Early tin (TwoScale.dS φ) := h.dd _
/-- Vanishing before planting passes to slow derivatives. -/
theorem early_dA {tin : ℝ} {φ : P3 → ℝ} (h : Early tin φ) (k : Fin 2) :
    Early tin (TwoScale.dA k φ) := h.dd _

/-- The full bracket `brN` of two functions that vanish before planting vanishes then. -/
theorem early_brN {tin : ℝ} {Ψ Φ : P3 → ℝ} (hΨ : Early tin Ψ) (hΦ : Early tin Φ) (N : ℝ)
    (p : BoussinesqBlowup.R2) : Early tin (TwoScale.brN N p Ψ Φ) := fun z hz ↦ by
  simp only [TwoScale.brN, CascadeClasses.Early.Js hΨ hΦ p z hz,
      CascadeClasses.Early.brA hΨ Φ z hz, mul_zero, add_zero]

/-- The Laplacian in natural coordinates keeps vanishing before planting. -/
theorem early_DeltaNMAt {tin : ℝ} {Ψ : P3 → ℝ} (hΨ : Early tin Ψ) (N : ℝ)
    (Minv : ℝ → Mat2) (p : BoussinesqBlowup.R2) :
    Early tin (fun z ↦ TwoScale.DeltaNMAt N (Minv z.1) p Ψ z) := by
  intro z hz
  have h1 : TwoScale.dS (TwoScale.dS Ψ) z = 0 := early_dS (early_dS hΨ) z hz
  have h2 : ∀ k, TwoScale.dA k (TwoScale.dS Ψ) z = 0 := fun k ↦ early_dA (early_dS hΨ) k z hz
  have h3 : ∀ k l, TwoScale.dA k (TwoScale.dA l Ψ) z = 0 :=
    fun k l ↦ early_dA (early_dA hΨ l) k z hz
  simp [TwoScale.DeltaNMAt, TwoScale.D1At, TwoScale.DeltaMAt, h1, h2, h3]

/-- The vorticity residual of functions that vanish before planting vanishes then. -/
theorem Eomega_early {tin : ℝ} {V Ψ : P3 → ℝ} (hV : Early tin V) (hΨ : Early tin Ψ) (N : ℝ)
    (Minv : ℝ → Mat2) (p : BoussinesqBlowup.R2) :
    Early tin (Planar.Eomega N Minv p V Ψ) := by
  intro z hz
  have hD := early_DeltaNMAt hΨ N Minv p
  have e1 : TwoScale.dT (fun ζ' ↦ TwoScale.DeltaNMAt N (Minv ζ'.1) p Ψ ζ') z = 0 :=
    early_dT hD z hz
  have e2 := early_brN hΨ hD N p z hz
  have e3 : TwoScale.dS V z = 0 := early_dS hV z hz
  have e4 : ∀ k, TwoScale.dA k V z = 0 := fun k ↦ early_dA hV k z hz
  simp only [Planar.Eomega, e1, e2, e3, e4, mul_zero, zero_add, sub_zero, Finset.sum_const_zero]

/-- The lifted vorticity residual vanishes at times up to planting. -/
private theorem Eomega_natural_early {tin : ℝ} {V Ψ : P3 → ℝ} (hV : Early tin V) (hΨ : Early tin Ψ)
    (N : ℝ) (ζ : ℝ → BoussinesqBlowup.R2) (Minv : ℝ → Mat2) (p : BoussinesqBlowup.R2) {t : ℝ}
    (ht : t ≤ tin) (x : BoussinesqBlowup.R2) :
    CascadeClasses.natural N ζ Minv (Planar.Eomega N Minv p V Ψ) (t, x) = 0 :=
  Eomega_early hV hΨ N Minv p _ ht

/-- The stream function keeps vanishing before planting. -/
theorem early_psiL {tin : ℝ} (L : LayerCoeffs) {W : P3 → ℝ} (h : Early tin W) :
    Early tin (Psi L W) := by
  intro z hz
  have h0 : ∀ σ : ℝ, W (z - σ • CascadeClasses.Ltr.s.vec) = 0 :=
    fun σ ↦ h _ (by simpa [CascadeClasses.Ltr.vec] using hz)
  simp only [Psi, CascadeClasses.sAnti, h0, smul_zero, intervalIntegral.integral_zero, mul_zero]

/-- The vorticity residual of the layer vanishes at times up to planting when all levels vanish
then. -/
theorem layerE_early {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {L : LayerCoeffs} {Y : ℕ → LevelPair} {tin : ℝ}
    (hV : ∀ n, n ≤ J k m → Early tin (lvV Y n)) (hW : ∀ n, n ≤ J k m → Early tin (lvW Y n))
    {t : ℝ} (ht : t ≤ tin) (x : BoussinesqBlowup.R2) : layerE P N1 k S m L Y t x = 0 := by
  have h1 : Early tin (Fields.sumUpTo (J k m) (lvV Y)) :=
    CascadeClasses.Early.fsum (Finset.range (J k m + 1)) (fun j hj ↦ hV j (by
      have := Finset.mem_range.1 hj; omega))
  have h2 : Early tin (Fields.sumUpTo (J k m) (PsiLv L Y)) :=
    CascadeClasses.Early.fsum (Finset.range (J k m + 1)) (fun j hj ↦ early_psiL L (hW j (by
      have := Finset.mem_range.1 hj; omega)))
  exact Eomega_natural_early h1 h2 _ _ _ _ ht x

end AffineCore.Construction.Cascade.LayerResidualEarly
