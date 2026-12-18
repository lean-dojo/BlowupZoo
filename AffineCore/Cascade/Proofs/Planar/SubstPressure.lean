/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.CurlInversion.Basic
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Module.Connected

public import AffineCore.Design.Statement.Planar
import AffineCore.Cascade.Proofs.Planar.CurlFreePrimitive
import AffineCore.Cascade.Proofs.Planar.CurlAdvection
import PDE.FDeriv.PartialDeriv
import CAS.CEGA
import BoussinesqBlowup.Layer.Velocity.Expansion

/-!
# Proposition 3.3 (c): the pressure of the substituted fields

Under `SubstData`, the field `substZ`, the material derivative of `u = ∇^⊥ Ψ` minus the buoyancy
`Θ e₁` minus the velocity force `substFu`, is odd, smooth, vanishes outside radius `R` and is curl
free, the last by Lemma 3.2 (iii) and `curl substFu = Romega`. Its primitive with a minus sign is
the pressure `substP` of Lemma 3.2 (ii): smooth, even, zero at the origin, with
`∇ substP = -substZ`, and constant outside radius `R` (`SubstPressureStatement.proof`). The exterior
of a disc is connected, which gives the last clause.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Laplacian
open scoped ContDiff

namespace AffineCore.Planar

open BoussinesqBlowup

namespace SubstPressureStatement

/-- A time slab is a set of unique differentiability. -/
private theorem slab_uniqueDiffOn {S : Set ℝ} (hS : IsTimeSlab S) :
    UniqueDiffOn ℝ S := by
  rcases hS with rfl | ⟨T, -, rfl⟩
  · exact uniqueDiffOn_Ici 0
  · exact uniqueDiffOn_Ico 0 T

/-- The space-time slab `S × ℝ²` is a set of unique differentiability. -/
theorem uniqueDiffOn_slab_prod {S : Set ℝ} (hS : IsTimeSlab S) :
    UniqueDiffOn ℝ (S ×ˢ (univ : Set R2)) :=
  (slab_uniqueDiffOn hS).prod uniqueDiffOn_univ

/-- Near a time of the slab, the slab coincides with `[0, ∞)`. -/
private theorem Ici_eventuallyEq_slab {S : Set ℝ} (hS : IsTimeSlab S)
    {t : ℝ} (ht : t ∈ S) :
    (Ici (0 : ℝ) : Set ℝ) =ᶠ[𝓝 t] S := by
  rcases hS with rfl | ⟨T, -, rfl⟩
  · exact EventuallyEqSet.rfl
  · filter_upwards [isOpen_Iio.mem_nhds ht.2] with τ hτ
    exact ⟨fun h ↦ And.intro h hτ, fun h ↦ h.1⟩

/-- A time slab is a neighbourhood within `[0, ∞)` of each of its times. -/
theorem slab_mem_nhdsWithin_Ici {S : Set ℝ} (hS : IsTimeSlab S) {t : ℝ} (ht : t ∈ S) :
    S ∈ 𝓝[Ici 0] t := by
  rcases hS with rfl | ⟨T, -, rfl⟩
  · exact self_mem_nhdsWithin
  · exact mem_nhdsWithin.2 ⟨Iio T, isOpen_Iio, ht.2, fun τ hτ ↦ ⟨hτ.2, hτ.1⟩⟩

/-- Each point of the space-time slab lies in the closure of its interior. -/
private theorem mem_closure_interior_slabProd {S : Set ℝ} (hS : IsTimeSlab S)
    {t : ℝ} (ht : t ∈ S)
    (x : R2) : (t, x) ∈ closure (interior (S ×ˢ (univ : Set R2))) := by
  rcases hS with rfl | ⟨T, hT, rfl⟩
  · have hsub : Ioi (0 : ℝ) ×ˢ (univ : Set R2) ⊆ interior (Ici 0 ×ˢ univ) :=
      (isOpen_Ioi.prod isOpen_univ).subset_interior_iff.2 (prod_mono Ioi_subset_Ici_self Subset.rfl)
    apply closure_mono hsub
    rw [closure_prod_eq, closure_Ioi]
    exact ⟨ht, by simp⟩
  · have hsub : Ioo (0 : ℝ) T ×ˢ (univ : Set R2) ⊆ interior (Ico 0 T ×ˢ univ) :=
      (isOpen_Ioo.prod isOpen_univ).subset_interior_iff.2 (prod_mono Ioo_subset_Ico_self Subset.rfl)
    apply closure_mono hsub
    rw [closure_prod_eq, closure_Ioo hT.ne]
    exact ⟨⟨ht.1, ht.2.le⟩, by simp⟩

/-- The spatial partial derivative `∂_j` of a slice is the derivative within the slab in direction
`(0, e_j)`. -/
private theorem pd_section_eq {S : Set ℝ} {g : ℝ → R2 → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ)) {t : ℝ} (ht : t ∈ S) (x : R2)
    (j : Fin 2) :
    pd j (g t) x = fderivWithin ℝ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ) (t, x)
      ((0 : ℝ), e j) := by
  have hd : HasFDerivWithinAt (fun z : ℝ × R2 ↦ g z.1 z.2)
      (fderivWithin ℝ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ) (t, x)) (S ×ˢ univ) (t, x) :=
    (hg.differentiableOn (by simp) (t, x) ⟨ht, mem_univ _⟩).hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (fun y : R2 ↦ ((t, y) : ℝ × R2)) (ContinuousLinearMap.inr ℝ ℝ R2)
      univ x := (hasFDerivAt_prodMk_right t x).hasFDerivWithinAt
  have h3 : HasFDerivAt (g t)
      ((fderivWithin ℝ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ) (t, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ R2)) x :=
    (hd.comp x h2 (fun y _ ↦ ⟨ht, mem_univ _⟩)).hasFDerivAt_of_univ
  rw [pd, h3.fderiv]
  simp

/-- A spatial partial derivative of a smooth family on the slab is smooth on the slab. -/
theorem contDiffOn_pd {S : Set ℝ} (hS : IsTimeSlab S) {g : ℝ → R2 → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ)) (j : Fin 2) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pd j (g z.1) z.2) (S ×ˢ univ) := by
  have hD : ContDiffOn ℝ ∞
      (fun z : ℝ × R2 ↦ fderivWithin ℝ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ) z ((0 : ℝ), e j))
      (S ×ˢ univ) :=
    (hg.fderivWithin (uniqueDiffOn_slab_prod hS) (by simp)).clm_apply contDiffOn_const
  refine hD.congr ?_
  rintro ⟨t, x⟩ ⟨ht, -⟩
  exact pd_section_eq hg ht x j

/-- The time curve `τ ↦ g τ x` of a smooth family has the derivative within the slab in direction
`(1, 0)`. -/
theorem hasDerivWithinAt_tsection {S : Set ℝ} {g : ℝ → R2 → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ)) {t : ℝ} (ht : t ∈ S) (x : R2) :
    HasDerivWithinAt (fun τ ↦ g τ x)
      (fderivWithin ℝ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ) (t, x) ((1 : ℝ), (0 : R2))) S t := by
  have hd : HasFDerivWithinAt (fun z : ℝ × R2 ↦ g z.1 z.2)
      (fderivWithin ℝ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ) (t, x)) (S ×ˢ univ) (t, x) :=
    (hg.differentiableOn (by simp) (t, x) ⟨ht, mem_univ _⟩).hasFDerivWithinAt
  have h2 : HasDerivWithinAt (fun τ : ℝ ↦ ((τ, x) : ℝ × R2)) ((1 : ℝ), (0 : R2)) S t :=
    (hasDerivWithinAt_id t S).prodMk (hasDerivWithinAt_const t S x)
  exact hd.comp_hasDerivWithinAt t h2 (fun τ hτ ↦ mk_mem_prod hτ (mem_univ _))

/-- The time derivative `pdt` of a smooth family is its derivative within the slab in direction
`(1, 0)`. -/
theorem pdt_eq_fderivWithin {S : Set ℝ} (hS : IsTimeSlab S) {g : ℝ → R2 → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ)) {t : ℝ} (ht : t ∈ S) (x : R2) :
    pdt g t x = fderivWithin ℝ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ) (t, x)
      ((1 : ℝ), (0 : R2)) := by
  rw [pdt, derivWithin_congr_set (Ici_eventuallyEq_slab hS ht)]
  exact (hasDerivWithinAt_tsection hg ht x).derivWithin
      (slab_uniqueDiffOn hS t ht)

/-- The time derivative of a smooth family on the slab is smooth on the slab. -/
theorem contDiffOn_pdt {S : Set ℝ} (hS : IsTimeSlab S) {g : ℝ → R2 → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pdt g z.1 z.2) (S ×ˢ univ) := by
  have hD : ContDiffOn ℝ ∞
      (fun z : ℝ × R2 ↦ fderivWithin ℝ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ)
        z ((1 : ℝ), (0 : R2)))
      (S ×ˢ univ) :=
    (hg.fderivWithin (uniqueDiffOn_slab_prod hS) (by simp)).clm_apply contDiffOn_const
  refine hD.congr ?_
  rintro ⟨t, x⟩ ⟨ht, -⟩
  exact pdt_eq_fderivWithin hS hg ht x

/-- Two families equal at `x` for all times of the slab have the same time derivative at `x`. -/
theorem pdt_congr {S : Set ℝ} (hS : IsTimeSlab S) {g h : ℝ → R2 → ℝ} {x : R2}
    (heq : ∀ τ ∈ S, g τ x = h τ x) {t : ℝ} (ht : t ∈ S) : pdt g t x = pdt h t x := by
  unfold pdt
  have hev : (fun τ ↦ g τ x) =ᶠ[𝓝[Ici 0] t] (fun τ ↦ h τ x) := by
    filter_upwards [slab_mem_nhdsWithin_Ici hS ht] with τ hτ
    exact heq τ hτ
  exact hev.derivWithin_eq (heq t ht)

/-- A family vanishing at `x` at all times of the slab has zero time derivative there. -/
theorem pdt_eq_zero {S : Set ℝ} (hS : IsTimeSlab S) {g : ℝ → R2 → ℝ} {x : R2}
    (hz : ∀ τ ∈ S, g τ x = 0) {t : ℝ} (ht : t ∈ S) : pdt g t x = 0 := by
  rw [pdt_congr hS (h := fun _ _ ↦ 0) hz ht]
  unfold pdt
  simp

/-- The time derivative of a family odd in space is odd in space. -/
private theorem pdt_odd {S : Set ℝ} (hS : IsTimeSlab S) {g : ℝ → R2 → ℝ}
    (hodd : ∀ τ ∈ S, ∀ y : R2, g τ (-y) = -g τ y) {t : ℝ} (ht : t ∈ S) (x : R2) :
    pdt g t (-x) = -pdt g t x := by
  rw [pdt_congr hS (h := fun τ y ↦ -g τ (-y)) (fun τ hτ ↦ by
    rw [neg_neg]; exact hodd τ hτ x) ht]
  unfold pdt
  simp only [neg_neg]
  exact derivWithin.neg (f := fun τ ↦ g τ x)

/-- The time derivative of a difference of smooth families is the difference of the time
derivatives. -/
private theorem pdt_sub {S : Set ℝ} (hS : IsTimeSlab S) {g h : ℝ → R2 → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ))
    (hh : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ h z.1 z.2) (S ×ˢ univ)) {t : ℝ} (ht : t ∈ S) (x : R2) :
    pdt (fun τ y ↦ g τ y - h τ y) t x = pdt g t x - pdt h t x := by
  have h1 := hasDerivWithinAt_tsection hg ht x
  have h2 := hasDerivWithinAt_tsection hh ht x
  have h3 : HasDerivWithinAt (fun τ ↦ g τ x - h τ x)
      (fderivWithin ℝ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ) (t, x) ((1 : ℝ), (0 : R2))
        - fderivWithin ℝ (fun z : ℝ × R2 ↦ h z.1 z.2) (S ×ˢ univ) (t, x) ((1 : ℝ), (0 : R2))) S t :=
    h1.sub h2
  simp only [pdt, derivWithin_congr_set (Ici_eventuallyEq_slab hS ht)]
  rw [h3.derivWithin (slab_uniqueDiffOn hS t ht),
      h1.derivWithin (slab_uniqueDiffOn hS t ht),
    h2.derivWithin (slab_uniqueDiffOn hS t ht)]

/-- An odd velocity advecting an odd function gives an odd function. -/
private theorem advect_odd {u : R2 → R2} {g : R2 → ℝ} (hu : ∀ y : R2, u (-y) = -u y)
    (hg : ∀ y : R2, g (-y) = -g y) (x : R2) : advect u g (-x) = -advect u g x := by
  simp only [advect, hu, CurlInversion.pd_neg_of_odd hg]
  simp
  ring

/-- The curl of the rotated gradient of a smooth `ψ` is `Δψ`. -/
theorem curl2_perpGrad {ψ : R2 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (x : R2) :
    curl2 (perpGrad ψ) x = Δ ψ x := by
  rw [biotSavart_curl_aux ψ hψ x, curl2]
  have h1 : (fun y ↦ (perpGrad ψ y) 1) = pd 0 ψ := funext fun y ↦ by simp [perpGrad, Mat2.e_apply]
  have h0 : (fun y ↦ (perpGrad ψ y) 0) = fun y ↦ -pd 1 ψ y := funext fun y ↦ by
    simp [perpGrad, Mat2.e_apply]
  rw [h1, h0, pd_neg]
  ring

/-- Coordinate `i` of `substZ` is the material derivative of `u_i` minus `Θ (e₁)_i` minus
`(substFu)_i`. -/
private theorem substZ_apply (φ₀ : R2 → ℝ) (Θ Ψ : ℝ → R2 → ℝ) (t : ℝ)
    (x : R2) (i : Fin 2) :
    (substZ φ₀ Θ Ψ t x) i
      = pdt (fun τ y ↦ (substU Ψ τ y) i) t x + advect (substU Ψ t) (fun y ↦ (substU Ψ t y) i) x
        - Θ t x * (e 1 : R2) i - (substFu φ₀ Θ Ψ t x) i := by
  simp only [substZ, Fin.sum_univ_two]
  fin_cases i <;> simp [Mat2.e_apply]

/-- A spatial partial derivative commutes with the time derivative for a smooth family on the slab.
-/
private theorem pd_pdt_comm {S : Set ℝ} (hS : IsTimeSlab S) {g : ℝ → R2 → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ)) {t : ℝ} (ht : t ∈ S)
    (x : R2) (j : Fin 2) :
    pd j (pdt g t) x = pdt (fun τ y ↦ pd j (g τ) y) t x := by
  have hU : UniqueDiffOn ℝ (S ×ˢ (univ : Set R2)) := uniqueDiffOn_slab_prod hS
  have hz : (t, x) ∈ S ×ˢ (univ : Set R2) := ⟨ht, mem_univ _⟩
  have hG1 : ContDiffOn ℝ ∞
      (fderivWithin ℝ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ)) (S ×ˢ univ) :=
    hg.fderivWithin hU (by simp)
  have hdiff : DifferentiableWithinAt ℝ
      (fderivWithin ℝ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ)) (S ×ˢ univ) (t, x) :=
    hG1.differentiableOn (by simp) (t, x) hz
  have hL : pd j (pdt g t) x
      = fderivWithin ℝ (fderivWithin ℝ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ)) (S ×ˢ univ)
          (t, x) ((0 : ℝ), e j) ((1 : ℝ), (0 : R2)) := by
    rw [pd_section_eq (contDiffOn_pdt hS hg) ht x j]
    have hcongr : fderivWithin ℝ (fun z : ℝ × R2 ↦ pdt g z.1 z.2) (S ×ˢ univ) (t, x)
        = fderivWithin ℝ (fun z : ℝ × R2 ↦
            fderivWithin ℝ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ) z ((1 : ℝ), (0 : R2)))
            (S ×ˢ univ) (t, x) :=
      fderivWithin_congr (fun z hz' ↦ pdt_eq_fderivWithin hS hg hz'.1 z.2)
        (pdt_eq_fderivWithin hS hg ht x)
    rw [hcongr, fderivWithin_clm_apply (hU _ hz) hdiff (differentiableWithinAt_const _)]
    simp
  have hR : pdt (fun τ y ↦ pd j (g τ) y) t x
      = fderivWithin ℝ (fderivWithin ℝ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ)) (S ×ˢ univ)
          (t, x) ((1 : ℝ), (0 : R2)) ((0 : ℝ), e j) := by
    rw [pdt_eq_fderivWithin hS (contDiffOn_pd hS hg j) ht x]
    have hcongr : fderivWithin ℝ (fun z : ℝ × R2 ↦ pd j (g z.1) z.2) (S ×ˢ univ) (t, x)
        = fderivWithin ℝ (fun z : ℝ × R2 ↦
            fderivWithin ℝ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ) z ((0 : ℝ), e j))
            (S ×ˢ univ) (t, x) :=
      fderivWithin_congr (fun z hz' ↦ pd_section_eq hg hz'.1 z.2 j)
        (pd_section_eq hg ht x j)
    rw [hcongr, fderivWithin_clm_apply (hU _ hz) hdiff (differentiableWithinAt_const _)]
    simp
  have hsymm : IsSymmSndFDerivWithinAt ℝ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ) (t, x) :=
    (hg (t, x) hz).isSymmSndFDerivWithinAt
      (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
      hU (mem_closure_interior_slabProd hS ht x) hz
  rw [hL, hR]
  exact hsymm _ _

/-- The advection term `u · ∇u_i` is smooth on the slab when `u` is. -/
private theorem advect_contDiffOn {S : Set ℝ} (hS : IsTimeSlab S) {Ψ : ℝ → R2 → ℝ}
    (hu : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (substU Ψ z.1 z.2) i) (S ×ˢ univ))
    (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ advect (substU Ψ z.1) (fun y ↦ (substU Ψ z.1 y) i) z.2)
      (S ×ˢ univ) := by
  unfold advect
  exact ((hu 0).mul (contDiffOn_pd hS (g := fun τ y ↦ (substU Ψ τ y) i) (hu i) 0)).add
    ((hu 1).mul (contDiffOn_pd hS (g := fun τ y ↦ (substU Ψ τ y) i) (hu i) 1))

/-- Each coordinate of `substZ` is smooth on the slab when `Θ`, `u` and `substFu` are. -/
private theorem substZ_contDiffOn {S : Set ℝ} (hS : IsTimeSlab S) {φ₀ : R2 → ℝ}
    {Θ Ψ : ℝ → R2 → ℝ}
    (hΘ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Θ z.1 z.2) (S ×ˢ univ))
    (hu : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (substU Ψ z.1 z.2) i) (S ×ˢ univ))
    (hfu : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (substFu φ₀ Θ Ψ z.1 z.2) i) (S ×ˢ univ))
    (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (substZ φ₀ Θ Ψ z.1 z.2) i) (S ×ˢ univ) := by
  have h : (fun z : ℝ × R2 ↦ (substZ φ₀ Θ Ψ z.1 z.2) i)
      = fun z : ℝ × R2 ↦ pdt (fun τ y ↦ (substU Ψ τ y) i) z.1 z.2
          + advect (substU Ψ z.1) (fun y ↦ (substU Ψ z.1 y) i) z.2
          - Θ z.1 z.2 * (e 1 : R2) i - (substFu φ₀ Θ Ψ z.1 z.2) i :=
    funext fun z ↦ substZ_apply φ₀ Θ Ψ z.1 z.2 i
  rw [h]
  exact (((contDiffOn_pdt hS (hu i)).add (advect_contDiffOn hS hu i)).sub
    (hΘ.mul contDiffOn_const)).sub (hfu i)

/-- `substZ` vanishes outside radius `R` when `u`, `Θ` and `substFu` do. -/
private theorem substZ_eq_zero {S : Set ℝ} (hS : IsTimeSlab S) {φ₀ : R2 → ℝ}
    {Θ Ψ : ℝ → R2 → ℝ} {R : ℝ}
    (hu0 : ∀ τ ∈ S, ∀ y : R2, R ≤ ‖y‖ → substU Ψ τ y = 0)
    (hΘ0 : ∀ τ ∈ S, ∀ y : R2, R ≤ ‖y‖ → Θ τ y = 0)
    (hfu0 : ∀ τ ∈ S, ∀ y : R2, R < ‖y‖ → substFu φ₀ Θ Ψ τ y = 0)
    {t : ℝ} (ht : t ∈ S) {x : R2} (hx : R < ‖x‖) : substZ φ₀ Θ Ψ t x = 0 := by
  ext i
  rw [substZ_apply]
  have h1 : pdt (fun τ y ↦ (substU Ψ τ y) i) t x = 0 :=
    pdt_eq_zero hS (fun τ hτ ↦ by simp [hu0 τ hτ x hx.le]) ht
  rw [h1, advect, hu0 t ht x hx.le, hΘ0 t ht x hx.le, hfu0 t ht x hx]
  simp

/-- `substZ` is odd when `u`, `Θ` and `substFu` are. -/
private theorem substZ_odd {S : Set ℝ} (hS : IsTimeSlab S) {φ₀ : R2 → ℝ}
    {Θ Ψ : ℝ → R2 → ℝ}
    (huo : ∀ τ ∈ S, ∀ y : R2, substU Ψ τ (-y) = -substU Ψ τ y)
    (hΘo : ∀ τ ∈ S, ∀ y : R2, Θ τ (-y) = -Θ τ y)
    (hfuo : ∀ τ ∈ S, ∀ y : R2, substFu φ₀ Θ Ψ τ (-y) = -substFu φ₀ Θ Ψ τ y)
    {t : ℝ} (ht : t ∈ S) (x : R2) : substZ φ₀ Θ Ψ t (-x) = -substZ φ₀ Θ Ψ t x := by
  ext i
  have hci : ∀ τ ∈ S, ∀ y : R2, (substU Ψ τ (-y)) i = -(substU Ψ τ y) i := fun τ hτ y ↦ by cas
  have h1 : pdt (fun τ y ↦ (substU Ψ τ y) i) t (-x) = -pdt (fun τ y ↦ (substU Ψ τ y) i) t x :=
    pdt_odd hS hci ht x
  have h2 := advect_odd (g := fun y ↦ (substU Ψ t y) i) (huo t ht) (hci t ht) x
  have h3 : (substFu φ₀ Θ Ψ t (-x)) i = -(substFu φ₀ Θ Ψ t x) i := by cas
  have h4 : (-substZ φ₀ Θ Ψ t x) i = -((substZ φ₀ Θ Ψ t x) i) := rfl
  rw [h4, substZ_apply, substZ_apply, h1, h2, hΘo t ht x, h3]
  ring

/-- `substZ` is curl free: the curl of the material derivative of `u` is the material derivative of
`ΔΨ` by Lemma 3.2 (iii), and it cancels against `∂₀ Θ` and `curl substFu = Romega`. -/
private theorem curl_substZ {S : Set ℝ} (hS : IsTimeSlab S) {φ₀ : R2 → ℝ}
    {Θ Ψ : ℝ → R2 → ℝ}
    (hΨ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Ψ z.1 z.2) (S ×ˢ univ))
    (hΘ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Θ z.1 z.2) (S ×ˢ univ))
    (hu : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (substU Ψ z.1 z.2) i) (S ×ˢ univ))
    (hfu : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (substFu φ₀ Θ Ψ z.1 z.2) i) (S ×ˢ univ))
    (hdiv : ∀ τ ∈ S, ∀ y : R2, div2 (substU Ψ τ) y = 0)
    (hcurl : ∀ τ ∈ S, ∀ y : R2, curl2 (substFu φ₀ Θ Ψ τ) y = Romega Θ Ψ τ y)
    {t : ℝ} (ht : t ∈ S) (x : R2) :
    curl2 (substZ φ₀ Θ Ψ t) x = 0 := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have dA : ∀ i : Fin 2, DifferentiableAt ℝ (pdt (fun τ y ↦ (substU Ψ τ y) i) t) x := fun i ↦
    ((contDiff_time_slice (g := pdt (fun τ y ↦ (substU Ψ τ y) i))
      (contDiffOn_pdt hS (hu i))
      ht).differentiable hne).differentiableAt
  have dB : ∀ i : Fin 2,
      DifferentiableAt ℝ (advect (substU Ψ t) (fun y ↦ (substU Ψ t y) i)) x := fun i ↦
    ((contDiff_time_slice (g := fun τ y ↦
      advect (substU Ψ τ) (fun y' ↦ (substU Ψ τ y') i) y)
      (advect_contDiffOn hS hu i) ht).differentiable hne).differentiableAt
  have dΘ : DifferentiableAt ℝ (Θ t) x :=
    ((contDiff_time_slice hΘ ht).differentiable hne).differentiableAt
  have dF : ∀ i : Fin 2, DifferentiableAt ℝ (fun y ↦ (substFu φ₀ Θ Ψ t y) i) x := fun i ↦
    ((contDiff_time_slice (g := fun τ y ↦ (substFu φ₀ Θ Ψ τ y) i) (hfu i) ht).differentiable
      hne).differentiableAt
  have hZ1 : (fun y ↦ (substZ φ₀ Θ Ψ t y) 1) = fun y ↦
      (pdt (fun τ y ↦ (substU Ψ τ y) 1) t y + advect (substU Ψ t) (fun y ↦ (substU Ψ t y) 1) y
        - Θ t y) - (substFu φ₀ Θ Ψ t y) 1 := by
    funext y
    rw [substZ_apply]
    simp [Mat2.e_apply]
  have hZ0 : (fun y ↦ (substZ φ₀ Θ Ψ t y) 0) = fun y ↦
      (pdt (fun τ y ↦ (substU Ψ τ y) 0) t y + advect (substU Ψ t) (fun y ↦ (substU Ψ t y) 0) y)
        - (substFu φ₀ Θ Ψ t y) 0 := by
    funext y
    rw [substZ_apply]
    simp [Mat2.e_apply]
  have hA : pd 0 (pdt (fun τ y ↦ (substU Ψ τ y) 1) t) x -
      pd 1 (pdt (fun τ y ↦ (substU Ψ τ y) 0) t) x
      = pdt (fun τ y ↦ Δ (Ψ τ) y) t x := by
    rw [pd_pdt_comm hS (g := fun τ y ↦ (substU Ψ τ y) 1) (hu 1) ht x 0,
      pd_pdt_comm hS (g := fun τ y ↦ (substU Ψ τ y) 0) (hu 0) ht x 1,
      ← pdt_sub hS (contDiffOn_pd hS
        (g := fun τ y ↦ (substU Ψ τ y) 1) (hu 1) 0)
        (contDiffOn_pd hS (g := fun τ y ↦ (substU Ψ τ y) 0) (hu 0) 1) ht x]
    refine pdt_congr hS (fun τ hτ ↦ ?_) ht
    exact curl2_perpGrad (contDiff_time_slice hΨ hτ) x
  have hu2 : ContDiff ℝ 2 (substU Ψ t) := by
    rw [contDiff_euclidean]
    intro i
    exact (contDiff_time_slice (g := fun τ y ↦ (substU Ψ τ y) i) (hu i) ht).of_le
      (by exact WithTop.coe_le_coe.mpr le_top)
  have hB : pd 0 (advect (substU Ψ t) (fun y ↦ (substU Ψ t y) 1)) x
        - pd 1 (advect (substU Ψ t) (fun y ↦ (substU Ψ t y) 0)) x
      = advect (substU Ψ t) (fun y ↦ Δ (Ψ t) y) x := by
    have h := CurlAdvectionStatement.proof (substU Ψ t) hu2 (hdiv t ht) x
    have hc1 : (fun y ↦ (∑ i : Fin 2, advect (substU Ψ t) (fun y' ↦ (substU Ψ t y') i) y • e i) 1)
        = advect (substU Ψ t) (fun y ↦ (substU Ψ t y) 1) := by
      funext y
      simp [Fin.sum_univ_two, Mat2.e_apply]
    have hc0 : (fun y ↦ (∑ i : Fin 2, advect (substU Ψ t) (fun y' ↦ (substU Ψ t y') i) y • e i) 0)
        = advect (substU Ψ t) (fun y ↦ (substU Ψ t y) 0) := by
      funext y
      simp [Fin.sum_univ_two, Mat2.e_apply]
    have hω : curl2 (substU Ψ t) = fun y ↦ Δ (Ψ t) y :=
      funext fun y ↦ curl2_perpGrad (contDiff_time_slice hΨ ht) y
    rw [curl2, hc1, hc0, hω] at h
    exact h
  have hD : pd 0 (fun y ↦ (substFu φ₀ Θ Ψ t y) 1) x - pd 1 (fun y ↦ (substFu φ₀ Θ Ψ t y) 0) x
      = pdt (fun τ y ↦ Δ (Ψ τ) y) t x + advect (substU Ψ t) (fun y ↦ Δ (Ψ t) y) x -
        pd 0 (Θ t) x := by
    have h := hcurl t ht x
    rw [curl2, Romega] at h
    exact h
  have d1 : DifferentiableAt ℝ (fun y ↦ pdt (fun τ y ↦ (substU Ψ τ y) 1) t y
      + advect (substU Ψ t) (fun y ↦ (substU Ψ t y) 1) y) x := (dA 1).add (dB 1)
  have d1' : DifferentiableAt ℝ (fun y ↦ pdt (fun τ y ↦ (substU Ψ τ y) 1) t y
      + advect (substU Ψ t) (fun y ↦ (substU Ψ t y) 1) y - Θ t y) x := d1.sub dΘ
  have d0 : DifferentiableAt ℝ (fun y ↦ pdt (fun τ y ↦ (substU Ψ τ y) 0) t y
      + advect (substU Ψ t) (fun y ↦ (substU Ψ t y) 0) y) x := (dA 0).add (dB 0)
  have e1 : pd 0 (fun y ↦ (substZ φ₀ Θ Ψ t y) 1) x
      = pd 0 (pdt (fun τ y ↦ (substU Ψ τ y) 1) t) x
        + pd 0 (advect (substU Ψ t) (fun y ↦ (substU Ψ t y) 1)) x - pd 0 (Θ t) x
        - pd 0 (fun y ↦ (substFu φ₀ Θ Ψ t y) 1) x := by
    rw [hZ1, pd_sub d1' (dF 1), pd_sub d1 dΘ, pd_add (dA 1) (dB 1)]
  have e0 : pd 1 (fun y ↦ (substZ φ₀ Θ Ψ t y) 0) x
      = pd 1 (pdt (fun τ y ↦ (substU Ψ τ y) 0) t) x
        + pd 1 (advect (substU Ψ t) (fun y ↦ (substU Ψ t y) 0)) x
        - pd 1 (fun y ↦ (substFu φ₀ Θ Ψ t y) 0) x := by
    rw [hZ0, pd_sub d0 (dF 0), pd_add (dA 0) (dB 0)]
  rw [curl2, e1, e0]
  linarith [hA, hB, hD]

/-- The exterior `{|x| > R}` of a disc is open. -/
private theorem isOpen_normGt (R : ℝ) : IsOpen {x : R2 | R < ‖x‖} :=
  isOpen_lt continuous_const continuous_norm

/-- The exterior `{|x| > R}` of a disc with `R ≥ 0` is preconnected, so a function with zero
gradient there is constant. -/
private theorem isPreconnected_normGt (R : ℝ) (hR : 0 ≤ R) :
    IsPreconnected {x : R2 | R < ‖x‖} := by
  have hrank : 1 < Module.rank ℝ R2 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
    norm_num
  have hsph : IsPathConnected (Metric.sphere (0 : R2) 1) :=
    isPathConnected_sphere hrank 0 zero_le_one
  have hray : IsPathConnected (Ioi R) := (convex_Ioi R).isPathConnected ⟨R + 1, by simp⟩
  have hprod : IsPathConnected (Metric.sphere (0 : R2) 1 ×ˢ Ioi R) := hsph.prod hray
  have hcont : Continuous (fun p : R2 × ℝ ↦ p.2 • p.1) := continuous_snd.smul continuous_fst
  have himg : (fun p : R2 × ℝ ↦ p.2 • p.1) '' (Metric.sphere (0 : R2) 1 ×ˢ Ioi R)
      = {x : R2 | R < ‖x‖} := by
    ext x
    simp only [mem_image, mem_prod, mem_sphere_iff_norm, sub_zero, mem_Ioi,
        mem_ofPred_eq, Prod.exists]
    constructor
    · rintro ⟨v, r, ⟨hv, hr⟩, rfl⟩
      rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos (lt_of_le_of_lt hR hr)]
      exact hr
    · intro hx
      have hx0 : 0 < ‖x‖ := lt_of_le_of_lt hR hx
      refine ⟨‖x‖⁻¹ • x, ‖x‖, ⟨?_, hx⟩, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne']
      · rw [smul_smul, mul_inv_cancel₀ hx0.ne', one_smul]
  rw [← himg]
  exact ((hprod.image' hcont.continuousOn)).isConnected.isPreconnected

/-- The primitive `primQ Z` of an odd field is even. -/
private theorem primQ_even {Z : R2 → R2} (hZ : ∀ y : R2, Z (-y) = -Z y) (x : R2) :
    primQ Z (-x) = primQ Z x := by
  unfold primQ
  refine intervalIntegral.integral_congr (fun ς _ ↦ ?_)
  simp only [smul_neg, hZ, inner_neg_left, inner_neg_right, neg_neg]

end SubstPressureStatement

/-- Proposition 3.3 (c), from parts (a) and (b), with Lemma 3.2 (ii) and (iii)
(`CurlFreePrimitiveStatement.proof`, `CurlAdvectionStatement.proof`). Under `SubstData`,
`substZ` is odd, smooth, zero outside radius `R` and curl free, and the pressure
`substP = -primQ substZ` is smooth, even, zero at `0`, has `∂_i substP = -(substZ)_i`, and takes one
value outside radius `R`. -/
theorem SubstPressureStatement.proof (ha : SubstVelocityStatement)
    (hb : SubstForcesStatement) : SubstPressureStatement := by
  intro S φ₀ Θ Ψ R hD
  have hD' := hD
  obtain ⟨hS, -, hΘs, hΨs, hΘodd, -, hR, hvan⟩ := hD'
  obtain ⟨hu_s, hu_odd, hu_div, hu_van, -, -, -, -⟩ := ha S φ₀ Θ Ψ R hD
  obtain ⟨-, -, -, -, -, -, -, hfu_odd, hfu_s, hfu_van, hfu_curl, -⟩ := hb S φ₀ Θ Ψ R hD
  obtain ⟨hii1, hii2⟩ := CurlFreePrimitiveStatement.proof
  have hZs : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (substZ φ₀ Θ Ψ z.1 z.2) i) (S ×ˢ univ) :=
    Planar.SubstPressureStatement.substZ_contDiffOn hS hΘs hu_s hfu_s
  have hZodd : ∀ t ∈ S, ∀ x : R2, substZ φ₀ Θ Ψ t (-x) = -substZ φ₀ Θ Ψ t x :=
    fun t ht x ↦ Planar.SubstPressureStatement.substZ_odd hS hu_odd hΘodd hfu_odd ht x
  have hZ0 : ∀ t ∈ S, ∀ x : R2, R < ‖x‖ → substZ φ₀ Θ Ψ t x = 0 :=
    fun t ht x hx ↦ Planar.SubstPressureStatement.substZ_eq_zero hS hu_van
      (fun τ hτ y hy ↦ (hvan τ hτ y hy).1)
      hfu_van ht hx
  have hcurl : ∀ t ∈ S, ∀ x : R2, curl2 (substZ φ₀ Θ Ψ t) x = 0 :=
    fun t ht x ↦ Planar.SubstPressureStatement.curl_substZ hS hΨs hΘs hu_s hfu_s hu_div
      hfu_curl ht x
  have hZvec : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ substZ φ₀ Θ Ψ z.1 z.2) (S ×ˢ univ) :=
    contDiffOn_euclidean.2 hZs
  have hZ1 : ∀ t ∈ S, ContDiff ℝ 1 (substZ φ₀ Θ Ψ t) := fun t ht ↦
    contDiff_euclidean.2 fun i ↦
      (contDiff_time_slice (g := fun τ y ↦
        (substZ φ₀ Θ Ψ τ y) i) (hZs i) ht).of_le
        (by exact WithTop.coe_le_coe.mpr le_top)
  have hsym : ∀ t ∈ S, ∀ x : R2,
      pd 0 (fun y ↦ (substZ φ₀ Θ Ψ t y) 1) x = pd 1 (fun y ↦ (substZ φ₀ Θ Ψ t y) 0) x :=
    fun t ht x ↦ sub_eq_zero.1 (hcurl t ht x)
  have hgrad : ∀ t ∈ S, ∀ x : R2, ∀ i : Fin 2,
      pd i (substP φ₀ Θ Ψ t) x = -(substZ φ₀ Θ Ψ t x) i := fun t ht x i ↦ by
    obtain ⟨-, hg, -⟩ := hii1 (substZ φ₀ Θ Ψ t) (hZ1 t ht) (hsym t ht)
    rw [show substP φ₀ Θ Ψ t = fun y ↦ -primQ (substZ φ₀ Θ Ψ t) y from rfl,
      pd_neg, hg x i]
  have hPdiff : ∀ t ∈ S, Differentiable ℝ (substP φ₀ Θ Ψ t) := fun t ht ↦ by
    obtain ⟨hd, -, -⟩ := hii1 (substZ φ₀ Θ Ψ t) (hZ1 t ht) (hsym t ht)
    rw [show substP φ₀ Θ Ψ t = fun y ↦ -primQ (substZ φ₀ Θ Ψ t) y from rfl]
    exact hd.neg
  refine ⟨hZodd, hZs, hZ0, hcurl, ?_, ?_, ?_, hgrad, ?_⟩
  · rw [show (fun z : ℝ × R2 ↦ substP φ₀ Θ Ψ z.1 z.2)
        = fun z : ℝ × R2 ↦ -primQ (substZ φ₀ Θ Ψ z.1) z.2 from rfl]
    exact (hii2 S ⊤ (substZ φ₀ Θ Ψ) hS hZvec).neg
  · intro t ht x
    change -primQ (substZ φ₀ Θ Ψ t) (-x) = -primQ (substZ φ₀ Θ Ψ t) x
    rw [Planar.SubstPressureStatement.primQ_even (hZodd t ht)]
  · intro t _
    change -primQ (substZ φ₀ Θ Ψ t) 0 = 0
    rw [Planar.CurlFreePrimitiveStatement.l32ii_primQ_zero, neg_zero]
  · intro t ht x y hx hy
    have hR0 : 0 ≤ R := by linarith
    refine (Planar.SubstPressureStatement.isOpen_normGt R).is_const_of_fderiv_eq_zero
      (Planar.SubstPressureStatement.isPreconnected_normGt R hR0)
        (hPdiff t ht).differentiableOn ?_ hx hy
    intro z hz
    change fderiv ℝ (substP φ₀ Θ Ψ t) z = 0
    apply BoussinesqBlowup.Layer.clm_eq_zero_of_apply_e
    · change pd 0 (substP φ₀ Θ Ψ t) z = 0
      rw [hgrad t ht z 0, hZ0 t ht z hz]
      simp
    · change pd 1 (substP φ₀ Θ Ψ t) z = 0
      rw [hgrad t ht z 1, hZ0 t ht z hz]
      simp

end AffineCore.Planar
