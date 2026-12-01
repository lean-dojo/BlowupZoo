/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Framework.Classes

public import AffineCore.Cascade.Statement.Levels
import AffineCore.Cascade.Construction.LevelExpansionTerms
import AffineCore.Cascade.Construction.LevelExpansionSums
import AffineCore.Cascade.Construction.LevelSettingFacets

/-!
# Lemma 5.5: the residual of a truncated layer

In the level setting, the owned residuals `Etheta` and `Eomega` of the level sum truncated at `J`
are, at times of the frame, the ramp terms plus the means of the sources of levels `1..J` plus the
sources of levels `J+1..2J+4` (`LevelExpansionStatement.proof`). The ramp terms are `w'` times the
level zero profile, and on the slab the transported Laplacian `DeltaNMAt` of the stream sum is
`N² κ ∂_s² + N D1 + ΔM` in the layer coefficients.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Cascade

namespace LevelExpansionStatement

open AffineCore.Construction.Cascade.GoodFunctions
open AffineCore.Construction.Cascade.LevelExpansionCore
open AffineCore.CascadeClasses

/-- The ramp terms: on the frame, `SthetaRamp = w' Θ F(s) f(a/ℓ)` and
`SomegaRamp = w' (N/σ) Ω̂ F'(s) f(a/ℓ)`, from the level setting. -/
theorem tail {D : CascadeClasses.Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ G : ℝ → BoussinesqBlowup.R2} {w Θ Ωh PΘ PΩ F : ℝ → ℝ} {f : BoussinesqBlowup.R2 → ℝ}
    {ah bh : ℝ → ℝ}
    {J : ℕ} {Y : ℕ → LevelPair} (h : LevelSetting D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh J Y) :
    (∀ z ∈ D.slab, z.1 ∈ D.I →
        SthetaRamp L Y z = deriv w z.1 * Θ z.1 * F z.2.1 * gLift D.ell f z ∧
        SomegaRamp L Y z
          = deriv w z.1 * (L.N / L.sigma * Ωh z.1) * deriv F z.2.1 * gLift D.ell f z) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ J → ∀ z ∈ D.slab, z.1 ∈ D.I →
        CascadeClasses.dd CascadeClasses.Ltr.t.vec (lvV Y n) z
            + L.N * L.c1 z.1 * CascadeClasses.dd CascadeClasses.Ltr.s.vec (PsiLv L Y n) z
          = -(CascadeClasses.Pne (Stheta L (truncLv Y (J + 1)) n) z) ∧
        CascadeClasses.dd CascadeClasses.Ltr.t.vec (fun y ↦ L.N ^ 2 * L.kap y.1 *
              CascadeClasses.dd CascadeClasses.Ltr.s.vec
                (CascadeClasses.dd CascadeClasses.Ltr.s.vec (PsiLv L Y n)) y) z
            - L.N * L.c2 z.1 * CascadeClasses.dd CascadeClasses.Ltr.s.vec (lvV Y n) z
          = -(CascadeClasses.Pne (Somega L (truncLv Y (J + 1)) n) z)) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ J → ∀ z ∈ D.slab,
        CascadeClasses.smean (lvV Y n) z = 0 ∧ CascadeClasses.smean (lvW Y n) z = 0 ∧
          CascadeClasses.smean (PsiLv L Y n) z = 0) ∧
    (∀ q : ℕ, 1 ≤ q → ∀ z ∈ D.slab, z.1 ∈ D.I →
        calZ L (truncLv Y (J + 1)) q z = L.sigma / L.N * Zflat L (truncLv Y (J + 1)) q z) := by
  refine ⟨fun z _ hzI ↦ ⟨ramp_theta h hzI, ramp_omega h hzI⟩, ?_, smean_level_eq_zero h,
    fun q hq z hz _ ↦ calZ_eq_Zflat h hq hz⟩
  intro n hn1 hnJ z _ hzI
  have hlt : n < J + 1 := by omega
  rw [← lvV_truncLv_of_lt (Y := Y) hlt, ← PsiLv_truncLv_of_lt L (Y := Y) hlt]
  exact ⟨principal_theta h hn1 hnJ hzI, principal_omega h hn1 hnJ hzI⟩

/-- On the slab, the transported Laplacian `DeltaNMAt` of the truncated stream sum equals
`N² κ ∂_s² + N D1 + ΔM` of it, written with the layer coefficients `κ`, `c_p` and `C_m`. -/
private theorem carrier_agree {D : CascadeClasses.Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ G : ℝ → BoussinesqBlowup.R2} {w Θ Ωh PΘ PΩ F : ℝ → ℝ} {f : BoussinesqBlowup.R2 → ℝ}
    {ah bh : ℝ → ℝ}
    {J : ℕ} {Y : ℕ → LevelPair} (h : LevelSetting D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh J Y) :
    EqOn
      (fun y ↦ TwoScale.DeltaNMAt L.N (Minv y.1) L.p (levelSum (PsiLv L (truncLv Y (J + 1))) J) y)
      (fun y ↦ L.N ^ 2 * L.kap y.1 * CascadeClasses.dd Ltr.s.vec
          (CascadeClasses.dd Ltr.s.vec (levelSum (PsiLv L (truncLv Y (J + 1))) J)) y
        + L.N * CascadeClasses.D1 L.cp (levelSum (PsiLv L (truncLv Y (J + 1))) J) y
        + CascadeClasses.DeltaM L.Cm (levelSum (PsiLv L (truncLv Y (J + 1))) J) y) D.slab := by
  have hL := coeffsOK_of_setting h
  have hY := niceFamily_trunc h
  intro y hy
  rcases lt_or_ge y.1 D.tin with hlt | hge
  · have hW : IsOpen {x : CascadeClasses.P3 | x ∈ D.slab ∧ x.1 < D.tin} :=
      D.isOpen_slab.inter (isOpen_lt continuous_fst continuous_const)
    have h0 : ∀ x ∈ {x : CascadeClasses.P3 | x ∈ D.slab ∧ x.1 < D.tin},
        levelSum (PsiLv L (truncLv Y (J + 1))) J x = 0 := by
      intro x hx
      change ∑ n ∈ Finset.range (J + 1), PsiLv L (truncLv Y (J + 1)) n x = 0
      exact Finset.sum_eq_zero (fun n _ ↦ (Good.PsiLv hL hY n).early x hx.2.le)
    exact AffineCore.Construction.Cascade.LevelExpansionSums.DeltaNMAt_eqOn_of_vanish L Minv hW h0
      ⟨hy, hlt⟩
  · have hyI : y.1 ∈ D.I := ⟨hge, hy.2⟩
    obtain ⟨hζ, hkap, hco, -⟩ := LevelDataOK.onI h.1 y.1 hyI
    refine AffineCore.Construction.Cascade.LevelExpansionSums.DeltaNMAt_apply_of_coeffs L Minv _ ?_
      (fun k ↦ ((hco k).1).symm) (fun k l ↦ ((hco k).2.2.2 l).symm)
    rw [TwoScale.kappaOf, ← hζ, hkap]

/-- The temperature residual identity at one point of the frame: `Etheta` of the truncated sums
equals the ramp term plus the means of the sources of levels `1..J` plus the sources above `J`. -/
theorem head {D : CascadeClasses.Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ G : ℝ → BoussinesqBlowup.R2} {w Θ Ωh PΘ PΩ F : ℝ → ℝ} {f : BoussinesqBlowup.R2 → ℝ}
    {ah bh : ℝ → ℝ}
    {J : ℕ} {Y : ℕ → LevelPair} (h : LevelSetting D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh J Y)
    {z : CascadeClasses.P3} (hzI : z.1 ∈ D.I) :
    Planar.Etheta L.N M Minv L.p G (levelSum (lvV Y) J) (levelSum (PsiLv L Y) J) z
        = SthetaRamp L Y z
          + ∑ n ∈ Finset.Icc 1 J, CascadeClasses.smean (Stheta L (truncLv Y (J + 1)) n) z
          + ∑ g ∈ Finset.Ioc J (2 * J + 4), Stheta L (truncLv Y (J + 1)) g z ∧
      Planar.Eomega L.N Minv L.p (levelSum (lvV Y) J) (levelSum (PsiLv L Y) J) z
        = SomegaRamp L Y z
          + ∑ n ∈ Finset.Icc 1 J, CascadeClasses.smean (Somega L (truncLv Y (J + 1)) n) z
          + ∑ g ∈ Finset.Ioc J (2 * J + 4), Somega L (truncLv Y (J + 1)) g z := by
  have hz : z ∈ D.slab := D.mem_slab_of_I hzI
  have hL := coeffsOK_of_setting h
  have hY := niceFamily_trunc h
  have hJ : 0 < J + 1 := Nat.succ_pos J
  obtain ⟨hζ, -, hco, hc1, hc2, -⟩ := LevelDataOK.onI h.1 z.1 hzI
  have hV : ∀ j, ContDiffOn ℝ ∞ (lvV (truncLv Y (J + 1)) j) D.slab := fun j ↦ (hY j).1.smooth
  have hP : ∀ j, ContDiffOn ℝ ∞ (PsiLv L (truncLv Y (J + 1)) j) D.slab := fun j ↦
    (Good.PsiLv hL hY j).smooth
  have hV0 : ∀ j, J < j → lvV (truncLv Y (J + 1)) j = fun _ ↦ 0 := fun j hj ↦
    lvV_truncLv_of_ge (by omega)
  have hP0 : ∀ j, J < j → PsiLv L (truncLv Y (J + 1)) j = fun _ ↦ 0 := fun j hj ↦
    PsiLv_truncLv_of_ge L (by omega)
  have hc1' : inner ℝ (Mat2.perp (TwoScale.covec (Minv z.1) L.p)) (G z.1) = L.c1 z.1 := by
    rw [hc1, hζ]; rfl
  have hGt : ∀ k, (TwoScale.gTilde (M z.1) (G z.1)) k = L.Gt k z.1 := fun k ↦ ((hco k).2.1).symm
  have hc2' : (TwoScale.covec (Minv z.1) L.p) 0 = L.c2 z.1 := by rw [hc2, hζ]
  have he1 : ∀ k, (TwoScale.eTilde (Minv z.1) 0) k = L.e1t k z.1 := fun k ↦ ((hco k).2.2.1).symm
  rw [← levelSum_truncLv_V Y J, ← levelSum_truncLv_Psi L Y J, ← SthetaRamp_truncLv L Y hJ,
    ← SomegaRamp_truncLv L Y hJ]
  refine ⟨?_, ?_⟩
  · exact AffineCore.Construction.Cascade.LevelExpansionSums.Etheta_graded (D := D) M Minv G hV hP
      hV0 hP0 hz hc1' hGt (fun n hn1 hnJ ↦ principal_theta h hn1 hnJ hzI)
  · exact AffineCore.Construction.Cascade.LevelExpansionSums.Eomega_graded (D := D) Minv hL.1
      (fun k ↦ (hL.2.2.1 k).1) (fun k l ↦ (hL.2.2.1 k).2.2.2 l) hV hP hV0 hP0 hz
      D.isOpen_slab hz (carrier_agree h) hc2' he1
      (fun n hn1 hnJ ↦ principal_omega h hn1 hnJ hzI)

end LevelExpansionStatement

/-- Lemma 5.5. Under `LevelSetting`, at every point of the slab with time in the frame interval,
both owned residuals of the truncated level sums are the ramp term plus the level means for `1..J`
plus the sources of levels `J+1..2J+4`. -/
theorem LevelExpansionStatement.proof : LevelExpansionStatement := by
  intro D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh J Y h
  exact ⟨fun z _ hzI ↦ Cascade.LevelExpansionStatement.head h hzI,
      Cascade.LevelExpansionStatement.tail h⟩

end AffineCore.Cascade
