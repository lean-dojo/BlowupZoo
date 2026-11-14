/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Construction.Prop57iSupportAux

public import AffineCore.Cascade.Construction.CascadeIForcesAux
import AffineCore.Cascade.Construction.HypFacets
import AffineCore.Cascade.Construction.LevelSettingFacets

/-!
# Planting and support of the layer forces at a stage

In a level setting of stage `m`, all levels vanish before planting and for `|a| > ℓ`, and so do
their sums. Hence the temperature force `layerFTheta`, the vorticity residual `layerE` and the
velocity force `layerFu` vanish up to the planting time (`forces_planted`), the first two vanish
outside the tube (`forces_zero_off_tube`), and `layerE` vanishes outside the ball of radius `1/4`
(`layerE_zero_off_quarter`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.CascadeIForcesStageAux

open BoussinesqBlowup AffineCore.CascadeClasses AffineCore.TwoScale AffineCore.Cascade
open AffineCore.Construction.Cascade.CascadeIForcesAux

/-- In a level setting, every level up to `J` vanishes before planting. -/
private theorem levels_earlyT {D : Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2} {ζ : ℝ → R2}
    {G : ℝ → R2} {w Θ Ωh PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ} {f : R2 → ℝ} {ah bh : ℝ → ℝ} {J : ℕ}
    {Y : ℕ → LevelPair} (hset : LevelSetting D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh J Y) :
    ∀ n, n ≤ J → CascadeClasses.Early D.tin (lvV Y n) ∧ CascadeClasses.Early D.tin (lvW Y n) := by
  have hdata := hset.data
  have heqs := hset.family.eqs
  refine earlyT_lv_levels (L := L) ⟨?_, ?_⟩ heqs.solves
  · rw [heqs.level0V]; exact earlyT_prod (fun t ht ↦ (hdata.products_zero t ht).1) F _
  · rw [heqs.level0W]; exact earlyT_prod (fun t ht ↦ (hdata.products_zero t ht).2) F _

/-- In a level setting, every level up to `J` vanishes for `|a| > ℓ`. -/
theorem levels_offA {D : Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2} {ζ : ℝ → R2}
    {G : ℝ → R2} {w Θ Ωh PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ} {f : R2 → ℝ} {ah bh : ℝ → ℝ} {J : ℕ}
    {Y : ℕ → LevelPair} (hset : LevelSetting D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh J Y) :
    ∀ n, n ≤ J → CascadeClasses.OffTube D.ell (lvV Y n) ∧
    CascadeClasses.OffTube D.ell (lvW Y n) := by
  have hdata := hset.data
  have heqs := hset.family.eqs
  refine offA_lv_levels (L := L) hdata.ah_smooth hdata.bh_smooth ⟨?_, ?_⟩ heqs.solves
  · rw [heqs.level0V]; exact offA_lv_prod_off D hdata.f_zero PΘ F
  · rw [heqs.level0W]; exact offA_lv_prod_off D hdata.f_zero PΩ F

/-- The summed temperature vanishes before planting. -/
theorem sumV_earlyT {D : Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2} {ζ : ℝ → R2}
    {G : ℝ → R2} {w Θ Ωh PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ} {f : R2 → ℝ} {ah bh : ℝ → ℝ} {J : ℕ}
    {Y : ℕ → LevelPair} (hset : LevelSetting D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh J Y) :
    CascadeClasses.Early D.tin (Fields.sumUpTo J (lvV Y)) :=
  earlyT_sumUpTo fun n hn ↦ (levels_earlyT hset n hn).1

/-- The summed stream function vanishes before planting. -/
theorem sumPsi_earlyT {D : Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2} {ζ : ℝ → R2}
    {G : ℝ → R2} {w Θ Ωh PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ} {f : R2 → ℝ} {ah bh : ℝ → ℝ} {J : ℕ}
    {Y : ℕ → LevelPair} (hset : LevelSetting D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh J Y) :
    CascadeClasses.Early D.tin (Fields.sumUpTo J (PsiLv L Y)) :=
  earlyT_sumUpTo fun n hn ↦ LayerResidualEarly.early_psiL L (levels_earlyT hset n hn).2

/-- The summed temperature vanishes for `|a| > ℓ`. -/
private theorem sumV_offA {D : Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2} {ζ : ℝ → R2}
    {G : ℝ → R2} {w Θ Ωh PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ} {f : R2 → ℝ} {ah bh : ℝ → ℝ} {J : ℕ}
    {Y : ℕ → LevelPair} (hset : LevelSetting D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh J Y) :
    CascadeClasses.OffTube D.ell (Fields.sumUpTo J (lvV Y)) :=
  offA_sumUpTo fun n hn ↦ (levels_offA hset n hn).1

/-- The summed stream function vanishes for `|a| > ℓ`. -/
private theorem sumPsi_offA {D : Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2} {ζ : ℝ → R2}
    {G : ℝ → R2} {w Θ Ωh PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ} {f : R2 → ℝ} {ah bh : ℝ → ℝ} {J : ℕ}
    {Y : ℕ → LevelPair} (hset : LevelSetting D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh J Y) :
    CascadeClasses.OffTube D.ell (Fields.sumUpTo J (PsiLv L Y)) :=
  offA_sumUpTo fun n hn ↦ SourcesOffTube.OffTube.Psi L (levels_offA hset n hn).2

/-- The temperature force, the vorticity residual and the velocity force of the layer vanish at all
times up to planting. -/
theorem forces_planted {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {D : Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2} {ζ : ℝ → R2} {G : ℝ → R2}
    {w Θ Ωh PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ} {f : R2 → ℝ} {ah bh : ℝ → ℝ} {Y : ℕ → LevelPair}
    (hset : LevelSetting D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh (J k m) Y) (htin : D.tin = S.tIn m) :
    ∀ t : ℝ, t ≤ S.tIn m → ∀ x : R2, layerFTheta P N1 k S m L Y t x = 0 ∧
      layerE P N1 k S m L Y t x = 0 ∧ layerFu P N1 k S m L Y t x = 0 := by
  intro t ht x
  have ht' : t ≤ D.tin := by rw [htin]; exact ht
  have hV := sumV_earlyT hset
  have hΨ := sumPsi_earlyT hset
  have h1 := natural_eq_zero_of_earlyT (earlyT_Etheta hV hΨ (AffineCore.N P N1 m) (S.M m)
    (S.Minv m) (S.p m) (S.Gbelow P N1 k m)) (AffineCore.N P N1 m) (S.zeta m) (S.Minv m) ht' x
  have h2 : ∀ y, layerE P N1 k S m L Y t y = 0 := fun y ↦
    natural_eq_zero_of_earlyT
      (LayerResidualEarly.Eomega_early hV hΨ (AffineCore.N P N1 m) (S.Minv m) (S.p m))
      (AffineCore.N P N1 m) (S.zeta m) (S.Minv m) ht' y
  refine ⟨h1, h2 x, ?_⟩
  change Planar.Rc P.phi0 (layerE P N1 k S m L Y t) x = 0
  rw [show layerE P N1 k S m L Y t = fun _ ↦ 0 from funext h2, Planar.Rc_zero]

/-- The temperature force and the vorticity residual of the layer vanish outside the tube. -/
private theorem forces_zero_off_tube {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    {m : ℕ} {D : Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2} {ζ : ℝ → R2} {G : ℝ → R2}
    {w Θ Ωh PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ} {f : R2 → ℝ} {ah bh : ℝ → ℝ} {Y : ℕ → LevelPair}
    (hset : LevelSetting D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh (J k m) Y)
    (hell : D.ell = ell P N1 m) :
    ∀ (t : ℝ) (x : R2), x ∉ tube (S.Minv m t) (ell P N1 m) →
      layerFTheta P N1 k S m L Y t x = 0 ∧ layerE P N1 k S m L Y t x = 0 := by
  intro t x hx
  have hV := sumV_offA hset
  have hΨ := sumPsi_offA hset
  rw [hell] at hV hΨ
  exact ⟨natural_eq_zero_off_tube (offA_Etheta hV hΨ _ _ _ _ _) _ _ _ t hx,
    natural_eq_zero_off_tube (offA_Eomega hV hΨ _ _ _) _ _ _ t hx⟩

/-- Under the cascade hypotheses the vorticity residual of the layer vanishes outside the ball of
radius `1/4` on `[0, T*)`. -/
theorem layerE_zero_off_quarter {W : LemmaSWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ} {Θb Ψb : ℝ → R2 → ℝ}
    (hcasc : CascadeHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster Θb Ψb)
    {D : Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2} {ζ : ℝ → R2} {G : ℝ → R2}
    {w Θ Ωh PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ} {f : R2 → ℝ} {ah bh : ℝ → ℝ} {Y : ℕ → LevelPair}
    (hset : LevelSetting D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh (J k m) Y)
    (htin : D.tin = S.tIn m) (hell : D.ell = ell P N1 m) :
    ∀ t ∈ Ico 0 S.Tstar, ∀ x : R2, 1 / 4 < ‖x‖ → layerE P N1 k S m L Y t x = 0 := by
  intro t ht x hx
  rcases lt_or_ge t (S.tIn m) with hlt | hge
  · exact (forces_planted hset htin t hlt.le x).2.1
  · have htube : tube (S.Minv m t) (ell P N1 m) ⊆ Metric.closedBall (0 : R2) (1 / 4) :=
      (hcasc.h6.1 t ⟨hge, ht.2⟩).2.2.2.2.2.2.1
    have hxt : x ∉ tube (S.Minv m t) (ell P N1 m) := fun hxt ↦
      not_le.2 hx (by simpa using htube hxt)
    exact (forces_zero_off_tube hset hell t x hxt).2

end AffineCore.Construction.Cascade.CascadeIForcesStageAux
