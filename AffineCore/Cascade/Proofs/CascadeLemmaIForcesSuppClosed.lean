/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Construction.Prop57iSupportAux

public import AffineCore.Cascade.Statement.Main
import AffineCore.Cascade.Construction.CascadeIForcesAux
import AffineCore.Cascade.Framework.Parity

/-!
# Cascade lemma (i): support of the forces

The temperature and vorticity forces of a layer vanish off its tube and have support in the closed
ball of radius `1/4` (`cascadeLemma_i_forces_supp_closed.proof`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Cascade

open BoussinesqBlowup CascadeClasses TwoScale
open AffineCore.Construction.Cascade
open AffineCore.Construction.Cascade.CascadeIForcesAux

/-- Lemma 5.3 (i), support of the forces. Under the cascade hypotheses, `layerFTheta` and `layerE`
vanish outside `tube (Minv m t) ℓ_m` and their supports lie in the closed ball of radius `1/4`. -/
theorem cascadeLemma_i_forces_supp_closed.proof : cascadeLemma_i_forces_supp_closed := by
  intro W Lc A Cb P B ε Cprime cj CRc
  refine ⟨⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩,
    ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩,
    fun _ ↦ 0, fun _ ↦ le_rfl, 0, ?_⟩
  intro N1 k S _ _ _ _ m _ K Θb Ψb L Minv ah bh Sc Y hyp
  obtain ⟨hcasc, -, hLS, -, -, hset⟩ := hyp
  obtain ⟨-, hH6, -⟩ := hcasc
  obtain ⟨⟨_, htin, _, hell, -, -⟩, -, -, -, -⟩ := hLS
  obtain ⟨hdata, ⟨hV0, hW0, hsol⟩, -⟩ := hset
  obtain ⟨-, -, -, -, -, -, -, -, -, hah, hbh, -, -, -, -, hearly, -, -, -, -, -, -, -, hfoff⟩ :=
    hdata
  have h0V : CascadeClasses.OffTube Sc.toFrame.ell (lvV Y 0) := by
    rw [hV0]; exact offA_lv_prod_off Sc.toFrame hfoff (fun t ↦ S.ramp P N1 k m t * S.Theta m t) P.F
  have h0W : CascadeClasses.OffTube Sc.toFrame.ell (lvW Y 0) := by
    rw [hW0]
    exact offA_lv_prod_off Sc.toFrame hfoff (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) P.F
  have hoff := offA_lv_levels (L := L) hah hbh ⟨h0V, h0W⟩ hsol
  have hoffV : ∀ n, n ≤ J k m → CascadeClasses.OffTube (ell P N1 m) (lvV Y n) := fun n hn ↦ by
    rw [← hell]; exact (hoff n hn).1
  have hoffΨ : ∀ n, n ≤ J k m → CascadeClasses.OffTube (ell P N1 m) (PsiLv L Y n) := fun n hn ↦ by
    rw [← hell]; exact SourcesOffTube.OffTube.Psi L (hoff n hn).2
  have hearlyV : ∀ n, n ≤ J k m → CascadeClasses.Early (S.tIn m) (lvV Y n) := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · intro z hz; rw [hV0]; simp [(hearly z.1 (by rw [htin]; exact hz)).1]
    · intro z hz
      have := congrArg (fun v : R2 ↦ v 0) ((hsol n hpos hn).planted z (by rw [htin]; exact hz))
      simpa [yPair, e] using this
  have hearlyΨ : ∀ n, n ≤ J k m → CascadeClasses.Early (S.tIn m) (PsiLv L Y n) := by
    intro n hn
    have hW : CascadeClasses.Early (S.tIn m) (lvW Y n) := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · intro z hz; rw [hW0]; simp [(hearly z.1 (by rw [htin]; exact hz)).2]
      · intro z hz
        have := congrArg (fun v : R2 ↦ v 1) ((hsol n hpos hn).planted z (by rw [htin]; exact hz))
        simpa [yPair, e] using this
    exact CascadeClasses.Early.mul_right (CascadeClasses.Early.mul_right
      (fun x hx ↦ CascadeClasses.sAnti_eq_zero_of (fun σ ↦ hW (sAt x σ) hx))
      (fun y ↦ L.kinv y.1)) (fun _ ↦ (L.N * L.sigma)⁻¹)
  have hθoff := offA_Etheta (offA_sumUpTo hoffV) (offA_sumUpTo hoffΨ) (N P N1 m) (S.M m) (S.Minv m)
    (S.p m) (S.Gbelow P N1 k m)
  have hEoff := offA_Eomega (offA_sumUpTo hoffV) (offA_sumUpTo hoffΨ) (N P N1 m) (S.Minv m) (S.p m)
  have hθearly := earlyT_Etheta (earlyT_sumUpTo hearlyV) (earlyT_sumUpTo hearlyΨ) (N P N1 m)
    (S.M m) (S.Minv m) (S.p m) (S.Gbelow P N1 k m)
  have hEearly := LayerResidualEarly.Eomega_early (earlyT_sumUpTo hearlyV)
      (earlyT_sumUpTo hearlyΨ) (N P N1 m)
    (S.Minv m) (S.p m)
  have hvan : ∀ t, ∀ x : R2, x ∉ tube (S.Minv m t) (ell P N1 m) →
      layerFTheta P N1 k S m L Y t x = 0 ∧ layerE P N1 k S m L Y t x = 0 := fun t x hx ↦
    ⟨natural_eq_zero_off_tube hθoff _ _ _ t hx, natural_eq_zero_off_tube hEoff _ _ _ t hx⟩
  refine ⟨fun t _ x hx ↦ hvan t x hx, fun t ht ↦ ?_⟩
  rcases lt_or_ge t (S.tIn m) with hlt | hge
  · have h1 : layerFTheta P N1 k S m L Y t = fun _ ↦ 0 :=
      funext fun x ↦ natural_eq_zero_of_earlyT hθearly _ _ _ hlt.le x
    have h2 : layerE P N1 k S m L Y t = fun _ ↦ 0 :=
      funext fun x ↦ natural_eq_zero_of_earlyT hEearly _ _ _ hlt.le x
    rw [h1, h2]
    simp
  · have htube : tube (S.Minv m t) (ell P N1 m) ⊆ Metric.closedBall (0 : R2) (1 / 4) :=
      (hH6 t ⟨hge, ht.2⟩).2.2.2.2.2.2.1
    exact ⟨(tsupport_subset_tube (fun x hx ↦ (hvan t x hx).1)).trans htube,
      (tsupport_subset_tube (fun x hx ↦ (hvan t x hx).2)).trans htube⟩

end AffineCore.Cascade
