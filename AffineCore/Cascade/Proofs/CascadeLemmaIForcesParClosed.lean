/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Main
import AffineCore.Cascade.Statement.Structure
import AffineCore.Cascade.Construction.CascadeIForcesAux
import AffineCore.Cascade.Proofs.LevelParity

/-!
# Cascade lemma (i): parity of the forces

The temperature force of a layer is odd in space, the velocity force is odd and the vorticity force
is even (`cascadeLemma_i_forces_par_closed.proof`). The parities of the levels and sources come from
Lemma 5.6 (A), and the velocity force inherits oddness from the curl inverse of Lemma 3.1 (d).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Cascade

open BoussinesqBlowup CascadeClasses TwoScale MeasureTheory
open AffineCore.Planar (RotatedBogovskiiStatement IsUnitBump Rc)
open AffineCore.Construction.Cascade.CascadeIForcesAux

namespace cascadeLemma_i_forces_par_closed.aux

/-- Truncating the level family at `J + 1` leaves the temperature and stream levels `n ≤ J`
unchanged. -/
private theorem cifp_trunc {Y : ℕ → LevelPair} {J n : ℕ} (hn : n ≤ J) (L : LayerCoeffs) :
    lvV (truncLv Y (J + 1)) n = lvV Y n ∧ PsiLv L (truncLv Y (J + 1)) n = PsiLv L Y n := by
  have : n < J + 1 := Nat.lt_succ_of_le hn
  simp [lvV, lvW, PsiLv, truncLv, this]

/-- A time slice of a function smooth on `[0, T) × ℝ²` is continuous. -/
private theorem cifp_section_continuous {E : ℝ → R2 → ℝ} {T t : ℝ}
    (hE : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ E z.1 z.2) (Ico 0 T ×ˢ univ)) (ht : t ∈ Ico 0 T) :
    Continuous (E t) := by
  have hc : ContinuousOn (fun z : ℝ × R2 ↦ E z.1 z.2) (Ico 0 T ×ˢ univ) := hE.continuousOn
  have h2 : Continuous fun x : R2 ↦ ((t, x) : ℝ × R2) := continuous_const.prodMk continuous_id
  exact hc.comp_continuous h2 (fun x ↦ ⟨ht, mem_univ _⟩)

end cascadeLemma_i_forces_par_closed.aux

open cascadeLemma_i_forces_par_closed.aux in
/-- Lemma 5.3 (i), parity of the forces, from Lemma 3.1 (d), Lemma 5.8 (a) and the force
regularity, with Lemma 5.6 (A) (`LevelParityStatement.proof`). Under the cascade hypotheses,
`layerFTheta` is odd, `layerFu` is odd and `layerE` is even on `[0, T*)`. -/
theorem cascadeLemma_i_forces_par_closed.proof (h31d : RotatedBogovskiiStatement)
    (h58a : LayerCompositionStatement) (hreg : cascadeLemma_i_forces_reg_closed) :
    cascadeLemma_i_forces_par_closed := by
  intro W Lc A Cb P B ε Cprime cj CRc
  obtain ⟨LC, hLC, rfrak, hrfrak, N1star, hreg'⟩ := hreg W Lc A Cb P B ε Cprime cj CRc
  obtain ⟨N2star, h58⟩ := h58a W Lc A Cb P B ε Cprime cj CRc
  refine ⟨LC, hLC, rfrak, hrfrak, max N1star N2star, ?_⟩
  intro N1 k S hA hV hcK hN m hm K Θb Ψb L Minv ah bh Sc Y hyp
  have hN1 : N1star ≤ N1 := (le_max_left _ _).trans hN
  have hN2 : N2star ≤ N1 := (le_max_right _ _).trans hN
  have hregm := hreg' N1 k S hA hV hcK hN1 m hm K Θb Ψb L Minv ah bh Sc Y hyp
  obtain ⟨hcasc, -, hLS, hpins, hY, hset⟩ := hyp
  have hE :=
    (h58 N1 k S hA hV hN2 m hm K _ Θb Ψb L (S.M m) Minv ah bh Sc Y hcasc hLS hpins hY hset).2
  have hpar := (LevelParityStatement.proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hset).1
  obtain ⟨⟨-, htin, -, -, -, -⟩, -, -, -, -⟩ := hLS
  obtain ⟨hdata, ⟨hV0, hW0, hsol⟩, -⟩ := hset
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hearly, -⟩ := hdata
  have hbV : ∀ n, n ≤ J k m → BiParity (-epsSign n) (epsSign n) (lvV Y n) := fun n hn ↦ by
    rw [← (cifp_trunc hn L).1]; exact (hpar n).1
  have hbΨ : ∀ n, n ≤ J k m → BiParity (epsSign n) (epsSign n) (PsiLv L Y n) := fun n hn ↦ by
    rw [← (cifp_trunc hn L).2]; exact (hpar n).2.2.1
  have h0 : CascadeClasses.Early Sc.toFrame.tin (lvV Y 0) ∧
      CascadeClasses.Early Sc.toFrame.tin (lvW Y 0) := by
    constructor
    · rw [hV0]; exact earlyT_prod (fun t ht ↦ (hearly t ht).1) P.F _
    · rw [hW0]; exact earlyT_prod (fun t ht ↦ (hearly t ht).2) P.F _
  have hlv := earlyT_lv_levels (L := L) h0 hsol
  have hΦ := Construction.Cascade.LayerResidualEarly.Eomega_early
      (earlyT_sumUpTo fun n hn ↦ (hlv n hn).1)
    (earlyT_sumUpTo fun n hn ↦ Construction.Cascade.LayerResidualEarly.early_psiL L (hlv n hn).2)
      (N P N1 m) (S.Minv m) (S.p m)
  have hA' := hA.skel.admissible
  have hbump : Planar.IsUnitBump P.phi0 :=
    ⟨hA'.phi0_smooth, hA'.phi0_radial, hA'.phi0_support, hA'.phi0_integral⟩
  refine ⟨forceTheta_odd hbV hbΨ _ _ _ _ _ _ _, fun t ht x ↦ ?_, forceOmega_even hbV hbΨ _ _ _ _ _⟩
  change Planar.Rc P.phi0 (layerE P N1 k S m L Y t) (-x)
      = -Planar.Rc P.phi0 (layerE P N1 k S m L Y t) x
  rcases lt_or_ge t (S.tIn m) with hlt | hge
  · have hzero : layerE P N1 k S m L Y t = fun _ ↦ 0 :=
      funext fun y ↦ natural_eq_zero_of_earlyT hΦ _ _ _ (by rw [htin]; exact hlt.le) y
    rw [hzero, Planar.Rc_zero, Planar.Rc_zero, neg_zero]
  · obtain ⟨heven, htube, hball, -, hint⟩ := hE t ⟨hge, ht.2⟩
    have hcont : ContDiff ℝ 0 (layerE P N1 k S m L Y t) :=
      contDiff_zero.2 (cifp_section_continuous hregm.2.1 ht)
    have hsupp : ∀ y : R2, 1 / 4 < ‖y‖ → layerE P N1 k S m L Y t y = 0 := fun y hy ↦
      htube y (fun hyt ↦ not_le.2 hy (by simpa using hball hyt))
    exact (h31d P.phi0 hbump 0 (1 / 4) (layerE P N1 k S m L Y t) (by norm_num) hcont hsupp heven
      hint).1 x

end AffineCore.Cascade
