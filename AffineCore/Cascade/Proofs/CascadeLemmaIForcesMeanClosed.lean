/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Main
import AffineCore.Cascade.Construction.CascadeIForcesAux

/-!
# Cascade lemma (i): the vorticity force has mean zero

The vorticity force `layerE` of a layer is integrable with integral zero at every time of `[0, T*)`
(`cascadeLemma_i_forces_mean_closed.proof`). Before the planting time the force vanishes, and after
it the mean statement of Lemma 5.8 (a) applies.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Cascade

open CascadeClasses TwoScale MeasureTheory
open AffineCore.Construction.Cascade.CascadeIForcesAux

/-- Lemma 5.3 (i), mean of the vorticity force, from Lemma 5.8 (a). Beyond the threshold, under the
cascade hypotheses, `layerE` is integrable at every time of `[0, T*)` with `∫ layerE = 0`. -/
theorem cascadeLemma_i_forces_mean_closed.proof (h58a : LayerCompositionStatement) :
    cascadeLemma_i_forces_mean_closed := by
  intro W Lc A Cb P B ε Cprime cj CRc
  obtain ⟨Nstar, h58⟩ := h58a W Lc A Cb P B ε Cprime cj CRc
  refine ⟨⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩,
    ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩,
    fun _ ↦ 0, fun _ ↦ le_rfl, Nstar, ?_⟩
  intro N1 k S hA hV _ hN m hm K Θb Ψb L Minv ah bh Sc Y hyp
  obtain ⟨hcasc, -, hLS, hpins, hY, hset⟩ := hyp
  have hE :=
    (h58 N1 k S hA hV hN m hm K _ Θb Ψb L (S.M m) Minv ah bh Sc Y hcasc hLS hpins hY hset).2
  obtain ⟨⟨-, htin, -, -, -, -⟩, -, -, -, -⟩ := hLS
  obtain ⟨hdata, ⟨hV0, hW0, hsol⟩, -⟩ := hset
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hearly, -⟩ := hdata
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
  intro t ht
  rcases lt_or_ge t (S.tIn m) with hlt | hge
  · have hzero : layerE P N1 k S m L Y t = fun _ ↦ 0 :=
      funext fun x ↦ natural_eq_zero_of_earlyT hΦ _ _ _ (by rw [htin]; exact hlt.le) x
    rw [hzero]
    exact ⟨integrable_zero _ _ _, by simp⟩
  · exact (hE t ⟨hge, ht.2⟩).2.2.2

end AffineCore.Cascade
