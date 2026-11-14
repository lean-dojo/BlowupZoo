/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Main
import AffineCore.Cascade.Construction.CascadeLemmaIBridgeAux
import AffineCore.Cascade.Construction.LayerHypsOfAux
import AffineCore.Cascade.Construction.HypFacets
import AffineCore.Cascade.Construction.LevelSettingFacets
import AffineCore.Cascade.Proofs.CascadeLemmaIParClosed

/-!
# Cascade lemma (i): the layer vorticity has mean zero

The vorticity of a layer is integrable with integral zero at every time of `[0, T*)`
(`cascadeLemma_i_mean_closed.proof`). The proof reads the layer hypotheses off the cascade
hypotheses and applies `mean_of_layer`.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Cascade

/-- Lemma 5.3 (i), mean of the vorticity, from Lemma 5.2 (f). Under the cascade hypotheses the layer
vorticity `layerOmega` is integrable at every time of `[0, T*)` with integral zero. No threshold is
needed (`Nstar = 0`) and the table coefficients are zero. -/
theorem cascadeLemma_i_mean_closed.proof (h52f : ClassAlgebraStatement) :
    cascadeLemma_i_mean_closed := by
  intro W Lc A Cb P B ε Cprime cj CRc
  refine ⟨AffineCore.Cascade.cascadeLemma_i_par_closed.aux.zeroTableClipar,
      cascadeLemma_i_par_closed.aux.zeroTable_clipar_nonneg, fun _ ↦ 0, fun _ ↦ le_rfl, 0,
    fun N1 k S hStd _ _ _ m _ K Θb Ψb L Minv ah bh Sc Y hhyp ↦ ?_⟩
  obtain ⟨hH, -, hSc, hPins, hYstar, hSet⟩ := hhyp
  have H := Construction.Cascade.LayerHypsOfAux.layerHyps_of hStd.skel.valid hH.base hSc
      hPins hYstar hSet
  have hMs := hSet.data.Minv_smooth
  exact Construction.Cascade.CascadeLemmaIBridgeAux.mean_of_layer h52f CRc H
    (Construction.Cascade.LayerHypsOfAux.levelEqs_h0 hSet)
      (Construction.Cascade.LayerHypsOfAux.levelEqs_hsol hSet)
    hMs (cascadeLemma_i_par_closed.aux.covec_smooth_clipar hMs L.p) (fun t ht ↦
      hSet.data.zeta_eq ht)
    (fun t ht ↦ hH.base.inv ((Construction.Cascade.LayerHypsOfAux.scales_I hSc) ▸ ht))

end AffineCore.Cascade
