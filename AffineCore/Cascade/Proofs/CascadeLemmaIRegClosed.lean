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
# Cascade lemma (i): smoothness and support of a layer

The layer temperature and stream function are smooth on `[0, T*) × ℝ²`, vanish up to the planting
time `t_in(m)`, and vanish outside the tube of the layer (`cascadeLemma_i_reg_closed.proof`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Cascade

/-- Lemma 5.3 (i), regularity, from Lemma 5.2 (f). Under the cascade hypotheses `layerTheta` and
`layerPsi` are smooth on the slab, zero for `t ≤ t_in(m)` and zero off `tube (Minv m t) ℓ_m`, with
no threshold and zero table coefficients. -/
theorem cascadeLemma_i_reg_closed.proof (h52f : ClassAlgebraStatement) :
    cascadeLemma_i_reg_closed := by
  intro W Lc A Cb P B ε Cprime cj CRc
  refine ⟨AffineCore.Cascade.cascadeLemma_i_par_closed.aux.zeroTableClipar,
      cascadeLemma_i_par_closed.aux.zeroTable_clipar_nonneg, fun _ ↦ 0, fun _ ↦ le_rfl, 0,
    fun N1 k S hStd _ _ _ m _ K Θb Ψb L Minv ah bh Sc Y hhyp ↦ ?_⟩
  obtain ⟨hH, -, hSc, hPins, hYstar, hSet⟩ := hhyp
  have H := Construction.Cascade.LayerHypsOfAux.layerHyps_of hStd.skel.valid hH.base hSc
      hPins hYstar hSet
  have hMs := hSet.data.Minv_smooth
  exact Construction.Cascade.CascadeLemmaIBridgeAux.reg_of_layer h52f CRc H
    (Construction.Cascade.LayerHypsOfAux.levelEqs_h0 hSet)
      (Construction.Cascade.LayerHypsOfAux.levelEqs_hsol hSet)
    hMs (cascadeLemma_i_par_closed.aux.covec_smooth_clipar hMs L.p) (fun t ht ↦
      hSet.data.zeta_eq ht)

end AffineCore.Cascade
