/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Main
import AffineCore.Cascade.Construction.CascIIIClosedAux
import AffineCore.Cascade.Construction.CascIIIRampRowsAux

/-!
# Cascade lemma (iii): the forces of a layer are small

Part (iii) of Lemma 5.3: for every order `kk ≤ k_m`, the space-time `C^kk` norm of the temperature
force of layer `m` plus that of either component of its velocity force is at most `N_m^(-1/2)`
(`cascadeLemma_iii_closed.proof`). It is the estimate that makes the assembled force admissible.
-/

public section

namespace AffineCore.Cascade

/-- Lemma 5.3 (iii), from Lemma 5.5, Proposition 5.7 (i) and (ii), Lemma 5.8 (b), the hatted frames
and Lemma 5.2 (f). Beyond the threshold, under the cascade hypotheses,
`‖layerFTheta‖_{C^kk} + ‖(layerFu)_j‖_{C^kk} ≤ N_m^(-1/2)` for every `kk ≤ k_m` and `j`. -/
theorem cascadeLemma_iii_closed.proof : cascadeLemma_iii_closed :=
  AffineCore.Construction.Cascade.CascIIIClosedAux.casc_iii_closed_of
    AffineCore.Construction.Cascade.CascIIIRampRowsAux.rampThetaConst_nonneg
    AffineCore.Construction.Cascade.CascIIIRampRowsAux.rampOmegaConst_nonneg
    (fun W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc Y hhyp kk hkk ↦
      AffineCore.Construction.Cascade.CascIIIRampRowsAux.ramp_rows_mem W Lc P B ε N1 k S m Cb
        Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc Y hhyp kk hkk)

end AffineCore.Cascade
