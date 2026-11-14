/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Main
import AffineCore.Cascade.Construction.CascMergeAux

/-!
# Cascade lemma (i), assembled

Part (i) of Lemma 5.3 from its nine pieces: regularity and support, parity, zero mean of the
vorticity, geometry of the support, the sup bound on the temperature, finite norms up to `k_m` and
of every order, the force statements, and the identification of the forces with the owned residuals
(`cascadeLemma_i_closed.proof`).
-/

public section

noncomputable section

namespace AffineCore.Cascade

open AffineCore.Construction.Cascade.CascMergeAux

/-- Lemma 5.3 (i). The closed forms of the nine pieces `reg`, `par`, `mean`, `geom`, `sup`,
`bdd_upto`, `bdd`, `forces` and `owned` combine into the closed form of part (i). -/
theorem cascadeLemma_i_closed.proof (hreg : cascadeLemma_i_reg_closed)
    (hpar : cascadeLemma_i_par_closed) (hmean : cascadeLemma_i_mean_closed)
    (hgeom : cascadeLemma_i_geom_closed) (hsup : cascadeLemma_i_sup_closed)
    (hupto : cascadeLemma_i_bdd_upto_closed) (hbdd : cascadeLemma_i_bdd_closed)
    (hforces : cascadeLemma_i_forces_closed) (howned : cascadeLemma_i_owned_closed) :
    cascadeLemma_i_closed := by
  have h1 : CascMergeClosed fun _ P N1 k S m _ _ L Y ↦ cascadeLemma_i_reg P N1 k S m L Y :=
    hreg
  have h2 : CascMergeClosed fun _ P N1 k S m _ _ L Y ↦ cascadeLemma_i_par P N1 k S m L Y :=
    hpar
  have h3 : CascMergeClosed fun _ P N1 k S m _ _ L Y ↦ cascadeLemma_i_mean P N1 k S m L Y :=
    hmean
  have h4 : CascMergeClosed fun _ P N1 k S m _ _ L Y ↦ cascadeLemma_i_geom P N1 k S m L Y :=
    hgeom
  have h5 : CascMergeClosed fun W P N1 k S m _ _ L Y ↦ cascadeLemma_i_sup W P N1 k S m L Y :=
    hsup
  have h6 : CascMergeClosed fun _ P N1 k S m _ _ L Y ↦ cascadeLemma_i_bdd_upto P N1 k S m L Y :=
    hupto
  have h7 : CascMergeClosed fun _ P N1 k S m _ _ L Y ↦ cascadeLemma_i_bdd P N1 k S m L Y := hbdd
  have h8 : CascMergeClosed fun _ P N1 k S m _ _ L Y ↦ cascadeLemma_i_forces P N1 k S m L Y :=
    hforces
  have h9 : CascMergeClosed
      fun _ P N1 k S m Θb Ψb L Y ↦ cascadeLemma_i_owned P N1 k S m Θb Ψb L Y := howned
  exact casc_merge_and h1 (casc_merge_and h2 (casc_merge_and h3 (casc_merge_and h4
    (casc_merge_and h5 (casc_merge_and h6 (casc_merge_and h7 (casc_merge_and h8 h9)))))))

end AffineCore.Cascade
