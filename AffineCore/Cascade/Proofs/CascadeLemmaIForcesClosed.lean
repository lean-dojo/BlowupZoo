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
# Cascade lemma (i): the force statements, assembled

The force part of Lemma 5.3 (i) from its six pieces: regularity and early vanishing, support,
parity, zero mean of the vorticity force, and finite norms up to `k_m` and of every order
(`cascadeLemma_i_forces_closed.proof`).
-/

public section

noncomputable section

namespace AffineCore.Cascade

open AffineCore.Construction.Cascade.CascMergeAux

/-- Lemma 5.3 (i), forces. The closed forms of `forces_reg`, `forces_supp`, `forces_par`,
`forces_mean`, `forces_bdd_upto` and `forces_bdd` combine into the closed force statement. -/
theorem cascadeLemma_i_forces_closed.proof (hreg : cascadeLemma_i_forces_reg_closed)
    (hsupp : cascadeLemma_i_forces_supp_closed) (hpar : cascadeLemma_i_forces_par_closed)
    (hmean : cascadeLemma_i_forces_mean_closed) (hupto : cascadeLemma_i_forces_bdd_upto_closed)
    (hbdd : cascadeLemma_i_forces_bdd_closed) : cascadeLemma_i_forces_closed := by
  have h1 : CascMergeClosed
      (fun _ P N1 k S m _ _ L Y ↦ cascadeLemma_i_forces_reg P N1 k S m L Y) := hreg
  have h2 : CascMergeClosed
      (fun _ P N1 k S m _ _ L Y ↦ cascadeLemma_i_forces_supp P N1 k S m L Y) := hsupp
  have h3 : CascMergeClosed
      (fun _ P N1 k S m _ _ L Y ↦ cascadeLemma_i_forces_par P N1 k S m L Y) := hpar
  have h4 : CascMergeClosed
      (fun _ P N1 k S m _ _ L Y ↦ cascadeLemma_i_forces_mean P N1 k S m L Y) := hmean
  have h5 : CascMergeClosed
      (fun _ P N1 k S m _ _ L Y ↦ cascadeLemma_i_forces_bdd_upto P N1 k S m L Y) := hupto
  have h6 : CascMergeClosed
      (fun _ P N1 k S m _ _ L Y ↦ cascadeLemma_i_forces_bdd P N1 k S m L Y) := hbdd
  exact casc_merge_and h1 (casc_merge_and h2 (casc_merge_and h3 (casc_merge_and h4
    (casc_merge_and h5 h6))))

end AffineCore.Cascade
