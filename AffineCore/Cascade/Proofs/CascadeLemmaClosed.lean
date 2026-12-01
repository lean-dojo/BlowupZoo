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
# The cascade lemma, assembled

Lemma 5.3, the cascade lemma, from its three parts: (i) the regularity, parity, support, mean and
force statements, (ii) the exact linear form of a layer on its core, and (iii) the smallness of the
forces a layer adds (`CascadeLemmaClosed.proof`). Each part comes with its own table coefficients
and threshold, and `casc_merge_and` combines two parts with the larger threshold and a sequence
`rfrak` whose master constant dominates both.
-/

public section

noncomputable section

namespace AffineCore.Cascade

open AffineCore.Construction.Cascade.CascMergeAux

/-- Lemma 5.3. Parts (i), (ii) and (iii) in their closed forms give the full cascade lemma: one
threshold on `N1` beyond which every stage `m ≥ 1` whose layer data satisfy the cascade hypotheses
has all three conclusions. -/
theorem CascadeLemmaClosed.proof (hi : cascadeLemma_i_closed) (hii : cascadeLemma_ii_closed)
    (hiii : cascadeLemma_iii_closed) : CascadeLemmaClosed := by
  have h1 : CascMergeClosed fun W P N1 k S m Θb Ψb L Y ↦ CascadeLemmaI W P N1 k S m Θb Ψb L Y :=
    hi
  have h2 : CascMergeClosed fun _ P N1 k S m _ _ L Y ↦ CascadeLemmaIi P N1 k S m L Y := hii
  have h3 : CascMergeClosed fun _ P N1 k S m _ _ L Y ↦ CascadeLemmaIii P N1 k S m L Y := hiii
  exact casc_merge_and h1 (casc_merge_and h2 h3)

end AffineCore.Cascade
