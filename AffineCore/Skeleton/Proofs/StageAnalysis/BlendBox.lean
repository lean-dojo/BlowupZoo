/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05Assembly
public import AffineCore.Skeleton.Leaves.R05Standing
public import AffineCore.Skeleton.Construction.StageAnalysis.BlendBoxOfSlots

/-!
# Step B in box form along the kick family

We prove `BlendBoxStatement`: the box form of Step B (the layer below, the drift, the tracking in
box form and the steer data at `t₁`) holds along every member of the kick family of every later
stage. The proof packs the hypotheses into `GenSlots.GenPreStanding` and calls
`BlendBoxOfSlots.blendBox_of_preStanding`.
-/

public section

noncomputable section

open Set

namespace AffineCore

namespace StageAnalysis

open Leaves Protocol Skeleton Skeleton.StageAux Construction.StageAnalysis

/-- Step B in box form holds along every member of the kick family of every stage `m ≥ 2`, given the
stage schema leaves, the box facts and schedule slots, the letter constants and the tracking
letters. -/
theorem BlendBoxStatement.proof (hGH : GenHeadsRec) (hBF : BoxFactsAtRec)
    (hGS : GenSchedSlotRec) (hCF : ConstsFactsOfLetters) (hTL : TrackLettersRec) :
    BlendBoxStatement := by
  intro W L P ε εs N1 k hW hL hLD hP hPW hε hεle hεs hSE hML hk hSched m hm hNDR hHb hNDb hH lam
    hlam t'
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hHb hNDb
  have s : GenSlots.GenPreStanding W L P ε εs N1 k n :=
    ⟨hW, hL, hLD, hP, hPW, hε, hεle, hεs, hSE, hML, hk, hSched, by omega, hHb, hNDb, hH⟩
  exact BlendBoxOfSlots.blendBox_of_preStanding hGH hBF hGS hCF hTL s lam hlam t'

end StageAnalysis

end AffineCore
