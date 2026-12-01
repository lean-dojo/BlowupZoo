/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Statement.StageAnalysis.Steps
public import AffineCore.Skeleton.Leaves.R05Assembly
import AffineCore.Skeleton.Leaves.R05Facts
public import AffineCore.Skeleton.Leaves.R05Standing
import AffineCore.Skeleton.Construction.StageAnalysis.BlendTopPairOfSlots

/-!
# The top pair of Step B along the kick family

We prove `BlendTopPairStatement`: during the blend of every later stage and for every kick, `Θ_m`
and `Ω_m` are negative with `|Ω_m| ≤ (1 + kTopPair εs) N_m P_m / σ_{m-1}`. The proof packs the
hypotheses into `GenSlots.GenPreStanding` and calls
`BlendTopPairOfSlots.blendTopPair_of_preStanding`.
-/

public section

noncomputable section

open Set

namespace AffineCore

namespace StageAnalysis

open Leaves Protocol Skeleton Skeleton.StageAux Construction.StageAnalysis

/-- The top pair bound of the blend holds along every member of the kick family of every stage
`m ≥ 2`, given the stage schema leaves, the box facts and schedule slots and the letter
constants. -/
theorem BlendTopPairStatement.proof (hGH : GenHeadsRec) (hBF : BoxFactsAtRec)
    (hGS : GenSchedSlotRec) (hCF : ConstsFactsOfLetters) : BlendTopPairStatement := by
  intro W L P ε εs N1 k hW hL hLD hP hPW hε hεle hεs hSE hML hk hSched m hm hNDR hHb hNDb hH lam
    hlam t'
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hHb hNDb
  have s : GenSlots.GenPreStanding W L P ε εs N1 k n :=
    ⟨hW, hL, hLD, hP, hPW, hε, hεle, hεs, hSE, hML, hk, hSched, by omega, hHb, hNDb, hH⟩
  exact BlendTopPairOfSlots.blendTopPair_of_preStanding hGH hBF hGS hCF s lam hlam t'

end StageAnalysis

end AffineCore
