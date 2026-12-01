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
public import AffineCore.Skeleton.Construction.StageAnalysis.BlendStepOfSlots

/-!
# Step B along the kick family

We prove `BlendStepStatement`: in the blend of every later stage, along every member of the kick
family, the layer below stays within `kBlendPrev εs` of flat, the newest layer drifts by at most
`kBlendDrift εs`, the coefficients and slope track the growing mode, and the data at `t₁` are close
to those of the steer model. The proof assembles the pre-standing of the stage and calls
`BlendStepOfSlots.blendStep_of_preStanding`.
-/

public section

noncomputable section

open Set

namespace AffineCore

namespace StageAnalysis

open Leaves Protocol Skeleton Skeleton.StageAux Construction.StageAnalysis

/-- Step B holds along every member of the kick family of every stage `m ≥ 2`. Besides the stage
schema leaves and slots it uses the slope band at `t_a` (`SlopeBandTaRec`), the gain of the blend
(`BlendGainRec`), the tracking letters and the sharp rate bounds of the blend
(`BlendRateSharpRec`). -/
theorem BlendStepStatement.proof (hGH : GenHeadsRec) (hBF : BoxFactsAtRec) (hGS : GenSchedSlotRec)
    (hCF : ConstsFactsOfLetters) (hSB : SlopeBandTaRec)
    (hGn : BlendGainRec) (hTL : TrackLettersRec) (hTLs : BlendTrackLettersRec)
    (hRS : BlendRateSharpRec) : BlendStepStatement := by
  intro W L P ε εs N1 k hW hL hLD hP hPW hε hεle hεs hSE hML hk hSched m hm hNDR hHb hNDb hH lam
    hlam t'
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hHb hNDb
  have s : GenSlots.GenPreStanding W L P ε εs N1 k n :=
    ⟨hW, hL, hLD, hP, hPW, hε, hεle, hεs, hSE, hML, hk, hSched, by omega, hHb, hNDb, hH⟩
  exact BlendStepOfSlots.blendStep_of_preStanding hGH hBF hGS hCF s hSB hGn hTL hTLs hRS lam hlam t'

end StageAnalysis

end AffineCore
