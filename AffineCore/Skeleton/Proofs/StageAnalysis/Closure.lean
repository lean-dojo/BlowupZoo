/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Statement.StageAnalysis.Closure
public import AffineCore.Skeleton.Leaves.R05Assembly
public import AffineCore.Skeleton.Leaves.R05Standing
import AffineCore.Skeleton.Framework.StageAux.ClosureOfLeafS2

/-!
# The closure of a stage

We prove `ClosureClosed`: at every stage in standing, once the gain of Step B is known along the
family, the closure of the stage holds: for every kick the family member satisfies the bootstrap
boxes up to `t_b` with the bounds listed in `StageAnalysis.Closure`. The proof reads the boxes off
the stage schema through the generic heads.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace StageAnalysis

open Leaves Protocol Skeleton Skeleton.StageAux

/-- Under the standing hypotheses the closure holds at every stage without default. Derived from
`GenHeadsRec`, `BoxFactsAtRec`, `GenSchedSlotRec` and `ConstsFactsOfLetters`. -/
theorem ClosureClosed.proof (hGH : GenHeadsRec) (hBF : BoxFactsAtRec) (hGS : GenSchedSlotRec)
    (hCF : ConstsFactsOfLetters) : ClosureClosed := by
  intro W L P ε εs N1 k hW hL hLD hP hPW hε hεle hεs hSE hML hk hSched m hm hND hHb
      hNDb hH hG hHit hB
    hS h13 h14 hmodel hsigns hGain
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hND hHb hNDb
  have s : GenSlots.GenPreStanding W L P ε εs N1 k n :=
    ⟨hW, hL, hLD, hP, hPW, hε, hεle, hεs, hSE, hML, hk, hSched, by omega, hHb, hNDb, hH⟩
  have hst : GenStanding (GenStandingOf.genLeafData W L P ε εs N1 k n) :=
    GenStandingOf.genStanding_of_pre hBF hGS hCF s
  have hC := Step.conclusions_at recordOf hGH (GenStandingOf.genLeafData W L P ε εs N1 k n) hst
  exact ClosureOfLeafS2.closure_of_leaf (GenStandingOf.genLeafData W L P ε εs N1 k n)
      hst hC hB hGain
    h13 h14 hmodel hsigns

end StageAnalysis
end AffineCore
