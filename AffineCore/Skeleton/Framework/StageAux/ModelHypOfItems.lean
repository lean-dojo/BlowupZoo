/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.SteerSystemBridge

public import AffineCore.Skeleton.Framework.StageAux.SteerClosedFacts
import AffineCore.Skeleton.Framework.StageAux.ModelHypParts

/-!
# The steer model hypotheses from the items of Lemma 4.14

`modelHyp_of_items` assembles the hypothesis `ModelHyp` of the steer model of a stage from the steer
facts, the hypothesis `SteerReductionHyp` and the four items M1 to M4 (`SteerReductionLength`,
`SteerReductionVorticity`, `SteerReductionSlope`, `SteerReductionAmplitude`), with tolerance
`(1 + kRed + kChi1 + kW0 + kV0) εs`.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace ModelHypOfItems

open StageAnalysis SteerClosedFacts

/-- The steer model of layer `n + 1` on the family readout with kick `lam` satisfies `ModelHyp` with
tolerance `(1 + kRed + kChi1 + kW0 + kV0) εs`, given the steer facts and the items M1 to M4 of Lemma
4.14. -/
theorem modelHyp_of_items {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} (hL : L.Valid) (hεs : 0 < εs) {n : ℕ} {lam t' : ℝ}
    (hF : SteerFacts W P εs N1 k n lam t')
    (hhyp : SteerReductionHyp W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1)
      lam t')
    (h1 : SteerReductionLength W L P ε εs N1 k
      (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) lam t')
    (h2 : SteerReductionVorticity W L P ε εs N1 k
      (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) lam t')
    (h3 : SteerReductionSlope W L P ε εs N1 k
      (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) lam t')
    (h4 : SteerReductionAmplitude W L P ε εs N1 k
      (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) lam
      t') :
    (steerSystemOf P N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) lam t').ModelHyp
      ⟨P.eta, P.eta2⟩ P.cLam ((1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs) := by
  set S := Protocol.familyReadout W P N1 k (n + 1) lam
  set M := steerSystemOf P N1 k S (n + 1) lam t'
  obtain ⟨a1, a2, a3, a4, a5⟩ := h1 hhyp
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h2 hhyp
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := h3 hhyp
  obtain ⟨d1, d2⟩ := h4 hhyp
  obtain ⟨_, -, _, _, _, ht1, ht2, hBS, _, _, -, hχ1, hW0, hv0, -⟩ := hhyp
  have hEq : M.ReducedEqs ⟨P.eta, P.eta2⟩ :=
    { chi_cont := a1
      W_cont := b1
      v_cont := c1
      logP_cont := d1
      c1_cont := ⟨a2, a3⟩
      c2_cont := ⟨b2, b3, b4, b5⟩
      d4_cont := c2
      eqM1 := a4
      eqM2a := b6
      eqM2b := b7
      eqM3a := c3
      eqM3b := c4
      eqM4 := d2 }
  have hC : M.CoeffBoxes (L.kRed * εs) :=
    ⟨c5, fun τ hτ ↦ ⟨(a5 τ hτ).1, (b8 τ hτ).1, (b8 τ hτ).2.1, (a5 τ hτ).2, (b8 τ hτ).2.2.1,
      (b8 τ hτ).2.2.2, c6 τ hτ⟩⟩
  have hk1 : 0 ≤ L.kRed * εs := mul_nonneg hL.kRed_pos.le hεs.le
  have hk2 : 0 ≤ L.kChi1 * εs := mul_nonneg hL.kChi1_pos.le hεs.le
  have hk3 : 0 ≤ L.kW0 * εs := mul_nonneg hL.kW0_pos.le hεs.le
  have hk4 : 0 ≤ L.kV0 * εs := mul_nonneg hL.kV0_pos.le hεs.le
  have hδ : (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs =
      εs + L.kRed * εs + L.kChi1 * εs + L.kW0 * εs + L.kV0 * εs := by ring
  obtain ⟨hμ0, hμ⟩ := hF.muSteer_mem
  have hD : M.SteerData ((1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs) := by
    refine SteerSystemBridge.steerData_steerSystemOf hF.Gam_pos hχ1 hW0 hv0
      ?_ ?_ ?_ hF.Lam_pos ?_ hμ0 ht1 ht2 hF.tB_eq_tOne
    all_goals rw [hδ]
    · linarith
    · linarith
    · linarith
    · linarith [hF.Lam_inv_le]
  have hEnv : M.SteerEnvelope P.cLam :=
    SteerSystemBridge.steerEnvelope_steerSystemOf hF.Gam_pos hF.chiOne_pos hBS
  exact ModelHypParts.modelHyp_of_parts hEq hC hD hμ hEnv (by rw [hδ]; linarith) le_rfl

end ModelHypOfItems
end StageAux
end Skeleton
end AffineCore
