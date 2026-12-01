/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.SteerSystemBridge

public import AffineCore.Skeleton.Statement.StageAnalysis.Reduction
import AffineCore.Skeleton.Framework.StageAux.SteerClosedFacts
import AffineCore.Skeleton.Framework.StageAux.ModelHypParts

/-!
# The model hypothesis of the read-off steer system

We prove `SteerReductionModelStatement` from parts `M1` to `M4` of Lemma 4.14. Under the hypotheses
of the lemma, the steer system `steerSystemOf` read off a later stage satisfies the model hypothesis
`ModelHyp` with error `(1 + kRed + kChi1 + kW0 + kV0) εs`. The parts give the reduced equations
`ReducedEqs` and the coefficient boxes `CoeffBoxes` within `kRed εs`, `steerData_steerSystemOf`
gives the initial data, `steerEnvelope_steerSystemOf` the envelope of the steer bootstrap, and
`ModelHypParts.modelHyp_of_parts` puts them together.
-/

public section

noncomputable section

open Set

namespace AffineCore.StageAnalysis

/-- Given parts `M1` to `M4` of Lemma 4.14 along the kick family, the read-off steer system of every
member satisfies the model hypothesis with error `(1 + kRed + kChi1 + kW0 + kV0) εs`. -/
theorem SteerReductionModelStatement.proof (h1 : SteerReductionLengthStatement)
    (h2 : SteerReductionVorticityStatement)
    (h3 : SteerReductionSlopeStatement) (h4 : SteerReductionAmplitudeStatement) :
      SteerReductionModelStatement := by
  intro W L P ε εs N1 k hW hL hLD hP hPW hε hεle hεs hsmall hk hsched m lam t' hND hhyp
  have h2m : 2 ≤ m := hhyp.2.1
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  set S := Protocol.familyReadout W P N1 k (n + 1) lam
  set M := steerSystemOf P N1 k S (n + 1) lam t'
  have hF :=
    Skeleton.StageAux.SteerClosedFacts.facts_of_hypRuns (n := n) hW hP hsmall hsched hND hhyp
  obtain ⟨a1, a2, a3, a4, a5⟩ :=
    h1 W L P ε εs N1 k hW hL hLD hP hPW hε hεle hεs hsmall hk hsched (n + 1) lam t' hND hhyp
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ :=
    h2 W L P ε εs N1 k hW hL hLD hP hPW hε hεle hεs hsmall hk hsched (n + 1) lam t' hND hhyp
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ :=
    h3 W L P ε εs N1 k hW hL hLD hP hPW hε hεle hεs hsmall hk hsched (n + 1) lam t' hND hhyp
  obtain ⟨d1, d2⟩ :=
    h4 W L P ε εs N1 k hW hL hLD hP hPW hε hεle hεs hsmall hk hsched (n + 1) lam t' hND hhyp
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
    refine Skeleton.StageAux.SteerSystemBridge.steerData_steerSystemOf hF.Gam_pos hχ1 hW0 hv0
      ?_ ?_ ?_ hF.Lam_pos ?_ hμ0 ht1 ht2 hF.tB_eq_tOne
    all_goals rw [hδ]
    · linarith
    · linarith
    · linarith
    · linarith [hF.Lam_inv_le]
  have hEnv : M.SteerEnvelope P.cLam :=
    Skeleton.StageAux.SteerSystemBridge.steerEnvelope_steerSystemOf hF.Gam_pos hF.chiOne_pos hBS
  exact Skeleton.StageAux.ModelHypParts.modelHyp_of_parts hEq hC hD hμ hEnv
    (by rw [hδ]; linarith) le_rfl

end AffineCore.StageAnalysis
