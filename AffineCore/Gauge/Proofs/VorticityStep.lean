/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Proofs.VorticityHighStage
import AffineCore.Gauge.Proofs.VorticityLowStage
import AffineCore.Gauge.Proofs.VorticityRhsMember
import AffineCore.Gauge.Proofs.VorticityRow
import AffineCore.Gauge.Proofs.VorticitySinTiltMember
import AffineCore.Gauge.Proofs.VorticitySmallness
import AffineCore.Gauge.Proofs.VorticityTiltMember

/-!
# Proposition 4.11, row E4: the induction step for the vorticities

The step of Proposition 4.11 for row E4: if every row holds to order `n`, the vorticity `Ω_p` of
each landed layer `p < l` is laddered to order `n + 1` with bound `C_W σ_p` and the E4 weights
(`VorticityStepStatement.proof`). Its equation is `Ω_p' = -A_p sin(tilt_p)` (Lemma 4.17 (v)). The
leaves ladder the tilt in the growth and blend phases and in the steer (`V3_1`), pass to `sin` under
small size (`V3_small`, `V3_2`), multiply by the gradient amplitude (`V3_4`), compare the weights
(`V3_7`, `V3_8`) and integrate (`V3_9`).
-/

public section

namespace AffineCore

/-- The induction step for row E4 of Proposition 4.11: if every row holds to order `n`, the
vorticity of each landed layer `p < l` is laddered to order `n + 1` with bound `C_W σ_p` and the E4
weights. -/
theorem VorticityStepStatement.proof : VorticityStepStatement := by
  intro run H C n hI l hl p hp hpl
  have hl2 : 2 ≤ l := by omega
  have c2 := VorticitySinTiltMemberStatement.proof run H C n l p hl2 hp hpl
    (VorticityTiltMemberStatement.proof run H C n l p hI hl2 hp hpl)
    (VorticitySmallnessStatement.proof run H l p hl2 hp hpl)
  exact VorticityRowStatement.proof run H C n l p hI hl2 hp hpl
    (VorticityRhsMemberStatement.proof run H C n l p hI hl2 hp hpl c2)
    (VorticityHighStageStatement.proof run H l p hl2 hp hpl)
    (VorticityLowStageStatement.proof run H l p hl2 hp hpl) (MasterPhi.rho_nonneg _) le_rfl

end AffineCore
