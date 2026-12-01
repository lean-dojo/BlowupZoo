/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.Bridge

public import AffineCore.Skeleton.Statement.StageAnalysis.Reduction
public import AffineCore.Skeleton.Framework.StageAux.SteerBoxesState

/-!
# Readout names of the steer quantities

On the stage window of stage `n + 1`, the tilt gap `vartheta` and the quantity `kappa` of the top
layer `n + 2` of a family readout are the state quantities `relTiltTop` and `kapSt` of the steer
model, evaluated at the member state of the family.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace SteerDictionary

open SkeletonReadout AffineCore.StageAnalysis

/-- On `[tIn, tB]` of stage `n + 1`, the readout tilt gap of layer `n + 2` is `relTiltTop` of the
member state. -/
private theorem familyReadout_vartheta_eq_relTiltTop (W : StageWindows) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) {n : ℕ} (l : ℝ) {t : ℝ}
    (hw : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1) ≤ t ∧
      t ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) (n + 1)) :
    (Protocol.familyReadout W P N1 k (n + 2) l).vartheta (n + 2) t =
      SteerAlong.relTiltTop (Nat.succ_pos n)
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t) := by
  rw [Bridge.vartheta_succ_succ]
  have h1 := Bridge.familyReadout_phi_eq W P N1 k l hw (Fin.last (n + 1))
  have h2 := Bridge.familyReadout_phi_eq W P N1 k l hw ⟨n, by omega⟩
  simp only [Fin.val_last] at h1
  rw [h1, h2]
  rfl

/-- On `[tIn, tB]` of stage `n + 1`, with a nonzero top covector, the readout
`kappa = e^{rho} sin ϑ` of layer `n + 2` is `kapSt` of the member state. -/
theorem familyReadout_kappa_eq_kapSt (W : StageWindows) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) {n : ℕ} (l : ℝ) {t : ℝ}
    (hw : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1) ≤ t ∧
      t ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) (n + 1))
    (hζ : (Protocol.familyReadout W P N1 k (n + 2) l).zeta (n + 2) t ≠ 0) :
    kappa (Protocol.familyReadout W P N1 k (n + 2) l) (n + 2) t =
      SteerBoxesState.kapSt (Nat.succ_pos n)
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t) := by
  unfold kappa SteerBoxesState.kapSt SteerBoxesState.chiSt SkeletonReadout.rho
  rw [Real.exp_log (norm_pos_iff.2 hζ), familyReadout_vartheta_eq_relTiltTop W P N1 k l hw]
  have hz := Bridge.familyReadout_zeta_eq W P N1 k l hw (Fin.last (n + 1))
  simp only [Fin.val_last] at hz
  rw [hz]
  rfl

end SteerDictionary
end StageAux
end Skeleton
end AffineCore
