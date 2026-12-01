/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.BootBReadback.SteerBlend

public import AffineCore.Skeleton.Leaves.GExpansionRec
import AffineCore.Skeleton.Framework.StageAux.SteerM3Core
import AffineCore.Skeleton.Framework.StageAux.SteerDictionary

/-!
# The `calG` window read back into the family readout

`calG_memScaled_of_window` transfers the window of the normal gradient `calG` around `Aamp κ` from
the family trajectory to the family readout at stage `n + 2`, in the scaled relative tolerance form
used by Lemma S.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GWindowReadback

open Leaves Protocol AffineCore.StageAnalysis

/-- `|G - s| ≤ K s` with `0 < K ≤ tol` puts `G` in the scaled relative window of tolerance `tol`
around `s`. -/
private theorem memScaled_of_abs_window {G s K tol : ℝ} (hK0 : 0 < K) (hK : K ≤ tol)
    (h : |G - s| ≤ K * s) : (Window.relTol tol).MemScaled s G := by
  have hs : 0 ≤ s := by
    by_contra hneg
    have : K * s < 0 := mul_neg_of_pos_of_neg hK0 (not_le.1 hneg)
    linarith [abs_nonneg (G - s)]
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hKs := mul_le_mul_of_nonneg_right hK hs
  change (1 - tol) * s ≤ G ∧ G ≤ (1 + tol) * s
  constructor <;> nlinarith

/-- On the stage window, the readout `calG` of stage `n + 2` lies in the relative window of
tolerance `tol` around `Aamp_{n+1} κ`. -/
theorem calG_memScaled_of_window (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {n : ℕ} (l : ℝ) {t : ℝ}
    (hw : Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1) ≤ t ∧
      t ≤ Readout.tB (Protocol.protocolData W.CS P N1 k) (n + 1)) {K tol : ℝ}
    (hwin : |GrowthReadings.calGState (Protocol.protocolData W.CS P N1 k).pr.eta
        (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P t
        ((Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t)
        (Fin.last (n + 1)) -
      Readings.Aamp (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
        ((Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t)
        ⟨n, by omega⟩ *
        (‖Readings.zeta (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
            ((Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).family
              (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t)
            (Fin.last (n + 1))‖ *
          Real.sin (BoxesGrowth.relTilt
            (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
            ((Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).family
              (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t)
            (Fin.last (n + 1))))| ≤
      K * (Readings.Aamp (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
        ((Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t)
        ⟨n, by omega⟩ *
        (‖Readings.zeta (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
            ((Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).family
              (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t)
            (Fin.last (n + 1))‖ *
          Real.sin (BoxesGrowth.relTilt
            (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
            ((Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).family
              (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t)
            (Fin.last (n + 1))))))
    (hK0 : 0 < K) (hK : K ≤ tol)
    (hζ : Readings.zeta (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
        ((Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t)
        (Fin.last (n + 1)) ≠ 0) :
    (Window.relTol tol).MemScaled
      ((Protocol.familyReadout W P N1 k (n + 2) l).Aamp P N1 (n + 1) t *
        kappa (Protocol.familyReadout W P N1 k (n + 2) l) (n + 2) t)
      ((Protocol.familyReadout W P N1 k (n + 2) l).calG P N1 k (n + 2) t) := by
  have hcalG := SteerM3Core.m3_calG_eq W P N1 k (m := n + 1) l hw
  have hA := BootBReadback.familyReadout_Aamp_eq W P N1 k l hw ⟨n, by omega⟩
  have hζS : (Protocol.familyReadout W P N1 k (n + 2) l).zeta (n + 2) t ≠ 0 := by
    have hz := Bridge.familyReadout_zeta_eq W P N1 k l hw (Fin.last (n + 1))
    simp only [Fin.val_last] at hz
    rw [hz]; exact hζ
  have hκ := SteerDictionary.familyReadout_kappa_eq_kapSt W P N1 k l hw hζS
  rw [hcalG, hκ]
  change (Window.relTol tol).MemScaled
    ((Protocol.familyReadout W P N1 k (n + 2) l).Aamp P N1
        ((⟨n, by omega⟩ : Fin (n + 2)).val + 1) t *
      SteerBoxesState.kapSt (Nat.succ_pos n)
        (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
        ((Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t)) _
  rw [hA]
  unfold SteerBoxesState.kapSt SteerBoxesState.chiSt
  rw [SteerAlong.relTiltTop_eq_relTilt]
  exact memScaled_of_abs_window hK0 hK hwin

end GWindowReadback
end StageAux
end Skeleton
end AffineCore
