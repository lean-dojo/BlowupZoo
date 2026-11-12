/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.BoxesGeneric
public import AffineCore.Skeleton.Framework.StageAux.BoxesGrowth
public import AffineCore.Skeleton.Framework.StageAux.BlendRates

/-!
# Cap on the relative tilt of the new layer during the blend

During the blend phase the relative tilt of the new layer stays within `vthTopDriftA s` of its value
at `ta`, and at `ta` the recovered growth boxes put it in `[vthTopLoR s, vthTopHiR s]`. So its
absolute value is at most `vthTopCap` (`abs_vthTop_le_vthTopCap`). `vthTopRate` is the matching
bound on its rate of change.
-/

public section

noncomputable section

open Set

namespace AffineCore.Skeleton.StageAux
namespace BlendCaps

open BoxesGeneric AffineCore.Protocol AffineCore.Protocol.StageSetup

/-- Cap on the absolute relative tilt of the new layer in the blend:
`(max |vthTopLoR| |vthTopHiR| + vthTopDriftA) s`. -/
@[expose] def vthTopCap (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts) (pd : ProtocolData)
    (n : ℕ) : ℝ :=
  (max |cG.box.vthTopLoR| |cG.box.vthTopHiR| + cB.vthTopDriftA) * tiltScaleAt pd n

/-- For `n ≥ 1` the two definitions of the relative tilt of the top layer agree,
`BoxesGrowth.relTilt = varthetaIdx`. -/
theorem relTilt_last_eq {n : ℕ} (hn : 1 ≤ n) (P : Planting (n + 1)) (x : StageState (n + 1)) :
    BoxesGrowth.relTilt P x (Fin.last n) = varthetaIdx P x (Fin.last n) := by
  have h : ¬ ((Fin.last n).val = 0) := by simp only [Fin.val_last]; omega
  unfold BoxesGrowth.relTilt varthetaIdx
  rw [dite_eq_right h, dite_eq_right h]
  rfl

/-- A state in the recovered growth bands has the relative tilt of the new layer in
`[vthTopLoR s, vthTopHiR s]`. -/
theorem vthTop_window_of_growthRecovered {cG : BoxesGrowth.GrowthBoxConsts} {pd : ProtocolData}
    {n : ℕ} (hn : 1 ≤ n) {x : StageState (n + 1)}
    (h : (Boxes.ofList (BoxesGrowth.growthList cG pd n)
      (BoxesGrowth.growthC cG pd n)).InRecovered x) :
    cG.box.vthTopLoR * tiltScaleAt pd n ≤ varthetaIdx (setupAt pd n).P x (Fin.last n) ∧
      varthetaIdx (setupAt pd n).P x (Fin.last n) ≤ cG.box.vthTopHiR * tiltScaleAt pd n := by
  have hrec := (BoxesGrowth.inRecovered_iff cG.box (setupAt pd n).P
    (BoxesGrowth.Frozen.ofStage cG.cap pd n) x).1 h
  obtain ⟨-, -, -, hvth, -⟩ := hrec
  rw [relTilt_last_eq hn] at hvth
  exact hvth

/-- In the assumed blend bands, and with the relative tilt of the new layer in its recovered growth
window at the start of the blend, its absolute value is at most `vthTopCap`. -/
theorem abs_vthTop_le_vthTopCap {cG : BoxesGrowth.GrowthBoxConsts} {cB : BlendBoxConsts}
    {pd : ProtocolData} {n : ℕ} {x : StageState (n + 1)} (hA : (blendBoxes cB pd n).InAssumed x)
    (hs : 0 ≤ tiltScaleAt pd n)
    (hstart : cG.box.vthTopLoR * tiltScaleAt pd n ≤
        varthetaIdx (setupAt pd n).P (blendStart pd n) (Fin.last n) ∧
      varthetaIdx (setupAt pd n).P (blendStart pd n) (Fin.last n) ≤
        cG.box.vthTopHiR * tiltScaleAt pd n) :
    |varthetaIdx (setupAt pd n).P x (Fin.last n)| ≤ vthTopCap cG cB pd n := by
  have hb := bound_of_inAssumed_blend hA (spec_varthetaTopB_mem cB pd n)
  simp only [specVarthetaTopB] at hb
  have hM : |varthetaIdx (setupAt pd n).P (blendStart pd n) (Fin.last n)| ≤
      max |cG.box.vthTopLoR| |cG.box.vthTopHiR| * tiltScaleAt pd n := by
    rw [abs_le]
    constructor
    · have : -(max |cG.box.vthTopLoR| |cG.box.vthTopHiR|) ≤ cG.box.vthTopLoR := by
        have := neg_abs_le cG.box.vthTopLoR
        have := le_max_left |cG.box.vthTopLoR| |cG.box.vthTopHiR|
        linarith
      nlinarith [hstart.1]
    · have : cG.box.vthTopHiR ≤ max |cG.box.vthTopLoR| |cG.box.vthTopHiR| :=
        (le_abs_self _).trans (le_max_right _ _)
      nlinarith [hstart.2]
  obtain ⟨hM1, hM2⟩ := abs_le.1 hM
  unfold vthTopCap
  rw [add_mul, abs_le]
  constructor <;> linarith [hb.1, hb.2]

/-- Rate bound for the relative tilt of the new layer in the blend: `vthTopCap` times the strain of
the older layers acting across the angles between them, plus `omPrevR σ_{j-1} vthTopCap²`. -/
@[expose]
def vthTopRate (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts) (pd : ProtocolData)
    (n : ℕ) : ℝ :=
  vthTopCap cG cB pd n *
      (∑ k : Fin (n + 1), if k < prevIdx n then
        BlendRates.omOldAbsB cB * sigAt pd k * (2 * BlendRates.oldTiltSumB cB pd n k +
            vthTopCap cG cB pd n)
        else 0) +
    cB.omPrevR * sigAt pd (n - 1) * vthTopCap cG cB pd n ^ 2

end BlendCaps
end AffineCore.Skeleton.StageAux

end
