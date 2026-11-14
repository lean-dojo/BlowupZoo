/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.GExpansionRec

/-!
# The growth expansion, item I1

We prove `GexpI1Rec`: along a generic growth run that stays in the assumed bands and in the
recovered bands of the top two layers (`GExpansion.Along`), the gradient amplitude of the previous
layer stays within relative error `kEpsA εs` of `σ^2`, with `σ = sigJ d` the gradient scale of the
previous layer. It is the first of the four items behind the growth windows `GexpWindowRec`,
`GexpGammaRec` and `GexpWindowAkRec`.
-/

public section

noncomputable section

open Set Real

namespace AffineCore
namespace Leaves
namespace GexpI1Rec

open AffineCore.Protocol AffineCore.Leaves AffineCore.Skeleton.StageAux
    AffineCore.Skeleton.StageAux.GExpansion
  AffineCore.Skeleton.StageAux.RecoverGTop AffineCore.Skeleton.StageAux.BoxesGrowth

/-- Item I1 with the constant `kClock + 4 kRhoIncr`: along a generic growth run in `Along`, the
gradient ratio `Aamp / σ^2` of the previous layer is within `(kClock + 4 kRhoIncr) εs` of `1`. -/
private theorem c3g_I1_of (d : LeafData) (hst : GenStanding d) (c : ℝ)
    (x : ℝ → StageState (d.j + 1))
    (hA : Along d c x) : I1 d c x (d.L.kClock + 4 * d.L.kRhoIncr) := by
  intro t ht
  have hj := hst.one_le
  have hrec := (hA.2.2.2 t ht).aPrev
  have hR : d.cG.box.aPrevR = (d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS := by rw [hst.hcGeq]; rfl
  have hσ : (Frozen.ofStage d.cG.cap d.pd d.j).sig (prevIdx d.j) = sigJ d := sigJ_eq d hj
  have hidx : (⟨d.j - 1, by omega⟩ : Fin (d.j + 1)) = prevIdx d.j := rfl
  rw [hidx]
  change 1 - d.cG.box.aPrevR ≤
      ampRatio (Readout.stageSetup d.pd d.j).P (Frozen.ofStage d.cG.cap d.pd d.j).sig (x t)
      (prevIdx d.j) ∧
    ampRatio (Readout.stageSetup d.pd d.j).P (Frozen.ofStage d.cG.cap d.pd d.j).sig (x t)
      (prevIdx d.j) ≤ 1 + d.cG.box.aPrevR at hrec
  unfold ampRatio at hrec
  rw [hσ, hR] at hrec
  rw [abs_le]
  constructor <;> linarith [hrec.1, hrec.2]

/-- In standing `kClock + 4 kRhoIncr ≤ kEpsA`, which turns `c3g_I1_of` into the item with
`kEpsA`. -/
private theorem c3g_kA_le_kEpsA (d : LeafData) (hst : GenStanding d) :
    d.L.kClock + 4 * d.L.kRhoIncr ≤ d.L.kEpsA := by
  have h := hst.hDom.kEpsA_dom2
  have hA : 0 ≤ d.L.kARate := by
    have h1 := hst.hDom.kARate_dom
    have h2 := hst.hL.kRhoRate_pos
    have h3 := hst.hL.kLogPRate_pos
    linarith
  have hCT : 0 ≤ d.W.CT := by change 0 ≤ 2 * d.W.CS; linarith [hst.hW.CS_gt]
  nlinarith [mul_nonneg hA hCT]

end GexpI1Rec

open AffineCore.Skeleton.StageAux AffineCore.Skeleton.StageAux.GExpansion in
/-- Along every generic growth run in `Along`, `|Aamp_prev / σ^2 - 1| ≤ kEpsA εs`. -/
theorem GexpI1Rec.proof : GexpI1Rec := by
  intro d c x hst hA t ht
  have h := Leaves.GexpI1Rec.c3g_I1_of d hst c x hA t ht
  have hk := Leaves.GexpI1Rec.c3g_kA_le_kEpsA d hst
  exact h.trans (mul_le_mul_of_nonneg_right hk hst.hεs.le)

end Leaves
end AffineCore
