/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Composition
import AffineCore.Cascade.Construction.HattedFrame
import AffineCore.Cascade.Construction.HypFacets

/-!
# Hatted frames exist at every stage

Under the base cascade hypotheses of stage `m`, the flow map of layer `m` and its inverse extend to
smooth maps on `(0, T*)` that agree with the readout on the window and satisfy `HattedFrameAt`
(`HattedFrameAtExistsClosed.proof`). The proof builds them on an auxiliary frame with `ℓ = 1` and
unit weight through `HattedFrame.FrameInputs`.
-/

public section

namespace AffineCore.Cascade

open Set

/-- `HattedFrameAtExists` at every stage: smooth extensions of the flow maps of layer `m` to
`(0, T*)` with `HattedFrameAt`, built on the frame `t0 = 0`, `tin = t_in(m)`, `ℓ = 1`,
`π_L = max(1, T* - t_in(m))`. -/
theorem HattedFrameAtExistsClosed.proof : HattedFrameAtExistsClosed := by
  intro W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster hbase
  have htin : 0 < S.tIn m := hbase.tIn_pos
  have hT : S.tIn m < S.Tstar := hbase.tIn_lt_Tstar
  let D : CascadeClasses.Frame :=
    { t0 := 0, tin := S.tIn m, Tstar := S.Tstar, ell := 1, piL := max 1 (S.Tstar - S.tIn m),
      wt := fun _ ↦ 1, t0_lt_tin := htin, tin_lt_Tstar := hT, ell_pos := one_pos,
      one_le_piL := le_max_left _ _, ellInv_le_piL := by rw [inv_one]; exact le_max_left _ _,
      length_le_piL := le_max_right _ _, wt_pos := fun _ _ ↦ one_pos,
      wt_le_one := fun _ _ ↦ le_rfl }
  have h : Construction.Cascade.HattedFrame.FrameInputs D S P N1 k m :=
    ⟨rfl, rfl, rfl, hbase.dbelow_smooth_open⟩
  have hMd : ∀ t ∈ S.Iwin m,
      HasDerivWithinAt (S.M m) ((S.Dbelow P N1 k m t).comp (S.M m t)) (S.Iwin m) t :=
    fun t ht ↦ hbase.frame_ode ht
  have hMc : ContinuousOn (S.M m) (S.Iwin m) := fun t ht ↦ (hMd t ht).continuousWithinAt
  have hinv : ∀ t ∈ S.Iwin m, (S.M m t).comp (S.Minv m t) = ContinuousLinearMap.id ℝ _ ∧
      (S.Minv m t).comp (S.M m t) = ContinuousLinearMap.id ℝ _ :=
    fun t ht ↦ ⟨(hbase.inv ht).2, (hbase.inv ht).1⟩
  obtain ⟨hsM, hsMi, hii, hdM, hdMi, hag⟩ :=
    Construction.Cascade.HattedFrame.package h hMc hMd hinv
  refine ⟨Construction.Cascade.HattedFrame.Mhat h, Construction.Cascade.HattedFrame.MhatInv h, hsM,
    hsMi,    ⟨hsM, hsMi, fun t ht ↦ ⟨(hii t ht).2, (hii t ht).1⟩, hdM, hdMi, hag⟩, hag⟩

end AffineCore.Cascade
