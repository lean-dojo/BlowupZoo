/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Leaves.R06

/-!
# Proposition 4.11, row E5: the tilt in growth

The previous layer's tilt `φ_{l-1}` vanishes in the growth phase `[t_in, t_a]` and, for `l ≤ 2`, in
the blend `[t_a, t_1]`, so it is laddered there with size `0` and zero weights to every order
(`TiltGrowthStatement.proof`).
-/

public section

noncomputable section
open Set

namespace AffineCore

open Ladders

namespace TiltGrowthStatement

/-- A function vanishing on `[a, b]` is laddered there with size `0` and zero weights. -/
private theorem v5g_isLaddered_of_eq_zero {run : MasterRun} (H : run.Facts) (D : CSeq) (n l : ℕ)
    {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : ∀ t ∈ Icc a b, f t = 0) :
    IsLaddered D n a b f 0 run.X (fun _ ↦ 0) l := by
  refine IsLaddered.of_ladderMem
    ((LadderMem.of_eqOn_const D n hab (0 : ℝ) hf norm_zero.le).ladder_congrL
      (Ladder.WF_ofFn (fun _ _ ↦ le_rfl) fun j _ ↦ H.X_pos j) fun k ↦ ?_)
  simp only [Ladder.L_nil, Ladder.L_ofFn, zero_mul, Finset.sum_const_zero]

end TiltGrowthStatement

open AffineCore.TiltGrowthStatement in
/-- The leaf `V5_G` of Proposition 4.11: the previous tilt is laddered with size `0` in growth and,
for `l ≤ 2`, in the blend, because the run facts make it vanish there. -/
theorem TiltGrowthStatement.proof : TiltGrowthStatement := by
  intro run H D n l hl
  exact ⟨v5g_isLaddered_of_eq_zero H D (n + 1) l (H.tIn_lt_tA l hl) (H.phi_zero_G l hl),
    fun hl2 ↦
      v5g_isLaddered_of_eq_zero H D (n + 1) l (H.tA_lt_t1 l hl) (H.phi_zero_Bl12 l hl hl2)⟩

end AffineCore

end
