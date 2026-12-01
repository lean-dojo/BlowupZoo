/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Gauge.Framework.Ladder.Integrate

public import AffineCore.Gauge.Leaves.R06

/-!
# Proposition 4.11, row E3: integrating the amplitude equation

From the ladders of the right side for every profile (`V4_1`) and the comparisons (`V4_7`, `V4_8`)
with ratio `r ≤ ρ`, the amplitude `-Θ_q` is laddered to order `n + 1` with the E3 weights
(`AmplitudeRowStatement.proof`).
-/

public section

noncomputable section
open Set

namespace AffineCore

open Ladders TimeRegularity

namespace AmplitudeRowStatement

/-- `V4_9_stmt` at fixed `l`, `q` and ratio `r`. -/
private theorem assembly (run : MasterRun) (H : run.Facts) (C : CSeq) (n l q : ℕ) (r : ℝ) :
    run.V4_9_stmt H C n l q r := by
  intro hI hl hq hql h1 h7 h8 hr0 hr
  have hl1 : 1 ≤ l := by omega
  obtain ⟨e, he0, he1, he2, he3, he4, hG⟩ := hI .E7G l hl1 q hq (by omega)
  have he : run.IsGProfile q l e := ⟨he0, he1, he2, he3, he4⟩
  have hV := h1 e he hG
  have hlow := MasterRun.memE3 hI hq hql
  have hX := hV.integrate_ofFn (Xf := run.Pamp q) (fun t ht ↦ H.P_ode l q hq hql t ht) (by omega)
    (fun j _ ↦ H.X_pos j) (fun i j hij _ ↦ H.X_mono i j hij) hlow.size
    (fun j ↦ r * run.ampE3 q j) (fun j hj ↦ mul_nonneg hr0 (Ladder.ofFn_amp_nonneg hlow.wf hj))
    (h8 e he) (h7 e he)
  refine IsLaddered.of_ladderMem (hlow.splice hX (rho := r) ?_ ?_ ?_)
  · rw [Ladder.L_ofFn_const_mul]
  · intro k _ hkn
    rw [stepSeq_apply_of_le _ _ hkn]
  · rw [stepSeq_apply_succ, CSeq.shift_apply, Nat.add_sub_cancel]
    refine le_trans ?_ (le_max_right _ _)
    have hD : MasterPhi.LeUpTo (CSeq.convN ![C, C, C]) (MasterPhi.E run.phiEnv C) n :=
      MasterPhi.convN3_ingredients_le_E run.phiEnv fun s ↦ by
        fin_cases s <;> exact MasterPhi.le_B run.phiEnv C n
    exact MasterPhi.closing_E1 run.phiEnv hD hr

end AmplitudeRowStatement

/-- The leaf `V4_9` of Proposition 4.11 for every readout run. -/
theorem AmplitudeRowStatement.proof : AmplitudeRowStatement :=
  fun run H C n l q ↦ AffineCore.AmplitudeRowStatement.assembly run H C n l q _

end AffineCore

end
