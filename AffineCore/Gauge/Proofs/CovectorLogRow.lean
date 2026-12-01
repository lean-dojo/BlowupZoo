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
import AffineCore.Gauge.Framework.Ladder.RowV2

/-!
# Proposition 4.11, row E2: integrating the equation of `ρ_q`

From the ladder of the right side (`V2_3`) and the weight comparisons (`V2_7`, `V2_8`) with ratio
`r ≤ ρ`, the integrated quantity `ρ_q` is laddered to order `n + 1` with bound `ρ_+` and the E2
weights (`CovectorLogRowStatement.proof`).
-/

public section

noncomputable section
open Set

namespace AffineCore

namespace CovectorLogRowStatement

open MasterRun Ladders TimeRegularity

/-- The integration step at fixed `l`, `q`: the ladder of `Vrho q` and the comparisons give the
ladder of `ρ_q` at order `n + 1`. -/
private theorem V2_9_core {run : MasterRun} {H : run.Facts} {C : CSeq} {n l q : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hq : 2 ≤ q) (hql : q ≤ l)
    (hV : LadderMem (CSeq.convN ![C, C.bell]) n (run.tIn l) (run.tB l) (run.Vrho q) (run.SVrho q)
      (Ladder.ofFn run.X (run.ampVrho l q) l))
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ MasterPhi.rho run.phiEnv)
    (h7 : run.V2_7_stmt l q r) (h8 : run.V2_8_stmt l q r) :
    IsLaddered (stepSeq C n (MasterPhi.Phi run.phiEnv .E2rho n C)) (n + 1) (run.tIn l) (run.tB l)
      (run.rho q) run.W.rhoPlus run.X (run.ampE2 q) l := by
  have hl : 1 ≤ l := by omega
  have hlow := memE2rho hI hl hq hql
  have hX := hV.integrate_ofFn (Xf := run.rho q) (fun t ht ↦ H.rho_ode l q hq hql t ht) hql
    (fun j _ ↦ H.X_pos j) (fun i j hij _ ↦ H.X_mono i j hij) hlow.size (fun j ↦ r * run.ampE2 q j)
    (fun j _ ↦ mul_nonneg hr0 (run.ampE2_nonneg H q j)) h8 h7
  refine IsLaddered.of_ladderMem (hlow.splice hX (rho := r) ?_ ?_ ?_)
  · rw [Ladder.L_ofFn_const_mul]
  · intro k _ hkn
    rw [stepSeq_apply_of_le _ _ hkn]
  · rw [stepSeq_apply_succ, CSeq.shift_apply, Nat.add_sub_cancel]
    refine le_trans ?_ (le_max_right _ _)
    have hD : MasterPhi.LeUpTo (CSeq.convN ![C, C.bell]) (MasterPhi.E run.phiEnv C) n :=
      MasterPhi.convN2_ingredients_le_E run.phiEnv fun s ↦ by
        fin_cases s
        · exact MasterPhi.le_B run.phiEnv C n
        · exact MasterPhi.bell_le_B run.phiEnv C n
    exact MasterPhi.closing_E1 run.phiEnv hD hr

end CovectorLogRowStatement

/-- The leaf `V2_9` of Proposition 4.11 for every readout run. -/
theorem CovectorLogRowStatement.proof : CovectorLogRowStatement := by
  intro run H C n l q hI hl hq hql hV h7 h8 hr0 hr
  exact AffineCore.CovectorLogRowStatement.V2_9_core hI hq hql hV hr0 hr h7 h8

end AffineCore

end
