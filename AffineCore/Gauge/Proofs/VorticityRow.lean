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
import AffineCore.Gauge.Framework.Ladder.RowV34

/-!
# Proposition 4.11, row E4: integrating the vorticity equation

From the ladder of the right side (`V3_4`) and the weight comparisons (`V3_7`, `V3_8`) with ratio
`r ≤ ρ`, the vorticity `Ω_p` is laddered to order `n + 1` with bound `C_W σ_p` and the E4 weights
(`VorticityRowStatement.proof`).
-/

public section

noncomputable section
open Set

namespace AffineCore

namespace VorticityRowStatement

open MasterRun Ladders TimeRegularity

/-- The integration step at fixed `l`, `p`. -/
private theorem V3_9_core {run : MasterRun} {H : run.Facts} {C : CSeq} {n l p : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hp : 1 ≤ p) (hpl : p + 1 ≤ l)
    (h34 : run.V3_4_concl C n l p) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ MasterPhi.rho run.phiEnv)
    (h37 : run.V3_7_stmt l p r) (h38 : run.V3_8_stmt l p r) :
    IsLaddered (stepSeq C n (MasterPhi.Phi run.phiEnv .E4 n C)) (n + 1) (run.tIn l) (run.tB l)
      (run.Omega p) (run.W.CW * run.sig p) run.X (run.ampE4 p) l := by
  obtain ⟨hVG, hVS⟩ := h34
  have hlow := memE4 hI (by omega) hp hpl
  have hl1 : 1 ≤ l := by omega
  have hsub1 : Icc (run.tIn l) (run.t1 l) ⊆ Icc (run.tIn l) (run.tB l) :=
    Icc_subset_Icc le_rfl (H.t1_lt_tB l hl1).le
  have hsub2 : Icc (run.t1 l) (run.tB l) ⊆ Icc (run.tIn l) (run.tB l) :=
    Icc_subset_Icc ((H.tIn_lt_tA l hl1).trans (H.tA_lt_t1 l hl1)).le le_rfl
  have hb0 : ∀ j ≤ l, 0 ≤ r * run.ampE4 p j := fun j _ ↦ mul_nonneg hr0 (run.ampE4_nonneg H p j)
  have hXG := hVG.integrate_ofFn (Xf := run.Omega p)
    (fun t ht ↦ (H.Omega_ode l p hp hpl t (hsub1 ht)).mono hsub1) hpl
    (fun j _ ↦ H.X_pos j) (fun i j hij _ ↦ H.X_mono i j hij) (fun t ht ↦ hlow.size t (hsub1 ht))
    (fun j ↦ r * run.ampE4 p j) hb0 h38.1 (fun j hj hjl ↦ (h37 j hj hjl).1)
  have hXS := hVS.integrate_ofFn (Xf := run.Omega p)
    (fun t ht ↦ (H.Omega_ode l p hp hpl t (hsub2 ht)).mono hsub2) hpl
    (fun j _ ↦ H.X_pos j) (fun i j hij _ ↦ H.X_mono i j hij) (fun t ht ↦ hlow.size t (hsub2 ht))
    (fun j ↦ r * run.ampE4 p j) hb0 h38.2 (fun j hj hjl ↦ (h37 j hj hjl).2)
  have hX := hXG.glue hXS hlow.smooth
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

end VorticityRowStatement

/-- The leaf `V3_9` of Proposition 4.11 for every readout run. -/
theorem VorticityRowStatement.proof : VorticityRowStatement := by
  intro run H C n l p hI _ hp hpl h34 h37 h38 hr0 hr
  exact AffineCore.VorticityRowStatement.V3_9_core hI hp hpl h34 hr0 hr h37 h38

end AffineCore

end
