/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Leaves.R06
import AffineCore.Gauge.Framework.Ladder.RowV567

/-!
# Proposition 4.11, row E6: from the coefficients to the top pair

If the coefficient matrix `ampGen(â, b̂)` of stage `l` is smooth with `i`-th derivative at most
`ρ E_i (ρ X_l)^(i+1)` for `i ≤ n`, then the top pair satisfies row E6 to order `n + 1`: it is
smooth, bounded by `(1 + Ĉ_Ω)` times the amplitude, and each derivative of order `k ≤ n + 1` is a
linear map of `Y` of norm at most `C_k X_l^k` (`TopPairRowStatement.proof`).
-/

public section

noncomputable section
open Set
open scoped ContDiff

namespace AffineCore

namespace TopPairRowStatement

open MasterRun Ladders TimeRegularity BoussinesqBlowup

/-- The constant of the propagator at order `n + 1`, `Dconst(ρ E) (n+1) 0 ρ^(n+1)`, is at most the
step constant of row E6. -/
private theorem V6_main_const_top (run : MasterRun) (C : CSeq) (n : ℕ) :
    Dconst (fun i ↦ MasterPhi.rho run.phiEnv * MasterPhi.E run.phiEnv C i) (n + 1) 0 *
        MasterPhi.rho run.phiEnv ^ (n + 1) ≤
      stepSeq C n (MasterPhi.Phi run.phiEnv .E6 n C) (n + 1) := by
  rw [stepSeq_apply_succ]
  refine le_trans (le_of_eq ?_) (le_max_right _ _)
  change _ = MasterPhi.PhiE6 run.phiEnv n C
  unfold MasterPhi.PhiE6
  rw [MasterPhi.seq_coe]

/-- Row E6 at stage `l` from the induction hypothesis and the coefficient bounds `V6CoeffConcl`.
-/
private theorem V6_main_core {run : MasterRun} {H : run.Facts} {C : CSeq} {n l : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hl : 1 ≤ l) (hco : run.V6CoeffConcl C n l) :
    RowE6 run.W (stepSeq C n (MasterPhi.Phi run.phiEnv .E6 n C)) (n + 1) l (run.tIn l) (run.tB l)
      run.X run.Pamp run.Y := by
  have h6 : RowE6 run.W C n l (run.tIn l) (run.tB l) run.X run.Pamp run.Y := hI .E6 l hl
  obtain ⟨hsm, hsz, hd⟩ := h6
  obtain ⟨hB, hc⟩ := hco
  have hab := run.tIn_lt_tB H hl
  refine ⟨hsm, hsz, fun k hk hkn ↦ ?_⟩
  rcases Nat.lt_or_ge k (n + 1) with hlt | hge
  · have hkn' : k ≤ n := Nat.lt_succ_iff.1 hlt
    obtain ⟨P, hP, hPt⟩ := hd k hk hkn'
    refine ⟨P, hP, fun t ht ↦ ⟨?_, (hPt t ht).2⟩⟩
    rw [stepSeq_apply_of_le _ _ hkn']
    exact (hPt t ht).1
  · have hk1 : k = n + 1 := le_antisymm hkn hge
    subst hk1
    have hODE : ∀ t ∈ Icc (run.tIn l) (run.tB l), HasDerivWithinAt (run.Y l)
        ((fun t ↦ Layer.ampGen (run.ahat l t) (run.bhat l t)) t (run.Y l t))
          (Icc (run.tIn l) (run.tB l)) t :=
      fun t ht ↦ H.Y_ode l hl t ht
    refine ⟨Pcal (fun t ↦ Layer.ampGen (run.ahat l t) (run.bhat l t)) (run.tIn l)
        (run.tB l) (n + 1),
      Pcal_contDiffOn hab hB (n + 1), fun t ht ↦
        ⟨?_, iteratedDerivWithin_eq_Pcal hab hB hODE (n + 1) t ht⟩⟩
    have hb := norm_iteratedDerivWithin_Pcal_le hab hB (N := n) hc (n + 1) 0 (by omega) t ht
    rw [iteratedDerivWithin_zero, zero_add, mul_pow, ← mul_assoc] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (V6_main_const_top run C n)
        (pow_nonneg (H.X_pos l).le _))

end TopPairRowStatement

/-- The leaf `V6_main` of Proposition 4.11 for every readout run. -/
theorem TopPairRowStatement.proof : TopPairRowStatement := by
  intro run H C n l hI hl hco
  exact AffineCore.TopPairRowStatement.V6_main_core hI hl hco

end AffineCore

end
