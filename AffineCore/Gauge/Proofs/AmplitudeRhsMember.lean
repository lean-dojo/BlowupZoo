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
# Proposition 4.11, row E3: the ladder of the right side

For a profile `e` of the effective gradient `calG_q` (`IsGProfile`), the right side
`VP = N_q⁻¹ calG_q |ζ_q|⁻¹ Ω_q` of the amplitude equation is laddered to order `n` with size `SVP q`
and weights `ampVP` (`AmplitudeRhsMemberStatement.proof`). It is the product rule for three ladders:
`calG_q`, `|ζ_q|⁻¹` from row E2 and `Ω_q` from row E4.
-/

public section

noncomputable section
open Set

namespace AffineCore

open Ladders TimeRegularity

namespace AmplitudeRhsMemberStatement

/-- The size `TzInv l q` of `|ζ_q|⁻¹` is nonnegative. -/
private theorem TzInv_nonneg (run : MasterRun) (H : run.Facts) (l q : ℕ) : 0 ≤ run.TzInv l q :=
  MasterRun.hatS_nonneg_of (inv_nonneg.2 H.hW.zetaLo_pos.le) _

/-- The weights `ampVP` are nonnegative for a nonnegative profile. -/
private theorem ampVP_nonneg (run : MasterRun) (H : run.Facts) (l q : ℕ) {e : ℕ → ℝ}
    (he0 : ∀ j, 0 ≤ e j) (hTG : 0 ≤ run.TG l q e) (j : ℕ) : 0 ≤ run.ampVP l q e j := by
  unfold MasterRun.ampVP
  refine mul_nonneg (H.Ninv_nonneg q) (add_nonneg (add_nonneg ?_ ?_) ?_)
  · exact mul_nonneg (mul_nonneg (TzInv_nonneg run H l q) (run.TOm_nonneg H l q))
      (mul_nonneg (run.unitU_nonneg H q) (he0 j))
  · exact mul_nonneg (mul_nonneg hTG (run.TOm_nonneg H l q))
        (MasterRun.ite_nonneg (run.ampE2_nonneg H q j))
  · exact mul_nonneg (mul_nonneg hTG (TzInv_nonneg run H l q)) (run.ampE4_nonneg H q j)

/-- Under the induction hypothesis `|ζ_q|⁻¹` is laddered with bound `ζ_lo⁻¹` and the E2 weights
(none for `q = 1`). -/
private theorem memZinv {run : MasterRun} {H : run.Facts} {C : CSeq} {n l q : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hl : 1 ≤ l) (hq : 1 ≤ q) (hql : q ≤ l) :
    LadderMem C n (run.tIn l) (run.tB l) (fun t ↦ (run.zetaAbs q t)⁻¹) run.W.zetaLo⁻¹
      (Ladder.ofFn run.X (fun j ↦ if 2 ≤ q then run.ampE2 q j else 0) l) := by
  by_cases hq2 : 2 ≤ q
  · simp only [ite_eq_left hq2]
    exact (MasterRun.memE2zeta hI hl hq2 hql).2
  · simp only [ite_eq_right hq2]
    obtain rfl : q = 1 := by omega
    have h1 : ∀ t ∈ Icc (run.tIn l) (run.tB l), (run.zetaAbs 1 t)⁻¹ = (1 : ℝ) := fun t ht ↦ by
      rw [H.zetaAbs_one l hl t ht, inv_one]
    have hS : ‖(1 : ℝ)‖ ≤ run.W.zetaLo⁻¹ := by
      rw [norm_one]
      exact (one_le_inv₀ H.hW.zetaLo_pos).2 H.hW.zetaLo_lt_one.le
    refine (LadderMem.of_eqOn_const C n (run.tIn_lt_tB H hl) (1 : ℝ) h1 hS).ladder_mono
      (Ladder.WF_ofFn (fun _ _ ↦ le_rfl) (fun j _ ↦ H.X_pos j)) (fun k _ _ ↦ ?_)
    simp

/-- The laddered size of `|ζ_q|⁻¹` is at most `TzInv l q`. -/
private theorem hatS_zinv_le (run : MasterRun) (H : run.Facts) (l q : ℕ) :
    hatS run.W.zetaLo⁻¹ (Ladder.ofFn run.X (fun j ↦ if 2 ≤ q then run.ampE2 q j else 0) l) ≤
      run.TzInv l q := by
  refine hatS_le (le_hatS_left _ _) (le_trans ?_ (le_hatS_right _ _))
  rw [Ladder.ampSum, Ladder.ampSum, Ladder.L_ofFn, Ladder.L_ofFn]
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (pow_nonneg (H.X_pos j).le _)
  split_ifs
  · exact le_rfl
  · exact run.ampE2_nonneg H q j

/-- The weights `ampVP` are `N_q⁻¹` times the three-term product combination of the weights of
`calG`, `|ζ|⁻¹` and `Ω`. -/
private theorem ampVP_eq (run : MasterRun) (l q : ℕ) (e : ℕ → ℝ) (j : ℕ) :
    run.Ninv q * (∑ s : Fin 3,
      (∏ s' ∈ Finset.univ.erase s, ![run.TG l q e, run.TzInv l q, run.TOm l q] s') *
      ![fun j ↦ unitU run.sig run.Gam q * e j, fun j ↦ if 2 ≤ q then run.ampE2 q j else 0,
        run.ampE4 q] s j) = run.ampVP l q e j := by
  have e0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have e1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have e2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  simp only [MasterRun.ampVP, Fin.sum_univ_three, e0, e1, e2]
  simp

/-- The product step: with the ladder of `calG_q` of size `SG`, `VP` is laddered with size
`SVP q = N_q⁻¹ SG ζ_lo⁻¹ C_W σ_q`. -/
private theorem core (run : MasterRun) (H : run.Facts) (C : CSeq) (n l q : ℕ) (e : ℕ → ℝ) {SG : ℝ}
    (hTG : run.TG l q e = hatS SG (Ladder.ofFn run.X (fun j ↦ unitU run.sig run.Gam q * e j) l))
    (hSVP : run.SVP q = run.Ninv q * (SG * run.W.zetaLo⁻¹ * (run.W.CW * run.sig q)))
    (hI : RowsHold (run.rowSystem H) C n) (hl : 2 ≤ l) (hq : 1 ≤ q) (hql : q + 1 ≤ l)
    (he : run.IsGProfile q l e)
    (hG : IsLaddered C n (run.tIn l) (run.tB l) (run.G q) SG run.X (fun j ↦
      unitU run.sig run.Gam q * e j) l) :
    run.V4_1_concl C n l q e := by
  have hl1 : 1 ≤ l := by omega
  obtain ⟨he0, _, _, _, _⟩ := he
  have hGm := hG.ladderMem (run.tIn_lt_tB H hl1) (fun j _ ↦
      mul_nonneg (run.unitU_nonneg H q) (he0 j))
    (fun j _ ↦ H.X_pos j)
  have hTG0 : 0 ≤ run.TG l q e := by
    rw [hTG]
    exact MasterRun.hatS_nonneg_of hGm.size_nonneg _
  have hZ := memZinv (C := C) (n := n) hI hl1 hq (by omega)
  have hOm := MasterRun.memE4 hI hl1 hq hql
  have hT0 : hatS SG (Ladder.ofFn run.X (fun j ↦ unitU run.sig run.Gam q * e j) l) ≤
      run.TG l q e := by
    rw [hTG]
  have hT1 := hatS_zinv_le run H l q
  have hT2 : hatS (run.W.CW * run.sig q) (Ladder.ofFn run.X (run.ampE4 q) l) ≤ run.TOm l q := le_rfl
  have hP := LadderMem.prod_ofFn (Cs := ![C, C, C])
    (fs := ![run.G q, fun t ↦ (run.zetaAbs q t)⁻¹, run.Omega q])
    (Ss := ![SG, run.W.zetaLo⁻¹, run.W.CW * run.sig q])
    (Ts := ![run.TG l q e, run.TzInv l q, run.TOm l q])
    (as := ![fun j ↦ unitU run.sig run.Gam q * e j, fun j ↦ if 2 ≤ q then run.ampE2 q j else 0,
      run.ampE4 q]) (X := run.X) (l := l) (n := n) (a := run.tIn l) (b := run.tB l)
    (by intro s; fin_cases s <;>
         simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
           Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
           Fin.reduceFinMk, Matrix.cons_val] <;> assumption) (fun j _ ↦ H.X_pos j)
    (by intro s; fin_cases s <;>
         simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
           Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
           Fin.reduceFinMk, Matrix.cons_val] <;> assumption)
  have hN := (hP.const_mul_nonneg (H.Ninv_nonneg q)).neg
  have key := hN.ladder_congrL
    (Ladder.WF_ofFn (fun j _ ↦ ampVP_nonneg run H l q he0 hTG0 j) (fun j _ ↦ H.X_pos j))
    (fun k ↦ by
      rw [Ladder.L_scale_ofFn, Ladder.L_ofFn, Ladder.L_ofFn]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [ampVP_eq])
  refine (key.congr fun t _ ↦ ?_).size_mono (le_of_eq ?_)
  · simp only [MasterRun.VP, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  · rw [MasterRun.prod_fin_three, hSVP]

/-- `V4_1_stmt` at fixed `l`, `q` and profile `e`. -/
private theorem main (run : MasterRun) (H : run.Facts) (C : CSeq) (n l q : ℕ) (e : ℕ → ℝ) :
    run.V4_1_stmt H C n l q e :=
  fun hI hl hq hql he hG ↦ core run H C n l q e rfl rfl hI hl hq hql he hG

end AmplitudeRhsMemberStatement

/-- The leaf `V4_1` of Proposition 4.11 for every readout run. -/
theorem AmplitudeRhsMemberStatement.proof : AmplitudeRhsMemberStatement :=
  fun run H C n l q e ↦ AffineCore.AmplitudeRhsMemberStatement.main run H C n l q e

end AffineCore

end
