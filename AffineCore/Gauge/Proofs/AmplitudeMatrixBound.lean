/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Gauge.Framework.Ladder.Profile
import Mathlib.Analysis.Real.Pi.Bounds

public import AffineCore.Gauge.Leaves.R06
import AffineCore.Gauge.Proofs.VorticitySmallness
import AffineCore.Skeleton.Framework.StageAux.RecoverGParentCore

/-!
# Proposition 4.11, row E6: the coefficients of the top pair

The coefficient matrix `ampGen(â, b̂)` of the system of the top pair is smooth on the stage, and its
`i`-th derivative is at most `ρ E_i (ρ X_l)^(i+1)` for `i ≤ n`
(`AmplitudeMatrixBoundStatement.proof`). Here
`â = calG / (σ_{l-1} |ζ_l|)` and `b̂ = σ_{l-1} |ζ_l| sin φ_l`, laddered by the product rule from the
rows E2, E5 and E7G (`v6c_ahat`, `v6c_bhat`). The first stage is treated separately (`v6c_one`),
where `sin φ₁` follows the explicit steer prescription.
-/

public section

noncomputable section
open Set
open scoped ContDiff

namespace AffineCore

open Ladders TimeRegularity

namespace AmplitudeMatrixBoundStatement

/-- The E2 weights of stage `l ≥ 2` sum to at most `1/2`. -/
private theorem v6c_sum_ampE2_le {run : MasterRun} (H : run.Facts) {l : ℕ} (hl : 2 ≤ l) :
    ∑ j ∈ Finset.range (l + 1), run.ampE2 l j ≤ 1 / 2 := by
  have h := H.ampE2_sum_small l l hl le_rfl
  have : ∑ j ∈ Finset.range (l + 1), run.ampE2 l j =
      ∑ j ∈ Finset.range (l + 1),
        (if l ≤ j then run.Gam l / run.X j * clockQuot run.sig (l - 1) j else 0) := rfl
  rw [this]
  linarith

/-- A profile of the effective gradient sums to at most `ε_old + ε_prev + cSharpG (1 + 2ε)`. -/
private theorem v6c_sum_e_le {run : MasterRun} (H : run.Facts) {l : ℕ} (hl : 2 ≤ l) {e : ℕ → ℝ}
    (he : run.IsGProfile l l e) :
    ∑ j ∈ Finset.range (l + 1), e j ≤
      TimeRegularity.epsGOld run.eps + TimeRegularity.epsGPrev run.eps + TimeRegularity.cSharpG
          run.W run.eps := by
  obtain ⟨_, he1, he2, he3, -⟩ := he
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have h3 : ∑ j ∈ Finset.range (m + 1), e j ≤ TimeRegularity.epsGOld run.eps := by grind
  have h2 : e (m + 1) ≤ TimeRegularity.epsGPrev run.eps := by grind
  have h1 : e (m + 2) ≤ TimeRegularity.cSharpG run.W run.eps := by
    have := he1 (m + 2) le_rfl le_rfl
    rw [show m + 2 - 1 = m + 1 by omega, clockQuot, show m + 2 - 1 = m + 1 by omega,
      div_self (H.sig_pos _).ne', mul_one] at this
    exact this
  linarith

/-- The weights of the current tilt over the whole stage: E1 weights, `s_l` and the steering weight
at stage `l`. -/
def v6cAmpPhi (run : MasterRun) (l j : ℕ) : ℝ :=
  run.ampE1 l j + (MasterRun.ampAt l (run.s l) j +
    MasterRun.ampAt l (steerWeight run.P.cLam run.P.sStar run.varpi l) j)

/-- The size `ε s_l + C_ϑ s_l + C_φ ϖ_l` of the current tilt over the stage. -/
def v6cSPhi (run : MasterRun) (l : ℕ) : ℝ :=
  run.eps * run.s l + run.W.Cvth * run.s l + run.W.Cphi * run.varpi l

/-- The sum of the tilt weights, `(1 + 2ε) s_l + s_l + ϖ_l`. -/
def v6cTPhi (run : MasterRun) (l : ℕ) : ℝ :=
  (1 + 2 * run.eps) * run.s l + (run.s l + steerWeight run.P.cLam run.P.sStar run.varpi l)

/-- Weights concentrated at stage `l` are nonnegative. -/
private theorem v6c_ampAt_nonneg {x : ℝ} (hx : 0 ≤ x) (l j : ℕ) : 0 ≤ MasterRun.ampAt l x j :=
  MasterRun.ite_nonneg hx

/-- `v6cAmpPhi` is nonnegative. -/
private theorem v6c_ampPhi_nonneg {run : MasterRun} (H : run.Facts) (l j : ℕ) :
    0 ≤ v6cAmpPhi run l j :=
  add_nonneg (run.ampE1_nonneg H l j) (add_nonneg (v6c_ampAt_nonneg (H.s_nonneg l) l j)
    (v6c_ampAt_nonneg (run.steerWeight_nonneg H l) l j))

/-- The ladder of the tilt weights is well formed. -/
private theorem v6c_wfPhi {run : MasterRun} (H : run.Facts) (l : ℕ) :
    (Ladder.ofFn run.X (v6cAmpPhi run l) l).WellFormed :=
  Ladder.WF_ofFn (fun j _ ↦ v6c_ampPhi_nonneg H l j) fun j _ ↦ H.X_pos j

/-- The tilt weights sum to at most `v6cTPhi`. -/
private theorem v6c_ampSum_Phi_le {run : MasterRun} (H : run.Facts) {l : ℕ} (hl : 1 ≤ l) :
    (Ladder.ofFn run.X (v6cAmpPhi run l) l).ampSum ≤ v6cTPhi run l := by
  rw [Ladder.ampSum_ofFn]
  unfold v6cAmpPhi v6cTPhi
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      AffineCore.VorticitySmallnessStatement.V3_small_sum_ampAt,
      AffineCore.VorticitySmallnessStatement.V3_small_sum_ampAt]
  exact add_le_add ((run.sum_ampE1_le H hl l).trans_eq (mul_comm _ _)) le_rfl

/-- `2 v6cTPhi ≤ 1` for `l ≥ 2`. -/
private theorem v6c_two_TPhi_le {run : MasterRun} (H : run.Facts) {l : ℕ} (hl : 2 ≤ l) :
    2 * v6cTPhi run l ≤ 1 := by
  unfold v6cTPhi
  have h1 := H.s_le_eps l hl
  have h2 := H.steer_le_eps l hl
  have h3 := H.eps_le_inv
  have h4 := H.eps_nonneg
  nlinarith

/-- The current tilt is laddered over the whole stage `[t_in, t_b]`, gluing the phases of row E5. -/
private theorem v6c_phi {run : MasterRun} {H : run.Facts} {C : CSeq} {n l : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hl : 2 ≤ l) :
    LadderMem C n (run.tIn l) (run.tB l) (run.phi l) (v6cSPhi run l)
      (Ladder.ofFn run.X (v6cAmpPhi run l) l) := by
  have hl1 : 1 ≤ l := by omega
  obtain ⟨hG, hB2, hB3, hS, -⟩ := hI .E5 l hl1
  have hX0 : ∀ j ≤ l, 0 ≤ run.X j := fun j _ ↦ (H.X_pos j).le
  have hwf := v6c_wfPhi H l
  have htA := H.tIn_lt_tA l hl1
  have ht1 := H.tA_lt_t1 l hl1
  have htB := H.t1_lt_tB l hl1
  have hth := MasterRun.memE1 hI hl1 hl le_rfl
  have hSl : LadderMem C n (run.t1 l) (run.tB l) (run.phi l) (run.W.Cphi * run.varpi l)
      (Ladder.ofFn run.X (MasterRun.ampAt l (steerWeight run.P.cLam run.P.sStar run.varpi l)) l) :=
    (hS hl).ladderMem htB (fun j _ ↦ v6c_ampAt_nonneg (run.steerWeight_nonneg H l) l j)
      fun j _ ↦ H.X_pos j
  have hCphi : 0 ≤ run.W.Cphi * run.varpi l := hSl.size_nonneg
  have hes : 0 ≤ run.eps * run.s l := mul_nonneg H.eps_nonneg (H.s_nonneg l)
  have hcs : 0 ≤ run.W.Cvth * run.s l := mul_nonneg (run.Cvth_nonneg H) (H.s_nonneg l)
  have hcmpE1 : ∀ j ≤ l, run.ampE1 l j ≤ v6cAmpPhi run l j := fun j _ ↦ by
    unfold v6cAmpPhi
    linarith [v6c_ampAt_nonneg (H.s_nonneg l) l j,
      v6c_ampAt_nonneg (run.steerWeight_nonneg H l) l j]
  have hcmpBl : ∀ j ≤ l, MasterRun.ampAt l (run.s l) j + run.ampE1 l j ≤ v6cAmpPhi run l j :=
    fun j _ ↦ by
      unfold v6cAmpPhi
      linarith [v6c_ampAt_nonneg (run.steerWeight_nonneg H l) l j]
  have hcmpS : ∀ j ≤ l, MasterRun.ampAt l (steerWeight run.P.cLam run.P.sStar run.varpi l) j ≤
      v6cAmpPhi run l j := fun j _ ↦ by
    unfold v6cAmpPhi
    linarith [v6c_ampAt_nonneg (H.s_nonneg l) l j, run.ampE1_nonneg H l j]
  have hGp : LadderMem C n (run.tIn l) (run.tA l) (run.phi l) (v6cSPhi run l)
      (Ladder.ofFn run.X (v6cAmpPhi run l) l) := by
    have h0 := hG.ladderMem htA (fun _ _ ↦ le_rfl) fun j _ ↦ H.X_pos j
    have h := (h0.add_same (hth.restrict le_rfl (ht1.trans htB).le htA)).congr
      (g := run.phi l) fun t ht ↦ H.phi_top_GB l hl t ⟨ht.1, ht.2.trans ht1.le⟩
    refine (h.size_mono ?_).ladder_mono hwf fun k _ _ ↦ ?_
    · unfold v6cSPhi; linarith
    · rw [Ladder.L_append_ofFn]
      exact Ladder.L_ofFn_mono hX0 (fun j hj ↦ by rw [zero_add]; exact hcmpE1 j hj) k
  have hBp : LadderMem C n (run.tA l) (run.t1 l) (run.phi l) (v6cSPhi run l)
      (Ladder.ofFn run.X (v6cAmpPhi run l) l) := by
    have hth' := hth.restrict htA.le htB.le ht1
    rcases Nat.lt_or_ge l 3 with hl2 | hl3
    · have h0 := (hB2 (by omega)).ladderMem ht1 (fun _ _ ↦ le_rfl) fun j _ ↦ H.X_pos j
      have h := (h0.add_same hth').congr (g := run.phi l)
        fun t ht ↦ H.phi_top_GB l hl t ⟨htA.le.trans ht.1, ht.2⟩
      refine (h.size_mono ?_).ladder_mono hwf fun k _ _ ↦ ?_
      · unfold v6cSPhi; linarith
      · rw [Ladder.L_append_ofFn]
        exact Ladder.L_ofFn_mono hX0 (fun j hj ↦ by rw [zero_add]; exact hcmpE1 j hj) k
    · have h0 := (hB3 hl3).ladderMem ht1 (fun j _ ↦ v6c_ampAt_nonneg (H.s_nonneg l) l j)
        fun j _ ↦ H.X_pos j
      have h := (h0.add_same hth').congr (g := run.phi l)
        fun t ht ↦ H.phi_top_GB l hl t ⟨htA.le.trans ht.1, ht.2⟩
      refine (h.size_mono ?_).ladder_mono hwf fun k _ _ ↦ ?_
      · unfold v6cSPhi; linarith
      · rw [Ladder.L_append_ofFn]
        exact Ladder.L_ofFn_mono hX0 hcmpBl k
  have hSp : LadderMem C n (run.t1 l) (run.tB l) (run.phi l) (v6cSPhi run l)
      (Ladder.ofFn run.X (v6cAmpPhi run l) l) := by
    refine (hSl.size_mono ?_).ladder_mono hwf fun k _ _ ↦ Ladder.L_ofFn_mono hX0 hcmpS k
    unfold v6cSPhi; linarith
  have hsm : ContDiffOn ℝ ∞ (run.phi l) (Icc (run.tIn l) (run.tB l)) :=
    H.phi_smooth l l hl1 le_rfl
  exact (hGp.glue hBp (hsm.mono (Icc_subset_Icc le_rfl htB.le))).glue hSp hsm

/-- `sin φ_l` is laddered over the stage with the Bell constants. -/
private theorem v6c_sinphi {run : MasterRun} {H : run.Facts} {C : CSeq} {n l : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hl : 2 ≤ l) :
    LadderMem C.bell n (run.tIn l) (run.tB l) (fun t ↦ Real.sin (run.phi l t)) (v6cSPhi run l)
      (Ladder.ofFn run.X (v6cAmpPhi run l) l) := by
  have h := v6c_phi hI hl
  exact h.sin_small (v6c_ampSum_Phi_le H (by omega)) (v6c_two_TPhi_le H hl)
    fun t ht ↦ Real.abs_sin_le_abs.trans (h.size_abs ht)

/-- The total `ε_old + ε_prev + cSharpG` of the effective gradient profile. -/
def v6cEtot (run : MasterRun) : ℝ :=
  TimeRegularity.epsGOld run.eps + TimeRegularity.epsGPrev run.eps + TimeRegularity.cSharpG run.W
      run.eps

/-- The size `ζ_hi + 1` used for `|ζ_l|`. -/
def v6c_TZ (run : MasterRun) : ℝ := run.W.zetaHi + 1
/-- The size `v6cSPhi + v6cTPhi` used for `sin φ_l`. -/
def v6c_TS (run : MasterRun) (l : ℕ) : ℝ := v6cSPhi run l + v6cTPhi run l

/-- The product weights of `b̂ = σ_{l-1} |ζ_l| sin φ_l`. -/
def v6cAmpB (run : MasterRun) (l j : ℕ) : ℝ :=
  ∑ s : Fin 2, (∏ s' ∈ Finset.univ.erase s, ![v6c_TZ run, v6c_TS run l] s') *
    ![run.ampE2 l, v6cAmpPhi run l] s j

/-- The laddered size of `|ζ_l|` is at most `v6c_TZ`. -/
private theorem v6c_hTZ {run : MasterRun} (H : run.Facts) {l : ℕ} (hl : 2 ≤ l) :
    hatS run.W.zetaHi (Ladder.ofFn run.X (run.ampE2 l) l) ≤ v6c_TZ run := by
  have hzHi : 0 ≤ run.W.zetaHi := by linarith [H.hW.zetaHi_gt]
  refine hatS_le (by unfold v6c_TZ; linarith) ?_
  rw [Ladder.ampSum_ofFn]
  unfold v6c_TZ
  linarith [v6c_sum_ampE2_le H hl]

/-- The laddered size of `sin φ_l` is at most `v6c_TS`. -/
private theorem v6c_hTS {run : MasterRun} {H : run.Facts} {C : CSeq} {n l : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hl : 2 ≤ l) :
    hatS (v6cSPhi run l) (Ladder.ofFn run.X (v6cAmpPhi run l) l) ≤ v6c_TS run l := by
  have hS0 : 0 ≤ v6cSPhi run l := (v6c_sinphi hI hl).size_nonneg
  have hT0 : 0 ≤ v6cTPhi run l :=
    (v6c_wfPhi H l).ampSum_nonneg.trans (v6c_ampSum_Phi_le H (by omega))
  unfold v6c_TS
  exact hatS_le (by linarith) ((v6c_ampSum_Phi_le H (by omega)).trans (by linarith))

/-- `v6cAmpB` is nonnegative. -/
private theorem v6c_ampB_nonneg {run : MasterRun} {H : run.Facts} {C : CSeq} {n l : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hl : 2 ≤ l) (j : ℕ) : 0 ≤ v6cAmpB run l j := by
  have hTZ : 0 ≤ v6c_TZ run :=
    (LadderMem.hatS_nonneg (MasterRun.memE2zeta hI (by omega) hl le_rfl).1).trans (v6c_hTZ H hl)
  have hTS : 0 ≤ v6c_TS run l := (v6c_sinphi hI hl).hatS_nonneg.trans (v6c_hTS hI hl)
  unfold v6cAmpB
  refine Finset.sum_nonneg fun s _ ↦ mul_nonneg (Finset.prod_nonneg fun s' _ ↦ ?_) ?_
  · fin_cases s' <;> simp [hTZ, hTS]
  · fin_cases s <;> simp [run.ampE2_nonneg H, v6c_ampPhi_nonneg H]

/-- `b̂` is laddered over the stage by the product rule. -/
private theorem v6c_bhat {run : MasterRun} {H : run.Facts} {C : CSeq} {n l : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hl : 2 ≤ l) :
    LadderMem (CSeq.convN ![C, C.bell]) n (run.tIn l) (run.tB l) (run.bhat l)
      (run.sig (l - 1) * (run.W.zetaHi * v6cSPhi run l))
      (Ladder.ofFn run.X (fun j ↦ run.sig (l - 1) * v6cAmpB run l j) l) := by
  have hl1 : 1 ≤ l := by omega
  have hζ := (MasterRun.memE2zeta hI hl1 hl le_rfl).1
  have hs := v6c_sinphi hI hl
  have hTa := v6c_hTZ H hl
  have hTb := v6c_hTS hI hl
  have hsig : 0 ≤ run.sig (l - 1) := (H.sig_pos _).le
  have hprod := LadderMem.prod_ofFn (Cs := ![C, C.bell])
    (fs := ![run.zetaAbs l, fun t ↦ Real.sin (run.phi l t)])
    (Ss := ![run.W.zetaHi, v6cSPhi run l]) (Ts := ![v6c_TZ run, v6c_TS run l])
    (as := ![run.ampE2 l, v6cAmpPhi run l]) (X := run.X) (l := l) (n := n)
    (a := run.tIn l) (b := run.tB l) ?_ (fun j _ ↦ H.X_pos j) ?_
  · refine (((hprod.const_mul_nonneg hsig).congr fun t _ ↦ ?_).size_mono
      (le_of_eq ?_)).ladder_congrL
      (Ladder.WF_ofFn (fun j _ ↦ mul_nonneg hsig (v6c_ampB_nonneg hI hl j)) fun j _ ↦ H.X_pos j)
      fun k ↦ ?_
    · simp only [MasterRun.bhat, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    · rw [Ladder.L_scale_ofFn]
      rfl
  · intro s; fin_cases s <;>
        simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
          Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
        assumption
  · intro s; fin_cases s <;>
        simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
          Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
        assumption

/-- The size `σ_{l-1} Γ_l (2 C_ϑ + v6cEtot)` used for `calG`. -/
def v6c_TG (run : MasterRun) (l : ℕ) : ℝ :=
  unitU run.sig run.Gam l * (2 * run.W.Cvth + v6cEtot run)
/-- The size `ζ_lo⁻¹ + 1` used for `|ζ_l|⁻¹`. -/
def v6cTZi (run : MasterRun) : ℝ := run.W.zetaLo⁻¹ + 1

/-- The product weights of `â = calG / (σ_{l-1} |ζ_l|)`. -/
def v6cAmpA (run : MasterRun) (l : ℕ) (e : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ s : Fin 2, (∏ s' ∈ Finset.univ.erase s, ![v6c_TG run l, v6cTZi run] s') *
    ![fun j ↦ unitU run.sig run.Gam l * e j, run.ampE2 l] s j

/-- `v6cEtot ≥ 0`. -/
private theorem v6c_Etot_nonneg {run : MasterRun} (H : run.Facts) {l : ℕ} (hl : 2 ≤ l) {e : ℕ → ℝ}
    (he : run.IsGProfile l l e) : 0 ≤ v6cEtot run := by
  obtain ⟨he0, -, he2, he3, -⟩ := he
  have h1 : 0 ≤ TimeRegularity.epsGOld run.eps := (Finset.sum_nonneg fun j _ ↦ he0 j).trans he3
  have h2 : 0 ≤ TimeRegularity.epsGPrev run.eps := (he0 _).trans (he2 hl)
  have h3 : 0 ≤ TimeRegularity.cSharpG run.W run.eps := zero_le_one.trans H.one_le_cSharpG
  unfold v6cEtot; linarith

/-- The laddered size of `calG` is at most `v6c_TG`. -/
private theorem v6c_hTG {run : MasterRun} (H : run.Facts) {l : ℕ} (hl : 2 ≤ l) {e : ℕ → ℝ}
    (he : run.IsGProfile l l e) :
    hatS (2 * run.W.Cvth * unitU run.sig run.Gam l)
      (Ladder.ofFn run.X (fun j ↦ unitU run.sig run.Gam l * e j) l) ≤ v6c_TG run l := by
  have hU : 0 ≤ unitU run.sig run.Gam l := run.unitU_nonneg H l
  have hCv : 0 ≤ run.W.Cvth := run.Cvth_nonneg H
  have hE0 := v6c_Etot_nonneg H hl he
  have hsum := v6c_sum_e_le H hl he
  unfold v6c_TG
  refine hatS_le (by nlinarith) ?_
  rw [Ladder.ampSum_ofFn, ← Finset.mul_sum]
  unfold v6cEtot at hE0 hsum ⊢
  nlinarith

/-- The laddered size of `|ζ_l|⁻¹` is at most `v6cTZi`. -/
private theorem v6c_hTZi {run : MasterRun} (H : run.Facts) {l : ℕ} (hl : 2 ≤ l) :
    hatS run.W.zetaLo⁻¹ (Ladder.ofFn run.X (run.ampE2 l) l) ≤ v6cTZi run := by
  have hzLo : 0 ≤ run.W.zetaLo⁻¹ := inv_nonneg.2 H.hW.zetaLo_pos.le
  unfold v6cTZi
  refine hatS_le (by linarith) ?_
  rw [Ladder.ampSum_ofFn]
  linarith [v6c_sum_ampE2_le H hl]

/-- `v6cAmpA` is nonnegative. -/
private theorem v6c_ampA_nonneg {run : MasterRun} (H : run.Facts) {l : ℕ} (hl : 2 ≤ l) {e : ℕ → ℝ}
    (he : run.IsGProfile l l e) (j : ℕ) : 0 ≤ v6cAmpA run l e j := by
  have hU : 0 ≤ unitU run.sig run.Gam l := run.unitU_nonneg H l
  have hTG : 0 ≤ v6c_TG run l := by
    unfold v6c_TG
    exact mul_nonneg hU (by linarith [run.Cvth_nonneg H, v6c_Etot_nonneg H hl he])
  have hTZi : 0 ≤ v6cTZi run := by
    unfold v6cTZi; linarith [inv_nonneg.2 H.hW.zetaLo_pos.le]
  have he0 := he.1
  unfold v6cAmpA
  refine Finset.sum_nonneg fun s _ ↦ mul_nonneg (Finset.prod_nonneg fun s' _ ↦ ?_) ?_
  · fin_cases s' <;> simp [hTG, hTZi]
  · fin_cases s <;> simp [run.ampE2_nonneg H, mul_nonneg hU (he0 j)]

/-- `â` is laddered over the stage for some profile of the effective gradient. -/
private theorem v6c_ahat {run : MasterRun} {H : run.Facts} {C : CSeq} {n l : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hl : 2 ≤ l) :
    ∃ e : ℕ → ℝ, run.IsGProfile l l e ∧
      LadderMem (CSeq.convN ![C, C]) n (run.tIn l) (run.tB l) (run.ahat l)
        ((run.sig (l - 1))⁻¹ * (2 * run.W.Cvth * unitU run.sig run.Gam l * run.W.zetaLo⁻¹))
        (Ladder.ofFn run.X (fun j ↦ (run.sig (l - 1))⁻¹ * v6cAmpA run l e j) l) := by
  have hl1 : 1 ≤ l := by omega
  obtain ⟨e, he, hG0⟩ := MasterRun.memE7G hI hl1 le_rfl
  have hG : LadderMem C n (run.tIn l) (run.tB l) (run.G l)
      (2 * run.W.Cvth * unitU run.sig run.Gam l)
      (Ladder.ofFn run.X (fun j ↦ unitU run.sig run.Gam l * e j) l) :=
    hG0.size_mono (by nlinarith [H.hW.Cvth_gt, H.eps_le_one, run.unitU_nonneg H l, H.eps_nonneg])
  have hζ := (MasterRun.memE2zeta hI hl1 hl le_rfl).2
  have hTa := v6c_hTG H hl he
  have hTb := v6c_hTZi H hl
  have hsig : 0 ≤ (run.sig (l - 1))⁻¹ := inv_nonneg.2 (H.sig_pos _).le
  refine ⟨e, he, ?_⟩
  have hprod := LadderMem.prod_ofFn (Cs := ![C, C])
    (fs := ![run.G l, fun t ↦ (run.zetaAbs l t)⁻¹])
    (Ss := ![2 * run.W.Cvth * unitU run.sig run.Gam l, run.W.zetaLo⁻¹])
    (Ts := ![v6c_TG run l, v6cTZi run])
    (as := ![fun j ↦ unitU run.sig run.Gam l * e j, run.ampE2 l]) (X := run.X) (l := l) (n := n)
    (a := run.tIn l) (b := run.tB l) ?_ (fun j _ ↦ H.X_pos j) ?_
  · refine (((hprod.const_mul_nonneg hsig).congr fun t _ ↦ ?_).size_mono
      (le_of_eq ?_)).ladder_congrL
      (Ladder.WF_ofFn (fun j _ ↦ mul_nonneg hsig (v6c_ampA_nonneg H hl he j)) fun j _ ↦ H.X_pos j)
      fun k ↦ ?_
    · simp only [MasterRun.ahat, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [div_eq_mul_inv, mul_inv]
      ring
    · simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    · rw [Ladder.L_scale_ofFn]
      rfl
  · intro s; fin_cases s <;>
        simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
          Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
        assumption
  · intro s; fin_cases s <;>
        simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
          Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
        assumption

/-- `x ≤ g` when `g - 1 - x² ≥ 0`. -/
private theorem v6c_le_of_sq {x g : ℝ} (h : 0 ≤ g - 1 - x ^ 2) : x ≤ g :=
  (MasterPhi.le_one_add_sq x).trans (by linarith)

/-- The letters of the coefficient bounds are at most the gauge. -/
private theorem v6c_letters (run : MasterRun) (H : run.Facts) :
    run.W.zetaHi ≤ MasterPhi.gauge run.phiEnv ∧
      run.W.zetaLo⁻¹ ≤ MasterPhi.gauge run.phiEnv ∧
      run.W.Cvth ≤ MasterPhi.gauge run.phiEnv ∧ |run.W.Cphi| ≤ MasterPhi.gauge run.phiEnv ∧
      TimeRegularity.cSharpG run.W run.eps ≤ MasterPhi.gauge run.phiEnv ∧
      TimeRegularity.epsGPrev run.eps ≤ MasterPhi.gauge run.phiEnv ∧
      TimeRegularity.epsGOld run.eps ≤ MasterPhi.gauge run.phiEnv := by
  have hg : MasterPhi.gauge run.phiEnv = AffineCore.letterGauge run.W run.A run.P := rfl
  have hg2 : 2 ≤ MasterPhi.gauge run.phiEnv := MasterPhi.two_le_gauge _
  have he0 : 0 ≤ run.eps := H.eps_nonneg
  have he1 : run.eps ≤ 1 := H.eps_le_one
  have hCv2 : 0 ≤ AffineCore.letterGauge run.W run.A run.P - 1 - run.W.Cvth ^ 2 := by
    unfold AffineCore.letterGauge TimeRegularity.letterGauge; ring_nf; positivity
  have hcG : TimeRegularity.cSharpG run.W run.eps ≤ MasterPhi.gauge run.phiEnv := by
    unfold TimeRegularity.cSharpG
    rw [hg]
    nlinarith [sq_nonneg (run.W.Cvth - 1)]
  have hε : run.eps ≤ MasterPhi.gauge run.phiEnv := by linarith
  rw [hg] at hcG hε ⊢
  refine ⟨v6c_le_of_sq ?_, v6c_le_of_sq ?_, v6c_le_of_sq ?_, ?_, hcG, hε, hε⟩
  · unfold AffineCore.letterGauge TimeRegularity.letterGauge; ring_nf; positivity
  · unfold AffineCore.letterGauge TimeRegularity.letterGauge; ring_nf; positivity
  · unfold AffineCore.letterGauge TimeRegularity.letterGauge; ring_nf; positivity
  · refine v6c_le_of_sq ?_
    rw [sq_abs]
    unfold AffineCore.letterGauge TimeRegularity.letterGauge; ring_nf; positivity

/-- The weight sum of a scaled ladder scales. -/
private theorem v6c_ampSum_smul (X : ℕ → ℝ) (c : ℝ) (a : ℕ → ℝ) (l : ℕ) :
    (Ladder.ofFn X (fun j ↦ c * a j) l).ampSum = c * (Ladder.ofFn X a l).ampSum := by
  rw [Ladder.ampSum_ofFn, Ladder.ampSum_ofFn, Finset.mul_sum]

/-- The weights of `b̂` sum to at most `2 v6c_TZ v6c_TS`. -/
private theorem v6c_ampSumB_le {run : MasterRun} {H : run.Facts} {C : CSeq} {n l : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hl : 2 ≤ l) :
    (Ladder.ofFn run.X (v6cAmpB run l) l).ampSum ≤ 2 * (v6c_TZ run * v6c_TS run l) := by
  have hzHi : 0 ≤ run.W.zetaHi := by linarith [H.hW.zetaHi_gt]
  have hS0 : 0 ≤ v6cSPhi run l := (v6c_sinphi hI hl).size_nonneg
  have h := LadderMem.hatS_prod_ofFn_le (Ss := ![run.W.zetaHi, v6cSPhi run l])
    (Ts := ![v6c_TZ run, v6c_TS run l]) (X := run.X) (l := l)
    (as := ![run.ampE2 l, v6cAmpPhi run l]) (fun s ↦ by
      fin_cases s <;> simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
          Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] <;> assumption)
    (fun s ↦ by
      fin_cases s
      · simpa using v6c_hTZ H hl
      · simpa using v6c_hTS hI hl)
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.card_fin] at h
  exact (le_hatS_right _ _).trans h

/-- The weights of `â` sum to at most `2 v6c_TG v6cTZi`. -/
private theorem v6c_ampSumA_le {run : MasterRun} (H : run.Facts) {l : ℕ} (hl : 2 ≤ l) {e : ℕ → ℝ}
    (he : run.IsGProfile l l e) :
    (Ladder.ofFn run.X (v6cAmpA run l e) l).ampSum ≤ 2 * (v6c_TG run l * v6cTZi run) := by
  have hU : 0 ≤ unitU run.sig run.Gam l := run.unitU_nonneg H l
  have hCv : 0 ≤ run.W.Cvth := run.Cvth_nonneg H
  have hzLo : 0 ≤ run.W.zetaLo := H.hW.zetaLo_pos.le
  have hS1 : 0 ≤ 2 * run.W.Cvth * unitU run.sig run.Gam l := by positivity
  have h := LadderMem.hatS_prod_ofFn_le
    (Ss := ![2 * run.W.Cvth * unitU run.sig run.Gam l, run.W.zetaLo⁻¹])
    (Ts := ![v6c_TG run l, v6cTZi run]) (X := run.X) (l := l)
    (as := ![fun j ↦ unitU run.sig run.Gam l * e j, run.ampE2 l])
    (fun s ↦ by
      fin_cases s <;> simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
          Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, inv_nonneg] <;> assumption)
    (fun s ↦ by
      fin_cases s
      · simpa using v6c_hTG H hl he
      · simpa using v6c_hTZi H hl)
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.card_fin] at h
  exact (le_hatS_right _ _).trans h

/-- `v6cSPhi + v6cTPhi ≤ (|C_φ| + C_ϑ + 2) ϖ_l`. -/
private theorem v6c_SPhi_TPhi_le {run : MasterRun} (H : run.Facts) {l : ℕ} (hl : 2 ≤ l) :
    v6cSPhi run l + v6cTPhi run l ≤
      (|run.W.Cphi| + run.W.Cvth + 2) * steerWeight run.P.cLam run.P.sStar run.varpi l := by
  have hsw : steerWeight run.P.cLam run.P.sStar run.varpi l = run.varpi l := rfl
  have hsw0 : 0 ≤ run.varpi l := H.varpi_nonneg l
  have hs : run.s l ≤ run.eps * run.varpi l := by
    have := H.s_le_eps_steer l hl; rwa [hsw] at this
  have hs0 : 0 ≤ run.s l := H.s_nonneg l
  have he1 := H.eps_le_inv
  have hCv : 0 ≤ run.W.Cvth := run.Cvth_nonneg H
  have hCphi : run.W.Cphi * run.varpi l ≤ |run.W.Cphi| * run.varpi l :=
    mul_le_mul_of_nonneg_right (le_abs_self _) hsw0
  have hA : run.s l ≤ run.varpi l / 256 := hs.trans (by nlinarith)
  have hB : run.W.Cvth * run.s l ≤ run.W.Cvth * run.varpi l :=
    mul_le_mul_of_nonneg_left (hA.trans (by linarith)) hCv
  have hC : run.eps * run.s l ≤ run.s l := by nlinarith
  have hD : (1 + 2 * run.eps) * run.s l = run.s l + 2 * (run.eps * run.s l) := by ring
  rw [hsw]
  unfold v6cSPhi v6cTPhi
  rw [hsw, hD]
  linarith

/-- `v6cSPhi ≤ (|C_φ| + C_ϑ + 2) ϖ_l`. -/
private theorem v6c_SPhi_le {run : MasterRun} (H : run.Facts) {l : ℕ} (hl : 2 ≤ l) :
    v6cSPhi run l ≤
      (|run.W.Cphi| + run.W.Cvth + 2) * steerWeight run.P.cLam run.P.sStar run.varpi l :=
  le_trans (le_add_of_nonneg_right
    ((v6c_wfPhi H l).ampSum_nonneg.trans (v6c_ampSum_Phi_le H (by omega)))) (v6c_SPhi_TPhi_le H hl)

/-- The product constants are below the constants `E`. -/
private theorem v6c_K_le_E (env : MasterPhi.Env) (C : CSeq) (n : ℕ) :
    MasterPhi.LeUpTo (((CSeq.convN ![C, C]).max (CSeq.convN ![C, C.bell])))
      (MasterPhi.E env C) n := by
  have hA : MasterPhi.LeUpTo (CSeq.convN ![C, C]) (MasterPhi.E env C) n :=
    MasterPhi.convN2_ingredients_le_E env fun s ↦ by
      fin_cases s <;> simpa using MasterPhi.le_B env C n
  have hB : MasterPhi.LeUpTo (CSeq.convN ![C, C.bell]) (MasterPhi.E env C) n :=
    MasterPhi.convN2_ingredients_le_E env fun s ↦ by
      fin_cases s
      · simpa using MasterPhi.le_B env C n
      · simpa using MasterPhi.bell_le_B env C n
  intro i hi
  rw [CSeq.max_apply]
  exact max_le (hA i hi) (hB i hi)

/-- `41 g² ≤ g^8` for `g ≥ 2`. -/
private theorem v6c_poly_le_pow {g : ℝ} (hg : 2 ≤ g) : 41 * g ^ 2 ≤ g ^ 8 := by
  have h4 : (4 : ℝ) ≤ g ^ 2 := by nlinarith
  have h16 : (16 : ℝ) ≤ g ^ 4 := by nlinarith
  have h64 : (64 : ℝ) ≤ g ^ 6 := by nlinarith
  have : g ^ 8 = g ^ 6 * g ^ 2 := by ring
  rw [this]
  nlinarith

/-- `V6CoeffConcl` at a stage `l ≥ 2`. -/
private theorem v6c_ge_two {run : MasterRun} {H : run.Facts} {C : CSeq} {n l : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hl : 2 ≤ l) : run.V6CoeffConcl C n l := by
  have hl1 : 1 ≤ l := by omega
  obtain ⟨e, he, hA⟩ := v6c_ahat hI hl
  have hB := v6c_bhat hI hl
  have hM := hA.ampGen hB
  obtain ⟨hzHi, hzLo, hCv, hCphi, hcG, hGP, hGO⟩ := v6c_letters run H
  have hg2 : 2 ≤ MasterPhi.gauge run.phiEnv := MasterPhi.two_le_gauge _
  have hrho : MasterPhi.rho run.phiEnv = MasterPhi.gauge run.phiEnv ^ 8 := rfl
  have hrho1 : 1 ≤ MasterPhi.rho run.phiEnv := MasterPhi.one_le_rho _
  have hX0 : 0 ≤ run.X l := (H.X_pos l).le
  have hΓ0 : 0 ≤ run.Gam l := H.Gam_nonneg l
  have hσ : 0 < run.sig (l - 1) := H.sig_pos _
  have hzHi0 : 0 ≤ run.W.zetaHi := by linarith [H.hW.zetaHi_gt]
  have hzLo0 : 0 ≤ run.W.zetaLo⁻¹ := inv_nonneg.2 H.hW.zetaLo_pos.le
  have hCv0 : 0 ≤ run.W.Cvth := run.Cvth_nonneg H
  have he1 : run.eps ≤ 1 / 256 := H.eps_le_inv
  have hsw0 : 0 ≤ steerWeight run.P.cLam run.P.sStar run.varpi l := run.steerWeight_nonneg H l
  have hΓX : run.Gam l ≤ run.X l := H.Gam_le_X l hl1
  have hσsw :
      run.sig (l - 1) * steerWeight run.P.cLam run.P.sStar run.varpi l ≤ 2 * run.X l := by
    have h := H.sig_steer_le_X l (l - 1) hl (by omega) (by omega)
    rw [Nat.sub_add_cancel hl1] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [he1]) hX0)
  have hEtot : v6cEtot run ≤ 3 * MasterPhi.gauge run.phiEnv := by
    unfold v6cEtot; linarith only [hcG, hGP, hGO]
  set g := MasterPhi.gauge run.phiEnv
  have hg0 : 0 ≤ g := by linarith only [hg2]
  have hgm : 0 ≤ (g - 2) * g := mul_nonneg (by linarith only [hg2]) hg0
  have hSA :
      (run.sig (l - 1))⁻¹ * (2 * run.W.Cvth * unitU run.sig run.Gam l * run.W.zetaLo⁻¹) ≤
        2 * g ^ 2 * run.X l := by
    have : (run.sig (l - 1))⁻¹ * (2 * run.W.Cvth * unitU run.sig run.Gam l * run.W.zetaLo⁻¹) =
        2 * (run.W.Cvth * run.W.zetaLo⁻¹) * run.Gam l := by
      unfold unitU; field_simp
    rw [this]
    have h1 : run.W.Cvth * run.W.zetaLo⁻¹ ≤ g * g := mul_le_mul hCv hzLo hzLo0 hg0
    calc 2 * (run.W.Cvth * run.W.zetaLo⁻¹) * run.Gam l ≤ 2 * (g * g) * run.X l :=
          mul_le_mul (by linarith only [h1]) hΓX hΓ0 (by positivity)
      _ = 2 * g ^ 2 * run.X l := by ring
  have hSB : run.sig (l - 1) * (run.W.zetaHi * v6cSPhi run l) ≤ 6 * g ^ 2 * run.X l := by
    have h1 := v6c_SPhi_le H hl
    have h3 : run.W.zetaHi * (|run.W.Cphi| + run.W.Cvth + 2) ≤ g * (2 * g + 2) :=
      mul_le_mul hzHi (by linarith only [hCphi, hCv]) (by positivity) hg0
    calc run.sig (l - 1) * (run.W.zetaHi * v6cSPhi run l)
        = run.W.zetaHi * (run.sig (l - 1) * v6cSPhi run l) := by ring
      _ ≤ run.W.zetaHi * (run.sig (l - 1) *
          ((|run.W.Cphi| + run.W.Cvth + 2) * steerWeight run.P.cLam run.P.sStar run.varpi l)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hσ.le) hzHi0
      _ = run.W.zetaHi * (|run.W.Cphi| + run.W.Cvth + 2) *
          (run.sig (l - 1) * steerWeight run.P.cLam run.P.sStar run.varpi l) := by ring
      _ ≤ g * (2 * g + 2) * (2 * run.X l) :=
          mul_le_mul h3 hσsw (mul_nonneg hσ.le hsw0) (by positivity)
      _ ≤ 6 * g ^ 2 * run.X l := by nlinarith only [hgm, hX0]
  have hLA : (Ladder.ofFn run.X (fun j ↦ (run.sig (l - 1))⁻¹ * v6cAmpA run l e j) l).ampSum ≤
      15 * g ^ 2 * run.X l := by
    rw [v6c_ampSum_smul]
    have h1 := v6c_ampSumA_le H hl he
    have h2 : (run.sig (l - 1))⁻¹ * (2 * (v6c_TG run l * v6cTZi run)) =
        2 * ((2 * run.W.Cvth + v6cEtot run) * (run.W.zetaLo⁻¹ + 1)) * run.Gam l := by
      unfold v6c_TG v6cTZi unitU; field_simp
    have h3 : (2 * run.W.Cvth + v6cEtot run) * (run.W.zetaLo⁻¹ + 1) ≤ (5 * g) * (g + 1) :=
      mul_le_mul (by linarith only [hCv, hEtot]) (by linarith only [hzLo])
        (by linarith only [hzLo0]) (by linarith only [hg0])
    calc _ ≤ (run.sig (l - 1))⁻¹ * (2 * (v6c_TG run l * v6cTZi run)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hσ.le)
      _ = _ := h2
      _ ≤ 2 * ((5 * g) * (g + 1)) * run.X l :=
          mul_le_mul (by linarith only [h3]) hΓX hΓ0 (by positivity)
      _ ≤ 15 * g ^ 2 * run.X l := by nlinarith only [hgm, hX0]
  have hLB : (Ladder.ofFn run.X (fun j ↦ run.sig (l - 1) * v6cAmpB run l j) l).ampSum ≤
      18 * g ^ 2 * run.X l := by
    rw [v6c_ampSum_smul]
    have h1 := v6c_ampSumB_le hI hl
    have h2 := v6c_SPhi_TPhi_le H hl
    have h4 :
        2 * (run.W.zetaHi + 1) * (|run.W.Cphi| + run.W.Cvth + 2) ≤ 2 * (g + 1) * (2 * g + 2) :=
      mul_le_mul (by linarith only [hzHi]) (by linarith only [hCphi, hCv]) (by positivity)
        (by positivity)
    calc run.sig (l - 1) * (Ladder.ofFn run.X (v6cAmpB run l) l).ampSum
        ≤ run.sig (l - 1) * (2 * (v6c_TZ run * v6c_TS run l)) :=
          mul_le_mul_of_nonneg_left h1 hσ.le
      _ = 2 * (run.W.zetaHi + 1) * (run.sig (l - 1) * (v6cSPhi run l + v6cTPhi run l)) := by
          unfold v6c_TZ v6c_TS; ring
      _ ≤ 2 * (run.W.zetaHi + 1) * (run.sig (l - 1) *
          ((|run.W.Cphi| + run.W.Cvth + 2) * steerWeight run.P.cLam run.P.sStar run.varpi l)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hσ.le) (by positivity)
      _ = 2 * (run.W.zetaHi + 1) * (|run.W.Cphi| + run.W.Cvth + 2) *
          (run.sig (l - 1) * steerWeight run.P.cLam run.P.sStar run.varpi l) := by ring
      _ ≤ 2 * (g + 1) * (2 * g + 2) * (2 * run.X l) :=
          mul_le_mul h4 hσsw (mul_nonneg hσ.le hsw0) (by positivity)
      _ ≤ 18 * g ^ 2 * run.X l := by
          have : 0 ≤ (g ^ 2 - 4) * run.X l :=
            mul_nonneg (by nlinarith only [hg2]) hX0
          nlinarith only [hgm, hX0, this]
  have hQ : 41 * g ^ 2 * run.X l ≤ MasterPhi.rho run.phiEnv * run.X l := by
    rw [hrho]
    exact mul_le_mul_of_nonneg_right (v6c_poly_le_pow hg2) hX0
  have hg2X : 0 ≤ g ^ 2 * run.X l := by positivity
  have hK := v6c_K_le_E run.phiEnv C n
  refine ⟨hM.smooth, fun i hi t ht ↦ ?_⟩
  have hEi : 1 ≤ MasterPhi.E run.phiEnv C i := (MasterPhi.E run.phiEnv C).one_le i
  have hρX : 0 ≤ MasterPhi.rho run.phiEnv * run.X l := mul_nonneg (by linarith only [hrho1]) hX0
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · rw [iteratedDerivWithin_zero, zero_add, pow_one]
    calc _ ≤ _ := hM.size t ht
      _ ≤ (run.sig (l - 1))⁻¹ *
              (2 * run.W.Cvth * unitU run.sig run.Gam l * run.W.zetaLo⁻¹) +
            run.sig (l - 1) * (run.W.zetaHi * v6cSPhi run l) :=
          max_le_add_of_nonneg hA.size_nonneg hB.size_nonneg
      _ ≤ MasterPhi.rho run.phiEnv * run.X l := by linarith only [hSA, hSB, hQ, hg2X]
      _ = 1 * (MasterPhi.rho run.phiEnv * run.X l) := (one_mul _).symm
      _ ≤ MasterPhi.rho run.phiEnv * MasterPhi.E run.phiEnv C 0 *
            (MasterPhi.rho run.phiEnv * run.X l) :=
          mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hrho1 hEi) hρX
  · have hd := hM.deriv_le i hi1 hi t ht
    have hXi : 0 ≤ run.X l ^ i := pow_nonneg hX0 i
    have hLsum : (Ladder.ofFn run.X (fun j ↦ (run.sig (l - 1))⁻¹ * v6cAmpA run l e j) l ++
        Ladder.ofFn run.X (fun j ↦ run.sig (l - 1) * v6cAmpB run l j) l).L i ≤
        MasterPhi.rho run.phiEnv * run.X l * run.X l ^ i := by
      rw [Ladder.L_append]
      have h1 := (Ladder.L_ofFn_le_ampSum_mul_pow
        (X := run.X) (a := fun j ↦ (run.sig (l - 1))⁻¹ * v6cAmpA run l e j)
        (fun j _ ↦ mul_nonneg (inv_nonneg.2 hσ.le) (v6c_ampA_nonneg H hl he j))
        (fun j _ ↦ (H.X_pos j).le) (fun j hj ↦ H.X_mono j l hj) i).trans
        (mul_le_mul_of_nonneg_right hLA hXi)
      have h2 := (Ladder.L_ofFn_le_ampSum_mul_pow
        (X := run.X) (a := fun j ↦ run.sig (l - 1) * v6cAmpB run l j)
        (fun j _ ↦ mul_nonneg hσ.le (v6c_ampB_nonneg hI hl j))
        (fun j _ ↦ (H.X_pos j).le) (fun j hj ↦ H.X_mono j l hj) i).trans
        (mul_le_mul_of_nonneg_right hLB hXi)
      have h3 := mul_le_mul_of_nonneg_right hQ hXi
      linarith only [h1, h2, h3, mul_nonneg hg2X hXi]
    have hp : 1 ≤ MasterPhi.rho run.phiEnv ^ (i + 1) := one_le_pow₀ hrho1
    have h0 : 0 ≤ MasterPhi.rho run.phiEnv * MasterPhi.E run.phiEnv C i * run.X l ^ (i + 1) :=
      mul_nonneg (mul_nonneg (by linarith only [hrho1]) (by linarith only [hEi])) (pow_nonneg hX0 _)
    calc _ ≤ _ := hd
      _ ≤ MasterPhi.E run.phiEnv C i * (MasterPhi.rho run.phiEnv * run.X l * run.X l ^ i) :=
          mul_le_mul (hK i hi) hLsum (hM.wf.L_nonneg i) ((MasterPhi.E run.phiEnv C).nonneg i)
      _ = MasterPhi.rho run.phiEnv * MasterPhi.E run.phiEnv C i * run.X l ^ (i + 1) * 1 := by ring
      _ ≤ MasterPhi.rho run.phiEnv * MasterPhi.E run.phiEnv C i * run.X l ^ (i + 1) *
            MasterPhi.rho run.phiEnv ^ (i + 1) := mul_le_mul_of_nonneg_left hp h0
      _ = MasterPhi.rho run.phiEnv * MasterPhi.E run.phiEnv C i *
            (MasterPhi.rho run.phiEnv * run.X l) ^ (i + 1) := by ring

/-- The ladder sum of weights concentrated at stage `l` is `x X_l^k`. -/
theorem v6c_L_ampAt (run : MasterRun) (l : ℕ) (x : ℝ) (k : ℕ) :
    (Ladder.ofFn run.X (MasterRun.ampAt l x) l).L k = x * run.X l ^ k := by
  simp only [MasterRun.ampAt, Ladder.L_ofFn, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_range, Nat.lt_succ_self, ite_true]

/-- `s_* ≤ 2 sin s_*`. -/
private theorem v6c_sStar_le {run : MasterRun} (H : run.Facts) :
    run.P.sStar ≤ 2 * Real.sin run.P.sStar := by
  have h1 : run.P.sStar ≤ Real.pi / 2 := by linarith [H.sStar_le_one, Real.pi_gt_three]
  have h := Real.mul_le_sin H.sStar_pos.le h1
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [div_mul_eq_mul_div, div_le_iff₀ hpi] at h
  nlinarith [Real.pi_le_four, H.sStar_pos]

/-- At the first stage `sin φ₁` is laddered on the steer with size `s_* + Λ₁ s_* H₂`. -/
private theorem v6c_sin_phi_one_S {run : MasterRun} (H : run.Facts) (n : ℕ) :
    LadderMem run.nu n (run.t1 1) (run.tB 1) (fun t ↦ Real.sin (run.phi 1 t))
      (run.P.sStar + run.P.Lambda1 * run.P.sStar * run.P.H2)
      (Ladder.ofFn run.X (MasterRun.ampAt 1 ((1 + run.P.Lambda1) * run.P.sStar)) 1) := by
  have hab : run.t1 1 < run.tB 1 := H.t1_lt_tB 1 le_rfl
  have hX : 0 < run.X 1 := H.X_pos 1
  have hG : 0 < run.Gam 1 := H.Gam_pos 1 le_rfl
  have hGX : run.Gam 1 ≤ run.X 1 := H.Gam_le_X 1 le_rfl
  have hs0 : 0 ≤ run.P.sStar := H.sStar_pos.le
  have hsin : |Real.sin run.P.sStar| ≤ run.P.sStar :=
    Real.abs_sin_le_abs.trans (abs_of_nonneg hs0).le
  obtain ⟨hlam0, hlam⟩ := H.lam_one_le
  have hH2 : 1 ≤ run.P.H2 := H.hP.one_le_H2
  have hL0 : 0 ≤ run.P.Lambda1 * run.P.sStar := hlam0.trans hlam
  have hramp := LadderMem.profile run.nu n hab run.P.eta H.eta_smooth (fun k ↦ run.nu k)
    (fun k _ x ↦ H.eta_dom k x) (fun k _ _ ↦ le_rfl) hG (run.t1 1)
  have hcomp : LadderMem run.nu n (run.t1 1) (run.tB 1)
      (fun t ↦ 1 - run.P.eta (run.Gam 1 * (t - run.t1 1))) 1 (Ladder.single 1 (run.Gam 1)) := by
    refine (((LadderMem.const run.nu n hab (1 : ℝ) (norm_one (α := ℝ)).le).sub_same
      hramp).resize fun t _ ↦ ?_).ladder_congrL (Ladder.WF_single zero_le_one hG) fun k ↦ ?_
    · obtain ⟨h0, h1⟩ := Skeleton.StageAux.RecoverGParentCore.eta_mem_unit H.hP
          (run.Gam 1 * (t - run.t1 1))
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    · rw [Ladder.L_append, Ladder.L_nil, zero_add]
  have hprof2 : LadderMem run.nu n (run.t1 1) (run.tB 1)
      (fun t ↦ run.P.eta2 (run.X 1 * (t - run.t1 1) - run.L 1)) run.P.H2
      (Ladder.single 1 (run.X 1)) := by
    refine ((LadderMem.profile run.nu n hab run.P.eta2 H.eta2_smooth (fun k ↦ run.nu k)
      (fun k _ x ↦ H.eta2_dom k x) (fun k _ _ ↦ le_rfl) hX (run.t1 1 + run.L 1 / run.X 1)).congr
      fun t _ ↦ ?_).resize fun t _ ↦ ?_
    · congr 1
      field_simp
      ring
    · rw [Real.norm_eq_abs]
      exact H.hP.eta2_bound _
  have hZ := (hcomp.const_mul (Real.sin run.P.sStar)).sub_same (hprof2.const_mul (run.lam 1))
  have hZ' := hZ.congr (g := fun t ↦ Real.sin (run.phi 1 t)) fun t ht ↦ by
    obtain ⟨h1, h2⟩ :=
      abs_le.mp ((H.Z1_size t ht).trans (H.zPlus_le_half.trans (by norm_num : (1 : ℝ) / 2 ≤ 1)))
    have hst : Real.sin (run.phi 1 t) =
        Real.sin run.P.sStar * (1 - run.P.eta (run.Gam 1 * (t - run.t1 1))) -
          run.lam 1 * run.P.eta2 (run.X 1 * (t - run.t1 1) - run.L 1) := by
      rw [H.phi_S1 t ht, Real.sin_arcsin h1 h2]
    exact hst
  refine (hZ'.size_mono ?_).weaken_ratio (rho := 1)
    (Ladder.WF_ofFn (fun _ _ ↦ MasterRun.ite_nonneg (by nlinarith only [hL0, hs0]))
      fun j _ ↦ H.X_pos j)
    (fun k _ _ ↦ ?_) (fun k _ _ ↦ by rw [one_mul])
  · rw [mul_one, abs_of_nonneg hlam0]
    refine add_le_add hsin ?_
    calc run.lam 1 * run.P.H2 ≤ run.P.Lambda1 * run.P.sStar * run.P.H2 :=
        mul_le_mul_of_nonneg_right hlam (by linarith)
      _ = _ := rfl
  · rw [Ladder.L_append, Ladder.L_scale, Ladder.L_scale, Ladder.L_single, Ladder.L_single,
      one_mul, one_mul, one_mul, v6c_L_ampAt, abs_of_nonneg hlam0]
    have hXk : 0 ≤ run.X 1 ^ k := pow_nonneg hX.le k
    have h1 : |Real.sin run.P.sStar| * run.Gam 1 ^ k ≤ run.P.sStar * run.X 1 ^ k :=
      mul_le_mul hsin (pow_le_pow_left₀ hG.le hGX k) (pow_nonneg hG.le k) hs0
    have h2 : run.lam 1 * run.X 1 ^ k ≤ run.P.Lambda1 * run.P.sStar * run.X 1 ^ k :=
      mul_le_mul_of_nonneg_right hlam hXk
    calc _ ≤ run.P.sStar * run.X 1 ^ k + run.P.Lambda1 * run.P.sStar * run.X 1 ^ k :=
          add_le_add h1 h2
      _ = _ := by ring

/-- At the first stage `sin φ₁` is laddered over the whole stage. -/
private theorem v6c_sin_phi_one {run : MasterRun} (H : run.Facts) (n : ℕ) :
    LadderMem run.nu n (run.tIn 1) (run.tB 1) (fun t ↦ Real.sin (run.phi 1 t))
      (run.P.sStar + run.P.Lambda1 * run.P.sStar * run.P.H2)
      (Ladder.ofFn run.X (MasterRun.ampAt 1 ((1 + run.P.Lambda1) * run.P.sStar)) 1) := by
  have hS := v6c_sin_phi_one_S H n
  have hs0 : 0 ≤ run.P.sStar := H.sStar_pos.le
  obtain ⟨hlam0, hlam⟩ := H.lam_one_le
  have hL0 : 0 ≤ run.P.Lambda1 * run.P.sStar := hlam0.trans hlam
  have hGB : LadderMem run.nu n (run.tIn 1) (run.t1 1) (fun t ↦ Real.sin (run.phi 1 t))
      (run.P.sStar + run.P.Lambda1 * run.P.sStar * run.P.H2)
      (Ladder.ofFn run.X (MasterRun.ampAt 1 ((1 + run.P.Lambda1) * run.P.sStar)) 1) := by
    have h := LadderMem.of_eqOn_const run.nu n ((H.tIn_lt_tA 1 le_rfl).trans (H.tA_lt_t1 1 le_rfl))
      (f := fun t ↦ Real.sin (run.phi 1 t)) (Real.sin run.P.sStar)
      (fun t ht ↦ by show Real.sin (run.phi 1 t) = _; rw [H.phi_one_GB t ht])
      (S := run.P.sStar + run.P.Lambda1 * run.P.sStar * run.P.H2) (by
        rw [Real.norm_eq_abs]
        refine (Real.abs_sin_le_abs.trans (abs_of_nonneg hs0).le).trans ?_
        have : 0 ≤ run.P.Lambda1 * run.P.sStar * run.P.H2 :=
          mul_nonneg hL0 (zero_le_one.trans H.hP.one_le_H2)
        linarith)
    exact h.ladder_mono hS.wf fun k _ _ ↦ by rw [Ladder.L_nil]; exact hS.wf.L_nonneg k
  exact hGB.glue hS (Real.contDiff_sin.comp_contDiffOn (H.phi_smooth 1 1 le_rfl le_rfl))

/-- `V6CoeffConcl` at the first stage. -/
private theorem v6c_one {run : MasterRun} (H : run.Facts) (C : CSeq) (n : ℕ) :
    run.V6CoeffConcl C n 1 := by
  have hab : run.tIn 1 < run.tB 1 := run.tIn_lt_tB H (le_refl 1)
  have hX0 : 0 ≤ run.X 1 := (H.X_pos 1).le
  have hΓ0 : 0 ≤ run.Gam 1 := H.Gam_nonneg 1
  have hΓX : run.Gam 1 ≤ run.X 1 := H.Gam_le_X 1 le_rfl
  have hσ : 0 < run.sig 0 := H.sig_pos 0
  have hs0 : 0 ≤ run.P.sStar := H.sStar_pos.le
  have hL0 : 0 ≤ run.P.Lambda1 := by
    have := H.Lambda1_ge
    nlinarith [H.cLam_nonneg, H.hP.one_le_H2]
  have hH2 : 1 ≤ run.P.H2 := H.hP.one_le_H2
  have hA : LadderMem C n (run.tIn 1) (run.tB 1) (run.ahat 1) (run.Gam 1) [] :=
    LadderMem.of_eqOn_const C n hab (run.Gam 1) (fun t ht ↦ by
      change run.G 1 t / (run.sig (1 - 1) * run.zetaAbs 1 t) = run.Gam 1
      rw [H.G_one 1 le_rfl t ht, H.zetaAbs_one 1 le_rfl t ht, unitU, mul_one,
        show (1 : ℕ) - 1 = 0 from rfl, mul_comm, mul_div_cancel_right₀ _ hσ.ne'])
      (by rw [Real.norm_eq_abs, abs_of_nonneg hΓ0])
  have hsin := v6c_sin_phi_one H n
  have hB : LadderMem run.nu n (run.tIn 1) (run.tB 1) (run.bhat 1)
      (run.sig 0 * (run.P.sStar + run.P.Lambda1 * run.P.sStar * run.P.H2))
      ((Ladder.ofFn run.X (MasterRun.ampAt 1 ((1 + run.P.Lambda1) * run.P.sStar)) 1).scale
        (run.sig 0)) :=
    (hsin.const_mul_nonneg hσ.le).congr fun t ht ↦ by
      change run.sig (1 - 1) * run.zetaAbs 1 t * Real.sin (run.phi 1 t) = _
      rw [H.zetaAbs_one 1 le_rfl t ht, show (1 : ℕ) - 1 = 0 from rfl, mul_one]
  have hM := hA.ampGen hB
  obtain ⟨-, -, -, -, -, -, -⟩ := v6c_letters run H
  have hg2 : 2 ≤ MasterPhi.gauge run.phiEnv := MasterPhi.two_le_gauge _
  have hrho : MasterPhi.rho run.phiEnv = MasterPhi.gauge run.phiEnv ^ 8 := rfl
  have hrho1 : 1 ≤ MasterPhi.rho run.phiEnv := MasterPhi.one_le_rho _
  have hgL : run.P.Lambda1 ≤ MasterPhi.gauge run.phiEnv :=
    v6c_le_of_sq (by
      change 0 ≤ AffineCore.letterGauge run.W run.A run.P - 1 - _
      unfold AffineCore.letterGauge TimeRegularity.letterGauge; ring_nf; positivity)
  have hgH : run.P.H2 ≤ MasterPhi.gauge run.phiEnv :=
    v6c_le_of_sq (by
      change 0 ≤ AffineCore.letterGauge run.W run.A run.P - 1 - _
      unfold AffineCore.letterGauge TimeRegularity.letterGauge; ring_nf; positivity)
  set g := MasterPhi.gauge run.phiEnv
  have hg0 : 0 ≤ g := by linarith only [hg2]
  have hσs : run.sig 0 * run.P.sStar ≤ 2 * run.X 1 := by
    have h1 := v6c_sStar_le H
    have h2 : run.sig 0 * Real.sin run.P.sStar = run.Gam 1 := by rw [H.Gam_one_eq]
    nlinarith [h1, h2, hΓX, hσ.le]
  have hSB : run.sig 0 * (run.P.sStar + run.P.Lambda1 * run.P.sStar * run.P.H2) ≤
      6 * g ^ 2 * run.X 1 := by
    have h1 : run.sig 0 * (run.P.sStar + run.P.Lambda1 * run.P.sStar * run.P.H2) =
        (1 + run.P.Lambda1 * run.P.H2) * (run.sig 0 * run.P.sStar) := by ring
    rw [h1]
    have h2 : 1 + run.P.Lambda1 * run.P.H2 ≤ 1 + g * g :=
      by linarith only [mul_le_mul hgL hgH (by linarith only [hH2]) hg0]
    have h3 : 0 ≤ 1 + run.P.Lambda1 * run.P.H2 := by nlinarith only [hL0, hH2]
    calc _ ≤ (1 + g * g) * (2 * run.X 1) :=
          mul_le_mul h2 hσs (mul_nonneg hσ.le hs0) (by positivity)
      _ ≤ (3 * g ^ 2) * (2 * run.X 1) :=
          mul_le_mul_of_nonneg_right (by nlinarith only [hg2]) (by positivity)
      _ = 6 * g ^ 2 * run.X 1 := by ring
  have hLB : run.sig 0 * ((1 + run.P.Lambda1) * run.P.sStar) ≤ 6 * g ^ 2 * run.X 1 := by
    have h1 : run.sig 0 * ((1 + run.P.Lambda1) * run.P.sStar) =
        (1 + run.P.Lambda1) * (run.sig 0 * run.P.sStar) := by ring
    rw [h1]
    calc _ ≤ (1 + g) * (2 * run.X 1) :=
          mul_le_mul (by linarith only [hgL]) hσs (mul_nonneg hσ.le hs0) (by linarith only [hg0])
      _ ≤ (3 * g ^ 2) * (2 * run.X 1) :=
          mul_le_mul_of_nonneg_right (by nlinarith only [hg2]) (by positivity)
      _ = 6 * g ^ 2 * run.X 1 := by ring
  have hSA : run.Gam 1 ≤ 6 * g ^ 2 * run.X 1 :=
    hΓX.trans (le_mul_of_one_le_left hX0 (by nlinarith only [hg2]))
  have hQ : 41 * g ^ 2 * run.X 1 ≤ MasterPhi.rho run.phiEnv * run.X 1 := by
    rw [hrho]
    exact mul_le_mul_of_nonneg_right (v6c_poly_le_pow hg2) hX0
  have hg2X : 0 ≤ g ^ 2 * run.X 1 := by positivity
  have hK : MasterPhi.LeUpTo (C.max run.nu) (MasterPhi.E run.phiEnv C) n :=
    (MasterPhi.base_le_B run.phiEnv C n).trans (MasterPhi.B_le_E run.phiEnv C n)
  refine ⟨hM.smooth, fun i hi t ht ↦ ?_⟩
  have hEi : 1 ≤ MasterPhi.E run.phiEnv C i := (MasterPhi.E run.phiEnv C).one_le i
  have hρX : 0 ≤ MasterPhi.rho run.phiEnv * run.X 1 := mul_nonneg (by linarith only [hrho1]) hX0
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · rw [iteratedDerivWithin_zero, zero_add, pow_one]
    calc _ ≤ _ := hM.size t ht
      _ ≤ run.Gam 1 + run.sig 0 * (run.P.sStar + run.P.Lambda1 * run.P.sStar * run.P.H2) :=
          max_le_add_of_nonneg hA.size_nonneg hB.size_nonneg
      _ ≤ MasterPhi.rho run.phiEnv * run.X 1 := by linarith only [hSA, hSB, hQ, hg2X]
      _ = 1 * (MasterPhi.rho run.phiEnv * run.X 1) := (one_mul _).symm
      _ ≤ MasterPhi.rho run.phiEnv * MasterPhi.E run.phiEnv C 0 *
            (MasterPhi.rho run.phiEnv * run.X 1) :=
          mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hrho1 hEi) hρX
  · have hd := hM.deriv_le i hi1 hi t ht
    have hXi : 0 ≤ run.X 1 ^ i := pow_nonneg hX0 i
    have hLsum : Ladder.L (([] : Ladder) ++
        (Ladder.ofFn run.X (MasterRun.ampAt 1 ((1 + run.P.Lambda1) * run.P.sStar)) 1).scale
          (run.sig 0)) i ≤ MasterPhi.rho run.phiEnv * run.X 1 * run.X 1 ^ i := by
      rw [Ladder.L_append, Ladder.L_nil, zero_add, Ladder.L_scale, v6c_L_ampAt, ← mul_assoc]
      have h3 := mul_le_mul_of_nonneg_right hQ hXi
      have h4 := mul_le_mul_of_nonneg_right hLB hXi
      linarith only [h3, h4, mul_nonneg hg2X hXi]
    have hp : 1 ≤ MasterPhi.rho run.phiEnv ^ (i + 1) := one_le_pow₀ hrho1
    have h0 : 0 ≤ MasterPhi.rho run.phiEnv * MasterPhi.E run.phiEnv C i * run.X 1 ^ (i + 1) :=
      mul_nonneg (mul_nonneg (by linarith only [hrho1]) (by linarith only [hEi])) (pow_nonneg hX0 _)
    calc _ ≤ _ := hd
      _ ≤ MasterPhi.E run.phiEnv C i * (MasterPhi.rho run.phiEnv * run.X 1 * run.X 1 ^ i) :=
          mul_le_mul (hK i hi) hLsum (hM.wf.L_nonneg i) ((MasterPhi.E run.phiEnv C).nonneg i)
      _ = MasterPhi.rho run.phiEnv * MasterPhi.E run.phiEnv C i * run.X 1 ^ (i + 1) * 1 := by ring
      _ ≤ MasterPhi.rho run.phiEnv * MasterPhi.E run.phiEnv C i * run.X 1 ^ (i + 1) *
            MasterPhi.rho run.phiEnv ^ (i + 1) := mul_le_mul_of_nonneg_left hp h0
      _ = MasterPhi.rho run.phiEnv * MasterPhi.E run.phiEnv C i *
            (MasterPhi.rho run.phiEnv * run.X 1) ^ (i + 1) := by ring

end AmplitudeMatrixBoundStatement

open AffineCore.AmplitudeMatrixBoundStatement in
/-- The leaf `V6_coeff` of Proposition 4.11 for every readout run. -/
theorem AmplitudeMatrixBoundStatement.proof : AmplitudeMatrixBoundStatement := by
  intro run H C n l hI hl
  rcases Nat.lt_or_ge l 2 with h1 | h2
  · obtain rfl : l = 1 := by omega
    exact v6c_one H C n
  · exact v6c_ge_two hI h2

end AffineCore

end
