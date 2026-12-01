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
# Proposition 4.11, row E5: the first steer tilt

At the first stage the steer tilt `φ₁ = arcsin(Z1)` is laddered to order `n + 1` on `[t₁, t_b]` with
size `6/5 z_+` and weight `s_*` (`TiltFirstSteerStatement.proof`). The chain rule through `arcsin`
on `[-1/2, 1/2]` produces constants below the step constant `Φ_E5`.
-/

public section

noncomputable section
open Set
open scoped ContDiff

namespace AffineCore

namespace TiltFirstSteerStatement

open Ladders TimeRegularity MasterRun LadderAux

/-- Under the rows at order `n`, row E5 gives the ladder of `φ₁` on the first steer to order `n`. -/
private theorem v5s12_memS1 {run : MasterRun} {H : run.Facts} {C : CSeq} {n : ℕ}
    (hR : RowsHold (run.rowSystem H) C n) :
    LadderMem C n (run.t1 1) (run.tB 1) (run.phi 1) (6 / 5 * run.P.zPlus)
      (Ladder.ofFn run.X (ampAt 1 run.P.sStar) 1) :=
  ((hR .E5 1 le_rfl).2.2.2.2 rfl).ladderMem (H.t1_lt_tB 1 le_rfl)
    (fun _ _ ↦ ite_nonneg H.sStar_nonneg) (fun j _ ↦ H.X_pos j)

/-- Weights concentrated at stage `l` scale linearly. -/
private theorem v5s12_ampAt_mul (l : ℕ) (c x : ℝ) : ampAt l (c * x) = fun j ↦ c * ampAt l x j := by
  funext j
  unfold ampAt
  split_ifs <;> simp

/-- The weights `ampAt l x` sum to `x`. -/
theorem v5s12_ampSum_ampAt {X : ℕ → ℝ} {l : ℕ} (x : ℝ) :
    (Ladder.ofFn X (ampAt l x) l).ampSum = x := by
  rw [Ladder.ampSum_ofFn]
  unfold ampAt
  rw [Finset.sum_ite_eq' (Finset.range (l + 1)) l (fun _ ↦ x),
    ite_eq_left (Finset.mem_range.2 (Nat.lt_succ_self l))]

/-- The factor `1 + Λ₁ H₂` of the first steer. -/
def v5s12Factor (run : MasterRun) : ℝ := 1 + run.P.Lambda1 * run.P.H2

/-- The factor is nonnegative. -/
private theorem v5s12_factor_nonneg (run : MasterRun) (H : run.Facts) : 0 ≤ v5s12Factor run :=
  add_nonneg zero_le_one
    (mul_nonneg H.hP.Lambda1_pos.le (zero_le_one.trans H.hP.one_le_H2))

/-- The factor is at most the gauge. -/
private theorem v5s12_factor_le_gauge (run : MasterRun) :
    v5s12Factor run ≤ MasterPhi.gauge run.phiEnv := by
  have g : 0 ≤ MasterPhi.gauge run.phiEnv - 2 - run.P.Lambda1 ^ 2 - run.P.H2 ^ 2 := by
    change 0 ≤ AffineCore.TimeRegularity.letterGauge run.W run.A run.P - 2 -
        run.P.Lambda1 ^ 2 - run.P.H2 ^ 2
    unfold AffineCore.TimeRegularity.letterGauge
    ring_nf
    positivity
  unfold v5s12Factor
  nlinarith [g, sq_nonneg (run.P.Lambda1 - run.P.H2)]

/-- The factor is at most `ρ`. -/
private theorem v5s12_factor_le_rho (run : MasterRun) :
    v5s12Factor run ≤ MasterPhi.rho run.phiEnv :=
  (v5s12_factor_le_gauge run).trans
    (le_self_pow₀ (le_trans one_le_two (MasterPhi.two_le_gauge _)) (Nat.succ_ne_zero _))

/-- Composing the profile constants `ν` with constants below `Kout` stays below the constants `E`.
-/
private theorem v5s12_compWith_le_E (run : MasterRun) {K : ℕ → ℝ} {k : ℕ}
    (hK : ∀ r, r ≤ k → K r ≤ MasterPhi.Kout run.phiEnv r) (D : CSeq) :
    run.nu.compWith K k ≤ MasterPhi.E run.phiEnv D k :=
  calc run.nu.compWith K k ≤ (MasterPhi.base run.nu D).compWith K k :=
        (MasterPhi.le_base_right run.nu D k).compWith K k le_rfl
    _ ≤ (MasterPhi.base run.nu D).compWith (MasterPhi.Kout run.phiEnv) k :=
        CSeq.compWith_mono _ hK
    _ ≤ MasterPhi.B run.phiEnv D k := MasterPhi.compWith_base_le_B run.phiEnv D k k le_rfl
    _ ≤ MasterPhi.E run.phiEnv D k := MasterPhi.B_le_E run.phiEnv D k k le_rfl

/-- The factor times the composed constants is at most `ρ (x + E)`. -/
private theorem v5s12_landing (run : MasterRun) {K : ℕ → ℝ} {k : ℕ}
    (hK : ∀ r, r ≤ k → K r ≤ MasterPhi.Kout run.phiEnv r) (D : CSeq) {x : ℝ} (hx : 0 ≤ x) :
    v5s12Factor run * run.nu.compWith K k ≤
      MasterPhi.rho run.phiEnv * (x + MasterPhi.E run.phiEnv D k) :=
  calc v5s12Factor run * run.nu.compWith K k
      ≤ MasterPhi.rho run.phiEnv * MasterPhi.E run.phiEnv D k :=
        mul_le_mul (v5s12_factor_le_rho run) (v5s12_compWith_le_E run hK D) (CSeq.nonneg _ _)
          (MasterPhi.rho_nonneg _)
    _ ≤ MasterPhi.rho run.phiEnv * (x + MasterPhi.E run.phiEnv D k) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hx) (MasterPhi.rho_nonneg _)

/-- The `arcsin` weights `derivSup arcsin [-1/2, 1/2] r (2T)^(r-1)` are below `Kout` for `0 ≤ T ≤`
gauge. -/
private theorem v5s12_weights_le {run : MasterRun} {T : ℝ} (hT0 : 0 ≤ T)
    (hTG : T ≤ MasterPhi.gauge run.phiEnv)
    {x : ℝ} (hx : x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)) (r : ℕ) :
    derivSup Real.arcsin (Icc (-(1 / 2 : ℝ)) (1 / 2)) r * (2 * T) ^ (r - 1) ≤
      MasterPhi.Kout run.phiEnv r := by
  have hD : 0 ≤ derivSup Real.arcsin (Icc (-(1 / 2 : ℝ)) (1 / 2)) r :=
    derivSup_nonneg_of_mem isCompact_Icc isOpen_Ioo (Icc_subset_Ioo_neg_one_one one_half_lt_one)
      contDiffOn_arcsin r hx
  have hG : 1 ≤ 2 * MasterPhi.gauge run.phiEnv := by linarith [MasterPhi.two_le_gauge run.phiEnv]
  have hpow : (2 * T) ^ (r - 1) ≤ (2 * MasterPhi.gauge run.phiEnv) ^ r :=
    (pow_le_pow_left₀ (mul_nonneg zero_le_two hT0) (mul_le_mul_of_nonneg_left hTG zero_le_two)
      (r - 1)).trans (pow_le_pow_right₀ hG (Nat.sub_le r 1))
  unfold MasterPhi.Kout
  rw [mul_comm]
  exact mul_le_mul hpow (le_max_of_le_right (le_max_left _ _)) hD
    (pow_nonneg (zero_le_one.trans hG) _)

/-- The ladder of `φ₁` on the first steer at order `n + 1`, from the rows at order `n` and `V5_S1_1`
at order `n + 1`. -/
private theorem v5s12_of_rows {run : MasterRun} {H : run.Facts} {C : CSeq} {n : ℕ}
    (hR : RowsHold (run.rowSystem H) C n) (h1 : run.V5_S1_1_stmt (n + 1)) :
    IsLaddered (stepSeq C n (MasterPhi.Phi run.phiEnv .E5 n C)) (n + 1) (run.t1 1) (run.tB 1)
      (run.phi 1) (6 / 5 * run.P.zPlus) run.X (ampAt 1 run.P.sStar) 1 := by
  have hlow := v5s12_memS1 hR
  have hfg : ∀ t ∈ Icc (run.t1 1) (run.tB 1), run.phi 1 t = Real.arcsin (run.Z1 t) :=
    fun t ht ↦ H.phi_S1 t ht
  have hfr : ∀ t ∈ Icc (run.t1 1) (run.tB 1), |run.Z1 t| ≤ 1 / 2 :=
    fun t ht ↦ (h1.size_abs ht).trans H.zPlus_le_half
  have hSF : ∀ t ∈ Icc (run.t1 1) (run.tB 1), |Real.arcsin (run.Z1 t)| ≤ 6 / 5 * run.P.zPlus :=
    fun t ht ↦ by rw [← hfg t ht]; exact hlow.size_abs ht
  have hhigh := (h1.arcsin one_half_lt_one hfr (le_hatS_right run.P.zPlus _) hSF).congr hfg
  have hx : run.Z1 (run.t1 1) ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) :=
    abs_le.1 (hfr _ (left_mem_Icc.2 h1.lt.le))
  have hT0 : 0 ≤ hatS run.P.zPlus
      (Ladder.ofFn run.X (ampAt 1 (v5s12Factor run * run.P.sStar)) 1) := h1.hatS_nonneg
  have hTG : hatS run.P.zPlus (Ladder.ofFn run.X (ampAt 1 (v5s12Factor run * run.P.sStar)) 1) ≤
      MasterPhi.gauge run.phiEnv := by
    refine hatS_le ?_ ?_
    · exact H.zPlus_le_half.trans (one_half_lt_one.le.trans
        (one_le_two.trans (MasterPhi.two_le_gauge _)))
    · rw [v5s12_ampSum_ampAt]
      calc v5s12Factor run * run.P.sStar ≤ v5s12Factor run * 1 :=
            mul_le_mul_of_nonneg_left H.sStar_le_one (v5s12_factor_nonneg run H)
        _ ≤ MasterPhi.gauge run.phiEnv := by rw [mul_one]; exact v5s12_factor_le_gauge run
  have hK : ∀ r, r ≤ n + 1 →
      derivSup Real.arcsin (Icc (-(1 / 2 : ℝ)) (1 / 2)) r *
          (2 * hatS run.P.zPlus
            (Ladder.ofFn run.X (ampAt 1 (v5s12Factor run * run.P.sStar)) 1)) ^ (r - 1) ≤
        MasterPhi.Kout run.phiEnv r :=
    fun r _ ↦ v5s12_weights_le hT0 hTG hx r
  have hL : (Ladder.ofFn run.X (ampAt 1 (v5s12Factor run * run.P.sStar)) 1).L (n + 1) ≤
      v5s12Factor run * (Ladder.ofFn run.X (ampAt 1 run.P.sStar) 1).L (n + 1) := by
    rw [v5s12_ampAt_mul, Ladder.L_ofFn_const_mul]
  refine IsLaddered.of_ladderMem (hlow.splice hhigh hL ?_ ?_)
  · intro k _ hkn
    rw [stepSeq_apply_of_le _ _ hkn]
  · rw [stepSeq_apply_succ]
    exact le_trans (v5s12_landing run hK _ (CSeq.nonneg _ _)) (le_max_right _ _)

end TiltFirstSteerStatement

open AffineCore.TiltFirstSteerStatement in
/-- The leaf `V5_S1_2` of Proposition 4.11 for every readout run. -/
theorem TiltFirstSteerStatement.proof : TiltFirstSteerStatement :=
  fun _run _H _C _n hR h1 ↦ v5s12_of_rows hR h1

end AffineCore

end
