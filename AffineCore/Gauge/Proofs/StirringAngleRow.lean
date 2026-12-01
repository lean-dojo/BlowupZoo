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
# Proposition 4.11, row E7ψ: the stirring angle

The stirring angle `ψ = θ_{0,c} - φ_c` (Lemma 4.17 (vii)) is laddered to order `n + 1` with bound
`ψ_+` and the steering weights `ϖ_j` of all stages, given rows E7θ and E5 at order `n + 1`
(`StirringAngleRowStatement.proof`). The angle and tilt weights are dominated by steering weights
through the schedule bound `σ_p/σ_{j-1} ≤ ε ϖ_j`.
-/

public section

noncomputable section
open Set

namespace AffineCore

open Ladders TimeRegularity

namespace StirringAngleRowStatement

/-- `cSharpTheta + 1 ≤` gauge. -/
private theorem v7psi_cSharpTheta_succ_le_gauge (run : MasterRun) :
    TimeRegularity.cSharpTheta run.W + 1 ≤ MasterPhi.gauge run.phiEnv := by
  have h := MasterPhi.le_one_add_sq (TimeRegularity.cSharpTheta run.W)
  have g : 0 ≤ TimeRegularity.letterGauge run.W run.A run.P - 2 - TimeRegularity.cSharpTheta
      run.W ^ 2 := by
    unfold TimeRegularity.letterGauge TimeRegularity.cSharpTheta; ring_nf; positivity
  change TimeRegularity.cSharpTheta run.W + 1 ≤ TimeRegularity.letterGauge run.W run.A run.P
  linarith

/-- The gauge is at most `ρ`. -/
private theorem v7psi_gauge_le_rho (env : MasterPhi.Env) :
    MasterPhi.gauge env ≤ MasterPhi.rho env := by
  unfold MasterPhi.rho
  exact le_self_pow₀ (by linarith [MasterPhi.two_le_gauge env]) (by norm_num)

/-- `c_Λ⁻¹ ≤` gauge. -/
private theorem v7psi_inv_cLam_le_gauge (run : MasterRun) :
    run.P.cLam⁻¹ ≤ MasterPhi.gauge run.phiEnv := by
  have h := MasterPhi.le_one_add_sq run.P.cLam⁻¹
  have g : 0 ≤ TimeRegularity.letterGauge run.W run.A run.P - 2 - run.P.cLam⁻¹ ^ 2 := by
    unfold TimeRegularity.letterGauge; ring_nf; positivity
  change run.P.cLam⁻¹ ≤ TimeRegularity.letterGauge run.W run.A run.P
  linarith

/-- `1 ≤ ρ c_Λ²`. -/
private theorem v7psi_one_le_rho_cLam_sq (run : MasterRun) (H : run.Facts) :
    1 ≤ MasterPhi.rho run.phiEnv * run.P.cLam ^ 2 := by
  have hc := H.hP.cLam_pos
  have hinv2 : run.P.cLam⁻¹ ^ 2 ≤ MasterPhi.gauge run.phiEnv := by
    have g : 0 ≤ TimeRegularity.letterGauge run.W run.A run.P - 2 - run.P.cLam⁻¹ ^ 2 := by
      unfold TimeRegularity.letterGauge; ring_nf; positivity
    change run.P.cLam⁻¹ ^ 2 ≤ TimeRegularity.letterGauge run.W run.A run.P
    linarith
  have hρ : run.P.cLam⁻¹ ^ 2 ≤ MasterPhi.rho run.phiEnv :=
    hinv2.trans (v7psi_gauge_le_rho run.phiEnv)
  calc (1 : ℝ) = run.P.cLam⁻¹ ^ 2 * run.P.cLam ^ 2 := by field_simp
    _ ≤ MasterPhi.rho run.phiEnv * run.P.cLam ^ 2 := mul_le_mul_of_nonneg_right hρ (by positivity)

/-- `s_* ≤ ρ ϖ₁` when `ϖ₁ = c_Λ Λ₁ s_*`. -/
private theorem v7psi_sStar_le_rho_varpi_one_of_eq (run : MasterRun) (H : run.Facts)
    (hv : run.varpi 1 = run.P.cLam * run.P.Lambda1 * run.P.sStar) :
    run.P.sStar ≤ MasterPhi.rho run.phiEnv * run.varpi 1 := by
  have hc := H.hP.cLam_pos
  have hs := H.sStar_nonneg
  have hH2 := H.hP.one_le_H2
  have hΛ := H.Lambda1_ge
  have h1 := v7psi_one_le_rho_cLam_sq run H
  have hρ0 : 0 ≤ MasterPhi.rho run.phiEnv :=
    le_trans (by positivity) ((v7psi_inv_cLam_le_gauge run).trans (v7psi_gauge_le_rho run.phiEnv))
  rw [hv]
  have h2 : run.P.cLam * (2 * run.P.cLam * run.P.H2) ≤ run.P.cLam * run.P.Lambda1 :=
    mul_le_mul_of_nonneg_left hΛ hc.le
  have h3 : MasterPhi.rho run.phiEnv * (run.P.cLam * (2 * run.P.cLam * run.P.H2)) * run.P.sStar ≤
      MasterPhi.rho run.phiEnv * (run.P.cLam * run.P.Lambda1) * run.P.sStar :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hρ0) hs
  have hAB : 1 ≤ (MasterPhi.rho run.phiEnv * run.P.cLam ^ 2) * (2 * run.P.H2) := by nlinarith
  calc run.P.sStar = 1 * run.P.sStar := (one_mul _).symm
    _ ≤ (MasterPhi.rho run.phiEnv * run.P.cLam ^ 2) * (2 * run.P.H2) * run.P.sStar :=
      mul_le_mul_of_nonneg_right hAB hs
    _ = MasterPhi.rho run.phiEnv * (run.P.cLam * (2 * run.P.cLam * run.P.H2)) *
        run.P.sStar := by ring
    _ ≤ MasterPhi.rho run.phiEnv * (run.P.cLam * run.P.Lambda1) * run.P.sStar := h3
    _ = MasterPhi.rho run.phiEnv * (run.P.cLam * run.P.Lambda1 * run.P.sStar) := by ring

/-- `s_* ≤ ρ ϖ₁`. -/
private theorem v7psi_sStar_le_rho_varpi_one (run : MasterRun) (H : run.Facts) :
    run.P.sStar ≤ MasterPhi.rho run.phiEnv * run.varpi 1 :=
  v7psi_sStar_le_rho_varpi_one_of_eq run H H.varpi_one_eq

/-- `cSharpTheta + 1 ≤ ρ`. -/
private theorem v7psi_cSharpTheta_succ_le_rho (run : MasterRun) :
    TimeRegularity.cSharpTheta run.W + 1 ≤ MasterPhi.rho run.phiEnv :=
  (v7psi_cSharpTheta_succ_le_gauge run).trans (v7psi_gauge_le_rho _)

/-- The angle weights `cSharpTheta ŝ_{c,j}` from stage `2` on. -/
def v7psiAmpTh (run : MasterRun) (c j : ℕ) : ℝ :=
  if 2 ≤ c ∧ 2 ≤ j then TimeRegularity.cSharpTheta run.W * sHat run.s run.sig c j else 0

/-- `v7psiAmpTh` is nonnegative. -/
private theorem v7psi_ampTh_nonneg (run : MasterRun) (H : run.Facts) (c j : ℕ) :
    0 ≤ v7psiAmpTh run c j := by
  unfold v7psiAmpTh
  exact MasterRun.ite_nonneg (mul_nonneg (run.cSharpTheta_nonneg H) (run.sHat_nonneg H _ _))

/-- The steering weights `ϖ_j` of the stirring angle. -/
def v7psiAmpPsi (run : MasterRun) (j : ℕ) : ℝ :=
  if 1 ≤ j then steerWeight run.P.cLam run.P.sStar run.varpi j else 0

/-- `v7psiAmpPsi` is nonnegative. -/
private theorem v7psi_ampPsi_nonneg (run : MasterRun) (H : run.Facts) (j : ℕ) :
    0 ≤ v7psiAmpPsi run j := by
  unfold v7psiAmpPsi
  exact MasterRun.ite_nonneg (run.steerWeight_nonneg H j)

/-- The tilt weight at stage `l`: `s_*` at the first stage, `ϖ_l` later. -/
def v7psiAmpS (run : MasterRun) (l j : ℕ) : ℝ :=
  if j =
    l then (if l = 1 then run.P.sStar else steerWeight run.P.cLam run.P.sStar run.varpi l) else 0

/-- `v7psiAmpS` is nonnegative. -/
private theorem v7psi_ampS_nonneg (run : MasterRun) (H : run.Facts) (l j : ℕ) :
    0 ≤ v7psiAmpS run l j := by
  unfold v7psiAmpS
  split_ifs
  · exact H.sStar_nonneg
  · exact run.steerWeight_nonneg H l
  · exact le_rfl

/-- The angle weights are at most `ρ` times the steering weights. -/
private theorem v7psi_ampTh_le (run : MasterRun) (H : run.Facts)
    (hb8 : ∀ p j : ℕ, 2 ≤ j → p + 2 ≤ j →
      clockQuot run.sig p j ≤ run.eps * steerWeight run.P.cLam run.P.sStar run.varpi j)
    {c j : ℕ} (hjc : j ≤ c + 1) :
    v7psiAmpTh run c j ≤ TimeRegularity.cSharpTheta run.W * steerWeight run.P.cLam run.P.sStar
      run.varpi j := by
  have hT := run.cSharpTheta_nonneg H
  have hsw := run.steerWeight_nonneg H j
  unfold v7psiAmpTh
  split_ifs with h
  · obtain ⟨hc2, hj2⟩ := h
    refine mul_le_mul_of_nonneg_left ?_ hT
    have hsw1 : run.eps * steerWeight run.P.cLam run.P.sStar run.varpi j ≤
        steerWeight run.P.cLam run.P.sStar run.varpi j := by
      have := mul_le_mul_of_nonneg_right H.eps_le_one hsw
      rwa [one_mul] at this
    unfold sHat
    rcases le_or_gt j c with hle | hlt
    · rw [min_eq_left hle]
      have h1 : clockQuot run.sig (j - 1) j = 1 := by
        unfold clockQuot
        exact div_self (H.sig_pos _).ne'
      rw [h1, mul_one]
      exact (H.s_le_eps_steer j hj2).trans hsw1
    · rw [min_eq_right hlt.le]
      have hq := hb8 (c - 1) j hj2 (by omega)
      have hs1 : run.s c ≤ 1 := (H.s_le_eps c hc2).trans H.eps_le_one
      calc run.s c * clockQuot run.sig (c - 1) j
          ≤ 1 * (run.eps * steerWeight run.P.cLam run.P.sStar run.varpi j) :=
            mul_le_mul hs1 hq (run.clockQuot_nonneg H _ _) zero_le_one
        _ ≤ steerWeight run.P.cLam run.P.sStar run.varpi j := by rw [one_mul]; exact hsw1
  · exact mul_nonneg hT hsw

/-- Each weight of the angle part is at most `ρ` times the steering weight. -/
private theorem v7psi_entry_le (run : MasterRun) (H : run.Facts)
    (hb8 : ∀ p j : ℕ, 2 ≤ j → p + 2 ≤ j →
      clockQuot run.sig p j ≤ run.eps * steerWeight run.P.cLam run.P.sStar run.varpi j)
    {c j : ℕ} (hjc : j ≤ c + 1) {b : ℝ}
    (hb : b ≤ steerWeight run.P.cLam run.P.sStar run.varpi j) (hb0 : j = 0 → b ≤ 0) :
    v7psiAmpTh run c j + b ≤ MasterPhi.rho run.phiEnv * v7psiAmpPsi run j := by
  unfold v7psiAmpPsi
  split_ifs with hj
  · have hsw := run.steerWeight_nonneg H j
    calc v7psiAmpTh run c j + b
        ≤ TimeRegularity.cSharpTheta run.W * steerWeight run.P.cLam run.P.sStar run.varpi j +
            steerWeight run.P.cLam run.P.sStar run.varpi j :=
              add_le_add (v7psi_ampTh_le run H hb8 hjc) hb
      _ = (TimeRegularity.cSharpTheta run.W + 1) * steerWeight run.P.cLam run.P.sStar
          run.varpi j := by ring
      _ ≤ MasterPhi.rho run.phiEnv * steerWeight run.P.cLam run.P.sStar run.varpi j :=
          mul_le_mul_of_nonneg_right (v7psi_cSharpTheta_succ_le_rho run) hsw
  · have hj0 : j = 0 := by omega
    have h0 : v7psiAmpTh run c j = 0 := by cas
    rw [h0, zero_add, mul_zero]
    exact hb0 hj0

/-- Each weight of the tilt part is at most `ρ` times the steering weight. -/
private theorem v7psi_entryS_le (run : MasterRun) (H : run.Facts)
    (hb8 : ∀ p j : ℕ, 2 ≤ j → p + 2 ≤ j →
      clockQuot run.sig p j ≤ run.eps * steerWeight run.P.cLam run.P.sStar run.varpi j)
    {l j : ℕ} (hl : 1 ≤ l) (hjl : j ≤ l) :
    v7psiAmpTh run l j + v7psiAmpS run l j ≤ MasterPhi.rho run.phiEnv * v7psiAmpPsi run j := by
  by_cases h1 : j = l ∧ l = 1
  · obtain ⟨rfl, rfl⟩ := h1
    have h0 : v7psiAmpTh run 1 1 = 0 := by rfl
    have hS : v7psiAmpS run 1 1 = run.P.sStar := by rfl
    have hT : v7psiAmpPsi run 1 = run.varpi 1 := by rfl
    rw [h0, hS, hT, zero_add]
    exact v7psi_sStar_le_rho_varpi_one run H
  · refine v7psi_entry_le run H hb8 (by omega) ?_ ?_
    · unfold v7psiAmpS
      split_ifs with hjl' hl1
      · exact absurd ⟨hjl', hl1⟩ h1
      · rw [hjl']
      · exact run.steerWeight_nonneg H j
    · intro hj0
      unfold v7psiAmpS
      rw [ite_eq_right (by omega)]

/-- Row E7θ gives the ladder of the base angle `θ_{0,c}`. -/
private theorem v7psi_memTheta0 {run : MasterRun} (H : run.Facts) {D : CSeq} {m l c : ℕ}
    (hTh : RowE7theta run.W run.P run.eps D m l (run.tIn l) (run.tB l) run.X
      run.sig run.s run.theta)
    (hc : 1 ≤ c) (hcl : c ≤ l) :
    ∃ S : ℝ, LadderMem D m (run.tIn l) (run.tB l) (run.theta 0 c) S
      (Ladder.ofFn run.X (v7psiAmpTh run c) l) := by
  have hwf : (Ladder.ofFn run.X (v7psiAmpTh run c) l).WellFormed :=
    Ladder.WF_ofFn (fun j _ ↦ v7psi_ampTh_nonneg run H c j) (fun j _ ↦ H.X_pos j)
  by_cases hc2 : 2 ≤ c
  · refine ⟨_, ((hTh 0 c (by omega) hcl).ladderMem (run.tIn_lt_tB H (hc.trans hcl)) (fun j _ ↦ ?_)
      (fun j _ ↦ H.X_pos j)).ladder_mono hwf (fun k _ _ ↦ ?_)⟩
    · exact MasterRun.ite_nonneg (mul_nonneg (run.cSharpTheta_nonneg H) (run.sHat_nonneg H _ _))
    · refine Ladder.L_ofFn_mono (fun j _ ↦ (H.X_pos j).le) (fun j _ ↦ ?_) k
      unfold v7psiAmpTh
      by_cases hj : 2 ≤ j
      · rw [ite_eq_left (by omega), ite_eq_left ⟨hc2, hj⟩]
      · rw [ite_eq_right (by omega), ite_eq_right (fun h ↦ hj h.2)]
  · obtain rfl : c = 1 := by omega
    have hconst : ∀ t ∈ Icc (run.tIn l) (run.tB l), run.theta 0 1 t = run.P.sStar := fun t ht ↦ by
      rw [H.theta0_sum l 1 le_rfl hcl t ht, Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty,
        add_zero]
    refine ⟨_, (LadderMem.of_eqOn_const D m (run.tIn_lt_tB H (hc.trans hcl))
        run.P.sStar hconst le_rfl).ladder_mono
      hwf (fun k _ _ ↦ ?_)⟩
    rw [Ladder.L_nil]
    exact hwf.L_nonneg k

/-- Row E5 gives the ladder of the tilt in growth and blend. -/
private theorem v7psi_memPhiGB {run : MasterRun} (H : run.Facts) {D : CSeq} {m l : ℕ}
    (hE5 : RowE5 run.W run.P run.eps D m l run.tIn run.tA run.t1 run.tB run.X
      run.s run.varpi run.phi)
    (hl : 1 ≤ l) :
    LadderMem D m (run.tIn l) (run.t1 l) (run.phi (l - 1)) (run.eps * run.s l)
      (Ladder.ofFn run.X (fun j ↦ if j = l then run.s l else 0) l) := by
  obtain ⟨hG, hB12, hB3, -, -⟩ := hE5
  have hS0 : (0 : ℝ) ≤ run.eps * run.s l := mul_nonneg H.eps_nonneg (H.s_nonneg l)
  have hwf : (Ladder.ofFn run.X (fun j ↦ if j = l then run.s l else 0) l).WellFormed :=
    Ladder.WF_ofFn (fun j _ ↦ MasterRun.ite_nonneg (H.s_nonneg l)) (fun j _ ↦ H.X_pos j)
  have hL0 : ∀ k, (Ladder.ofFn run.X (fun _ ↦ (0 : ℝ)) l).L k ≤
      (Ladder.ofFn run.X (fun j ↦ if j = l then run.s l else 0) l).L k := fun k ↦
    Ladder.L_ofFn_mono (fun j _ ↦ (H.X_pos j).le) (fun j _ ↦ MasterRun.ite_nonneg (H.s_nonneg l)) k
  have h1 : LadderMem D m (run.tIn l) (run.tA l) (run.phi (l - 1)) (run.eps * run.s l)
      (Ladder.ofFn run.X (fun j ↦ if j = l then run.s l else 0) l) :=
    (hG.ladderMem (H.tIn_lt_tA l hl) (fun _ _ ↦ le_rfl) (fun j _ ↦ H.X_pos j)).mono hS0 hwf
      (fun k _ _ ↦ hL0 k) (fun _ _ _ ↦ le_rfl) le_rfl
  have h2 : LadderMem D m (run.tA l) (run.t1 l) (run.phi (l - 1)) (run.eps * run.s l)
      (Ladder.ofFn run.X (fun j ↦ if j = l then run.s l else 0) l) := by
    by_cases h3 : 3 ≤ l
    · exact (hB3 h3).ladderMem (H.tA_lt_t1 l hl) (fun j _ ↦ MasterRun.ite_nonneg (H.s_nonneg l))
        (fun j _ ↦ H.X_pos j)
    · exact ((hB12 (by omega)).ladderMem (H.tA_lt_t1 l hl) (fun _ _ ↦ le_rfl)
          (fun j _ ↦ H.X_pos j)).mono
        hS0 hwf (fun k _ _ ↦ hL0 k) (fun _ _ _ ↦ le_rfl) le_rfl
  exact h1.glue h2 ((H.phi_smooth l (l - 1) hl (Nat.sub_le l 1)).mono
    (Icc_subset_Icc le_rfl (H.t1_lt_tB l hl).le))

/-- Row E5 gives the ladder of the tilt in the steer. -/
private theorem v7psi_memPhiS {run : MasterRun} (H : run.Facts) {D : CSeq} {m l : ℕ}
    (hE5 : RowE5 run.W run.P run.eps D m l run.tIn run.tA run.t1 run.tB run.X
      run.s run.varpi run.phi)
    (hl : 1 ≤ l) :
    ∃ S : ℝ, LadderMem D m (run.t1 l) (run.tB l) (run.phi l) S
      (Ladder.ofFn run.X (v7psiAmpS run l) l) := by
  obtain ⟨-, -, -, hS2, hS1⟩ := hE5
  have hwf : (Ladder.ofFn run.X (v7psiAmpS run l) l).WellFormed :=
    Ladder.WF_ofFn (fun j _ ↦ v7psi_ampS_nonneg run H l j) (fun j _ ↦ H.X_pos j)
  by_cases h2 : 2 ≤ l
  · refine ⟨_, ((hS2 h2).ladderMem (H.t1_lt_tB l hl)
      (fun j _ ↦ MasterRun.ite_nonneg (run.steerWeight_nonneg H l))
        (fun j _ ↦ H.X_pos j)).ladder_mono hwf
      (fun k _ _ ↦ Ladder.L_ofFn_mono (fun j _ ↦ (H.X_pos j).le) (fun j _ ↦ le_of_eq ?_) k)⟩
    unfold v7psiAmpS
    rw [ite_eq_right (show l ≠ 1 by omega)]
  · obtain rfl : l = 1 := by omega
    refine ⟨_, ((hS1 rfl).ladderMem (H.t1_lt_tB 1 le_rfl) (fun j _ ↦
        MasterRun.ite_nonneg H.sStar_nonneg)
      (fun j _ ↦ H.X_pos j)).ladder_mono hwf
      (fun k _ _ ↦ Ladder.L_ofFn_mono (fun j _ ↦ (H.X_pos j).le) (fun j _ ↦ le_of_eq ?_) k)⟩
    unfold v7psiAmpS
    rw [ite_eq_left rfl]

/-- Transfer of a ladder to a function equal on the interval, with a larger bound, larger weights
and larger constants. -/
private theorem v7psi_toPsi {D D' : CSeq} {m : ℕ} {a b : ℝ} {f g : ℝ → ℝ} {S S' : ℝ}
    {Lam Lam' : Ladder} (h : LadderMem D m a b f S Lam) (hfg : ∀ t ∈ Icc a b, g t = f t)
    (hS : ∀ t ∈ Icc a b, ‖g t‖ ≤ S')
    (hwf : Lam'.WellFormed) (hL : ∀ k, Lam.L k ≤ Lam'.L k) (hC : ∀ k, D k ≤ D' k) :
    LadderMem D' m a b g S' Lam' :=
  ((h.congr hfg).resize hS).mono le_rfl hwf (fun k _ _ ↦ hL k) (fun k _ _ ↦ hC k) le_rfl

/-- The step constant of E7θ is at least `1`. -/
private theorem v7psi_one_le_PhiE7theta (env : MasterPhi.Env) (n : ℕ) (c : ℕ → ℝ) :
    1 ≤ MasterPhi.PhiE7theta env n c := by
  unfold MasterPhi.PhiE7theta
  have hE : (1 : ℝ) ≤ MasterPhi.E env
      (MasterPhi.spliced (MasterPhi.PhiPrimary env n c) n c) (n + 1) := by
    have h :=
      ((MasterPhi.le_B env (MasterPhi.spliced (MasterPhi.PhiPrimary env n c) n c) (n + 1)).trans
      (MasterPhi.B_le_E env _ (n + 1))) (n + 1) le_rfl
    refine le_trans ?_ h
    change (1 : ℝ) ≤ stepSeq (MasterPhi.seq c) n (MasterPhi.PhiPrimary env n c) (n + 1)
    rw [stepSeq_apply_succ]
    exact le_max_left _ _
  have := mul_le_mul (MasterPhi.one_le_rho env) hE zero_le_one (MasterPhi.rho_nonneg env)
  rwa [one_mul] at this

/-- `ρ` times the larger of the E7θ and E5 step constants is at most the step constant of E7ψ. -/
private theorem v7psi_closing_E7psi (env : MasterPhi.Env) (n : ℕ) (C : CSeq) :
    MasterPhi.rho env * ((stepSeq C n (MasterPhi.Phi env .E7theta n C)).max
        (stepSeq C n (MasterPhi.Phi env .E5 n C))) (n + 1) ≤
      stepSeq C n (MasterPhi.Phi env .E7psi n C) (n + 1) := by
  rw [CSeq.max_apply, stepSeq_apply_succ, stepSeq_apply_succ, stepSeq_apply_succ]
  refine le_trans ?_ (le_max_right _ _)
  change MasterPhi.rho env * max (max 1 (MasterPhi.PhiE7theta env n C))
      (max 1 (MasterPhi.PhiE5 env n C)) ≤
    MasterPhi.rho env * max (MasterPhi.PhiE7theta env n C) (MasterPhi.PhiE5 env n C)
  have h1 := v7psi_one_le_PhiE7theta env n C
  refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (MasterPhi.rho_nonneg env)
  · exact max_le (h1.trans (le_max_left _ _)) (le_max_left _ _)
  · exact max_le (h1.trans (le_max_left _ _)) (le_max_right _ _)

/-- `V7PsiStmt` at stage `l`, under the schedule bound on the clock quotients. -/
private theorem v7psi_main (run : MasterRun) (H : run.Facts) (C : CSeq) (n l : ℕ)
    (hb8 : ∀ p j : ℕ, 2 ≤ j → p + 2 ≤ j →
      clockQuot run.sig p j ≤ run.eps * steerWeight run.P.cLam run.P.sStar run.varpi j) :
    run.V7PsiStmt H C n l := by
  intro hI hl hTh hE5
  have hlow : LadderMem C n (run.tIn l) (run.tB l) run.psi run.P.psiPlus
      (Ladder.ofFn run.X (v7psiAmpPsi run) l) :=
    (hI .E7psi l hl).ladderMem (run.tIn_lt_tB H hl) (fun j _ ↦ v7psi_ampPsi_nonneg run H j)
      (fun j _ ↦ H.X_pos j)
  have hrho := MasterPhi.rho_nonneg run.phiEnv
  have hwfR :
      (Ladder.ofFn run.X (fun j ↦ MasterPhi.rho run.phiEnv * v7psiAmpPsi run j) l).WellFormed :=
    Ladder.WF_ofFn (fun j _ ↦ mul_nonneg hrho (v7psi_ampPsi_nonneg run H j)) (fun j _ ↦ H.X_pos j)
  have h01 : run.tIn l ≤ run.t1 l := ((H.tIn_lt_tA l hl).trans (H.tA_lt_t1 l hl)).le
  have h01' : run.tIn l < run.t1 l := (H.tIn_lt_tA l hl).trans (H.tA_lt_t1 l hl)
  obtain ⟨Sθ, hθ⟩ := v7psi_memTheta0 H hTh hl le_rfl
  obtain ⟨Sφ, hφ⟩ := v7psi_memPhiS H hE5 hl
  have hS : LadderMem ((stepSeq C n (MasterPhi.Phi run.phiEnv .E7theta n C)).max
      (stepSeq C n (MasterPhi.Phi run.phiEnv .E5 n C))) (n +
        1) (run.t1 l) (run.tB l) run.psi run.P.psiPlus
      (Ladder.ofFn run.X (fun j ↦ MasterPhi.rho run.phiEnv * v7psiAmpPsi run j) l) := by
    refine v7psi_toPsi ((hθ.restrict h01 le_rfl (H.t1_lt_tB l hl)).sub hφ) (fun t ht ↦
        H.psi_eq_S l hl t ht)
      (fun t ht ↦ hlow.size t ⟨h01.trans ht.1, ht.2⟩) hwfR (fun k ↦ ?_) (fun k ↦ le_rfl)
    rw [Ladder.L_append_ofFn]
    exact Ladder.L_ofFn_mono (fun j _ ↦ (H.X_pos j).le) (fun j hj ↦
        v7psi_entryS_le run H hb8 hl hj) k
  have hGB : LadderMem ((stepSeq C n (MasterPhi.Phi run.phiEnv .E7theta n C)).max
      (stepSeq C n (MasterPhi.Phi run.phiEnv .E5 n C))) (n +
        1) (run.tIn l) (run.t1 l) run.psi run.P.psiPlus
      (Ladder.ofFn run.X (fun j ↦ MasterPhi.rho run.phiEnv * v7psiAmpPsi run j) l) := by
    by_cases h2 : 2 ≤ l
    · obtain ⟨Sθ', hθ'⟩ := v7psi_memTheta0 H hTh (c := l - 1) (by omega) (Nat.sub_le l 1)
      have hφ' := v7psi_memPhiGB H hE5 hl
      refine v7psi_toPsi ((hθ'.restrict le_rfl (H.t1_lt_tB l hl).le h01').sub hφ') (fun t ht ↦
          H.psi_eq_GB l h2 t ht)
        (fun t ht ↦ hlow.size t ⟨ht.1, ht.2.trans (H.t1_lt_tB l hl).le⟩) hwfR (fun k ↦ ?_)
          (fun k ↦ le_rfl)
      rw [Ladder.L_append_ofFn]
      refine Ladder.L_ofFn_mono (fun j _ ↦ (H.X_pos j).le) (fun j hj ↦
          v7psi_entry_le run H hb8 (by omega) ?_ ?_) k
      · split_ifs with hjl
        · rw [hjl]
          have hsw := run.steerWeight_nonneg H l
          have := mul_le_mul_of_nonneg_right H.eps_le_one hsw
          rw [one_mul] at this
          exact (H.s_le_eps_steer l h2).trans this
        · exact run.steerWeight_nonneg H j
      · intro hj0
        rw [ite_eq_right (by omega)]
    · obtain rfl : l = 1 := by omega
      refine v7psi_toPsi (LadderMem.of_eqOn_const _ (n + 1) h01' (0 : ℝ) H.psi_zero_1 le_rfl)
          (fun _ _ ↦ rfl)
        (fun t ht ↦ hlow.size t ⟨ht.1, ht.2.trans (H.t1_lt_tB 1 le_rfl).le⟩) hwfR (fun k ↦ ?_)
          (fun k ↦ le_rfl)
      rw [Ladder.L_nil]
      exact hwfR.L_nonneg k
  have hhigh := hGB.glue hS (H.psi_smooth l hl)
  refine IsLaddered.of_ladderMem (hlow.splice hhigh (rho := MasterPhi.rho run.phiEnv) ?_ ?_ ?_)
  · rw [Ladder.L_ofFn_const_mul]
  · intro k _ hkn
    rw [stepSeq_apply_of_le _ _ hkn]
  · exact v7psi_closing_E7psi run.phiEnv n C

end StirringAngleRowStatement

/-- The leaf `V7_psi` of Proposition 4.11 for every readout run. -/
theorem StirringAngleRowStatement.proof : StirringAngleRowStatement :=
  fun run H C n l ↦ AffineCore.StirringAngleRowStatement.v7psi_main run H C n l
    H.clockQuot_le_eps_steer

end AffineCore

end
