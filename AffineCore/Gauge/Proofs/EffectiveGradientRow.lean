/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Leaves.R06
import AffineCore.Gauge.Framework.Ladder.RowV34
import AffineCore.Gauge.Proofs.TiltSteer
import AffineCore.Gauge.Proofs.GradientAmplitudeRow
import CAS.CEGA

/-!
# Proposition 4.11, row E7G: the effective gradients

The effective gradient `calG_q` of stage `q` is a sum of the base amplitude `A₀` and the gradient
amplitudes `A_i` of the earlier layers times `sin` of the angles `θ_{i,q}`. From rows E7θ and E7A at
order `n + 1` it is laddered to order `n + 1` with bound `(1 + ε) σ_{q-1} Γ_q` and a profile `e` of
weights (`EffectiveGradientRowStatement.proof`). The profile is `V7G_eMax`: `cSharpG` times the
clock quotients from stage `q` on, `ε_prev` on the previous stage and `ε_old` two stages back. The
produced weights `V7G_pG` are bounded by `G^7` times this profile (`V7G_pG_le_target`).
-/

public section

noncomputable section
open Set
open scoped ContDiff

namespace AffineCore

namespace EffectiveGradientRowStatement

open MasterRun Ladders TimeRegularity

/-- The profile of weights of `calG_q`: `cSharpG σ_{q-1}/σ_{j-1}` for `j ≥ q`, `ε_prev` at
`j = q - 1`, `ε_old` at `j = q - 2` and zero before. -/
def V7G_eMax (run : MasterRun) (q j : ℕ) : ℝ :=
  if q ≤ j then TimeRegularity.cSharpG run.W run.eps * clockQuot run.sig (q - 1) j
  else if j + 1 =
        q then TimeRegularity.epsGPrev run.eps else if j + 2 = q then
            TimeRegularity.epsGOld run.eps else 0

/-- `V7G_eMax` is nonnegative. -/
private theorem V7G_eMax_nonneg {run : MasterRun} (H : run.Facts) (q j : ℕ) :
    0 ≤ V7G_eMax run q j := by
  unfold V7G_eMax
  split_ifs
  · exact mul_nonneg (run.cSharpG_nonneg H) (run.clockQuot_nonneg H _ _)
  · exact (show 0 ≤ TimeRegularity.epsGPrev run.eps by
      unfold TimeRegularity.epsGPrev; exact H.eps_nonneg)
  · exact
      (show 0 ≤ TimeRegularity.epsGOld run.eps by unfold TimeRegularity.epsGOld; exact H.eps_nonneg)
  · exact le_rfl

/-- The profile from stage `q` on. -/
private theorem V7G_eMax_of_le {run : MasterRun} {q j : ℕ} (h : q ≤ j) :
    V7G_eMax run q j = TimeRegularity.cSharpG run.W run.eps * clockQuot run.sig (q - 1) j := by cas

/-- The profile at `q - 1` is `ε_prev`. -/
private theorem V7G_eMax_prev {run : MasterRun} {q : ℕ} (hq : 2 ≤ q) : V7G_eMax run q (q - 1) =
    TimeRegularity.epsGPrev run.eps := by
  unfold V7G_eMax; rw [ite_eq_right (by omega), ite_eq_left (by omega)]

/-- The profile at `q - 2` is `ε_old`. -/
private theorem V7G_eMax_old {run : MasterRun} {q : ℕ} (hq : 2 ≤ q) : V7G_eMax run q (q - 2) =
    TimeRegularity.epsGOld run.eps := by
  unfold V7G_eMax; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

/-- The profile vanishes below `q - 2`. -/
private theorem V7G_eMax_low {run : MasterRun} {q j : ℕ} (h : j + 2 < q) :
    V7G_eMax run q j = 0 := by
  unfold V7G_eMax; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The profile sums to `ε_old` below `q - 1`. -/
private theorem V7G_sum_eMax_low {run : MasterRun} {q : ℕ} (hq : 2 ≤ q) :
    ∑ j ∈ Finset.range (q - 1), V7G_eMax run q j = TimeRegularity.epsGOld run.eps := by
  rw [Finset.sum_eq_single_of_mem (q - 2) (Finset.mem_range.2 (by omega))]
  · exact V7G_eMax_old hq
  · intro j hj hne
    exact V7G_eMax_low (by have := Finset.mem_range.1 hj; omega)

/-- `V7G_eMax` is an admissible profile (`IsGProfile`). -/
private theorem V7G_eMax_profile {run : MasterRun} (H : run.Facts) {q : ℕ} (hq : 2 ≤ q) (l : ℕ) :
    run.IsGProfile q l (V7G_eMax run q) := by
  refine ⟨V7G_eMax_nonneg H q, fun j hqj _ ↦ (V7G_eMax_of_le hqj).le, fun _ ↦ (V7G_eMax_prev hq).le,
    (V7G_sum_eMax_low hq).le, fun h ↦ absurd h (by omega)⟩

/-- Every admissible profile has ladder sums at most those of `V7G_eMax`. -/
private theorem V7G_L_le_L_eMax {run : MasterRun} (H : run.Facts) {q l : ℕ} (hq : 2 ≤ q)
    (hql : q ≤ l) {e : ℕ → ℝ} (he : run.IsGProfile q l e) (k : ℕ) :
    (Ladder.ofFn run.X (fun j ↦ unitU run.sig run.Gam q * e j) l).L k ≤
      (Ladder.ofFn run.X (fun j ↦ unitU run.sig run.Gam q * V7G_eMax run q j) l).L k := by
  obtain ⟨he0, he1, he2, he3, -⟩ := he
  have hU := run.unitU_nonneg H q
  rw [Ladder.L_ofFn, Ladder.L_ofFn, ← Finset.sum_range_add_sum_Ico _ (by omega : q - 1 ≤ l + 1),
    ← Finset.sum_range_add_sum_Ico _ (by omega : q - 1 ≤ l + 1)]
  refine add_le_add ?_ (Finset.sum_le_sum fun j hj ↦ ?_)
  · have hX : ∀ j ∈ Finset.range (q - 1), run.X j ^ k ≤ run.X (q - 2) ^ k := fun j hj ↦
      pow_le_pow_left₀ (H.X_pos j).le (H.X_mono j (q - 2)
        (by have := Finset.mem_range.1 hj; omega)) k
    calc ∑ j ∈ Finset.range (q - 1), unitU run.sig run.Gam q * e j * run.X j ^ k
        ≤ ∑ j ∈ Finset.range (q - 1), unitU run.sig run.Gam q * e j * run.X (q - 2) ^ k :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hX j hj) (mul_nonneg hU (he0 j))
      _ = unitU run.sig run.Gam q * (∑ j ∈ Finset.range (q - 1), e j) * run.X (q - 2) ^ k := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ unitU run.sig run.Gam q * TimeRegularity.epsGOld run.eps * run.X (q - 2) ^ k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he3 hU)
            (pow_nonneg (H.X_pos _).le k)
      _ = ∑ j ∈ Finset.range (q - 1), unitU run.sig run.Gam q * V7G_eMax run q j * run.X j ^ k := by
          rw [Finset.sum_eq_single_of_mem (q - 2) (Finset.mem_range.2 (by omega)), V7G_eMax_old hq]
          intro j hj hne
          rw [V7G_eMax_low (by have := Finset.mem_range.1 hj; omega), mul_zero, zero_mul]
  · have hj' := Finset.mem_Ico.1 hj
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hU)
        (pow_nonneg (H.X_pos j).le k)
    rcases Nat.lt_or_ge j q with hlt | hge
    · have : j = q - 1 := by omega
      subst this
      rw [V7G_eMax_prev hq]; exact he2 hq
    · rw [V7G_eMax_of_le hge]; exact he1 j hge (by omega)

/-- The first stage: a profile exists and the row holds there. -/
private theorem V7G_row_one {run : MasterRun} (H : run.Facts) (D : CSeq) (n : ℕ) {l : ℕ}
    (hl : 1 ≤ l) :
    ∃ e : ℕ → ℝ, (∀ j, 0 ≤ e j) ∧
      (∀ j, 1 ≤ j → j ≤ l → e j ≤ TimeRegularity.cSharpG run.W run.eps * clockQuot
          run.sig (1 - 1) j) ∧
        (2 ≤ 1 → e (1 - 1) ≤ TimeRegularity.epsGPrev run.eps) ∧
        (∑ j ∈ Finset.range (1 - 1), e j ≤ TimeRegularity.epsGOld run.eps) ∧
          (1 = 1 → ∀ j, e j = 0) ∧
            IsLaddered D n (run.tIn l) (run.tB l) (run.G 1)
              ((1 + run.eps) * unitU run.sig run.Gam 1)
              run.X (fun j ↦ unitU run.sig run.Gam 1 * e j) l := by
  have hU := run.unitU_nonneg H 1
  have hC2 : 1 ≤ 1 + run.eps := le_add_of_nonneg_right H.eps_nonneg
  refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, fun j _ _ ↦
      mul_nonneg (run.cSharpG_nonneg H) (run.clockQuot_nonneg H _ _),
    fun h ↦ absurd h (by omega),
      by
        simp [(show 0 ≤ TimeRegularity.epsGOld run.eps by
            unfold TimeRegularity.epsGOld; exact H.eps_nonneg)],
      fun _ _ ↦ rfl, ?_⟩
  have hc := LadderMem.of_eqOn_const D n (run.tIn_lt_tB H hl)
      (unitU run.sig run.Gam 1) (H.G_one l hl)
    (S := (1 + run.eps) * unitU run.sig run.Gam 1) (by cas)
  refine IsLaddered.of_ladderMem (hc.ladder_mono ?_ fun k _ _ ↦ ?_)
  · exact Ladder.WF_ofFn (fun j _ ↦ by rw [mul_zero]) (fun j _ ↦ H.X_pos j)
  · rw [Ladder.L_nil, Ladder.L_ofFn]
    exact Finset.sum_nonneg fun j _ ↦ by rw [mul_zero, zero_mul]

/-- The size `(1 + ε) σ_i²` of the gradient amplitude of layer `i`. -/
def V7G_TA (run : MasterRun) (i : ℕ) : ℝ := (1 + run.eps) * run.sig i ^ 2

/-- The size `(1 + 4ε) C_ϑ cSharpTheta s_{i+1}` of `sin θ_{i,q}`. -/
def V7G_Ts (run : MasterRun) (i : ℕ) : ℝ :=
  (1 + 4 * run.eps) * run.W.Cvth * TimeRegularity.cSharpTheta run.W * run.s (i + 1)

/-- The product weights of the term of layer `i`. -/
def V7G_pT (run : MasterRun) (q i j : ℕ) : ℝ :=
  V7G_Ts run i * run.ampE7A i j + V7G_TA run i * run.ampE7theta i q j

/-- The produced weights of `calG_q`: the base term plus the terms of the earlier layers. -/
def V7G_pG (run : MasterRun) (q j : ℕ) : ℝ :=
  run.P.A0 * run.ampE7theta 0 q j + ∑ i ∈ Finset.Icc 1 (q - 1), V7G_pT run q i j

/-- `V7G_TA ≥ 0`. -/
private theorem V7G_TA_nonneg {run : MasterRun} (H : run.Facts) (i : ℕ) : 0 ≤ V7G_TA run i :=
  mul_nonneg (add_nonneg zero_le_one H.eps_nonneg) (sq_nonneg _)

/-- `V7G_Ts ≥ 0`. -/
private theorem V7G_Ts_nonneg {run : MasterRun} (H : run.Facts) (i : ℕ) : 0 ≤ V7G_Ts run i :=
  mul_nonneg
    (mul_nonneg (mul_nonneg (add_nonneg zero_le_one (mul_nonneg (by norm_num) H.eps_nonneg))
    (run.Cvth_nonneg H)) (run.cSharpTheta_nonneg H)) (H.s_nonneg _)

/-- `A₀ ≥ 0`. -/
private theorem V7G_A0_nonneg {run : MasterRun} (H : run.Facts) : 0 ≤ run.P.A0 := by
  rw [← H.sig0_sq]; exact sq_nonneg _

/-- `V7G_pT ≥ 0`. -/
private theorem V7G_pT_nonneg {run : MasterRun} (H : run.Facts) (q i j : ℕ) :
    0 ≤ V7G_pT run q i j :=
  add_nonneg (mul_nonneg (V7G_Ts_nonneg H i) (run.ampE7A_nonneg H i j))
    (mul_nonneg (V7G_TA_nonneg H i) (run.ampE7theta_nonneg H i q j))

/-- `V7G_pG ≥ 0`. -/
private theorem V7G_pG_nonneg {run : MasterRun} (H : run.Facts) (q j : ℕ) : 0 ≤ V7G_pG run q j :=
  add_nonneg (mul_nonneg (V7G_A0_nonneg H) (run.ampE7theta_nonneg H 0 q j))
    (Finset.sum_nonneg fun i _ ↦ V7G_pT_nonneg H q i j)

/-- The letter gauge is at least `2`. -/
private theorem V7G_two_le_G (run : MasterRun) : 2 ≤ letterGauge run.W run.A run.P :=
  MasterPhi.two_le_gauge ⟨run.nu, run.W, run.A, run.P, run.eps⟩

/-- The letter gauge is nonnegative. -/
private theorem V7G_G_nonneg (run : MasterRun) : 0 ≤ letterGauge run.W run.A run.P :=
  zero_le_two.trans (V7G_two_le_G run)

/-- `C_ϑ ≤` the letter gauge. -/
private theorem V7G_Cvth_le_G (run : MasterRun) : run.W.Cvth ≤ letterGauge run.W run.A run.P := by
  have h := MasterPhi.le_one_add_sq run.W.Cvth; unfold letterGauge;
      unfold TimeRegularity.letterGauge; nlinarith [h]

/-- `cSharpTheta ≤` the letter gauge. -/
private theorem V7G_cT_le_G (run : MasterRun) : TimeRegularity.cSharpTheta run.W ≤
    letterGauge run.W run.A run.P := by
  unfold TimeRegularity.cSharpTheta; exact V7G_Cvth_le_G run

/-- `cSharpA ≤` the letter gauge. -/
private theorem V7G_cA_le_G (run : MasterRun) :
    TimeRegularity.cSharpA run.W ≤ letterGauge run.W run.A run.P := by
  have h : 0 ≤ letterGauge run.W run.A run.P - (2 + run.W.zetaHi ^ 2) := by
    unfold letterGauge; unfold TimeRegularity.letterGauge; ring_nf; positivity
  unfold TimeRegularity.cSharpA; nlinarith [h, sq_nonneg (run.W.zetaHi - 1)]

/-- `ε ≤ 1/4`. -/
private theorem V7G_eps_le_quarter {run : MasterRun} (H : run.Facts) : run.eps ≤ 1 / 4 := by
  have hG := V7G_two_le_G run
  have h8 : (256 : ℝ) ≤ letterGauge run.W run.A run.P ^ 8 := by
    have := pow_le_pow_left₀ zero_le_two hG 8; norm_num at this; exact this
  have he := H.eps_gauge
  have he0 := H.eps_nonneg
  nlinarith

/-- The scales `σ` increase. -/
private theorem V7G_sig_mono {run : MasterRun} (H : run.Facts) : Monotone run.sig :=
  monotone_nat_of_le_succ fun i ↦
    (H.sig_le_eps_sig_succ i).trans (mul_le_of_le_one_left (H.sig_pos _).le H.eps_le_one)

/-- `∑_{1 ≤ i < q} σ_i² ≤ (1 + 2ε) σ_{q-1}²`. -/
private theorem V7G_sum_sig_sq_le {run : MasterRun} (H : run.Facts) (q : ℕ) :
    ∑ i ∈ Finset.Icc 1 (q - 1), run.sig i ^ 2 ≤ (1 + 2 * run.eps) * run.sig (q - 1) ^ 2 := by
  calc ∑ i ∈ Finset.Icc 1 (q - 1), run.sig i ^ 2 ≤ ∑ i ∈ Finset.Icc 1 (q - 1),
        run.sig (q - 1) * run.sig i := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right (V7G_sig_mono H (Finset.mem_Icc.1 hi).2) (H.sig_pos i).le
    _ = run.sig (q - 1) * ∑ i ∈ Finset.Icc 1 (q - 1), run.sig i := by rw [Finset.mul_sum]
    _ ≤ run.sig (q - 1) * ((1 + 2 * run.eps) * run.sig (q - 1)) :=
        mul_le_mul_of_nonneg_left (H.sig_sum_le (q - 1)) (H.sig_pos _).le
    _ = (1 + 2 * run.eps) * run.sig (q - 1) ^ 2 := by ring

/-- `∑_{1 ≤ i < q} s_{i+1} σ_i² ≤ (1 + 3ε) σ_{q-1} Γ_q`. -/
private theorem V7G_sum_s_sig_sq_le {run : MasterRun} (H : run.Facts) {q : ℕ} (hq : 2 ≤ q) :
    ∑ i ∈ Finset.Icc 1 (q - 1), run.s (i + 1) * run.sig i ^ 2 ≤
      (1 + 3 * run.eps) * (run.sig (q - 1) * run.Gam q) := by
  have hsplit : Finset.Icc 1 (q - 1) = insert (q - 1) (Finset.Icc 1 (q - 2)) := by grind
  have hnot : q - 1 ∉ Finset.Icc 1 (q - 2) := by simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert hnot, show q - 1 + 1 = q by omega]
  have h1 : run.s q * run.sig (q - 1) ^ 2 ≤ (1 + 2 * run.eps) * run.Gam q * run.sig (q - 1) := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (H.s_sig_le_Gam q hq) (H.sig_pos _).le
  have h2 := H.s_sig_sq_sum_le_Gam q hq
  nlinarith

/-- `∑_{1 ≤ i < q} s_{i+1} σ_i² σ_{i-1} ≤ (1 + 3ε) σ_{q-1}² Γ_q`. -/
private theorem V7G_sum_s_sig_sq_sig_le {run : MasterRun} (H : run.Facts) {q : ℕ} (hq : 2 ≤ q) :
    ∑ i ∈ Finset.Icc 1 (q - 1), run.s (i + 1) * run.sig i ^ 2 * run.sig (i - 1) ≤
      (1 + 3 * run.eps) * (run.sig (q - 1) ^ 2 * run.Gam q) := by
  calc ∑ i ∈ Finset.Icc 1 (q - 1), run.s (i + 1) * run.sig i ^ 2 * run.sig (i - 1)
      ≤ ∑ i ∈ Finset.Icc 1 (q - 1), run.s (i + 1) * run.sig i ^ 2 * run.sig (q - 1) :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
          (V7G_sig_mono H (by have := (Finset.mem_Icc.1 hi).2; omega))
          (mul_nonneg (H.s_nonneg _) (sq_nonneg _))
    _ = (∑ i ∈ Finset.Icc 1 (q - 1), run.s (i + 1) * run.sig i ^ 2) * run.sig (q - 1) := by
        rw [Finset.sum_mul]
    _ ≤ (1 + 3 * run.eps) * (run.sig (q - 1) * run.Gam q) * run.sig (q - 1) :=
        mul_le_mul_of_nonneg_right (V7G_sum_s_sig_sq_le H hq) (H.sig_pos _).le
    _ = (1 + 3 * run.eps) * (run.sig (q - 1) ^ 2 * run.Gam q) := by ring

/-- From stage `q` on, the E7 weight of `θ_{i,q}` is `cSharpTheta s_q σ_{q-1}/σ_{j-1}`. -/
private theorem V7G_ampE7theta_high (run : MasterRun) {q i j : ℕ} (hq : 2 ≤ q) (hqj : q ≤ j)
    (hiq : i + 1 ≤ q) :
    run.ampE7theta i q j = TimeRegularity.cSharpTheta run.W *
      (run.s q * clockQuot run.sig (q - 1) j) := by
  unfold ampE7theta sHat
  rw [ite_eq_left (by omega), min_eq_right hqj]

/-- For `i < j`, `ampE7A i j ≤ 2 cSharpA σ_i² σ_{i-1}/σ_{j-1}`. -/
private theorem V7G_ampE7A_high_le {run : MasterRun} (H : run.Facts) {i j : ℕ} (hij : i < j) :
    run.ampE7A i j ≤ 2 * (TimeRegularity.cSharpA run.W * run.sig i ^ 2 *
      (run.sig (i - 1) / run.sig (j - 1))) := by
  have hcA : 0 ≤ TimeRegularity.cSharpA run.W := zero_le_one.trans H.one_le_cSharpA
  have hk : 0 ≤ run.sig (i - 1) / run.sig (j - 1) := div_nonneg (H.sig_pos _).le (H.sig_pos _).le
  have hfirst : (if 2 ≤ i then run.Gam i / run.X j * clockQuot run.sig (i - 1) j else 0) ≤
      run.sig (i - 1) / run.sig (j - 1) := by
    split_ifs with h2
    · have hGX : run.Gam i / run.X j ≤ 1 := by
        rw [div_le_one (H.X_pos j)]
        exact ((H.Gam_le_eps_X i h2).trans
            (mul_le_of_le_one_left (H.X_pos i).le H.eps_le_one)).trans
          (H.X_mono i j hij.le)
      unfold clockQuot
      exact (mul_le_of_le_one_left hk hGX)
    · exact hk
  have hsecond : run.sig (i - 1) / run.sig i * clockQuotPlus run.sig i j =
      run.sig (i - 1) / run.sig (j - 1) := by
    unfold clockQuotPlus clockQuot
    rw [ite_eq_right (by omega)]
    field_simp [(H.sig_pos i).ne']
  unfold ampE7A
  rw [ite_eq_left hij.le, hsecond]
  nlinarith [mul_nonneg hcA (sq_nonneg (run.sig i)), hfirst, hk]

/-- `9 G + 12 G³ ≤ G^7` for `G ≥ 2`. -/
private theorem V7G_poly7 {G : ℝ} (hG : 2 ≤ G) : 9 * G + 12 * G ^ 3 ≤ G ^ 7 := by
  have h2 : 4 ≤ G ^ 2 := by nlinarith
  have h4 : 16 ≤ G ^ 4 := by nlinarith
  have h6 : 9 + 12 * G ^ 2 ≤ G ^ 6 := by nlinarith
  have hG0 : 0 ≤ G := by linarith
  calc 9 * G + 12 * G ^ 3 = (9 + 12 * G ^ 2) * G := by ring
    _ ≤ G ^ 6 * G := mul_le_mul_of_nonneg_right h6 hG0
    _ = G ^ 7 := by ring

/-- From stage `q` on, `V7G_pG ≤ G^7 σ_{q-1} Γ_q cSharpG σ_{q-1}/σ_{j-1}`. -/
private theorem V7G_pG_le_target {run : MasterRun} (H : run.Facts) {q j : ℕ} (hq : 2 ≤ q)
    (hqj : q ≤ j) :
    V7G_pG run q j ≤ letterGauge run.W run.A run.P ^ 7 *
      (unitU run.sig run.Gam q *
        (TimeRegularity.cSharpG run.W run.eps * clockQuot run.sig (q - 1) j)) := by
  set G : ℝ := letterGauge run.W run.A run.P
  set kap : ℝ := clockQuot run.sig (q - 1) j with hkap
  set D : ℝ := run.sig (q - 1) * run.Gam q * kap with hD
  have hG2 : 2 ≤ G := V7G_two_le_G run
  have he0 := H.eps_nonneg
  have he1 := H.eps_le_one
  have hcT0 : 0 ≤ TimeRegularity.cSharpTheta run.W := zero_le_one.trans H.one_le_cSharpTheta
  have hcT : TimeRegularity.cSharpTheta run.W ≤ G := V7G_cT_le_G run
  have hcA0 : 0 ≤ TimeRegularity.cSharpA run.W := zero_le_one.trans H.one_le_cSharpA
  have hcA : TimeRegularity.cSharpA run.W ≤ G := V7G_cA_le_G run
  have hCv0 : 0 ≤ run.W.Cvth := zero_le_one.trans H.hW.Cvth_gt.le
  have hCv : run.W.Cvth ≤ G := V7G_Cvth_le_G run
  have hcG1 : 1 ≤ TimeRegularity.cSharpG run.W run.eps := H.one_le_cSharpG
  have hk0 : 0 ≤ kap := div_nonneg (H.sig_pos _).le (H.sig_pos _).le
  have hsq0 : 0 ≤ run.sig (q - 1) := (H.sig_pos _).le
  have hGq0 : 0 ≤ run.Gam q := H.Gam_nonneg q
  have hD0 : 0 ≤ D := mul_nonneg (mul_nonneg hsq0 hGq0) hk0
  have hsq : run.s q ≤ 1 := (H.s_le_eps q hq).trans he1
  have hs0 : 0 ≤ run.s q := H.s_nonneg q
  have hsG : run.s q * run.sig (q - 1) ≤ (1 + 2 * run.eps) * run.Gam q := H.s_sig_le_Gam q hq
  have heq4 : run.eps ≤ 1 / 4 := V7G_eps_le_quarter H
  have h0 : run.P.A0 * run.ampE7theta 0 q j ≤ TimeRegularity.cSharpTheta run.W * D := by
    rw [V7G_ampE7theta_high run hq hqj (by omega)]
    have hA0 : run.P.A0 ≤ run.eps * run.sig (q - 1) * run.Gam q := H.A0_small q hq
    have hx : 0 ≤ TimeRegularity.cSharpTheta run.W * (run.s q * kap) :=
      mul_nonneg hcT0 (mul_nonneg hs0 hk0)
    calc run.P.A0 * (TimeRegularity.cSharpTheta run.W * (run.s q * kap))
        ≤ (run.eps * run.sig (q - 1) * run.Gam q) *
          (TimeRegularity.cSharpTheta run.W * (run.s q * kap)) :=
          mul_le_mul_of_nonneg_right hA0 hx
      _ = (run.eps * run.s q) * (TimeRegularity.cSharpTheta run.W * D) := by rw [hD]; ring
      _ ≤ 1 * (TimeRegularity.cSharpTheta run.W * D) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hcT0 hD0)
          nlinarith
      _ = TimeRegularity.cSharpTheta run.W * D := one_mul _
  have hth : ∑ i ∈ Finset.Icc 1 (q - 1), V7G_TA run i * run.ampE7theta i q j ≤ 8 * G * D := by
    have heq : ∑ i ∈ Finset.Icc 1 (q - 1), V7G_TA run i * run.ampE7theta i q j =
        ((1 + run.eps) * TimeRegularity.cSharpTheta run.W * (run.s q * kap)) * ∑ i ∈ Finset.Icc 1
            (q - 1),
          run.sig i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [V7G_ampE7theta_high run hq hqj (by have := (Finset.mem_Icc.1 hi).2; omega)]
      unfold V7G_TA
      ring
    rw [heq]
    have hS := V7G_sum_sig_sq_le H q
    have hc0 : 0 ≤ (1 + run.eps) * TimeRegularity.cSharpTheta run.W * (run.s q * kap) :=
      mul_nonneg (mul_nonneg (by linarith) hcT0) (mul_nonneg hs0 hk0)
    calc (1 + run.eps) * TimeRegularity.cSharpTheta run.W * (run.s q * kap) * ∑ i ∈
          Finset.Icc 1 (q - 1),
          run.sig i ^ 2
        ≤ (1 + run.eps) * TimeRegularity.cSharpTheta run.W * (run.s q * kap) *
          ((1 + 2 * run.eps) * run.sig (q - 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hS hc0
      _ = (1 + run.eps) * (1 + 2 * run.eps) * TimeRegularity.cSharpTheta run.W *
          (run.s q * run.sig (q - 1)) *
            (run.sig (q - 1) * kap) := by ring
      _ ≤ (1 + run.eps) * (1 + 2 * run.eps) * TimeRegularity.cSharpTheta run.W *
          ((1 + 2 * run.eps) * run.Gam q) *
            (run.sig (q - 1) * kap) := by
          gcongr
      _ = ((1 + run.eps) * (1 + 2 * run.eps) ^ 2) * (TimeRegularity.cSharpTheta run.W * D) := by
        rw [hD]; ring
      _ ≤ 8 * (G * D) := by
          have h8 : (1 + run.eps) * (1 + 2 * run.eps) ^ 2 ≤ 8 := by nlinarith
          exact mul_le_mul h8 (mul_le_mul_of_nonneg_right hcT hD0)
              (mul_nonneg hcT0 hD0) (by norm_num)
      _ = 8 * G * D := by ring
  have hA : ∑ i ∈ Finset.Icc 1 (q - 1), V7G_Ts run i * run.ampE7A i j ≤ 12 * G ^ 3 * D := by
    have hK0 : 0 ≤ (1 + 4 * run.eps) * run.W.Cvth * TimeRegularity.cSharpTheta run.W :=
      mul_nonneg (mul_nonneg (by linarith) hCv0) hcT0
    have hle : ∑ i ∈ Finset.Icc 1 (q - 1), V7G_Ts run i * run.ampE7A i j ≤
        ∑ i ∈ Finset.Icc 1 (q - 1),
          (2 * ((1 + 4 * run.eps) * run.W.Cvth * TimeRegularity.cSharpTheta run.W *
            TimeRegularity.cSharpA run.W) /
          run.sig (j - 1)) * (run.s (i + 1) * run.sig i ^ 2 * run.sig (i - 1)) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hij : i < j := by have := (Finset.mem_Icc.1 hi).2; omega
      have hTs0 : 0 ≤ V7G_Ts run i := mul_nonneg hK0 (H.s_nonneg _)
      calc V7G_Ts run i * run.ampE7A i j
          ≤ V7G_Ts run i *
            (2 * (TimeRegularity.cSharpA run.W * run.sig i ^ 2 *
                (run.sig (i - 1) / run.sig (j - 1)))) :=
            mul_le_mul_of_nonneg_left (V7G_ampE7A_high_le H hij) hTs0
        _ = _ := by unfold V7G_Ts; ring
    refine hle.trans ?_
    rw [← Finset.mul_sum]
    have hS := V7G_sum_s_sig_sq_sig_le H hq
    have hc0 : 0 ≤ 2 * ((1 + 4 * run.eps) * run.W.Cvth * TimeRegularity.cSharpTheta run.W *
        TimeRegularity.cSharpA run.W) / run.sig (j - 1) :=
      div_nonneg (mul_nonneg zero_le_two (mul_nonneg hK0 hcA0)) (H.sig_pos _).le
    calc 2 * ((1 + 4 * run.eps) * run.W.Cvth * TimeRegularity.cSharpTheta run.W *
          TimeRegularity.cSharpA run.W) / run.sig (j - 1) *
          ∑ i ∈ Finset.Icc 1 (q - 1), run.s (i + 1) * run.sig i ^ 2 * run.sig (i - 1)
        ≤ 2 * ((1 + 4 * run.eps) * run.W.Cvth * TimeRegularity.cSharpTheta run.W *
          TimeRegularity.cSharpA run.W) / run.sig (j - 1) *
          ((1 + 3 * run.eps) * (run.sig (q - 1) ^ 2 * run.Gam q)) :=
            mul_le_mul_of_nonneg_left hS hc0
      _ = (2 * (1 + 4 * run.eps) * (1 + 3 * run.eps)) *
          (run.W.Cvth * TimeRegularity.cSharpTheta run.W * TimeRegularity.cSharpA run.W) * D := by
          rw [hD, hkap]; unfold clockQuot; ring
      _ ≤ 12 * G ^ 3 * D := by
          have h12 : 2 * (1 + 4 * run.eps) * (1 + 3 * run.eps) ≤ 12 := by nlinarith
          have hprod : run.W.Cvth * TimeRegularity.cSharpTheta run.W *
              TimeRegularity.cSharpA run.W ≤
              G ^ 3 := by
            calc run.W.Cvth * TimeRegularity.cSharpTheta run.W * TimeRegularity.cSharpA
                  run.W ≤ G * G * G :=
                  mul_le_mul (mul_le_mul hCv hcT hcT0 (hCv0.trans hCv)) hcA hcA0
                    (mul_nonneg (hCv0.trans hCv) (hcT0.trans hcT))
              _ = G ^ 3 := by ring
          have hp0 : 0 ≤ run.W.Cvth * TimeRegularity.cSharpTheta run.W *
              TimeRegularity.cSharpA run.W :=
            mul_nonneg (mul_nonneg hCv0 hcT0) hcA0
          exact mul_le_mul_of_nonneg_right (mul_le_mul h12 hprod hp0 (by norm_num)) hD0
  have hsum : ∑ i ∈ Finset.Icc 1 (q - 1), V7G_pT run q i j =
      ∑ i ∈ Finset.Icc 1 (q - 1), V7G_Ts run i * run.ampE7A i j +
        ∑ i ∈ Finset.Icc 1 (q - 1), V7G_TA run i * run.ampE7theta i q j := by
    unfold V7G_pT; rw [Finset.sum_add_distrib]
  have htarget : D ≤ unitU run.sig run.Gam q *
      (TimeRegularity.cSharpG run.W run.eps * clockQuot run.sig (q - 1) j) := by
    rw [hD, hkap]; unfold unitU
    have : run.sig (q - 1) * run.Gam q * clockQuot run.sig (q - 1) j * 1 ≤
        run.sig (q - 1) * run.Gam q * clockQuot run.sig (q - 1) j *
          TimeRegularity.cSharpG run.W run.eps :=
      mul_le_mul_of_nonneg_left hcG1 (by rw [← hkap]; exact mul_nonneg (mul_nonneg hsq0 hGq0) hk0)
    linarith
  have hG7 : 0 ≤ G ^ 7 := by positivity
  rw [V7G_pG, hsum]
  calc run.P.A0 * run.ampE7theta 0 q j + (∑ i ∈ Finset.Icc 1 (q - 1),
      V7G_Ts run i * run.ampE7A i j +
        ∑ i ∈ Finset.Icc 1 (q - 1), V7G_TA run i * run.ampE7theta i q j)
      ≤ TimeRegularity.cSharpTheta run.W * D + (12 * G ^ 3 * D + 8 * G * D) :=
        add_le_add h0 (add_le_add hA hth)
    _ ≤ G * D + (12 * G ^ 3 * D + 8 * G * D) := by gcongr
    _ = (9 * G + 12 * G ^ 3) * D := by ring
    _ ≤ G ^ 7 * D := mul_le_mul_of_nonneg_right (V7G_poly7 hG2) hD0
    _ ≤ G ^ 7 * (unitU run.sig run.Gam q *
        (TimeRegularity.cSharpG run.W run.eps * clockQuot run.sig (q - 1) j)) :=
        mul_le_mul_of_nonneg_left htarget hG7

/-- Pointwise bound on the E7A weights of a layer `i ≥ 1`. -/
private theorem V7G_ampE7A_le_pt {run : MasterRun} (H : run.Facts) {i : ℕ} (hi : 1 ≤ i) (j : ℕ) :
    run.ampE7A i j ≤ 2 * run.eps * (TimeRegularity.cSharpA run.W * run.sig i ^ 2) *
      ((if j = i then 1 else 0) + (if i + 1 ≤ j then clockQuot run.sig i j else 0)) := by
  have hcA : 0 ≤ TimeRegularity.cSharpA run.W := zero_le_one.trans H.one_le_cSharpA
  have he0 := H.eps_nonneg
  have he1 := H.eps_le_one
  have hc0 : 0 ≤ TimeRegularity.cSharpA run.W * run.sig i ^ 2 := mul_nonneg hcA (sq_nonneg _)
  have hk0 : ∀ j, 0 ≤ clockQuot run.sig i j := fun j ↦ div_nonneg (H.sig_pos _).le (H.sig_pos _).le
  have hratio : run.sig (i - 1) / run.sig i ≤ run.eps := by
    rw [div_le_iff₀ (H.sig_pos i)]
    have := H.sig_le_eps_sig_succ (i - 1)
    rwa [Nat.sub_add_cancel hi] at this
  unfold ampE7A
  by_cases hij : i ≤ j
  · rw [ite_eq_left hij]
    by_cases hji : j = i
    · subst hji
      rw [ite_eq_left rfl, ite_eq_right (by omega : ¬ j + 1 ≤ j)]
      have h1 : (if 2 ≤ j then run.Gam j / run.X j * clockQuot run.sig (j - 1) j else 0) ≤
          run.eps := by
        split_ifs with h2
        · have hcq : clockQuot run.sig (j - 1) j = 1 := div_self (H.sig_pos _).ne'
          rw [hcq, mul_one, div_le_iff₀ (H.X_pos j)]
          exact H.Gam_le_eps_X j h2
        · exact he0
      have h2 : run.sig (j - 1) / run.sig j * clockQuotPlus run.sig j j ≤ run.eps := by
        unfold clockQuotPlus; rw [ite_eq_left rfl, mul_one]; exact hratio
      calc TimeRegularity.cSharpA run.W * run.sig j ^ 2 *
            ((if 2 ≤ j then run.Gam j / run.X j * clockQuot run.sig (j - 1) j else 0) +
              run.sig (j - 1) / run.sig j * clockQuotPlus run.sig j j)
          ≤ TimeRegularity.cSharpA run.W * run.sig j ^ 2 * (run.eps + run.eps) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) hc0
        _ = 2 * run.eps * (TimeRegularity.cSharpA run.W * run.sig j ^ 2) * (1 + 0) := by ring
    · have hlt : i < j := lt_of_le_of_ne hij (Ne.symm hji)
      rw [ite_eq_right hji, ite_eq_left (by omega : i + 1 ≤ j)]
      have h1 : (if 2 ≤ i then run.Gam i / run.X j * clockQuot run.sig (i - 1) j else 0) ≤
          run.eps * clockQuot run.sig i j := by
        split_ifs with h2
        · have hGX : run.Gam i / run.X j ≤ 1 := by
            rw [div_le_one (H.X_pos j)]
            exact ((H.Gam_le_eps_X i h2).trans (mul_le_of_le_one_left (H.X_pos i).le he1)).trans
              (H.X_mono i j hlt.le)
          have hcq : clockQuot run.sig (i - 1) j =
              run.sig (i - 1) / run.sig i * clockQuot run.sig i j := by
            unfold clockQuot; field_simp [(H.sig_pos i).ne']
          rw [hcq]
          calc run.Gam i / run.X j * (run.sig (i - 1) / run.sig i * clockQuot run.sig i j)
              ≤ 1 * (run.eps * clockQuot run.sig i j) :=
                mul_le_mul hGX (mul_le_mul_of_nonneg_right hratio (hk0 j))
                  (mul_nonneg (div_nonneg (H.sig_pos _).le (H.sig_pos _).le) (hk0 j)) zero_le_one
            _ = run.eps * clockQuot run.sig i j := one_mul _
        · exact mul_nonneg he0 (hk0 j)
      have h2 : run.sig (i - 1) / run.sig i * clockQuotPlus run.sig i j ≤
          run.eps * clockQuot run.sig i j := by
        unfold clockQuotPlus; rw [ite_eq_right hji]
        exact mul_le_mul_of_nonneg_right hratio (hk0 j)
      calc TimeRegularity.cSharpA run.W * run.sig i ^ 2 *
            ((if 2 ≤ i then run.Gam i / run.X j * clockQuot run.sig (i - 1) j else 0) +
              run.sig (i - 1) / run.sig i * clockQuotPlus run.sig i j)
          ≤ TimeRegularity.cSharpA run.W * run.sig i ^ 2 *
            (run.eps * clockQuot run.sig i j + run.eps * clockQuot run.sig i j) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) hc0
        _ = 2 * run.eps * (TimeRegularity.cSharpA run.W * run.sig i ^ 2) *
            (0 + clockQuot run.sig i j) := by ring
  · rw [ite_eq_right hij, ite_eq_right (by omega : ¬ j = i), ite_eq_right (by omega : ¬ i + 1 ≤ j)]
    simp

/-- The E7A weights of layer `i` sum to at most `6 ε cSharpA σ_i²`. -/
private theorem V7G_sum_ampE7A_le {run : MasterRun} (H : run.Facts) {i : ℕ} (hi : 1 ≤ i) (l : ℕ) :
    ∑ j ∈ Finset.range (l + 1), run.ampE7A i j ≤
      6 * run.eps * (TimeRegularity.cSharpA run.W * run.sig i ^ 2) := by
  have hcA : 0 ≤ TimeRegularity.cSharpA run.W := zero_le_one.trans H.one_le_cSharpA
  have hc0 : 0 ≤ 2 * run.eps * (TimeRegularity.cSharpA run.W * run.sig i ^ 2) :=
    mul_nonneg (mul_nonneg zero_le_two H.eps_nonneg) (mul_nonneg hcA (sq_nonneg _))
  have hind : ∑ j ∈ Finset.range (l + 1), (if j = i then (1 : ℝ) else 0) ≤ 1 := by
    rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
  have hk := H.kap_sum_le i l
  calc ∑ j ∈ Finset.range (l + 1), run.ampE7A i j
      ≤ ∑ j ∈ Finset.range (l + 1), 2 * run.eps * (TimeRegularity.cSharpA run.W * run.sig i ^ 2) *
          ((if j = i then 1 else 0) + (if i + 1 ≤ j then clockQuot run.sig i j else 0)) :=
        Finset.sum_le_sum fun j _ ↦ V7G_ampE7A_le_pt H hi j
    _ = 2 * run.eps * (TimeRegularity.cSharpA run.W * run.sig i ^ 2) *
          (∑ j ∈ Finset.range (l + 1), (if j = i then (1 : ℝ) else 0) +
            ∑ j ∈ Finset.range (l + 1), (if i + 1 ≤ j then clockQuot run.sig i j else 0)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 2 * run.eps * (TimeRegularity.cSharpA run.W * run.sig i ^ 2) * (1 + (1 + 2 * run.eps)) :=
        mul_le_mul_of_nonneg_left (add_le_add hind hk) hc0
    _ ≤ 2 * run.eps * (TimeRegularity.cSharpA run.W * run.sig i ^ 2) * 3 := by
        refine mul_le_mul_of_nonneg_left ?_ hc0; linarith [V7G_eps_le_quarter H]
    _ = 6 * run.eps * (TimeRegularity.cSharpA run.W * run.sig i ^ 2) := by ring

/-- The E7 weights of `θ_{i,q}` sum to at most `cSharpTheta (1 + 4ε) s_{max(i,1)+1}`. -/
private theorem V7G_sum_ampE7theta_le {run : MasterRun} (H : run.Facts) {i q : ℕ} (hq : 2 ≤ q)
    (hiq : i < q) (l : ℕ) :
    ∑ j ∈ Finset.range (l + 1), run.ampE7theta i q j ≤
      TimeRegularity.cSharpTheta run.W * ((1 + 4 * run.eps) * run.s (max i 1 + 1)) := by
  have hcT0 : 0 ≤ TimeRegularity.cSharpTheta run.W := zero_le_one.trans H.one_le_cSharpTheta
  have h : ∀ j, run.ampE7theta i q j =
      TimeRegularity.cSharpTheta run.W *
          (if max i 1 + 1 ≤ j then sHat run.s run.sig q j else 0) := by
    intro j
    unfold ampE7theta
    rw [show max (i + 1) 2 = max i 1 + 1 by omega]
    split_ifs <;> simp
  simp_rw [h, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (H.sHat_sum_le (max i 1) q l (by omega)) hcT0

/-- `16 G ≤ G^5` for `G ≥ 2`. -/
private theorem V7G_poly5 {G : ℝ} (hG : 2 ≤ G) : 16 * G ≤ G ^ 5 := by
  have h2 : 4 ≤ G ^ 2 := by nlinarith
  have h4 : 16 ≤ G ^ 4 := by nlinarith
  have hG0 : 0 ≤ G := by linarith
  calc 16 * G ≤ G ^ 4 * G := mul_le_mul_of_nonneg_right h4 hG0
    _ = G ^ 5 := by ring

/-- The produced weights sum to at most `G^5 σ_{q-1} Γ_q`. -/
private theorem V7G_sum_pG_le {run : MasterRun} (H : run.Facts) {q l : ℕ} (hq : 2 ≤ q) :
    ∑ j ∈ Finset.range (l + 1), V7G_pG run q j ≤
      letterGauge run.W run.A run.P ^ 5 * unitU run.sig run.Gam q := by
  set G : ℝ := letterGauge run.W run.A run.P
  set U : ℝ := run.sig (q - 1) * run.Gam q with hU
  have hG2 : 2 ≤ G := V7G_two_le_G run
  have he0 := H.eps_nonneg
  have he1 := H.eps_le_one
  have heg : run.eps * G ^ 8 ≤ 1 := H.eps_gauge
  have hcT0 : 0 ≤ TimeRegularity.cSharpTheta run.W := zero_le_one.trans H.one_le_cSharpTheta
  have hcT : TimeRegularity.cSharpTheta run.W ≤ G := V7G_cT_le_G run
  have hcA0 : 0 ≤ TimeRegularity.cSharpA run.W := zero_le_one.trans H.one_le_cSharpA
  have hcA : TimeRegularity.cSharpA run.W ≤ G := V7G_cA_le_G run
  have hCv0 : 0 ≤ run.W.Cvth := zero_le_one.trans H.hW.Cvth_gt.le
  have hCv : run.W.Cvth ≤ G := V7G_Cvth_le_G run
  have hsq0 : 0 ≤ run.sig (q - 1) := (H.sig_pos _).le
  have hGq0 : 0 ≤ run.Gam q := H.Gam_nonneg q
  have hU0 : 0 ≤ U := mul_nonneg hsq0 hGq0
  have hs2 : run.s 2 ≤ 1 := (H.s_le_eps 2 le_rfl).trans he1
  have hSS := V7G_sum_s_sig_sq_le H hq
  have hswap : ∑ j ∈ Finset.range (l + 1), V7G_pG run q j =
      run.P.A0 * ∑ j ∈ Finset.range (l + 1), run.ampE7theta 0 q j +
        ∑ i ∈ Finset.Icc 1 (q - 1), (V7G_Ts run i * ∑ j ∈ Finset.range (l + 1), run.ampE7A i j +
          V7G_TA run i * ∑ j ∈ Finset.range (l + 1), run.ampE7theta i q j) := by
    unfold V7G_pG V7G_pT
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hswap]
  have h0 : run.P.A0 * ∑ j ∈ Finset.range (l + 1), run.ampE7theta 0 q j ≤ 2 * G * U := by
    have hs := V7G_sum_ampE7theta_le H hq (by omega : 0 < q) l
    rw [show max 0 1 + 1 = 2 by norm_num] at hs
    have hA0 : run.P.A0 ≤ run.eps * run.sig (q - 1) * run.Gam q := H.A0_small q hq
    have hx : 0 ≤ ∑ j ∈ Finset.range (l + 1), run.ampE7theta 0 q j :=
      Finset.sum_nonneg fun j _ ↦ run.ampE7theta_nonneg H 0 q j
    calc run.P.A0 * ∑ j ∈ Finset.range (l + 1), run.ampE7theta 0 q j
        ≤ (run.eps * run.sig (q - 1) * run.Gam q) *
          (TimeRegularity.cSharpTheta run.W * ((1 + 4 * run.eps) * run.s 2)) :=
          mul_le_mul hA0 hs hx (mul_nonneg (mul_nonneg he0 hsq0) hGq0)
      _ = (run.eps * (1 + 4 * run.eps) * run.s 2) * TimeRegularity.cSharpTheta run.W * U := by
        rw [hU]; ring
      _ ≤ 2 * G * U := by
          have h : run.eps * (1 + 4 * run.eps) * run.s 2 ≤ 2 := by
            have h01 : 0 ≤ run.eps * (1 + 4 * run.eps) := mul_nonneg he0 (by linarith)
            have heq4 : run.eps ≤ 1 / 4 := V7G_eps_le_quarter H
            calc run.eps * (1 + 4 * run.eps) * run.s 2 ≤ run.eps * (1 + 4 * run.eps) * 1 :=
                  mul_le_mul_of_nonneg_left hs2 h01
              _ ≤ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul h hcT hcT0 zero_le_two) hU0
  have hP : ∑ i ∈ Finset.Icc 1 (q - 1), (V7G_Ts run i * ∑ j ∈ Finset.range (l + 1), run.ampE7A i j +
      V7G_TA run i * ∑ j ∈ Finset.range (l + 1), run.ampE7theta i q j) ≤ (2 + 12 * G) * U := by
    have hK0 : 0 ≤ (1 + 4 * run.eps) * run.W.Cvth * TimeRegularity.cSharpTheta run.W :=
      mul_nonneg (mul_nonneg (by linarith) hCv0) hcT0
    have heq4 : run.eps ≤ 1 / 4 := V7G_eps_le_quarter H
    have hle : ∑ i ∈ Finset.Icc 1 (q - 1),
        (V7G_Ts run i * ∑ j ∈ Finset.range (l + 1), run.ampE7A i j +
        V7G_TA run i * ∑ j ∈ Finset.range (l + 1), run.ampE7theta i q j) ≤
        ∑ i ∈ Finset.Icc 1 (q - 1),
          (6 * run.eps * ((1 + 4 * run.eps) * run.W.Cvth * TimeRegularity.cSharpTheta run.W *
            TimeRegularity.cSharpA run.W) +
          (1 + run.eps) * (1 + 4 * run.eps) * TimeRegularity.cSharpTheta run.W) * (run.s (i + 1) *
            run.sig i ^ 2) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.1 hi).1
      have hiq : i < q := by have := (Finset.mem_Icc.1 hi).2; omega
      have hTs0 : 0 ≤ V7G_Ts run i := mul_nonneg hK0 (H.s_nonneg _)
      have hTA0 : 0 ≤ V7G_TA run i := mul_nonneg (by linarith) (sq_nonneg _)
      have ha := V7G_sum_ampE7A_le H hi1 l
      have hb := V7G_sum_ampE7theta_le H hq hiq l
      rw [max_eq_left hi1] at hb
      calc V7G_Ts run i * ∑ j ∈ Finset.range (l + 1), run.ampE7A i j +
            V7G_TA run i * ∑ j ∈ Finset.range (l + 1), run.ampE7theta i q j
          ≤ V7G_Ts run i * (6 * run.eps * (TimeRegularity.cSharpA run.W * run.sig i ^ 2)) +
            V7G_TA run i *
                (TimeRegularity.cSharpTheta run.W * ((1 + 4 * run.eps) * run.s (i + 1))) :=
            add_le_add (mul_le_mul_of_nonneg_left ha hTs0) (mul_le_mul_of_nonneg_left hb hTA0)
        _ = _ := by unfold V7G_Ts V7G_TA; ring
    refine hle.trans ?_
    rw [← Finset.mul_sum]
    have hc0 : 0 ≤ 6 * run.eps *
        ((1 + 4 * run.eps) * run.W.Cvth * TimeRegularity.cSharpTheta run.W *
        TimeRegularity.cSharpA run.W) +
        (1 + run.eps) * (1 + 4 * run.eps) * TimeRegularity.cSharpTheta run.W :=
      add_nonneg (mul_nonneg (mul_nonneg (by norm_num) he0) (mul_nonneg hK0 hcA0))
        (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hcT0)
    calc (6 * run.eps * ((1 + 4 * run.eps) * run.W.Cvth * TimeRegularity.cSharpTheta run.W *
        TimeRegularity.cSharpA run.W) +
          (1 + run.eps) * (1 + 4 * run.eps) * TimeRegularity.cSharpTheta
            run.W) * ∑ i ∈ Finset.Icc 1 (q - 1), run.s (i + 1) * run.sig i ^ 2
        ≤ (6 * run.eps * ((1 + 4 * run.eps) * run.W.Cvth * TimeRegularity.cSharpTheta run.W *
          TimeRegularity.cSharpA run.W) +
          (1 + run.eps) * (1 + 4 * run.eps) * TimeRegularity.cSharpTheta run.W) *
            ((1 + 3 * run.eps) * U) := by
          rw [hU]; exact mul_le_mul_of_nonneg_left hSS hc0
      _ = (6 * (1 + 4 * run.eps) * (1 + 3 * run.eps)) *
          (run.eps *
              (run.W.Cvth * TimeRegularity.cSharpTheta run.W * TimeRegularity.cSharpA run.W)) * U +
            ((1 + run.eps) * (1 + 4 * run.eps) * (1 + 3 * run.eps)) * TimeRegularity.cSharpTheta
              run.W * U := by ring
      _ ≤ 36 * (run.eps * G ^ 3) * U + 12 * G * U := by
          have hprod : run.W.Cvth * TimeRegularity.cSharpTheta run.W *
              TimeRegularity.cSharpA run.W ≤
              G ^ 3 := by
            calc run.W.Cvth * TimeRegularity.cSharpTheta run.W * TimeRegularity.cSharpA
                  run.W ≤ G * G * G :=
                  mul_le_mul (mul_le_mul hCv hcT hcT0 (hCv0.trans hCv)) hcA hcA0
                    (mul_nonneg (hCv0.trans hCv) (hcT0.trans hcT))
              _ = G ^ 3 := by ring
          have hp0 : 0 ≤ run.W.Cvth * TimeRegularity.cSharpTheta run.W *
              TimeRegularity.cSharpA run.W :=
            mul_nonneg (mul_nonneg hCv0 hcT0) hcA0
          have h36 : 6 * (1 + 4 * run.eps) * (1 + 3 * run.eps) ≤ 36 := by nlinarith
          have h12 : (1 + run.eps) * (1 + 4 * run.eps) * (1 + 3 * run.eps) ≤ 12 := by nlinarith
          have hA' : 6 * (1 + 4 * run.eps) * (1 + 3 * run.eps) *
              (run.eps *
                  (run.W.Cvth * TimeRegularity.cSharpTheta run.W * TimeRegularity.cSharpA run.W))
              ≤ 36 * (run.eps * G ^ 3) :=
            mul_le_mul h36 (mul_le_mul_of_nonneg_left hprod he0) (mul_nonneg he0 hp0) (by norm_num)
          have hB' : (1 + run.eps) * (1 + 4 * run.eps) * (1 + 3 * run.eps) *
              TimeRegularity.cSharpTheta
              run.W ≤ 12 * G :=
            mul_le_mul h12 hcT hcT0 (by norm_num)
          exact add_le_add (mul_le_mul_of_nonneg_right hA' hU0) (mul_le_mul_of_nonneg_right hB' hU0)
      _ ≤ 2 * U + 12 * G * U := by
          have hG5 : (32 : ℝ) ≤ G ^ 5 := by
            have := pow_le_pow_left₀ zero_le_two hG2 5; norm_num at this; exact this
          have hG3 : 0 ≤ G ^ 3 := pow_nonneg (V7G_G_nonneg run) 3
          have hsmall : 36 * (run.eps * G ^ 3) ≤ 2 := by
            have h : run.eps * G ^ 3 * 32 ≤ run.eps * G ^ 3 * G ^ 5 :=
              mul_le_mul_of_nonneg_left hG5 (mul_nonneg he0 hG3)
            nlinarith
          nlinarith
      _ = (2 + 12 * G) * U := by ring
  have htot : 2 * G * U + (2 + 12 * G) * U ≤ G ^ 5 * U := by
    have h : 2 * G + (2 + 12 * G) ≤ 16 * G := by linarith
    calc 2 * G * U + (2 + 12 * G) * U = (2 * G + (2 + 12 * G)) * U := by ring
      _ ≤ 16 * G * U := mul_le_mul_of_nonneg_right h hU0
      _ ≤ G ^ 5 * U := mul_le_mul_of_nonneg_right (V7G_poly5 hG2) hU0
  unfold unitU
  rw [← hU]
  exact (add_le_add h0 hP).trans htot

/-- `c G ε ≤ 1` for `c ≤ 128`. -/
private theorem V7G_const_gauge_eps_le_one {run : MasterRun} (H : run.Facts) {c : ℝ}
    (hc : c ≤ 128) :
    c * letterGauge run.W run.A run.P * run.eps ≤ 1 := by
  have hG := V7G_two_le_G run
  have hG0 : 0 ≤ letterGauge run.W run.A run.P := by linarith
  have h7 : (2 : ℝ) ^ 7 ≤ letterGauge run.W run.A run.P ^ 7 := pow_le_pow_left₀ zero_le_two hG 7
  have he := H.eps_nonneg
  calc c * letterGauge run.W run.A run.P * run.eps
      ≤ 2 ^ 7 * letterGauge run.W run.A run.P * run.eps := by
        apply mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hc.trans (by norm_num)) hG0) he
    _ ≤ letterGauge run.W run.A run.P ^ 7 * letterGauge run.W run.A run.P * run.eps :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h7 hG0) he
    _ = run.eps * letterGauge run.W run.A run.P ^ 8 := by ring
    _ ≤ 1 := H.eps_gauge

/-- The laddered size of `A_i` is at most `V7G_TA`. -/
private theorem V7G_hatS_A_le {run : MasterRun} (H : run.Facts) {i : ℕ} (hi : 1 ≤ i) (l : ℕ) :
    hatS ((1 + run.eps) * run.sig i ^ 2) (Ladder.ofFn run.X (run.ampE7A i) l) ≤ V7G_TA run i := by
  have he := H.eps_nonneg
  have hσ2 : 0 ≤ run.sig i ^ 2 := sq_nonneg _
  have hcA : 0 ≤ TimeRegularity.cSharpA run.W := (run.cSharpA_nonneg H)
  refine hatS_le le_rfl ?_
  rw [Ladder.ampSum_ofFn]
  set S1 := ∑ j ∈ Finset.range (l + 1),
    (if i ≤
      j then
      (if 2 ≤ i then run.Gam i / run.X j * clockQuot run.sig (i - 1) j else 0) else 0) with hS1
  set S2 := ∑ j ∈ Finset.range (l + 1), (if i ≤ j then clockQuotPlus run.sig i j else 0) with hS2
  have hsum : ∑ j ∈ Finset.range (l + 1), run.ampE7A i j =
      TimeRegularity.cSharpA run.W * run.sig i ^ 2 * (S1 + run.sig (i - 1) / run.sig i * S2) := by
    rw [hS1, hS2, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    unfold ampE7A
    split_ifs <;> ring
  have hS1le : S1 ≤ run.eps * (1 + 2 * run.eps) := by
    rw [hS1]
    rcases Nat.lt_or_ge i 2 with hi1 | hi2
    · rw [Finset.sum_eq_zero fun j _ ↦ by rw [ite_eq_right (by omega : ¬ 2 ≤ i)]; split_ifs <;> rfl]
      exact mul_nonneg he (by linarith)
    · have hk := H.kap_sum_le (i - 1) l
      rw [Nat.sub_add_cancel hi] at hk
      calc ∑ j ∈ Finset.range (l + 1),
            (if i ≤
              j then
              (if 2 ≤ i then run.Gam i / run.X j * clockQuot run.sig (i - 1) j else 0) else 0)
          ≤ ∑ j ∈ Finset.range (l + 1),
            run.eps * (if i ≤ j then clockQuot run.sig (i - 1) j else 0) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            by_cases hij : i ≤ j
            · rw [ite_eq_left hij, ite_eq_left hi2, ite_eq_left hij]
              have hGX : run.Gam i / run.X j ≤ run.eps := by
                rw [div_le_iff₀ (H.X_pos j)]
                exact (H.Gam_le_eps_X i hi2).trans (mul_le_mul_of_nonneg_left (H.X_mono i j hij) he)
              exact mul_le_mul_of_nonneg_right hGX (run.clockQuot_nonneg H _ _)
            · rw [ite_eq_right hij, ite_eq_right hij, mul_zero]
        _ = run.eps * ∑ j ∈ Finset.range (l + 1),
            (if i ≤ j then clockQuot run.sig (i - 1) j else 0) := by
            rw [Finset.mul_sum]
        _ ≤ run.eps * (1 + 2 * run.eps) := mul_le_mul_of_nonneg_left hk he
  have hS2le : S2 ≤ 2 + 2 * run.eps := by
    rw [hS2]; exact AffineCore.GradientAmplitudeRowStatement.v7a_clockQuotPlus_sum_le H i l
  have hS20 : 0 ≤ S2 := by
    rw [hS2]; exact Finset.sum_nonneg fun j _ ↦ by
      unfold clockQuotPlus; split_ifs
      · exact zero_le_one
      · exact run.clockQuot_nonneg H _ _
      · exact le_rfl
  have hratio : run.sig (i - 1) / run.sig i ≤ run.eps := by
    rw [div_le_iff₀ (H.sig_pos i)]
    have := H.sig_le_eps_sig_succ (i - 1)
    rwa [Nat.sub_add_cancel hi] at this
  have hbr : S1 + run.sig (i - 1) / run.sig i * S2 ≤ run.eps * (3 + 4 * run.eps) := by nlinarith
  have hsmall : TimeRegularity.cSharpA run.W * (run.eps * (3 + 4 * run.eps)) ≤ 1 := by
    have h5 : TimeRegularity.cSharpA run.W * (run.eps * (3 + 4 * run.eps)) ≤
        7 * letterGauge run.W run.A run.P * run.eps := by
      have h35 : 3 + 4 * run.eps ≤ 7 := by linarith [H.eps_le_one]
      have := V7G_cA_le_G run
      nlinarith [mul_nonneg hcA he]
    exact h5.trans (V7G_const_gauge_eps_le_one H (by norm_num))
  rw [hsum]
  unfold V7G_TA
  calc TimeRegularity.cSharpA run.W * run.sig i ^ 2 * (S1 + run.sig (i - 1) / run.sig i * S2)
      = run.sig i ^ 2 *
          (TimeRegularity.cSharpA run.W * (S1 + run.sig (i - 1) / run.sig i * S2)) := by
        ring
    _ ≤ run.sig i ^ 2 * (TimeRegularity.cSharpA run.W * (run.eps * (3 + 4 * run.eps))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbr hcA) hσ2
    _ ≤ run.sig i ^ 2 * 1 := mul_le_mul_of_nonneg_left hsmall hσ2
    _ ≤ (1 + run.eps) * run.sig i ^ 2 := by nlinarith

/-- The laddered size of `θ_{i,q}` is at most `V7G_Ts`. -/
private theorem V7G_hatS_theta_le {run : MasterRun} (H : run.Facts) {i q : ℕ} (hi : 1 ≤ i)
    (hiq : i < q) (l : ℕ) :
    hatS ((1 + run.eps) * run.W.Cvth * run.s (i + 1)) (Ladder.ofFn run.X (run.ampE7theta i q) l) ≤
      V7G_Ts run i := by
  have he := H.eps_nonneg
  have hs := H.s_nonneg (i + 1)
  have hcv : 1 ≤ run.W.Cvth := H.hW.Cvth_gt.le
  have hct : 1 ≤ TimeRegularity.cSharpTheta run.W := H.one_le_cSharpTheta
  have hbase : 0 ≤ (1 + 4 * run.eps) * run.s (i + 1) := mul_nonneg (by linarith) hs
  unfold V7G_Ts
  refine hatS_le ?_ ?_
  · have h1 : (1 + run.eps) * run.W.Cvth * run.s (i + 1) ≤
        (1 + 4 * run.eps) * run.W.Cvth * run.s (i + 1) := by
      have : 0 ≤ run.W.Cvth * run.s (i + 1) := mul_nonneg (by linarith) hs
      nlinarith
    have h2 := mul_le_mul_of_nonneg_left hct (mul_nonneg hbase (by linarith : (0 : ℝ) ≤ run.W.Cvth))
    nlinarith
  · rw [Ladder.ampSum_ofFn]
    calc ∑ j ∈ Finset.range (l + 1), run.ampE7theta i q j
        ≤ TimeRegularity.cSharpTheta run.W * ((1 + 4 * run.eps) * run.s (i + 1)) :=
          run.sum_ampE7theta_le H (l := l) hi hiq
      _ = 1 * TimeRegularity.cSharpTheta run.W * ((1 + 4 * run.eps) * run.s (i + 1)) := by ring
      _ ≤ run.W.Cvth * TimeRegularity.cSharpTheta run.W * ((1 + 4 * run.eps) * run.s (i + 1)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcv (by linarith)) hbase
      _ = (1 + 4 * run.eps) * run.W.Cvth * TimeRegularity.cSharpTheta run.W * run.s
          (i + 1) := by ring

/-- Twice the weight sum of `θ_{i,q}` is at most `1`, so `sin` applies. -/
private theorem V7G_two_mul_ampSum_theta_le_one {run : MasterRun} (H : run.Facts) {i q : ℕ}
    (hq : 2 ≤ q) (hiq : i < q) (l : ℕ) :
    2 * (Ladder.ofFn run.X (run.ampE7theta i q) l).ampSum ≤ 1 := by
  have he := H.eps_nonneg
  have hct0 : 0 ≤ TimeRegularity.cSharpTheta run.W := (run.cSharpTheta_nonneg H)
  rw [Ladder.ampSum_ofFn]
  have hsum : ∑ j ∈ Finset.range (l + 1), run.ampE7theta i q j ≤
      TimeRegularity.cSharpTheta run.W * ((1 + 4 * run.eps) * run.s (max i 1 + 1)) := by
    have h : ∀ j, run.ampE7theta i q j =
        TimeRegularity.cSharpTheta run.W *
            (if max i 1 + 1 ≤ j then sHat run.s run.sig q j else 0) := by
      intro j
      unfold ampE7theta
      rw [show max (i + 1) 2 = max i 1 + 1 by omega]
      split_ifs <;> simp
    simp_rw [h, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (H.sHat_sum_le (max i 1) q l (by omega)) hct0
  have hs : run.s (max i 1 + 1) ≤ run.eps := H.s_le_eps _ (by omega)
  have hx : ∑ j ∈ Finset.range (l + 1), run.ampE7theta i q j ≤
      5 * letterGauge run.W run.A run.P * run.eps := by
    have hG := V7G_cT_le_G run
    have h1e : 1 + 4 * run.eps ≤ 5 := by linarith [H.eps_le_one]
    calc ∑ j ∈ Finset.range (l + 1), run.ampE7theta i q j ≤
          TimeRegularity.cSharpTheta run.W * ((1 + 4 * run.eps) * run.s (max i 1 + 1)) := hsum
      _ ≤ letterGauge run.W run.A run.P * (5 * run.eps) :=
          mul_le_mul hG (mul_le_mul h1e hs (H.s_nonneg _) (by norm_num))
            (mul_nonneg (by linarith) (H.s_nonneg _))
            (by linarith [V7G_two_le_G run])
      _ = 5 * letterGauge run.W run.A run.P * run.eps := by ring
  have := V7G_const_gauge_eps_le_one H (c := 10) (by norm_num)
  linarith

/-- `ρ = G^8`. -/
private theorem V7G_rho_eq (run : MasterRun) :
    MasterPhi.rho run.phiEnv = letterGauge run.W run.A run.P ^ 8 := rfl

/-- `G^5 + G^7 ≤ G^8`. -/
private theorem V7G_pow_add_pow_le (run : MasterRun) :
    letterGauge run.W run.A run.P ^ 5 + letterGauge run.W run.A run.P ^ 7 ≤
      letterGauge run.W run.A run.P ^ 8 := by
  have hg := V7G_two_le_G run
  have h5 : letterGauge run.W run.A run.P ^ 5 ≤ letterGauge run.W run.A run.P ^ 7 :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have h7 : 0 ≤ letterGauge run.W run.A run.P ^ 7 := pow_nonneg (by linarith) 7
  calc letterGauge run.W run.A run.P ^ 5 + letterGauge run.W run.A run.P ^ 7
      ≤ 2 * letterGauge run.W run.A run.P ^ 7 := by linarith
    _ ≤ letterGauge run.W run.A run.P * letterGauge run.W run.A run.P ^ 7 :=
        mul_le_mul_of_nonneg_right hg h7
    _ = letterGauge run.W run.A run.P ^ 8 := by ring

/-- The ladder sums of the produced weights are at most `ρ` times those of the profile. -/
private theorem V7G_L_produced_le {run : MasterRun} (H : run.Facts) {q l : ℕ} (hq : 2 ≤ q)
    (hql : q ≤ l) (k : ℕ) :
    (Ladder.ofFn run.X (V7G_pG run q) l).L k ≤
      MasterPhi.rho run.phiEnv *
        (Ladder.ofFn run.X (fun j ↦ unitU run.sig run.Gam q * V7G_eMax run q j) l).L k := by
  set G := letterGauge run.W run.A run.P with hG
  have hg := V7G_two_le_G run
  have hG0 : 0 ≤ G := by rw [hG]; linarith
  have hU := run.unitU_nonneg H q
  have hsplit : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.range (l + 1), f j =
      ∑ j ∈ Finset.range q, f j + ∑ j ∈ Finset.Ico q (l + 1), f j :=
    fun f ↦ (Finset.sum_range_add_sum_Ico f (by omega : q ≤ l + 1)).symm
  set Thigh := ∑ j ∈ Finset.Ico q (l + 1), unitU run.sig run.Gam q * V7G_eMax run q j * run.X j ^ k
    with hTh
  have htgt0 : ∀ j, 0 ≤ unitU run.sig run.Gam q * V7G_eMax run q j * run.X j ^ k := fun j ↦
    mul_nonneg (mul_nonneg hU (V7G_eMax_nonneg H q j)) (pow_nonneg (H.X_pos j).le k)
  have hTh0 : 0 ≤ Thigh := Finset.sum_nonneg fun j _ ↦ htgt0 j
  have hThigh_le :
      Thigh ≤ (Ladder.ofFn run.X (fun j ↦ unitU run.sig run.Gam q * V7G_eMax run q j) l).L k := by
    rw [Ladder.L_ofFn, hsplit]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ ↦ htgt0 j)
  have hentry : unitU run.sig run.Gam q * run.X q ^ k ≤ Thigh := by
    have hmem : q ∈ Finset.Ico q (l + 1) := Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
    have hone : clockQuot run.sig (q - 1) q = 1 := by
      unfold clockQuot; exact div_self (H.sig_pos _).ne'
    calc unitU run.sig run.Gam q * run.X q ^ k
        ≤ unitU run.sig run.Gam q * V7G_eMax run q q * run.X q ^ k := by
          rw [V7G_eMax_of_le le_rfl, hone, mul_one]
          exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hU H.one_le_cSharpG)
            (pow_nonneg (H.X_pos q).le k)
      _ ≤ Thigh := Finset.single_le_sum (fun j _ ↦ htgt0 j) hmem
  rw [Ladder.L_ofFn, hsplit]
  have hlow : ∑ j ∈ Finset.range q, V7G_pG run q j * run.X j ^ k ≤ G ^ 5 * Thigh := by
    calc ∑ j ∈ Finset.range q, V7G_pG run q j * run.X j ^ k
        ≤ ∑ j ∈ Finset.range q, V7G_pG run q j * run.X q ^ k :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (H.X_pos j).le (H.X_mono j q (Finset.mem_range.1 hj).le) k)
              (V7G_pG_nonneg H q j)
      _ = (∑ j ∈ Finset.range q, V7G_pG run q j) * run.X q ^ k := by rw [Finset.sum_mul]
      _ ≤ (∑ j ∈ Finset.range (l + 1), V7G_pG run q j) * run.X q ^ k :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
              fun j _ _ ↦ V7G_pG_nonneg H q j) (pow_nonneg (H.X_pos q).le k)
      _ ≤ G ^ 5 * unitU run.sig run.Gam q * run.X q ^ k :=
          mul_le_mul_of_nonneg_right (V7G_sum_pG_le H hq) (pow_nonneg (H.X_pos q).le k)
      _ = G ^ 5 * (unitU run.sig run.Gam q * run.X q ^ k) := by ring
      _ ≤ G ^ 5 * Thigh := mul_le_mul_of_nonneg_left hentry (pow_nonneg hG0 5)
  have hhigh : ∑ j ∈ Finset.Ico q (l + 1), V7G_pG run q j * run.X j ^ k ≤ G ^ 7 * Thigh := by
    rw [hTh, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hqj : q ≤ j := (Finset.mem_Ico.1 hj).1
    calc V7G_pG run q j * run.X j ^ k
        ≤ G ^ 7 * (unitU run.sig run.Gam q *
          (TimeRegularity.cSharpG run.W run.eps * clockQuot run.sig (q - 1) j)) * run.X j ^ k :=
          mul_le_mul_of_nonneg_right (V7G_pG_le_target H hq hqj) (pow_nonneg (H.X_pos j).le k)
      _ = G ^ 7 * (unitU run.sig run.Gam q * V7G_eMax run q j * run.X j ^ k) := by cas
  calc ∑ j ∈ Finset.range q, V7G_pG run q j * run.X j ^ k + ∑ j ∈ Finset.Ico q (l + 1),
        V7G_pG run q j * run.X j ^ k
      ≤ G ^ 5 * Thigh + G ^ 7 * Thigh := add_le_add hlow hhigh
    _ = (G ^ 5 + G ^ 7) * Thigh := by ring
    _ ≤ G ^ 8 * Thigh := mul_le_mul_of_nonneg_right (V7G_pow_add_pow_le run) hTh0
    _ ≤ MasterPhi.rho run.phiEnv *
        (Ladder.ofFn run.X (fun j ↦ unitU run.sig run.Gam q * V7G_eMax run q j) l).L k := by
          rw [V7G_rho_eq]
          exact mul_le_mul_of_nonneg_left hThigh_le (pow_nonneg hG0 8)

/-- The larger of the E7A and E7θ step constants. -/
def V7G_Dm (run : MasterRun) (C : CSeq) (n : ℕ) : CSeq :=
  stepSeq C n (max (MasterPhi.PhiE7A run.phiEnv n C) (MasterPhi.PhiE7theta run.phiEnv n C))

/-- Step constants below the larger step value are below `V7G_Dm`. -/
private theorem V7G_stepSeq_le_Dm {run : MasterRun} (C : CSeq) (n : ℕ) {x : ℝ}
    (hx : x ≤ max (MasterPhi.PhiE7A run.phiEnv n C) (MasterPhi.PhiE7theta run.phiEnv n C)) :
    ∀ k, 1 ≤ k → k ≤ n + 1 → stepSeq C n x k ≤ V7G_Dm run C n k := by
  intro k _ hk
  rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hk) with hlt | rfl
  · rw [V7G_Dm, stepSeq_apply_of_le _ _ (Nat.lt_succ_iff.1 hlt),
        stepSeq_apply_of_le _ _ (Nat.lt_succ_iff.1 hlt)]
  · rw [V7G_Dm, stepSeq_apply_succ, stepSeq_apply_succ]
    exact max_le_max le_rfl hx

/-- The Bell constants of `V7G_Dm` are below `E`. -/
private theorem V7G_bell_le_E (run : MasterRun) (C : CSeq) (n k : ℕ) :
    (V7G_Dm run C n).bell k ≤ MasterPhi.E run.phiEnv (V7G_Dm run C n) k :=
  ((MasterPhi.bell_le_B run.phiEnv _ k).trans (MasterPhi.B_le_E run.phiEnv _ k)) k le_rfl

/-- The product constants of `V7G_Dm` and its Bell constants are below `E`. -/
private theorem V7G_convN_le_E (run : MasterRun) (C : CSeq) (n k : ℕ) :
    CSeq.convN ![V7G_Dm run C n, (V7G_Dm run C n).bell] k ≤
      MasterPhi.E run.phiEnv (V7G_Dm run C n) k :=
  (MasterPhi.convN2_ingredients_le_E run.phiEnv (Cs := ![V7G_Dm run C n, (V7G_Dm run C n).bell])
    (fun s ↦ by
      fin_cases s
      · exact MasterPhi.le_B run.phiEnv _ k
      · exact MasterPhi.bell_le_B run.phiEnv _ k)) k le_rfl

/-- Row E7θ gives the ladder of `θ_{i,q}`. -/
private theorem V7G_memTheta {run : MasterRun} (H : run.Facts) {C : CSeq} {n l i q : ℕ}
    (hi : 1 ≤ i) (hiq : i < q)
    (hql : q ≤ l)
    (hth : RowE7theta run.W run.P run.eps
      (stepSeq C n (MasterPhi.Phi run.phiEnv .E7theta n C)) (n + 1) l
      (run.tIn l) (run.tB l) run.X run.sig run.s run.theta) :
    LadderMem (V7G_Dm run C n) (n + 1) (run.tIn l) (run.tB l) (run.theta i q)
      ((1 + run.eps) * run.W.Cvth * run.s (i + 1)) (Ladder.ofFn run.X (run.ampE7theta i q) l) := by
  have h := hth i q hiq hql
  rw [ite_eq_right (by omega : i ≠ 0)] at h
  exact (h.ladderMem (run.tIn_lt_tB H (by omega)) (fun j _ ↦ run.ampE7theta_nonneg H i q j)
      (fun j _ ↦ H.X_pos j)).const_mono
    (V7G_stepSeq_le_Dm C n (le_max_right _ _))

/-- Row E7θ gives the ladder of the base angle `θ_{0,q}`. -/
private theorem V7G_memTheta0 {run : MasterRun} (H : run.Facts) {C : CSeq} {n l q : ℕ}
    (hq : 1 ≤ q) (hql : q ≤ l)
    (hth : RowE7theta run.W run.P run.eps
      (stepSeq C n (MasterPhi.Phi run.phiEnv .E7theta n C)) (n + 1) l
      (run.tIn l) (run.tB l) run.X run.sig run.s run.theta) :
    LadderMem (V7G_Dm run C n) (n + 1) (run.tIn l) (run.tB l) (run.theta 0 q)
      ((1 + run.eps) * run.P.sStar) (Ladder.ofFn run.X (run.ampE7theta 0 q) l) := by
  have h := hth 0 q (by omega) hql
  rw [ite_eq_left rfl] at h
  exact (h.ladderMem (run.tIn_lt_tB H (by omega)) (fun j _ ↦ run.ampE7theta_nonneg H 0 q j)
      (fun j _ ↦ H.X_pos j)).const_mono
    (V7G_stepSeq_le_Dm C n (le_max_right _ _))

/-- Row E7A gives the ladder of `A_i`. -/
private theorem V7G_memA {run : MasterRun} (H : run.Facts) {C : CSeq} {n l i : ℕ} (hi : 1 ≤ i)
    (hil : i + 1 ≤ l)
    (hA : RowE7A run.W run.eps (stepSeq C n (MasterPhi.Phi run.phiEnv .E7A n C)) (n + 1) l
      (run.tIn l) (run.tB l) run.X run.sig run.Gam run.Aamp) :
    LadderMem (V7G_Dm run C n) (n + 1) (run.tIn l) (run.tB l) (run.Aamp i)
      ((1 + run.eps) * run.sig i ^ 2) (Ladder.ofFn run.X (run.ampE7A i) l) :=
  ((hA i hi hil).ladderMem (run.tIn_lt_tB H (by omega))
    (fun j _ ↦ run.ampE7A_nonneg H i j)
    (fun j _ ↦ H.X_pos j)).const_mono (V7G_stepSeq_le_Dm C n (le_max_left _ _))

/-- `sin θ_{i,q}` is laddered with the Bell constants. -/
private theorem V7G_sin {run : MasterRun} (H : run.Facts) {C : CSeq} {n l i q : ℕ}
    (hi : 1 ≤ i) (hiq : i < q)
    (hql : q ≤ l)
    (hth : RowE7theta run.W run.P run.eps
      (stepSeq C n (MasterPhi.Phi run.phiEnv .E7theta n C)) (n + 1) l
      (run.tIn l) (run.tB l) run.X run.sig run.s run.theta) :
    LadderMem (V7G_Dm run C n).bell (n + 1) (run.tIn l) (run.tB l) (fun t ↦
      Real.sin (run.theta i q t))
      ((1 + run.eps) * run.W.Cvth * run.s (i + 1)) (Ladder.ofFn run.X (run.ampE7theta i q) l) :=
  (V7G_memTheta H hi hiq hql hth).sin_small le_rfl
    (V7G_two_mul_ampSum_theta_le_one H (by omega) hiq l)
    fun _ ht ↦ Real.abs_sin_le_abs.trans ((V7G_memTheta H hi hiq hql hth).size_abs ht)

/-- The term `A_i sin θ_{i,q}` is laddered by the product rule. -/
private theorem V7G_term {run : MasterRun} (H : run.Facts) {C : CSeq} {n l i q : ℕ}
    (hi : 1 ≤ i) (hiq : i < q)
    (hql : q ≤ l)
    (hth : RowE7theta run.W run.P run.eps
      (stepSeq C n (MasterPhi.Phi run.phiEnv .E7theta n C)) (n + 1) l
      (run.tIn l) (run.tB l) run.X run.sig run.s run.theta)
    (hA : RowE7A run.W run.eps (stepSeq C n (MasterPhi.Phi run.phiEnv .E7A n C)) (n + 1) l
      (run.tIn l) (run.tB l) run.X run.sig run.Gam run.Aamp) :
    LadderMem (CSeq.convN ![V7G_Dm run C n, (V7G_Dm run C n).bell]) (n + 1) (run.tIn l) (run.tB l)
      (fun t ↦ ∏ s : Fin 2, ![run.Aamp i t, Real.sin (run.theta i q t)] s)
      (∏ s : Fin 2, ![(1 + run.eps) * run.sig i ^ 2, (1 + run.eps) * run.W.Cvth * run.s (i + 1)] s)
      (Ladder.ofFn run.X (V7G_pT run q i) l) := by
  have hAi := V7G_memA H hi (by omega) hA
  have hs := V7G_sin H hi hiq hql hth
  have hTA := V7G_hatS_A_le H hi l
  have hTs := V7G_hatS_theta_le H hi hiq l
  have hp := LadderMem.prod_ofFn (Cs := ![V7G_Dm run C n, (V7G_Dm run C n).bell])
    (fs := ![run.Aamp i, fun t ↦ Real.sin (run.theta i q t)])
    (Ss := ![(1 + run.eps) * run.sig i ^ 2, (1 + run.eps) * run.W.Cvth * run.s (i + 1)])
    (Ts := ![V7G_TA run i, V7G_Ts run i]) (as := ![run.ampE7A i, run.ampE7theta i q])
    (fun s ↦ by
      fin_cases s <;> simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
          Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
          assumption) (fun j _ ↦ H.X_pos j)
    (fun s ↦ by
      fin_cases s <;> simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
          Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] <;> assumption)
  refine hp.ladder_congrL (Ladder.WF_ofFn (fun j _ ↦ V7G_pT_nonneg H q i j) (fun j _ ↦ H.X_pos j))
      fun k ↦ ?_
  rw [Ladder.L_ofFn, Ladder.L_ofFn]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [AffineCore.TiltSteerStatement.V5_Sl_sum2_erase]
  rfl

/-- `calG_q` for `q ≥ 2` is laddered with the produced weights. -/
private theorem V7G_high {run : MasterRun} (H : run.Facts) {C : CSeq} {n l q : ℕ} (hq : 2 ≤ q)
    (hql : q ≤ l) (hth : RowE7theta run.W run.P run.eps
      (stepSeq C n (MasterPhi.Phi run.phiEnv .E7theta n C)) (n + 1) l
      (run.tIn l) (run.tB l) run.X run.sig run.s run.theta)
    (hA : RowE7A run.W run.eps (stepSeq C n (MasterPhi.Phi run.phiEnv .E7A n C)) (n + 1) l
      (run.tIn l) (run.tB l) run.X run.sig run.Gam run.Aamp) :
    LadderMem (MasterPhi.E run.phiEnv (V7G_Dm run C n)) (n + 1) (run.tIn l) (run.tB l) (run.G q)
      (run.P.A0 * 1 + ∑ i ∈ Finset.Icc 1 (q - 1),
        ∏ s : Fin 2, ![(1 + run.eps) * run.sig i ^ 2, (1 + run.eps) * run.W.Cvth * run.s (i + 1)] s)
      (Ladder.ofFn run.X (V7G_pG run q) l) := by
  have hab := run.tIn_lt_tB H (l := l) (by omega)
  have h0 := V7G_memTheta0 H (by omega) hql hth
  have hs0 : LadderMem (V7G_Dm run C n).bell (n + 1) (run.tIn l) (run.tB l)
      (fun t ↦ Real.sin (run.theta 0 q t)) 1 (Ladder.ofFn run.X (run.ampE7theta 0 q) l) :=
    h0.sin_small le_rfl (V7G_two_mul_ampSum_theta_le_one H hq (by omega) l)
      fun t _ ↦ Real.abs_sin_le_one _
  have hT0 : LadderMem (V7G_Dm run C n).bell (n + 1) (run.tIn l) (run.tB l)
      (fun t ↦ run.P.A0 * Real.sin (run.theta 0 q t)) (run.P.A0 * 1)
      (Ladder.ofFn run.X (fun j ↦ run.P.A0 * run.ampE7theta 0 q j) l) :=
    (hs0.const_mul_nonneg (V7G_A0_nonneg H)).ladder_congrL
      (Ladder.WF_ofFn (fun j _ ↦ mul_nonneg (V7G_A0_nonneg H) (run.ampE7theta_nonneg H 0 q j))
        (fun j _ ↦ H.X_pos j))
      (fun k ↦ Ladder.L_scale_ofFn _ _ _ _ _)
  have hold : ∀ i ∈ Finset.Icc 1 (q - 1),
      LadderMem (CSeq.convN ![V7G_Dm run C n, (V7G_Dm run C n).bell]) (n + 1) (run.tIn l) (run.tB l)
        (fun t ↦ ∏ s : Fin 2, ![run.Aamp i t, Real.sin (run.theta i q t)] s)
        (∏ s : Fin 2, ![(1 + run.eps) * run.sig i ^ 2,
          (1 + run.eps) * run.W.Cvth * run.s (i + 1)] s)
        (Ladder.ofFn run.X (V7G_pT run q i) l) := by
    intro i hi
    have hi' := Finset.mem_Icc.1 hi
    exact V7G_term H hi'.1 (by omega) hql hth hA
  have hsum := LadderMem.sum (Cmax := MasterPhi.E run.phiEnv (V7G_Dm run C n)) hab hold
    (fun _ _ k _ _ ↦ V7G_convN_le_E run C n k)
  have hsum' : LadderMem (MasterPhi.E run.phiEnv (V7G_Dm run C n)) (n + 1) (run.tIn l) (run.tB l)
      (fun t ↦ ∑ i ∈ Finset.Icc 1 (q - 1), ∏ s : Fin 2,
        ![run.Aamp i t, Real.sin (run.theta i q t)] s)
      (∑ i ∈ Finset.Icc 1 (q - 1),
        ∏ s : Fin 2, ![(1 + run.eps) * run.sig i ^ 2, (1 + run.eps) * run.W.Cvth * run.s (i + 1)] s)
      (Ladder.ofFn run.X (fun j ↦ ∑ i ∈ Finset.Icc 1 (q - 1), V7G_pT run q i j) l) :=
    hsum.ladder_congrL
      (Ladder.WF_ofFn (fun j _ ↦ Finset.sum_nonneg fun i _ ↦ V7G_pT_nonneg H q i j)
        (fun j _ ↦ H.X_pos j))
      (fun k ↦ Ladder.L_lsum_ofFn _ _ _ _ _)
  refine (((hT0.add hsum').const_mono fun k _ _ ↦
      max_le (V7G_bell_le_E run C n k) le_rfl).ladder_congrL
    (Ladder.WF_ofFn (fun j _ ↦ V7G_pG_nonneg H q j) (fun j _ ↦ H.X_pos j))
    (fun k ↦ Ladder.L_append_ofFn _ _ _ _ _)).congr fun t ht ↦ ?_
  rw [H.G_eq l q (by omega) hql t ht]
  simp [Fin.prod_univ_two]

/-- Row E7G at stage `q ≥ 2` from the ladder of `calG_q` with the produced weights. -/
private theorem V7G_assemble {run : MasterRun} (H : run.Facts) {C : CSeq} {n l q : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hq : 2 ≤ q) (hql : q ≤ l) {S'' : ℝ}
    (hhigh : LadderMem (MasterPhi.E run.phiEnv (V7G_Dm run C n)) (n + 1) (run.tIn l)
      (run.tB l) (run.G q)
      S'' (Ladder.ofFn run.X (V7G_pG run q) l)) :
    ∃ e : ℕ → ℝ, (∀ j, 0 ≤ e j) ∧
      (∀ j, q ≤ j → j ≤ l → e j ≤ TimeRegularity.cSharpG run.W run.eps * clockQuot
          run.sig (q - 1) j) ∧
        (2 ≤ q → e (q - 1) ≤ TimeRegularity.epsGPrev run.eps) ∧
        (∑ j ∈ Finset.range (q - 1), e j ≤ TimeRegularity.epsGOld run.eps) ∧
          (q = 1 → ∀ j, e j = 0) ∧
            IsLaddered (stepSeq C n (MasterPhi.Phi run.phiEnv .E7G n C)) (n + 1)
              (run.tIn l) (run.tB l)
              (run.G q) ((1 + run.eps) * unitU run.sig run.Gam q) run.X
              (fun j ↦ unitU run.sig run.Gam q * e j) l := by
  have hl : 1 ≤ l := by omega
  obtain ⟨e0, hP0, hm0⟩ := memE7G hI (by omega) hql
  obtain ⟨h1, h2, h3, h4, h5⟩ := V7G_eMax_profile H hq l
  have hlow := hm0.ladder_mono
    (Ladder.WF_ofFn (fun j _ ↦ mul_nonneg (run.unitU_nonneg H q) (V7G_eMax_nonneg H q j))
      (fun j _ ↦ H.X_pos j))
    (fun k _ _ ↦ V7G_L_le_L_eMax H hq hql hP0 k)
  refine ⟨V7G_eMax run q, h1, h2, h3, h4, h5, IsLaddered.of_ladderMem
    (hlow.splice hhigh (V7G_L_produced_le H hq hql (n + 1)) (fun k _ hk ↦ ?_) ?_)⟩
  · rw [stepSeq_apply_of_le _ _ hk]
  · rw [stepSeq_apply_succ]
    refine le_trans (le_of_eq ?_) (le_max_right _ _)
    change _ = MasterPhi.PhiE7G run.phiEnv n C
    unfold MasterPhi.PhiE7G MasterPhi.spliced
    rw [MasterPhi.seq_coe]
    rfl

end EffectiveGradientRowStatement

/-- The leaf `V7_G` of Proposition 4.11 for every readout run. -/
theorem EffectiveGradientRowStatement.proof : EffectiveGradientRowStatement := by
  intro run H C n l hI hl hth hA q hq1 hql
  rcases Nat.lt_or_ge q 2 with hq | hq
  · obtain rfl : q = 1 := by omega
    exact AffineCore.EffectiveGradientRowStatement.V7G_row_one H _ _ hl
  · exact AffineCore.EffectiveGradientRowStatement.V7G_assemble H hI hq hql
      (AffineCore.EffectiveGradientRowStatement.V7G_high H hq hql hth hA)

end AffineCore

end
