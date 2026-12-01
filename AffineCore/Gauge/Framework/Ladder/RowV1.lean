/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Gauge.Framework.Ladder.Integrate

public import AffineCore.Gauge.Framework.Ladder.MasterPhi

/-!
# Raising row `E1`: the angle gaps

The step of the master induction for row `E1` of Proposition 4.11, the ladder bound on the angle
gaps `ϑ_q`. Assuming all rows at order `n`, the right-hand side `Vtheta q` of the equation of `ϑ_q`
is a ladder member (`V1_6`): it is a sum of products of three factors, a vorticity amplitude and two
sines of angle gaps or pair angles, each a member by the rows (`memE1`, `memE4`, `memE7theta`) and
the composition rule for `sin` (`V1_1`, `V1_3n`), multiplied with the product rule (`V1_4`, `V1_5`).
Integrating gives row `E1` at order `n + 1` (`V1_9`), provided the ladder amplitudes satisfy the
inequalities `V1_7_stmt` and `V1_8_stmt`, and `V1_assembly` collects the stages.

The `amp...` functions are the ladder amplitudes of the rows (`ampE1 q j = s_q σ_{q-1} / σ_{j-1}` on
stages `j ≥ q`, and so on) and of the products.
-/

public section

noncomputable section
open Set
open scoped ContDiff

namespace AffineCore

namespace MasterRun

open Ladders TimeRegularity

/-- Ladder amplitudes of row `E1`: `s_q` times the clock quotient `σ_{q-1} / σ_{j-1}` for
`j ≥ q`. -/
@[expose] def ampE1 (run : MasterRun) (q j : ℕ) : ℝ :=
  if q ≤ j then run.s q * clockQuot run.sig (q - 1) j else 0

/-- Ladder amplitudes of row `E4`: `σ_p` times the clock quotient `σ_p / σ_{j-1}` for `j > p`. -/
@[expose] def ampE4 (run : MasterRun) (p j : ℕ) : ℝ :=
  if p + 1 ≤ j then run.sig p * clockQuot run.sig p j else 0

/-- Ladder amplitudes of the pair angles: `C♯_θ ŝ` on stages `j ≥ max (p + 1) 2`. -/
@[expose] def ampE7theta (run : MasterRun) (p k j : ℕ) : ℝ :=
  if max (p + 1) 2 ≤ j then TimeRegularity.cSharpTheta run.W * sHat run.s run.sig k j else 0

/-- The `E1` amplitudes are nonnegative. -/
theorem ampE1_nonneg (run : MasterRun) (H : run.Facts) (q j : ℕ) : 0 ≤ run.ampE1 q j :=
  ite_nonneg (mul_nonneg (H.s_nonneg q) (run.clockQuot_nonneg H _ _))

/-- The `E4` amplitudes are nonnegative. -/
theorem ampE4_nonneg (run : MasterRun) (H : run.Facts) (p j : ℕ) : 0 ≤ run.ampE4 p j :=
  ite_nonneg (mul_nonneg (H.sig_pos p).le (run.clockQuot_nonneg H _ _))

/-- The pair-angle amplitudes are nonnegative. -/
theorem ampE7theta_nonneg (run : MasterRun) (H : run.Facts) (p k j : ℕ) :
    0 ≤ run.ampE7theta p k j :=
  ite_nonneg (mul_nonneg (run.cSharpTheta_nonneg H) (run.sHat_nonneg H _ _))

/-- The `E1` amplitudes sum to at most `s_q (1 + 2ε)`. -/
theorem sum_ampE1_le (run : MasterRun) (H : run.Facts) {q : ℕ} (hq : 1 ≤ q) (l : ℕ) :
    ∑ j ∈ Finset.range (l + 1), run.ampE1 q j ≤ run.s q * (1 + 2 * run.eps) := by
  have hk := H.kap_sum_le (q - 1) l
  rw [Nat.sub_add_cancel hq] at hk
  calc ∑ j ∈ Finset.range (l + 1), run.ampE1 q j
      = ∑ j ∈ Finset.range (l + 1), run.s q * (if q ≤ j then clockQuot run.sig (q - 1) j else 0) :=
        Finset.sum_congr rfl fun j _ ↦ by unfold MasterRun.ampE1; split_ifs <;> simp
    _ = run.s q * ∑ j ∈ Finset.range (l + 1), (if q ≤ j then clockQuot run.sig (q - 1) j else 0) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ run.s q * (1 + 2 * run.eps) := mul_le_mul_of_nonneg_left hk (H.s_nonneg q)

/-- For `1 ≤ p < k`, the pair-angle amplitudes of `θ_{p,k}` sum to at most
`C♯_θ (1 + 4ε) s_{p+1}`. -/
theorem sum_ampE7theta_le (run : MasterRun) (H : run.Facts) {p k l : ℕ} (hp : 1 ≤ p)
    (hpk : p < k) :
    ∑ j ∈ Finset.range (l + 1), run.ampE7theta p k j ≤
      TimeRegularity.cSharpTheta run.W * ((1 + 4 * run.eps) * run.s (p + 1)) := by
  have hcT := run.cSharpTheta_nonneg H
  have hS := H.sHat_sum_le p k l hpk
  calc ∑ j ∈ Finset.range (l + 1), run.ampE7theta p k j
      ≤ ∑ j ∈ Finset.range (l + 1), TimeRegularity.cSharpTheta run.W *
          (if p + 1 ≤ j then sHat run.s run.sig k j else 0) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        unfold MasterRun.ampE7theta
        by_cases h : p + 1 ≤ j
        · rw [ite_eq_left (by omega : max (p + 1) 2 ≤ j), ite_eq_left h]
        · rw [ite_eq_right (by omega : ¬ max (p + 1) 2 ≤ j), ite_eq_right h, mul_zero]
    _ = TimeRegularity.cSharpTheta run.W *
          ∑ j ∈ Finset.range (l + 1), (if p + 1 ≤ j then sHat run.s run.sig k j else 0) := by
        rw [Finset.mul_sum]
    _ ≤ TimeRegularity.cSharpTheta run.W * ((1 + 4 * run.eps) * run.s (p + 1)) :=
        mul_le_mul_of_nonneg_left hS hcT

/-- From row `E1` at order `n`: `ϑ_q` is a member with size `C_ϑ s_q` and the `E1` ladder. -/
theorem memE1 {run : MasterRun} {H : run.Facts} {C : CSeq} {n l q : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hl : 1 ≤ l)
    (hq : 2 ≤ q) (hql : q ≤ l) :
    LadderMem C n (run.tIn l) (run.tB l) (run.vartheta q) (run.W.Cvth * run.s q)
      (Ladder.ofFn run.X (run.ampE1 q) l) :=
  (hI .E1 l hl q hq hql).ladderMem (run.tIn_lt_tB H hl) (fun j _ ↦ run.ampE1_nonneg H q j)
    (fun j _ ↦ H.X_pos j)

/-- From row `E4` at order `n`: `Ω_p` is a member with size `C_W σ_p` and the `E4` ladder. -/
theorem memE4 {run : MasterRun} {H : run.Facts} {C : CSeq} {n l p : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hl : 1 ≤ l)
    (hp : 1 ≤ p) (hpl : p + 1 ≤ l) :
    LadderMem C n (run.tIn l) (run.tB l) (run.Omega p) (run.W.CW * run.sig p)
      (Ladder.ofFn run.X (run.ampE4 p) l) :=
  (hI .E4 l hl p hp hpl).ladderMem (run.tIn_lt_tB H hl) (fun j _ ↦ run.ampE4_nonneg H p j)
    (fun j _ ↦ H.X_pos j)

/-- From row `E7theta`: `θ_{p,k}` is a member with size `(1 + ε) C_ϑ s_{p+1}`. -/
theorem memE7theta {run : MasterRun} {H : run.Facts} {C : CSeq} {n l p k : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hl : 1 ≤ l)
    (hp : 1 ≤ p) (hpk : p < k) (hkl : k ≤ l) :
    LadderMem C n (run.tIn l) (run.tB l) (run.theta p k)
      ((1 + run.eps) * run.W.Cvth * run.s (p + 1))
      (Ladder.ofFn run.X (run.ampE7theta p k) l) := by
  have h := hI .E7theta l hl p k hpk hkl
  rw [ite_eq_right (by omega : p ≠ 0)] at h
  exact h.ladderMem (run.tIn_lt_tB H hl) (fun j _ ↦ run.ampE7theta_nonneg H p k j)
      (fun j _ ↦ H.X_pos j)

/-- `sin ϑ_q` is a member with the `bell` constants, when the total amplitude is at most `1/2`. -/
theorem V1_1 {run : MasterRun} {H : run.Facts} {C : CSeq} {n l q : ℕ}
    (hI : RowsHold (run.rowSystem H) C n)
    (hq : 2 ≤ q) (hql : q ≤ l) {T : ℝ} (hT : (Ladder.ofFn run.X (run.ampE1 q) l).ampSum ≤ T)
    (h2T : 2 * T ≤ 1) :
    LadderMem C.bell n (run.tIn l) (run.tB l) (fun t ↦ Real.sin (run.vartheta q t))
      (run.W.Cvth * run.s q) (Ladder.ofFn run.X (run.ampE1 q) l) :=
  have hl : 1 ≤ l := by omega
  (memE1 hI hl hq hql).sin_small hT h2T fun _ ht ↦
    Real.abs_sin_le_abs.trans ((memE1 hI hl hq hql).size_abs ht)

/-- `θ_{p,q} + θ_{p,q-1}` is a member with the concatenated ladder. -/
private theorem V1_2 {run : MasterRun} {H : run.Facts} {C : CSeq} {n l q p : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hl : 1 ≤ l)
    (hq : 2 ≤ q) (hql : q ≤ l) (hp : 1 ≤ p) (hpq : p + 2 ≤ q) :
    LadderMem C n (run.tIn l) (run.tB l) (fun t ↦ run.theta p q t + run.theta p (q - 1) t)
      ((1 + run.eps) * run.W.Cvth * run.s (p + 1) + (1 + run.eps) * run.W.Cvth * run.s (p + 1))
      (Ladder.ofFn run.X (run.ampE7theta p q) l ++
        Ladder.ofFn run.X (run.ampE7theta p (q - 1)) l) :=
  (memE7theta hI hl hp (by omega) hql).add_same (memE7theta hI hl hp (by omega) (by omega))

/-- The top product `Ω_{q-1} sin ϑ_q sin ϑ_q` is a member, by the product rule. -/
private theorem V1_4 {run : MasterRun} {H : run.Facts} {C : CSeq} {n l q : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hl : 1 ≤ l)
    (hq : 2 ≤ q) (hql : q ≤ l) {T1 TOm : ℝ}
    (hT1amp : (Ladder.ofFn run.X (run.ampE1 q) l).ampSum ≤ T1) (h2T1 : 2 * T1 ≤ 1)
    (hT1 : hatS (run.W.Cvth * run.s q) (Ladder.ofFn run.X (run.ampE1 q) l) ≤ T1)
    (hTOm : hatS (run.W.CW * run.sig (q - 1)) (Ladder.ofFn run.X (run.ampE4 (q - 1)) l) ≤ TOm) :
    LadderMem (CSeq.convN ![C, C.bell, C.bell]) n (run.tIn l) (run.tB l)
      (fun t ↦ ∏ s : Fin 3, ![run.Omega (q - 1) t, Real.sin (run.vartheta q t),
        Real.sin (run.vartheta q t)] s)
      (∏ s : Fin 3, ![run.W.CW * run.sig (q - 1), run.W.Cvth * run.s q,
        run.W.Cvth * run.s q] s)
      (Ladder.ofFn run.X (fun j ↦ ∑ s : Fin 3,
        (∏ s' ∈ Finset.univ.erase s, ![TOm, T1, T1] s') * ![run.ampE4 (q - 1),
          run.ampE1 q, run.ampE1 q] s j) l) := by
  have hOm := memE4 hI hl (p := q - 1) (by omega) (by omega)
  have h1 := V1_1 hI (by omega) hql hT1amp h2T1
  refine LadderMem.prod_ofFn (Cs := ![C, C.bell, C.bell])
    (fs := ![run.Omega (q - 1), fun t ↦ Real.sin (run.vartheta q t), fun t ↦
      Real.sin (run.vartheta q t)])
    (Ss := ![run.W.CW * run.sig (q - 1), run.W.Cvth * run.s q, run.W.Cvth * run.s q])
    (Ts := ![TOm, T1, T1]) (as := ![run.ampE4 (q - 1), run.ampE1 q, run.ampE1 q]) ?_
    (fun j _ ↦ H.X_pos j) ?_
  · intro s; fin_cases s <;>
        simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
          Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
          Fin.reduceFinMk, Matrix.cons_val] <;> assumption
  · intro s; fin_cases s <;>
        simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
          Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
          Fin.reduceFinMk, Matrix.cons_val] <;> assumption

/-- Ladder amplitudes of `θ_{p,q} + θ_{p,q-1}`. -/
@[expose]
def ampF3 (run : MasterRun) (p q j : ℕ) : ℝ := run.ampE7theta p q j + run.ampE7theta p (q - 1) j

/-- These amplitudes are nonnegative. -/
theorem ampF3_nonneg (run : MasterRun) (H : run.Facts) (p q j : ℕ) : 0 ≤ run.ampF3 p q j :=
  add_nonneg (run.ampE7theta_nonneg H _ _ _) (run.ampE7theta_nonneg H _ _ _)

/-- `sin (θ_{p,q} + θ_{p,q-1})` is a member with the `bell` constants, when the total amplitude is
at most `1/2`. -/
theorem V1_3n {run : MasterRun} {H : run.Facts} {C : CSeq} {n l q p : ℕ}
    (hI : RowsHold (run.rowSystem H) C n)
    (hql : q ≤ l) (hp : 1 ≤ p) (hpq : p + 2 ≤ q) {T : ℝ}
    (hT : (Ladder.ofFn run.X (run.ampF3 p q) l).ampSum ≤ T) (h2T : 2 * T ≤ 1) :
    LadderMem C.bell n (run.tIn l) (run.tB l)
      (fun t ↦ Real.sin (run.theta p q t + run.theta p (q - 1) t))
      ((1 + run.eps) * run.W.Cvth * run.s (p + 1) + (1 + run.eps) * run.W.Cvth * run.s (p + 1))
      (Ladder.ofFn run.X (run.ampF3 p q) l) := by
  have hq : 2 ≤ q := by omega
  have hl : 1 ≤ l := by omega
  have h2 : LadderMem C n (run.tIn l) (run.tB l) (fun t ↦ run.theta p q t + run.theta p (q - 1) t)
      ((1 + run.eps) * run.W.Cvth * run.s (p + 1) + (1 + run.eps) * run.W.Cvth * run.s (p + 1))
      (Ladder.ofFn run.X (run.ampF3 p q) l) :=
    (V1_2 hI hl hq hql hp hpq).ladder_congrL
      (Ladder.WF_ofFn (fun j _ ↦ run.ampF3_nonneg H p q j) (fun j _ ↦ H.X_pos j))
      (fun k ↦ Ladder.L_append_ofFn _ _ _ _ _)
  exact h2.sin_small hT h2T fun t ht ↦ Real.abs_sin_le_abs.trans (h2.size_abs ht)

/-- The older product `Ω_p sin ϑ_q sin (θ_{p,q} + θ_{p,q-1})` is a member, by the product rule. -/
private theorem V1_5 {run : MasterRun} {H : run.Facts} {C : CSeq} {n l q p : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hl : 1 ≤ l)
    (hq : 2 ≤ q) (hql : q ≤ l) (hp : 1 ≤ p) (hpq : p + 2 ≤ q) {T1 T3 TOm : ℝ}
    (hT1amp : (Ladder.ofFn run.X (run.ampE1 q) l).ampSum ≤ T1) (h2T1 : 2 * T1 ≤ 1)
    (hT1 : hatS (run.W.Cvth * run.s q) (Ladder.ofFn run.X (run.ampE1 q) l) ≤ T1)
    (hT3amp : (Ladder.ofFn run.X (run.ampF3 p q) l).ampSum ≤ T3) (h2T3 : 2 * T3 ≤ 1)
    (hT3 : hatS ((1 + run.eps) * run.W.Cvth * run.s (p + 1) +
      (1 + run.eps) * run.W.Cvth * run.s (p + 1))
      (Ladder.ofFn run.X (run.ampF3 p q) l) ≤ T3)
    (hTOm : hatS (run.W.CW * run.sig p) (Ladder.ofFn run.X (run.ampE4 p) l) ≤ TOm) :
    LadderMem (CSeq.convN ![C, C.bell, C.bell]) n (run.tIn l) (run.tB l)
      (fun t ↦ ∏ s : Fin 3, ![run.Omega p t, Real.sin (run.vartheta q t),
        Real.sin (run.theta p q t + run.theta p (q - 1) t)] s)
      (∏ s : Fin 3, ![run.W.CW * run.sig p, run.W.Cvth * run.s q,
        (1 + run.eps) * run.W.Cvth * run.s (p + 1) + (1 + run.eps) * run.W.Cvth * run.s (p + 1)] s)
      (Ladder.ofFn run.X (fun j ↦ ∑ s : Fin 3,
        (∏ s' ∈ Finset.univ.erase s, ![TOm, T1, T3] s') *
          ![run.ampE4 p, run.ampE1 q, run.ampF3 p q] s j) l) := by
  have hOm := memE4 hI hl hp (by omega)
  have h1 := V1_1 hI hq hql hT1amp h2T1
  have h3 := V1_3n hI hql hp hpq hT3amp h2T3
  refine LadderMem.prod_ofFn (Cs := ![C, C.bell, C.bell])
    (fs := ![run.Omega p, fun t ↦ Real.sin (run.vartheta q t),
      fun t ↦ Real.sin (run.theta p q t + run.theta p (q - 1) t)])
    (Ss := ![run.W.CW * run.sig p, run.W.Cvth * run.s q,
      (1 + run.eps) * run.W.Cvth * run.s (p + 1) + (1 + run.eps) * run.W.Cvth * run.s (p + 1)])
    (Ts := ![TOm, T1, T3]) (as := ![run.ampE4 p, run.ampE1 q, run.ampF3 p q]) ?_
    (fun j _ ↦ H.X_pos j) ?_
  · intro s; fin_cases s <;>
        simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
          Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
          Fin.reduceFinMk, Matrix.cons_val] <;> assumption
  · intro s; fin_cases s <;>
        simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
          Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
          Fin.reduceFinMk, Matrix.cons_val] <;> assumption

/-- `∏_{s : Fin 3} ![a, b, c] s = a b c`. -/
theorem prod_fin_three (a b c : ℝ) : ∏ s : Fin 3, ![a, b, c] s = a * b * c := by
  rw [Fin.prod_univ_three]; rfl

/-- Size bound of the `E1` member. -/
@[expose] def T1 (run : MasterRun) (l q : ℕ) : ℝ :=
  hatS (run.W.Cvth * run.s q) (Ladder.ofFn run.X (run.ampE1 q) l)

/-- Size bound of the `E4` member. -/
@[expose] def TOm (run : MasterRun) (l p : ℕ) : ℝ :=
  hatS (run.W.CW * run.sig p) (Ladder.ofFn run.X (run.ampE4 p) l)

/-- Size bound of the pair-angle sum. -/
@[expose] def T3 (run : MasterRun) (l p q : ℕ) : ℝ :=
  hatS ((1 + run.eps) * run.W.Cvth * run.s (p + 1) + (1 + run.eps) * run.W.Cvth * run.s (p + 1))
    (Ladder.ofFn run.X (run.ampF3 p q) l)

/-- Ladder amplitudes of the top product. -/
@[expose] def ampTop (run : MasterRun) (l q j : ℕ) : ℝ :=
  ∑ s : Fin 3, (∏ s' ∈ Finset.univ.erase s, ![run.TOm l (q - 1), run.T1 l q, run.T1 l q] s') *
    ![run.ampE4 (q - 1), run.ampE1 q, run.ampE1 q] s j

/-- Ladder amplitudes of the older product with layer `p`. -/
@[expose] def ampOld (run : MasterRun) (l p q j : ℕ) : ℝ :=
  ∑ s : Fin 3, (∏ s' ∈ Finset.univ.erase s, ![run.TOm l p, run.T1 l q, run.T3 l p q] s') *
    ![run.ampE4 p, run.ampE1 q, run.ampF3 p q] s j

/-- Ladder amplitudes of `Vtheta q`: the top product plus the older products. -/
@[expose] def ampV (run : MasterRun) (l q j : ℕ) : ℝ :=
  run.ampTop l q j + ∑ p ∈ Finset.Icc 1 (q - 2), run.ampOld l p q j

/-- Size bound of `Vtheta q`. -/
@[expose] def SV (run : MasterRun) (q : ℕ) : ℝ :=
  run.W.CW * run.sig (q - 1) * (run.W.Cvth * run.s q) * (run.W.Cvth * run.s q) +
    ∑ p ∈ Finset.Icc 1 (q - 2), run.W.CW * run.sig p * (run.W.Cvth * run.s q) *
      ((1 + run.eps) * run.W.Cvth * run.s (p + 1) + (1 + run.eps) * run.W.Cvth * run.s (p + 1))

/-- The right-hand side of the equation of `ϑ_q`. -/
private def Vtheta (run : MasterRun) (q : ℕ) (t : ℝ) : ℝ :=
  -(run.Omega (q - 1) t * Real.sin (run.vartheta q t) * Real.sin (run.vartheta q t)) -
    ∑ p ∈ Finset.Icc 1 (q - 2),
      run.Omega p t * Real.sin (run.vartheta q t) *
        Real.sin (run.theta p q t + run.theta p (q - 1) t)

/-- `hatS` of a nonnegative size is nonnegative. -/
theorem hatS_nonneg_of {S : ℝ} (hS : 0 ≤ S) (Lam : Ladder) : 0 ≤ hatS S Lam :=
  hS.trans (le_hatS_left _ _)

/-- `C_ϑ ≥ 0`. -/
theorem Cvth_nonneg (run : MasterRun) (H : run.Facts) : 0 ≤ run.W.Cvth :=
  zero_le_one.trans H.hW.Cvth_gt.le

/-- `C_W ≥ 0`. -/
theorem CW_nonneg (run : MasterRun) (H : run.Facts) : 0 ≤ run.W.CW := by
  have h1 := H.hW.vbar_gt; have h2 := H.hW.CW_gt; linarith

/-- `T1 ≥ 0`. -/
theorem T1_nonneg (run : MasterRun) (H : run.Facts) (l q : ℕ) : 0 ≤ run.T1 l q :=
  hatS_nonneg_of (mul_nonneg (run.Cvth_nonneg H) (H.s_nonneg q)) _

/-- `TOm ≥ 0`. -/
theorem TOm_nonneg (run : MasterRun) (H : run.Facts) (l p : ℕ) : 0 ≤ run.TOm l p :=
  hatS_nonneg_of (mul_nonneg (run.CW_nonneg H) (H.sig_pos p).le) _

/-- `T3 ≥ 0`. -/
theorem T3_nonneg (run : MasterRun) (H : run.Facts) (l p q : ℕ) : 0 ≤ run.T3 l p q := by
  have h0 : 0 ≤ (1 + run.eps) * run.W.Cvth :=
    mul_nonneg (add_nonneg zero_le_one H.eps_nonneg) (run.Cvth_nonneg H)
  exact hatS_nonneg_of (add_nonneg (mul_nonneg h0 (H.s_nonneg _)) (mul_nonneg h0 (H.s_nonneg _))) _

/-- The top-product amplitudes are nonnegative. -/
private theorem ampTop_nonneg (run : MasterRun) (H : run.Facts) (l q j : ℕ) :
    0 ≤ run.ampTop l q j := by
  unfold ampTop
  refine Finset.sum_nonneg fun s _ ↦ mul_nonneg (Finset.prod_nonneg fun s' _ ↦ ?_) ?_
  · fin_cases s' <;> simp [run.TOm_nonneg H, run.T1_nonneg H]
  · fin_cases s <;> simp [run.ampE4_nonneg H, run.ampE1_nonneg H]

/-- The older-product amplitudes are nonnegative. -/
private theorem ampOld_nonneg (run : MasterRun) (H : run.Facts) (l p q j : ℕ) :
    0 ≤ run.ampOld l p q j := by
  unfold ampOld
  refine Finset.sum_nonneg fun s _ ↦ mul_nonneg (Finset.prod_nonneg fun s' _ ↦ ?_) ?_
  · fin_cases s' <;> simp [run.TOm_nonneg H, run.T1_nonneg H, run.T3_nonneg H]
  · fin_cases s <;> simp [run.ampE4_nonneg H, run.ampE1_nonneg H, run.ampF3_nonneg H]

/-- The amplitudes of `Vtheta` are nonnegative. -/
private theorem ampV_nonneg (run : MasterRun) (H : run.Facts) (l q j : ℕ) : 0 ≤ run.ampV l q j :=
  add_nonneg (run.ampTop_nonneg H l q j) (Finset.sum_nonneg fun p _ ↦ run.ampOld_nonneg H l p q j)

/-- `Vtheta q` is a member with the convolution constants, size `SV q` and ladder `ampV`. -/
private theorem V1_6 {run : MasterRun} {H : run.Facts} {C : CSeq} {n l q : ℕ}
    (hI : RowsHold (run.rowSystem H) C n)
    (hl : 1 ≤ l) (hq : 2 ≤ q) (hql : q ≤ l)
    (h2T1 : 2 * run.T1 l q ≤ 1) (h2T3 : ∀ p, 1 ≤ p → p + 2 ≤ q → 2 * run.T3 l p q ≤ 1) :
    LadderMem (CSeq.convN ![C, C.bell, C.bell]) n (run.tIn l) (run.tB l) (run.Vtheta q) (run.SV q)
      (Ladder.ofFn run.X (run.ampV l q) l) := by
  have hab := run.tIn_lt_tB H hl
  have htop := V1_4 (H := H) hI hl hq hql (le_hatS_right _ _) h2T1 le_rfl le_rfl
  have hold : ∀ p ∈ Finset.Icc 1 (q - 2),
      LadderMem (CSeq.convN ![C, C.bell, C.bell]) n (run.tIn l) (run.tB l)
        (fun t ↦ ∏ s : Fin 3, ![run.Omega p t, Real.sin (run.vartheta q t),
          Real.sin (run.theta p q t + run.theta p (q - 1) t)] s)
        (∏ s : Fin 3, ![run.W.CW * run.sig p, run.W.Cvth * run.s q,
          (1 + run.eps) * run.W.Cvth * run.s (p + 1) + (1 + run.eps) * run.W.Cvth *
            run.s (p + 1)] s)
        (Ladder.ofFn run.X (run.ampOld l p q) l) := by
    intro p hp
    have hp1 : 1 ≤ p := (Finset.mem_Icc.1 hp).1
    have hp2 : p + 2 ≤ q := by have := (Finset.mem_Icc.1 hp).2; omega
    exact V1_5 (H := H) hI hl hq hql hp1 hp2 (le_hatS_right _ _) h2T1 le_rfl (le_hatS_right _ _)
      (h2T3 p hp1 hp2) le_rfl le_rfl
  have hsum := LadderMem.sum (Cmax := CSeq.convN ![C, C.bell, C.bell]) hab hold
      (fun _ _ _ _ _ ↦ le_rfl)
  have hsum' : LadderMem (CSeq.convN ![C, C.bell, C.bell]) n (run.tIn l) (run.tB l)
      (fun t ↦ ∑ p ∈ Finset.Icc 1 (q - 2), ∏ s : Fin 3,
        ![run.Omega p t, Real.sin (run.vartheta q t),
          Real.sin (run.theta p q t + run.theta p (q - 1) t)] s)
      (∑ p ∈ Finset.Icc 1 (q - 2), ∏ s : Fin 3, ![run.W.CW * run.sig p,
        run.W.Cvth * run.s q,
          (1 + run.eps) * run.W.Cvth * run.s (p + 1) + (1 + run.eps) * run.W.Cvth *
            run.s (p + 1)] s)
      (Ladder.ofFn run.X (fun j ↦ ∑ p ∈ Finset.Icc 1 (q - 2), run.ampOld l p q j) l) :=
    hsum.ladder_congrL
      (Ladder.WF_ofFn (fun j _ ↦ Finset.sum_nonneg fun p _ ↦ run.ampOld_nonneg H l p q j)
        (fun j _ ↦ H.X_pos j))
      (fun k ↦ Ladder.L_lsum_ofFn _ _ _ _ _)
  have hV := (htop.neg).sub_same hsum'
  refine (hV.ladder_congrL (Ladder.WF_ofFn (fun j _ ↦ run.ampV_nonneg H l q j)
      (fun j _ ↦ H.X_pos j))
    (fun k ↦ Ladder.L_append_ofFn _ _ _ _ _)).congr (fun t _ ↦ ?_) |>.resize (fun t ht ↦ ?_)
  · simp only [Vtheta, prod_fin_three]
  · have := hV.size t ht
    simp only [prod_fin_three] at this
    refine this.trans_eq ?_
    rfl

/-- The high-stage inequality of the step: `ampV_j / X_j ≤ r ampE1_j` for `q < j ≤ l`. -/
@[expose] def V1_7_stmt (run : MasterRun) (l q : ℕ) (r : ℝ) : Prop :=
  ∀ j : ℕ, q < j → j ≤ l → run.ampV l q j / run.X j ≤ r * run.ampE1 q j

/-- The low-stage inequality of the step: the size and low amplitudes over `X_q` are at most
`r ampE1_q`. -/
@[expose] def V1_8_stmt (run : MasterRun) (l q : ℕ) (r : ℝ) : Prop :=
  (run.SV q + ∑ j ∈ Finset.range (q + 1), run.ampV l q j) / run.X q ≤ r * run.ampE1 q q

/-- The smallness of the size bounds that the composition rule needs. -/
@[expose] def V1SmallStmt (run : MasterRun) (l q : ℕ) : Prop :=
  2 * run.T1 l q ≤ 1 ∧ ∀ p, 1 ≤ p → p + 2 ≤ q → 2 * run.T3 l p q ≤ 1

/-- Row `E1` for `ϑ_q` at order `n + 1`, by integrating `Vtheta q`, given the smallness and the two
inequalities with `r ≤ ρ`. -/
private theorem V1_9 {run : MasterRun} {H : run.Facts} {C : CSeq} {n l q : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hl : 1 ≤ l) (hq : 2 ≤ q) (hql : q ≤ l)
    (hsmall : run.V1SmallStmt l q) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ MasterPhi.rho run.phiEnv)
    (h7 : run.V1_7_stmt l q r) (h8 : run.V1_8_stmt l q r) :
    IsLaddered (stepSeq C n (MasterPhi.Phi run.phiEnv .E1 n C)) (n + 1) (run.tIn l) (run.tB l)
      (run.vartheta q) (run.W.Cvth * run.s q) run.X (run.ampE1 q) l := by
  have hV := V1_6 hI hl hq hql hsmall.1 hsmall.2
  have hlow := memE1 hI hl hq hql
  have hX := hV.integrate_ofFn (Xf := run.vartheta q) (fun t ht ↦ H.angle_ode l q hq hql t ht) hql
    (fun j _ ↦ H.X_pos j) (fun i j hij _ ↦ H.X_mono i j hij) hlow.size (fun j ↦ r * run.ampE1 q j)
    (fun j _ ↦ mul_nonneg hr0 (run.ampE1_nonneg H q j)) h8 h7
  refine IsLaddered.of_ladderMem (hlow.splice hX (rho := r) ?_ ?_ ?_)
  · rw [Ladder.L_ofFn_const_mul]
  · intro k _ hkn
    rw [stepSeq_apply_of_le _ _ hkn]
  · rw [stepSeq_apply_succ, CSeq.shift_apply, Nat.add_sub_cancel]
    refine le_trans ?_ (le_max_right _ _)
    have hD : MasterPhi.LeUpTo (CSeq.convN ![C, C.bell, C.bell]) (MasterPhi.E run.phiEnv C) n :=
      MasterPhi.convN3_ingredients_le_E run.phiEnv fun s ↦ by
        fin_cases s
        · exact MasterPhi.le_B run.phiEnv C n
        · exact MasterPhi.bell_le_B run.phiEnv C n
        · exact MasterPhi.bell_le_B run.phiEnv C n
    exact MasterPhi.closing_E1 run.phiEnv hD hr

/-- Row `E1` at order `n + 1` for the master constants' step, given the inequalities at every
stage. -/
theorem V1_assembly (run : MasterRun) (H : run.Facts) (C : CSeq) (n : ℕ)
    (hI : RowsHold (run.rowSystem H) C n) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ MasterPhi.rho run.phiEnv)
    (hsched : ∀ l q, 1 ≤ l → 2 ≤ q → q ≤ l →
      run.V1SmallStmt l q ∧ run.V1_7_stmt l q r ∧ run.V1_8_stmt l q r) :
    (run.rowSystem H).Row .E1 (stepSeq C n (MasterPhi.Phi run.phiEnv .E1 n C)) (n + 1) := by
  intro l hl q hq hql
  obtain ⟨hs, h7, h8⟩ := hsched l q hl hq hql
  exact V1_9 hI hl hq hql hs hr0 hr h7 h8

end MasterRun

end AffineCore

end
