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
# Proposition 4.11, row E2: the ladder of the right side

Under the induction hypothesis and small couplings (`4 T1 ≤ 1` and the same for the angle terms),
the right side `Vrho q` of the equation of `ρ_q` lies in the ladder class to order `n` with size
`SVrho q` and weights `ampVrho` (`CovectorLogRhsMemberStatement.proof`). It is a sum of products,
and the product rule for ladders `v23_mul_ofFn` bounds each.
-/

public section

noncomputable section
open Set

namespace AffineCore

namespace CovectorLogRhsMemberStatement

open Ladders TimeRegularity MasterRun

/-- Product rule for ladders: the product of two laddered functions is laddered with constants the
convolution of the two constant sequences, size the product of the sizes, and weights the cross
combination of the weights by the sizes `Tf`, `Tg`. -/
private theorem v23_mul_ofFn {C D : CSeq} {n : ℕ} {a b : ℝ} {f g : ℝ → ℝ} {Sf Sg : ℝ} (Tf Tg : ℝ)
    {X : ℕ → ℝ} {l : ℕ} {af ag : ℕ → ℝ}
    (hf : LadderMem C n a b f Sf (Ladder.ofFn X af l))
    (hg : LadderMem D n a b g Sg (Ladder.ofFn X ag l))
    (hX : ∀ j ≤ l, 0 < X j) (hTf : hatS Sf (Ladder.ofFn X af l) ≤ Tf)
    (hTg : hatS Sg (Ladder.ofFn X ag l) ≤ Tg) :
    LadderMem (CSeq.convN ![C, D]) n a b (fun t ↦ f t * g t) (Sf * Sg)
      (Ladder.ofFn X
        (fun j ↦ ∑ s : Fin 2, (∏ s' ∈ Finset.univ.erase s, ![Tf, Tg] s') * ![af, ag] s j) l) := by
  have h := LadderMem.prod_ofFn (Cs := ![C, D]) (fs := ![f, g]) (Ss := ![Sf, Sg])
    (Ts := ![Tf, Tg]) (as := ![af, ag]) (X := X) (l := l) (n := n) (a := a) (b := b) ?_ hX ?_
  · have esize : (∏ s : Fin 2, ![Sf, Sg] s) = Sf * Sg := by simp [Fin.prod_univ_two]
    rw [esize] at h
    exact h.congr fun t _ ↦ by simp [Fin.prod_univ_two]
  · intro s
    fin_cases s
    · exact hf
    · exact hg
  · intro s
    fin_cases s
    · exact hTf
    · exact hTg

/-- The weights `ampVrho` are nonnegative. -/
private theorem v23_ampVrho_nonneg (run : MasterRun) (H : run.Facts) (l q j : ℕ) :
    0 ≤ run.ampVrho l q j := by
  have hT21 : 0 ≤ run.T21 l q :=
    hatS_nonneg_of (mul_nonneg zero_le_two (mul_nonneg (run.Cvth_nonneg H) (H.s_nonneg q))) _
  have hT22 : ∀ p, 0 ≤ run.T22 l p q := fun p ↦
    hatS_nonneg_of (mul_nonneg zero_le_two (mul_nonneg
      (mul_nonneg (add_nonneg zero_le_one H.eps_nonneg) (run.Cvth_nonneg H)) (H.s_nonneg _))) _
  unfold ampVrho
  refine mul_nonneg (by norm_num) (add_nonneg ?_ (Finset.sum_nonneg fun p _ ↦ ?_))
  · refine Finset.sum_nonneg fun s _ ↦ mul_nonneg (Finset.prod_nonneg fun s' _ ↦ ?_) ?_
    · fin_cases s' <;> simp [run.TOm_nonneg H, hT21]
    · fin_cases s <;> simp [run.ampE4_nonneg H, run.ampE1_nonneg H]
  · refine Finset.sum_nonneg fun s _ ↦ mul_nonneg (Finset.prod_nonneg fun s' _ ↦ ?_) ?_
    · fin_cases s' <;> simp [run.TOm_nonneg H, hT22]
    · fin_cases s <;> simp [run.ampE4_nonneg H, run.ampE7theta_nonneg H]

end CovectorLogRhsMemberStatement

open Ladders TimeRegularity MasterRun AffineCore.CovectorLogRhsMemberStatement in
/-- The leaf `V2_3` of Proposition 4.11 for every readout run. -/
theorem CovectorLogRhsMemberStatement.proof : CovectorLogRhsMemberStatement := by
  intro run H C n l q hI hl hq hql h4T1 h4T2
  have hX : ∀ j ≤ l, 0 < run.X j := fun j _ ↦ H.X_pos j
  have hab := run.tIn_lt_tB H hl
  have htop := v23_mul_ofFn (run.TOm l (q - 1)) (run.T21 l q)
    (memE4 hI hl (p := q - 1) (by omega) (by omega)) (V2_1 hI hq hql h4T1) hX le_rfl le_rfl
  have hold : ∀ p ∈ Finset.Icc 1 (q - 2),
      LadderMem (CSeq.convN ![C, C.bell]) n (run.tIn l) (run.tB l)
        (fun t ↦ run.Omega p t * Real.sin (2 * run.theta p q t))
        (run.W.CW * run.sig p * (2 * ((1 + run.eps) * run.W.Cvth * run.s (p + 1))))
        (Ladder.ofFn run.X (fun j ↦ ∑ s : Fin 2,
          (∏ s' ∈ Finset.univ.erase s, ![run.TOm l p, run.T22 l p q] s') *
            ![run.ampE4 p, fun j ↦ 2 * run.ampE7theta p q j] s j) l) := by
    intro p hp
    have hp1 : 1 ≤ p := (Finset.mem_Icc.1 hp).1
    have hp2 : p + 2 ≤ q := by have := (Finset.mem_Icc.1 hp).2; omega
    exact v23_mul_ofFn (run.TOm l p) (run.T22 l p q) (memE4 hI hl hp1 (by omega))
      (V2_2 hI hql hp1 hp2 (h4T2 p hp1 hp2)) hX le_rfl le_rfl
  have hsum := LadderMem.sum (Cmax := CSeq.convN ![C, C.bell]) hab hold (fun _ _ _ _ _ ↦ le_rfl)
  have hV := (htop.add_same hsum).const_mul_nonneg (c := 1 / 2) (by norm_num)
  refine (hV.ladder_congrL (Ladder.WF_ofFn (fun j _ ↦ v23_ampVrho_nonneg run H l q j) hX)
    (fun k ↦ ?_)).congr (fun t _ ↦ ?_)
  · rw [Ladder.L_scale, Ladder.L_append, Ladder.L_lsum_ofFn, ← Ladder.L_ofFn_add,
      ← Ladder.L_ofFn_const_mul]
    rfl
  · simp only [Vrho, mul_add]

end AffineCore

end
