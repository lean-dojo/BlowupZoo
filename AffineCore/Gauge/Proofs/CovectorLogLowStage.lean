/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Leaves.R06
import AffineCore.Gauge.Proofs.CovectorLogHighStage

/-!
# Proposition 4.11, row E2: the weights on the diagonal

At `j = q`, the size `SVrho q` plus the weights `∑_{j ≤ q} ampVrho l q j`, divided by `X_q`, is at
most `ρ` times the E2 weight `ampE2 q q` (`CovectorLogLowStageStatement.proof`). The numerator is at
most `gauge^8 Γ_q` (`v28_low_le`).
-/

public section

noncomputable section
open Set

namespace AffineCore

namespace CovectorLogLowStageStatement

open Ladders TimeRegularity MasterRun

/-- The numerator `SVrho q + ∑_{j ≤ q} ampVrho l q j` is at most `gauge^8 Γ_q`. -/
private theorem v28_low_le (run : MasterRun) (H : run.Facts) (l q : ℕ) (hq : 2 ≤ q) :
    run.SVrho q + ∑ j ∈ Finset.range (q + 1), run.ampVrho l q j ≤
      MasterPhi.gauge run.phiEnv ^ 8 * run.Gam q := by
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = MasterPhi.gauge run.phiEnv := ⟨_, rfl⟩
  rw [← hGdef]
  obtain ⟨hCW, hCv, hcT⟩ : run.W.CW ≤ MasterPhi.gauge run.phiEnv ∧
      run.W.Cvth ≤ MasterPhi.gauge run.phiEnv ∧
      TimeRegularity.cSharpTheta run.W ≤ MasterPhi.gauge run.phiEnv :=
    AffineCore.CovectorLogHighStageStatement.letters_le_gauge run.phiEnv
  rw [← hGdef] at hCW hCv hcT
  have hG2 : 2 ≤ G := hGdef ▸ MasterPhi.two_le_gauge _
  have hG0 : 0 ≤ G := by linarith
  have hG1 : 1 ≤ G := by linarith
  have he0 := H.eps_nonneg
  have he1 := H.eps_le_one
  have h1e : 1 + run.eps ≤ G := by linarith
  have heh := H.eps_le_half
  have hei := H.eps_le_inv
  have h1e2 : 1 + 2 * run.eps ≤ G := by linarith
  have h1e20 : 0 ≤ 1 + 2 * run.eps := by linarith
  have h1e4 : 1 + 4 * run.eps ≤ G := by linarith
  have hCv0 := run.Cvth_nonneg H
  have hs := H.s_nonneg
  have hσ : ∀ k, 0 ≤ run.sig k := fun k ↦ (H.sig_pos k).le
  have hΓ := H.Gam_nonneg q
  have hsq0 : 0 ≤ run.s q := hs q
  have hU : run.s q * run.sig (q - 1) ≤ G * run.Gam q :=
    (H.s_sig_le_Gam q hq).trans (mul_le_mul_of_nonneg_right h1e2 hΓ)
  have hU0 : 0 ≤ run.s q * run.sig (q - 1) := mul_nonneg (hs _) (hσ _)
  have hP : ∑ p ∈ Finset.Icc 1 (q - 2), run.sig p * run.s (p + 1) ≤ G * run.Gam q := by
    rcases Nat.lt_or_ge 2 q with h3 | h2
    · have h3' : 3 ≤ q := h3
      calc ∑ p ∈ Finset.Icc 1 (q - 2), run.sig p * run.s (p + 1)
          ≤ (1 + 2 * run.eps) * (run.s (q - 1) * run.sig (q - 2)) := H.sig_s_sum_le q h3'
        _ ≤ (1 + 2 * run.eps) * (run.eps * run.Gam q) :=
            mul_le_mul_of_nonneg_left (H.frak_s_le q h3') h1e20
        _ ≤ G * run.Gam q := by
            refine mul_le_mul h1e2 ?_ (mul_nonneg he0 hΓ) hG0
            nlinarith
    · have hq2 : q = 2 := le_antisymm h2 hq
      subst hq2
      simp only [Nat.reduceSub, show Finset.Icc 1 0 = ∅ from rfl, Finset.sum_empty]
      exact mul_nonneg hG0 hΓ
  have hP0 : 0 ≤ ∑ p ∈ Finset.Icc 1 (q - 2), run.sig p * run.s (p + 1) :=
    Finset.sum_nonneg fun p _ ↦ mul_nonneg (hσ _) (hs _)
  have hTOm : ∀ p, run.TOm l p ≤ G * run.sig p := fun p ↦
    hatS_le (mul_le_mul_of_nonneg_right hCW (hσ p))
      (by rw [Ladder.ampSum_ofFn]
          exact (CovectorLogHighStageStatement.sum_ampE4_le run H p l).trans
              (mul_le_mul_of_nonneg_right h1e2 (hσ p)))
  have hT21 : run.T21 l q ≤ G ^ 2 * run.s q := by
    refine hatS_le ?_ ?_
    · calc 2 * (run.W.Cvth * run.s q) = 2 * run.W.Cvth * run.s q := by ring
        _ ≤ G * G * run.s q := by gcongr
        _ = G ^ 2 * run.s q := by ring
    · rw [Ladder.ampSum_ofFn, ← Finset.mul_sum]
      calc 2 * ∑ j ∈ Finset.range (l + 1), run.ampE1 q j ≤ 2 * ((1 + 2 * run.eps) * run.s q) :=
            mul_le_mul_of_nonneg_left
              ((run.sum_ampE1_le H (q := q) (by omega) l).trans_eq (mul_comm _ _)) zero_le_two
        _ = 2 * (1 + 2 * run.eps) * run.s q := by ring
        _ ≤ G * G * run.s q := by gcongr
        _ = G ^ 2 * run.s q := by ring
  have hT22 : ∀ p, 1 ≤ p → p < q → run.T22 l p q ≤ G ^ 3 * run.s (p + 1) := by
    intro p hp hpq
    have hsp : 0 ≤ run.s (p + 1) := hs (p + 1)
    refine hatS_le ?_ ?_
    · calc 2 * ((1 + run.eps) * run.W.Cvth * run.s (p + 1))
            = 2 * (1 + run.eps) * run.W.Cvth * run.s (p + 1) := by ring
        _ ≤ G * G * G * run.s (p + 1) := by gcongr
        _ = G ^ 3 * run.s (p + 1) := by ring
    · rw [Ladder.ampSum_ofFn, ← Finset.mul_sum]
      calc 2 * ∑ j ∈ Finset.range (l + 1), run.ampE7theta p q j
            ≤ 2 * (TimeRegularity.cSharpTheta run.W * ((1 + 4 * run.eps) * run.s (p + 1))) :=
            mul_le_mul_of_nonneg_left (run.sum_ampE7theta_le H (l := l) hp hpq)
              zero_le_two
        _ = 2 * TimeRegularity.cSharpTheta run.W * (1 + 4 * run.eps) * run.s (p + 1) := by ring
        _ ≤ G * G * G * run.s (p + 1) := by gcongr
        _ = G ^ 3 * run.s (p + 1) := by ring
  have hA4 : ∑ j ∈ Finset.range (q + 1), run.ampE4 (q - 1) j ≤ G * run.sig (q - 1) :=
    (CovectorLogHighStageStatement.sum_ampE4_le run H (q - 1) q).trans
      (mul_le_mul_of_nonneg_right h1e2 (hσ _))
  have hA1 : ∑ j ∈ Finset.range (q + 1), 2 * run.ampE1 q j ≤ G ^ 2 * run.s q := by
    rw [← Finset.mul_sum]
    calc 2 * ∑ j ∈ Finset.range (q + 1), run.ampE1 q j ≤ 2 * ((1 + 2 * run.eps) * run.s q) :=
          mul_le_mul_of_nonneg_left
            ((run.sum_ampE1_le H (q := q) (by omega) q).trans_eq (mul_comm _ _)) zero_le_two
      _ = 2 * (1 + 2 * run.eps) * run.s q := by ring
      _ ≤ G * G * run.s q := by gcongr
      _ = G ^ 2 * run.s q := by ring
  have hB4 : ∀ p, ∑ j ∈ Finset.range (q + 1), run.ampE4 p j ≤ G * run.sig p := fun p ↦
    (CovectorLogHighStageStatement.sum_ampE4_le run H p q).trans
      (mul_le_mul_of_nonneg_right h1e2 (hσ _))
  have hB7 : ∀ p, 1 ≤ p → p < q →
      ∑ j ∈ Finset.range (q + 1), 2 * run.ampE7theta p q j ≤ G ^ 3 * run.s (p + 1) := by
    intro p hp hpq
    have hsp : 0 ≤ run.s (p + 1) := hs (p + 1)
    rw [← Finset.mul_sum]
    calc 2 * ∑ j ∈ Finset.range (q + 1), run.ampE7theta p q j
          ≤ 2 * (TimeRegularity.cSharpTheta run.W * ((1 + 4 * run.eps) * run.s (p + 1))) :=
          mul_le_mul_of_nonneg_left (run.sum_ampE7theta_le H (l := q) hp hpq)
            zero_le_two
      _ = 2 * TimeRegularity.cSharpTheta run.W * (1 + 4 * run.eps) * run.s (p + 1) := by ring
      _ ≤ G * G * G * run.s (p + 1) := by gcongr
      _ = G ^ 3 * run.s (p + 1) := by ring
  have hA40 : 0 ≤ ∑ j ∈ Finset.range (q + 1), run.ampE4 (q - 1) j :=
    Finset.sum_nonneg fun j _ ↦ run.ampE4_nonneg H _ _
  have hA10 : 0 ≤ ∑ j ∈ Finset.range (q + 1), 2 * run.ampE1 q j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg zero_le_two (run.ampE1_nonneg H _ _)
  have hB40 : ∀ p, 0 ≤ ∑ j ∈ Finset.range (q + 1), run.ampE4 p j := fun p ↦
    Finset.sum_nonneg fun j _ ↦ run.ampE4_nonneg H _ _
  have hB70 : ∀ p, 0 ≤ ∑ j ∈ Finset.range (q + 1), 2 * run.ampE7theta p q j := fun p ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg zero_le_two (run.ampE7theta_nonneg H _ _ _)
  have hexp : ∑ j ∈ Finset.range (q + 1), run.ampVrho l q j =
      (1 / 2) * (run.T21 l q * ∑ j ∈ Finset.range (q + 1), run.ampE4 (q - 1) j +
        run.TOm l (q - 1) * ∑ j ∈ Finset.range (q + 1), 2 * run.ampE1 q j) +
      (1 / 2) * ∑ p ∈ Finset.Icc 1 (q - 2),
        (run.T22 l p q * ∑ j ∈ Finset.range (q + 1), run.ampE4 p j +
          run.TOm l p * ∑ j ∈ Finset.range (q + 1), 2 * run.ampE7theta p q j) := by
    have e : ∀ j, run.ampVrho l q j =
        (1 / 2) * (run.T21 l q * run.ampE4 (q - 1) j + run.TOm l (q - 1) * (2 * run.ampE1 q j)) +
        (1 / 2) * ∑ p ∈ Finset.Icc 1 (q - 2),
          (run.T22 l p q * run.ampE4 p j + run.TOm l p * (2 * run.ampE7theta p q j)) := by
      intro j
      simp only [MasterRun.ampVrho, AffineCore.CovectorLogHighStageStatement.fin_two_sum]
      ring
    rw [Finset.sum_congr rfl fun j _ ↦ e j, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_comm]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have htop : run.T21 l q * ∑ j ∈ Finset.range (q + 1), run.ampE4 (q - 1) j +
      run.TOm l (q - 1) * ∑ j ∈ Finset.range (q + 1), 2 * run.ampE1 q j ≤ G ^ 5 * run.Gam q := by
    have hT210 : 0 ≤ G ^ 2 * run.s q := mul_nonneg (pow_nonneg hG0 _) (hs _)
    have hTOm0 : 0 ≤ G * run.sig (q - 1) := mul_nonneg hG0 (hσ _)
    calc run.T21 l q * ∑ j ∈ Finset.range (q + 1), run.ampE4 (q - 1) j +
          run.TOm l (q - 1) * ∑ j ∈ Finset.range (q + 1), 2 * run.ampE1 q j
        ≤ G ^ 2 * run.s q * (G * run.sig (q - 1)) + G * run.sig (q - 1) * (G ^ 2 * run.s q) :=
          add_le_add (mul_le_mul hT21 hA4 hA40 hT210) (mul_le_mul (hTOm _) hA1 hA10 hTOm0)
      _ = 2 * G ^ 3 * (run.s q * run.sig (q - 1)) := by ring
      _ ≤ 2 * G ^ 3 * (G * run.Gam q) := by gcongr
      _ = 2 * G ^ 4 * run.Gam q := by ring
      _ ≤ G * G ^ 4 * run.Gam q := by gcongr
      _ = G ^ 5 * run.Gam q := by ring
  have hold : ∑ p ∈ Finset.Icc 1 (q - 2),
      (run.T22 l p q * ∑ j ∈ Finset.range (q + 1), run.ampE4 p j +
        run.TOm l p * ∑ j ∈ Finset.range (q + 1), 2 * run.ampE7theta p q j) ≤
      G ^ 6 * run.Gam q := by
    calc ∑ p ∈ Finset.Icc 1 (q - 2),
          (run.T22 l p q * ∑ j ∈ Finset.range (q + 1), run.ampE4 p j +
            run.TOm l p * ∑ j ∈ Finset.range (q + 1), 2 * run.ampE7theta p q j)
        ≤ ∑ p ∈ Finset.Icc 1 (q - 2), 2 * G ^ 4 * (run.sig p * run.s (p + 1)) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp1 : 1 ≤ p := (Finset.mem_Icc.1 hp).1
          have hpq : p < q := by have := (Finset.mem_Icc.1 hp).2; omega
          calc run.T22 l p q * ∑ j ∈ Finset.range (q + 1), run.ampE4 p j +
                run.TOm l p * ∑ j ∈ Finset.range (q + 1), 2 * run.ampE7theta p q j
              ≤ G ^ 3 * run.s (p + 1) * (G * run.sig p) + G * run.sig p * (G ^ 3 * run.s (p + 1)) :=
                add_le_add (mul_le_mul (hT22 p hp1 hpq) (hB4 p) (hB40 p)
                  (mul_nonneg (pow_nonneg hG0 _) (hs _)))
                  (mul_le_mul (hTOm p) (hB7 p hp1 hpq) (hB70 p) (mul_nonneg hG0 (hσ _)))
            _ = 2 * G ^ 4 * (run.sig p * run.s (p + 1)) := by ring
      _ = 2 * G ^ 4 * ∑ p ∈ Finset.Icc 1 (q - 2), run.sig p * run.s (p + 1) := by
          rw [Finset.mul_sum]
      _ ≤ 2 * G ^ 4 * (G * run.Gam q) := by gcongr
      _ = 2 * G ^ 5 * run.Gam q := by ring
      _ ≤ G * G ^ 5 * run.Gam q := by gcongr
      _ = G ^ 6 * run.Gam q := by ring
  have hSV : run.SVrho q ≤ G ^ 5 * run.Gam q := by
    have e : run.SVrho q = run.W.CW * run.W.Cvth * (run.s q * run.sig (q - 1)) +
        run.W.CW * run.W.Cvth * (1 + run.eps) *
          ∑ p ∈ Finset.Icc 1 (q - 2), run.sig p * run.s (p + 1) := by
      unfold MasterRun.SVrho
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [e]
    calc run.W.CW * run.W.Cvth * (run.s q * run.sig (q - 1)) +
          run.W.CW * run.W.Cvth * (1 + run.eps) *
            ∑ p ∈ Finset.Icc 1 (q - 2), run.sig p * run.s (p + 1)
        ≤ G * G * (G * run.Gam q) + G * G * G * (G * run.Gam q) := by gcongr
      _ = (G ^ 3 + G ^ 4) * run.Gam q := by ring
      _ ≤ (G * G ^ 4) * run.Gam q := by
          refine mul_le_mul_of_nonneg_right ?_ hΓ
          nlinarith [pow_le_pow_right₀ hG1 (by norm_num : (3 : ℕ) ≤ 4), pow_nonneg hG0 4]
      _ = G ^ 5 * run.Gam q := by ring
  rw [hexp]
  have h5le6 : G ^ 5 ≤ G ^ 6 := pow_le_pow_right₀ hG1 (by norm_num)
  have h6le8 : G ^ 6 * G ≤ G ^ 8 := by
    rw [← pow_succ]; exact pow_le_pow_right₀ hG1 (by norm_num)
  nlinarith [mul_nonneg (pow_nonneg hG0 6) hΓ, mul_nonneg (pow_nonneg hG0 5) hΓ,
    mul_le_mul_of_nonneg_right h6le8 hΓ, mul_le_mul_of_nonneg_right h5le6 hΓ]

end CovectorLogLowStageStatement

open Ladders TimeRegularity MasterRun AffineCore.CovectorLogLowStageStatement in
/-- The leaf `V2_8` of Proposition 4.11 for every readout run. -/
theorem CovectorLogLowStageStatement.proof : CovectorLogLowStageStatement := by
  intro run H l q _ hq _
  have hX := H.X_pos q
  have hσ : run.sig (q - 1) ≠ 0 := (H.sig_pos _).ne'
  have hamp : run.ampE2 q q = run.Gam q / run.X q := by
    unfold MasterRun.ampE2 clockQuot
    rw [ite_eq_left le_rfl, div_self hσ, mul_one]
  unfold MasterRun.V2_8_stmt
  rw [hamp, div_le_iff₀ hX, MasterPhi.rho, mul_assoc, div_mul_cancel₀ _ hX.ne']
  exact v28_low_le run H l q hq

end AffineCore

end
