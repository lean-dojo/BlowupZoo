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
# Proposition 4.11, row E2: small couplings

For `2 ≤ q ≤ l`, `4 T1 l q ≤ 1` and the angle couplings satisfy the same bound
(`CovectorLogSmallnessStatement.proof`), since each is at most `ε gauge^4` and `ε gauge^8 ≤ 1`.
-/

public section

noncomputable section
open Set

namespace AffineCore

namespace CovectorLogSmallnessStatement

open Ladders TimeRegularity MasterRun

/-- A size at most `ε gauge^4` satisfies `4 T ≤ 1`. -/
private theorem four_mul_le_one (run : MasterRun) (H : run.Facts) {T : ℝ}
    (hT : T ≤ run.eps * (MasterPhi.gauge run.phiEnv * MasterPhi.gauge run.phiEnv *
      (MasterPhi.gauge run.phiEnv * MasterPhi.gauge run.phiEnv))) : 4 * T ≤ 1 := by
  have hg2 : 2 ≤ MasterPhi.gauge run.phiEnv := MasterPhi.two_le_gauge _
  set g := MasterPhi.gauge run.phiEnv
  have he := H.eps_nonneg
  have hg1 : 1 ≤ g := by linarith
  have hg0 : 0 ≤ g := by linarith
  have h4 : (4 : ℝ) ≤ g * g := by nlinarith
  have hε8 : run.eps * g ^ 8 ≤ 1 := H.eps_gauge
  have hgg : 1 ≤ g * g := one_le_mul_of_one_le_of_one_le hg1 hg1
  have hM : 0 ≤ run.eps * (g * g * (g * g)) :=
    mul_nonneg he (mul_nonneg (mul_nonneg hg0 hg0) (mul_nonneg hg0 hg0))
  calc 4 * T ≤ 4 * (run.eps * (g * g * (g * g))) := mul_le_mul_of_nonneg_left hT (by norm_num)
    _ ≤ (g * g) * (run.eps * (g * g * (g * g))) := mul_le_mul_of_nonneg_right h4 hM
    _ ≤ (g * g) * (run.eps * (g * g * (g * g))) * (g * g) :=
        le_mul_of_one_le_right (mul_nonneg (mul_nonneg hg0 hg0) hM) hgg
    _ = run.eps * g ^ 8 := by ring
    _ ≤ 1 := hε8

end CovectorLogSmallnessStatement

open Ladders TimeRegularity MasterRun AffineCore.CovectorLogSmallnessStatement in
/-- The leaf `V2_small` of Proposition 4.11 for every readout run. -/
theorem CovectorLogSmallnessStatement.proof : CovectorLogSmallnessStatement := by
  intro run H l q _ hq _
  obtain ⟨hCWg, hCvg, hcsg⟩ :
      run.W.CW ≤ MasterPhi.gauge run.phiEnv ∧ run.W.Cvth ≤ MasterPhi.gauge run.phiEnv ∧
        TimeRegularity.cSharpTheta run.W ≤ MasterPhi.gauge run.phiEnv :=
          AffineCore.CovectorLogHighStageStatement.letters_le_gauge run.phiEnv
  set g := MasterPhi.gauge run.phiEnv
  have hg2 : 2 ≤ g := MasterPhi.two_le_gauge _
  have hehalf := H.eps_le_half
  have h1g : 1 + 2 * run.eps ≤ g := by linarith
  have hg0 : 0 ≤ g := by linarith
  have he := H.eps_nonneg
  have hCv := run.Cvth_nonneg H
  have hcs : 0 ≤ TimeRegularity.cSharpTheta run.W := run.cSharpTheta_nonneg H
  have h1e : 0 ≤ 1 + 2 * run.eps := by linarith
  refine ⟨four_mul_le_one run H ?_, fun p hp hpq ↦ four_mul_le_one run H ?_⟩
  · have hs := H.s_nonneg q
    have hsε := H.s_le_eps q hq
    have hsum := run.sum_ampE1_le H (by omega : 1 ≤ q) l
    have hb : run.W.Cvth + (1 + 2 * run.eps) ≤ g * g := by nlinarith
    refine (hatS_le (T := run.s q * (run.W.Cvth + (1 + 2 * run.eps))) (by nlinarith) ?_).trans ?_
    · rw [Ladder.ampSum_ofFn]; nlinarith
    · calc run.s q * (run.W.Cvth + (1 + 2 * run.eps)) ≤ run.eps * (g * g) :=
            mul_le_mul hsε hb (by linarith) he
        _ ≤ run.eps * (g * g * (g * g)) := by
            apply mul_le_mul_of_nonneg_left _ he
            nlinarith [one_le_mul_of_one_le_of_one_le (by linarith : (1 : ℝ) ≤ g)
                (by linarith : (1 : ℝ) ≤ g)]
  · have hs := H.s_nonneg (p + 1)
    have hsε := H.s_le_eps (p + 1) (by omega)
    have hsum := AffineCore.CovectorLogHighStageStatement.sum_ampE7theta_le run H hp hpq l
    have he1 : 1 + run.eps ≤ (1 + 2 * run.eps) * (1 + 2 * run.eps) := by nlinarith
    have hb1 : (1 + 2 * run.eps) * (1 + 2 * run.eps) ≤ g * g := mul_le_mul h1g h1g h1e hg0
    have hb2 : run.W.Cvth + TimeRegularity.cSharpTheta run.W ≤ g * g := by nlinarith
    refine (hatS_le (T := run.s (p + 1) *
        ((1 + 2 * run.eps) * (1 + 2 * run.eps) * (run.W.Cvth + TimeRegularity.cSharpTheta run.W)))
      ?_ ?_).trans ?_
    · have : (1 + run.eps) * run.W.Cvth ≤ (1 + 2 * run.eps) * (1 + 2 * run.eps) *
          (run.W.Cvth + TimeRegularity.cSharpTheta run.W) :=
        mul_le_mul he1 (le_add_of_nonneg_right hcs) hCv (mul_nonneg h1e h1e)
      nlinarith
    · rw [Ladder.ampSum_ofFn]
      have : TimeRegularity.cSharpTheta run.W *
          (run.s (p + 1) * ((1 + 2 * run.eps) * (1 + 2 * run.eps))) ≤
          run.s (p + 1) * ((1 + 2 * run.eps) * (1 + 2 * run.eps) *
            (run.W.Cvth + TimeRegularity.cSharpTheta run.W)) := by
        nlinarith [mul_nonneg hs (mul_nonneg (mul_nonneg h1e h1e) hCv)]
      linarith
    · calc run.s (p + 1) * ((1 + 2 * run.eps) * (1 + 2 * run.eps) *
          (run.W.Cvth + TimeRegularity.cSharpTheta run.W))
          ≤ run.eps * ((g * g) * (g * g)) :=
            mul_le_mul hsε (mul_le_mul hb1 hb2 (by positivity) (mul_nonneg hg0 hg0))
              (by positivity) he
        _ = run.eps * (g * g * (g * g)) := by ring

end AffineCore

end
