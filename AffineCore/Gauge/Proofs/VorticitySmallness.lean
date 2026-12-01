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

/-!
# Proposition 4.11, row E4: the tilts are small

For a landed layer `p < l`, twice the laddered size of its tilt is at most `1` on both phases
(`VorticitySmallnessStatement.proof`). Each size is at most `6 G ε` with `G` the letter gauge and
`ε G^8 ≤ 1`.
-/

public section

noncomputable section
open Set

namespace AffineCore

namespace VorticitySmallnessStatement

open MasterRun Ladders TimeRegularity

/-- `2 x ≤ 1` from `x ≤ 6 G e`, `G ≥ 2` and `e G^8 ≤ 1`. -/
private theorem V3_small_two_mul_le_one {g e x : ℝ} (hg : 2 ≤ g) (he : 0 ≤ e) (heg : e * g ^ 8 ≤ 1)
    (hx : x ≤ 6 * (g * e)) : 2 * x ≤ 1 := by
  have hg0 : 0 ≤ g := zero_le_two.trans hg
  have hge : 0 ≤ g * e := mul_nonneg hg0 he
  have h7 : (2 : ℝ) ^ 7 ≤ g ^ 7 := pow_le_pow_left₀ zero_le_two hg 7
  calc 2 * x ≤ 2 ^ 7 * (g * e) := by linarith
    _ ≤ g ^ 7 * (g * e) := mul_le_mul_of_nonneg_right h7 hge
    _ = e * g ^ 8 := by ring
    _ ≤ 1 := heg

/-- The letter gauge is at least `2` and dominates `C_ϑ`, `|C_φ|` and `cSharpTheta`. -/
private theorem V3_small_gauge_bounds (run : MasterRun) :
    2 ≤ letterGauge run.W run.A run.P ∧ run.W.Cvth ≤ letterGauge run.W run.A run.P ∧
      |run.W.Cphi| ≤ letterGauge run.W run.A run.P ∧
        TimeRegularity.cSharpTheta run.W ≤ letterGauge run.W run.A run.P := by
  have h1 := MasterPhi.le_one_add_sq run.W.Cvth
  have h2 := MasterPhi.le_one_add_sq |run.W.Cphi|
  rw [sq_abs] at h2
  have hCvth : run.W.Cvth ≤ letterGauge run.W run.A run.P := by
    unfold letterGauge TimeRegularity.letterGauge; nlinarith [h1]
  refine ⟨MasterPhi.two_le_gauge run.phiEnv, hCvth, ?_, ?_⟩
  · unfold letterGauge TimeRegularity.letterGauge; nlinarith [h2]
  · unfold TimeRegularity.cSharpTheta; exact hCvth

/-- The weights `ampAt l x` concentrated at stage `l` sum to `x`. -/
theorem V3_small_sum_ampAt (l : ℕ) (x : ℝ) : ∑ j ∈ Finset.range (l + 1), ampAt l x j = x := by
  simp [ampAt]

/-- `V3SmallStmt l p` for a gauge `g` with `g ≥ 2`, `ε g^8 ≤ 1` and the letter bounds. -/
private theorem V3_small_core {run : MasterRun} (H : run.Facts) {l p : ℕ} (hp : 1 ≤ p)
    (hpl : p + 1 ≤ l)
    {g : ℝ} (hg : 2 ≤ g) (heg : run.eps * g ^ 8 ≤ 1)
    (hCphi : |run.W.Cphi| ≤ g) (hTh : TimeRegularity.cSharpTheta run.W ≤ g) :
    run.V3SmallStmt l p := by
  have hCvth : run.W.Cvth ≤ g := by assumption
  have hl : 2 ≤ l := by omega
  have he := H.eps_nonneg
  have he1 := H.eps_le_one
  have hg0 : 0 ≤ g := zero_le_two.trans hg
  have hg1 : 1 ≤ g := one_le_two.trans hg
  have hge : 0 ≤ g * run.eps := mul_nonneg hg0 he
  have heg1 : run.eps ≤ g * run.eps := by
    calc run.eps = 1 * run.eps := (one_mul _).symm
      _ ≤ g * run.eps := mul_le_mul_of_nonneg_right hg1 he
  have hs : run.s (p + 1) ≤ run.eps := H.s_le_eps (p + 1) (by omega)
  have hes : (1 + run.eps) * run.s (p + 1) ≤ 2 * run.eps := by
    calc (1 + run.eps) * run.s (p + 1) ≤ (1 + run.eps) * run.eps :=
          mul_le_mul_of_nonneg_left hs (by linarith)
      _ ≤ (1 + 1) * run.eps := mul_le_mul_of_nonneg_right (by linarith) he
      _ = 2 * run.eps := by ring
  have hes4 : (1 + 4 * run.eps) * run.s (p + 1) ≤ 5 * run.eps := by
    calc (1 + 4 * run.eps) * run.s (p + 1) ≤ (1 + 4 * run.eps) * run.eps :=
          mul_le_mul_of_nonneg_left hs (by linarith)
      _ ≤ (1 + 4 * 1) * run.eps := mul_le_mul_of_nonneg_right (by linarith) he
      _ = 5 * run.eps := by ring
  have hB : (1 + run.eps) * run.W.Cvth * run.s (p + 1) ≤ 2 * (g * run.eps) := by
    calc (1 + run.eps) * run.W.Cvth * run.s (p + 1) =
          run.W.Cvth * ((1 + run.eps) * run.s (p + 1)) := by ring
      _ ≤ g * (2 * run.eps) := mul_le_mul hCvth hes (mul_nonneg (by linarith) (H.s_nonneg _)) hg0
      _ = 2 * (g * run.eps) := by ring
  have hT : ∀ k, p < k → ∑ j ∈ Finset.range (l + 1), run.ampE7theta p k j ≤ 5 * (g * run.eps) := by
    intro k hpk
    calc ∑ j ∈ Finset.range (l + 1), run.ampE7theta p k j
        ≤ TimeRegularity.cSharpTheta run.W * ((1 + 4 * run.eps) * run.s (p + 1)) :=
          run.sum_ampE7theta_le H (l := l) hp hpk
      _ ≤ g * (5 * run.eps) :=
          mul_le_mul hTh hes4 (mul_nonneg (by linarith) (H.s_nonneg _)) hg0
      _ = 5 * (g * run.eps) := by ring
  refine ⟨V3_small_two_mul_le_one hg he heg (hatS_le ?_ ?_),
      V3_small_two_mul_le_one hg he heg (hatS_le ?_ ?_)⟩
  · have h1 : (if 3 ≤ l then run.eps * run.s l else 0) ≤ g * run.eps := by
      split_ifs with h3
      · calc run.eps * run.s l ≤ run.eps * run.eps := mul_le_mul_of_nonneg_left (H.s_le_eps l hl) he
          _ ≤ 1 * run.eps := mul_le_mul_of_nonneg_right he1 he
          _ ≤ g * run.eps := mul_le_mul_of_nonneg_right hg1 he
      · exact hge
    have h2 : (if p + 1 < l then (1 + run.eps) * run.W.Cvth * run.s (p + 1) else 0) ≤
        2 * (g * run.eps) := by
      split_ifs
      · exact hB
      · linarith
    unfold sizePhiGB
    linarith
  · have h1 : ∑ j ∈ Finset.range (l + 1), (if 3 ≤ l then ampAt l (run.s l) j else 0) ≤
        g * run.eps := by
      by_cases h3 : 3 ≤ l
      · simp only [ite_eq_left h3, V3_small_sum_ampAt]
        exact (H.s_le_eps l hl).trans heg1
      · simp only [ite_eq_right h3, Finset.sum_const_zero]
        exact hge
    have h2 : ∑ j ∈ Finset.range (l + 1), (if p + 1 < l then run.ampE7theta p (l - 1) j else 0) ≤
        5 * (g * run.eps) := by
      by_cases h4 : p + 1 < l
      · simp only [ite_eq_left h4]
        exact hT (l - 1) (by omega)
      · simp only [ite_eq_right h4, Finset.sum_const_zero]
        linarith
    rw [Ladder.ampSum_ofFn]
    simp only [ampPhiGB, Finset.sum_add_distrib]
    linarith
  · have h1 : run.W.Cphi * run.varpi l ≤ g * run.eps := by
      calc run.W.Cphi * run.varpi l ≤ |run.W.Cphi| * run.varpi l :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (H.varpi_nonneg l)
        _ ≤ g * run.eps := mul_le_mul hCphi (H.varpi_le_eps l hl) (H.varpi_nonneg l) hg0
    unfold sizePhiS
    linarith
  · have h1 : ∑ j ∈ Finset.range (l + 1),
        ampAt l (steerWeight run.P.cLam run.P.sStar run.varpi l) j ≤
        g * run.eps := by
      rw [V3_small_sum_ampAt]
      exact (H.steer_le_eps l hl).trans heg1
    have h2 := hT l (by omega)
    rw [Ladder.ampSum_ofFn]
    simp only [ampPhiS, Finset.sum_add_distrib]
    linarith

end VorticitySmallnessStatement

/-- The leaf `V3_small` of Proposition 4.11 for every readout run. -/
theorem VorticitySmallnessStatement.proof : VorticitySmallnessStatement := by
  intro run H l p hl hp hpl
  obtain ⟨hg, hCvth, hCphi, hTh⟩ := AffineCore.VorticitySmallnessStatement.V3_small_gauge_bounds run
  exact AffineCore.VorticitySmallnessStatement.V3_small_core H hp hpl hg H.eps_gauge
      hCphi hTh

end AffineCore

end
