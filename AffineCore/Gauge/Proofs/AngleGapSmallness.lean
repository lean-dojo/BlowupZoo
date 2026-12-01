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
# Proposition 4.11, row E1: the coupling sizes are small

For `2 ≤ q ≤ l`, the coupling sizes `T1 l q` and `T3 l p q` of the equation of the gap `ϑ_q` satisfy
`2 T1 ≤ 1` and `2 T3 ≤ 1` (`AngleGapSmallnessStatement.proof`). Each is bounded by `G³ ε` with `G`
the letter gauge, and `ε G^8 ≤ 1` by `EpsSmall`.
-/

public section

noncomputable section

namespace AffineCore

namespace AngleGapSmallnessStatement

open MasterRun TimeRegularity

/-- From `G ≥ 2`, `e ≥ 0`, `e G^8 ≤ 1` and `x ≤ G² (G e)`, `2 x ≤ 1`. -/
private theorem v1s_two_mul_le_one {G e x : ℝ} (hG : 2 ≤ G) (he : 0 ≤ e) (heG : e * G ^ 8 ≤ 1)
    (hx : x ≤ G ^ 2 * (G * e)) : 2 * x ≤ 1 := by
  have hG0 : 0 ≤ G := zero_le_two.trans hG
  have hG1 : 1 ≤ G := one_le_two.trans hG
  have hy : 0 ≤ G ^ 2 * (G * e) := mul_nonneg (sq_nonneg G) (mul_nonneg hG0 he)
  have h1 : (1 : ℝ) ≤ (G ^ 2) ^ 2 := one_le_pow₀ (one_le_pow₀ hG1)
  calc 2 * x ≤ 2 * (G ^ 2 * (G * e)) := mul_le_mul_of_nonneg_left hx zero_le_two
    _ ≤ G * (G ^ 2 * (G * e)) := mul_le_mul_of_nonneg_right hG hy
    _ = (G ^ 2) ^ 2 * e := by ring
    _ ≤ ((G ^ 2) ^ 2) ^ 2 * e := mul_le_mul_of_nonneg_right (le_self_pow₀ h1 two_ne_zero) he
    _ = e * G ^ 8 := by ring
    _ ≤ 1 := heG

/-- A quantity at most `G e` is at most `G² (G e)` for `G ≥ 2`. -/
private theorem v1s_le_bound_of_le {G e a : ℝ} (hG : 2 ≤ G) (he : 0 ≤ e) (ha : a ≤ G * e) :
    a ≤ G ^ 2 * (G * e) :=
  ha.trans (le_mul_of_one_le_left (mul_nonneg (zero_le_two.trans hG) he)
    (one_le_pow₀ (one_le_two.trans hG)))

/-- Two quantities at most `G (G e)` add up to at most `G² (G e)` for `G ≥ 2`. -/
private theorem v1s_add_le_bound {G e a b : ℝ} (hG : 2 ≤ G) (he : 0 ≤ e) (ha : a ≤ G * (G * e))
    (hb : b ≤ G * (G * e)) : a + b ≤ G ^ 2 * (G * e) := by
  have hG0 : 0 ≤ G := zero_le_two.trans hG
  have h2 : 0 ≤ G * (G * e) := mul_nonneg hG0 (mul_nonneg hG0 he)
  calc a + b ≤ 2 * (G * (G * e)) := by linarith
    _ ≤ G * (G * (G * e)) := mul_le_mul_of_nonneg_right hG h2
    _ = G ^ 2 * (G * e) := by ring

/-- The letter gauge is at least `2`. -/
private theorem v1s_two_le_letterGauge (W : StageWindows) (A : Letters) (P : DesignParams) :
    2 ≤ letterGauge W A P := by
  have h : 0 ≤ letterGauge W A P - 2 := by
    dsimp only [AffineCore.letterGauge, TimeRegularity.letterGauge]; ring_nf; positivity
  linarith

/-- The window letter `C_ϑ` is at most the letter gauge. -/
private theorem v1s_Cvth_le_letterGauge (W : StageWindows) (A : Letters) (P : DesignParams) :
    W.Cvth ≤ letterGauge W A P := by
  refine (MasterPhi.le_one_add_sq W.Cvth).trans ?_
  have h : 0 ≤ letterGauge W A P - 1 - W.Cvth ^ 2 := by
    dsimp only [AffineCore.letterGauge, TimeRegularity.letterGauge]; ring_nf; positivity
  linarith

/-- The constant `cSharpTheta` is at most the letter gauge. -/
private theorem v1s_cSharpTheta_le_letterGauge (W : StageWindows) (A : Letters)
    (P : DesignParams) :
    TimeRegularity.cSharpTheta W ≤ letterGauge W A P :=
  v1s_Cvth_le_letterGauge W A P

/-- The size `T1 l q` is at most `G² (G ε)`. -/
private theorem v1s_T1_le (run : MasterRun) (H : run.Facts) (l q : ℕ) (hq : 2 ≤ q) :
    run.T1 l q ≤ letterGauge run.W run.A run.P ^ 2 *
      (letterGauge run.W run.A run.P * run.eps) := by
  have hG := v1s_two_le_letterGauge run.W run.A run.P
  have hsq : run.s q ≤ run.eps := H.s_le_eps q hq
  unfold T1
  refine hatS_le ?_ ?_
  · exact v1s_le_bound_of_le hG H.eps_nonneg
      (mul_le_mul_of_nonneg (v1s_Cvth_le_letterGauge _ _ _) hsq (run.Cvth_nonneg H) H.eps_nonneg)
  · rw [Ladder.ampSum_ofFn]
    refine v1s_le_bound_of_le hG H.eps_nonneg
      ((run.sum_ampE1_le H (q := q) (by omega) l).trans ?_)
    rw [mul_comm (letterGauge _ _ _)]
    exact mul_le_mul hsq (by linarith [H.eps_le_half]) (by linarith [H.eps_nonneg])
      H.eps_nonneg

/-- The size `T3 l p q` is at most `G² (G ε)`. -/
private theorem v1s_T3_le (run : MasterRun) (H : run.Facts) (l p q : ℕ) (hp : 1 ≤ p)
    (hpq : p + 2 ≤ q) :
    run.T3 l p q ≤ letterGauge run.W run.A run.P ^ 2 *
      (letterGauge run.W run.A run.P * run.eps) := by
  have hG := v1s_two_le_letterGauge run.W run.A run.P
  have hsp : run.s (p + 1) ≤ run.eps := H.s_le_eps (p + 1) (by omega)
  have h1e : 1 + run.eps ≤ letterGauge run.W run.A run.P := by linarith [H.eps_le_one]
  have h1e0 : 0 ≤ 1 + run.eps := by linarith [H.eps_nonneg]
  have hes : (1 + run.eps) * run.s (p + 1) ≤ letterGauge run.W run.A run.P * run.eps :=
    mul_le_mul_of_nonneg h1e hsp h1e0 H.eps_nonneg
  have hes0 : 0 ≤ (1 + run.eps) * run.s (p + 1) := mul_nonneg h1e0 (H.s_nonneg _)
  have h4e : 1 + 4 * run.eps ≤ letterGauge run.W run.A run.P := by linarith [H.eps_le_inv]
  have h4e0 : 0 ≤ 1 + 4 * run.eps := by linarith [H.eps_nonneg]
  have hes4 : (1 + 4 * run.eps) * run.s (p + 1) ≤ letterGauge run.W run.A run.P * run.eps :=
    mul_le_mul_of_nonneg h4e hsp h4e0 H.eps_nonneg
  have hes40 : 0 ≤ (1 + 4 * run.eps) * run.s (p + 1) := mul_nonneg h4e0 (H.s_nonneg _)
  have hsize : (1 + run.eps) * run.W.Cvth * run.s (p + 1) ≤
      letterGauge run.W run.A run.P *
        (letterGauge run.W run.A run.P * run.eps) := by
    rw [mul_comm (1 + run.eps), mul_assoc]
    exact mul_le_mul_of_nonneg (v1s_Cvth_le_letterGauge _ _ _) hes (run.Cvth_nonneg H)
      (hes0.trans hes)
  have hamp : ∀ k, p < k → ∑ j ∈ Finset.range (l + 1), run.ampE7theta p k j ≤
      letterGauge run.W run.A run.P * (letterGauge run.W run.A run.P * run.eps) :=
    fun k hk ↦ (run.sum_ampE7theta_le H (l := l) hp hk).trans
      (mul_le_mul_of_nonneg (v1s_cSharpTheta_le_letterGauge _ _ _) hes4 (run.cSharpTheta_nonneg H)
        (hes40.trans hes4))
  unfold T3
  refine hatS_le (v1s_add_le_bound hG H.eps_nonneg hsize hsize) ?_
  rw [Ladder.ampSum_ofFn]
  unfold ampF3
  rw [Finset.sum_add_distrib]
  exact v1s_add_le_bound hG H.eps_nonneg (hamp q (by omega)) (hamp (q - 1) (by omega))

end AngleGapSmallnessStatement

/-- The leaf `V1_small` of Proposition 4.11: `2 T1 ≤ 1` and `2 T3 ≤ 1` for every readout run. -/
theorem AngleGapSmallnessStatement.proof : AngleGapSmallnessStatement := by
  intro run H l q _ hq _
  have hG := AngleGapSmallnessStatement.v1s_two_le_letterGauge run.W run.A run.P
  exact ⟨AngleGapSmallnessStatement.v1s_two_mul_le_one hG H.eps_nonneg H.eps_gauge
      (AngleGapSmallnessStatement.v1s_T1_le run H l q hq),
    fun p hp hpq ↦
      AngleGapSmallnessStatement.v1s_two_mul_le_one hG H.eps_nonneg H.eps_gauge
        (AngleGapSmallnessStatement.v1s_T3_le run H l p q hp hpq)⟩

end AffineCore

end
