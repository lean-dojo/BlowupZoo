/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Proofs.FirstSteerPrescriptionMember
import AffineCore.Gauge.Proofs.SteerPrescriptionMember
import AffineCore.Gauge.Proofs.TiltBlend
import AffineCore.Gauge.Proofs.TiltFirstSteer
import AffineCore.Gauge.Proofs.TiltGrowth
import AffineCore.Gauge.Proofs.TiltSteer

/-!
# Proposition 4.11, row E5: the induction step for the tilts

The step of Proposition 4.11 for row E5, the tilts by phase: given every row to order `n` and row E2
for `|ζ|` to order `n + 1`, the tilts are laddered to order `n + 1` on each phase
(`TiltStepStatement.proof`). The previous layer's tilt vanishes in growth and, for `l ≤ 2`, in the
blend (`V5_G`), it follows the blend equation for `l ≥ 3` (`V5_Bl`), and in the steer the new tilt
is the `arcsin` of the prescription `Zsteer e^(-ρ)` (`V5_S1_1`, `V5_S1_2` at the first stage,
`V5_Sl_1`, `V5_Sl` later).
-/

public section

noncomputable section
open Set

namespace AffineCore

namespace TiltStepStatement

open Ladders TimeRegularity MasterRun

/-- `|x| ≤` the letter gauge when the gauge minus `1 + x²` is nonnegative. -/
private theorem V5_le_gauge_of (run : MasterRun) {x : ℝ}
    (h : 0 ≤ letterGauge run.W run.A run.P - (1 + x ^ 2)) :
    |x| ≤ letterGauge run.W run.A run.P := by
  have := MasterPhi.le_one_add_sq |x|
  rw [sq_abs] at this
  linarith

/-- The letters `|H₂|`, `|c_Λ|`, `|ζ_lo⁻¹|`, `|ζ_hi|` and `|C_ϑ|` are at most the letter gauge. -/
private theorem V5_letters_le (run : MasterRun) :
    |run.P.H2| ≤ letterGauge run.W run.A run.P ∧
      |run.P.cLam| ≤ letterGauge run.W run.A run.P ∧
        |run.W.zetaLo⁻¹| ≤ letterGauge run.W run.A run.P ∧
          |run.W.zetaHi| ≤ letterGauge run.W run.A run.P ∧
            |run.W.Cvth| ≤ letterGauge run.W run.A run.P := by
  refine ⟨V5_le_gauge_of run ?_, V5_le_gauge_of run ?_, V5_le_gauge_of run ?_,
      V5_le_gauge_of run ?_,
    V5_le_gauge_of run ?_⟩ <;>
  · unfold letterGauge TimeRegularity.letterGauge; ring_nf; positivity

/-- The smallness that the `arcsin` step needs in the steer of a stage `l ≥ 2`: twice the laddered
size of the prescription times that of `|ζ_l|⁻¹` is at most `1/2`. -/
private theorem V5_steer_small (run : MasterRun) (H : run.Facts) (l : ℕ) (hl : 2 ≤ l) :
    2 * hatS (run.W.zetaHi * (run.W.Cvth + run.eps) * run.s l + run.P.cLam * run.W.zetaHi *
      run.P.H2 * steerWeight run.P.cLam run.P.sStar run.varpi l)
        (Ladder.ofFn run.X (ampAt l ((1 + run.P.cLam * run.W.zetaHi * run.P.H2) *
          steerWeight run.P.cLam run.P.sStar run.varpi l)) l) *
      hatS run.W.zetaLo⁻¹ (Ladder.ofFn run.X (run.ampE2 l) l) ≤ 1 / 2 := by
  obtain ⟨hH2, hcL, hzL, hzH, hCv⟩ := V5_letters_le run
  have hg2 : 2 ≤ letterGauge run.W run.A run.P := MasterPhi.two_le_gauge run.phiEnv
  have heg := H.eps_gauge
  have he0 := H.eps_nonneg
  have he1 := H.eps_le_one
  have hsw0 : 0 ≤ steerWeight run.P.cLam run.P.sStar run.varpi l := run.steerWeight_nonneg H l
  have hsw : steerWeight run.P.cLam run.P.sStar run.varpi l ≤ run.eps := H.steer_le_eps l hl
  have hs : run.s l ≤ run.eps * steerWeight run.P.cLam run.P.sStar run.varpi l :=
    H.s_le_eps_steer l hl
  have hzpos : 0 < run.W.zetaLo⁻¹ := inv_pos.2 H.hW.zetaLo_pos
  have hcH : |run.P.cLam * run.W.zetaHi * run.P.H2| ≤ letterGauge run.W run.A run.P ^ 3 := by
    rw [abs_mul, abs_mul, pow_succ, sq]
    exact mul_le_mul (mul_le_mul hcL hzH (abs_nonneg _) (by linarith)) hH2 (abs_nonneg _)
        (by positivity)
  have hcH' := (le_abs_self (run.P.cLam * run.W.zetaHi * run.P.H2)).trans hcH
  have hA :
      (Ladder.ofFn run.X (ampAt l ((1 + run.P.cLam * run.W.zetaHi * run.P.H2) *
        steerWeight run.P.cLam run.P.sStar run.varpi l)) l).ampSum
      = (1 + run.P.cLam * run.W.zetaHi * run.P.H2) * steerWeight run.P.cLam run.P.sStar
        run.varpi l := by
    rw [Ladder.ampSum_ofFn]; unfold ampAt
    rw [Finset.sum_ite_eq' (Finset.range (l + 1)) l,
        ite_eq_left (Finset.mem_range.2 (Nat.lt_succ_self l))]
  have h1 : hatS (run.W.zetaHi * (run.W.Cvth + run.eps) * run.s l + run.P.cLam * run.W.zetaHi *
      run.P.H2 * steerWeight run.P.cLam run.P.sStar run.varpi l)
      (Ladder.ofFn run.X (ampAt l ((1 + run.P.cLam * run.W.zetaHi * run.P.H2) *
        steerWeight run.P.cLam run.P.sStar run.varpi l)) l) ≤
      (2 * letterGauge run.W run.A run.P ^ 3) * run.eps := by
    have hs0 : 0 ≤ run.s l := H.s_nonneg l
    have hs' : run.s l ≤ run.eps := hs.trans (mul_le_of_le_one_right he0 (hsw.trans he1))
    have hzc : |run.W.zetaHi * (run.W.Cvth + run.eps)| ≤ letterGauge run.W run.A run.P ^ 3 := by
      rw [abs_mul]
      have hce : |run.W.Cvth + run.eps| ≤ letterGauge run.W run.A run.P + 1 :=
        (abs_add_le _ _).trans (by rw [abs_of_nonneg he0]; linarith)
      have hgg : letterGauge run.W run.A run.P * (letterGauge run.W run.A run.P + 1) ≤
          letterGauge run.W run.A run.P ^ 3 :=
        calc letterGauge run.W run.A run.P * (letterGauge run.W run.A run.P + 1)
            ≤ letterGauge run.W run.A run.P * (2 * letterGauge run.W run.A run.P) :=
              mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          _ = 2 * letterGauge run.W run.A run.P ^ 2 := by ring
          _ ≤ letterGauge run.W run.A run.P * letterGauge run.W run.A run.P ^ 2 :=
              mul_le_mul_of_nonneg_right hg2 (by positivity)
          _ = letterGauge run.W run.A run.P ^ 3 := by ring
      exact (mul_le_mul hzH hce (abs_nonneg _) (by linarith)).trans hgg
    have t1 : run.W.zetaHi * (run.W.Cvth + run.eps) * run.s l ≤
        letterGauge run.W run.A run.P ^ 3 * run.eps :=
      ((le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg hs0])).trans
        (mul_le_mul hzc hs' hs0 (by positivity))
    have t2 : run.P.cLam * run.W.zetaHi * run.P.H2 * steerWeight run.P.cLam
        run.P.sStar run.varpi l ≤
        letterGauge run.W run.A run.P ^ 3 * run.eps := mul_le_mul hcH' hsw hsw0 (by positivity)
    have hg31 : 1 ≤ letterGauge run.W run.A run.P ^ 3 := one_le_pow₀ (by linarith)
    refine max_le ?_ ?_
    · linarith
    · rw [hA]; nlinarith
  have h2lo : 0 ≤ hatS run.W.zetaLo⁻¹ (Ladder.ofFn run.X (run.ampE2 l) l) :=
    hzpos.le.trans (le_hatS_left _ _)
  have h2 : hatS run.W.zetaLo⁻¹ (Ladder.ofFn run.X (run.ampE2 l) l) ≤
      letterGauge run.W run.A run.P + 1 := by
    refine max_le ((le_abs_self _).trans hzL |>.trans (by linarith)) ?_
    rw [Ladder.ampSum_ofFn]
    have := H.ampE2_sum_small l l hl le_rfl
    unfold MasterRun.ampE2
    linarith
  have h3 : 2 * hatS (run.W.zetaHi * (run.W.Cvth + run.eps) * run.s l + run.P.cLam * run.W.zetaHi *
      run.P.H2 * steerWeight run.P.cLam run.P.sStar run.varpi l)
        (Ladder.ofFn run.X (ampAt l ((1 + run.P.cLam * run.W.zetaHi * run.P.H2) *
          steerWeight run.P.cLam run.P.sStar run.varpi l)) l) *
      hatS run.W.zetaLo⁻¹ (Ladder.ofFn run.X (run.ampE2 l) l) ≤
      2 * ((2 * letterGauge run.W run.A run.P ^ 3) * run.eps) *
        (letterGauge run.W run.A run.P + 1) := by
    have hb : 0 ≤ (2 * letterGauge run.W run.A run.P ^ 3) * run.eps := by positivity
    nlinarith [mul_le_mul h1 h2 h2lo hb]
  have h16 : (2 : ℝ) ^ 4 ≤ letterGauge run.W run.A run.P ^ 4 := pow_le_pow_left₀ (by norm_num) hg2 4
  have hpoly : 2 * (2 * letterGauge run.W run.A run.P ^ 3) *
      (letterGauge run.W run.A run.P + 1) * 2 ≤
      letterGauge run.W run.A run.P ^ 8 := by
    have h4pos : 0 ≤ letterGauge run.W run.A run.P ^ 4 := by positivity
    have a1 : 2 * letterGauge run.W run.A run.P ^ 3 ≤
        2 * letterGauge run.W run.A run.P ^ 3 := le_rfl
    have a2 : letterGauge run.W run.A run.P + 1 ≤ 2 * letterGauge run.W run.A run.P := by linarith
    calc 2 * (2 * letterGauge run.W run.A run.P ^ 3) * (letterGauge run.W run.A run.P + 1) * 2
        = 4 * ((2 * letterGauge run.W run.A run.P ^ 3) * (letterGauge run.W run.A run.P + 1)) := by
          ring
      _ ≤ 4 * ((2 * letterGauge run.W run.A run.P ^ 3) * (2 * letterGauge run.W run.A run.P)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul a1 a2 (by linarith) (by positivity)) (by norm_num)
      _ = (2 : ℝ) ^ 4 * letterGauge run.W run.A run.P ^ 4 := by ring
      _ ≤ letterGauge run.W run.A run.P ^ 4 * letterGauge run.W run.A run.P ^ 4 :=
          mul_le_mul_of_nonneg_right h16 h4pos
      _ = letterGauge run.W run.A run.P ^ 8 := by ring
  nlinarith

end TiltStepStatement

/-- The induction step for row E5 of Proposition 4.11: given every row to order `n` and row E2 for
`|ζ|` to order `n + 1`, the tilts are laddered to order `n + 1` on each phase. -/
theorem TiltStepStatement.proof : TiltStepStatement := by
  intro run H C n hI hz l hl
  refine ⟨(TiltGrowthStatement.proof run H _ n l hl).1,
    (TiltGrowthStatement.proof run H _ n l hl).2,
    fun h3 ↦ TiltBlendStatement.proof run H C n l hI h3,
    fun h2 ↦ TiltSteerStatement.proof run H C n l hI h2
      (SteerPrescriptionMemberStatement.proof run H (n + 1) l h2) (hz l hl l h2 le_rfl).2
      (TiltStepStatement.V5_steer_small run H l h2),
    fun h1 ↦ ?_⟩
  subst h1
  exact TiltFirstSteerStatement.proof run H C n hI
    (FirstSteerPrescriptionMemberStatement.proof run H (n + 1))

end AffineCore

end
