/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Gauge.Proofs.TimeRegularity.LadderBounds
import AffineCore.Skeleton.Proofs.ScheduleFactsClosed

public import AffineCore.Gauge.Statement.TimeRegularity.Main
import AffineCore.Gauge.Statement.TimeRegularity.Table
import AffineCore.Design.Statement.ScheduleFacts
import AffineCore.Design.Statement.StageAnalysis
import AffineCore.Gauge.Framework.Ladder.StrainFrame
import AffineCore.Gauge.Framework.Ladder.TransferConst
import AffineCore.Gauge.Proofs.TimeRegularity.StrainFrameControl
import AffineCore.Gauge.Proofs.TimeRegularity.CoefficientControl
import AffineCore.Gauge.Proofs.TimeRegularity.AllOrdersControl
import AffineCore.Gauge.Proofs.TimeRegularity.GaugeBounds
import AffineCore.Gauge.Proofs.TimeRegularity.CrossStageSums

/-!
# Theorem A, assembled

Theorem A, the time regularity of the whole skeleton: there are constants `C_n ≥ 1`, increasing with
`C 0 = 1`, such that for every `ε` in order and small against the letters there is a threshold
beyond which every readout in standing satisfies parts A1 to A4 at every stage
(`Statement.proof`). It assembles Proposition 4.20, Proposition 4.11, Lemma 4.18 and the schedule
facts.

## How it works

We prove the bounds in two passes. In the first, each stage is seen on its own window: Lemma 4.17
puts the stage equations in angle form (`AngleFormStatement`), and one induction on the order
raises all rows of Proposition 4.11 together from order `n` to `n + 1`, because raising one row
uses the others. The `k`-th derivative of each quantity is then at most `C k` times a ladder sum
`∑_j a_j X_j^k` over the clock rates of the stages so far (`LadderBoundsStatement.proof`), and
Proposition 4.20 bounds these sums by powers of the gauge `Π_m` with the bounds of Lemma 4.18 on
the clock and steering sums (`GaugeBoundsStatement.proof`). Its items give
part A1, first for the strain below and then for the flow maps, which solve the linear system
`M' = D M` (`StrainFrameControl.proof`), and part A2, in which each remaining quantity is an item, a
transfer of one, or a product or composition of controlled quantities (`CoefficientControl.proof`).
In the second pass a quantity of stage `m` is followed after its own stage: part A3 covers
`[t_in(m), T*)` by the windows of the later stages and bounds each ladder sum there by a convergent
clock or steering sum of Lemma 4.18 (`AllOrdersControl.proof`), and part A4 is Lemma 4.18(a).
`Statement.proof` puts the parts together with the pointwise maximum of the constants of A1, A2 and
A3 (`constOfRecord`) and the largest of the four thresholds on `N₁`.
-/

public section

noncomputable section
open Set
open scoped ContDiff
open AffineCore.StageAnalysis

namespace AffineCore.TimeRegularity

open Ladders

namespace Statement

/-- The clock rates `X_j` are nonnegative. -/
private theorem a3_rateX_nonneg {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (j : ℕ) (hj : 1 ≤ j) :
    0 ≤ rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) j := by
  obtain ⟨-, -, hstage, -⟩ := hS.b
  obtain ⟨-, -, -, -, -, hG, hL, -⟩ := hstage j hj
  unfold rateX
  exact (mul_pos hL hG).le

/-- The steering sums are nonnegative. -/
private theorem a3_crossSum_nonneg {W : StageWindows} {P : DesignParams}
    {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (hP : P.Admissible) (n : ℕ) :
    0 ≤ crossSum (steerWeight P.cLam P.sStar (S.varpi P N1 k))
      (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) n := by
  unfold crossSum
  refine tsum_nonneg fun l ↦ ?_
  unfold crossTerm
  split_ifs with hl
  · exact mul_nonneg (TimeRegularity.AllOrdersControl.main_steerWeight_nonneg hS hP l hl)
        (pow_nonneg (a3_rateX_nonneg hS l hl) n)
  · exact le_rfl

/-- Part A3 with constants `C` gives part A3 with any larger constants. -/
private theorem a3_mono {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (hP : P.Admissible)
    {C C' : ℕ → ℝ} (hCC : ∀ n : ℕ, 1 ≤ n → C n ≤ C' n) {m : ℕ}
    (h : AllOrdersControl P N1 k S C m) : AllOrdersControl P N1 k S C' m := by
  obtain ⟨⟨hsm, hpsi⟩, hrest⟩ := h
  refine ⟨⟨hsm, fun n hn ↦ ⟨(hpsi n hn).1, fun t ht ↦ ((hpsi n hn).2 t ht).trans ?_⟩⟩, hrest⟩
  exact mul_le_mul_of_nonneg_right (hCC n hn) (a3_crossSum_nonneg hS hP n)

/-- `t_in(m) < T*` and `Π_m ≥ 0` at every stage. -/
private theorem stage_facts {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (hSF : ScheduleFacts W P ε N1 k S.sigma)
    {m : ℕ} (hm : 1 ≤ m) : S.tIn m < S.Tstar ∧ 0 ≤ gaugePi P N1 m := by
  refine ⟨?_, ?_⟩
  · obtain ⟨h1, h2, h3, _, h5, _⟩ := hS.b.2.2.1 m hm
    linarith
  · have hcl : SchedClockLaw W P N1 S.sigma (m - 1) := by
      obtain ⟨_, _, _, hwin, h0, hpos⟩ := hS.d
      refine ⟨h0, fun j hj _ ↦ ?_⟩
      obtain ⟨hlo, hhi, _⟩ := hwin j hj
      exact ⟨hpos j, hlo, hhi⟩
    obtain ⟨_, _, h1, hmono, _⟩ := (hSF m hcl).2.2.2.2.2.2.2.1
    exact zero_le_one.trans ((h1 hm).2.2.1.trans (hmono m hm le_rfl))

end Statement

open TimeRegularity.Statement

open Letters in
/-- Theorem A: constants `C_n ≥ 1`, increasing with `C 0 = 1`, and for every `ε` in order and small
against the letters a threshold beyond which every readout in standing satisfies parts A1 to A4
at every stage. -/
theorem Statement.proof : Statement := by
  intro W A P B hW hA hP hPW hB
  obtain ⟨C', hC', h420'⟩ := GaugeBoundsStatement.proof W A P B hW hA hP hPW hB
  obtain ⟨Cm, hCm, h411'⟩ := LadderBoundsStatement.proof W A P B hW hA hP hPW hB
  refine ⟨constOfRecord (StrainFrame.strainConst W A C') (StrainFrame.budgetConstA2 W A C') Cm,
    isConstSeq_constOfRecord (StrainFrame.isConstSeq_piConstOf _),
    constOfRecord_zero (StrainFrame.piConstOf_zero _) (StrainFrame.piConstOf_zero _) hCm.2.1,
    monotone_constOfRecord (StrainFrame.piConstOf_mono _)
      (StrainFrame.piConstOf_mono _) hCm.2.2, ?_⟩
  intro ε hAO hEps
  obtain ⟨N420, h420''⟩ := h420' ε hAO hEps
  obtain ⟨N411, h411''⟩ := h411' ε hAO hEps
  obtain ⟨N418, h418'⟩ := CrossStageSumsStatement.proof W A P B ε hW hA hAO hEps hP hPW hB
  by_cases hε : 0 < ε
  · have hε2 : ε ≤ 1 / 2 := by
      obtain ⟨hg2, _, _⟩ := (show 2 ≤ letterGauge W A P ∧ True ∧ True from
        ⟨by
          unfold letterGauge
          nlinarith [sq_nonneg W.CW, sq_nonneg W.Cvth, sq_nonneg W.Cphi, sq_nonneg W.zetaHi,
            sq_nonneg W.zetaLo⁻¹, sq_nonneg W.COmHat, sq_nonneg W.rhoPlus, sq_nonneg W.CWall,
            sq_nonneg A.cUnit,
            sq_nonneg A.cQ, sq_nonneg A.cZetaDer,
            sq_nonneg A.cCross, sq_nonneg P.cLam,
            sq_nonneg P.cLam⁻¹, sq_nonneg P.zPlus, sq_nonneg P.psiPlus, sq_nonneg P.sStar,
            sq_nonneg P.Lambda1, sq_nonneg P.H2], trivial, trivial⟩)
      obtain ⟨_, hεg⟩ := hEps
      have hg1 : 1 ≤ letterGauge W A P := by linarith
      have hpow : letterGauge W A P ≤ letterGauge W A P ^ 8 := by
        calc letterGauge W A P = letterGauge W A P ^ 1 := (pow_one _).symm
          _ ≤ letterGauge W A P ^ 8 := pow_le_pow_right₀ hg1 (by norm_num)
      nlinarith
    obtain ⟨NS, hNS⟩ := ScheduleFactsClosed.proof W hW P hP ε hε hε2
    refine ⟨max (max N420 N411) (max N418 NS), fun N1 hN1 k S h m hm ↦ ?_⟩
    have hN420 : N420 ≤ N1 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN1
    have hN411 : N411 ≤ N1 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN1
    have hN418 : N418 ≤ N1 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN1
    have hNS' : NS ≤ N1 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN1
    have hSF : ScheduleFacts W P ε N1 k S.sigma := hNS N1 hNS' k h.kAdmissible S.sigma
    have hPi := h420'' N1 hN420 k S h m hm
    have h11 := h411'' N1 hN411 k S h
    have h18 := h418' N1 hN418 k S h
    have hS : ReadoutFacts W P ε N1 k S := h.facts
    obtain ⟨hne, hgauge⟩ := stage_facts hS hSF hm
    have hCnn := constOfRecord_nonneg (C₂ := StrainFrame.budgetConstA2 W A C') (C₃ := Cm)
      (StrainFrame.isConstSeq_piConstOf (StrainFrame.budgetDemandA1 W A C'))
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact StrainFrame.strainControl_mono
          (StrainFrameControl.proof W A P B ε N1 k S h hSF hA C' hC' m hm hPi) hne
        (lt_of_lt_of_le zero_lt_one (StrainFrame.one_le_piConstOf _ 0))
        (left_le_constOfRecord _ _ _) hCnn hgauge
    · have hc0 : 0 < StrainFrame.budgetConstA2 W A C' 0 :=
        lt_of_lt_of_le zero_lt_one (StrainFrame.one_le_piConstOf _ 0)
      have hle := mid_le_constOfRecord (StrainFrame.strainConst W A C')
          (StrainFrame.budgetConstA2 W A C') Cm
      obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16⟩ :=
        CoefficientControl.proof W A P B ε N1 k S h hSF hA hEps C' hC' m hm hPi
      exact ⟨StrainFrame.piMono_of_pos g1 hne hc0 hle hCnn hgauge,
        fun i hi ↦ ⟨StrainFrame.piMono_of_pos (g2 i hi).1 hne hc0 hle hCnn hgauge,
          StrainFrame.piMono_of_pos (g2 i hi).2 hne hc0 hle hCnn hgauge⟩, g3,
        StrainFrame.piMono_of_pos g4 hne hc0 hle hCnn hgauge,
          StrainFrame.piMono_of_pos g5 hne hc0 hle hCnn hgauge,
        StrainFrame.piMono_of_pos g6 hne hc0 hle hCnn hgauge,
          StrainFrame.piMono_of_pos g7 hne hc0 hle hCnn hgauge,
        StrainFrame.piMono_of_pos g8 hne hc0 hle hCnn hgauge,
          StrainFrame.piMono_of_pos g9 hne hc0 hle hCnn hgauge,
        StrainFrame.piMono_of_pos g10 hne hc0 hle hCnn hgauge,
          StrainFrame.piMono_of_pos g11 hne hc0 hle hCnn hgauge,
        StrainFrame.piMono_of_pos g12 hne hc0 hle hCnn hgauge,
          StrainFrame.piMono_of_pos g13 hne hc0 hle hCnn hgauge,
        StrainFrame.piMono_of_pos g14 hne hc0 hle hCnn hgauge,
          StrainFrame.piMono_of_pos g15 hne hc0 hle hCnn hgauge,
        StrainFrame.piMono_of_pos g16 hne hc0 hle hCnn hgauge⟩
    · exact a3_mono hS h.admissible (fun n _ ↦ right_le_constOfRecord _ _ _ n)
        (AllOrdersControl.proof W A P B ε N1 k S h Cm h11 h18 m hm)
    · exact (h18.1 m hm).1
  · exact ⟨0, fun N1 _ k S h ↦ absurd h.eps_pos hε⟩

end AffineCore.TimeRegularity
