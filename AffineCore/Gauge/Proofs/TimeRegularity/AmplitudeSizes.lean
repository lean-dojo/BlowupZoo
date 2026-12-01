/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.MeanValue

public import AffineCore.Gauge.Statement.TimeRegularity.OrderZero
import AffineCore.Design.Statement.StageAnalysis
import AffineCore.Framework.Numerics.Generic
import AffineCore.Gauge.Proofs.TimeRegularity.VorticitySizes
import AffineCore.Gauge.Proofs.TimeRegularity.AngleGapSizes

/-!
# Order zero size Z3: the landed amplitudes

Every landed layer `q < l` keeps a positive amplitude `-Θ_q` at most `(1 + 2ε)` times its landing
value (`SizesZ3Closed.proof`). Between its landing and the next target time the amplitude is
frozen, afterwards its log drifts by at most `ε`, and the landing value is at least
`(1 - ε) σ_q² / ((1 + 2ε) ζ_hi N_q)`.
-/

public section

noncomputable section
open Set

namespace AffineCore

open StageAnalysis

namespace TimeRegularity

namespace SizesZ3Closed

/-- Under Lemma S (b), `t_in(m) < t_b(m)`. -/
private theorem tIn_lt_tB {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hb : Timeline W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m) :
    S.tIn m < S.tB m := by
  obtain ⟨h1, h2, h3, -, -⟩ := TimeRegularity.SizesZ4Closed.times hb hm
  exact h1.trans (h2.trans h3)

/-- The landing time `t_b(q)` lies in the window of layer `q`. -/
private theorem tB_mem_Iwin {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hb : Timeline W P ε N1 k S) {q : ℕ} (hq : 1 ≤ q) :
    S.tB q ∈ S.Iwin q :=
  ⟨(tIn_lt_tB hb hq).le, (TimeRegularity.SizesZ4Closed.times hb hq).2.2.2.2⟩

/-- The hold interval `[t_b(q), t_a(q + 1)]` lies in the window of layer `q`. -/
private theorem hold_subset_Iwin {W : StageWindows} {P : DesignParams}
    {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hb : Timeline W P ε N1 k S) {q : ℕ} (hq : 1 ≤ q) :
    Icc (S.tB q) (S.tA (q + 1)) ⊆ S.Iwin q := by
  intro τ hτ
  obtain ⟨-, h2, h3, -, h5⟩ := TimeRegularity.SizesZ4Closed.times hb (Nat.le_succ_of_le hq)
  exact ⟨(tIn_lt_tB hb hq).le.trans hτ.1, hτ.2.trans_lt (h2.trans (h3.trans h5))⟩

/-- By Lemma S (c), the amplitude `P_q = -Θ_q` is positive on the window. -/
private theorem Pamp_pos {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hc : CovectorAmplitudeBounds W P ε N1 k S) {q : ℕ} (hq : 1 ≤ q) {t : ℝ}
    (ht : t ∈ S.Iwin q) : 0 < S.Pamp q t := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hTh, -⟩ := (hc q hq).2 t ht
  exact neg_pos.mpr hTh

/-- By Lemma S (c), `1 - ε ≤ |ζ_q| ≤ ζ_hi` on the window. -/
private theorem zeta_bounds {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hc : CovectorAmplitudeBounds W P ε N1 k S) {q : ℕ} (hq : 1 ≤ q) {t : ℝ}
    (ht : t ∈ S.Iwin q) : ‖S.zeta q t‖ ≤ W.zetaHi ∧ 1 - ε ≤ ‖S.zeta q t‖ := by
  obtain ⟨-, -, -, hhi, hlo, -⟩ := (hc q hq).2 t ht
  exact ⟨hhi, hlo⟩

/-- On the hold interval the amplitude is constant, equal to its landing value. -/
private theorem hold_const {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hb : Timeline W P ε N1 k S) (hd : VorticityScaleBounds W P ε N1 S)
    (hloop : LoopEquations P N1 k S) {q : ℕ} (hq : 1 ≤ q) {t : ℝ}
    (ht : t ∈ Icc (S.tB q) (S.tA (q + 1))) : S.Pamp q t = S.Pamp q (S.tB q) := by
  have hsub := hold_subset_Iwin hb hq
  have hΩ : ∀ τ ∈ Icc (S.tB q) (S.tA (q + 1)), S.Omega q τ = 0 :=
    fun τ hτ ↦ ((hd.1 q hq).2 τ hτ).1
  have hder : ∀ τ ∈ Icc (S.tB q) (S.tA (q + 1)),
      HasDerivWithinAt (S.Theta q) ((fun _ ↦ (0 : ℝ)) τ) (Icc (S.tB q) (S.tA (q + 1))) τ := by
    intro τ hτ
    obtain ⟨-, -, hΘ, -⟩ := (hloop.1 q hq).2.1 τ (hsub hτ)
    exact (hΘ.mono hsub).congr_deriv (by rw [hΩ τ hτ, mul_zero])
  have hbound : ∀ τ ∈ Icc (S.tB q) (S.tA (q + 1)), ‖(fun _ ↦ (0 : ℝ)) τ‖ ≤ 0 :=
    fun τ _ ↦ by simp
  have htB : S.tB q ∈ Icc (S.tB q) (S.tA (q + 1)) := ⟨le_rfl, ht.1.trans ht.2⟩
  have h := (convex_Icc (S.tB q) (S.tA (q + 1))).norm_image_sub_le_of_norm_hasDerivWithin_le
    hder hbound htB ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  unfold SkeletonReadout.Pamp
  rw [h]

/-- The landing value is large: `(1 - ε) σ_q² ≤ ζ_hi (1 + 2ε) P_q(t_b) N_q`. -/
private theorem clock {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hb : Timeline W P ε N1 k S) (hc : CovectorAmplitudeBounds W P ε N1 k S)
    (hd : VorticityScaleBounds W P ε N1 S) (hε : 0 < ε) (hε' : ε ≤ min (min (1 / 4) P.sStar) W.Ctl)
    {q : ℕ} (hq : 1 ≤ q) :
    (1 - ε) * S.sigma q ^ 2 ≤ W.zetaHi * ((1 + 2 * ε) * S.Pamp q (S.tB q)) * N P N1 q := by
  have htB := tB_mem_Iwin hb hq
  have hP : 0 < S.Pamp q (S.tB q) := Pamp_pos hc hq htB
  obtain ⟨hζhi, hζlo⟩ := zeta_bounds hc hq htB
  obtain ⟨-, -, hA, -⟩ := hd.2.2.2.1 q hq
  have hσ : 0 < S.sigma q := hd.2.2.2.2.2 q
  have hq0 : q ≠ 0 := by omega
  have hA' : (1 - ε) * S.sigma q ^ 2 ≤ N P N1 q * ‖S.zeta q (S.tB q)‖ * S.Pamp q (S.tB q) := by
    simpa [SkeletonReadout.Aamp, hq0] using hA
  have hε1 : ε < 1 :=
    (hε'.trans ((min_le_left _ _).trans (min_le_left _ _))).trans_lt (by norm_num)
  have hlhs : 0 < (1 - ε) * S.sigma q ^ 2 := mul_pos (by linarith) (pow_pos hσ 2)
  have hζpos : 0 < ‖S.zeta q (S.tB q)‖ := lt_of_lt_of_le (by linarith) hζlo
  have hN : 0 < N P N1 q := by
    by_contra hN
    nlinarith [mul_pos hζpos hP]
  have hP' : S.Pamp q (S.tB q) ≤ (1 + 2 * ε) * S.Pamp q (S.tB q) :=
    le_mul_of_one_le_left hP.le (by linarith)
  have hNz : 0 ≤ N P N1 q * W.zetaHi := mul_nonneg hN.le (hζpos.le.trans hζhi)
  calc (1 - ε) * S.sigma q ^ 2 ≤ N P N1 q * ‖S.zeta q (S.tB q)‖ * S.Pamp q (S.tB q) := hA'
    _ ≤ N P N1 q * W.zetaHi * S.Pamp q (S.tB q) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hζhi hN.le) hP.le
    _ ≤ N P N1 q * W.zetaHi * ((1 + 2 * ε) * S.Pamp q (S.tB q)) :=
        mul_le_mul_of_nonneg_left hP' hNz
    _ = W.zetaHi * ((1 + 2 * ε) * S.Pamp q (S.tB q)) * N P N1 q := by ring

/-- Z3 at stage `l` from a drift bound `|log(P_q(t)/P_q(t_b))| ≤ ε` after the landing. -/
private theorem of_drift (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (hb : Timeline W P ε N1 k S) (hc : CovectorAmplitudeBounds W P ε N1 k S)
    (hd : VorticityScaleBounds W P ε N1 S) (hloop : LoopEquations P N1 k S) (hε : 0 < ε)
    (hε' : ε ≤ min (min (1 / 4) P.sStar) W.Ctl)
    (hdrift : ∀ q : ℕ, 1 ≤ q → ∀ t ∈ Ico (S.tB q) S.Tstar,
      |Real.log (S.Pamp q t / S.Pamp q (S.tB q))| ≤ ε)
    (l : ℕ) : SizesZ3 W P ε N1 S l := by
  intro q hq hql
  have htB := tB_mem_Iwin hb hq
  have hP0 : 0 < S.Pamp q (S.tB q) := Pamp_pos hc hq htB
  have hWI : S.Wwin l ⊆ S.Iwin q :=
    SizesZ1Closed.Wwin_subset_Iwin _ _ _ _ _ _ hb _ _ hq (Nat.le_of_succ_le hql)
  have hε1 : ε ≤ 1 :=
    (hε'.trans ((min_le_left _ _).trans (min_le_left _ _))).trans (by norm_num)
  have hafter : ∀ t ∈ S.Wwin l, t ∈ Ico (S.tB q) S.Tstar := fun t ht ↦
    ⟨((TimeRegularity.SizesZ4Closed.times hb hq).2.2.2.1.le.trans
      (SizesZ1Closed.tIn_mono _ _ _ _ _ _ hb _ _ (Nat.le_succ_of_le hq) hql)).trans
      ht.1, (hWI ht).2⟩
  have hdrift' : ∀ t ∈ S.Wwin l, S.Pamp q t ≤ (1 + 2 * ε) * S.Pamp q (S.tB q) := by
    intro t ht
    have hPt : 0 < S.Pamp q t := Pamp_pos hc hq (hWI ht)
    have hlog := (abs_le.mp (hdrift q hq t (hafter t ht))).2
    rw [Real.log_le_iff_le_exp (div_pos hPt hP0), div_le_iff₀ hP0] at hlog
    exact hlog.trans (mul_le_mul_of_nonneg_right (Numerics.exp_le_one_add_two_mul hε.le hε1) hP0.le)
  refine ⟨hP0, fun t ht ↦ ⟨Pamp_pos hc hq (hWI ht), hdrift' t ht⟩,
    fun t _ ht' ↦ hold_const hb hd hloop hq ht',
      clock hb hc hd hε hε' hq,
    fun t ht _ ↦ ?_⟩
  rw [Real.norm_eq_abs]
  exact hdrift q hq t (hafter t ht)

/-- Z3 at stage `l` from the facts of Lemma S and `0 < ε ≤ min(1/4, s_*, C_tl)`. -/
private theorem of_facts {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (hε : 0 < ε)
    (hε' : ε ≤ min (min (1 / 4) P.sStar) W.Ctl) (l : ℕ) : SizesZ3 W P ε N1 S l := by
  refine of_drift W P ε N1 k S hS.b hS.c hS.d hS.loop hε hε' ?_ l
  intro q hq t ht
  have htI : t ∈ S.Iwin q := ⟨(tIn_lt_tB hS.b hq).le.trans ht.1, ht.2⟩
  exact ((hS.c q hq).2 t htI).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ht.1

end SizesZ3Closed

open TimeRegularity.SizesZ3Closed in
/-- Z3 at every stage for every readout in standing. -/
theorem SizesZ3Closed.proof : SizesZ3Closed := by
  intro W P B ε _ _ _ _
  exact ⟨0, fun N1 _ k S h l _ ↦ of_facts h.facts h.eps_pos h.eps_le l⟩

end TimeRegularity

end AffineCore
