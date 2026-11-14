/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Hypotheses

public import AffineCore.Cascade.Construction.Prop51aAux
import PDE.Analysis.Normed.PiLp.CompareExp

/-!
# Assembling the propagator bound of Proposition 5.1 (c)

The window of a stage splits into four phases at `tin ≤ tA ≤ tB ≤ tA' < T*`. Each phase has a
propagator bound of the form `C ρ(t) / ρ(τ)`, and the cocycle property chains them
(`prop_5_1_c_telescope_four`). `prop_5_1_c_of_budgets` combines the growth window bound of
Proposition 5.1 (a), the budget bound on the blend, the hold bound on the steer and the final phase
into the bound `C_R wt(t) / wt(τ)` on the whole window, and `norm_le_of_budgets_letters` states
it with the window letters.
-/

public section

noncomputable section
open Real Set MeasureTheory intervalIntegral
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.Construction.Cascade.PropagatorBound

open AffineCore.CascadeClasses
open AffineCore.Construction.Cascade.PropagatorEstimates
open AffineCore.Construction.Cascade.Eigenframe

/-- `‖w‖ ≤ |w_0| + |w_1|` in the plane. -/
private theorem prop_5_1_c_norm_le_abs_add (w : R2) : ‖w‖ ≤ |w 0| + |w 1| :=
  (PiLp.norm_le_sum_norm w).trans_eq (Fin.sum_univ_two _)

/-- An antidiagonal matrix with entries `ah`, `bh` has operator norm at most `|ah| + |bh|`. -/
private theorem prop_5_1_c_opNorm_le {A : Mat2} {ah bh : ℝ}
    (hA0 : ∀ v : R2, (A v) 0 = ah * v 1) (hA1 : ∀ v : R2, (A v) 1 = bh * v 0) :
    ‖A‖ ≤ |ah| + |bh| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v ↦ ?_)
  have h0 := BoussinesqBlowup.abs_apply_le_norm v 0
  have h1 := BoussinesqBlowup.abs_apply_le_norm v 1
  calc ‖A v‖ ≤ |(A v) 0| + |(A v) 1| := prop_5_1_c_norm_le_abs_add _
    _ = |ah| * |v 1| + |bh| * |v 0| := by rw [hA0, hA1, abs_mul, abs_mul]
    _ ≤ |ah| * ‖v‖ + |bh| * ‖v‖ := add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left h0 (abs_nonneg _))
    _ = (|ah| + |bh|) * ‖v‖ := by ring

/-- Four propagator bounds `C_i ρ(t) / ρ(τ)` on consecutive intervals, each `C_i ≥ 1`, give the
bound `C_1 C_2 C_3 C_4 ρ(t) / ρ(τ)` on their union. -/
private theorem prop_5_1_c_telescope_four {R : ℝ → ℝ → Mat2} {ρ : ℝ → ℝ} {J : Set ℝ}
    (hcoc : ∀ τ ∈ J, ∀ u ∈ J, ∀ t ∈ J, (R t u).comp (R u τ) = R t τ)
    {t0 t1 t2 t3 t4 : ℝ} (hJ : Icc t0 t4 ⊆ J) (h01 : t0 ≤ t1) (h12 : t1 ≤ t2) (h23 : t2 ≤ t3)
    (h34 : t3 ≤ t4) (hρ : ∀ u ∈ Icc t0 t4, 0 < ρ u)
    {C1 C2 C3 C4 : ℝ} (hC1 : 1 ≤ C1) (hC2 : 1 ≤ C2) (hC3 : 1 ≤ C3) (hC4 : 1 ≤ C4)
    (h1 : ∀ τ ∈ Icc t0 t1, ∀ t ∈ Icc t0 t1, τ ≤ t → ‖R t τ‖ ≤ C1 * ρ t / ρ τ)
    (h2 : ∀ τ ∈ Icc t1 t2, ∀ t ∈ Icc t1 t2, τ ≤ t → ‖R t τ‖ ≤ C2 * ρ t / ρ τ)
    (h3 : ∀ τ ∈ Icc t2 t3, ∀ t ∈ Icc t2 t3, τ ≤ t → ‖R t τ‖ ≤ C3 * ρ t / ρ τ)
    (h4 : ∀ τ ∈ Icc t3 t4, ∀ t ∈ Icc t3 t4, τ ≤ t → ‖R t τ‖ ≤ C4 * ρ t / ρ τ) :
    ∀ τ ∈ Icc t0 t4, ∀ t ∈ Icc t0 t4, τ ≤ t → ‖R t τ‖ ≤ C1 * C2 * C3 * C4 * ρ t / ρ τ := by
  have hJ2 : Icc t0 t2 ⊆ J := (Icc_subset_Icc_right (h23.trans h34)).trans hJ
  have hJ3 : Icc t0 t3 ⊆ J := (Icc_subset_Icc_right h34).trans hJ
  have h12' := weightBound_telescope hcoc hJ2 ⟨h01, h12⟩
    (fun u hu ↦ hρ u ⟨hu.1, hu.2.trans (h23.trans h34)⟩) hC1 hC2 h1 h2
  have h123 := weightBound_telescope hcoc hJ3 ⟨h01.trans h12, h23⟩
    (fun u hu ↦ hρ u ⟨hu.1, hu.2.trans h34⟩) (one_le_mul_of_one_le_of_one_le hC1 hC2) hC3 h12' h3
  exact weightBound_telescope hcoc hJ ⟨(h01.trans h12).trans h23, h34⟩ hρ
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC1 hC2) hC3) hC4 h123 h4

/-- The propagator bound of Proposition 5.1 (c) on the stage window, with weight
`wt = |y0| / Ystar`, from the eigenframe data of the growth phase, an integral budget for the blend
phase, the hold phase where `bh = 0` and the final phase. -/
private theorem prop_5_1_c_of_budgets {D : Frame} {Acoef : ℝ → Mat2} {R : ℝ → ℝ → Mat2}
    (h : PrePropagator D Acoef R)
    {tA tB tA' : ℝ} (hA : D.tin ≤ tA) (hAB : tA ≤ tB) (hBA' : tB ≤ tA') (hA'T : tA' < D.Tstar)
    {ah bh : ℝ → ℝ} (hahc : ContinuousOn ah D.I) (hbhc : ContinuousOn bh D.I)
    (hA0 : ∀ s ∈ D.I, ∀ v : R2, (Acoef s v) 0 = ah s * v 1)
    (hA1 : ∀ s ∈ D.I, ∀ v : R2, (Acoef s v) 1 = bh s * v 0)
    (y0 : ℝ → R2) (hy0 : ∀ s ∈ D.I, HasDerivWithinAt y0 (Acoef s (y0 s)) D.I s)
    {Ystar : ℝ} (hYs : 0 < Ystar) (hwt : ∀ t ∈ D.I, D.wt t = ‖y0 t‖ / Ystar)
    {γ r r' : ℝ → ℝ} {ς ρs r0 E : ℝ} (hς : ς * ς = 1)
    (hr : ∀ s ∈ Icc D.tin tA, 0 < r s)
    (hr' : ∀ s ∈ Icc D.tin tA, HasDerivWithinAt r (r' s) (Icc D.tin tA) s)
    (hrc : ContinuousOn r (Icc D.tin tA)) (hr'c : ContinuousOn r' (Icc D.tin tA))
    (hγc : ContinuousOn γ (Icc D.tin tA)) (hγ : ∀ s ∈ Icc D.tin tA, 0 ≤ γ s)
    (hah : ∀ s ∈ Icc D.tin tA, ah s = ς * γ s * r s)
    (hbh : ∀ s ∈ Icc D.tin tA, bh s = ς * γ s / r s)
    (hr0 : ∀ s ∈ Icc D.tin tA, r s ≤ r0 ∧ (r s)⁻¹ ≤ r0)
    (hρs : 0 ≤ ρs) (hρs1 : ρs ≤ 1)
    (hdom : ∀ s ∈ Icc D.tin tA, |r' s / (2 * r s)| * (1 + ρs ^ 2) ≤ 2 * γ s * ρs)
    (hE : ∫ s in D.tin..tA, |r' s / (2 * r s)| ≤ E)
    (hinit : (Tw ς r D.tin (y0 D.tin)) 1 = 0)
    {Cst : ℝ} (hst : ∫ s in tA..tB, (|ah s| + |bh s|) ≤ Cst)
    {Ch : ℝ} (hb0 : ∀ s ∈ Icc tB tA', bh s = 0) (hy01 : ∀ s ∈ Icc tB tA', (y0 s) 1 = 0)
    (hCh : ∫ s in tB..tA', |ah s| ≤ Ch)
    {Ctl : ℝ} (htl : ∀ b, tA' ≤ b → b < D.Tstar → ∫ s in tA'..b, (|ah s| + |bh s|) ≤ Ctl) :
    ∀ τ ∈ D.I, ∀ t ∈ D.I, τ ≤ t → ‖R t τ‖ ≤
      r0 ^ 2 * Real.sqrt (1 + ρs ^ 2) * Real.exp ((1 + ρs) * E) * Real.exp (2 * Cst) *
        (1 + Ch) * Real.exp (2 * Ctl) * D.wt t / D.wt τ := by
  have hy0ne : ∀ s ∈ D.I, y0 s ≠ 0 := fun s hs h0 ↦ by
    have hw := D.wt_pos s hs
    rw [hwt s hs, h0, norm_zero, zero_div] at hw
    exact lt_irrefl _ hw
  intro τ hτ t ht hτt
  set b := max t tA'
  have hbT : b < D.Tstar := max_lt ht.2 hA'T
  have hA'b : tA' ≤ b := le_max_right _ _
  have htb : t ≤ b := le_max_left _ _
  have hIcdom : Icc D.tin b ⊆ D.cdom := fun u hu ↦ ⟨D.t0_lt_tin.trans_le hu.1, hu.2.trans_lt hbT⟩
  have hII : Icc D.tin b ⊆ D.I := fun u hu ↦ ⟨hu.1, hu.2.trans_lt hbT⟩
  have hw1 : Icc D.tin tA ⊆ Icc D.tin b := Icc_subset_Icc_right (hAB.trans (hBA'.trans hA'b))
  have hw2 : Icc tA tB ⊆ Icc D.tin b := Icc_subset_Icc hA (hBA'.trans hA'b)
  have hw3 : Icc tB tA' ⊆ Icc D.tin b := Icc_subset_Icc (hA.trans hAB) hA'b
  have hw4 : Icc tA' b ⊆ Icc D.tin b := Icc_subset_Icc_left ((hA.trans hAB).trans hBA')
  have hsol : ∀ {a c : ℝ}, Icc a c ⊆ D.I →
      ∀ s ∈ Icc a c, HasDerivWithinAt y0 (Acoef s (y0 s)) (Icc a c) s :=
    fun hw s hs ↦ (hy0 s (hw hs)).mono hw
  have hm : ContinuousOn (fun s ↦ |ah s| + |bh s|) D.I := hahc.abs.add hbhc.abs
  have hAm : ∀ s ∈ D.I, ‖Acoef s‖ ≤ |ah s| + |bh s| :=
    fun s hs ↦ prop_5_1_c_opNorm_le (hA0 s hs) (hA1 s hs)
  have hne : (Tw ς r D.tin (y0 D.tin)) 0 ≠ 0 := by
    intro h0
    have htin : D.tin ∈ Icc D.tin tA := ⟨le_rfl, hA⟩
    have hv : Tw ς r D.tin (y0 D.tin) = 0 := by
      ext i; fin_cases i
      · simpa using h0
      · simpa using hinit
    have : y0 D.tin = 0 := by
      rw [← TwInv_Tw hς (hr D.tin htin) (y0 D.tin), hv, map_zero]
    exact hy0ne D.tin D.tin_mem_I this
  have b1 := growth_window_bound h (hw1.trans hIcdom) hς hr hr' hrc hr'c hγc hγ
    (fun s hs v ↦ hA0 s (hII (hw1 hs)) v) (fun s hs v ↦ hA1 s (hII (hw1 hs)) v)
    hah hbh hr0 hρs hρs1 hdom hE y0 (hsol (hw1.trans hII)) hinit hne
  have b2 := bound_of_budget h (hw2.trans hIcdom) (fun s ↦ |ah s| + |bh s|)
    (hm.mono (hw2.trans hII)) (fun s _ ↦ by positivity)
    (fun s hs ↦ hAm s (hII (hw2 hs))) hst y0 (hsol (hw2.trans hII))
    (fun s hs ↦ hy0ne s (hII (hw2 hs)))
  have b3 := bound_of_hold h (hw3.trans hIcdom) ah (hahc.mono (hw3.trans hII))
    (fun s hs v ↦ hA0 s (hII (hw3 hs)) v)
    (fun s hs v ↦ by rw [hA1 s (hII (hw3 hs)) v, hb0 s hs, zero_mul]) hCh y0
    (hsol (hw3.trans hII)) hy01 (fun s hs ↦ hy0ne s (hII (hw3 hs)))
  have b4 := bound_of_budget h (hw4.trans hIcdom) (fun s ↦ |ah s| + |bh s|)
    (hm.mono (hw4.trans hII)) (fun s _ ↦ by positivity)
    (fun s hs ↦ hAm s (hII (hw4 hs))) (htl b hA'b hbT) y0 (hsol (hw4.trans hII))
    (fun s hs ↦ hy0ne s (hII (hw4 hs)))
  have hr0' : 1 ≤ r0 := by
    have htin : D.tin ∈ Icc D.tin tA := ⟨le_rfl, hA⟩
    obtain ⟨h1, h2⟩ := hr0 D.tin htin
    have hp := hr D.tin htin
    by_cases hle : 1 ≤ r D.tin
    · exact hle.trans h1
    · exact (one_le_inv₀ hp |>.mpr (le_of_not_ge hle)).trans h2
  have hE0 : 0 ≤ E :=
    (intervalIntegral.integral_nonneg hA (fun s _ ↦ abs_nonneg _)).trans hE
  have hC1 : 1 ≤ r0 ^ 2 * Real.sqrt (1 + ρs ^ 2) * Real.exp ((1 + ρs) * E) := by
    have a1 : 1 ≤ r0 ^ 2 := by nlinarith
    have a2 : 1 ≤ Real.sqrt (1 + ρs ^ 2) := by cega
    have a3 : 1 ≤ Real.exp ((1 + ρs) * E) := Real.one_le_exp (by positivity)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a1 a2) a3
  have hC2 : 1 ≤ Real.exp (2 * Cst) := by
    have : 0 ≤ Cst := (intervalIntegral.integral_nonneg hAB (fun s _ ↦ by positivity)).trans hst
    exact Real.one_le_exp (by positivity)
  have hC3 : 1 ≤ 1 + Ch := by
    have : 0 ≤ Ch := (intervalIntegral.integral_nonneg hBA' (fun s _ ↦ abs_nonneg _)).trans hCh
    linarith
  have hC4 : 1 ≤ Real.exp (2 * Ctl) := by
    have h0 := htl tA' le_rfl hA'T
    rw [intervalIntegral.integral_same] at h0
    exact Real.one_le_exp (by positivity)
  have hρ : ∀ u ∈ Icc D.tin b, 0 < ‖y0 u‖ := fun u hu ↦ norm_pos_iff.mpr (hy0ne u (hII hu))
  have htel := prop_5_1_c_telescope_four h.cocycle hIcdom hA hAB hBA' hA'b hρ hC1 hC2 hC3 hC4
    b1 b2 b3 b4 τ ⟨hτ.1, hτt.trans htb⟩ t ⟨ht.1, htb⟩ hτt
  have hyτ : ‖y0 τ‖ ≠ 0 := norm_ne_zero_iff.mpr (hy0ne τ hτ)
  have hY0 : Ystar ≠ 0 := hYs.ne'
  rw [hwt t ht, hwt τ hτ]
  have hrw : ∀ K : ℝ, K * (‖y0 t‖ / Ystar) / (‖y0 τ‖ / Ystar) = K * ‖y0 t‖ / ‖y0 τ‖ := by
    intro K; field_simp
  rw [hrw]
  simpa only [mul_assoc] using htel

/-- If `1 - ε ≤ x ≤ 1 + ε` with `0 ≤ ε < 1`, then `x` and `1 / x` are at most `1 / (1 - ε)`. -/
private theorem prop_5_1_c_rcost_of_window {ε x : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (h1 : 1 - ε ≤ x)
    (h2 : x ≤ 1 + ε) : x ≤ (1 - ε)⁻¹ ∧ x⁻¹ ≤ (1 - ε)⁻¹ := by
  have hp : 0 < 1 - ε := by linarith
  refine ⟨?_, ?_⟩
  · have h3 : 1 + ε ≤ (1 - ε)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ hp]
      nlinarith
    exact h2.trans h3
  · exact inv_anti₀ hp h1

/-- The growth window constant `r0² √(1 + ρs²) exp((1 + ρs) E)` is monotone in `r0`, `ρs` and `E`.
-/
private theorem prop_5_1_c_window_const_mono {r0 r0' ρs ρs' E E' : ℝ} (hr0 : 0 ≤ r0) (hρs : 0 ≤ ρs)
    (hE : 0 ≤ E) (h1 : r0 ≤ r0') (h2 : ρs ≤ ρs') (h3 : E ≤ E') :
    r0 ^ 2 * Real.sqrt (1 + ρs ^ 2) * Real.exp ((1 + ρs) * E) ≤
      r0' ^ 2 * Real.sqrt (1 + ρs' ^ 2) * Real.exp ((1 + ρs') * E') := by
  have a1 : r0 ^ 2 ≤ r0' ^ 2 := by nlinarith
  have a2 : Real.sqrt (1 + ρs ^ 2) ≤ Real.sqrt (1 + ρs' ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have a3 : Real.exp ((1 + ρs) * E) ≤ Real.exp ((1 + ρs') * E') :=
    Real.exp_le_exp.mpr (by nlinarith)
  have b1 : 0 ≤ r0' ^ 2 := by positivity
  exact mul_le_mul (mul_le_mul a1 a2 (Real.sqrt_nonneg _) b1) a3 (Real.exp_pos _).le
    (mul_nonneg b1 (Real.sqrt_nonneg _))

/-- `prop_5_1_c_of_budgets` with the constants expressed by the window letters and the error `ε`. -/
theorem norm_le_of_budgets_letters {D : Frame} {Acoef : ℝ → Mat2} {R : ℝ → ℝ → Mat2}
    (h : PrePropagator D Acoef R)
    {tA tB tA' : ℝ} (hA : D.tin ≤ tA) (hAB : tA ≤ tB) (hBA' : tB ≤ tA') (hA'T : tA' < D.Tstar)
    {ah bh : ℝ → ℝ} (hahc : ContinuousOn ah D.I) (hbhc : ContinuousOn bh D.I)
    (hA0 : ∀ s ∈ D.I, ∀ v : R2, (Acoef s v) 0 = ah s * v 1)
    (hA1 : ∀ s ∈ D.I, ∀ v : R2, (Acoef s v) 1 = bh s * v 0)
    (y0 : ℝ → R2) (hy0 : ∀ s ∈ D.I, HasDerivWithinAt y0 (Acoef s (y0 s)) D.I s)
    {Ystar : ℝ} (hYs : 0 < Ystar) (hwt : ∀ t ∈ D.I, D.wt t = ‖y0 t‖ / Ystar)
    {ε : ℝ} (hε1 : ε < 1)
    {γ r r' : ℝ → ℝ} {ς ρs E : ℝ} (hς : ς * ς = 1)
    (hr' : ∀ s ∈ Icc D.tin tA, HasDerivWithinAt r (r' s) (Icc D.tin tA) s)
    (hrc : ContinuousOn r (Icc D.tin tA)) (hr'c : ContinuousOn r' (Icc D.tin tA))
    (hγc : ContinuousOn γ (Icc D.tin tA)) (hγ : ∀ s ∈ Icc D.tin tA, 0 ≤ γ s)
    (hah : ∀ s ∈ Icc D.tin tA, ah s = ς * γ s * r s)
    (hbh : ∀ s ∈ Icc D.tin tA, bh s = ς * γ s / r s)
    (hrw : ∀ s ∈ Icc D.tin tA, 1 - ε ≤ r s ∧ r s ≤ 1 + ε)
    (hρs : 0 ≤ ρs) (hρsε : ρs ≤ ε)
    (hdom : ∀ s ∈ Icc D.tin tA, |r' s / (2 * r s)| * (1 + ρs ^ 2) ≤ 2 * γ s * ρs)
    (hE : ∫ s in D.tin..tA, |r' s / (2 * r s)| ≤ E) (hEε : E ≤ (1 + ε) * ε / 4)
    (hinit : (Tw ς r D.tin (y0 D.tin)) 1 = 0)
    {Cst : ℝ} (hst : ∫ s in tA..tB, (|ah s| + |bh s|) ≤ Cst)
    {Ch : ℝ} (hb0 : ∀ s ∈ Icc tB tA', bh s = 0) (hy01 : ∀ s ∈ Icc tB tA', (y0 s) 1 = 0)
    (hCh : ∫ s in tB..tA', |ah s| ≤ Ch)
    {Ctl : ℝ} (htl : ∀ b, tA' ≤ b → b < D.Tstar → ∫ s in tA'..b, (|ah s| + |bh s|) ≤ Ctl) :
    ∀ τ ∈ D.I, ∀ t ∈ D.I, τ ≤ t → ‖R t τ‖ ≤
      ((1 - ε)⁻¹) ^ 2 * Real.sqrt (1 + ε ^ 2) * Real.exp ((1 + ε) ^ 2 * ε / 4) *
        Real.exp (2 * Cst) * (1 + Ch) * Real.exp (2 * Ctl) * D.wt t / D.wt τ := by
  have hε0 : 0 ≤ ε := by linarith
  have hr : ∀ s ∈ Icc D.tin tA, 0 < r s :=
    fun s hs ↦ (show (0 : ℝ) < 1 - ε by linarith).trans_le (hrw s hs).1
  have hr0 : ∀ s ∈ Icc D.tin tA, r s ≤ (1 - ε)⁻¹ ∧ (r s)⁻¹ ≤ (1 - ε)⁻¹ :=
    fun s hs ↦ prop_5_1_c_rcost_of_window hε0 hε1 (hrw s hs).1 (hrw s hs).2
  have hρs1 : ρs ≤ 1 := hρsε.trans hε1.le
  intro τ hτ t ht hτt
  have hb := prop_5_1_c_of_budgets h hA hAB hBA' hA'T hahc hbhc hA0 hA1 y0 hy0 hYs hwt hς
    hr hr' hrc hr'c hγc hγ hah hbh hr0 hρs hρs1 hdom hE hinit hst hb0 hy01 hCh htl τ hτ t ht hτt
  refine hb.trans ?_
  have hE0 : 0 ≤ E :=
    (intervalIntegral.integral_nonneg hA (fun s _ ↦ abs_nonneg _)).trans hE
  have hK := prop_5_1_c_window_const_mono (r0 := (1 - ε)⁻¹) (inv_nonneg.mpr (by linarith))
    hρs hE0 le_rfl hρsε hEε
  have hexp : (1 + ε) * ((1 + ε) * ε / 4) = (1 + ε) ^ 2 * ε / 4 := by ring
  rw [hexp] at hK
  have hwτ : 0 < D.wt τ := D.wt_pos τ hτ
  have hwt0 : 0 ≤ D.wt t := (D.wt_pos t ht).le
  have hCh0 : 0 ≤ 1 + Ch := by
    have : 0 ≤ Ch := (intervalIntegral.integral_nonneg hBA' (fun s _ ↦ abs_nonneg _)).trans hCh
    linarith
  have hrest : 0 ≤ Real.exp (2 * Cst) * (1 + Ch) * Real.exp (2 * Ctl) * D.wt t := by positivity
  rw [div_le_div_iff_of_pos_right hwτ]
  have e1 : ∀ K : ℝ, K * Real.exp (2 * Cst) * (1 + Ch) * Real.exp (2 * Ctl) * D.wt t =
      K * (Real.exp (2 * Cst) * (1 + Ch) * Real.exp (2 * Ctl) * D.wt t) := fun K ↦ by ring
  rw [e1, e1]
  exact mul_le_mul_of_nonneg_right hK hrest

/-- An interval integral over `[a, b]` with `a ≤ b` is the set integral over `Icc a b`. -/
theorem intervalIntegral_eq_integral_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    ∫ s in a..b, f s = ∫ s in Icc a b, f s := by
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- The integral of a nonnegative integrable function over `[a, b]` is at most its integral over
`[a, T)` when `b < T`. -/
theorem intervalIntegral_le_integral_Ico {f : ℝ → ℝ} {a b T : ℝ} (hab : a ≤ b) (hbT : b < T)
    (hf : IntegrableOn f (Ico a T)) (h0 : ∀ s ∈ Ico a T, 0 ≤ f s) :
    ∫ s in a..b, f s ≤ ∫ s in Ico a T, f s := by
  rw [intervalIntegral.integral_of_le hab]
  refine MeasureTheory.setIntegral_mono_set hf ?_ ?_
  · exact (ae_restrict_iff' measurableSet_Ico).mpr (Filter.Eventually.of_forall h0)
  · exact Filter.Eventually.of_forall (fun x hx ↦ ⟨hx.1.le, hx.2.trans_lt hbT⟩)

end AffineCore.Construction.Cascade.PropagatorBound
