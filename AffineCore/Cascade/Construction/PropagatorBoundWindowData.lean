/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Construction.PropagatorBoundPhases

/-!
# Window data for Proposition 5.1 (c)

Proposition 5.1 (c) bounds the propagator of the amplitude law of a stage by `C_R w(t) / w(t')`. On
the growth phase the coefficients are positive, so the rate is `γ = √(ah bh)` and the ratio
`|ah| / γ = √(ah / bh)` (`ratio_eq_sqrt_div`), and the drift of the eigenframe is a
quarter of `ah' / ah - bh' / bh`. `norm_le_of_entries` assembles the bound on the whole window
from the growth, blend and steer phases, given the entries of the amplitude matrix and the
logarithmic derivative, ratio and integral bounds of each phase.
-/

public section

noncomputable section
open Real Set MeasureTheory intervalIntegral
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.Construction.Cascade.PropagatorBound

open AffineCore.CascadeClasses

open AffineCore.Construction.Cascade.Eigenframe

/-- `√(a b) > 0` for `a, b > 0`. -/
private theorem sqrt_mul_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < Real.sqrt (a * b) :=
  Real.sqrt_pos.mpr (mul_pos ha hb)

/-- `|a| / √(a b) > 0` for `a, b > 0`. -/
private theorem ratio_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < |a| / Real.sqrt (a * b) :=
  div_pos (abs_pos.mpr ha.ne') (sqrt_mul_pos ha hb)

/-- `|a| / √(a b) = √(a / b)` for `a, b > 0`. -/
private theorem ratio_eq_sqrt_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |a| / Real.sqrt (a * b) = Real.sqrt (a / b) := by
  have hg := sqrt_mul_pos ha hb
  rw [abs_of_pos ha, eq_comm, Real.sqrt_eq_iff_eq_sq (div_pos ha hb).le (div_pos ha hg).le,
    div_pow, Real.sq_sqrt (mul_pos ha hb).le]
  field_simp

/-- `a = γ r` with `γ = √(a b)` and `r = |a| / γ`, for `a, b > 0`. -/
private theorem eq_sqrt_mul_mul_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a = 1 * Real.sqrt (a * b) * (|a| / Real.sqrt (a * b)) := by cas

/-- `b = γ / r` with `γ = √(a b)` and `r = |a| / γ`, for `a, b > 0`. -/
private theorem eq_sqrt_mul_div_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b = 1 * Real.sqrt (a * b) / (|a| / Real.sqrt (a * b)) := by
  rw [abs_of_pos ha, one_mul, div_div_eq_mul_div, Real.mul_self_sqrt (mul_pos ha hb).le,
    mul_div_cancel_left₀ b ha.ne']

/-- The rate `√(a b)` is unchanged when `a` is multiplied and `b` divided by the same `λ > 0`. -/
theorem sqrt_mul_rescale {a b lam : ℝ} (hlam : 0 < lam) :
    Real.sqrt ((lam * a) * (b / lam)) = Real.sqrt (a * b) := by grind

/-- Under that rescaling the ratio becomes `λ / √(b / a)`. -/
theorem ratio_rescale {a b lam : ℝ} (ha : 0 < a) (hb : 0 < b) (hlam : 0 < lam) :
    |lam * a| / Real.sqrt ((lam * a) * (b / lam)) = lam / Real.sqrt (b / a) := by
  rw [ratio_eq_sqrt_div (mul_pos hlam ha) (div_pos hb hlam)]
  have h1 : lam * a / (b / lam) = lam ^ 2 / (b / a) := by field_simp
  rw [h1, Real.sqrt_div' _ , Real.sqrt_sq hlam.le]
  exact (div_pos hb ha).le

/-- The drift `r' / (2r)` of the ratio `r = |a| / √(a b)` is `(a' / a - b' / b) / 4`. -/
private theorem drift_eq {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (|a| / Real.sqrt (a * b) * (a' / a - b' / b) / 2) / (2 * (|a| / Real.sqrt (a * b))) =
      (a' / a - b' / b) / 4 := by cas

/-- The absolute drift is at most `(|a' / a| + |b' / b|) / 4`. -/
private theorem abs_drift_le {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |(|a| / Real.sqrt (a * b) * (a' / a - b' / b) / 2) / (2 * (|a| / Real.sqrt (a * b)))| ≤
      (|a' / a| + |b' / b|) / 4 := by
  rw [drift_eq ha hb, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  exact div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)

/-- A positive function with a derivative within `S` at `s` stays positive near `s` in `S`. -/
private theorem eventually_pos_of_hasDerivWithinAt {f : ℝ → ℝ} {f' : ℝ} {S : Set ℝ} {s : ℝ}
    (hd : HasDerivWithinAt f f' S s) (hs : 0 < f s) : ∀ᶠ u in 𝓝[S] s, 0 < f u :=
  hd.continuousWithinAt.tendsto.eventually_const_lt hs

/-- The derivative of the ratio `|ah| / √(ah bh)` where both coefficients are positive. -/
private theorem hasDerivWithinAt_ratio {ah bh : ℝ → ℝ} {a' b' : ℝ} {S : Set ℝ} {s : ℝ}
    (hda : HasDerivWithinAt ah a' S s) (hdb : HasDerivWithinAt bh b' S s)
    (ha : 0 < ah s) (hb : 0 < bh s) :
    HasDerivWithinAt (fun u ↦ |ah u| / Real.sqrt (ah u * bh u))
      (|ah s| / Real.sqrt (ah s * bh s) * (a' / ah s - b' / bh s) / 2) S s := by
  have hev : (fun u ↦ |ah u| / Real.sqrt (ah u * bh u)) =ᶠ[𝓝[S] s]
      fun u ↦ Real.sqrt (ah u / bh u) := by
    filter_upwards [eventually_pos_of_hasDerivWithinAt hda ha, eventually_pos_of_hasDerivWithinAt
        hdb hb] with u hu hv
    exact ratio_eq_sqrt_div hu hv
  have hq : HasDerivWithinAt (fun u ↦ ah u / bh u) ((a' * bh s - ah s * b') / bh s ^ 2) S s :=
    hda.div hdb hb.ne'
  have hsq := hq.sqrt (div_pos ha hb).ne'
  refine (hsq.congr_of_eventuallyEq hev (ratio_eq_sqrt_div ha hb)).congr_deriv ?_
  rw [ratio_eq_sqrt_div ha hb]
  set ρ := Real.sqrt (ah s / bh s)
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr (div_pos ha hb)
  have hρ2 : ρ * ρ = ah s / bh s := Real.mul_self_sqrt (div_pos ha hb).le
  have hnum : (a' * bh s - ah s * b') / bh s ^ 2 = ρ * ρ * (a' / ah s - b' / bh s) := by grind
  rw [hnum]
  field_simp

/-- The rate `√(ah bh)` is continuous where the coefficients are. -/
private theorem continuousOn_sqrt_mul {ah bh : ℝ → ℝ} {S : Set ℝ} (hac : ContinuousOn ah S)
    (hbc : ContinuousOn bh S) : ContinuousOn (fun u ↦ Real.sqrt (ah u * bh u)) S :=
  (hac.mul hbc).sqrt

/-- The ratio `|ah| / √(ah bh)` is continuous where the coefficients are continuous and positive. -/
private theorem continuousOn_ratio {ah bh : ℝ → ℝ} {S : Set ℝ} (hac : ContinuousOn ah S)
    (hbc : ContinuousOn bh S) (hpos : ∀ u ∈ S, 0 < ah u ∧ 0 < bh u) :
    ContinuousOn (fun u ↦ |ah u| / Real.sqrt (ah u * bh u)) S :=
  hac.abs.div (continuousOn_sqrt_mul hac hbc)
    (fun u hu ↦ (sqrt_mul_pos (hpos u hu).1 (hpos u hu).2).ne')

/-- The derivative of the ratio is continuous where the coefficients and their derivatives are. -/
private theorem continuousOn_ratio_deriv {ah bh a' b' : ℝ → ℝ} {S : Set ℝ}
    (hac : ContinuousOn ah S) (hbc : ContinuousOn bh S) (ha'c : ContinuousOn a' S)
    (hb'c : ContinuousOn b' S) (hpos : ∀ u ∈ S, 0 < ah u ∧ 0 < bh u) :
    ContinuousOn (fun u ↦ |ah u| / Real.sqrt (ah u * bh u) * (a' u / ah u - b' u / bh u) / 2) S :=
  (((continuousOn_ratio hac hbc hpos).mul
    ((ha'c.div hac (fun u hu ↦ (hpos u hu).1.ne')).sub
      (hb'c.div hbc (fun u hu ↦ (hpos u hu).2.ne')))).div_const _)

/-- A vector with `v_0 = r v_1` has zero second component in the eigenframe `Tw 1 r`. -/
private theorem Tw_apply1_eq_zero {r : ℝ → ℝ} {s : ℝ} {v : R2} (hr : 0 < r s)
    (hv : v 0 = r s * v 1) :
    (Tw 1 r s v) 1 = 0 := by
  rw [Tw_apply1, hv, one_mul]
  have hq : Real.sqrt (r s) ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hrr : r s = Real.sqrt (r s) ^ 2 := (Real.sq_sqrt hr.le).symm
  generalize Real.sqrt (r s) = q at hq hrr
  rw [hrr]
  field_simp
  ring

/-- The propagator bound of Proposition 5.1 (c) on the stage window, for the weight
`wt = |y0| / Ystar` of a solution `y0` planted on the growing direction, from the entries of the
amplitude matrix, the logarithmic derivative bound `δ` on the growth phase, the ratio window
`1 ± ε`, the integral bound `Cst` on the blend phase and `bh = 0` with `y0_1 = 0` on the steer
phase. -/
theorem norm_le_of_entries {D : Frame} {Acoef : ℝ → Mat2} {R : ℝ → ℝ → Mat2}
    (h : PrePropagator D Acoef R)
    {tA tB tA' : ℝ} (hA : D.tin ≤ tA) (hAB : tA ≤ tB) (hBA' : tB ≤ tA') (hA'T : tA' < D.Tstar)
    {ah bh : ℝ → ℝ} (hahc : ContinuousOn ah D.I) (hbhc : ContinuousOn bh D.I)
    (hA0 : ∀ s ∈ D.I, ∀ v : R2, (Acoef s v) 0 = ah s * v 1)
    (hA1 : ∀ s ∈ D.I, ∀ v : R2, (Acoef s v) 1 = bh s * v 0)
    (y0 : ℝ → R2) (hy0 : ∀ s ∈ D.I, HasDerivWithinAt y0 (Acoef s (y0 s)) D.I s)
    {Ystar : ℝ} (hYs : 0 < Ystar) (hwt : ∀ t ∈ D.I, D.wt t = ‖y0 t‖ / Ystar)
    {ε : ℝ} (hε1 : ε < 1)
    (hpos : ∀ s ∈ Icc D.tin tA, 0 < ah s ∧ 0 < bh s)
    {a' b' : ℝ → ℝ} (hda : ∀ s ∈ Icc D.tin tA, HasDerivWithinAt ah (a' s) (Icc D.tin tA) s)
    (hdb : ∀ s ∈ Icc D.tin tA, HasDerivWithinAt bh (b' s) (Icc D.tin tA) s)
    (ha'c : ContinuousOn a' (Icc D.tin tA)) (hb'c : ContinuousOn b' (Icc D.tin tA))
    {δ : ℝ} (hlog : ∀ s ∈ Icc D.tin tA, |a' s / ah s| + |b' s / bh s| ≤ δ)
    (hIg : (tA - D.tin) * δ ≤ (1 + ε) * ε)
    {ρs : ℝ} (hρs : 0 ≤ ρs) (hρsε : ρs ≤ ε)
    (hdom : ∀ s ∈ Icc D.tin tA, δ / 4 * (1 + ρs ^ 2) ≤ 2 * Real.sqrt (ah s * bh s) * ρs)
    (hrw : ∀ s ∈ Icc D.tin tA, 1 - ε ≤ |ah s| / Real.sqrt (ah s * bh s) ∧
      |ah s| / Real.sqrt (ah s * bh s) ≤ 1 + ε)
    (hinit : (y0 D.tin) 0 = |ah D.tin| / Real.sqrt (ah D.tin * bh D.tin) * (y0 D.tin) 1)
    {Cst : ℝ} (hst : ∫ s in tA..tB, (|ah s| + |bh s|) ≤ Cst)
    {Ch : ℝ} (hb0 : ∀ s ∈ Icc tB tA', bh s = 0) (hy01 : ∀ s ∈ Icc tB tA', (y0 s) 1 = 0)
    (hCh : ∫ s in tB..tA', |ah s| ≤ Ch)
    {Ctl : ℝ} (htl : ∀ b, tA' ≤ b → b < D.Tstar → ∫ s in tA'..b, (|ah s| + |bh s|) ≤ Ctl) :
    ∀ τ ∈ D.I, ∀ t ∈ D.I, τ ≤ t → ‖R t τ‖ ≤
      ((1 - ε)⁻¹) ^ 2 * Real.sqrt (1 + ε ^ 2) * Real.exp ((1 + ε) ^ 2 * ε / 4) *
        Real.exp (2 * Cst) * (1 + Ch) * Real.exp (2 * Ctl) * D.wt t / D.wt τ := by
  have hε0 : 0 ≤ ε := by linarith
  have hG : Icc D.tin tA ⊆ D.I := fun u hu ↦ ⟨hu.1, hu.2.trans_lt ((hAB.trans hBA').trans_lt hA'T)⟩
  have hac := hahc.mono hG
  have hbc := hbhc.mono hG
  set γ : ℝ → ℝ := fun u ↦ Real.sqrt (ah u * bh u)
  set r : ℝ → ℝ := fun u ↦ |ah u| / Real.sqrt (ah u * bh u)
  set r' : ℝ → ℝ := fun u ↦ |ah u| / Real.sqrt (ah u * bh u) * (a' u / ah u - b' u / bh u) / 2
  have hr : ∀ s ∈ Icc D.tin tA, 0 < r s :=
    fun s hs ↦ ratio_pos (hpos s hs).1 (hpos s hs).2
  have hr' : ∀ s ∈ Icc D.tin tA, HasDerivWithinAt r (r' s) (Icc D.tin tA) s :=
    fun s hs ↦ hasDerivWithinAt_ratio (hda s hs) (hdb s hs) (hpos s hs).1 (hpos s hs).2
  have hrc : ContinuousOn r (Icc D.tin tA) := continuousOn_ratio hac hbc hpos
  have hr'c : ContinuousOn r' (Icc D.tin tA) :=
    continuousOn_ratio_deriv hac hbc ha'c hb'c hpos
  have hγc : ContinuousOn γ (Icc D.tin tA) := continuousOn_sqrt_mul hac hbc
  have hγ : ∀ s ∈ Icc D.tin tA, 0 ≤ γ s := fun s _ ↦ Real.sqrt_nonneg _
  have hah : ∀ s ∈ Icc D.tin tA, ah s = 1 * γ s * r s :=
    fun s hs ↦ eq_sqrt_mul_mul_ratio (hpos s hs).1 (hpos s hs).2
  have hbh : ∀ s ∈ Icc D.tin tA, bh s = 1 * γ s / r s :=
    fun s hs ↦ eq_sqrt_mul_div_ratio (hpos s hs).1 (hpos s hs).2
  have hdrift : ∀ s ∈ Icc D.tin tA, |r' s / (2 * r s)| ≤ δ / 4 := fun s hs ↦
    (abs_drift_le (hpos s hs).1 (hpos s hs).2).trans
      (div_le_div_of_nonneg_right (hlog s hs) (by norm_num))
  have hdom' : ∀ s ∈ Icc D.tin tA, |r' s / (2 * r s)| * (1 + ρs ^ 2) ≤ 2 * γ s * ρs :=
    fun s hs ↦ (mul_le_mul_of_nonneg_right (hdrift s hs) (by positivity)).trans (hdom s hs)
  have hεc : ContinuousOn (fun s ↦ |r' s / (2 * r s)|) (Icc D.tin tA) :=
    (hr'c.div (continuousOn_const.mul hrc) (fun s hs ↦ mul_ne_zero two_ne_zero (hr s hs).ne')).abs
  have hE : ∫ s in D.tin..tA, |r' s / (2 * r s)| ≤ (1 + ε) * ε / 4 := by
    have h1 : ∫ s in D.tin..tA, |r' s / (2 * r s)| ≤ ∫ s in D.tin..tA, δ / 4 := by
      refine intervalIntegral.integral_mono_on hA ?_ ?_ (fun s hs ↦ hdrift s hs)
      · exact (hεc.mono (by rw [uIcc_of_le hA])).intervalIntegrable
      · exact intervalIntegrable_const
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    nlinarith [h1, hIg]
  have hone : (1 : ℝ) * 1 = 1 := one_mul 1
  have hinit' : (Tw 1 r D.tin (y0 D.tin)) 1 = 0 :=
    Tw_apply1_eq_zero (hr D.tin ⟨le_rfl, hA⟩) hinit
  exact norm_le_of_budgets_letters h hA hAB hBA' hA'T hahc hbhc hA0 hA1 y0 hy0 hYs hwt
    hε1 hone hr' hrc hr'c hγc hγ hah hbh hrw hρs hρsε hdom' hE le_rfl hinit' hst hb0 hy01
    hCh htl

end AffineCore.Construction.Cascade.PropagatorBound
