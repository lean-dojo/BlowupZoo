/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Kit.ODE
import BoussinesqBlowup.Kit.Bootstrap
import CAS.CEGA
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# Scalar comparison lemmas for growth tails

Four comparison lemmas for scalar ODE inequalities, used to bound how much the growth of a layer can
still rise late in a stage. `logGrowth_le_of_envelope` integrates a rate `(1 + ε) r / m` under a
quadratic lower envelope of `m`. `overTilt_monotone` controls a pair `Θ' = (1 + ε₂) V / m`,
`V' = q Θ` with `q ≤ 0`, and `pairLaw_pos` a pair with nonnegative coefficients.
`coast_C_lower_envelope` gives quadratic lower bounds for `C` with `C' = Φ + η` and `Φ' ≥ φ_min`.
-/

public section

noncomputable section
open Real Set

namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup

/-- If `g' = (1 + ε) r / m` on `(a, b)` with `r ≤ r₀`, `|ε| ≤ e ≤ 1` and `m(s) ≥ (c₀ + c₁(s - a))²`,
then `g(s) - g(a) ≤ (1 + e) r₀ (c₀⁻¹ - (c₀ + c₁(s - a))⁻¹) / c₁` on `[a, b]`. -/
theorem logGrowth_le_of_envelope (g r m ε : ℝ → ℝ) (a b r₀ e c₀ c₁ : ℝ)
    (hgc : ContinuousOn g (Icc a b)) (hg : ∀ s ∈ Ioo a b, HasDerivAt g ((1 + ε s) * r s / m s) s)
    (hr : ∀ s ∈ Ioo a b, r s ≤ r₀) (hr₀ : 0 ≤ r₀) (hε : ∀ s ∈ Ioo a b, |ε s| ≤ e) (he : e ≤ 1)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hm : ∀ s ∈ Ioo a b, (c₀ + c₁ * (s - a)) ^ 2 ≤ m s) :
    ∀ s ∈ Icc a b, g s - g a ≤ (1 + e) * r₀ * (c₁⁻¹ * (c₀⁻¹ - (c₀ + c₁ * (s - a))⁻¹)) := by
  intro s hs
  rcases eq_or_lt_of_le hs.1 with hsa | hsa
  · subst hsa; simp
  have hab' : a < b := lt_of_lt_of_le hsa hs.2
  set K := (1 + e) * r₀ with hK
  have hK0 : 0 ≤ K :=
    mul_nonneg
        (by linarith [(abs_nonneg (ε ((a+s)/2))).trans
             (hε ((a + s) / 2) ⟨by linarith, by linarith [hs.2]⟩)]) hr₀
  set F : ℝ → ℝ := fun t ↦ -(c₁⁻¹ * (c₀ + c₁ * (t - a))⁻¹) with hF
  have hden : ∀ t ∈ Icc a b, 0 < c₀ + c₁ * (t - a) := fun t ht ↦ by nlinarith [ht.1]
  have hFd : ∀ t ∈ Ioo a b, HasDerivAt F ((c₀ + c₁ * (t - a)) ^ 2)⁻¹ t := by
    intro t ht
    have hpos := hden t (Ioo_subset_Icc_self ht)
    have h1 : HasDerivAt (fun t ↦ c₀ + c₁ * (t - a)) c₁ t := by cas
    have h2 := (h1.inv hpos.ne')
    have h3 := h2.const_mul c₁⁻¹ |>.neg
    refine h3.congr_deriv ?_
    field_simp
  have hFc : ContinuousOn F (Icc a b) := by
    apply ContinuousOn.neg; apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.inv₀ (by fun_prop)
    intro t ht; exact (hden t ht).ne'
  set H : ℝ → ℝ := fun t ↦ g t - K * F t with hH
  have hHc : ContinuousOn H (Icc a b) := hgc.sub (continuousOn_const.mul hFc)
  have hHd : ∀ t ∈ Ioo a b,
      HasDerivAt H ((1 + ε t) * r t / m t - K * ((c₀ + c₁ * (t - a)) ^ 2)⁻¹) t :=
    fun t ht ↦ (hg t ht).sub ((hFd t ht).const_mul K)
  have hH' : ∀ t ∈ interior (Icc a b), deriv H t ≤ 0 := by
    rw [interior_Icc]; intro t ht; rw [(hHd t ht).deriv]
    have hr1 := hr t ht
    have hεt := hε t ht
    have hmt := hm t ht
    have hq : 0 < (c₀ + c₁ * (t - a)) ^ 2 := pow_pos (hden t (Ioo_subset_Icc_self ht)) 2
    have hmpos : 0 < m t := lt_of_lt_of_le hq hmt
    have h1e : 0 ≤ 1 + ε t := by linarith [neg_abs_le (ε t)]
    have hnum : (1 + ε t) * r t ≤ K := by
      rw [hK]
      rcases le_or_gt 0 (r t) with hr0 | hr0
      · exact mul_le_mul (by linarith [le_abs_self (ε t)]) hr1 hr0
            (by linarith [(abs_nonneg (ε t)).trans hεt])
      · have h1 : (1 + ε t) * r t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1e hr0.le
        have h2 : 0 ≤ (1 + e) * r₀ := mul_nonneg (by linarith [(abs_nonneg (ε t)).trans hεt]) hr₀
        linarith
    have h2 : (1 + ε t) * r t / m t ≤ K / m t := div_le_div_of_nonneg_right hnum hmpos.le
    have h3 : K / m t ≤ K / (c₀ + c₁ * (t - a)) ^ 2 := div_le_div_of_nonneg_left hK0 hq hmt
    have h4 : K / (c₀ + c₁ * (t - a)) ^ 2 = K * ((c₀ + c₁ * (t - a)) ^ 2)⁻¹ := div_eq_mul_inv _ _
    linarith
  have hHdiff : DifferentiableOn ℝ H (interior (Icc a b)) := by
    rw [interior_Icc]; intro t ht; exact (hHd t ht).differentiableAt.differentiableWithinAt
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc a b) hHc hHdiff hH'
  have key := hanti (left_mem_Icc.2 hab'.le) ⟨hs.1, hs.2⟩ hs.1
  have hFa : F a = -(c₁⁻¹ * c₀⁻¹) := by simp [hF]
  simp only [hH] at key
  rw [hFa] at key
  have : K * F s - K * (-(c₁⁻¹ * c₀⁻¹)) = K * (c₁⁻¹ * (c₀⁻¹ - (c₀ + c₁ * (s - a))⁻¹)) := by
    simp only [hF]; ring
  linarith

/-- For `Θ' = (1 + ε₂) V / m` and `V' = q Θ` with `q ≤ 0`, `m > 0`, `1 + ε₂ ≥ 0`, `Θ > 0` and
`V ≥ 0` on `[a, b]`: `V` does not increase, `Θ` does not decrease, and the ratio `V/Θ` does not
increase. -/
theorem overTilt_monotone (Θ V q ε₂ m : ℝ → ℝ) (a b : ℝ)
    (hΘc : ContinuousOn Θ (Icc a b)) (hVc : ContinuousOn V (Icc a b))
    (hΘ : ∀ s ∈ Ioo a b, HasDerivAt Θ ((1 + ε₂ s) * V s / m s) s)
    (hV : ∀ s ∈ Ioo a b, HasDerivAt V (q s * Θ s) s)
    (hq : ∀ s ∈ Ioo a b, q s ≤ 0) (hm : ∀ s ∈ Ioo a b, 0 < m s) (hε : ∀ s ∈ Ioo a b, 0 ≤ 1 + ε₂ s)
    (hΘpos : ∀ s ∈ Icc a b, 0 < Θ s) (hVnn : ∀ s ∈ Icc a b, 0 ≤ V s) :
    ∀ s ∈ Icc a b, V s ≤ V a ∧ Θ a ≤ Θ s ∧ V s / Θ s ≤ V a / Θ a := by
  intro s hs
  have hab : a ≤ b := hs.1.trans hs.2
  have hVanti : AntitoneOn V (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hVc ?_ ?_
    · rw [interior_Icc]; intro t ht; exact (hV t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro t ht; rw [(hV t ht).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (hq t ht) (hΘpos t (Ioo_subset_Icc_self ht)).le
  have hΘmono : MonotoneOn Θ (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hΘc ?_ ?_
    · rw [interior_Icc]; intro t ht; exact (hΘ t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro t ht; rw [(hΘ t ht).deriv]
      exact div_nonneg (mul_nonneg (hε t ht) (hVnn t (Ioo_subset_Icc_self ht))) (hm t ht).le
  have h1 : V s ≤ V a := hVanti (left_mem_Icc.2 hab) hs hs.1
  have h2 : Θ a ≤ Θ s := hΘmono (left_mem_Icc.2 hab) hs hs.1
  refine ⟨h1, h2, ?_⟩
  have hΘa := hΘpos a (left_mem_Icc.2 hab)
  calc V s / Θ s ≤ V s / Θ a := div_le_div_of_nonneg_left (hVnn s hs) hΘa h2
    _ ≤ V a / Θ a := div_le_div_of_nonneg_right h1 hΘa.le

/-- For `G' = P W` and `W' = Q G` with `P, Q ≥ 0`, `G(a) > 0` and `W(a) ≥ 0`, both components stay
at least their initial values on `[a, b]`. -/
theorem pairLaw_pos (G W P Q : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hGc : ContinuousOn G (Icc a b)) (hWc : ContinuousOn W (Icc a b))
    (hG : ∀ s ∈ Ioo a b, HasDerivAt G (P s * W s) s)
    (hW : ∀ s ∈ Ioo a b, HasDerivAt W (Q s * G s) s)
    (hP : ∀ s ∈ Ioo a b, 0 ≤ P s) (hQ : ∀ s ∈ Ioo a b, 0 ≤ Q s) (hGa : 0 < G a) (hWa : 0 ≤ W a) :
    ∀ s ∈ Icc a b, G a ≤ G s ∧ W a ≤ W s := by
  have key : ∀ c, c ≤ b → (∀ s ∈ Icc a c, 0 < G s) → ∀ s ∈ Icc a c, G a ≤ G s ∧ W a ≤ W s := by
    intro c hcb hpos s hs
    have hac : a ≤ c := hs.1.trans hs.2
    have hsub : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hcb
    have hIoo : Ioo a c ⊆ Ioo a b := Ioo_subset_Ioo_right hcb
    have hWmono : MonotoneOn W (Icc a c) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a c) (hWc.mono hsub) ?_ ?_
      · rw [interior_Icc]; intro t ht;
            exact (hW t (hIoo ht)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]; intro t ht; rw [(hW t (hIoo ht)).deriv]
        exact mul_nonneg (hQ t (hIoo ht)) (hpos t (Ioo_subset_Icc_self ht)).le
    have hWnn : ∀ t ∈ Icc a c, 0 ≤ W t := fun t ht ↦ hWa.trans (hWmono (left_mem_Icc.2 hac) ht ht.1)
    have hGmono : MonotoneOn G (Icc a c) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a c) (hGc.mono hsub) ?_ ?_
      · rw [interior_Icc]; intro t ht;
            exact (hG t (hIoo ht)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]; intro t ht; rw [(hG t (hIoo ht)).deriv]
        exact mul_nonneg (hP t (hIoo ht)) (hWnn t (Ioo_subset_Icc_self ht))
    exact ⟨hGmono (left_mem_Icc.2 hac) hs hs.1, hWmono (left_mem_Icc.2 hac) hs hs.1⟩
  have hposAll : ∀ t ∈ Icc a b, 0 < G t := by
    refine BoussinesqBlowup.Kit.continuity_induction a b hab (fun t ↦ 0 < G t) hGa ?_ ?_
    · have heq : {t ∈ Icc a b | ∀ s ∈ Icc a t, 0 < G s} =
          {t ∈ Icc a b | ∀ s ∈ Icc a t, G a ≤ G s} := by
        ext t; constructor
        · rintro ⟨ht, h⟩; exact ⟨ht, fun s hs ↦ (key t ht.2 h s hs).1⟩
        · rintro ⟨ht, h⟩; exact ⟨ht, fun s hs ↦ hGa.trans_le (h s hs)⟩
      rw [heq]
      refine isClosed_of_closure_subset fun t ht ↦ ?_
      have htI : t ∈ Icc a b := by
        have h1 : closure {t ∈ Icc a b | ∀ s ∈ Icc a t, G a ≤ G s} ⊆ closure (Icc a b) :=
          closure_mono fun x hx ↦ hx.1
        have h2 := h1 ht
        rwa [closure_Icc] at h2
      refine ⟨htI, fun s hs ↦ ?_⟩
      rcases eq_or_lt_of_le hs.2 with hst | hst
      · subst hst
        have hcl : IsClosed {x ∈ Icc a b | G a ≤ G x} := by
          have := hGc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := G a))
          simpa [Set.preimage, Set.inter_def, Set.mem_Ici, and_comm] using this
        have hsub : {t ∈ Icc a b | ∀ s ∈ Icc a t, G a ≤ G s} ⊆ {x ∈ Icc a b | G a ≤ G x} :=
          fun x hx ↦ ⟨hx.1, hx.2 x ⟨hx.1.1, le_rfl⟩⟩
        exact (hcl.closure_subset_iff.2 hsub ht).2
      · obtain ⟨x, hx, hxs⟩ : ∃ x ∈ {t ∈ Icc a b | ∀ s ∈ Icc a t, G a ≤ G s}, s < x := by
          have := mem_closure_iff_nhds.1 ht (Ioi s) (Ioi_mem_nhds hst)
          obtain ⟨x, hx1, hx2⟩ := this
          exact ⟨x, hx2, hx1⟩
        exact hx.2 s ⟨hs.1, hxs.le⟩
    · intro t ht hall
      have hGt : 0 < G t := hall t ⟨ht.1, le_rfl⟩
      have hcont : ContinuousWithinAt G (Icc a b) t := hGc t ⟨ht.1, ht.2.le⟩
      have hev : ∀ᶠ s in nhdsWithin t (Icc a b), 0 < G s := hcont.eventually (lt_mem_nhds hGt)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨ε, hε, hball⟩ := hev
      refine ⟨ε, hε, fun s hs hsb ↦ ?_⟩
      rcases le_or_gt s t with hst | hst
      · exact hall s ⟨by linarith [hs.1, ht.1], hst⟩
      · have hd : dist s t < ε := by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [hs.2]
        exact hball hd ⟨ht.1.trans hs.1, hsb⟩
  intro s hs
  exact key b le_rfl hposAll s hs

/-- If `C' = Φ + η` with `|η| ≤ η_max` and `Φ' ≥ φ_min`, then `Φ(s) ≥ Φ(a) + φ_min (s - a)` and
`C(s) ≥ C(a) + (Φ(a) - η_max)(s - a) + φ_min (s - a)²/2` on `[a, b]`. -/
theorem coast_C_lower_envelope (C Φ η dΦ : ℝ → ℝ) (a b φmin ηmax : ℝ)
    (hCc : ContinuousOn C (Icc a b)) (hΦc : ContinuousOn Φ (Icc a b))
    (hC : ∀ s ∈ Ioo a b, HasDerivAt C (Φ s + η s) s) (hΦ : ∀ s ∈ Ioo a b, HasDerivAt Φ (dΦ s) s)
    (hdΦ : ∀ s ∈ Ioo a b, φmin ≤ dΦ s) (hη : ∀ s ∈ Ioo a b, |η s| ≤ ηmax) :
    ∀ s ∈ Icc a b, Φ a + φmin * (s - a) ≤ Φ s ∧
    C a + (Φ a - ηmax) * (s - a) + φmin * (s - a) ^ 2 / 2 ≤ C s := by
  intro s hs
  have hab : a ≤ b := hs.1.trans hs.2
  have hΦlow : ∀ t ∈ Icc a b, Φ a + φmin * (t - a) ≤ Φ t := by
    have hdiff : DifferentiableOn ℝ Φ (interior (Icc a b)) := by
      rw [interior_Icc]; intro t ht; exact (hΦ t ht).differentiableAt.differentiableWithinAt
    have h := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hΦc hdiff (C := φmin) (by
      rw [interior_Icc]; intro t ht; rw [(hΦ t ht).deriv]; exact hdΦ t ht)
    intro t ht; have := h a (left_mem_Icc.2 hab) t ht ht.1; linarith
  refine ⟨hΦlow s hs, ?_⟩
  set L : ℝ → ℝ := fun t ↦ C a + (Φ a - ηmax) * (t - a) + φmin * (t - a) ^ 2 / 2 with hL
  have hLd : ∀ t, HasDerivAt L ((Φ a - ηmax) + φmin * (t - a)) t := by
    intro t
    have h :=
      ((hasDerivAt_const t (C a)).add (((hasDerivAt_id' t).sub_const a).const_mul (Φ a - ηmax))).add
      (((((hasDerivAt_id' t).sub_const a).pow 2).const_mul φmin).div_const 2)
    exact h.congr_deriv (by ring)
  have hKc : ContinuousOn (fun t ↦ C t - L t) (Icc a b) :=
    hCc.sub (fun t _ ↦ (hLd t).continuousAt.continuousWithinAt)
  have hKdiff : DifferentiableOn ℝ (fun t ↦ C t - L t) (interior (Icc a b)) := by
    rw [interior_Icc]; intro t ht;
        exact ((hC t ht).sub (hLd t)).differentiableAt.differentiableWithinAt
  have hKmono := monotoneOn_of_deriv_nonneg (convex_Icc a b) hKc hKdiff (by
    rw [interior_Icc]; intro t ht
    have hd : HasDerivAt (fun t ↦ C t - L t) ((Φ t + η t) - ((Φ a - ηmax) + φmin * (t - a))) t :=
      (hC t ht).sub (hLd t)
    rw [hd.deriv]
    have h1 := hΦlow t (Ioo_subset_Icc_self ht)
    have h2 := neg_abs_le (η t); have h3 := hη t ht
    linarith)
  have h4 : C a - L a ≤ C s - L s := hKmono (left_mem_Icc.2 hab) hs hs.1
  have hLa : L a = C a := by simp [hL]
  rw [hLa] at h4
  change L s ≤ C s
  linarith

end EulerBlowup.Ring.Tower
