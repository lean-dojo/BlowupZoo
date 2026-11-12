/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Hypotheses

public import AffineCore.Cascade.Framework.PropagatorExists
import AffineCore.Framework.ODE.Gronwall
import AffineCore.Framework.ODE.Linear
import BoussinesqBlowup.Layer.Propagator
import CAS.CEGA

/-!
# Propagator bounds on the phases of a stage

The bounds behind Proposition 5.1 (c). A crude Grönwall bound `‖R t τ‖ ≤ exp(∫ ‖A‖)` turns into a
bound relative to any nonvanishing solution `y` on a budget window (`bound_of_budget`). On a growth
window, in an eigenframe `T` where the system reads `u₊' = γ u₊ - ε u₋`, `u₋' = -γ u₋ - ε u₊`, the
cone `|u₋| ≤ ρs u₊` is invariant (`cone_invariant`) and gives `bound_of_window`. On a hold window,
where the second row of the matrix vanishes, the bound is `1 + Ch` (`bound_of_hold`).
`weightBound_telescope` chains bounds on consecutive intervals.
-/

public section

noncomputable section
open Real Set MeasureTheory intervalIntegral
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.Construction.Cascade.PropagatorEstimates

open AffineCore.CascadeClasses

/-- Backward Grönwall bound: a solution of `Y' = A Y` with `‖A‖ ≤ m` satisfies
`‖Y s‖ ≤ exp(∫_s^t m) ‖Y t‖` for `s ≤ t`. -/
private theorem gronwall_lower (A : ℝ → Mat2) (a b : ℝ) (Y : ℝ → R2)
    (hY : ∀ u ∈ Icc a b, HasDerivWithinAt Y (A u (Y u)) (Icc a b) u) (m : ℝ → ℝ)
    (hm : ContinuousOn m (Icc a b)) (hAm : ∀ u ∈ Icc a b, ‖A u‖ ≤ m u) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ‖Y s‖ ≤ Real.exp (∫ u in s..t, m u) * ‖Y t‖ := by
  intro s hs t ht hst
  set σ : ℝ → ℝ := fun u ↦ s + t - u with hσ
  have hmaps : MapsTo σ (Icc s t) (Icc s t) := fun u hu ↦
    ⟨by simp only [hσ]; linarith [hu.2], by simp only [hσ]; linarith [hu.1]⟩
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have hσd : ∀ u, HasDerivWithinAt σ (-1) (Icc s t) u := fun u ↦
    ((hasDerivAt_id' u).const_sub (s + t)).hasDerivWithinAt
  have hσc : Continuous σ := continuous_const.sub continuous_id
  have hYr : ∀ u ∈ Icc s t,
      HasDerivWithinAt (Y ∘ σ) ((-(A (σ u))) ((Y ∘ σ) u)) (Icc s t) u := by
    intro u hu
    have h1 : HasDerivWithinAt Y (A (σ u) (Y (σ u))) (Icc s t) (σ u) :=
      (hY (σ u) (hsub (hmaps hu))).mono hsub
    have h2 := h1.scomp u (hσd u) hmaps
    refine h2.congr_deriv ?_
    simp only [Function.comp_apply, neg_one_smul, neg_apply]
  have hmr : ContinuousOn (m ∘ σ) (Icc s t) := (hm.mono hsub).comp hσc.continuousOn hmaps
  have hAmr : ∀ u ∈ Icc s t, ‖-(A (σ u))‖ ≤ (m ∘ σ) u := fun u hu ↦ by
    rw [norm_neg]; exact hAm _ (hsub (hmaps hu))
  have hg := BoussinesqBlowup.Layer.linProp_gronwall (fun u ↦ -(A (σ u))) s t (Y ∘ σ)
      hYr (m ∘ σ) hmr
    hAmr s ⟨le_rfl, hst⟩ t ⟨hst, le_rfl⟩ hst
  have hσs : σ s = t := by simp only [hσ]; ring
  have hσt : σ t = s := by simp only [hσ]; ring
  have hint : ∫ u in s..t, m (σ u) = ∫ u in s..t, m u := by cas
  simp only [Function.comp_apply, hσs, hσt] at hg
  rw [hint] at hg
  exact hg

/-- Each column `u ↦ R u τ v` of a propagator solves the system. -/
private theorem column_hasDerivWithinAt {D : Frame} {Acoef : ℝ → Mat2} {R : ℝ → ℝ → Mat2}
    (h : PrePropagator D Acoef R) {J : Set ℝ} (hJ : J ⊆ D.cdom) {τ : ℝ} (hτ : τ ∈ D.cdom)
    (v : R2) : ∀ u ∈ J, HasDerivWithinAt (fun u ↦ R u τ v) (Acoef u (R u τ v)) J u := by
  intro u hu
  have := ((h.eqn τ hτ u (hJ hu)).clm_apply (hasDerivAt_const u v)).hasDerivWithinAt (s := J)
  refine this.congr_deriv ?_
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, map_zero, add_zero]

/-- A propagator satisfies `‖R t τ‖ ≤ exp(∫_τ^t m)` when `‖A‖ ≤ m`. -/
theorem norm_le_exp {D : Frame} {Acoef : ℝ → Mat2} {R : ℝ → ℝ → Mat2}
    (h : PrePropagator D Acoef R) {a b : ℝ} (hab : Icc a b ⊆ D.cdom) (m : ℝ → ℝ)
    (hm : ContinuousOn m (Icc a b)) (hAm : ∀ u ∈ Icc a b, ‖Acoef u‖ ≤ m u) :
    ∀ τ ∈ Icc a b, ∀ t ∈ Icc a b, τ ≤ t → ‖R t τ‖ ≤ Real.exp (∫ u in τ..t, m u) := by
  intro τ hτ t ht hτt
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le (fun v ↦ ?_)
  have hg := BoussinesqBlowup.Layer.linProp_gronwall Acoef a b (fun u ↦ R u τ v)
    (column_hasDerivWithinAt h hab (hab hτ) v) m hm hAm τ hτ t ht hτt
  simpa only [h.init τ (hab hτ), ContinuousLinearMap.id_apply] using hg

/-- For `m ≥ 0` the integral of `m` over a subinterval is at most its integral over the window. -/
private theorem budget_mono {m : ℝ → ℝ} {a b τ t : ℝ} (hm : ContinuousOn m (Icc a b))
    (hm0 : ∀ u ∈ Icc a b, 0 ≤ m u) (hτ : τ ∈ Icc a b) (ht : t ∈ Icc a b) (hτt : τ ≤ t) :
    ∫ u in τ..t, m u ≤ ∫ u in a..b, m u := by
  have hab : a ≤ b := hτ.1.trans hτ.2
  refine intervalIntegral.integral_mono_interval hτ.1 hτt ht.2 ?_ ?_
  · exact (ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall (fun u hu ↦ hm0 u ⟨hu.1.le, hu.2⟩))
  · exact (hm.mono (by rw [uIcc_of_le hab])).intervalIntegrable

/-- On a window with `∫ m ≤ C` and `‖A‖ ≤ m`, a propagator satisfies
`‖R t τ‖ ≤ exp(2C) ‖y t‖ / ‖y τ‖` for any nonvanishing solution `y`. -/
theorem bound_of_budget {D : Frame} {Acoef : ℝ → Mat2} {R : ℝ → ℝ → Mat2}
    (h : PrePropagator D Acoef R) {a b : ℝ} (hab : Icc a b ⊆ D.cdom) (m : ℝ → ℝ)
    (hm : ContinuousOn m (Icc a b)) (hm0 : ∀ u ∈ Icc a b, 0 ≤ m u)
    (hAm : ∀ u ∈ Icc a b, ‖Acoef u‖ ≤ m u) {C : ℝ} (hC : ∫ u in a..b, m u ≤ C)
    (y : ℝ → R2) (hy : ∀ u ∈ Icc a b, HasDerivWithinAt y (Acoef u (y u)) (Icc a b) u)
    (hy0 : ∀ u ∈ Icc a b, y u ≠ 0) :
    ∀ τ ∈ Icc a b, ∀ t ∈ Icc a b, τ ≤ t → ‖R t τ‖ ≤ Real.exp (2 * C) * ‖y t‖ / ‖y τ‖ := by
  intro τ hτ t ht hτt
  have hI : ∫ u in τ..t, m u ≤ C := (budget_mono hm hm0 hτ ht hτt).trans hC
  have hexp : Real.exp (∫ u in τ..t, m u) ≤ Real.exp C := Real.exp_le_exp.mpr hI
  have h1 : ‖R t τ‖ ≤ Real.exp C := (norm_le_exp h hab m hm hAm τ hτ t ht hτt).trans hexp
  have h2 : ‖y τ‖ ≤ Real.exp C * ‖y t‖ :=
    (gronwall_lower Acoef a b y hy m hm hAm τ hτ t ht hτt).trans
      (mul_le_mul_of_nonneg_right hexp (norm_nonneg _))
  have hyτ : 0 < ‖y τ‖ := norm_pos_iff.mpr (hy0 τ hτ)
  rw [le_div_iff₀ hyτ]
  calc ‖R t τ‖ * ‖y τ‖ ≤ Real.exp C * (Real.exp C * ‖y t‖) :=
        mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (2 * C) * ‖y t‖ := by rw [two_mul, Real.exp_add]; ring

/-- Bounds `C1 ρ(t) / ρ(τ)` on `[a, b]` and `C2 ρ(t) / ρ(τ)` on `[b, c]`, with `C1, C2 ≥ 1`, give
`C1 C2 ρ(t) / ρ(τ)` on `[a, c]`, by the cocycle property. -/
theorem weightBound_telescope {R : ℝ → ℝ → Mat2} {ρ : ℝ → ℝ} {J : Set ℝ}
    (hcoc : ∀ τ ∈ J, ∀ u ∈ J, ∀ t ∈ J, (R t u).comp (R u τ) = R t τ)
    {a b c : ℝ} (hJ : Icc a c ⊆ J) (hb : b ∈ Icc a c) (hρ : ∀ u ∈ Icc a c, 0 < ρ u)
    {C1 C2 : ℝ} (hC1 : 1 ≤ C1) (hC2 : 1 ≤ C2)
    (h1 : ∀ τ ∈ Icc a b, ∀ t ∈ Icc a b, τ ≤ t → ‖R t τ‖ ≤ C1 * ρ t / ρ τ)
    (h2 : ∀ τ ∈ Icc b c, ∀ t ∈ Icc b c, τ ≤ t → ‖R t τ‖ ≤ C2 * ρ t / ρ τ) :
    ∀ τ ∈ Icc a c, ∀ t ∈ Icc a c, τ ≤ t → ‖R t τ‖ ≤ C1 * C2 * ρ t / ρ τ := by
  intro τ hτ t ht hτt
  have hρτ := hρ τ hτ
  have hρt := hρ t ht
  have hC1' : 0 ≤ C1 := zero_le_one.trans hC1
  have hC2' : 0 ≤ C2 := zero_le_one.trans hC2
  rcases le_total t b with htb | hbt
  · have hn := h1 τ ⟨hτ.1, hτt.trans htb⟩ t ⟨ht.1, htb⟩ hτt
    refine hn.trans (div_le_div_of_nonneg_right ?_ hρτ.le)
    nlinarith [mul_nonneg hC1' hρt.le]
  · rcases le_total b τ with hbτ | hτb
    · have hn := h2 τ ⟨hbτ, hτ.2⟩ t ⟨hbt, ht.2⟩ hτt
      refine hn.trans (div_le_div_of_nonneg_right ?_ hρτ.le)
      nlinarith [mul_nonneg hC2' hρt.le]
    · have hρb := hρ b hb
      have e := hcoc τ (hJ hτ) b (hJ hb) t (hJ ht)
      have n1 := h1 τ ⟨hτ.1, hτb⟩ b ⟨hb.1, le_rfl⟩ hτb
      have n2 := h2 b ⟨le_rfl, hb.2⟩ t ⟨hbt, ht.2⟩ hbt
      calc ‖R t τ‖ = ‖(R t b).comp (R b τ)‖ := by rw [e]
        _ ≤ ‖R t b‖ * ‖R b τ‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (C2 * ρ t / ρ b) * (C1 * ρ b / ρ τ) :=
            mul_le_mul n2 n1 (norm_nonneg _) (div_nonneg (mul_nonneg hC2' hρt.le) hρb.le)
        _ = C1 * C2 * ρ t / ρ τ := by cas

/-- `‖w‖² = w_0² + w_1²` in the plane. -/
theorem norm_sq_R2 (w : R2) : ‖w‖ ^ 2 = w 0 * w 0 + w 1 * w 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; ring

/-- A component of a vector function has the component of its derivative. -/
private theorem hasDerivWithinAt_apply {u : ℝ → R2} {u' : R2} {S : Set ℝ} {s : ℝ}
    (h : HasDerivWithinAt u u' S s) (i : Fin 2) :
    HasDerivWithinAt (fun x ↦ u x i) (u' i) S s :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt s h

/-- `|2 e p q| ≤ |e| (p² + q²)`, both signs. -/
private theorem two_eps_prod_le (e p q : ℝ) : -(2 * e * (p * q)) ≤ |e| * (p * p + q * q) ∧
    2 * e * (p * q) ≤ |e| * (p * p + q * q) := by
  have hb : 2 * |p * q| ≤ p * p + q * q := by
    rw [abs_mul]; nlinarith [sq_nonneg (|p| - |q|), abs_mul_abs_self p, abs_mul_abs_self q]
  have ha : |2 * e * (p * q)| = |e| * (2 * |p * q|) := by grind
  have hc : |2 * e * (p * q)| ≤ |e| * (p * p + q * q) := by
    rw [ha]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  refine ⟨?_, (le_abs_self _).trans hc⟩
  have hn := neg_abs_le (2 * e * (p * q))
  linarith

/-- The energy `up ^ 2 + um ^ 2` stays between the Gronwall bounds with rate `2 * (γ + |ε|)`. -/
private theorem energy_mem_Icc {up um γ ε : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hupc : ContinuousOn up (Icc a b)) (humc : ContinuousOn um (Icc a b))
    (hup : ∀ t ∈ Ioo a b, HasDerivAt up (γ t * up t - ε t * um t) t)
    (hum : ∀ t ∈ Ioo a b, HasDerivAt um (-(γ t * um t) - ε t * up t) t)
    (hγc : ContinuousOn γ (Icc a b)) (hεc : ContinuousOn ε (Icc a b))
    (hγ : ∀ t ∈ Icc a b, 0 ≤ γ t) :
    up b * up b + um b * um b ∈
      Icc (Real.exp (∫ u in a..b, -(2 * (γ u + |ε u|))) * (up a * up a + um a * um a))
        (Real.exp (∫ u in a..b, 2 * (γ u + |ε u|)) * (up a * up a + um a * um a)) := by
  have hf : ContinuousOn (fun t ↦ up t * up t + um t * um t) (Icc a b) :=
    (hupc.mul hupc).add (humc.mul humc)
  have hd := fun t ht ↦ ((hup t ht).mul (hup t ht)).add ((hum t ht).mul (hum t ht))
  have hk : ContinuousOn (fun u ↦ 2 * (γ u + |ε u|)) (Icc a b) :=
    continuousOn_const.mul (hγc.add (continuous_abs.comp_continuousOn hεc))
  have hlo := ODE.scalar_gronwall_lower (k := fun u ↦ -(2 * (γ u + |ε u|))) hab hf hd hk.neg
    fun t ht ↦ by
      have h4 := mul_nonneg (hγ t (Ioo_subset_Icc_self ht)) (mul_self_nonneg (up t))
      nlinarith [(two_eps_prod_le (ε t) (up t) (um t)).2, h4]
  have hhi := ODE.scalar_gronwall hab hf hd hk fun t ht ↦ by
    have h4 := mul_nonneg (hγ t (Ioo_subset_Icc_self ht)) (mul_self_nonneg (um t))
    nlinarith [(two_eps_prod_le (ε t) (up t) (um t)).1, h4]
  exact ⟨hlo, hhi⟩

/-- The cone `|u₋| ≤ ρs |u₊|` is invariant for the eigenframe system when `|ε| (1 - ρs²) ≤ 2 γ ρs`.
-/
private theorem cone_invariant {up um γ ε : ℝ → ℝ} {a b ρs : ℝ} (hab : a ≤ b) (hρs : 0 ≤ ρs)
    (hρs1 : ρs ≤ 1)
    (hupc : ContinuousOn up (Icc a b)) (humc : ContinuousOn um (Icc a b))
    (hup : ∀ t ∈ Ioo a b, HasDerivAt up (γ t * up t - ε t * um t) t)
    (hum : ∀ t ∈ Ioo a b, HasDerivAt um (-(γ t * um t) - ε t * up t) t)
    (hγ : ∀ t ∈ Ioo a b, 0 ≤ γ t)
    (hdom : ∀ t ∈ Ioo a b, |ε t| * (1 - ρs ^ 2) ≤ 2 * γ t * ρs)
    (h0 : |um a| ≤ ρs * |up a|) :
    ∀ t ∈ Icc a b, |um t| ≤ ρs * |up t| := by
  set q : ℝ → ℝ := fun t ↦ um t * um t - ρs ^ 2 * (up t * up t) with hq
  have hqc : ContinuousOn q (Icc a b) :=
    (humc.mul humc).sub (continuousOn_const.mul (hupc.mul hupc))
  have hqd : ∀ t ∈ Ioo a b, HasDerivAt q
      (((-(γ t * um t) - ε t * up t) * um t + um t * (-(γ t * um t) - ε t * up t)) -
        ρs ^ 2 * ((γ t * up t - ε t * um t) * up t + up t * (γ t * up t - ε t * um t))) t :=
    fun t ht ↦ ((hum t ht).mul (hum t ht)).sub (((hup t ht).mul (hup t ht)).const_mul _)
  have hanti : AntitoneOn q (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hqc
    · rw [interior_Icc]
      exact fun t ht ↦ (hqd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hqd t ht).deriv]
      have h1 := hdom t ht
      have h2 : 2 * ρs * (|up t| * |um t|) ≤ ρs ^ 2 * (up t * up t) + um t * um t := by
        nlinarith [sq_nonneg (ρs * |up t| - |um t|), abs_mul_abs_self (up t),
          abs_mul_abs_self (um t)]
      have h3 : -(ε t * (up t * um t)) ≤ |ε t| * (|up t| * |um t|) := by
        rw [← abs_mul (up t) (um t), ← abs_mul (ε t) (up t * um t)]; exact neg_le_abs _
      have h4 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (abs_nonneg (up t)) (abs_nonneg (um t)))
      have h5 := mul_le_mul_of_nonneg_left h2 (hγ t ht)
      have h6 : 0 ≤ 1 - ρs ^ 2 := by nlinarith
      have h7 := mul_le_mul_of_nonneg_left h3 h6
      nlinarith [h4, h5, h7, hγ t ht, mul_self_nonneg (um t), mul_self_nonneg (up t)]
  intro t ht
  have hmono := hanti ⟨le_rfl, hab⟩ ht ht.1
  have hqa : q a ≤ 0 := by
    have h1 : |um a| * |um a| ≤ ρs * |up a| * (ρs * |up a|) :=
      mul_le_mul h0 h0 (abs_nonneg _) (mul_nonneg hρs (abs_nonneg _))
    rw [abs_mul_abs_self] at h1
    simp only [hq]
    nlinarith [abs_mul_abs_self (up a), h1]
  have hqt : um t * um t ≤ ρs ^ 2 * (up t * up t) := by linarith
  have hsq : |um t| ^ 2 ≤ (ρs * |up t|) ^ 2 := by
    rw [mul_pow, sq_abs, sq_abs]; nlinarith [hqt]
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hρs (abs_nonneg _))).mp hsq

/-- In the invariant cone, a positive growing component stays positive. -/
private theorem up_pos {up um γ ε : ℝ → ℝ} {a b ρs : ℝ}
    (hupc : ContinuousOn up (Icc a b)) (humc : ContinuousOn um (Icc a b))
    (hup : ∀ t ∈ Ioo a b, HasDerivAt up (γ t * up t - ε t * um t) t)
    (hum : ∀ t ∈ Ioo a b, HasDerivAt um (-(γ t * um t) - ε t * up t) t)
    (hγc : ContinuousOn γ (Icc a b)) (hεc : ContinuousOn ε (Icc a b))
    (hγ : ∀ t ∈ Icc a b, 0 ≤ γ t)
    (hcone : ∀ t ∈ Icc a b, |um t| ≤ ρs * |up t|) (h0 : 0 < up a) :
    ∀ t ∈ Icc a b, 0 < up t := by
  have hne : ∀ t ∈ Icc a b, up t ≠ 0 := by
    intro t ht hzero
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
    have hsub' : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo le_rfl ht.2
    have hlow := (energy_mem_Icc ht.1 (hupc.mono hsub) (humc.mono hsub)
      (fun s hs ↦ hup s (hsub' hs)) (fun s hs ↦ hum s (hsub' hs)) (hγc.mono hsub)
      (hεc.mono hsub) (fun s hs ↦ hγ s (hsub hs))).1
    have hum0 : um t = 0 := by
      have := hcone t ht
      rw [hzero, abs_zero, mul_zero] at this
      exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
    simp only [hzero, hum0, mul_zero, add_zero] at hlow
    have hpos : 0 < up a * up a + um a * um a := by nlinarith [mul_self_nonneg (um a)]
    have := mul_pos (Real.exp_pos (∫ u in a..t, -(2 * (γ u + |ε u|)))) hpos
    linarith
  intro t ht
  by_contra hle
  have hle : up t ≤ 0 := not_lt.mp hle
  have hivt := intermediate_value_Icc' ht.1 (hupc.mono (Icc_subset_Icc le_rfl ht.2))
  have hmem : (0 : ℝ) ∈ Icc (up t) (up a) := ⟨hle, h0.le⟩
  obtain ⟨c, hc, hc0⟩ := hivt hmem
  exact hne c ⟨hc.1, hc.2.trans ht.2⟩ hc0

/-- The eigenframe components of a solution are continuous on the window and solve the eigenframe
system there. -/
private theorem window_components {Acoef : ℝ → Mat2} {a b : ℝ} (T T' : ℝ → Mat2) (γ ε : ℝ → ℝ)
    (hT : ∀ s ∈ Icc a b, HasDerivWithinAt T (T' s) (Icc a b) s)
    (hconj0 : ∀ s ∈ Icc a b, ∀ v : R2,
      (T' s v + T s (Acoef s v)) 0 = γ s * (T s v) 0 - ε s * (T s v) 1)
    (hconj1 : ∀ s ∈ Icc a b, ∀ v : R2,
      (T' s v + T s (Acoef s v)) 1 = -(γ s * (T s v) 1) - ε s * (T s v) 0)
    (y : ℝ → R2) (hy : ∀ s ∈ Icc a b, HasDerivWithinAt y (Acoef s (y s)) (Icc a b) s) :
    (ContinuousOn (fun s ↦ (T s (y s)) 0) (Icc a b) ∧
      ContinuousOn (fun s ↦ (T s (y s)) 1) (Icc a b)) ∧
    (∀ s ∈ Ioo a b, HasDerivAt (fun s ↦ (T s (y s)) 0)
      (γ s * (T s (y s)) 0 - ε s * (T s (y s)) 1) s) ∧
    (∀ s ∈ Ioo a b, HasDerivAt (fun s ↦ (T s (y s)) 1)
      (-(γ s * (T s (y s)) 1) - ε s * (T s (y s)) 0) s) := by
  have hu : ∀ s ∈ Icc a b,
      HasDerivWithinAt (fun s ↦ T s (y s)) (T' s (y s) + T s (Acoef s (y s))) (Icc a b) s :=
    fun s hs ↦ (hT s hs).clm_apply (hy s hs)
  refine ⟨⟨fun s hs ↦ (hasDerivWithinAt_apply (hu s hs) 0).continuousWithinAt,
    fun s hs ↦ (hasDerivWithinAt_apply (hu s hs) 1).continuousWithinAt⟩, ?_, ?_⟩
  · intro s hs
    have h := (hasDerivWithinAt_apply (hu s (Ioo_subset_Icc_self hs)) 0).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)
    rw [hconj0 s (Ioo_subset_Icc_self hs)] at h
    exact h
  · intro s hs
    have h := (hasDerivWithinAt_apply (hu s (Ioo_subset_Icc_self hs)) 1).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)
    rw [hconj1 s (Ioo_subset_Icc_self hs)] at h
    exact h

/-- On a growth window with eigenframe `T` of condition number at most `r0`, drift `ε` with
`∫ |ε| ≤ E`, and a solution `y0` in the cone `|u₋| ≤ ρs u₊`, a propagator satisfies
`‖R t τ‖ ≤ r0² √(1 + ρs²) exp((1 + ρs) E) ‖y0 t‖ / ‖y0 τ‖`. -/
private theorem bound_of_window {D : Frame} {Acoef : ℝ → Mat2} {R : ℝ → ℝ → Mat2}
    (h : PrePropagator D Acoef R) {a b : ℝ} (hab : Icc a b ⊆ D.cdom)
    (T Tinv T' : ℝ → Mat2) (γ ε : ℝ → ℝ) {r0 ρs E : ℝ}
    (hT : ∀ s ∈ Icc a b, HasDerivWithinAt T (T' s) (Icc a b) s)
    (hTinv : ∀ s ∈ Icc a b, ∀ v : R2, Tinv s (T s v) = v)
    (hcond : ∀ s ∈ Icc a b, ‖T s‖ * ‖Tinv s‖ ≤ r0)
    (hγc : ContinuousOn γ (Icc a b)) (hεc : ContinuousOn ε (Icc a b))
    (hγ : ∀ s ∈ Icc a b, 0 ≤ γ s)
    (hconj0 : ∀ s ∈ Icc a b, ∀ v : R2,
      (T' s v + T s (Acoef s v)) 0 = γ s * (T s v) 0 - ε s * (T s v) 1)
    (hconj1 : ∀ s ∈ Icc a b, ∀ v : R2,
      (T' s v + T s (Acoef s v)) 1 = -(γ s * (T s v) 1) - ε s * (T s v) 0)
    (hρs : 0 ≤ ρs) (hE : ∫ s in a..b, |ε s| ≤ E)
    (y0 : ℝ → R2) (hy0 : ∀ s ∈ Icc a b, HasDerivWithinAt y0 (Acoef s (y0 s)) (Icc a b) s)
    (hpos : ∀ s ∈ Icc a b, 0 < (T s (y0 s)) 0)
    (hcone : ∀ s ∈ Icc a b, |(T s (y0 s)) 1| ≤ ρs * (T s (y0 s)) 0) :
    ∀ τ ∈ Icc a b, ∀ t ∈ Icc a b, τ ≤ t →
      ‖R t τ‖ ≤ r0 ^ 2 * Real.sqrt (1 + ρs ^ 2) * Real.exp ((1 + ρs) * E) * ‖y0 t‖ / ‖y0 τ‖ := by
  intro τ hτ t ht hτt
  have hab' : a ≤ b := hτ.1.trans hτ.2
  have hsub : Icc τ t ⊆ Icc a b := Icc_subset_Icc hτ.1 ht.2
  have hτw : τ ∈ Icc τ t := ⟨le_rfl, hτt⟩
  have htw : t ∈ Icc τ t := ⟨hτt, le_rfl⟩
  have hT' : ∀ s ∈ Icc τ t, HasDerivWithinAt T (T' s) (Icc τ t) s :=
    fun s hs ↦ (hT s (hsub hs)).mono hsub
  have hc0 : ∀ s ∈ Icc τ t, ∀ v : R2,
      (T' s v + T s (Acoef s v)) 0 = γ s * (T s v) 0 - ε s * (T s v) 1 :=
    fun s hs ↦ hconj0 s (hsub hs)
  have hc1 : ∀ s ∈ Icc τ t, ∀ v : R2,
      (T' s v + T s (Acoef s v)) 1 = -(γ s * (T s v) 1) - ε s * (T s v) 0 :=
    fun s hs ↦ hconj1 s (hsub hs)
  have hεabs : ContinuousOn (fun s ↦ |ε s|) (Icc a b) := continuous_abs.comp_continuousOn hεc
  have hγc' : ContinuousOn γ (Icc τ t) := hγc.mono hsub
  have hεc' : ContinuousOn ε (Icc τ t) := hεc.mono hsub
  have hγ' : ∀ s ∈ Icc τ t, 0 ≤ γ s := fun s hs ↦ hγ s (hsub hs)
  have huIcc : uIcc τ t ⊆ Icc a b := by rw [uIcc_of_le hτt]; exact hsub
  set K : ℝ := ∫ s in τ..t, (γ s + |ε s|) with hK
  set L : ℝ := ∫ s in τ..t, (γ s - ρs * |ε s|) with hL
  have hKL : K - L = (1 + ρs) * ∫ s in τ..t, |ε s| := by
    have hi1 : IntervalIntegrable (fun s ↦ γ s + |ε s|) volume τ t :=
      ((hγc.add hεabs).mono huIcc).intervalIntegrable
    have hi2 : IntervalIntegrable (fun s ↦ γ s - ρs * |ε s|) volume τ t :=
      ((hγc.sub (continuousOn_const.mul hεabs)).mono huIcc).intervalIntegrable
    rw [hK, hL, ← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun s _ ↦ by ring)
  have hint_le : ∫ s in τ..t, |ε s| ≤ E := by
    refine le_trans ?_ hE
    refine intervalIntegral.integral_mono_interval hτ.1 hτt ht.2 ?_ ?_
    · exact (ae_restrict_iff' measurableSet_Ioc).mpr
        (Filter.Eventually.of_forall (fun u _ ↦ abs_nonneg _))
    · exact (hεabs.mono (by rw [uIcc_of_le hab'])).intervalIntegrable
  have hKLE : K + -L ≤ (1 + ρs) * E := by nlinarith
  obtain ⟨⟨h0c, _⟩, h0d, _⟩ := window_components T T' γ ε hT' hc0 hc1 y0
    (fun s hs ↦ (hy0 s (hsub hs)).mono hsub)
  have hlow : Real.exp L * (T τ (y0 τ)) 0 ≤ (T t (y0 t)) 0 := by
    refine ODE.scalar_gronwall_lower (f := fun s ↦ (T s (y0 s)) 0)
      (f' := fun s ↦ γ s * (T s (y0 s)) 0 - ε s * (T s (y0 s)) 1)
      (k := fun s ↦ γ s - ρs * |ε s|) hτt h0c h0d
      (hγc'.sub (continuousOn_const.mul (hεabs.mono hsub))) ?_
    intro s hs
    have hs' := hsub (Ioo_subset_Icc_self hs)
    have e1 : ε s * (T s (y0 s)) 1 ≤ |ε s| * |(T s (y0 s)) 1| := by
      rw [← abs_mul]; exact le_abs_self _
    have e2 := mul_le_mul_of_nonneg_left (hcone s hs') (abs_nonneg (ε s))
    linarith
  have hM : ‖R t τ‖ ≤ ‖Tinv t‖ * Real.exp K * ‖T τ‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v ↦ ?_)
    have hy : ∀ s ∈ Icc τ t,
        HasDerivWithinAt (fun s ↦ R s τ v) (Acoef s (R s τ v)) (Icc τ t) s := by
      intro s hs
      have := ((h.eqn τ (hab hτ) s (hab (hsub hs))).clm_apply
        (hasDerivAt_const s v)).hasDerivWithinAt (s := Icc τ t)
      refine this.congr_deriv ?_
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, map_zero, add_zero]
    obtain ⟨⟨g0c, g1c⟩, g0d, g1d⟩ := window_components T T' γ ε hT' hc0 hc1 (fun s ↦ R s τ v) hy
    have hen := (energy_mem_Icc hτt g0c g1c g0d g1d hγc' hεc' hγ').2
    have hKK : ∫ u in τ..t, 2 * (γ u + |ε u|) = 2 * K := by cas
    have hen' : ‖T t (R t τ v)‖ ^ 2 ≤ Real.exp (2 * K) * ‖T τ (R τ τ v)‖ ^ 2 := by
      rw [norm_sq_R2, norm_sq_R2, ← hKK]; exact hen
    rw [h.init τ (hab hτ), ContinuousLinearMap.id_apply] at hen'
    have hu : ‖T t (R t τ v)‖ ≤ Real.exp K * ‖T τ v‖ := by
      have hexp2 : Real.exp (2 * K) = Real.exp K ^ 2 := by
        rw [pow_two, ← Real.exp_add, two_mul]
      have h2 : ‖T t (R t τ v)‖ ^ 2 ≤ (Real.exp K * ‖T τ v‖) ^ 2 := by
        rw [mul_pow, ← hexp2]; exact hen'
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h2
    calc ‖R t τ v‖ = ‖Tinv t (T t (R t τ v))‖ := by rw [hTinv t ht]
      _ ≤ ‖Tinv t‖ * ‖T t (R t τ v)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖Tinv t‖ * (Real.exp K * ‖T τ v‖) := mul_le_mul_of_nonneg_left hu (norm_nonneg _)
      _ ≤ ‖Tinv t‖ * (Real.exp K * (‖T τ‖ * ‖v‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _)
            (Real.exp_pos _).le) (norm_nonneg _)
      _ = ‖Tinv t‖ * Real.exp K * ‖T τ‖ * ‖v‖ := by ring
  have hup_le : ∀ s ∈ Icc τ t, (T s (y0 s)) 0 ≤ ‖T s‖ * ‖y0 s‖ := fun s _ ↦
    ((le_abs_self _).trans (BoussinesqBlowup.abs_apply_le_norm _ 0)).trans
      (ContinuousLinearMap.le_opNorm _ _)
  have hposτ := hpos τ hτ
  have hnorm_u0τ : ‖T τ (y0 τ)‖ ≤ Real.sqrt (1 + ρs ^ 2) * (T τ (y0 τ)) 0 := by
    have hc := hcone τ hτ
    have h2 : ‖T τ (y0 τ)‖ ^ 2 ≤ (Real.sqrt (1 + ρs ^ 2) * (T τ (y0 τ)) 0) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), norm_sq_R2]
      have := mul_le_mul hc hc (abs_nonneg _) (mul_nonneg hρs hposτ.le)
      rw [abs_mul_abs_self] at this
      nlinarith [this]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hposτ.le)).mp h2
  have hy0τ : ‖y0 τ‖ ≤ ‖Tinv τ‖ * (Real.sqrt (1 + ρs ^ 2) * (T τ (y0 τ)) 0) :=
    calc ‖y0 τ‖ = ‖Tinv τ (T τ (y0 τ))‖ := by rw [hTinv τ hτ]
      _ ≤ ‖Tinv τ‖ * ‖T τ (y0 τ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖Tinv τ‖ * (Real.sqrt (1 + ρs ^ 2) * (T τ (y0 τ)) 0) :=
          mul_le_mul_of_nonneg_left hnorm_u0τ (norm_nonneg _)
  have hupτ : (T τ (y0 τ)) 0 ≤ Real.exp (-L) * (‖T t‖ * ‖y0 t‖) := by
    have h1 : Real.exp L * (T τ (y0 τ)) 0 ≤ ‖T t‖ * ‖y0 t‖ := hlow.trans (hup_le t htw)
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-L)).le
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h2
  have hy0τ_pos : 0 < ‖y0 τ‖ := by
    by_contra hn
    have hz : ‖y0 τ‖ = 0 := le_antisymm (not_lt.mp hn) (norm_nonneg _)
    have := hup_le τ hτw
    rw [hz, mul_zero] at this
    linarith
  rw [le_div_iff₀ hy0τ_pos]
  have hr0t : ‖T t‖ * ‖Tinv t‖ ≤ r0 := hcond t ht
  have hr0τ : ‖T τ‖ * ‖Tinv τ‖ ≤ r0 := hcond τ hτ
  have hr0 : 0 ≤ r0 := le_trans (by positivity) hr0t
  have hexpKL : Real.exp K * Real.exp (-L) ≤ Real.exp ((1 + ρs) * E) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hKLE
  have hsq : 0 ≤ Real.sqrt (1 + ρs ^ 2) := Real.sqrt_nonneg _
  calc ‖R t τ‖ * ‖y0 τ‖
      ≤ (‖Tinv t‖ * Real.exp K * ‖T τ‖) *
          (‖Tinv τ‖ * (Real.sqrt (1 + ρs ^ 2) * (T τ (y0 τ)) 0)) :=
        mul_le_mul hM hy0τ (norm_nonneg _) (by positivity)
    _ ≤ (‖Tinv t‖ * Real.exp K * ‖T τ‖) *
          (‖Tinv τ‖ * (Real.sqrt (1 + ρs ^ 2) * (Real.exp (-L) * (‖T t‖ * ‖y0 t‖)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hupτ hsq) (norm_nonneg _)) (by positivity)
    _ = (‖T t‖ * ‖Tinv t‖) * (‖T τ‖ * ‖Tinv τ‖) * Real.sqrt (1 + ρs ^ 2) *
          (Real.exp K * Real.exp (-L)) * ‖y0 t‖ := by ring
    _ ≤ r0 * r0 * Real.sqrt (1 + ρs ^ 2) * Real.exp ((1 + ρs) * E) * ‖y0 t‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        refine mul_le_mul (mul_le_mul (mul_le_mul hr0t hr0τ (by positivity) hr0) le_rfl hsq
          (mul_nonneg hr0 hr0)) hexpKL (by positivity) (mul_nonneg (mul_nonneg hr0 hr0) hsq)
    _ = r0 ^ 2 * Real.sqrt (1 + ρs ^ 2) * Real.exp ((1 + ρs) * E) * ‖y0 t‖ := by ring

/-- `bound_of_window` with the cone condition required only at the start of the window. -/
theorem bound_of_window_init {D : Frame} {Acoef : ℝ → Mat2} {R : ℝ → ℝ → Mat2}
    (h : PrePropagator D Acoef R) {a b : ℝ} (hab : Icc a b ⊆ D.cdom)
    (T Tinv T' : ℝ → Mat2) (γ ε : ℝ → ℝ) {r0 ρs E : ℝ}
    (hT : ∀ s ∈ Icc a b, HasDerivWithinAt T (T' s) (Icc a b) s)
    (hTinv : ∀ s ∈ Icc a b, ∀ v : R2, Tinv s (T s v) = v)
    (hcond : ∀ s ∈ Icc a b, ‖T s‖ * ‖Tinv s‖ ≤ r0)
    (hγc : ContinuousOn γ (Icc a b)) (hεc : ContinuousOn ε (Icc a b))
    (hγ : ∀ s ∈ Icc a b, 0 ≤ γ s)
    (hconj0 : ∀ s ∈ Icc a b, ∀ v : R2,
      (T' s v + T s (Acoef s v)) 0 = γ s * (T s v) 0 - ε s * (T s v) 1)
    (hconj1 : ∀ s ∈ Icc a b, ∀ v : R2,
      (T' s v + T s (Acoef s v)) 1 = -(γ s * (T s v) 1) - ε s * (T s v) 0)
    (hρs : 0 ≤ ρs) (hρs1 : ρs ≤ 1)
    (hdom : ∀ s ∈ Icc a b, |ε s| * (1 - ρs ^ 2) ≤ 2 * γ s * ρs)
    (hE : ∫ s in a..b, |ε s| ≤ E)
    (y0 : ℝ → R2) (hy0 : ∀ s ∈ Icc a b, HasDerivWithinAt y0 (Acoef s (y0 s)) (Icc a b) s)
    (hpos0 : 0 < (T a (y0 a)) 0) (hcone0 : |(T a (y0 a)) 1| ≤ ρs * (T a (y0 a)) 0) :
    ∀ τ ∈ Icc a b, ∀ t ∈ Icc a b, τ ≤ t →
      ‖R t τ‖ ≤ r0 ^ 2 * Real.sqrt (1 + ρs ^ 2) * Real.exp ((1 + ρs) * E) * ‖y0 t‖ / ‖y0 τ‖ := by
  intro τ hτ t ht hτt
  have hab' : a ≤ b := hτ.1.trans hτ.2
  obtain ⟨⟨h0c, h1c⟩, h0d, h1d⟩ := window_components T T' γ ε hT hconj0 hconj1 y0 hy0
  have hcone' : ∀ s ∈ Icc a b, |(T s (y0 s)) 1| ≤ ρs * |(T s (y0 s)) 0| :=
    cone_invariant hab' hρs hρs1 h0c h1c h0d h1d (fun s hs ↦ hγ s (Ioo_subset_Icc_self hs))
      (fun s hs ↦ hdom s (Ioo_subset_Icc_self hs)) (by rwa [abs_of_pos hpos0])
  have hpos : ∀ s ∈ Icc a b, 0 < (T s (y0 s)) 0 :=
    up_pos h0c h1c h0d h1d hγc hεc hγ hcone' hpos0
  have hcone : ∀ s ∈ Icc a b, |(T s (y0 s)) 1| ≤ ρs * (T s (y0 s)) 0 := fun s hs ↦ by
    have := hcone' s hs
    rwa [abs_of_pos (hpos s hs)] at this
  exact bound_of_window h hab T Tinv T' γ ε hT hTinv hcond hγc hεc hγ hconj0 hconj1 hρs hE y0 hy0
    hpos hcone τ hτ t ht hτt

/-- On a hold window where the second row of the matrix vanishes, `∫ |ah| ≤ Ch` and `y0` has zero
second component, a propagator satisfies `‖R t τ‖ ≤ (1 + Ch) ‖y0 t‖ / ‖y0 τ‖`. -/
theorem bound_of_hold {D : Frame} {Acoef : ℝ → Mat2} {R : ℝ → ℝ → Mat2}
    (h : PrePropagator D Acoef R) {a b : ℝ} (hab : Icc a b ⊆ D.cdom) (ah : ℝ → ℝ)
    (hahc : ContinuousOn ah (Icc a b))
    (hA0 : ∀ s ∈ Icc a b, ∀ v : R2, (Acoef s v) 0 = ah s * v 1)
    (hA1 : ∀ s ∈ Icc a b, ∀ v : R2, (Acoef s v) 1 = 0) {Ch : ℝ}
    (hCh : ∫ s in a..b, |ah s| ≤ Ch)
    (y0 : ℝ → R2) (hy0 : ∀ s ∈ Icc a b, HasDerivWithinAt y0 (Acoef s (y0 s)) (Icc a b) s)
    (hy01 : ∀ s ∈ Icc a b, (y0 s) 1 = 0) (hy0ne : ∀ s ∈ Icc a b, y0 s ≠ 0) :
    ∀ τ ∈ Icc a b, ∀ t ∈ Icc a b, τ ≤ t → ‖R t τ‖ ≤ (1 + Ch) * ‖y0 t‖ / ‖y0 τ‖ := by
  intro τ hτ t ht hτt
  have hab' : a ≤ b := hτ.1.trans hτ.2
  have hsub : Icc τ t ⊆ Icc a b := Icc_subset_Icc hτ.1 ht.2
  have huIcc : uIcc τ t ⊆ Icc a b := by rw [uIcc_of_le hτt]; exact hsub
  have hCh0 : 0 ≤ Ch :=
    le_trans (intervalIntegral.integral_nonneg hab' (fun u _ ↦ abs_nonneg _)) hCh
  have hbudget : ∫ s in τ..t, |ah s| ≤ Ch := by
    refine le_trans ?_ hCh
    refine intervalIntegral.integral_mono_interval hτ.1 hτt ht.2 ?_ ?_
    · exact (ae_restrict_iff' measurableSet_Ioc).mpr
        (Filter.Eventually.of_forall (fun u _ ↦ abs_nonneg _))
    · exact ((continuous_abs.comp_continuousOn hahc).mono
        (by rw [uIcc_of_le hab'])).intervalIntegrable
  have hnhds : ∀ s ∈ Ioo τ t, Icc a b ∈ 𝓝 s := fun s hs ↦
    Icc_mem_nhds (lt_of_le_of_lt hτ.1 hs.1) (lt_of_lt_of_le hs.2 ht.2)
  have h00 : (y0 t) 0 = (y0 τ) 0 := by
    have hc : ContinuousOn (fun s ↦ (y0 s) 0) (Icc τ t) := fun s hs ↦
      ((hasDerivWithinAt_apply (hy0 s (hsub hs)) 0).continuousWithinAt).mono hsub
    have hd : ∀ s ∈ Ioo τ t, HasDerivAt (fun s ↦ (y0 s) 0) 0 s := by
      intro s hs
      have hs' : s ∈ Icc a b := hsub (Ioo_subset_Icc_self hs)
      have hd := (hasDerivWithinAt_apply (hy0 s hs') 0).hasDerivAt (hnhds s hs)
      rw [hA0 s hs', hy01 s hs', mul_zero] at hd
      exact hd
    exact ODE.eq_of_hasDerivAt_zero hc hd t ⟨hτt, le_rfl⟩
  have hy0eq : y0 t = y0 τ := by
    have hall : ∀ i : Fin 2, (y0 t) i = (y0 τ) i := by
      rw [Fin.forall_fin_two]
      exact ⟨h00, by rw [hy01 t ht, hy01 τ hτ]⟩
    exact PiLp.ext hall
  have hM : ‖R t τ‖ ≤ 1 + Ch := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) (fun v ↦ ?_)
    have hy : ∀ s ∈ Icc a b,
        HasDerivWithinAt (fun s ↦ R s τ v) (Acoef s (R s τ v)) (Icc a b) s := by
      intro s hs
      have := ((h.eqn τ (hab hτ) s (hab hs)).clm_apply (hasDerivAt_const s v)).hasDerivWithinAt
        (s := Icc a b)
      refine this.congr_deriv ?_
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, map_zero, add_zero]
    have h1const : ∀ t' ∈ Icc τ t, (R t' τ v) 1 = v 1 := by
      have hc1 : ContinuousOn (fun s ↦ (R s τ v) 1) (Icc τ t) := fun s hs ↦
        ((hasDerivWithinAt_apply (hy s (hsub hs)) 1).continuousWithinAt).mono hsub
      have hd1 : ∀ s ∈ Ioo τ t, HasDerivAt (fun s ↦ (R s τ v) 1) 0 s := by
        intro s hs
        have hs' : s ∈ Icc a b := hsub (Ioo_subset_Icc_self hs)
        have hd := (hasDerivWithinAt_apply (hy s hs') 1).hasDerivAt (hnhds s hs)
        rw [hA1 s hs'] at hd
        exact hd
      intro t' ht'
      have := ODE.eq_of_hasDerivAt_zero hc1 hd1 t' ht'
      rw [h.init τ (hab hτ)] at this
      simpa using this
    have hd0 : ∀ s ∈ Ioo τ t, HasDerivAt (fun s ↦ (R s τ v) 0) (ah s * v 1) s := by
      intro s hs
      have hs' : s ∈ Icc a b := hsub (Ioo_subset_Icc_self hs)
      have hd := (hasDerivWithinAt_apply (hy s hs') 0).hasDerivAt (hnhds s hs)
      rw [hA0 s hs', h1const s (Ioo_subset_Icc_self hs)] at hd
      exact hd
    have hc0 : ContinuousOn (fun s ↦ (R s τ v) 0) (Icc τ t) := fun s hs ↦
      ((hasDerivWithinAt_apply (hy s (hsub hs)) 0).continuousWithinAt).mono hsub
    have hftc : ∫ s in τ..t, ah s * v 1 = (R t τ v) 0 - (R τ τ v) 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτt hc0 hd0
        (((hahc.mul continuousOn_const).mono huIcc).intervalIntegrable)
    rw [h.init τ (hab hτ)] at hftc
    simp only [ContinuousLinearMap.coe_id', id_eq] at hftc
    have hI : |∫ s in τ..t, ah s * v 1| ≤ Ch * ‖v‖ := by
      rw [intervalIntegral.integral_mul_const, abs_mul]
      exact mul_le_mul ((intervalIntegral.abs_integral_le_integral_abs hτt).trans hbudget)
        (BoussinesqBlowup.abs_apply_le_norm v 1) (abs_nonneg _) hCh0
    have hdiff : ‖R t τ v - v‖ ≤ Ch * ‖v‖ := by
      have hsq : ‖R t τ v - v‖ ^ 2 = (∫ s in τ..t, ah s * v 1) ^ 2 := by
        rw [norm_sq_R2, PiLp.sub_apply, PiLp.sub_apply, h1const t ⟨hτt, le_rfl⟩, sub_self,
          mul_zero, add_zero, hftc]
        ring
      have h2 : ‖R t τ v - v‖ ^ 2 ≤ (Ch * ‖v‖) ^ 2 := by
        rw [hsq]
        have hb := abs_le.mp hI
        exact sq_le_sq' hb.1 hb.2
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hCh0 (norm_nonneg _))).mp h2
    calc ‖R t τ v‖ = ‖v + (R t τ v - v)‖ := by rw [add_sub_cancel]
      _ ≤ ‖v‖ + ‖R t τ v - v‖ := norm_add_le _ _
      _ ≤ ‖v‖ + Ch * ‖v‖ := by linarith [hdiff]
      _ = (1 + Ch) * ‖v‖ := by ring
  have hpos : 0 < ‖y0 τ‖ := norm_pos_iff.mpr (hy0ne τ hτ)
  rw [le_div_iff₀ hpos, hy0eq]
  exact mul_le_mul_of_nonneg_right hM (norm_nonneg _)

end AffineCore.Construction.Cascade.PropagatorEstimates
