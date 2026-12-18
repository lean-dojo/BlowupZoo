/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Proofs.Planar.CurlFreePrimitive
import AffineCore.Framework.Planar.MixedDerivBridge
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.TangentCone.Prod

public import AffineCore.Design.Statement.Planar
import BoussinesqBlowup.Lit.BogovskiiPiece
import BoussinesqBlowup.CurlInversion.Basic
import AffineCore.Cascade.Proofs.Planar.BogovskiiOperator
import AffineCore.Cascade.Proofs.Planar.SubstPressure
import AffineCore.Cascade.Proofs.Planar.SubstNormBounds
import AffineCore.Cascade.Framework.Planar.SlabCalculus
import CAS.CEGA

/-!
# Lemma 3.1 (e): the curl inverse on time-dependent data

For `E` of class `C^k` on a time slab `S × ℝ²` and vanishing outside radius `R` at every time, the
field `(t, x) ↦ Rc φ₀ (E t) x` is `C^k` on the slab, commutes with the time derivative when `k ≥ 1`,
and its space-time `C^k` norm is at most `CkR φ₀ k R` times that of `E`
(`RotatedBogovskiiTimeStatement.proof`).

Joint regularity in time and space comes from writing the Bogovskii field in polar coordinates
(`e31PolH`, `e31PolΨ`, `e31PolΦ`, through `bogPiece` of the Boussinesq library) and
differentiating under the integral sign with a local vanishing condition (`E31LocVanish`) in place
of a dominating function. The norm bound applies Lemma 3.1 (c) at each time to the time derivatives
(`bnd_main`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology InnerProductSpace Metric
open scoped ContDiff ENNReal NNReal

namespace AffineCore.Planar

open BoussinesqBlowup TwoScale BoussinesqBlowup.Lit

namespace RotatedBogovskiiTimeStatement

open PDE

/-- Local vanishing of a family `H (q, u)`: near each parameter `q₀ ∈ A` the integrand vanishes in
`u` outside one compact set. It replaces a dominating function in the parametric integral lemmas
below. -/
def E31LocVanish {P : Type} [PseudoMetricSpace P] {F : Type} [Zero F] (A : Set P) (S : Set ℝ)
    (H : P × ℝ → F) : Prop :=
  ∀ q₀ ∈ A, ∃ ε : ℝ, 0 < ε ∧ ∃ k : Set ℝ, IsCompact k ∧
    ∀ q ∈ A, dist q q₀ < ε → ∀ u ∈ S, u ∉ k → H (q, u) = 0

/-- A continuous family with `E31LocVanish` on a closed set has, near each parameter, an integrable
bound in `u` that holds uniformly in the parameter. -/
private theorem e31_locVanish_bound {P : Type} [NormedAddCommGroup P] [ProperSpace P]
    {F : Type} [NormedAddCommGroup F] {A : Set P} (hA : IsClosed A) {S : Set ℝ}
    {H : P × ℝ → F} (hH : ContinuousOn H (A ×ˢ univ))
    (h0 : E31LocVanish A S H) {q₀ : P} (hq₀ : q₀ ∈ A) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ bound : ℝ → ℝ, Integrable bound (volume.restrict S) ∧
      ∀ q ∈ A, dist q q₀ < ε → ∀ u ∈ S, ‖H (q, u)‖ ≤ bound u := by
  obtain ⟨ε, hε, k, hk, hvan⟩ := h0 q₀ hq₀
  have hK : IsCompact ((A ∩ closedBall q₀ ε) ×ˢ k) :=
    ((isCompact_closedBall q₀ ε).inter_left hA).prod hk
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hH.mono (prod_mono inter_subset_left (subset_univ _)))
  have hkvol : (volume.restrict S) k ≠ ⊤ :=
    ((Measure.restrict_apply_le S k).trans_lt hk.measure_lt_top).ne
  refine ⟨ε, hε, k.indicator fun _ ↦ M, ?_, fun q hq hqd ↦ ?_⟩
  · exact (integrable_indicator_iff hk.measurableSet).mpr (integrableOn_const hkvol)
  · intro u hu
    by_cases huk : u ∈ k
    · rw [indicator_of_mem huk]
      exact hM (q, u) ⟨⟨hq, mem_closedBall.mpr hqd.le⟩, huk⟩
    · rw [indicator_of_notMem huk, hvan q hq hqd u hu huk, norm_zero]

/-- Under `E31LocVanish` and continuity, each slice `u ↦ H (q, u)` is integrable on `S`. -/
private theorem e31_locVanish_integrable {P : Type} [NormedAddCommGroup P]
    [ProperSpace P] {F : Type} [NormedAddCommGroup F] {A : Set P} (hA : IsClosed A)
    {S : Set ℝ} (hS : MeasurableSet S) {H : P × ℝ → F} (hH : ContinuousOn H (A ×ˢ univ))
    (h0 : E31LocVanish A S H) {q : P} (hq : q ∈ A) :
    Integrable (fun u ↦ H (q, u)) (volume.restrict S) := by
  obtain ⟨ε, hε, bound, hbi, hb⟩ := e31_locVanish_bound hA hH h0 hq
  have hc : Continuous fun u ↦ H (q, u) :=
    hH.comp_continuous (continuous_const.prodMk continuous_id) fun u ↦ mk_mem_prod hq (mem_univ u)
  exact hbi.mono' hc.aestronglyMeasurable
    (ae_restrict_of_forall_mem hS (hb q hq (by rw [dist_self]; exact hε)))

/-- Under `E31LocVanish` and continuity, the parametric integral `q ↦ ∫_S H (q, u) du` is continuous
on the closed set `A`. -/
private theorem e31_continuousOn_param {P : Type} [NormedAddCommGroup P] [ProperSpace P]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {A : Set P} (hA : IsClosed A)
    {S : Set ℝ} (hS : MeasurableSet S) {H : P × ℝ → F} (hH : ContinuousOn H (A ×ˢ univ))
    (h0 : E31LocVanish A S H) : ContinuousOn (fun q ↦ ∫ u in S, H (q, u)) A := by
  intro q₀ hq₀
  obtain ⟨ε, hε, bound, hbi, hb⟩ := e31_locVanish_bound hA hH h0 hq₀
  have hnear : ∀ᶠ q in 𝓝[A] q₀, q ∈ A ∧ dist q q₀ < ε :=
    eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds q₀ hε))
  refine continuousWithinAt_of_dominated ?_
    (hnear.mono fun q hq ↦ ae_restrict_of_forall_mem hS (hb q hq.left hq.right)) hbi ?_
  · exact hnear.mono fun q hq ↦ (hH.comp_continuous (continuous_const.prodMk continuous_id)
      fun u ↦ mk_mem_prod hq.left (mem_univ u)).aestronglyMeasurable
  · exact Eventually.of_forall fun u ↦
      (hH.comp (continuous_id.prodMk continuous_const).continuousOn
        fun q hq ↦ mk_mem_prod hq (mem_univ _)).continuousWithinAt hq₀

/-- The derivative of `H` in the parameter variable only, read off the derivative within `A × ℝ`. -/
def e31Dparam {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : Set P) (H : P × ℝ → F) (z : P × ℝ) :
    P →L[ℝ] F :=
  (fderivWithin ℝ H (A ×ˢ univ) z).comp (ContinuousLinearMap.inl ℝ P ℝ)

/-- Where `H` is differentiable within `A × ℝ`, each slice `q ↦ H (q, u)` has derivative
`e31Dparam A H (q, u)` within `A`. -/
private theorem e31_dparam_slice {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : Set P} {H : P × ℝ → F} {q : P} {u : ℝ}
    (hd : DifferentiableWithinAt ℝ H (A ×ˢ univ) (q, u)) :
    HasFDerivWithinAt (fun q' ↦ H (q', u)) (e31Dparam A H (q, u)) A q :=
  hd.hasFDerivWithinAt.comp q (hasFDerivAt_prodMk_left q u).hasFDerivWithinAt
    fun _ hq' ↦ mk_mem_prod hq' (mem_univ _)

/-- The parameter derivative of a `C^(n+1)` family is `C^n`. -/
private theorem e31_dparam_contDiffOn {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : Set P} (hU : UniqueDiffOn ℝ A)
    {H : P × ℝ → F} {n : ℕ} (hH : ContDiffOn ℝ (n + 1) H (A ×ˢ univ)) :
    ContDiffOn ℝ n (e31Dparam A H) (A ×ˢ univ) :=
  (hH.fderivWithin (hU.prod uniqueDiffOn_univ) (by norm_cast)).clm_comp contDiffOn_const

/-- The parameter derivative inherits local vanishing from the family. -/
private theorem e31_dparam_locVanish {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : Set P} (hU : UniqueDiffOn ℝ A) {S : Set ℝ}
    {H : P × ℝ → F} (hd : DifferentiableOn ℝ H (A ×ˢ univ)) (h0 : E31LocVanish A S H) :
    E31LocVanish A S (e31Dparam A H) := by
  intro q₀ hq₀
  obtain ⟨ε, hε, k, hk, hvan⟩ := h0 q₀ hq₀
  refine ⟨ε, hε, k, hk, fun q hq hqd u hu huk ↦ ?_⟩
  have h1 := e31_dparam_slice (hd (q, u) ⟨hq, mem_univ _⟩)
  have hzero : (fun q' ↦ H (q', u)) =ᶠ[𝓝[A] q] fun _ ↦ 0 := by
    have hball : ∀ᶠ q' in 𝓝[A] q, q' ∈ A ∧ dist q' q₀ < ε :=
      eventually_mem_nhdsWithin.and
        (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball.mpr hqd)))
    exact hball.mono fun q' hq' ↦ hvan q' hq'.left hq'.right u hu huk
  have h2 : HasFDerivWithinAt (fun q' ↦ H (q', u)) (0 : P →L[ℝ] F) A q :=
    (hasFDerivWithinAt_const (0 : F) q A).congr_of_eventuallyEq hzero (hvan q hq hqd u hu huk)
  exact (hU q hq).eq h1 h2

/-- Differentiation under the integral sign: for a convex closed parameter set with nonempty
interior and a `C^(n+1)` family with local vanishing, the integral has derivative
`∫_S e31Dparam A H (q, u)` within `A`. -/
private theorem e31_hasFDerivWithinAt_param {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [ProperSpace P] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Set P} (hAc : Convex ℝ A) (hAcl : IsClosed A) (hAi : (interior A).Nonempty)
    {S : Set ℝ} (hS : MeasurableSet S) {H : P × ℝ → F} {n : ℕ}
    (hH : ContDiffOn ℝ (n + 1) H (A ×ˢ univ)) (h0 : E31LocVanish A S H) {q : P} (hq : q ∈ A) :
    HasFDerivWithinAt (fun q' ↦ ∫ u in S, H (q', u)) (∫ u in S, e31Dparam A H (q, u)) A q := by
  have hU : UniqueDiffOn ℝ A := uniqueDiffOn_convex hAc hAi
  have hH' : ContinuousOn (e31Dparam A H) (A ×ˢ univ) := (e31_dparam_contDiffOn hU hH).continuousOn
  have hd : DifferentiableOn ℝ H (A ×ˢ univ) :=
    hH.differentiableOn (by simp)
  have h0' : E31LocVanish A S (e31Dparam A H) := e31_dparam_locVanish hU hd h0
  have hcl : closure (interior A) = A :=
    (hAc.closure_interior_eq_closure_of_nonempty_interior hAi).trans hAcl.closure_eq
  have hint : ∀ y ∈ interior A, HasFDerivAt (fun q' ↦ ∫ u in S, H (q', u))
      (∫ u in S, e31Dparam A H (y, u)) y := by
    intro y hy
    have hyA : y ∈ A := interior_subset hy
    obtain ⟨ε, hε, bound, hbi, hb⟩ := e31_locVanish_bound hAcl hH' h0' hyA
    obtain ⟨δ, hδ, hδA⟩ : ∃ δ : ℝ, 0 < δ ∧ ball y δ ⊆ interior A ∩ ball y ε :=
      Metric.mem_nhds_iff.mp (inter_mem (isOpen_interior.mem_nhds hy) (ball_mem_nhds y hε))
    have hballA : ∀ x ∈ ball y δ, x ∈ A ∧ dist x y < ε := fun x hx ↦
      ⟨interior_subset (hδA hx).left, mem_ball.mp (hδA hx).right⟩
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun x u ↦ H (x, u))
      (F' := fun x u ↦ e31Dparam A H (x, u)) (ball_mem_nhds y hδ) ?_
      (e31_locVanish_integrable hAcl hS hH.continuousOn h0 hyA) ?_ ?_ hbi ?_
    · filter_upwards [ball_mem_nhds y hδ] with x hx
      exact (hH.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        fun u ↦ mk_mem_prod (hballA x hx).left (mem_univ u)).aestronglyMeasurable
    · exact (hH'.comp_continuous (continuous_const.prodMk continuous_id)
        fun u ↦ mk_mem_prod hyA (mem_univ u)).aestronglyMeasurable
    · exact ae_restrict_of_forall_mem hS fun u hu x hx ↦
        hb x (hballA x hx).left (hballA x hx).right u hu
    · refine Eventually.of_forall fun u x hx ↦ ?_
      have hxi : x ∈ interior A := (hδA hx).left
      have hnhds : A ×ˢ (univ : Set ℝ) ∈ 𝓝 (x, u) :=
        prod_mem_nhds (mem_interior_iff_mem_nhds.mp hxi) univ_mem
      have hHd : HasFDerivAt H (fderiv ℝ H (x, u)) (x, u) :=
        ((hd (x, u) ⟨interior_subset hxi, mem_univ _⟩).differentiableAt hnhds).hasFDerivAt
      have hdx := hHd.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x u)
      rw [← fderivWithin_of_mem_nhds hnhds] at hdx
      exact hdx
  exact Slab.hasFDerivWithinAt_of_closure (s := interior A) isOpen_interior hAc.interior subset_rfl
    hcl (fun y hy ↦ (hint y hy).hasFDerivWithinAt) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (e31_continuousOn_param hAcl hS hH.continuousOn h0) (e31_continuousOn_param hAcl hS hH' h0') hq

/-- A parametric integral of a `C^n` family with local vanishing is `C^n` in the parameter, by
induction on `n` with the derivative formula above. -/
private theorem e31_contDiffOn_param {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [ProperSpace P] {A : Set P} (hAc : Convex ℝ A) (hAcl : IsClosed A) (hAi : (interior A).Nonempty)
    {S : Set ℝ} (hS : MeasurableSet S) (n : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (H : P × ℝ → F),
      ContDiffOn ℝ n H (A ×ˢ univ) → E31LocVanish A S H →
      ContDiffOn ℝ n (fun q ↦ ∫ u in S, H (q, u)) A := by
  induction n with
  | zero =>
    intro F _ _ _ H hH h0
    rw [Nat.cast_zero, contDiffOn_zero] at hH ⊢
    exact e31_continuousOn_param hAcl hS hH h0
  | succ n ih =>
    intro F _ _ _ H hH h0
    have hU : UniqueDiffOn ℝ A := uniqueDiffOn_convex hAc hAi
    have hH' : ContDiffOn ℝ n (e31Dparam A H) (A ×ˢ univ) := e31_dparam_contDiffOn hU hH
    have h0' : E31LocVanish A S (e31Dparam A H) :=
      e31_dparam_locVanish hU (hH.differentiableOn (by simp)) h0
    rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hU]
    exact ⟨fun h ↦ absurd h (by simp), fun q ↦ ∫ u in S, e31Dparam A H (q, u), ih _ hH' h0',
      fun q hq ↦ e31_hasFDerivWithinAt_param hAc hAcl hAi hS hH h0 hq⟩

/-- The scalar kernel `kerScalar` is the weight `bogWeight` of the Boussinesq library. -/
private theorem c_kerScalar_eq_bogWeight (ψ : R2 → ℝ) (x z : R2) :
    kerScalar ψ x z = BoussinesqBlowup.Lit.bogWeight ψ x z := by
  unfold kerScalar BoussinesqBlowup.Lit.bogWeight
  rw [Planar.BogovskiiOperatorStatement.setIntegral_Ioi_one_eq_Ioi_zero]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ ?_)
  rw [add_sub_cancel_right, mul_comm, add_comm t 1]

/-- The planar Bogovskii field `bogB` is `bogPiece` of the Boussinesq library. -/
private theorem c_bogB_eq_bogPiece (ψ : R2 → ℝ) (G : R2 → ℝ) (x : R2) :
    bogB ψ G x = BoussinesqBlowup.Lit.bogPiece ψ G x := by
  unfold bogB BoussinesqBlowup.Lit.bogPiece
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  change G (x - z) • kerK ψ x z = G (x - z) • BoussinesqBlowup.Lit.bogKernel ψ x z
  unfold kerK BoussinesqBlowup.Lit.bogKernel
  rw [c_kerScalar_eq_bogWeight]

/-- The curl inverse `Rc` is the rotation `rotGen` applied to `bogPiece`. -/
private theorem c_Rc_eq (ψ : R2 → ℝ) (G : R2 → ℝ) (x : R2) :
    Rc ψ G x = Mat2.rotGen (BoussinesqBlowup.Lit.bogPiece ψ G x) := by
  unfold Rc
  rw [Mat2.rotGen_apply, c_bogB_eq_bogPiece]

/-- A unit bump is smooth with compact support. -/
private theorem c_bump {φ₀ : R2 → ℝ} (h : IsUnitBump φ₀) : ContDiff ℝ ∞ φ₀ ∧ HasCompactSupport φ₀ :=
  ⟨h.1, (isCompact_closedBall (0 : R2) (1 / 2)).of_isClosed_subset (isClosed_tsupport φ₀)
    (h.2.2.1.trans Metric.ball_subset_closedBall)⟩

/-- Every time of a slab lies below some `b` with `[0, b]` inside the slab. -/
private theorem c_slab_exhaust {S : Set ℝ} (hS : IsTimeSlab S) {t : ℝ} (ht : t ∈ S) :
    ∃ b : ℝ, t < b ∧ Icc 0 b ⊆ S :=
  (Planar.CurlFreePrimitiveStatement.l32ii_slab_segment hS ht).2

/-- Times of a slab are nonnegative. -/
private theorem c_slab_nonneg {S : Set ℝ} (hS : IsTimeSlab S) {t : ℝ} (ht : t ∈ S) : 0 ≤ t := by
  rcases hS with rfl | ⟨T, _, rfl⟩
  · exact ht
  · exact ht.1

/-- For `t < b`, the closed slab `[0, b] × ℝ²` is a neighbourhood of `(t, x)` within the slab. -/
private theorem c_slab_nhdsWithin {S : Set ℝ} (hS : IsTimeSlab S) {t b : ℝ} (htb : t < b)
    (x : R2) : Icc 0 b ×ˢ (univ : Set R2) ∈ 𝓝[S ×ˢ univ] (t, x) := by
  refine mem_nhdsWithin.2 ⟨Iio b ×ˢ univ, isOpen_Iio.prod isOpen_univ, ⟨htb, mem_univ _⟩, ?_⟩
  rintro ⟨s, y⟩ ⟨⟨hsb, -⟩, ⟨hsS, -⟩⟩
  exact ⟨⟨c_slab_nonneg hS hsS, le_of_lt hsb⟩, mem_univ _⟩

/-- For `t < b`, the derivative within `[0, ∞)` at `t` agrees with the derivative within `[0, b]`.
-/
private theorem c_derivWithin_Ici_eq_Icc (f : ℝ → ℝ) {t b : ℝ} (htb : t < b) :
    derivWithin f (Ici 0) t = derivWithin f (Icc 0 b) t := by
  refine derivWithin_congr_set (eventuallyEqSet_iff.2 ?_)
  filter_upwards [Iio_mem_nhds htb] with y hy
  exact ⟨fun h ↦ ⟨h, le_of_lt hy⟩, fun h ↦ h.1⟩

/-- The time derivative `pdt` at `t < b` is the derivative within `[0, b]`. -/
private theorem c_pdt_eq_derivWithin_Icc (E : ℝ → R2 → ℝ) {t b : ℝ} (htb : t < b)
    (y : R2) : pdt E t y = derivWithin (fun τ ↦ E τ y) (Icc 0 b) t := by
  unfold pdt
  exact c_derivWithin_Ici_eq_Icc _ htb

/-- A time slice of a function that is `C^n` on `[0, b] × ℝ²` is continuous. -/
private theorem c_slice_continuous {n : WithTop ℕ∞} {F : ℝ × R2 → ℝ} {b : ℝ}
    (hF : ContDiffOn ℝ n F (Icc 0 b ×ˢ univ)) {t : ℝ} (ht : t ∈ Icc 0 b) :
    Continuous fun y ↦ F (t, y) :=
  hF.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
    fun y ↦ ⟨ht, mem_univ y⟩

/-- A time slice vanishing outside radius `R` has compact support. -/
private theorem c_slice_hasCompactSupport {F : ℝ × R2 → ℝ} {R t : ℝ}
    (h : ∀ y : R2, R < ‖y‖ → F (t, y) = 0) : HasCompactSupport fun y ↦ F (t, y) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R2) R)
    (fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra h'
      exact hy (h y (lt_of_not_ge h')))

/-- The closed slab `[0, b] × ℝ²` with `b > 0` is a set of unique differentiability. -/
private theorem c_slab_uniqueDiffOn {b : ℝ} (hb : 0 < b) :
    UniqueDiffOn ℝ (Icc 0 b ×ˢ (univ : Set R2)) :=
  (uniqueDiffOn_Icc hb).prod uniqueDiffOn_univ

/-- The time derivative of a slice is the derivative within the slab applied to the time direction
`(1, 0)`. -/
private theorem c_derivWithin_slice_eq {n : ℕ} {F : ℝ × R2 → ℝ} {b : ℝ} (hb : 0 < b)
    (hF : ContDiffOn ℝ (n + 1) F (Icc 0 b ×ˢ univ)) {t : ℝ} (ht : t ∈ Icc 0 b) (y : R2) :
    derivWithin (fun τ ↦ F (τ, y)) (Icc 0 b) t
      = fderivWithin ℝ F (Icc 0 b ×ˢ univ) (t, y) ((1 : ℝ), (0 : R2)) := by
  have hd : HasFDerivWithinAt F (fderivWithin ℝ F (Icc 0 b ×ˢ univ) (t, y))
      (Icc 0 b ×ˢ univ) (t, y) :=
    (hF.differentiableOn (by simp) (t, y) ⟨ht, mem_univ y⟩).hasFDerivWithinAt
  have hl : HasDerivWithinAt (fun τ : ℝ ↦ (τ, y)) ((1 : ℝ), (0 : R2)) (Icc 0 b) t :=
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t y)).hasDerivWithinAt
  have hmaps : MapsTo (fun τ : ℝ ↦ (τ, y)) (Icc 0 b) (Icc 0 b ×ˢ (univ : Set R2)) :=
    fun τ hτ ↦ ⟨hτ, mem_univ y⟩
  have hc := hd.comp_hasDerivWithinAt t hl hmaps
  exact hc.derivWithin (uniqueDiffOn_Icc hb t ht)

/-- The time derivative of a `C^(n+1)` family is continuous in space at each time. -/
private theorem c_derivWithin_slice_continuous {n : ℕ} {F : ℝ × R2 → ℝ} {b : ℝ} (hb : 0 < b)
    (hF : ContDiffOn ℝ (n + 1) F (Icc 0 b ×ˢ univ)) {t : ℝ} (ht : t ∈ Icc 0 b) :
    Continuous fun y ↦ derivWithin (fun τ ↦ F (τ, y)) (Icc 0 b) t := by
  have hfun : (fun y ↦ derivWithin (fun τ ↦ F (τ, y)) (Icc 0 b) t)
      = fun y ↦ fderivWithin ℝ F (Icc 0 b ×ˢ univ) (t, y) ((1 : ℝ), (0 : R2)) :=
    funext fun y ↦ c_derivWithin_slice_eq hb hF ht y
  rw [hfun]
  have h1 : ContinuousOn (fun p ↦ fderivWithin ℝ F (Icc 0 b ×ˢ univ) p) (Icc 0 b ×ˢ univ) :=
    hF.continuousOn_fderivWithin (c_slab_uniqueDiffOn hb) (by simp)
  have h2 : Continuous fun y : R2 ↦ fderivWithin ℝ F (Icc 0 b ×ˢ univ) (t, y) :=
    h1.comp_continuous (continuous_const.prodMk continuous_id) fun y ↦ ⟨ht, mem_univ y⟩
  exact h2.clm_apply continuous_const

/-- A family vanishing outside radius `R` at all times has time derivative vanishing there too. -/
private theorem c_derivWithin_slice_vanish {F : ℝ × R2 → ℝ} {b R t : ℝ}
    (h : ∀ τ ∈ Icc 0 b, ∀ y : R2, R < ‖y‖ → F (τ, y) = 0) (ht : t ∈ Icc 0 b) (y : R2)
    (hy : R < ‖y‖) : derivWithin (fun τ ↦ F (τ, y)) (Icc 0 b) t = 0 := by
  have hEq : EqOn (fun τ : ℝ ↦ F (τ, y)) (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 b) :=
    fun τ hτ ↦ h τ hτ y hy
  rw [derivWithin_congr hEq (h t ht y hy)]
  simp

/-- The polar integrand of `bogPiece` with data `g` is `g (x - s θ̂)` times the polar integrand with
data `1`. -/
private theorem e31_bogPolarIntegrand_factor (φ g : R2 → ℝ) (x : R2) (θ s : ℝ) :
    bogPolarIntegrand φ g x θ s = g (x - s • dir θ) • bogPolarIntegrand φ (fun _ ↦ 1) x θ s := by
  simp only [bogPolarIntegrand, one_mul, smul_smul]

/-- The polar integrand of the Bogovskii field of the slice `F (t, ·)`, as a function of time,
point, angle and radius together. -/
def e31PolH (φ₀ : R2 → ℝ) (F : ℝ × R2 → ℝ) (r : ((ℝ × R2) × ℝ) × ℝ) : R2 :=
  bogPolarIntegrand φ₀ (fun y ↦ F (r.1.1.1, y)) r.1.1.2 r.1.2 r.2

/-- The radial integral of `e31PolH` over `s > 0`. -/
def e31PolΨ (φ₀ : R2 → ℝ) (F : ℝ × R2 → ℝ) (q : (ℝ × R2) × ℝ) : R2 :=
  ∫ s in Ioi 0, e31PolH φ₀ F (q, s)

/-- The angular integral of `e31PolΨ` over `(-π, π)`, which is the Bogovskii field of the slice. -/
def e31PolΦ (φ₀ : R2 → ℝ) (F : ℝ × R2 → ℝ) (p : ℝ × R2) : R2 :=
  ∫ θ in Ioo (-π) π, e31PolΨ φ₀ F (p, θ)

/-- The closed slab `[0, b] × ℝ²` is convex. -/
private theorem e31_slab_convex (b : ℝ) : Convex ℝ (Icc 0 b ×ˢ (univ : Set R2)) :=
  (convex_Icc 0 b).prod convex_univ

/-- The closed slab `[0, b] × ℝ²` is closed. -/
private theorem e31_slab_isClosed (b : ℝ) : IsClosed (Icc 0 b ×ˢ (univ : Set R2)) :=
  isClosed_Icc.prod isClosed_univ

/-- The closed slab with `b > 0` has nonempty interior. -/
private theorem e31_slab_interior_nonempty {b : ℝ} (hb : 0 < b) :
    (interior (Icc 0 b ×ˢ (univ : Set R2))).Nonempty := by
  rw [interior_prod_eq, interior_Icc, interior_univ]
  exact (nonempty_Ioo.mpr hb).prod univ_nonempty

/-- The slab with the angle variable added is convex. -/
private theorem e31_slab₁_convex (b : ℝ) :
    Convex ℝ ((Icc 0 b ×ˢ (univ : Set R2)) ×ˢ (univ : Set ℝ)) :=
  (e31_slab_convex b).prod convex_univ

/-- The slab with the angle variable added is closed. -/
private theorem e31_slab₁_isClosed (b : ℝ) :
    IsClosed ((Icc 0 b ×ˢ (univ : Set R2)) ×ˢ (univ : Set ℝ)) :=
  (e31_slab_isClosed b).prod isClosed_univ

/-- The slab with the angle variable added has nonempty interior when `b > 0`. -/
private theorem e31_slab₁_interior_nonempty {b : ℝ} (hb : 0 < b) :
    (interior ((Icc 0 b ×ˢ (univ : Set R2)) ×ˢ (univ : Set ℝ))).Nonempty := by
  rw [interior_prod_eq, interior_univ]
  exact (e31_slab_interior_nonempty hb).prod univ_nonempty

/-- The polar integrand is `C^k` in all variables when `F` is `C^k` on the slab. -/
private theorem e31_polH_contDiffOn {φ₀ : R2 → ℝ} (hφ : ContDiff ℝ ∞ φ₀)
    (hφc : HasCompactSupport φ₀)
    {b : ℝ} {k : ℕ} {F : ℝ × R2 → ℝ} (hF : ContDiffOn ℝ k F (Icc 0 b ×ˢ univ)) :
    ContDiffOn ℝ k (e31PolH φ₀ F) (((Icc 0 b ×ˢ (univ : Set R2)) ×ˢ (univ : Set ℝ)) ×ˢ univ) := by
  have hdir : ContDiff ℝ ∞ dir := (dir_norm 0).2
  have hm : ContDiff ℝ ∞ (fun r : ((ℝ × R2) × ℝ) × ℝ ↦ (r.1.1.1, r.1.1.2 - r.2 • dir r.1.2)) := by
    fun_prop
  have hW : ContDiff ℝ ∞ (fun r : ((ℝ × R2) × ℝ) × ℝ ↦
      bogPolarIntegrand φ₀ (fun _ ↦ 1) r.1.1.2 r.1.2 r.2) :=
    (bogPolarIntegrand_contDiff φ₀ (fun _ ↦ 1) hφ hφc contDiff_const).comp (by fun_prop :
      ContDiff ℝ ∞ (fun r : ((ℝ × R2) × ℝ) × ℝ ↦ ((r.1.1.2, r.1.2), r.2)))
  have h1 : ContDiffOn ℝ k (fun r : ((ℝ × R2) × ℝ) × ℝ ↦ F (r.1.1.1, r.1.1.2 - r.2 • dir r.1.2))
      (((Icc 0 b ×ˢ (univ : Set R2)) ×ˢ (univ : Set ℝ)) ×ˢ univ) :=
    hF.comp (hm.of_le (by exact_mod_cast le_top)).contDiffOn
      fun r hr ↦ mk_mem_prod hr.1.1.1 (mem_univ _)
  refine (h1.smul (hW.of_le (by exact_mod_cast le_top)).contDiffOn).congr fun r _ ↦ ?_
  exact e31_bogPolarIntegrand_factor φ₀ _ _ _ _

/-- The spatial component of a parameter differs by at most the distance of the parameters. -/
private theorem e31_dist_fst_fst_snd_le (q q₀ : (ℝ × R2) × ℝ) : ‖q.1.2 - q₀.1.2‖ ≤ dist q q₀ := by
  rw [← dist_eq_norm]
  calc dist q.1.2 q₀.1.2 ≤ dist q.1 q₀.1 := by rw [Prod.dist_eq (x := q.1)]; exact le_max_right _ _
    _ ≤ dist q q₀ := by rw [Prod.dist_eq (x := q)]; exact le_max_left _ _

/-- The polar integrand vanishes for large radius uniformly near each parameter, since `F` vanishes
outside radius `R`. -/
private theorem e31_polH_locVanish (φ₀ : R2 → ℝ) {b R : ℝ} (hR : 0 < R) {F : ℝ × R2 → ℝ}
    (hFR : ∀ t ∈ Icc 0 b, ∀ y : R2, R < ‖y‖ → F (t, y) = 0) :
    E31LocVanish ((Icc 0 b ×ˢ (univ : Set R2)) ×ˢ (univ : Set ℝ)) (Ioi 0) (e31PolH φ₀ F) := by
  intro q₀ _
  refine ⟨R, hR, Icc (-(R + (‖q₀.1.2‖ + R))) (R + (‖q₀.1.2‖ + R)), isCompact_Icc,
    fun q hq hqd u hu huk ↦ ?_⟩
  have hx : ‖q.1.2‖ < ‖q₀.1.2‖ + R :=
    calc ‖q.1.2‖ ≤ ‖q₀.1.2‖ + ‖q.1.2 - q₀.1.2‖ := norm_le_insert' _ _
      _ < ‖q₀.1.2‖ + R := by linarith [e31_dist_fst_fst_snd_le q q₀]
  have hu0 : 0 < u := hu
  have hu' : R + (‖q₀.1.2‖ + R) < u := by grind
  exact bogPolarIntegrand_support φ₀ _ R _ (hFR q.1.1 hq.1.1) q.1.2 hx q.2 u
    (lt_abs.mpr (Or.inl hu'))

/-- The radial integral `e31PolΨ` is `C^k` on the slab with the angle variable. -/
private theorem e31_polΨ_contDiffOn {φ₀ : R2 → ℝ} (hφ : ContDiff ℝ ∞ φ₀)
    (hφc : HasCompactSupport φ₀) {b R : ℝ} (hb : 0 < b) (hR : 0 < R) {k : ℕ} {F : ℝ × R2 → ℝ}
    (hF : ContDiffOn ℝ k F (Icc 0 b ×ˢ univ))
    (hFR : ∀ t ∈ Icc 0 b, ∀ y : R2, R < ‖y‖ → F (t, y) = 0) :
    ContDiffOn ℝ k (e31PolΨ φ₀ F) ((Icc 0 b ×ˢ (univ : Set R2)) ×ˢ (univ : Set ℝ)) :=
  e31_contDiffOn_param (e31_slab₁_convex b) (e31_slab₁_isClosed b) (e31_slab₁_interior_nonempty hb)
    measurableSet_Ioi k (e31PolH φ₀ F) (e31_polH_contDiffOn hφ hφc hF)
    (e31_polH_locVanish φ₀ hR hFR)

/-- The radial integral satisfies local vanishing in the angle over `(-π, π)`, which is bounded. -/
private theorem e31_polΨ_locVanish (φ₀ : R2 → ℝ) {b R : ℝ} (hR : 0 < R) (F : ℝ × R2 → ℝ) :
    E31LocVanish (Icc 0 b ×ˢ (univ : Set R2)) (Ioo (-π) π) (e31PolΨ φ₀ F) := fun _ _ ↦
  ⟨R, hR, Icc (-π) π, isCompact_Icc, fun _ _ _ _ hu huk ↦ absurd (Ioo_subset_Icc_self hu) huk⟩

/-- The angular integral `e31PolΦ` is `C^k` on the slab. -/
private theorem e31_polΦ_contDiffOn {φ₀ : R2 → ℝ} (hφ : ContDiff ℝ ∞ φ₀)
    (hφc : HasCompactSupport φ₀) {b R : ℝ} (hb : 0 < b) (hR : 0 < R) {k : ℕ} {F : ℝ × R2 → ℝ}
    (hF : ContDiffOn ℝ k F (Icc 0 b ×ˢ univ))
    (hFR : ∀ t ∈ Icc 0 b, ∀ y : R2, R < ‖y‖ → F (t, y) = 0) :
    ContDiffOn ℝ k (e31PolΦ φ₀ F) (Icc 0 b ×ˢ (univ : Set R2)) :=
  e31_contDiffOn_param (e31_slab_convex b) (e31_slab_isClosed b) (e31_slab_interior_nonempty hb)
    measurableSet_Ioo k (e31PolΨ φ₀ F) (e31_polΨ_contDiffOn hφ hφc hb hR hF hFR)
    (e31_polΨ_locVanish φ₀ hR F)

/-- On the slab, `e31PolΦ` equals the Bogovskii field `bogPiece` of the time slice. -/
private theorem e31_polΦ_eq {φ₀ : R2 → ℝ} (hφ : ContDiff ℝ ∞ φ₀) (hφc : HasCompactSupport φ₀)
    {b R : ℝ} {k : ℕ} {F : ℝ × R2 → ℝ} (hF : ContDiffOn ℝ k F (Icc 0 b ×ˢ univ))
    (hFR : ∀ t ∈ Icc 0 b, ∀ y : R2, R < ‖y‖ → F (t, y) = 0) {p : ℝ × R2}
    (hp : p ∈ Icc 0 b ×ˢ (univ : Set R2)) :
    e31PolΦ φ₀ F p = bogPiece φ₀ (fun y ↦ F (p.1, y)) p.2 :=
  (bogPiece_eq_polar φ₀ _ hφ.continuous hφc (c_slice_continuous hF hp.1)
    (c_slice_hasCompactSupport (hFR p.1 hp.1)) p.2).symm

/-- The Bogovskii field of the time slices of a `C^k` family vanishing outside radius `R` is `C^k`
jointly in time and space. -/
private theorem e31_bogPiece_family_contDiffOn {φ₀ : R2 → ℝ} (hφ : ContDiff ℝ ∞ φ₀)
    (hφc : HasCompactSupport φ₀) {b R : ℝ} (hb : 0 < b) (hR : 0 < R) {k : ℕ} {F : ℝ × R2 → ℝ}
    (hF : ContDiffOn ℝ k F (Icc 0 b ×ˢ univ))
    (hFR : ∀ t ∈ Icc 0 b, ∀ y : R2, R < ‖y‖ → F (t, y) = 0) :
    ContDiffOn ℝ k (fun p : ℝ × R2 ↦ bogPiece φ₀ (fun y ↦ F (p.1, y)) p.2)
      (Icc 0 b ×ˢ (univ : Set R2)) :=
  (e31_polΦ_contDiffOn hφ hφc hb hR hF hFR).congr fun _ hp ↦ (e31_polΦ_eq hφ hφc hF hFR hp).symm

/-- Derivative of the inclusion of time into the parameter space `(ℝ × ℝ²) × ℝ`. -/
private theorem e31_hasFDerivWithinAt_incl (x : R2) (θ t : ℝ) (s : Set ℝ) :
    HasFDerivWithinAt (fun τ : ℝ ↦ (((τ, x), θ) : (ℝ × R2) × ℝ))
      ((ContinuousLinearMap.inl ℝ (ℝ × R2) ℝ).comp (ContinuousLinearMap.inl ℝ ℝ R2)) s t :=
  ((hasFDerivAt_prodMk_left (𝕜 := ℝ) (t, x) θ).comp t
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x)).hasFDerivWithinAt

/-- The time component of the parameter derivative of the polar integrand is the polar integrand of
the time derivative of `F`. -/
private theorem e31_polH_dparam_apply {φ₀ : R2 → ℝ} (hφ : ContDiff ℝ ∞ φ₀)
    (hφc : HasCompactSupport φ₀) {b : ℝ} (hb : 0 < b) {k : ℕ} {F : ℝ × R2 → ℝ}
    (hF : ContDiffOn ℝ (k + 1) F (Icc 0 b ×ˢ univ)) {t : ℝ} (ht : t ∈ Icc 0 b) (x : R2)
    (θ s : ℝ) :
    e31Dparam ((Icc 0 b ×ˢ (univ : Set R2)) ×ˢ (univ : Set ℝ)) (e31PolH φ₀ F) (((t, x), θ), s)
        (((1 : ℝ), (0 : R2)), (0 : ℝ))
      = bogPolarIntegrand φ₀ (fun y ↦ derivWithin (fun τ ↦ F (τ, y)) (Icc 0 b) t) x θ s := by
  have hUt : UniqueDiffWithinAt ℝ (Icc 0 b) t := uniqueDiffOn_Icc hb t ht
  have hH : ContDiffOn ℝ (k + 1) (e31PolH φ₀ F)
      (((Icc 0 b ×ˢ (univ : Set R2)) ×ˢ (univ : Set ℝ)) ×ˢ univ) := e31_polH_contDiffOn hφ hφc hF
  have hr : ((((t, x), θ), s) : ((ℝ × R2) × ℝ) × ℝ)
      ∈ ((Icc 0 b ×ˢ (univ : Set R2)) ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ) :=
    mk_mem_prod (mk_mem_prod (mk_mem_prod ht (mem_univ x)) (mem_univ θ)) (mem_univ s)
  have hs := (e31_dparam_slice ((hH.differentiableOn (by simp)) _ hr)).comp t
    (e31_hasFDerivWithinAt_incl x θ t (Icc 0 b))
    (fun τ hτ ↦ mk_mem_prod (mk_mem_prod hτ (mem_univ x)) (mem_univ θ))
  have hfun : ((fun q : (ℝ × R2) × ℝ ↦ e31PolH φ₀ F (q, s)) ∘
      fun τ : ℝ ↦ (((τ, x), θ) : (ℝ × R2) × ℝ))
        = fun τ ↦ F (τ, x - s • dir θ) • bogPolarIntegrand φ₀ (fun _ ↦ 1) x θ s :=
    funext fun τ ↦ show bogPolarIntegrand φ₀ (fun y ↦ F (τ, y)) x θ s = _ from
      e31_bogPolarIntegrand_factor φ₀ (fun y ↦ F (τ, y)) x θ s
  rw [hfun] at hs
  have hsl : ContDiffOn ℝ (k + 1) (fun τ : ℝ ↦ F (τ, x - s • dir θ)) (Icc 0 b) :=
    hF.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      fun τ hτ ↦ mk_mem_prod hτ (mem_univ _)
  have hprod := ((hsl.differentiableOn (by simp) t ht).hasDerivWithinAt).smul_const
    (bogPolarIntegrand φ₀ (fun _ ↦ 1) x θ s)
  have heq := UniqueDiffWithinAt.eq_deriv _ hUt hs.hasDerivWithinAt hprod
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inl_apply] at heq
  rw [heq, e31_bogPolarIntegrand_factor φ₀ (fun y ↦ derivWithin (fun τ ↦ F (τ, y)) (Icc 0 b) t)]

/-- The time derivative of the radial integral is the radial integral of the parameter derivative.
-/
private theorem e31_polΨ_derivWithin {φ₀ : R2 → ℝ} (hφ : ContDiff ℝ ∞ φ₀)
    (hφc : HasCompactSupport φ₀) {b R : ℝ} (hb : 0 < b) (hR : 0 < R) {k : ℕ} {F : ℝ × R2 → ℝ}
    (hF : ContDiffOn ℝ (k + 1) F (Icc 0 b ×ˢ univ))
    (hFR : ∀ t ∈ Icc 0 b, ∀ y : R2, R < ‖y‖ → F (t, y) = 0) {t : ℝ} (ht : t ∈ Icc 0 b) (x : R2)
    (θ : ℝ) :
    derivWithin (fun τ ↦ e31PolΨ φ₀ F ((τ, x), θ)) (Icc 0 b) t
      = ∫ s in Ioi 0, e31Dparam ((Icc 0 b ×ˢ (univ : Set R2)) ×ˢ (univ : Set ℝ)) (e31PolH φ₀ F)
          (((t, x), θ), s) (((1 : ℝ), (0 : R2)), (0 : ℝ)) := by
  have hUt : UniqueDiffWithinAt ℝ (Icc 0 b) t := uniqueDiffOn_Icc hb t ht
  have hU₁ : UniqueDiffOn ℝ ((Icc 0 b ×ˢ (univ : Set R2)) ×ˢ (univ : Set ℝ)) :=
    uniqueDiffOn_convex (e31_slab₁_convex b) (e31_slab₁_interior_nonempty hb)
  have hH : ContDiffOn ℝ (k + 1) (e31PolH φ₀ F)
      (((Icc 0 b ×ˢ (univ : Set R2)) ×ˢ (univ : Set ℝ)) ×ˢ univ) := e31_polH_contDiffOn hφ hφc hF
  have hH0 := e31_polH_locVanish φ₀ (b := b) hR hFR
  have hq : (((t, x), θ) : (ℝ × R2) × ℝ) ∈ (Icc 0 b ×ˢ (univ : Set R2)) ×ˢ (univ : Set ℝ) :=
    mk_mem_prod (mk_mem_prod ht (mem_univ x)) (mem_univ θ)
  have h := (e31_hasFDerivWithinAt_param (e31_slab₁_convex b) (e31_slab₁_isClosed b)
    (e31_slab₁_interior_nonempty hb) measurableSet_Ioi hH hH0 hq).comp t
    (e31_hasFDerivWithinAt_incl x θ t (Icc 0 b))
    (fun τ hτ ↦ mk_mem_prod (mk_mem_prod hτ (mem_univ x)) (mem_univ θ))
  have hint : Integrable (fun s ↦ e31Dparam ((Icc 0 b ×ˢ (univ : Set R2)) ×ˢ (univ : Set ℝ))
      (e31PolH φ₀ F) (((t, x), θ), s)) (volume.restrict (Ioi 0)) :=
    e31_locVanish_integrable (e31_slab₁_isClosed b) measurableSet_Ioi
      (e31_dparam_contDiffOn hU₁ hH).continuousOn
      (e31_dparam_locVanish hU₁ (hH.differentiableOn (by simp)) hH0) hq
  have e := h.hasDerivWithinAt.derivWithin hUt
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.integral_apply hint] at e
  exact e

/-- The time derivative of the angular integral is the angular integral of the time derivatives. -/
private theorem e31_polΦ_derivWithin {φ₀ : R2 → ℝ} (hφ : ContDiff ℝ ∞ φ₀)
    (hφc : HasCompactSupport φ₀) {b R : ℝ} (hb : 0 < b) (hR : 0 < R) {k : ℕ} {F : ℝ × R2 → ℝ}
    (hF : ContDiffOn ℝ (k + 1) F (Icc 0 b ×ˢ univ))
    (hFR : ∀ t ∈ Icc 0 b, ∀ y : R2, R < ‖y‖ → F (t, y) = 0) {t : ℝ} (ht : t ∈ Icc 0 b)
    (x : R2) :
    derivWithin (fun τ ↦ e31PolΦ φ₀ F (τ, x)) (Icc 0 b) t
      = ∫ θ in Ioo (-π) π, derivWithin (fun τ ↦ e31PolΨ φ₀ F ((τ, x), θ)) (Icc 0 b) t := by
  have hUt : UniqueDiffWithinAt ℝ (Icc 0 b) t := uniqueDiffOn_Icc hb t ht
  have hU : UniqueDiffOn ℝ (Icc 0 b ×ˢ (univ : Set R2)) :=
    uniqueDiffOn_convex (e31_slab_convex b) (e31_slab_interior_nonempty hb)
  have hp : ((t, x) : ℝ × R2) ∈ Icc 0 b ×ˢ (univ : Set R2) := mk_mem_prod ht (mem_univ x)
  have hΨ : ContDiffOn ℝ (k + 1) (e31PolΨ φ₀ F) ((Icc 0 b ×ˢ (univ : Set R2)) ×ˢ (univ : Set ℝ)) :=
    e31_polΨ_contDiffOn hφ hφc hb hR hF hFR
  have hΨ0 : E31LocVanish (Icc 0 b ×ˢ (univ : Set R2)) (Ioo (-π) π) (e31PolΨ φ₀ F) :=
    e31_polΨ_locVanish φ₀ hR F
  have h := (e31_hasFDerivWithinAt_param (e31_slab_convex b) (e31_slab_isClosed b)
    (e31_slab_interior_nonempty hb) measurableSet_Ioo hΨ hΨ0 hp).comp t
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).hasFDerivWithinAt
    (fun τ hτ ↦ mk_mem_prod hτ (mem_univ x))
  have hint : Integrable
      (fun θ ↦ e31Dparam (Icc 0 b ×ˢ (univ : Set R2)) (e31PolΨ φ₀ F) ((t, x), θ))
      (volume.restrict (Ioo (-π) π)) :=
    e31_locVanish_integrable (e31_slab_isClosed b) measurableSet_Ioo
      (e31_dparam_contDiffOn hU hΨ).continuousOn
      (e31_dparam_locVanish hU (hΨ.differentiableOn (by simp)) hΨ0) hp
  have h2 : ∀ θ : ℝ,
      e31Dparam (Icc 0 b ×ˢ (univ : Set R2)) (e31PolΨ φ₀ F) ((t, x), θ) ((1 : ℝ), (0 : R2))
      = derivWithin (fun τ ↦ e31PolΨ φ₀ F ((τ, x), θ)) (Icc 0 b) t := by
    intro θ
    have hd : DifferentiableWithinAt ℝ (e31PolΨ φ₀ F)
        ((Icc 0 b ×ˢ (univ : Set R2)) ×ˢ (univ : Set ℝ)) ((t, x), θ) :=
      (hΨ.differentiableOn (by simp)) _ (mk_mem_prod hp (mem_univ θ))
    have hs := (e31_dparam_slice hd).comp t
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).hasFDerivWithinAt
      (fun τ hτ ↦ mk_mem_prod hτ (mem_univ x))
    have e := hs.hasDerivWithinAt.derivWithin hUt
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at e
    exact e.symm
  have e := h.hasDerivWithinAt.derivWithin hUt
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.integral_apply hint] at e
  refine e.trans ?_
  congr 1
  funext θ
  exact h2 θ

/-- The time derivative of the Bogovskii field of the slices is the Bogovskii field of the time
derivative of `F`. -/
private theorem e31_bogPiece_family_derivWithin {φ₀ : R2 → ℝ} (hφ : ContDiff ℝ ∞ φ₀)
    (hφc : HasCompactSupport φ₀) {b R : ℝ} (hb : 0 < b) (hR : 0 < R) {k : ℕ} {F : ℝ × R2 → ℝ}
    (hF : ContDiffOn ℝ (k + 1) F (Icc 0 b ×ˢ univ))
    (hFR : ∀ t ∈ Icc 0 b, ∀ y : R2, R < ‖y‖ → F (t, y) = 0) {t : ℝ} (ht : t ∈ Icc 0 b)
    (x : R2) :
    derivWithin (fun τ ↦ bogPiece φ₀ (fun y ↦ F (τ, y)) x) (Icc 0 b) t
      = bogPiece φ₀ (fun y ↦ derivWithin (fun τ ↦ F (τ, y)) (Icc 0 b) t) x := by
  have hGc : Continuous fun y ↦ derivWithin (fun τ ↦ F (τ, y)) (Icc 0 b) t :=
    c_derivWithin_slice_continuous hb hF ht
  have hGs : HasCompactSupport fun y ↦ derivWithin (fun τ ↦ F (τ, y)) (Icc 0 b) t :=
    c_slice_hasCompactSupport
      (F := fun p : ℝ × R2 ↦ derivWithin (fun τ ↦ F (τ, p.2)) (Icc 0 b) p.1)
      (c_derivWithin_slice_vanish hFR ht)
  calc derivWithin (fun τ ↦ bogPiece φ₀ (fun y ↦ F (τ, y)) x) (Icc 0 b) t
      = derivWithin (fun τ ↦ e31PolΦ φ₀ F (τ, x)) (Icc 0 b) t :=
        derivWithin_congr
          (fun τ hτ ↦ (e31_polΦ_eq hφ hφc hF hFR (mk_mem_prod hτ (mem_univ x))).symm)
          (e31_polΦ_eq hφ hφc hF hFR (mk_mem_prod ht (mem_univ x))).symm
    _ = ∫ θ in Ioo (-π) π, ∫ s in Ioi 0,
          bogPolarIntegrand φ₀ (fun y ↦ derivWithin (fun τ ↦ F (τ, y)) (Icc 0 b) t) x θ s := by
        rw [e31_polΦ_derivWithin hφ hφc hb hR hF hFR ht x]
        congr 1
        funext θ
        rw [e31_polΨ_derivWithin hφ hφc hb hR hF hFR ht x θ]
        congr 1
        funext s
        exact e31_polH_dparam_apply hφ hφc hb hF ht x θ s
    _ = bogPiece φ₀ (fun y ↦ derivWithin (fun τ ↦ F (τ, y)) (Icc 0 b) t) x :=
        (bogPiece_eq_polar φ₀ _ hφ.continuous hφc hGc hGs x).symm

/-- Regularity part of Lemma 3.1 (e): each coordinate of `Rc φ₀ (E t) x` is `C^k` on the slab. -/
private theorem e31_reg (φ₀ : R2 → ℝ) (hφ₀ : IsUnitBump φ₀) (S : Set ℝ) (k : ℕ) (R : ℝ)
    (E : ℝ → R2 → ℝ) (hS : IsTimeSlab S) (hR : 0 < R)
    (hE : ContDiffOn ℝ k (fun z : ℝ × R2 ↦ E z.1 z.2) (S ×ˢ univ))
    (hER : ∀ t ∈ S, ∀ x : R2, R < ‖x‖ → E t x = 0) :
    ∀ j : Fin 2, ContDiffOn ℝ k (fun z : ℝ × R2 ↦ (Rc φ₀ (E z.1) z.2) j) (S ×ˢ univ) := by
  obtain ⟨hφ, hφc⟩ := c_bump hφ₀
  rintro j ⟨t, x⟩ ⟨ht, -⟩
  obtain ⟨b, htb, hbS⟩ := c_slab_exhaust hS ht
  have ht0 : 0 ≤ t := c_slab_nonneg hS ht
  have hb : 0 < b := ht0.trans_lt htb
  have hEb : ContDiffOn ℝ k (fun z : ℝ × R2 ↦ E z.1 z.2) (Icc 0 b ×ˢ univ) :=
    hE.mono (prod_mono hbS Subset.rfl)
  have hERb : ∀ τ ∈ Icc 0 b, ∀ y : R2, R < ‖y‖ → (fun z : ℝ × R2 ↦ E z.1 z.2) (τ, y) = 0 :=
    fun τ hτ y hy ↦ hER τ (hbS hτ) y hy
  have hcore := ((EuclideanSpace.proj j).comp Mat2.rotGen).contDiff.comp_contDiffOn
    (e31_bogPiece_family_contDiffOn hφ hφc hb hR hEb hERb)
  have hL : ContDiffOn ℝ k (fun z : ℝ × R2 ↦ (Rc φ₀ (E z.1) z.2) j) (Icc 0 b ×ˢ univ) := by
    refine hcore.congr fun q _ ↦ ?_
    change (Rc φ₀ (E q.1) q.2) j = (Mat2.rotGen (bogPiece φ₀ (fun y ↦ E q.1 y) q.2)) j
    rw [c_Rc_eq]
  exact (hL (t, x) (mk_mem_prod ⟨ht0, htb.le⟩ (mem_univ x))).mono_of_mem_nhdsWithin
    (c_slab_nhdsWithin hS htb x)

/-- Commutation part of Lemma 3.1 (e): for `k ≥ 1`, `∂_t (Rc φ₀ (E t))_j = (Rc φ₀ (∂_t E))_j`. -/
private theorem e31_dt_comm (φ₀ : R2 → ℝ) (hφ₀ : IsUnitBump φ₀) (S : Set ℝ) (k : ℕ) (R : ℝ)
    (E : ℝ → R2 → ℝ) (hS : IsTimeSlab S) (hR : 0 < R)
    (hE : ContDiffOn ℝ k (fun z : ℝ × R2 ↦ E z.1 z.2) (S ×ˢ univ))
    (hER : ∀ t ∈ S, ∀ x : R2, R < ‖x‖ → E t x = 0) (hk : 1 ≤ k) :
    ∀ t ∈ S, ∀ x : R2, ∀ j : Fin 2,
      pdt (fun τ y ↦ (Rc φ₀ (E τ) y) j) t x = (Rc φ₀ (pdt E t) x) j := by
  obtain ⟨hφ, hφc⟩ := c_bump hφ₀
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  intro t ht x j
  obtain ⟨b, htb, hbS⟩ := c_slab_exhaust hS ht
  have ht0 : 0 ≤ t := c_slab_nonneg hS ht
  have hb : 0 < b := ht0.trans_lt htb
  have htI : t ∈ Icc 0 b := ⟨ht0, htb.le⟩
  have hEb : ContDiffOn ℝ (n + 1) (fun z : ℝ × R2 ↦ E z.1 z.2) (Icc 0 b ×ˢ univ) :=
    hE.mono (prod_mono hbS Subset.rfl)
  have hERb : ∀ τ ∈ Icc 0 b, ∀ y : R2, R < ‖y‖ → (fun z : ℝ × R2 ↦ E z.1 z.2) (τ, y) = 0 :=
    fun τ hτ y hy ↦ hER τ (hbS hτ) y hy
  have hRc : ∀ (G : R2 → ℝ) (y : R2), (Rc φ₀ G y) j
      = ((EuclideanSpace.proj j).comp Mat2.rotGen) (bogPiece φ₀ G y) := fun G y ↦ by
    change (Rc φ₀ G y) j = (Mat2.rotGen (bogPiece φ₀ G y)) j
    rw [c_Rc_eq]
  have hgd : ContDiffOn ℝ (n + 1) (fun τ : ℝ ↦ bogPiece φ₀ (fun y ↦ E τ y) x) (Icc 0 b) :=
    (e31_bogPiece_family_contDiffOn hφ hφc hb hR hEb hERb).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn fun τ hτ ↦ mk_mem_prod hτ (mem_univ x)
  have hval : derivWithin (fun τ : ℝ ↦ bogPiece φ₀ (fun y ↦ E τ y) x) (Icc 0 b) t
      = bogPiece φ₀ (fun y ↦ derivWithin (fun τ ↦ E τ y) (Icc 0 b) t) x :=
    e31_bogPiece_family_derivWithin (F := fun z : ℝ × R2 ↦ E z.1 z.2) hφ hφc hb hR hEb hERb htI x
  have hg : HasDerivWithinAt (fun τ : ℝ ↦ bogPiece φ₀ (fun y ↦ E τ y) x)
      (bogPiece φ₀ (pdt E t) x) (Icc 0 b) t := by
    have h := (hgd.differentiableOn (by simp) t htI).hasDerivWithinAt
    have hpdt : (fun y ↦ derivWithin (fun τ ↦ E τ y) (Icc 0 b) t) = pdt E t :=
      funext fun y ↦ (c_pdt_eq_derivWithin_Icc E htb y).symm
    rw [hval, hpdt] at h
    exact h
  have hcomp := (((EuclideanSpace.proj j).comp Mat2.rotGen).hasFDerivAt.comp_hasDerivWithinAt
    t hg).derivWithin (uniqueDiffOn_Icc hb t htI)
  calc pdt (fun τ y ↦ (Rc φ₀ (E τ) y) j) t x
      = derivWithin (fun τ ↦ (Rc φ₀ (E τ) x) j) (Icc 0 b) t := c_derivWithin_Ici_eq_Icc _ htb
    _ = derivWithin (fun τ ↦ ((EuclideanSpace.proj j).comp Mat2.rotGen)
          (bogPiece φ₀ (fun y ↦ E τ y) x)) (Icc 0 b) t := by cas
    _ = ((EuclideanSpace.proj j).comp Mat2.rotGen) (bogPiece φ₀ (pdt E t) x) := hcomp
    _ = (Rc φ₀ (pdt E t) x) j := (hRc (pdt E t) x).symm

/-- A spatial partial derivative of a `C^(n+1)` family on the slab is `C^n`. -/
private theorem bnd_pd_slice_contDiffOn {S : Set ℝ} (hS : IsTimeSlab S) {n : ℕ} {g : ℝ → R2 → ℝ}
    (hg : ContDiffOn ℝ (n + 1 : ℕ) (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ)) (j : Fin 2) :
    ContDiffOn ℝ n (fun z : ℝ × R2 ↦ pd j (g z.1) z.2) (S ×ˢ univ) := by
  have hD : ContDiffOn ℝ n
      (fun z : ℝ × R2 ↦ fderivWithin ℝ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ) z ((0 : ℝ), e j))
      (S ×ˢ univ) :=
    (hg.fderivWithin (Planar.SubstPressureStatement.uniqueDiffOn_slab_prod hS)
      (by norm_cast)).clm_apply
      contDiffOn_const
  refine hD.congr ?_
  rintro ⟨t, x⟩ ⟨ht, -⟩
  exact Planar.SubstNormBoundsStatement.bnd_pd_slice_eq hg (by norm_cast) ht x j

/-- An iterated spatial derivative `∂^w` of a `C^(n+|w|)` family on the slab is `C^n`. -/
private theorem bnd_iterPartial_slice_contDiffOn {S : Set ℝ} (hS : IsTimeSlab S) (n : ℕ) :
    ∀ (w : List (Fin 2)) {g : ℝ → R2 → ℝ},
      ContDiffOn ℝ (n + w.length : ℕ) (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ) →
      ContDiffOn ℝ n (fun z : ℝ × R2 ↦ iteratedPartialDeriv w (g z.1) z.2) (S ×ˢ univ)
  | [], g, hg => by simpa [iteratedPartialDeriv_word_pd] using hg
  | i :: w, g, hg => by
    have h1 : ContDiffOn ℝ (n + 1 : ℕ) (fun z : ℝ × R2 ↦ iteratedPartialDeriv w (g z.1) z.2)
        (S ×ˢ univ) := by
      refine bnd_iterPartial_slice_contDiffOn hS (n + 1) w ?_
      have hlen : n + (i :: w).length = n + 1 + w.length := by grind
      rw [hlen] at hg
      exact hg
    exact bnd_pd_slice_contDiffOn hS (g := fun t y ↦ iteratedPartialDeriv w (g t) y) h1 i

/-- The time derivative of a `C^(n+1)` family on the slab is `C^n`. -/
private theorem bnd_pdt_slice_contDiffOn {S : Set ℝ} (hS : IsTimeSlab S) {n : ℕ} {g : ℝ → R2 → ℝ}
    (hg : ContDiffOn ℝ (n + 1 : ℕ) (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ)) :
    ContDiffOn ℝ n (fun z : ℝ × R2 ↦ pdt g z.1 z.2) (S ×ˢ univ) := by
  have hD : ContDiffOn ℝ n
      (fun z : ℝ × R2 ↦ fderivWithin ℝ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ) z
        ((1 : ℝ), (0 : R2))) (S ×ˢ univ) :=
    (hg.fderivWithin (Planar.SubstPressureStatement.uniqueDiffOn_slab_prod hS)
      (by norm_cast)).clm_apply
      contDiffOn_const
  refine hD.congr ?_
  rintro ⟨t, x⟩ ⟨ht, -⟩
  exact Planar.SubstNormBoundsStatement.bnd_pdt_slice_eq hS hg (by norm_cast) ht x

/-- The `a`-th time derivative of a `C^(n+a)` family on the slab is `C^n`. -/
private theorem bnd_pdt_iterate_contDiffOn {S : Set ℝ} (hS : IsTimeSlab S) (n : ℕ) :
    ∀ (a : ℕ) {g : ℝ → R2 → ℝ},
      ContDiffOn ℝ (n + a : ℕ) (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ) →
      ContDiffOn ℝ n (fun z : ℝ × R2 ↦ (pdt^[a]) g z.1 z.2) (S ×ˢ univ)
  | 0, g, hg => by simpa only [Function.iterate_zero, id_eq, add_zero] using hg
  | a + 1, g, hg => by
    have h1 : ContDiffOn ℝ (n + 1 : ℕ) (fun z : ℝ × R2 ↦ (pdt^[a]) g z.1 z.2) (S ×ˢ univ) := by
      refine bnd_pdt_iterate_contDiffOn hS (n + 1) a ?_
      have he : n + (a + 1) = n + 1 + a := by ring
      rw [he] at hg
      exact hg
    have h2 := bnd_pdt_slice_contDiffOn hS h1
    refine h2.congr ?_
    rintro ⟨t, x⟩ _
    rw [Function.iterate_succ_apply']

/-- One time derivative commutes with an iterated spatial derivative for a `C^(|w|+1)` family. -/
private theorem bnd_pdt_iterPartial_comm {S : Set ℝ} (hS : IsTimeSlab S) :
    ∀ (w : List (Fin 2)) {g : ℝ → R2 → ℝ},
      ContDiffOn ℝ (w.length + 1 : ℕ) (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ) →
      ∀ t ∈ S, ∀ x : R2, pdt (fun τ y ↦ iteratedPartialDeriv w (g τ) y) t x =
        iteratedPartialDeriv w (pdt g t) x
  | [], g, _ => fun t _ x ↦ rfl
  | i :: w, g, hg => by
    intro t ht x
    have hG : ContDiffOn ℝ 2 (fun z : ℝ × R2 ↦ iteratedPartialDeriv w (g z.1) z.2) (S ×ˢ univ) := by
      refine bnd_iterPartial_slice_contDiffOn hS 2 w ?_
      have hlen : (i :: w).length + 1 = 2 + w.length := by grind
      rw [hlen] at hg
      exact hg
    have hg' : ContDiffOn ℝ (w.length + 1 : ℕ) (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ) :=
      hg.of_le (by norm_cast; simp)
    have hfun : pdt (fun τ y ↦ iteratedPartialDeriv w (g τ) y) t = fun y ↦
        iteratedPartialDeriv w (pdt g t) y :=
      funext (fun y ↦ bnd_pdt_iterPartial_comm hS w hg' t ht y)
    change pdt (fun τ y ↦ pd i (iteratedPartialDeriv w (g τ)) y) t x =
        pd i (iteratedPartialDeriv w (pdt g t)) x
    rw [Slab.pdt_pd_comm hS hG le_rfl ht x i, hfun]

/-- `a` time derivatives commute with an iterated spatial derivative for a `C^(|w|+a)` family. -/
private theorem bnd_pdtIter_iterPartial_comm {S : Set ℝ} (hS : IsTimeSlab S) (w : List (Fin 2)) :
    ∀ (a : ℕ) {g : ℝ → R2 → ℝ},
      ContDiffOn ℝ (w.length + a : ℕ) (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ) →
      ∀ t ∈ S, ∀ x : R2,
        (pdt^[a]) (fun τ y ↦ iteratedPartialDeriv w (g τ) y) t x =
          iteratedPartialDeriv w ((pdt^[a]) g t) x
  | 0, g, _ => fun t _ x ↦ by simp only [Function.iterate_zero, id_eq]
  | a + 1, g, hg => by
    intro t ht x
    have hg' : ContDiffOn ℝ (w.length + a : ℕ) (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ) :=
      hg.of_le (by norm_cast; simp)
    have hga : ContDiffOn ℝ (w.length + 1 : ℕ) (fun z : ℝ × R2 ↦ (pdt^[a]) g z.1 z.2)
        (S ×ˢ univ) := by
      refine bnd_pdt_iterate_contDiffOn hS (w.length + 1) a ?_
      have he : w.length + (a + 1) = w.length + 1 + a := by ring
      rw [he] at hg
      exact hg
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [Planar.SubstPressureStatement.pdt_congr hS (h := fun τ y ↦
        iteratedPartialDeriv w ((pdt^[a]) g τ) y)
      (fun τ hτ ↦ bnd_pdtIter_iterPartial_comm hS w a hg' τ hτ x) ht]
    exact bnd_pdt_iterPartial_comm hS w hga t ht x

/-- The `C^m` norm is at most the `C^n` norm for `m ≤ n`. -/
private theorem bnd_cnorm_mono {m n : ℕ} (hmn : m ≤ n) (g : R2 → ℝ) : cnorm m g ≤ cnorm n g :=
  CurlInversion.cnormOn_le_of_forall_le (fun w hw x hx ↦
    CurlInversion.iteratedPartialDeriv_le_cnormOn w (hw.trans hmn) x hx)

/-- The constant `CkR φ₀ m R` is monotone in the order `m`. -/
private theorem bnd_CkR_mono (φ₀ : R2 → ℝ) {m n : ℕ} (hmn : m ≤ n) {R : ℝ} (hR : 0 < R) :
    CkR φ₀ m R ≤ CkR φ₀ n R := by
  unfold CkR
  have hB : 0 ≤ Real.pi * R ^ 2 + 2 * Real.pi * (max R (1 / 2) + 1 / 2) * (R + max R (1 / 2)) := by
    positivity
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (bnd_cnorm_mono hmn φ₀)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hmn) hB

/-- Each coordinate of `Rc φ₀ G` is a coordinate of `bogB φ₀ G` or its negative. -/
private theorem bnd_Rc_apply (φ₀ G : R2 → ℝ) :
    ∀ j : Fin 2, ∃ j' : Fin 2,
      (fun y ↦ (Rc φ₀ G y) j) = (fun y ↦ (bogB φ₀ G y) j') ∨
      (fun y ↦ (Rc φ₀ G y) j) = (fun y ↦ -(bogB φ₀ G y) j') := by
  refine Fin.forall_fin_two.mpr ⟨⟨1, Or.inr (funext fun y ↦ ?_)⟩, ⟨0, Or.inl (funext fun y ↦ ?_)⟩⟩
  · exact (Mat2.perp_coord (bogB φ₀ G y)).1
  · exact (Mat2.perp_coord (bogB φ₀ G y)).2

/-- `a` time derivatives commute with `Rc` for a `C^(m+a)` family vanishing outside radius `R`. -/
private theorem bnd_pdtIter_Rc (φ₀ : R2 → ℝ) (hφ₀ : IsUnitBump φ₀) {S : Set ℝ} (hS : IsTimeSlab S)
    {R : ℝ} (hR : 0 < R) (m : ℕ) :
    ∀ (a : ℕ) {E : ℝ → R2 → ℝ},
      ContDiffOn ℝ (m + a : ℕ) (fun z : ℝ × R2 ↦ E z.1 z.2) (S ×ˢ univ) →
      (∀ t ∈ S, ∀ x : R2, R < ‖x‖ → E t x = 0) →
      ∀ t ∈ S, ∀ (y : R2) (j : Fin 2),
        (pdt^[a]) (fun τ y ↦ (Rc φ₀ (E τ) y) j) t y = (Rc φ₀ ((pdt^[a]) E t) y) j
  | 0, E, _, _ => fun t _ y j ↦ by simp only [Function.iterate_zero, id_eq]
  | a + 1, E, hE, hER => by
    intro t ht y j
    have hE' : ContDiffOn ℝ (m + a : ℕ) (fun z : ℝ × R2 ↦ E z.1 z.2) (S ×ˢ univ) :=
      hE.of_le (by norm_cast; simp)
    have hEa : ContDiffOn ℝ (m + 1 : ℕ) (fun z : ℝ × R2 ↦ (pdt^[a]) E z.1 z.2) (S ×ˢ univ) := by
      refine bnd_pdt_iterate_contDiffOn hS (m + 1) a ?_
      have he : m + (a + 1) = m + 1 + a := by ring
      rw [he] at hE
      exact hE
    have hEaR : ∀ τ ∈ S, ∀ x : R2, R < ‖x‖ → (pdt^[a]) E τ x = 0 :=
      fun τ hτ x hx ↦ Planar.SubstNormBoundsStatement.e33_pdt_iterate_vanish hS
        (fun σ hσ ↦ hER σ hσ x hx) a τ hτ
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [Planar.SubstPressureStatement.pdt_congr hS (h := fun τ y ↦ (Rc φ₀ ((pdt^[a]) E τ) y) j)
      (fun τ hτ ↦ bnd_pdtIter_Rc φ₀ hφ₀ hS hR m a hE' hER τ hτ y j) ht]
    exact e31_dt_comm φ₀ hφ₀ S (m + 1) R ((pdt^[a]) E) hS hR hEa hEaR (Nat.le_add_left 1 m) t ht y j

/-- Norm part of Lemma 3.1 (e), from part (c): the space-time `C^k` norm of each coordinate of
`Rc φ₀ (E t) x` on the slab is at most `CkR φ₀ k R` times the space-time `C^k` norm of `E`. -/
theorem bnd_main (φ₀ : R2 → ℝ) (hφ₀ : IsUnitBump φ₀) (S : Set ℝ) (k : ℕ) (R : ℝ)
    (E : ℝ → R2 → ℝ) (hS : IsTimeSlab S) (hR : 0 < R)
    (hE : ContDiffOn ℝ k (fun z : ℝ × R2 ↦ E z.1 z.2) (S ×ˢ univ))
    (hER : ∀ t ∈ S, ∀ x : R2, R < ‖x‖ → E t x = 0) :
    ∀ j : Fin 2, cnormST S k (fun t x ↦ (Rc φ₀ (E t) x) j) ≤ CkR φ₀ k R * cnormST S k E := by
  intro j
  have hF := e31_reg φ₀ hφ₀ S k R E hS hR hE hER j
  unfold cnormST
  refine iSup_le fun a ↦ iSup_le fun w ↦ iSup_le fun haw ↦ iSup_le fun t ↦
    iSup_le fun ht ↦ iSup_le fun x ↦ ?_
  obtain ⟨m, hkm⟩ : ∃ m, k = a + m := ⟨k - a, by omega⟩
  have hwm : w.length ≤ m := by omega
  have hF' : ContDiffOn ℝ (w.length + a : ℕ) (fun z : ℝ × R2 ↦ (Rc φ₀ (E z.1) z.2) j)
      (S ×ˢ univ) :=
    hF.of_le (by norm_cast; omega)
  have h1 : mixedPartial a w (fun t x ↦ (Rc φ₀ (E t) x) j) t x
      = iteratedPartialDeriv w ((pdt^[a]) (fun τ y ↦ (Rc φ₀ (E τ) y) j) t) x :=
    bnd_pdtIter_iterPartial_comm hS w a hF' t ht x
  have hEam : ContDiffOn ℝ (m + a : ℕ) (fun z : ℝ × R2 ↦ E z.1 z.2) (S ×ˢ univ) := by
    have he : ((m + a : ℕ) : WithTop ℕ∞) = k := by rw [hkm, add_comm]
    rw [he]; exact hE
  have h2 : (pdt^[a]) (fun τ y ↦ (Rc φ₀ (E τ) y) j) t = fun y ↦ (Rc φ₀ ((pdt^[a]) E t) y) j :=
    funext (fun y ↦ bnd_pdtIter_Rc φ₀ hφ₀ hS hR m a hEam hER t ht y j)
  have hGm : ContDiff ℝ m ((pdt^[a]) E t) :=
    Slab.slice_contDiff (bnd_pdt_iterate_contDiffOn hS m a hEam) ht
  have hGR : ∀ y : R2, R < ‖y‖ → (pdt^[a]) E t y = 0 :=
    fun y hy ↦ Planar.SubstNormBoundsStatement.e33_pdt_iterate_vanish hS
      (fun σ hσ ↦ hER σ hσ y hy) a t ht
  have hc := (BogovskiiOperatorStatement.proof φ₀ hφ₀ m R ((pdt^[a]) E t) hR hGm hGR).2.2.2.2.1
  have hGle : cnorm m ((pdt^[a]) E t) ≤ cnormST S k E := by
    refine CurlInversion.cnormOn_le_of_forall_le (fun v hv y _ ↦ ?_)
    have hEv : ContDiffOn ℝ (v.length + a : ℕ) (fun z : ℝ × R2 ↦ E z.1 z.2) (S ×ˢ univ) :=
      hE.of_le (by norm_cast; omega)
    rw [← bnd_pdtIter_iterPartial_comm hS v a hEv t ht y]
    exact Planar.MixedDerivBridge.mixedBridge_nnnorm_mixedPartial_le_cnormST _ _ _ _ (by omega) E _
      ht y
  rw [h1, h2]
  obtain ⟨j', hj' | hj'⟩ := bnd_Rc_apply φ₀ ((pdt^[a]) E t) j
  · rw [hj']
    calc (‖iteratedPartialDeriv w (fun y ↦ (bogB φ₀ ((pdt^[a]) E t) y) j') x‖₊ : ℝ≥0∞)
        ≤ cnorm m (fun y ↦ (bogB φ₀ ((pdt^[a]) E t) y) j') :=
          CurlInversion.iteratedPartialDeriv_le_cnormOn w hwm x (mem_univ x)
      _ ≤ CkR φ₀ m R * cnorm m ((pdt^[a]) E t) := hc j'
      _ ≤ CkR φ₀ k R * cnormST S k E :=
          mul_le_mul' (bnd_CkR_mono φ₀ (by omega) hR) hGle
  · rw [hj', Analysis.iteratedPartialDeriv_neg, nnNorm_neg]
    calc (‖iteratedPartialDeriv w (fun y ↦ (bogB φ₀ ((pdt^[a]) E t) y) j') x‖₊ : ℝ≥0∞)
        ≤ cnorm m (fun y ↦ (bogB φ₀ ((pdt^[a]) E t) y) j') :=
          CurlInversion.iteratedPartialDeriv_le_cnormOn w hwm x (mem_univ x)
      _ ≤ CkR φ₀ m R * cnorm m ((pdt^[a]) E t) := hc j'
      _ ≤ CkR φ₀ k R * cnormST S k E :=
          mul_le_mul' (bnd_CkR_mono φ₀ (by omega) hR) hGle

end RotatedBogovskiiTimeStatement

open Planar.RotatedBogovskiiTimeStatement in
/-- Lemma 3.1 (e), from part (c). For a unit bump, a time slab `S`, `R > 0` and `E` of class `C^k`
on `S × ℝ²` vanishing outside radius `R`, each coordinate of `Rc φ₀ (E t) x` is `C^k` on the slab,
commutes with `∂_t` when `k ≥ 1`, and has space-time `C^k` norm at most `CkR φ₀ k R ‖E‖_{C^k}`. -/
theorem RotatedBogovskiiTimeStatement.proof : RotatedBogovskiiTimeStatement := by
  intro φ₀ hφ₀ S k R E hS hR hE hER
  exact ⟨e31_reg φ₀ hφ₀ S k R E hS hR hE hER,
    fun hk ↦ e31_dt_comm φ₀ hφ₀ S k R E hS hR hE hER hk,
    bnd_main φ₀ hφ₀ S k R E hS hR hE hER⟩

end AffineCore.Planar
