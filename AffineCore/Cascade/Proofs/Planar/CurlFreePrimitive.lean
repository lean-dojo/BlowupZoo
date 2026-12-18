/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

public import AffineCore.Design.Statement.Planar

/-!
# Lemma 3.2 (ii): the primitive of a curl-free field

For a `C^1` field `Z` with symmetric derivative, `∂₀ Z₁ = ∂₁ Z₀`, the line integral
`primQ Z x = ∫₀¹ ⟪Z (ς x), x⟫ dς` is a primitive: it is differentiable, `∂_i primQ Z = Z_i` and
`primQ Z 0 = 0`. For a family on a time slab, `primQ` keeps the joint `C^n` regularity
(`CurlFreePrimitiveStatement.proof`). The substitution step of Proposition 3.3 builds the pressure
this way.

The helpers prove differentiation under `∫₀¹` over a compact convex parameter set by uniform
continuity, with no dominated convergence.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology InnerProductSpace Laplacian Metric
open scoped ContDiff ENNReal NNReal Interval

namespace AffineCore.Planar

open BoussinesqBlowup TwoScale

namespace CurlFreePrimitiveStatement

/-- A family continuous on `K × [0, 1]` with `K` compact is uniformly continuous in the parameter,
uniformly in `ς`. -/
private theorem l32ii_unif_cont {P G : Type*} [PseudoMetricSpace P] [PseudoMetricSpace G]
    {K : Set P} (hK : IsCompact K) {F : P × ℝ → G} (hF : ContinuousOn F (K ×ˢ Icc 0 1)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ K, ∀ w ∈ K, dist w z < δ → ∀ ς ∈ Icc (0 : ℝ) 1,
      dist (F (w, ς)) (F (z, ς)) < ε := by
  have hu :=
    (hK.prod (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))).uniformContinuousOn_of_continuous hF
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
  refine ⟨δ, hδ, fun z hz w hw hwz ς hς ↦ h (w, ς) ⟨hw, hς⟩ (z, ς) ⟨hz, hς⟩ ?_⟩
  rw [Prod.dist_eq, dist_self]
  exact max_lt hwz (lt_of_le_of_lt dist_nonneg hwz)

/-- Each slice `ς ↦ F (z, ς)` of a family continuous on `K × [0, 1]` is integrable on `[0, 1]`. -/
private theorem l32ii_slice_intervalIntegrable {P G : Type*} [TopologicalSpace P]
    [NormedAddCommGroup G]
    {K : Set P} {F : P × ℝ → G} (hF : ContinuousOn F (K ×ˢ Icc 0 1)) {z : P} (hz : z ∈ K) :
    IntervalIntegrable (fun ς ↦ F (z, ς)) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le zero_le_one]
  exact hF.comp (continuousOn_const.prodMk continuousOn_id) fun ς hς ↦ ⟨hz, hς⟩

/-- The integral `w ↦ ∫₀¹ F (w, ς) dς` of a continuous family is continuous on the compact set `K`.
-/
private theorem l32ii_integral_continuousOn {P G : Type*} [PseudoMetricSpace P]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {K : Set P} (hK : IsCompact K) {F : P × ℝ → G}
    (hF : ContinuousOn F (K ×ˢ Icc 0 1)) :
    ContinuousOn (fun w ↦ ∫ ς in (0 : ℝ)..1, F (w, ς)) K := by
  rw [Metric.continuousOn_iff]
  intro z hz ε hε
  obtain ⟨δ, hδ, h⟩ := l32ii_unif_cont hK hF (half_pos hε)
  refine ⟨δ, hδ, fun w hw hwz ↦ ?_⟩
  rw [dist_eq_norm, ← intervalIntegral.integral_sub (l32ii_slice_intervalIntegrable hF hw)
    (l32ii_slice_intervalIntegrable hF hz)]
  have hb : ∀ ς ∈ Ι (0 : ℝ) 1, ‖F (w, ς) - F (z, ς)‖ ≤ ε / 2 := fun ς hς ↦ by
    rw [← dist_eq_norm]
    rw [uIoc_of_le zero_le_one] at hς
    exact (h z hz w hw hwz ς (Ioc_subset_Icc_self hς)).le
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  simp only [sub_zero, abs_one, mul_one] at this
  linarith

/-- Differentiation under `∫₀¹`: if each slice has derivative `F' (z, ς)` within the compact convex
set `K` and `F, F'` are continuous, the integral has derivative `∫₀¹ F' (z, ς) dς` within `K`. -/
private theorem l32ii_integral_hasFDerivWithinAt {P G : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup G] [NormedSpace ℝ G] {K : Set P} (hK : IsCompact K)
    (hKc : Convex ℝ K) {F : P × ℝ → G} {F' : P × ℝ → P →L[ℝ] G}
    (hF : ContinuousOn F (K ×ˢ Icc 0 1)) (hF' : ContinuousOn F' (K ×ˢ Icc 0 1))
    (hder : ∀ z ∈ K, ∀ ς ∈ Icc (0 : ℝ) 1, HasFDerivWithinAt (fun w ↦ F (w, ς)) (F' (z, ς)) K z)
    {z : P} (hz : z ∈ K) :
    HasFDerivWithinAt (fun w ↦ ∫ ς in (0 : ℝ)..1, F (w, ς)) (∫ ς in (0 : ℝ)..1, F' (z, ς)) K z := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, h⟩ := l32ii_unif_cont hK hF' hc
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun w hwz hw ↦ ?_⟩
  have hmv : ∀ ς ∈ Icc (0 : ℝ) 1, ‖F (w, ς) - F (z, ς) - F' (z, ς) (w - z)‖ ≤ c * ‖w - z‖ := by
    intro ς hς
    have hs : Convex ℝ (K ∩ ball z δ) := hKc.inter (convex_ball z δ)
    have hd : ∀ w' ∈ K ∩ ball z δ, HasFDerivWithinAt (fun v ↦ F (v, ς) - F' (z, ς) v)
        (F' (w', ς) - F' (z, ς)) (K ∩ ball z δ) w' := fun w' hw' ↦
      ((hder w' hw'.1 ς hς).mono inter_subset_left).sub (F' (z, ς)).hasFDerivWithinAt
    have hb : ∀ w' ∈ K ∩ ball z δ, ‖F' (w', ς) - F' (z, ς)‖ ≤ c := fun w' hw' ↦ by
      rw [← dist_eq_norm]; exact (h z hz w' hw'.1 (mem_ball.1 hw'.2) ς hς).le
    have := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le hd hb ⟨hz, mem_ball_self hδ⟩ ⟨hw, hwz⟩
    simpa only [map_sub, sub_sub_sub_comm] using this
  have hi1 := l32ii_slice_intervalIntegrable hF hw
  have hi2 := l32ii_slice_intervalIntegrable hF hz
  have hi3 := l32ii_slice_intervalIntegrable hF' hz
  have hi4 : IntervalIntegrable (fun ς ↦ F' (z, ς) (w - z)) volume 0 1 :=
    l32ii_slice_intervalIntegrable (hF'.clm_apply continuousOn_const) hz
  rw [ContinuousLinearMap.intervalIntegral_apply hi3, ← intervalIntegral.integral_sub hi1 hi2,
    ← intervalIntegral.integral_sub (hi1.sub hi2) hi4]
  have hb : ∀ ς ∈ Ι (0 : ℝ) 1, ‖F (w, ς) - F (z, ς) - F' (z, ς) (w - z)‖ ≤ c * ‖w - z‖ :=
    fun ς hς ↦ hmv ς (Ioc_subset_Icc_self (by rwa [uIoc_of_le zero_le_one] at hς))
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  simpa only [sub_zero, abs_one, mul_one] using this

/-- The integral over `[0, 1]` of a `C^n` family on `K × [0, 1]` is `C^n` on `K`, for natural `n`.
-/
private theorem l32ii_integral_contDiffOn_nat {P : Type} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {K : Set P}
    (hK : IsCompact K) (hKc : Convex ℝ K) (hU : UniqueDiffOn ℝ K) (n : ℕ) :
    ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {F : P × ℝ → G},
      ContDiffOn ℝ n F (K ×ˢ Icc 0 1) →
        ContDiffOn ℝ n (fun w ↦ ∫ ς in (0 : ℝ)..1, F (w, ς)) K := by
  have hT : UniqueDiffOn ℝ (K ×ˢ Icc (0 : ℝ) 1) := hU.prod (uniqueDiffOn_Icc zero_lt_one)
  induction n with
  | zero =>
    intro G _ _ _ F hF
    rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiffOn_zero] at hF ⊢
    exact l32ii_integral_continuousOn hK hF
  | succ n ih =>
    intro G _ _ _ F hF
    rw [Nat.cast_succ] at hF ⊢
    obtain ⟨hdiff, -, hD⟩ := (contDiffOn_succ_iff_fderivWithin hT).1 hF
    set F' : P × ℝ → P →L[ℝ] G :=
      fun p ↦ (fderivWithin ℝ F (K ×ˢ Icc 0 1) p).comp (ContinuousLinearMap.inl ℝ P ℝ)
    have hF'n : ContDiffOn ℝ n F' (K ×ˢ Icc 0 1) := hD.clm_comp contDiffOn_const
    have hder : ∀ z ∈ K, ∀ ς ∈ Icc (0 : ℝ) 1,
        HasFDerivWithinAt (fun w ↦ F (w, ς)) (F' (z, ς)) K z := by
      intro z hz ς hς
      have h1 : HasFDerivWithinAt F (fderivWithin ℝ F (K ×ˢ Icc 0 1) (z, ς))
          (K ×ˢ Icc 0 1) (z, ς) :=
        (hdiff (z, ς) (mk_mem_prod hz hς)).hasFDerivWithinAt
      have h2 : HasFDerivWithinAt (fun w : P ↦ (w, ς)) (ContinuousLinearMap.inl ℝ P ℝ) K z :=
        (hasFDerivAt_prodMk_left z ς).hasFDerivWithinAt
      exact h1.comp z h2 (fun w hw ↦ mk_mem_prod hw hς)
    have hint : ∀ z ∈ K, HasFDerivWithinAt (fun w ↦ ∫ ς in (0 : ℝ)..1, F (w, ς))
        (∫ ς in (0 : ℝ)..1, F' (z, ς)) K z := fun z hz ↦
      l32ii_integral_hasFDerivWithinAt hK hKc hF.continuousOn hF'n.continuousOn hder hz
    exact (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hU).2
      ⟨fun h ↦ absurd h (by simp), _, ih hF'n, hint⟩

/-- The same for every `n` in `ℕ∞`. -/
private theorem l32ii_integral_contDiffOn {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set P} (hK : IsCompact K) (hKc : Convex ℝ K) (hU : UniqueDiffOn ℝ K) (n : ℕ∞)
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {F : P × ℝ → G}
    (hF : ContDiffOn ℝ n F (K ×ˢ Icc 0 1)) :
    ContDiffOn ℝ n (fun w ↦ ∫ ς in (0 : ℝ)..1, F (w, ς)) K := by
  cases n with
  | top =>
    rw [contDiffOn_infty] at hF ⊢
    exact fun k ↦ l32ii_integral_contDiffOn_nat hK hKc hU k (hF k)
  | coe k => exact l32ii_integral_contDiffOn_nat hK hKc hU k hF

/-- The derivative in `x` of the integrand `⟪Z (ς x), x⟫`, which is
`h ↦ ς ⟪x, DZ (ς x) h⟫ + ⟪Z (ς x), h⟫`. -/
def l32iiDInt (Z : R2 → R2) (p : R2 × ℝ) : R2 →L[ℝ] ℝ :=
  p.2 • ((innerSL ℝ p.1).comp (fderiv ℝ Z (p.2 • p.1))) + innerSL ℝ (Z (p.2 • p.1))

/-- Evaluation formula for `l32iiDInt`. -/
private theorem l32ii_dInt_apply (Z : R2 → R2) (x : R2) (ς : ℝ) (h : R2) :
    l32iiDInt Z (x, ς) h = ς * inner ℝ x (fderiv ℝ Z (ς • x) h) + inner ℝ (Z (ς • x)) h := by rfl

/-- For `Z` of class `C^1`, the integrand `v ↦ ⟪Z (ς v), v⟫` has derivative `l32iiDInt Z (w, ς)`.
-/
private theorem l32ii_hasFDerivAt_integrand {Z : R2 → R2} (hZ : ContDiff ℝ 1 Z) (ς : ℝ) (w : R2) :
    HasFDerivAt (fun v : R2 ↦ inner ℝ (Z (ς • v)) v) (l32iiDInt Z (w, ς)) w := by
  have hZd : Differentiable ℝ Z := hZ.differentiable (by simp)
  have h1 : HasFDerivAt (fun v : R2 ↦ Z (ς • v))
      ((fderiv ℝ Z (ς • w)).comp (ς • ContinuousLinearMap.id ℝ R2)) w :=
    (hZd (ς • w)).hasFDerivAt.comp w ((hasFDerivAt_id w).const_smul ς)
  refine (h1.inner ℝ (hasFDerivAt_id w)).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_id', id_eq, map_smul, l32ii_dInt_apply, real_inner_smul_right,
    real_inner_comm]
  ring

/-- The integrand derivative is continuous in `(x, ς)` for `Z` of class `C^1`. -/
private theorem l32ii_continuous_dInt {Z : R2 → R2} (hZ : ContDiff ℝ 1 Z) :
    Continuous (l32iiDInt Z) := by
  have hsm : Continuous (fun p : R2 × ℝ ↦ p.2 • p.1) := continuous_snd.smul continuous_fst
  have hD : Continuous (fun p : R2 × ℝ ↦ fderiv ℝ Z (p.2 • p.1)) :=
    (hZ.continuous_fderiv (by simp)).comp hsm
  have hI : Continuous (fun p : R2 × ℝ ↦ innerSL ℝ p.1) :=
    (innerSL ℝ).continuous.comp continuous_fst
  have hZc : Continuous (fun p : R2 × ℝ ↦ innerSL ℝ (Z (p.2 • p.1))) :=
    (innerSL ℝ).continuous.comp (hZ.continuous.comp hsm)
  unfold l32iiDInt
  exact (continuous_snd.smul (hI.clm_comp hD)).add hZc

/-- The integrand `(x, ς) ↦ ⟪Z (ς x), x⟫` is continuous. -/
private theorem l32ii_continuous_integrand {Z : R2 → R2} (hZ : ContDiff ℝ 1 Z) :
    Continuous (fun p : R2 × ℝ ↦ inner ℝ (Z (p.2 • p.1)) p.1) :=
  (hZ.continuous.comp (continuous_snd.smul continuous_fst)).inner continuous_fst

/-- For `Z` of class `C^1`, `primQ Z` has derivative `∫₀¹ l32iiDInt Z (x, ς) dς` at `x`. -/
private theorem l32ii_hasFDerivAt_primQ {Z : R2 → R2} (hZ : ContDiff ℝ 1 Z) (x : R2) :
    HasFDerivAt (primQ Z) (∫ ς in (0 : ℝ)..1, l32iiDInt Z (x, ς)) x := by
  have hK : IsCompact (closedBall x 1) := isCompact_closedBall x 1
  have h := l32ii_integral_hasFDerivWithinAt hK (convex_closedBall x 1)
    (l32ii_continuous_integrand hZ).continuousOn (l32ii_continuous_dInt hZ).continuousOn
    (fun z _ ς _ ↦ (l32ii_hasFDerivAt_integrand hZ ς z).hasFDerivWithinAt)
      (mem_closedBall_self zero_le_one)
  exact h.hasFDerivAt (closedBall_mem_nhds x one_pos)

/-- The derivative of a coordinate of `Z` is the coordinate of the derivative of `Z`. -/
private theorem l32ii_fderiv_apply_comp {Z : R2 → R2} (hZ : Differentiable ℝ Z) (y h : R2)
    (j : Fin 2) :
    fderiv ℝ (fun y' ↦ (Z y') j) y h = (fderiv ℝ Z y h) j := by
  have :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j).hasFDerivAt.comp y (hZ y).hasFDerivAt).fderiv
  rw [show (fun y' ↦ (Z y') j) = (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j) ∘ Z from rfl, this]
  rfl

/-- With symmetric derivative, `⟪x, DZ(y) e_i⟫ = D Z_i (y) x`, the symmetry that turns the integrand
derivative into an exact `ς`-derivative. -/
private theorem l32ii_inner_fderiv_of_symm {Z : R2 → R2} (hZ : Differentiable ℝ Z)
    (hsym : ∀ x : R2, pd 0 (fun y ↦ (Z y) 1) x = pd 1 (fun y ↦ (Z y) 0) x) (x y : R2)
    (i : Fin 2) :
    inner ℝ x (fderiv ℝ Z y (e i)) = fderiv ℝ (fun y' ↦ (Z y') i) y x := by
  have hs : (fderiv ℝ Z y (e 0)) 1 = (fderiv ℝ Z y (e 1)) 0 := by
    have := hsym y
    unfold pd at this
    rwa [l32ii_fderiv_apply_comp hZ, l32ii_fderiv_apply_comp hZ] at this
  have hx : x = x 0 • e 0 + x 1 • e 1 := by
    ext j
    fin_cases j <;> simp [e]
  rw [l32ii_fderiv_apply_comp hZ]
  conv_rhs => rw [hx]
  rw [map_add, map_smul, map_smul, PiLp.inner_apply, Fin.sum_univ_two]
  fin_cases i <;> simp [hs, mul_comm]

/-- For `Z` of class `C^1` with `∂₀ Z₁ = ∂₁ Z₀`, `∂_i primQ Z = Z_i` everywhere. -/
private theorem l32ii_pd_primQ {Z : R2 → R2} (hZ : ContDiff ℝ 1 Z)
    (hsym : ∀ x : R2, pd 0 (fun y ↦ (Z y) 1) x = pd 1 (fun y ↦ (Z y) 0) x) (x : R2)
    (i : Fin 2) : pd i (primQ Z) x = (Z x) i := by
  have hZd : Differentiable ℝ Z := hZ.differentiable (by simp)
  have hZi : ContDiff ℝ 1 (fun y ↦ (Z y) i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).contDiff.comp hZ
  have hZid : Differentiable ℝ (fun y ↦ (Z y) i) := hZi.differentiable (by simp)
  set g : ℝ → ℝ := fun ς ↦ ς * (Z (ς • x)) i with hg
  set g' : ℝ → ℝ := fun ς ↦ 1 * (Z (ς • x)) i + ς * fderiv ℝ (fun y ↦ (Z y) i) (ς • x) x with hg'
  have hgd : ∀ ς : ℝ, HasDerivAt g (g' ς) ς := by
    intro ς
    have hl : HasDerivAt (fun ς' : ℝ ↦ ς' • x) x ς := by
      simpa using (hasDerivAt_id ς).smul_const x
    have hc : HasDerivAt (fun ς' : ℝ ↦ (Z (ς' • x)) i)
        (fderiv ℝ (fun y ↦ (Z y) i) (ς • x) x) ς := by
      have := (hZid (ς • x)).hasFDerivAt.comp_hasDerivAt ς hl
      simpa only [Function.comp_def] using this
    have := (hasDerivAt_id ς).mul hc
    simpa only [hg, hg', id, Pi.mul_def] using this
  have hg'c : Continuous g' := by
    have hsm : Continuous (fun ς : ℝ ↦ ς • x) := continuous_id.smul continuous_const
    exact (continuous_const.mul (hZi.continuous.comp hsm)).add
      (continuous_id.mul (((hZi.continuous_fderiv (by simp)).comp hsm).clm_apply continuous_const))
  have hint : IntervalIntegrable (fun ς ↦ l32iiDInt Z (x, ς)) volume 0 1 :=
    ((l32ii_continuous_dInt hZ).comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  unfold pd
  rw [(l32ii_hasFDerivAt_primQ hZ x).fderiv, ContinuousLinearMap.intervalIntegral_apply hint]
  have heq : EqOn (fun ς ↦ l32iiDInt Z (x, ς) (e i)) g' (uIcc 0 1) := fun ς _ ↦ by
    change l32iiDInt Z (x, ς) (e i) = g' ς
    rw [l32ii_dInt_apply, l32ii_inner_fderiv_of_symm hZd hsym, hg', add_comm]
    simp [e, EuclideanSpace.inner_single_right]
  rw [intervalIntegral.integral_congr heq,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ς _ ↦ hgd ς) (hg'c.intervalIntegrable 0 1)]
  simp [hg]

/-- The primitive vanishes at the origin. -/
theorem l32ii_primQ_zero (Z : R2 → R2) : primQ Z 0 = 0 := by
  simp [primQ]

/-- A time of a slab is nonnegative and below some `τ` with `[0, τ]` in the slab. -/
theorem l32ii_slab_segment {S : Set ℝ} (hS : IsTimeSlab S) {t : ℝ} (ht : t ∈ S) :
    0 ≤ t ∧ ∃ τ : ℝ, t < τ ∧ Icc 0 τ ⊆ S := by
  rcases hS with rfl | ⟨T, _, rfl⟩
  · exact ⟨mem_Ici.1 ht, t + 1, by linarith, fun s hs ↦ mem_Ici.2 hs.1⟩
  · exact ⟨ht.1, (t + T) / 2, by linarith [ht.2], fun s hs ↦ ⟨hs.1, by linarith [hs.2, ht.2]⟩⟩

/-- For a family `Z t` that is `C^n` jointly on the slab, `(t, x) ↦ primQ (Z t) x` is `C^n` there.
-/
private theorem l32ii_family_contDiffOn (S : Set ℝ) (n : ℕ∞) (Z : ℝ → R2 → R2) (hS : IsTimeSlab S)
    (hZ : ContDiffOn ℝ n (fun z : ℝ × R2 ↦ Z z.1 z.2) (S ×ˢ univ)) :
    ContDiffOn ℝ n (fun z : ℝ × R2 ↦ primQ (Z z.1) z.2) (S ×ˢ univ) := by
  apply contDiffOn_of_locally_contDiffOn
  rintro ⟨t, x⟩ ⟨ht, -⟩
  obtain ⟨ht0, τ, htτ, hτS⟩ := l32ii_slab_segment hS ht
  have hτ : 0 < τ := lt_of_le_of_lt ht0 htτ
  refine ⟨Iio τ ×ˢ ball x 1, isOpen_Iio.prod isOpen_ball,
      ⟨mem_Iio.2 htτ, mem_ball_self one_pos⟩, ?_⟩
  have hKc : IsCompact (Icc 0 τ ×ˢ closedBall x 1) := isCompact_Icc.prod (isCompact_closedBall x 1)
  have hKv : Convex ℝ (Icc 0 τ ×ˢ closedBall x 1) := (convex_Icc 0 τ).prod (convex_closedBall x 1)
  have hKU : UniqueDiffOn ℝ (Icc 0 τ ×ˢ closedBall x 1) :=
    (uniqueDiffOn_Icc hτ).prod (uniqueDiffOn_convex (convex_closedBall x 1)
      ⟨x, by rw [interior_closedBall x one_ne_zero]; exact mem_ball_self one_pos⟩)
  have hsub : (S ×ˢ univ) ∩ (Iio τ ×ˢ ball x 1) ⊆ Icc 0 τ ×ˢ closedBall x 1 := by
    rintro ⟨s, y⟩ ⟨⟨hs, -⟩, hsτ, hy⟩
    exact ⟨⟨(l32ii_slab_segment hS hs).1, le_of_lt hsτ⟩, ball_subset_closedBall hy⟩
  have hm : ContDiff ℝ n (fun p : (ℝ × R2) × ℝ ↦ (p.1.1, p.2 • p.1.2)) :=
    (contDiff_fst.comp contDiff_fst).prodMk (contDiff_snd.smul (contDiff_snd.comp contDiff_fst))
  have h1 : ContDiffOn ℝ n ((fun z : ℝ × R2 ↦ Z z.1 z.2) ∘ fun p : (ℝ × R2) × ℝ ↦
      (p.1.1, p.2 • p.1.2))
      ((Icc 0 τ ×ˢ closedBall x 1) ×ˢ Icc 0 1) :=
    hZ.comp hm.contDiffOn fun p hp ↦ ⟨hτS hp.1.1, mem_univ _⟩
  have hG : ContDiffOn ℝ n (fun p : (ℝ × R2) × ℝ ↦ inner ℝ (Z p.1.1 (p.2 • p.1.2)) p.1.2)
      ((Icc 0 τ ×ˢ closedBall x 1) ×ˢ Icc 0 1) :=
    h1.inner ℝ (contDiff_snd.comp contDiff_fst).contDiffOn
  have h := l32ii_integral_contDiffOn hKc hKv hKU n hG
  exact h.mono hsub

end CurlFreePrimitiveStatement

open Planar.CurlFreePrimitiveStatement in
/-- Lemma 3.2 (ii). For `Z` of class `C^1` with `∂₀ Z₁ = ∂₁ Z₀`, `primQ Z` is differentiable with
`∂_i primQ Z = Z_i` and vanishes at `0`, and for a family `C^n` on a time slab, `primQ` of the
family is `C^n` on the slab. -/
theorem CurlFreePrimitiveStatement.proof : CurlFreePrimitiveStatement :=
  ⟨fun Z hZ hsym ↦ ⟨fun x ↦ (l32ii_hasFDerivAt_primQ hZ x).differentiableAt,
      fun x i ↦ l32ii_pd_primQ hZ hsym x i, l32ii_primQ_zero Z⟩,
    fun S n Z hS hZ ↦ l32ii_family_contDiffOn S n Z hS hZ⟩

end AffineCore.Planar
