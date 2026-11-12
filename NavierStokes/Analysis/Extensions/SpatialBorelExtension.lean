/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.SmoothSeries
import NavierStokes.Analysis.Extensions.DiagonalScale
public import NavierStokes.Analysis.Extensions.BorelExtension
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import PDE.Analysis.Calculus.Affine.IteratedDerivative

/-!
# Jointly smooth Taylor-Borel extension of spatially smooth jets

The series construction (10.11) in the proof of Lemma 10.3 also works for coefficients that depend
smoothly on a finite-dimensional spatial variable. Given smooth spatial jets `a j`, the extension is
`∑ χ₀ (b_j t) t^j / j! • a j x`, with smooth time jets `a k` at `t = 0` and time support in
`[-1, 1]`.

The coefficients carry no global bounds, so the scale `b_j` is chosen against spatially localized
templates. For each degree `j` there are finitely many constraints, one for each spatial window
`‖x‖ < m + 2` and each derivative order `k` with `m, k < j`, as in the choice of `b_j` after
(10.12). On a fixed window every fixed differentiated tail is then bounded by `2^{-j}`, so the
localized series is smooth, and the full series agrees with it near every point. Time derivatives
are read off the joint jet with LeanPDE's formula for derivatives along an affine line.

`rightExtension` shifts the construction to start at time `T` and preserves spatial periods, which
is the form used for the extension past the terminal time.

## Main definitions

* `term`, `template`: the degree-`j` summand and its localized form at unit time scale.
* `scale`: the scales `b_j`.
* `extension`, `rightExtension`: the Taylor-Borel series and its shift to time `T`.

## Main results

* `extension_contDiff`, `extension_time_jets`, `extension_zero_of_one_le_abs`: the series is
  smooth, has the prescribed time jets and vanishes for `|t| ≥ 1`.
* `rightExtension_contDiff`, `rightExtension_right_jets`, `rightExtension_add_period`: the
  shifted series is smooth, has the right jets at `T` and keeps spatial periods.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 10.3: the series (10.11) with spatial coefficients, the bound (10.12) and the
  choice of the scales `b_j`.
-/

public section

noncomputable section

open Set Filter Function Metric
open scoped Topology ContDiff BigOperators

namespace NavierStokes.SpatialBorelExtension

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The bump equal to one on the ball of radius `m + 1` and supported in radius `m + 2`. -/
def spatialBump (m : ℕ) : ContDiffBump (0 : X) where
  rIn := (m : ℝ) + 1
  rOut := (m : ℝ) + 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

/-- The spatial window cutoff of level `m`, the function of `spatialBump m`. -/
def spatialCutoff (m : ℕ) : X → ℝ := (spatialBump (X := X) m : X → ℝ)

/-- The spatial cutoff is smooth. -/
theorem spatialCutoff_contDiff (m : ℕ) : ContDiff ℝ ∞ (spatialCutoff (X := X) m) :=
  (spatialBump (X := X) m).contDiff

/-- The spatial cutoff is one near every point with `‖x‖ < m + 1`. -/
private theorem spatialCutoff_eventually_one (m : ℕ) {x : X} (hx : ‖x‖ < (m : ℝ) + 1) :
    spatialCutoff m =ᶠ[𝓝 x] (fun _ ↦ 1) := by
  apply (spatialBump (X := X) m).eventuallyEq_one_of_mem_ball
  simpa only [mem_ball, dist_zero_right, spatialBump] using hx

/-- The spatial cutoff vanishes for `‖x‖ ≥ m + 2`. -/
private theorem spatialCutoff_zero (m : ℕ) {x : X} (hx : (m : ℝ) + 2 ≤ ‖x‖) :
    spatialCutoff m x = 0 := by
  apply (spatialBump (X := X) m).zero_of_le_dist
  simpa only [dist_zero_right, spatialBump] using hx

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
/-- Every point lies in some window `‖x‖ < m + 1`. -/
private theorem exists_spatial_plateau (x : X) : ∃ m : ℕ, ‖x‖ < (m : ℝ) + 1 := by
  obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
  exact ⟨m, by linarith⟩

/-- The degree-`j` summand `χ₀ (b t) t^j / j! • a x` of the Taylor-Borel series. -/
def term (b : ℝ) (j : ℕ) (a : X → V) (z : ℝ × X) : V :=
  BorelExtension.term b j (a z.2) z.1

/-- The degree-`j` summand multiplied by the spatial cutoff of level `m`. -/
def localizedTerm (m : ℕ) (b : ℝ) (j : ℕ) (a : X → V) (z : ℝ × X) : V :=
  spatialCutoff m z.2 • term b j a z

/-- The localized summand at unit time scale, from which every scale is obtained by rescaling
time. -/
def template (m j : ℕ) (a : X → V) : ℝ × X → V := localizedTerm m 1 j a

omit [FiniteDimensional ℝ X] in
/-- Each summand is jointly smooth. -/
private theorem term_contDiff {a : X → V} (ha : ContDiff ℝ ∞ a) (b : ℝ) (j : ℕ) :
    ContDiff ℝ ∞ (term b j a) :=
  ((SmoothCutoffs.scaledCutoff_contDiff b).comp contDiff_fst).smul
    (((contDiff_fst.pow j).div_const _).smul (ha.comp contDiff_snd))

/-- Each localized summand is jointly smooth. -/
private theorem localizedTerm_contDiff {a : X → V} (ha : ContDiff ℝ ∞ a)
    (m : ℕ) (b : ℝ) (j : ℕ) : ContDiff ℝ ∞ (localizedTerm m b j a) :=
  ((spatialCutoff_contDiff m).comp contDiff_snd).smul (term_contDiff ha b j)

/-- The template is jointly smooth. -/
private theorem template_contDiff {a : X → V} (ha : ContDiff ℝ ∞ a) (m j : ℕ) :
    ContDiff ℝ ∞ (template m j a) := localizedTerm_contDiff ha m 1 j

/-- The template has compact support in time and space. -/
private theorem template_hasCompactSupport (m j : ℕ) (a : X → V) :
    HasCompactSupport (template m j a) := by
  refine .intro ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_closedBall (0 : X) ((m : ℝ) + 2))) fun z hz ↦ ?_
  rcases not_and_or.mp hz with ht | hx
  · have ht : 1 ≤ |z.1| := not_lt.mp fun h ↦ ht (abs_le.mp h.le)
    simp only [template, localizedTerm, term, BorelExtension.term, one_mul,
      SmoothCutoffs.cutoff_zero_of_one_le_abs ht, zero_smul, smul_zero]
  · rw [mem_closedBall_zero_iff, not_le] at hx
    simp only [template, localizedTerm, spatialCutoff_zero m hx.le, zero_smul]

/-- The linear map `(t, x) ↦ (b t, x)`. -/
def timeScale (b : ℝ) : (ℝ × X) →L[ℝ] (ℝ × X) :=
  (b • ContinuousLinearMap.fst ℝ ℝ X).prod (ContinuousLinearMap.snd ℝ ℝ X)

omit [FiniteDimensional ℝ X] in
/-- Evaluation of `timeScale`. -/
@[simp] theorem timeScale_apply (b : ℝ) (z : ℝ × X) : timeScale b z = (b * z.1, z.2) := by rfl

omit [FiniteDimensional ℝ X] in
/-- For `b ≥ 1` the time scaling has operator norm at most `b`. -/
theorem norm_timeScale_le {b : ℝ} (hb : 1 ≤ b) : ‖timeScale (X := X) b‖ ≤ b := by
  have hb0 : 0 ≤ b := le_trans zero_le_one hb
  apply ContinuousLinearMap.opNorm_le_bound _ hb0
  intro z
  simp only [timeScale_apply, Prod.norm_def, norm_mul, Real.norm_of_nonneg hb0]
  apply max_le
  · exact mul_le_mul_of_nonneg_left (le_max_left _ _) hb0
  · exact (le_max_right _ _).trans
      (le_mul_of_one_le_left (le_trans (norm_nonneg z.1) (le_max_left _ _)) hb)

/-- The localized summand at scale `b` is `b^{-j}` times the template composed with
`timeScale b`. -/
private theorem localizedTerm_eq_scaled {b : ℝ} (hb : b ≠ 0) (m j : ℕ) (a : X → V) :
    localizedTerm m b j a = (b ^ j)⁻¹ • (template m j a ∘ timeScale b) := by
  funext z
  simp only [localizedTerm, template, term, BorelExtension.term, BorelExtension.monomial,
    Pi.smul_apply, comp_apply, timeScale_apply, one_mul, smul_smul, mul_pow]
  congr 1
  field_simp

/-- Each derivative of a template is bounded, since the template has compact support. -/
theorem exists_template_bound {a : X → V} (ha : ContDiff ℝ ∞ a) (m j k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ × X, ‖iteratedFDeriv ℝ k (template m j a) z‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((template_hasCompactSupport m j a).iteratedFDeriv k).exists_bound_of_continuous
    ((template_contDiff ha m j).continuous_iteratedFDeriv (by simp))
  exact ⟨max C 0, le_max_right _ _, fun z ↦ (hC z).trans (le_max_left _ _)⟩

/-- A chosen nonnegative bound for the `k`-th derivative of the template of level `m` and degree
`j`. -/
def templateBound {a : X → V} (ha : ContDiff ℝ ∞ a) (m j k : ℕ) : ℝ :=
  Classical.choose (exists_template_bound ha m j k)

/-- The template bound is nonnegative. -/
private theorem templateBound_nonneg {a : X → V} (ha : ContDiff ℝ ∞ a) (m j k : ℕ) :
    0 ≤ templateBound ha m j k := (Classical.choose_spec (exists_template_bound ha m j k)).1

/-- The `k`-th derivative of the template is bounded by `templateBound`. -/
private theorem template_deriv_le {a : X → V} (ha : ContDiff ℝ ∞ a) (m j k : ℕ) (z : ℝ × X) :
    ‖iteratedFDeriv ℝ k (template m j a) z‖ ≤ templateBound ha m j k :=
  (Classical.choose_spec (exists_template_bound ha m j k)).2 z

/-- The scaling estimate (10.12): at scale `b ≥ 1`, the `k`-th derivative of the localized summand
is at most `b^k / b^j` times the template bound. -/
private theorem localizedTerm_deriv_bound {a : X → V} (ha : ContDiff ℝ ∞ a)
    {b : ℝ} (hb : 1 ≤ b) (m j k : ℕ) (z : ℝ × X) :
    ‖iteratedFDeriv ℝ k (localizedTerm m b j a) z‖ ≤
      (b ^ k / b ^ j) * templateBound ha m j k := by
  have hbpos : 0 < b := zero_lt_one.trans_le hb
  have ht := template_contDiff ha m j
  have hc : ContDiff ℝ (k : WithTop ℕ∞) (template m j a ∘ timeScale b) :=
    ht.comp_continuousLinearMap.of_le (by simp)
  rw [localizedTerm_eq_scaled hbpos.ne', iteratedFDeriv_const_smul_apply hc.contDiffAt, norm_smul,
    Real.norm_of_nonneg (by positivity), (timeScale b).iteratedFDeriv_comp_right ht z (by simp)]
  calc
    _ ≤ (b ^ j)⁻¹ * (templateBound ha m j k * b ^ k) := by
      gcongr
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul (template_deriv_le ha m j k _)
        (pow_le_pow_left₀ (norm_nonneg _) (norm_timeScale_le hb) k) (by positivity)
        (templateBound_nonneg ha m j k)
    _ = (b ^ k / b ^ j) * templateBound ha m j k := by ring

section Family

variable (a : ℕ → X → V) (ha : ∀ j, ContDiff ℝ ∞ (a j))

/-- Each degree controls finitely many spatial windows and derivative orders. -/
def boundSum (j : ℕ) : ℝ :=
  ∑ m ∈ Finset.range j, ∑ k ∈ Finset.range j, templateBound (ha j) m j k

/-- Each constraint of degree `j` is dominated by the constraint sum. -/
private theorem templateBound_le_boundSum {m j k : ℕ} (hm : m < j) (hk : k < j) :
    templateBound (ha j) m j k ≤ boundSum a ha j := by
  apply (Finset.single_le_sum (fun i _ ↦ templateBound_nonneg (ha j) m j i)
    (Finset.mem_range.mpr hk)).trans
  exact Finset.single_le_sum
    (fun i _ ↦ Finset.sum_nonneg fun l _ ↦ templateBound_nonneg (ha j) i j l)
    (Finset.mem_range.mpr hm)

/-- An integer exceeding `2^j` times the constraint sum of degree `j`. -/
def localScale (j : ℕ) : ℕ := Classical.choose (exists_nat_gt ((2 : ℝ) ^ j * boundSum a ha j))

/-- The defining inequality of `localScale`. -/
private theorem localScale_bound (j : ℕ) : (2 : ℝ) ^ j * boundSum a ha j < localScale a ha j :=
  Classical.choose_spec (exists_nat_gt ((2 : ℝ) ^ j * boundSum a ha j))

/-- The scale depends on the degree and the whole input family, never on the
evaluation point or on the derivative order subsequently requested. -/
def scale : ℕ → ℕ := DiagonalScale.doublingEnvelope (localScale a ha)

/-- Every scale is positive. -/
theorem scale_pos (j : ℕ) : 0 < scale a ha j :=
  DiagonalScale.doublingEnvelope_pos (localScale a ha) j

/-- Every scale is at least one. -/
private theorem scale_ge_one (j : ℕ) : (1 : ℝ) ≤ scale a ha j := by
  exact_mod_cast scale_pos a ha j

/-- The constraint sum of degree `j` is at most `2^{-j}` times the scale. -/
private theorem boundSum_le_scale (j : ℕ) : boundSum a ha j ≤ (1 / 2 : ℝ) ^ j * scale a ha j := by
  have hs : (2 : ℝ) ^ j * boundSum a ha j ≤ scale a ha j :=
    (localScale_bound a ha j).le.trans
      (by exact_mod_cast DiagonalScale.doublingEnvelope_ge (localScale a ha) j)
  rw [one_div_pow, one_div_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
  exact hs

/-- For `m, k < j` the `k`-th derivative of the localized summand of degree `j` is at most
`2^{-j}`. -/
private theorem localized_derivative_tail_bound {m j k : ℕ} (hm : m < j) (hk : k < j) (z : ℝ × X) :
    ‖iteratedFDeriv ℝ k (localizedTerm m (scale a ha j) j (a j)) z‖ ≤ (1 / 2 : ℝ) ^ j := by
  have hb := scale_ge_one a ha j
  calc
    _ ≤ (((scale a ha j : ℝ) ^ k) / (scale a ha j : ℝ) ^ j) * templateBound (ha j) m j k :=
      localizedTerm_deriv_bound (ha j) hb m j k z
    _ ≤ (1 / (scale a ha j : ℝ)) * boundSum a ha j :=
      mul_le_mul (BorelExtension.power_ratio_le hb hk) (templateBound_le_boundSum a ha hm hk)
        (templateBound_nonneg (ha j) m j k) (by positivity)
    _ ≤ (1 / (scale a ha j : ℝ)) * ((1 / 2 : ℝ) ^ j * scale a ha j) :=
      mul_le_mul_of_nonneg_left (boundSum_le_scale a ha j) (by positivity)
    _ = (1 / 2 : ℝ) ^ j := by field_simp

/-- The summable majorant for the `k`-th derivatives of the localized summands on window `m`. -/
def majorant (m k j : ℕ) : ℝ :=
  if m < j ∧ k < j then (1 / 2 : ℝ) ^ j
  else (((scale a ha j : ℝ) ^ k) / (scale a ha j : ℝ) ^ j) * templateBound (ha j) m j k

/-- The majorant is summable, since it is geometric for large degrees. -/
private theorem majorant_summable (m k : ℕ) : Summable (majorant a ha m k) := by
  apply summable_geometric_two.congr_cofinite
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop (max m k)] with j hj
  simp only [majorant,
    ite_eq_left (⟨(le_max_left _ _).trans_lt hj, (le_max_right _ _).trans_lt hj⟩ : m < j ∧ k < j)]

/-- The `k`-th derivative of each localized summand is bounded by the majorant. -/
private theorem localized_derivative_bound (m k j : ℕ) (z : ℝ × X) :
    ‖iteratedFDeriv ℝ k (localizedTerm m (scale a ha j) j (a j)) z‖ ≤ majorant a ha m k j := by
  unfold majorant
  split_ifs with h
  · exact localized_derivative_tail_bound a ha h.1 h.2 z
  · exact localizedTerm_deriv_bound (ha j) (scale_ge_one a ha j) m j k z

/-- Near a point in the window of level `m`, a summand equals its localized version. -/
private theorem term_eventuallyEq_localized (m : ℕ) {z : ℝ × X}
    (hz : ‖z.2‖ < (m : ℝ) + 1) (b : ℝ) (j : ℕ) (f : X → V) :
    term b j f =ᶠ[𝓝 z] localizedTerm m b j f := by
  have heq := (spatialCutoff_eventually_one m hz).comp_tendsto continuous_snd.continuousAt
  filter_upwards [heq] with w hw
  change spatialCutoff m w.2 = 1 at hw
  simp only [localizedTerm, hw, one_smul]

section Complete

open PDE

variable [CompleteSpace V]

/-- The Taylor-Borel series (10.11) with the chosen scales. -/
def extension (z : ℝ × X) : V := ∑' j : ℕ, term (scale a ha j) j (a j) z

/-- The Taylor-Borel series with every summand localized to window `m`. -/
def localizedExtension (m : ℕ) (z : ℝ × X) : V :=
  ∑' j : ℕ, localizedTerm m (scale a ha j) j (a j) z

/-- The `k`-th derivatives of the localized summands are summable at every point. -/
private theorem localized_derivatives_summable (m k : ℕ) (z : ℝ × X) :
    Summable (fun j : ℕ ↦ iteratedFDeriv ℝ k (localizedTerm m (scale a ha j) j (a j)) z) :=
  .of_norm_bounded (majorant_summable a ha m k)
    (fun j ↦ localized_derivative_bound a ha m k j z)

/-- The localized series is smooth, by uniform differentiated convergence. -/
private theorem localizedExtension_contDiff (m : ℕ) : ContDiff ℝ ∞ (localizedExtension a ha m) :=
  contDiff_tsum (N := ⊤) (fun j ↦ localizedTerm_contDiff (ha j) m (scale a ha j) j)
    (fun k _ ↦ majorant_summable a ha m k)
    (fun k j z _ ↦ localized_derivative_bound a ha m k j z)

/-- The localized series may be differentiated term by term. -/
private theorem localizedExtension_iteratedFDeriv (m k : ℕ) (z : ℝ × X) :
    iteratedFDeriv ℝ k (localizedExtension a ha m) z =
      ∑' j : ℕ, iteratedFDeriv ℝ k (localizedTerm m (scale a ha j) j (a j)) z :=
  iteratedFDeriv_tsum_apply (N := ⊤)
    (fun j ↦ localizedTerm_contDiff (ha j) m (scale a ha j) j)
    (fun l _ ↦ majorant_summable a ha m l)
    (fun l j w _ ↦ localized_derivative_bound a ha m l j w) le_top z

omit [CompleteSpace V] in
/-- Where the spatial cutoff of level `m` is one, the series equals its localized version. -/
private theorem extension_eq_localized (m : ℕ) (z : ℝ × X) (hz : spatialCutoff m z.2 = 1) :
    extension a ha z = localizedExtension a ha m z :=
  tsum_congr fun j ↦ by simp only [localizedTerm, hz, one_smul]

omit [CompleteSpace V] in
/-- Near a point in the window of level `m`, the series equals its localized version. -/
private theorem extension_eventuallyEq_localized (m : ℕ) {z : ℝ × X}
    (hz : ‖z.2‖ < (m : ℝ) + 1) :
    extension a ha =ᶠ[𝓝 z] localizedExtension a ha m := by
  have heq := (spatialCutoff_eventually_one m hz).comp_tendsto continuous_snd.continuousAt
  filter_upwards [heq] with w hw
  exact extension_eq_localized a ha m w hw

/-- The series is jointly smooth, since near each point it equals a localized series with all-order
uniformly convergent derivatives. -/
theorem extension_contDiff : ContDiff ℝ ∞ (extension a ha) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  obtain ⟨m, hm⟩ := exists_spatial_plateau z.2
  exact (localizedExtension_contDiff a ha m).contDiffAt.congr_of_eventuallyEq
    (extension_eventuallyEq_localized a ha m hm)

/-- The `k`-th derivatives of the summands are summable at every point. -/
private theorem derivatives_summable (k : ℕ) (z : ℝ × X) :
    Summable (fun j : ℕ ↦ iteratedFDeriv ℝ k (term (scale a ha j) j (a j)) z) := by
  obtain ⟨m, hm⟩ := exists_spatial_plateau z.2
  exact (localized_derivatives_summable a ha m k z).congr fun j ↦
    ((term_eventuallyEq_localized m hm (scale a ha j) j (a j)).iteratedFDeriv ℝ k).eq_of_nhds.symm

/-- The series may be differentiated term by term. -/
private theorem extension_iteratedFDeriv (k : ℕ) (z : ℝ × X) :
    iteratedFDeriv ℝ k (extension a ha) z =
      ∑' j : ℕ, iteratedFDeriv ℝ k (term (scale a ha j) j (a j)) z := by
  obtain ⟨m, hm⟩ := exists_spatial_plateau z.2
  rw [((extension_eventuallyEq_localized a ha m hm).iteratedFDeriv ℝ k).eq_of_nhds,
    localizedExtension_iteratedFDeriv]
  exact tsum_congr fun j ↦
    ((term_eventuallyEq_localized m hm (scale a ha j) j (a j)).iteratedFDeriv ℝ k).eq_of_nhds.symm

omit [FiniteDimensional ℝ X] [CompleteSpace V] in
/-- A time derivative of a smooth function on `ℝ × X` is its iterated Fréchet derivative in the
direction `(1, 0)`. -/
private theorem time_iteratedDeriv {f : (ℝ × X) → V} (hf : ContDiff ℝ ∞ f)
    (k : ℕ) (t : ℝ) (x : X) :
    iteratedDeriv k (fun s : ℝ ↦ f (s, x)) t =
      iteratedFDeriv ℝ k f (t, x) (fun _ : Fin k ↦ (1, (0 : X))) := by
  simpa using iteratedDeriv_comp_affine_line hf ((0 : ℝ), x) ((1 : ℝ), (0 : X)) t
    (r := k) (by exact_mod_cast le_top)

/-- All prescribed time jets hold as equalities of smooth spatial functions. -/
private theorem extension_time_jets (k : ℕ) (x : X) :
    iteratedDeriv k (fun t : ℝ ↦ extension a ha (t, x)) 0 = a k x := by
  rw [time_iteratedDeriv (extension_contDiff a ha), extension_iteratedFDeriv,
    ContinuousMultilinearMap.tsum_eval (derivatives_summable a ha k (0, x))]
  have hterm (j : ℕ) :
      iteratedFDeriv ℝ k (term (scale a ha j) j (a j)) (0, x)
        (fun _ : Fin k ↦ (1, (0 : X))) = if k = j then a j x else 0 := by
    rw [← time_iteratedDeriv (term_contDiff (ha j) (scale a ha j) j)]
    exact BorelExtension.iteratedDeriv_term_zero (scale a ha j) j k (a j x)
  simp only [hterm]
  rw [tsum_eq_single k fun j hj ↦ by simp [Ne.symm hj]]
  simp

omit [CompleteSpace V] in
/-- The series vanishes for `|t| ≥ 1`. -/
private theorem extension_zero_of_one_le_abs {z : ℝ × X} (hz : 1 ≤ |z.1|) :
    extension a ha z = 0 := by
  refine (tsum_congr fun j ↦ ?_).trans tsum_zero
  have harg : 1 ≤ |(scale a ha j : ℝ) * z.1| := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact one_le_mul_of_one_le_of_one_le (scale_ge_one a ha j) hz
  simp only [term, BorelExtension.term, SmoothCutoffs.cutoff_zero_of_one_le_abs harg, zero_smul]

omit [CompleteSpace V] in
/-- Spatial periods of every coefficient pass to the same series. -/
private theorem extension_add_period (p : X) (hp : ∀ j x, a j (x + p) = a j x)
    (t : ℝ) (x : X) : extension a ha (t, x + p) = extension a ha (t, x) :=
  tsum_congr fun j ↦ by simp only [term, hp]

/-- The series shifted to start at time `T`. -/
def rightExtension (T : ℝ) (z : ℝ × X) : V := extension a ha (z.1 - T, z.2)

/-- The shifted series is smooth. -/
theorem rightExtension_contDiff (T : ℝ) : ContDiff ℝ ∞ (rightExtension a ha T) :=
  (extension_contDiff a ha).comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)

/-- The shifted series has time jets `a k` at `t = T`. -/
private theorem rightExtension_time_jets (T : ℝ) (k : ℕ) (x : X) :
    iteratedDeriv k (fun t : ℝ ↦ rightExtension a ha T (t, x)) T = a k x := by
  have h := congrFun (iteratedDeriv_comp_add_const k
    (fun t : ℝ ↦ extension a ha (t, x)) (-T)) T
  simp only [add_neg_cancel] at h
  simpa only [rightExtension, sub_eq_add_neg] using h.trans (extension_time_jets a ha k x)

/-- The one-sided time jets at `T` from the right are `a k`. -/
theorem rightExtension_right_jets (T : ℝ) (k : ℕ) (x : X) :
    iteratedDerivWithin k (fun t : ℝ ↦ rightExtension a ha T (t, x)) (Ici T) T = a k x := by
  have hs : ContDiff ℝ ∞ (fun t : ℝ ↦ rightExtension a ha T (t, x)) :=
    (rightExtension_contDiff a ha T).comp (contDiff_id.prodMk contDiff_const)
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Ici T)
      (hs.of_le (by simp)).contDiffAt (mem_Ici.mpr le_rfl)]
  exact rightExtension_time_jets a ha T k x

omit [CompleteSpace V] in
/-- Spatial periods of every coefficient pass to the shifted series. -/
theorem rightExtension_add_period (T : ℝ) (p : X) (hp : ∀ j x, a j (x + p) = a j x)
    (t : ℝ) (x : X) : rightExtension a ha T (t, x + p) = rightExtension a ha T (t, x) :=
  extension_add_period a ha p hp (t - T) x

omit [CompleteSpace V] in
/-- The shifted series vanishes for `t ≥ T + 1`. -/
theorem rightExtension_zero_from (T : ℝ) {t : ℝ} (ht : T + 1 ≤ t) (x : X) :
    rightExtension a ha T (t, x) = 0 :=
  extension_zero_of_one_le_abs a ha ((le_sub_iff_add_le'.mpr ht).trans (le_abs_self _))

end Complete
end Family

end NavierStokes.SpatialBorelExtension
