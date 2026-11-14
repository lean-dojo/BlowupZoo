/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Analysis.Parametric.Extension.BoundaryJets
-- `Plane` and joint squared-radius descent occur in the extension statements and proof.
import NavierStokes.Analysis.Parametric.Extension.EvenDescent -- shake: keep
import NavierStokes.Iteration.Endpoint.SpacetimeGluing
import PDE.Common.Euclidean

/-!
# Joint smooth extension of even radial profiles

Section 5.2 of the paper begins by extending the inner profiles `E_n, U_n` of Lemma 5.1 from a
neighborhood of the axis to all `X ≥ 0`, as smooth functions of `(X, η)` with `X = R²/2`. That
extension is carried out for a profile `F(R, η)` that is smooth and even in the signed radius on an
open parameter strip containing `[-1, 1]`.

A parameter window, chosen once from the strip and independent of the profile, gives a smooth
parameter substitution that is the identity for `|η|` up to an inner radius and stays inside the
strip. After this substitution the squared-radius descent `(X, η) ↦ F(√(2X), η)` is smooth on the
closed half-plane `X ≥ 0` by `ParametricEvenDescent`. The joint Taylor-Borel extension of
`SpacetimeGluing`, applied after reflecting the half-plane and adding unused spatial coordinates,
extends it to a globally smooth function. The result agrees with `F(√(2X), η)` on the window,
vanishes for `X ≤ -1` and for large `|η|`, has the same radial jets, and has compact support when
`F` vanishes beyond a finite radius.

## Main definitions

* `ParameterWindow`, `parameterWindow`: the parameter window chosen from the strip.
* `ParameterWindow.parameterMap`: the parameter substitution.
* `halfPlaneExtension`: the Taylor-Borel extension from the closed half-plane.
* `extension`: the globally smooth extension of the descended profile.

## Main results

* `extension_contDiff`: the extension is smooth.
* `extension_eq`: it equals the descended profile on the window.
* `extension_pullback`: pulled back by `X = r²/2` it recovers the profile.
* `extension_zero_parameter`, `extension_zero_exterior`: its vanishing regions.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 5.2: the extension of the inner profiles `E_n, U_n` of Lemma 5.1 to all `X ≥ 0`.
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology ContDiff

namespace NavierStokes.ParametricRadialExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Two radii `1 < inner < outer` with `(-outer, outer)` inside the parameter strip `S`. One window
serves every derivative order and every field component. -/
structure ParameterWindow (S : Set ℝ) where
  /-- The inner radius, greater than `1`. -/
  inner : ℝ
  /-- The outer radius; `(-outer, outer)` lies in `S`. -/
  outer : ℝ
  /-- The inner parameter radius is strictly greater than one. -/
  one_lt_inner : 1 < inner
  /-- The outer parameter radius is strictly greater than the inner radius. -/
  inner_lt_outer : inner < outer
  /-- The open symmetric outer interval lies inside the parameter domain. -/
  outer_subset : Ioo (-outer) outer ⊆ S

/-- Every open set containing `[-1, 1]` admits a parameter window. -/
theorem exists_parameterWindow {S : Set ℝ} (hS : IsOpen S)
    (hI : Icc (-1 : ℝ) 1 ⊆ S) : Nonempty (ParameterWindow S) := by
  obtain ⟨δ, hδ, hsub⟩ := isCompact_Icc.exists_thickening_subset_open hS hI
  refine ⟨⟨1 + δ / 4, 1 + δ / 2, by linarith, by linarith, ?_⟩⟩
  intro y hy
  apply hsub
  apply Metric.mem_thickening_iff.mpr
  by_cases hl : y < -1
  · refine ⟨-1, by norm_num, ?_⟩
    rw [Real.dist_eq, abs_of_neg (by linarith : y - -1 < 0)]
    linarith [hy.1]
  · by_cases hr : 1 < y
    · refine ⟨1, by norm_num, ?_⟩
      rw [Real.dist_eq, abs_of_pos (by linarith : 0 < y - 1)]
      linarith [hy.2]
    · exact ⟨y, ⟨le_of_not_gt hl, le_of_not_gt hr⟩, by simpa using hδ⟩

/-- A fixed choice of parameter window. -/
noncomputable def parameterWindow {S : Set ℝ} (hS : IsOpen S)
    (hI : Icc (-1 : ℝ) 1 ⊆ S) : ParameterWindow S :=
  Classical.choice (exists_parameterWindow hS hI)

namespace ParameterWindow

variable {S : Set ℝ} (w : ParameterWindow S)

/-- The inner radius is positive. -/
theorem inner_pos : 0 < w.inner := zero_lt_one.trans w.one_lt_inner
/-- The outer radius is positive. -/
private theorem outer_pos : 0 < w.outer := w.inner_pos.trans w.inner_lt_outer

/-- The bump equal to one on the inner window and zero beyond the outer radius. -/
noncomputable def bump : ContDiffBump (0 : ℝ) where
  rIn := w.inner
  rOut := w.outer
  rIn_pos := w.inner_pos
  rIn_lt_rOut := w.inner_lt_outer

/-- The parameter substitution `η ↦ bump(η) η`. -/
noncomputable def parameterMap (eta : ℝ) : ℝ := w.bump eta * eta

/-- The parameter substitution is smooth. -/
theorem parameterMap_contDiff : ContDiff ℝ ∞ w.parameterMap :=
  w.bump.contDiff.mul contDiff_id

/-- The bump equals one on the inner window. -/
private theorem bump_one {eta : ℝ} (heta : |eta| ≤ w.inner) : w.bump eta = 1 := by
  apply w.bump.one_of_mem_closedBall
  simpa only [mem_closedBall, dist_zero_right, Real.norm_eq_abs, bump] using heta

/-- The bump vanishes beyond the outer radius. -/
private theorem bump_zero {eta : ℝ} (heta : w.outer ≤ |eta|) : w.bump eta = 0 := by
  apply w.bump.zero_of_le_dist
  simpa only [dist_zero_right, Real.norm_eq_abs, bump] using heta

/-- The parameter substitution is the identity on the inner window. -/
theorem parameterMap_eq {eta : ℝ} (heta : |eta| ≤ w.inner) :
    w.parameterMap eta = eta := by
  simp only [parameterMap, w.bump_one heta, one_mul]

/-- The parameter substitution takes values in `S`. -/
theorem parameterMap_mem (eta : ℝ) : w.parameterMap eta ∈ S := by
  apply w.outer_subset
  apply abs_lt.mp
  by_cases heta : |eta| < w.outer
  · calc
      |w.parameterMap eta| = w.bump eta * |eta| := by
        rw [parameterMap, abs_mul, abs_of_nonneg w.bump.nonneg]
      _ ≤ |eta| := mul_le_of_le_one_left (abs_nonneg eta) w.bump.le_one
      _ < w.outer := heta
  · simp only [parameterMap, w.bump_zero (le_of_not_gt heta), zero_mul, abs_zero]
    exact w.outer_pos

/-- The inner window lies inside `S`. -/
theorem target_subset : Ioo (-w.inner) w.inner ⊆ S := by
  intro eta heta
  apply w.outer_subset
  constructor <;> linarith [heta.1, heta.2, w.inner_lt_outer]

/-- The interval `[-1, 1]` lies inside the open inner window. -/
theorem unit_subset : Icc (-1 : ℝ) 1 ⊆ Ioo (-w.inner) w.inner := by
  intro eta heta
  constructor <;> linarith [heta.1, heta.2, w.one_lt_inner]

end ParameterWindow

/-- The profile composed with the parameter substitution. It agrees with the profile on the inner
window and is defined for every parameter. -/
noncomputable def regularize {S : Set ℝ} (w : ParameterWindow S)
    (F : Plane → E) (p : Plane) : E := F (p.1, w.parameterMap p.2)

omit [CompleteSpace E] in
/-- The regularized profile is globally smooth. -/
private theorem regularize_contDiff {S : Set ℝ} (w : ParameterWindow S) {F : Plane → E}
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ S)) : ContDiff ℝ ∞ (regularize w F) :=
  hF.comp_contDiff (contDiff_fst.prodMk (w.parameterMap_contDiff.comp contDiff_snd))
    (fun p ↦ ⟨mem_univ _, w.parameterMap_mem p.2⟩)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
/-- The regularized profile is even in the radius. -/
private theorem regularize_even {S : Set ℝ} (w : ParameterWindow S) {F : Plane → E}
    (he : ∀ eta ∈ S, ∀ r, F (-r, eta) = F (r, eta)) (eta r : ℝ) :
    regularize w F (-r, eta) = regularize w F (r, eta) :=
  he _ (w.parameterMap_mem eta) r

/-- The squared-radius descent `(X, η) ↦ F(√(2X), η)`. -/
noncomputable def descent (F : Plane → E) (p : Plane) : E :=
  F (Real.sqrt (2 * p.1), p.2)

/-- The factor `2` is the physical convention `X = R^2 / 2`. -/
private theorem descent_contDiffOn {F : Plane → E} (hF : ContDiff ℝ ∞ F)
    (he : ∀ eta r, F (-r, eta) = F (r, eta)) :
    ContDiffOn ℝ ∞ (descent F) (Ici 0 ×ˢ (univ : Set ℝ)) := by
  exact (ParametricEvenDescent.contDiffOn_descend
    (hF.comp (contDiff_snd.prodMk contDiff_fst)) he).comp
    (contDiff_snd.prodMk (contDiff_const.mul contDiff_fst)).contDiffOn
    fun p hp ↦ ⟨mem_univ _, mem_Ici.mpr (mul_nonneg zero_le_two hp.1)⟩

/-- The half-plane function as a function on spacetime past `t = 0`, through the time reflection
`X = -t` and the first spatial coordinate `η = x₁`. -/
noncomputable def halfPlaneLift (g : Plane → E) (z : ProblemStatement.SpaceTime) : E :=
  g (-z.1, z.2 0)

omit [CompleteSpace E] in
/-- The lift is smooth on the closed past half-space. -/
theorem halfPlaneLift_contDiffOn {g : Plane → E}
    (hg : ContDiffOn ℝ ∞ g (Ici 0 ×ˢ (univ : Set ℝ))) :
    ContDiffOn ℝ ∞ (halfPlaneLift g) (SpacetimeGluing.past 0) := by
  have hm : ContDiff ℝ ∞ (fun z : ProblemStatement.SpaceTime ↦ (-z.1, z.2 0)) :=
    contDiff_fst.neg.prodMk
      ((EuclideanSpace.proj (0 : Fin 3) : ℝ^3 →L[ℝ] ℝ).contDiff.comp
        contDiff_snd)
  exact hg.comp hm.contDiffOn fun z hz ↦ ⟨mem_Ici.mpr (neg_nonneg.mpr hz.1), mem_univ _⟩

/-- The global smooth extension of a function smooth on the closed half-plane `X ≥ 0`. -/
noncomputable def halfPlaneExtension (g : Plane → E)
    (hg : ContDiffOn ℝ ∞ g (Ici 0 ×ˢ (univ : Set ℝ))) (p : Plane) : E :=
  SpacetimeGluing.smoothExtension 0 (halfPlaneLift g) (halfPlaneLift_contDiffOn hg)
    (-p.1, p.2 • ProblemStatement.coordinateVector 0)

/-- The half-plane extension is globally smooth. -/
theorem halfPlaneExtension_contDiff {g : Plane → E}
    (hg : ContDiffOn ℝ ∞ g (Ici 0 ×ˢ (univ : Set ℝ))) :
    ContDiff ℝ ∞ (halfPlaneExtension g hg) :=
  (SpacetimeGluing.smoothExtension_contDiff (halfPlaneLift_contDiffOn hg)).comp
    (contDiff_fst.neg.prodMk (contDiff_snd.smul contDiff_const))

omit [CompleteSpace E] in
/-- The half-plane extension agrees with the function on `X ≥ 0`. -/
theorem halfPlaneExtension_eq {g : Plane → E}
    (hg : ContDiffOn ℝ ∞ g (Ici 0 ×ˢ (univ : Set ℝ))) {p : Plane} (hp : 0 ≤ p.1) :
    halfPlaneExtension g hg p = g p := by
  have hmem : (-p.1, p.2 • ProblemStatement.coordinateVector 0) ∈
      SpacetimeGluing.past 0 := ⟨neg_nonpos.mpr hp, mem_univ _⟩
  unfold halfPlaneExtension
  rw [SpacetimeGluing.smoothExtension_eqOn_past (halfPlaneLift_contDiffOn hg) hmem]
  simp [halfPlaneLift, ProblemStatement.coordinateVector]

/-- The global smooth extension.  The outer parameter cutoff and the
negative radial support bound are independent of the input profile. -/
noncomputable def extension {S : Set ℝ} (w : ParameterWindow S) (F : Plane → E)
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ S))
    (he : ∀ eta ∈ S, ∀ r, F (-r, eta) = F (r, eta)) (p : Plane) : E :=
  w.bump p.2 • halfPlaneExtension (descent (regularize w F))
    (descent_contDiffOn (regularize_contDiff w hF) (regularize_even w he)) p

section

variable {S : Set ℝ} (w : ParameterWindow S) {F : Plane → E}
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ S))
    (he : ∀ eta ∈ S, ∀ r, F (-r, eta) = F (r, eta))

/-- The radial extension is globally smooth. -/
theorem extension_contDiff : ContDiff ℝ ∞ (extension w F hF he) :=
  (w.bump.contDiff.comp contDiff_snd).smul (halfPlaneExtension_contDiff _)

/-- The radial extension equals `F(√(2X), η)` for `X ≥ 0` on the inner window. -/
theorem extension_eq {p : Plane} (hX : 0 ≤ p.1) (heta : |p.2| ≤ w.inner) :
    extension w F hF he p = F (Real.sqrt (2 * p.1), p.2) := by
  rw [extension, halfPlaneExtension_eq _ hX, w.bump_one heta, one_smul]
  simp only [descent, regularize, w.parameterMap_eq heta]

/-- The radial extension vanishes beyond the outer parameter radius. -/
theorem extension_zero_parameter {p : Plane} (heta : w.outer ≤ |p.2|) :
    extension w F hF he p = 0 := by
  rw [extension, w.bump_zero heta, zero_smul]

/-- On the inner window the extension recovers `F` along the signed radius `X = r² / 2`,
including the axis `r = 0`. -/
theorem extension_pullback (r : ℝ) {eta : ℝ} (heta : |eta| ≤ w.inner) :
    extension w F hF he (r ^ 2 / 2, eta) = F (r, eta) := by
  rw [extension_eq w hF he (by positivity) heta,
    show 2 * (r ^ 2 / 2) = r ^ 2 by ring, Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 r with hr | hr
  · rw [abs_of_nonneg hr]
  · rw [abs_of_neg hr]
    exact he eta (w.outer_subset (abs_lt.mp (heta.trans_lt w.inner_lt_outer))) r

/-- Exterior support is inherited globally in the parameter, not only on
the interval where exact agreement with the input is required. -/
theorem extension_zero_exterior {B : ℝ} (hB : 0 ≤ B)
    (hzero : ∀ eta ∈ S, ∀ r, B ≤ r → F (r, eta) = 0)
    {p : Plane} (hX : B ^ 2 / 2 ≤ p.1) : extension w F hF he p = 0 := by
  have hX0 : 0 ≤ p.1 := by nlinarith [sq_nonneg B]
  have hsqrt : B ≤ Real.sqrt (2 * p.1) := (Real.le_sqrt hB (by positivity)).mpr (by linarith)
  rw [extension, halfPlaneExtension_eq _ hX0]
  change w.bump p.2 • F (Real.sqrt (2 * p.1), w.parameterMap p.2) = 0
  rw [hzero _ (w.parameterMap_mem p.2) _ hsqrt, smul_zero]

end

end NavierStokes.ParametricRadialExtension
