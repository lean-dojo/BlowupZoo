/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.TangentCone.Prod
public import NavierStokes.Analysis.Calculus.EvenSmoothDescent
import NavierStokes.Analysis.Parametric.Rephase
public import Core.Geometry.EuclideanNotation

/-!
# Joint smoothness of even descent

The proof of Lemma 5.1 in the paper ends by passing from an even smooth function of `ξ` to a smooth
function of `X = ξ²` on the half-line, with a parameter carried along. In the parametric version, if
`F(p, r)` is smooth and even in `r`, then `descend F (p, X) = F(p, √X)` is jointly `C^∞` on the
closed half-plane `X ≥ 0`.

The first derivative of `descend F` is computed on the whole closed half-plane, including the axis,
as `descend` of an explicit derivative field that is again smooth and even. Induction on the order
then gives every finite `C^n`, so separate smoothness in each variable is never used. A cutoff
localization reduces functions that are smooth and even only near a segment of the axis to the
global statement, and substituting a square recovers the original field,
`descend F (p, r²) = F (p, r)`.

## Main definitions

* `EvenRadial`: evenness in the radial variable.
* `descend`: the descended function `(p, X) ↦ F (p, √X)`.
* `planeDerivative`: the explicit derivative field of `descend F`.
* `localized`: the cutoff localization near a segment of the axis.

## Main results

* `hasFDerivWithinAt_descend`: the derivative on the closed half-plane.
* `contDiffOn_descend`: joint smoothness on `X ≥ 0`.
* `contDiffOn_descend_local`: the local version on an open parameter set.
* `descend_square_local`: `descend F (p, r²) = F (p, r)`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 5.1, Step 3: an even smooth function of `ξ` is smooth in `X = ξ²`, here with a
  parameter.
-/

public section

noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ContDiff

namespace NavierStokes.ParametricEvenDescent

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- `F` is even in the radial coordinate for every fixed parameter. -/
noncomputable def EvenRadial (F : Plane → E) : Prop :=
  ∀ p, Function.Even (fun r ↦ F (p, r))

/-- The partial derivative in the parameter `p`. -/
noncomputable def parameterPartial (F : Plane → E) (q : Plane) : E :=
  deriv (fun p ↦ F (p, q.2)) q.1

/-- The partial derivative in the radial coordinate `r`. -/
noncomputable def radialPartial (F : Plane → E) (q : Plane) : E :=
  deriv (fun r ↦ F (q.1, r)) q.2

/-- The reduced radial derivative `∂_r F / (2r)`, extended across `r = 0`. -/
noncomputable def radialReduce (F : Plane → E) (q : Plane) : E :=
  EvenSmoothDescent.radialDerivative (fun r ↦ F (q.1, r)) q.2

/-- The function `(p, X) ↦ F(p, √X)`. -/
@[expose] noncomputable def descend (F : Plane → E) (q : Plane) : E :=
  F (q.1, Real.sqrt q.2)

/-- The candidate derivative of `descend F`, before descent: the parameter partial and the reduced
radial derivative. -/
noncomputable def planeDerivative (F : Plane → E) (q : Plane) : Plane →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (parameterPartial F q) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (radialReduce F q)

omit [CompleteSpace E] in
/-- For smooth `F` the parameter partial is the Fréchet derivative in the direction `(1, 0)`. -/
private theorem parameterPartial_eq_fderiv {F : Plane → E} (hF : ContDiff ℝ ∞ F) (q : Plane) :
    parameterPartial F q = fderiv ℝ F q (1, 0) :=
  (((contDiff_infty_iff_fderiv.mp hF).1 q).hasFDerivAt.comp_hasDerivAt q.1
    ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv

omit [CompleteSpace E] in
/-- For smooth `F` the radial partial is the Fréchet derivative in the direction `(0, 1)`. -/
private theorem radialPartial_eq_fderiv {F : Plane → E} (hF : ContDiff ℝ ∞ F) (q : Plane) :
    radialPartial F q = fderiv ℝ F q (0, 1) :=
  (((contDiff_infty_iff_fderiv.mp hF).1 q).hasFDerivAt.comp_hasDerivAt q.2
    ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv

omit [CompleteSpace E] in
/-- The Fréchet derivative of a smooth `F` splits into its two partial derivatives. -/
private theorem fderiv_decompose {F : Plane → E} (hF : ContDiff ℝ ∞ F) (q v : Plane) :
    fderiv ℝ F q v = v.1 • parameterPartial F q + v.2 • radialPartial F q := by
  rw [parameterPartial_eq_fderiv hF, radialPartial_eq_fderiv hF]
  have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]

omit [CompleteSpace E] in
/-- The parameter partial of a smooth function is smooth. -/
private theorem contDiff_parameterPartial {F : Plane → E} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (parameterPartial F) := by
  rw [funext (parameterPartial_eq_fderiv hF)]
  exact (contDiff_infty_iff_fderiv.mp hF).2.clm_apply contDiff_const

omit [CompleteSpace E] in
/-- The radial partial of a smooth function is smooth. -/
private theorem contDiff_radialPartial {F : Plane → E} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (radialPartial F) := by
  rw [funext (radialPartial_eq_fderiv hF)]
  exact (contDiff_infty_iff_fderiv.mp hF).2.clm_apply contDiff_const

omit [CompleteSpace E] in
/-- The reduced radial derivative of a smooth function is jointly smooth. -/
private theorem contDiff_radialReduce {F : Plane → E} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (radialReduce F) := by
  let K : Plane × ℝ → E := fun z ↦ radialPartial (radialPartial F) (z.1.1, z.2 * z.1.2)
  have hK : ContDiff ℝ ∞ K :=
    (contDiff_radialPartial (contDiff_radialPartial hF)).comp
      (contDiff_fst.fst.prodMk (contDiff_snd.mul contDiff_fst.snd))
  have hi := ParametricRephase.intervalIntegral_contDiffOn_of_joint K univ isOpen_univ
    hK.contDiffOn 0 1 zero_le_one
  have hEq : radialReduce F = fun q ↦ (1 / 2 : ℝ) • ∫ t in (0 : ℝ)..1, K (q, t) := by
    funext q
    simp only [radialReduce, EvenSmoothDescent.radialDerivative, EvenSmoothDescent.average,
      radialPartial, K, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_zero]
  rw [hEq]
  exact (contDiffOn_univ.mp hi).const_smul (1 / 2 : ℝ)

omit [CompleteSpace E] in
/-- Radial evenness passes to the parameter partial. -/
private theorem even_parameterPartial {F : Plane → E} (hEven : EvenRadial F) :
    EvenRadial (parameterPartial F) := fun p r ↦
  congrArg (fun f : ℝ → E ↦ deriv f p) (funext fun p ↦ hEven p r)

omit [CompleteSpace E] in
/-- Radial evenness passes to the reduced radial derivative. -/
private theorem even_radialReduce {F : Plane → E} (hEven : EvenRadial F) :
    EvenRadial (radialReduce F) := fun p r ↦
  EvenSmoothDescent.even_radialDerivative (hEven p) r

omit [CompleteSpace E] in
/-- The candidate derivative field is smooth. -/
private theorem contDiff_planeDerivative {F : Plane → E} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (planeDerivative F) :=
  (contDiff_const.smulRight (contDiff_parameterPartial hF)).add
    (contDiff_const.smulRight (contDiff_radialReduce hF))

omit [CompleteSpace E] in
/-- The candidate derivative field is even in the radial coordinate. -/
private theorem even_planeDerivative {F : Plane → E} (hEven : EvenRadial F) :
    EvenRadial (planeDerivative F) := by
  intro p r
  simp only [planeDerivative, even_parameterPartial hEven p r, even_radialReduce hEven p r]

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Descent preserves continuity. -/
private theorem continuous_descend {F : Plane → E} (hF : Continuous F) : Continuous (descend F) :=
  hF.comp (continuous_fst.prodMk (Real.continuous_sqrt.comp continuous_snd))

/-- For even smooth `F`, `∂_r F = 2r · radialReduce F`. -/
private theorem radialPartial_identity {F : Plane → E} (hF : ContDiff ℝ ∞ F)
    (hEven : EvenRadial F) (q : Plane) :
    radialPartial F q = (2 * q.2) • radialReduce F q :=
  (EvenSmoothDescent.radialDerivative_identity (hF.comp (contDiff_const.prodMk contDiff_id))
    (hEven q.1) q.2).symm

/-- Away from the axis, `descend F` has derivative `descend (planeDerivative F)`. -/
private theorem hasFDerivAt_descend_pos {F : Plane → E} (hF : ContDiff ℝ ∞ F)
    (hEven : EvenRadial F) {q : Plane} (hq : 0 < q.2) :
    HasFDerivAt (descend F) (descend (planeDerivative F) q) q := by
  have hs := (Real.hasDerivAt_sqrt hq.ne').comp_hasFDerivAt q
    (hasFDerivAt_snd : HasFDerivAt (fun z : Plane ↦ z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q)
  have hp := (hasFDerivAt_fst : HasFDerivAt (fun z : Plane ↦ z.1)
    (ContinuousLinearMap.fst ℝ ℝ ℝ) q).prodMk hs
  have h := ((contDiff_infty_iff_fderiv.mp hF).1 (q.1, Real.sqrt q.2)).hasFDerivAt.comp q hp
  have hL : descend (planeDerivative F) q =
      (fderiv ℝ F (q.1, Real.sqrt q.2)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((1 / (2 * Real.sqrt q.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
    apply ContinuousLinearMap.ext
    intro v
    change v.1 • parameterPartial F (q.1, Real.sqrt q.2) +
        v.2 • radialReduce F (q.1, Real.sqrt q.2) =
      fderiv ℝ F (q.1, Real.sqrt q.2) (v.1, (1 / (2 * Real.sqrt q.2)) * v.2)
    rw [fderiv_decompose hF, radialPartial_identity hF hEven, smul_smul]
    congr 1
    congr 1
    have hn : Real.sqrt q.2 ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
    field_simp
  rw [hL]
  exact h

/-- The full Fréchet derivative extends to the boundary of the half-plane. -/
private theorem hasFDerivWithinAt_descend {F : Plane → E} (hF : ContDiff ℝ ∞ F)
    (hEven : EvenRadial F) (q : Plane) :
    HasFDerivWithinAt (descend F) (descend (planeDerivative F) q)
      (univ ×ˢ Ici (0 : ℝ)) q := by
  let s : Set Plane := univ ×ˢ Ioi (0 : ℝ)
  have hd : DifferentiableOn ℝ (descend F) s :=
    fun z hz ↦ (hasFDerivAt_descend_pos hF hEven hz.2).differentiableAt.differentiableWithinAt
  have heq : fderiv ℝ (descend F) =ᶠ[𝓝[s] q] descend (planeDerivative F) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hasFDerivAt_descend_pos hF hEven hz.2).fderiv
  have ht : Tendsto (descend (planeDerivative F)) (𝓝[s] q)
      (𝓝 (descend (planeDerivative F) q)) :=
    ((continuous_descend (contDiff_planeDerivative hF).continuous).tendsto q).mono_left
      nhdsWithin_le_nhds
  have h := hasFDerivWithinAt_closure_of_tendsto_fderiv hd
    (convex_univ.prod (convex_Ioi 0)) (isOpen_univ.prod isOpen_Ioi)
    (fun _ _ ↦ (continuous_descend hF.continuous).continuousAt.continuousWithinAt)
    (ht.congr' heq.symm)
  simpa only [s, closure_prod_eq, closure_univ, closure_Ioi] using h

/-- Every finite order of smoothness of `descend F` on the closed half-plane, by induction on the
order with the codomain generalized. -/
private theorem contDiffOn_descend_nat (n : ℕ) :
    ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (F : Plane → V), ContDiff ℝ ∞ F → EvenRadial F →
        ContDiffOn ℝ n (descend F) (univ ×ˢ Ici (0 : ℝ)) := by
  induction n with
  | zero =>
    intro V _ _ _ F hF _
    exact contDiffOn_zero.mpr (continuous_descend hF.continuous).continuousOn
  | succ n ih =>
    intro V _ _ _ F hF hEven
    have hJ := ih (Plane →L[ℝ] V) (planeDerivative F)
      (contDiff_planeDerivative hF) (even_planeDerivative hEven)
    have hu : UniqueDiffOn ℝ (univ ×ˢ Ici (0 : ℝ) : Set Plane) :=
      uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)
    have hd := hasFDerivWithinAt_descend hF hEven
    have hfderiv : ContDiffOn ℝ n
        (fderivWithin ℝ (descend F) (univ ×ˢ Ici (0 : ℝ)))
        (univ ×ˢ Ici (0 : ℝ)) :=
      hJ.congr fun q hq ↦ (hd q).fderivWithin (hu q hq)
    simpa only [Nat.cast_add, Nat.cast_one] using
      (contDiffOn_succ_of_fderivWithin
        (fun q _ ↦ (hd q).differentiableWithinAt) (by simp) hfderiv)

/-- Joint smoothness in the auxiliary parameter and the squared radial variable. -/
theorem contDiffOn_descend {F : Plane → E} (hF : ContDiff ℝ ∞ F)
    (hEven : EvenRadial F) :
    ContDiffOn ℝ ∞ (descend F) (univ ×ˢ Ici (0 : ℝ)) :=
  contDiffOn_infty.mpr fun n ↦ contDiffOn_descend_nat n E F hF hEven

/-- The localization of `F` by even cutoffs of widths `A` in `p - a` and `R` in `r`. -/
noncomputable def localized (a A R : ℝ) (F : Plane → E) (q : Plane) : E :=
  (EvenSmoothDescent.evenCutoff A (q.1 - a) *
    EvenSmoothDescent.evenCutoff R q.2) • F q

/-- The even cutoff of width `R` vanishes near any point with `|x| ≥ R`. -/
private theorem cutoff_eventually_zero {R x : ℝ} (hR : 0 < R) (hx : R ≤ |x|) :
    EvenSmoothDescent.evenCutoff R =ᶠ[𝓝 x] (fun _ ↦ 0) := by
  filter_upwards [EvenSmoothDescent.localized_eventually_zero hR hx (fun _ ↦ (1 : ℝ))]
    with y hy
  change EvenSmoothDescent.evenCutoff R y * 1 = 0 at hy
  simpa only [mul_one] using hy

omit [CompleteSpace E] in
/-- The localization vanishes near points with `|p - a| ≥ A`. -/
private theorem localized_eventually_zero_parameter {a A R : ℝ} (hA : 0 < A)
    {q : Plane} (hq : A ≤ |q.1 - a|) (F : Plane → E) :
    localized a A R F =ᶠ[𝓝 q] (fun _ ↦ 0) := by
  have h := (cutoff_eventually_zero hA hq).comp_tendsto
    ((continuous_fst.fun_sub continuous_const).tendsto q)
  filter_upwards [h] with z hz
  change EvenSmoothDescent.evenCutoff A (z.1 - a) = 0 at hz
  simp only [localized, hz, zero_mul, zero_smul]

omit [CompleteSpace E] in
/-- The localization vanishes near points with `|r| ≥ R`. -/
private theorem localized_eventually_zero_radial {a A R : ℝ} (hR : 0 < R)
    {q : Plane} (hq : R ≤ |q.2|) (F : Plane → E) :
    localized a A R F =ᶠ[𝓝 q] (fun _ ↦ 0) := by
  have h := (cutoff_eventually_zero hR hq).comp_tendsto (continuous_snd.tendsto q)
  filter_upwards [h] with z hz
  change EvenSmoothDescent.evenCutoff R z.2 = 0 at hz
  simp only [localized, hz, mul_zero, zero_smul]

omit [CompleteSpace E] in
/-- The localization of a function smooth on the box is smooth on the whole plane. -/
private theorem contDiff_localized {a A R : ℝ} (hA : 0 < A) (hR : 0 < R) {F : Plane → E}
    (hF : ContDiffOn ℝ ∞ F (Ioo (a - A) (a + A) ×ˢ Ioo (-R) R)) :
    ContDiff ℝ ∞ (localized a A R F) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hp : |q.1 - a| < A
  · by_cases hr : |q.2| < R
    · have hmem : q ∈ Ioo (a - A) (a + A) ×ˢ Ioo (-R) R := ⟨⟨by linarith [(abs_lt.mp hp).1],
        by linarith [(abs_lt.mp hp).2]⟩, abs_lt.mp hr⟩
      exact (((EvenSmoothDescent.contDiff_evenCutoff A).comp
          (contDiff_fst.sub contDiff_const)).mul
        ((EvenSmoothDescent.contDiff_evenCutoff R).comp contDiff_snd)).contDiffAt.smul
          (hF.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hmem))
    · exact contDiffAt_const.congr_of_eventuallyEq
        (localized_eventually_zero_radial hR (le_of_not_gt hr) F)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (localized_eventually_zero_parameter hA (le_of_not_gt hp) F)

omit [CompleteSpace E] in
/-- The localization of a function even on the box is even everywhere. -/
private theorem even_localized {a A R : ℝ} (hA : 0 < A) (hR : 0 < R) {F : Plane → E}
    (he : ∀ p ∈ Ioo (a - A) (a + A), ∀ r ∈ Ioo (-R) R, F (p, -r) = F (p, r)) :
    EvenRadial (localized a A R F) := by
  intro p r
  change localized a A R F (p, -r) = localized a A R F (p, r)
  by_cases hp : |p - a| < A
  · by_cases hr : |r| < R
    · have hpmem : p ∈ Ioo (a - A) (a + A) :=
        ⟨by linarith [(abs_lt.mp hp).1], by linarith [(abs_lt.mp hp).2]⟩
      change (EvenSmoothDescent.evenCutoff A (p - a) *
          EvenSmoothDescent.evenCutoff R (-r)) • F (p, -r) = _
      rw [EvenSmoothDescent.even_evenCutoff R r, he p hpmem r (abs_lt.mp hr)]
      rfl
    · have hr' : R ≤ |r| := le_of_not_gt hr
      have hnr : R ≤ |-r| := by simpa only [abs_neg] using hr'
      rw [(localized_eventually_zero_radial hR (q := (p, -r)) hnr F).eq_of_nhds,
        (localized_eventually_zero_radial hR (q := (p, r)) hr' F).eq_of_nhds]
  · have hp' : A ≤ |p - a| := le_of_not_gt hp
    rw [(localized_eventually_zero_parameter hA (q := (p, -r)) hp' F).eq_of_nhds,
      (localized_eventually_zero_parameter hA (q := (p, r)) hp' F).eq_of_nhds]

omit [CompleteSpace E] in
/-- The localization agrees with `F` near the axis point `(a, 0)`. -/
private theorem localized_eventuallyEq (a A R : ℝ) (F : Plane → E) :
    localized a A R F =ᶠ[𝓝 (a, 0)] F := by
  have hp : (fun q : Plane ↦ EvenSmoothDescent.evenCutoff A (q.1 - a))
      =ᶠ[𝓝 (a, 0)] (fun _ ↦ 1) :=
    (EvenSmoothDescent.evenCutoff_eventually_one A).comp_tendsto
      (by simpa only [sub_self] using
        ((continuous_fst.fun_sub (continuous_const : Continuous (fun _ : Plane ↦ a))).tendsto
          (a, (0 : ℝ))))
  have hr : (fun q : Plane ↦ EvenSmoothDescent.evenCutoff R q.2)
      =ᶠ[𝓝 (a, 0)] (fun _ ↦ 1) :=
    (EvenSmoothDescent.evenCutoff_eventually_one R).comp_tendsto
      (continuous_snd.tendsto (a, (0 : ℝ)))
  filter_upwards [hp, hr] with q hq1 hq2
  simp only [localized, hq1, hq2, one_mul, one_smul]

omit [CompleteSpace E] in
/-- The descent of the localization agrees with the descent of `F` near `(a, 0)`. -/
private theorem descend_localized_eventuallyEq (a A R : ℝ) (F : Plane → E) :
    descend (localized a A R F) =ᶠ[𝓝 (a, 0)] descend F :=
  (localized_eventuallyEq a A R F).comp_tendsto (by
    simpa only [Function.comp_apply, Real.sqrt_zero] using
      (continuous_fst.prodMk (Real.continuous_sqrt.comp continuous_snd)).tendsto
        (a, (0 : ℝ)))

/-- Joint smoothness at the axis uses only a smooth, radially even germ. -/
private theorem contDiffWithinAt_descend_axis_local {a A R : ℝ} (hA : 0 < A) (hR : 0 < R)
    {F : Plane → E}
    (hF : ContDiffOn ℝ ∞ F (Ioo (a - A) (a + A) ×ˢ Ioo (-R) R))
    (he : ∀ p ∈ Ioo (a - A) (a + A), ∀ r ∈ Ioo (-R) R, F (p, -r) = F (p, r)) :
    ContDiffWithinAt ℝ ∞ (descend F) (univ ×ˢ Ici (0 : ℝ)) (a, 0) := by
  have hg := contDiffOn_descend (contDiff_localized hA hR hF) (even_localized hA hR he)
  have hEq := descend_localized_eventuallyEq a A R F
  exact (hg (a, 0) (by simp)).congr_of_eventuallyEq
    (hEq.symm.filter_mono nhdsWithin_le_nhds) hEq.eq_of_nhds.symm

/-- Local joint smoothness on an open parameter set and a closed radial half-interval. -/
theorem contDiffOn_descend_local {U : Set ℝ} (hU : IsOpen U) {R : ℝ} (hR : 0 < R)
    {F : Plane → E} (hF : ContDiffOn ℝ ∞ F (U ×ˢ Ioo (-R) R))
    (he : ∀ p ∈ U, ∀ r ∈ Ioo (-R) R, F (p, -r) = F (p, r)) :
    ContDiffOn ℝ ∞ (descend F) (U ×ˢ Ico 0 (R ^ 2)) := by
  intro q hq
  rcases q with ⟨p, X⟩
  by_cases hz : X = 0
  · subst X
    rcases Metric.mem_nhds_iff.mp (hU.mem_nhds hq.1) with ⟨A, hA, hsub⟩
    have hs : Ioo (p - A) (p + A) ⊆ U := by
      simpa only [Real.ball_eq_Ioo] using hsub
    exact (contDiffWithinAt_descend_axis_local hA hR (hF.mono (prod_mono hs subset_rfl))
      fun a ha r hr ↦ he a (hs ha) r hr).mono
      (Set.prod_mono (subset_univ _) Ico_subset_Ici_self)
  · have hsqrt : Real.sqrt X ∈ Ioo (-R) R := ⟨by linarith [Real.sqrt_nonneg X],
      by nlinarith [Real.sq_sqrt hq.2.1, Real.sqrt_nonneg X, hq.2.2]⟩
    have hmem : (p, Real.sqrt X) ∈ U ×ˢ Ioo (-R) R := ⟨hq.1, hsqrt⟩
    exact ((hF.contDiffAt ((hU.prod isOpen_Ioo).mem_nhds hmem)).comp (p, X)
      (contDiffAt_fst.prodMk ((Real.contDiffAt_sqrt hz).comp (p, X)
        contDiffAt_snd))).contDiffWithinAt

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
/-- Exact recovery of the original radial field after substituting a square. -/
theorem descend_square_local {U : Set ℝ} {R : ℝ} {F : Plane → E}
    (he : ∀ p ∈ U, ∀ r ∈ Ioo (-R) R, F (p, -r) = F (p, r))
    {p r : ℝ} (hp : p ∈ U) (hr : r ∈ Ioo (-R) R) :
    descend F (p, r ^ 2) = F (p, r) :=
  EvenSmoothDescent.descent_square_local (f := fun r ↦ F (p, r)) (he p hp) hr

end NavierStokes.ParametricEvenDescent
