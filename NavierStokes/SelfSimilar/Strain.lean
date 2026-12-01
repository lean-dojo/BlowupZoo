/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.SelfSimilar.NotSelfSimilar
import NavierStokes.SelfSimilar.OffCritical
import NavierStokes.SelfSimilar.OriginGradient
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Tactic.Module
import Questions.NavierStokes

/-!
# Linear strain fields: instances of the self-similar statements

## Motivation

Do the general statements of this folder have instances? Three questions are asked: can the
two premises of the exponent theorem `exponents_of_axisStrain` hold together, does the momentum
equation of Leray's profile system have a nonzero solution, and can the hypothesis at infinity
be dropped in `profile_eq_zero`? The statements that these instances serve answer a part of
question `zoom` (Hou's fifth question; thought experiment `zoom` of the site): is the blowup
self-similar near the singular point, and in which sense?

## The idea

The answers are yes, yes and no, and linear and affine fields give them. A linear profile
gives the same field for all pairs of exponents with the same sum. For a symmetric linear
profile the time derivative and the advection term are gradients and the viscous term
vanishes, so a pressure cancels them when the exponents add to one.

In formulas, for a continuous linear map `A` and `t < 1`,

`field α β A (t, x) = (1 - t)^(-(α + β)) • A x`:

only the sum of the two exponents enters, and `field (1/2) (1/2) A` is the field
`A x / (1 - t)`.

*Leray's momentum equation.* Let `A` be symmetric. The profile `U y = A y` has `ΔU = 0` and
`DU(y) y = A y`, so its drift defect at the exponents `1/2`, `1/2` is `A y`, for every
viscosity. The advection term is `DU(y) (U y) = A (A y)`, which is the gradient of
`⟪A y, A y⟫ / 2`, and `A y` is the gradient of `⟪y, A y⟫ / 2`. So with the pressure profile
`P y = -⟪A y, A y⟫ / 2 - ⟪y, A y⟫ / 2` the Euler defect is `-A y` and the sum of the two
defects vanishes at every point: the pair `field (1/2) (1/2) A`, `field 1 (1/2) P` has zero
Navier–Stokes residual at every viscosity. The profile is linear: for `A ≠ 0` it is unbounded
and does not tend to zero at infinity.

*The exponent theorem.* For `t < 1` close to `1` the strain of the flow of the construction
at its singular point is `(1 - t)⁻¹ diag (-2, -2, 4)`, and its velocity there is
`j (1 - t)^(-(1/2 + h)) e_z`, with the exponent `h` and the amplitude `j` of the construction
(at viscosity one; the amplitude is `√ν j` at a viscosity `ν`). For all real `h`, `j` and
`t < 1` the field `j (1 - t)^(-(1/2 + h)) e_z + (1 - t)⁻¹ diag (-2, -2, 4) x` has a value and
a strain of this form at the origin, and it is `field (1/2 + h) (1/2 - h)` of the affine profile
`y ↦ j e_z + diag (-2, -2, 4) y`, because the exponents `1/2 + h` and `1/2 - h` add to one.

*The same field solves the equations.* For a self-similar pair with `α + β = 1` the time
derivative and the advection term carry the same power `(1 - t)^(-(α + 1))`, and the viscous
term vanishes for an affine profile. A constant `v` added to the profile `A y` adds the
constant vector `α • v + A v` to the first two terms, and this vector is the gradient of
`⟪α • v + A v, y⟫`. So for every symmetric `A`, every vector `v` and all exponents with
`α + β = 1` the affine profile `y ↦ v + A y` gives an exact solution of the momentum equation,
which is divergence free when `A` has trace zero. The field
`j (1 - t)^(-(1/2 + h)) e_z + (1 - t)⁻¹ diag (-2, -2, 4) x` is one; it is divergence free, and
its exponents are not Leray's when `h ≠ 0`.

## Main results

A cylinder is a set `T < t < 1`, `‖x‖ < ρ` with `T < 1` and `ρ > 0`.

* **definition** `NavierStokes.SelfSimilar.strainPressure`: the pressure profile
  `P y = -⟪A y, A y⟫ / 2 - ⟪y, A y⟫ / 2` of the linear velocity profile `y ↦ A y`.
* **definition** `NavierStokes.SelfSimilar.affinePressure`: the pressure profile
  `strainPressure A y - ⟪α • v + A v, y⟫` of the affine velocity profile `y ↦ v + A y` at the
  speed exponent `α`.
* **definition** `NavierStokes.SelfSimilar.strain`: the map `w ↦ (-2 w₀, -2 w₁, 4 w₂)` of
  `ℝ³`.
* **definition** `NavierStokes.SelfSimilar.strainField`: for real `h`, `j`, the field
  `field (1/2 + h) (1/2 - h) (y ↦ j e_z + strain y)`, with the values
  `j (1 - t)^(-(1/2 + h)) e_z + (1 - t)⁻¹ strain x`.
* **family** `NavierStokes.SelfSimilar.leray_strain`: for every symmetric continuous linear map
  `A` of a finite-dimensional real inner product space and every real `ν`,
  `driftDefect ν (1/2) (1/2) A y + eulerDefect A P y = 0` with `P = strainPressure A`.
* **family** `NavierStokes.SelfSimilar.residual_strain`: for every symmetric continuous linear map
  `A` of `ℝ³`, every real `ν`, every `t < 1` and every `x`, the pair `field (1/2) (1/2) A`,
  `field 1 (1/2) (strainPressure A)` has zero Navier–Stokes residual. The velocity is
  `A x / (1 - t)`. Its profile is unbounded when `A ≠ 0`, and it is divergence free only when
  `A` has trace zero.
* **family** `NavierStokes.SelfSimilar.residual_affine`: for every symmetric continuous linear map
  `A` of `ℝ³`, every vector `v`, every real `ν`, all real `α`, `β` with `α + β = 1`, every
  `t < 1` and every `x`, the pair `field α β (y ↦ v + A y)`,
  `field (2 * α) β (affinePressure α A v)` has zero Navier–Stokes residual.
* **family** `NavierStokes.SelfSimilar.axisStrain_strainField`: for each `0 < h ≤ 1/1000`
  and `j > 0` the field `strainField h j` has `NavierStokesR3.AxisStrain`. With
  `strainField_selfSimilarOn` the premises of `exponents_of_axisStrain` hold together.
* **family** `NavierStokes.SelfSimilar.strainField_selfSimilarOn`: for all real `h`, `j` the
  field `strainField h j` is self-similar on every set with the exponents `1/2 + h`,
  `1/2 - h`.
* **family** `NavierStokes.SelfSimilar.strainField_exponents`: for `0 < h ≤ 1/1000` and
  `j > 0`, every self-similar form of `strainField h j` on a cylinder has the exponents
  `1/2 + h`, `1/2 - h`.
* **family** `NavierStokes.SelfSimilar.strainField_not_selfSimilarOn_leray`: for
  `0 < h ≤ 1/1000` and `j > 0`, the field `strainField h j` has no form with Leray's exponents
  on a cylinder.
* **one example** `NavierStokes.SelfSimilar.residual_field_strain`: the field
  `field (1/2) (1/2) strain`, that is `strain x / (1 - t)`, has zero Navier–Stokes residual
  with the pressure `field 1 (1/2) (strainPressure strain)`, at every viscosity. It is
  divergence free (`spatialDivergence_field_strain`).
* **family** `NavierStokes.SelfSimilar.residual_strainField`: for all real `ν`, `h`, `j`, every
  `t < 1` and every `x`, the field `strainField h j` has zero Navier–Stokes residual with the
  pressure `field (2 * (1/2 + h)) (1/2 - h) (affinePressure (1/2 + h) strain (j • e_z))`. It is
  divergence free (`spatialDivergence_strainField`). Its profile is affine and unbounded.
* **family** `NavierStokes.SelfSimilar.zoomSolution_strainField`: for all real `ν`, `h`, `j`
  the profiles of `residual_strainField` are an instance of `ZoomSolution` of
  `NavierStokes/SelfSimilar/OffCritical.lean`, and the velocity profile is not the zero map
  (`strainProfile_ne_zero`).
* **family** `NavierStokes.SelfSimilar.gradient_eq_strain_add_rotation`: for every flow with
  `NavierStokesR3.CoreIsBase ν`, `ν > 0`, there is `T < 1` such that for `T < t < 1` the
  gradient of the flow at the origin is `(1 - t)⁻¹ strain` plus `ω₀ (1 - t)^(-(1 + h))` times
  the quarter turn `w ↦ (-w₁, w₀, 0)` of the horizontal plane, which is antisymmetric.

## Relations

* Supporting lemmas on linear and affine profiles, for all continuous linear maps between
  real normed spaces: `field_linear` (the formula above), `field_strain` (its case
  `α = β = 1/2`), `field_affine` (the formula
  `field α β (y ↦ v + A y) (t, x) = (1 - t)^(-α) • v + (1 - t)^(-(α + β)) • A x`),
  `hasFDerivAt_field_affine` and `hasFDerivAt_field_linear` (the derivative in space
  `(1 - t)^(-(α + β)) • A` of these fields), `exists_lt_norm_add_linear` and
  `not_tendsto_add_linear` (for `A ≠ 0` the profile `y ↦ v + A y` is unbounded and does not
  tend to zero at infinity).
* Supporting lemmas on the defects: `laplacian_eq_zero_of_fderiv_eq`, `laplacian_linear` and
  `driftDefect_linear` (on a finite-dimensional real inner product space a map whose
  derivative is the same linear map at every point has Laplacian zero, and the drift defect
  of `A` is `(α + β) • A y` for every viscosity), `hasGradientAt_strainPressure` and
  `eulerDefect_strain` (for a symmetric `A` on a real Hilbert space the gradient of
  `strainPressure A` is `-A (A y) - A y` and the Euler defect is `-A y`),
  `hasGradientAt_affinePressure` and `affinePressure_zero`, `spatialDivergence_field_affine`
  and `spatialDivergence_field_linear` (the divergence of `field α β (y ↦ v + A y)` and of
  `field α β A` is `(1 - t)^(-(α + β))` times the trace of `A`).
* Supporting lemmas on the two examples: `strain_apply`, `strain_isSymmetric`,
  `two_mul_norm_le_norm_strain`, `strain_axis`, `strain_trace` and `strain_ne_zero` (the map
  `strain` is symmetric, `2 ‖w‖ ≤ ‖strain w‖`, `strain e_z = 4 e_z`, its trace is zero, and it
  is not the zero map), `strainField_apply`, `hasFDerivAt_strainField` and
  `spatialDerivative_strainField` (the values of `strainField h j` and its derivative in space
  `(1 - t)⁻¹ strain`), `pack_eq_strain_add_rotation` and `inner_quarter_turn` (for all vectors
  of `ℝ³`).

* `axisStrain_strainField` and `strainField_selfSimilarOn` are an instance of the two premises
  of `exponents_of_axisStrain` (`NavierStokes/SelfSimilar/NotSelfSimilar.lean`);
  `strainField_exponents` is that theorem applied to the instance. The exponent `h` that the
  theorem gives is the `h` of the field.
* `leray_strain` is an instance of the right side of `residual_leray_eq_zero_iff`
  (`NavierStokes/SelfSimilar/Residual.lean`); `residual_strain` is `residual_leray` and
  `leray_strain`; `residual_field_strain` is `residual_strain` and `strain_isSymmetric`.
* `residual_affine` is `residual_field` for a profile with `ΔU = 0`. `residual_strain` is also
  its case `v = 0`, `α = β = 1/2` (`affinePressure_zero` and the `example` after
  `residual_affine`); `residual_strainField` is its case `A = strain`, `v = j • e_z`,
  `α = 1/2 + h`, `β = 1/2 - h`.
* `gradient_eq_strain_add_rotation` is `gradient_of_coreIsBase` of
  `NavierStokes/SelfSimilar/OriginGradient.lean` and `pack_eq_strain_add_rotation`. With
  `strain_isSymmetric` and `inner_quarter_turn` it says that `(1 - t)^(-1) diag (-2, -2, 4)` is
  the symmetric part of that gradient. `two_mul_norm_le_norm_strain` is the lower bound of
  `OriginStrain.base_strain`, here for the strain without the rotation.
* `zoomSolution_strainField` is `residual_strainField` and `zoomSolution_of_forall` of
  `NavierStokes/SelfSimilar/OffCritical.lean`: a nonzero instance of `ZoomSolution`, with
  exponents that are not Leray's for `h ≠ 0`. For `ν > 0`, `h ≠ 0` and `h > -1/2` it has every
  premise of `profile_eq_zero` except that the profile tends to zero at infinity, which fails
  (`not_tendsto_add_linear`, `strain_ne_zero`), and the conclusion fails too
  (`strainProfile_ne_zero`). So that hypothesis cannot be dropped from that theorem as a whole
  (in its case `α = β` it is not used). For `β ≠ 1/2`,
  `residual_affine` gives profiles for which the right side of
  `residual_eq_zero_iff_of_add_eq_one` holds.
* `SelfSimilarOn` is `Set.EqOn`, so `strainField_selfSimilarOn` is `Set.eqOn_refl`.
* Related reference, not re-read for this file: T.-P. Tsai, *On Leray's self-similar solutions
  of the Navier–Stokes equations satisfying local energy estimates*, Arch. Rational Mech.
  Anal. 143 (1998), 29–51, Remark 5.4. For `A` symmetric of trace zero the profile `A y` is
  the gradient of the harmonic polynomial `⟪y, A y⟫ / 2`.

## What stays open

* The profiles of this file with a nonzero linear part are unbounded. The family also has the
  constant profiles `v` (`residual_affine` with `A = 0`), which are bounded and do not tend to
  zero. None of these fields is a flow with the properties of Theorem 1.1 (compact support,
  bounded energy), and nothing is proved here about profiles that decay or are integrable: for
  divergence-free profiles of the full Leray system in such classes see Nečas, Růžička and
  Šverák (Acta Math. 176 (1996), 283–294) and Tsai, which are not formalized.
* The gradient of the flow at its singular point also has the rotation
  `ω₀ (1 - t)^(-(1 + h))` (`gradient_eq_strain_add_rotation`). No field of this file contains
  it, and nothing is proved here about a linear field with this rotation.
* `residual_affine` needs a symmetric `A` and `α + β = 1`. Linear parts that are not symmetric
  and other exponents are not treated.
* It is not proved that the affine profiles are the only solutions of these profile equations
  with linear growth.
-/

noncomputable section

open NavierStokes.ProblemStatement (Space VelocityField coordinateVector spatialDerivative
  spatialDivergence)
open NavierStokesR3.ProblemStatement (navierStokesResidual)
open NavierStokesR3 (AxisStrain CoreIsBase selectedRotation)
open NavierStokes.CorrectionInitialization (SelectedPrimary.h)
open NavierStokes.AxisymmetricResidual (pack pack_zero pack_one pack_two)
open Filter
open scoped Gradient Laplacian RealInnerProductSpace Topology

namespace NavierStokes.SelfSimilar

/-! ## The self-similar field of a linear or affine profile -/

section Linear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **The self-similar field of a linear profile.** For a continuous linear map `A` between
real normed spaces, all real `α`, `β`, every `t < 1` and every `x`:
`field α β A (t, x) = (1 - t)^(-(α + β)) • A x`. Only the sum of the two exponents enters. -/
theorem field_linear (α β : ℝ) (A : E →L[ℝ] F) {t : ℝ} (ht : t < 1) (x : E) :
    field α β A (t, x) = (1 - t) ^ (-(α + β)) • A x := by
  rw [field_apply, map_smul, smul_smul, ← Real.rpow_add (sub_pos.2 ht), neg_add]

/-- **The field of a linear profile at Leray's exponents.** For a continuous linear map `A`
between real normed spaces, every `t < 1` and every `x`:
`field (1/2) (1/2) A (t, x) = (1 - t)^(-1) • A x`, the field `A x / (1 - t)`. -/
theorem field_strain (A : E →L[ℝ] F) {t : ℝ} (ht : t < 1) (x : E) :
    field (1 / 2) (1 / 2) A (t, x) = (1 - t) ^ (-(1 : ℝ)) • A x := by
  rw [field_linear (1 / 2) (1 / 2) A ht x, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]

/-- **The self-similar field of an affine profile.** For a continuous linear map `A` between
real normed spaces, a vector `v`, all real `α`, `β`, every `t < 1` and every `x`:
`field α β (y ↦ v + A y) (t, x) = (1 - t)^(-α) • v + (1 - t)^(-(α + β)) • A x`. -/
theorem field_affine (α β : ℝ) (v : F) (A : E →L[ℝ] F) {t : ℝ} (ht : t < 1) (x : E) :
    field α β (fun y ↦ v + A y) (t, x) =
      (1 - t) ^ (-α) • v + (1 - t) ^ (-(α + β)) • A x := by
  rw [field_apply, map_smul, smul_add, smul_smul, ← Real.rpow_add (sub_pos.2 ht), neg_add]

/-- The derivative in space of the self-similar field of an affine profile: for a continuous
linear map `A` between real normed spaces, a vector `v`, all real `α`, `β`, every `t < 1` and
every `x`, the slice `y ↦ field α β (z ↦ v + A z) (t, y)` has the derivative
`(1 - t)^(-(α + β)) • A` at `x`. The slice is affine. -/
theorem hasFDerivAt_field_affine (α β : ℝ) (v : F) (A : E →L[ℝ] F) {t : ℝ} (ht : t < 1)
    (x : E) :
    HasFDerivAt (fun y : E ↦ field α β (fun z ↦ v + A z) (t, y))
      ((1 - t) ^ (-(α + β)) • A) x := by
  have hfun : (fun y : E ↦ field α β (fun z ↦ v + A z) (t, y)) = fun y ↦
      (1 - t) ^ (-α) • v + ((1 - t) ^ (-(α + β)) • A) y :=
    funext fun y ↦ field_affine α β v A ht y
  rw [hfun]
  exact ((1 - t) ^ (-(α + β)) • A).hasFDerivAt.const_add _

/-- The derivative in space of the self-similar field of a linear profile: for a continuous
linear map `A` between real normed spaces, all real `α`, `β`, every `t < 1` and every `x`, the
slice `y ↦ field α β A (t, y)` has the derivative `(1 - t)^(-(α + β)) • A` at `x`. -/
theorem hasFDerivAt_field_linear (α β : ℝ) (A : E →L[ℝ] F) {t : ℝ} (ht : t < 1) (x : E) :
    HasFDerivAt (fun y : E ↦ field α β A (t, y)) ((1 - t) ^ (-(α + β)) • A) x := by
  simpa only [zero_add] using hasFDerivAt_field_affine α β 0 A ht x

/-- **An affine profile with a nonzero linear part is unbounded.** For a nonzero continuous
linear map `A` between real normed spaces, every vector `v` and every real `M` there is a point
`y` with `M < ‖v + A y‖`. -/
theorem exists_lt_norm_add_linear {A : E →L[ℝ] F} (hA : A ≠ 0) (v : F) (M : ℝ) :
    ∃ y : E, M < ‖v + A y‖ := by
  obtain ⟨e, he⟩ : ∃ e : E, A e ≠ 0 :=
    not_forall.1 fun h ↦ hA (ContinuousLinearMap.ext h)
  have hc : ‖A e‖ ≠ 0 := norm_ne_zero_iff.2 he
  have hs : (0 : ℝ) ≤ (|M| + ‖v‖ + 1) / ‖A e‖ := by positivity
  refine ⟨((|M| + ‖v‖ + 1) / ‖A e‖) • e, ?_⟩
  have h1 : ‖A (((|M| + ‖v‖ + 1) / ‖A e‖) • e)‖ = |M| + ‖v‖ + 1 := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg hs]
    field_simp
  have h3 := norm_sub_le (v + A (((|M| + ‖v‖ + 1) / ‖A e‖) • e)) v
  rw [add_sub_cancel_left, h1] at h3
  linarith [le_abs_self M]

/-- **An affine profile with a nonzero linear part does not tend to zero at infinity.** For a
nonzero continuous linear map `A` between real normed spaces and every vector `v`, the map
`y ↦ v + A y` does not tend to zero along the cocompact filter. -/
theorem not_tendsto_add_linear {A : E →L[ℝ] F} (hA : A ≠ 0) (v : F) :
    ¬ Tendsto (fun y : E ↦ v + A y) (cocompact E) (𝓝 0) := by
  intro h
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.1 (h (Metric.ball_mem_nhds (0 : F) one_pos))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (f := fun y : E ↦ v + A y) (continuous_const.add A.continuous).continuousOn
  obtain ⟨y, hy⟩ := exists_lt_norm_add_linear hA v (max C 1)
  by_cases hyK : y ∈ K
  · exact absurd (hC y hyK) (not_le.2 ((le_max_left _ _).trans_lt hy))
  · have h1 : v + A y ∈ Metric.ball (0 : F) 1 := hKs hyK
    rw [mem_ball_zero_iff] at h1
    exact absurd h1 (not_lt.2 ((le_max_right _ _).trans hy.le))

end Linear

/-! ## A symmetric linear profile solves the momentum equation of Leray's profile system -/

section Leray

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If the derivative `fderiv ℝ f` of a map `f` from a finite-dimensional real inner product
space to a real normed space is the same continuous linear map `A` at every point, Mathlib's
Laplacian of `f` is zero. Differentiability of `f` is not assumed: `fderiv` is zero where `f`
is not differentiable, which matters only for `A = 0`. -/
theorem laplacian_eq_zero_of_fderiv_eq [FiniteDimensional ℝ E] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {A : E →L[ℝ] F}
    (h : ∀ y : E, fderiv ℝ f y = A) : Δ f = 0 := by
  have h' : fderiv ℝ f = fun _ ↦ A := funext h
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  ext x
  simp [iteratedFDeriv_two_apply, h']

/-- The Laplacian of a continuous linear map `A` from a finite-dimensional real inner product
space to a real normed space is zero: the derivative of `A` is the constant `A`. -/
theorem laplacian_linear [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (A : E →L[ℝ] F) : Δ (A : E → F) = 0 :=
  laplacian_eq_zero_of_fderiv_eq fun _ ↦ A.fderiv

/-- **The drift defect of a linear profile.** For a continuous linear map `A` from a
finite-dimensional real inner product space to a real normed space, all real `ν`, `α`, `β` and
every `y`: `driftDefect ν α β A y = (α + β) • A y`. The viscosity does not enter, because
`ΔA = 0`. -/
theorem driftDefect_linear [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (ν α β : ℝ) (A : E →L[ℝ] F) (y : E) :
    driftDefect ν α β A y = (α + β) • A y := by
  rw [driftDefect, A.fderiv, laplacian_linear, Pi.zero_apply, smul_zero, sub_zero, add_smul]

/-- The pressure profile that belongs to the linear velocity profile `y ↦ A y`, for a
continuous linear map `A` of a real inner product space:
`strainPressure A y = -⟪A y, A y⟫ / 2 - ⟪y, A y⟫ / 2`. For a symmetric `A` its gradient is
`-A (A y) - A y` (`hasGradientAt_strainPressure`). -/
def strainPressure (A : E →L[ℝ] E) (y : E) : ℝ :=
  -(1 / 2) * ⟪A y, A y⟫ - (1 / 2) * ⟪y, A y⟫

/-- **The gradient of the pressure profile of a symmetric linear profile.** Let `A` be a
symmetric continuous linear map of a real Hilbert space (`⟪A x, y⟫ = ⟪x, A y⟫` for all `x`, `y`).
At every point `y` the function `strainPressure A` has the gradient `-A (A y) - A y`. -/
theorem hasGradientAt_strainPressure [CompleteSpace E] {A : E →L[ℝ] E}
    (hA : (A : E →ₗ[ℝ] E).IsSymmetric) (y : E) :
    HasGradientAt (strainPressure A) (-(A (A y)) - A y) y := by
  have h1 : HasFDerivAt (fun z : E ↦ ⟪A z, A z⟫)
      ((fderivInnerCLM ℝ (A y, A y)).comp (A.prod A)) y :=
    A.hasFDerivAt.inner ℝ A.hasFDerivAt
  have h2 : HasFDerivAt (fun z : E ↦ ⟪z, A z⟫)
      ((fderivInnerCLM ℝ (y, A y)).comp ((ContinuousLinearMap.id ℝ E).prod A)) y :=
    (hasFDerivAt_id y).inner ℝ A.hasFDerivAt
  have key : HasFDerivAt (fun z : E ↦ -(1 / 2) * ⟪A z, A z⟫ - (1 / 2) * ⟪z, A z⟫)
      ((-(1 / 2) : ℝ) • (fderivInnerCLM ℝ (A y, A y)).comp (A.prod A) -
        (1 / 2 : ℝ) • (fderivInnerCLM ℝ (y, A y)).comp ((ContinuousLinearMap.id ℝ E).prod A))
      y :=
    (h1.const_mul (-(1 / 2) : ℝ)).sub (h2.const_mul (1 / 2 : ℝ))
  rw [hasGradientAt_iff_hasFDerivAt]
  refine key.congr_fderiv ?_
  ext w
  have e1 : ⟪A (A y), w⟫ = ⟪A y, A w⟫ := hA (A y) w
  have e2 : ⟪A y, w⟫ = ⟪y, A w⟫ := hA y w
  have e3 : ⟪A w, A y⟫ = ⟪A y, A w⟫ := real_inner_comm _ _
  have e4 : ⟪w, A y⟫ = ⟪A y, w⟫ := real_inner_comm _ _
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
    InnerProductSpace.toDual_apply_apply, inner_sub_left, inner_neg_left, smul_eq_mul]
  linear_combination e1 + (1 / 2 : ℝ) * e2 - (1 / 2 : ℝ) * e3 - (1 / 2 : ℝ) * e4

/-- **The Euler defect of a symmetric linear profile.** Let `A` be a symmetric continuous
linear map of a real Hilbert space. With the pressure profile `strainPressure A`, the Euler
defect of the profile `y ↦ A y` at every point `y` is `-A y`: the advection term `A (A y)`
cancels against the first half of the gradient of the pressure. -/
theorem eulerDefect_strain [CompleteSpace E] {A : E →L[ℝ] E}
    (hA : (A : E →ₗ[ℝ] E).IsSymmetric) (y : E) :
    eulerDefect A (strainPressure A) y = -A y := by
  rw [eulerDefect, A.fderiv, (hasGradientAt_strainPressure hA y).gradient]
  abel

/-- **A pure strain solves Leray's momentum equation.** Let `E` be a finite-dimensional
real inner product space and `A` a symmetric continuous linear map of `E`
(`⟪A x, y⟫ = ⟪x, A y⟫` for all `x`, `y`). For every real `ν` and every point `y`, the velocity
profile `U y = A y` and the pressure profile `P = strainPressure A`,
`P y = -⟪A y, A y⟫ / 2 - ⟪y, A y⟫ / 2`, satisfy

`driftDefect ν (1/2) (1/2) U y + eulerDefect U P y = 0`,

that is `U/2 + DU(y) y / 2 - ν ΔU + DU(y) (U y) + ∇P = 0` at `y`.

Why it matters: this is the right side of `residual_leray_eq_zero_iff`. So the momentum equation
of Leray's profile system has nonzero solutions, at every viscosity. The profile is unbounded
when `A ≠ 0` (`exists_lt_norm_add_linear`). Nečas, Růžička, Šverák and Tsai exclude nonzero
divergence-free profiles of the full system in their integrability or local-energy classes
(related reference: Tsai, Remark 5.4). For `A` of trace zero, `A y` is the gradient of the
harmonic polynomial `⟪y, A y⟫ / 2`. No condition on the divergence is part of the statement.

Idea of the proof: `ΔU = 0` and `DU(y) y = A y`, so the drift defect is `A y`
(`driftDefect_linear`); `DU(y) (U y) = A (A y)` and `∇P(y) = -A (A y) - A y`
(`hasGradientAt_strainPressure`, which uses the symmetry), so the Euler defect is `-A y`
(`eulerDefect_strain`). -/
theorem leray_strain [FiniteDimensional ℝ E] (ν : ℝ) {A : E →L[ℝ] E}
    (hA : (A : E →ₗ[ℝ] E).IsSymmetric) (y : E) :
    driftDefect ν (1 / 2) (1 / 2) A y + eulerDefect A (strainPressure A) y = 0 := by
  rw [driftDefect_linear, eulerDefect_strain hA, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    one_smul, add_neg_cancel]

/-- The pressure profile that belongs to the affine velocity profile `y ↦ v + A y` at the speed
exponent `α`, for a continuous linear map `A` and a vector `v` of a real inner product space:
`affinePressure α A v y = strainPressure A y - ⟪α • v + A v, y⟫`. For a symmetric `A` its
gradient is `-A (A y) - A y - (α • v + A v)` (`hasGradientAt_affinePressure`). -/
def affinePressure (α : ℝ) (A : E →L[ℝ] E) (v y : E) : ℝ :=
  strainPressure A y - ⟪α • v + A v, y⟫

/-- **The gradient of the pressure profile of an affine profile.** Let `A` be a symmetric
continuous linear map of a real Hilbert space, `v` a vector and `α` real. At every point `y`
the function `affinePressure α A v` has the gradient `-A (A y) - A y - (α • v + A v)`. -/
theorem hasGradientAt_affinePressure [CompleteSpace E] (α : ℝ) {A : E →L[ℝ] E}
    (hA : (A : E →ₗ[ℝ] E).IsSymmetric) (v y : E) :
    HasGradientAt (affinePressure α A v) (-(A (A y)) - A y - (α • v + A v)) y := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]
  exact (hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_strainPressure hA y)).sub
    (InnerProductSpace.toDual ℝ E (α • v + A v)).hasFDerivAt

/-- For `v = 0` the pressure profile of the affine profile is `strainPressure A`, for every
real `α`. -/
theorem affinePressure_zero (α : ℝ) (A : E →L[ℝ] E) :
    affinePressure α A 0 = strainPressure A := by
  funext y
  simp [affinePressure]

end Leray

/-- **A pure strain is an exact solution of the momentum equation at Leray's exponents.** Let
`A` be a symmetric continuous linear map of `ℝ³` (`⟪A x, y⟫ = ⟪x, A y⟫` for all `x`, `y`). For
every real `ν`, every `t < 1` and every `x`, the Navier–Stokes residual
`∂ₜu + (u · ∇)u - ν Δu + ∇p` of the velocity `u = field (1/2) (1/2) A`, that is
`u (t, x) = A x / (1 - t)` (`field_strain`), and the pressure
`p = field 1 (1/2) (strainPressure A)` vanishes at `(t, x)`.

Why it matters: this is an exact solution of the unforced Navier–Stokes momentum equation in
Leray's self-similar form `(1 - t)^(-1/2) U ((1 - t)^(-1/2) x)`, with the linear profile
`U y = A y`, which is unbounded for `A ≠ 0` (`exists_lt_norm_add_linear`). The velocity is
divergence free when `A` has trace zero (`spatialDivergence_field_linear`); this is not needed
for the residual. So the momentum equation of Leray's profile system has nonzero solutions,
divergence free for `A` of trace zero; the theorems of Nečas, Růžička, Šverák and of Tsai for
the full system need a growth or integrability hypothesis (related reference: Tsai, Remark 5.4).

Idea of the proof: `residual_leray` writes the residual as `(1 - t)^(-3/2)` times the sum of
the two defects of the profile, and the sum is zero by `leray_strain`. -/
@[answers zoom : family]
theorem residual_strain (ν : ℝ) {A : Space →L[ℝ] Space}
    (hA : (A : Space →ₗ[ℝ] Space).IsSymmetric) {t : ℝ} (ht : t < 1) (x : Space) :
    navierStokesResidual ν (field (1 / 2) (1 / 2) A) (field 1 (1 / 2) (strainPressure A)) t x =
      0 := by
  rw [residual_leray ν (strainPressure A) ht x A.contDiff.contDiffAt, leray_strain ν hA,
    smul_zero]

/-- **An affine profile with a symmetric linear part is an exact solution of the momentum
equation when the exponents add to one.** Let `A` be a symmetric continuous linear map of `ℝ³`,
`v` a vector, and `α`, `β` real with `α + β = 1`. For every real `ν`, every `t < 1` and every
`x`, the Navier–Stokes residual of the velocity `u = field α β (y ↦ v + A y)`, that is
`u (t, x) = (1 - t)^(-α) • v + (1 - t)⁻¹ • A x` (`field_affine`), and the pressure
`p = field (2 * α) β (affinePressure α A v)` vanishes at `(t, x)`.

Why it matters: the exponents need not be Leray's. For `α + β = 1` the time derivative and the
advection term of a self-similar field carry the same power `(1 - t)^(-(α + 1))`, and the
viscous term vanishes for an affine profile. So the Navier–Stokes momentum equation has exactly
self-similar solutions with every speed exponent `α` and the length exponent `1 - α`. Their
profiles are unbounded for `A ≠ 0` (`exists_lt_norm_add_linear`); for `A = 0` the profile is
the constant `v` and the field is `(1 - t)^(-α) • v`, uniform in space, with a pressure that is
linear in space. The fields are divergence free when `A` has trace zero
(`spatialDivergence_field_affine`). `residual_strain` is the case `v = 0`, `α = β = 1/2`.

Idea of the proof: `residual_field` gives the residual as
`(1 - t)^(-(α + 1)) • (α • U y + β • DU(y) y + DU(y) (U y) + ∇P(y))` minus a multiple of
`ΔU(y) = 0`; with `DU = A` and `∇P(y) = -A (A y) - A y - (α • v + A v)`
(`hasGradientAt_affinePressure`) the vector is `(α + β - 1) • A y = 0`. -/
theorem residual_affine (ν : ℝ) {α β : ℝ} (hαβ : α + β = 1) {A : Space →L[ℝ] Space}
    (hA : (A : Space →ₗ[ℝ] Space).IsSymmetric) (v : Space) {t : ℝ} (ht : t < 1) (x : Space) :
    navierStokesResidual ν (field α β (fun y ↦ v + A y))
      (field (2 * α) β (affinePressure α A v)) t x = 0 := by
  have hd : ∀ y : Space, fderiv ℝ (fun z : Space ↦ v + A z) y = A :=
    fun y ↦ (A.hasFDerivAt.const_add v).fderiv
  have hU : ContDiff ℝ 2 (fun z : Space ↦ v + A z) := contDiff_const.add A.contDiff
  rw [residual_field ν α β (affinePressure α A v) ht x hU.contDiffAt, hd,
    laplacian_eq_zero_of_fderiv_eq hd, Pi.zero_apply, smul_zero, sub_zero,
    (hasGradientAt_affinePressure α hA v _).gradient, show 2 * α + β = α + 1 by linarith,
    ← smul_add]
  generalize (1 - t) ^ (-β) • x = y
  have key : α • (v + A y) + β • A y + (A (v + A y) + (-(A (A y)) - A y - (α • v + A v))) =
      (α + β - 1) • A y := by
    rw [map_add]
    module
  rw [key, hαβ, sub_self, zero_smul, smul_zero]

-- `residual_strain` is the case `v = 0`, `α = β = 1/2` of `residual_affine`.
example (ν : ℝ) {A : Space →L[ℝ] Space} (hA : (A : Space →ₗ[ℝ] Space).IsSymmetric) {t : ℝ}
    (ht : t < 1) (x : Space) :
    navierStokesResidual ν (field (1 / 2) (1 / 2) A) (field 1 (1 / 2) (strainPressure A)) t x =
      0 := by
  have h := residual_affine ν (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1) hA 0 ht x
  rw [affinePressure_zero, show (2 : ℝ) * (1 / 2) = 1 by norm_num] at h
  simpa only [zero_add] using h

/-- **The divergence of the self-similar field of an affine profile.** For a continuous linear
map `A` of `ℝ³`, a vector `v`, all real `α`, `β`, every `t < 1` and every `x`, the divergence of
`field α β (y ↦ v + A y)` at `(t, x)` is `(1 - t)^(-(α + β))` times the trace `∑ᵢ (A eᵢ)ᵢ` of
`A`. So the field is divergence free when `A` has trace zero. -/
theorem spatialDivergence_field_affine (α β : ℝ) (v : Space) (A : Space →L[ℝ] Space) {t : ℝ}
    (ht : t < 1) (x : Space) :
    spatialDivergence (field α β (fun y ↦ v + A y)) t x =
      (1 - t) ^ (-(α + β)) * ∑ i : Fin 3, A (coordinateVector i) i := by
  have hd : spatialDerivative (field α β (fun y ↦ v + A y)) t x = (1 - t) ^ (-(α + β)) • A :=
    (hasFDerivAt_field_affine α β v A ht x).fderiv
  simp only [spatialDivergence, hd, smul_apply, PiLp.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]

/-- **The divergence of the self-similar field of a linear profile.** For a continuous linear
map `A` of `ℝ³`, all real `α`, `β`, every `t < 1` and every `x`, the divergence of
`field α β A` at `(t, x)` is `(1 - t)^(-(α + β))` times the trace `∑ᵢ (A eᵢ)ᵢ` of `A`. So the
field is divergence free when `A` has trace zero. -/
theorem spatialDivergence_field_linear (α β : ℝ) (A : Space →L[ℝ] Space) {t : ℝ} (ht : t < 1)
    (x : Space) :
    spatialDivergence (field α β A) t x =
      (1 - t) ^ (-(α + β)) * ∑ i : Fin 3, A (coordinateVector i) i := by
  simpa only [zero_add] using spatialDivergence_field_affine α β 0 A ht x

/-! ## The strain of the construction at its singular point -/

/-- The strain of the flow of the construction at its singular point, without the factor
`(1 - t)⁻¹`: the continuous linear map `w ↦ (-2 w₀, -2 w₁, 4 w₂)` of `ℝ³` (`strain_apply`). It
is `-2` times the identity plus `6` times the projection to the vertical axis. -/
def strain : Space →L[ℝ] Space :=
  (-2 : ℝ) • ContinuousLinearMap.id ℝ Space +
    (6 : ℝ) • (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).smulRight (coordinateVector 2)

/-- `strain` in terms of the identity and the third component. -/
private theorem strain_eq (w : Space) :
    strain w = (-2 : ℝ) • w + (6 : ℝ) • w 2 • (coordinateVector 2 : Space) := rfl

/-- The components of `strain`: `strain w = (-2 w₀, -2 w₁, 4 w₂)`. -/
theorem strain_apply (w : Space) : strain w = pack (-2 * w 0) (-2 * w 1) (4 * w 2) := by
  have e0 : (coordinateVector 2 : Space) 0 = 0 := by simp [coordinateVector]
  have e1 : (coordinateVector 2 : Space) 1 = 0 := by simp [coordinateVector]
  have e2 : (coordinateVector 2 : Space) 2 = 1 := by simp [coordinateVector]
  rw [strain_eq]
  ext i
  fin_cases i
  · change ((-2 : ℝ) • w + (6 : ℝ) • w 2 • (coordinateVector 2 : Space)) 0 = pack _ _ _ 0
    rw [pack_zero]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e0]
    ring
  · change ((-2 : ℝ) • w + (6 : ℝ) • w 2 • (coordinateVector 2 : Space)) 1 = pack _ _ _ 1
    rw [pack_one]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e1]
    ring
  · change ((-2 : ℝ) • w + (6 : ℝ) • w 2 • (coordinateVector 2 : Space)) 2 = pack _ _ _ 2
    rw [pack_two]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e2]
    ring

/-- `strain` is symmetric: `⟪strain x, y⟫ = ⟪x, strain y⟫` for all `x`, `y` of `ℝ³`. -/
theorem strain_isSymmetric : (strain : Space →ₗ[ℝ] Space).IsSymmetric := by
  intro x y
  have hl : ⟪(coordinateVector 2 : Space), y⟫ = y 2 := by
    simp [coordinateVector, EuclideanSpace.inner_single_left]
  have hr : ⟪x, (coordinateVector 2 : Space)⟫ = x 2 := by
    simp [coordinateVector, EuclideanSpace.inner_single_right]
  change ⟪strain x, y⟫ = ⟪x, strain y⟫
  rw [strain_eq, strain_eq, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, hl, hr]
  ring

/-- `strain` is bounded below: `2 ‖w‖ ≤ ‖strain w‖` for every `w` of `ℝ³`, because
`‖strain w‖² = 4 w₀² + 4 w₁² + 16 w₂²`. -/
theorem two_mul_norm_le_norm_strain (w : Space) : 2 * ‖w‖ ≤ ‖strain w‖ := by
  have hn : ‖strain w‖ ^ 2 = (-2 * w 0) ^ 2 + (-2 * w 1) ^ 2 + (4 * w 2) ^ 2 := by
    rw [strain_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [pack_zero, pack_one, pack_two]
  have hwn : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow, hn, hwn]
  nlinarith [sq_nonneg (w 2)]

/-- The vertical unit vector `e_z` is an eigenvector of `strain` with the eigenvalue `4`:
`strain e_z = 4 e_z`. -/
theorem strain_axis : strain (coordinateVector 2) = (4 : ℝ) • coordinateVector 2 := by
  have e2 : (coordinateVector 2 : Space) 2 = 1 := by simp [coordinateVector]
  rw [strain_eq, e2, one_smul, ← add_smul]
  norm_num

/-- The trace of `strain` is zero: `∑ᵢ (strain eᵢ)ᵢ = -2 - 2 + 4 = 0`. -/
theorem strain_trace : ∑ i : Fin 3, strain (coordinateVector i) i = 0 := by
  rw [Fin.sum_univ_three, strain_apply, strain_apply, strain_apply, pack_zero, pack_one,
    pack_two]
  norm_num [coordinateVector]

/-- `strain` is not the zero map. -/
theorem strain_ne_zero : strain ≠ 0 := by
  intro h
  have h1 := two_mul_norm_le_norm_strain (coordinateVector 2)
  have h2 : ‖(coordinateVector 2 : Space)‖ = 1 := by simp [coordinateVector]
  rw [h, zero_apply, norm_zero, h2] at h1
  norm_num at h1

/-! ## A self-similar field with the strain of the singular point -/

/-- The self-similar field with the speed exponent `1/2 + h`, the length exponent `1/2 - h` and
the affine profile `y ↦ j e_z + strain y`, for real `h`, `j`. For `t < 1` it is
`(t, x) ↦ j (1 - t)^(-(1/2 + h)) e_z + (1 - t)⁻¹ strain x` (`strainField_apply`). With the
exponent `h` and the axis amplitude `j` of the construction (`√ν j` at a viscosity `ν`), its
value and the symmetric part of its derivative in space at the origin are those of the flow
of the construction at its singular point, for `t` close to `1`
(`gradient_eq_strain_add_rotation`); the rotation of the flow is not in this field. -/
def strainField (h j : ℝ) : VelocityField :=
  field (1 / 2 + h) (1 / 2 - h) (fun y ↦ j • coordinateVector 2 + strain y)

/-- The values of `strainField h j`: for all real `h`, `j`, every `t < 1` and every `x`,
`strainField h j (t, x) = j (1 - t)^(-(1/2 + h)) e_z + (1 - t)^(-1) • strain x`. The exponents
`1/2 + h` and `1/2 - h` add to one. -/
theorem strainField_apply (h j : ℝ) {t : ℝ} (ht : t < 1) (x : Space) :
    strainField h j (t, x) =
      (j * (1 - t) ^ (-(1 / 2 + h))) • coordinateVector 2 + (1 - t) ^ (-(1 : ℝ)) • strain x := by
  have hpow : (1 - t) ^ (-(1 / 2 + h)) * (1 - t) ^ (-(1 / 2 - h)) = (1 - t) ^ (-(1 : ℝ)) := by
    rw [← Real.rpow_add (sub_pos.2 ht)]
    congr 1
    ring
  rw [strainField, field_apply, map_smul, smul_add, smul_smul, smul_smul, hpow, mul_comm j]

/-- The derivative in space of `strainField h j`: for all real `h`, `j`, every `t < 1` and
every `x`, the slice `y ↦ strainField h j (t, y)` has the derivative `(1 - t)^(-1) • strain` at
`x`. This is `hasFDerivAt_field_affine`; the exponents add to one. -/
theorem hasFDerivAt_strainField (h j : ℝ) {t : ℝ} (ht : t < 1) (x : Space) :
    HasFDerivAt (fun y : Space ↦ strainField h j (t, y)) ((1 - t) ^ (-(1 : ℝ)) • strain) x := by
  have h1 := hasFDerivAt_field_affine (1 / 2 + h) (1 / 2 - h) (j • coordinateVector 2) strain
    ht x
  rw [show 1 / 2 + h + (1 / 2 - h) = (1 : ℝ) by ring] at h1
  exact h1

/-- The spatial derivative of `strainField h j` at a time `t < 1` is `(1 - t)^(-1) • strain`, at
every point. -/
theorem spatialDerivative_strainField (h j : ℝ) {t : ℝ} (ht : t < 1) (x : Space) :
    spatialDerivative (strainField h j) t x = (1 - t) ^ (-(1 : ℝ)) • strain :=
  (hasFDerivAt_strainField h j ht x).fderiv

/-- **The field `strainField h j` has the strain of the singular point.** For `0 < h ≤ 1/1000`
and `j > 0` the field `(t, x) ↦ j (1 - t)^(-(1/2 + h)) e_z + (1 - t)⁻¹ strain x` has
`NavierStokesR3.AxisStrain`, whose exponent, amplitude and time are existential. The proof
takes `h`, `j` and the time `0`: at every time `0 < t < 1` the value at the origin is
`j (1 - t)^(-(1/2 + h)) e_z`, the slice is differentiable at the origin, the derivative maps
`e_z` to `4 / (1 - t) · e_z`, and `2 / (1 - t) · ‖w‖ ≤ ‖D_x u (t, 0) w‖` for every `w`.

Why it matters: `AxisStrain` is the first premise of `exponents_of_axisStrain`. With
`strainField_selfSimilarOn` the two premises of that theorem hold together.

Idea of the proof: the slice is affine with the linear part `(1 - t)⁻¹ strain`
(`hasFDerivAt_strainField`); then `strain_axis` and `two_mul_norm_le_norm_strain`. -/
@[answers zoom : family]
theorem axisStrain_strainField {h j : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 1000) (hj : 0 < j) :
    AxisStrain (strainField h j) := by
  refine ⟨⟨h, j, hh, hh', hj, 0, zero_lt_one, fun t _ ht ↦ ⟨?_, ?_, ?_, fun w ↦ ?_⟩⟩⟩
  · rw [strainField_apply h j ht, map_zero, smul_zero, add_zero]
  · exact (hasFDerivAt_strainField h j ht 0).differentiableAt
  · rw [spatialDerivative_strainField h j ht, smul_apply, strain_axis, smul_smul,
      Real.rpow_neg_one, inv_mul_eq_div]
  · have hτ : 0 ≤ (1 - t)⁻¹ := inv_nonneg.2 (sub_pos.2 ht).le
    rw [spatialDerivative_strainField h j ht, smul_apply, norm_smul, Real.rpow_neg_one,
      Real.norm_of_nonneg hτ]
    calc
      2 / (1 - t) * ‖w‖ = (1 - t)⁻¹ * (2 * ‖w‖) := by ring
      _ ≤ (1 - t)⁻¹ * ‖strain w‖ :=
        mul_le_mul_of_nonneg_left (two_mul_norm_le_norm_strain w) hτ

/-- **The field `strainField h j` is self-similar.** For all real `h`, `j` and every set `S` of
space-time, `strainField h j` is self-similar on `S` with the speed exponent `1/2 + h`, the
length exponent `1/2 - h` and the profile `y ↦ j e_z + strain y`.

Why it matters: a self-similar form on a cylinder is the second premise of
`exponents_of_axisStrain`. For `0 < h ≤ 1/1000` and `j > 0` the field has
`NavierStokesR3.AxisStrain` (`axisStrain_strainField`), so the two premises hold together, with
the exponents `(1/2 + h, 1/2 - h)` of the conclusion. These are not Leray's exponents.

Idea of the proof: the field is defined as `field (1/2 + h) (1/2 - h)` of this profile, and
`SelfSimilarOn` is `Set.EqOn`; the statement is `Set.eqOn_refl`. -/
theorem strainField_selfSimilarOn (h j : ℝ) (S : Set (ℝ × Space)) :
    SelfSimilarOn (strainField h j) (1 / 2 + h) (1 / 2 - h)
      (fun y ↦ j • coordinateVector 2 + strain y) S :=
  Set.eqOn_refl _ _

/-- **The exponents of `strainField h j`.** Let `0 < h ≤ 1/1000` and `j > 0`. If
`strainField h j` is self-similar on a cylinder `T < t < 1`, `‖x‖ < ρ`, with `T < 1` and
`ρ > 0`, with exponents `α`, `β` and any profile `U`, then `α = 1/2 + h` and `β = 1/2 - h`.
Such a form exists (`strainField_selfSimilarOn`).

Why it matters: this is `exponents_of_axisStrain` applied to a field for which its premises
hold. The exponent that the theorem gives is the `h` of the field, and the conclusion is not
vacuous.

Idea of the proof: `exponents_of_axisStrain` gives one `h₀` for all forms; the form of
`strainField_selfSimilarOn` shows `h₀ = h`. -/
theorem strainField_exponents {h j : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 1000) (hj : 0 < j)
    {α β T ρ : ℝ} {U : Space → Space} (hT : T < 1) (hρ : 0 < ρ)
    (hu : SelfSimilarOn (strainField h j) α β U (cylinder T ρ)) :
    α = 1 / 2 + h ∧ β = 1 / 2 - h := by
  obtain ⟨h₀, -, -, hex⟩ := exponents_of_axisStrain (axisStrain_strainField hh hh' hj)
  have h1 := (hex _ _ _ T ρ hT hρ (strainField_selfSimilarOn h j (cylinder T ρ))).1
  obtain rfl : h₀ = h := by linarith
  exact hex α β U T ρ hT hρ hu

/-- **`strainField h j` has no form with Leray's exponents.** For `0 < h ≤ 1/1000` and `j > 0`
the field `strainField h j` is self-similar with the exponents `1/2`, `1/2` on no cylinder
`T < t < 1`, `‖x‖ < ρ` (`T < 1`, `ρ > 0`), for any profile `U`.

Why it matters: the exact solution `strainField h j` is self-similar with exponents that are
not Leray's, and it has no second form with Leray's exponents.
Idea of the proof: by `strainField_exponents` the speed exponent of a form is `1/2 + h`. -/
theorem strainField_not_selfSimilarOn_leray {h j : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 1000)
    (hj : 0 < j) (U : Space → Space) {T ρ : ℝ} (hT : T < 1) (hρ : 0 < ρ) :
    ¬ SelfSimilarOn (strainField h j) (1 / 2) (1 / 2) U (cylinder T ρ) := fun hu ↦ by
  have h1 := (strainField_exponents hh hh' hj hT hρ hu).1
  linarith

/-! ## The two example fields solve the equations -/

/-- **The strain of the singular point is an exact solution at Leray's exponents.** For every
real `ν`, every `t < 1` and every `x`, the Navier–Stokes residual of the velocity
`field (1/2) (1/2) strain`, that is `(t, x) ↦ (-2 x₀, -2 x₁, 4 x₂) / (1 - t)`, and the pressure
`field 1 (1/2) (strainPressure strain)` vanishes at `(t, x)`.

Why it matters: `(1 - t)⁻¹ strain` is the symmetric part of the gradient of the flow of the
construction at its singular point (`gradient_eq_strain_add_rotation`). Taken alone it is an exact
solution in Leray's form, and it is divergence free (`spatialDivergence_field_strain`). The
flow has in addition the velocity `j (1 - t)^(-(1/2 + h)) e_z` at the origin, whose exponent is
not `1/2`, and the rotation `ω₀ (1 - t)^(-(1 + h))`. With the first added the field is again an
exact solution, with other exponents (`residual_strainField`); the rotation is not in any field
of this file.

Idea of the proof: `residual_strain` for the symmetric map `strain` (`strain_isSymmetric`). -/
theorem residual_field_strain (ν : ℝ) {t : ℝ} (ht : t < 1) (x : Space) :
    navierStokesResidual ν (field (1 / 2) (1 / 2) strain)
      (field 1 (1 / 2) (strainPressure strain)) t x = 0 :=
  residual_strain ν strain_isSymmetric ht x

/-- The field `field (1/2) (1/2) strain`, that is `(t, x) ↦ (-2 x₀, -2 x₁, 4 x₂) / (1 - t)`, is
divergence free at every time `t < 1`: the trace of `strain` is zero. -/
theorem spatialDivergence_field_strain {t : ℝ} (ht : t < 1) (x : Space) :
    spatialDivergence (field (1 / 2) (1 / 2) strain) t x = 0 := by
  rw [spatialDivergence_field_linear (1 / 2) (1 / 2) strain ht x, strain_trace, mul_zero]

/-- **The field `strainField h j` is an exact solution.** For all real `ν`, `h`, `j`, every
`t < 1` and every `x`, the Navier–Stokes residual of the velocity `strainField h j`, that is
`(t, x) ↦ j (1 - t)^(-(1/2 + h)) e_z + (1 - t)⁻¹ strain x`, and the pressure
`field (2 * (1/2 + h)) (1/2 - h) (affinePressure (1/2 + h) strain (j • e_z))` vanishes at
`(t, x)`.

Why it matters: for `0 < h ≤ 1/1000` and `j > 0` this field has `NavierStokesR3.AxisStrain` and
is self-similar with the exponents `1/2 + h`, `1/2 - h` (`axisStrain_strainField`,
`strainField_selfSimilarOn`). So the two premises of `exponents_of_axisStrain` hold together
for an exact, divergence free (`spatialDivergence_strainField`) solution of the unforced
Navier–Stokes equations, at every viscosity, with exponents that are not Leray's; it has no
form with Leray's exponents on any cylinder (`strainField_not_selfSimilarOn_leray`). The
profile `y ↦ j • e_z + strain y` is unbounded and does not tend to zero at infinity
(`exists_lt_norm_add_linear`, `not_tendsto_add_linear`, `strain_ne_zero`).

Idea of the proof: `residual_affine` for `A = strain`, `v = j • e_z`, `α = 1/2 + h` and
`β = 1/2 - h`, which add to one. -/
@[answers zoom : family]
theorem residual_strainField (ν h j : ℝ) {t : ℝ} (ht : t < 1) (x : Space) :
    navierStokesResidual ν (strainField h j)
      (field (2 * (1 / 2 + h)) (1 / 2 - h)
        (affinePressure (1 / 2 + h) strain (j • coordinateVector 2))) t x = 0 :=
  residual_affine ν (by ring) strain_isSymmetric (j • coordinateVector 2) ht x

/-- The field `strainField h j` is divergence free at every time `t < 1`, for all real `h`,
`j`: its divergence is a multiple of the trace of `strain` (`spatialDivergence_field_affine`),
which is zero. -/
theorem spatialDivergence_strainField (h j : ℝ) {t : ℝ} (ht : t < 1) (x : Space) :
    spatialDivergence (strainField h j) t x = 0 := by
  rw [strainField, spatialDivergence_field_affine _ _ _ _ ht, strain_trace, mul_zero]

/-- **A nonzero instance of `ZoomSolution`.** For all real `ν`, `h`, `j` the profiles
`U y = j e_z + strain y` and `P = affinePressure (1/2 + h) strain (j • e_z)` are a
`ZoomSolution` with the exponents `1/2 + h` and `1/2 - h`. These are not Leray's exponents
exactly when `h ≠ 0`.

Why it matters: `ZoomSolution` has an instance other than zero (`strainProfile_ne_zero`), and
for `ν > 0`, `h ≠ 0`, `h > -1/2` this instance has every premise of `profile_eq_zero` except
the limit zero at infinity (`not_tendsto_add_linear`, `strain_ne_zero`). So the hypothesis at
infinity cannot be dropped from that theorem as a whole (it is not needed in each of its
cases). Idea of the proof: `residual_strainField` gives zero residual at every point with
`t < 1`, which is more than `ZoomSolution` asks (`zoomSolution_of_forall`). -/
theorem zoomSolution_strainField (ν h j : ℝ) :
    ZoomSolution ν (1 / 2 + h) (1 / 2 - h) (fun y ↦ j • coordinateVector 2 + strain y)
      (affinePressure (1 / 2 + h) strain (j • coordinateVector 2)) :=
  zoomSolution_of_forall (T := 0) zero_lt_one fun _ _ ht x ↦ residual_strainField ν h j ht x

/-- The profile `y ↦ j e_z + strain y` of `strainField h j` is not the zero map, for every real
`j`: it is unbounded (`exists_lt_norm_add_linear`, `strain_ne_zero`). -/
theorem strainProfile_ne_zero (j : ℝ) :
    (fun y : Space ↦ j • coordinateVector 2 + strain y) ≠ 0 := by
  intro h0
  obtain ⟨y, hy⟩ := exists_lt_norm_add_linear strain_ne_zero (j • coordinateVector 2) 0
  have hy0 := congrFun h0 y
  simp only [Pi.zero_apply] at hy0
  rw [hy0, norm_zero] at hy
  exact lt_irrefl 0 hy

/-! ## The gradient of the flow at its singular point -/

/-- The matrix of `gradient_of_coreIsBase` is a multiple of `strain` plus a multiple of the
quarter turn of the horizontal plane: for all real `c`, `Ω` and every `w` of `ℝ³`,
`(-2 c w₀ - Ω w₁, Ω w₀ - 2 c w₁, 4 c w₂) = c • strain w + Ω • (-w₁, w₀, 0)`. -/
theorem pack_eq_strain_add_rotation (c Ω : ℝ) (w : Space) :
    pack (-2 * c * w 0 - Ω * w 1) (Ω * w 0 - 2 * c * w 1) (4 * c * w 2) =
      c • strain w + Ω • pack (-w 1) (w 0) 0 := by
  rw [strain_apply]
  ext i
  fin_cases i
  · change pack _ _ _ 0 =
      (c • pack (-2 * w 0) (-2 * w 1) (4 * w 2) + Ω • pack (-w 1) (w 0) 0 : Space) 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pack_zero]
    ring
  · change pack _ _ _ 1 =
      (c • pack (-2 * w 0) (-2 * w 1) (4 * w 2) + Ω • pack (-w 1) (w 0) 0 : Space) 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pack_one]
    ring
  · change pack _ _ _ 2 =
      (c • pack (-2 * w 0) (-2 * w 1) (4 * w 2) + Ω • pack (-w 1) (w 0) 0 : Space) 2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pack_two]
    ring

/-- The quarter turn `w ↦ (-w₁, w₀, 0)` of the horizontal plane is antisymmetric:
`⟪(-x₁, x₀, 0), y⟫ = -⟪x, (-y₁, y₀, 0)⟫` for all `x`, `y` of `ℝ³`. -/
theorem inner_quarter_turn (x y : Space) :
    ⟪pack (-x 1) (x 0) 0, y⟫ = -⟪x, pack (-y 1) (y 0) 0⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, pack_zero, pack_one, pack_two,
    RCLike.inner_apply, conj_trivial]
  ring

/-- **The gradient at the singular point is the strain plus a rotation.** Let `u` have
`NavierStokesR3.CoreIsBase ν` with `ν > 0`. Then there is `T < 1` such that for `T < t < 1` the
slice `u (t, ·)` is differentiable at the origin and, for every vector `w`,

`D_x u (t, 0) w = (1 - t)⁻¹ • strain w + Ω • (-w₁, w₀, 0)`,

with `Ω = ω₀ (1 - t)^(-(1 + h))`, `ω₀ = selectedRotation`, `h = SelectedPrimary.h`.

Why it matters: `strain` is symmetric (`strain_isSymmetric`) and the quarter turn is
antisymmetric (`inner_quarter_turn`), so `(1 - t)⁻¹ • strain` is the symmetric part of the
gradient of the flow at its singular point. This part alone is the gradient of the exact
solutions `field (1/2) (1/2) strain` (`residual_field_strain`) and `strainField h j`
(`residual_strainField`).

Idea of the proof: `gradient_of_coreIsBase` and `pack_eq_strain_add_rotation`. -/
theorem gradient_eq_strain_add_rotation {ν : ℝ} (hν : 0 < ν) {u : VelocityField}
    (hc : CoreIsBase ν u) :
    ∃ T : ℝ, T < 1 ∧ ∀ t : ℝ, T < t → t < 1 →
      DifferentiableAt ℝ (fun y : Space ↦ u (t, y)) 0 ∧
      ∀ w : Space, fderiv ℝ (fun y : Space ↦ u (t, y)) 0 w =
        (1 - t) ^ (-(1 : ℝ)) • strain w +
          (selectedRotation * (1 - t) ^ (-(1 + SelectedPrimary.h))) • pack (-w 1) (w 0) 0 := by
  obtain ⟨T, hT, hg⟩ := gradient_of_coreIsBase hν hc
  refine ⟨T, hT, fun t hTt ht ↦ ⟨(hg t hTt ht).1, fun w ↦ ?_⟩⟩
  rw [(hg t hTt ht).2 w, pack_eq_strain_add_rotation]

end NavierStokes.SelfSimilar
