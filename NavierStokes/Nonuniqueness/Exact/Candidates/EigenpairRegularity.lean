/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Eigenpair.GradientTail
public import NavierStokes.Nonuniqueness.Profile.Eigenpair.HessianRadial
public import NavierStokes.Nonuniqueness.Profile.LinearizedResidual
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.Symmetry
public import NavierStokes.Nonuniqueness.Profile.WholeSpaceSobolev
public import PDE.Analysis.Calculus.Hessian.MemLp
public import PDE.Analysis.Topology.Continuity
import PDE.Analysis.SpecialFunctions.Trigonometric.ChebyshevParity
public import PDE.Fluid.Incompressible.RemovableDivergence

/-!
# Regularity and integrability of the fields odd in `z`

## Motivation

Assumption 1 of arXiv:2509.25116v3 (pp. 5-6) asks that the approximate eigenfunction `v̄` has a
finite `L²` norm, is smooth away from the origin and is divergence free in the sense of
distributions. Section 4.4 pairs the eigenvalue equation with `v̄`, which needs `∇v̄`, `ξ·∇v̄`
and `Δv̄` in `L²`. Does every field that the authors' loader reads in the basis of the fields
odd in `z` (boundary set 1) have these properties?

## The idea

Such a field `v` is a finite sum of modes. A mode is a radial factor `F(r) = cos β ∑ cₘ φₘ(β)`,
with `β = arctan(r/κ)`, times a polynomial in the direction `x/|x|`. Every `φₘ` vanishes at
`β = π/2`, so `|F| ≤ C cos² β`, and `cos β ≤ κ/r`. Level 8 has the two pointwise bounds that
follow, `|v(x)| ≤ C (1+|x|)⁻²` and `|∇v(x)| ≤ C (1+|x|)⁻³`. Four steps are added here.

* `(1+|x|)⁻²` lies in `Lᵖ(ℝ³)` for every finite `p > 3/2`. So `v` and `∇v` lie in `L²`.
* Away from the origin the radius and the direction are smooth functions of the point, and `F`
  is smooth. So every mode is smooth there. The symmetry axis is not special, because the
  angular factors are polynomials in the Cartesian direction.
* `v` is continuous at the origin, and its divergence vanishes at every other point. One point
  is removable for a continuous field, so `div v = 0` in the sense of distributions.
* The first column does not vanish at the origin: `v(0) = a e_z`, where `a` is the sum of its
  radial coefficients. Subtract from each radial factor its value at the origin. A mode is then
  two centred modes plus a constant vector. A centred factor vanishes at `r = 0`, so the second
  derivatives of its mode are at most `C/|x|` near the origin and `C/|x|²` far away. Both are
  square integrable in three dimensions. The constant has no second derivatives.

With the continuity of `v`, these are the clauses of `DecayingFieldBounds`. Under them level 8
proves that `ξ·∇v`, `Δv` and the linearized residual `L_A v - λ v` lie in `L²`, for a profile
`A` that is bounded with its derivative.

## Main results

Every result holds for every coefficient array `B : CandidateCoefficients M L`, of any size `M`
by `L`. The results with a rate of decay ask for a positive scale `κ = B.scale`.

* `CandidateCoefficients.memLp_cartesianVelocity`, `memLp_two_cartesianVelocity` (scope: all
  coefficient arrays with a positive scale): `v ∈ Lᵖ(ℝ³)` for every finite `p > 3/2`, so
  `v ∈ L²(ℝ³)`.
* `CandidateCoefficients.contDiffAt_cartesianVelocity` (scope: all coefficient arrays): `v` is
  smooth at every point other than the origin.
* `CandidateCoefficients.distributionallyDivergenceFree_cartesianVelocity` (scope: all
  coefficient arrays): `div v = 0` in the sense of distributions on `ℝ³`.
* `CandidateCoefficients.memLp_fderiv_cartesianVelocity`, `memLp_two_fderiv_cartesianVelocity`
  (scope: all coefficient arrays with a positive scale): `∇v ∈ Lᵖ(ℝ³)` for every finite
  `p > 3/2`, so `∇v ∈ L²(ℝ³)`.
* `CandidateCoefficients.cartesianMeridionalMode_centered_split` (scope: all coefficient
  arrays): a meridional mode is two centred modes plus its value at the origin.
* `CandidateCoefficients.memLp_two_hessian_cartesianVelocity` (scope: all coefficient arrays
  with a positive scale): the second derivative of `v` lies in `L²(ℝ³)`.
* `CandidateCoefficients.decayingFieldBounds` (scope: all coefficient arrays with a positive
  scale): `v` satisfies `DecayingFieldBounds`.
* `CandidateCoefficients.cartesianVelocity_zero` (scope: all coefficient arrays): `v(0) = a e₃`.
* `CandidateCoefficients.cartesianVelocity_axialRotation`,
  `cartesianVelocity_equatorialReflection`, `isOddAxisymmetric_cartesianVelocity` (scope: all
  coefficient arrays): `v` is axisymmetric and odd under the reflection `z ↦ -z`, the symmetry
  class of the eigenfunction.
* `DecayingFieldBounds.const_smul` (scope: all fields, all constants): a constant multiple of a
  decaying field is one.
* `DecayingFieldBounds.add`, `DecayingFieldBounds.zero`, `DecayingFieldBounds.sum` (scope: all
  fields, all finite families): the decaying fields are closed under finite sums, so with
  `const_smul` under finite linear combinations.
* `DecayingFieldBounds.lipschitzWith_of_fderiv_bound`, `exists_lipschitzWith` (scope: all
  decaying fields): a decaying field is Lipschitz on `ℝ³`.
* `DecayingFieldBounds.exists_velocityH1`, `velocityH1`, `divergenceCLM_velocityH1`,
  `representative_velocityH1_ae`, `gradientRepresentative_velocityH1_ae` (scope: all decaying
  fields that are divergence free away from the origin): the field is a solenoidal element of
  `H¹(ℝ³)³`, whose representative is the field and whose weak gradient entries are the
  classical partial derivatives.
* `DecayingFieldBounds.gradientRepresentative_velocityH1_eq_fderiv_ae`,
  `exists_gradientRepresentative_bound`, `sqrt_sum_sq_gradientRepresentative_le` (scope: the
  same fields): the weak gradient is the classical derivative almost everywhere, for all
  entries at once; it is essentially bounded; a bound of the Frobenius norm of the classical
  derivative bounds it.

## Relations

From the folder `Profile/Eigenpair` of level 8 we use
`CandidateCoefficients.continuous_cartesianVelocity`, `differentiableAt_cartesianVelocity`,
`divergence_cartesianVelocity`, `exists_one_add_norm_sq_bound_cartesianVelocity`,
`exists_one_add_norm_sq_bound_fderiv_cartesianVelocity`,
`exists_one_add_norm_cube_bound_fderiv_cartesianVelocity`, `cartesianMeridionalMode_zero`,
`cartesianMeridionalMode_split`, `cartesianAzimuthalMode_split`,
`contDiff_physicalRadialMode_infty`, `physicalRadialMode_zero`,
`physicalRadialMode_zero_of_ne_zero`, `physicalPolarMode_zero_first`, `angularPolynomial_first`,
`contDiffAt_centered_physicalAngular`, `memLp_two_hessian_centered_physicalAngular` and
`memLp_two_hessian_physicalAngular_of_ne_zero`. From the profile layout we use
`contDiffAt_radial_smul_normalize`, `contDiff_radialAngularKernel_infty`,
`contDiff_polarAngularKernel_infty`, `contDiff_swirlAngularKernel_infty`,
`memLp_fderiv_of_one_add_norm_sq_bound` and the structure `DecayingFieldBounds`. From PDEAtlas
we use `PDE.Analysis.Radial.memLp_of_one_add_norm_pow_bound`,
`PDE.Analysis.memLp_fderiv_fderiv_add`, `PDE.Analysis.memLp_fderiv_fderiv_sum`,
`IncompressibleFlow.distributionallyDivergenceFree_of_continuous_off_countable` and, for the
derivative of a sum at the origin, `PDE.Analysis.lipschitzWith_of_fderiv_le_of_ne_zero` with
Mathlib's `norm_fderiv_le_of_lipschitz`. The element of `H¹` is level 8's
`exists_solenoidal_wholeSpace_H1_of_locallyLipschitz`. Level 8 has the same statement for each
of its layouts, proved from the layout (`FiniteRank.DecayingCoefficients.exists_velocityH1` and
its neighbours); they are special cases, proved separately there.

The symmetry follows level 8's proof for its odd finite-rank layout
(`FiniteRank.OddCoefficients.isOddAxisymmetric_cartesianVelocity`): the two layouts share the
angular polynomials, whose parities are `angularPolynomial_eval_neg` and
`angularPolynomial_derivative_eval_neg`, and the parities of the modes do not depend on the
radial profiles (`meridionalField_equatorialReflection_of_odd`,
`azimuthalField_equatorialReflection_of_odd` of PDEAtlas).

Level 8 has the same steps for its other layouts. For the profile,
`SpectralProfile.CandidateCoefficients`, they are in `Profile/Integrability.lean`,
`Smoothness.lean`, `WeakDivergence.lean`, `GradientIntegrability.lean` and
`HessianIntegrability.lean`. The profile decays like `1/|x|`, and level 8 proves `Lᵖ` for
`p > 3` only. For the finite-rank fields `FiniteRank.DecayingCoefficients` and
`FiniteRank.OddCoefficients` they are in `Profile/FiniteRank` and `Profile/FiniteRank/Odd`. The
raw eigenfunction `November.rawEigenfunction` of `Candidates/Eigenpair.lean` is a coefficient
array of this layout; `Candidates/Normalization.lean` applies these results to it.

## What stays open

Nothing here is about a number or about the normalized field: `‖v̄‖_{L²} = 1`
(`Candidates/Normalization.lean`), `⟨E^v, v̄⟩ = 0` (`Candidates/Correction.lean`) and (4.66) to
(4.69) are not proved here. `H²_loc` is not stated here in the Sobolev classes of
PDEAtlas (`Candidates/SecondOrder.lean` states it). Differentiability at the origin is not
claimed. Level 8 proves
local Lipschitz regularity there (`CandidateCoefficients.locallyLipschitz_cartesianVelocity`).
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair

open MeasureTheory Polynomial
open PDE.Analysis (memLp_fderiv_fderiv_add memLp_fderiv_fderiv_sum)
open scoped BigOperators ENNReal

/-- The Cartesian velocity of a coefficient array with a positive scale lies in `Lᵖ(ℝ³)` for
every finite `p > 3/2`. The proof uses that the field is continuous and bounded by
`C (1 + ‖x‖)⁻²`. -/
theorem CandidateCoefficients.memLp_cartesianVelocity {M L : ℕ}
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) {p : ℝ≥0∞}
    (hp : 3 / 2 < p.toReal) : MemLp B.cartesianVelocity p volume := by
  obtain ⟨C, hC, hbound⟩ := B.exists_one_add_norm_sq_bound_cartesianVelocity hscale
  exact PDE.Analysis.Radial.memLp_of_one_add_norm_pow_bound
    B.continuous_cartesianVelocity.aestronglyMeasurable hC (k := 2)
    (Filter.Eventually.of_forall hbound)
    (by rw [finrank_euclideanSpace_fin]; push_cast; linarith)

/-- **Finite energy.** The Cartesian velocity of a coefficient array with a positive scale is
square integrable on `ℝ³`. This is the clause `v̄ ∈ L²` of Assumption 1 for the raw field. It
is the case `p = 2` of `memLp_cartesianVelocity`. -/
theorem CandidateCoefficients.memLp_two_cartesianVelocity {M L : ℕ}
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) :
    MemLp B.cartesianVelocity 2 volume :=
  B.memLp_cartesianVelocity hscale (p := 2) (by norm_num)

/-- Each meridional mode of a coefficient array is smooth at every point other than the origin.
The points of the symmetry axis are included. -/
theorem CandidateCoefficients.contDiffAt_cartesianMeridionalMode {M L : ℕ}
    (B : CandidateCoefficients M L) (l : Fin L) {x : ℝ^3} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (B.cartesianMeridionalMode l) x := by
  rw [show B.cartesianMeridionalMode l = _ from funext (cartesianMeridionalMode_split B l)]
  exact (contDiffAt_radial_smul_normalize
    (contDiff_physicalRadialMode_infty B.scale l (fun m ↦ B.radial m l))
    (contDiff_radialAngularKernel_infty (angularPolynomial L l)) hx).add
    (contDiffAt_radial_smul_normalize
      (contDiff_physicalRadialMode_infty B.scale l
        (polarCoefficients (fun m ↦ B.radial m l) l))
      (contDiff_polarAngularKernel_infty (angularPolynomial L l)) hx)

/-- Each swirl mode of a coefficient array is smooth at every point other than the origin. The
points of the symmetry axis are included. -/
theorem CandidateCoefficients.contDiffAt_cartesianAzimuthalMode {M L : ℕ}
    (B : CandidateCoefficients M L) (l : Fin L) {x : ℝ^3} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (B.cartesianAzimuthalMode l) x := by
  rw [show B.cartesianAzimuthalMode l = _ from funext (cartesianAzimuthalMode_split B l)]
  exact contDiffAt_radial_smul_normalize
    (contDiff_physicalRadialMode_infty B.scale 1 (fun m ↦ B.swirl m l))
    (contDiff_swirlAngularKernel_infty (Chebyshev.U ℝ (2 * (l.val : ℤ) + 1))) hx

/-- **Smooth away from the origin.** The Cartesian velocity of every coefficient array has
every classical derivative at every point other than the origin. The points of the symmetry
axis are included. This is the clause `v̄ ∈ C^∞(ℝ³ ∖ {0})` of Assumption 1 for the raw field.
It is a finite sum of modes, and each mode is smooth there. No positive scale is needed. -/
theorem CandidateCoefficients.contDiffAt_cartesianVelocity {M L : ℕ}
    (B : CandidateCoefficients M L) {x : ℝ^3} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) B.cartesianVelocity x := by
  change ContDiffAt ℝ (⊤ : ℕ∞) (fun y ↦ ∑ l : Fin L,
    (B.cartesianMeridionalMode l y + B.cartesianAzimuthalMode l y)) x
  apply ContDiffAt.sum
  intro l _
  exact (B.contDiffAt_cartesianMeridionalMode l hx).add
    (B.contDiffAt_cartesianAzimuthalMode l hx)

/-- **Divergence free in the sense of distributions.** The Cartesian velocity of every
coefficient array is divergence free in the sense of distributions on `ℝ³`. This is the clause
`div v̄ = 0` of Assumption 1 for the raw field. The field is continuous, and its classical
divergence vanishes at every point other than the origin, so the origin is removable. No
positive scale is needed. -/
theorem CandidateCoefficients.distributionallyDivergenceFree_cartesianVelocity {M L : ℕ}
    (B : CandidateCoefficients M L) :
    IncompressibleFlow.DistributionallyDivergenceFree B.cartesianVelocity := by
  apply IncompressibleFlow.distributionallyDivergenceFree_of_continuous_off_countable
    (n := 2) (s := {0}) B.continuous_cartesianVelocity (Set.countable_singleton 0)
  · intro x hx
    exact B.differentiableAt_cartesianVelocity (by simpa only [Set.mem_singleton_iff] using hx)
  · intro x hx
    exact B.divergence_cartesianVelocity (by simpa only [Set.mem_singleton_iff] using hx)

/-- The derivative of the Cartesian velocity of a coefficient array with a positive scale lies
in `Lᵖ(ℝ³)` for every finite `p > 3/2`. The proof uses the bound `C (1 + ‖x‖)⁻²` of the
derivative. The value of `fderiv` at the origin plays no role, since one point has measure
zero. -/
theorem CandidateCoefficients.memLp_fderiv_cartesianVelocity {M L : ℕ}
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) {p : ℝ≥0∞}
    (hp : 3 / 2 < p.toReal) : MemLp (fderiv ℝ B.cartesianVelocity) p volume :=
  memLp_fderiv_of_one_add_norm_sq_bound
    (B.exists_one_add_norm_sq_bound_fderiv_cartesianVelocity hscale) hp

/-- **Finite gradient energy.** The derivative of the Cartesian velocity of a coefficient array
with a positive scale is square integrable on `ℝ³`. It is the case `p = 2` of
`memLp_fderiv_cartesianVelocity`. -/
theorem CandidateCoefficients.memLp_two_fderiv_cartesianVelocity {M L : ℕ}
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) :
    MemLp (fderiv ℝ B.cartesianVelocity) 2 volume :=
  B.memLp_fderiv_cartesianVelocity hscale (p := 2) (by norm_num)

/-- The operator norm on `ℝ^3 →L[ℝ] ℝ^3`. -/
local instance eigenpairRegularityOpNormedAddCommGroup :
    NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- The real scalar action on `ℝ^3 →L[ℝ] ℝ^3`, for the operator norm. -/
local instance eigenpairRegularityOpNormedSpace : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- The operator norm on the bilinear maps `ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ^3`, where Hessians live. -/
local instance eigenpairRegularityBilinNormedAddCommGroup :
    NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- The real scalar action on the bilinear maps `ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ^3`. -/
local instance eigenpairRegularityBilinNormedSpace :
    NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ^3) := inferInstance

/-- **The centring identity.** At every point `x`, a meridional mode is the sum of three terms.
The first two are its radial factor and its polar factor, each minus its value at radius zero,
times the angular kernels of the direction of `x`. The third is the value of the mode at the
origin. By `cartesianMeridionalMode_zero` this value is the axial vector `(∑ₘ aₘ) e₃` for the
first column and zero for every later column. -/
theorem CandidateCoefficients.cartesianMeridionalMode_centered_split {M L : ℕ}
    (B : CandidateCoefficients M L) (l : Fin L) (x : ℝ^3) :
    B.cartesianMeridionalMode l x =
      (physicalRadialMode B.scale l (fun m ↦ B.radial m l) ‖x‖ -
        physicalRadialMode B.scale l (fun m ↦ B.radial m l) 0) •
          radialAngularKernel (angularPolynomial L l) (NormedSpace.normalize x) +
      (physicalRadialMode B.scale l (polarCoefficients (fun m ↦ B.radial m l) l) ‖x‖ -
        physicalRadialMode B.scale l (polarCoefficients (fun m ↦ B.radial m l) l) 0) •
          polarAngularKernel (angularPolynomial L l) (NormedSpace.normalize x) +
      B.cartesianMeridionalMode l 0 := by
  have hsplit : B.cartesianMeridionalMode l x =
      physicalRadialMode B.scale l (fun m ↦ B.radial m l) ‖x‖ •
        radialAngularKernel (angularPolynomial L l) (NormedSpace.normalize x) +
      physicalRadialMode B.scale l (polarCoefficients (fun m ↦ B.radial m l) l) ‖x‖ •
        polarAngularKernel (angularPolynomial L l) (NormedSpace.normalize x) :=
    cartesianMeridionalMode_split B l x
  rw [hsplit, B.cartesianMeridionalMode_zero l]
  by_cases hl : l.val = 0
  · have h : physicalRadialMode B.scale l (polarCoefficients (fun m ↦ B.radial m l) l) 0 =
        -∑ m, B.radial m l :=
      physicalPolarMode_zero_first B.scale (fun m ↦ B.radial m l) l hl
    rw [hl] at h
    have h0 : physicalRadialMode B.scale 0 (fun m ↦ B.radial m l) 0 = ∑ m, B.radial m l := by
      simp [physicalRadialMode_zero]
    simp only [hl, ite_true]
    rw [angularPolynomial_first l hl, h, h0]
    ext i
    simp only [radialAngularKernel, polarAngularKernel, eval_X, derivative_X, eval_one,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, one_mul]
    ring
  · have hl' : (l : ℕ) ≠ 0 := hl
    simp only [physicalRadialMode_zero_of_ne_zero _ hl', hl, ite_false, sub_zero, add_zero]

/-- The second derivative of each meridional mode of a coefficient array with a positive scale
is square integrable on `ℝ³`. This includes the first column, whose value at the origin is not
zero. The proof centres the two radial factors and treats the value at the origin as a
constant. -/
theorem CandidateCoefficients.memLp_two_hessian_cartesianMeridionalMode {M L : ℕ}
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) (l : Fin L) :
    MemLp (fderiv ℝ (fderiv ℝ (B.cartesianMeridionalMode l))) 2 volume := by
  let c₁ : Fin M → ℝ := fun m ↦ B.radial m l
  let c₂ : Fin (M + 1) → ℝ := polarCoefficients (fun m ↦ B.radial m l) l
  let U := fun y : ℝ^3 ↦
    (physicalRadialMode B.scale l c₁ ‖y‖ - physicalRadialMode B.scale l c₁ 0) •
      radialAngularKernel (angularPolynomial L l) (NormedSpace.normalize y)
  let V := fun y : ℝ^3 ↦
    (physicalRadialMode B.scale l c₂ ‖y‖ - physicalRadialMode B.scale l c₂ 0) •
      polarAngularKernel (angularPolynomial L l) (NormedSpace.normalize y)
  have hU : ∀ᵐ x ∂volume, ContDiffAt ℝ 2 U x := by
    filter_upwards [volume.ae_ne (0 : ℝ^3)] with x hx
    exact (contDiffAt_centered_physicalAngular B.scale l c₁
      (contDiff_radialAngularKernel_infty (angularPolynomial L l)) hx).of_le (by simp)
  have hV : ∀ᵐ x ∂volume, ContDiffAt ℝ 2 V x := by
    filter_upwards [volume.ae_ne (0 : ℝ^3)] with x hx
    exact (contDiffAt_centered_physicalAngular B.scale l c₂
      (contDiff_polarAngularKernel_infty (angularPolynomial L l)) hx).of_le (by simp)
  have hconst : MemLp
      (fderiv ℝ (fderiv ℝ (fun _ : ℝ^3 ↦ B.cartesianMeridionalMode l 0))) 2 volume := by
    rw [show fderiv ℝ (fun _ : ℝ^3 ↦ B.cartesianMeridionalMode l 0) = 0 from
      fderiv_const _, fderiv_zero]
    exact MemLp.zero
  rw [show B.cartesianMeridionalMode l =
      (fun y ↦ U y + V y + B.cartesianMeridionalMode l 0) from
    funext (B.cartesianMeridionalMode_centered_split l)]
  have hsum : ∀ᵐ x ∂volume, ContDiffAt ℝ 2 (fun y ↦ U y + V y) x := by
    filter_upwards [hU, hV] with x hxU hxV
    exact hxU.add hxV
  exact memLp_fderiv_fderiv_add hsum (Filter.Eventually.of_forall fun _ ↦ contDiffAt_const)
    (memLp_fderiv_fderiv_add hU hV
      (memLp_two_hessian_centered_physicalAngular hscale l c₁
        (contDiff_radialAngularKernel_infty (angularPolynomial L l)))
      (memLp_two_hessian_centered_physicalAngular hscale l c₂
        (contDiff_polarAngularKernel_infty (angularPolynomial L l)))) hconst

/-- The second derivative of each swirl mode of a coefficient array with a positive scale is
square integrable on `ℝ³`. The radial factor of a swirl mode vanishes at the origin. -/
theorem CandidateCoefficients.memLp_two_hessian_cartesianAzimuthalMode {M L : ℕ}
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) (l : Fin L) :
    MemLp (fderiv ℝ (fderiv ℝ (B.cartesianAzimuthalMode l))) 2 volume := by
  rw [show B.cartesianAzimuthalMode l = _ from funext (cartesianAzimuthalMode_split B l)]
  exact memLp_two_hessian_physicalAngular_of_ne_zero hscale (l := 1) one_ne_zero
    (fun m ↦ B.swirl m l)
    (contDiff_swirlAngularKernel_infty (Chebyshev.U ℝ (2 * (l.val : ℤ) + 1)))

/-- **Square integrable second derivatives.** The second derivative of the Cartesian velocity
of a coefficient array with a positive scale is square integrable on `ℝ³`. Section 4.4 needs
`Δv̄ ∈ L²`, and level 8 gets the Laplacian from this clause
(`DecayingFieldBounds.memLp_two_laplacian`). The field is a finite sum of modes that are twice
continuously differentiable away from the origin, and the second derivative of each mode is
square integrable. -/
theorem CandidateCoefficients.memLp_two_hessian_cartesianVelocity {M L : ℕ}
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) :
    MemLp (fderiv ℝ (fderiv ℝ B.cartesianVelocity)) 2 volume := by
  change MemLp (fderiv ℝ (fderiv ℝ (fun y ↦ ∑ l : Fin L,
    (B.cartesianMeridionalMode l y + B.cartesianAzimuthalMode l y)))) 2 volume
  apply memLp_fderiv_fderiv_sum (s := Finset.univ)
    (U := fun l y ↦ B.cartesianMeridionalMode l y + B.cartesianAzimuthalMode l y)
  · filter_upwards [volume.ae_ne (0 : ℝ^3)] with x hx
    intro l _
    exact ((B.contDiffAt_cartesianMeridionalMode l hx).add
      (B.contDiffAt_cartesianAzimuthalMode l hx)).of_le (by simp)
  · intro l _
    apply memLp_fderiv_fderiv_add
    · filter_upwards [volume.ae_ne (0 : ℝ^3)] with x hx
      exact (B.contDiffAt_cartesianMeridionalMode l hx).of_le (by simp)
    · filter_upwards [volume.ae_ne (0 : ℝ^3)] with x hx
      exact (B.contDiffAt_cartesianAzimuthalMode l hx).of_le (by simp)
    · exact B.memLp_two_hessian_cartesianMeridionalMode hscale l
    · exact B.memLp_two_hessian_cartesianAzimuthalMode hscale l

/-- **The bounds of a decaying field.** The Cartesian velocity of a coefficient array with a
positive scale satisfies `DecayingFieldBounds`. It is continuous and square integrable. Its
derivative is bounded by `C (1 + ‖x‖)⁻³`. It is twice continuously differentiable at every
point other than the origin. Its second derivative is square integrable. With
`memLp_two_linearizedVelocityResidual` of level 8, its linearized residual at a profile with
`BaseFieldBounds` then lies in `L²`, for every real number in the place of the eigenvalue. -/
theorem CandidateCoefficients.decayingFieldBounds {M L : ℕ} (B : CandidateCoefficients M L)
    (hscale : 0 < B.scale) : DecayingFieldBounds B.cartesianVelocity where
  continuous := B.continuous_cartesianVelocity
  memLp_two := B.memLp_two_cartesianVelocity hscale
  fderiv_bound := B.exists_one_add_norm_cube_bound_fderiv_cartesianVelocity hscale
  contDiffAt hx := (B.contDiffAt_cartesianVelocity hx).of_le (by simp)
  memLp_two_hessian := B.memLp_two_hessian_cartesianVelocity hscale

/-- **The value at the origin.** The Cartesian velocity of every coefficient array is
`a e₃` at the origin, where `a` is the sum of the radial coefficients of the first column
(`originAxialCoefficient`). The later columns and the swirl vanish there. -/
theorem CandidateCoefficients.cartesianVelocity_zero {M L : ℕ} (B : CandidateCoefficients M L) :
    B.cartesianVelocity 0 =
      B.originAxialCoefficient • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  have haz (l : Fin L) : B.cartesianAzimuthalMode l 0 = 0 := by
    simp [cartesianAzimuthalMode, PDE.FDeriv.Spherical.azimuthalField]
  simp only [cartesianVelocity, originAxialCoefficient, B.cartesianMeridionalMode_zero, haz,
    add_zero]
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [ite_smul, zero_smul]

/-! ### The symmetry class -/

open PDE.CoordinateSystems (axialRotation equatorialReflection) in
open PDE.FDeriv.Spherical in
/-- The field of a coefficient array is equivariant under rotations about the axis. -/
theorem CandidateCoefficients.cartesianVelocity_axialRotation {M L : ℕ}
    (B : CandidateCoefficients M L) (θ : ℝ) (x : ℝ^3) :
    B.cartesianVelocity (axialRotation θ x) = axialRotation θ (B.cartesianVelocity x) := by
  simp only [CandidateCoefficients.cartesianVelocity, CandidateCoefficients.cartesianMeridionalMode,
    CandidateCoefficients.cartesianAzimuthalMode, map_sum, map_add, meridionalField_axialRotation,
    azimuthalField_axialRotation]

open PDE.CoordinateSystems (axialRotation equatorialReflection) in
open PDE.FDeriv.Spherical in
/-- The field of a coefficient array changes sign under the equatorial reflection. -/
theorem CandidateCoefficients.cartesianVelocity_equatorialReflection {M L : ℕ}
    (B : CandidateCoefficients M L) (x : ℝ^3) :
    B.cartesianVelocity (equatorialReflection x) =
      -equatorialReflection (B.cartesianVelocity x) := by
  simp only [CandidateCoefficients.cartesianVelocity, map_sum, map_add, ← Finset.sum_neg_distrib,
    neg_add]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [CandidateCoefficients.cartesianMeridionalMode, CandidateCoefficients.cartesianAzimuthalMode,
    meridionalField_equatorialReflection_of_odd (angularPolynomial_eval_neg L l)
      (angularPolynomial_derivative_eval_neg L l) x,
    azimuthalField_equatorialReflection_of_odd
      (PDE.Analysis.eval_neg_chebyshevU_two_mul_add_one l.val) x]

/-- **The field of every coefficient array of this layout is odd axisymmetric**: axisymmetric
and odd under the reflection `z ↦ -z`, the symmetry class of `v` in Section 4.1 (p. 28). -/
theorem CandidateCoefficients.isOddAxisymmetric_cartesianVelocity {M L : ℕ}
    (B : CandidateCoefficients M L) : Nonuniqueness.IsOddAxisymmetric B.cartesianVelocity :=
  Nonuniqueness.IsOddAxisymmetric.of_forall B.cartesianVelocity_axialRotation
    B.cartesianVelocity_equatorialReflection

end NavierStokes.SpectralProfile.Eigenpair

namespace NavierStokes.SpectralProfile

open MeasureTheory

-- The operator norms on `ℝ^3 →L[ℝ] ℝ^3` and on the bilinear maps, as in the namespace above.
attribute [local instance] Eigenpair.eigenpairRegularityOpNormedAddCommGroup
  Eigenpair.eigenpairRegularityOpNormedSpace Eigenpair.eigenpairRegularityBilinNormedAddCommGroup
  Eigenpair.eigenpairRegularityBilinNormedSpace

/-- **A constant multiple of a decaying field is a decaying field**, for all fields and all
constants. This is how the bounds of a raw field pass to the normalized one. -/
theorem DecayingFieldBounds.const_smul {v : ℝ^3 → ℝ^3} (hv : DecayingFieldBounds v) (c : ℝ) :
    DecayingFieldBounds (fun x ↦ c • v x) where
  continuous := hv.continuous.const_smul c
  memLp_two := hv.memLp_two.const_smul c
  fderiv_bound := by
    obtain ⟨C, hC, h⟩ := hv.fderiv_bound
    refine ⟨|c| * C, mul_nonneg (abs_nonneg c) hC, fun x ↦ ?_⟩
    have hfd : fderiv ℝ (fun y ↦ c • v y) x = c • fderiv ℝ v x :=
      congrFun (fderiv_const_smul_field (f := v) c) x
    rw [hfd, norm_smul, Real.norm_eq_abs, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h x) (abs_nonneg c)
  contDiffAt hx := (hv.contDiffAt hx).const_smul c
  memLp_two_hessian := by
    have h : fderiv ℝ (fderiv ℝ (fun y ↦ c • v y)) = c • fderiv ℝ (fderiv ℝ v) := by
      rw [show (fun y ↦ c • v y) = c • v from rfl, fderiv_const_smul_field,
        fderiv_const_smul_field]
    rw [h]
    exact hv.memLp_two_hessian.const_smul c

/-- The zero field is a decaying field. -/
theorem DecayingFieldBounds.zero : DecayingFieldBounds (fun _ : ℝ^3 ↦ (0 : ℝ^3)) where
  continuous := continuous_const
  memLp_two := MemLp.zero'
  fderiv_bound := ⟨0, le_rfl, fun x ↦ by simp⟩
  contDiffAt _ := contDiffAt_const
  memLp_two_hessian := by
    have h : fderiv ℝ (fderiv ℝ fun _ : ℝ^3 ↦ (0 : ℝ^3)) = fun _ ↦ 0 := by
      funext x
      simp
    rw [h]
    exact MemLp.zero'

/-- **A decaying field is Lipschitz on `ℝ³`**, for all decaying fields, with the constant `C` of
a bound `‖∇v(x)‖ ≤ C (1 + |x|)⁻³`: the field is continuous, differentiable away from the
origin, and its derivative is at most `C` there. -/
theorem DecayingFieldBounds.lipschitzWith_of_fderiv_bound {v : ℝ^3 → ℝ^3}
    (hv : DecayingFieldBounds v) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : ℝ^3, ‖fderiv ℝ v x‖ ≤ C / (1 + ‖x‖) ^ 3) : LipschitzWith C.toNNReal v :=
  PDE.Analysis.lipschitzWith_of_fderiv_le_of_ne_zero hv.continuous
    (fun z hz ↦ (hv.contDiffAt hz).differentiableAt (by norm_num)) fun z _ ↦ (h z).trans (by
      rw [Real.coe_toNNReal _ hC]
      exact div_le_self hC (one_le_pow₀ (by linarith [norm_nonneg z])))

/-- A decaying field is Lipschitz on `ℝ³`, with some constant. -/
theorem DecayingFieldBounds.exists_lipschitzWith {v : ℝ^3 → ℝ^3} (hv : DecayingFieldBounds v) :
    ∃ K, LipschitzWith K v := by
  obtain ⟨C, hC, h⟩ := hv.fderiv_bound
  exact ⟨_, hv.lipschitzWith_of_fderiv_bound hC h⟩

/-- **The sum of two decaying fields is a decaying field**, for all fields. Away from the origin
the derivative of the sum is the sum of the derivatives. The sum is Lipschitz with the sum of
the two constants, which bounds its derivative at the origin, where neither field has to be
differentiable. -/
theorem DecayingFieldBounds.add {u v : ℝ^3 → ℝ^3} (hu : DecayingFieldBounds u)
    (hv : DecayingFieldBounds v) : DecayingFieldBounds (fun x ↦ u x + v x) where
  continuous := hu.continuous.add hv.continuous
  memLp_two := hu.memLp_two.add hv.memLp_two
  fderiv_bound := by
    obtain ⟨C₁, hC₁, h₁⟩ := hu.fderiv_bound
    obtain ⟨C₂, hC₂, h₂⟩ := hv.fderiv_bound
    have hC := add_nonneg hC₁ hC₂
    have hdu {x : ℝ^3} (hx : x ≠ 0) : DifferentiableAt ℝ u x :=
      (hu.contDiffAt hx).differentiableAt (by norm_num)
    have hdv {x : ℝ^3} (hx : x ≠ 0) : DifferentiableAt ℝ v x :=
      (hv.contDiffAt hx).differentiableAt (by norm_num)
    have hsum (x : ℝ^3) (hx : x ≠ 0) :
        ‖fderiv ℝ (fun y ↦ u y + v y) x‖ ≤ (C₁ + C₂) / (1 + ‖x‖) ^ 3 := by
      rw [fderiv_fun_add (hdu hx) (hdv hx), add_div]
      exact (norm_add_le _ _).trans (add_le_add (h₁ x) (h₂ x))
    refine ⟨C₁ + C₂, hC, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · have h0 := norm_fderiv_le_of_lipschitz ℝ ((hu.lipschitzWith_of_fderiv_bound hC₁ h₁).add
        (hv.lipschitzWith_of_fderiv_bound hC₂ h₂)) (x₀ := x)
      rw [NNReal.coe_add, Real.coe_toNNReal _ hC₁, Real.coe_toNNReal _ hC₂] at h0
      simpa [hx] using h0
    · exact hsum x hx
  contDiffAt hx := (hu.contDiffAt hx).add (hv.contDiffAt hx)
  memLp_two_hessian :=
    PDE.Analysis.memLp_fderiv_fderiv_add
      (by filter_upwards [volume.ae_ne (0 : ℝ^3)] with x hx using hu.contDiffAt hx)
      (by filter_upwards [volume.ae_ne (0 : ℝ^3)] with x hx using hv.contDiffAt hx)
      hu.memLp_two_hessian hv.memLp_two_hessian

/-- **A finite sum of decaying fields is a decaying field**, for all finite families. With
`const_smul` this covers every finite linear combination, such as the image of a finite-rank
map. -/
theorem DecayingFieldBounds.sum {ι : Type*} (s : Finset ι) {φ : ι → ℝ^3 → ℝ^3}
    (h : ∀ j ∈ s, DecayingFieldBounds (φ j)) : DecayingFieldBounds (fun x ↦ ∑ j ∈ s, φ j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using DecayingFieldBounds.zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-! ### Decaying fields as elements of `H¹(ℝ³)³` -/

section SobolevElement

open SobolevSpace SobolevSpace.GraphSpace PDE
open scoped Sobolev SobolevSpace.WholeSpaceHilbert

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))

variable {v : ℝ^3 → ℝ^3}

/-- **A decaying field that is divergence free away from the origin is a solenoidal element of
`H¹(ℝ³)³`**, for all such fields: there is `Φ ∈ H¹(ℝ³)³` with zero weak divergence whose
representative is the field and whose weak gradient entries are the classical partial
derivatives. The field is Lipschitz, so level 8's construction for locally Lipschitz fields
applies. -/
theorem DecayingFieldBounds.exists_velocityH1 (hv : DecayingFieldBounds v)
    (hdiv : ∀ {x : ℝ^3}, x ≠ 0 → PDE.divergence v x = 0) :
    ∃ Φ : H, Stationary.divergenceCLM Φ = 0 ∧
      Stationary.representative Φ =ᵐ[volume] v ∧
      ∀ i j, (fun x ↦ Stationary.gradientRepresentative Φ x i j) =ᵐ[volume]
        PDE.partialDeriv j (fun x ↦ v x i) := by
  obtain ⟨K, hK⟩ := hv.exists_lipschitzWith
  obtain ⟨U, hbase, hgrad, hdiv'⟩ := exists_solenoidal_wholeSpace_H1_of_locallyLipschitz
    hK.locallyLipschitz (fun hx ↦ (hv.contDiffAt hx).differentiableAt (by norm_num)) hdiv
    hv.memLp_two hv.memLp_two_fderiv
  refine ⟨WithLp.toLp 2 U, ?_, ?_, fun i j ↦ ?_⟩
  · rw [Stationary.divergenceCLM_apply]
    have h : negativeDivergence U = -∑ j, wkpCoordinateCLM (singleDerivIndex 3 j) (U j) := rfl
    rw [hdiv', eq_comm, neg_eq_zero] at h
    exact h
  · have h : ∀ᵐ x ∂volume, ∀ i, baseRepresentative (U i) x = v x i := by
      simpa only [domainMeasure, Measure.restrict_univ] using ae_all_iff.mpr hbase
    filter_upwards [h] with x hx
    ext i
    exact hx i
  · have h := hgrad i j
    simp only [domainMeasure, Measure.restrict_univ] at h
    exact h

/-- The solenoidal element of `H¹(ℝ³)³` of a decaying field that is divergence free away from
the origin. -/
def DecayingFieldBounds.velocityH1 (hv : DecayingFieldBounds v)
    (hdiv : ∀ {x : ℝ^3}, x ≠ 0 → PDE.divergence v x = 0) : H :=
  (hv.exists_velocityH1 hdiv).choose

/-- The `H¹` element of a decaying field is solenoidal. -/
theorem DecayingFieldBounds.divergenceCLM_velocityH1 (hv : DecayingFieldBounds v)
    (hdiv : ∀ {x : ℝ^3}, x ≠ 0 → PDE.divergence v x = 0) :
    Stationary.divergenceCLM (hv.velocityH1 hdiv) = 0 :=
  (hv.exists_velocityH1 hdiv).choose_spec.1

/-- The representative of the `H¹` element of a decaying field is the field. -/
theorem DecayingFieldBounds.representative_velocityH1_ae (hv : DecayingFieldBounds v)
    (hdiv : ∀ {x : ℝ^3}, x ≠ 0 → PDE.divergence v x = 0) :
    Stationary.representative (hv.velocityH1 hdiv) =ᵐ[volume] v :=
  (hv.exists_velocityH1 hdiv).choose_spec.2.1

/-- The weak gradient entries of the `H¹` element of a decaying field are the classical partial
derivatives. -/
theorem DecayingFieldBounds.gradientRepresentative_velocityH1_ae (hv : DecayingFieldBounds v)
    (hdiv : ∀ {x : ℝ^3}, x ≠ 0 → PDE.divergence v x = 0) (i j : Fin 3) :
    (fun x ↦ Stationary.gradientRepresentative (hv.velocityH1 hdiv) x i j) =ᵐ[volume]
      PDE.partialDeriv j (fun x ↦ v x i) :=
  (hv.exists_velocityH1 hdiv).choose_spec.2.2 i j

/-- **The weak gradient of the `H¹` element of a decaying field is the classical derivative**,
almost everywhere and for all entries at once: `(∇Φ)ₖᵢ(x) = (∇v(x) eᵢ)ₖ`. -/
theorem DecayingFieldBounds.gradientRepresentative_velocityH1_eq_fderiv_ae
    (hv : DecayingFieldBounds v) (hdiv : ∀ {x : ℝ^3}, x ≠ 0 → PDE.divergence v x = 0) :
    ∀ᵐ x ∂(volume : Measure (ℝ^3)), ∀ k i,
      Stationary.gradientRepresentative (hv.velocityH1 hdiv) x k i =
        fderiv ℝ v x (EuclideanSpace.single i 1) k := by
  filter_upwards [ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun i ↦
      hv.gradientRepresentative_velocityH1_ae hdiv k i, volume.ae_ne (0 : ℝ^3)] with x hx hx0 k i
  rw [hx k i]
  exact (partialDeriv_apply i k ((hv.contDiffAt hx0).differentiableAt (by norm_num))).symm

/-- **The weak gradient of the `H¹` element of a decaying field is essentially bounded**, for
all decaying fields: every entry is at most a bound of the classical derivative. -/
theorem DecayingFieldBounds.exists_gradientRepresentative_bound (hv : DecayingFieldBounds v)
    (hdiv : ∀ {x : ℝ^3}, x ≠ 0 → PDE.divergence v x = 0) :
    ∃ C : ℝ, ∀ᵐ x ∂(volume : Measure (ℝ^3)), ∀ k i,
      |Stationary.gradientRepresentative (hv.velocityH1 hdiv) x k i| ≤ C := by
  obtain ⟨C, hC, h⟩ := hv.fderiv_bound
  refine ⟨C, (hv.gradientRepresentative_velocityH1_eq_fderiv_ae hdiv).mono fun x hx k i ↦ ?_⟩
  rw [hx k i]
  calc |fderiv ℝ v x (EuclideanSpace.single i 1) k|
      ≤ ‖fderiv ℝ v x (EuclideanSpace.single i 1)‖ :=
        (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le _ k)
    _ ≤ ‖fderiv ℝ v x‖ * ‖(EuclideanSpace.single i 1 : ℝ^3)‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ v x‖ := by rw [PiLp.norm_single, norm_one, mul_one]
    _ ≤ C / (1 + ‖x‖) ^ 3 := h x
    _ ≤ C := div_le_self hC (one_le_pow₀ (by linarith [norm_nonneg x]))

/-- **A bound of the Frobenius norm of the classical derivative bounds the weak gradient**, for
all decaying fields: if `(∑ᵢ |∇v(x) eᵢ|²)^{1/2} ≤ ρ` away from the origin, the Frobenius norm of
the weak gradient of the `H¹` element is at most `ρ` almost everywhere. -/
theorem DecayingFieldBounds.sqrt_sum_sq_gradientRepresentative_le (hv : DecayingFieldBounds v)
    (hdiv : ∀ {x : ℝ^3}, x ≠ 0 → PDE.divergence v x = 0) {ρ : ℝ}
    (h : ∀ x : ℝ^3, x ≠ 0 →
      √(∑ i : Fin 3, ‖fderiv ℝ v x (EuclideanSpace.single i 1)‖ ^ 2) ≤ ρ) :
    ∀ᵐ x ∂(volume : Measure (ℝ^3)),
      √(∑ k, ∑ i, Stationary.gradientRepresentative (hv.velocityH1 hdiv) x k i ^ 2) ≤ ρ := by
  filter_upwards [hv.gradientRepresentative_velocityH1_eq_fderiv_ae hdiv,
    volume.ae_ne (0 : ℝ^3)] with x hx hx0
  refine le_of_eq_of_le (congrArg Real.sqrt ?_) (h x hx0)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hx k i]

end SobolevElement

end NavierStokes.SpectralProfile
