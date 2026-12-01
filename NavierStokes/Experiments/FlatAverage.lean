/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Experiments.Axisymmetry
import NavierStokes.Experiments.FlatCut
import Questions.NavierStokes

/-!
# The angular average of a force that is flat at the singular point

## Motivation

How much does the force of the blowup change when it is replaced by its mean over the rotations
about the vertical axis, and does the smallness of that change decide whether the new flow blows
up? This is a case of question `perturbation` (Hou's first question: if the force or the
starting velocity is changed a little, does the fluid still blow up?) and of the thought
experiment `perturb` of the site (perturb the force or the datum), in the form "angular average
of the force".

Theorem 1.1 gives, for every viscosity `ν > 0`, a smooth force `f` of compact support in positive
time and a flow from rest whose speed is unbounded as `t ↑ 1`. For the flows of
`NavierStokesR3.breakdown_refined` the force is flat at the singular point `(t, x) = (1, 0)`:
all its derivatives vanish there (`NavierStokes.FlatAt`, the field `force_flat` of
`NavierStokesR3.RefinedProperties`). The experiment replaces the force by its mean over the
rotations about the vertical axis (`NavierStokes.Experiments.Axisymmetry.angularAverage`). It
says: "the two forces differ by a function that is flat at the singular point". This file proves
that sentence, for every smooth field on space-time that is flat at a point of the time axis.
For the flows whose force oscillates in the angle it proves that this function is not zero near
the singular point. It proves nothing about a flow for the averaged force.

## The idea

A rotation about the vertical axis is an isometry of space-time that fixes every point of the
time axis. So the derivatives of a rotated field at a point of the axis have the norms of the
derivatives of the field at the same point, and a rotated field is flat there if the field is.
The angular average is the mean of the rotated fields over the angle. For a smooth field one can
differentiate under the integral sign: every derivative of the average is the mean of that
derivative of the rotated fields, so its norm is at most the largest norm of the derivative of
the field on the circle through the point. Hence the average of a field that is flat at a point
of the time axis is flat there, and so is the difference of the field and its average. Taylor's
inequality then bounds every derivative of the difference, near the point, by every power of the
distance to the point.

The average commutes with the rotations. So the average of an average is that average, and the
difference of a field and its average has average zero. A field that commutes with the rotations
has the same radial component at all angles of a horizontal circle. So where the radial
components of the force at two angles differ, those of the difference differ by the same amount:
the oscillation of the force in the angle, which the quantitative form of Theorem 1.1 gives in
every late band, is an oscillation of the difference. This gives a lower bound for the
difference at points that tend to the singular point. A field that is flat at a point and has
such lower bounds near it is of no Gevrey class there.

The steps are `norm_iteratedFDeriv_rotate` and `flatAt_rotate_iff` (one rotation),
`iteratedFDeriv_angularAverage` and `norm_iteratedFDeriv_angularAverage_le` (the derivatives of
the average), `flatAt_angularAverage` and `exists_sub_angularAverage_le` (flatness and the
bounds), `angularAverage_sub_angularAverage` (average zero), `radialComponent_point_eq` and
`oscillates_sub_angularAverage` (the oscillation).

Notation. `R_φ = CylindricalResidual.frame φ` is the rotation by the angle `φ` about the vertical
axis. `rotate φ f` is the rotated field `(t, x) ↦ R_φ (f (t, R_{-φ} x))`, and `A f` stands for
`angularAverage f`, the field `(t, x) ↦ (2π)⁻¹ ∫₀^{2π} rotate φ f (t, x) dφ`. Space-time is
`ℝ × ℝ³` with the norm `max (|t|, ‖x‖)`. `Dᵏ g` is the Fréchet derivative of order `k` of `g` in
`(t, x)` together, with the operator norm. The circle through `(t, x)` is the set of the points
`(t, R_φ x)`, `φ` real. The time axis is the set of the points `(t, 0)`. Every rotation fixes
them.

## Main results

One rotation, for every field `f` (no smoothness is assumed), every angle and every point:

* **definition** `NavierStokes.Experiments.FlatAverage.axisRotation`: `axisRotation φ` is the
  map `(t, x) ↦ (t, R_φ x)` as a linear isometry equivalence of space-time.
* **general lemma** `NavierStokes.Experiments.FlatAverage.norm_iteratedFDeriv_rotate`:
  `‖Dᵏ (rotate φ f) (t, x)‖ = ‖Dᵏ f (t, R_{-φ} x)‖` for every `k`.
* **general lemma** `NavierStokes.Experiments.FlatAverage.flatAt_rotate_iff`: `rotate φ f` is flat
  at `(t, x)` if and only if `f` is flat at `(t, R_{-φ} x)`. `flatAt_rotate`: if `f` is flat at
  `(t, 0)`, so is `rotate φ f`. `flatAt_sub_rotate`: if `f` is smooth and flat at `(t, 0)`, so
  is `f - rotate φ f`.

The average, for every smooth field `f` on space-time (`ContDiff ℝ ∞ f`, with no condition on
the support):

* **general lemma** `NavierStokes.Experiments.FlatAverage.iteratedFDeriv_angularAverage`:
  `Dᵏ (A f) z = (2π)⁻¹ ∫₀^{2π} Dᵏ (rotate φ f) z dφ` for every order `k` and every point `z`.
  The derivatives of the average are the averages of the derivatives.
* **general lemma** `NavierStokes.Experiments.FlatAverage.norm_iteratedFDeriv_angularAverage_le`: if
  `‖Dᵏ f‖ ≤ C` on the circle through `z`, then `‖Dᵏ (A f) z‖ ≤ C`.
* **general lemma** `NavierStokes.Experiments.FlatAverage.flatAt_angularAverage_of_orbit`: if `f` is
  flat at every point of the circle through `(t, x)`, then `A f` is flat at `(t, x)`.
* **general lemma** `NavierStokes.Experiments.FlatAverage.flatAt_angularAverage`: if `f` is flat at
  `(t, 0)`, so is `A f`.
* **general lemma** `NavierStokes.Experiments.FlatAverage.flatAt_sub_angularAverage`: if `f` is flat
  at `(t, 0)`, so is `f - A f`. `exists_sub_angularAverage_le`: then for all `k` and `m` there is
  `ρ > 0` with `‖Dᵏ (f - A f) z‖ ≤ ‖z - (t, 0)‖ᵐ` for `‖z - (t, 0)‖ < ρ`. The radius depends on
  `k`, `m` and `f`. It is not computed.
* **general lemma** `NavierStokes.Experiments.FlatAverage.angularAverage_eq_zero`: `A f` vanishes at
  every time at which `f` vanishes. This holds for every field.
* **general lemma** `NavierStokes.Experiments.FlatAverage.angularAverage_angularAverage`:
  `A (A f) = A f`, for every field. `angularAverage_sub_angularAverage`: for a continuous field `f`,
  the change `f - A f` has angular average zero. So for a smooth `f` that is flat at `(t, 0)`, the
  change is a field of angular average zero that is flat at `(t, 0)`.

The force. The flows with `RefinedProperties` are a family inside the flows of Theorem 1.1:

* **family** `NavierStokes.Experiments.FlatAverage.angularAverage_of_refined`: let `(u, p, f)`
  have the properties of Theorem 1.1 at a viscosity `ν` and `RefinedProperties`. Then `A f` is
  smooth, has compact support in positive time, commutes with every rotation about the vertical
  axis, vanishes at the times `t < 1 - 2^(-5 × 10⁶⁹)` and is flat at `(1, 0)`.
* **family** `NavierStokes.Experiments.FlatAverage.sub_angularAverage_of_refined`: for the same
  fields, `f - A f` is flat at `(1, 0)`, its angular average vanishes, and for all `k` and `m`
  there is `ρ > 0` with `‖Dᵏ (f - A f) z‖ ≤ ‖z - (1, 0)‖ᵐ` for `‖z - (1, 0)‖ < ρ`.
* **family** `NavierStokes.Experiments.FlatAverage.flat_change_not_decisive`: for the same
  fields and `ν > 0`, the force also differs by a field that is flat at `(1, 0)` from the zero
  force, which has the rest solution, and from every rotated force `rotate φ f`, which has no
  global smooth solution from rest with uniformly bounded kinetic energy.
* **construction** `NavierStokes.Experiments.FlatAverage.exists_schedule_angularAverage`: the
  hypotheses hold for named fields. There is a schedule `a` such that for every `ν > 0` and
  every force that gives `scheduleVelocity ν a`, `schedulePressure ν a` the properties of
  Theorem 1.1, the force has no global smooth solution from rest with uniformly bounded kinetic
  energy and the conclusions of `angularAverage_of_refined` and `sub_angularAverage_of_refined`
  hold.

The change is not zero, for the flows with `NavierStokesR3.QuantitativeProperties ν a₀ C`. The
flows of `NavierStokesR3.breakdown_quantitative` have these properties:

* **general lemma** `NavierStokes.Experiments.FlatAverage.radialComponent_point_eq`: a field that
  commutes with the rotations about the vertical axis has the same radial component at all angles of
  a horizontal circle in the plane `z = 0`.
* **general lemma** `NavierStokes.Experiments.FlatAverage.oscillates_sub_angularAverage`: if a field
  `f` oscillates in the angle in a band (`NavierStokes.GappedFlow.Oscillates`), so does `f - A f`,
  at the same points and with the same constant. No smoothness is assumed.
* **family** `NavierStokes.Experiments.FlatAverage.exists_le_norm_sub_angularAverage`: there are
  `0 < h ≤ 1/1000`, `C₀ > 0` and `n₁` such that for every band `n ≥ n₁` there is a point `z` with
  `0 < t < 1` and `‖z - (1, 0)‖ ≤ C₀ 2^(-(1/2 - h) n)` at which
  `‖f z - A f z‖ ≥ √ν exp (-(C + 1) n²)`. `exists_angularAverage_ne`: so `A f` is not `f` at a
  point with `0 < t < 1`.
* **family** `NavierStokes.Experiments.FlatAverage.sub_angularAverage_not_gevrey`: if the flow
  also has the properties of Theorem 1.1, `f - A f` is of no Gevrey class near `(1, 0)` and is
  not real-analytic there. So it vanishes on no neighbourhood of the singular point.
* **construction** `NavierStokes.Experiments.FlatAverage.exists_schedule_angularAverage_ne`: for
  the named fields and every admissible force, the change is flat at `(1, 0)`, of no Gevrey
  class there, and has the lower bound in the bands and the upper bounds
  `‖Dᵏ (f - A f) z‖ ≤ ‖z - (1, 0)‖ᵐ`.

## Relations

* Uses, of `NavierStokes.Experiments.Axisymmetry`: the definitions `rotate`, `angularAverage`
  and `frameEquiv`; `NavierStokes.Experiments.Axisymmetry.angularAverage_frame` (the average of
  every field commutes with the rotations), `angularAverage_of_equivariant`,
  `angularAverage_contDiff`, `compactPositiveTimeSupport_angularAverage`, `rotate_contDiff`,
  `rotate_eq_zero`, `rotate_eq_iff`, and
  `NavierStokes.Experiments.Axisymmetry.candidate_rotate` (the rotated flow is a flow of
  Theorem 1.1 for the rotated force).
* Uses `NavierStokes.Experiments.FlatCut.exists_norm_iteratedFDeriv_le` (Taylor's inequality for
  the derivatives of a flat function) and `NavierStokes.Experiments.Shift.rest_unique` (the zero
  force has the rest solution).
* Uses, of the older libraries: `NavierStokes.SmoothParameterIntegral.iteratedFDeriv_integral`
  and `NavierStokes.ParametricRephase.parameterJet_contDiffOn` (differentiation under the
  integral sign); `NavierStokesR3.breakdown_quantitative`,
  `NavierStokesR3.QuantitativeProperties.force_oscillation` and the field `refined` of
  `NavierStokesR3.QuantitativeProperties`; `NavierStokes.GappedFlow.Oscillates.exists_norm_ge`,
  `NavierStokes.GappedFlow.lowerOnBands_of_oscillates`,
  `NavierStokes.ForceGevrey.norm_sub_singular_le_pow` and
  `NavierStokes.StageWindow.not_gevreyAt_of_point_lower` (from an oscillation in the bands to a
  lower bound near the singular point and to the exclusion of the Gevrey classes).
* Inside the module: `flatAt_angularAverage` is the case of `flatAt_angularAverage_of_orbit` in
  which the circle is one point of the time axis, and that theorem is the case `C = 0` of
  `norm_iteratedFDeriv_angularAverage_le`. `sub_angularAverage_of_refined` is
  `flatAt_sub_angularAverage`, `angularAverage_sub_angularAverage` and
  `exists_sub_angularAverage_le` for the force of a flow. `exists_angularAverage_ne` is a
  corollary of `exists_le_norm_sub_angularAverage`. `exists_schedule_angularAverage` and
  `exists_schedule_angularAverage_ne` are the instances of the theorems on the force for the
  fields of `NavierStokesR3.breakdown_quantitative`.
* `NavierStokes.Experiments.FlatCut.exists_cutForce_close` is the same kind of statement for
  another change of the force, the cut in a ball of radius `r` around the singular point: there
  the change is at most `rᵐ` in every derivative of an order `j ≤ k`. Both rest on the flatness
  of the force at the singular point. `flat_change_not_decisive` says what such a statement
  does not decide.
* No module imports this one.

## What stays open

* Nothing about a flow for the averaged force near the singular time. No solution for `A f`
  that reaches the singular time of the flow is constructed, and its behaviour near that time
  is not established. For the flows with the refined properties `A f` vanishes at the early
  times at which the force does, and there the fluid at rest is a smooth solution. It is not
  proved that `A f` is not the zero force.
  `NavierStokes.Experiments.Axisymmetry.axisymmetric_of_angularAverage` says that a flow that is
  smooth on a slab with slices supported in one compact set, whose residual is an angular
  average and whose datum is axisymmetric, is axisymmetric. It does not say that such a flow
  exists.
* The lower bound is proved for the flows with `QuantitativeProperties` only, and for the values
  of the change, not for its derivatives. For the flows of `NavierStokesR3.breakdown_refined`
  it is not proved that `A f` differs from `f`. The two bounds are far apart: the lower bound
  `√ν exp (-(C + 1) n²)` in band `n` decays faster than every power of the distance
  `C₀ 2^(-(1/2 - h) n)`. The lower bound is for a velocity and a pressure with
  `QuantitativeProperties`, for instance those of the construction. For the same velocity with
  another pressure nothing is proved here. The size of the difference away from the singular
  point is not estimated.
* The sentence does not single out the angular average, and it does not decide what the flow
  of the averaged force does. The difference of two smooth fields that are flat at a point is
  flat there (`flatAt_sub`). The force is flat at `(1, 0)`. So it also differs by a field that
  is flat at `(1, 0)` from the zero force, whose flow from rest is at rest, and from every
  rotated force, which is the force of the rotated flow and has no global smooth solution from
  rest with uniformly bounded kinetic energy
  (`flat_change_not_decisive`). The content of this file is that the average of a flat force is
  flat, with the bounds above.
* Only the rotations about the vertical axis and the mean over the whole circle are treated.
  Flatness is proved at the points of the time axis. At another point the hypothesis is flatness
  on the whole circle through it.
* The ball of radius `ρ` around `(1, 0)` contains points with `t ≥ 1`. There the properties of
  Theorem 1.1 do not tie the force to the flow.

## Implementation notes

The proofs are elementary. `rotate φ f` is `R_φ ∘ f ∘ axisRotation (-φ)`, a composition with two
linear isometry equivalences (`rotate_eq_comp`). So the norms of its derivatives are those of
`f` at the rotated point, by `LinearIsometryEquiv.norm_iteratedFDeriv_comp_left` and
`LinearIsometryEquiv.norm_iteratedFDeriv_comp_right`, which need no smoothness. The derivative
of the average is taken under the integral sign with
`NavierStokes.SmoothParameterIntegral.iteratedFDeriv_integral`. Its hypotheses hold because the
derivatives of `rotate φ f` are jointly continuous in the point and the angle
(`NavierStokes.ParametricRephase.parameterJet_contDiffOn`), hence bounded on the product of a
closed ball and `[0, 2π]`. The lemma `flatAt_sub` is general; it is private here (see its
docstring).

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Theorem 1.1; Lemma 10.2, (10.6): the derivatives of the force vanish at the singular point.
-/

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace NavierStokes.Experiments.FlatAverage

open NavierStokesR3 NavierStokesR3.ProblemStatement
open CylindricalResidual (frame)
open AxisymmetricCore (norm_frame)
open Axisymmetry (rotate rotate_contDiff angularAverage angularAverage_contDiff frameEquiv)

/-! ## Differences of flat functions -/

/-- **The difference of two flat functions is flat.** Let `f` and `g` be functions between real
normed spaces that are smooth at `x₀` (`ContDiffAt ℝ ∞`) and flat at `x₀`. Then `x ↦ f x - g x`
is flat at `x₀`. The sum and the composition with a continuous linear map are `flatAt_add` and
`flatAt_clm_comp` of the folder `NavierStokes/ForceCurl`, which is not imported here; this lemma
is private so that the general facts about `FlatAt` are stated in one place. -/
private theorem flatAt_sub {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {x₀ : E}
    (hf : ContDiffAt ℝ ∞ f x₀) (hg : ContDiffAt ℝ ∞ g x₀) (hflatf : FlatAt f x₀)
    (hflatg : FlatAt g x₀) : FlatAt (fun x ↦ f x - g x) x₀ := fun m ↦ by
  have h := iteratedFDeriv_sub_apply (i := m) (hf.of_le (mod_cast le_top))
    (hg.of_le (mod_cast le_top))
  rw [hflatf m, hflatg m, sub_zero] at h
  exact h

/-! ## One rotation -/

/-- The rotation of space-time by the angle `φ` about the vertical axis of space, at fixed time:
the map `(t, x) ↦ (t, R_φ x)`, as a linear isometry equivalence of `ℝ × ℝ³` with the norm
`max (|t|, ‖x‖)`. Its inverse is the map `(t, x) ↦ (t, R_{-φ} x)`: the inverse of `R_φ` is
`R_{-φ}` by the definition of `NavierStokes.Experiments.Axisymmetry.frameEquiv`. -/
def axisRotation (φ : ℝ) : SpaceTime ≃ₗᵢ[ℝ] SpaceTime where
  toLinearEquiv := LinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ) (frameEquiv φ).toLinearEquiv
  norm_map' := fun z ↦ by
    change ‖((z.1, frame φ z.2) : SpaceTime)‖ = ‖z‖
    rw [Prod.norm_mk, norm_frame, ← Prod.norm_def]

/-- The value of the rotation of space-time: `axisRotation φ (t, x) = (t, R_φ x)`. -/
@[simp] theorem axisRotation_apply (φ : ℝ) (z : SpaceTime) :
    axisRotation φ z = (z.1, frame φ z.2) := rfl

/-- The rotated field is the field composed with two linear isometry equivalences:
`rotate φ f = R_φ ∘ f ∘ axisRotation (-φ)`, for every field `f` and every angle `φ`. -/
theorem rotate_eq_comp (φ : ℝ) (f : VelocityField) :
    rotate φ f = frameEquiv φ ∘ f ∘ axisRotation (-φ) := rfl

/-- **The derivatives of a rotated field.** For every field `f` on space-time, every angle `φ`,
every order `k` and every point `z = (t, x)`: `‖Dᵏ (rotate φ f) (t, x)‖ = ‖Dᵏ f (t, R_{-φ} x)‖`.
No smoothness is assumed.

Why it matters: the statements on the flatness of a rotated field and on the derivatives of the
angular average rest on this identity.
Proof idea: `rotate φ f` is `f` composed on both sides with linear isometry equivalences
(`rotate_eq_comp`), and such a composition keeps the norms of the iterated derivatives of every
function. -/
theorem norm_iteratedFDeriv_rotate (φ : ℝ) (f : VelocityField) (k : ℕ) (z : SpaceTime) :
    ‖iteratedFDeriv ℝ k (rotate φ f) z‖ = ‖iteratedFDeriv ℝ k f (z.1, frame (-φ) z.2)‖ := by
  rw [rotate_eq_comp, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left,
    LinearIsometryEquiv.norm_iteratedFDeriv_comp_right, axisRotation_apply]

/-- **A rotated field is flat at a point if and only if the field is flat at the rotated
point.** For every field `f`, every angle `φ` and every point `(t, x)`: `rotate φ f` is flat at
`(t, x)` if and only if `f` is flat at `(t, R_{-φ} x)`. No smoothness is assumed.

Why it matters: flatness of a rotated field is flatness of the field at the rotated point, so
flatness at a point of the time axis, which every rotation fixes, is kept by the rotations.
Proof idea: the derivatives of the two fields at the two points have the same norms
(`norm_iteratedFDeriv_rotate`), and a derivative vanishes exactly when its norm does. -/
theorem flatAt_rotate_iff (φ : ℝ) (f : VelocityField) (t : ℝ) (x : ℝ^3) :
    FlatAt (rotate φ f) (t, x) ↔ FlatAt f (t, frame (-φ) x) :=
  forall_congr' fun k ↦ by
    rw [← norm_eq_zero, norm_iteratedFDeriv_rotate, norm_eq_zero]

/-- **A rotated field is flat at the points of the time axis where the field is flat.** If the
field `f` is flat at `(t, 0)`, then for every angle `φ` the rotated field `rotate φ f` is flat at
`(t, 0)`. No smoothness is assumed. For `t = 1` the point is the singular point of Theorem 1.1.

Why it matters: every rotated force of a flow with the refined properties is flat at the
singular point; `flatAt_sub_rotate` uses it.
Proof idea: `flatAt_rotate_iff`, because every rotation fixes the origin of space. -/
theorem flatAt_rotate {f : VelocityField} {t : ℝ} (hflat : FlatAt f (t, (0 : ℝ^3))) (φ : ℝ) :
    FlatAt (rotate φ f) (t, (0 : ℝ^3)) :=
  (flatAt_rotate_iff φ f t 0).2 (by rwa [map_zero])

/-- **A flat field differs from each of its rotated fields by a flat field.** Let `f` be a smooth
field on space-time that is flat at `(t, 0)`. Then for every angle `φ` the field
`z ↦ f z - rotate φ f z` is flat at `(t, 0)`.

Why it matters: this is the flatness clause of `flat_change_not_decisive` for the rotated
forces, whose flows blow up.
Proof idea: both fields are smooth and flat at `(t, 0)` (`flatAt_rotate`), and the difference
of two such fields is flat. -/
theorem flatAt_sub_rotate {f : VelocityField} (hf : ContDiff ℝ ∞ f) {t : ℝ}
    (hflat : FlatAt f (t, (0 : ℝ^3))) (φ : ℝ) :
    FlatAt (fun z ↦ f z - rotate φ f z) (t, (0 : ℝ^3)) :=
  flatAt_sub hf.contDiffAt (rotate_contDiff hf φ).contDiffAt hflat (flatAt_rotate hflat φ)

/-! ## The derivatives of the angular average -/

/-- The rotated fields of a smooth field are jointly smooth in the point and the angle. -/
private theorem contDiff_rotate_joint {f : VelocityField} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun w : SpaceTime × ℝ ↦ rotate w.2 f w.1) :=
  (CylindricalResidual.contDiff_frame.comp contDiff_snd).clm_apply
    (hf.comp (contDiff_fst.fst.prodMk
      ((CylindricalResidual.contDiff_frame.comp contDiff_snd.neg).clm_apply contDiff_fst.snd)))

/-- For a smooth field `f` and every order `k`, the derivative `Dᵏ (rotate φ f) z` is jointly
continuous in the point `z` and the angle `φ`. -/
private theorem continuous_iteratedFDeriv_rotate {f : VelocityField} (hf : ContDiff ℝ ∞ f)
    (k : ℕ) : Continuous fun w : SpaceTime × ℝ ↦ iteratedFDeriv ℝ k (rotate w.2 f) w.1 := by
  have h := ParametricRephase.parameterJet_contDiffOn
    (fun w : SpaceTime × ℝ ↦ rotate w.2 f w.1) univ isOpen_univ
    (contDiff_rotate_joint hf).contDiffOn k
  rw [univ_prod_univ] at h
  exact (contDiffOn_univ.1 h).continuous

/-- For a smooth field `f`, the derivative of order `k` of `z ↦ ∫₀^{2π} rotate φ f z dφ` is the
integral of the derivatives of order `k` of the rotated fields. -/
private theorem iteratedFDeriv_integral_rotate {f : VelocityField} (hf : ContDiff ℝ ∞ f)
    (k : ℕ) (z : SpaceTime) :
    iteratedFDeriv ℝ k (fun y : SpaceTime ↦ ∫ φ in (0 : ℝ)..2 * Real.pi, rotate φ f y) z =
      ∫ φ in (0 : ℝ)..2 * Real.pi, iteratedFDeriv ℝ k (rotate φ f) z := by
  simp only [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  refine SmoothParameterIntegral.iteratedFDeriv_integral
    (F := fun (y : SpaceTime) (φ : ℝ) ↦ rotate φ f y)
    (Filter.Eventually.of_forall fun φ ↦ rotate_contDiff hf φ) (fun j x ↦ ?_) (fun j x ↦ ?_) k z
  · exact ((continuous_iteratedFDeriv_rotate hf j).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · obtain ⟨C, hC⟩ :=
      ((isCompact_closedBall x 1).prod (isCompact_Icc (a := (0 : ℝ))
        (b := 2 * Real.pi))).exists_bound_of_continuousOn
        (continuous_iteratedFDeriv_rotate hf j).continuousOn
    refine ⟨1, one_pos, fun _ ↦ C, integrable_const C, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ y hy
    exact hC (y, φ) ⟨Metric.ball_subset_closedBall hy, hφ.1.le, hφ.2⟩

/-- **The derivatives of the angular average are the averages of the derivatives.** Let `f` be a
smooth field on space-time. Then for every order `k` and every point `z`,
`Dᵏ (angularAverage f) z = (2π)⁻¹ ∫₀^{2π} Dᵏ (rotate φ f) z dφ`. The derivatives are in `(t, x)`
together, and the integral is the Bochner integral of maps with values in the `k`-linear maps.

Why it matters: a bound for the derivatives of the rotated fields becomes a bound for the
derivatives of the average (`norm_iteratedFDeriv_angularAverage_le`).
Proof idea: differentiation under the integral sign
(`NavierStokes.SmoothParameterIntegral.iteratedFDeriv_integral`). The derivatives of the rotated
fields are jointly continuous in the point and the angle, hence bounded on the product of a
closed ball and `[0, 2π]`. -/
theorem iteratedFDeriv_angularAverage {f : VelocityField} (hf : ContDiff ℝ ∞ f) (k : ℕ)
    (z : SpaceTime) :
    iteratedFDeriv ℝ k (angularAverage f) z =
      (2 * Real.pi)⁻¹ • ∫ φ in (0 : ℝ)..2 * Real.pi, iteratedFDeriv ℝ k (rotate φ f) z := by
  have hint : ContDiff ℝ ∞ (fun y : SpaceTime ↦ ∫ φ in (0 : ℝ)..2 * Real.pi, rotate φ f y) :=
    contDiffOn_univ.1 (ParametricRephase.intervalIntegral_contDiffOn_of_joint
      (fun w : SpaceTime × ℝ ↦ rotate w.2 f w.1) univ isOpen_univ
      (contDiff_rotate_joint hf).contDiffOn 0 (2 * Real.pi) Real.two_pi_pos.le)
  have h1 : iteratedFDeriv ℝ k (angularAverage f) z =
      (2 * Real.pi)⁻¹ • iteratedFDeriv ℝ k
        (fun y : SpaceTime ↦ ∫ φ in (0 : ℝ)..2 * Real.pi, rotate φ f y) z :=
    iteratedFDeriv_const_smul_apply' (hint.contDiffAt.of_le (mod_cast le_top))
  rw [h1, iteratedFDeriv_integral_rotate hf]

/-- **A bound for the derivatives of the angular average.** Let `f` be a smooth field on
space-time, `k` an order, `z = (t, x)` a point and `C` a real number. If `‖Dᵏ f (t, R_φ x)‖ ≤ C`
for every angle `φ`, that is on the circle through `z`, then `‖Dᵏ (angularAverage f) z‖ ≤ C`.

Why it matters: a bound for a derivative of the field on a circle passes to the average; with
`C = 0` it gives the flatness of the average (`flatAt_angularAverage_of_orbit`).
Proof idea: the derivative of the average is the mean of the derivatives of the rotated fields
(`iteratedFDeriv_angularAverage`), and their norms are those of `Dᵏ f` at the points of the
circle (`norm_iteratedFDeriv_rotate`). -/
theorem norm_iteratedFDeriv_angularAverage_le {f : VelocityField} (hf : ContDiff ℝ ∞ f) {k : ℕ}
    {z : SpaceTime} {C : ℝ} (hC : ∀ φ : ℝ, ‖iteratedFDeriv ℝ k f (z.1, frame φ z.2)‖ ≤ C) :
    ‖iteratedFDeriv ℝ k (angularAverage f) z‖ ≤ C := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
    (f := fun φ ↦ iteratedFDeriv ℝ k (rotate φ f) z) (C := C)
    fun φ _ ↦ (norm_iteratedFDeriv_rotate φ f k z).trans_le (hC (-φ))
  rw [sub_zero, abs_of_pos Real.two_pi_pos] at h
  rw [iteratedFDeriv_angularAverage hf, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 Real.two_pi_pos.le)]
  calc
    (2 * Real.pi)⁻¹ * ‖∫ φ in (0 : ℝ)..2 * Real.pi, iteratedFDeriv ℝ k (rotate φ f) z‖ ≤
        (2 * Real.pi)⁻¹ * (C * (2 * Real.pi)) :=
      mul_le_mul_of_nonneg_left h (inv_nonneg.2 Real.two_pi_pos.le)
    _ = C := by rw [mul_comm C, ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]

/-! ## The angular average of a flat field -/

/-- **The angular average is flat at a point if the field is flat on the circle through it.**
Let `f` be a smooth field on space-time and `(t, x)` a point. If `f` is flat at `(t, R_φ x)` for
every angle `φ`, then `angularAverage f` is flat at `(t, x)`.

Why it matters: it is the general form of `flatAt_angularAverage`; at a point off the time axis
the hypothesis is flatness on the whole circle through the point.
Proof idea: `norm_iteratedFDeriv_angularAverage_le` with the bound `C = 0` for every order. -/
theorem flatAt_angularAverage_of_orbit {f : VelocityField} (hf : ContDiff ℝ ∞ f) {t : ℝ}
    {x : ℝ^3} (hflat : ∀ φ : ℝ, FlatAt f (t, frame φ x)) : FlatAt (angularAverage f) (t, x) :=
  fun k ↦ norm_le_zero_iff.1 (norm_iteratedFDeriv_angularAverage_le hf fun φ ↦ by
    rw [hflat φ k, norm_zero])

/-- **The angular average of a field that is flat at a point of the time axis is flat there.**
Let `f` be a smooth field on space-time that is flat at `(t, 0)`. Then `angularAverage f` is flat
at `(t, 0)`. For `t = 1` the point is the singular point of Theorem 1.1.

Why it matters: the averaged force of a flow with the refined properties is again flat at the
singular point, so it differs from the force by a flat field (`flatAt_sub_angularAverage`).
Proof idea: the case of `flatAt_angularAverage_of_orbit` in which the circle through the point
is the point itself, because every rotation fixes the points of the time axis. -/
@[answers perturbation : lemma]
theorem flatAt_angularAverage {f : VelocityField} (hf : ContDiff ℝ ∞ f) {t : ℝ}
    (hflat : FlatAt f (t, (0 : ℝ^3))) : FlatAt (angularAverage f) (t, (0 : ℝ^3)) :=
  flatAt_angularAverage_of_orbit hf fun φ ↦ by rwa [map_zero]

/-- **A flat field differs from its angular average by a flat field.** Let `f` be a smooth field
on space-time that is flat at `(t, 0)`. Then `z ↦ f z - angularAverage f z` is flat at `(t, 0)`.

Why it matters: this is the sentence of the thought experiment, "the two forces differ by a
function that is flat at the singular point", for every smooth field that is flat at a point of
the time axis.
Proof idea: `flatAt_angularAverage`, and the difference of two smooth fields that are flat at a
point is flat there. -/
theorem flatAt_sub_angularAverage {f : VelocityField} (hf : ContDiff ℝ ∞ f) {t : ℝ}
    (hflat : FlatAt f (t, (0 : ℝ^3))) :
    FlatAt (fun z ↦ f z - angularAverage f z) (t, (0 : ℝ^3)) :=
  flatAt_sub hf.contDiffAt (angularAverage_contDiff hf).contDiffAt hflat
    (flatAt_angularAverage hf hflat)

/-- **Near a flat point the change of the field is smaller than every power of the distance,
with all its derivatives.** Let `f` be a smooth field on space-time that is flat at `(t, 0)`.
Then for all `k` and `m` there is `ρ > 0` such that
`‖Dᵏ (f - angularAverage f) z‖ ≤ ‖z - (t, 0)‖ᵐ` for every point `z` with `‖z - (t, 0)‖ < ρ`. The
norm on space-time is `max (|t|, ‖x‖)`. The radius `ρ` depends on `k`, `m` and `f`. It is not
computed.

Why it matters: it is the quantitative form of `flatAt_sub_angularAverage`: near the flat point
the change is smaller than every power of the distance, in every derivative.
Proof idea: Taylor's inequality for the derivatives of a flat function
(`NavierStokes.Experiments.FlatCut.exists_norm_iteratedFDeriv_le`), applied to the change, which
is smooth and flat at `(t, 0)`. -/
theorem exists_sub_angularAverage_le {f : VelocityField} (hf : ContDiff ℝ ∞ f) {t : ℝ}
    (hflat : FlatAt f (t, (0 : ℝ^3))) (k m : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : SpaceTime, ‖z - (t, (0 : ℝ^3))‖ < ρ →
      ‖iteratedFDeriv ℝ k (fun y ↦ f y - angularAverage f y) z‖ ≤ ‖z - (t, (0 : ℝ^3))‖ ^ m := by
  obtain ⟨ρ, hρ, -, h⟩ := FlatCut.exists_norm_iteratedFDeriv_le
    (flatAt_sub_angularAverage hf hflat) one_pos
    (hf.sub (angularAverage_contDiff hf)).contDiffOn k m
  have hfac : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast m.factorial_pos
  exact ⟨ρ, hρ, fun z hz ↦ (h z (by rwa [Metric.mem_ball, dist_eq_norm])).trans
    (div_le_self (by positivity) hfac)⟩

/-- **The angular average vanishes at the times at which the field vanishes.** If the field `f`
vanishes at the time `t`, that is `f (t, x) = 0` for all `x`, then `angularAverage f (t, x) = 0`
for all `x`. No smoothness is assumed.

Why it matters: the averaged force starts as late as the force: it vanishes at the early times
at which the force of a flow with the refined properties vanishes.
Proof idea: every rotated field vanishes at the time `t`
(`NavierStokes.Experiments.Axisymmetry.rotate_eq_zero`), so the integral over the angle is
zero. -/
theorem angularAverage_eq_zero {f : VelocityField} {t : ℝ} (h : ∀ x : ℝ^3, f (t, x) = 0)
    (x : ℝ^3) : angularAverage f (t, x) = 0 := by
  have h0 (φ : ℝ) : rotate φ f (t, x) = 0 := Axisymmetry.rotate_eq_zero h φ x
  simp only [angularAverage, h0]
  rw [intervalIntegral.integral_zero, smul_zero]

/-! ## The change has angular average zero -/

/-- For a continuous field `f` and a point `z`, the rotated field `rotate φ f z` is continuous in
the angle `φ`. -/
private theorem continuous_rotate_angle {f : VelocityField} (hf : Continuous f) (z : SpaceTime) :
    Continuous fun φ : ℝ ↦ rotate φ f z :=
  (CylindricalResidual.contDiff_frame (n := 0)).continuous.clm_apply
    (hf.comp (continuous_const.prodMk
      (((CylindricalResidual.contDiff_frame (n := 0)).continuous.comp continuous_neg).clm_apply
        continuous_const)))

/-- **The angular average of an angular average is that average.** For every field `f` and
every point `z`: `angularAverage (angularAverage f) z = angularAverage f z`. No continuity is
assumed.

Why it matters: the average is a projection, and this is the reason why the part that it
removes has average zero (`angularAverage_sub_angularAverage`).
Proof idea: the angular average of every field commutes with the rotations
(`NavierStokes.Experiments.Axisymmetry.angularAverage_frame`), and a field that commutes with
them is its own average (`NavierStokes.Experiments.Axisymmetry.angularAverage_of_equivariant`). -/
theorem angularAverage_angularAverage (f : VelocityField) (z : SpaceTime) :
    angularAverage (angularAverage f) z = angularAverage f z :=
  Axisymmetry.angularAverage_of_equivariant
    (fun θ x ↦ Axisymmetry.angularAverage_frame f θ z.1 x) z.2

/-- **The change of the field has angular average zero.** Let `f` be a continuous field on
space-time. Then the angular average of `z ↦ f z - angularAverage f z` vanishes at every point.
So the field that the angular average removes has angular average zero.

Why it matters: the change of the force is not an arbitrary flat field: it has no part that
commutes with the rotations.
Proof idea: the average commutes with the rotations, so each rotated change is the rotated
field minus the average. The integral over the angle is additive, and the mean of the rotated
fields is the average. Continuity makes the rotated fields integrable in the angle. -/
theorem angularAverage_sub_angularAverage {f : VelocityField} (hf : Continuous f)
    (z : SpaceTime) : angularAverage (fun y ↦ f y - angularAverage f y) z = 0 := by
  have hrot (φ : ℝ) : rotate φ (fun y ↦ f y - angularAverage f y) z =
      rotate φ f z - angularAverage f z := by
    have h2 : rotate φ (angularAverage f) z = angularAverage f z :=
      (Axisymmetry.rotate_eq_iff φ (angularAverage f) z.1).2
        (fun x ↦ Axisymmetry.angularAverage_frame f φ z.1 x) z.2
    rw [← h2]
    exact map_sub (frame φ) _ _
  have hint : IntervalIntegrable (fun φ : ℝ ↦ rotate φ f z) volume 0 (2 * Real.pi) :=
    (continuous_rotate_angle hf z).intervalIntegrable _ _
  change (2 * Real.pi)⁻¹ • ∫ φ in (0 : ℝ)..2 * Real.pi,
    rotate φ (fun y ↦ f y - angularAverage f y) z = 0
  simp only [hrot]
  rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_sub, smul_smul,
    inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]
  exact sub_self _

/-! ## The force of Theorem 1.1 -/

/-- **The angular average of the force of a flow of Theorem 1.1.** Let `(u, p, f)` have the
properties of Theorem 1.1 at a viscosity `ν` and `RefinedProperties`, and let
`g = angularAverage f`. Then

* `g` is smooth and has compact support in positive time;
* `g` commutes with every rotation about the vertical axis: `g (t, R_θ x) = R_θ (g (t, x))`;
* `g` vanishes at every time `t < 1 - 2^(-5 × 10⁶⁹)`, as `f` does;
* `g` is flat at the singular point `(1, 0)`.

Why it matters: `g` has the smoothness and the support that Theorem 1.1 asks of a force, and it
is flat at the singular point, so the averaged force is a force of the same kind. No flow for
it is supplied, and nothing is said about a flow for the force `g`.
Proof idea: four properties of the flow are used: the force is smooth, has compact support in
positive time, vanishes before the time `1 - 2^(-5 × 10⁶⁹)` and is flat at `(1, 0)`. The clauses
are `angularAverage_contDiff`, `compactPositiveTimeSupport_angularAverage` and
`angularAverage_frame` of `NavierStokes.Experiments.Axisymmetry`, then `angularAverage_eq_zero`
and `flatAt_angularAverage`. -/
theorem angularAverage_of_refined {ν : ℝ} {u f : VelocityField} {p : PressureField}
    {K : Set ℝ^3} (hc : CandidateProperties ν u p f K) (hr : RefinedProperties u p f) :
    ContDiff ℝ ∞ (angularAverage f) ∧ CompactPositiveTimeSupport (angularAverage f) ∧
      (∀ (θ t : ℝ) (x : ℝ^3),
        angularAverage f (t, frame θ x) = frame θ (angularAverage f (t, x))) ∧
      (∀ t : ℝ, t < 1 - (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ)) → ∀ x : ℝ^3,
        angularAverage f (t, x) = 0) ∧
      FlatAt (angularAverage f) ((1 : ℝ), (0 : ℝ^3)) :=
  ⟨angularAverage_contDiff hc.force_smooth,
    Axisymmetry.compactPositiveTimeSupport_angularAverage hc.force_support,
    fun θ t x ↦ Axisymmetry.angularAverage_frame f θ t x,
    fun t ht x ↦ angularAverage_eq_zero (hr.force_rest t ht) x,
    flatAt_angularAverage hc.force_smooth hr.force_flat⟩

/-- **The force of a flow with the refined properties and its angular average differ by a flat
field.** Let `(u, p, f)` have the properties of Theorem 1.1 at a viscosity `ν` and
`RefinedProperties`, and let `d = f - angularAverage f`. Then

* `d` is flat at the singular point `(1, 0)`;
* the angular average of `d` vanishes at every point;
* for all `k` and `m` there is `ρ > 0` such that `‖Dᵏ d z‖ ≤ ‖z - (1, 0)‖ᵐ` for every point `z` of
  space-time with `‖z - (1, 0)‖ < ρ`, with the derivatives in `(t, x)` together and the norm
  `max (|t|, ‖x‖)` on space-time.

The proof uses two properties of the flow: the force is smooth and flat at `(1, 0)`. The last
clause is an upper bound. It does not say that `d` is not zero. The first and the last clause
also hold with the zero force in place of the angular average, because `f` is flat at `(1, 0)`
(see `flat_change_not_decisive`). Nothing is said about a flow for the averaged force.

Why it matters: this is the sentence of the thought experiment for the force of the blowup,
with the size of the change: smaller than every power of the distance to the singular point, in
every derivative.
Proof idea: `flatAt_sub_angularAverage`, `angularAverage_sub_angularAverage` and
`exists_sub_angularAverage_le` for the force, which is smooth and flat at `(1, 0)`. -/
@[answers perturbation : family]
theorem sub_angularAverage_of_refined {ν : ℝ} {u f : VelocityField} {p : PressureField}
    {K : Set ℝ^3} (hc : CandidateProperties ν u p f K) (hr : RefinedProperties u p f) :
    FlatAt (fun z ↦ f z - angularAverage f z) ((1 : ℝ), (0 : ℝ^3)) ∧
      (∀ z : SpaceTime, angularAverage (fun y ↦ f y - angularAverage f y) z = 0) ∧
      ∀ k m : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : SpaceTime, ‖z - ((1 : ℝ), (0 : ℝ^3))‖ < ρ →
        ‖iteratedFDeriv ℝ k (fun y ↦ f y - angularAverage f y) z‖ ≤
          ‖z - ((1 : ℝ), (0 : ℝ^3))‖ ^ m :=
  ⟨flatAt_sub_angularAverage hc.force_smooth hr.force_flat,
    angularAverage_sub_angularAverage hc.force_smooth.continuous,
    exists_sub_angularAverage_le hc.force_smooth hr.force_flat⟩

/-- **A change that is flat at the singular point does not decide whether the flow blows up.**
Let `(u, p, f)` have the properties of Theorem 1.1 at a viscosity `ν > 0` and
`RefinedProperties`. Then

* `f` differs from the zero force by a field that is flat at `(1, 0)`, and the zero force has a
  global smooth solution of bounded energy from rest (the fluid at rest,
  `NavierStokes.Experiments.Shift.rest_unique`);
* for every angle `φ`, `f` differs from the rotated force `rotate φ f` by a field that is flat
  at `(1, 0)`, and the rotated force has no global smooth solution of bounded energy from rest
  (it is the force of the rotated flow, `NavierStokes.Experiments.Axisymmetry.candidate_rotate`).

So the sentence "the two forces differ by a function that is flat at the singular point", which
`sub_angularAverage_of_refined` proves for the angular average, also holds for a force whose
flow stays smooth and for forces whose flows blow up. By itself it decides nothing about a flow
for the averaged force. Two cases are trivial. The first clause is `force_flat`, because the
change is `f` itself. For `φ` a multiple of `2π` the rotated force is `f` and the change is
zero; this file does not show that a rotated force differs from `f`.

Why it matters: a change that removes the blowup and changes that keep it are both flat at the
singular point, so flatness of the change cannot answer the question `perturbation` for the
averaged force.
Proof idea: the force and its rotated fields are flat at `(1, 0)` (`flatAt_sub_rotate`); the
zero force has the rest solution, and a rotated force is the force of the rotated flow, which
is a flow of Theorem 1.1 and so has no global solution
(`NavierStokesR3.ProblemStatement.CandidateProperties.no_global_solution`). -/
@[answers perturbation : family]
theorem flat_change_not_decisive {ν : ℝ} (hν : 0 < ν) {u f : VelocityField}
    {p : PressureField} {K : Set ℝ^3} (hc : CandidateProperties ν u p f K)
    (hr : RefinedProperties u p f) :
    (FlatAt (fun z ↦ f z - (0 : VelocityField) z) ((1 : ℝ), (0 : ℝ^3)) ∧
        Nonempty (GlobalFiniteEnergySolution ν 0)) ∧
      ∀ φ : ℝ, FlatAt (fun z ↦ f z - rotate φ f z) ((1 : ℝ), (0 : ℝ^3)) ∧
        ¬ Nonempty (GlobalFiniteEnergySolution ν (rotate φ f)) :=
  ⟨⟨by simpa using hr.force_flat, (Shift.rest_unique hν).1⟩,
    fun φ ↦ ⟨flatAt_sub_rotate hc.force_smooth hr.force_flat φ,
      (Axisymmetry.candidate_rotate hc φ).no_global_solution hν⟩⟩

/-- **Named flows: the force and its angular average differ by a flat field.** There is a
schedule `a` of cutoff scales such that for every viscosity `ν > 0`, with `u` and `p` the compact
fields of the stages of the proof of Theorem 1.1 summed with `a` and rescaled to the viscosity
`ν` (`NavierStokesR3.scheduleVelocity`, `schedulePressure`):

* some force gives `(u, p)` the properties of Theorem 1.1 at viscosity `ν`;
* EVERY force `f` that gives `(u, p)` the properties of Theorem 1.1 at viscosity `ν`, with any
  compact set, has no global smooth solution of bounded energy from rest. Its angular average
  `g = angularAverage f` is smooth, has compact support in positive time, commutes with every
  rotation about the vertical axis, vanishes at the times `t < 1 - 2^(-5 × 10⁶⁹)` and is flat at
  `(1, 0)`. The change `d = f - g` is flat at `(1, 0)`, its angular average vanishes at every
  point, and for all `k` and `m` there is `ρ > 0` with `‖Dᵏ d z‖ ≤ ‖z - (1, 0)‖ᵐ` for every point
  `z` with `‖z - (1, 0)‖ < ρ`.

The schedule is one of `NavierStokesR3.breakdown_quantitative`. It is not computed. So the
hypotheses of `angularAverage_of_refined` and `sub_angularAverage_of_refined` hold for a flow.
For these flows the change is not zero near the singular point
(`exists_schedule_angularAverage_ne`). The force `f` has no global smooth solution from rest
with uniformly bounded kinetic energy. No existence or blowup statement is proved for the
averaged force.

Why it matters: the hypotheses of `angularAverage_of_refined` and
`sub_angularAverage_of_refined` hold for a flow with named fields, so these theorems have an
instance.
Proof idea: the fields of `NavierStokesR3.breakdown_quantitative`, for the lower bound zero
and the zero gap function, have `RefinedProperties` with every admissible force. -/
theorem exists_schedule_angularAverage :
    ∃ a : ℕ → ℕ, ∀ ν : ℝ, 0 < ν →
      (∃ (f : VelocityField) (K : Set ℝ^3),
        CandidateProperties ν (scheduleVelocity ν a) (schedulePressure ν a) f K) ∧
      ∀ (f : VelocityField) (K : Set ℝ^3),
        CandidateProperties ν (scheduleVelocity ν a) (schedulePressure ν a) f K →
        ¬ Nonempty (GlobalFiniteEnergySolution ν f) ∧
        (ContDiff ℝ ∞ (angularAverage f) ∧ CompactPositiveTimeSupport (angularAverage f) ∧
          (∀ (θ t : ℝ) (x : ℝ^3),
            angularAverage f (t, frame θ x) = frame θ (angularAverage f (t, x))) ∧
          (∀ t : ℝ, t < 1 - (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ)) → ∀ x : ℝ^3,
            angularAverage f (t, x) = 0) ∧
          FlatAt (angularAverage f) ((1 : ℝ), (0 : ℝ^3))) ∧
        FlatAt (fun z ↦ f z - angularAverage f z) ((1 : ℝ), (0 : ℝ^3)) ∧
        (∀ z : SpaceTime, angularAverage (fun y ↦ f y - angularAverage f y) z = 0) ∧
        ∀ k m : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : SpaceTime, ‖z - ((1 : ℝ), (0 : ℝ^3))‖ < ρ →
          ‖iteratedFDeriv ℝ k (fun y ↦ f y - angularAverage f y) z‖ ≤
            ‖z - ((1 : ℝ), (0 : ℝ^3))‖ ^ m := by
  obtain ⟨C, -, h⟩ := breakdown_quantitative
  obtain ⟨a, -, -, -, hall⟩ := h 0 fun _ _ ↦ 0
  exact ⟨a, fun ν hν ↦ ⟨(hall ν hν).1, fun f K hc ↦
    ⟨((hall ν hν).2 f K hc).1, angularAverage_of_refined hc ((hall ν hν).2 f K hc).2.refined,
      sub_angularAverage_of_refined hc ((hall ν hν).2 f K hc).2.refined⟩⟩⟩

/-! ## The change is not zero: a lower bound in the bands -/

section Lower

open NavierStokes.GappedFlow (Oscillates)
open NavierStokes.CorrectionInitialization

open CylindricalResidual (frame frame_apply frame_inverse) in
/-- **A field that commutes with the rotations has the same radial component at all angles.**
Let `g` be a field on space-time with `g (t, R_φ x) = R_φ (g (t, x))` for all angles `φ` and all
points, where `R_φ` is the rotation by `φ` about the vertical axis. Then at the points of the
plane `z = 0` with the same time `t` and radius `r`, the radial component `g · e_r (θ)` does not
depend on the angle `θ`.

Why it matters: the radial components of the angular average at two angles of a horizontal
circle are equal, so they cancel in a difference between two angles
(`oscillates_sub_angularAverage`).
Proof idea: the point at the angle `θ` is the rotation by `θ` of the point at the angle zero,
and the radial component at the angle `θ` of a rotated vector is the first coordinate of the
vector. -/
theorem radialComponent_point_eq {g : SpaceTime → ℝ^3}
    (h : ∀ (φ t : ℝ) (x : ℝ^3), g (t, frame φ x) = frame φ (g (t, x))) (t r θ θ' : ℝ) :
    PhysicalOscillation.radialComponent θ (g (PhysicalOscillation.point t r θ 0)) =
      PhysicalOscillation.radialComponent θ' (g (PhysicalOscillation.point t r θ' 0)) := by
  have key : ∀ φ : ℝ, PhysicalOscillation.radialComponent φ
      (g (PhysicalOscillation.point t r φ 0)) = g (t, AxisymmetricResidual.pack r 0 0) 0 := by
    intro φ
    have hp : PhysicalOscillation.point t r φ 0 =
        (t, frame φ (AxisymmetricResidual.pack r 0 0)) := by
      rw [PhysicalOscillation.point, frame_apply, AxisymmetricResidual.pack_zero,
        AxisymmetricResidual.pack_one, AxisymmetricResidual.pack_two]
      congr 2 <;> ring
    rw [hp, h, ← PhysicalOscillation.frame_neg_apply_zero, frame_inverse]
  rw [key θ, key θ']

/-- **The change oscillates in the angle wherever the field does.** If the field `f` oscillates
in the angle in a band `n` at a viscosity `ν` with the constant `C`
(`GappedFlow.Oscillates ν f C n`), then so does `z ↦ f z - angularAverage f z`, at the same two
points and with the same constant. No smoothness is assumed, and `ν`, `C` are arbitrary real
numbers.

Why it matters: the oscillation of the force in the angle, which
`NavierStokesR3.QuantitativeProperties.force_oscillation` gives in every late band, is an
oscillation of the change. This is why the change is not zero.
Proof idea: the angular average commutes with the rotations about the vertical axis, so its
radial components at two angles of a horizontal circle are equal (`radialComponent_point_eq`)
and cancel in the difference. -/
theorem oscillates_sub_angularAverage {ν C : ℝ} {n : ℕ} {f : VelocityField}
    (h : Oscillates ν f C n) : Oscillates ν (fun z ↦ f z - angularAverage f z) C n := by
  obtain ⟨t, r, θ, θ', ht, hr, hθ, hT, hρ, hb⟩ := h
  have heq := radialComponent_point_eq (g := angularAverage f)
    (fun φ s x ↦ Axisymmetry.angularAverage_frame f φ s x) t r θ θ'
  have hsub (φ : ℝ) (a b : ℝ^3) : PhysicalOscillation.radialComponent φ (a - b) =
      PhysicalOscillation.radialComponent φ a - PhysicalOscillation.radialComponent φ b := by
    simp only [PhysicalOscillation.radialComponent, PiLp.sub_apply]
    ring
  refine ⟨t, r, θ, θ', ht, hr, hθ, hT, hρ, ?_⟩
  rw [hsub, hsub, heq, sub_sub_sub_cancel_right]
  exact hb

/-- **A lower bound for the change near the singular point.** Let `(u, p, f)` have
`QuantitativeProperties ν a₀ C` (the flows of `NavierStokesR3.breakdown_quantitative`). There
are `0 < h ≤ 1/1000`, `C₀ > 0` and a band `n₁` such that for every band `n ≥ n₁` there is a point
`z = (t, x)` with `0 < t < 1` and `‖z - (1, 0)‖ ≤ C₀ 2^(-(1/2 - h) n)` at which
`‖f z - angularAverage f z‖ ≥ √ν exp (-(C + 1) n²)`. The point is one of the two points of band
`n` at which the radial components of the force differ (`oscillates_sub_angularAverage`,
`GappedFlow.Oscillates.exists_norm_ge`). Here `h` is the exponent of the profile of the
construction and `C₀ = √(2 ν X_b + 1) 2^(1/2 - h)`, with `X_b` the right end of the active cone
of the profile; `C₀` and `n₁` are not computed. The hypothesis is for a velocity and a pressure
together: for the same velocity with another pressure nothing is proved here.

Why it matters: the change of the force is not zero at points that tend to the singular point,
so the upper bounds of `sub_angularAverage_of_refined` are bounds for a field that is not zero
there. The two bounds are far apart.
Proof idea: the change oscillates in the angle in every late band
(`oscillates_sub_angularAverage`), a field that oscillates in a band is at least
`√ν exp (-(C + 1) n²)` in norm at one of the two points
(`GappedFlow.Oscillates.exists_norm_ge`), and the points of band `n` lie within
`C₀ 2^(-(1/2 - h) n)` of the singular point
(`NavierStokes.ForceGevrey.norm_sub_singular_le_pow`). -/
@[answers perturbation : family]
theorem exists_le_norm_sub_angularAverage {ν C : ℝ} {a₀ : ℕ} {u f : VelocityField}
    {p : PressureField} (q : QuantitativeProperties ν a₀ C u p f) :
    ∃ h C₀ : ℝ, 0 < h ∧ h ≤ 1 / 1000 ∧ 0 < C₀ ∧ ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n →
      ∃ z : SpaceTime, 0 < z.1 ∧ z.1 < 1 ∧
        ‖z - ((1 : ℝ), (0 : ℝ^3))‖ ≤ C₀ * ((2 : ℝ) ^ (-(1 / 2 - h))) ^ n ∧
        Real.sqrt ν * Real.exp (-((C + 1) * (n : ℝ) ^ 2)) ≤ ‖f z - angularAverage f z‖ := by
  have hh := SelectedPrimary.outgoing.data.h_pos
  have hh1 := SelectedPrimary.outgoing.data.h_lt_half
  have hX : 0 ≤ ν * NominalConeAssembly.activeRight SelectedPrimary.nominal :=
    mul_nonneg q.viscosity_pos.le
      (LeadingStressWeights.activeRight_pos SelectedPrimary.nominal).le
  have hC₀ : 0 < Real.sqrt
      (2 * (ν * NominalConeAssembly.activeRight SelectedPrimary.nominal) + 1) *
        (2 : ℝ) ^ (1 / 2 - SelectedPrimary.h) :=
    mul_pos (Real.sqrt_pos.2 (by linarith)) (Real.rpow_pos_of_pos (by norm_num) _)
  -- The force oscillates in the angle in every band from `n₁` on.
  obtain ⟨n₁, hosc⟩ := q.force_oscillation
  refine ⟨SelectedPrimary.h, _, hh, SelectedPrimary.nominal.axis.small.h_le, hC₀, max n₁ 1,
    fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  -- So does the change, and at one of the two points of band `n` it is bounded from below.
  obtain ⟨t, ρ, θ, ht, -, hT, hcone, hbound⟩ :=
    (oscillates_sub_angularAverage (hosc n ((le_max_left _ _).trans hn))).exists_norm_ge
      q.viscosity_pos hn1
  have hq2 : 1 - t ≤ 2 * ChartScales.Q n := by
    have h1 := (div_lt_iff₀ (ChartScales.Q_pos n)).1 hT.2
    linarith
  -- That point lies within `C₀ 2^(-(1/2 - h) n)` of the singular point.
  have hdist := ForceGevrey.norm_sub_singular_le_pow hh hh1
    (w := PhysicalOscillation.point t ρ θ 0) ht hX hn1
    (by rw [StageWindow.physicalQ_point ht]; exact hq2)
    (by rw [StageWindow.physicalQ_point ht, StageWindow.radialEnergy_point]; exact hcone)
  exact ⟨PhysicalOscillation.point t ρ θ 0, StageWindow.pos_of_mem_strip hn1 hT, ht, hdist,
    hbound⟩

/-- **The angular average of a force with the quantitative properties differs from it before
time one.** If `QuantitativeProperties ν a₀ C u p f` holds, there is a point `z` of space-time
with `0 < z.1 < 1` at which the angular average of `f` is not `f`.

Why it matters: replacing such a force by its angular average changes it at a time at which
the equations determine the force.
Proof idea: a corollary of `exists_le_norm_sub_angularAverage`: the lower bound in one band is
positive. -/
theorem exists_angularAverage_ne {ν C : ℝ} {a₀ : ℕ} {u f : VelocityField} {p : PressureField}
    (q : QuantitativeProperties ν a₀ C u p f) :
    ∃ z : SpaceTime, 0 < z.1 ∧ z.1 < 1 ∧ angularAverage f z ≠ f z := by
  obtain ⟨h, C₀, -, -, -, n₁, hn⟩ := exists_le_norm_sub_angularAverage q
  obtain ⟨z, h0, h1, -, hb⟩ := hn n₁ le_rfl
  refine ⟨z, h0, h1, fun heq ↦ ?_⟩
  rw [heq, sub_self, norm_zero] at hb
  exact absurd hb (not_le.2 (mul_pos (Real.sqrt_pos.2 q.viscosity_pos) (Real.exp_pos _)))

/-- **The change is in no Gevrey class and is not analytic at the singular point.** Let
`(u, p, f)` have the properties of Theorem 1.1 at a viscosity `ν` and
`QuantitativeProperties ν a₀ C`, and let `d = f - angularAverage f`. Then `d` is of Gevrey class
`s` near the singular point `(1, 0)` for no real `s`, and it is not real-analytic at that point.
Both are meant for `d` as a function of `(t, x)` together, on balls of space-time around
`(1, 0)`. The field `d` is flat at `(1, 0)` (`flatAt_sub_angularAverage`) and has the lower
bound `√ν exp (-(C + 1) n²)` at a point of infinitely many bands. In particular `d` vanishes on
no neighbourhood of the singular point.

Why it matters: the part of the force that the average removes has at the singular point the
two properties of the force itself
(`NavierStokesR3.QuantitativeProperties.force_not_gevrey_and_not_analytic`): it is flat there
and of no Gevrey class. Whether the averaged force is analytic there is not decided.
Proof idea: a field that is flat at `(1, 0)` and has such a lower bound at a point of
infinitely many bands is of no Gevrey class there
(`NavierStokes.StageWindow.not_gevreyAt_of_point_lower`). The lower bound comes from
`oscillates_sub_angularAverage` and `NavierStokes.GappedFlow.lowerOnBands_of_oscillates`. -/
@[answers perturbation : family]
theorem sub_angularAverage_not_gevrey {ν C : ℝ} {a₀ : ℕ} {u f : VelocityField}
    {p : PressureField} {K : Set ℝ^3} (hc : CandidateProperties ν u p f K)
    (q : QuantitativeProperties ν a₀ C u p f) :
    (∀ s : ℝ, ¬ GevreyAt s (fun z ↦ f z - angularAverage f z) ((1 : ℝ), (0 : ℝ^3))) ∧
      ¬ AnalyticAt ℝ (fun z ↦ f z - angularAverage f z) ((1 : ℝ), (0 : ℝ^3)) := by
  obtain ⟨n₁, hosc⟩ := q.force_oscillation
  have hlow : GappedFlow.LowerOnBands (Real.sqrt ν)
      (ν * NominalConeAssembly.activeRight SelectedPrimary.nominal) (C + 1)
      (fun z ↦ f z - angularAverage f z) :=
    GappedFlow.lowerOnBands_of_oscillates q.viscosity_pos
      fun n hn ↦ oscillates_sub_angularAverage (hosc n hn)
  exact StageWindow.not_gevreyAt_of_point_lower
    (flatAt_sub_angularAverage hc.force_smooth q.refined.force_flat)
    (mul_nonneg q.viscosity_pos.le
      (LeadingStressWeights.activeRight_pos SelectedPrimary.nominal).le)
    (Real.sqrt_pos.2 q.viscosity_pos) hlow

/-- **Named flows: the change of the force is flat and not zero near the singular point.** There
are a constant `C ≥ 1` and a schedule `a` of cutoff scales such that for every viscosity `ν > 0`,
with `u` and `p` the compact fields of the stages of the proof of Theorem 1.1 summed with `a` and
rescaled to the viscosity `ν` (`NavierStokesR3.scheduleVelocity`, `schedulePressure`):

* some force gives `(u, p)` the properties of Theorem 1.1 at viscosity `ν`;
* for EVERY force `f` that gives `(u, p)` the properties of Theorem 1.1 at viscosity `ν`, with
  any compact set, the change `d = f - angularAverage f` is flat at `(1, 0)`; it is of no Gevrey
  class near `(1, 0)` and not real-analytic there; there are `0 < h ≤ 1/1000`, `C₀ > 0` and `n₁`
  such that for every band `n ≥ n₁` there is a point `z` with `0 < t < 1` and
  `‖z - (1, 0)‖ ≤ C₀ 2^(-(1/2 - h) n)` at which `‖d z‖ ≥ √ν exp (-(C + 1) n²)`; and for all `k`
  and `m` there is `ρ > 0` with `‖Dᵏ d z‖ ≤ ‖z - (1, 0)‖ᵐ` for every point `z` with
  `‖z - (1, 0)‖ < ρ`.

So on the closed ball of radius `r = C₀ 2^(-(1/2 - h) n)` around the singular point the
supremum of `‖d‖` is at least `√ν exp (-(C + 1) n²)`, and it is at most `rᵐ` as soon as `r < ρ`.
The constant and the schedule are those of `NavierStokesR3.breakdown_quantitative`; they are
not computed. Nothing is said about a flow for the averaged force.

Why it matters: for a flow with named fields the change of the force is flat at the singular
point and not zero near it, so the upper and the lower bounds hold together for one flow.
Proof idea: the fields of `NavierStokesR3.breakdown_quantitative`, for the lower bound zero
and the zero gap function, have `QuantitativeProperties` with every admissible force. The
clauses are `flatAt_sub_angularAverage`, `sub_angularAverage_not_gevrey`,
`exists_le_norm_sub_angularAverage` and `exists_sub_angularAverage_le`. -/
theorem exists_schedule_angularAverage_ne :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ a : ℕ → ℕ, ∀ ν : ℝ, 0 < ν →
      (∃ (f : VelocityField) (K : Set ℝ^3),
        CandidateProperties ν (scheduleVelocity ν a) (schedulePressure ν a) f K) ∧
      ∀ (f : VelocityField) (K : Set ℝ^3),
        CandidateProperties ν (scheduleVelocity ν a) (schedulePressure ν a) f K →
        FlatAt (fun z ↦ f z - angularAverage f z) ((1 : ℝ), (0 : ℝ^3)) ∧
        ((∀ s : ℝ, ¬ GevreyAt s (fun z ↦ f z - angularAverage f z) ((1 : ℝ), (0 : ℝ^3))) ∧
          ¬ AnalyticAt ℝ (fun z ↦ f z - angularAverage f z) ((1 : ℝ), (0 : ℝ^3))) ∧
        (∃ h C₀ : ℝ, 0 < h ∧ h ≤ 1 / 1000 ∧ 0 < C₀ ∧ ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n →
          ∃ z : SpaceTime, 0 < z.1 ∧ z.1 < 1 ∧
            ‖z - ((1 : ℝ), (0 : ℝ^3))‖ ≤ C₀ * ((2 : ℝ) ^ (-(1 / 2 - h))) ^ n ∧
            Real.sqrt ν * Real.exp (-((C + 1) * (n : ℝ) ^ 2)) ≤
              ‖f z - angularAverage f z‖) ∧
        ∀ k m : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : SpaceTime, ‖z - ((1 : ℝ), (0 : ℝ^3))‖ < ρ →
          ‖iteratedFDeriv ℝ k (fun y ↦ f y - angularAverage f y) z‖ ≤
            ‖z - ((1 : ℝ), (0 : ℝ^3))‖ ^ m := by
  obtain ⟨C, hC, h⟩ := breakdown_quantitative
  obtain ⟨a, -, -, -, hall⟩ := h 0 fun _ _ ↦ 0
  refine ⟨C, hC, a, fun ν hν ↦ ⟨(hall ν hν).1, fun f K hc ↦ ?_⟩⟩
  have q := ((hall ν hν).2 f K hc).2
  exact ⟨flatAt_sub_angularAverage hc.force_smooth q.refined.force_flat,
    sub_angularAverage_not_gevrey hc q, exists_le_norm_sub_angularAverage q,
    exists_sub_angularAverage_le hc.force_smooth q.refined.force_flat⟩

end Lower

end NavierStokes.Experiments.FlatAverage
