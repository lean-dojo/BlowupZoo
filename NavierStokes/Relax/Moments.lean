/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.R3.Energy.Compact
import NavierStokes.Robustness.LateRest
import NavierStokes.Relax.Reduction
import PDE.Analysis.Calculus.SmoothFamilyEvolution
import PDE.Analysis.Integration.CompactByParts
import PDE.FDeriv.Laplacian.Congruence
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Questions.NavierStokes

/-!
# Moment identities for the force of a compactly supported flow

## Motivation

Question `force` (Hou's second question; thought experiments `relax` and `no-force`): where and
when must the force of a compactly supported flow act? Every flow with the properties of
Theorem 1.1 has its velocity and its pressure supported in one compact set before the singular
time. This module proves what the force of such a flow supplies at each single time: its
moments are given by the velocity and the pressure. So a compactly supported flow needs a force
that is not zero, and not the gradient of a function of compact support, at every time at which
its kinetic energy tensor `∫ uᵢ uⱼ` is not isotropic. The results also bear on question
`analytic` (Hou's third question): a force of Theorem 1.1 that is real-analytic in space at a
time `0 < t < 1` vanishes at that time
(`NavierStokes.AnalyticForce.force_eq_zero_of_analyticOnNhd`), and then the kinetic energy
tensor is isotropic at that time.

## The idea

Test the momentum equation at one time with the gradient of a smooth function `φ` on `ℝ³`, with
no condition on the support of `φ`, and integrate over space. Velocity and pressure have compact
support, so no integration by parts leaves a boundary term. A divergence-free field of compact
support integrates to zero against every gradient, and so do its time derivative and its
Laplacian: the time derivative and the viscous term do not contribute. The transport term gives
the second derivative of `φ` paired with `u ⊗ u`, and the pressure term gives `∫ p Δφ`. What
remains is, at every time `t ∈ I`,

`∫ D²φ(x)(u, u) dx + ∫ p Δφ dx = -∫ Dφ(x) f dx`.

This is the weak form of the pressure equation `Δp = -∂ᵢ∂ⱼ(uᵢ uⱼ) + div f` tested with `φ`.
A linear `φ` shows that the net force vanishes. A quadratic `φ` gives the tensor virial theorem:
for every bilinear form `B` the first moments of the force about any point are given by the
kinetic energy tensor and the pressure, and the trace is the scalar virial theorem
`∫ x · f = -∫ |u|² - 3 ∫ p`. At a time at which the force vanishes the two together say that the
kinetic energy tensor `∫ uᵢ uⱼ` is a multiple of the identity. The same holds if the force is
the gradient of a function of compact support, because the pressure absorbs such a gradient.
The trace-free part `Q⁰` of the kinetic energy tensor is bounded by the first absolute moment of
the force about any point `c`, `∑ᵢⱼ (Q⁰ᵢⱼ)² ≤ (2/3) (∫ |x - c| |f| dx)²`, by the Cauchy–Schwarz
inequality.

The steps in Lean: `Moments.integral_fderiv_velocity` is the weak form of `div u = 0`;
`Moments.integral_fderiv_temporalDerivative`, `Moments.integral_fderiv_advection`,
`Moments.integral_fderiv_laplacian` and `Moments.integral_fderiv_pressureGradient` treat the
four terms; `Moments.integral_fderiv_residual` adds them on one time slice:
`∫ Dφ(R) = ∫ Dφ(∂ₜu) - ∫ D²φ(u, u) - ∫ p Δφ` for the residual `R` of smooth compactly supported
slices with `div u = 0`, if `x ↦ Dφ(x)(∂ₜu)` is integrable.

## Main results

All statements about a compact flow hold for every `CompactFlow ν u p f K I`, every viscosity
`ν` and every `t ∈ I`, in particular for every flow with the properties of Theorem 1.1 at every
time `0 < t < 1`. They use none of the structure of the constructed flow.

* **definition** `NavierStokesR3.CompactFlow ν u p f K I`: on the open set of times `I`, the
  velocity `u` is smooth and divergence free, the pressure `p` has smooth time slices, both are
  supported in the compact set `K`, and `f` is the Navier–Stokes residual of `(u, p)` at
  viscosity `ν`.
* **all** `NavierStokesR3.ProblemStatement.CandidateProperties.compactFlow`: every flow with the
  properties of Theorem 1.1 is a compact flow on `(0, 1)`. So the statements about a compact flow
  hold for it at every time `0 < t < 1`.
* **all** `NavierStokesR3.CompactFlow.moment_identity`: the identity displayed above, for every
  smooth `φ`.
* **all** `NavierStokesR3.CompactFlow.force_eq_zero`, `NavierStokesR3.CompactFlow.integral_force`:
  the force vanishes outside `K`, and `∫ f(t, x) dx = 0`.
* **all** `NavierStokesR3.CompactFlow.tensor_virial`:
  `∫ (xᵢ fⱼ + xⱼ fᵢ) dx = -2 ∫ uᵢ uⱼ dx - 2 δᵢⱼ ∫ p dx` for all `i`, `j`. It is the test function
  `xᵢ xⱼ`. The test functions `B(x, x)`, `B(x - c, x - c)` and `|x|²` give
  `NavierStokesR3.CompactFlow.quadratic_moment`, `NavierStokesR3.CompactFlow.quadratic_moment_sub`
  and `NavierStokesR3.CompactFlow.scalar_virial`.
* **all** `NavierStokesR3.CompactFlow.energy_tensor_of_force_eq_zero`,
  `NavierStokesR3.CompactFlow.integral_pressure_of_force_eq_zero`: if `f(t, ·) = 0`, then
  `∫ uᵢ uⱼ = (δᵢⱼ / 3) ∫ |u|²` and `∫ p = -(1/3) ∫ |u|²`.
* **all** `NavierStokesR3.CompactFlow.gauge`: for `ψ` with smooth time slices that are supported
  in one compact set at the times of `I`, `(u, p - ψ)` is a compact flow with the force `f - ∇ψ`.
  Hence `NavierStokesR3.CompactFlow.energy_tensor_of_force_eq_gradient`: the energy tensor is a
  multiple of the identity if `f(t, ·) = ∇ψ(t, ·)`.
* **all** `NavierStokesR3.CompactFlow.sq_anisotropy_le`:
  `∑ᵢⱼ (Q⁰ᵢⱼ)² ≤ (2/3) (∫ |x - c| |f|)²` for `Q⁰ᵢⱼ = ∫ uᵢ uⱼ - (δᵢⱼ / 3) ∫ |u|²` and every point
  `c`. It follows from `NavierStokesR3.CompactFlow.abs_quadratic_energy_le`:
  `|∫ B(u, u)| ≤ (C / 2) ∫ |x - c| |f|` for a trace-free bilinear form `B` with
  `|B(x, y) + B(y, x)| ≤ C |x| |y|` and every point `c`.

## Relations

* Every statement about a compact flow is a corollary of `CompactFlow.moment_identity`:
  `CompactFlow.integral_clm_force` and `CompactFlow.integral_force` take a linear `φ`,
  `CompactFlow.quadratic_moment` takes `φ(x) = B(x, x)`; `CompactFlow.tensor_virial` and
  `CompactFlow.scalar_virial` are the cases `B(x, y) = xᵢ yⱼ` and `B(x, y) = x · y` of
  `CompactFlow.quadratic_moment`; `CompactFlow.quadratic_moment_sub` adds the vanishing net force.
  `CompactFlow.energy_tensor_of_force_eq_zero` follows from `CompactFlow.tensor_virial` and
  `CompactFlow.integral_pressure_of_force_eq_zero`, and
  `CompactFlow.energy_tensor_of_force_eq_gradient` is its case for the flow of
  `CompactFlow.gauge`. `CompactFlow.sq_anisotropy_le` is a corollary of
  `CompactFlow.abs_quadratic_energy_le`, which follows from `CompactFlow.quadratic_moment_sub`.
* Used here: `NavierStokesR3.Reduction.residual_sub_potential` (the pressure absorbs a gradient,
  in `CompactFlow.gauge`), `NavierStokesR3.navierStokesResidual_eq_zero` of
  `NavierStokes.Robustness.LateRest` (the residual vanishes where velocity and pressure vanish,
  in `CompactFlow.force_eq_zero`), and the lemmas on compact slices of
  `NavierStokes.R3.Energy.Compact`.
* The link to the flows of Theorem 1.1 is `CandidateProperties.compactFlow`. The combination with
  `NavierStokes.AnalyticForce.force_eq_zero_of_analyticOnNhd` named under Motivation is the
  theorem `NavierStokes.AnalyticForce.energy_tensor_of_analyticOnNhd` of a later module.
* Used later: `NavierStokes.AnalyticForce.Relations` (the theorem named in the last item).

## What stays open

No lower bound is proved for the anisotropy of the kinetic energy tensor of the constructed flow,
so no numerical lower bound for its force follows. That the core of the constructed flow is
exactly axisymmetric does not show that its energy tensor over the whole space is anisotropic.
No compact flow with an anisotropic energy tensor is exhibited here.

The premise `f(t, ·) = 0` of the statements on times without force is satisfied by the flows of
`NavierStokesR3.breakdown_refined` at every time `0 < t < 1 - 2^(-5 × 10⁶⁹)`
(`RefinedProperties.force_rest`). Their velocity and pressure vanish at these times
(`RefinedProperties.rest`), so the statements say `0 = 0` there. No force-free time with nonzero
velocity is exhibited. On paper such a time exists, so the premise `f(t, ·) = 0` is satisfiable
with nonzero velocity: if `(U, P)` is a nonzero smooth steady solution of the Euler equations
with compact support (such solutions exist: A. V. Gavrilov, *A steady Euler flow with compact
support*, Geom. Funct. Anal. 29 (2019), 190–197), then `u = U + ν t ΔU`, `p = P` and the
residual as force give a compact flow with `f(0, ·) = 0` and `u(0, ·) = U`. This is not
formalized, and the reference was not opened. On an open time interval a force-free compact flow
with `ν > 0` is zero (analyticity in space, on paper; see below).

The bounds are necessary conditions on the force and do not detect blowup: a force that is zero,
or such a gradient, implies that the energy tensor is isotropic, and the converse is not claimed.
On paper, not formalized: an isotropic energy tensor does not exclude blowup, because the
equation is covariant under rotations and translations, flows with disjoint supports can be
added, and the images of one flow with energy tensor `Q` under the 24 rotations of a cube,
placed in disjoint balls, together have the energy tensor `8 (tr Q) I`.

Known on paper, not formalized (the statement and its sources, C. Kahane 1969 and K. Masuda
1967, are in `NavierStokes.Relax.Reduction`): for `ν > 0` a smooth solution whose force is a
gradient on an open time interval is real analytic in the space variable at each time of that
interval, so it vanishes there if its velocity has compact support. Hence, for `ν > 0`, the
force of a compactly supported flow is not a gradient on any time slab on which the velocity is
not zero.

Nothing is proved for flows that are not compactly supported, no constant is claimed to be
optimal, and the identities are proved for smooth fields and smooth test functions on `ℝ³` only.

## Implementation notes

`Dφ(x) v` is `fderiv ℝ φ x v`, `D²φ(x)(v, w)` is `fderiv ℝ (fderiv ℝ φ) x v w` and `Δ` is
Mathlib's Laplacian. The divergence condition enters only as `∫ Dψ(x)(u) dx = 0` for all smooth
`ψ` (`Moments.integral_fderiv_velocity`). This property passes to directional derivatives of `u`
(`Moments.integral_fderiv_fderiv_eq_zero`) by one integration by parts and the symmetry of
`D²ψ`, which gives the viscous term, and to the time derivative by differentiating under the
integral, so no third derivatives of `u` and no pointwise equation for `div ∂ₜu` or `div Δu` are
used. The identity on one slice needs the integrability of `x ↦ Dφ(x)(∂ₜu)`: a time slice does
not control the time derivative, which there is the total `temporalDerivative`. The centre `c`
of the moments is free because the net force vanishes.

Nearest existing statements: the tree has the tested Poisson equation for the pressure
difference of two solutions with the same residual at viscosity one and a test function of
compact support (`NavierStokesR3.ConservativeDifference.weak_pressure_poisson`); PDEAtlas has the
pointwise pressure equation
(`IncompressibleFlow.pressurePoissonResidual_eq_zero_of_eventually_momentum_eq`) and the identity
for the transport term with compact support on the test function instead of the field
(`NavierStokes.integral_advective_inner_gradient`). Here the test function is arbitrary. The
bound for `Q⁰` is the Cauchy–Schwarz inequality for the pairing of `Q⁰` with the trace-free part
of the symmetrized tensor `(x - c) ⊗ f`, whose squared norm is
`|x - c|² |f|² / 2 + ((x - c) · f)² / 6`.

## References

The identities are classical; the sources below are cited for them and were not used in the
proofs.

* S. Chandrasekhar, *Ellipsoidal Figures of Equilibrium*, Yale University Press, 1969: the tensor
  virial theorem.
* S. Yu. Dobrokhotov and A. I. Shafarevich, *Some integral identities and remarks on the decay at
  infinity of the solutions to the Navier–Stokes equations in the entire space*, Russian Journal
  of Mathematical Physics 2 (1994): the conditions `∫ uᵢ uⱼ = c δᵢⱼ` for unforced localized flows.
* L. Brandolese and Y. Meyer, *On the instantaneous spreading for the Navier–Stokes system in the
  whole space*, ESAIM: Control, Optimisation and Calculus of Variations 8 (2002): the same
  conditions as an obstruction to localization.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff Laplacian InnerProductSpace

namespace NavierStokesR3

open ProblemStatement
open NavierStokes.ProblemStatement (temporalDerivative spatialDerivative advection
  spatialDivergence spatialLaplacian pressureGradient coordinateVector)
open NavierStokes.PeriodicUniqueness (slab time_differentiable_at_interior
  spatialLaplacian_contDiff pressureGradient_contDiff component_contDiff)

namespace Moments

/-! ## Fields that integrate to zero against every gradient -/

/-- A function that vanishes wherever a compactly supported function vanishes has compact
support. -/
private theorem hasCompactSupport_of_imp {X Y Z : Type*} [TopologicalSpace X] [Zero Y] [Zero Z]
    {f : X → Y} {g : X → Z} (hf : HasCompactSupport f) (h : ∀ x, f x = 0 → g x = 0) :
    HasCompactSupport g := by
  apply hf.mono
  intro x hx
  rw [Function.mem_support] at hx ⊢
  exact fun h0 ↦ hx (h x h0)

/-- For a smooth `ψ`, the derivative at `x` of `y ↦ Dψ(y) v` in the direction `w` is the second
derivative `D²ψ(x)(v, w)`. -/
private theorem fderiv_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (x v w : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ ψ y v) x w = fderiv ℝ (fderiv ℝ ψ) x v w := by
  have h2 : ContDiffAt ℝ 2 ψ x := hψ.contDiffAt.of_le (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  simpa using (h2.isSymmSndFDerivAt (by simp)).eq w v

/-- `x ↦ Dφ(x) (V x)` is integrable for a smooth `φ` and a continuous `V` of compact support. -/
private theorem integrable_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {φ : E → ℝ} {V : E → E} (hφ : ContDiff ℝ ∞ φ) (hV : Continuous V)
    (hcV : HasCompactSupport V) : Integrable (fun x ↦ fderiv ℝ φ x (V x)) μ :=
  ((hφ.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).continuous.clm_apply
    hV).integrable_of_hasCompactSupport
    (hasCompactSupport_of_imp hcV fun _ h0 ↦ by simp only [h0, map_zero])

/-- Let `V` be a smooth field of compact support on a finite-dimensional real normed space such
that `∫ Dψ(x) (V x) dx = 0` for every smooth `ψ`, the weak form of `div V = 0`. Then every
directional derivative `x ↦ DV(x) v` of `V` has the same property. -/
theorem integral_fderiv_fderiv_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {V : E → E} (hV : ContDiff ℝ ∞ V) (hcV : HasCompactSupport V)
    (hdiv : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → ∫ x, fderiv ℝ ψ x (V x) ∂μ = 0) (v : E)
    (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) : ∫ x, fderiv ℝ ψ x (fderiv ℝ V x v) ∂μ = 0 := by
  have hdψ : ContDiff ℝ ∞ (fderiv ℝ ψ) := hψ.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)
  have hparts := PDE.Analysis.integral_bilinear_fderiv_eq_neg (μ := μ)
    (ContinuousLinearMap.apply ℝ ℝ : E →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ) v
    (hV.of_le (by simp)) (hdψ.of_le (by simp)) hcV
  simp only [ContinuousLinearMap.apply_apply] at hparts
  have hcongr : ∫ x, fderiv ℝ (fderiv ℝ ψ) x v (V x) ∂μ =
      ∫ x, fderiv ℝ (fun y ↦ fderiv ℝ ψ y v) x (V x) ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x ↦ (fderiv_fderiv_apply hψ x v (V x)).symm)
  rw [hcongr, hdiv (fun y ↦ fderiv ℝ ψ y v) (hdψ.clm_apply (contDiff_const (c := v)))] at hparts
  linarith

/-- The transport term tested against a gradient. Let `U` be a smooth field of compact support
such that `∫ Dψ(x) (U x) dx = 0` for every smooth `ψ`. Then for every smooth `φ`,
`∫ Dφ(x) (DU(x) (U x)) dx = -∫ D²φ(x)(U x, U x) dx`. -/
theorem integral_fderiv_advection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {U : E → E}
    (hU : ContDiff ℝ ∞ U) (hcU : HasCompactSupport U)
    (hdiv : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → ∫ x, fderiv ℝ ψ x (U x) ∂μ = 0)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∫ x, fderiv ℝ φ x (fderiv ℝ U x (U x)) ∂μ =
      -∫ x, fderiv ℝ (fderiv ℝ φ) x (U x) (U x) ∂μ := by
  have hdφ : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)
  have hdU : ContDiff ℝ ∞ (fderiv ℝ U) := hU.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)
  have hi1 : Integrable (fun x ↦ fderiv ℝ φ x (fderiv ℝ U x (U x))) μ :=
    integrable_fderiv_apply hφ (hdU.clm_apply hU).continuous
      (hasCompactSupport_of_imp hcU fun _ h0 ↦ by simp only [h0, map_zero])
  have hi2 : Integrable (fun x ↦ fderiv ℝ (fderiv ℝ φ) x (U x) (U x)) μ :=
    (((hdφ.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply hU).clm_apply
      hU).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_of_imp hcU fun _ h0 ↦ by simp only [h0, map_zero])
  have hz := hdiv (fun y ↦ fderiv ℝ φ y (U y)) (hdφ.clm_apply hU)
  have hpt : (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ φ y (U y)) x (U x)) = fun x ↦
      fderiv ℝ φ x (fderiv ℝ U x (U x)) + fderiv ℝ (fderiv ℝ φ) x (U x) (U x) := by
    funext x
    rw [fderiv_clm_apply (hdφ.differentiable (by simp) x) (hU.differentiable (by simp) x)]
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  rw [hpt, integral_add hi1 hi2] at hz
  linarith

/-! ## The spatial terms of the equation -/

/-- A smooth divergence-free time slice of compact support integrates to zero against the
derivative of every smooth function: `∫ Dψ(x) (u(t, x)) dx = 0`. -/
theorem integral_fderiv_velocity {u : VelocityField} {t : ℝ}
    (hu : ContDiff ℝ ∞ fun x : ℝ^3 ↦ u (t, x))
    (hcu : HasCompactSupport fun x : ℝ^3 ↦ u (t, x))
    (hdiv : ∀ x : ℝ^3, spatialDivergence u t x = 0) (ψ : ℝ^3 → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    ∫ x, fderiv ℝ ψ x (u (t, x)) = 0 := by
  have h0 : ∀ x : ℝ^3, (∑ i : Fin 3, ∂[i] (fun y : ℝ^3 ↦ u (t, y)) x i) = 0 := hdiv
  rw [CompactEnergy.integral_fderiv_apply hψ hu hcu]
  simp only [h0, mul_zero, integral_zero, neg_zero]

/-- Mathlib's Laplacian of a function on `ℝ³` is the trace of its second derivative in the
standard basis. No regularity is assumed: both sides are total. -/
theorem laplacian_eq_sum (φ : ℝ^3 → ℝ) (x : ℝ^3) :
    Δ φ x = ∑ i : Fin 3, fderiv ℝ (fderiv ℝ φ) x (coordinateVector i) (coordinateVector i) := by
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ
    (EuclideanSpace.basisFun (Fin 3) ℝ)) x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, EuclideanSpace.basisFun_apply,
    coordinateVector]

/-- The viscous term tested against a gradient vanishes. For a smooth time slice of compact
support with `∫ Dψ(x) (u(t, x)) dx = 0` for every smooth `ψ`, and every smooth `φ`,
`∫ Dφ(x) (Δu(t, x)) dx = 0`. -/
theorem integral_fderiv_laplacian {u : VelocityField} {t : ℝ}
    (hu : ContDiff ℝ ∞ fun x : ℝ^3 ↦ u (t, x))
    (hcu : HasCompactSupport fun x : ℝ^3 ↦ u (t, x))
    (hdiv : ∀ ψ : ℝ^3 → ℝ, ContDiff ℝ ∞ ψ → ∫ x, fderiv ℝ ψ x (u (t, x)) = 0)
    {φ : ℝ^3 → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∫ x, fderiv ℝ φ x (spatialLaplacian u t x) = 0 := by
  have h1 (i : Fin 3) : ContDiff ℝ ∞
      fun y : ℝ^3 ↦ fderiv ℝ (fun z : ℝ^3 ↦ u (t, z)) y (coordinateVector i) :=
    (hu.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply
      (contDiff_const (c := coordinateVector i))
  have hc1 (i : Fin 3) : HasCompactSupport
      fun y : ℝ^3 ↦ fderiv ℝ (fun z : ℝ^3 ↦ u (t, z)) y (coordinateVector i) :=
    hcu.fderiv_apply ℝ (coordinateVector i)
  have hint (i : Fin 3) : Integrable fun x : ℝ^3 ↦ fderiv ℝ φ x
      (fderiv ℝ (fun y : ℝ^3 ↦ fderiv ℝ (fun z : ℝ^3 ↦ u (t, z)) y (coordinateVector i)) x
        (coordinateVector i)) :=
    integrable_fderiv_apply hφ
      (((h1 i).fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply
        (contDiff_const (c := coordinateVector i))).continuous
      ((hc1 i).fderiv_apply ℝ (coordinateVector i))
  have hpt : (fun x : ℝ^3 ↦ fderiv ℝ φ x (spatialLaplacian u t x)) = fun x ↦
      ∑ i : Fin 3, fderiv ℝ φ x
        (fderiv ℝ (fun y : ℝ^3 ↦ fderiv ℝ (fun z : ℝ^3 ↦ u (t, z)) y (coordinateVector i)) x
          (coordinateVector i)) := by
    funext x
    simp only [spatialLaplacian, spatialDerivative, map_sum]
  rw [hpt, integral_finsetSum _ fun i _ ↦ hint i]
  exact Finset.sum_eq_zero fun i _ ↦
    integral_fderiv_fderiv_eq_zero (h1 i) (hc1 i)
      (integral_fderiv_fderiv_eq_zero hu hcu hdiv (coordinateVector i)) (coordinateVector i) φ hφ

/-- The pressure term tested against a gradient. For a smooth time slice of the pressure with
compact support and every smooth `φ`, `∫ Dφ(x) (∇p(t, x)) dx = -∫ p(t, x) Δφ(x) dx`. -/
theorem integral_fderiv_pressureGradient {p : PressureField} {t : ℝ}
    (hp : ContDiff ℝ ∞ fun x : ℝ^3 ↦ p (t, x))
    (hcp : HasCompactSupport fun x : ℝ^3 ↦ p (t, x))
    {φ : ℝ^3 → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∫ x, fderiv ℝ φ x (pressureGradient p t x) = -∫ x, p (t, x) * Δ φ x := by
  have hg (i : Fin 3) : ContDiff ℝ ∞ fun y : ℝ^3 ↦ fderiv ℝ φ y (coordinateVector i) :=
    (hφ.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply
      (contDiff_const (c := coordinateVector i))
  have hint1 (i : Fin 3) : Integrable fun x : ℝ^3 ↦
      fderiv ℝ (fun y : ℝ^3 ↦ p (t, y)) x (coordinateVector i) *
        fderiv ℝ φ x (coordinateVector i) :=
    (((hp.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply
      (contDiff_const (c := coordinateVector i))).continuous.mul
        (hg i).continuous).integrable_of_hasCompactSupport
      (hcp.fderiv_apply ℝ (coordinateVector i)).mul_right
  have hint2 (i : Fin 3) : Integrable fun x : ℝ^3 ↦ p (t, x) *
      fderiv ℝ (fun y : ℝ^3 ↦ fderiv ℝ φ y (coordinateVector i)) x (coordinateVector i) :=
    (hp.continuous.mul (((hg i).fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply
      (contDiff_const (c := coordinateVector i))).continuous).integrable_of_hasCompactSupport
      hcp.mul_right
  have hgrad : (fun x : ℝ^3 ↦ fderiv ℝ φ x (pressureGradient p t x)) = fun x ↦
      ∑ i : Fin 3, fderiv ℝ (fun y : ℝ^3 ↦ p (t, y)) x (coordinateVector i) *
        fderiv ℝ φ x (coordinateVector i) := by
    funext x
    simp only [pressureGradient, map_sum, map_smul, smul_eq_mul]
  have hlap : (fun x : ℝ^3 ↦ p (t, x) * Δ φ x) = fun x ↦ ∑ i : Fin 3, p (t, x) *
      fderiv ℝ (fun y : ℝ^3 ↦ fderiv ℝ φ y (coordinateVector i)) x (coordinateVector i) := by
    funext x
    rw [laplacian_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fderiv_fderiv_apply hφ]
  rw [hgrad, hlap, integral_finsetSum _ fun i _ ↦ hint1 i,
    integral_finsetSum _ fun i _ ↦ hint2 i, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PDE.Analysis.integral_mul_fderiv_eq_neg (μ := (volume : Measure ℝ^3)) (coordinateVector i)
    (hp.of_le (by simp)) ((hg i).of_le (by simp)) hcp, neg_neg]

/-- The transport term vanishes where the velocity vanishes. -/
private theorem advection_eq_zero {u : VelocityField} {t : ℝ} {x : ℝ^3} (h0 : u (t, x) = 0) :
    advection u t x = 0 := by
  unfold advection
  rw [h0, map_zero]

/-- The Laplacian vanishes off the closed support of the time slice. -/
private theorem spatialLaplacian_eq_zero {u : VelocityField} {t : ℝ} {x : ℝ^3}
    (hx : x ∉ tsupport fun y : ℝ^3 ↦ u (t, y)) : spatialLaplacian u t x = 0 := by
  change PDE.laplacian (fun y : ℝ^3 ↦ u (t, y)) x = 0
  exact EuclideanLaplacian.laplacian_eq_zero_of_notMem_tsupport hx

/-- The pressure gradient vanishes off the closed support of the time slice. -/
private theorem pressureGradient_eq_zero {p : PressureField} {t : ℝ} {x : ℝ^3}
    (hx : x ∉ tsupport fun y : ℝ^3 ↦ p (t, y)) : pressureGradient p t x = 0 := by
  simp [pressureGradient, fderiv_of_notMem_tsupport ℝ hx]

/-! ## The time derivative -/

/-- The time derivative of a field that is smooth on a slab is continuous in space at interior
times. -/
theorem temporalDerivative_continuous {a b t : ℝ} {u : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (slab a b)) (ht : t ∈ Ioo a b) :
    Continuous fun x : ℝ^3 ↦ temporalDerivative u t x :=
  Core.ParameterIntegral.continuous_slice
    (g := fun z : SpaceTime ↦ temporalDerivative u z.1 z.2)
    (CompactTimeIntegral.continuousOn_timeDeriv_of_contDiffOn (hu.of_le (by simp))) ht

/-- The time derivative of a field vanishes outside a set that contains the spatial supports of
the field at all times of an interval around `t`. No regularity is assumed. -/
theorem temporalDerivative_eq_zero {a b t : ℝ} {u : VelocityField} {K : Set ℝ^3}
    (hsupp : ∀ r ∈ Icc a b, tsupport (fun x : ℝ^3 ↦ u (r, x)) ⊆ K) (ht : t ∈ Ioo a b)
    {x : ℝ^3} (hx : x ∉ K) : temporalDerivative u t x = 0 := by
  have h : (fun s : ℝ ↦ u (s, x)) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ^3) :=
    eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun r hr ↦
      CompactEnergy.zero_outside (hsupp r (Ioo_subset_Icc_self hr)) hx
  unfold temporalDerivative
  rw [h.fderiv_eq (𝕜 := ℝ), (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ^3) t).fderiv, _root_.zero_apply]

/-- The time derivative of a compactly supported divergence-free flow integrates to zero against
every gradient. If `u` is smooth on the slab `[a, b] × ℝ³`, divergence free and supported in a
compact set `K` at every time of `[a, b]`, then `∫ Dφ(x) (∂ₜu(t, x)) dx = 0` for every `a < t < b`
and every smooth `φ`. -/
theorem integral_fderiv_temporalDerivative {a b t : ℝ} {u : VelocityField} {K : Set ℝ^3}
    (hK : IsCompact K) (hu : ContDiffOn ℝ ∞ u (slab a b))
    (hsupp : ∀ r ∈ Icc a b, tsupport (fun x : ℝ^3 ↦ u (r, x)) ⊆ K)
    (hdiv : ∀ r ∈ Icc a b, ∀ x : ℝ^3, spatialDivergence u r x = 0)
    (ht : t ∈ Ioo a b) {φ : ℝ^3 → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∫ x, fderiv ℝ φ x (temporalDerivative u t x) = 0 := by
  have hdφ : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)
  have hF : ContDiffOn ℝ 1 (fun z : ℝ × ℝ^3 ↦ fderiv ℝ φ z.2 (u z)) (Icc a b ×ˢ univ) :=
    ((hdφ.comp (contDiff_snd (E := ℝ) (F := ℝ^3))).contDiffOn.clm_apply hu).of_le (by simp)
  have hder := CompactTimeIntegral.hasDerivAt_integral_of_contDiffOn_of_hasDerivAt
    (G := fun x : ℝ^3 ↦ fderiv ℝ φ x (temporalDerivative u t x)) hK hF
    (fun r hr x hx ↦ by
      change fderiv ℝ φ x (u (r, x)) = 0
      rw [CompactEnergy.zero_outside (hsupp r hr) hx, map_zero])
    ht fun x ↦ (fderiv ℝ φ x).hasFDerivAt.comp_hasDerivAt t
      (time_differentiable_at_interior hu ht x).hasDerivAt
  have hzero : (fun r : ℝ ↦ ∫ x : ℝ^3, fderiv ℝ φ x (u (r, x))) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
    eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun r hr ↦
      integral_fderiv_velocity (hu.contDiff_prodMk_right hr)
        (CompactEnergy.slice_compact hK (hsupp r hr)) (hdiv r hr) φ hφ
  exact (hder.congr_of_eventuallyEq hzero.symm).unique (hasDerivAt_const t (0 : ℝ))

/-! ## The identity on one time slice -/

/-- The moment identity on one time slice, with the time derivative. Let the time slices of `u`
and `p` at time `t` be smooth with compact support, with `div u = 0`, and let `φ` be smooth. If
`x ↦ Dφ(x) (∂ₜu(t, x))` is integrable, the Navier–Stokes residual `R` of `(u, p)` at viscosity `ν`
satisfies `∫ Dφ(R) = ∫ Dφ(∂ₜu) - ∫ D²φ(u, u) - ∫ p Δφ`. Nothing is assumed at other times:
`∂ₜu` is the total `temporalDerivative`, which is zero where `s ↦ u(s, x)` is not differentiable
at `t`, so `R` need not be a classical residual, and the integrability premise cannot be
dropped. -/
theorem integral_fderiv_residual {ν t : ℝ} {u : VelocityField} {p : PressureField}
    {φ : ℝ^3 → ℝ} (hu : ContDiff ℝ ∞ fun x : ℝ^3 ↦ u (t, x))
    (hp : ContDiff ℝ ∞ fun x : ℝ^3 ↦ p (t, x))
    (hcu : HasCompactSupport fun x : ℝ^3 ↦ u (t, x))
    (hcp : HasCompactSupport fun x : ℝ^3 ↦ p (t, x))
    (hdiv : ∀ x : ℝ^3, spatialDivergence u t x = 0) (hφ : ContDiff ℝ ∞ φ)
    (hW : Integrable fun x : ℝ^3 ↦ fderiv ℝ φ x (temporalDerivative u t x)) :
    ∫ x, fderiv ℝ φ x (navierStokesResidual ν u p t x) =
      (∫ x, fderiv ℝ φ x (temporalDerivative u t x)) -
        (∫ x, fderiv ℝ (fderiv ℝ φ) x (u (t, x)) (u (t, x))) - ∫ x, p (t, x) * Δ φ x := by
  have hweak := integral_fderiv_velocity hu hcu hdiv
  have hA : ∫ x, fderiv ℝ φ x (advection u t x) =
      -∫ x, fderiv ℝ (fderiv ℝ φ) x (u (t, x)) (u (t, x)) :=
    integral_fderiv_advection hu hcu hweak hφ
  have hL := integral_fderiv_laplacian hu hcu hweak hφ
  have hG := integral_fderiv_pressureGradient hp hcp hφ
  have hiA : Integrable fun x : ℝ^3 ↦ fderiv ℝ φ x (advection u t x) :=
    integrable_fderiv_apply hφ
      ((hu.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply hu).continuous
      (hasCompactSupport_of_imp hcu fun _ h0 ↦ advection_eq_zero h0)
  have hiL : Integrable fun x : ℝ^3 ↦ fderiv ℝ φ x (spatialLaplacian u t x) :=
    integrable_fderiv_apply hφ (spatialLaplacian_contDiff hu).continuous
      (HasCompactSupport.intro hcu fun _ hx ↦ spatialLaplacian_eq_zero hx)
  have hiG : Integrable fun x : ℝ^3 ↦ fderiv ℝ φ x (pressureGradient p t x) :=
    integrable_fderiv_apply hφ (pressureGradient_contDiff hp).continuous
      (HasCompactSupport.intro hcp fun _ hx ↦ pressureGradient_eq_zero hx)
  have hiWA : Integrable fun x : ℝ^3 ↦ fderiv ℝ φ x (temporalDerivative u t x) +
      fderiv ℝ φ x (advection u t x) := hW.add hiA
  have hiWAL : Integrable fun x : ℝ^3 ↦ fderiv ℝ φ x (temporalDerivative u t x) +
      fderiv ℝ φ x (advection u t x) - ν * fderiv ℝ φ x (spatialLaplacian u t x) :=
    hiWA.sub (hiL.const_mul ν)
  have hpt : (fun x : ℝ^3 ↦ fderiv ℝ φ x (navierStokesResidual ν u p t x)) = fun x ↦
      fderiv ℝ φ x (temporalDerivative u t x) + fderiv ℝ φ x (advection u t x) -
        ν * fderiv ℝ φ x (spatialLaplacian u t x) + fderiv ℝ φ x (pressureGradient p t x) := by
    funext x
    simp only [navierStokesResidual, map_add, map_sub, map_smul, smul_eq_mul]
  rw [hpt, integral_add hiWAL hiG, integral_sub hiWA (hiL.const_mul ν), integral_add hW hiA,
    integral_const_mul, hA, hL, hG]
  ring

/-! ## Auxiliary lemmas -/

/-- `∑ₖ (eₖ)ᵢ (eₖ)ⱼ = δᵢⱼ` for the standard basis of `ℝ³`. -/
private theorem sum_coordinateVector_mul (i j : Fin 3) :
    ∑ k : Fin 3, coordinateVector k i * coordinateVector k j = if i = j then 1 else 0 := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [coordinateVector]

/-- The continuous bilinear form `(x, y) ↦ xᵢ yⱼ` on `ℝ³`, with its trace `δᵢⱼ`. -/
private theorem exists_coord_bilin (i j : Fin 3) :
    ∃ B : ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ, (∀ x y : ℝ^3, B x y = x i * y j) ∧
      ∑ k : Fin 3, B (coordinateVector k) (coordinateVector k) = if i = j then 1 else 0 :=
  ⟨(EuclideanSpace.proj i : ℝ^3 →L[ℝ] ℝ).smulRight (EuclideanSpace.proj j : ℝ^3 →L[ℝ] ℝ),
    fun _ _ ↦ rfl, sum_coordinateVector_mul i j⟩

/-- The Cauchy–Schwarz inequality behind the bound for the anisotropic part of the kinetic
energy tensor: for a trace-free matrix `a` and `x, y ∈ ℝ³`,
`(∑ᵢⱼ aᵢⱼ (xᵢ yⱼ + yᵢ xⱼ))² ≤ (8/3) (∑ᵢⱼ aᵢⱼ²) |x|² |y|²`. -/
private theorem sq_sum_mul_le (a : Fin 3 → Fin 3 → ℝ) (htr : a 0 0 + a 1 1 + a 2 2 = 0)
    (x y : Fin 3 → ℝ) :
    (∑ i, ∑ j, a i j * (x i * y j + y i * x j)) ^ 2 ≤
      8 / 3 * (∑ i, ∑ j, a i j ^ 2) * ((∑ i, x i ^ 2) * ∑ i, y i ^ 2) := by
  let G : Fin 3 × Fin 3 → ℝ := fun q ↦ x q.1 * y q.2 + y q.1 * x q.2 -
    if q.1 = q.2 then 2 / 3 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) else 0
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3))
    (fun q ↦ a q.1 q.2) G
  have h1 : ∑ q : Fin 3 × Fin 3, a q.1 q.2 * G q =
      ∑ i, ∑ j, a i j * (x i * y j + y i * x j) := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, G]
    simp
    linear_combination (-(2 / 3) * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2)) * htr
  have h2 : ∑ q : Fin 3 × Fin 3, a q.1 q.2 ^ 2 = ∑ i, ∑ j, a i j ^ 2 :=
    Fintype.sum_prod_type _
  have h3 : ∑ q : Fin 3 × Fin 3, G q ^ 2 = 2 * ((∑ i, x i ^ 2) * ∑ i, y i ^ 2) +
      2 / 3 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) ^ 2 := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, G]
    simp
    ring
  have hL : (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) ^ 2 ≤ (∑ i, x i ^ 2) * ∑ i, y i ^ 2 := by
    simp only [Fin.sum_univ_three]
    nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0), sq_nonneg (x 0 * y 2 - x 2 * y 0),
      sq_nonneg (x 1 * y 2 - x 2 * y 1)]
  have hS : 0 ≤ ∑ i, ∑ j, a i j ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  rw [h1, h2, h3] at hcs
  calc (∑ i, ∑ j, a i j * (x i * y j + y i * x j)) ^ 2
      ≤ (∑ i, ∑ j, a i j ^ 2) * (2 * ((∑ i, x i ^ 2) * ∑ i, y i ^ 2) +
          2 / 3 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) ^ 2) := hcs
    _ ≤ (∑ i, ∑ j, a i j ^ 2) * (8 / 3 * ((∑ i, x i ^ 2) * ∑ i, y i ^ 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) hS
    _ = 8 / 3 * (∑ i, ∑ j, a i j ^ 2) * ((∑ i, x i ^ 2) * ∑ i, y i ^ 2) := by ring

/-- The continuous bilinear form `(x, y) ↦ ∑ᵢⱼ aᵢⱼ xᵢ yⱼ` on `ℝ³` of a matrix `a`. -/
private theorem exists_bilin (a : Fin 3 → Fin 3 → ℝ) :
    ∃ B : ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ, ∀ x y : ℝ^3, B x y = ∑ i, ∑ j, a i j * (x i * y j) :=
  ⟨∑ i, ∑ j, a i j • (EuclideanSpace.proj i : ℝ^3 →L[ℝ] ℝ).smulRight
    (EuclideanSpace.proj j : ℝ^3 →L[ℝ] ℝ), fun x y ↦ by
    simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]
    rfl⟩

/-- If `0 ≤ S ≤ (√(8 S / 3) / 2) M`, then `S ≤ (2/3) M²`. -/
private theorem le_of_le_sqrt_mul {S M : ℝ} (hS : 0 ≤ S)
    (h : S ≤ Real.sqrt (8 / 3 * S) / 2 * M) : S ≤ 2 / 3 * M ^ 2 := by
  rcases hS.eq_or_lt with hS' | hS'
  · rw [← hS']
    positivity
  · have hc : Real.sqrt (8 / 3 * S) * Real.sqrt (8 / 3 * S) = 8 / 3 * S :=
      Real.mul_self_sqrt (mul_nonneg (by norm_num) hS)
    refine le_of_mul_le_mul_left ?_ hS'
    calc S * S ≤ Real.sqrt (8 / 3 * S) / 2 * M * (Real.sqrt (8 / 3 * S) / 2 * M) :=
          mul_self_le_mul_self hS h
      _ = Real.sqrt (8 / 3 * S) * Real.sqrt (8 / 3 * S) / 4 * M ^ 2 := by ring
      _ = S * (2 / 3 * M ^ 2) := by rw [hc]; ring

end Moments

/-- A smooth forced Navier–Stokes flow of compact support on an open set of times `I`. The
velocity `u` is smooth on `I × ℝ³` and divergence free, the time slices of the pressure `p` are
smooth, the spatial supports of `u` and `p` lie in the compact set `K` at every time of `I`, and
`f` is the Navier–Stokes residual of `(u, p)` at viscosity `ν` on `I × ℝ³`. Every flow with the
properties of Theorem 1.1 is one on `I = (0, 1)`
(`ProblemStatement.CandidateProperties.compactFlow`). -/
structure CompactFlow (ν : ℝ) (u : VelocityField) (p : PressureField) (f : VelocityField)
    (K : Set ℝ^3) (I : Set ℝ) : Prop where
  times_open : IsOpen I
  support_compact : IsCompact K
  velocity_smooth : ContDiffOn ℝ ∞ u (I ×ˢ univ)
  pressure_smooth : ∀ t ∈ I, ContDiff ℝ ∞ fun x : ℝ^3 ↦ p (t, x)
  velocity_support : ∀ t ∈ I, tsupport (fun x : ℝ^3 ↦ u (t, x)) ⊆ K
  pressure_support : ∀ t ∈ I, tsupport (fun x : ℝ^3 ↦ p (t, x)) ⊆ K
  divergence_free : ∀ t ∈ I, ∀ x : ℝ^3, spatialDivergence u t x = 0
  navier_stokes : ∀ t ∈ I, ∀ x : ℝ^3, navierStokesResidual ν u p t x = f (t, x)

namespace CompactFlow

variable {ν : ℝ} {u f : VelocityField} {p : PressureField} {K : Set ℝ^3} {I : Set ℝ} {t : ℝ}

/-! ## The force of a compact flow -/

/-- The velocity slices of a compact flow are smooth. -/
theorem velocity_contDiff (h : CompactFlow ν u p f K I) (ht : t ∈ I) :
    ContDiff ℝ ∞ fun x : ℝ^3 ↦ u (t, x) :=
  h.velocity_smooth.contDiff_prodMk_right ht

/-- The velocity slices of a compact flow have compact support. -/
theorem velocity_compact (h : CompactFlow ν u p f K I) (ht : t ∈ I) :
    HasCompactSupport fun x : ℝ^3 ↦ u (t, x) :=
  CompactEnergy.slice_compact h.support_compact (h.velocity_support t ht)

/-- The pressure slices of a compact flow have compact support. -/
theorem pressure_compact (h : CompactFlow ν u p f K I) (ht : t ∈ I) :
    HasCompactSupport fun x : ℝ^3 ↦ p (t, x) :=
  h.support_compact.of_isClosed_subset (isClosed_tsupport _) (h.pressure_support t ht)

/-- **The force of a compact flow has compact support in space.** The force of a compact flow
vanishes outside the compact set `K` at every time of `I`.

Why it matters: the moments of the force are then integrals of a continuous function of compact
support, and no decay of the force has to be assumed.
Proof idea: the velocity and the pressure vanish on the open set `I × Kᶜ` of space-time, so the
residual vanishes there (`navierStokesResidual_eq_zero`). -/
theorem force_eq_zero (h : CompactFlow ν u p f K I) (ht : t ∈ I) {x : ℝ^3} (hx : x ∉ K) :
    f (t, x) = 0 := by
  have hopen : I ×ˢ Kᶜ ∈ 𝓝 ((t, x) : SpaceTime) :=
    (h.times_open.prod h.support_compact.isClosed.isOpen_compl).mem_nhds ⟨ht, hx⟩
  have hu : u =ᶠ[𝓝 ((t, x) : SpaceTime)] fun _ ↦ 0 := by
    filter_upwards [hopen] with w hw
    exact CompactEnergy.zero_outside (h.velocity_support w.1 hw.1) hw.2
  have hp : p =ᶠ[𝓝 ((t, x) : SpaceTime)] fun _ ↦ 0 := by
    filter_upwards [hopen] with w hw
    exact image_eq_zero_of_notMem_tsupport (f := fun y : ℝ^3 ↦ p (w.1, y))
      fun hm ↦ hw.2 (h.pressure_support w.1 hw.1 hm)
  rw [← h.navier_stokes t ht x]
  exact navierStokesResidual_eq_zero (z := (t, x)) hu hp

/-- The force of a compact flow is continuous in space at every time of `I`. -/
theorem force_continuous (h : CompactFlow ν u p f K I) (ht : t ∈ I) :
    Continuous fun x : ℝ^3 ↦ f (t, x) := by
  obtain ⟨a, b, hab, hsub⟩ := PDE.Analysis.IsSmoothFamilyOn.exists_Icc_subset h.times_open ht
  have hu := h.velocity_contDiff ht
  have hW := Moments.temporalDerivative_continuous
    (h.velocity_smooth.mono (Set.prod_mono hsub (Subset.refl _))) hab
  have hA : Continuous fun x : ℝ^3 ↦ advection u t x :=
    ((hu.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply hu).continuous
  have hL := (spatialLaplacian_contDiff hu).continuous
  have hG := (pressureGradient_contDiff (h.pressure_smooth t ht)).continuous
  have heq : (fun x : ℝ^3 ↦ f (t, x)) = fun x ↦ temporalDerivative u t x + advection u t x -
      ν • spatialLaplacian u t x + pressureGradient p t x :=
    funext fun x ↦ (h.navier_stokes t ht x).symm
  rw [heq]
  exact ((hW.add hA).sub (hL.const_smul ν)).add hG

/-- The force of a compact flow is integrable in space at every time of `I`. -/
theorem force_integrable (h : CompactFlow ν u p f K I) (ht : t ∈ I) :
    Integrable fun x : ℝ^3 ↦ f (t, x) :=
  (h.force_continuous ht).integrable_of_hasCompactSupport
    (HasCompactSupport.intro h.support_compact fun _ hx ↦ h.force_eq_zero ht hx)

/-! ## The moment identity -/

/-- **The moment identity.** For every compact flow, every time `t ∈ I` and every smooth function
`φ` on `ℝ³`, `∫ D²φ(x)(u, u) dx + ∫ p Δφ dx = -∫ Dφ(x) f dx`, with `u`, `p`, `f` at time `t`.
No support or growth condition is imposed on `φ`.

Why it matters: every statement of this file about the force of a compact flow is this identity
for one choice of `φ`.
Proof idea: test the equation with `Dφ` on the time slice (`Moments.integral_fderiv_residual`).
The term of the time derivative vanishes (`Moments.integral_fderiv_temporalDerivative`), because
the flow is smooth, divergence free and supported in `K` on a time interval around `t`. -/
theorem moment_identity (h : CompactFlow ν u p f K I) (ht : t ∈ I) {φ : ℝ^3 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) :
    (∫ x, fderiv ℝ (fderiv ℝ φ) x (u (t, x)) (u (t, x))) + ∫ x, p (t, x) * Δ φ x =
      -∫ x, fderiv ℝ φ x (f (t, x)) := by
  obtain ⟨a, b, hab, hsub⟩ := PDE.Analysis.IsSmoothFamilyOn.exists_Icc_subset h.times_open ht
  have hus : ContDiffOn ℝ ∞ u (slab a b) :=
    h.velocity_smooth.mono (Set.prod_mono hsub (Subset.refl _))
  have hsupp : ∀ r ∈ Icc a b, tsupport (fun x : ℝ^3 ↦ u (r, x)) ⊆ K :=
    fun r hr ↦ h.velocity_support r (hsub hr)
  have hW : Integrable fun x : ℝ^3 ↦ fderiv ℝ φ x (temporalDerivative u t x) :=
    Moments.integrable_fderiv_apply hφ (Moments.temporalDerivative_continuous hus hab)
      (HasCompactSupport.intro h.support_compact fun _ hx ↦
        Moments.temporalDerivative_eq_zero hsupp hab hx)
  have hI := Moments.integral_fderiv_residual (ν := ν) (h.velocity_contDiff ht)
    (h.pressure_smooth t ht) (h.velocity_compact ht) (h.pressure_compact ht)
    (h.divergence_free t ht) hφ hW
  rw [Moments.integral_fderiv_temporalDerivative h.support_compact hus hsupp
    (fun r hr ↦ h.divergence_free r (hsub hr)) hab hφ] at hI
  have hf : (fun x : ℝ^3 ↦ fderiv ℝ φ x (f (t, x))) =
      fun x ↦ fderiv ℝ φ x (navierStokesResidual ν u p t x) :=
    funext fun x ↦ by rw [h.navier_stokes t ht x]
  rw [hf, hI]
  ring

/-- Every continuous linear functional of the force of a compact flow has integral zero. -/
theorem integral_clm_force (h : CompactFlow ν u p f K I) (ht : t ∈ I) (L : ℝ^3 →L[ℝ] ℝ) :
    ∫ x, L (f (t, x)) = 0 := by
  have h2 (x : ℝ^3) : fderiv ℝ (fderiv ℝ ⇑L) x = 0 := by
    rw [show fderiv ℝ ⇑L = fun _ ↦ L from funext fun _ ↦ L.fderiv]
    exact (hasFDerivAt_const (𝕜 := ℝ) L x).fderiv
  have hΔ (x : ℝ^3) : Δ (⇑L) x = 0 := by
    rw [Moments.laplacian_eq_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by simp only [h2, _root_.zero_apply]
  have hm := h.moment_identity ht (φ := ⇑L) L.contDiff
  simp only [h2, hΔ, ContinuousLinearMap.fderiv, _root_.zero_apply, mul_zero, integral_zero,
    add_zero] at hm
  linarith

/-- **The net force vanishes.** The net force of a compact flow vanishes at every time of `I`:
`∫ f(t, x) dx = 0`.

Why it matters: a compactly supported flow is not driven by a force with a net push, and the
first moments of its force do not depend on the centre about which they are taken.
Proof idea: by `integral_clm_force`, the moment identity for a linear `φ`, the linear functional
`v ↦ ⟨∫ f, v⟩` of the force has integral zero. So `‖∫ f‖² = 0`. -/
theorem integral_force (h : CompactFlow ν u p f K I) (ht : t ∈ I) : ∫ x, f (t, x) = 0 := by
  have hL := h.integral_clm_force ht (innerSL ℝ (∫ x, f (t, x)))
  rw [(innerSL ℝ (∫ x, f (t, x))).integral_comp_comm (h.force_integrable ht),
    innerSL_apply_apply, inner_self_eq_zero] at hL
  exact hL

/-! ## Quadratic test functions: the virial theorems -/

/-- **The tensor virial theorem for a bilinear form.** For every compact flow, every `t ∈ I` and
every continuous bilinear form `B` on `ℝ³`, the test function `x ↦ B(x, x)` gives
`∫ (B(x, f) + B(f, x)) dx = -2 ∫ B(u, u) dx - 2 (tr B) ∫ p dx`, with `tr B = ∑ᵢ B(eᵢ, eᵢ)`.

Why it matters: it is the general form of the virial theorems. `tensor_virial` and
`scalar_virial` are its cases `B(x, y) = xᵢ yⱼ` and `B(x, y) = x · y`.
Proof idea: the moment identity for `φ(x) = B(x, x)`. The derivative of `φ` at `x` is
`v ↦ B(x, v) + B(v, x)`, its second derivative is `(v, w) ↦ B(v, w) + B(w, v)` and its Laplacian
is `2 tr B`. -/
theorem quadratic_moment (h : CompactFlow ν u p f K I) (ht : t ∈ I)
    (B : ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ) :
    ∫ x, (B x (f (t, x)) + B (f (t, x)) x) =
      -2 * (∫ x, B (u (t, x)) (u (t, x))) -
        2 * (∑ i : Fin 3, B (coordinateVector i) (coordinateVector i)) * ∫ x, p (t, x) := by
  have hd (x : ℝ^3) : HasFDerivAt (fun y : ℝ^3 ↦ B y y) (B x + B.flip x) x :=
    (B.hasFDerivAt.clm_apply (hasFDerivAt_id x)).congr_fderiv (by simp)
  have h1 : fderiv ℝ (fun y : ℝ^3 ↦ B y y) = ⇑(B + B.flip) :=
    funext fun x ↦ (hd x).fderiv.trans (_root_.add_apply B B.flip x).symm
  have h2 (x : ℝ^3) : fderiv ℝ (fderiv ℝ fun y : ℝ^3 ↦ B y y) x = B + B.flip := by
    rw [h1]
    exact (B + B.flip).fderiv
  have hΔ (x : ℝ^3) : Δ (fun y : ℝ^3 ↦ B y y) x =
      2 * ∑ i : Fin 3, B (coordinateVector i) (coordinateVector i) := by
    rw [Moments.laplacian_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [h2, _root_.add_apply, ContinuousLinearMap.flip_apply]
    ring
  have e1 : (fun x : ℝ^3 ↦ fderiv ℝ (fderiv ℝ fun y : ℝ^3 ↦ B y y) x (u (t, x)) (u (t, x))) =
      fun x ↦ 2 * B (u (t, x)) (u (t, x)) := funext fun x ↦ by
    simp only [h2, _root_.add_apply, ContinuousLinearMap.flip_apply]
    ring
  have e2 : (fun x : ℝ^3 ↦ p (t, x) * Δ (fun y : ℝ^3 ↦ B y y) x) = fun x ↦
      (2 * ∑ i : Fin 3, B (coordinateVector i) (coordinateVector i)) * p (t, x) :=
    funext fun x ↦ by rw [hΔ, mul_comm (p (t, x))]
  have e3 : (fun x : ℝ^3 ↦ fderiv ℝ (fun y : ℝ^3 ↦ B y y) x (f (t, x))) =
      fun x ↦ B x (f (t, x)) + B (f (t, x)) x := funext fun x ↦ by
    rw [(hd x).fderiv, _root_.add_apply, ContinuousLinearMap.flip_apply]
  have hm := h.moment_identity ht (φ := fun y : ℝ^3 ↦ B y y) (B.contDiff.clm_apply contDiff_id)
  rw [e1, e2, e3, integral_const_mul, integral_const_mul] at hm
  linarith

/-- **The tensor virial theorem in coordinates.** For every compact flow (velocity and pressure
supported in one compact set, as for every flow with the properties of Theorem 1.1 on `(0, 1)`),
every viscosity, every `t ∈ I` and all `i`, `j`,
`∫ (xᵢ fⱼ + xⱼ fᵢ) dx = -2 ∫ uᵢ uⱼ dx - 2 δᵢⱼ ∫ p dx`.

Why it matters: the symmetrized first moments of the force are fixed by the flow at each time.
So at a time at which the force vanishes the kinetic energy tensor is isotropic
(`energy_tensor_of_force_eq_zero`). For a flow of Theorem 1.1 this includes every time
`0 < t < 1` at which the force is real-analytic in space
(`NavierStokes.AnalyticForce.force_eq_zero_of_analyticOnNhd`; the two are combined in
`NavierStokes.AnalyticForce.energy_tensor_of_analyticOnNhd`).
Proof idea: `quadratic_moment` for the bilinear form `B(x, y) = xᵢ yⱼ`, whose trace is `δᵢⱼ`. -/
@[answers force : all]
theorem tensor_virial (h : CompactFlow ν u p f K I) (ht : t ∈ I) (i j : Fin 3) :
    ∫ x : ℝ^3, (x i * f (t, x) j + x j * f (t, x) i) =
      -2 * (∫ x, u (t, x) i * u (t, x) j) - 2 * (if i = j then 1 else 0) * ∫ x, p (t, x) := by
  obtain ⟨B, hB, hBtr⟩ := Moments.exists_coord_bilin i j
  have hb := h.quadratic_moment ht B
  rw [hBtr] at hb
  simp only [hB] at hb
  have hpt : (fun x : ℝ^3 ↦ x i * f (t, x) j + x j * f (t, x) i) =
      fun x ↦ x i * f (t, x) j + f (t, x) i * x j := funext fun x ↦ by ring
  rw [hpt, hb]

/-- **The scalar virial theorem.** For every compact flow and every `t ∈ I`,
`∫ x · f dx = -∫ |u|² dx - 3 ∫ p dx`.

Why it matters: at a time without force it gives the integral of the pressure,
`∫ p = -(1/3) ∫ |u|²` (`integral_pressure_of_force_eq_zero`).
Proof idea: `quadratic_moment` for the inner product `B(x, y) = x · y`, whose trace is `3`. -/
theorem scalar_virial (h : CompactFlow ν u p f K I) (ht : t ∈ I) :
    ∫ x : ℝ^3, ⟪x, f (t, x)⟫_ℝ = -(∫ x, ‖u (t, x)‖ ^ 2) - 3 * ∫ x, p (t, x) := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ, ∀ x y : ℝ^3, B x y = ⟪x, y⟫_ℝ :=
    ⟨innerSL ℝ, fun x y ↦ innerSL_apply_apply ℝ x y⟩
  have hn (k : Fin 3) : ⟪coordinateVector k, coordinateVector k⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, coordinateVector, PiLp.norm_single, norm_one, one_pow]
  have htr : ∑ k : Fin 3, B (coordinateVector k) (coordinateVector k) = 3 :=
    calc ∑ k : Fin 3, B (coordinateVector k) (coordinateVector k)
        = ∑ _k : Fin 3, (1 : ℝ) := Finset.sum_congr rfl fun k _ ↦ (hB _ _).trans (hn k)
      _ = 3 := by simp
  have e1 : (fun x : ℝ^3 ↦ B x (f (t, x)) + B (f (t, x)) x) =
      fun x ↦ 2 * ⟪x, f (t, x)⟫_ℝ := funext fun x ↦ by
    rw [hB, hB, real_inner_comm x (f (t, x))]
    ring
  have e2 : (fun x : ℝ^3 ↦ B (u (t, x)) (u (t, x))) = fun x ↦ ‖u (t, x)‖ ^ 2 :=
    funext fun x ↦ by rw [hB, real_inner_self_eq_norm_sq]
  have hb := h.quadratic_moment ht B
  rw [e1, e2, htr, integral_const_mul] at hb
  linarith

/-! ## Times without force -/

/-- At a time at which the force of a compact flow vanishes, the integral of the pressure is
minus one third of the integral of `|u|²`.

Why it matters: it removes the pressure from the tensor virial theorem at such a time.
Proof idea: the scalar virial theorem with `f(t, ·) = 0`. -/
theorem integral_pressure_of_force_eq_zero (h : CompactFlow ν u p f K I) (ht : t ∈ I)
    (h0 : ∀ x, f (t, x) = 0) : ∫ x, p (t, x) = -(∫ x, ‖u (t, x)‖ ^ 2) / 3 := by
  have hs := h.scalar_virial ht
  simp only [h0, inner_zero_right, integral_zero] at hs
  linarith

/-- **Without force the kinetic energy tensor is isotropic.** At a time at which the force of a
compact flow vanishes, the kinetic energy tensor is a multiple of the identity:
`∫ uᵢ uⱼ dx = (δᵢⱼ / 3) ∫ |u|² dx` for all `i`, `j`.

Why it matters: a compactly supported flow whose kinetic energy tensor is anisotropic at a time
has a force that is not zero at that time.
Proof idea: the tensor virial theorem with `f(t, ·) = 0`, and
`integral_pressure_of_force_eq_zero` for the integral of the pressure. -/
theorem energy_tensor_of_force_eq_zero (h : CompactFlow ν u p f K I) (ht : t ∈ I)
    (h0 : ∀ x, f (t, x) = 0) (i j : Fin 3) :
    ∫ x, u (t, x) i * u (t, x) j = if i = j then (∫ x, ‖u (t, x)‖ ^ 2) / 3 else 0 := by
  have hv := h.tensor_virial ht i j
  have hp := h.integral_pressure_of_force_eq_zero ht h0
  have hzero : ∫ x : ℝ^3, (x i * f (t, x) j + x j * f (t, x) i) = 0 := by simp [h0]
  rw [hzero] at hv
  split_ifs at hv ⊢ <;> linarith

/-! ## Lower bounds for the force -/

/-- The first absolute moment `x ↦ |x - c| |f(t, x)|` of the force of a compact flow about a
point `c` is integrable. -/
private theorem norm_sub_mul_norm_force_integrable (h : CompactFlow ν u p f K I) (ht : t ∈ I)
    (c : ℝ^3) : Integrable fun x : ℝ^3 ↦ ‖x - c‖ * ‖f (t, x)‖ :=
  ((continuous_id.sub continuous_const).norm.mul
    (h.force_continuous ht).norm).integrable_of_hasCompactSupport
    (HasCompactSupport.intro h.support_compact fun _ hx ↦ by simp [h.force_eq_zero ht hx])

/-- **The tensor virial theorem about an arbitrary centre.** Because the net force vanishes, for
every compact flow, every `t ∈ I`, every continuous bilinear form `B` on `ℝ³` and every point
`c`, `∫ (B(x - c, f) + B(f, x - c)) dx = -2 ∫ B(u, u) dx - 2 (tr B) ∫ p dx`.

Why it matters: the bounds for the force may use its first moment about any centre.
Proof idea: `quadratic_moment`, and `integral_clm_force` for the two linear functionals
`B(c, ·)` and `B(·, c)` of the force. -/
theorem quadratic_moment_sub (h : CompactFlow ν u p f K I) (ht : t ∈ I)
    (B : ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ) (c : ℝ^3) :
    ∫ x, (B (x - c) (f (t, x)) + B (f (t, x)) (x - c)) =
      -2 * (∫ x, B (u (t, x)) (u (t, x))) -
        2 * (∑ i : Fin 3, B (coordinateVector i) (coordinateVector i)) * ∫ x, p (t, x) := by
  have hf := h.force_integrable ht
  have hint1 : Integrable fun x : ℝ^3 ↦ B x (f (t, x)) + B (f (t, x)) x :=
    ((B.continuous.clm_apply (h.force_continuous ht)).add
      ((B.continuous.comp (h.force_continuous ht)).clm_apply
        continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro h.support_compact fun _ hx ↦ by simp [h.force_eq_zero ht hx])
  have hint2 : Integrable fun x : ℝ^3 ↦ B c (f (t, x)) + B.flip c (f (t, x)) :=
    ((B c).integrable_comp hf).add ((B.flip c).integrable_comp hf)
  have hpt : (fun x : ℝ^3 ↦ B (x - c) (f (t, x)) + B (f (t, x)) (x - c)) = fun x ↦
      B x (f (t, x)) + B (f (t, x)) x - (B c (f (t, x)) + B.flip c (f (t, x))) :=
    funext fun x ↦ by
      simp only [map_sub, _root_.sub_apply, ContinuousLinearMap.flip_apply]
      ring
  rw [hpt, integral_sub hint1 hint2, h.quadratic_moment ht B,
    integral_add ((B c).integrable_comp hf) ((B.flip c).integrable_comp hf),
    h.integral_clm_force ht (B c), h.integral_clm_force ht (B.flip c)]
  ring

/-- A lower bound for the first absolute moment of the force from a trace-free quadratic moment
of the velocity. For every compact flow, every `t ∈ I`, every continuous bilinear form `B` on
`ℝ³` with `∑ᵢ B(eᵢ, eᵢ) = 0` and `|B(x, y) + B(y, x)| ≤ C |x| |y|`, and every point `c`,
`|∫ B(u, u) dx| ≤ (C / 2) ∫ |x - c| |f(t, x)| dx`.

Why it matters: it is the general form of the bound for the anisotropy. `sq_anisotropy_le` is
its case for the bilinear form of the trace-free part of the kinetic energy tensor.
Proof idea: for a trace-free `B` the pressure drops out of `quadratic_moment_sub`, and the
integrand on the left of that identity is at most `C |x - c| |f|` in absolute value. -/
theorem abs_quadratic_energy_le (h : CompactFlow ν u p f K I) (ht : t ∈ I)
    (B : ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ)
    (htr : ∑ i : Fin 3, B (coordinateVector i) (coordinateVector i) = 0) {C : ℝ}
    (hC : ∀ x y : ℝ^3, |B x y + B y x| ≤ C * (‖x‖ * ‖y‖)) (c : ℝ^3) :
    |∫ x, B (u (t, x)) (u (t, x))| ≤ C / 2 * ∫ x : ℝ^3, ‖x - c‖ * ‖f (t, x)‖ := by
  have hb := h.quadratic_moment_sub ht B c
  rw [htr] at hb
  have hbound : |∫ x, (B (x - c) (f (t, x)) + B (f (t, x)) (x - c))| ≤
      C * ∫ x : ℝ^3, ‖x - c‖ * ‖f (t, x)‖ := by
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    exact norm_integral_le_of_norm_le ((h.norm_sub_mul_norm_force_integrable ht c).const_mul C)
      (Eventually.of_forall fun x ↦ hC (x - c) (f (t, x)))
  obtain ⟨h1, h2⟩ := abs_le.mp hbound
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **A lower bound for the first absolute moment of the force from the anisotropic part of the
kinetic energy tensor.** For every compact flow, every `t ∈ I` and every point `c`, the
trace-free part `Q⁰ᵢⱼ = ∫ uᵢ uⱼ dx - (δᵢⱼ / 3) ∫ |u|² dx` of the kinetic energy tensor satisfies
`∑ᵢⱼ (Q⁰ᵢⱼ)² ≤ (2/3) (∫ |x - c| |f(t, x)| dx)²`.

Why it matters: a compactly supported flow whose kinetic energy tensor is anisotropic at a time
needs a force at that time, and the first absolute moment of the force about every point is
bounded below by the anisotropy. This holds for every flow with the properties of Theorem 1.1
at every time `0 < t < 1` (`ProblemStatement.CandidateProperties.compactFlow`).
Proof idea: `abs_quadratic_energy_le` for the bilinear form `B` of the matrix `Q⁰` itself. Then
`∫ B(u, u) = ∑ᵢⱼ (Q⁰ᵢⱼ)²`, and the constant `C` comes from the Cauchy–Schwarz inequality
`Moments.sq_sum_mul_le`. -/
@[answers force : all]
theorem sq_anisotropy_le (h : CompactFlow ν u p f K I) (ht : t ∈ I) (c : ℝ^3) :
    ∑ i : Fin 3, ∑ j : Fin 3, ((∫ x, u (t, x) i * u (t, x) j) -
        if i = j then (∫ x, ‖u (t, x)‖ ^ 2) / 3 else 0) ^ 2 ≤
      2 / 3 * (∫ x : ℝ^3, ‖x - c‖ * ‖f (t, x)‖) ^ 2 := by
  -- the products `uᵢ uⱼ` are integrable, and the trace of the energy tensor is `∫ |u|²`
  have hu := h.velocity_contDiff ht
  have huu (i j : Fin 3) : Integrable fun x : ℝ^3 ↦ u (t, x) i * u (t, x) j :=
    ((component_contDiff hu i).continuous.mul
      (component_contDiff hu j).continuous).integrable_of_hasCompactSupport
      (CompactEnergy.compact_component (h.velocity_compact ht) i).mul_right
  have h01 : Integrable fun x : ℝ^3 ↦ u (t, x) 0 * u (t, x) 0 + u (t, x) 1 * u (t, x) 1 :=
    (huu 0 0).add (huu 1 1)
  have htrQ : (∫ x, u (t, x) 0 * u (t, x) 0) + (∫ x, u (t, x) 1 * u (t, x) 1) +
      (∫ x, u (t, x) 2 * u (t, x) 2) = ∫ x, ‖u (t, x)‖ ^ 2 := by
    rw [← integral_add (huu 0 0) (huu 1 1), ← integral_add h01 (huu 2 2)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    ring
  -- `A` is the trace-free part `Q⁰` of the kinetic energy tensor
  obtain ⟨A, hA⟩ : ∃ A : Fin 3 → Fin 3 → ℝ, ∀ i j, A i j = (∫ x, u (t, x) i * u (t, x) j) -
      if i = j then (∫ x, ‖u (t, x)‖ ^ 2) / 3 else 0 := ⟨_, fun _ _ ↦ rfl⟩
  have hAtr : A 0 0 + A 1 1 + A 2 2 = 0 := by
    rw [hA, hA, hA, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
    linarith
  have hS0 : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, A i j ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  -- the bilinear form `B` of the matrix `A` is trace free, and `∫ B(u, u) = ∑ᵢⱼ Aᵢⱼ²`
  obtain ⟨B, hB⟩ := Moments.exists_bilin A
  have hBtr : ∑ k : Fin 3, B (coordinateVector k) (coordinateVector k) = 0 :=
    calc ∑ k : Fin 3, B (coordinateVector k) (coordinateVector k)
        = ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
            A i j * (coordinateVector k i * coordinateVector k j) :=
          Finset.sum_congr rfl fun k _ ↦ hB _ _
      _ = A 0 0 + A 1 1 + A 2 2 := by simp [Fin.sum_univ_three, coordinateVector]
      _ = 0 := hAtr
  have hint : ∫ x, B (u (t, x)) (u (t, x)) = ∑ i : Fin 3, ∑ j : Fin 3, A i j ^ 2 :=
    calc ∫ x, B (u (t, x)) (u (t, x))
        = ∫ x, ∑ i : Fin 3, ∑ j : Fin 3, A i j * (u (t, x) i * u (t, x) j) :=
          integral_congr_ae (Eventually.of_forall fun x ↦ hB _ _)
      _ = ∑ i : Fin 3, ∑ j : Fin 3, A i j * ∫ x, u (t, x) i * u (t, x) j := by
          rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
            (huu i j).const_mul (A i j)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_finsetSum _ fun j _ ↦ (huu i j).const_mul (A i j)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_const_mul]
      _ = ∑ i : Fin 3, ∑ j : Fin 3, A i j ^ 2 := by
          have hQ (i j : Fin 3) : (∫ x, u (t, x) i * u (t, x) j) =
              A i j + if i = j then (∫ x, ‖u (t, x)‖ ^ 2) / 3 else 0 := by
            rw [hA]
            ring
          simp only [hQ, Fin.sum_univ_three]
          simp
          linear_combination ((∫ x, ‖u (t, x)‖ ^ 2) / 3) * hAtr
  -- the Cauchy–Schwarz bound `|B(x, y) + B(y, x)| ≤ √((8/3) ∑ᵢⱼ Aᵢⱼ²) |x| |y|`
  have hC : ∀ x y : ℝ^3, |B x y + B y x| ≤
      Real.sqrt (8 / 3 * ∑ i : Fin 3, ∑ j : Fin 3, A i j ^ 2) * (‖x‖ * ‖y‖) := by
    intro x y
    have hsum : B x y + B y x =
        ∑ i : Fin 3, ∑ j : Fin 3, A i j * (x i * y j + y i * x j) := by
      rw [hB, hB, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    apply abs_le_of_sq_le_sq _ (by positivity)
    rw [hsum, mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) hS0), mul_pow,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact Moments.sq_sum_mul_le A hAtr (fun i ↦ x i) (fun i ↦ y i)
  -- the bound for trace-free forms, solved for `∑ᵢⱼ Aᵢⱼ²`
  have hle := h.abs_quadratic_energy_le ht B hBtr hC c
  rw [hint, abs_of_nonneg hS0] at hle
  simpa only [hA] using Moments.le_of_le_sqrt_mul hS0 hle

/-! ## Forces modulo gradients -/

/-- A gradient is absorbed by the pressure. If `ψ` has smooth time slices with supports in a
compact set `K'` at the times of `I`, then `(u, p - ψ)` is a compact flow with the force
`f - ∇ψ` and the compact set `K ∪ K'` (`Reduction.residual_sub_potential`). So every statement
of this file about the force of a compact flow holds with `f - ∇ψ` in place of `f`.

Why it matters: only the force modulo such gradients enters the statements of this file.
Proof idea: subtracting `ψ` from the pressure subtracts `∇ψ` from the residual. The other
clauses are those of the given flow, with the larger compact set. -/
theorem gauge (h : CompactFlow ν u p f K I) {ψ : PressureField} {K' : Set ℝ^3}
    (hK' : IsCompact K') (hψ : ∀ t ∈ I, ContDiff ℝ ∞ fun x : ℝ^3 ↦ ψ (t, x))
    (hsψ : ∀ t ∈ I, tsupport (fun x : ℝ^3 ↦ ψ (t, x)) ⊆ K') :
    CompactFlow ν u (fun z ↦ p z - ψ z) (fun z ↦ f z - Reduction.potentialForce ψ z)
      (K ∪ K') I where
  times_open := h.times_open
  support_compact := h.support_compact.union hK'
  velocity_smooth := h.velocity_smooth
  pressure_smooth := fun t ht ↦ (h.pressure_smooth t ht).sub (hψ t ht)
  velocity_support := fun t ht ↦ (h.velocity_support t ht).trans subset_union_left
  pressure_support := fun t ht ↦ by
    apply closure_minimal _ (h.support_compact.union hK').isClosed
    intro x hx
    by_contra hn
    rw [mem_union, not_or] at hn
    have h1 : p (t, x) = 0 := image_eq_zero_of_notMem_tsupport
      (f := fun y : ℝ^3 ↦ p (t, y)) fun hm ↦ hn.1 (h.pressure_support t ht hm)
    have h2 : ψ (t, x) = 0 := image_eq_zero_of_notMem_tsupport
      (f := fun y : ℝ^3 ↦ ψ (t, y)) fun hm ↦ hn.2 (hsψ t ht hm)
    exact hx (by simp only [h1, h2, sub_zero])
  divergence_free := h.divergence_free
  navier_stokes := fun t ht x ↦ by
    rw [Reduction.residual_sub_potential ν u
      ((h.pressure_smooth t ht).differentiable (by simp) x)
      ((hψ t ht).differentiable (by simp) x), h.navier_stokes t ht x]

/-- At a time at which the force of a compact flow is the gradient of a function `ψ` with smooth
time slices supported in a compact set, the kinetic energy tensor is a multiple of the identity:
`∫ uᵢ uⱼ dx = (δᵢⱼ / 3) ∫ |u|² dx` for all `i`, `j`.

Why it matters: for the kinetic energy tensor at a time, a force that is such a gradient is as
good as no force.
Proof idea: `energy_tensor_of_force_eq_zero` for the flow `(u, p - ψ)` of `gauge`, whose force
`f - ∇ψ` vanishes at the time `t`. -/
theorem energy_tensor_of_force_eq_gradient (h : CompactFlow ν u p f K I) (ht : t ∈ I)
    {ψ : PressureField} {K' : Set ℝ^3} (hK' : IsCompact K')
    (hψ : ∀ t ∈ I, ContDiff ℝ ∞ fun x : ℝ^3 ↦ ψ (t, x))
    (hsψ : ∀ t ∈ I, tsupport (fun x : ℝ^3 ↦ ψ (t, x)) ⊆ K')
    (h0 : ∀ x, f (t, x) = Reduction.potentialForce ψ (t, x)) (i j : Fin 3) :
    ∫ x, u (t, x) i * u (t, x) j = if i = j then (∫ x, ‖u (t, x)‖ ^ 2) / 3 else 0 :=
  (h.gauge hK' hψ hsψ).energy_tensor_of_force_eq_zero ht (fun x ↦ sub_eq_zero.mpr (h0 x)) i j

end CompactFlow

namespace ProblemStatement.CandidateProperties

variable {ν : ℝ} {u f : VelocityField} {p : PressureField} {K : Set ℝ^3} {t : ℝ}

/-! ## Flows with the properties of Theorem 1.1 -/

/-- **Every flow of Theorem 1.1 is a compact flow.** Every flow with the properties of
Theorem 1.1 is a compact flow on the open time interval `(0, 1)`.

Why it matters: every statement of this file about a compact flow holds for every flow with the
properties of Theorem 1.1 at every time `0 < t < 1`.
Proof idea: the clauses of `CompactFlow` on `(0, 1)` are clauses of `CandidateProperties`,
restricted from `[0, 1)` to `(0, 1)`. -/
theorem compactFlow (hc : CandidateProperties ν u p f K) :
    CompactFlow ν u p f K (Ioo 0 1) where
  times_open := isOpen_Ioo
  support_compact := hc.support_compact
  velocity_smooth := hc.velocity_smooth.mono fun _ hz ↦ ⟨⟨hz.1.1.le, hz.1.2⟩, hz.2⟩
  pressure_smooth := fun _ ht ↦
    (hc.pressure_smooth.mono (fun _ hz ↦ ⟨⟨hz.1.1.le, hz.1.2⟩, hz.2⟩ :
      Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ^3) ⊆ preSingularDomain)).contDiff_prodMk_right ht
  velocity_support := fun t ht ↦ hc.velocity_support t ⟨ht.1.le, ht.2⟩
  pressure_support := fun t ht ↦ hc.pressure_support t ⟨ht.1.le, ht.2⟩
  divergence_free := fun t ht ↦ hc.divergence_free t ⟨ht.1.le, ht.2⟩
  navier_stokes := hc.navier_stokes

end ProblemStatement.CandidateProperties

end NavierStokesR3
