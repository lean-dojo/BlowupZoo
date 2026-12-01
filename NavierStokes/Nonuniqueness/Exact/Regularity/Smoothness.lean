/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Regularity.BaseCase
public import NavierStokes.Nonuniqueness.Exact.Regularity.NearField
public import NavierStokes.Nonuniqueness.Exact.Statement.Perturbations
public import PDE.Analysis.MeasureTheory.ContinuousRepresentative.Canonical
public import PDE.Fluid.NavierStokes.RieszPressure.Smooth
public import PDE.Fluid.NavierStokes.Stationary.ProfileSmoothness
public import PDE.Fluid.NavierStokes.Stationary.BackgroundSum
import PDE.FDeriv.Calculus

/-!
# Proposition 3 of Hou, Wang and Yang: the exact profile is smooth

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Section 2.1:

> **Proposition 3 (Smoothness)** The solution `Ũ` in Proposition 1 is smooth. (p. 10)

with its consequences "We conclude by induction that `U_near ∈ H^∞`", "`Ũ ∈ L⁴ ∩ L^∞`" (2.16)
(p. 13), "`U_near` is smooth, and (2.6) holds in a strong sense", (2.17), (2.18) (p. 13), and the
facts that Section 2.2 quotes (pp. 17-18).

## Motivation

Proposition 1 gives the exact profile `Ũ = Ū + U` only as a class: `Ū` is singular at the origin
and `U` is an element of `H¹`. Is there a smooth function in this class, and which bounds does
it have? The proof of Theorem 1 needs a smooth bounded profile that solves the equation at every
point.

## The idea

Write `Ũ = U_far + U_near` with `U_near ∈ H¹` divergence free (`exists_nearField`). The far
field is smooth, decays like `|ξ|⁻¹` and its stationary operator decays like `|ξ|⁻³`. So
`U_near` is a weak solution of a stationary equation with smooth, bounded, decaying
coefficients and a forcing in every `Hᵏ`. Such a solution is in every `Hᵏ`, hence smooth with
all derivatives square integrable. Then the pressure `P = Σ RᵢRⱼ(ŨᵢŨⱼ)` is smooth too and the
equation `-½ Ũ - ½ ξ·∇Ũ + Ũ·∇Ũ - ΔŨ + ∇P = 0` holds at every point.

## Main results

All for every `Ū`, `A` with `ApproximateSolution.Profile` and every divergence-free `U ∈ H¹(ℝ³)³`
such that `Ū + U` is a weak solution of the profile equation (scope: all).

* `smoothProfile`: the continuous member of the class of `Ũ = Ū + U`, and `nearField`, the
  function `U_near = Ũ - U_far`.
* `contDiff_smoothProfile`: Proposition 3 as printed, for the perturbation of Proposition 1.
* `smoothProfile_spec`: `Ũ` is smooth, every derivative of `U_near` is square integrable
  (`U_near ∈ H^∞`), the Riesz pressure is smooth, (2.17) with (2.18) holds at every point, and
  `div Ũ = 0` at every point.
* `smoothProfile_bounds`: derivatives of positive order in `L²`, all derivatives bounded, in `L⁴`
  and tending to zero.
* `memLp_four_bounded_smoothProfile`: (2.16), `Ũ ∈ L⁴ ∩ L^∞`.
* `memLp_fderiv_rieszPressure_smoothProfile`: `∇P ∈ L²`.

## How it is proved here, and how the paper proves it

The step "`U_near` is in every `Hᵏ`" has two parts in the paper: `H²` by difference quotients
(pp. 11-12), and an induction from `Hᵏ` to `H^{k+1}` for `k ⩾ 2` on mollified equations
(pp. 12-13). Both are proved here, in the order of the paper. The base case is
`exists_wkpSpace_two_nearField` (module `BaseCase`): the weak equation may be tested with
compactly supported `H¹` fields (`nearField_tested`); the same density step for the difference
quotient of the equation, tested with `χ_R V`, gives the identity (2.14) for `u ∈ H¹`
(`energy_differenceQuotient_eq`, module `DifferenceQuotient`); and the right side of (2.14) is
bounded so that `‖D_h∇u‖²_{L²} ≤ C_{b,F} (1 + ‖u‖⁶_{H¹})`
(`exists_sum_integral_sq_gradient_differenceQuotient_le`). The induction is
`exists_wkpSpace_nearField` (module `Induction`), as printed. PDEAtlas has the
whole step in one theorem, `NavierStokes.Stationary.contDiff_of_weak_profile`, by a resolvent
and a Neumann series; with the same hypotheses it gives the same conclusion as
`exists_smooth_profile`, and it is the other proof of this step.

## Relations

Level 8 has the same statements for its own profile and reference field in
`NavierStokes.Nonuniqueness.SmoothExactProfile`. Here the background is the paper's `U_far`
(`farField`), and the bounds come from one general theorem,
`NavierStokes.Stationary.bounds_add_of_hasSymbolDecay`. Proposition 4 starts from
`smoothProfile_spec`.

## What stays open

Nothing here.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff Topology Sobolev SobolevSpace.WholeSpaceHilbert

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))

variable {Ubar A EU : ℝ^3 → ℝ^3} {U : H} {epsU C : ℝ}

/-- The class of `Ũ = Ū + U` has a smooth member `Ũ` with every derivative of `Ũ - U_far`
square integrable, a smooth Riesz pressure, the profile equation at every point, and
`div Ũ = 0` at every point. -/
theorem exists_smooth_profile (hP : ApproximateSolution.Profile Ubar A)
    (hUdiv : Stationary.divergenceCLM U = 0)
    (hweak : WeakProfileEquation (Ubar + Stationary.representative U)) :
    ∃ Ut : ℝ^3 → ℝ^3, ContDiff ℝ ∞ Ut ∧ Ut =ᵐ[volume] Ubar + Stationary.representative U ∧
      (∀ k, MemLp (iteratedFDeriv ℝ k (Ut - farField Ubar)) 2 volume) ∧
      ContDiff ℝ ∞ (rieszPressure Ut) ∧
      (∀ ξ, stationaryVelocityOperator Ut ξ + gradient (rieszPressure Ut) ξ = 0) ∧
      ∀ ξ, PDE.divergence Ut ξ = 0 := by
  have hU := hP.contDiffOn
  have hd := hP.divergenceFree
  obtain ⟨u, hu, hae⟩ := exists_nearField hU hP.locallyH1 hd U hUdiv
  have hWc := contDiff_farField hU
  obtain ⟨-, -, hDk, hF, h4⟩ :=
    farField_integrability hU hd hP.A_homogeneous hP.A_contDiffAt hP.farField
  have hWbd := exists_bound_iteratedFDeriv_farField hU hd hP.A_homogeneous hP.A_contDiffAt
    hP.farField
  have hweak' := hweak.congr_ae hae
  -- The base case by difference quotients, the induction, and then smoothness with the
  -- pressure.
  obtain ⟨Ut, hUt, hUtae, hUt2, hPr, heq⟩ :=
    Stationary.contDiff_of_weak_profile_of_forall_wkpSpace (farField Ubar) hWc hWbd h4 hDk
      (divergence_farField hU hd) hF u hu hweak'
      (exists_wkpSpace_nearField hP hu hweak' (exists_wkpSpace_two_nearField hP hu hweak'))
  refine ⟨Ut, hUt, hUtae.trans hae.symm, hUt2, hPr, heq, fun ξ ↦ ?_⟩
  -- `Ũ = U_far + (Ũ - U_far)`, and both summands are divergence free.
  have hR : Ut - farField Ubar =ᵐ[volume] Stationary.representative u :=
    hUtae.mono fun y hy ↦ by simp [hy]
  have hRd : ContDiff ℝ 1 (Ut - farField Ubar) := (hUt.sub hWc).of_le (by simp)
  have hsum : Ut = fun y ↦ farField Ubar y + (Ut - farField Ubar) y := by
    funext y
    simp
  rw [hsum, PDE.divergence_add_of_differentiableAt (hWc.differentiable (by simp) ξ)
    (hRd.differentiable one_ne_zero ξ), divergence_farField hU hd,
    Stationary.divergence_eq_zero_of_ae_eq_representative hRd hu hR, add_zero]

/-- **The smooth exact profile**: the continuous member of the class of `Ũ = Ū + U` (1.17). -/
def smoothProfile (Ubar : ℝ^3 → ℝ^3) (U : H) : ℝ^3 → ℝ^3 :=
  continuousRepresentative volume (Ubar + Stationary.representative U)

/-- The smooth exact profile is `Ū + U` almost everywhere. -/
theorem smoothProfile_ae_eq (Ubar : ℝ^3 → ℝ^3) (U : H) :
    smoothProfile Ubar U =ᵐ[volume] Ubar + Stationary.representative U :=
  continuousRepresentative_ae_eq _ _

/-- **The near field as a function** (2.4): `U_near = Ũ - U_far`, with `Ũ` the smooth exact
profile. -/
def nearField (Ubar : ℝ^3 → ℝ^3) (U : H) : ℝ^3 → ℝ^3 :=
  smoothProfile Ubar U - farField Ubar

/-- Equation (2.4) for the smooth profile: `Ũ = U_far + U_near` at every point. -/
theorem smoothProfile_eq_add (Ubar : ℝ^3 → ℝ^3) (U : H) :
    smoothProfile Ubar U = farField Ubar + nearField Ubar U :=
  (add_sub_cancel _ _).symm

section Profile

variable (hP : ApproximateSolution.Profile Ubar A) (hUdiv : Stationary.divergenceCLM U = 0)
  (hweak : WeakProfileEquation (Ubar + Stationary.representative U))
include hP hUdiv hweak

/-- **Smoothness of the exact profile, with what the proof of Proposition 4 starts from**
(pp. 10-13). The smooth exact profile `Ũ` is smooth; every derivative of `U_near = Ũ - U_far`
is square integrable ("`U_near ∈ H^∞`"); the pressure `P = Σ RᵢRⱼ(ŨᵢŨⱼ)` of (2.18) is smooth;
the equation holds in the strong sense, (2.17) in the form
`-½ Ũ - ½ ξ·∇Ũ + Ũ·∇Ũ - ΔŨ + ∇P = 0`; and `div Ũ = 0`. -/
theorem smoothProfile_spec :
    ContDiff ℝ ∞ (smoothProfile Ubar U) ∧
      (∀ k, MemLp (iteratedFDeriv ℝ k (nearField Ubar U)) 2 volume) ∧
      ContDiff ℝ ∞ (rieszPressure (smoothProfile Ubar U)) ∧
      (∀ ξ, stationaryVelocityOperator (smoothProfile Ubar U) ξ +
        gradient (rieszPressure (smoothProfile Ubar U)) ξ = 0) ∧
      ∀ ξ, PDE.divergence (smoothProfile Ubar U) ξ = 0 := by
  obtain ⟨Ut, hUt, hUtae, hUt2, hPr, heq, hdiv⟩ := exists_smooth_profile hP hUdiv hweak
  have h : smoothProfile Ubar U = Ut := continuousRepresentative_eq hUt.continuous hUtae
  unfold nearField
  rw [h]
  exact ⟨hUt, hUt2, hPr, heq, hdiv⟩

/-- "We conclude by induction that `U_near ∈ H^∞`" (p. 13), first half: the near field is
smooth. -/
theorem contDiff_nearField : ContDiff ℝ ∞ (nearField Ubar U) :=
  (smoothProfile_spec hP hUdiv hweak).1.sub (contDiff_farField hP.contDiffOn)

/-- **The bounds of the exact profile that Section 2.2 uses** (pp. 17-18): the derivatives of
`Ũ` of positive order are square integrable, and every derivative of `Ũ` is bounded
("boundedness in `C^k` norms"), lies in `L⁴` ("`Ũ` [is] in `W^{∞,4}`") and tends to zero at
infinity ("both `Ũ` and `∇Ũ` are bounded and vanish at infinity"). -/
theorem smoothProfile_bounds :
    (∀ k, 1 ≤ k → MemLp (iteratedFDeriv ℝ k (smoothProfile Ubar U)) 2 volume) ∧
      (∀ k, ∃ C, ∀ ξ, ‖iteratedFDeriv ℝ k (smoothProfile Ubar U) ξ‖ ≤ C) ∧
      (∀ k, MemLp (iteratedFDeriv ℝ k (smoothProfile Ubar U)) 4 volume) ∧
      ∀ k, Tendsto (iteratedFDeriv ℝ k (smoothProfile Ubar U)) (cocompact (ℝ^3)) (𝓝 0) := by
  rw [smoothProfile_eq_add]
  exact Stationary.bounds_add_of_hasSymbolDecay (contDiff_farField hP.contDiffOn)
    (hasSymbolDecay_farField hP.contDiffOn hP.divergenceFree hP.A_homogeneous hP.A_contDiffAt
      hP.farField)
    (contDiff_nearField hP hUdiv hweak) (smoothProfile_spec hP hUdiv hweak).2.1

/-- **Equation (2.16)** (p. 13): `Ũ ∈ L⁴ ∩ L^∞`. -/
theorem memLp_four_bounded_smoothProfile : MemLp (smoothProfile Ubar U) 4 volume ∧
    ∃ C, ∀ ξ, ‖smoothProfile Ubar U ξ‖ ≤ C := by
  obtain ⟨-, hbd, h4, -⟩ := smoothProfile_bounds hP hUdiv hweak
  have hc := (smoothProfile_spec hP hUdiv hweak).1
  have h0 := (h4 0).norm
  simp only [norm_iteratedFDeriv_zero] at h0
  obtain ⟨C, hC⟩ := hbd 0
  exact ⟨(memLp_norm_iff hc.continuous.aestronglyMeasurable).mp h0,
    C, fun ξ ↦ by simpa only [norm_iteratedFDeriv_zero] using hC ξ⟩

/-- The gradient of the pressure `P = Σ RᵢRⱼ(ŨᵢŨⱼ)` of the exact profile is square
integrable. -/
theorem memLp_fderiv_rieszPressure_smoothProfile :
    MemLp (fderiv ℝ (rieszPressure (smoothProfile Ubar U))) 2 volume := by
  have : Fact (0 < 3) := ⟨by norm_num⟩
  obtain ⟨h2, hbd, -, -⟩ := smoothProfile_bounds hP hUdiv hweak
  exact memLp_fderiv_rieszPressure (smoothProfile_spec hP hUdiv hweak).1
    (memLp_four_bounded_smoothProfile hP hUdiv hweak).1 hbd h2

end Profile

/-- **Proposition 3 (Smoothness)** of Hou, Wang and Yang (arXiv:2509.25116v3, p. 10): "The
solution `Ũ` in Proposition 1 is smooth." For every `Ū` with the profile clauses of Assumption 1
that satisfies its equation weakly with the residual `E_U`, and every perturbation `U` with the
conclusion of Proposition 1, the class of `Ũ = Ū + U` has a smooth member, `smoothProfile Ū U`.

The step "`U_near ∈ Hᵏ` for every `k`" is proved as in the paper: `H²` by difference quotients
(`exists_wkpSpace_two_nearField`) and the induction on mollified equations
(`exists_wkpSpace_nearField`). -/
theorem contDiff_smoothProfile (hP : ApproximateSolution.Profile Ubar A)
    (h1 : ProfilePerturbation Ubar EU epsU C U) (hres : WeakProfileResidual Ubar EU) :
    ContDiff ℝ ∞ (smoothProfile Ubar U) ∧
      smoothProfile Ubar U =ᵐ[volume] Ubar + Stationary.representative U :=
  ⟨(smoothProfile_spec hP h1.divergenceFree (h1.weakProfileEquation hres)).1,
    smoothProfile_ae_eq Ubar U⟩

end NavierStokes.Nonuniqueness.Exact
