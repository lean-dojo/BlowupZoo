/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Regularity.FarFieldAsymptotics
public import NavierStokes.Nonuniqueness.Exact.SelfSimilar.Perturbation

/-!
# The pressure form and the Leray form of (1.6) are interchangeable

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Section 1.2, p. 3:

> […] we obtain: `-½ Ũ - ½ ξ·∇Ũ + Π(Ũ·∇Ũ) - ΔŨ = 0`, `div Ũ = 0`, (1.6) where `ξ = x/√t` is the
> similarity variable and `Π` is the Leray projection. We stress that the pressure and the Leray
> projection formulations are interchangeable.

## Motivation

`Exact.Setting` derives (1.6) from the Navier–Stokes equations in the pressure form,
`-½ Ũ - ½ ξ·∇Ũ + Ũ·∇Ũ - ΔŨ + ∇P̃ = 0`. The paper prints the form with the Leray projection. Are
the two forms the same equation?

## The idea

For a divergence-free `C¹` field `Ũ` in `L⁴ ∩ L^∞` with square integrable gradient, the
convection `Ũ·∇Ũ` is square integrable, and its Leray projection is
`Π(Ũ·∇Ũ) = Ũ·∇Ũ + ∇P` almost everywhere, with the pressure `P = Σ RᵢRⱼ(ŨᵢŨⱼ)` of double Riesz
transforms (PDEAtlas's `lerayProjection_advective_ae_eq`). So the left side of (1.6) with `Π` is,
at almost every point, the left side of the pressure form with this `P`. One vanishes almost
everywhere exactly when the other does.

## Main results

* `lerayForm_ae_eq_pressureForm` (**all** divergence-free `C¹` fields in `L⁴ ∩ L^∞` with
  gradient in `L²` and `C¹` Riesz pressure): the two left sides agree almost everywhere.
* `lerayForm_iff_pressureForm` (**all** such fields): (1.6) with `Π` holds almost everywhere
  exactly when the pressure form holds almost everywhere with the Riesz pressure.
* `lerayForm_perturbation_ae_eq`, `lerayForm_ae_eq_perturbationResidual` (**all** such fields `Ũ`,
  `Ũ + φ`): the Leray form of (1.10) is its pressure form with `q = P[Ũ + φ] - P[Ũ]`, almost
  everywhere.
* `smoothProfile_lerayForm` (**all** exact profiles of the paper: the smooth profile under the
  profile clauses of Assumption 1 and the conclusion of Proposition 1): (1.6) as printed, with `Π`,
  holds at almost every point. The pressure form holds at every point (`smoothProfile_spec`).

## Readings

* `Π` is the Leray projection of `L²(ℝ³)³`. The field `Ũ` itself is not square integrable
  (Remark 2), so `Π` is applied to the convection, which is.
* The pressure of the pressure form is the Riesz pressure. Any other pressure with the same
  equation differs from it by a function with vanishing gradient almost everywhere.

## Relations

Uses PDEAtlas's `NavierStokes.lerayProjection_advective_ae_eq` and `smoothProfile_spec`,
`smoothProfile_bounds`, `memLp_four_bounded_smoothProfile` (`Exact/Regularity/Smoothness.lean`);
`nearField_lerayProjection_ae` (`Exact/Regularity/FarFieldAsymptotics.lean`) is the same step
for the near field.
`navierStokes_selfSimilar_iff` of `Exact.Setting` is the pressure form.

## What stays open

The fields of `lerayForm_perturbation_ae_eq` are in `L⁴ ∩ L^∞` with square integrable gradient.
The profile `Ũ` of the paper is in this class. That the perturbations `φ(τ)` of the
construction are in it is not stated here.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff Topology Sobolev SobolevSpace.WholeSpaceHilbert

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

/-- **"The pressure and the Leray projection formulations are interchangeable"** (p. 3), as an
identity. For a divergence-free `C¹` field `Ũ` in `L⁴ ∩ L^∞` with square integrable gradient
and `C¹` Riesz pressure `P = Σ RᵢRⱼ(ŨᵢŨⱼ)`, the convection `Ũ·∇Ũ` is square integrable, and at
almost every `ξ`

`-½ Ũ - ½ ξ·∇Ũ + Π(Ũ·∇Ũ) - ΔŨ = -½ Ũ - ½ ξ·∇Ũ + Ũ·∇Ũ - ΔŨ + ∇P`.

The left side is the left side of (1.6), the right side that of its pressure form. -/
theorem lerayForm_ae_eq_pressureForm {U : ℝ^3 → ℝ^3} (hU : ContDiff ℝ 1 U)
    (hU4 : MemLp U 4 volume) (hinf : MemLp U ⊤ volume) (hgrad : MemLp (fderiv ℝ U) 2 volume)
    (hdiv : ∀ x, PDE.divergence U x = 0) (hP : ContDiff ℝ 1 (rieszPressure U)) :
    ∃ ha : MemLp (fun x ↦ PDE.advectiveDerivative U U x) 2 (SobolevSpace.domainMeasure 3 univ),
      ∀ᵐ ξ ∂volume, (-(1 / 2) : ℝ) • (U ξ + fderiv ℝ U ξ ξ) +
          IncompressibleFlow.lerayProjection 3 (ha.toLp _) ξ - PDE.laplacian U ξ =
        stationaryVelocityOperator U ξ + gradient (rieszPressure U) ξ := by
  obtain ⟨ha, hae⟩ := lerayProjection_advective_ae_eq hU hU4 hinf hgrad hdiv hP
  refine ⟨ha, hae.mono fun ξ hξ ↦ ?_⟩
  have hL : IncompressibleFlow.lerayProjection 3 (ha.toLp _) ξ =
      PDE.advectiveDerivative U U ξ + gradient (rieszPressure U) ξ := by
    ext i
    rw [hξ i, PiLp.add_apply, PDE.gradient_apply_eq_partialDeriv]
  rw [hL, stationaryVelocityOperator]
  module

/-- **(1.6) with `Π` holds exactly when its pressure form holds**, almost everywhere, for the
pressure `P = Σ RᵢRⱼ(ŨᵢŨⱼ)`: the two left sides agree almost everywhere
(`lerayForm_ae_eq_pressureForm`). -/
theorem lerayForm_iff_pressureForm {U : ℝ^3 → ℝ^3} (hU : ContDiff ℝ 1 U)
    (hU4 : MemLp U 4 volume) (hinf : MemLp U ⊤ volume) (hgrad : MemLp (fderiv ℝ U) 2 volume)
    (hdiv : ∀ x, PDE.divergence U x = 0) (hP : ContDiff ℝ 1 (rieszPressure U)) :
    ∃ ha : MemLp (fun x ↦ PDE.advectiveDerivative U U x) 2 (SobolevSpace.domainMeasure 3 univ),
      (∀ᵐ ξ ∂volume, (-(1 / 2) : ℝ) • (U ξ + fderiv ℝ U ξ ξ) +
          IncompressibleFlow.lerayProjection 3 (ha.toLp _) ξ - PDE.laplacian U ξ = 0) ↔
        ∀ᵐ ξ ∂volume, stationaryVelocityOperator U ξ + gradient (rieszPressure U) ξ = 0 := by
  obtain ⟨ha, hae⟩ := lerayForm_ae_eq_pressureForm hU hU4 hinf hgrad hdiv hP
  exact ⟨ha, ⟨fun h ↦ (h.and hae).mono fun ξ hξ ↦ hξ.2 ▸ hξ.1,
    fun h ↦ (h.and hae).mono fun ξ hξ ↦ hξ.2.trans hξ.1⟩⟩

/-- Vector fields in `H¹(ℝ³)`. -/
local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))

variable {Ubar A : ℝ^3 → ℝ^3} {U : H}

/-- **Equation (1.6) as printed, for the exact profile of the paper** (p. 3): under the profile
clauses of Assumption 1 and the conclusion of Proposition 1, the smooth exact profile `Ũ`
satisfies

`-½ Ũ - ½ ξ·∇Ũ + Π(Ũ·∇Ũ) - ΔŨ = 0`

at almost every point, with `Π` the Leray projection of `L²(ℝ³)³`. The pressure form holds at
every point (`smoothProfile_spec`), and the two forms are interchangeable. -/
theorem smoothProfile_lerayForm (hP : ApproximateSolution.Profile Ubar A)
    (hUdiv : Stationary.divergenceCLM U = 0)
    (hweak : WeakProfileEquation (Ubar + Stationary.representative U)) :
    ∃ ha : MemLp (fun x ↦
        PDE.advectiveDerivative (smoothProfile Ubar U) (smoothProfile Ubar U) x) 2
        (SobolevSpace.domainMeasure 3 univ),
      ∀ᵐ ξ ∂volume, (-(1 / 2) : ℝ) • (smoothProfile Ubar U ξ +
            fderiv ℝ (smoothProfile Ubar U) ξ ξ) +
          IncompressibleFlow.lerayProjection 3 (ha.toLp _) ξ -
          PDE.laplacian (smoothProfile Ubar U) ξ = 0 := by
  obtain ⟨hc, -, hPr, heq, hdiv⟩ := smoothProfile_spec hP hUdiv hweak
  obtain ⟨hd2, -, -, -⟩ := smoothProfile_bounds hP hUdiv hweak
  obtain ⟨h4, Cb, hCb⟩ := memLp_four_bounded_smoothProfile hP hUdiv hweak
  have hgrad : MemLp (fderiv ℝ (smoothProfile Ubar U)) 2 volume := by
    have h := (hd2 1 le_rfl).norm
    simp only [norm_iteratedFDeriv_one] at h
    exact (memLp_norm_iff (hc.continuous_fderiv (by simp)).aestronglyMeasurable).mp h
  obtain ⟨ha, hae⟩ := lerayForm_ae_eq_pressureForm (hc.of_le (by simp)) h4
    (memLp_top_of_bound hc.continuous.aestronglyMeasurable Cb (.of_forall hCb)) hgrad hdiv
    (hPr.of_le (by simp))
  exact ⟨ha, hae.mono fun ξ hξ ↦ hξ.trans (heq ξ)⟩

/-! ### (1.10) with `Π` -/

/-- **The linear and quadratic terms of (1.10) with `Π`** (p. 3). Let `Ũ` and `Ũ + φ` be
divergence-free `C¹` fields in `L⁴ ∩ L^∞` with square integrable gradients and `C¹` Riesz
pressures. Then `Ũ·∇φ + φ·∇Ũ + φ·∇φ` is square integrable, and at almost every `ξ`

`Π(Ũ·∇φ + φ·∇Ũ + φ·∇φ) - (½ φ + ½ ξ·∇φ + Δφ) = -L_Ũ φ + φ·∇φ + ∇q`,

where `L_Ũ` on the right is the expression of (1.9) without `Π` (`linearizedOperator`) and
`q = P[Ũ + φ] - P[Ũ]` is the difference of the Riesz pressures. The left side is
`-L_Ũ φ + Π(φ·∇φ)` with the operator `L_Ũ` of (1.9) as printed. The square integrable field is
written as the difference of the convections of `Ũ + φ` and of `Ũ`. -/
theorem lerayForm_perturbation_ae_eq {U φ : ℝ^3 → ℝ^3} (hU : ContDiff ℝ 1 U)
    (hU4 : MemLp U 4 volume) (hUinf : MemLp U ⊤ volume) (hUgrad : MemLp (fderiv ℝ U) 2 volume)
    (hUdiv : ∀ x, PDE.divergence U x = 0) (hUP : ContDiff ℝ 1 (rieszPressure U))
    (hV : ContDiff ℝ 1 (U + φ)) (hV4 : MemLp (U + φ) 4 volume) (hVinf : MemLp (U + φ) ⊤ volume)
    (hVgrad : MemLp (fderiv ℝ (U + φ)) 2 volume) (hVdiv : ∀ x, PDE.divergence (U + φ) x = 0)
    (hVP : ContDiff ℝ 1 (rieszPressure (U + φ))) :
    ∃ (ha : MemLp (fun x ↦ PDE.advectiveDerivative (U + φ) (U + φ) x) 2
        (SobolevSpace.domainMeasure 3 univ))
      (hb : MemLp (fun x ↦ PDE.advectiveDerivative U U x) 2 (SobolevSpace.domainMeasure 3 univ)),
      ∀ᵐ ξ ∂volume, IncompressibleFlow.lerayProjection 3 (ha.toLp _ - hb.toLp _) ξ -
          ((1 / 2 : ℝ) • φ ξ + (1 / 2 : ℝ) • fderiv ℝ φ ξ ξ + PDE.laplacian φ ξ) =
        -linearizedOperator U φ ξ + PDE.advectiveDerivative φ φ ξ +
          gradient (rieszPressure (U + φ) - rieszPressure U) ξ := by
  obtain ⟨ha, hae⟩ := lerayProjection_advective_ae_eq hV hV4 hVinf hVgrad hVdiv hVP
  obtain ⟨hb, hbe⟩ := lerayProjection_advective_ae_eq hU hU4 hUinf hUgrad hUdiv hUP
  refine ⟨ha, hb, ?_⟩
  have hsub := Lp.coeFn_sub (IncompressibleFlow.lerayProjection 3 (ha.toLp _))
    (IncompressibleFlow.lerayProjection 3 (hb.toLp _))
  simp only [SobolevSpace.domainMeasure, Measure.restrict_univ] at hsub
  have hUd : Differentiable ℝ U := hU.differentiable (by norm_num)
  have hφd : Differentiable ℝ φ := by
    have h := (hV.differentiable (by norm_num)).sub hUd
    have he : (U + φ) - U = φ := add_sub_cancel_left U φ
    rwa [he] at h
  filter_upwards [hae, hbe, hsub] with ξ h₁ h₂ h₃
  have hLV : IncompressibleFlow.lerayProjection 3 (ha.toLp _) ξ =
      PDE.advectiveDerivative (U + φ) (U + φ) ξ + gradient (rieszPressure (U + φ)) ξ := by
    ext i
    rw [h₁ i, PiLp.add_apply, PDE.gradient_apply_eq_partialDeriv]
  have hLU : IncompressibleFlow.lerayProjection 3 (hb.toLp _) ξ =
      PDE.advectiveDerivative U U ξ + gradient (rieszPressure U) ξ := by
    ext i
    rw [h₂ i, PiLp.add_apply, PDE.gradient_apply_eq_partialDeriv]
  have hadv : PDE.advectiveDerivative (U + φ) (U + φ) ξ =
      PDE.advectiveDerivative U U ξ + PDE.advectiveDerivative φ U ξ +
        PDE.advectiveDerivative U φ ξ + PDE.advectiveDerivative φ φ ξ := by
    simp only [PDE.advectiveDerivative]
    rw [fderiv_add (hUd ξ) (hφd ξ), Pi.add_apply, map_add, add_apply, add_apply]
    abel
  have hgrad : gradient (rieszPressure (U + φ) - rieszPressure U) ξ =
      gradient (rieszPressure (U + φ)) ξ - gradient (rieszPressure U) ξ := by
    rw [sub_eq_add_neg, PDE.gradient_add_of_differentiableAt _ _ _
      ((hVP.differentiable (by norm_num)) ξ) ((hUP.differentiable (by norm_num)) ξ).neg,
      PDE.gradient_neg, ← sub_eq_add_neg]
  rw [map_sub, h₃, Pi.sub_apply, hLV, hLU, hadv, hgrad, linearizedOperator]
  module

/-- **(1.10) with `Π` is its pressure form** (p. 3). Let `φ(τ)` be a perturbation such that
`Ũ` and every `Ũ + φ(τ)` are divergence-free `C¹` fields in `L⁴ ∩ L^∞` with square integrable
gradients and `C¹` Riesz pressures. Then for every `τ`, at almost every `ξ`, the left side of

`∂_τ φ - L_Ũ φ + Π(φ·∇φ) = 0`, (1.10)

with `L_Ũ` of (1.9) as printed, is the residual of the pressure form of (1.10)
(`perturbationResidual`) with the pressure `q(τ) = P[Ũ + φ(τ)] - P[Ũ]`. With
`navierStokes_perturbed_iff`, the two formulations of (1.10) are interchangeable, as the paper says
for (1.6). -/
theorem lerayForm_ae_eq_perturbationResidual {U : ℝ^3 → ℝ^3} {φ : ℝ → ℝ^3 → ℝ^3}
    (hU : ContDiff ℝ 1 U) (hU4 : MemLp U 4 volume) (hUinf : MemLp U ⊤ volume)
    (hUgrad : MemLp (fderiv ℝ U) 2 volume) (hUdiv : ∀ x, PDE.divergence U x = 0)
    (hUP : ContDiff ℝ 1 (rieszPressure U)) (hV : ∀ τ, ContDiff ℝ 1 (U + φ τ))
    (hV4 : ∀ τ, MemLp (U + φ τ) 4 volume) (hVinf : ∀ τ, MemLp (U + φ τ) ⊤ volume)
    (hVgrad : ∀ τ, MemLp (fderiv ℝ (U + φ τ)) 2 volume)
    (hVdiv : ∀ τ x, PDE.divergence (U + φ τ) x = 0)
    (hVP : ∀ τ, ContDiff ℝ 1 (rieszPressure (U + φ τ))) (τ : ℝ) :
    ∃ (ha : MemLp (fun x ↦ PDE.advectiveDerivative (U + φ τ) (U + φ τ) x) 2
        (SobolevSpace.domainMeasure 3 univ))
      (hb : MemLp (fun x ↦ PDE.advectiveDerivative U U x) 2 (SobolevSpace.domainMeasure 3 univ)),
      ∀ᵐ ξ ∂volume, deriv (fun σ ↦ φ σ ξ) τ +
          (IncompressibleFlow.lerayProjection 3 (ha.toLp _ - hb.toLp _) ξ -
            ((1 / 2 : ℝ) • φ τ ξ + (1 / 2 : ℝ) • fderiv ℝ (φ τ) ξ ξ + PDE.laplacian (φ τ) ξ)) =
        perturbationResidual U φ (fun σ ↦ rieszPressure (U + φ σ) - rieszPressure U) τ ξ := by
  obtain ⟨ha, hb, h⟩ := lerayForm_perturbation_ae_eq hU hU4 hUinf hUgrad hUdiv hUP (hV τ)
    (hV4 τ) (hVinf τ) (hVgrad τ) (hVdiv τ) (hVP τ)
  refine ⟨ha, hb, h.mono fun ξ hξ ↦ ?_⟩
  rw [hξ, perturbationResidual]
  module

end NavierStokes.Nonuniqueness.Exact
