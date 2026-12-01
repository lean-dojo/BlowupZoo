/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.NonlinearTables
public import BoussinesqBlowup.Boundary.Analysis.HolderWeightTerms
public import BoussinesqBlowup.Boundary.Interfaces.HolderFarFieldCertificates
public import BoussinesqBlowup.Boundary.Analysis.HolderGap
public import PDE.Numerics.Certificates.RadialPowerCells
public import PDE.Spaces.Holder.RectanglePaths
public import PDE.FDeriv.Calculus
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# The rate coefficients of the Hölder weights in closed form

## Motivation

What is the logarithmic derivative `∂ₗψⱼ/ψⱼ` of a Hölder weight in closed form? The estimate of
3D Euler needs it for the transport of the weight by the difference of the two velocities (step 4
of the outline of 3D Euler, the bootstrap; question `bb-euler`).

## The idea

The two-point bounds of Chen and Hou, Part I, Appendix D.1 and Supplementary material I,
Sections 8.2-8.5 (`Interfaces/NonlinearTables.lean`, `Interfaces/HolderBounds.lean`) contain the
rate coefficients `∂ₗψⱼ/ψⱼ` (`weightRateCoefficient`) of the Hölder weights `ψ₁`, `ψ₂ = ψ₃`. The
weights are radial: `ψⱼ(x) = M₁(|x|²)`, where `M₁(R)` is the sum of the terms of the weight as a
function of `R = |x|²` (`CAS.Numerics.radialMoment`). Differentiating a radial function gives
`∂ₗψⱼ = 2 M₁'(|x|²) xₗ`, so the rate coefficient is `Γⱼ xₗ/|x|²` with the mean degree
`Γⱼ = x·∇ψⱼ/ψⱼ` (`CAS.Numerics.radialRate`). The identity holds on the open quadrant, where the
derivative within the closed upper half-plane is the ordinary derivative.

## Main results

* `Weights.holder_isRadialWeight`: the term list of `ψⱼ` is a radial weight: no term has an axial
  factor, and a term with a positive coefficient has the minimal degree (the three weights).
* `Weights.holderWeight_eq_radialMoment`: `ψⱼ = M₁(|x|²)` at every point.
* `partialDeriv_holderWeight`: the formula of `∂ₗψⱼ` on the quadrant.
* `weightRateCoefficient_eq`: `weightRateCoefficient j l x` is `CAS.Numerics.radialRate` of the
  term list of `ψⱼ` (all `j`, `l` and all points of the quadrant).
* `setOf_nonneg_mem_nhds`: the closed upper half-plane is a neighbourhood of every point of the
  quadrant.

## Relations

The term lists are `Weights.holder` with `Weights.holderWeight_eq`
(`Analysis/HolderWeightTerms.lean`); `weightRateCoefficient` is defined in
`Interfaces/NonlinearTables.lean`. The radial moments and their derivatives
(`CAS.Numerics.radialMoment`, `CAS.Numerics.radialRate`, `partialDeriv_radialMoment_one`) are of
PDEAtlas.

`EulerBlowup/Boundary/Stability/WeightTransport.lean` uses `weightRateCoefficient_eq`,
`Weights.holder_isRadialWeight` and `setOf_nonneg_mem_nhds`. No module of the Boussinesq theorem
uses this module.

## What stays open

Nothing in this module. Bounds of the increments of these coefficients between two points are
not in this module.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Appendix D.1 and Supplementary
  material I, Sections 8.2-8.5.
-/

@[expose] public section

open PDE (advectiveDerivative_eq_sum_mul_partialDeriv)

namespace Boussinesq.BoundaryBlowup

open CAS.Numerics PDE.Analysis CAS.Continuum Set
open PDE (partialDerivWithin)

/-! ### The Hölder weights as radial weights -/

namespace Weights

/-- The term list of `ψⱼ` is a radial weight. The closed forms of the derivatives of `ψⱼ` rest on
it. Proof: by cases on `j`, by evaluation of the rational data. -/
theorem holder_isRadialWeight (j : Fin 3) : (holder j).IsRadialWeight :=
  ⟨by fin_cases j <;> decide +kernel, rfl, by fin_cases j <;> decide +kernel⟩

/-- `ψⱼ = M₁(|x|²)` at every point. -/
theorem holderWeight_eq_radialMoment (j : Fin 3) :
    holderWeight j = fun x ↦ radialMoment (holder j).terms 1 (‖x‖ ^ 2) := by
  rw [holderWeight_eq]
  funext x
  exact axialTermsValue_eq_radialMoment (holder_isRadialWeight j).radial x

end Weights

/-! ### The interface functions on the quadrant -/

variable {x z : ℝ^2}

/-- The closed upper half-plane `{y | 0 ≤ y₂}` is a neighbourhood of every point of the quadrant. -/
theorem setOf_nonneg_mem_nhds (hx : x ∈ quadrant) : {y : ℝ^2 | 0 ≤ y 1} ∈ nhds x :=
  Filter.mem_of_superset (isOpen_upperHalfPlane.mem_nhds hx.2) fun _ (hy : 0 < _) ↦ le_of_lt hy

/-- `∂ₗψⱼ = 2 (M_b/(2R)) xₗ`. -/
theorem partialDeriv_holderWeight (j : Fin 3) (hx : x ∈ quadrant) (l : Fin 2) :
    (∂[l] (holderWeight j)) x =
      2 * (radialMoment (Weights.holder j).terms AxialTerm.radial (‖x‖ ^ 2) / (2 * ‖x‖ ^ 2)) *
        x l := by
  rw [Weights.holderWeight_eq_radialMoment]
  exact (partialDeriv_radialMoment_one (norm_sq_pos_of_pos hx.1) l).2

/-- On the quadrant, `∂ₗψⱼ/ψⱼ` is the radial rate `Γⱼ xₗ/|x|²` of the term list of `ψⱼ`. The
estimate of 3D Euler bounds the transport of the weight with this form. Proof: on the quadrant
the derivative within the closed half-plane is the ordinary derivative, which is
`partialDeriv_holderWeight`; then divide by `ψⱼ = M₁(|x|²) > 0`. -/
theorem weightRateCoefficient_eq (j : Fin 3) (l : Fin 2) (hx : x ∈ quadrant) :
    weightRateCoefficient j l x = radialRate (Weights.holder j).terms l x := by
  have hn := norm_sq_pos_of_pos hx.1
  have hM := (Weights.holder_isRadialWeight j).moment_pos hn
  rw [weightRateCoefficient, PDE.partialDerivWithin_of_mem_nhds l (setOf_nonneg_mem_nhds hx),
    partialDeriv_holderWeight j hx l, Weights.holderWeight_eq_radialMoment]
  simp only [radialRate, radialDegree, radialMean]
  field_simp

end Boussinesq.BoundaryBlowup
