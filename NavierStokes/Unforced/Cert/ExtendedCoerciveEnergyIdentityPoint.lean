/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveEnergyIdentityStretch

/-!
# Pointwise identities for the curl of the advection terms with a given second derivative

The stretch identity rests on algebraic identities at a point, here with a bilinear map `H` for the
second derivative of the model `W₀`.
`Breakdown.CoerciveWeak.EnergyIdentityWeakInternal.curl_grad_weak` splits the curl of the advection
terms times the curl of `u` into a transport term, two terms of the stretch form and a cross term,
if `u`, `W₀` are divergence free and `H` is symmetric.
`NavierStokes.Unforced.Cert.ExtendedCoerciveEnergyIdentityStretch` uses it, and
`NavierStokes.Unforced.Cert.ExtendedCoerciveEnergyIdentityCross` uses the other two identities,
`x_expand_weak` and `y_point_weak`.

## Motivation

The stretch identity rests on algebraic identities between derivatives of the perturbation
`u` and of the model `W₀` at one point. When the second derivative of the model is a separate
field `H`, these identities must be stated with `H` as a variable. This module proves them.
It serves the coercive estimate of an extended certificate (question `unforced`), in the
chains coercive and cell.

## The idea

At a point `y` the derivative `∂ⱼ` of the component `i` of `(W₀·∇)u + (u·∇)W₀` is a sum of
four products; the one with a second derivative of `W₀` is written with a bilinear map `H`.
Take the curl and multiply by the curl `ω` of `u`. If `u` is divergence free, `W₀` is
divergence free at `y` and `H` is symmetric, the result splits into a transport term
`(W₀·∇)ω·ω`, the two terms of the stretch form that contain the strain of `W₀` and the
vorticity gradient `vortGrad H`, and a cross term with the curl of `W₀`. The identities are
sums over the three coordinates and are checked by expansion.

## Main results

* **general lemma** `Breakdown.CoerciveWeak.EnergyIdentityWeakInternal.curl_grad_weak`: for `u`
  twice continuously differentiable and divergence free, `W₀` divergence free at `y` and a symmetric
  bilinear map `H`, the curl of the advection terms (with `H` for the second derivative of `W₀`)
  times `ω` equals the transport term, plus `-ω·S ω + ((u·vortGrad H)·ω)` with `S` the symmetric
  part of `∇W₀`, plus the cross term `-∑ (ω_W)ⱼ ∂ⱼuᵢ ωᵢ`.
* **general lemma** `Breakdown.CoerciveWeak.EnergyIdentityWeakInternal.x_expand_weak`: for smooth
  `u`, the integrand after the first integration by parts of the cross term equals twice
  `(1/2) ∑ ε_{iml} vortGrad H j m ∂ⱼuᵢ uₗ` plus a term with second derivatives of `u`.
* **general lemma** `Breakdown.CoerciveWeak.EnergyIdentityWeakInternal.y_point_weak`: for symmetric
  `H`, the integrand after the second integration by parts equals the cross term
  `-∑ (ω_W)ⱼ ∂ⱼuᵢ ωᵢ`.

## Relations

The module imports `NavierStokes.Unforced.Cert.CoerciveEnergyIdentityStretch`, which has the
same identities for a twice differentiable `W₀`. The first lemma is used by
`NavierStokes.Unforced.Cert.ExtendedCoerciveEnergyIdentityStretch` and the other two by
`NavierStokes.Unforced.Cert.ExtendedCoerciveEnergyIdentityCross`.

## What stays open

Nothing: the lemmas are algebraic identities at a point, proved as stated.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CoerciveWeak

namespace EnergyIdentityWeakInternal

open Coercive Coercive.EnergyIdentityInternal

set_option maxHeartbeats 2000000 in
/-- At a point `y`, the curl of the advection terms `(W₀·∇)u + (u·∇)W₀` times `ω = curl u` is a sum
of a transport term, two stretch terms and a cross term. These are `∑ W₀ₖ ωₗ ∂ₖωₗ`, then
`-ω·S ω + (u·vortGrad H)·ω` with `S` the symmetric part of `∇W₀`, and `-∑ (ω_W)ⱼ ∂ⱼuᵢ ωᵢ` with
`ω_W = curl W₀`. Here `u` is twice continuously differentiable and divergence free, `W₀` is
divergence free at `y`, and the symmetric bilinear map `H` stands for the second derivative of `W₀`.
-/
theorem curl_grad_weak (u W₀ : Space → Space) (H : Space →L[ℝ] Space →L[ℝ] Space) (hu : ContDiff ℝ 2 u)
    (hd : ∀ y, divergenceAt u y = 0) (y : Space) (hWd : divergenceAt W₀ y = 0)
    (hH : ∀ a b, H a b = H b a) :
    -∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, alternatingSymbol i j l *
        (∑ k : Fin 3, (W₀ y k * fderiv ℝ (fun x => fderiv ℝ u x) y (unitVector j) (unitVector k) i
          + fderiv ℝ W₀ y (unitVector j) k * fderiv ℝ u y (unitVector k) i
          + u y k * H (unitVector j) (unitVector k) i
          + fderiv ℝ u y (unitVector j) k * fderiv ℝ W₀ y (unitVector k) i)) *
          curlVec (fderiv ℝ u y) l =
      ∑ l : Fin 3, ∑ k : Fin 3, (W₀ y k * curlVec (fderiv ℝ u y) l) *
          fderiv ℝ (fun x => curlVec (fderiv ℝ u x) l) y (unitVector k)
      + (-(∑ i : Fin 3, ∑ j : Fin 3, curlVec (fderiv ℝ u y) i *
          ((fderiv ℝ W₀ y (unitVector j) i + fderiv ℝ W₀ y (unitVector i) j) / 2) * curlVec (fderiv ℝ u y) j)
        + ∑ j : Fin 3, (∑ m : Fin 3, u y m * vortGrad H j m) * curlVec (fderiv ℝ u y) j)
      + -(∑ i : Fin 3, ∑ j : Fin 3, curlVec (fderiv ℝ W₀ y) j * fderiv ℝ u y (unitVector j) i *
          curlVec (fderiv ℝ u y) i) := by
  simp only [curl_deriv u hu]
  simp only [curlVec_apply, vortGrad]
  have tu := hd y
  have tW := hWd
  simp only [divergenceAt, Fin.sum_univ_three] at tu tW
  have eu : fderiv ℝ u y (unitVector 2) 2 = -fderiv ℝ u y (unitVector 0) 0 - fderiv ℝ u y (unitVector 1) 1 := by
    linarith
  have eW : fderiv ℝ W₀ y (unitVector 2) 2 = -fderiv ℝ W₀ y (unitVector 0) 0 - fderiv ℝ W₀ y (unitVector 1) 1 := by
    linarith
  have s10 := d2_symm_two u hu y (unitVector 1) (unitVector 0)
  have s20 := d2_symm_two u hu y (unitVector 2) (unitVector 0)
  have s21 := d2_symm_two u hu y (unitVector 2) (unitVector 1)
  have r10 := hH (unitVector 1) (unitVector 0)
  have r20 := hH (unitVector 2) (unitVector 0)
  have r21 := hH (unitVector 2) (unitVector 1)
  simp only [Fin.sum_univ_three]
  simp only [eps_000, eps_001, eps_002, eps_010, eps_011, eps_012, eps_020, eps_021, eps_022, eps_100, eps_101, eps_102, eps_110, eps_111, eps_112, eps_120, eps_121, eps_122, eps_200, eps_201, eps_202, eps_210, eps_211, eps_212, eps_220, eps_221, eps_222]
  simp only [s10, s20, s21, r10, r20, r21]
  rw [eu, eW]
  ring

set_option maxHeartbeats 4000000 in
/-- For smooth `u`, a pointwise identity for the integrand that the first integration by parts of
the cross term `-∑ (ω_W)ⱼ ∂ⱼuᵢ ωᵢ` leaves. The sum over the four indices of
`ε_{iml} (vortGrad H j m ∂ⱼuᵢ + (ω_W)ⱼ ∂ₘ∂ⱼuᵢ) uₗ` equals twice
`(1/2) ∑ ε_{iml} vortGrad H j m ∂ⱼuᵢ uₗ` plus `∑ ε_{iml} (ω_W)ⱼ uₗ ∂ⱼ∂ₘuᵢ`. Here `ω_W` is the curl
of `W₀` and `H` is a bilinear map. -/
theorem x_expand_weak (u W₀ : Space → Space) (H : Space →L[ℝ] Space →L[ℝ] Space) (hu : ContDiff ℝ ∞ u)
    (y : Space) :
    -(∑ t : Fin 3 × Fin 3 × Fin 3 × Fin 3, (-alternatingSymbol t.1 t.2.2.1 t.2.2.2 *
        (vortGrad H t.2.1 t.2.2.1 * fderiv ℝ u y (unitVector t.2.1) t.1
          + curlVec (fderiv ℝ W₀ y) t.2.1 *
            fderiv ℝ (fun x => fderiv ℝ u x (unitVector t.2.1) t.1) y (unitVector t.2.2.1))) * u y t.2.2.2) =
      2 * ((1 / 2 : ℝ) * ∑ i : Fin 3, ∑ m : Fin 3, ∑ l : Fin 3, ∑ j : Fin 3,
        alternatingSymbol i m l * vortGrad H j m * fderiv ℝ u y (unitVector j) i * u y l) +
      ∑ t : Fin 3 × Fin 3 × Fin 3 × Fin 3, (alternatingSymbol t.1 t.2.2.1 t.2.2.2 *
        (curlVec (fderiv ℝ W₀ y) t.2.1 * u y t.2.2.2)) *
          fderiv ℝ (fun x => fderiv ℝ u x (unitVector t.2.2.1) t.1) y (unitVector t.2.1) := by
  simp only [d2_eq u hu, Fintype.sum_prod_type]
  have s10 := d2_symm u hu y (unitVector 1) (unitVector 0)
  have s20 := d2_symm u hu y (unitVector 2) (unitVector 0)
  have s21 := d2_symm u hu y (unitVector 2) (unitVector 1)
  simp only [Fin.sum_univ_three]
  simp only [s10, s20, s21]
  ring

set_option maxHeartbeats 2000000 in
/-- For a symmetric bilinear map `H`, the sum over the four indices of
`ε_{iml} (vortGrad H j j uₗ + (ω_W)ⱼ ∂ⱼuₗ) ∂ₘuᵢ` equals the cross term `-∑ (ω_W)ⱼ ∂ⱼuᵢ ωᵢ`. Here `ω`
and `ω_W` are the curls of `u` and `W₀` at the point `y`. The left side is the integrand that the
second integration by parts of the cross term leaves. -/
theorem y_point_weak (u W₀ : Space → Space) (H : Space →L[ℝ] Space →L[ℝ] Space) (y : Space)
    (hH : ∀ a b, H a b = H b a) :
    ∑ t : Fin 3 × Fin 3 × Fin 3 × Fin 3, (alternatingSymbol t.1 t.2.2.1 t.2.2.2 *
        (vortGrad H t.2.1 t.2.1 * u y t.2.2.2
          + curlVec (fderiv ℝ W₀ y) t.2.1 * fderiv ℝ u y (unitVector t.2.1) t.2.2.2)) *
          fderiv ℝ u y (unitVector t.2.2.1) t.1 =
      -(∑ i : Fin 3, ∑ j : Fin 3, curlVec (fderiv ℝ W₀ y) j * fderiv ℝ u y (unitVector j) i *
        curlVec (fderiv ℝ u y) i) := by
  simp only [Fintype.sum_prod_type, curlVec_apply, vortGrad]
  have r10 := hH (unitVector 1) (unitVector 0)
  have r20 := hH (unitVector 2) (unitVector 0)
  have r21 := hH (unitVector 2) (unitVector 1)
  simp only [Fin.sum_univ_three]
  simp only [eps_000, eps_001, eps_002, eps_010, eps_011, eps_012, eps_020, eps_021, eps_022, eps_100, eps_101, eps_102, eps_110, eps_111, eps_112, eps_120, eps_121, eps_122, eps_200, eps_201, eps_202, eps_210, eps_211, eps_212, eps_220, eps_221, eps_222]
  simp only [r10, r20, r21]
  ring

end EnergyIdentityWeakInternal

end CoerciveWeak

end Breakdown
