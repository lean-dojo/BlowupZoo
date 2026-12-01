/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.FiniteRankCorrection
public import PDE.Fluid.NavierStokes.Nonuniqueness.BallCorrection
public import Upstream.PDEAtlas.Fluid.NavierStokes.Stationary.MassPairing

/-!
# Pairings with a zero-boundary field of a ball, as integrals over the ball

## Motivation

A finite-rank term of a weak form on a ball is written with `L²` pairings of classes: with the
mass coordinates of a zero-boundary field, or with the zero extension of the field to `ℝ³`. A
certificate bounds integrals of functions. When are these pairings the integrals over the ball
that they look like?

## The idea

Always, as soon as a function represents the class. The mass coordinates of a zero-boundary
field `u` assemble to its `L²` value, so the pairing of coordinates `g` with them is
`∫_Ω ⟨g, u⟩`. The zero extension of `u` is `u` on the ball and zero outside, so an integral over
`ℝ³` against it is an integral over the ball, and its `L²` norm is that of `u`.

## Main results

* `inner_solenoidalMassCoordinates_eq_setIntegral` (all measurable domains of `ℝⁿ`, all
  divergence-free zero-boundary fields): `⟪g, u⟫ = ∫_Ω ⟨g(x), u(x)⟩` for a function `g` that
  represents the coordinates.
* `integral_inner_representative_zeroExtendBall` (all radii, all zero-boundary fields of the
  ball, all functions `h`): `∫ ⟨h, ũ⟩ = ∫_{B(0,ρ)} ⟨h, u⟩` for the zero extension `ũ`.
* `inner_massCLM_zeroExtendBall_eq_setIntegral` (all radii, all zero-boundary fields, all
  classes of `L²(ℝ³)³` with a representative): the same for the pairing of classes.
* `integral_norm_sq_representative_zeroExtendBall` (all radii, all zero-boundary fields):
  `∫ |ũ|² = ‖u‖²_{L²(B(0,ρ))}`.

## Relations

The first lemma uses `Lp.euclideanTupleIsometry`, the others `representative_zeroExtendBall`,
`Stationary.inner_massCLM_eq_integral` and `norm_massCLM_zeroExtendBall`. They are used to pass
from the forms of a ball to the bounds of the certificates in the whole space. The module
belongs next to `PDE/Fluid/NavierStokes/Nonuniqueness/BallCorrection.lean`. That module has
`inner_solenoidalMassCoordinates_eq`: the pairing of the restriction of a class to the ball
with the mass coordinates is the whole-space pairing with the zero extension. Composed with the
first lemma here it gives `inner_massCLM_zeroExtendBall_eq_setIntegral` when the restricted
class is at hand; the proof here does not need the restricted class. BlowupZoo's level 8 has
the first lemma for its own coordinates (`euclideanTupleIsometry_solenoidalMassCoordinates`,
`NavierStokes/Nonuniqueness/Correction/BallForms.lean`).

## What stays open

Domains other than balls for the zero extension.
-/

@[expose] public section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace NavierStokes.Symmetry
open scoped ENNReal RealInnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert

namespace NavierStokes

/-- **The pairing of `L²` coordinates with the mass coordinates of a divergence-free
zero-boundary field is an integral over the domain**: if the function `gf` represents the
coordinates `g`, then `⟪g, u⟫ = ∫_Ω ⟨gf(x), u(x)⟩`. -/
theorem inner_solenoidalMassCoordinates_eq_setIntegral {n : ℕ} {Ω : Set (ℝ^n)}
    (g : PiLp 2 (fun _ : Fin n ↦ DerivLp n 2 Ω)) {gf : ℝ^n → ℝ^n}
    (hg : ∀ i, (g i : ℝ^n → ℝ) =ᵐ[domainMeasure n Ω] fun x ↦ gf x i)
    (u : IncompressibleFlow.SolenoidalSpace
      (ZeroBoundaryVectorSpace.divergence (n := n) (Ω := Ω))) :
    ⟪g, solenoidalMassCoordinates u⟫ = ∫ x in Ω, ⟪gf x,
      (ZeroBoundaryVectorSpace.toLp (u : H¹₀(Ω; ℝ^n)) : ℝ^n → ℝ^n) x⟫ := by
  have h : Lp.euclideanTupleIsometry (solenoidalMassCoordinates u) =
      ZeroBoundaryVectorSpace.toLp (u : H¹₀(Ω; ℝ^n)) := rfl
  rw [← LinearIsometryEquiv.inner_map_map Lp.euclideanTupleIsometry, h, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.euclideanTuple_apply_ae (fun i ↦ g i), ae_all_iff.mpr hg] with x hx hgx
  have e : (Lp.euclideanTupleIsometry g : ℝ^n → ℝ^n) x = gf x := by
    ext i
    rw [Lp.euclideanTupleIsometry_apply, hx i, hgx i]
  rw [e]

namespace Nonuniqueness

variable {ρ : ℝ}

/-- **An integral against the zero extension of a zero-boundary field of a ball is an integral
over the ball.** -/
theorem integral_inner_representative_zeroExtendBall
    (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) (h : ℝ^3 → ℝ^3) :
    ∫ x, ⟪h x, Stationary.representative (zeroExtendBall ρ u) x⟫ =
      ∫ x in Metric.ball (0 : ℝ^3) ρ, ⟪h x,
        (ZeroBoundaryVectorSpace.toLp u : ℝ^3 → ℝ^3) x⟫ := by
  rw [← integral_indicator measurableSet_ball]
  refine integral_congr_ae ?_
  filter_upwards [representative_zeroExtendBall ρ u] with x hx
  rw [hx, ballField]
  by_cases hxB : x ∈ Metric.ball (0 : ℝ^3) ρ
  · rw [Set.indicator_of_mem hxB, Set.indicator_of_mem hxB]
  · rw [Set.indicator_of_notMem hxB, Set.indicator_of_notMem hxB, inner_zero_right]

/-- **The pairing of a class of `L²(ℝ³)³` with the zero extension of a zero-boundary field of a
ball is an integral over the ball**, for a square integrable function `qf` that represents the
class. -/
theorem inner_massCLM_zeroExtendBall_eq_setIntegral
    (q : PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 Set.univ)) {qf : ℝ^3 → ℝ^3}
    (hqf : MemLp qf 2 volume) (hq : ∀ i, (q i : ℝ^3 → ℝ) =ᵐ[volume] fun x ↦ qf x i)
    (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) :
    ⟪q, Stationary.massCLM (zeroExtendBall ρ u)⟫ =
      ∫ x in Metric.ball (0 : ℝ^3) ρ, ⟪qf x,
        (ZeroBoundaryVectorSpace.toLp u : ℝ^3 → ℝ^3) x⟫ := by
  have hq' : q = Selfsimilar.massField qf hqf := by
    ext i : 1
    refine Lp.ext ?_
    have h := Selfsimilar.massField_apply_ae qf hqf i
    simp only [domainMeasure, Measure.restrict_univ]
    exact (hq i).trans h.symm
  rw [hq', Selfsimilar.inner_massField_eq_integral hqf _
    (Stationary.memLp_representative (zeroExtendBall ρ u)) fun i ↦ Filter.EventuallyEq.rfl]
  exact integral_inner_representative_zeroExtendBall u qf

/-- **The zero extension has the `L²` norm of the field**:
`∫ |ũ|² = ‖u‖²_{L²(B(0,ρ))}`. -/
theorem integral_norm_sq_representative_zeroExtendBall
    (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) :
    ∫ x, ‖Stationary.representative (zeroExtendBall ρ u) x‖ ^ 2 =
      ‖ZeroBoundaryVectorSpace.toLp u‖ ^ 2 := by
  have hm := Stationary.memLp_representative (zeroExtendBall ρ u)
  have h := Stationary.inner_massCLM_eq_integral hm hm Filter.EventuallyEq.rfl
    Filter.EventuallyEq.rfl
  rw [real_inner_self_eq_norm_sq, norm_massCLM_zeroExtendBall] at h
  rw [h]
  simp only [real_inner_self_eq_norm_sq]

end Nonuniqueness

end NavierStokes
