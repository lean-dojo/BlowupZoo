/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Ball.Setting
public import NavierStokes.Nonuniqueness.Ball.ModeIntegrals
public import Upstream.PDEAtlas.Fluid.Stokes.Ball.SectorCombination

/-!
# The retained modes of a table as functions, and their components in the spherical frame

## Motivation

A retained eigenfunction `ψ̄_j` of Section 6.3 of Hou, Wang and Yang (arXiv:2509.25116v3,
pp. 63-64) is an element of the sector subspace of `H¹(B(0, 32))³`, and its `L²` value is a class
of functions. A certificate works with numbers at points. Which function represents `ψ̄_j`, and
what are its components in the spherical frame at a point?

## The idea

`ψ̄_j = ∑_p V[p, j] b_p` with the raw modes `b_p = σ_p ψ_p`. If the value of each basis field
`ψ_p` is a function `φ_p` almost everywhere on the ball, the value of `ψ̄_j` is
`x ↦ ∑_p σ_p V[p, j] φ_p(x)` almost everywhere: the value map is linear. For the Bessel fields,
level 8 writes each `φ_p` at a meridian point with radius `r ≠ 0` and polar angle `θ` as a
radial factor times an angular factor in each direction of the frame. A finite combination has
the combinations of these products as its components.

## Main results

* `EigenTable.sectorValue_mode_ae` (every spectral basis and every table; scope: all): the
  function of a retained mode, almost everywhere on the ball.
* `sum_smul_besselBasis_point` (every radius `R ≠ 0`, every finite family of Bessel fields with
  parameters, every meridian point (azimuth `0`) with `r ≠ 0`; scope: all): the frame components
  of a combination.

## Relations

`EigenTable`, `EigenTable.mode` are of `Setting.lean`; `sectorValue_sum_smul_ae` is staged in
`Upstream/PDEAtlas/Fluid/Stokes/Ball/SectorCombination.lean`. `besselBasis_point_eq_frame`,
`basisFrameRadial`, `basisFrameAngular`, `BasisParameters` are level 8's
(`NavierStokes/Nonuniqueness/Ball/ModeIntegrals.lean`). `Forcing/NovemberFieldRows.lean` applies
both to the eigenvectors of `eig.mat`.

## What stays open

The first statement is almost everywhere. A value of the `L²` class at a single point has no
meaning, so a statement about a point is about the combination of the smooth fields.
-/

@[expose] public noncomputable section

open MeasureTheory PDE.Fluid.Stokes.Ball PDE.Analysis.Operator
open PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open NavierStokes.Nonuniqueness.Ball (basisFrameRadial basisFrameAngular BasisParameters
  besselBasis_point_eq_frame)
open scoped ENNReal RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.Ball

/-- **The function of a retained mode.** If the `L²` value of each basis field `ψ_p` of the
spectral basis is the function `φ p` almost everywhere on the ball, then the value of the
retained mode `ψ̄_j = ∑_p V[p, j] b_p` of a table is `x ↦ ∑_p (σ_p V[p, j]) • φ p x` almost
everywhere on the ball, with the signs `σ_p` of the raw modes. -/
theorem EigenTable.sectorValue_mode_ae {odd : Bool} {D : SpectralData odd} {m : ℕ}
    (T : EigenTable D m) (φ : Fin D.N → ℝ^3 → ℝ^3)
    (hφ : ∀ p, (sectorValue 32 odd (D.field p) : ℝ^3 → ℝ^3)
      =ᵐ[volume.restrict (Metric.ball (0 : ℝ^3) 32)] φ p) (j : Fin m) :
    (sectorValue 32 odd (T.mode j) : ℝ^3 → ℝ^3)
      =ᵐ[volume.restrict (Metric.ball (0 : ℝ^3) 32)]
        fun x ↦ ∑ p, (T.sign p * T.coeff p j) • φ p x := by
  have e : T.mode j = ∑ p, (T.sign p * T.coeff p j) • D.field p := by
    unfold EigenTable.mode capturedMode EigenTable.basis
    exact Finset.sum_congr rfl fun p _ ↦ by rw [smul_smul, mul_comm]
  rw [e]
  exact PDE.Fluid.Stokes.Ball.sectorValue_sum_smul_ae D.field φ hφ
    fun p ↦ T.sign p * T.coeff p j

/-- **The frame components of a combination of Bessel fields at a meridian point.** For Bessel
fields `ψ_p = besselBasis R` with parameters, `R ≠ 0`, and a point with radius `r ≠ 0`, polar
angle `θ` and azimuth `0`, the combination `∑_p c_p ψ_p` has in the direction `I` of the
spherical frame the component `∑_p c_p R_p(r) A_p(θ)`, the radial factors `basisFrameRadial`
times the angular factors `basisFrameAngular`. -/
theorem sum_smul_besselBasis_point {R : ℝ} (hR : R ≠ 0) {N : ℕ} (kind : Fin N → ModeKind)
    (degree : Fin N → ℕ) (root : Fin N → ℝ)
    (hP : ∀ p, BasisParameters (kind p) (degree p) (root p)) (c : Fin N → ℝ) {r : ℝ}
    (hr : r ≠ 0) (θ : ℝ) :
    ∑ p, c p • besselBasis R (kind p) (degree p) (root p) (point r θ 0) =
      ∑ I : Fin 3, (∑ p, c p * (basisFrameRadial R (kind p) (degree p) (root p) r I *
        basisFrameAngular (kind p) (degree p) θ I)) • frame θ 0 I := by
  have h : ∀ p, c p • besselBasis R (kind p) (degree p) (root p) (point r θ 0) =
      ∑ I : Fin 3, (c p * (basisFrameRadial R (kind p) (degree p) (root p) r I *
        basisFrameAngular (kind p) (degree p) θ I)) • frame θ 0 I := fun p ↦ by
    rw [besselBasis_point_eq_frame hR (hP p) hr θ, Finset.smul_sum]
    exact Finset.sum_congr rfl fun I _ ↦ smul_smul _ _ _
  rw [Finset.sum_congr rfl fun p _ ↦ h p, Finset.sum_comm]
  exact Finset.sum_congr rfl fun I _ ↦ Finset.sum_smul.symm

end NavierStokes.Nonuniqueness.Exact.Ball
