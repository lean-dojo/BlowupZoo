/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Constants.Inputs
public import NavierStokes.Nonuniqueness.Exact.Data.Profile
public import NavierStokes.Nonuniqueness.Profile.ResidualCoordinates
public import PDE.Analysis.Lp.TwoNorm
import CAS.Numerics.Tactic

/-!
# The approximate profile of the November data, and the statement (4.65)

## Motivation

Assumption 1 of arXiv:2509.25116v3 (pp. 5-6) asks for an approximate profile `(Ū, P̄)` with a
small residual `E^U`, and (4.65) (p. 42) says `‖E^U‖_{L²} ≤ ε_U = 4.97·10⁻⁶` for the profile of
the authors. Which field is `Ū` in Lean, and what does (4.65) say about it?

## The idea

The authors keep `Ū` as four arrays of coefficients in `UP.mat`, 700 radial by 350 angular
modes, and their loader reads them in the basis of (5.15) and (5.17) and replaces the polar
array by the one that the divergence relation (5.18) gives. The existing proof of level 8 has
this reading for arrays of any size, as `SpectralProfile.CandidateCoefficients`, with the same
replacement. So the November profile is that structure filled with the exact values of the
stored binary64 words, and `Ū`, `P̄` and `E^U` are its Cartesian velocity, its pressure in the
sign of the paper, and its stationary residual. Nothing is rounded.

Every theorem of level 8 about a `CandidateCoefficients` then holds for the November profile
without a new proof: `Ū` is smooth away from the origin, continuous at it, divergence free in
the sense of distributions, even and axisymmetric, it decays like `1 / |ξ|` with a homogeneous
leading term, and `E^U` is in `L²`.

(4.65) is stated as printed, for the `L²` norm on `ℝ³`. In the compactified radius
`r = 22 tan β` the squared norm is `22³` times an integral over the sphere and `β ∈ (0, π/2)`,
which is the quantity that a certificate bounds; `profile_residual_le_of_energy` is that reduction.

## Main results

* `Data.Field.candidate` (scope: every field file): a file of the authors read in the basis of
  their boundary set 2.
* `November.profile`, `November.profile_scale` (one example, the November data): the profile and
  its scale `22`.
* `November.ProfileResidualLe`: the statement (4.65), a proposition.
* `November.profile_residual_le_of_energy`: (4.65) follows from the bound `ε_U² / 22³` of the
  compactified residual energy.
* `November.memLp_stationaryResidual`: `E^U ∈ L²(ℝ³)`.

## Relations

`SpectralProfile.CandidateCoefficients.stationaryResidual` is the residual of Assumption 1 with
`P̄` minus the stored pressure (`Profile/StationaryResidual.lean` and
`Profile/PressureConvention.lean` of level 8). The reduction is
`CandidateCoefficients.lintegral_sq_stationaryResidual_le` with
`PDE.Analysis.eLpNorm_two_le_ofReal_iff`. Level 8 proves a bound of this kind for its own
candidate of 1200 by 150 modes, `SpectralProfile.lintegral_sq_frozenStationaryResidual_le_cert`
with `1.4·10⁻⁶`; the November profile is another field and (4.65) another number.

## What stays open

`ProfileResidualLe` is not proved here. It is `Residual.profile_residual_le`
(`ExactCert/Residual/Energy.lean`). The stored polar array is kept in the structure and not used, as
in the authors' loader.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact

open MeasureTheory SpectralProfile CAS.Numerics
open scoped ENNReal

/-- A velocity and pressure file of the authors read in the basis of their boundary set 2, the
one of the profile ((5.15), (5.17)): the exact values of the stored words as the coefficients of
a `CandidateCoefficients`, whose evaluation replaces the polar array by the divergence relation
(5.18). -/
def Data.Field.candidate (F : Data.Field) : CandidateCoefficients F.radial F.angular where
  scale := (binary64DyadicValue F.scale : ℚ)
  radial m l := (Data.value F.u1 m l : ℚ)
  storedPolar m l := (Data.value F.u2 m l : ℚ)
  swirl m l := (Data.value F.u3 m l : ℚ)
  pressure m l := (Data.value F.p m l : ℚ)

namespace November

/-- The approximate profile `(Ū, P̄)` of the November data: `UP.mat` of the authors, 700 radial
by 350 angular modes, as their loader reads it. `profile.cartesianVelocity` is `Ū`,
`profile.cartesianPaperPressure` is `P̄` and `profile.stationaryResidual` is `E^U`. -/
def profile : CandidateCoefficients 700 350 := Data.Profile.field.candidate

/-- The radius of the November profile is `22 tan β`. -/
theorem profile_scale : profile.scale = 22 := by
  have h : binary64DyadicValue Data.Profile.scale = 22 := by cega
  simp [profile, Data.Field.candidate, Data.Profile.field, h]

/-- The scale of the November profile is positive. -/
theorem profile_scale_pos : 0 < profile.scale := by
  rw [profile_scale]
  norm_num

/-- The residual `E^U` of the November profile is in `L²(ℝ³)`. -/
theorem memLp_stationaryResidual : MemLp profile.stationaryResidual 2 volume :=
  profile.memLp_two_stationaryResidual profile_scale_pos

/-- **The statement (4.65), p. 42**: `‖E^U‖_{L²(ℝ³)} ≤ ε_U = 4.97·10⁻⁶`, for the residual of
the November profile in the equation of Assumption 1. -/
def ProfileResidualLe : Prop := eLpNorm profile.stationaryResidual 2 volume ≤ ENNReal.ofReal epsU

/-- **(4.65) from the compactified energy**: if the squared residual, integrated over the sphere
and the compactified radius `β ∈ (0, π/2)`, is at most `ε_U² / 22³`, then (4.65) holds. The
physical squared norm is `22³` times that integral. -/
theorem profile_residual_le_of_energy
    (h : profile.compactifiedResidualEnergy ≤ ENNReal.ofReal (epsU ^ 2 / 22 ^ 3)) :
        ProfileResidualLe := by
  have h1 := profile.lintegral_sq_stationaryResidual_le profile_scale_pos _ h
  rw [profile_scale, mul_div_cancel₀ _ (by norm_num)] at h1
  exact (PDE.Analysis.eLpNorm_two_le_ofReal_iff memLp_stationaryResidual.aestronglyMeasurable
    (by norm_num [epsU])).2 h1

end November

end NavierStokes.Nonuniqueness.Exact
