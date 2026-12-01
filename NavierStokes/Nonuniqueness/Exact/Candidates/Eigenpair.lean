/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.Profile
public import NavierStokes.Nonuniqueness.Exact.Data.Eigenpair
public import NavierStokes.Nonuniqueness.Profile.Eigenpair.CartesianReconstruction
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.Pressure
public import NavierStokes.Nonuniqueness.Profile.LinearizedResidual

/-!
# The approximate eigenpair of the November data, and the statements (4.66) to (4.69)

## Motivation

Assumption 1 of arXiv:2509.25116v3 (pp. 5-6) asks for an approximate eigenpair `(v̄, q̄, λ̄)` of
the operator linearized at `Ū`, with `‖v̄‖_{L²} = 1`, a residual `E^v` orthogonal to `v̄` "upon
a possible modification of `λ̄`", and `λ̄ < 0`. The displays (4.66) to (4.69) (p. 42) bound
`‖E^v‖`, `λ̄`, `‖v̄‖_∞` and `‖∇v̄‖_∞`. Which fields are these in Lean?

## The idea

The file `up_eig.mat` of the authors has a raw candidate `(v_raw, q_raw)` with 300 radial by
150 angular modes and a raw eigenvalue. Their loader reads it in the basis of the fields odd in
`z` (boundary set 1): the velocity as level 8 reads its own odd candidate, with the polar array
replaced by the divergence relation (5.19), and the pressure in `sin((2m+2)β) cos((2l+1)θ)`.
Level 8 has both readings, the first as `SpectralProfile.Eigenpair.CandidateCoefficients` and
the second as the pressure of `FiniteRank.OddCoefficients`, so the raw fields are these two
structures filled with the exact values of the stored words.

Step 2 of the authors' computation then normalizes and corrects, and so do we, exactly:
`v̄ = v_raw / ‖v_raw‖_{L²}`, `q̄ = -q_raw / ‖v_raw‖_{L²}` (the paper's pressure is minus the
stored one), and `λ̄ = λ_raw + ⟨E_{λ_raw}, v̄⟩`, where
`E_λ = -½ (v̄ + ξ·∇v̄) + Ū·∇v̄ + v̄·∇Ū - Δv̄ + ∇q̄ - λ v̄` is the residual of Assumption 1 at
the eigenvalue `λ`. Changing `λ` by `c` changes the residual by `-c v̄`
(`eigenResidual_add`), which is why this `λ̄` makes the residual orthogonal to a unit `v̄`.

The four displays are then propositions about `v̄`, `q̄` and `λ̄`. The norm of a matrix is the
Frobenius norm (Section 1.7, p. 9), so (4.69) bounds the root of the sum of the squares of the
nine entries of `∇v̄`.

## Main results

* `Data.Field.oddCandidate`, `Data.Field.oddPressure` (scope: every field file): a file read in
  the basis of boundary set 1.
* `November.rawEigenfunction`, `rawEigenvalue`, `rawNorm`, `vbar`, `qbar`, `eigenResidual`,
  `lambdaBar` (one example, the November data): the raw fields and the normalized, corrected
  eigenpair.
* `November.eigenResidual_add` (scope: all fields and all numbers): `E_{λ+c} = E_λ - c v`.
* `November.EigenpairResidualLe`, `EigenvalueLe`, `NormVbarLe`, `NormGradVbarLe`: the four
  statements, as propositions.

## Relations

The linear part is `stationaryVelocityLinearization` of PDEAtlas at the November profile
`November.profile` of `Candidates/Profile.lean`, and `SpectralProfile.linearizedVelocityResidual`
subtracts `λ v`. The words of `up_eig.mat` of March sit in level 8 as data only; its unstable
eigenvalue comes from a determinant and not from a candidate eigenpair.

## What stays open

Nothing is proved here about the size of these objects. `‖v̄‖_{L²} = 1` is proved in
`Candidates/Normalization.lean` and `⟨E^v, v̄⟩ = 0` in `Candidates/Correction.lean`. The four
statements (4.66) to (4.69) are not proved here. (4.66) and (4.67) follow from one bound of the
raw residual (`Candidates/Correction.lean`), whose certificate is the family
`ExactCert/EigenResidual`. `Candidates/RawSup.lean` reduces (4.68) and (4.69) each to a lower
bound of the mass and a pointwise bound of the stored field (`November.norm_vbar_le_of_mass`,
`November.norm_grad_vbar_le_of_mass`). Both are certified for both statements: (4.68) and (4.69)
follow from the row checks of the same family (`EigenResidual.norm_vbar_le_of_rows`,
`ExactCert/EigenResidual/SupBound.lean`; `EigenResidual.norm_grad_vbar_le_of_rows`,
`ExactCert/EigenResidual/GradBound.lean`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact

open MeasureTheory SpectralProfile CAS.Numerics
open scoped ENNReal RealInnerProductSpace

/-- The velocity of a field file of the authors read in the basis of their boundary set 1, the
one of the fields odd in `z` ((5.15) and the displays before (5.19)): the exact values of the
stored words as the coefficients of an `Eigenpair.CandidateCoefficients`, whose evaluation
replaces the polar array by the divergence relation (5.19). Its field `pressure` holds the
stored pressure array, but the pressure of level 8's structure is in another radial basis; the
pressure of the file is `Data.Field.oddPressure`. -/
def Data.Field.oddCandidate (F : Data.Field) :
    Eigenpair.CandidateCoefficients F.radial F.angular where
  scale := (binary64DyadicValue F.scale : ℚ)
  radial m l := (Data.value F.u1 m l : ℚ)
  storedPolar m l := (Data.value F.u2 m l : ℚ)
  swirl m l := (Data.value F.u3 m l : ℚ)
  pressure m l := (Data.value F.p m l : ℚ)

/-- The stored pressure of a field file of boundary set 1 as a function on `ℝ³`:
`cos β ∑ p_{m,l} sin((2m+2)β) cos((2l+1)θ)` at the radius `κ tan β`, with the sign of the file.
It is the pressure of level 8's `OddCoefficients` with the stored array. -/
def Data.Field.oddPressure (F : Data.Field) : ℝ^3 → ℝ :=
  FiniteRank.OddCoefficients.cartesianPressure
    (M := F.radial) (L := F.angular)
    ⟨(binary64DyadicValue F.scale : ℚ), fun _ _ ↦ 0, fun _ _ ↦ 0,
      fun m l ↦ (Data.value F.p m l : ℚ)⟩

namespace November

/-- The approximate profile `Ū` of the November data, as a field on `ℝ³`. -/
abbrev Ubar : ℝ^3 → ℝ^3 := profile.cartesianVelocity

/-- The raw candidate eigenfunction of the November data: the velocity of `up_eig.mat`, 300
radial by 150 angular modes, as the authors' loader reads it. -/
def rawEigenfunction : Eigenpair.CandidateCoefficients 300 150 :=
  Data.Eigenpair.field.oddCandidate

/-- The raw candidate eigenvalue `-0.1131624892117519` stored in `up_eig.mat`, exactly. -/
def rawEigenvalue : ℝ := (binary64DyadicValue Data.Eigenpair.eigenvalue : ℚ)

/-- The `L²(ℝ³)` norm of the raw candidate eigenfunction. -/
def rawNorm : ℝ := (eLpNorm rawEigenfunction.cartesianVelocity 2 volume).toReal

/-- The approximate eigenfunction `v̄` of Assumption 1: the raw candidate divided by its `L²`
norm (Step 2 of the authors' computation). -/
def vbar (x : ℝ^3) : ℝ^3 := rawNorm⁻¹ • rawEigenfunction.cartesianVelocity x

/-- The pressure `q̄` of Assumption 1: minus the stored pressure of `up_eig.mat`, divided by the
`L²` norm of the raw velocity. -/
def qbar (x : ℝ^3) : ℝ := -(rawNorm⁻¹ * Data.Eigenpair.field.oddPressure x)

/-- The residual of the eigenpair equation of Assumption 1 at the November profile, for a field
`v`, a pressure `q` and a number `lam` in the place of the eigenvalue:
`-½ (v + ξ·∇v) + Ū·∇v + v·∇Ū - Δv + ∇q - lam v`. -/
def eigenResidual (v : ℝ^3 → ℝ^3) (q : ℝ^3 → ℝ) (lam : ℝ) (x : ℝ^3) : ℝ^3 :=
  linearizedVelocityResidual Ubar v lam x + gradient q x

/-- **The residual and the eigenvalue**: for all fields and all numbers,
`E_{λ+c} = E_λ - c v`. So adding `c = ⟨E_λ, v⟩` to `λ` removes the component of the residual
along a unit `v`, which is the modification of `λ̄` in Assumption 1. -/
theorem eigenResidual_add (v : ℝ^3 → ℝ^3) (q : ℝ^3 → ℝ) (lam c : ℝ) (x : ℝ^3) :
    eigenResidual v q (lam + c) x = eigenResidual v q lam x - c • v x := by
  simp only [eigenResidual, linearizedVelocityResidual, add_smul]
  abel

/-- The approximate eigenvalue `λ̄` of Assumption 1: the raw eigenvalue plus `⟨E_{λ_raw}, v̄⟩`,
the correction of Step 2 of the authors' computation. -/
def lambdaBar : ℝ := rawEigenvalue + ∫ x, ⟪eigenResidual vbar qbar rawEigenvalue x, vbar x⟫

/-- **The statement (4.66), p. 42**: `‖E^v‖_{L²(ℝ³)} ≤ ε_v = 4.81·10⁻⁶`, for the residual of the
normalized November eigenpair at the corrected eigenvalue. -/
def EigenpairResidualLe : Prop := eLpNorm (eigenResidual vbar qbar lambdaBar) 2 volume ≤
    ENNReal.ofReal epsV

/-- **The statement (4.67), p. 42**: `λ̄ ≤ -0.1131`. -/
def EigenvalueLe : Prop := lambdaBar ≤ -(1131 / 10000)

/-- **The statement (4.68), p. 42**: `‖v̄‖_{L^∞} ≤ 0.0319`, at every point. -/
def NormVbarLe : Prop := ∀ x : ℝ^3, ‖vbar x‖ ≤ 319 / 10000

/-- **The statement (4.69), p. 42**: `‖∇v̄‖_{L^∞} ≤ 0.0432` away from the origin, with the
Frobenius norm of the matrix `∇v̄` (Section 1.7, p. 9): the root of the sum of the squares of
the norms of its three columns. The derivative is the classical one; the field is smooth away
from the origin. -/
def NormGradVbarLe : Prop := ∀ x : ℝ^3, x ≠ 0 →
  √(∑ i : Fin 3, ‖fderiv ℝ vbar x (EuclideanSpace.single i 1)‖ ^ 2) ≤ 432 / 10000

end November

end NavierStokes.Nonuniqueness.Exact
