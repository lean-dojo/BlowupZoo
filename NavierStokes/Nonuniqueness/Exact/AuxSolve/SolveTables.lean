/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.AuxSolve.AdjointIntegrable
public import NavierStokes.Nonuniqueness.Exact.AuxSolve.FirstOrderFrame
public import NavierStokes.Nonuniqueness.Exact.AuxSolve.TransportParity
public import NavierStokes.Nonuniqueness.Exact.AuxSolve.TransposedConvection
public import NavierStokes.Nonuniqueness.Exact.Candidates.OddTableField
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.TrigPoly2ParityNeg
public import Upstream.PDEAtlas.Fluid.NavierStokes.Stationary.LinearizationAdjoint
import NavierStokes.Nonuniqueness.Exact.Transport.Tables
import Mathlib.Tactic.Module

/-!
# The adjoint residual, the Stokes residual and the Laplacian of a stored odd field as tables

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) is built
from three fields of a stored odd field `v` with stored pressure `q`, at the profile `Ū`: the
adjoint residual `L_Ū^* v - λ v`, the Stokes residual `Δv - ∇q - μ v` and the Laplacian `Δv`.
The exact rule for pairings over `ℝ³` needs each of them as a field known through three
trigonometric tables in the compactified radius `β` and the polar angle `θ`
(`IsTableField`). Which tables are they, and do they have the parities of a velocity in `θ`?

## The idea

Level 8 and `Exact/Odd/ResidualTable.lean` have the table `rawResidualTrig` of
`L_Ū v - λ v - ∇q`, in which the Laplacian of the first spherical column is taken with its
quotient at the origin. Each of the three fields is this residual, at a suitable number in the
place of `λ`, plus terms of first order, and every term of first order is a table of level 8
applied to the velocity tables of `v` (`velocityTrig`: those of the first column plus those of
the later columns) and of the profile:

* `L_Ū^* v - λ v = (L_Ū v - (λ - 1/2) v - ∇q) + ∇q + (v + x·∇v) - 2 (Ū·∇)v - (v·∇)Ū + (∇Ū)ᵀ v`;
* `Δv - ∇q - μ v = -(L_Ū v + μ v - ∇q) - 2 ∇q - (v + x·∇v)/2 + (Ū·∇)v + (v·∇)Ū`;
* `Δv = -(L_Ū v - ∇q) - ∇q - (v + x·∇v)/2 + (Ū·∇)v + (v·∇)Ū`.

The three identities hold at every point, with no regularity hypothesis: they are linear
algebra in the values, the derivatives and the Laplacian of `v` at the point. The third field
is the second at `μ = 0` plus `∇q`, and its table is the table of the second at `μ = 0` plus
the table of `∇q`, so the Laplacian takes its frame identity and its parities from the Stokes
residual. Off the symmetry axis `v` agrees near the point with the field of its tables, so the
drift, the two transports and the transposed term have the frame components of `drift`,
`convection` and `transposedConvection`. In the last two identities the profile only serves to
reach the Laplacian of level 8: its transports cancel, and any profile of the scale of `v`
gives a table with the same values.

The parities in `θ` are products of signs: the tables of `v` have the parities of a velocity
odd in `z`, those of the profile the parities of a velocity even in `z`, and every term of the
tables is a product. The fields are square integrable because `v` is a decaying field of level 8
and the profile is bounded with its derivative.

## Main results

All for every stored odd field `B` with `M` by `L` modes and every profile `A` with `N` by `K`
modes (scope: all). The frame identities and the three last statements ask for the same positive
scale and for degrees `Nβ ≥ 2N + 2M + 7`, `Nθ ≥ 2K + 2L + 1`.

* `velocityTrig`, `cartesianVelocity_eventuallyEq`, `eventuallyEq_fields`: the velocity tables of
  a stored odd field, the field as the field of these tables near every point off the axis, and
  the same for a profile of its scale, at the scale of the field.
* `inner_frame_drift`, `inner_frame_stationaryTransport`, `inner_frame_transportStationary`,
  `inner_frame_stationaryTransposed`, `inner_frame_pressureGradient`: the terms of first order.
* `adjointResidual`, `adjointResidualTrig`, `adjointResidual_eq`, `inner_frame_adjointResidual`.
* `stokesResidual`, `stokesResidualTrig`, `stokesResidual_eq`, `inner_frame_stokesResidual`.
* `laplacianTrig`, `inner_frame_laplacian`, with
  `laplacian_cartesianVelocity_eq_stokesResidual_add` and
  `laplacianTrig_eq_stokesResidualTrig_add`: the Laplacian is the Stokes residual at `μ = 0`
  plus the pressure gradient, as a field and as a table. Its frame identity and its parities
  are cases of the statements for the Stokes residual.
* `firstOrderTrig_parityAtθ_zero`, `firstOrderTrig_parityAtθ_pi_div_two` and the six parity
  statements of the three tables.
* `memLp_adjointResidual`, `memLp_stokesResidual`, `memLp_laplacian_cartesianVelocity`.
* `isTableField_adjointResidual`, `isTableField_stokesResidual`, `isTableField_laplacian`.
* Two `example`s: level 8's `forcing_parityAtθ_zero` and `forcing_parityAtθ_pi_div_two`
  (`Exact/Transport/Tables.lean`) are sums of two of the parity statements of `convection`.

## Relations

Uses `rawResidualTrig`, `inner_frame_rawResidual` and its parities (`Exact/Odd/ResidualTable.lean`),
`cartesianVelocity_eq_add`, `laterVelocity_point` (`Exact/Odd/ColumnSplit.lean`), level 8's
`OddCoefficients.inner_frame_pressureGradient`, `pressureGradientTrig_parity`,
`DecayingFieldBounds` and `BaseFieldBounds`, `stationaryVelocityAdjoint_eq_linearization_add`
(staged PDEAtlas) and `IsTableField` (staged PDEAtlas).

The drift, the two transports and the transposed term are cases of
`inner_frame_drift_of_eventuallyEq`, `inner_frame_advectiveDerivative_of_eventuallyEq` and
`inner_frame_adjoint_fderiv_of_eventuallyEq` (`Exact/AuxSolve/FirstOrderFrame.lean`), the
statements for fields that agree with fields of tables near the point. Level 8's statements for
the drift and the two transports of an odd finite-rank field (`OddCoefficients`) are cases of
these too, by the examples of that module. The statements here are not derived from level 8's:
a stored odd field is not an odd finite-rank field but the sum of one, its first column, and of
the field of its later columns, and a proof through the sum would need the differentiability of
both parts at the point and the additivity of each table, which the common statement does not
use.

The parities of the tables of first order are `drift_parityAtθ` and the three statements for
`convection` (`Exact/AuxSolve/TransportParity.lean`) and the two for `transposedConvection`
(`TransposedConvection.lean`); the negative of a table keeps its parity by `ParityAtθ.neg`
(staged PDEAtlas). The square integrability of the adjoint expression is
`DecayingFieldBounds.memLp_two_stationaryVelocityAdjoint` (`Exact/AuxSolve/AdjointIntegrable.lean`).
The proofs of the frame identities of the adjoint residual and of the Stokes residual follow
level 8's `OddCoefficients.inner_frame_linearizedPressureResidual`, and the three
`IsTableField` statements follow `isTableField_rawResidual` of
`Exact/Candidates/OddTableField.lean`. The two `example`s at the end link level 8's parity
statements of `forcing` to those of `convection`: this module imports both
`Exact/Transport/Tables.lean` and `TransportParity.lean`.
`Exact/AuxSolve/SolveExactRows.lean` computes the rows of the three tables, and the reduction
of the residual of the solve of (4.87) (`Exact/AuxSolve/Reduction.lean`) uses the three
`IsTableField` statements.

## What stays open

No value of a table is computed here. The parities of the tables in `β` are not stated: the
tables have none, as the residual table.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair.CandidateCoefficients

section FrameComponents

open MeasureTheory PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems
  PDE.CoordinateSystems.Spherical Set
open NavierStokes.SpectralProfile.CompactifiedTrig (drift convection transposedConvection
  swirlDivSinθ profile field)
open NavierStokes.Nonuniqueness.FiniteRank (OddCoefficients velocityParityθ₀ velocityParityθπ)
open scoped RealInnerProductSpace Topology

variable {M L N K Nβ Nθ : ℕ} (B : CandidateCoefficients M L)
  (A : SpectralProfile.CandidateCoefficients N K)

/-! ### The velocity tables of a stored odd field -/

/-- The velocity tables of a stored odd field: those of its first column plus those of the
later columns. -/
def velocityTrig (k : Fin 3) : TrigPoly2 (2 * M + 3) (2 * L) ℝ :=
  B.firstColumn.velocityTrig k + B.laterVelocityTrig k

/-- At a point of positive radius a stored odd field has the frame components `cos β` times its
velocity tables, `β` the compactified radius. Both parts of the field are frame vectors of such
components (`OddCoefficients.cartesianVelocity_point_eq_frameVector`, `laterVelocity_point`). -/
theorem cartesianVelocity_point_eq_frameVector {r : ℝ} (hr : 0 < r) (θ φ : ℝ) :
    B.cartesianVelocity (point r θ φ) =
      frameVector θ φ (compactifiedProfile B.scale (profile B.velocityTrig) r θ) := by
  have hsum : B.cartesianVelocity (point r θ φ) =
      B.firstColumn.cartesianVelocity (point r θ φ) + B.laterVelocity (point r θ φ) :=
    congrFun B.cartesianVelocity_eq_add _
  rw [hsum, B.firstColumn.cartesianVelocity_point_eq_frameVector hr, B.laterVelocity_point hr,
    ← _root_.map_add]
  congr 1
  funext k
  simp only [Pi.add_apply, compactifiedProfile, profile, velocityTrig, firstColumn_scale,
    eval_add]
  ring

/-- Off the symmetry axis a stored odd field agrees, near the point, with the axisymmetric field
of its velocity tables. So the two have the same derivatives there. -/
theorem cartesianVelocity_eventuallyEq {x : ℝ^3} (hx : x ∉ symmetryAxis) :
    B.cartesianVelocity =ᶠ[𝓝 x] field B.scale B.velocityTrig :=
  eventuallyEq_axisymmetricField
    (fun _ θ φ hr _ ↦ B.cartesianVelocity_point_eq_frameVector hr θ φ) hx

/-- The swirl table of a stored odd field has no cosine in `θ`: neither part has one. -/
theorem velocityTrig_swirl_coeff_cos_θ (i : Fin 2) (k : Fin (2 * M + 3 + 1))
    (l : Fin (2 * L + 1)) : (B.velocityTrig 2).coeff i 0 k l = 0 := by
  rw [velocityTrig, coeff_add, B.firstColumn.velocityTrig_originSupported.swirl_coeff_cos_θ i k l,
    B.laterVelocityTrig_supported.swirl_coeff_cos_θ i k l, add_zero]

/-- About `θ = 0` the radial velocity table of a stored odd field is even and the polar and
swirl tables are odd. Both parts have these parities. -/
theorem velocityTrig_parityAtθ_zero (k : Fin 3) :
    ParityAtθ 0 (velocityParityθ₀ k) (B.velocityTrig k) :=
  (B.firstColumn.velocityTrig_parityAtθ_zero k).add (B.laterVelocityTrig_parityAtθ_zero k)

/-- About `θ = π/2` the radial and swirl velocity tables of a stored odd field are odd and the
polar table is even. Both parts have these parities. -/
theorem velocityTrig_parityAtθ_pi_div_two (k : Fin 3) :
    ParityAtθ (Real.pi / 2) (velocityParityθπ k) (B.velocityTrig k) :=
  (B.firstColumn.velocityTrig_parityAtθ_pi_div_two k).add
    (B.laterVelocityTrig_parityAtθ_pi_div_two k)

/-! ### The terms of first order in frame components -/

variable {β θ : ℝ}

/-- Near the point of radius `s tan β` and polar angle `θ`, `s` the scale of a stored odd
field, the field and a profile of the same scale agree with the fields of their velocity tables
at the scale `s`. The point is off the symmetry axis, where both are fields of tables
(`cartesianVelocity_eventuallyEq`, and level 8's statement of this name for the profile). -/
theorem eventuallyEq_fields (hs : 0 < B.scale) (hA : A.scale = B.scale)
    (hβ : β ∈ Ioo 0 (Real.pi / 2)) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) :
    B.cartesianVelocity =ᶠ[𝓝 (point (B.scale * Real.tan β) θ φ)]
        field B.scale B.velocityTrig ∧
      A.cartesianVelocity =ᶠ[𝓝 (point (B.scale * Real.tan β) θ φ)]
        field B.scale A.velocityTrig := by
  have hx := point_notMem_symmetryAxis (mul_tan_pos hs hβ) hθ φ
  have ha := A.cartesianVelocity_eventuallyEq hx
  rw [hA] at ha
  exact ⟨B.cartesianVelocity_eventuallyEq hx, ha⟩

/-- The weighted drift `-(v + x·∇v)/2` of a stored odd field in frame components: the value of
`drift` at its velocity tables, at the point of radius `s tan β` and polar angle `θ`. It is
`inner_frame_drift_of_eventuallyEq` at the field, as level 8's statement of this name is at an
odd finite-rank field. -/
theorem inner_frame_drift (hs : 0 < B.scale) (hβ : β ∈ Ioo 0 (Real.pi / 2))
    (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) (h₁ : 2 * M + 3 + 2 ≤ Nβ) (h₂ : 2 * L ≤ Nθ) (k : Fin 3) :
    Real.sin β / Real.cos β ^ 2 * ⟪frame θ φ k, (-(1 / 2) : ℝ) •
      (B.cartesianVelocity (point (B.scale * Real.tan β) θ φ) +
        fderiv ℝ B.cartesianVelocity (point (B.scale * Real.tan β) θ φ)
          (point (B.scale * Real.tan β) θ φ))⟫ =
      (drift B.velocityTrig k : TrigPoly2 Nβ Nθ ℝ).eval β θ :=
  CompactifiedTrig.inner_frame_drift_of_eventuallyEq hs hβ hθ φ
    (B.cartesianVelocity_eventuallyEq (point_notMem_symmetryAxis (mul_tan_pos hs hβ) hθ φ))
    h₁ h₂ k

/-- The weighted transport `(Ū·∇)v` of a stored odd field by a profile of the same scale in
frame components: the value of `convection` at the tables of the profile and of the field. It
is `inner_frame_advectiveDerivative_of_eventuallyEq` with the profile as the transporting
field. -/
theorem inner_frame_stationaryTransport (hs : 0 < B.scale) (hA : A.scale = B.scale)
    (hβ : β ∈ Ioo 0 (Real.pi / 2)) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ)
    (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ) (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (k : Fin 3) :
    Real.sin β / Real.cos β ^ 2 * ⟪frame θ φ k, PDE.advectiveDerivative A.cartesianVelocity
      B.cartesianVelocity (point (B.scale * Real.tan β) θ φ)⟫ =
      (convection B.scale A.velocityTrig B.velocityTrig k : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  obtain ⟨hu, ha⟩ := B.eventuallyEq_fields A hs hA hβ hθ φ
  exact CompactifiedTrig.inner_frame_advectiveDerivative_of_eventuallyEq
    (a := A.cartesianVelocity) hs hβ hθ φ ha.eq_of_nhds hu
    A.velocityTrig_supported.swirl_coeff_cos_θ B.velocityTrig_swirl_coeff_cos_θ h₁ h₂ k

/-- The weighted transport `(v·∇)Ū` of a profile by a stored odd field of the same scale in
frame components: the value of `convection` at the tables of the field and of the profile. It
is `inner_frame_advectiveDerivative_of_eventuallyEq` with the field as the transporting
field. -/
theorem inner_frame_transportStationary (hs : 0 < B.scale) (hA : A.scale = B.scale)
    (hβ : β ∈ Ioo 0 (Real.pi / 2)) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ)
    (h₁ : 2 * M + 3 + (2 * N + 1) + 3 ≤ Nβ) (h₂ : 2 * L + 2 * K + 1 ≤ Nθ) (k : Fin 3) :
    Real.sin β / Real.cos β ^ 2 * ⟪frame θ φ k, PDE.advectiveDerivative B.cartesianVelocity
      A.cartesianVelocity (point (B.scale * Real.tan β) θ φ)⟫ =
      (convection B.scale B.velocityTrig A.velocityTrig k : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  obtain ⟨hu, ha⟩ := B.eventuallyEq_fields A hs hA hβ hθ φ
  exact CompactifiedTrig.inner_frame_advectiveDerivative_of_eventuallyEq
    (a := B.cartesianVelocity) hs hβ hθ φ hu.eq_of_nhds ha
    B.velocityTrig_swirl_coeff_cos_θ A.velocityTrig_supported.swirl_coeff_cos_θ h₁ h₂ k

/-- The weighted transposed term `(∇Ū)ᵀ v` of a stored odd field at a profile of the same scale
in frame components: the value of `transposedConvection` at the tables of the profile and of the
field. It is `inner_frame_adjoint_fderiv_of_eventuallyEq` at the profile and the field. -/
theorem inner_frame_stationaryTransposed (hs : 0 < B.scale) (hA : A.scale = B.scale)
    (hβ : β ∈ Ioo 0 (Real.pi / 2)) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ)
    (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ) (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (k : Fin 3) :
    Real.sin β / Real.cos β ^ 2 * ⟪frame θ φ k,
      ContinuousLinearMap.adjoint
        (fderiv ℝ A.cartesianVelocity (point (B.scale * Real.tan β) θ φ))
        (B.cartesianVelocity (point (B.scale * Real.tan β) θ φ))⟫ =
      (transposedConvection B.scale A.velocityTrig B.velocityTrig k :
        TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  obtain ⟨hu, ha⟩ := B.eventuallyEq_fields A hs hA hβ hθ φ
  exact CompactifiedTrig.inner_frame_adjoint_fderiv_of_eventuallyEq
    (u := B.cartesianVelocity) hs hβ hθ φ ha hu.eq_of_nhds
    A.velocityTrig_supported.swirl_coeff_cos_θ B.velocityTrig_swirl_coeff_cos_θ h₁ h₂ k

/-- The weighted gradient of the stored pressure of a stored odd field in frame components, at
the scale of the field: level 8's statement for the first column, which carries the pressure. -/
theorem inner_frame_pressureGradient (hs : 0 < B.scale) (hβ : β ∈ Ioo 0 (Real.pi / 2))
    (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) (h₁ : 2 * M + 3 + 2 ≤ Nβ) (h₂ : 2 * L ≤ Nθ) (k : Fin 3) :
    Real.sin β / Real.cos β ^ 2 * ⟪frame θ φ k,
      _root_.gradient B.firstColumn.cartesianPressure (point (B.scale * Real.tan β) θ φ)⟫ =
      (B.firstColumn.pressureGradientTrig k : TrigPoly2 Nβ Nθ ℝ).eval β θ :=
  B.firstColumn.inner_frame_pressureGradient hs hβ hθ φ h₁ h₂ k

/-! ### The adjoint residual -/

/-- The adjoint residual `L_A^* v - lam v` of a stored odd field at the profile `A`. -/
def adjointResidual (lam : ℝ) (x : ℝ^3) : ℝ^3 :=
  stationaryVelocityAdjoint A.cartesianVelocity B.cartesianVelocity x - lam • B.cartesianVelocity x

/-- Its table: the residual table at `lam - 1/2` with the pressure gradient put back, plus the
terms of first order `(v + x·∇v) - 2 (a·∇)v - (v·∇)a + (∇a)ᵀ v`. -/
def adjointResidualTrig (lam : ℝ) (k : Fin 3) : TrigPoly2 Nβ Nθ ℝ :=
  B.rawResidualTrig A (lam - 1 / 2) k + B.firstColumn.pressureGradientTrig k +
    (-2 : ℝ) • drift B.velocityTrig k -
    (2 : ℝ) • convection B.scale A.velocityTrig B.velocityTrig k -
    convection B.scale B.velocityTrig A.velocityTrig k +
    transposedConvection B.scale A.velocityTrig B.velocityTrig k

/-- **The adjoint residual is the residual at `lam - 1/2` plus terms of first order**, at every
point `x` and with no regularity hypothesis:
`L_A^* v - lam v = (L_A v - (lam - 1/2) v - ∇q) + ∇q + (v + x·∇v) - 2 (a·∇)v - (v·∇)a + (∇a)ᵀ v`,
the drift written as `-2` times `-(v + x·∇v)/2`. It is
`stationaryVelocityAdjoint_eq_linearization_add` in dimension three. -/
theorem adjointResidual_eq (lam : ℝ) (x : ℝ^3) :
    B.adjointResidual A lam x =
      linearizedVelocityResidual A.cartesianVelocity B.cartesianVelocity (lam - 1 / 2) x -
        _root_.gradient B.firstColumn.cartesianPressure x +
        _root_.gradient B.firstColumn.cartesianPressure x +
        (-2 : ℝ) • ((-(1 / 2) : ℝ) •
          (B.cartesianVelocity x + fderiv ℝ B.cartesianVelocity x x)) -
        (2 : ℝ) • PDE.advectiveDerivative A.cartesianVelocity B.cartesianVelocity x -
        PDE.advectiveDerivative B.cartesianVelocity A.cartesianVelocity x +
        ContinuousLinearMap.adjoint (fderiv ℝ A.cartesianVelocity x) (B.cartesianVelocity x) := by
  rw [adjointResidual, stationaryVelocityAdjoint_eq_linearization_add,
    linearizedVelocityResidual]
  push_cast
  module

/-- **The weighted adjoint residual of a stored odd field is the value of its table.** For a
profile `A` and a stored odd field `B` of the same positive scale `s`, every `lam`, at the point
of radius `s tan β`, `β ∈ (0, π/2)`, and polar angle `θ ∈ (0, π)`, the frame component `k` of
`L_A^* v - lam v`, times `sin β / cos² β`, is the value of `adjointResidualTrig`, for all degrees
`Nβ ≥ 2N + 2M + 7` and `Nθ ≥ 2K + 2L + 1`. The field splits by `adjointResidual_eq`, and each of
the six terms is the value of its table. -/
theorem inner_frame_adjointResidual (hs : 0 < B.scale) (hA : A.scale = B.scale)
    (hβ : β ∈ Ioo 0 (Real.pi / 2)) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) (lam : ℝ)
    (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ) (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (k : Fin 3) :
    Real.sin β / Real.cos β ^ 2 *
        ⟪frame θ φ k, B.adjointResidual A lam (point (B.scale * Real.tan β) θ φ)⟫ =
      (B.adjointResidualTrig A lam k : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  have hraw := B.inner_frame_rawResidual A (Nβ := Nβ) (Nθ := Nθ) hs hA hβ hθ φ (lam - 1 / 2)
    h₁ h₂ k
  have hp := B.inner_frame_pressureGradient (Nβ := Nβ) (Nθ := Nθ) hs hβ hθ φ (by omega)
    (by omega) k
  have hd := B.inner_frame_drift (Nβ := Nβ) (Nθ := Nθ) hs hβ hθ φ (by omega) (by omega) k
  have hc₁ := B.inner_frame_stationaryTransport A (Nβ := Nβ) (Nθ := Nθ) hs hA hβ hθ φ h₁ h₂ k
  have hc₂ := B.inner_frame_transportStationary A (Nβ := Nβ) (Nθ := Nθ) hs hA hβ hθ φ
    (by omega) (by omega) k
  have ht := B.inner_frame_stationaryTransposed A (Nβ := Nβ) (Nθ := Nθ) hs hA hβ hθ φ h₁ h₂ k
  rw [B.adjointResidual_eq A lam, inner_add_right, inner_sub_right, inner_sub_right,
    inner_add_right, inner_add_right, real_inner_smul_right _ _ (-2 : ℝ),
    real_inner_smul_right _ _ (2 : ℝ)]
  simp only [adjointResidualTrig, eval_add, eval_sub, eval_smul, Algebra.algebraMap_self,
    RingHom.id_apply]
  linear_combination hraw + hp - 2 * hd - 2 * hc₁ - hc₂ + ht

/-! ### The Stokes residual -/

/-- The Stokes residual `Δv - ∇q - mu v` of a stored odd field with its stored pressure. -/
def stokesResidual (mu : ℝ) (x : ℝ^3) : ℝ^3 :=
  PDE.laplacian B.cartesianVelocity x - _root_.gradient B.firstColumn.cartesianPressure x -
    mu • B.cartesianVelocity x

/-- Its table, through the residual table at any profile `A` of the same scale and the number
`-mu`: the residual table has the Laplacian of the first column with its quotient at the
origin. -/
def stokesResidualTrig (mu : ℝ) (k : Fin 3) : TrigPoly2 Nβ Nθ ℝ :=
  -B.rawResidualTrig A (-mu) k - (2 : ℝ) • B.firstColumn.pressureGradientTrig k +
    drift B.velocityTrig k + convection B.scale A.velocityTrig B.velocityTrig k +
    convection B.scale B.velocityTrig A.velocityTrig k

/-- **The Stokes residual through the residual at any base field**, at every point `x` and with
no regularity hypothesis:
`Δv - ∇q - mu v = -(L_A v + mu v - ∇q) - 2 ∇q - (v + x·∇v)/2 + (a·∇)v + (v·∇)a`. The two
transports cancel against those of `L_A v`, so the base field `a` is arbitrary. -/
theorem stokesResidual_eq (mu : ℝ) (x : ℝ^3) :
    B.stokesResidual mu x =
      -(linearizedVelocityResidual A.cartesianVelocity B.cartesianVelocity (-mu) x -
          _root_.gradient B.firstColumn.cartesianPressure x) -
        (2 : ℝ) • _root_.gradient B.firstColumn.cartesianPressure x +
        (-(1 / 2) : ℝ) • (B.cartesianVelocity x + fderiv ℝ B.cartesianVelocity x x) +
        PDE.advectiveDerivative A.cartesianVelocity B.cartesianVelocity x +
        PDE.advectiveDerivative B.cartesianVelocity A.cartesianVelocity x := by
  rw [stokesResidual, linearizedVelocityResidual, stationaryVelocityLinearization]
  module

/-- **The weighted Stokes residual of a stored odd field is the value of its table.** For a
stored odd field `B` and any profile `A` of the same positive scale `s`, every `mu`, at the
point of radius `s tan β`, `β ∈ (0, π/2)`, and polar angle `θ ∈ (0, π)`, the frame component `k`
of `Δv - ∇q - mu v`, times `sin β / cos² β`, is the value of `stokesResidualTrig`, for all
degrees `Nβ ≥ 2N + 2M + 7` and `Nθ ≥ 2K + 2L + 1`. The field splits by `stokesResidual_eq`, and
each of the five terms is the value of its table. -/
theorem inner_frame_stokesResidual (hs : 0 < B.scale) (hA : A.scale = B.scale)
    (hβ : β ∈ Ioo 0 (Real.pi / 2)) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) (mu : ℝ)
    (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ) (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (k : Fin 3) :
    Real.sin β / Real.cos β ^ 2 *
        ⟪frame θ φ k, B.stokesResidual mu (point (B.scale * Real.tan β) θ φ)⟫ =
      (B.stokesResidualTrig A mu k : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  have hraw := B.inner_frame_rawResidual A (Nβ := Nβ) (Nθ := Nθ) hs hA hβ hθ φ (-mu) h₁ h₂ k
  have hp := B.inner_frame_pressureGradient (Nβ := Nβ) (Nθ := Nθ) hs hβ hθ φ (by omega)
    (by omega) k
  have hd := B.inner_frame_drift (Nβ := Nβ) (Nθ := Nθ) hs hβ hθ φ (by omega) (by omega) k
  have hc₁ := B.inner_frame_stationaryTransport A (Nβ := Nβ) (Nθ := Nθ) hs hA hβ hθ φ h₁ h₂ k
  have hc₂ := B.inner_frame_transportStationary A (Nβ := Nβ) (Nθ := Nθ) hs hA hβ hθ φ
    (by omega) (by omega) k
  rw [B.stokesResidual_eq A mu, inner_add_right, inner_add_right, inner_add_right,
    inner_sub_right, inner_neg_right, real_inner_smul_right _ _ (2 : ℝ)]
  simp only [stokesResidualTrig, eval_add, eval_sub, eval_neg, eval_smul,
    Algebra.algebraMap_self, RingHom.id_apply]
  linear_combination -hraw - 2 * hp + hd + hc₁ + hc₂

/-! ### The Laplacian -/

/-- The table of the Laplacian of a stored odd field, through the residual table at any profile
`A` of the same scale and the number `0`. -/
def laplacianTrig (k : Fin 3) : TrigPoly2 Nβ Nθ ℝ :=
  -B.rawResidualTrig A 0 k - B.firstColumn.pressureGradientTrig k + drift B.velocityTrig k +
    convection B.scale A.velocityTrig B.velocityTrig k +
    convection B.scale B.velocityTrig A.velocityTrig k

/-- **The Laplacian of a stored odd field is its Stokes residual at `mu = 0` plus the gradient
of the stored pressure**, at every point `x` and with no regularity hypothesis:
`Δv = (Δv - ∇q - 0 v) + ∇q`. -/
theorem laplacian_cartesianVelocity_eq_stokesResidual_add (x : ℝ^3) :
    PDE.laplacian B.cartesianVelocity x =
      B.stokesResidual 0 x + _root_.gradient B.firstColumn.cartesianPressure x := by
  rw [stokesResidual]
  module

/-- **The table of the Laplacian is the table of the Stokes residual at `mu = 0` plus the table
of the pressure gradient**, for every profile `A`, all degrees and every component. The two
sides differ by `-p` against `-2 p + p` in the table `p` of the pressure gradient, coefficient
by coefficient. -/
theorem laplacianTrig_eq_stokesResidualTrig_add (k : Fin 3) :
    (B.laplacianTrig A k : TrigPoly2 Nβ Nθ ℝ) =
      (B.stokesResidualTrig A 0 k + B.firstColumn.pressureGradientTrig k :
        TrigPoly2 Nβ Nθ ℝ) := by
  ext i j m l
  simp only [laplacianTrig, stokesResidualTrig, neg_zero, coeff_add, coeff_sub, coeff_neg,
    coeff_smul]
  ring

/-- **The weighted Laplacian of a stored odd field is the value of its table.** For a stored odd
field `B` and any profile `A` of the same positive scale `s`, at the point of radius `s tan β`,
`β ∈ (0, π/2)`, and polar angle `θ ∈ (0, π)`, the frame component `k` of `Δv`, times
`sin β / cos² β`, is the value of `laplacianTrig`, for all degrees `Nβ ≥ 2N + 2M + 7` and
`Nθ ≥ 2K + 2L + 1`. The field is the Stokes residual at `mu = 0` plus the pressure gradient
(`laplacian_cartesianVelocity_eq_stokesResidual_add`), the table is the sum of their tables
(`laplacianTrig_eq_stokesResidualTrig_add`), and each of the two is the value of its table
(`inner_frame_stokesResidual`, `inner_frame_pressureGradient`). -/
theorem inner_frame_laplacian (hs : 0 < B.scale) (hA : A.scale = B.scale)
    (hβ : β ∈ Ioo 0 (Real.pi / 2)) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ)
    (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ) (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (k : Fin 3) :
    Real.sin β / Real.cos β ^ 2 *
        ⟪frame θ φ k, PDE.laplacian B.cartesianVelocity (point (B.scale * Real.tan β) θ φ)⟫ =
      (B.laplacianTrig A k : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  have hS := B.inner_frame_stokesResidual A (Nβ := Nβ) (Nθ := Nθ) hs hA hβ hθ φ 0 h₁ h₂ k
  have hp := B.inner_frame_pressureGradient (Nβ := Nβ) (Nθ := Nθ) hs hβ hθ φ (by omega)
    (by omega) k
  rw [B.laplacian_cartesianVelocity_eq_stokesResidual_add, inner_add_right,
    B.laplacianTrig_eq_stokesResidualTrig_add A k, eval_add]
  linear_combination hS + hp

end FrameComponents

section TableFields

open MeasureTheory PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems
  PDE.CoordinateSystems.Spherical
open NavierStokes.SpectralProfile.CompactifiedTrig (drift convection transposedConvection
  drift_parityAtθ convection_parityAtθ_zero convection_parityAtθ_pi_div_two_of_even_of_odd
  convection_parityAtθ_pi_div_two_of_odd_of_even transposedConvection_parityAtθ_zero
  transposedConvection_parityAtθ_pi_div_two)
open NavierStokes.Nonuniqueness.FiniteRank (velocityParityθ₀ velocityParityθπ)

variable {M L N K Nβ Nθ : ℕ} (B : CandidateCoefficients M L)
  (A : SpectralProfile.CandidateCoefficients N K)

/-! ### Parities in `θ` -/

/-- **The tables of the terms of first order have the velocity parities about `θ = 0`**: the
tables of the drift of a stored odd field, of its two transports with a profile and of the
transposed term are even in the radial component and odd in the polar and azimuthal components.
The tables of the field and of the profile have these parities; the four statements are the
general ones for tables with these parities. -/
theorem firstOrderTrig_parityAtθ_zero (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ)
    (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (k : Fin 3) :
    ParityAtθ 0 (velocityParityθ₀ k) (drift B.velocityTrig k : TrigPoly2 Nβ Nθ ℝ) ∧
      ParityAtθ 0 (velocityParityθ₀ k)
        (convection B.scale A.velocityTrig B.velocityTrig k : TrigPoly2 Nβ Nθ ℝ) ∧
      ParityAtθ 0 (velocityParityθ₀ k)
        (convection B.scale B.velocityTrig A.velocityTrig k : TrigPoly2 Nβ Nθ ℝ) ∧
      ParityAtθ 0 (velocityParityθ₀ k)
        (transposedConvection B.scale A.velocityTrig B.velocityTrig k :
          TrigPoly2 Nβ Nθ ℝ) :=
  ⟨drift_parityAtθ (by omega) (by omega) (B.velocityTrig_parityAtθ_zero k),
    convection_parityAtθ_zero h₁ h₂ A.velocityTrig_parityAtθ_zero
      B.velocityTrig_parityAtθ_zero k,
    convection_parityAtθ_zero (by omega) (by omega) B.velocityTrig_parityAtθ_zero
      A.velocityTrig_parityAtθ_zero k,
    transposedConvection_parityAtθ_zero h₁ h₂ A.velocityTrig_parityAtθ_zero
      B.velocityTrig_parityAtθ_zero k⟩

/-- **The tables of the terms of first order have the velocity parities about `θ = π/2`**: the
tables of the drift of a stored odd field, of its two transports with a profile and of the
transposed term are even in the polar component and odd in the radial and azimuthal components.
The tables of the field have these parities; those of the profile are even in the radial and
swirl components and odd in the polar component. The four statements are the general ones for
tables with these parities. -/
theorem firstOrderTrig_parityAtθ_pi_div_two (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ)
    (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (k : Fin 3) :
    ParityAtθ (Real.pi / 2) (velocityParityθπ k)
        (drift B.velocityTrig k : TrigPoly2 Nβ Nθ ℝ) ∧
      ParityAtθ (Real.pi / 2) (velocityParityθπ k)
        (convection B.scale A.velocityTrig B.velocityTrig k : TrigPoly2 Nβ Nθ ℝ) ∧
      ParityAtθ (Real.pi / 2) (velocityParityθπ k)
        (convection B.scale B.velocityTrig A.velocityTrig k : TrigPoly2 Nβ Nθ ℝ) ∧
      ParityAtθ (Real.pi / 2) (velocityParityθπ k)
        (transposedConvection B.scale A.velocityTrig B.velocityTrig k :
          TrigPoly2 Nβ Nθ ℝ) :=
  ⟨drift_parityAtθ (by omega) (by omega) (B.velocityTrig_parityAtθ_pi_div_two k),
    convection_parityAtθ_pi_div_two_of_even_of_odd A.velocityTrig_swirl_coeff_cos_θ
      B.velocityTrig_swirl_coeff_cos_θ h₁ h₂ A.velocityTrig_parityAtθ_pi_div_two
      B.velocityTrig_parityAtθ_pi_div_two k,
    convection_parityAtθ_pi_div_two_of_odd_of_even B.velocityTrig_swirl_coeff_cos_θ
      A.velocityTrig_swirl_coeff_cos_θ (by omega) (by omega)
      B.velocityTrig_parityAtθ_pi_div_two A.velocityTrig_parityAtθ_pi_div_two k,
    transposedConvection_parityAtθ_pi_div_two A.velocityTrig_swirl_coeff_cos_θ
      B.velocityTrig_swirl_coeff_cos_θ h₁ h₂ A.velocityTrig_parityAtθ_pi_div_two
      B.velocityTrig_parityAtθ_pi_div_two k⟩

/-- **The table of the adjoint residual has the velocity parities about `θ = 0`**: all six
summands have them. -/
theorem adjointResidualTrig_parityAtθ_zero (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ)
    (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (lam : ℝ) (k : Fin 3) :
    ParityAtθ 0 (velocityParityθ₀ k) (B.adjointResidualTrig A lam k : TrigPoly2 Nβ Nθ ℝ) := by
  obtain ⟨hd, hc₁, hc₂, ht⟩ := B.firstOrderTrig_parityAtθ_zero A (Nβ := Nβ) (Nθ := Nθ) h₁ h₂ k
  have hp := (B.firstColumn.pressureGradientTrig_parity (Nβ := Nβ) (Nθ := Nθ) h₂ (by omega)
    k).2.2.1
  unfold adjointResidualTrig
  exact (((((B.rawResidualTrig_parityAtθ_zero A h₁ h₂ (lam - 1 / 2) k).add hp).add
    (hd.smul (-2 : ℝ))).sub (hc₁.smul (2 : ℝ))).sub hc₂).add ht

/-- **The table of the adjoint residual has the velocity parities about `θ = π/2`**: all six
summands have them. -/
theorem adjointResidualTrig_parityAtθ_pi_div_two (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ)
    (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (lam : ℝ) (k : Fin 3) :
    ParityAtθ (Real.pi / 2) (velocityParityθπ k)
      (B.adjointResidualTrig A lam k : TrigPoly2 Nβ Nθ ℝ) := by
  obtain ⟨hd, hc₁, hc₂, ht⟩ :=
    B.firstOrderTrig_parityAtθ_pi_div_two A (Nβ := Nβ) (Nθ := Nθ) h₁ h₂ k
  have hp := (B.firstColumn.pressureGradientTrig_parity (Nβ := Nβ) (Nθ := Nθ) h₂ (by omega)
    k).2.2.2
  unfold adjointResidualTrig
  exact (((((B.rawResidualTrig_parityAtθ_pi_div_two A h₁ h₂ (lam - 1 / 2) k).add hp).add
    (hd.smul (-2 : ℝ))).sub (hc₁.smul (2 : ℝ))).sub hc₂).add ht

/-- **The table of the Stokes residual has the velocity parities about `θ = 0`**: all five
summands have them. -/
theorem stokesResidualTrig_parityAtθ_zero (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ)
    (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (mu : ℝ) (k : Fin 3) :
    ParityAtθ 0 (velocityParityθ₀ k) (B.stokesResidualTrig A mu k : TrigPoly2 Nβ Nθ ℝ) := by
  obtain ⟨hd, hc₁, hc₂, -⟩ := B.firstOrderTrig_parityAtθ_zero A (Nβ := Nβ) (Nθ := Nθ) h₁ h₂ k
  have hp := (B.firstColumn.pressureGradientTrig_parity (Nβ := Nβ) (Nθ := Nθ) h₂ (by omega)
    k).2.2.1
  unfold stokesResidualTrig
  exact (((((B.rawResidualTrig_parityAtθ_zero A h₁ h₂ (-mu) k).neg).sub
    (hp.smul (2 : ℝ))).add hd).add hc₁).add hc₂

/-- **The table of the Stokes residual has the velocity parities about `θ = π/2`**: all five
summands have them. -/
theorem stokesResidualTrig_parityAtθ_pi_div_two (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ)
    (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (mu : ℝ) (k : Fin 3) :
    ParityAtθ (Real.pi / 2) (velocityParityθπ k)
      (B.stokesResidualTrig A mu k : TrigPoly2 Nβ Nθ ℝ) := by
  obtain ⟨hd, hc₁, hc₂, -⟩ :=
    B.firstOrderTrig_parityAtθ_pi_div_two A (Nβ := Nβ) (Nθ := Nθ) h₁ h₂ k
  have hp := (B.firstColumn.pressureGradientTrig_parity (Nβ := Nβ) (Nθ := Nθ) h₂ (by omega)
    k).2.2.2
  unfold stokesResidualTrig
  exact (((((B.rawResidualTrig_parityAtθ_pi_div_two A h₁ h₂ (-mu) k).neg).sub
    (hp.smul (2 : ℝ))).add hd).add hc₁).add hc₂

/-- **The table of the Laplacian has the velocity parities about `θ = 0`**: it is the table of
the Stokes residual at `mu = 0` plus the table of the pressure gradient
(`laplacianTrig_eq_stokesResidualTrig_add`), and both have them. -/
theorem laplacianTrig_parityAtθ_zero (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ)
    (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (k : Fin 3) :
    ParityAtθ 0 (velocityParityθ₀ k) (B.laplacianTrig A k : TrigPoly2 Nβ Nθ ℝ) := by
  have hp := (B.firstColumn.pressureGradientTrig_parity (Nβ := Nβ) (Nθ := Nθ) h₂ (by omega)
    k).2.2.1
  rw [B.laplacianTrig_eq_stokesResidualTrig_add A k]
  exact (B.stokesResidualTrig_parityAtθ_zero A h₁ h₂ 0 k).add hp

/-- **The table of the Laplacian has the velocity parities about `θ = π/2`**: it is the table
of the Stokes residual at `mu = 0` plus the table of the pressure gradient
(`laplacianTrig_eq_stokesResidualTrig_add`), and both have them. -/
theorem laplacianTrig_parityAtθ_pi_div_two (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ)
    (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (k : Fin 3) :
    ParityAtθ (Real.pi / 2) (velocityParityθπ k)
      (B.laplacianTrig A k : TrigPoly2 Nβ Nθ ℝ) := by
  have hp := (B.firstColumn.pressureGradientTrig_parity (Nβ := Nβ) (Nθ := Nθ) h₂ (by omega)
    k).2.2.2
  rw [B.laplacianTrig_eq_stokesResidualTrig_add A k]
  exact (B.stokesResidualTrig_parityAtθ_pi_div_two A h₁ h₂ 0 k).add hp

/-! ### Square integrability -/

/-- The adjoint residual of a stored odd field at a profile, both with positive scales, is
square integrable: the field is a decaying field of level 8 and the profile is bounded with its
derivative (`DecayingFieldBounds.memLp_two_stationaryVelocityAdjoint`). -/
theorem memLp_adjointResidual (hs : 0 < B.scale) (hA : 0 < A.scale) (lam : ℝ) :
    MemLp (B.adjointResidual A lam) 2 volume :=
  ((B.decayingFieldBounds hs).memLp_two_stationaryVelocityAdjoint (A.baseFieldBounds hA)).sub
    ((B.decayingFieldBounds hs).memLp_two.const_smul lam)

/-- The Stokes residual of a stored odd field of positive scale is square integrable: the
Laplacian by the second derivatives of a decaying field, the pressure gradient by the pressure
of level 8's odd layout. -/
theorem memLp_stokesResidual (hs : 0 < B.scale) (mu : ℝ) :
    MemLp (B.stokesResidual mu) 2 volume := by
  have hp := B.firstColumn.memLp_two_gradient_cartesianPressure hs
  simp only [SobolevSpace.domainMeasure, Measure.restrict_univ] at hp
  have hv := B.decayingFieldBounds hs
  exact (hv.memLp_two_laplacian.sub hp).sub (hv.memLp_two.const_smul mu)

/-- The Laplacian of a stored odd field of positive scale is square integrable: the field is a
decaying field of level 8 (`DecayingFieldBounds.memLp_two_laplacian`). -/
theorem memLp_laplacian_cartesianVelocity (hs : 0 < B.scale) :
    MemLp (PDE.laplacian B.cartesianVelocity) 2 volume :=
  (B.decayingFieldBounds hs).memLp_two_laplacian

/-! ### The three fields are known through tables -/

/-- **The adjoint residual of a stored odd field at a profile is known through its tables.** For
a profile `A` and a stored odd field `B` of the same positive scale, every number `lam` and all
degrees `Nβ ≥ 2N + 2M + 7`, `Nθ ≥ 2K + 2L + 1`, the field `L_A^* v - lam v` is square
integrable, its weighted frame components off the axis are the values of `adjointResidualTrig`,
and the tables have the parities of a velocity in `θ`. -/
theorem isTableField_adjointResidual (hs : 0 < B.scale) (hA : A.scale = B.scale) (lam : ℝ)
    (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ) (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) :
    IsTableField B.scale velocityParityθ₀ velocityParityθπ (B.adjointResidual A lam)
      (fun k ↦ (B.adjointResidualTrig A lam k : TrigPoly2 Nβ Nθ ℝ)) where
  memLp := B.memLp_adjointResidual A hs (hA ▸ hs) lam
  frame_eq _ hβ _ hθ φ k := B.inner_frame_adjointResidual A hs hA hβ hθ φ lam h₁ h₂ k
  parityθ₀ := B.adjointResidualTrig_parityAtθ_zero A h₁ h₂ lam
  parityθπ := B.adjointResidualTrig_parityAtθ_pi_div_two A h₁ h₂ lam

/-- **The Stokes residual of a stored odd field is known through its tables.** For a stored odd
field `B`, any profile `A` of the same positive scale, every number `mu` and all degrees
`Nβ ≥ 2N + 2M + 7`, `Nθ ≥ 2K + 2L + 1`, the field `Δv - ∇q - mu v` is square integrable, its
weighted frame components off the axis are the values of `stokesResidualTrig`, and the tables
have the parities of a velocity in `θ`. -/
theorem isTableField_stokesResidual (hs : 0 < B.scale) (hA : A.scale = B.scale) (mu : ℝ)
    (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ) (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) :
    IsTableField B.scale velocityParityθ₀ velocityParityθπ (B.stokesResidual mu)
      (fun k ↦ (B.stokesResidualTrig A mu k : TrigPoly2 Nβ Nθ ℝ)) where
  memLp := B.memLp_stokesResidual hs mu
  frame_eq _ hβ _ hθ φ k := B.inner_frame_stokesResidual A hs hA hβ hθ φ mu h₁ h₂ k
  parityθ₀ := B.stokesResidualTrig_parityAtθ_zero A h₁ h₂ mu
  parityθπ := B.stokesResidualTrig_parityAtθ_pi_div_two A h₁ h₂ mu

/-- **The Laplacian of a stored odd field is known through its tables.** For a stored odd field
`B`, any profile `A` of the same positive scale and all degrees `Nβ ≥ 2N + 2M + 7`,
`Nθ ≥ 2K + 2L + 1`, the field `Δv` is square integrable, its weighted frame components off the
axis are the values of `laplacianTrig`, and the tables have the parities of a velocity in
`θ`. -/
theorem isTableField_laplacian (hs : 0 < B.scale) (hA : A.scale = B.scale)
    (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ) (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) :
    IsTableField B.scale velocityParityθ₀ velocityParityθπ (PDE.laplacian B.cartesianVelocity)
      (fun k ↦ (B.laplacianTrig A k : TrigPoly2 Nβ Nθ ℝ)) where
  memLp := B.memLp_laplacian_cartesianVelocity hs
  frame_eq _ hβ _ hθ φ k := B.inner_frame_laplacian A hs hA hβ hθ φ h₁ h₂ k
  parityθ₀ := B.laplacianTrig_parityAtθ_zero A h₁ h₂
  parityθπ := B.laplacianTrig_parityAtθ_pi_div_two A h₁ h₂

/-! ### Level 8's parities of the table `forcing` from the parities of `convection` -/

/-- Level 8's `forcing_parityAtθ_zero` (`Exact/Transport/Tables.lean`), the parities about
`θ = 0` of the table `forcing s A U = convection s A U + convection s U A`, is the sum of two
cases of `convection_parityAtθ_zero` (`TransportParity.lean`). -/
example : type_of% @CompactifiedTrig.forcing_parityAtθ_zero := fun h₁ h₂ hA hU k ↦
  (convection_parityAtθ_zero h₁ h₂ hA hU k).add
    (convection_parityAtθ_zero (by omega) (by omega) hU hA k)

/-- Level 8's `forcing_parityAtθ_pi_div_two` (`Exact/Transport/Tables.lean`), the parities
about `θ = π/2` of the table `forcing s A U` for tables `A` of a velocity even in `z` and
tables `U` of a velocity odd in `z`, is the sum of
`convection_parityAtθ_pi_div_two_of_even_of_odd` and
`convection_parityAtθ_pi_div_two_of_odd_of_even` (`TransportParity.lean`). -/
example : type_of% @CompactifiedTrig.forcing_parityAtθ_pi_div_two :=
  fun hA2 hU2 h₁ h₂ hA hU k ↦
    (convection_parityAtθ_pi_div_two_of_even_of_odd hA2 hU2 h₁ h₂ hA hU k).add
      (convection_parityAtθ_pi_div_two_of_odd_of_even hU2 hA2 (by omega) (by omega) hU hA k)

end TableFields

end NavierStokes.SpectralProfile.Eigenpair.CandidateCoefficients
