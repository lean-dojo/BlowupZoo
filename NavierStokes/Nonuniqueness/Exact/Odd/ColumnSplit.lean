/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Odd.SineTables
public import NavierStokes.Nonuniqueness.Exact.Candidates.EigenpairRegularity
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.Trig
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.Scaling
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.OriginRegularity
public import Upstream.PDEAtlas.Fluid.NavierStokes.Stationary.LinearizationAdd

/-!
# A stored odd field is its first column plus a field of sines

## Motivation

The exact rules of level 8 for fields odd in `z` are stated for `FiniteRank.OddCoefficients`,
whose radial families are cosines. The authors' file has the first spherical column in cosines
and the rest in sines. How does a stored field, an `Eigenpair.CandidateCoefficients`, split into
a part that level 8 covers and a part that the profile layout covers?

## The idea

By columns. The first column alone, with the polar overwrite, is an `OddCoefficients` with all
other entries zero (`firstColumn`): both layouts use `cos((2m+1)β)` there and the two overwrites
agree (`FiniteRank.oddPolarCoefficients_first`). What is left, `laterVelocity`, has at every
point off the symmetry axis the frame components `cos β` times the tables `laterVelocityTrig`,
so near such a point it is `CompactifiedTrig.field` of these tables. Both parts are smooth away
from the origin, and the linearized operator is additive at a point where both fields are `C²`.
So the linearized residual of the stored field is the sum of the residuals of the two parts.

## Main results

* `CandidateCoefficients.firstColumn`, `laterVelocity`, `cartesianVelocity_eq_add` (all stored
  odd fields): the split.
* `CandidateCoefficients.laterVelocity_eventuallyEq` (all stored odd fields, all points off the
  axis): `laterVelocity` is the field of the tables `laterVelocityTrig` near the point.
* `CandidateCoefficients.linearizedVelocityResidual_eq_add` (all stored odd fields, all base
  fields, all `λ`, all points but the origin): the residual is the sum of the two residuals.

## Relations

The additivity and the locality of the linearized operator are
`NavierStokes.stationaryVelocityLinearization_add` and
`stationaryVelocityLinearization_congr_nhds` (staged in
`Upstream/PDEAtlas/Fluid/NavierStokes/Stationary/LinearizationAdd.lean`); the homogeneity is
level 8's `stationaryVelocityLinearization_const_smul`. `Exact/Odd/ResidualTable.lean` applies
level 8's `residualTrig` to `firstColumn` and `Exact.Numerics.eigenResidualTable` to
`laterVelocityTrig`.

## What stays open

The split is not unique: any field of the first column with other pressure entries would do.
`firstColumn` carries the stored pressure array, so that its residual with the pressure
multiplier `-1` is the first column's part of the eigenpair residual.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

/-- The polar overwrite of the zero column is zero. It is `oddPolarCoefficients_smul` at the
factor `0`. -/
theorem oddPolarCoefficients_zero {N L : ℕ} (l : Fin L) :
    oddPolarCoefficients (0 : Fin N → ℝ) l = 0 := by
  simpa using oddPolarCoefficients_smul (0 : ℝ) (0 : Fin N → ℝ) l

end NavierStokes.Nonuniqueness.FiniteRank

namespace NavierStokes.SpectralProfile.Eigenpair.CandidateCoefficients

open PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open NavierStokes.SpectralProfile.CompactifiedTrig (profile field)
open NavierStokes.Nonuniqueness.FiniteRank (OddCoefficients oddRadialEvaluation
  oddRadialEvaluation_zero_column oddPolarCoefficients oddPolarCoefficients_first
  oddPolarCoefficients_zero)
open scoped Topology

variable {M L : ℕ} (B : CandidateCoefficients M L)

/-- The first spherical column of a stored odd field as a field of level 8: the radial array
with every later column set to zero, no swirl, and the stored pressure array. -/
def firstColumn : OddCoefficients M L where
  scale := B.scale
  radial m l := if l.val = 0 then B.radial m l else 0
  swirl _ _ := 0
  pressure := B.pressure

/-- The first column has the scale of the field. -/
@[simp] theorem firstColumn_scale : B.firstColumn.scale = B.scale := rfl

/-- **The radial component splits by columns**: the radial component of the first column plus
the value of the table of the later columns. On the first column the two layouts evaluate the
same cosines (`oddRadialEvaluation_zero_column`); on a later column the first part is zero. -/
theorem radialComponent_eq_add (β θ : ℝ) :
    B.radialComponent β θ =
      B.firstColumn.radialComponent β θ + (B.laterVelocityTrig 0).eval β θ := by
  rw [B.eval_laterVelocityTrig_zero, radialComponent, OddCoefficients.radialComponent,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hl : l.val = 0
  · have hcol : (fun m ↦ B.firstColumn.radial m l) = fun m ↦ B.radial m l := by
      funext m
      simp [firstColumn, hl]
    rw [hcol, ite_eq_left hl, add_zero, hl, oddRadialEvaluation_zero_column]
  · have hcol : (fun m ↦ B.firstColumn.radial m l) = 0 := by
      funext m
      simp [firstColumn, hl]
    rw [hcol, ite_eq_right hl, _root_.map_zero, zero_mul, zero_add]

/-- **The polar component splits by columns.** On the first column the overwrite of level 8 is
the overwrite of the stored layout (`oddPolarCoefficients_first`); on a later column the
overwrite of the zero column is zero. -/
theorem polarComponent_eq_add (β θ : ℝ) :
    B.polarComponent β θ =
      B.firstColumn.polarComponent β θ + (B.laterVelocityTrig 1).eval β θ := by
  rw [B.eval_laterVelocityTrig_one, polarComponent, OddCoefficients.polarComponent,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hl : l.val = 0
  · have hr : (fun k ↦ B.firstColumn.radial k l) = fun k ↦ B.radial k l := by
      funext k
      simp [firstColumn, hl]
    have hcol : (fun m ↦ B.firstColumn.polar m l) = fun m ↦ B.overwrittenPolar m l := by
      funext m
      rw [OddCoefficients.polar, hr, oddPolarCoefficients_first _ l hl, overwrittenPolar]
    rw [hcol, ite_eq_left hl, add_zero, hl, oddRadialEvaluation_zero_column]
  · have hr : (fun k ↦ B.firstColumn.radial k l) = 0 := by
      funext k
      simp [firstColumn, hl]
    have hcol : (fun m ↦ B.firstColumn.polar m l) = 0 := by
      funext m
      rw [OddCoefficients.polar, hr, oddPolarCoefficients_zero]
    rw [hcol, ite_eq_right hl, _root_.map_zero, zero_mul, zero_add]

/-- **The swirl is in the second part**: the first column has no swirl. -/
theorem swirlComponent_eq_add (β θ : ℝ) :
    B.swirlComponent β θ =
      B.firstColumn.swirlComponent β θ + (B.laterVelocityTrig 2).eval β θ := by
  rw [B.eval_laterVelocityTrig_two]
  simp [OddCoefficients.swirlComponent, firstColumn]

/-- The spherical components of the stored field are those of its first column plus `cos β`
times the tables of the later columns. -/
theorem sphericalVelocity_eq_add (r θ : ℝ) (k : Fin 3) :
    B.sphericalVelocity r θ k = B.firstColumn.sphericalVelocity r θ k +
      compactifiedProfile B.scale (profile B.laterVelocityTrig) r θ k := by
  have h0 := B.radialComponent_eq_add (Real.arctan (r / B.scale)) θ
  have h1 := B.polarComponent_eq_add (Real.arctan (r / B.scale)) θ
  have h2 := B.swirlComponent_eq_add (Real.arctan (r / B.scale)) θ
  fin_cases k <;>
    simp [sphericalVelocity, OddCoefficients.sphericalVelocity, compactifiedProfile, profile,
      h0, h1, h2, mul_add]

/-- The stored field without its first column: the columns `l ≥ 1` of the radial and polar
velocity, and the swirl. -/
def laterVelocity (x : ℝ^3) : ℝ^3 := B.cartesianVelocity x - B.firstColumn.cartesianVelocity x

/-- **The split.** A stored odd field is the field of level 8 of its first column plus
`laterVelocity`, at every point. -/
theorem cartesianVelocity_eq_add :
    B.cartesianVelocity = fun x ↦ B.firstColumn.cartesianVelocity x + B.laterVelocity x := by
  funext x
  rw [laterVelocity]
  abel

/-- At a point of positive radius `laterVelocity` has the frame components `cos β` times the
tables of the later columns. Both fields are frame vectors of their spherical components there,
and the components split by `sphericalVelocity_eq_add`. -/
theorem laterVelocity_point {r : ℝ} (hr : 0 < r) (θ φ : ℝ) :
    B.laterVelocity (point r θ φ) =
      frameVector θ φ (compactifiedProfile B.scale (profile B.laterVelocityTrig) r θ) := by
  have hB : B.cartesianVelocity (point r θ φ) = frameVector θ φ (B.sphericalVelocity r θ) := by
    rw [B.cartesianVelocity_point hr, frameVector_apply]
  have h0 : B.firstColumn.cartesianVelocity (point r θ φ) =
      frameVector θ φ (B.firstColumn.sphericalVelocity r θ) := by
    rw [B.firstColumn.cartesianVelocity_point hr, frameVector_apply]
  rw [laterVelocity, hB, h0, ← _root_.map_sub]
  congr 1
  funext k
  rw [Pi.sub_apply, B.sphericalVelocity_eq_add r θ k, add_sub_cancel_left]

/-- Off the symmetry axis `laterVelocity` agrees, near the point, with the axisymmetric field of
the tables of the later columns. So the two have the same derivatives and Laplacian there. -/
theorem laterVelocity_eventuallyEq {x : ℝ^3} (hx : x ∉ symmetryAxis) :
    B.laterVelocity =ᶠ[𝓝 x] field B.scale B.laterVelocityTrig :=
  eventuallyEq_axisymmetricField (fun _ θ φ hr _ ↦ B.laterVelocity_point hr θ φ) hx

/-- `laterVelocity` is `C²` at every point other than the origin, as a difference of two fields
that are smooth there. -/
theorem contDiffAt_laterVelocity {x : ℝ^3} (hx : x ≠ 0) : ContDiffAt ℝ 2 B.laterVelocity x :=
  ((B.contDiffAt_cartesianVelocity hx).sub
    (B.firstColumn.contDiffAt_cartesianVelocity hx)).of_le (by simp)

/-- **The linearized residual splits by columns.** For every base field `U`, every `λ` and
every point `x ≠ 0`, the residual `L_U v - λ v` of the stored field is the residual of its first
column plus the residual of `laterVelocity`. The operator is additive at `x` because both parts
are `C²` there (`stationaryVelocityLinearization_add`). -/
theorem linearizedVelocityResidual_eq_add (U : ℝ^3 → ℝ^3) (lam : ℝ) {x : ℝ^3} (hx : x ≠ 0) :
    linearizedVelocityResidual U B.cartesianVelocity lam x =
      linearizedVelocityResidual U B.firstColumn.cartesianVelocity lam x +
        linearizedVelocityResidual U B.laterVelocity lam x := by
  have h0 : ContDiffAt ℝ 2 B.firstColumn.cartesianVelocity x :=
    (B.firstColumn.contDiffAt_cartesianVelocity hx).of_le (by simp)
  have h := stationaryVelocityLinearization_add U h0 (B.contDiffAt_laterVelocity hx)
  rw [← B.cartesianVelocity_eq_add] at h
  have hv : B.cartesianVelocity x = B.firstColumn.cartesianVelocity x + B.laterVelocity x :=
    congrFun B.cartesianVelocity_eq_add x
  rw [linearizedVelocityResidual, linearizedVelocityResidual, linearizedVelocityResidual, h, hv]
  module

end NavierStokes.SpectralProfile.Eigenpair.CandidateCoefficients
