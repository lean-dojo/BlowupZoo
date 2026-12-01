/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.InstanceStatements
public import NavierStokes.Unforced.CertCell.StatementDefs
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core

/-!
# Definitions for fields given by shape data: spline derivatives, rotations, given key data

These are the small definitions that the statements about fields given by shape data use: the
derivatives of a spline in `t` and in `x`, the action of rotations and of the flip on `ℂ³`, and the
keys of a given harmonic. `Breakdown.CertCell.GivenShape.IsGivenKeyData` lists the thirteen
conditions on amplitudes given for one key per orbit under negation and flip.
`Breakdown.CertCell.GivenShape.closureDataValid` in
`NavierStokes.Unforced.CertCell.ShapeClosureData` turns such data into valid time field data, and
twenty modules in all use the definitions.

## Motivation

The given field of a cell system and its actuators are defined from finitely many splines
in chart coordinates. This module adds the small definitions that the statements about
such fields use, and the conditions on data that are given for one key per orbit. It
serves the cell layer (question `unforced`).

## The idea

A field defined from shape data is the real part of a sum of key vectors. A key has a
label, which fixes the time frequency and the angular index, and a phase index. Its
amplitude consists of four splines in the chart coordinates `t = |y|/(|y| + L)` and
`x = y₂/|y|`: `radial` and `polar` for a nonzero angular index, `stream` and `swirl` for
angular index zero. The derivative of a spline in `t` or in `x` is again a spline on the
same mesh. Rotations about the axis and the flip act on complex vectors of three
components by `rotateVec` and `flipVec`. `IsGivenKeyData S given` lists what is asked of
amplitudes given on a set `S` with one key per orbit under negation and flip: the join
classes of the splines, lower bounds for the orders of the weights, vanishing of the
stream and swirl splines at the chart origin, oddness of the stream and swirl splines in
`x`, and the symmetry conditions for keys that a move fixes.

## Main results

Apart from the basic lemmas of its last section, the module has definitions only.

* **definition** `Breakdown.CertCell.GivenShape.tDerivSpline`,
  `Breakdown.CertCell.GivenShape.xDerivSpline`: the spline on the same mesh whose pieces are
  the first derivatives in `t`, respectively in `x`, of the pieces.
* **definition** `Breakdown.CertCell.GivenShape.logRadialPhase`:
  `logRadialPhase rate hbase s = (rate/2) log(1 + s/hbase²)`.
* **definition** `Breakdown.CertCell.GivenShape.keysOfHarmonic`: the keys of the data `D`
  whose label has the harmonic `ξ` for the azimuthal order `m`.
* **definition** `Breakdown.CertCell.GivenShape.rotateVec`,
  `Breakdown.CertCell.GivenShape.flipVec`: the rotation by `φ` in the first two components
  of a vector of `ℂ³`, and the map `(w₀, w₁, w₂) ↦ (w₀, -w₁, -w₂)`.
* **definition** `Breakdown.CertCell.GivenShape.IsGivenKeyData`: the thirteen conditions on
  amplitudes given for one key per orbit, as described above.
* **definition** `Breakdown.CertCell.GivenShape.twistVec`; **general lemma**
  `Breakdown.CertCell.GivenShape.realPartVec_flipVec`, in the last section of the file: definitions
  and basic facts that several modules use. Each has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.CertCell.StatementDefs`, which defines keys,
amplitudes, key vectors and `shapeInfoField`, and
`NavierStokes.Unforced.CertCell.InstanceStatements`. It is imported by
`NavierStokes.Unforced.CertCell.ShapeStatements`,
`NavierStokes.Unforced.CertCell.ShapeAngularFactor`,
`NavierStokes.Unforced.CertCell.ShapeJetUnit`, `NavierStokes.Unforced.CertCell.ShapeKnots`
and `NavierStokes.Unforced.CellReduction.InstFieldPotentialParts`.
`Breakdown.CertCell.GivenShape.closureDataValid` turns `IsGivenKeyData` into valid time
field data.

## What stays open

Apart from the basic lemmas of the last section, nothing is proved here. That given data satisfy
`IsGivenKeyData` is derived from the jet conditions of a cell system in other modules. -/

@[expose] public section

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

open CellCert.GivenFields (Spline TensorMesh cellCount atFirst atSecond tDeriv xDeriv weightPoly radialScale
  heightDeriv heightRatio radialVec polarVecQ azimVecQ)

namespace FieldKey

end FieldKey

def tDerivSpline (S : Spline) : Spline := ⟨S.mesh, fun i j => tDeriv 1 (S.piece i j)⟩

def xDerivSpline (S : Spline) : Spline := ⟨S.mesh, fun i j => xDeriv 1 (S.piece i j)⟩

namespace KeyAmp

end KeyAmp

namespace JetAxis

end JetAxis

namespace JetSpline

end JetSpline

/-- The phase `rate / 2 * Real.log (1 + s / hbase ^ 2)`, as a function of `s` with the parameters
`rate` and `hbase`. -/
def logRadialPhase (rate hbase s : ℝ) : ℝ := rate / 2 * Real.log (1 + s / hbase ^ 2)

/-- The keys of the data `D` whose label has the harmonic `ξ` for the azimuthal order `m`. -/
def keysOfHarmonic (m : ℕ) (D : TimeFieldData) (ξ : ℤ × ℤ) : Finset FieldKey :=
  D.keys.filter fun κ => labelHarmonic m κ.label = ξ

def rotateVec (φ : ℝ) (w : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![(Real.cos φ : ℂ) * w 0 - (Real.sin φ : ℂ) * w 1, (Real.sin φ : ℂ) * w 0 + (Real.cos φ : ℂ) * w 1, w 2]

def flipVec (w : Fin 3 → ℂ) : Fin 3 → ℂ := ![w 0, -w 1, -w 2]

/-- The thirteen conditions on amplitudes `given` on a set `S` of keys with one key per orbit under
`negKey` and `flipKey`. They are the join classes of the four splines, lower bounds for the orders
`lowOrder` and `highOrder`, and the vanishing of the stream and swirl splines at the chart origin.
The stream and swirl splines are odd in `x`, and symmetry conditions hold for the keys that
`negKey`, or `flipKey` followed by `negKey`, fixes. -/
structure IsGivenKeyData (S : Finset FieldKey) («given» : FieldKey → KeyAmp) : Prop where
  one_per_orbit : ∀ κ ∈ S, ∀ κ' ∈ S, (κ' = κ.negKey ∨ κ' = κ.flipKey ∨ κ' = κ.flipKey.negKey) → κ' = κ
  radial_class : ∀ κ ∈ S, κ.label.1 ≠ 0 → IsJoinedSpline 2 1 (given κ).radial
  polar_class : ∀ κ ∈ S, κ.label.1 ≠ 0 → IsJoinedSpline 1 2 (given κ).polar
  lowOrder_ge : ∀ κ ∈ S, κ.label.1 ≠ 0 → 2 ≤ (given κ).lowOrder
  stream_class : ∀ κ ∈ S, κ.label.1 = 0 → IsJoinedSpline 2 2 (given κ).stream
  swirl_class : ∀ κ ∈ S, κ.label.1 = 0 → IsJoinedSpline 1 1 (given κ).swirl
  stream_origin : ∀ κ ∈ S, κ.label.1 = 0 → ∀ j < cellCount (given κ).stream.mesh.xBreaks,
    atFirst 0 ((given κ).stream.piece 0 j) = 0
  swirl_origin : ∀ κ ∈ S, κ.label.1 = 0 → ∀ j < cellCount (given κ).swirl.mesh.xBreaks,
    atFirst 0 ((given κ).swirl.piece 0 j) = 0
  highOrder_pos : ∀ κ ∈ S, 1 ≤ (given κ).highOrder
  stream_odd : ∀ κ ∈ S, κ.label.1 = 0 → SplineAgrees (given κ).stream (reflectSpline true (given κ).stream)
  swirl_odd : ∀ κ ∈ S, κ.label.1 = 0 → SplineAgrees (given κ).swirl (reflectSpline true (given κ).swirl)
  self_conj : ∀ κ ∈ S, κ.negKey = κ → SplineAgrees (given κ).stream (given κ).stream.conj ∧
    SplineAgrees (given κ).swirl (given κ).swirl.conj ∧ starRingEnd ℂ (given κ).axisCoef = (given κ).axisCoef
  self_conj_flip : ∀ κ ∈ S, κ.label.1 ≠ 0 → κ.flipKey.negKey = κ →
    SplineAgrees (given κ).radial (reflectSpline false (given κ).radial.conj) ∧
      SplineAgrees (given κ).polar (reflectSpline true (given κ).polar.conj)

end GivenShape

end CertCell

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CertCell.GivenShape

/-- For `w : Fin 3 → ℂ`, the vector of real parts of `flipVec w = ![w 0, -w 1, -w 2]` is the flip
of the vector of real parts of `w`: `realPartVec (flipVec w) = flipPoint (realPartVec w)`. -/
theorem realPartVec_flipVec (w : Fin 3 → ℂ) : realPartVec (flipVec w) = flipPoint (realPartVec w) := by
  ext i
  fin_cases i <;> simp [realPartVec, flipVec, (flipPoint_coord _).1, (flipPoint_coord _).2.1,
    (flipPoint_coord _).2.2]

end Breakdown.CertCell.GivenShape

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CertCell.GivenShape

/-- The vector `rotateVec φ w` of `ℂ³` (the first two coordinates of `w` rotated by `φ`) times the
phase `exp (i θ)`: `twistVec θ φ w i = exp (θ * I) * rotateVec φ w i`. -/
def twistVec (θ φ : ℝ) (w : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun i => Complex.exp ((θ : ℂ) * Complex.I) * rotateVec φ w i

end Breakdown.CertCell.GivenShape
