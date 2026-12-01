/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.MeshDefs

/-!
# Statements: compatibility of the cells of a mesh, and fluxes as differences of stream values

## Motivation

The bounds of the single cells are added over a mesh. For that the data of each cell must be
the image of one global vector of moments of the field, and the pressure gauges of the cells
must fit. Part of the argument is that the flux of the axisymmetric mode through a segment of
a cell boundary is a difference of stream values at its ends, so that the fluxes of
neighbouring cells match. This module states these facts. It serves the analogue with
fractional dissipation, in the step from a cell system to a cell certificate (question
`unforced`); the cell layer of the unforced equations reaches it too.

## The idea

A mesh `M` gives each cell `K` coordinates `M.coords K`, with a map `Tmap` from the global
moments to the local skeleton values, a gauge specification, and two linear functionals
`canonicalLeft K`, `canonicalRight K` of the field. The first five statements say that the
global moments `M.canonicalMoment c x` are linear in the admissible field `x` and contain the
numbers `κ`, that `Tmap` sends them to the local values, and that the two functionals are
linear, satisfy the jump relation across the gauge edge and vanish on the gauge roots. The
stream value `streamValue L x r z o` is a strip moment of the axial velocity of the mode
zero up to the radius `r` at the height `z`. For a divergence free field it plays the role of
a stream function: its difference between the ends of a segment is the flux through the
segment, and it vanishes on the plane `z = 0`.

## Main results

The module has only definitions.

* **definition** `Breakdown.CellCert.CellCoordinates.MeshSkeletonSlotStatement`: for mesh data
  with `IsMeshData α c Sp M` and an admissible `x`,
  `∑ (M.coords K).Tmap j i · M.canonicalMoment c x i = M.localValue c K x j`, the sum over `i`.
* **definition** `Breakdown.CellCert.CellCoordinates.MeshMomentLinearStatement`,
  `Breakdown.CellCert.CellCoordinates.MeshGaugeLinearStatement`: `M.canonicalMoment c` vanishes
  at zero, is additive and homogeneous on admissible fields and has the value `κ_a` at the
  slot `Sp.kappaSlot a`; `M.canonicalLeft K` and `M.canonicalRight K` are linear on admissible
  fields.
* **definition** `Breakdown.CellCert.CellCoordinates.MeshRootZeroStatement`,
  `Breakdown.CellCert.CellCoordinates.MeshEdgeJumpStatement`: the shifted pressure data vanish
  at every gauge root of every cell; and the right functional is the left one plus the gauge
  jump when the gauge specification has an edge.
* **definition** `Breakdown.CellCert.CellCoordinates.FluxRadialStatement`,
  `Breakdown.CellCert.CellCoordinates.FluxHeightStatement`: for an admissible field and a face
  segment, the moment of the radial velocity of the mode zero on a vertical segment, and a
  combination of the first two moments of its axial velocity on a horizontal segment, equal
  the difference of the stream values at the two ends.
* **definition** `Breakdown.CellCert.CellCoordinates.StreamPlaneStatement`:
  `streamValue L x r 0 o = 0` for `r ≥ 0` and `o ≠ 0`.

The five statements on the mesh have the hypotheses `1 < α < 5/4`, form data and
`IsMeshData α c Sp M`. The three statements on fluxes and stream values are for an admissible
field and a cell layout `L` of the order of `c`.

## Relations

The mesh data and the stream value are defined in
`NavierStokes.Unforced.FracCell.StatementDefs` and `NavierStokes.Unforced.FracCell.MeshDefs`.
The statements are proved in `NavierStokes.Unforced.FracCell.MeshSkeleton`,
`NavierStokes.Unforced.FracCell.MeshMomentLinear`,
`NavierStokes.Unforced.FracCell.MeshGaugeLinear`, `NavierStokes.Unforced.FracCell.MeshRootZero`,
`NavierStokes.Unforced.FracCell.MeshEdgeJump`, `NavierStokes.Unforced.FracCell.MeshFluxRadial`,
`NavierStokes.Unforced.FracCell.MeshFluxHeight` and
`NavierStokes.Unforced.FracCell.MeshStreamPlane`, some of them from further statements.
`NavierStokes.Unforced.FracCell.MeshAssembly` combines the two flux statements and the
statement on the plane `z = 0` into one, and `NavierStokes.Unforced.FracCell.FinalChain` uses
the five statements on the mesh.

## What stays open

The module states the propositions and proves none. `IsMeshData` is a hypothesis; a cell
system supplies the mesh data.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellCoordinates

open SteadyCert Assembly CellAnalysis CellFormula

def MeshSkeletonSlotStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (Sp : CellSplit k N) (M : MeshData k N Sp), IsMeshData α c Sp M →
      ∀ x, IsAdmissible c x → ∀ K j, ∑ i, (M.coords K).Tmap j i * M.canonicalMoment c x i =
          M.localValue c K x j

def MeshRootZeroStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (Sp : CellSplit k N) (M : MeshData k N Sp), IsMeshData α c Sp M →
      ∀ K, ∀ r ∈ (M.coords K).gaugeSpec.roots, ∀ x, IsAdmissible c x →
          (M.coords K).layout.rootShifted (M.canonicalLeft K) (M.canonicalRight K) x r = 0

def MeshEdgeJumpStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (Sp : CellSplit k N) (M : MeshData k N Sp), IsMeshData α c Sp M →
      ∀ K e, (M.coords K).gaugeSpec.edge = some e → ∀ x, IsAdmissible c x →
          M.canonicalRight K x = M.canonicalLeft K x + (M.coords K).layout.gaugeJump (M.coords K).gaugeSpec x

def MeshGaugeLinearStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (Sp : CellSplit k N) (M : MeshData k N Sp), IsMeshData α c Sp M →
      ∀ K (x y : FieldTuple k) (a b : ℝ), IsAdmissible c x → IsAdmissible c y →
          M.canonicalLeft K (a • x + b • y) = a * M.canonicalLeft K x + b * M.canonicalLeft K y ∧
            M.canonicalRight K (a • x + b • y) = a * M.canonicalRight K x + b * M.canonicalRight K y

def MeshMomentLinearStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (Sp : CellSplit k N) (M : MeshData k N Sp), IsMeshData α c Sp M →
      M.canonicalMoment c 0 = 0 ∧
      (∀ x x', IsAdmissible c x → IsAdmissible c x' →
          M.canonicalMoment c (x + x') = M.canonicalMoment c x + M.canonicalMoment c x') ∧
      (∀ (r : ℝ) x, IsAdmissible c x → M.canonicalMoment c (r • x) = r • M.canonicalMoment c x) ∧
      (∀ x, IsAdmissible c x → ∀ a, M.canonicalMoment c x (Sp.kappaSlot a) = x.2.2.2.1 a)

end CellCoordinates

end CellCert

end Breakdown
namespace Breakdown

namespace CellCert

namespace CellCoordinates

open SteadyCert Assembly CellAnalysis CellFormula

def FluxRadialStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (x : FieldTuple k), IsAdmissible c x →
    ∀ (L : CellLayout), L.order = c.order → ∀ (S : FaceSegment), IsFaceSegment S → ∀ (o o' : ℝ),
      S.radial = true → 0 < S.level → 0 ≤ S.lo → o ≠ S.lo → o' ≠ S.hi → ∀ c0 : ℝ,
        (∀ z ∈ Set.Icc S.lo S.hi, (1 : ℝ) = c0 * S.test 0 z) →
          ((S.level * c0 : ℝ) : ℂ) * S.moment false (L.velMode 0 x 0) (L.gradModeOf 0 x 0 0) (L.gradModeOf 0 x 0 2) 0
            = streamValue L x S.level S.lo o - streamValue L x S.level S.hi o'

def FluxHeightStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (x : FieldTuple k), IsAdmissible c x →
    ∀ (L : CellLayout), L.order = c.order → ∀ (S : FaceSegment), IsFaceSegment S → ∀ (o o' : ℝ),
      S.radial = false → 0 ≤ S.lo → o ≠ S.level → o' ≠ S.level → ∀ c0 c1 : ℝ,
        (∀ r ∈ Set.Icc S.lo S.hi, r = c0 * S.test 0 r + c1 * S.test 1 r) →
          (c0 : ℂ) * S.moment false (L.velMode 0 x 2) (L.gradModeOf 0 x 2 0) (L.gradModeOf 0 x 2 2) 0
            + (c1 : ℂ) * S.moment false (L.velMode 0 x 2) (L.gradModeOf 0 x 2 0) (L.gradModeOf 0 x 2 2) 1
            = streamValue L x S.hi S.level o - streamValue L x S.lo S.level o'

def StreamPlaneStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (x : FieldTuple k), IsAdmissible c x →
    ∀ (L : CellLayout), L.order = c.order → ∀ r o, 0 ≤ r → o ≠ 0 → streamValue L x r 0 o = 0

end CellCoordinates

end CellCert

end Breakdown
