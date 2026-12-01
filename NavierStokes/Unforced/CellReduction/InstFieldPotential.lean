/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.InstFieldPotentialStreamKey
public import NavierStokes.Unforced.CellReduction.InstFieldDecayOrder

/-!
# Every shape field of high order at least three has a curl potential with decay

Every shape field whose amplitudes have high order at least three has a curl potential: a field `A`
with `curl A = ζ` that decays like `1/(1 + |y|)²`.
`Breakdown.CellReduction.Instantiation.fieldPotential_holds` proves this for valid shape data
(`FieldPotentialHolds`), by splitting the keys by the absolute value of their azimuthal label and
adding the potentials of the parts. `NavierStokes.Unforced.CellReduction.CellLayerBreakdownClosed`
passes it to `Breakdown.CellReduction.Instantiation.adjointField_holds_of`.

## Motivation

The class of adjoint fields of the adjoint defect asks for a curl potential: a field `A` with
`curl A = ζ` that decays like `1/(1 + |y|)²`. It is what allows the cutoff of an adjoint field
without loss of the divergence-free condition. This module proves that every shape field
whose amplitudes have high order at least three has such a potential. It serves the cell
chain, in the step from a cell system to an extended certificate (question `unforced`).

## The idea

Split the keys of the field by the absolute value `k` of their azimuthal label; the field is
the sum of the parts. For `k = 0`, the keys of type two, which are given by a stream function
and a swirl, the potential comes from the modules on the stream keys. For `k ≥ 1` the
potential is built by a rotation about the axis, and this construction needs the decay of
order three of the field. A finite sum of potentials with the bounds of `PotentialPack` is a
potential of the sum with the same kind of bounds.

## Main results

* **all** `Breakdown.CellReduction.Instantiation.fieldPotential_holds`: `FieldPotentialHolds`.
  For valid shape parameters `P` and valid field data `D` whose keys all have high order at
  least three, there are a field `A`, jointly `C¹` and of period one in time, and a constant
  `C` with `curl (A σ) = shapeInfoField P D σ` everywhere, `|A| ≤ C/(1 + |y|)²`,
  `|∂σA| ≤ C/(1 + |y|)²` and `|∇A| ≤ C/(1 + |y|)³`.
* **all** `Breakdown.CellReduction.Instantiation.fieldPotential_holds_of`: the same with
  `FieldDecayOrderHolds` as a hypothesis.

## Relations

`Breakdown.CellReduction.Instantiation.FieldPotentialHolds` is defined in
`NavierStokes.Unforced.CellReduction.InstanceStatements`. The two cases are
`Breakdown.CellReduction.Instantiation.Internal.FieldPot.typeTwo_group` and
`Breakdown.CellReduction.Instantiation.Internal.FieldPot.typeOne_pack`; the split and the sum
are `Breakdown.CellReduction.Instantiation.Internal.FieldPot.shapeField_fiber` and
`Breakdown.CellReduction.Instantiation.Internal.FieldPot.pack_sum`.
`Breakdown.CellReduction.Instantiation.fieldDecayOrder_holds` supplies the hypothesis.
`Breakdown.CellReduction.Instantiation.adjointField_holds_of` takes the result as a
hypothesis; `NavierStokes.Unforced.CellReduction.CellLayerBreakdownClosed` composes them.

## What stays open

Nothing: the proposition is proved for all valid data with high order at least three.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellReduction

namespace Instantiation

open CertCell CertCell.GivenShape


open Internal.FieldPot in
/-- Given `FieldDecayOrderHolds`, every shape field of valid data with high order at least three has
a curl potential with decay (`FieldPotentialHolds`). The potential `A` is jointly `C¹` and of period
one in time, `curl (A σ) = shapeInfoField P D σ`, `‖A‖` and `‖∂σA‖` are at most `C/(1 + ‖y‖)²` and
`‖∇A‖` is at most `C/(1 + ‖y‖)³`. The proof splits the keys by the absolute value `k` of their
azimuthal label with `shapeField_fiber`, takes the potential of `typeTwo_group` for `k = 0` and of
`typeOne_pack` for `k ≥ 1`, and adds them with `pack_sum`. -/
theorem fieldPotential_holds_of (hdec : FieldDecayOrderHolds) : FieldPotentialHolds := by
  intro P D hP hD hi
  have hk : ∀ k ∈ D.keys.image (fun κ => κ.label.1.natAbs), ∃ (A : ℝ → Space → Space) (C : ℝ),
      PotentialPack (shapeInfoField P (keysAt D k)) A C := by
    intro k _
    have hv := keysAt_valid hD k
    have hi' : ∀ κ ∈ (keysAt D k).keys, 3 ≤ ((keysAt D k).amp κ).highOrder := fun κ hκ => hi κ (mem_keysAt.1 hκ).1
    have hlab : ∀ κ ∈ (keysAt D k).keys, κ.label.1.natAbs = k := fun κ hκ => (mem_keysAt.1 hκ).2
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0
      exact typeTwo_group hP hv (fun κ hκ => Int.natAbs_eq_zero.1 (hlab κ hκ)) hi'
    · obtain ⟨C, hC⟩ := typeOne_pack hdec hP hv hlab hpos hi'
      exact ⟨_, C, hC⟩
  choose! A C hAC using hk
  have hs := pack_sum (D.keys.image (fun κ => κ.label.1.natAbs)) _ A C hAC
  refine ⟨_, _, hs.smooth, hs.periodic, ?_, hs.bound⟩
  intro σ y
  rw [hs.curl σ y, shapeField_fiber P D σ y]

/-- Every shape field of valid data whose keys have high order at least three has a curl potential
with decay (`FieldPotentialHolds`). The proof is `fieldPotential_holds_of` applied to
`fieldDecayOrder_holds`. -/
theorem fieldPotential_holds : FieldPotentialHolds :=
  fieldPotential_holds_of fieldDecayOrder_holds

end Instantiation

end CellReduction

end Breakdown
