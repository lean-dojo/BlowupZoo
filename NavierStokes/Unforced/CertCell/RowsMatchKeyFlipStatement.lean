/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.RowsMatchKeyRows

/-!
# The flip rule for key values on the plane `z = 0`: the statement

A datum on the plane `z = 0` is shared by a cell and its mirror image, so the tree entry may store
it for only one of the angular indices `n` and `-n`. `Breakdown.CertCell.Assembly.KeyPlaneFlip`
states the rule that gives the other one: for a key on the plane, the key value at the label `ι` is
`keyFlipSign key` times the value of the same key with angular index `-ι.1`. Nothing is proved here.
`Breakdown.CertCell.Assembly.keyPlaneFlip_holds` in
`NavierStokes.Unforced.CertCell.RowsMatchKeyFlip` proves the statement, and
`Breakdown.CertCell.Assembly.keyEvalTransfer_holds` uses it.

## Motivation

A datum on the plane `z = 0` is shared by a cell and its mirror image, so the tree entry may
store it for one of the angular indices `n`, `-n` only. This module states the rule that
gives the other one. It serves the key rows in the proof that the rows match the fields, for
the tree certificate of the cell layer (question `unforced`).

## The idea

In the cell layer the perturbation is invariant under the flip `y ↦ (y₀, -y₁, -y₂)`, which
maps the plane `z = 0` to itself and reverses the angle. Hence the key value of a key on
the plane at angular index `n` is a sign times the value of the same key at index `-n`. The
sign `keyFlipSign` is `frameSign a` for a velocity or corner key of the component `a`,
`-frameSign a` for a gradient key, `1` for a pressure key and `frameSign 2` for a stream
key.

## Main results

The module has one definition.

* **definition** `Breakdown.CertCell.Assembly.KeyPlaneFlip`: `KeyPlaneFlip D L` says that for
  all fields with `GaugeKey.fieldHyp D q v G H g Pg`, every label `ι` and every key that is
  not private, has angular index `ι.1` or is a stream key, lies in the half plane and on the
  plane `z = 0`: `keyHarmonic L (labelTime ι) v G H Pg key` equals `keyFlipSign key` times
  `keyHarmonic L (labelTime ι) v G H Pg (keyWithMode (-ι.1) key)`.

## Relations

The module imports `NavierStokes.Unforced.CertCell.RowsMatchKeyRows`. The statement is
proved by `Breakdown.CertCell.Assembly.keyPlaneFlip_holds` in
`NavierStokes.Unforced.CertCell.RowsMatchKeyFlip` and used by
`Breakdown.CertCell.Assembly.keyEvalTransfer_holds` in
`NavierStokes.Unforced.CertCell.RowsMatchKeyData`.

## What stays open

Nothing is proved here; the module only states the rule.
-/

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

open CellCert.CellAnalysis CellCert.CellFormula CellCalculus CellCert.CellCoordinates

variable {k : ℕ} {C : Type} {nE nM : ℕ}

/-- The proposition that a key value on the plane `z = 0` at the angular index `ι.1` is a sign times
the value at the index `-ι.1`. For fields with `GaugeKey.fieldHyp D q v G H g Pg`, `keyHarmonic L
(labelTime ι) v G H Pg key = keyFlipSign key * keyHarmonic L (labelTime ι) v G H Pg (keyWithMode
(-ι.1) key)`. The key is not private, has the angular index `ι.1` or is a stream key, and satisfies
`GaugeKey.KeyInHalfPlane key` and `keyOnPlane key`. -/
def KeyPlaneFlip (D : CellLayerData k C nE nM) (L : CellLayout) : Prop :=
  ∀ (q : Fin k → ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g Pg : ℝ → Space → Space),
    GaugeKey.fieldHyp D q v G H g Pg → ∀ (ι : ℤ × ℤ) (key : SkeletonKey),
      key ≠ SkeletonKey.private_ → (GaugeKey.keyMode key = some ι.1 ∨ ∃ p, key = SkeletonKey.stream p) →
      GaugeKey.KeyInHalfPlane key → keyOnPlane key →
      keyHarmonic L (labelTime ι) v G H Pg key
        = (keyFlipSign key : ℂ) * keyHarmonic L (labelTime ι) v G H Pg (keyWithMode (-ι.1) key)

end Assembly

end CertCell

end Breakdown
