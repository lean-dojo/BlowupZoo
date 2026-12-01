/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.GaugePlanePairKeys

/-!
# Labels of time frequency zero: half of each key value on the plane z = 0 vanishes

For a label `ι` with `ι₁ = 2ι₂` the time frequency is zero, and the tree has a variable for only one
part, real or imaginary, of each key value on the plane `z = 0`. The main result is
`Breakdown.CertCell.TreeEntry.fieldPlanePairZero_of`: if `PlaneTraceFacts` holds, every tree entry
satisfies `FieldPlanePairZero`, which says that the other part vanishes for fields with `fieldHyp`.
`Breakdown.CertCell.PlanePairInternal.PlaneTraceFacts` collects eight propositions, most of them on
reflected moments and time harmonics. `NavierStokes.Unforced.CertCell.CellLayerClosed` proves it and
uses the theorem as one of the four inputs of the gauge statement.

## Motivation

For a label `ι` with `ι₁ = 2ι₂` the time frequency is zero, and the reflection `z ↦ −z` maps the
mode to its complex conjugate. So each key value on the plane `z = 0` is real or purely
imaginary, and the tree has a variable for one part only. This module proves that the other
part vanishes. It is one of the four inputs of the gauge statement of the cell layer
(question `unforced`).

## The idea

For such a label `labelTime ι = 0`, so the key value is the key value of the cosine tuple of
order zero. The index of the mode is `(0, b)`, and its reflected index is `(0, −b)`, the
negative. The mode of the negative index is the conjugate mode. So the statements on
reflected strip, corner and pressure moments give `conj z = s z` for the key value `z`, with
the plane sign `s = ±1` of the key. If `s = 1` the imaginary part of `z` is zero, and if `s = −1`
the real part is zero. The stream key does not occur, since its angular index is zero.

## Main results

* **all** `Breakdown.CertCell.TreeEntry.fieldPlanePairZero_of`: if `PlaneTraceFacts` holds, then
  every tree entry `T` satisfies `T.FieldPlanePairZero`: for fields with `fieldHyp`, a label `ι`,
  a key and a Boolean `imag` with `PlanePairOmitted ι key imag` and `KeyInHalfPlane key`, the
  part `keyPart imag` of `keyHarmonic T.keyLayout (labelTime ι) v G H Pg key` is zero.
* **definition** `Breakdown.CertCell.PlanePairInternal.PlaneTraceFacts`: the structure of
  eight propositions: the lift of time harmonics, the regularity of a perturbation, and the
  statements on strip, corner and pressure moments, potentials and pressure harmonics of
  `NavierStokes.Unforced.CertCell.GaugePlaneFlipFacts`.

## Relations

The four conjugation relations are `Breakdown.CertCell.PlanePairInternal.velocity_key_conj`,
`Breakdown.CertCell.PlanePairInternal.gradient_key_conj`,
`Breakdown.CertCell.PlanePairInternal.corner_key_conj` and
`Breakdown.CertCell.PlanePairInternal.pressure_key_conj`
(`NavierStokes.Unforced.CertCell.GaugePlanePairKeys`).
`Breakdown.CertCell.planeTraceFacts_closed` (`NavierStokes.Unforced.CertCell.CellLayerClosed`)
proves `PlaneTraceFacts`, and `Breakdown.CertCell.fieldGauge_closed` uses
`fieldPlanePairZero_of`. The `RowsMatch` modules also take `PlaneTraceFacts` as a hypothesis.

## What stays open

`PlaneTraceFacts` is a hypothesis here; `NavierStokes.Unforced.CertCell.CellLayerClosed` proves
it. The reflection symmetry of the perturbation and of the pressure field is part of
`fieldHyp`.
-/

@[expose] public section

open MeasureTheory ComplexConjugate

noncomputable section

namespace Breakdown.CertCell

namespace PlanePairInternal

open PlaneFlipFacts

/-- Eight propositions, collected as the fields of one structure, from which
`TreeEntry.fieldPlanePairZero_of` derives `TreeEntry.FieldPlanePairZero`. They are the lift of time
harmonics, the regularity of a perturbation, and the statements on strip, corner and pressure
moments, potentials and pressure harmonics of `NavierStokes.Unforced.CertCell.GaugePlaneFlipFacts`.
-/
structure PlaneTraceFacts : Prop where
  lift : CellCalculus.HarmonicLiftStatement
  second : PeriodicSecondOrderHolds
  strip : StripDataFlipAxisHolds
  corner : CornerDataFlipAxisHolds
  pressure : PressureStripFlipHolds
  shift : SideTrace.PotentialShiftHolds
  square : HarmonicPressureSquareHolds
  flip : HarmonicPressureFlipHolds

end PlanePairInternal

namespace TreeEntry

open CellCert.CellCoordinates PlanePairInternal

variable {k : ℕ} {C : Type} {nE nM : ℕ} {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}

/-- For a label of time frequency zero, the omitted half of each key value on the plane `z = 0`
vanishes, if `PlaneTraceFacts` holds. The conclusion is `FieldPlanePairZero` for every tree entry
`T`: for fields with `fieldHyp`, a label `ι` and a key in the half plane with
`PlanePairOmitted ι key imag`, the part `keyPart imag` of
`keyHarmonic T.keyLayout (labelTime ι) v G H Pg key` is zero. The proof passes to the cosine tuple
of order zero by `Breakdown.CertCell.PlanePairInternal.keyHarmonic_at_zero` and goes through the
kinds of key: `velocity_key_conj`, `gradient_key_conj`, `pressure_key_conj` or `corner_key_conj`
gives `conj z = s z` with the plane sign `s`, and
`Breakdown.CertCell.PlanePairInternal.keyPart_zero_of_conj` concludes. -/
theorem fieldPlanePairZero_of (hF : PlaneTraceFacts) (T : TreeEntry D R) : T.FieldPlanePairZero := by
  intro q v G H g Pg hyp ι key imag hom hhalf
  obtain ⟨-, hmc, hp, hPP, hPf⟩ := hyp
  obtain ⟨h12, hl, hmode, hsign⟩ := hom
  have ht : labelTime ι = 0 := by simp only [labelTime]; omega
  rw [ht, keyHarmonic_at_zero]
  cases key with
  | velocity n rad lev lo hi t a d =>
      have hn : n = 2 * ι.2 := by simp only [GaugeKey.keyMode, Option.some.injEq] at hmode; omega
      subst hn
      by_cases hc : rad = false ∧ lev = 0
      · obtain ⟨rfl, rfl⟩ := hc
        simp only [GaugeKey.planeSign, true_and, ite_true, Option.some.injEq] at hsign
        simp only [GaugeKey.KeyInHalfPlane, Bool.false_eq_true, ite_false] at hhalf
        exact keyPart_zero_of_conj (velocity_key_conj hF.lift hF.second Pg hp hmc.flip T.keyLayout ι.2 hF.strip
          hi t a d hhalf) hsign
      · exfalso
        simp [GaugeKey.planeSign, hc] at hsign
  | gradient n rad lev lo hi t a d =>
      have hn : n = 2 * ι.2 := by simp only [GaugeKey.keyMode, Option.some.injEq] at hmode; omega
      subst hn
      by_cases hc : rad = false ∧ lev = 0
      · obtain ⟨rfl, rfl⟩ := hc
        simp only [GaugeKey.planeSign, true_and, ite_true, Option.some.injEq] at hsign
        simp only [GaugeKey.KeyInHalfPlane, Bool.false_eq_true, ite_false] at hhalf
        exact keyPart_zero_of_conj (gradient_key_conj hF.lift hF.second Pg hp hmc.flip T.keyLayout ι.2 hF.strip
          hi t a d hhalf) hsign
      · exfalso
        simp [GaugeKey.planeSign, hc] at hsign
  | pressure n rad lev lo hi t d =>
      by_cases hc : rad = false ∧ lev = 0
      · obtain ⟨rfl, rfl⟩ := hc
        simp only [GaugeKey.planeSign, true_and, ite_true, Option.some.injEq] at hsign
        simp only [GaugeKey.KeyInHalfPlane, Bool.false_eq_true, ite_false] at hhalf
        refine keyPart_zero_of_conj (s := 1) ?_ (hsign.imp_left fun h => ⟨rfl, h⟩)
        rw [Complex.ofReal_one, one_mul]
        exact pressure_key_conj hF.pressure hF.shift hF.square hF.flip hPP hPf T.keyLayout n hi t d hhalf
      · exfalso
        simp [GaugeKey.planeSign, hc] at hsign
  | corner n p a =>
      have hn : n = 2 * ι.2 := by simp only [GaugeKey.keyMode, Option.some.injEq] at hmode; omega
      subst hn
      obtain ⟨pr, pz⟩ := p
      by_cases hc : pz = 0
      · subst hc
        simp only [GaugeKey.planeSign, ite_true, Option.some.injEq] at hsign
        simp only [GaugeKey.KeyInHalfPlane] at hhalf
        exact keyPart_zero_of_conj (corner_key_conj hF.lift hF.second Pg hp hmc.flip T.keyLayout ι.2 hF.corner a
          hhalf) hsign
      · exfalso
        simp [GaugeKey.planeSign, hc] at hsign
  | stream p =>
      exfalso
      simp only [GaugeKey.keyMode, Option.some.injEq] at hmode
      omega
  | private_ =>
      exfalso
      simp [GaugeKey.keyMode] at hmode

end TreeEntry

end Breakdown.CertCell

