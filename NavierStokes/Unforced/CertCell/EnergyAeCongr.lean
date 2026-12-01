/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.LocalFieldDefs2
import PDE.Analysis.Scalar.Discrete

/-!
# The energies of a cell do not see changes on null sets

The modes of a perturbation are defined only almost everywhere, and the energy form of a cell is
evaluated at such functions. The main result is `Breakdown.CertCell.LocalField.energyAeCongr`: for a
valid cell box `K`, if `F = F'` and `dF = dF'` almost everywhere on the rectangle of `K`, the
radial, height and angular energies of `F`, `dF` equal those of `F'`, `dF'`. The energies are built
from weighted integrals over the rectangle, which do not change on a null set.
`NavierStokes.Unforced.CertCell.HarmonicEnergyValueClosed` uses the result.

## Motivation

The modes of a perturbation are defined almost everywhere, and the lift of time harmonics
identifies them with the angular modes of steady fields only almost everywhere. The energy
form of a cell is evaluated at such functions. This module proves that the three energies of
a cell do not change when the functions are changed on a null set. It serves the bound of the
energy leaf in the cell layer (question `unforced`).

## The idea

The radial, the height and the angular energy of a cell are built from weighted integrals
over the rectangle of the cell: a projection onto polynomials, defined by pairings, and
suprema of pairings with test functions. An integral does not change when the integrand is
changed on a null set, so each pairing, each supremum and the projection are unchanged.

## Main results

* **general lemma** `Breakdown.CertCell.LocalField.energyAeCongr`: the proposition
  `EnergyAeCongrStatement`: for a valid cell box `K`, degrees `Q`, `q` and functions with
  `F = F'` and `dF = dF'` almost everywhere on `K.rect`,
  `K.radialEnergy Q q F dF = K.radialEnergy Q q F' dF'`,
  `K.heightEnergy Q q F dF = K.heightEnergy Q q F' dF'` and
  `K.angularEnergy Q F = K.angularEnergy Q F'`.

The module has 4 private lemmas: the same statement for a pairing, for a supremum over test
functions and for the projection, and a rule for a choice under equivalent conditions.

## Relations

`Breakdown.CertCell.LocalField.EnergyAeCongrStatement` is defined in
`NavierStokes.Unforced.CertCell.LocalFieldDefs2`; the energies are those of the fractional
cell folder. `NavierStokes.Unforced.CertCell.HarmonicEnergyValueClosed` uses the result.

## What stays open

Nothing: the lemma is proved for all functions as stated.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace Breakdown

namespace CertCell

namespace LocalField

open SteadyCert CellCert CellCert.CellAnalysis

private theorem pairOn_congr_restrict_ae (K : CellBox) {F F' : ℝ × ℝ → ℂ}
    (hF : F =ᵐ[volume.restrict K.rect] F') (m : ℝ × ℝ → ℝ) (P : ℝ × ℝ → ℂ) :
    K.pairOn m F P = K.pairOn m F' P := by
  unfold CellBox.pairOn
  refine integral_congr_ae ?_
  filter_upwards [hF] with p hp
  rw [hp]

private theorem testSupremum_congr_restrict_ae (K : CellBox) {g g' : ℝ × ℝ → ℂ}
    (hg : g =ᵐ[volume.restrict K.rect] g') (m : ℝ × ℝ → ℝ) (V : Set (ℝ × ℝ → ℂ)) :
    K.testSupremum m V g = K.testSupremum m V g' := by
  unfold CellBox.testSupremum
  simp only [pairOn_congr_restrict_ae K hg]

open Classical in
private theorem proj_congr_restrict_ae (K : CellBox) {F F' : ℝ × ℝ → ℂ}
    (hF : F =ᵐ[volume.restrict K.rect] F') (d d' : ℕ) :
    K.proj d d' F = K.proj d d' F' := by
  have key : ∀ P T : ℝ × ℝ → ℂ, K.pairOn K.lineWeightFn (fun p => F p - P p) T =
      K.pairOn K.lineWeightFn (fun p => F' p - P p) T := fun P T =>
    pairOn_congr_restrict_ae K (hF.mono fun p hp => by simp only [hp]) _ _
  unfold CellBox.proj
  exact dite_choose_congr_of_iff (fun P => by simp only [key]) 0

/-- The proposition `EnergyAeCongrStatement`: the three energies of a valid cell box `K` do not
change when `F` and `dF` change on a null set of its rectangle. If `F = F'` and `dF = dF'` almost
everywhere on the rectangle of `K`, then `K.radialEnergy Q q F dF = K.radialEnergy Q q F' dF'`,
`K.heightEnergy Q q F dF = K.heightEnergy Q q F' dF'` and
`K.angularEnergy Q F = K.angularEnergy Q F'`, for all degrees `Q`, `q`. -/
theorem energyAeCongr : EnergyAeCongrStatement := by
  intro K _ Q q F F' dF dF' hF hdF
  have hr : (fun p : ℝ × ℝ => (K.refR p.1 : ℂ) * dF p) =ᵐ[volume.restrict K.rect]
      (fun p : ℝ × ℝ => (K.refR p.1 : ℂ) * dF' p) := hdF.mono fun p hp => by simp only [hp]
  have hz : (fun p : ℝ × ℝ => (K.refZ p.2 : ℂ) * dF p) =ᵐ[volume.restrict K.rect]
      (fun p : ℝ × ℝ => (K.refZ p.2 : ℂ) * dF' p) := hdF.mono fun p hp => by simp only [hp]
  have ha : (fun p : ℝ × ℝ => F p / (p.1 : ℂ)) =ᵐ[volume.restrict K.rect]
      (fun p : ℝ × ℝ => F' p / (p.1 : ℂ)) := hF.mono fun p hp => by simp only [hp]
  refine ⟨?_, ?_, ?_⟩
  · unfold CellBox.radialEnergy
    rw [proj_congr_restrict_ae K hF, testSupremum_congr_restrict_ae K hdF,
      testSupremum_congr_restrict_ae K hr]
  · unfold CellBox.heightEnergy
    rw [proj_congr_restrict_ae K hF, testSupremum_congr_restrict_ae K hdF,
      testSupremum_congr_restrict_ae K hz]
  · unfold CellBox.angularEnergy
    rw [proj_congr_restrict_ae K hF, testSupremum_congr_restrict_ae K hF,
      testSupremum_congr_restrict_ae K ha]

end LocalField

end CertCell

end Breakdown
