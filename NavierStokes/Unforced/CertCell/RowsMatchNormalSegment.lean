/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.RowsMatchNormalField
public import NavierStokes.Unforced.CertCell.GaugePlaneFlipFacts

/-!
# The normal derivative identity on a segment holds for the harmonic data of a perturbation

The normal rows of the tree entry need the identity `NormalSegmentIdentity` for the harmonic data of
every perturbation in every harmonic layout.
`Breakdown.CertCell.SegmentNormal.normalSegmentHolds_of` proves this statement,
`NormalSegmentHolds`, from `HarmonicLiftStatement` and `PlaneFlipFacts.PeriodicSecondOrderHolds`.
The harmonic data are those of the cosine harmonic plus `i` times those of the sine harmonic, and
the identity is linear in the data. `Breakdown.CertCell.Assembly.rowsMatchFieldsHolds_of_lift` in
`NavierStokes.Unforced.CertCell.RowsMatchBridge` uses the theorem.

## Motivation

The normal rows of the tree entry need the identity `NormalSegmentIdentity` for the harmonic
data of every perturbation in every harmonic layout (`NormalSegmentHolds`). This module
proves it from the identity for the data of one local field. It serves the normal rows in
the proof that the rows match the fields, in the cell layer (question `unforced`).

## The idea

The harmonic data of a perturbation at a time frequency `ν` are the data of the cosine
harmonic plus `i` times the data of the sine harmonic. By the harmonic lift both harmonics
are local fields of second order, so each satisfies the identity. The identity is linear in
the data with coefficients that do not depend on the data, so it is kept by the
combination `f + i g`.

## Main results

* **general lemma** `Breakdown.CertCell.SegmentNormal.normalSegmentIdentity_combine`: if
  `NormalSegmentIdentity L f` and `NormalSegmentIdentity L g`, then
  `NormalSegmentIdentity L (fun d => f d + Complex.I * g d)`.
* **all** `Breakdown.CertCell.SegmentNormal.normalSegmentHolds_of`: from
  `HarmonicLiftStatement` and `PlaneFlipFacts.PeriodicSecondOrderHolds`, the statement
  `NormalSegmentHolds`: for every harmonic layout `L`, every perturbation, every periodic
  pressure gradient and every `ν`, the identity holds for `harmonicData L ν v G H Pg`.

## Relations

The module uses `Breakdown.CertCell.SegmentNormal.normalSegmentIdentity_trueData` of
`NavierStokes.Unforced.CertCell.RowsMatchNormalField`. The statements
`Breakdown.CertCell.Assembly.NormalSegmentIdentity` and
`Breakdown.CertCell.Assembly.NormalSegmentHolds` are defined in
`NavierStokes.Unforced.CertCell.RowsMatchDerivedNormal`. `normalSegmentHolds_of` is used by
`Breakdown.CertCell.Assembly.rowsMatchFieldsHolds_of_lift` in
`NavierStokes.Unforced.CertCell.RowsMatchBridge`.

## What stays open

That every perturbation is a periodic field of second order and the harmonic lift are
hypotheses of the theorem; they are proved in
`NavierStokes.Unforced.CertCell.CellLayerPartProofs` and
`NavierStokes.Unforced.CertCell.HarmonicProfiles`.
-/

@[expose] public section

noncomputable section

namespace Breakdown.CertCell.SegmentNormal

open CellCert.CellAnalysis CellCert.CellFormula Breakdown.CertCell.Assembly

/-- The normal derivative identity on a segment is kept by the combination `f + i g` of two families
of data. That is, `NormalSegmentIdentity L f` and `NormalSegmentIdentity L g` imply
`NormalSegmentIdentity L (fun d => f d + Complex.I * g d)`. The identity gives the side gradient
data of a segment from the side velocity data and the corner data, and it is linear in the data. -/
theorem normalSegmentIdentity_combine (L : CellLayout) (f g : L.Datum → ℂ) (hf : NormalSegmentIdentity L f)
    (hg : NormalSegmentIdentity L g) : NormalSegmentIdentity L (fun d => f d + Complex.I * g d) := by
  intro n s deg c₀ c₁ pcoef pdeg h1 h2 h3
  obtain ⟨f1, f2⟩ := hf n s deg c₀ c₁ pcoef pdeg h1 h2 h3
  obtain ⟨g1, g2⟩ := hg n s deg c₀ c₁ pcoef pdeg h1 h2 h3
  have hv : ∀ (a : Fin 3) (i : ℕ), velVal L (fun d => f d + Complex.I * g d) n s a i =
      velVal L f n s a i + Complex.I * velVal L g n s a i := by
    intro a i
    unfold velVal
    split_ifs <;> simp
  have hc : ∀ (c : Option (Fin L.cornerCount)) (a : Fin 3), cornerVal L (fun d => f d + Complex.I * g d) n c a =
      cornerVal L f n c a + Complex.I * cornerVal L g n c a := by
    intro c a
    cases c <;> simp [cornerVal]
  have hs : ∀ (a : Fin 3), ∑ i ∈ Finset.range (pdeg + 1), ((pcoef i : ℝ) : ℂ) * velVal L (fun d => f d + Complex.I * g d) n s a i =
      ∑ i ∈ Finset.range (pdeg + 1), ((pcoef i : ℝ) : ℂ) * velVal L f n s a i
        + Complex.I * ∑ i ∈ Finset.range (pdeg + 1), ((pcoef i : ℝ) : ℂ) * velVal L g n s a i := by
    intro a
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by rw [hv]; ring)
  constructor
  · intro hr hl hp
    rw [hs, hv, hv, hc, hc]
    show f _ + Complex.I * g _ = _
    rw [f1 hr hl hp, g1 hr hl hp]
    ring
  · intro hr hp
    rw [hs, hv, hc, hc]
    show f _ + Complex.I * g _ = _
    rw [f2 hr hp, g2 hr hp]
    ring

/-- The harmonic data of every perturbation satisfy the normal derivative identity, given two
inputs. The conclusion is `NormalSegmentHolds`, and the inputs are the harmonic lift
`HarmonicLiftStatement` and `PlaneFlipFacts.PeriodicSecondOrderHolds`. The proof applies
`normalSegmentIdentity_trueData` to the cosine and sine harmonics, which are local fields of second
order by the lift, and joins the two identities with `normalSegmentIdentity_combine`. -/
theorem normalSegmentHolds_of (hH : CellCalculus.HarmonicLiftStatement)
    (hP : PlaneFlipFacts.PeriodicSecondOrderHolds) : NormalSegmentHolds := by
  intro m K B modes L hlay Γ P v G H g Pg hpert _ ν
  obtain ⟨cd, S, -, -, hcl⟩ := hlay
  obtain ⟨hc, hs, -⟩ := hH m v G H (hP Γ P v G H g hpert) ν
  exact normalSegmentIdentity_combine L _ _
    (normalSegmentIdentity_trueData hcl (CellCalculus.cosTuple ν v G H Pg) hc)
    (normalSegmentIdentity_trueData hcl (CellCalculus.sinTuple ν v G H Pg) hs)

end Breakdown.CertCell.SegmentNormal
