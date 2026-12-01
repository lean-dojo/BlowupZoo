/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.GaugeKeyStatements
public import NavierStokes.Unforced.CertCell.BridgeTraceStatements

/-!
# The trace facts on the plane z = 0 that the gauge modules use, restated

The gauge modules need a few facts on moments on the plane `z = 0` under the reflection `z ↦ −z`,
restated here in a namespace of their own. For example
`Breakdown.CertCell.PlaneFlipFacts.StripDataFlipAxisHolds` says, for a perturbation with the
reflection symmetry, that the strip moments of the velocity modes of index `flipLabel ξ` are
`frameSign a` times those of index `ξ`. The strips may reach the axis.
`NavierStokes.Unforced.CertCell.GaugePlanePair` and `NavierStokes.Unforced.CertCell.GaugePlaneOdd`
take the propositions as hypotheses.

## Motivation

The gauge modules need a few facts on moments on the plane `z = 0` under the reflection
`z ↦ −z`. The facts are stated and proved in the trace modules. This module states them
again in a namespace of its own, so that the gauge modules can take them as hypotheses. It
serves the gauge statement of the cell layer (question `unforced`).

## The idea

The definitions and propositions have the same text as those of the namespace
`Breakdown.CertCell.SideTrace` in `NavierStokes.Unforced.CertCell.BridgeTraceStatements`: the
modes of a perturbation as functions on the half plane, the admissibility of a test function
at the axis, and the statements on strip moments, corner moments and pressure moments of
reflected modes. One more proposition says that every perturbation is a periodic field of
second order.

## Main results

Apart from the basic lemmas of its last section, the module has only definitions.

* **definition** `Breakdown.CertCell.PlaneFlipFacts.StripDataFlipAxisHolds`,
  `Breakdown.CertCell.PlaneFlipFacts.CornerDataFlipAxisHolds`: for a perturbation with the
  reflection symmetry, the strip moments and the corner moments on `z = 0` of the modes of
  index `flipLabel ξ` are those of the modes of index `ξ` up to the sign `frameSign a`, also for
  strips that reach the axis.
* **definition** `Breakdown.CertCell.PlaneFlipFacts.PressureStripFlipHolds`,
  `Breakdown.CertCell.SideTrace.PotentialShiftHolds` (in
  `NavierStokes.Unforced.CertCell.BridgeTraceStatements`),
  `Breakdown.CertCell.PlaneFlipFacts.HarmonicPressureSquareHolds`,
  `Breakdown.CertCell.PlaneFlipFacts.HarmonicPressureFlipHolds`: the strip moments of the pressure
  modes `−n` and `n` on `z = 0` agree for a field compatible with the reflection; a potential minus
  a constant is a potential; the time harmonics of a periodic pressure are square integrable on
  balls and keep the reflection symmetry.
* **definition** `Breakdown.CertCell.PlaneFlipFacts.PeriodicSecondOrderHolds`: every
  perturbation `(v, G, H, g)` satisfies `CellCalculus.IsPeriodicSecondOrder v G H`.
* **definition** `Breakdown.CertCell.SideTrace.planeVelocity` (in
  `NavierStokes.Unforced.CertCell.BridgeTraceStatements`), `Breakdown.CertCell.SideTrace.planeGrad`
  (in `NavierStokes.Unforced.CertCell.BridgeTraceStatements`),
  `Breakdown.CertCell.PlaneFlipFacts.planeSlope`,
  `Breakdown.CertCell.SideTrace.IsAxisAdmissibleTest` (in
  `NavierStokes.Unforced.CertCell.BridgeTraceStatements`),
  `Breakdown.CertCell.PlaneFlipFacts.IsSquareIntegrableNear`: the modes on the half plane, the
  admissibility at the axis, and square integrability on balls.

The module has one further definition, on the potential of a gradient field.

* **general lemma** `Breakdown.CertCell.PlaneFlipFacts.axis_admissible`, in the last section of the
  file: basic facts that several modules use. Each has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.CertCell.GaugeKeyStatements`. The `GaugePlaneOdd` and
`GaugePlanePair` modules and several `RowsMatch` modules take these propositions as
hypotheses. `Breakdown.CertCell.planeFlipStrip_closed`,
`Breakdown.CertCell.planeFlipCorner_closed` and `Breakdown.CertCell.planeTraceFacts_closed`
(`NavierStokes.Unforced.CertCell.CellLayerClosed`) prove them from the theorems of the trace
modules.

## What stays open

Apart from the basic lemmas of the last section, nothing is proved here: the rest states
propositions, which `NavierStokes.Unforced.CertCell.CellLayerClosed` proves. -/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace PlaneFlipFacts

open CellCert.CellFormula CellCert.CellAnalysis

def planeSlope (ξ : ℤ × ℤ) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (a b c : Fin 3) : ℝ × ℝ → ℂ :=
  fun p => modeSecondDeriv ξ H 0 (planePoint p) (a, c, b)

def IsSquareIntegrableNear (Q : Space → Space) : Prop :=
  AEStronglyMeasurable Q volume ∧ ∀ R : ℝ, ∫⁻ y in Metric.closedBall (0 : Space) R, ENNReal.ofReal (‖Q y‖ ^ 2) < ⊤

def StripDataFlipAxisHolds : Prop :=
  ∀ (Γ : Set Symmetry) (P : ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space),
    IsPerturbation Γ P v G H g → (∃ γ ∈ Γ, (∀ y, γ.1 y = flipPoint y) ∧ γ.2 = 0) →
    ∀ (ξ : ℤ × ℤ) (a : Fin 3) (lo hi h h' : ℝ) (wt t : ℝ → ℝ),
      0 ≤ lo → lo < hi → 0 < h → 0 < h' → Continuous wt → Continuous t →
      heightStripMoment 0 h lo hi wt (SideTrace.planeVelocity (flipLabel ξ) v a) (SideTrace.planeGrad (flipLabel ξ) G a 2) t
        = (frameSign a : ℂ) * heightStripMoment 0 h' lo hi wt (SideTrace.planeVelocity ξ v a) (SideTrace.planeGrad ξ G a 2) t ∧
      (SideTrace.IsAxisAdmissibleTest lo (fun r => wt r * t r) →
        heightStripMoment 0 h lo hi wt (SideTrace.planeGrad (flipLabel ξ) G a 2) (planeSlope (flipLabel ξ) H a 2 2) t
          = -((frameSign a : ℂ) * heightStripMoment 0 h' lo hi wt (SideTrace.planeGrad ξ G a 2) (planeSlope ξ H a 2 2) t))

def CornerDataFlipAxisHolds : Prop :=
  ∀ (Γ : Set Symmetry) (P : ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space),
    IsPerturbation Γ P v G H g → (∃ γ ∈ Γ, (∀ y, γ.1 y = flipPoint y) ∧ γ.2 = 0) →
    ∀ (ξ : ℤ × ℤ) (a : Fin 3) (cr orr h h' : ℝ), 0 < cr → 0 ≤ orr → cr ≠ orr → 0 < h → 0 < h' →
      cornerMoment cr orr 0 h (SideTrace.planeVelocity (flipLabel ξ) v a) (SideTrace.planeGrad (flipLabel ξ) G a 0)
          (SideTrace.planeGrad (flipLabel ξ) G a 2) (planeSlope (flipLabel ξ) H a 0 2)
        = (frameSign a : ℂ) * cornerMoment cr orr 0 h' (SideTrace.planeVelocity ξ v a) (SideTrace.planeGrad ξ G a 0)
          (SideTrace.planeGrad ξ G a 2) (planeSlope ξ H a 0 2)

def PressureStripFlipHolds : Prop :=
  ∀ (m : ℕ) (Q : Space → Space) (q : Space → ℝ), 1 ≤ m → IsPotentialOf Q q → IsSquareIntegrableNear Q →
    (∀ᵐ y, Q (flipPoint y) = flipPoint (Q y)) → ∀ n : ℤ,
    ∀ (lo hi h h' : ℝ) (wt t : ℝ → ℝ), SideTrace.IsAxisAdmissibleTest lo (fun r => wt r * t r) → lo < hi → 0 < h → 0 < h' →
      Continuous wt → Continuous t →
      heightStripMoment 0 h lo hi wt (fun p => presMode m (-n) q p.1 p.2) (fun p => modeVec m (-n) Q p.1 p.2 2) t
        = heightStripMoment 0 h' lo hi wt (fun p => presMode m n q p.1 p.2) (fun p => modeVec m n Q p.1 p.2 2) t

def HarmonicPressureSquareHolds : Prop :=
  ∀ Pg : ℝ → Space → Space, CellCalculus.IsPeriodicPressure Pg → ∀ ν : ℤ,
    IsSquareIntegrableNear (CellCalculus.harmonicCos ν Pg) ∧ IsSquareIntegrableNear (CellCalculus.harmonicSin ν Pg)

def HarmonicPressureFlipHolds : Prop :=
  ∀ Pg : ℝ → Space → Space, CellCalculus.IsPeriodicPressure Pg →
    (∀ᵐ z : ℝ × Space, Pg z.1 (flipPoint z.2) = flipPoint (Pg z.1 z.2)) → ∀ ν : ℤ,
      (∀ᵐ y, CellCalculus.harmonicCos ν Pg (flipPoint y) = flipPoint (CellCalculus.harmonicCos ν Pg y)) ∧
      (∀ᵐ y, CellCalculus.harmonicSin ν Pg (flipPoint y) = flipPoint (CellCalculus.harmonicSin ν Pg y))

/-- The proposition that every perturbation `(v, G, H, g)` satisfies
`CellCalculus.IsPeriodicSecondOrder v G H`. -/
def PeriodicSecondOrderHolds : Prop :=
  ∀ (Γ : Set Symmetry) (P : ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space),
    IsPerturbation Γ P v G H g → CellCalculus.IsPeriodicSecondOrder v G H

end PlaneFlipFacts

end CertCell

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CertCell.PlaneFlipFacts

open MeasureTheory Set in
/-- For `0 ≤ lo` and a continuous `t : ℝ → ℝ`, the function `r ↦ r * t r` satisfies
`IsAxisAdmissibleTest lo`: either `0 < lo`, or `lo = 0` and the function is `r` times a
continuous function. -/
theorem axis_admissible {lo : ℝ} (hlo : 0 ≤ lo) {t : ℝ → ℝ} (ht : Continuous t) :
    SideTrace.IsAxisAdmissibleTest lo (fun r => r * t r) := by
  rcases hlo.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h.symm, t, ht, fun _ => rfl⟩

end Breakdown.CertCell.PlaneFlipFacts
