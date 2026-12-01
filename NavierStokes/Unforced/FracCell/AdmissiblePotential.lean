/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.Defs

/-!
# A gradient field has a measurable potential

For a measurable field `Q` on `ℝ³` with `‖Q‖²` locally integrable, the product `φ Q_j` of a
component with a test function `φ` is integrable.
`Breakdown.CellCert.CellFormula.AdmissiblePotentialInternal.test_mul_integrable` proves it for every
`j` and every smooth `φ` with compact support: on the support of `φ` the product is bounded by
`C (1 + ‖Q‖²)`. `NavierStokes.Unforced.FracCell.MeshGaugeLinearPotential` uses it to integrate the
weak identity of a linear combination of two gradient fields term by term.

## Motivation

`IsGradientField Q` says that some function `q` with `q²` locally integrable has the weak
gradient `Q`. The definition does not ask that `q` be measurable. This module shows that a
measurable potential with the same properties always exists, which
`NavierStokes.Unforced.FracCell.MeshGaugeLinearPotential` needs. It serves the analogue with
fractional dissipation, and the cell layer of the unforced chain reaches it too
(question `unforced`).

## The idea

If the potential `q` of the definition is measurable, there is nothing to prove. Suppose it is
not, and fix a direction `j`. Then there is a test function `φ₀` such that `(∂_j φ₀) q` is not
measurable: otherwise the functions `φ(y) = y_j b(y)`, with a bump `b` equal to one on a ball,
would show that `q` is measurable on every ball. In Lean the integral of a function that is not
measurable is zero by convention. So the weak identity `∫ (∂_j φ) q = -∫ φ Q_j` gives
`∫ φ₀ Q_j = 0`, and then `∫ φ Q_j = 0` for every test function `φ`: either `(∂_j φ) q` is not
measurable, or `(∂_j (φ + φ₀)) q` is not. Hence the zero function is a potential of `Q`.

## Main results

* **general lemma**
  `Breakdown.CellCert.CellFormula.AdmissiblePotentialInternal.test_mul_integrable`: if `Q` is
  measurable and `‖Q‖²` is locally integrable, then `φ Q_j` is integrable for every test function
  `φ`.

## Relations

The definitions `Breakdown.SteadyCert.IsGradientField` and `Breakdown.SteadyCert.IsTestScalar`
are in `NavierStokes.Unforced.FracCert.Defs`. The theorem and the integrability lemma are used
by `NavierStokes.Unforced.FracCell.MeshGaugeLinearPotential`.

## What stays open

Nothing: the statement holds for every gradient field. The potential it gives need not be the
one of the hypothesis; in the case that is not measurable it is the zero function.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellFormula

open SteadyCert

namespace AdmissiblePotentialInternal

/-- If `Q` is almost everywhere strongly measurable and `‖Q‖²` is locally integrable, then `φ Q_j`
is integrable for every test function `φ`. -/
theorem test_mul_integrable (Q : Space → Space) (j : Fin 3)
    (hQ2 : IsLocalSquareIntegrable (fun y => ‖Q y‖ ^ 2)) (hQm : AEStronglyMeasurable Q volume)
    (φ : Space → ℝ) (hφ : IsTestScalar φ) :
    Integrable (fun y => φ y * inner ℝ (Q y) (unitVector j)) := by
  have hK : IsCompact (tsupport φ) := hφ.2
  have hcont : Continuous φ := hφ.1.continuous
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hφ.2
  have hsub : Function.support (fun y => φ y * inner ℝ (Q y) (unitVector j)) ⊆ tsupport φ := by
    intro y hy
    apply subset_tsupport
    intro h0
    apply hy
    simp [h0]
  rw [← integrableOn_iff_integrable_of_support_subset hsub]
  have hI : IntegrableOn (fun y => C * (1 + ‖Q y‖ ^ 2)) (tsupport φ) := by
    have : IsFiniteMeasure (volume.restrict (tsupport φ)) := by
      rw [isFiniteMeasure_restrict]; exact hK.measure_lt_top.ne
    exact ((integrable_const (1 : ℝ)).add (hQ2 _ hK)).const_mul C
  refine hI.mono' ?_ ?_
  · exact (hcont.aestronglyMeasurable.mul
      ((hQm.inner aestronglyMeasurable_const))).restrict
  · refine Filter.Eventually.of_forall (fun y => ?_)
    have h1 : |inner ℝ (Q y) (unitVector j)| ≤ ‖Q y‖ := by
      calc |inner ℝ (Q y) (unitVector j)| ≤ ‖Q y‖ * ‖unitVector j‖ := abs_real_inner_le_norm _ _
        _ = ‖Q y‖ := by simp [unitVector]
    have h2 : ‖Q y‖ ≤ 1 + ‖Q y‖ ^ 2 := by nlinarith [norm_nonneg (Q y)]
    have h3 : ‖φ y‖ ≤ C := hC y
    rw [Real.norm_eq_abs, abs_mul]
    have hC0 : 0 ≤ C := le_trans (norm_nonneg _) h3
    calc |φ y| * |inner ℝ (Q y) (unitVector j)| ≤ C * (1 + ‖Q y‖ ^ 2) := by
          apply mul_le_mul (by simpa [Real.norm_eq_abs] using h3) (h1.trans h2) (abs_nonneg _) hC0

end AdmissiblePotentialInternal

end CellFormula

end CellCert

end Breakdown
