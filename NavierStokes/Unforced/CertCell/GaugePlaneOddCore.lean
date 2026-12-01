/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.GaugePlaneFlipFacts
public import NavierStokes.Unforced.CertCell.LocalModeIntegrable
public import NavierStokes.Unforced.CertCell.LocalResolvedEnergy
import PDE.Analysis.MeasureTheory.AlmostEverywhere

/-!
# Tools for moments of a mode written as cosine part plus i times sine part

A label mode equals the angular mode of the cosine harmonic plus `i` times that of the sine harmonic
only almost everywhere and only for `r > 0`. The main lemma is
`Breakdown.CertCell.PlaneOdd.Internal.lift_even`: if `HarmonicLiftStatement` holds, the
decomposition holds for the modes of index `(ν, 0)` of a periodic field of second order, for even
`ν`. `Breakdown.CertCell.PlaneOdd.Internal.corner_integrable` and
`Breakdown.CertCell.PlaneOdd.Internal.strip_null` treat the integrand of a corner moment and a strip
of empty width. `NavierStokes.Unforced.CertCell.GaugePlaneOddZero` uses all three to compare
moments.

## Motivation

The gauge modules compare a moment of a label mode with the moments of the cosine and the
sine harmonic of the field. The mode is the first plus `i` times the second only almost
everywhere and only for `r > 0`. This module collects the integrability and null set lemmas
that make the comparison possible. It serves the gauge statement of the cell layer (question
`unforced`).

## The idea

If `f = f₁ + i f₂` almost everywhere on a set and `f₁`, `f₂` are integrable there, the integral
of `f` is the integral of `f₁` plus `i` times that of `f₂`. The integrands of a strip moment and
of a corner moment are the given functions times bounded continuous weights, so they are
integrable on compact sets when the functions are; for the term with the weight `r` it is
enough that `r` times the derivative is integrable. The axis `r = 0` is a null set of the
plane, and a strip of empty width has moment zero. For an even `ν`, the lift of time
harmonics gives the modes of index `(ν, 0)` as the angular modes of order zero of the two
harmonics.

## Main results

* **general lemma** `Breakdown.CertCell.PlaneOdd.Internal.lift_even`: if `HarmonicLiftStatement`
  holds, then for a periodic field of second order and an even `ν` the two harmonics are local
  fields of second order, and for almost every point with `r > 0` the modes of index `(ν, 0)` of
  `v`, `G`, `H` are the angular modes of order zero of the cosine harmonic plus `i` times those of
  the sine harmonic.
* **general lemma** `PDE.Analysis.integrableOn_add_mul_continuous_of_isCompact` (in
  `PDE.Analysis.MeasureTheory.Integrability`), `PDE.Analysis.integrableOn_add_mul_fst_mul_of_isCompact`
  (in `PDE.Analysis.MeasureTheory.Integrability`),
  `Breakdown.CertCell.PlaneOdd.Internal.corner_integrable`: integrability on a compact set of the
  integrand of a strip moment, of a strip moment with the weight `r`, and of a corner moment.
* **general lemma** `Breakdown.CertCell.PlaneOdd.Internal.strip_null`, `PDE.Analysis.ae_restrict_of_ae_fst_pos_imp` (in
  `PDE.Analysis.MeasureTheory.AlmostEverywhere`): a strip moment over `[lo, hi]` with `hi ≤ lo` is zero; a
  property that holds almost everywhere for `r > 0` holds almost everywhere on a measurable set with
  `r ≥ 0`.
* **definition** `Breakdown.CellCert.CellFormula.cornerTerm` (in
  `NavierStokes.Unforced.FracCell.CornerIndependenceParts`), with
  `Breakdown.CellCert.CellFormula.cornerMoment_eq_term` (in
  `NavierStokes.Unforced.FracCell.CornerIndependence`): the integrand of the corner moment and the
  corner moment as its integral.

There are 3 further lemmas: a rectangle of empty width is a null set, the axis is a null set,
and `labelHarmonic m (harmonicMode ν 0) = (ν, 0)` for even `ν`.

## Relations

The module imports `NavierStokes.Unforced.CertCell.GaugePlaneFlipFacts`,
`NavierStokes.Unforced.CertCell.LocalModeIntegrable` and
`NavierStokes.Unforced.CertCell.LocalResolvedEnergy`.
`NavierStokes.Unforced.CertCell.GaugePlaneOddMain` and
`NavierStokes.Unforced.CertCell.GaugePlaneOddZero` use the lemmas, and so do the modules
`NavierStokes.Unforced.CertCell.RowsMatchKeyFlip`,
`NavierStokes.Unforced.CertCell.RowsMatchKeyFlipParts` and
`NavierStokes.Unforced.CertCell.RowsMatchKeyFlipMain`.

The module uses the shared lemmas `PDE.Analysis.setIntegral_add_I_mul_setIntegral_eq` of
`PDE.Analysis.MeasureTheory.Integral`.

## What stays open

Nothing: the lemmas are proved as stated. `HarmonicLiftStatement` is a hypothesis of
`lift_even`; `NavierStokes.Unforced.CertCell.HarmonicProfiles` proves it.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace Breakdown

namespace CertCell

namespace PlaneOdd.Internal

open SteadyCert CellCert CellCert.Assembly CellCert.CellAnalysis CellCert.CellFormula CellCert.CellEnergy
open CellCert.CellCoordinates CellCalculus LocalField PlaneFlipFacts

theorem strip_null (c o lo hi : ℝ) (wt : ℝ → ℝ) (F dF : ℝ × ℝ → ℂ) (t : ℝ → ℝ) (h : ¬ lo < hi) :
    heightStripMoment c o lo hi wt F dF t = 0 := by
  unfold heightStripMoment
  rw [setIntegral_measure_zero _ (volume_Icc_prod_null_of_not_lt h _), mul_zero]

theorem corner_integrable {s : Set (ℝ × ℝ)} (hs : IsCompact s) {F Fr Fz Frz : ℝ × ℝ → ℂ}
    (hF : IntegrableOn F s) (hFr : IntegrableOn Fr s) (hFz : IntegrableOn Fz s) (hFrz : IntegrableOn Frz s)
    (cr orr cz oz : ℝ) : IntegrableOn (CellCert.CellFormula.cornerTerm cr orr cz oz F Fr Fz Frz) s := by
  have cr1 : Continuous (fun p : ℝ × ℝ => (((p.1 - orr) / (cr - orr) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_fst.sub continuous_const).div_const _)
  have cz1 : Continuous (fun p : ℝ × ℝ => (((p.2 - oz) / (cz - oz) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_snd.sub continuous_const).div_const _)
  exact (((hF.continuousOn_mul continuousOn_const hs).add
    (hFz.continuousOn_mul (continuous_const.mul cz1).continuousOn hs)).add
    (hFr.continuousOn_mul (cr1.mul continuous_const).continuousOn hs)).add
    (hFrz.continuousOn_mul (cr1.mul cz1).continuousOn hs)

theorem labelHarmonic_even (m : ℕ) {ν : ℤ} (hν : Even ν) : labelHarmonic m (harmonicMode ν 0) = (ν, 0) := by
  obtain ⟨r, rfl⟩ := hν
  unfold labelHarmonic labelTime labelAzimuth harmonicMode
  ext
  · show 2 * ((0 + (r + r)) / 2) - 0 = r + r
    omega
  · simp

/-- If `HarmonicLiftStatement` holds, the cosine and sine harmonics of even index `ν` of a periodic
field of second order are local fields of second order. For almost every point with `r > 0`, the
modes of index `(ν, 0)` of `v`, `G`, `H` are then the angular modes of order zero of the cosine
harmonic plus `i` times those of the sine harmonic. -/
theorem lift_even (hL : HarmonicLiftStatement) (m : ℕ) {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    (hv : IsPeriodicSecondOrder v G H) {ν : ℤ} (hν : Even ν) :
    IsLocalSecondOrderField (harmonicCos ν v) (harmonicCos ν G) (harmonicCos ν H) ∧
    IsLocalSecondOrderField (harmonicSin ν v) (harmonicSin ν G) (harmonicSin ν H) ∧
    ∀ᵐ p : ℝ × ℝ ∂volume, 0 < p.1 →
      (∀ a, SideTrace.planeVelocity (ν, 0) v a p
          = modeVec m 0 (harmonicCos ν v) p.1 p.2 a + Complex.I * modeVec m 0 (harmonicSin ν v) p.1 p.2 a) ∧
      (∀ a b, SideTrace.planeGrad (ν, 0) G a b p
          = gradMode m 0 (harmonicCos ν G) a b p + Complex.I * gradMode m 0 (harmonicSin ν G) a b p) ∧
      (∀ a b c, planeSlope (ν, 0) H a b c p
          = modeThird m 0 (harmonicCos ν H) a b c p + Complex.I * modeThird m 0 (harmonicSin ν H) a b c p) := by
  obtain ⟨hc, hs, hae⟩ := hL m v G H hv ν
  have hl := labelHarmonic_even m hν
  refine ⟨hc, hs, ?_⟩
  filter_upwards [hae 0 (by rwa [zero_add])] with p hp hpos
  obtain ⟨e1, e2, e3⟩ := hp hpos
  refine ⟨fun a => ?_, fun a b => ?_, fun a b c => ?_⟩
  · rw [← e1 a]
    simp only [SideTrace.planeVelocity, velAt, labelVel, hl]
  · rw [← e2 a b]
    simp only [SideTrace.planeGrad, gradAt, labelGrad, hl]
  · rw [← e3 a b c]
    simp only [planeSlope, slopeAt, labelHess, hl]

end PlaneOdd.Internal

end CertCell

end Breakdown
