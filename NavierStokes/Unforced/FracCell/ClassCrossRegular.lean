/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.SharpYClassCrossSt
public import NavierStokes.Unforced.FracCell.SharpModeExpansionRegular

/-!
# Integrability of the cross terms of a cell between low parts and remainders

## Motivation

The bound of one cell splits each angular mode of a perturbation into a low part, a polynomial
on the rectangle of the cell, and a remainder. The terms that couple low parts with remainders
are integrated over the rectangle with the weight `r`. Do these integrals exist? This module
proves the integrability that the comparison of the integrals needs. It serves the analogue
with fractional dissipation, in the bound of one cell (question `unforced`).

## The idea

Fix a cell with rectangle `K.rect` in the half plane `(r, z)` and an admissible field. For a
resolved mode `n` the low part is the projection of the gradient mode and of the velocity mode
on polynomials; for a mode `n'` the remainder is the mode minus its low part. The cross density
`classCrossDensity T n n'` is the real part of the two wave pairings between the low part of
mode `n` and the remainder of mode `n'`, set to zero when `n'` is not in the set `T`. Its
integrability with the weight `r` comes from the integrability of the weighted cross pairing.
The class loss of a low part is a sum of products of a bounded measurable function (a
deviation bound of the class) and a continuous function (a square of polynomials) on a compact
rectangle, so it is integrable.

## Main results

* **all** `Breakdown.CellCert.CellAnalysis.classCrossRegular_holds`: the proposition
  `ClassCrossRegularStatement`. For `1 < α < 5/4`, form data, cell data of a cell with an
  axisymmetric weight and an admissible field: for every resolved `n` and every `n'` the
  function `r · classCrossDensity T n n'`, with `T` the complement of the resolved and band
  modes, is integrable on the rectangle; and for every resolved `n` and every class `i` the
  function `r ·` (class loss of the low part of mode `n`) is integrable on the rectangle.
* **all** `Breakdown.CellCert.CellAnalysis.ClassCrossRegular.Internal.cross_int`: the first
  integrability for every set `T` of modes, from form data, a cell box and a field of second
  order.
* **all** `Breakdown.CellCert.CellAnalysis.ClassCrossRegular.Internal.loss_int`: the second
  integrability, from cell data, for every mode `n` and every class `i`.

## Relations

The proposition `Breakdown.CellCert.CellAnalysis.ClassCrossRegularStatement` and the cross
density are defined in `NavierStokes.Unforced.FracCell.SharpYClassCrossSt`. The proof uses the
integrability of the weighted cross pairing from
`NavierStokes.Unforced.FracCell.SharpModeExpansionRegular` and the continuity of the polynomial
projections from `NavierStokes.Unforced.FracCell.SharpYDensityRegular`. The result is used by
`NavierStokes.Unforced.FracCell.SharpYClassCrossAe`, for the bound of the cross terms of a
cell.

## What stays open

Nothing: the integrability is proved for all cell data. That the deviation bounds of the
classes are measurable and bounded is a clause of the cell data, which a cell system supplies.
-/

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace Breakdown.CellCert.CellAnalysis.ClassCrossRegular.Internal

open SteadyCert Assembly SharpParts ModeExpansionParts
open Breakdown.CellCert.CellAnalysis.LowEntry.Internal
open Breakdown.CellCert.CellAnalysis.SharpYDensityRegular.Internal
open Breakdown.CellCert.CellAnalysis.SharpModeExpansionRegular.Internal

variable {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (x : FieldTuple k)

theorem cross_int (α : ℝ) (hc : IsFormData α c) (hK : IsCellBox K)
    (hs : IsSecondOrderField c.order x.1 x.2.1 x.2.2.1) (T : Set ℤ) (n n' : ℤ) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 * classCrossDensity c K S x T n n' p) K.rect := by
  classical
  by_cases hT : n' ∈ T
  · refine (wt_re K (cross_wt c K S x α hc hK hs n n')).congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [classCrossDensity, ite_eq_left hT, crossPair, lowSharpPair, sharpLowPair]
  · refine (integrableOn_zero (s := K.rect) (μ := volume)).congr (Filter.Eventually.of_forall fun p => ?_)
    simp [classCrossDensity, hT]

theorem loss_int {α : ℝ} {B : CellBases} {Cl : CellClasses} {slots : ℕ} {R : CellRows N slots k}
    (hd : IsCellData α c K S B Cl R) (n : ℤ) (i : Fin Cl.count) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 * Cl.classLoss S.splitLength i p
      (K.lowStrainAt c.order n S.degHigh x.2.1 p) (K.lowVelocityAt c.order n S.degHigh x.1 p)) K.rect := by
  obtain ⟨hm1, hm2, -, -, C, hC⟩ := hd.class_regular i
  have hls : Continuous (fun p => K.lowStrainAt c.order n S.degHigh x.2.1 p) :=
    continuous_pi fun a => continuous_pi fun b => by
      simpa only [CellBox.lowStrainAt, CellBox.lowStrain] using
        proj_cont K S.degHigh S.degHigh (gradMode c.order n x.2.1 a b)
  have hlv : Continuous (fun p => K.lowVelocityAt c.order n S.degHigh x.1 p) :=
    continuous_pi fun a => by
      simpa only [CellBox.lowVelocityAt, CellBox.lowVelocity] using
        proj_cont K (S.degHigh - 1) (S.degHigh - 1) (fun p => modeVec c.order n x.1 p.1 p.2 a)
  have hc1 : Continuous (fun p : ℝ × ℝ => p.1 * curlSq (K.lowStrainAt c.order n S.degHigh x.2.1 p)) :=
    continuous_fst.mul (continuous_curlSq.comp hls)
  have hc2 : Continuous (fun p : ℝ × ℝ => p.1 * (S.splitLength * sumSq (K.lowStrainAt c.order n S.degHigh x.2.1 p)
      + vecSq (K.lowVelocityAt c.order n S.degHigh x.1 p) / S.splitLength)) :=
    continuous_fst.mul ((continuous_const.mul (continuous_sumSq.comp hls)).add
      ((continuous_vecSq.comp hlv).div_const _))
  have hb1 : ∀ᵐ p ∂(volume.restrict K.rect), ‖Cl.strainDev i p‖ ≤ C :=
    (ae_restrict_iff' (rect_meas K)).2 (Filter.Eventually.of_forall fun p hp => by
      rw [Real.norm_eq_abs]; exact (hC p hp).1)
  have hb2 : ∀ᵐ p ∂(volume.restrict K.rect), ‖Cl.gradDev i p‖ ≤ C :=
    (ae_restrict_iff' (rect_meas K)).2 (Filter.Eventually.of_forall fun p hp => by
      rw [Real.norm_eq_abs]; exact (hC p hp).2.1)
  have i1 : IntegrableOn (fun p : ℝ × ℝ => Cl.strainDev i p *
      (p.1 * curlSq (K.lowStrainAt c.order n S.degHigh x.2.1 p))) K.rect :=
    Integrable.bdd_mul (hc1.continuousOn.integrableOn_compact (rect_compact K)) hm1.aestronglyMeasurable hb1
  have i2 : IntegrableOn (fun p : ℝ × ℝ => Cl.gradDev i p *
      (p.1 * (S.splitLength * sumSq (K.lowStrainAt c.order n S.degHigh x.2.1 p)
        + vecSq (K.lowVelocityAt c.order n S.degHigh x.1 p) / S.splitLength))) K.rect :=
    Integrable.bdd_mul (hc2.continuousOn.integrableOn_compact (rect_compact K)) hm2.aestronglyMeasurable hb2
  refine (i1.add (i2.const_mul ((1 / 2) * Exterior.traceFreeConst))).congr
    (Filter.Eventually.of_forall fun p => ?_)
  simp only [Pi.add_apply, CellClasses.classLoss]
  ring

end Breakdown.CellCert.CellAnalysis.ClassCrossRegular.Internal

namespace Breakdown.CellCert.CellAnalysis

open ClassCrossRegular.Internal

theorem classCrossRegular_holds : ClassCrossRegularStatement := by
  intro α _ _ k N c hc K S B Cl slots R hd _ x hx
  have hK := hd.box
  have hs : SteadyCert.IsSecondOrderField c.order x.1 x.2.1 x.2.2.1 := hx.1
  exact ⟨fun n _ n' => cross_int c K S x α hc hK hs _ n n', fun n _ i => loss_int c K S x hd n i⟩

end Breakdown.CellCert.CellAnalysis
