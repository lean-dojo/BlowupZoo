/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.SharpYChargeSt

/-!
# The wave pairings between the remainders dominate minus the supremum loss

## Motivation

The pairings between the remainders of the modes of a cell are not seen by any finite matrix.
The bound of one cell needs their integral bounded from below by minus the integral of a
pointwise loss: `-supSum ≤ sharpSharp` (`SharpSupremumStatement`). This module derives the
integrated inequality from the inequality at a point and two regularity statements. It serves
the analogue with fractional dissipation, in the bound of one cell (question `unforced`); the
cell layer of the unforced equations uses its definitions too.

## The idea

`sharpSharp` is the integral over the rectangle of `r · Re waveSum(p)`, where `waveSum(p)` is
the double sum over the modes of the wave pairings of the remainders at `p`. `supSum` is the
sum over the modes of the integrals of `r · supDensity n`. If each of these functions is
integrable and the integrals of the absolute values are summable, the sum and the integral can
be exchanged: `supSum = ∫ ∑ₙ r · supDensity n`. At almost every point the squares of the
remainders are summable, and there `-∑ₙ supDensity n p ≤ Re waveSum(p)`. Multiplication by
`r ≥ 0` and integration give the statement.

## Main results

* **all** `Breakdown.CellCert.CellAnalysis.sharpSupremum_of`: `SharpCircleSquareStatement`,
  `SharpCircleBoundStatement` and `SharpSupremumRegularStatement` imply
  `SharpSupremumStatement`.
* **definition** `Breakdown.CellCert.CellAnalysis.SharpSupremumParts.waveSum`: the double sum
  of the wave pairings of the remainders at a point.
* **definition** `Breakdown.CellCert.CellAnalysis.SharpCircleSquareStatement`: at almost every
  point of the rectangle the series `∑ₙ sumSq(sharpGrad n p)` and `∑ₙ vecSq(sharpVel n p)`
  converge.
* **definition** `Breakdown.CellCert.CellAnalysis.SharpCircleBoundStatement`: at almost every
  point of the rectangle, if the two series converge then
  `-∑ₙ supDensity n p ≤ Re waveSum(p)`.
* **definition** `Breakdown.CellCert.CellAnalysis.SharpSupremumRegularStatement`: each
  `r · supDensity n` is integrable on the rectangle, the integrals of their absolute values
  are summable, and `r · Re waveSum` is integrable.

All four propositions have the hypotheses `1 < α < 5/4`, form data, cell data of a cell with
an axisymmetric weight and an admissible field. The module has 1 private lemma.

## Relations

`Breakdown.CellCert.CellAnalysis.SharpSupremumStatement` and `supDensity` are defined in
`NavierStokes.Unforced.FracCell.SharpYChargeSt`. The hypotheses are proved in
`NavierStokes.Unforced.FracCell.SharpSupremumRegular` and
`NavierStokes.Unforced.FracCell.SharpCircleBound`.
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly` applies `sharpSupremum_of`.

## What stays open

The three statements are hypotheses here. The inequality at a point,
`SharpCircleBoundStatement`, is proved in `NavierStokes.Unforced.FracCell.SharpCircleBound`
from further statements.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellAnalysis

open SteadyCert Assembly SharpParts

namespace SharpSupremumParts

variable {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (x : FieldTuple k)

def waveSum (p : ℝ × ℝ) : ℂ :=
  ∑' n : ℤ, ∑' n' : ℤ,
    pairWave c n n' p (sharpGrad c K S x n p) (sharpVel c K S x n p) (sharpGrad c K S x n' p) (sharpVel c K S x n' p)

end SharpSupremumParts

open SharpSupremumParts

def SharpCircleSquareStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (K : CellBox) (S : CellScalars) (B : CellBases) (Cl : CellClasses) {slots : ℕ}
      (R : CellRows N slots k), IsCellData α c K S B Cl R → IsAxisymmetricWeight c K →
    ∀ x : FieldTuple k, IsAdmissible c x →
      ∀ᵐ p ∂(volume.restrict K.rect), Summable (fun n : ℤ => sumSq (sharpGrad c K S x n p)) ∧
        Summable (fun n : ℤ => vecSq (sharpVel c K S x n p))

def SharpCircleBoundStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (K : CellBox) (S : CellScalars) (B : CellBases) (Cl : CellClasses) {slots : ℕ}
      (R : CellRows N slots k), IsCellData α c K S B Cl R → IsAxisymmetricWeight c K →
    ∀ x : FieldTuple k, IsAdmissible c x →
      ∀ᵐ p ∂(volume.restrict K.rect), Summable (fun n : ℤ => sumSq (sharpGrad c K S x n p)) →
        Summable (fun n : ℤ => vecSq (sharpVel c K S x n p)) →
        -(∑' n : ℤ, supDensity c K S x n p) ≤ (waveSum c K S x p).re

def SharpSupremumRegularStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (K : CellBox) (S : CellScalars) (B : CellBases) (Cl : CellClasses) {slots : ℕ}
      (R : CellRows N slots k), IsCellData α c K S B Cl R → IsAxisymmetricWeight c K →
    ∀ x : FieldTuple k, IsAdmissible c x →
      (∀ n : ℤ, IntegrableOn (fun p : ℝ × ℝ => p.1 * supDensity c K S x n p) K.rect) ∧
      Summable (fun n : ℤ => ∫ p in K.rect, ‖p.1 * supDensity c K S x n p‖) ∧
      IntegrableOn (fun p : ℝ × ℝ => p.1 * (waveSum c K S x p).re) K.rect

namespace SharpSupremumParts

private theorem integrable_tsum_of {μ : Measure (ℝ × ℝ)} {F : ℤ → ℝ × ℝ → ℝ}
    (hF : ∀ i, Integrable (F i) μ) (hs : Summable fun i => ∫ a, ‖F i a‖ ∂μ) :
    Integrable (fun a => ∑' i, F i a) μ := by
  have hlin : ∀ i, ∫⁻ a, ‖F i a‖ₑ ∂μ = ENNReal.ofReal (∫ a, ‖F i a‖ ∂μ) := fun i =>
    (ofReal_integral_norm_eq_lintegral_eNorm (hF i)).symm
  have hm : ∀ i, AEMeasurable (fun a => ‖F i a‖ₑ) μ := fun i => (hF i).1.eNorm
  have hfin : ∫⁻ a, ∑' i, ‖F i a‖ₑ ∂μ ≠ ⊤ := by
    rw [lintegral_tsum hm]
    simp_rw [hlin]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg fun a => norm_nonneg _) hs]
    exact ENNReal.ofReal_ne_top
  have hae : ∀ᵐ a ∂μ, Summable fun i => F i a := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hfin] with a ha
    apply Summable.of_norm
    have h1 : (∑' i, ((‖F i a‖₊ : NNReal) : ENNReal)) ≠ ⊤ := ha.ne
    exact NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.1 h1)
  refine ⟨?_, ?_⟩
  · exact aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (fun s : Finset ℤ => Finset.aestronglyMeasurable_sum s fun i _ => (hF i).1)
      (hae.mono fun a ha => by
        simp only [Finset.sum_apply]
        exact ha.hasSum)
  · calc ∫⁻ a, ‖∑' i, F i a‖ₑ ∂μ ≤ ∫⁻ a, ∑' i, ‖F i a‖ₑ ∂μ :=
          lintegral_mono fun a => eNorm_tsum_le_tsum_eNorm
      _ < ⊤ := lt_top_iff_ne_top.2 hfin

end SharpSupremumParts

theorem sharpSupremum_of (hQ : SharpCircleSquareStatement) (hB : SharpCircleBoundStatement)
    (hR : SharpSupremumRegularStatement) : SharpSupremumStatement := by
  intro α h1 h2 k N c hc K S B Cl slots R hd hw x hx
  obtain ⟨hI, hS, hW⟩ := hR α h1 h2 c hc K S B Cl R hd hw x hx
  have hQ' := hQ α h1 h2 c hc K S B Cl R hd hw x hx
  have hB' := hB α h1 h2 c hc K S B Cl R hd hw x hx
  have hsum : supSum c K S x = ∫ p in K.rect, ∑' n : ℤ, p.1 * supDensity c K S x n p :=
    integral_tsum_of_summable_integral_norm hI hS
  have hF : IntegrableOn (fun p : ℝ × ℝ => ∑' n : ℤ, p.1 * supDensity c K S x n p) K.rect :=
    SharpSupremumParts.integrable_tsum_of hI hS
  have hrect : MeasurableSet K.rect := measurableSet_Icc.prod measurableSet_Icc
  have hr : ∀ᵐ p ∂(volume.restrict K.rect), 0 ≤ p.1 := by
    filter_upwards [ae_restrict_mem hrect] with p hp
    exact le_trans hd.box.r_order.1 hp.1.1
  show -supSum c K S x ≤ ∫ p in K.rect, p.1 * (waveSum c K S x p).re
  rw [hsum, ← integral_neg]
  refine integral_mono_ae hF.neg hW ?_
  filter_upwards [hr, hQ', hB'] with p hp0 hq hb
  have h3 := hb hq.1 hq.2
  show -(∑' n : ℤ, p.1 * supDensity c K S x n p) ≤ p.1 * (waveSum c K S x p).re
  rw [tsum_mul_left]
  nlinarith

end CellAnalysis

end CellCert

end Breakdown
