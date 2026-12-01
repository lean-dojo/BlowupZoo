/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.SharpModeExpansionRegular
public import NavierStokes.Unforced.FracCell.SharpDensityModeSeries

/-!
# The angular modes of the second derivative have summable energy on a cell

## Motivation

The mode expansion of a cell writes the energy of the second derivative of a perturbation as a
series over the angular modes. Does the series of the integrals over the rectangle converge?
This module proves it. It serves the analogue with fractional dissipation, in the bound of one
cell (question `unforced`).

## The idea

Let `H` be the weak second derivative of a field of second order with symmetry of order
`m ≥ 1`. On the circle through `(r, z)` each of the 27 components of `H` in the moving frame is
a function of the angle, and `secondModeSq m n H` is the sum of the squares of their Fourier
coefficients at the frequency `n m`. The inequality of Bessel bounds the sum over `n` by
`(2π)⁻¹ ∫ |H(r, θ, z)|² dθ` for each component. On the rectangle `r ≤ (1 + r₂) · lineWeight(r)`,
where the line weight is `r` for a cell on the axis and `1` otherwise. Integration over the
rectangle in cylinder coordinates bounds every partial sum by a constant times `∫ |H|²` over
`ℝ³`, which is finite. A series of nonnegative terms with bounded partial sums converges.

## Main results

* **all** `Breakdown.CellCert.CellAnalysis.thirdSeries_holds`: the proposition
  `ThirdSeriesStatement`. For every cell box `K`, every `m ≥ 1` and every field of second order
  `(v, G, H)` of order `m`, the series `∑ₙ ∫ r · secondModeSq m n H` over `K.rect` converges.
* **all** `Breakdown.CellCert.CellAnalysis.SharpMxThirdSeries.Internal.third_holds`: the same
  statement with the hypotheses as arguments.
* **general lemma** `Breakdown.CellCert.CellAnalysis.SharpMxThirdSeries.Internal.radius_le`: on the
  rectangle of a cell box, `r ≤ (1 + r₂) · lineWeight(r)`.
* **general lemma** `Breakdown.CellCert.CellAnalysis.SharpMxThirdSeries.Internal.second_enorm`:
  `secondModeSq` as a sum of 27 squared norms with values in `[0, ∞]`.

## Relations

`Breakdown.CellCert.CellAnalysis.ThirdSeriesStatement` is defined in
`NavierStokes.Unforced.FracCell.SharpModeExpansionRegular`. The proof uses the bound of Bessel
for the modes of the second derivative and a summability criterion from
`NavierStokes.Unforced.FracCell.SharpDensityModeSeries`.
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly` uses the result for the regularity of the
mode expansion.

## What stays open

Nothing: the statement is proved for every cell box and every field of second order.
-/

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown.CellCert.CellAnalysis.SharpMxThirdSeries.Internal

open SteadyCert Assembly
open Breakdown.CellCert.CellAnalysis.LowEntry.Internal
open Breakdown.CellCert.CellAnalysis.ModeGradSquare.Internal
open Breakdown.CellCert.CellAnalysis.SharpDensityModeSeries.Internal
open Breakdown.CellCert.CellAnalysis.SharpModeExpansionRegular.Internal

theorem radius_le (K : CellBox) (hK : IsCellBox K) {p : ℝ × ℝ} (hp : p ∈ K.rect) :
    p.1 ≤ (1 + K.r₂) * K.lineWeight p.1 := by
  have h1 : 0 ≤ p.1 := hK.r_order.1.trans hp.1.1
  have h2 : p.1 ≤ K.r₂ := hp.1.2
  by_cases h : K.r₁ = 0
  · simp only [CellBox.lineWeight, h, ite_true]
    nlinarith
  · simp only [CellBox.lineWeight, h, ite_false]
    linarith

theorem second_enorm (m : ℕ) (n : ℤ) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (p : ℝ × ℝ) :
    ENNReal.ofReal (secondModeSq m n H p) =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ‖modeThird m n H a b c p‖ₑ ^ 2 := by
  unfold secondModeSq
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  simp only [sq_enorm]

theorem third_holds (K : CellBox) (hK : IsCellBox K) {m : ℕ} (hm : 1 ≤ m) {v : Space → Space}
    {G : Space → (Space →L[ℝ] Space)} {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    (hs : IsSecondOrderField m v G H) :
    Summable (fun n : ℤ => ∫ p in K.rect, p.1 * secondModeSq m n H p) := by
  have hr2 : 0 ≤ 1 + K.r₂ := by linarith [hK.r_order.1, hK.r_order.2]
  have hH2 : MemLp H 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hs.measurable_second).2 ((hs.second_two.const_mul 9).mono'
      ((hs.measurable_second.norm.aemeasurable.pow_const 2).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact ModeSquareIntegrable.Internal.bil_norm_sq_le (H y)
  have fH : ∫⁻ y, ‖H y‖ₑ ^ 2 < ⊤ := by
    have hi := ((memLp_two_iff_integrable_sq_norm hs.measurable_second).1 hH2).2
    unfold HasFiniteIntegral at hi
    simpa only [eNorm_pow, eNorm_norm] using hi
  have hg : AEMeasurable (fun y => ‖H y‖ₑ ^ 2) volume := hs.measurable_second.eNorm.pow_const 2
  have hD : ENNReal.ofReal (1 + K.r₂) * (27 * ENNReal.ofReal (1 / (2 * π))) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
  refine summable_of_bound K (fun n p => p.1 * secondModeSq m n H p) (fun n => second_int hK hs n)
    (fun n p hp => mul_nonneg (hK.r_order.1.trans hp.1.1) (second_nonneg m n H p))
    (fun p => ENNReal.ofReal (K.lineWeight p.1) *
      (ENNReal.ofReal (1 + K.r₂) * (27 * ENNReal.ofReal (1 / (2 * π))) *
        ∫⁻ θ in Ioo (-π) π, (fun y => ‖H y‖ₑ ^ 2) (cylPoint p.1 θ p.2)))
    (fin_bound K hK _ hg fH _ hD) fun S => ?_
  refine ae_restrict_of_forall_mem (rect_meas K) fun p hp => ?_
  obtain ⟨C, hC0, hw⟩ := weight_le K hK
  have hw0 : 0 ≤ K.lineWeight p.1 := (hw p hp).1
  set E := ∫⁻ θ in Ioo (-π) π, ‖H (cylPoint p.1 θ p.2)‖ₑ ^ 2 with hE
  calc ∑ n ∈ S, ENNReal.ofReal (p.1 * secondModeSq m n H p)
      ≤ ∑ n ∈ S, ENNReal.ofReal ((1 + K.r₂) * K.lineWeight p.1) * ENNReal.ofReal (secondModeSq m n H p) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (radius_le K hK hp) (second_nonneg m n H p))
    _ = ENNReal.ofReal (K.lineWeight p.1) * (ENNReal.ofReal (1 + K.r₂) *
          ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ n ∈ S, ‖modeThird m n H a b c p‖ₑ ^ 2) := by
        simp only [second_enorm]
        rw [← Finset.mul_sum, ENNReal.ofReal_mul hr2, mul_comm (ENNReal.ofReal (1 + K.r₂)), mul_assoc]
        congr 2
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ ≤ ENNReal.ofReal (K.lineWeight p.1) * (ENNReal.ofReal (1 + K.r₂) *
          ∑ _a : Fin 3, ∑ _b : Fin 3, ∑ _c : Fin 3, ENNReal.ofReal (1 / (2 * π)) * E) := by
        gcongr with a _ b _ c _
        exact mt_sum hm S H a b c p
    _ = ENNReal.ofReal (K.lineWeight p.1) *
          (ENNReal.ofReal (1 + K.r₂) * (27 * ENNReal.ofReal (1 / (2 * π))) * E) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end Breakdown.CellCert.CellAnalysis.SharpMxThirdSeries.Internal

namespace Breakdown.CellCert.CellAnalysis

theorem thirdSeries_holds : ThirdSeriesStatement := by
  intro K hK m hm v G H hs
  exact SharpMxThirdSeries.Internal.third_holds K hK hm hs

end Breakdown.CellCert.CellAnalysis
