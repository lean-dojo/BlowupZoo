/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.VelocityTailSt
public import NavierStokes.Unforced.FracCell.LowEntry
public import Mathlib
public import PDE.Analysis.MeasureTheory.Integral

/-!
# Gradient modes are measurable and square integrable on a cell

For the energy bounds of a cell, the angular modes of the gradient of a field must be square
integrable on the rectangle of the cell. `Breakdown.CellCert.CellAnalysis.modeGradSquare` proves it:
for every cell box and every field of second order `(v, G, H)`, the mode `gradMode m n G a b` is
measurable on the rectangle and `lineWeight(r) ‖gradMode m n G a b‖²` is integrable on it. The proof
is the Cauchy inequality in the angle and the change to Cartesian coordinates.
`NavierStokes.Unforced.FracCell.ModeRadialPartsA` and
`NavierStokes.Unforced.FracCell.RadialAxisCross` use it.

## Motivation

The energy bounds of a cell are stated for the angular modes of the gradient of a field, as
functions on the rectangle of the cell in the half plane `(r, z)`. They need these modes to be
measurable and square integrable there, with the weight `lineWeight`. This module proves it.
It serves the analogue with fractional dissipation (question `unforced`), and the cell layer
of the unforced chain reaches it too.

## The idea

A mode is `1/(2π)` times an integral over the angle of a phase times a frame component of the
field at `cylPoint r θ z`. By the Cauchy inequality on `(-π, π)`, the square of the mode is at
most a constant times the angular integral of the squared norm of the field. Integrating in
`(r, z)` with the weight `r` and changing to Cartesian coordinates gives the integral of the
squared norm over `ℝ³`, which is finite for a gradient with `entrySq` integrable. On a cell
that does not touch the axis the weight `lineWeight` is `1`, which is at most `r / r₁`.
Measurability of the mode comes from the measurability of the field and Fubini.

## Main results

* **all** `Breakdown.CellCert.CellAnalysis.modeGradSquare`: `ModeGradSquareStatement` holds: for
  every cell box, every field of second order `(v, G, H)`, every `n` and all `a`, `b`, the mode
  `gradMode m n G a b` is almost everywhere strongly measurable on the rectangle and
  `lineWeight(r) ‖gradMode m n G a b‖²` is integrable on it.
* **general lemma** `Breakdown.CellCert.CellAnalysis.ModeGradSquare.Internal.gm_meas`,
  `Breakdown.CellCert.CellAnalysis.ModeGradSquare.Internal.gm_sq`: the two parts, for a
  measurable `G`, and for a measurable `G` with `entrySq G` integrable.

There is 1 further lemma, the same inequality for the integral of the norm.

## Relations

`Breakdown.CellCert.CellAnalysis.ModeGradSquareStatement` is defined in
`NavierStokes.Unforced.FracCell.VelocityTailSt`. The proof uses the change of variables
`Breakdown.CellCert.CellAnalysis.LowEntry.Internal.key`. The module is imported by modules of
`FracCell` and `CertCell`;
`modeGradSquare` is used, among others, by `NavierStokes.Unforced.FracCell.CellAnalysisAssembly`,
`NavierStokes.Unforced.FracCell.ModeRadialPartsA` and
`NavierStokes.Unforced.FracCell.RadialAxisCross`.

The module uses the shared lemmas `Breakdown.CellCert.CellAnalysis.kmeas` of
`NavierStokes.Unforced.FracCell.LowEntry`, and `Breakdown.CellCert.CellAnalysis.rect_le` of
`NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis`.

The module uses the shared lemmas `PDE.Analysis.sq_enorm_integral_le_mul_lintegral_sq` of
`PDE.Analysis.MeasureTheory.Integral`.

## What stays open

Nothing: the statement is proved for every field of second order.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown.CellCert.CellAnalysis.ModeGradSquare.Internal

open SteadyCert Assembly
open Breakdown.CellCert.CellAnalysis.LowEntry.Internal

theorem gm_meas (K : CellBox) (hK : IsCellBox K) (m : ℕ) (n : ℤ) {G : Space → (Space →L[ℝ] Space)}
    (hG : AEStronglyMeasurable G volume) (a b : Fin 3) :
    AEStronglyMeasurable (gradMode m n G a b) (volume.restrict K.rect) := by
  have hF := kmeas hG (gradKernel m n a b) (gradKernel_cont m n a b)
  have e : gradMode m n G a b = fun p =>
      (1 / (2 * π) : ℂ) * ∫ θ in Ioo (-π) π, gradKernel m n a b θ (G (cylPoint p.1 θ p.2)) :=
    funext fun p => gradMode_eq m n G a b p
  rw [e]
  exact (hF.mono_measure (rect_le K hK)).const_mul _

theorem gm_sq (K : CellBox) (hK : IsCellBox K) (m : ℕ) (n : ℤ) {G : Space → (Space →L[ℝ] Space)}
    (hG1 : AEStronglyMeasurable G volume) (hG2 : Integrable (fun y => entrySq (G y))) (a b : Fin 3) :
    IntegrableOn (fun p => K.lineWeight p.1 * ‖gradMode m n G a b p‖ ^ 2) K.rect := by
  have h2 : MemLp G 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hG1).2 ((hG2.const_mul 3).mono'
      ((hG1.norm.aemeasurable.pow_const 2).aestronglyMeasurable) (Filter.Eventually.of_forall fun y => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact SteadyCert.norm_sq_le (G y)
  refine ⟨(((lineWeight_cont K).comp continuous_fst).aestronglyMeasurable).mul
    ((gm_meas K hK m n hG1 a b).norm.pow 2), ?_⟩
  set g : Space → ENNReal := fun y => ‖G y‖ₑ ^ 2 with hg_def
  set C : ℝ := if K.r₁ = 0 then 1 else K.r₁⁻¹ with hC
  have hC0 : 0 ≤ C := by
    rw [hC]; split_ifs
    · norm_num
    · exact inv_nonneg.2 hK.r_order.1
  have hw : ∀ p ∈ K.rect, 0 ≤ K.lineWeight p.1 ∧ K.lineWeight p.1 ≤ C * p.1 := by
    intro p hp
    have h1 : K.r₁ ≤ p.1 := hp.1.1
    by_cases h : K.r₁ = 0
    · simp only [CellBox.lineWeight, hC, h, ite_true]
      constructor <;> linarith
    · have hr : 0 < K.r₁ := lt_of_le_of_ne hK.r_order.1 (Ne.symm h)
      simp only [CellBox.lineWeight, hC, h, ite_false]
      refine ⟨zero_le_one, ?_⟩
      rw [inv_mul_eq_div, le_div_iff₀ hr]
      linarith
  set c0 : ENNReal := ‖(1 / (2 * π) : ℂ)‖ₑ ^ 2 * ENNReal.ofReal (2 * π) with hc0
  have hc0t : ENNReal.ofReal C * c0 ≠ ⊤ := by
    rw [hc0]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top) ENNReal.ofReal_ne_top)
  have hpt : ∀ p ∈ K.rect, ‖K.lineWeight p.1 * ‖gradMode m n G a b p‖ ^ 2‖ₑ ≤
      ENNReal.ofReal C * c0 * (ENNReal.ofReal p.1 * ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2)) := by
    intro p hp
    obtain ⟨hw0, hw1⟩ := hw p hp
    have hw' : ‖K.lineWeight p.1‖ₑ ≤ ENNReal.ofReal C * ENNReal.ofReal p.1 := by
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hw0, ← ENNReal.ofReal_mul hC0]
      exact ENNReal.ofReal_le_ofReal hw1
    have hk : ∫⁻ θ in Ioo (-π) π, ‖gradKernel m n a b θ (G (cylPoint p.1 θ p.2))‖ₑ ^ 2 ≤
        ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2) := by
      refine lintegral_mono fun θ => pow_le_pow_left₀ (by positivity) ?_ 2
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (gradKernel_bound m n a b θ _)
    have hm : ‖gradMode m n G a b p‖ₑ ^ 2 ≤ c0 * ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2) := by
      rw [gradMode_eq, eNorm_mul, mul_pow, hc0, mul_assoc]
      exact mul_le_mul' le_rfl ((sq_enorm_integral_le_mul_lintegral_sq _).trans (mul_le_mul' le_rfl hk))
    rw [eNorm_mul, eNorm_pow, eNorm_norm]
    calc ‖K.lineWeight p.1‖ₑ * ‖gradMode m n G a b p‖ₑ ^ 2
        ≤ (ENNReal.ofReal C * ENNReal.ofReal p.1) * (c0 * ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2)) :=
          mul_le_mul' hw' hm
      _ = ENNReal.ofReal C * c0 * (ENNReal.ofReal p.1 * ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2)) := by ring
  have hgm : AEMeasurable g volume := hG1.eNorm.pow_const 2
  have hfin : ∫⁻ y, g y < ⊤ := by
    have hi := ((memLp_two_iff_integrable_sq_norm hG1).1 h2).2
    unfold HasFiniteIntegral at hi
    simpa only [eNorm_pow, eNorm_norm, hg_def] using hi
  have hint : ∫⁻ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), ENNReal.ofReal p.1 *
      ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2) = ∫⁻ y, g y := by
    rw [← key g, muU_def, lintegral_prod]
    · congr 1; funext p
      dsimp only
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rfl
    · exact (ENNReal.measurable_ofReal.comp measurable_fst.fst).aemeasurable.mul
        (hgm.comp_quasiMeasurePreserving (muU_def ▸ qmp))
  unfold HasFiniteIntegral
  refine lt_of_le_of_lt (b := ENNReal.ofReal C * c0 * ∫⁻ y, g y) ?_
    (ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hc0t) hfin)
  calc ∫⁻ p in K.rect, ‖K.lineWeight p.1 * ‖gradMode m n G a b p‖ ^ 2‖ₑ
      ≤ ∫⁻ p in K.rect, ENNReal.ofReal C * c0 *
          (ENNReal.ofReal p.1 * ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2)) :=
        setLIntegral_mono' (rect_meas K) hpt
    _ ≤ ∫⁻ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), ENNReal.ofReal C * c0 *
          (ENNReal.ofReal p.1 * ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2)) := lintegral_mono' (rect_le K hK) le_rfl
    _ = ENNReal.ofReal C * c0 * ∫⁻ y, g y := by rw [lintegral_const_mul' _ _ hc0t, hint]

end Breakdown.CellCert.CellAnalysis.ModeGradSquare.Internal

namespace Breakdown.CellCert.CellAnalysis

open ModeGradSquare.Internal in
theorem modeGradSquare : ModeGradSquareStatement := by
  intro K hK m v G H hs n a b
  exact ⟨gm_meas K hK m n hs.measurable_gradient a b, gm_sq K hK m n hs.measurable_gradient hs.gradient_two a b⟩

end Breakdown.CellCert.CellAnalysis
