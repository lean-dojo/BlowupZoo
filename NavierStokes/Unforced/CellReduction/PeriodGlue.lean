/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CellReduction.ReductionStatements
public import PDE.Analysis.ENNReal.Basic
public import PDE.Analysis.Lp.Functions
public import PDE.Analysis.MeasureTheory.Integral

/-!
# Four integral inequalities that turn bounds for pieces into bounds over a period

The bridges of the cell layer estimate a term at each time, or piece by piece, and need the estimate
over a period. `Breakdown.CertReduction.periodGlue` proves the four inequalities that do this: the
triangle inequality in `L²` for a sum, two bounds of a pairing by the integral of the product of the
norms, and the integration in time of a bound that holds at almost every time.
`NavierStokes.Unforced.CellReduction.ReductionClosed` and
`NavierStokes.Unforced.CellReduction.CellLayerBreakdownClosed` use it.

## Motivation

The bridges of the cell layer estimate a term at each time, or piece by piece, and need the
estimate for the integral over a period. Which general inequalities do this? This module
proves the four that are used. It serves the bridges from the numbers of a cell system to the
clauses `gap_transfer`, `form_shift`, `frozen_form` and `adjoint_quadratic` of the extended
certificate (question `unforced`).

## The idea

All four are statements about integrals of nonnegative functions over `[0, 1] × ℝ³`, with
values in `[0, ∞]`. The sum bound is the triangle inequality in `L²`: if `0 ≤ F ≤ ∑ fₐ` and
`∫∫ fₐ² ≤ cₐ² E` for each `a`, then `∫∫ F² ≤ (∑ cₐ)² E`. The two pairing bounds say that the
absolute value of the integral of an inner product is at most the integral of the product of
the norms. The slice bound integrates in time an inequality that holds at almost every time.

## Main results

* **general lemma** `Breakdown.CertReduction.periodSumBound`: the proposition `PeriodSumBoundHolds`,
  the sum bound above, for finitely many measurable nonnegative `fₐ`, `cₐ ≥ 0` and `E ≥ 0`.
* **general lemma** `Breakdown.CertReduction.periodPairingBound`: the proposition
  `PeriodPairingBoundHolds`: if `∫∫ |F| |M| ≤ B` over a period, then
  `|periodPairing F M| ≤ B`.
* **general lemma** `Breakdown.CertReduction.stationaryPairingBound`: the proposition
  `StationaryPairingBoundHolds`: the same for two fields on `ℝ³`.
* **general lemma** `Breakdown.CertReduction.sliceIntegrate`: the proposition `SliceIntegrateHolds`:
  if `∫ f(σ, ·) ≤ c ∫ h(σ, ·)` for almost every `σ`, then the integrals over a period satisfy the
  same inequality.
* **general lemma** `Breakdown.CertReduction.periodGlue`: the four together (`PeriodGlueHolds`).

There are 3 further lemmas.

## Relations

The propositions are stated in `NavierStokes.Unforced.CellReduction.ReductionStatements`;
`Breakdown.periodLIntegral` and `Breakdown.periodPairing` are the integrals over a period.
`Breakdown.CertReduction.periodGlue` is used in
`NavierStokes.Unforced.CellReduction.ReductionClosed`, and
`NavierStokes.Unforced.CellReduction.CellLayerBreakdownClosed` passes it to
`Breakdown.CertReduction.adjointQuadTerm_of` and to the bridge for the clause
`adjoint_quadratic`.

The module uses the shared lemmas `PDE.Analysis.lintegral_ofReal_sq_eq_sq_eLpNorm_two` of
`PDE.Analysis.Lp.Functions`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertReduction

namespace Internal

theorem ofReal_abs_integral_inner_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (F M : α → Space) :
    ENNReal.ofReal |∫ x, inner ℝ (F x) (M x) ∂μ| ≤ ∫⁻ x, ENNReal.ofReal (‖F x‖ * ‖M x‖) ∂μ := by
  refine (ofReal_abs_integral_le μ _).trans (lintegral_mono fun x => ?_)
  exact ENNReal.ofReal_le_ofReal (abs_real_inner_le_norm _ _)

end Internal

open Internal

/-- The proposition `PeriodSumBoundHolds`: if `0 ≤ F ≤ ∑ₐ fₐ` and `∫∫ fₐ² ≤ cₐ² E` over a period for
each `a`, then `∫∫ F² ≤ (∑ₐ cₐ)² E` over a period. Here the `fₐ` are finitely many measurable
nonnegative functions, `cₐ ≥ 0` and `E ≥ 0`. -/
theorem periodSumBound : PeriodSumBoundHolds := by
  intro n F f c E hE hc hmeas hf hF hFle hbound
  set μ : Measure (ℝ × Space) := (volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume with hμdef
  have hμ : μ = (volume : Measure (ℝ × Space)).restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
    rw [hμdef, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  set φ : Fin n → ℝ × Space → ℝ := fun a z => f a z.1 z.2 with hφdef
  have hφm : ∀ a, AEMeasurable (φ a) μ := fun a => by rw [hμ]; exact (hmeas a).restrict
  set S : ℝ × Space → ℝ := fun z => ∑ a, φ a z with hSdef
  have hS0 : ∀ z, 0 ≤ S z := fun z => Finset.sum_nonneg fun a _ => hf a z.1 z.2
  have hSm : AEMeasurable S μ := Finset.aemeasurable_fun_sum Finset.univ (fun a _ => hφm a)
  have step1 : periodLIntegral (fun σ y => F σ y ^ 2) ≤
      periodLIntegral (fun σ y => (∑ a, f a σ y) ^ 2) := by
    refine lintegral_mono fun σ => lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
    exact pow_le_pow_left₀ (hF σ y) (hFle σ y) 2
  have step2 : periodLIntegral (fun σ y => (∑ a, f a σ y) ^ 2) =
      ∫⁻ z, ENNReal.ofReal (S z ^ 2) ∂μ := by
    rw [hμdef, lintegral_prod _ ((hSm.pow_const 2).ennreal_ofReal)]
    rfl
  have step3 : ∫⁻ z, ENNReal.ofReal (S z ^ 2) ∂μ = eLpNorm S 2 μ ^ 2 :=
    lintegral_ofReal_sq_eq_sq_eLpNorm_two μ S hS0 hSm.aestronglyMeasurable
  have hSeq : S = ∑ a, φ a := by
    funext z
    simp [hSdef, Finset.sum_apply]
  have step4 : eLpNorm S 2 μ ≤ ∑ a, eLpNorm (φ a) 2 μ := by
    rw [hSeq]
    exact eLpNorm_sum_le (by norm_num)
  have step5 : ∀ a, eLpNorm (φ a) 2 μ ≤ ENNReal.ofReal (c a * Real.sqrt E) := by
    intro a
    refine le_ofReal_of_sq_le (mul_nonneg (hc a) (Real.sqrt_nonneg E)) ?_
    rw [← lintegral_ofReal_sq_eq_sq_eLpNorm_two μ (φ a) (fun z => hf a z.1 z.2) (hφm a).aestronglyMeasurable,
      mul_pow, Real.sq_sqrt hE]
    refine le_trans ?_ (hbound a)
    exact lintegral_prod_le (fun z => ENNReal.ofReal (φ a z ^ 2))
  have step6 : ∑ a, eLpNorm (φ a) 2 μ ≤ ENNReal.ofReal ((∑ a, c a) * Real.sqrt E) := by
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg
      (fun a _ => mul_nonneg (hc a) (Real.sqrt_nonneg E))]
    exact Finset.sum_le_sum fun a _ => step5 a
  have hsum0 : 0 ≤ (∑ a, c a) * Real.sqrt E :=
    mul_nonneg (Finset.sum_nonneg fun a _ => hc a) (Real.sqrt_nonneg E)
  calc periodLIntegral (fun σ y => F σ y ^ 2)
      ≤ periodLIntegral (fun σ y => (∑ a, f a σ y) ^ 2) := step1
    _ = eLpNorm S 2 μ ^ 2 := by rw [step2, step3]
    _ ≤ ENNReal.ofReal ((∑ a, c a) * Real.sqrt E) ^ 2 := by
        gcongr
        exact step4.trans step6
    _ = ENNReal.ofReal ((∑ a, c a) ^ 2 * E) := by
        rw [← ENNReal.ofReal_pow hsum0, mul_pow, Real.sq_sqrt hE]

/-- The proposition `PeriodPairingBoundHolds`: if `∫∫ |F| |M| ≤ B` over a period, then
`|periodPairing F M| ≤ B`. -/
theorem periodPairingBound : PeriodPairingBoundHolds := by
  intro F M B hB h
  have hin : ∀ σ, ENNReal.ofReal |∫ y, inner ℝ (F σ y) (M σ y)| ≤
      ∫⁻ y, ENNReal.ofReal (‖F σ y‖ * ‖M σ y‖) := fun σ =>
    ofReal_abs_integral_inner_le volume (F σ) (M σ)
  have hout := ofReal_abs_integral_le (volume.restrict (Set.Icc (0 : ℝ) 1))
    (fun σ => ∫ y, inner ℝ (F σ y) (M σ y))
  have htot : ENNReal.ofReal |periodPairing F M| ≤ ENNReal.ofReal B :=
    hout.trans ((lintegral_mono fun σ => hin σ).trans h)
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp htot

/-- The proposition `StationaryPairingBoundHolds`: for two fields `F`, `M` on `ℝ³` and `B ≥ 0`, if
`∫ |F| |M| ≤ B`, then `|∫ F · M| ≤ B`. -/
theorem stationaryPairingBound : StationaryPairingBoundHolds := by
  intro F M B hB h
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp ((ofReal_abs_integral_inner_le volume F M).trans h)

/-- The proposition `SliceIntegrateHolds`: if `c ≥ 0` and `∫ f(σ, ·) ≤ c ∫ h(σ, ·)` for almost every
`σ`, then `∫∫ f ≤ c ∫∫ h` over a period. All integrals are those of the positive parts, with values
in `[0, ∞]`. -/
theorem sliceIntegrate : SliceIntegrateHolds := by
  intro f h c hc hae
  unfold periodLIntegral
  calc (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (f σ y))
      ≤ ∫⁻ σ in Set.Icc (0 : ℝ) 1, ENNReal.ofReal c * ∫⁻ y, ENNReal.ofReal (h σ y) :=
        lintegral_mono_ae (ae_restrict_of_ae hae)
    _ = ENNReal.ofReal c * ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (h σ y) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The four period inequalities together (`PeriodGlueHolds`). They are `PeriodSumBoundHolds`,
`PeriodPairingBoundHolds`, `StationaryPairingBoundHolds` and `SliceIntegrateHolds`: the triangle
inequality in `L²` for a sum, two bounds of a pairing by the integral of the product of the norms,
and the integration in time of a bound that holds at almost every time. -/
theorem periodGlue : PeriodGlueHolds :=
  ⟨periodSumBound, periodPairingBound, stationaryPairingBound, sliceIntegrate⟩

end CertReduction

end Breakdown
