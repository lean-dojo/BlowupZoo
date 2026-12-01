/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.ReductionStatements
public import NavierStokes.Unforced.Cert.StatementLemmas

/-!
# Sup bounds of a field by its energy, and the gradient part of the weighted energy

The energy with a constant weight `w₀ > 0` controls the sup of a field on `ℝ³`:
`|w|² ≤ s² (‖Δw‖² + w₀ ‖∇w‖²)` almost everywhere, with `L²` norms and `s² = 1/(4π √w₀)`.
`Breakdown.CertReduction.energyBounds_of` derives this bound for a profile field and for almost
every time slice of a perturbation, from `SliceSupNormHolds` and `PerturbationSliceHolds`. Its
conclusion `EnergyBoundsHolds` also bounds `w₀ ∫₀¹ ∫ |∇v|²` by the weighted energy, when the energy
integral is finite. `Breakdown.CertReduction.energyBoundsHolds_proof` in
`NavierStokes.Unforced.CellReduction.ReductionClosed` applies it.

## Motivation

The bridges of the folder bound products such as `|(∇δ) v|` with the supremum of `v`. For
that they need a bound of the supremum of a perturbation on a time slice, and of a profile
field, by the energy with the constant weight `w₀`. This module derives these bounds, and the
bound of `w₀ ∫₀¹ ∫ |∇v|²` by the weighted energy. It serves the cell chain, in the step from a
cell system to an extended certificate (question `unforced`).

## The idea

The slice sup norm statement gives `|w|² ≤ (1/2π) ‖∇w‖ ‖Δw‖` almost everywhere, with the `L²`
norms on `ℝ³`. Since `(1/2π) √a √b ≤ s² (b + w₀ a)` with `s² = 1/(4π √w₀)`, the square of
`supBoundFactor w₀`, this is at most `s² (‖Δw‖² + w₀ ‖∇w‖²)`. For a perturbation the bound
holds on almost every time slice. For the gradient part, `w₀ |∇v|² ≤ |Δv|² + w₀ |∇v|²`
pointwise, and this is integrated over the period.

## Main results

* **all** `Breakdown.CertReduction.energyBounds_of`: `SliceSupNormHolds` and
  `PerturbationSliceHolds` imply `EnergyBoundsHolds`, the conjunction of the three statements
  below.
* **all** `Breakdown.CertReduction.sliceEnergySup_of`: for a perturbation and `w₀ > 0`, for
  almost every `σ` and almost every `y`,
  `|v σ y|² ≤ (supBoundFactor w₀)² (∫ |trace (H σ)|² + w₀ ∫ matSq (G σ))`.
* **general lemma** `Breakdown.CertReduction.profileEnergySup_of`: for a profile field `(w, G, H)`
  and `w₀ > 0`, `|w y|² ≤ (supBoundFactor w₀)² stationaryEnergy w₀ G H` for almost every `y`.
* **general lemma** `Breakdown.CertReduction.periodGradientEnergy`: `PeriodGradientEnergyHolds`. If
  `∫₀¹ ∫ |trace H|² + w₀ matSq G` is finite and `w₀ > 0`, then
  `w₀ ∫₀¹ ∫ matSq G ≤ weightedEnergy w₀ G H`.
* **general lemma** `Breakdown.CertReduction.Internal.scaleFactor_sq_eq`,
  `Breakdown.CertReduction.Internal.product_le_scaleFactor_sq`:
  `(supBoundFactor w₀)² = 1/(4π √w₀)`, and `(1/2π) √a √b ≤ (supBoundFactor w₀)² (b + w₀ a)`
  for `w₀ > 0` and `a, b ≥ 0`.

and 1 further lemma.

## Relations

The propositions are defined in `NavierStokes.Unforced.CellReduction.ReductionStatements`.
`NavierStokes.Unforced.CellReduction.ReductionClosed` applies
`Breakdown.CertReduction.energyBounds_of`. `Breakdown.CertReduction.EnergyBoundsHolds` is a
hypothesis of `Breakdown.CertReduction.adjointQuadTerm_of`,
`Breakdown.CertReduction.gapGradTerm_of` and `Breakdown.CertReduction.gapSupTerm_of`.

## What stays open

The first two theorems are implications from the slice sup norm statement, which
`Breakdown.CertReduction.sliceSupNormHolds_proof` proves, and from the slice properties of a
perturbation, which `Breakdown.CertReduction.perturbationSliceHolds` proves.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertReduction

namespace Internal

theorem scaleFactor_sq_eq (w₀ : ℝ) :
    supBoundFactor w₀ ^ 2 = 1 / (4 * Real.pi * Real.sqrt w₀) := by
  have hpos : 0 ≤ 2 * Real.pi * (2 * Real.sqrt w₀) := by positivity
  unfold supBoundFactor
  rw [div_pow, one_pow, Real.sq_sqrt hpos]
  ring

theorem product_le_scaleFactor_sq (w₀ a b : ℝ) (hw : 0 < w₀) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1 / (2 * Real.pi)) * Real.sqrt a * Real.sqrt b ≤ supBoundFactor w₀ ^ 2 * (b + w₀ * a) := by
  rw [scaleFactor_sq_eq]
  have hs : Real.sqrt w₀ ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  calc (1 / (2 * Real.pi)) * Real.sqrt a * Real.sqrt b
        = 1 / (4 * Real.pi * Real.sqrt w₀) * (2 * (Real.sqrt w₀ * Real.sqrt a) * Real.sqrt b) := by
          field_simp
          ring
    _ ≤ 1 / (4 * Real.pi * Real.sqrt w₀) * (Real.sqrt b ^ 2 + (Real.sqrt w₀ * Real.sqrt a) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [sq_nonneg (Real.sqrt b - Real.sqrt w₀ * Real.sqrt a)]
    _ = 1 / (4 * Real.pi * Real.sqrt w₀) * (b + w₀ * a) := by
          rw [Real.sq_sqrt hb, mul_pow, Real.sq_sqrt hw.le, Real.sq_sqrt ha]

end Internal

/-- If `SliceSupNormHolds` and `PerturbationSliceHolds` hold, a perturbation is bounded on almost
every time slice by its energy (`SliceEnergySupHolds`). For a perturbation `v` with derivatives `G`,
`H` and `w₀ > 0`, for almost every `σ` and almost every `y`, `|v σ y|² ≤ (supBoundFactor w₀)² (∫
|secondDerivTrace (H σ)|² + w₀ ∫ matSq (G σ))`. `SliceSupNormHolds` is the bound
`|w|² ≤ (1/2π) √(∫ matSq G) √(∫ |secondDerivTrace H|²)` almost everywhere on `ℝ³`, and
`PerturbationSliceHolds` gives its hypotheses on almost every time slice of a perturbation. -/
theorem sliceEnergySup_of (h1 : SliceSupNormHolds) (h2 : PerturbationSliceHolds) :
    SliceEnergySupHolds := by
  intro Γ P w₀ v G H g hw hp
  filter_upwards [h2 Γ P v G H g hp] with σ hσ
  obtain ⟨hg, hh, h6, hG, hH⟩ := hσ
  filter_upwards [h1 (v σ) (G σ) (H σ) hg hh h6 hG hH] with y hy
  exact hy.trans (Internal.product_le_scaleFactor_sq w₀ _ _ hw
    (integral_nonneg fun _ => matSq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _))

/-- If `SliceSupNormHolds` holds, a profile field is bounded almost everywhere by its stationary
energy (`ProfileEnergySupHolds`). For a profile field `(w, G, H)` and `w₀ > 0`, `|w y|² ≤
(supBoundFactor w₀)² stationaryEnergy (fun _ => w₀) G H` for almost every `y`. `SliceSupNormHolds`
is the bound `|w|² ≤ (1/2π) √(∫ matSq G) √(∫ |secondDerivTrace H|²)` almost everywhere, for `w` with
weak derivatives `G`, `H` when `∫ |w|⁶` and both integrals are finite. -/
theorem profileEnergySup_of (h1 : SliceSupNormHolds) : ProfileEnergySupHolds := by
  intro Γ w₀ w G H hw hp
  filter_upwards [h1 w G H hp.weak_gradient hp.weak_secondDeriv hp.sixth_power hp.gradient_finite
    hp.sumSecondPartials_finite] with y hy
  refine hy.trans (le_of_le_of_eq (Internal.product_le_scaleFactor_sq w₀ _ _ hw
    (integral_nonneg fun _ => matSq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _)) ?_)
  unfold stationaryEnergy
  rw [integral_const_mul]

/-- If `w₀ > 0` and `∫₀¹ ∫ |secondDerivTrace H|² + w₀ matSq G` is finite, then
`w₀ ∫₀¹ ∫ matSq G ≤ weightedEnergy (fun _ => w₀) G H`. The integrals are over a period in time and
over `ℝ³` (`periodLIntegral`). This is the proposition `PeriodGradientEnergyHolds`. -/
theorem periodGradientEnergy : PeriodGradientEnergyHolds := by
  intro w₀ G H hw hfin
  have hle : ENNReal.ofReal w₀ * periodLIntegral (fun σ y => matSq (G σ y)) ≤
      periodLIntegral (fun σ y => ‖secondDerivTrace (H σ y)‖ ^ 2 + w₀ * matSq (G σ y)) := by
    unfold periodLIntegral
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun σ => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_mul hw.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have := sq_nonneg ‖secondDerivTrace (H σ y)‖
    linarith
  unfold weightedEnergy
  calc w₀ * (periodLIntegral (fun σ y => matSq (G σ y))).toReal
        = (ENNReal.ofReal w₀ * periodLIntegral (fun σ y => matSq (G σ y))).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hw.le]
    _ ≤ (periodLIntegral (fun σ y => ‖secondDerivTrace (H σ y)‖ ^ 2 + w₀ * matSq (G σ y))).toReal :=
          ENNReal.toReal_mono hfin.ne hle

/-- `SliceSupNormHolds` and `PerturbationSliceHolds` imply `EnergyBoundsHolds`. This is the
conjunction of `SliceEnergySupHolds`, `ProfileEnergySupHolds` and `PeriodGradientEnergyHolds`. They
bound a perturbation on a time slice and a profile field by the energy with the constant weight
`w₀`, and `w₀ ∫₀¹ ∫ matSq G` by the weighted energy. -/
theorem energyBounds_of (h1 : SliceSupNormHolds) (h2 : PerturbationSliceHolds) :
    EnergyBoundsHolds :=
  ⟨sliceEnergySup_of h1 h2, profileEnergySup_of h1, periodGradientEnergy⟩

end CertReduction

end Breakdown
