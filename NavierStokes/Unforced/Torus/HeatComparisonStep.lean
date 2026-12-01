/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.HeatComparisonStatements
public import PDE.Analysis.Complex.Definitions

/-!
# Integrals of step functions on the lattice of cubes

A sum over the lattice `ℤ³` is the integral of a step function on the cubes of side `h`, each of
volume `h³`. The main result is `Breakdown.Periodic.stepIntegral`: for `h > 0` and absolutely
summable `c`, the function `ξ ↦ c (latticeIndex h ξ)` is integrable with the integral `h³ ∑ₖ c k`,
the same identity holds for nonnegative `c`, and `∑ₖ (1 + ‖h • freq k‖)^(-4)` converges.
`NavierStokes.Unforced.Torus.HeatComparison` passes it to
`Breakdown.Periodic.partitionSumBound_of_step` and `Breakdown.Periodic.torusFreeSeries_of`.

## Motivation

To compare a lattice sum with an integral, the heat comparison of the torus chain
(question `unforced`) writes the sum as the integral of a step function. This module proves
the facts about step functions on the cubes of side `h`, the proposition
`Breakdown.Periodic.StepIntegral`.

## The idea

For `h > 0` the map `latticeIndex h` sends `ξ` to the integer vector `(⌊ξᵢ/h⌋)ᵢ`. Its fibre
over `k` is the half-open cube with the corner `h k` and the side `h`, of volume `h³`. So for
a function `c` on `ℤ³` the integral of `ξ ↦ c(latticeIndex h ξ)` is `h³ ∑ₖ c(k)`, for
nonnegative `c` and for absolutely summable `c` with values in `ℂ³`. A point is within `2h`
of the corner of its cube. This carries the decay `(1 + |ξ|)^(-4)` over to the lattice and
shows that `∑ₖ (1 + |h k|)^(-4)` converges.

## Main results

* **general lemma** `Breakdown.Periodic.stepIntegral`: for every `h > 0`: the integral identity for
  nonnegative `c`; for absolutely summable `c` the step function is integrable with the
  integral `h³ ∑ₖ c(k)`; and `∑ₖ (1 + |h k|)^(-4)` converges.
* **general lemma** `Breakdown.Periodic.StepSum.Internal.fibre_eq`,
  `Breakdown.Periodic.StepSum.Internal.volume_fibre`: the fibre of `latticeIndex h` over `k`
  is the cube `∏ᵢ [h kᵢ, h kᵢ + h)`, of volume `h³`.
* **general lemma** `Breakdown.Periodic.StepSum.Internal.lintegral_step`,
  `Breakdown.Periodic.StepSum.Internal.integrable_step`,
  `Breakdown.Periodic.StepSum.Internal.integral_step`: the three statements on integrals of
  step functions.
* **general lemma** `Breakdown.Periodic.StepSum.Internal.summable_decay`: `∑ₖ (1 + |h k|)^(-4)`
  converges for `h > 0`.
* and 4 further lemmas.

## Relations

The proposition and `Breakdown.Periodic.latticeIndex` are defined in
`NavierStokes.Unforced.Torus.HeatComparisonStatements`.
`NavierStokes.Unforced.Torus.HeatComparison` passes the result to
`Breakdown.Periodic.partitionSumBound_of_step` and `Breakdown.Periodic.torusFreeSeries_of`.
The fractional analogues `NavierStokes.Unforced.Frac.TorusBlowupExports` and
`NavierStokes.Unforced.Frac.TorusPeriodizationTail` use it too.

The module uses the shared lemmas `Breakdown.Periodic.near_lattice` of
`NavierStokes.Unforced.Torus.HeatComparisonStatements`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal

noncomputable section

namespace Breakdown.Periodic

namespace StepSum.Internal

theorem measurable_latticeIndex (h : ℝ) : Measurable (latticeIndex h) := by
  apply Measurable.of_eval
  intro i
  have : Measurable (fun ξ : Space => ξ i / h) := by fun_prop
  exact this.floor

theorem fibre_eq (h : ℝ) (hh : 0 < h) (k : Lattice) :
    latticeIndex h ⁻¹' {k} =
      (WithLp.ofLp : Space → (Fin 3 → ℝ)) ⁻¹' (pi univ fun i => Ico (h * k i) (h * k i + h)) := by
  ext ξ
  simp only [mem_preimage, mem_singleton_iff, mem_pi, mem_univ, true_implies, mem_Ico]
  constructor
  · intro hk i
    have e := congrFun hk i
    simp only [latticeIndex] at e
    rw [Int.floor_eq_iff, le_div_iff₀ hh, div_lt_iff₀ hh] at e
    change h * (k i : ℝ) ≤ ξ i ∧ ξ i < h * k i + h
    constructor <;> nlinarith [e.1, e.2]
  · intro hk
    funext i
    simp only [latticeIndex]
    rw [Int.floor_eq_iff, le_div_iff₀ hh, div_lt_iff₀ hh]
    have := hk i
    change h * (k i : ℝ) ≤ ξ i ∧ ξ i < h * k i + h at this
    constructor <;> nlinarith [this.1, this.2]

theorem volume_fibre (h : ℝ) (hh : 0 < h) (k : Lattice) :
    volume (latticeIndex h ⁻¹' {k}) = ENNReal.ofReal (h ^ 3) := by
  rw [fibre_eq h hh k, (PiLp.volume_preserving_ofLp (ι := Fin 3)).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Ico).nullMeasurableSet,
    Real.volume_pi_Ico]
  simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow hh.le]

theorem map_singleton (h : ℝ) (hh : 0 < h) (k : Lattice) :
    (Measure.map (latticeIndex h) volume) {k} = ENNReal.ofReal (h ^ 3) := by
  rw [Measure.map_apply (measurable_latticeIndex h) (measurableSet_singleton k)]
  exact volume_fibre h hh k

theorem lintegral_step (h : ℝ) (hh : 0 < h) (c : Lattice → ℝ≥0∞) :
    ∫⁻ ξ, c (latticeIndex h ξ) = ENNReal.ofReal (h ^ 3) * ∑' k, c k := by
  rw [← lintegral_map (measurable_of_countable c) (measurable_latticeIndex h), lintegral_countable']
  simp_rw [map_singleton h hh]
  rw [ENNReal.tsum_mul_right, mul_comm]

theorem integrable_step (h : ℝ) (hh : 0 < h) (c : Lattice → Coef) (hs : Summable fun k => ‖c k‖) :
    Integrable (fun ξ => c (latticeIndex h ξ)) := by
  refine ⟨((measurable_of_countable c).comp (measurable_latticeIndex h)).aestronglyMeasurable, ?_⟩
  have e := lintegral_step h hh (fun k => ‖c k‖ₑ)
  rw [HasFiniteIntegral, e]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  have hs' : Summable fun k => ‖c k‖₊ := NNReal.summable_coe.1 (by simpa using hs)
  have : ∑' k, ‖c k‖ₑ = ((∑' k, ‖c k‖₊ : NNReal) : ℝ≥0∞) := by
    rw [ENNReal.coe_tsum hs']
    rfl
  rw [this]
  exact ENNReal.coe_lt_top

theorem integral_step (h : ℝ) (hh : 0 < h) (c : Lattice → Coef) (hs : Summable fun k => ‖c k‖) :
    ∫ ξ, c (latticeIndex h ξ) = (h ^ 3) • ∑' k, c k := by
  have hi := integrable_step h hh c hs
  have hm : AEStronglyMeasurable c (Measure.map (latticeIndex h) volume) :=
    (measurable_of_countable c).aestronglyMeasurable
  rw [← integral_map (measurable_latticeIndex h).aemeasurable hm,
    integral_countable ((integrable_map_measure hm (measurable_latticeIndex h).aemeasurable).2 hi)]
  simp_rw [Measure.real, map_singleton h hh, ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ h ^ 3)]
  exact hs.of_norm.tsum_const_smul _

theorem decay_lattice (h : ℝ) (hh : 0 < h) (ξ : Space) :
    (1 + ‖h • freq (latticeIndex h ξ)‖) ^ (-4 : ℝ) ≤ (1 + 2 * h) ^ 4 * (1 + ‖ξ‖) ^ (-4 : ℝ) := by
  set b := 1 + ‖h • freq (latticeIndex h ξ)‖ with hb
  have hx : 0 < 1 + ‖ξ‖ := by positivity
  have hy : 0 < b := by positivity
  have hb1 : 1 ≤ b := by have := norm_nonneg (h • freq (latticeIndex h ξ)); linarith
  have htri : ‖ξ‖ ≤ ‖h • freq (latticeIndex h ξ)‖ + 2 * h := by
    have := norm_sub_norm_le ξ (h • freq (latticeIndex h ξ))
    linarith [near_lattice hh ξ]
  have hle : 1 + ‖ξ‖ ≤ (1 + 2 * h) * b := by nlinarith
  have e : ∀ t : ℝ, 0 < t → t ^ (-4 : ℝ) = (t ^ 4)⁻¹ := by
    intro t ht
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht.le, Real.rpow_natCast]
  rw [e _ hx, e _ hy]
  have hp : (1 + ‖ξ‖) ^ 4 ≤ (1 + 2 * h) ^ 4 * b ^ 4 := by
    calc (1 + ‖ξ‖) ^ 4 ≤ ((1 + 2 * h) * b) ^ 4 := by gcongr
      _ = (1 + 2 * h) ^ 4 * b ^ 4 := by ring
  have hc : 0 < (1 + 2 * h) ^ 4 := by positivity
  calc (b ^ 4)⁻¹ = (1 + 2 * h) ^ 4 * ((1 + 2 * h) ^ 4 * b ^ 4)⁻¹ := by
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    _ ≤ (1 + 2 * h) ^ 4 * ((1 + ‖ξ‖) ^ 4)⁻¹ := by gcongr

/-- `∑ₖ (1 + |h k|)^(-4)` converges for `h > 0`. -/
theorem summable_decay (h : ℝ) (hh : 0 < h) :
    Summable (fun k : Lattice => (1 + ‖h • freq k‖) ^ (-4 : ℝ)) := by
  set f : Lattice → ℝ≥0∞ := fun k => ENNReal.ofReal ((1 + ‖h • freq k‖) ^ (-4 : ℝ)) with hf
  have hint : Integrable (fun ξ : Space => (1 + ‖ξ‖) ^ (-(4 : ℝ))) volume :=
    integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; norm_num)
  have hfin : ∫⁻ ξ, f (latticeIndex h ξ) < ∞ := by
    calc ∫⁻ ξ, f (latticeIndex h ξ)
        ≤ ∫⁻ ξ, ENNReal.ofReal ((1 + 2 * h) ^ 4 * (1 + ‖ξ‖) ^ (-(4 : ℝ))) :=
          lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal (decay_lattice h hh ξ)
      _ < ∞ := (hint.const_mul _).lintegral_lt_top
  rw [lintegral_step h hh f] at hfin
  have hne : ∑' k, f k ≠ ∞ := by
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne'] at hfin
    exact lt_irrefl _ hfin
  refine (ENNReal.summable_toReal hne).congr fun k => ?_
  simp only [hf]
  exact ENNReal.toReal_ofReal (by positivity)

end StepSum.Internal

/-- The integral of a step function on the cubes of side `h > 0` is `h³` times the sum of its values
(`StepIntegral`). For `c ≥ 0` on the lattice, the integral of `ξ ↦ c (latticeIndex h ξ)` is
`h³ ∑ₖ c(k)` in `[0, ∞]`, and for absolutely summable `c` the step function
`ξ ↦ c (latticeIndex h ξ)` is integrable with the integral `h³ ∑ₖ c(k)`. The sum
`∑ₖ (1 + |h k|)^(-4)` converges. -/
theorem stepIntegral : StepIntegral := by
  intro h hh
  exact ⟨fun c => StepSum.Internal.lintegral_step h hh c,
    fun c hs => ⟨StepSum.Internal.integrable_step h hh c hs, StepSum.Internal.integral_step h hh c hs⟩,
    StepSum.Internal.summable_decay h hh⟩

end Breakdown.Periodic
