/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.BridgeTraceStatements
public import PDE.Analysis.MeasureTheory.Lintegral

/-!
# Time harmonics of a periodic pressure gradient are square integrable on balls

The trace lemmas for the angular modes of a pressure potential ask that the time harmonics of the
pressure gradient be measurable and square integrable on every ball.
`Breakdown.CertCell.SideTrace.harmonicPressureSquare` proves it: for every `Pg` with
`IsPeriodicPressure` and every integer `ν`, `harmonicCos ν Pg` and `harmonicSin ν Pg` satisfy
`IsSquareIntegrableNear`. The proof is the Cauchy-Schwarz inequality in time and an exchange of
integrals, and `NavierStokes.Unforced.CertCell.CellLayerClosed` uses the result for the trace facts
on the plane `z = 0`.

## Motivation

The cell calculus treats one time harmonic of a perturbation at a time. Are the cosine and the
sine harmonic of its pressure gradient measurable and square integrable on every ball? This is
the proposition `HarmonicPressureSquareHolds`. The trace lemmas for the angular modes of a
pressure potential ask for this property. The module serves the cell layer, which derives the
coercive clause of an extended certificate from a cell system (question `unforced`).

## The idea

For a field `Pg(τ, y)` of period one in `τ` the harmonics are
`harmonicCos ν Pg (y) = ∫₀¹ cos(2πντ) Pg(τ, y) dτ` and
`harmonicSin ν Pg (y) = -∫₀¹ sin(2πντ) Pg(τ, y) dτ`. The coefficient has absolute value at most
one and the interval has length one, so the Cauchy-Schwarz inequality gives
`|∫₀¹ c(τ) g(τ) dτ|² ≤ ∫₀¹ |g(τ)|² dτ`. Integrate over a ball and exchange the two integrals:
the integral of the square of a harmonic over the ball is at most the integral of `|Pg|²` over
`[0, 1]` times the ball. That integral is finite by the clause `local_square` of
`IsPeriodicPressure`. Measurability of the harmonics follows from the joint measurability of
`Pg`.

## Main results

* **all** `Breakdown.CertCell.SideTrace.harmonicPressureSquare`: the proposition
  `HarmonicPressureSquareHolds`. For every `Pg` with `IsPeriodicPressure` and every integer
  `ν`, the fields `harmonicCos ν Pg` and `harmonicSin ν Pg` are almost everywhere strongly
  measurable, and the integral of their squared norm over every closed ball about the origin
  is finite (`IsSquareIntegrableNear`).
* **all** `Breakdown.CertCell.SideTrace.Internal.ball_square_finite`: for `Pg` with
  `IsPeriodicPressure`, a coefficient with `|c(τ)| ≤ 1` and a field `Q` with
  `|Q(y)| = |∫₀¹ c(τ) Pg(τ, y) dτ|`, the integral of `|Q|²` over every closed ball is finite.
* **general lemma** `Breakdown.CertCell.SideTrace.Internal.coefficient_sq_le`: if `|c(τ)| ≤ 1` and
  `g` is measurable on `[0, 1]`, then `|∫₀¹ c(τ) g(τ) dτ|² ≤ ∫₀¹ |g(τ)|² dτ`.

There are 4 further lemmas, on the measurability of `Pg` with the variables exchanged and of
the two harmonics.

## Relations

The module imports `NavierStokes.Unforced.CertCell.BridgeTraceStatements`, which defines
`Breakdown.CertCell.SideTrace.HarmonicPressureSquareHolds` and
`Breakdown.CertCell.SideTrace.IsSquareIntegrableNear`. The class
`Breakdown.CertCell.CellCalculus.IsPeriodicPressure` and the two harmonics are defined in
`NavierStokes.Unforced.CertCell.CellCalculusStatements`. The theorem is used in
`NavierStokes.Unforced.CertCell.CellLayerClosed`.

The module uses the shared lemmas `PDE.Analysis.sq_lintegral_Icc_zero_one_le` of
`PDE.Analysis.MeasureTheory.Lintegral`.

## What stays open

Nothing: the proposition is proved as stated. That the pressure gradient of a perturbation is
in the class `IsPeriodicPressure` is not shown here.
-/

open PDE.Analysis

@[expose] public section

open scoped ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace SideTrace

namespace Internal

open CellCalculus

/-- If `|c(τ)| ≤ 1` and `g` is measurable on `[0, 1]`, then `|∫₀¹ c(τ) g(τ) dτ|² ≤ ∫₀¹ |g(τ)|² dτ`.
-/
theorem coefficient_sq_le (c : ℝ → ℝ) (hc : ∀ τ, |c τ| ≤ 1) (g : ℝ → Space)
    (hg : AEStronglyMeasurable g (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    ENNReal.ofReal (‖∫ τ in Set.Icc (0 : ℝ) 1, c τ • g τ‖ ^ 2)
      ≤ ∫⁻ τ in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (‖g τ‖ ^ 2) := by
  have hpt : ∀ x : Space, ENNReal.ofReal (‖x‖ ^ 2) = ‖x‖ₑ ^ 2 := by
    intro x
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hpt]
  simp only [hpt]
  have h1 : ‖∫ τ in Set.Icc (0 : ℝ) 1, c τ • g τ‖ₑ ≤ ∫⁻ τ in Set.Icc (0 : ℝ) 1, ‖g τ‖ₑ := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun τ => ?_)
    rw [eNorm_smul]
    have : ‖c τ‖ₑ ≤ 1 := by
      rw [← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_one.mpr (hc τ)
    calc ‖c τ‖ₑ * ‖g τ‖ₑ ≤ 1 * ‖g τ‖ₑ := by gcongr
      _ = ‖g τ‖ₑ := one_mul _
  exact (pow_le_pow_left₀ zero_le h1 2).trans (sq_lintegral_Icc_zero_one_le hg.eNorm)

theorem pressure_swap_measurable {Pg : ℝ → Space → Space} (hp : IsPeriodicPressure Pg) :
    AEStronglyMeasurable (fun z : Space × ℝ => Pg z.2 z.1) ((volume : Measure Space).prod volume) :=
  AEStronglyMeasurable.prod_swap (f := fun z : ℝ × Space => Pg z.1 z.2) hp.measurable

theorem pressure_swap_measurable_restrict {Pg : ℝ → Space → Space} (hp : IsPeriodicPressure Pg)
    (s : Set Space) (t : Set ℝ) :
    AEStronglyMeasurable (fun z : Space × ℝ => Pg z.2 z.1) ((volume.restrict s).prod (volume.restrict t)) := by
  rw [Measure.prod_restrict]
  exact (pressure_swap_measurable hp).restrict

theorem cos_coefficient_measurable {Pg : ℝ → Space → Space} (hp : IsPeriodicPressure Pg) (ν : ℤ) :
    AEStronglyMeasurable (harmonicCos ν Pg) volume := by
  have h := pressure_swap_measurable_restrict hp Set.univ (Set.Icc (0 : ℝ) 1)
  rw [Measure.restrict_univ] at h
  have hc : AEStronglyMeasurable (fun z : Space × ℝ => Real.cos (2 * Real.pi * ν * z.2))
      ((volume : Measure Space).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
    (by fun_prop : Continuous fun z : Space × ℝ => Real.cos (2 * Real.pi * ν * z.2)).aestronglyMeasurable
  exact (hc.smul h).integral_prod_right'

theorem sin_coefficient_measurable {Pg : ℝ → Space → Space} (hp : IsPeriodicPressure Pg) (ν : ℤ) :
    AEStronglyMeasurable (harmonicSin ν Pg) volume := by
  have h := pressure_swap_measurable_restrict hp Set.univ (Set.Icc (0 : ℝ) 1)
  rw [Measure.restrict_univ] at h
  have hc : AEStronglyMeasurable (fun z : Space × ℝ => Real.sin (2 * Real.pi * ν * z.2))
      ((volume : Measure Space).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
    (by fun_prop : Continuous fun z : Space × ℝ => Real.sin (2 * Real.pi * ν * z.2)).aestronglyMeasurable
  exact (hc.smul h).integral_prod_right'.neg

/-- For `Pg` with `IsPeriodicPressure` and `|c(τ)| ≤ 1`, the square of the time average
`∫₀¹ c(τ) Pg(τ, y) dτ` has a finite integral over every closed ball. Precisely, if
`|Q(y)| = |∫₀¹ c(τ) Pg(τ, y) dτ|` for all `y`, the integral of `|Q|²` over every closed ball about
the origin is finite. -/
theorem ball_square_finite {Pg : ℝ → Space → Space} (hp : IsPeriodicPressure Pg) (c : ℝ → ℝ)
    (hc : ∀ τ, |c τ| ≤ 1) (Q : Space → Space)
    (hQ : ∀ y, ‖Q y‖ = ‖∫ τ in Set.Icc (0 : ℝ) 1, c τ • Pg τ y‖) (R : ℝ) :
    ∫⁻ y in Metric.closedBall (0 : Space) R, ENNReal.ofReal (‖Q y‖ ^ 2) < ⊤ := by
  have hm := pressure_swap_measurable_restrict hp (Metric.closedBall (0 : Space) R) (Set.Icc (0 : ℝ) 1)
  have hsec := hm.prodMk_left
  have hle : ∫⁻ y in Metric.closedBall (0 : Space) R, ENNReal.ofReal (‖Q y‖ ^ 2)
      ≤ ∫⁻ y in Metric.closedBall (0 : Space) R, ∫⁻ τ in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (‖Pg τ y‖ ^ 2) := by
    refine lintegral_mono_ae ?_
    filter_upwards [hsec] with y hy
    rw [hQ y]
    exact coefficient_sq_le c hc (fun τ => Pg τ y) hy
  have hmeas : AEMeasurable (Function.uncurry fun (y : Space) (τ : ℝ) => ENNReal.ofReal (‖Pg τ y‖ ^ 2))
      ((volume.restrict (Metric.closedBall (0 : Space) R)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
    (hm.norm.aemeasurable.pow_const 2).ennreal_ofReal
  rw [lintegral_lintegral_swap hmeas] at hle
  exact hle.trans_lt (hp.local_square R)

end Internal

open CellCalculus Internal

/-- The proposition `HarmonicPressureSquareHolds`. For every `Pg` with `IsPeriodicPressure` and
every integer `ν`, the fields `harmonicCos ν Pg` and `harmonicSin ν Pg` are almost everywhere
strongly measurable, and the integral of their squared norm over every closed ball about the origin
is finite (`IsSquareIntegrableNear`). -/
theorem harmonicPressureSquare : HarmonicPressureSquareHolds := by
  intro Pg hp ν
  refine ⟨⟨cos_coefficient_measurable hp ν, fun R => ?_⟩, ⟨sin_coefficient_measurable hp ν, fun R => ?_⟩⟩
  · refine ball_square_finite hp (fun τ => Real.cos (2 * Real.pi * ν * τ)) (fun τ => Real.abs_cos_le_one _)
      (harmonicCos ν Pg) (fun y => rfl) R
  · refine ball_square_finite hp (fun τ => Real.sin (2 * Real.pi * ν * τ)) (fun τ => Real.abs_sin_le_one _)
      (harmonicSin ν Pg) (fun y => by simp only [harmonicSin, norm_neg]) R

end SideTrace

end CertCell

end Breakdown
