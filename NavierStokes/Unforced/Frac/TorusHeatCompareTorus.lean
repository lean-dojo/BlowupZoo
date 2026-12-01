/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StTorusShell
public import NavierStokes.Unforced.Torus.HeatComparisonTorusSide
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Scalar.Powers.Basic

/-!
# On the torus the shell data of the fractional heat flows are lattice sums of the densities

## Motivation

The heat comparison needs the shell data on the torus in a form that can be compared with
integrals over the frequency. This module shows that, at the time scale `μ`, the scaled
Fourier series of the source flow and of the free flow are lattice sums of the densities
with the mesh `μ^(1/(2α))`, the propositions `FracTorusSourceSeries` and
`FracTorusFreeSeries`. It serves the analogue with fractional dissipation of the comparison
step of the torus chain (question `unforced`).

## The idea

Put `σ = √(simScale α μ) = μ^(1/(2α))`. An element of `V` with absolutely summable
coefficients `a(k)` has at the point `x = c + σ y` the value `∑ₖ e^(2πi k·x) a(k)`. For the
source flow the coefficient formula gives the factor `exp(-(2π|k|)^(2α) μ τ)`, the projection
`P_k` and the coefficient of `A` moved into the cell. With `ξ = σ k` the factor is
`exp(-τ (2π|ξ|)^(2α))`, because `σ^(2α) = μ`; this is the place where the fractional scaling
enters. Also `P_k = P_ξ` and the characters combine to `e^(2πi ξ·y)`. So the scaled value is
`σ³ ∑ₖ fracValueDensity α τ A y (σ k)`, a lattice sum with the mesh `σ`. The gradient carries
the factor `2πi kⱼ = 2πi ξⱼ/σ`. The free heat flow of a transplanted test field is treated in
the same way. The series converge absolutely because the fractional factor is at most the
classical heat factor.

## Main results

* **all** `Breakdown.Periodic.fracTorusSourceSeries_of`: for `α > 1`, if
  `TorusSeriesPointwise`, `SourceCoefFormula`, `FracTorusForceAlgebra α` and
  `FracSourceOpExists α` hold, then `FracTorusSourceSeries α` holds: for a shell scale,
  `τ > 0` and `A` supported in a ball that fits into the cell, the scaled series of the
  value and of the gradient of the torus source flow at `c + σ y` are the lattice sums of
  `fracValueDensity` and `fracGradDensity`, for almost every `y` in the ball.
* **all** `Breakdown.Periodic.fracTorusFreeSeries_of`: for `α > 1`, the same for the free
  flow of a transplanted test field and `τ ≥ 0` (`FracTorusFreeSeries α`). Hypotheses:
  `TorusSeriesPointwise`, `TransplantCoefFormula`, `CoefDeriv`, `TransplantSmooth`,
  `StepIntegral`, `FracTorusHeatAlgebra α`, `FracFreeDensityBounds α`.
* **general lemma** `Breakdown.Periodic.FracTorusShellSeries.Internal.fracFactor_eq`: for `α > 0`
  and `μ > 0`, the lattice factor at the time `μ t` and the point `k` is the heat factor on
  `ℝ³` at the time `t` and the frequency `σ k`.
* **all** `Breakdown.Periodic.FracTorusShellSeries.Internal.source_value`,
  `Breakdown.Periodic.FracTorusShellSeries.Internal.free_value`: the term at `k` of each
  scaled series is `σ³` times the density at `σ k`.
* **general lemma** `Breakdown.Periodic.FracTorusShellSeries.Internal.coeff_fracSourceOp`,
  `Breakdown.Periodic.FracTorusShellSeries.Internal.norm_coeff_source_le`: the coefficients
  of the source flow, and their bound by the classical heat factor.
* and 6 further lemmas on `simScale` and on the lattice factor.

## Relations

The statements and the densities are in `NavierStokes.Unforced.Frac.StTorusShell`; the
series and the coefficient formulas are those of the folder `Torus`
(`NavierStokes.Unforced.Torus.HeatComparisonTorusSide`). The two theorems are hypotheses of
`Breakdown.Periodic.fracHeatSolenoidalComparison_of` and
`Breakdown.Periodic.fracFreeHeatComparison_of`.

## What stays open

Nothing inside the module. The hypotheses are propositions that other modules prove.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Periodic

namespace FracTorusShellSeries.Internal

open TorusShellSeries.Internal

theorem sqrt_simScale_rpow {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) :
    Real.sqrt (simScale α μ) ^ (2 * α) = μ := by
  have e : 1 / α * (1 / 2) * (2 * α) = 1 := by field_simp
  rw [Real.sqrt_eq_rpow, simScale, ← Real.rpow_mul hμ.le, ← Real.rpow_mul hμ.le, e, Real.rpow_one]

theorem simScale_quarter {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) :
    simScale α μ ^ (1 / 4 : ℝ) * μ ^ (-(1 / (4 * α))) = 1 := by
  rw [simScale, ← Real.rpow_mul hμ.le, ← Real.rpow_add hμ]
  have e : 1 / α * (1 / 4) + -(1 / (4 * α)) = 0 := by field_simp; ring
  rw [e, Real.rpow_zero]

theorem fracFactor_eq {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) (t : ℝ) (k : Lattice) :
    fracLatticeFactor α (μ * t) k = Freq.fracHeatFactor α t (Real.sqrt (simScale α μ) • freq k) := by
  have e : max (μ * t) 0 = μ * max t 0 := by rw [mul_max_of_nonneg _ _ hμ.le, mul_zero]
  have hs := Real.sqrt_nonneg (simScale α μ)
  have e2 : 2 * π * ‖Real.sqrt (simScale α μ) • freq k‖ = Real.sqrt (simScale α μ) * (2 * π * ‖freq k‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
    ring
  rw [fracLatticeFactor, Freq.fracHeatFactor, e2,
    Real.mul_rpow hs (by positivity), sqrt_simScale_rpow hα hμ, e]
  congr 1
  ring

theorem coeff_fracSourceOp {α μ τ : ℝ} (hF : FracTorusForceAlgebra α) (hE : FracSourceOpExists α)
    (hμ : 0 < μ) (hτ : 0 < τ) (A : Freq.L2R) (k : Lattice) :
    coeff (fracSourceOp α μ τ A) k = fracLatticeFactor α (μ * τ) k •
      divFree k (freqTrCoef (fun x => (A : Space → Space) (simCoord (simScale α μ) x)) k) := by
  have e : fracSourceOp α μ τ A =
      fracTorusForce α (μ * τ) (fun x => (A : Space → Space) (simCoord (simScale α μ) x)) := by
    rw [fracSourceOp, dite_eq_left (hE μ τ), (hE μ τ).choose_spec A, fracSourceFun, ite_eq_left hμ]
  rw [e, hF.1, fracTorusForceCoef, ite_eq_left (mul_pos hμ hτ)]

theorem source_value {α : ℝ} (hα : 0 < α) (hC : SourceCoefFormula) (hF : FracTorusForceAlgebra α)
    (hE : FracSourceOpExists α) {b' μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ)
    (hb' : Real.sqrt (simScale α μ) * b' ≤ 1 / 4) (A : Freq.L2R)
    (hA : ∀ᵐ y ∂volume, y ∉ Metric.closedBall (0 : Space) b' → A y = 0) (y : Space) (k : Lattice) :
    character (-k) (center + Real.sqrt (simScale α μ) • y) •
        ((simScale α μ ^ (1 / 4 : ℝ)) • coeff ((μ ^ (-(1 / (4 * α)))) • fracSourceOp α μ τ A) k) =
      (Real.sqrt (simScale α μ) ^ 3) •
        fracValueDensity α τ (⇑A) y (Real.sqrt (simScale α μ) • freq k) := by
  have hμ' := simScale_pos (α := α) hμ
  rw [Breakdown.Periodic.Internal.coeff_smul, coeff_fracSourceOp hF hE hμ hτ, hC b' (simScale α μ) hμ' hb' A hA k,
    fracFactor_eq hα hμ, divFree_eq (Real.sqrt_pos.2 hμ'), fracValueDensity,
    ← Complex.coe_smul (simScale α μ ^ (3 / 2 : ℝ)), divFreeVec_csmul, divFreeVec_csmul]
  have e1 := character_shift k (Real.sqrt (simScale α μ)) y
  have e2 : ((simScale α μ ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ((μ ^ (-(1 / (4 * α))) : ℝ) : ℂ) = 1 := by
    exact_mod_cast simScale_quarter hα hμ
  have e3 : ((simScale α μ ^ (3 / 2 : ℝ) : ℝ) : ℂ) = ((Real.sqrt (simScale α μ) ^ 3 : ℝ) : ℂ) := by
    rw [rpow_three_halves_eq_sqrt_pow hμ']
  simp only [← Complex.coe_smul, smul_smul]
  congr 1
  linear_combination
    (((Freq.fracHeatFactor α τ (Real.sqrt (simScale α μ) • freq k) : ℝ) : ℂ) *
      ((simScale α μ ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
      ((simScale α μ ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ((μ ^ (-(1 / (4 * α))) : ℝ) : ℂ)) * e1 +
    (((Freq.fracHeatFactor α τ (Real.sqrt (simScale α μ) • freq k) : ℝ) : ℂ) *
      ((simScale α μ ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
      expChar y (Real.sqrt (simScale α μ) • freq k)) * e2 +
    (((Freq.fracHeatFactor α τ (Real.sqrt (simScale α μ) • freq k) : ℝ) : ℂ) *
      expChar y (Real.sqrt (simScale α μ) • freq k)) * e3

theorem norm_coeff_source_le {α μ τ : ℝ} (hα : 1 ≤ α) (hF : FracTorusForceAlgebra α)
    (hE : FracSourceOpExists α) (hμ : 0 < μ) (hτ : 0 < τ) (A : Freq.L2R) (k : Lattice) :
    ‖coeff ((μ ^ (-(1 / (4 * α)))) • fracSourceOp α μ τ A) k‖ ≤
      (μ ^ (-(1 / (4 * α))) *
        (2 * ∫ x in cell, ‖complexify ((A : Space → Space) (simCoord (simScale α μ) x))‖)) *
        heatFactor (μ * τ) k := by
  rw [Breakdown.Periodic.Internal.coeff_smul, coeff_fracSourceOp hF hE hμ hτ, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hμ _),
    abs_of_nonneg (factor_nonneg _ _ _)]
  have h1 := (Breakdown.Periodic.Internal.norm_divFree_le k
    (freqTrCoef (fun x => (A : Space → Space) (simCoord (simScale α μ) x)) k)).trans
    (mul_le_mul_of_nonneg_left (FreqTrSeries.Internal.norm_freqTrCoef_le k) zero_le_two)
  have h2 := factor_le_heat hα (μ * τ) k
  have h3 := Real.rpow_pos_of_pos hμ (-(1 / (4 * α)))
  have h4 := mul_le_mul h2 h1 (norm_nonneg _) (Breakdown.Periodic.Internal.heatFactor_nonneg (μ * τ) k)
  calc μ ^ (-(1 / (4 * α))) * (fracLatticeFactor α (μ * τ) k *
        ‖divFree k (freqTrCoef (fun x => (A : Space → Space) (simCoord (simScale α μ) x)) k)‖) ≤
      μ ^ (-(1 / (4 * α))) * (heatFactor (μ * τ) k *
        (2 * ∫ x in cell, ‖complexify ((A : Space → Space) (simCoord (simScale α μ) x))‖)) :=
        mul_le_mul_of_nonneg_left h4 h3.le
    _ = _ := by ring

theorem free_value {α : ℝ} (hα : 0 < α) (hH : FracTorusHeatAlgebra α) (hT : TransplantCoefFormula)
    (hD : CoefDeriv) (hTS : TransplantSmooth)
    {φ : Space → Space} (hφ : IsTestField φ) {b' μ τ : ℝ} (hμ : 0 < μ) (hsh : IsShellScale (simScale α μ) b')
    (hsupp : tsupport φ ⊆ Metric.closedBall 0 b') (y : Space) (k : Lattice) :
    character (-k) (center + Real.sqrt (simScale α μ) • y) •
        ((simScale α μ ^ (1 / 4 : ℝ)) • coeff ((simScale α μ ^ (1 / 4 : ℝ)) •
          fracTorusHeat α (μ * τ) (toV (transplantField (simScale α μ) φ))) k) =
      (Real.sqrt (simScale α μ) ^ 3) • fracFreeDensity α τ φ y (Real.sqrt (simScale α μ) • freq k) := by
  obtain ⟨hs1, hs2, hs3, -⟩ := hTS φ (simScale α μ) b' hφ.1 hφ.2.2 hsh hsupp
  have hμ' := hsh.1
  have hb4 : Real.sqrt (simScale α μ) * b' ≤ 1 / 4 := by linarith [hsh.2.2.2]
  rw [Breakdown.Periodic.Internal.coeff_smul, hH.1, FreqTrSeries.Internal.coeff_toV hD hs1 hs2 hs3,
    hT φ hφ b' (simScale α μ) hμ' hb4 hsupp k, fracFactor_eq hα hμ, fracFreeDensity]
  have e1 := character_shift k (Real.sqrt (simScale α μ)) y
  have e2 : ((simScale α μ ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ((simScale α μ ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      ((simScale α μ : ℝ) : ℂ) = ((Real.sqrt (simScale α μ) ^ 3 : ℝ) : ℂ) := by
    rw [← rpow_quarter_mul_rpow_quarter_mul hμ']
    push_cast
    ring
  simp only [← Complex.coe_smul, smul_smul]
  congr 1
  linear_combination
    (((Freq.fracHeatFactor α τ (Real.sqrt (simScale α μ) • freq k) : ℝ) : ℂ) *
      ((simScale α μ ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      ((simScale α μ ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ((simScale α μ : ℝ) : ℂ)) * e1 +
    (((Freq.fracHeatFactor α τ (Real.sqrt (simScale α μ) • freq k) : ℝ) : ℂ) *
      expChar y (Real.sqrt (simScale α μ) • freq k)) * e2

end FracTorusShellSeries.Internal

open TorusShellSeries.Internal FracTorusShellSeries.Internal

theorem fracTorusSourceSeries_of (α : ℝ) (hα : 1 < α) (hP : TorusSeriesPointwise)
    (hC : SourceCoefFormula) (hF : FracTorusForceAlgebra α) (hE : FracSourceOpExists α) :
    FracTorusSourceSeries α := by
  intro b b' μ τ hμ _ hsh hb' hτ A hA
  obtain ⟨hμ', -, -, hhb⟩ := hsh
  have hα0 : 0 < α := by linarith
  have hh : 0 < Real.sqrt (simScale α μ) := Real.sqrt_pos.2 hμ'
  have hval := source_value hα0 hC hF hE hμ hτ hb' A hA
  have hM : 0 ≤ μ ^ (-(1 / (4 * α))) *
      (2 * ∫ x in cell, ‖complexify ((A : Space → Space) (simCoord (simScale α μ) x))‖) :=
    mul_nonneg (Real.rpow_nonneg hμ.le _) (mul_nonneg zero_le_two (integral_nonneg fun _ => norm_nonneg _))
  have hb := norm_coeff_source_le hα.le hF hE hμ hτ A
  have hsum : Summable fun k => ‖coeff ((μ ^ (-(1 / (4 * α)))) • fracSourceOp α μ τ A) k‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb ((Breakdown.Periodic.Internal.summable_heat (mul_pos hμ hτ)).mul_left _)
  refine ⟨series_pullback 6 _ (hP _ hsum).2 hh hhb _ hval, fun j => ?_⟩
  refine series_pullback 2 _ (hP _ (summable_grad_of_bound hM (mul_pos hμ hτ) hb j)).1 hh hhb
    (fracGradDensity α j τ A) fun y k => ?_
  rw [rpow_three_quarters_eq_mul_sqrt hμ']
  exact grad_identity j hval y k

theorem fracTorusFreeSeries_of (α : ℝ) (hα : 1 < α) (hP : TorusSeriesPointwise)
    (hT : TransplantCoefFormula) (hD : CoefDeriv) (hTS : TransplantSmooth) (hS : StepIntegral)
    (hH : FracTorusHeatAlgebra α) (hFD : FracFreeDensityBounds α) : FracTorusFreeSeries α := by
  intro φ hφ b b' μ τ hμ _ hsh hsh' hτ hsupp
  have hα0 : 0 < α := by linarith
  have hμ' := hsh.1
  have hh : 0 < Real.sqrt (simScale α μ) := Real.sqrt_pos.2 hμ'
  have hs : 0 < simScale α μ ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hμ' _
  have hs' : 0 < simScale α μ ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hμ' _
  have hval := free_value hα0 hH hT hD hTS hφ (τ := τ) hμ hsh' hsupp
  obtain ⟨K, hK⟩ := hFD φ hφ 0 (1 / (τ + 1)) (by positivity)
  have hτI : τ ∈ Icc 0 (1 / (τ + 1))⁻¹ := ⟨hτ, by rw [one_div, inv_inv]; linarith⟩
  have hy0 : ‖(0 : Space)‖ ≤ 0 := by simp
  have hsq := (hS _ hh).2.2
  have hsum := summable_of_density hh hs hval (fun ξ => (hK 0 hy0 τ hτI ξ).1) hsq
  refine ⟨series_pullback 6 _ (hP _ hsum).2 hh hsh.2.2.2 _ hval, fun j => ?_⟩
  have hgrad : ∀ y k, character (-k) (center + Real.sqrt (simScale α μ) • y) •
      ((simScale α μ ^ (3 / 4 : ℝ)) • gradCoef j ((simScale α μ ^ (1 / 4 : ℝ)) •
        fracTorusHeat α (μ * τ) (toV (transplantField (simScale α μ) φ))) k) =
      (Real.sqrt (simScale α μ) ^ 3) •
        fracFreeGradDensity α j τ φ y (Real.sqrt (simScale α μ) • freq k) := fun y k => by
    rw [rpow_three_quarters_eq_mul_sqrt hμ']
    exact grad_identity j hval y k
  have hgsum := summable_of_density hh hs' hgrad (fun ξ => (hK 0 hy0 τ hτI ξ).2 j) hsq
  exact series_pullback 2 _ (hP _ hgsum).1 hh hsh.2.2.2 (fracFreeGradDensity α j τ φ) hgrad

end Breakdown.Periodic
