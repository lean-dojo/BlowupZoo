/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.StressSplit
import PDE.Analysis.Scalar.Powers.Basic

/-!
# The near part of the quadratic pressure term

## Motivation

The second derivatives of the potential of `div(χ⁴ w)` split into a near and a far part. The near
part is `4 χ³` times the second derivatives of the potential of the flux `∇χ · w`. This module
bounds its pairing with `w ⊗ w`. It serves the uniqueness of smooth solutions of bounded energy,
step 3 of the chain from a profile to the breakdown on `ℝ³` (question `unforced`).

## The idea

Pointwise, `|∑ᵢⱼ wᵢ wⱼ Hᵢⱼ| ≤ |w|² |H|` for a matrix `H`. With `H` the second derivatives of the
potential `θ` of the flux, the Cauchy–Schwarz inequality gives
`4 ∫ χ³ |w|² |H| ≤ 4 (∫ χ⁶ |w|⁴)^{1/2} (∫ |H|²)^{1/2}`. The first factor is at most
`(‖χ² w‖³_{L⁶} ‖w‖_{L²})^{1/2}`. The second is bounded by the `L²` norm of the flux, by the `L²`
estimate of the second derivatives of a Newtonian potential, and the flux is at most
`(c/r) |w|`. Together this gives `4 c S^{3/2} A^{3/2} / r`.

## Main results

* **all** `Breakdown.near_stress_le`: there is a constant `c` such that for every smooth
  divergence-free `w` with `∫ |w|² ≤ A²` and every `r ≥ 1`,
  `|∫ ∑ᵢⱼ wᵢ wⱼ 4 χ³ ∂ᵢ∂ⱼθ dx| ≤ c S^{3/2} A^{3/2} / r`, where `θ` is the Newtonian potential of
  the flux `∇χ · w` and `S = ‖χ² w‖_{L⁶}`.

## Relations

Uses `Breakdown.contDiff_cutoffFlux` and `Breakdown.hasCompactSupport_cutoffFlux` of
`NavierStokes.Unforced.Uniqueness.StressSplit`, and through it the energy estimate of the
potential of `NavierStokes.Unforced.Uniqueness.FundSolEnergy` and the bounds of
`NavierStokes.Unforced.Uniqueness.CutoffBounds`. Used by `Breakdown.self_stress_le` in
`NavierStokes.Unforced.Uniqueness.SelfStress`.

## What stays open

Nothing: the bound is proved for all fields in the class. The statement gives the existence of
`c`, not its value.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

private theorem abs_double_sum_le (v : Space) (H : Fin 3 → Fin 3 → ℝ) :
    |∑ i, ∑ j, v i * v j * H i j| ≤ ‖v‖ ^ 2 * Real.sqrt (∑ i, ∑ j, H i j ^ 2) := by
  have hcs : (∑ i, ∑ j, v i * v j * H i j) ^ 2 ≤
      (∑ i, ∑ j, (v i * v j) ^ 2) * ∑ i, ∑ j, H i j ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3))
      (fun p => v p.1 * v p.2) (fun p => H p.1 p.2)
    simpa only [Fintype.sum_prod_type] using h
  have hv : ∑ i, ∑ j, (v i * v j) ^ 2 = (‖v‖ ^ 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, sq (∑ i, v i ^ 2), Finset.sum_mul_sum]
    simp only [mul_pow]
  rw [hv] at hcs
  have hH : 0 ≤ ∑ i, ∑ j, H i j ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  calc _ ≤ Real.sqrt ((‖v‖ ^ 2) ^ 2 * ∑ i, ∑ j, H i j ^ 2) := Real.abs_le_sqrt hcs
    _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

private theorem hasCompactSupport_of_cutoff {r : ℝ} (hr : 0 < r) {φ : Space → ℝ}
    (h : ∀ x, radialCutoff r x = 0 → φ x = 0) : HasCompactSupport φ :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Space) (2 * r)) fun x hx => by
    have : 2 * r ≤ ‖x‖ := by
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      exact hx.le
    exact h x (radialCutoff_eq_zero hr this)

/-- There is `c` with `|∫ ∑ᵢⱼ wᵢ wⱼ 4 χ³ ∂ᵢ∂ⱼθ dx| ≤ c S^{3/2} A^{3/2} / r` for every `r ≥ 1` and
every smooth divergence-free `w` with `∫ |w|² ≤ A²`. Here `A ≥ 0`, `χ` is `radialCutoff r`, `θ` is
the Newtonian potential of the flux `∇χ · w`, and `S = ‖χ² w‖_{L⁶}` is `cutoffSixthNorm r w`. -/
theorem near_stress_le : ∃ c : ℝ, ∀ (A : ℝ) (w : Space → Space),
    IsFiniteEnergyField A w → ∀ r : ℝ, 1 ≤ r →
      |∫ x, ∑ i, ∑ j, w x i * w x j *
          (4 * radialCutoff r x ^ 3 * FundSol.secondPartial (FundSol.potential (cutoffFlux r w)) i j x)| ≤
        c * cutoffSixthNorm r w ^ (3 / 2 : ℝ) * A ^ (3 / 2 : ℝ) / r := by
  obtain ⟨c₁, hc₁⟩ := norm_fderiv_radialCutoff_le
  have hc₁0 : 0 ≤ c₁ := by
    have h := hc₁ 1 one_pos 0
    rw [div_one] at h
    exact (norm_nonneg _).trans h
  refine ⟨4 * c₁, fun A w hw r hr1 => ?_⟩
  have hr : 0 < r := lt_of_lt_of_le one_pos hr1
  have hwc : Continuous w := hw.smooth.continuous
  have hηc : Continuous (radialCutoff r) := (contDiff_radialCutoff hr).continuous
  have hγs : ContDiff ℝ ∞ (cutoffFlux r w) := contDiff_cutoffFlux hr hw.smooth
  have hγc : HasCompactSupport (cutoffFlux r w) := hasCompactSupport_cutoffFlux hr w
  have hnm : AEStronglyMeasurable (fun x => ‖w x‖ ^ 2) volume :=
    ((continuous_norm.comp hwc).pow 2).aestronglyMeasurable
  have hn0 : 0 ≤ᵐ[volume] fun x => ‖w x‖ ^ 2 :=
    Filter.Eventually.of_forall fun x => (by positivity : (0 : ℝ) ≤ ‖w x‖ ^ 2)
  have hWi : Integrable (fun x => ‖w x‖ ^ 2) volume :=
    ⟨hnm, (hasFiniteIntegral_iff_ofReal hn0).2 (lt_of_le_of_lt hw.energy ENNReal.ofReal_lt_top)⟩
  have hWA : ∫ x, ‖w x‖ ^ 2 ≤ A ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae hn0 hnm]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hw.energy
  have hW0 : 0 ≤ ∫ x, ‖w x‖ ^ 2 := integral_nonneg fun x => by positivity
  have hQi := FundSol.integrable_sum_sq_secondPartial hγs hγc
  have hQe := FundSol.integral_sum_sq_secondPartial hγs hγc
  have hQ0 : ∀ x, 0 ≤ ∑ i, ∑ j, FundSol.secondPartial (FundSol.potential (cutoffFlux r w)) i j x ^ 2 :=
    fun x => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hFm : AEStronglyMeasurable (fun x => Real.sqrt
      (∑ i, ∑ j, FundSol.secondPartial (FundSol.potential (cutoffFlux r w)) i j x ^ 2)) volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hQi.aestronglyMeasurable
  have hFL : MemLp (fun x => Real.sqrt
      (∑ i, ∑ j, FundSol.secondPartial (FundSol.potential (cutoffFlux r w)) i j x ^ 2)) 2 volume := by
    refine (memLp_two_iff_integrable_sq hFm).2 (hQi.congr ?_)
    exact Filter.Eventually.of_forall fun x => (Real.sq_sqrt (hQ0 x)).symm
  have hfc : Continuous (fun x => radialCutoff r x ^ 3 * ‖w x‖ ^ 2) :=
    (hηc.pow 3).mul ((continuous_norm.comp hwc).pow 2)
  have hfL : MemLp (fun x => radialCutoff r x ^ 3 * ‖w x‖ ^ 2) 2 volume :=
    hfc.memLp_of_hasCompactSupport (hasCompactSupport_of_cutoff hr fun x hx => by simp [hx])
  have hkc : Continuous (fun x => (radialCutoff r x ^ 2 * ‖w x‖) ^ 3) :=
    ((hηc.pow 2).mul (continuous_norm.comp hwc)).pow 3
  have hkL : MemLp (fun x => (radialCutoff r x ^ 2 * ‖w x‖) ^ 3) 2 volume :=
    hkc.memLp_of_hasCompactSupport (hasCompactSupport_of_cutoff hr fun x hx => by simp [hx])
  have hnL : MemLp (fun x => ‖w x‖) 2 volume :=
    (memLp_two_iff_integrable_sq (continuous_norm.comp hwc).aestronglyMeasurable).2 hWi
  have hprod : Integrable (fun x => 4 * ((radialCutoff r x ^ 3 * ‖w x‖ ^ 2) * Real.sqrt
      (∑ i, ∑ j, FundSol.secondPartial (FundSol.potential (cutoffFlux r w)) i j x ^ 2))) volume :=
    (hfL.integrable_mul hFL).const_mul 4
  have hpt : ∀ x, |∑ i, ∑ j, w x i * w x j *
      (4 * radialCutoff r x ^ 3 * FundSol.secondPartial (FundSol.potential (cutoffFlux r w)) i j x)| ≤
      4 * ((radialCutoff r x ^ 3 * ‖w x‖ ^ 2) * Real.sqrt
        (∑ i, ∑ j, FundSol.secondPartial (FundSol.potential (cutoffFlux r w)) i j x ^ 2)) := by
    intro x
    have he : ∑ i, ∑ j, w x i * w x j *
        (4 * radialCutoff r x ^ 3 * FundSol.secondPartial (FundSol.potential (cutoffFlux r w)) i j x) =
        (4 * radialCutoff r x ^ 3) * ∑ i, ∑ j, w x i * w x j *
          FundSol.secondPartial (FundSol.potential (cutoffFlux r w)) i j x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have h4 : 0 ≤ 4 * radialCutoff r x ^ 3 := by
      have := radialCutoff_nonneg r x
      positivity
    rw [he, abs_mul, abs_of_nonneg h4]
    calc 4 * radialCutoff r x ^ 3 * |∑ i, ∑ j, w x i * w x j *
          FundSol.secondPartial (FundSol.potential (cutoffFlux r w)) i j x|
        ≤ 4 * radialCutoff r x ^ 3 * (‖w x‖ ^ 2 * Real.sqrt
          (∑ i, ∑ j, FundSol.secondPartial (FundSol.potential (cutoffFlux r w)) i j x ^ 2)) :=
          mul_le_mul_of_nonneg_left (abs_double_sum_le (w x) _) h4
      _ = _ := by ring
  have hstep1 : |∫ x, ∑ i, ∑ j, w x i * w x j *
      (4 * radialCutoff r x ^ 3 * FundSol.secondPartial (FundSol.potential (cutoffFlux r w)) i j x)| ≤
      ∫ x, 4 * ((radialCutoff r x ^ 3 * ‖w x‖ ^ 2) * Real.sqrt
        (∑ i, ∑ j, FundSol.secondPartial (FundSol.potential (cutoffFlux r w)) i j x ^ 2)) := by
    refine (abs_integral_le_integral_abs).trans ?_
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg _) hprod
      (Filter.Eventually.of_forall hpt)
  have hprod1 := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) Real.HolderConjugate.two_two
    (f := fun x => radialCutoff r x ^ 3 * ‖w x‖ ^ 2)
    (g := fun x => Real.sqrt
      (∑ i, ∑ j, FundSol.secondPartial (FundSol.potential (cutoffFlux r w)) i j x ^ 2))
    (Filter.Eventually.of_forall fun x => by
      have := radialCutoff_nonneg r x
      show (0 : ℝ) ≤ radialCutoff r x ^ 3 * ‖w x‖ ^ 2
      positivity)
    (Filter.Eventually.of_forall fun x => Real.sqrt_nonneg _)
    (by rw [ENNReal.ofReal_ofNat]; exact hfL) (by rw [ENNReal.ofReal_ofNat]; exact hFL)
  have hprod2 := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) Real.HolderConjugate.two_two
    (f := fun x => (radialCutoff r x ^ 2 * ‖w x‖) ^ 3)
    (g := fun x => ‖w x‖)
    (Filter.Eventually.of_forall fun x => by
      have := radialCutoff_nonneg r x
      show (0 : ℝ) ≤ (radialCutoff r x ^ 2 * ‖w x‖) ^ 3
      positivity)
    (Filter.Eventually.of_forall fun x => norm_nonneg _)
    (by rw [ENNReal.ofReal_ofNat]; exact hkL) (by rw [ENNReal.ofReal_ofNat]; exact hnL)
  simp only [Real.rpow_two] at hprod1 hprod2
  have hsq1 : ∀ x, (radialCutoff r x ^ 3 * ‖w x‖ ^ 2) ^ 2 =
      (radialCutoff r x ^ 2 * ‖w x‖) ^ 3 * ‖w x‖ := fun x => by ring
  have hsq2 : ∀ x, ((radialCutoff r x ^ 2 * ‖w x‖) ^ 3) ^ 2 =
      (radialCutoff r x ^ 2 * ‖w x‖) ^ 6 := fun x => by ring
  have hsq3 : ∀ x, Real.sqrt
      (∑ i, ∑ j, FundSol.secondPartial (FundSol.potential (cutoffFlux r w)) i j x ^ 2) ^ 2 =
      ∑ i, ∑ j, FundSol.secondPartial (FundSol.potential (cutoffFlux r w)) i j x ^ 2 :=
    fun x => Real.sq_sqrt (hQ0 x)
  simp only [hsq1, hsq3] at hprod1
  simp only [hsq2] at hprod2
  rw [hQe] at hprod1
  have hγ : ∫ x, cutoffFlux r w x ^ 2 ≤ (c₁ / r) ^ 2 * ∫ x, ‖w x‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
      (hWi.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
    have h1 : |cutoffFlux r w x| ≤ c₁ / r * ‖w x‖ := by
      rw [cutoffFlux, ← Real.norm_eq_abs]
      exact ((fderiv ℝ (radialCutoff r) x).le_opNorm (w x)).trans
        (mul_le_mul_of_nonneg_right (hc₁ r hr x) (norm_nonneg _))
    calc cutoffFlux r w x ^ 2 = |cutoffFlux r w x| ^ 2 := (sq_abs _).symm
      _ ≤ (c₁ / r * ‖w x‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = (c₁ / r) ^ 2 * ‖w x‖ ^ 2 := by ring
  have hS0 : 0 ≤ ∫ x, (radialCutoff r x ^ 2 * ‖w x‖) ^ 6 :=
    integral_nonneg fun x => by
      have := radialCutoff_nonneg r x
      positivity
  have hX0 : 0 ≤ ∫ x, (radialCutoff r x ^ 2 * ‖w x‖) ^ 3 * ‖w x‖ :=
    integral_nonneg fun x => by
      have := radialCutoff_nonneg r x
      positivity
  have hG0 : 0 ≤ ∫ x, cutoffFlux r w x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have key := le_mul_rpow_three_halves_of_le hS0 hW0 hWA hw.nonneg hc₁0 hr hG0 hγ hX0 hprod2
    (hstep1.trans (by rw [integral_const_mul]; gcongr))
  unfold cutoffSixthNorm
  calc _ ≤ _ := key
    _ = _ := by ring

end Breakdown
