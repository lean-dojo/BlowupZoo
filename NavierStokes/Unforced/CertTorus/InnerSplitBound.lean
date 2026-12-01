/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.DecayStatements
import PDE.Analysis.Scalar.Powers

/-!
# The integral in space of the kernel bound against a decaying weight

The integral `∫ (|y - z| + √τ)⁻⁴ (1 + |z|/√(1 + τ))^{-γ} dz` of the kernel bound against a decaying
weight is bounded here. `Breakdown.FarField.innerSplitBound_of_mass` proves `InnerSplitBound` from
`KernelMassBound` and `RadialWeightBound`: for `γ ≥ 0`, `γ ≠ 3`, the integral is at most `C/√τ`, and
at most `C (farMajorant γ τ ‖y‖ + nearMajorant γ τ ‖y‖)` when `‖y‖ ≥ 1`. The second bound comes from
a split at `|z| = |y|/2`. `NavierStokes.Unforced.CertTorus.FarFieldDecayClosed` uses it, and its
conclusion is a hypothesis of `Breakdown.FarField.opWeightedBound_of_split` and
`Breakdown.FarField.opLinear_of_kernel`.

## Motivation

The operator `profileOp` is bounded through the pointwise bound `(|y - z| + √τ)⁻⁴` of the
Leray kernel. Applied to a tensor that decays like `(1 + |z|)^{-γ}` at the rescaled point
`z/√(1 + τ)`, this leads to the integral
`∫ (|y - z| + √τ)⁻⁴ (1 + |z|/√(1 + τ))^{-γ} dz`. This module bounds it: the proposition
`InnerSplitBound`. It serves the decay of the far field in the proof that a weak profile
gives a profile, on the way from a cell system to the statement on the torus (question
`unforced`).

## The idea

The weight is at most one, so the integral is at most the mass of the kernel bound, `5/√τ`.
For `|y| ≥ 1` split the integral at `|z| = |y|/2`. Outside this ball the weight is at most
`2^γ min(1, (√(1 + τ)/|y|)^γ)`, and the kernel mass is at most `5/√τ`: this is the term
`farMajorant`. Inside the ball `|y - z| ≥ |y|/2`, so the kernel bound is at most
`16/(|y| + √τ)⁴`, and the integral of the weight over the ball is at most a constant times
`|y|³ min(1, (√(1 + τ)/|y|)^{min(γ, 3)})`: this is the term `nearMajorant`.

## Main results

* **general lemma** `Breakdown.FarField.innerSplitBound_of_mass`: `KernelMassBound` and
  `RadialWeightBound` imply `InnerSplitBound`: for `γ ≥ 0`, `γ ≠ 3` there is `C` such that for
  `τ > 0` and all `y` the integrand is integrable, `kernelWeightIntegral γ τ y ≤ C/√τ`, and
  for `‖y‖ ≥ 1`, `kernelWeightIntegral γ τ y ≤ C (farMajorant γ τ ‖y‖ + nearMajorant γ τ ‖y‖)`.

The module has 5 private lemmas: the bounds of the weight and of the kernel on the two
regions.

## Relations

The propositions and the two majorants are defined in
`NavierStokes.Unforced.CertTorus.DecayStatements`. The hypotheses are proved in
`NavierStokes.Unforced.CertTorus.KernelMassBound` and
`NavierStokes.Unforced.CertTorus.RadialWeightBound`. The theorem is used in
`NavierStokes.Unforced.CertTorus.FarFieldDecayClosed`; its conclusion is a hypothesis of
`Breakdown.FarField.opWeightedBound_of_split` and `Breakdown.FarField.opLinear_of_kernel`.

## What stays open

Nothing: the bound is a lemma on integrals in `ℝ³`, proved as stated. The exponent `γ = 3`
is excluded, as in `RadialWeightBound`.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real Filter Topology

noncomputable section

namespace Breakdown.FarField

private lemma weight_le_far_of_norm {a γ R : ℝ} (ha : 0 < a) (hγ : 0 ≤ γ) (hR : 0 < R)
    (z : Space) (hz : R / 2 ≤ ‖z‖) :
    (1 + ‖z‖ / a) ^ (-γ) ≤ 2 ^ γ * min 1 ((a / R) ^ γ) := by
  have h2 : (1 : ℝ) ≤ 2 ^ γ := Real.one_le_rpow (by norm_num) hγ
  have hpos : 0 < R / 2 / a := by positivity
  have hle : R / 2 / a ≤ 1 + ‖z‖ / a := by
    have h1 : R / 2 / a ≤ ‖z‖ / a := by gcongr
    linarith
  have hfar : (1 + ‖z‖ / a) ^ (-γ) ≤ 2 ^ γ * (a / R) ^ γ := by
    calc (1 + ‖z‖ / a) ^ (-γ) ≤ (R / 2 / a) ^ (-γ) :=
          Real.rpow_le_rpow_of_nonpos hpos hle (by linarith)
      _ = (2 * (a / R)) ^ γ := by
          rw [Real.rpow_neg hpos.le, ← Real.inv_rpow hpos.le]
          congr 1
          field_simp
      _ = 2 ^ γ * (a / R) ^ γ := Real.mul_rpow (by norm_num) (by positivity)
  rcases le_total 1 ((a / R) ^ γ) with h | h
  · rw [min_eq_left h, mul_one]
    exact (weight_le_one_of_pos ha hγ z).trans h2
  · rw [min_eq_right h]
    exact hfar

private lemma kernel_le_of_norm_lt {y z : Space} {t : ℝ} (ht : 0 ≤ t)
    (hz : ‖z‖ < ‖y‖ / 2) :
    ((‖y - z‖ + t) ^ 4)⁻¹ ≤ 16 / (‖y‖ + t) ^ 4 := by
  have hR : 0 < ‖y‖ := by linarith [norm_nonneg z]
  have hb : 0 < (‖y‖ + t) / 2 := by positivity
  have hle : (‖y‖ + t) / 2 ≤ ‖y - z‖ + t := by linarith [norm_sub_norm_le y z]
  calc ((‖y - z‖ + t) ^ 4)⁻¹ ≤ (((‖y‖ + t) / 2) ^ 4)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ hb.le hle 4)
    _ = 16 / (‖y‖ + t) ^ 4 := by
        rw [div_pow, inv_div]
        norm_num

/-- `KernelMassBound` and `RadialWeightBound` imply `InnerSplitBound`. The conclusion says that for
`γ ≥ 0`, `γ ≠ 3` there is `C` such that for `τ > 0` and all `y`,
`z ↦ (‖y - z‖ + √τ)⁻⁴ (1 + ‖z‖/√(1 + τ))^(-γ)` is integrable, `kernelWeightIntegral γ τ y ≤ C/√τ`,
and for `‖y‖ ≥ 1`, `kernelWeightIntegral γ τ y ≤ C (farMajorant γ τ ‖y‖ + nearMajorant γ τ ‖y‖)`. -/
theorem innerSplitBound_of_mass : KernelMassBound → RadialWeightBound → InnerSplitBound := by
  intro hMass hRad γ hγ hγ3
  obtain ⟨C2, hC2⟩ := hRad γ hγ hγ3
  refine ⟨5 * 2 ^ γ + 16 * max C2 0, fun τ hτ y => ?_⟩
  have ht : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ
  have ha : 0 < Real.sqrt (1 + τ) := Real.sqrt_pos.2 (by linarith)
  have h2γ : (1 : ℝ) ≤ 2 ^ γ := Real.one_le_rpow (by norm_num) hγ
  have hc0 : (0 : ℝ) ≤ max C2 0 := le_max_right _ _
  obtain ⟨hkI, hkM⟩ := hMass τ hτ y
  have hk0 : ∀ z : Space, 0 ≤ ((‖y - z‖ + Real.sqrt τ) ^ 4)⁻¹ := fun z => by positivity
  have hwm : Measurable (fun z : Space => (1 + ‖z‖ / Real.sqrt (1 + τ)) ^ (-γ)) := by
    fun_prop
  have hkm : Measurable (fun z : Space => ((‖y - z‖ + Real.sqrt τ) ^ 4)⁻¹) := by
    fun_prop
  have hkw : ∀ z : Space, ((‖y - z‖ + Real.sqrt τ) ^ 4)⁻¹ * (1 + ‖z‖ / Real.sqrt (1 + τ)) ^ (-γ)
      ≤ ((‖y - z‖ + Real.sqrt τ) ^ 4)⁻¹ := fun z =>
    mul_le_of_le_one_right (hk0 z) (weight_le_one_of_pos ha hγ z)
  have hkwI : Integrable (fun z : Space =>
      ((‖y - z‖ + Real.sqrt τ) ^ 4)⁻¹ * (1 + ‖z‖ / Real.sqrt (1 + τ)) ^ (-γ)) := by
    refine hkI.mono' (hkm.mul hwm).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hk0 z) (weight_nonneg_of_pos ha γ z))]
    exact hkw z
  refine ⟨hkwI, ?_, fun hy => ?_⟩
  · unfold kernelWeightIntegral
    calc _ ≤ ∫ z, ((‖y - z‖ + Real.sqrt τ) ^ 4)⁻¹ := integral_mono hkwI hkI hkw
      _ ≤ 5 * (Real.sqrt τ)⁻¹ := hkM
      _ ≤ (5 * 2 ^ γ + 16 * max C2 0) * (Real.sqrt τ)⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have hR : 0 < ‖y‖ := by linarith
    have hB : MeasurableSet (Metric.ball (0 : Space) (‖y‖ / 2)) := measurableSet_ball
    have hwB : IntegrableOn (fun z : Space => (1 + ‖z‖ / Real.sqrt (1 + τ)) ^ (-γ))
        (Metric.ball (0 : Space) (‖y‖ / 2)) := by
      have h1 : IntegrableOn (fun _ : Space => (1 : ℝ)) (Metric.ball (0 : Space) (‖y‖ / 2)) :=
        integrableOn_const measure_ball_lt_top.ne
      refine Integrable.mono' h1 hwm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg_of_pos ha γ z)]
      exact weight_le_one_of_pos ha hγ z
    have hin : ∫ z in Metric.ball (0 : Space) (‖y‖ / 2),
        ((‖y - z‖ + Real.sqrt τ) ^ 4)⁻¹ * (1 + ‖z‖ / Real.sqrt (1 + τ)) ^ (-γ)
        ≤ 16 * max C2 0 * nearMajorant γ τ ‖y‖ := by
      calc _ ≤ ∫ z in Metric.ball (0 : Space) (‖y‖ / 2),
            16 / (‖y‖ + Real.sqrt τ) ^ 4 * (1 + ‖z‖ / Real.sqrt (1 + τ)) ^ (-γ) :=
            setIntegral_mono_on hkwI.integrableOn (hwB.const_mul _) hB (fun z hz =>
              mul_le_mul_of_nonneg_right
                (kernel_le_of_norm_lt ht.le (mem_ball_zero_iff.1 hz))
                (weight_nonneg_of_pos ha γ z))
        _ = 16 / (‖y‖ + Real.sqrt τ) ^ 4 * ∫ z in Metric.ball (0 : Space) (‖y‖ / 2),
            (1 + ‖z‖ / Real.sqrt (1 + τ)) ^ (-γ) := integral_const_mul _ _
        _ ≤ 16 / (‖y‖ + Real.sqrt τ) ^ 4 * (C2 * (‖y‖ / 2) ^ 3 *
            min 1 ((Real.sqrt (1 + τ) / (‖y‖ / 2)) ^ min γ 3)) :=
            mul_le_mul_of_nonneg_left (hC2 _ _ ha (by positivity)) (by positivity)
        _ ≤ 16 / (‖y‖ + Real.sqrt τ) ^ 4 * (max C2 0 * (‖y‖ ^ 3 *
            min 1 ((Real.sqrt (1 + τ) / ‖y‖) ^ min γ 3))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [mul_assoc]
            exact (mul_le_mul_of_nonneg_right (le_max_left C2 0) (by positivity)).trans
              (mul_le_mul_of_nonneg_left
                (half_cube_mul_min_rpow_le ha (min_le_right _ _) hR) hc0)
        _ = 16 * max C2 0 * nearMajorant γ τ ‖y‖ := by
            unfold nearMajorant
            ring
    have hout : ∫ z in (Metric.ball (0 : Space) (‖y‖ / 2))ᶜ,
        ((‖y - z‖ + Real.sqrt τ) ^ 4)⁻¹ * (1 + ‖z‖ / Real.sqrt (1 + τ)) ^ (-γ)
        ≤ 5 * 2 ^ γ * farMajorant γ τ ‖y‖ := by
      calc _ ≤ ∫ z in (Metric.ball (0 : Space) (‖y‖ / 2))ᶜ,
            ((‖y - z‖ + Real.sqrt τ) ^ 4)⁻¹ * (2 ^ γ * min 1 ((Real.sqrt (1 + τ) / ‖y‖) ^ γ)) :=
            setIntegral_mono_on hkwI.integrableOn (hkI.mul_const _).integrableOn hB.compl
              (fun z hz => mul_le_mul_of_nonneg_left
                (weight_le_far_of_norm ha hγ hR z
                  (not_lt.1 fun h => hz (mem_ball_zero_iff.2 h))) (hk0 z))
        _ = (∫ z in (Metric.ball (0 : Space) (‖y‖ / 2))ᶜ, ((‖y - z‖ + Real.sqrt τ) ^ 4)⁻¹) *
            (2 ^ γ * min 1 ((Real.sqrt (1 + τ) / ‖y‖) ^ γ)) := integral_mul_const _ _
        _ ≤ (5 * (Real.sqrt τ)⁻¹) * (2 ^ γ * min 1 ((Real.sqrt (1 + τ) / ‖y‖) ^ γ)) :=
            mul_le_mul_of_nonneg_right
              ((setIntegral_le_integral hkI (Eventually.of_forall fun z => hk0 z)).trans hkM)
              (by positivity)
        _ = 5 * 2 ^ γ * farMajorant γ τ ‖y‖ := by
            unfold farMajorant
            ring
    have hfar : 0 ≤ farMajorant γ τ ‖y‖ := by
      unfold farMajorant
      positivity
    have hnear : 0 ≤ nearMajorant γ τ ‖y‖ := by
      unfold nearMajorant
      positivity
    have hsplit := integral_add_compl hB hkwI
    unfold kernelWeightIntegral
    rw [← hsplit]
    have e1 : 0 ≤ 5 * 2 ^ γ * nearMajorant γ τ ‖y‖ := mul_nonneg (by positivity) hnear
    have e2 : 0 ≤ 16 * max C2 0 * farMajorant γ τ ‖y‖ := mul_nonneg (by positivity) hfar
    calc _ ≤ 16 * max C2 0 * nearMajorant γ τ ‖y‖ + 5 * 2 ^ γ * farMajorant γ τ ‖y‖ :=
          add_le_add hin hout
      _ ≤ (5 * 2 ^ γ + 16 * max C2 0) * (farMajorant γ τ ‖y‖ + nearMajorant γ τ ‖y‖) := by
          nlinarith

end Breakdown.FarField
