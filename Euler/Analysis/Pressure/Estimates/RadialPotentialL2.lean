/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space

import Euler.Analysis.Transport.Flow.EscapeBound
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import CAS.CEGA
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Finite-energy estimate for the radial homotopy operator

In three dimensions, the operator `u ↦ ∫₀¹ t • u(t • x) dt` has L² operator norm at most two.
The substitution `t = r²` reduces the estimate to the Cauchy-Schwarz inequality and cancels the
Jacobian of the dilation. Only continuity and finite energy are needed; no derivative
integrability is assumed.

## Main results

* `Euler.ComparatorBridge.radial_average_sq_le_action`: the pointwise Cauchy-Schwarz bound.
* `Euler.ComparatorBridge.radial_average_memLp_and_energy`: the radial average is in L² with
  squared norm at most four times that of `u`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal

namespace Euler.ComparatorBridge

/-- A square substitution removes the singular weight in the radial estimate. -/
private theorem radial_average_eq_quadratic (u : ℝ^3 → ℝ^3) (hu : Continuous u) (x : ℝ^3) :
    (∫ t in (0 : ℝ)..1, t • u (t • x)) =
      ∫ r in (0 : ℝ)..1, (2 * r ^ 3) • u (r ^ 2 • x) := by
  have hd (r : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by cas
  have h := intervalIntegral.integral_deriv_smul_comp
    (a := (0 : ℝ)) (b := 1) (f := fun r : ℝ ↦ r ^ 2) (f' := fun r ↦ 2 * r)
    (g := fun t ↦ t • u (t • x)) (fun r _ ↦ hd r)
    (by fun_prop) (by fun_prop)
  simp only [Function.comp_apply, zero_pow (by norm_num : 2 ≠ 0), one_pow,
    smul_smul] at h
  rw [← h]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  rw [show 2 * r * r ^ 2 = 2 * r ^ 3 by ring]

/-- Squared L² energy of a dilated field, with its compensating factor. -/
private theorem quadratic_dilation_energy (u : ℝ^3 → ℝ^3) {r : ℝ} (hr : r ≠ 0) :
    (∫ x : ℝ^3, ‖(2 * r ^ 3) • u (r ^ 2 • x)‖ ^ 2) =
      4 * (∫ x : ℝ^3, ‖u x‖ ^ 2) := by
  simp_rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (fun x : ℝ^3 ↦ ‖u x‖ ^ 2)
      (r ^ 2) (hR := sq_nonneg r)]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
  field_simp
  ring

/-- The quadratic parametrization has finite total action, exactly four times
that of the original field. -/
private theorem quadratic_radial_action (u : ℝ^3 → ℝ^3) (hu : Continuous u)
    (hL2 : MemLp u 2) :
    Integrable (fun x : ℝ^3 ↦ ∫ r in Ioc (0 : ℝ) 1,
      ‖(2 * r ^ 3) • u (r ^ 2 • x)‖ ^ 2) ∧
    (∫ x : ℝ^3, ∫ r in Ioc (0 : ℝ) 1,
      ‖(2 * r ^ 3) • u (r ^ 2 • x)‖ ^ 2) =
        4 * (∫ x : ℝ^3, ‖u x‖ ^ 2) := by
  let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let W : ℝ → ℝ^3 → ℝ^3 := fun r x ↦ (2 * r ^ 3) • u (r ^ 2 • x)
  have hm : AEStronglyMeasurable (fun rx : ℝ × ℝ^3 ↦ ‖W rx.1 rx.2‖ ^ 2)
      (ν.prod volume) := by fun_prop
  have hE : Integrable (fun x : ℝ^3 ↦ ‖u x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2
  have henergy : (fun r : ℝ ↦ ∫ x : ℝ^3, ‖W r x‖ ^ 2) =ᵐ[ν]
      fun _ ↦ 4 * (∫ x : ℝ^3, ‖u x‖ ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact quadratic_dilation_energy u (ne_of_gt hr.1)
  have houter : Integrable (fun r : ℝ ↦ ∫ x : ℝ^3, ‖W r x‖ ^ 2) ν :=
    (integrable_const _).congr henergy.symm
  have hprod : Integrable (fun rx : ℝ × ℝ^3 ↦ ‖W rx.1 rx.2‖ ^ 2)
      (ν.prod volume) := by
    apply (integrable_prod_iff hm).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      dsimp [W]
      simp_rw [norm_smul, mul_pow]
      exact (hE.comp_smul (pow_ne_zero 2 (ne_of_gt hr.1))).const_mul _
    · simpa only [norm_pow, norm_norm] using houter
  refine ⟨hprod.integral_prod_right, ?_⟩
  calc
    (∫ x : ℝ^3, ∫ r, ‖W r x‖ ^ 2 ∂ν) =
        ∫ r, (∫ x : ℝ^3, ‖W r x‖ ^ 2) ∂ν := (integral_integral_swap hprod).symm
    _ = ∫ _ : ℝ, 4 * (∫ x : ℝ^3, ‖u x‖ ^ 2) ∂ν := integral_congr_ae henergy
    _ = 4 * (∫ x : ℝ^3, ‖u x‖ ^ 2) := by
      simp [ν]

/-- Pointwise Cauchy-Schwarz for the regularized radial parametrization. -/
private theorem radial_average_sq_le_action (u : ℝ^3 → ℝ^3) (hu : Continuous u) (x : ℝ^3) :
    ‖∫ t in (0 : ℝ)..1, t • u (t • x)‖ ^ 2 ≤
      ∫ r in Ioc (0 : ℝ) 1, ‖(2 * r ^ 3) • u (r ^ 2 • x)‖ ^ 2 := by
  let W : ℝ → ℝ^3 := fun r ↦ (2 * r ^ 3) • u (r ^ 2 • x)
  have hW : Continuous W := by dsimp [W]; fun_prop
  have hmem : MemLp W 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
    apply (memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).mpr
    exact ((hW.norm.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have h := norm_integral_sq_le_action (volume.restrict (Ioc (0 : ℝ) 1)) W hmem
  rw [radial_average_eq_quadratic u hu x,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  simpa [W] using h

/-- The radial homotopy average preserves L², with operator norm at most two. -/
theorem radial_average_memLp_and_energy (u : ℝ^3 → ℝ^3) (hu : Continuous u)
    (hL2 : MemLp u 2) :
    MemLp (fun x ↦ ∫ t in (0 : ℝ)..1, t • u (t • x)) 2 ∧
    (∫ x : ℝ^3, ‖∫ t in (0 : ℝ)..1, t • u (t • x)‖ ^ 2) ≤
      4 * (∫ x : ℝ^3, ‖u x‖ ^ 2) := by
  obtain ⟨hact, henergy⟩ := quadratic_radial_action u hu hL2
  have hm : AEStronglyMeasurable (fun x : ℝ^3 ↦ ∫ t in (0 : ℝ)..1, t • u (t • x)) := by
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hc : Continuous (fun tx : ℝ × ℝ^3 ↦ tx.1 • u (tx.1 • tx.2)) := by fun_prop
    exact hc.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
  have hb := radial_average_sq_le_action u hu
  have hint : Integrable (fun x : ℝ^3 ↦ ‖∫ t in (0 : ℝ)..1, t • u (t • x)‖ ^ 2) := by
    apply hact.mono' (hm.norm.pow 2)
    exact Eventually.of_forall
        (fun x ↦ by simpa only [Pi.pow_apply, norm_pow, norm_norm] using hb x)
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).mpr hint, ?_⟩
  exact (integral_mono hint hact hb).trans_eq henergy

end Euler.ComparatorBridge
