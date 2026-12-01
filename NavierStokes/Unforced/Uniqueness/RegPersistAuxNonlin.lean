/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegPersistAuxDefs
import PDE.Analysis.Normed.PiLp.CompareExp
public import PDE.Analysis.Complex.Coef
public import PDE.Analysis.Complex.Definitions

/-!
# A bound of the nonlinear term at one frequency by a convolution

For a divergence-free field the derivative in the nonlinear term can be moved outside the product,
and on the Fourier side this bounds the nonlinear term at `ξ` by `|ξ|` times a convolution.
`Breakdown.SmoothFlow.enorm_nonlinSymbol_le` says: there is `C` such that
`|N(f)(ξ)| ≤ C |ξ| ∫ |f(η)| |f(ξ - η)| dη` for every `ξ` and every measurable solenoidal symbol `f`
with finite `H³` norm. `NavierStokes.Unforced.Uniqueness.RegPersistAuxGain`,
`NavierStokes.Unforced.Uniqueness.RegAprioriAuxEnergyPart2` and
`NavierStokes.Unforced.Frac.RegPowerMildGain` use it.

## Motivation

The nonlinear term contains one derivative. For a divergence-free field the derivative can be
moved outside the product. On the Fourier side this bounds the nonlinear term at `ξ` by `|ξ|`
times a convolution, the form that the energy and regularity estimates use. It serves the
regularity step of the chain from a profile to the breakdown on `ℝ³` (question `unforced`).

## The idea

For a solenoidal symbol `f` with finite `H³` norm the advection symbol has the divergence form
`2πi ∑ⱼ ξⱼ (fⱼ ∗ fᵢ)(ξ)`, because `∑ⱼ ηⱼ fⱼ(η) = 0`. Each convolution is at most
`(|f| ∗ |f|)(ξ)`, the sum over `j` costs a constant times `|ξ|`, and the projection `P(ξ)` is
bounded.

## Main results

* **all** `Breakdown.SmoothFlow.enorm_nonlinSymbol_le`: there is a constant `C` such that for
  every measurable solenoidal symbol `f` with `‖f‖_{H³}` finite and every `ξ`,
  `|N(f)(ξ)| ≤ C |ξ| ∫ |f(η)| |f(ξ - η)| dη`.

## Relations

Uses `Breakdown.SmoothFlow.advectionSymbol_eq_div` of
`NavierStokes.Unforced.Uniqueness.RegToolkit`. Used by
`NavierStokes.Unforced.Uniqueness.RegPersistAuxGain`,
`NavierStokes.Unforced.Uniqueness.RegAprioriAuxEnergyPart2` and
`NavierStokes.Unforced.Frac.RegPowerMildGain`.

## What stays open

Nothing: the bound is proved for all symbols in the class. The statement gives the existence of
`C`, not its value.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

private theorem norm_sum_coord_mul_le (ξ : Space) (z : Coef) :
    ‖∑ i, ((ξ i : ℝ) : ℂ) * z i‖ ≤ 3 * (‖ξ‖ * ‖z‖) := by
  calc _ ≤ ∑ i, ‖((ξ i : ℝ) : ℂ) * z i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, ‖ξ‖ * ‖z‖ := by
        gcongr with i
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul (PiLp.norm_apply_le ξ i) (PiLp.norm_apply_le z i) (norm_nonneg _)
          (norm_nonneg _)
    _ = 3 * (‖ξ‖ * ‖z‖) := by simp

private theorem norm_freqVec_le (ξ : Space) : ‖freqVec ξ‖ ≤ 3 * ‖ξ‖ := by
  calc ‖freqVec ξ‖ ≤ ∑ i, ‖freqVec ξ i‖ := PiLp.norm_le_sum_norm _
    _ ≤ ∑ _i : Fin 3, ‖ξ‖ := by
        gcongr with i
        have e : freqVec ξ i = ((ξ i : ℝ) : ℂ) := rfl
        rw [e, Complex.norm_real]
        exact PiLp.norm_apply_le ξ i
    _ = 3 * ‖ξ‖ := by simp

private theorem norm_divFreeC_le_ten (ξ : Space) (z : Coef) : ‖divFreeC ξ z‖ ≤ 10 * ‖z‖ := by
  unfold divFreeC
  have hk : (‖ξ‖ ^ 2)⁻¹ * ‖ξ‖ ^ 2 ≤ 1 := by
    rcases eq_or_ne ‖ξ‖ 0 with h | h
    · simp [h]
    · rw [inv_mul_cancel₀ (by positivity)]
  calc _ ≤ ‖z‖ + ‖((((‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) * ∑ i, ((ξ i : ℝ) : ℂ) * z i) • freqVec ξ‖ :=
        norm_sub_le _ _
    _ ≤ ‖z‖ + 9 * ‖z‖ := by
        gcongr
        rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        calc (‖ξ‖ ^ 2)⁻¹ * ‖∑ i, ((ξ i : ℝ) : ℂ) * z i‖ * ‖freqVec ξ‖
            ≤ (‖ξ‖ ^ 2)⁻¹ * (3 * (‖ξ‖ * ‖z‖)) * (3 * ‖ξ‖) := by
              gcongr
              · exact norm_sum_coord_mul_le ξ z
              · exact norm_freqVec_le ξ
          _ = 9 * ‖z‖ * ((‖ξ‖ ^ 2)⁻¹ * ‖ξ‖ ^ 2) := by ring
          _ ≤ 9 * ‖z‖ * 1 := by gcongr
          _ = 9 * ‖z‖ := by ring
    _ = 10 * ‖z‖ := by ring

private theorem enorm_divFreeC_le_ten (ξ : Space) (z : Coef) : ‖divFreeC ξ z‖ₑ ≤ 10 * ‖z‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  calc ENNReal.ofReal ‖divFreeC ξ z‖ ≤ ENNReal.ofReal (10 * ‖z‖) :=
        ENNReal.ofReal_le_ofReal (norm_divFreeC_le_ten ξ z)
    _ = 10 * ENNReal.ofReal ‖z‖ := by
        rw [ENNReal.ofReal_mul (by norm_num)]
        simp

/-- There is a constant `C` such that for every measurable solenoidal symbol `f` with `‖f‖_{H³}`
finite and every `ξ`, `|N(f)(ξ)| ≤ C |ξ| ∫ |f(η)| |f(ξ - η)| dη`. Here `N(f)` is the nonlinear term
`nonlinSymbol f`. -/
theorem enorm_nonlinSymbol_le : ∃ C : ℝ, ∀ f : Space → Coef, AEStronglyMeasurable f volume →
    IsSolenoidalSymbol f → hsNormSq 3 f < ⊤ → ∀ ξ,
      ‖nonlinSymbol f ξ‖ₑ ≤ ENNReal.ofReal (C * ‖ξ‖) * ∫⁻ η, ‖f η‖ₑ * ‖f (ξ - η)‖ₑ := by
  obtain ⟨C0, hC0⟩ := weightedFreqL1_le 0
  obtain ⟨C1, hC1⟩ := weightedFreqL1_le 1
  refine ⟨2 * π * 90, fun f hm hs h3 ξ => ?_⟩
  have hW : freqL1Norm f < ⊤ := by
    have h := hC0 f
    simp only [pow_zero, ENNReal.ofReal_one, one_mul, zero_add] at h
    refine h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      ((hsNormSq_le_of_le (by norm_num) f).trans_lt h3).ne
  have hG : gradFreqL1Norm f < ⊤ := by
    have h := hC1 f
    refine lt_of_le_of_lt ?_ (h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) h3.ne)))
    unfold gradFreqL1Norm
    refine lintegral_mono fun η => ?_
    gcongr
    simp
  have h1 : hsNormSq 1 f < ⊤ := (hsNormSq_le_of_le (by norm_num) f).trans_lt h3
  set Q := ∫⁻ η, ‖f η‖ₑ * ‖f (ξ - η)‖ₑ with hQ
  have hconv : ∀ i j, ‖convC (fun η => f η j) (fun η => f η i) ξ‖ₑ ≤ Q := by
    intro i j
    unfold convC
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun η => ?_)
    rw [eNorm_mul]
    gcongr
    · exact PiLp.eNorm_apply_le _ _
    · exact PiLp.eNorm_apply_le _ _
  have hterm : ∀ i j, ‖((ξ j : ℝ) : ℂ) * convC (fun η => f η j) (fun η => f η i) ξ‖ₑ ≤ ‖ξ‖ₑ * Q := by
    intro i j
    rw [eNorm_mul]
    gcongr
    · rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
      exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le ξ j)
    · exact hconv i j
  have hc : ‖(2 * (π : ℂ) * Complex.I)‖ₑ = ENNReal.ofReal (2 * π) := by
    rw [← ofReal_norm]
    congr 1
    simp [abs_of_pos Real.pi_pos]
  have hcomp : ∀ i, ‖(2 * (π : ℂ) * Complex.I *
      ∑ j, ((ξ j : ℝ) : ℂ) * convC (fun η => f η j) (fun η => f η i) ξ)‖ₑ ≤
        ENNReal.ofReal (2 * π) * (3 * (‖ξ‖ₑ * Q)) := by
    intro i
    rw [eNorm_mul, hc]
    gcongr
    calc _ ≤ ∑ j, ‖((ξ j : ℝ) : ℂ) * convC (fun η => f η j) (fun η => f η i) ξ‖ₑ := eNorm_sum_le _ _
      _ ≤ ∑ _j : Fin 3, ‖ξ‖ₑ * Q := Finset.sum_le_sum fun j _ => hterm i j
      _ = 3 * (‖ξ‖ₑ * Q) := by simp
  rw [nonlinSymbol, eNorm_neg, advectionSymbol_eq_div hs hm hW hG h1 ξ]
  refine (enorm_divFreeC_le_ten ξ _).trans ?_
  have hsum := enorm_le_sum_enorm_apply_coef (WithLp.toLp 2 (fun i => 2 * (π : ℂ) * Complex.I *
      ∑ j, ((ξ j : ℝ) : ℂ) * convC (fun η => f η j) (fun η => f η i) ξ) : Coef)
  calc 10 * ‖(WithLp.toLp 2 (fun i => 2 * (π : ℂ) * Complex.I *
        ∑ j, ((ξ j : ℝ) : ℂ) * convC (fun η => f η j) (fun η => f η i) ξ) : Coef)‖ₑ
      ≤ 10 * ∑ _i : Fin 3, ENNReal.ofReal (2 * π) * (3 * (‖ξ‖ₑ * Q)) := by
        gcongr
        exact hsum.trans (Finset.sum_le_sum fun i _ => hcomp i)
    _ = ENNReal.ofReal (2 * π * 90 * ‖ξ‖) * Q := by
        have e1 : ENNReal.ofReal (2 * π * 90 * ‖ξ‖) = ENNReal.ofReal (2 * π) * 90 * ‖ξ‖ₑ := by
          rw [ENNReal.ofReal_mul (p := 2 * π * 90) (by positivity),
            ENNReal.ofReal_mul (p := 2 * π) (by positivity), ofReal_norm]
          simp
        rw [e1]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end Breakdown.SmoothFlow
