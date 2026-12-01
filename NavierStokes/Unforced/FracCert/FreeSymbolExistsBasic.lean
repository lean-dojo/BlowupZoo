/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.FreeSymbolExistsParts
public import PDE.Analysis.Complex.Definitions

/-!
# The solution symbol of the free problem: support, symmetry and zero divergence

## Motivation

The explicit solution `freeSolution α a s` of the free problem on the Fourier side must be
a profile symbol. This module proves three of the five defining properties: it vanishes
for large `ξ`, it satisfies `w(-ξ) = conj w(ξ)`, and `ξ·w(ξ) = 0`. It serves the analogue
with fractional dissipation of the step "a certificate gives a weak profile"
(question `unforced`).

## The idea

`freeSolution α a s ξ` is an integral over `τ > 0` of a real weight times `R_τ s(η)`,
where `η = e^(τ/(2α)) R_τ⁻¹ ξ` and `R_τ` is the rotation by `aτ` about the axis, acting on
points and on complex vectors. If `|ξ|` exceeds the radius of the support of `s`, then so
does `|η|`, and the integrand is zero. The rotation commutes with `ξ ↦ -ξ` and with
complex conjugation, so the symmetry of `s` passes to the integral. For the divergence,
`ξ·(R_τ z) = (R_τ⁻¹ ξ)·z`, and `R_τ⁻¹ ξ` is a multiple of `η`, where `η·s(η) = 0`.

## Main results

* **all** `Breakdown.SteadyCert.FreeSymbolExistsInternal.support_zero`: for `α > 0` and a
  nice symbol `s` there is `R` with `freeSolution α a s ξ = 0` for `|ξ| > R`.
* **all** `Breakdown.SteadyCert.FreeSymbolExistsInternal.conjSymmetric`: for a nice symbol
  `s`, `freeSolution α a s (-ξ) = conjVec (freeSolution α a s ξ)`.
* **all** `Breakdown.SteadyCert.FreeSymbolExistsInternal.divergence`: for a nice symbol
  `s`, `∑ᵢ ξᵢ (freeSolution α a s ξ)ᵢ = 0`.
* **general lemma** `Breakdown.SteadyCert.FreeSymbolExistsInternal.pair_rotC`:
  `∑ᵢ ξᵢ (axialRotationC θ z)ᵢ = ∑ᵢ (axialRotationFormula (-θ) ξ)ᵢ zᵢ`.
* **general lemma** `Breakdown.SteadyCert.FreeSymbolExistsInternal.rotC_conj`: the rotation of
  complex vectors commutes with complex conjugation.
* and 7 further declarations: the coordinates of the two rotations, `|R ξ| = |ξ|`,
  `R(-ξ) = -R ξ`, and conjugation as a real linear isometry.

## Relations

`Breakdown.SteadyCert.freeSolution` and `Breakdown.SteadyCert.axialRotationC` are defined
in `NavierStokes.Unforced.FracCert.FreeSymbolExistsParts`.
`Breakdown.SteadyCert.freeSymbolExists_of` uses the three properties;
`NavierStokes.Unforced.FracCert.FreeSymbolExistsBound` and
`NavierStokes.Unforced.FracCert.FreeSymbolExistsCore` use `support_zero` and `rotC_zero`.

## What stays open

Nothing: the lemmas are proved for every nice symbol, as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Real

noncomputable section

namespace Breakdown

namespace SteadyCert

namespace FreeSymbolExistsInternal

theorem rot_coord (θ : ℝ) (y : Space) :
    axialRotationFormula θ y 0 = Real.cos θ * y 0 - Real.sin θ * y 1 ∧
      axialRotationFormula θ y 1 = Real.sin θ * y 0 + Real.cos θ * y 1 ∧ axialRotationFormula θ y 2 = y 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [axialRotationFormula]

theorem rot_neg (θ : ℝ) (y : Space) : axialRotationFormula θ (-y) = -axialRotationFormula θ y := by
  ext i
  fin_cases i <;> simp [axialRotationFormula] <;> ring

theorem rotC_coord (θ : ℝ) (z : Coef) :
    axialRotationC θ z 0 = (Real.cos θ : ℂ) * z 0 - (Real.sin θ : ℂ) * z 1 ∧
      axialRotationC θ z 1 = (Real.sin θ : ℂ) * z 0 + (Real.cos θ : ℂ) * z 1 ∧ axialRotationC θ z 2 = z 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [axialRotationC]

theorem rotC_conj (θ : ℝ) (z : Coef) :
    axialRotationC θ (Freq.conjVec z) = Freq.conjVec (axialRotationC θ z) := by
  ext i
  fin_cases i <;> simp [axialRotationC, Freq.conjVec_apply, -Complex.ofReal_cos, -Complex.ofReal_sin, Complex.conj_ofReal]

theorem rotC_zero (θ : ℝ) : axialRotationC θ 0 = 0 := by
  ext i
  fin_cases i <;> simp [axialRotationC]

def conjIsometry : Coef →ₗᵢ[ℝ] Coef where
  toLinearMap := Freq.conjVec.toLinearMap
  norm_map' z := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Freq.conjVec_apply]

theorem support_zero {α a : ℝ} (hα : 0 < α) {s : Space → Coef} (hs : Freq.IsNiceSymbol s) :
    ∃ R : ℝ, ∀ ξ : Space, R < ‖ξ‖ → freeSolution α a s ξ = 0 := by
  obtain ⟨R, hR⟩ := hs.2.1.isCompact.isBounded.subset_closedBall 0
  refine ⟨R, fun ξ hξ => ?_⟩
  unfold freeSolution
  refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ => ?_
  have hτ0 : (0 : ℝ) ≤ τ / (2 * α) := div_nonneg (le_of_lt hτ) (by linarith)
  have hn : R < ‖Real.exp (τ / (2 * α)) • axialRotationFormula (-(a * τ)) ξ‖ := by
    rw [norm_smul, axialFormula_norm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc R < ‖ξ‖ := hξ
      _ = 1 * ‖ξ‖ := (one_mul _).symm
      _ ≤ Real.exp (τ / (2 * α)) * ‖ξ‖ :=
        mul_le_mul_of_nonneg_right (Real.one_le_exp hτ0) (norm_nonneg _)
  have hz : s (Real.exp (τ / (2 * α)) • axialRotationFormula (-(a * τ)) ξ) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    have := hR hm
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  rw [hz, rotC_zero, smul_zero]

theorem conjSymmetric {α a : ℝ} {s : Space → Coef} (hs : Freq.IsNiceSymbol s) (ξ : Space) :
    freeSolution α a s (-ξ) = Freq.conjVec (freeSolution α a s ξ) := by
  unfold freeSolution
  change _ = conjIsometry _
  rw [← conjIsometry.integral_comp_comm]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
  have hw : freeWeight α τ (-ξ) = freeWeight α τ ξ := by simp [freeWeight, freqPow]
  rw [hw, rot_neg, smul_neg, hs.2.2.2.1, rotC_conj]
  change _ = Freq.conjVec _
  rw [Freq.conjVec.map_smul]

theorem pair_rotC (θ : ℝ) (ξ : Space) (z : Coef) :
    ∑ i : Fin 3, ((ξ i : ℝ) : ℂ) * axialRotationC θ z i =
      ∑ i : Fin 3, ((axialRotationFormula (-θ) ξ i : ℝ) : ℂ) * z i := by
  obtain ⟨h0, h1, h2⟩ := rotC_coord θ z
  obtain ⟨k0, k1, k2⟩ := rot_coord (-θ) ξ
  simp only [Fin.sum_univ_three, h0, h1, h2, k0, k1, k2, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

theorem divergence {α a : ℝ} {s : Space → Coef} (hs : Freq.IsNiceSymbol s) (ξ : Space) :
    ∑ i : Fin 3, ((ξ i : ℝ) : ℂ) * freeSolution α a s ξ i = 0 := by
  let L : Coef →L[ℂ] ℂ := ∑ i : Fin 3, ((ξ i : ℝ) : ℂ) • EuclideanSpace.proj i
  have hL : ∀ z : Coef, L z = ∑ i : Fin 3, ((ξ i : ℝ) : ℂ) * z i := by
    intro z
    simp [L]
  rw [← hL]
  unfold freeSolution
  by_cases hI : IntegrableOn (fun τ => freeWeight α τ ξ •
    axialRotationC (a * τ) (s (Real.exp (τ / (2 * α)) • axialRotationFormula (-(a * τ)) ξ))) (Set.Ioi 0)
  · rw [← L.integral_comp_comm hI]
    refine setIntegral_eq_zero_of_forall_eq_zero fun τ _ => ?_
    rw [L.map_smul_of_tower, hL, pair_rotC]
    have hd := hs.2.2.2.2 (Real.exp (τ / (2 * α)) • axialRotationFormula (-(a * τ)) ξ)
    simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc] at hd
    rw [← Finset.mul_sum] at hd
    have he : ((Real.exp (τ / (2 * α)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    rw [(mul_eq_zero.mp hd).resolve_left he, smul_zero]
  · rw [integral_undef hI, map_zero]

end FreeSymbolExistsInternal

end SteadyCert

end Breakdown
