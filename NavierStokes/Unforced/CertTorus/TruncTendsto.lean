/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertTorus.KernelStatementsIntegral
public import PDE.Analysis.MeasureTheory.Integrability

/-!
# The truncated integral operator converges to `profileBilin`

For a field `W` that is continuous in `(s, y)` and bounded, the truncated integral
`profileBilinTrunc W W T s y`, over `0 < τ ≤ T`, tends to `profileBilin W W s y`, the integral over
all `τ > 0`, as `T → ∞`. `Breakdown.FarField.truncTendsto_of_kernel` proves this proposition,
`TruncTendsto`, from `KernelConvSup`, `LerayKernelBound` and `LerayKernelMeasurable`. The integrand
is at most a constant times `(1 + τ)⁻¹ τ^{-1/2}`, which is integrable on `(0, ∞)`.
`Breakdown.FarField.integralEquationOfOrbit_holds` of
`NavierStokes.Unforced.CertTorus.IntegralEquationClosed` uses it.

## Motivation

The integral equation `W = profileBilin W W` of an orbit field is obtained from the Duhamel
formula on a time window of length `log (1 + T)`, as `T` tends to infinity. The formula splits
into a heat part, which tends to zero, and an integral over `0 < τ ≤ T`. This module proves
that the integral converges to the integral over all `τ > 0`. It serves
`Breakdown.FarField.IntegralEquationOfOrbit`, a step of the proof that a weak profile is a
profile, for the torus statement of the cell layer (question `unforced`).

## The idea

`profileBilinTrunc W W T s y` is minus the integral over `0 < τ ≤ T` of `(1 + τ)⁻¹` times the
convolution of `lerayKernel` at time `τ` with the tensor of the shifted field
`W(s - log (1 + τ), z/√(1 + τ))`. For a bounded field, `|W| ≤ C_W`, the bound `KernelConvSup`
of the convolution gives the integrand the bound `C C_W² (1 + τ)⁻¹ τ^{-1/2}`, which is
integrable on `(0, ∞)`: like `τ^{-1/2}` near zero and like `τ^{-3/2}` at infinity. The integrand
is measurable because the kernel is jointly measurable. So the integrals over `(0, T]` converge
to the integral over `(0, ∞)`.

## Main results

* **all** `Breakdown.FarField.truncTendsto_of_kernel`: assume `KernelConvSup`,
  `LerayKernelBound` and `LerayKernelMeasurable`. Then `TruncTendsto` holds: for every `W` that
  is continuous in `(s, y)` and bounded, and for all `s` and `y`, `profileBilinTrunc W W T s y`
  tends to `profileBilin W W s y` as `T` tends to infinity.

The 5 private declarations bound the tensor of two bounded fields, prove measurability and
continuity of the shifted field, and prove that `(1 + τ)⁻¹ τ^{-1/2}` is integrable on `(0, ∞)`.

## Relations

The propositions are defined in `NavierStokes.Unforced.CertTorus.KernelStatementsIntegral` and
`NavierStokes.Unforced.CertTorus.KernelStatements`. The theorem is used by
`Breakdown.FarField.integralEquationOfOrbit_holds` in
`NavierStokes.Unforced.CertTorus.IntegralEquationClosed`, through
`Breakdown.FarField.integralEquationOfOrbit_of_kernel`.

## What stays open

The three kernel statements are hypotheses here (the bound `LerayKernelBound` is not used in
the proof); `NavierStokes.Unforced.CertTorus.IntegralEquationClosed` supplies them.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.FarField

open Freq

private lemma norm_tensorField_le_mul {a b : Space → Space} {A B : ℝ} (ha : ∀ z, ‖a z‖ ≤ A)
    (hb : ∀ z, ‖b z‖ ≤ B) (z : Space) : ‖tensorField a b z‖ ≤ A * B := by
  have hA : 0 ≤ A := (norm_nonneg _).trans (ha z)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb z)
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hA hB)).2 fun j => ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hA hB)).2 fun k => ?_
  show ‖a z j * b z k‖ ≤ A * B
  rw [norm_mul]
  exact mul_le_mul ((PiLp.norm_apply_le (a z) j).trans (ha z))
    ((PiLp.norm_apply_le (b z) k).trans (hb z)) (norm_nonneg _) hA

private lemma measurable_similarityArg (s : ℝ) :
    Measurable (fun p : ℝ × Space => (s - Real.log (1 + p.1), (Real.sqrt (1 + p.1))⁻¹ • p.2)) :=
  (measurable_const.sub (Real.measurable_log.comp (measurable_const.add measurable_fst))).prodMk
    (((Real.continuous_sqrt.measurable.comp (measurable_const.add measurable_fst)).inv).smul
      measurable_snd)

private lemma continuous_similarityShift {W : ℝ → Space → Space}
    (hW : Continuous (fun p : ℝ × Space => W p.1 p.2)) (s τ : ℝ) :
    Continuous (similarityShift W s τ) :=
  hW.comp (continuous_const.prodMk (continuous_const_smul _))

private lemma measurable_tensorField_shift {W : ℝ → Space → Space}
    (hW : Continuous (fun p : ℝ × Space => W p.1 p.2)) (s τ : ℝ) :
    Measurable (tensorField (similarityShift W s τ) (similarityShift W s τ)) := by
  have h := continuous_similarityShift hW s τ
  have hj : ∀ j : Fin 3, Continuous fun z => similarityShift W s τ z j :=
    fun j => (EuclideanSpace.proj j).continuous.comp h
  exact (continuous_pi fun j => continuous_pi fun k => (hj j).mul (hj k)).measurable

/-- `KernelConvSup`, `LerayKernelBound` and `LerayKernelMeasurable` imply `TruncTendsto`.
`TruncTendsto` says that for every `W` that is continuous in `(s, y)` and bounded, and for all `s`
and `y`, `profileBilinTrunc W W T s y` tends to `profileBilin W W s y` as `T` tends to infinity. The
hypotheses are the bound of `kernelConv τ F` by `C τ^{-1/2}` times the sup of `F`, the bound
`|lerayKernel i j k τ x| ≤ C / (‖x‖ + √τ)⁴`, and the measurability of `lerayKernel` in `(τ, x)`. -/
theorem truncTendsto_of_kernel :
    KernelConvSup → LerayKernelBound → LerayKernelMeasurable → TruncTendsto := by
  intro hSup _ hM W hW CW hCW s y
  obtain ⟨C, hC⟩ := hSup
  set f : ℝ → Space := fun τ =>
    (1 + τ)⁻¹ • kernelConv τ (tensorField (similarityShift W s τ) (similarityShift W s τ)) y with hf
  set G : Fin 3 → ℝ × Space → ℝ := fun i p =>
    ∑ j : Fin 3, ∑ k : Fin 3, lerayKernel i j k p.1 (y - p.2) *
      (W (s - Real.log (1 + p.1)) ((Real.sqrt (1 + p.1))⁻¹ • p.2) j *
        W (s - Real.log (1 + p.1)) ((Real.sqrt (1 + p.1))⁻¹ • p.2) k) with hG
  have hfG : f = fun τ => (1 + τ)⁻¹ • ∑ i : Fin 3, (∫ z, G i (τ, z)) • unitVector i := rfl
  have hV : Measurable (fun p : ℝ × Space =>
      W (s - Real.log (1 + p.1)) ((Real.sqrt (1 + p.1))⁻¹ • p.2)) :=
    hW.measurable.comp (measurable_similarityArg s)
  have hVj : ∀ j : Fin 3, Measurable (fun p : ℝ × Space =>
      W (s - Real.log (1 + p.1)) ((Real.sqrt (1 + p.1))⁻¹ • p.2) j) :=
    fun j => (EuclideanSpace.proj j).continuous.measurable.comp hV
  have hGm : ∀ i, Measurable (G i) := by
    intro i
    refine Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun k _ => ?_
    exact ((hM i j k).comp (measurable_fst.prodMk (measurable_const.sub measurable_snd))).mul
      ((hVj j).mul (hVj k))
  have hIm : ∀ i, Measurable (fun τ : ℝ => ∫ z, G i (τ, z)) :=
    fun i => (hGm i).stronglyMeasurable.integral_prod_right'.measurable
  have hfm : Measurable f := by
    rw [hfG]
    exact (measurable_const.add measurable_id).inv.smul
      (Finset.measurable_sum _ fun i _ => (hIm i).smul_const _)
  have hbound : ∀ τ ∈ Ioi (0 : ℝ),
      ‖f τ‖ ≤ (C * (CW * CW)) * ((1 + τ)⁻¹ * τ ^ (-(1 / 2 : ℝ))) := by
    intro τ hτ
    have hτ0 : (0 : ℝ) < τ := hτ
    have hsh : ∀ z, ‖similarityShift W s τ z‖ ≤ CW := fun z => hCW _ _
    have hk := hC τ hτ0 _ (measurable_tensorField_shift hW s τ) (CW * CW)
      (norm_tensorField_le_mul hsh hsh) y
    have hinv0 : 0 ≤ (1 + τ)⁻¹ := inv_nonneg.2 (by linarith)
    calc ‖f τ‖ = (1 + τ)⁻¹ *
          ‖kernelConv τ (tensorField (similarityShift W s τ) (similarityShift W s τ)) y‖ := by
          rw [hf, norm_smul, Real.norm_eq_abs, abs_of_nonneg hinv0]
      _ ≤ (1 + τ)⁻¹ * (C * τ ^ (-(1 / 2 : ℝ)) * (CW * CW)) :=
          mul_le_mul_of_nonneg_left hk hinv0
      _ = (C * (CW * CW)) * ((1 + τ)⁻¹ * τ ^ (-(1 / 2 : ℝ))) := by ring
  have hint : IntegrableOn f (Ioi 0) :=
    (integrableOn_inv_one_add_mul_rpow.const_mul (C * (CW * CW))).mono' hfm.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hbound))
  have hlim := (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id).neg
  refine hlim.congr' ((eventually_ge_atTop 0).mono fun T hT => ?_)
  simp only [id, profileBilinTrunc]
  rw [intervalIntegral.integral_of_le hT]
