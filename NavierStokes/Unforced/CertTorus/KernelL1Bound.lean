/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.KernelStatementsIntegral

/-!
# The Leray kernel is integrable in space, with `L¹` norm at most `C τ^{-1/2}`

The convolution of the Leray kernel with a bounded tensor is estimated through the `L¹` norm of the
kernel: for `τ > 0`, `lerayKernel i j k τ` is integrable in space and
`∫ |lerayKernel i j k τ| ≤ C τ^{-1/2}`, with one `C` for all indices.
`Breakdown.FarField.kernelL1Bound_of_bound` proves this proposition, `KernelL1Bound`, from
`LerayKernelBound` and `LerayKernelMeasurable`. The pointwise bound `B/(|x| + √τ)⁴` has the integral
`B τ^{-1/2} ∫ (1 + |x|)⁻⁴ dx`, which is finite in dimension three.
`NavierStokes.Unforced.CertTorus.IntegralEquationClosed` uses it, and its conclusion is a hypothesis
of `Breakdown.FarField.kernelConvSup_of_l1`.

## Motivation

The convolution with the Leray kernel is applied to bounded tensors. The basic estimate for
it is the `L¹` norm of the kernel in space, which must be finite and of the size `τ^{-1/2}`.
This is the proposition `KernelL1Bound`. It serves the integral equation of an orbit in the
proof that a weak profile gives a profile, on the way from a cell system to the statement on
the torus (question `unforced`).

## The idea

The kernel is bounded by `C (|x| + √τ)⁻⁴`. With `s = √τ`,
`C/(|x| + s)⁴ = C s⁻⁴ (1 + |x/s|)⁻⁴`, and the change of variables `x = s x'` gives
`∫ C/(|x| + s)⁴ dx = C s⁻¹ ∫ (1 + |x|)⁻⁴ dx`. The last integral is finite in dimension three.

## Main results

* **general lemma** `Breakdown.FarField.kernelL1Bound_of_bound`: `LerayKernelBound` and
  `LerayKernelMeasurable` imply `KernelL1Bound`: there is `C` such that for all `i`, `j`, `k`
  and `τ > 0`, `lerayKernel i j k τ` is integrable and `∫ |lerayKernel i j k τ| ≤ C τ^{-1/2}`.
* **general lemma** `Breakdown.FarField.Internal.KernelL1.integral_bound`,
  `Breakdown.FarField.Internal.KernelL1.integrable_bound`: for `s > 0`, `x ↦ C/(‖x‖ + s)⁴` is
  integrable on `ℝ³` with integral `C (∫ (1 + ‖x‖)⁻⁴ dx) s⁻¹`.

There are 2 further lemmas, the two algebraic forms of the bound.

## Relations

The propositions are defined in `NavierStokes.Unforced.CertTorus.KernelStatements`. The
hypotheses are proved in `NavierStokes.Unforced.CertTorus.LerayKernelBound` and
`NavierStokes.Unforced.CertTorus.LerayKernelContinuity`. The theorem is used in
`NavierStokes.Unforced.CertTorus.IntegralEquationClosed`; its conclusion is the hypothesis of
`Breakdown.FarField.kernelConvSup_of_l1`.

The module uses the shared lemma `Breakdown.integrable_four` of
`NavierStokes.Unforced.Space.Measure`.

## What stays open

Nothing: the implication is proved as stated.
-/

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown.FarField

namespace Internal.KernelL1

lemma bracket_smul_eq {s : ℝ} (hs : 0 < s) (x : Space) :
    (1 + ‖s⁻¹ • x‖) ^ (-(4 : ℝ)) = s ^ 4 / (‖x‖ + s) ^ 4 := by
  have hx : 0 ≤ ‖x‖ := norm_nonneg x
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
  have hpos : 0 < 1 + s⁻¹ * ‖x‖ := by positivity
  rw [Real.rpow_neg hpos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h1 : 1 + s⁻¹ * ‖x‖ = (‖x‖ + s) / s := by
    field_simp
    ring
  rw [h1, div_pow, inv_div]

lemma bound_eq {s : ℝ} (C : ℝ) (hs : 0 < s) (x : Space) :
    C / (‖x‖ + s) ^ 4 = C * (s ^ 4)⁻¹ * (1 + ‖s⁻¹ • x‖) ^ (-(4 : ℝ)) := by
  rw [bracket_smul_eq hs x]
  have : 0 < ‖x‖ + s := by positivity
  field_simp

lemma integrable_bound (C : ℝ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : Space => C / (‖x‖ + s) ^ 4) := by
  have h := (integrable_four.comp_smul (inv_ne_zero hs.ne')).const_mul (C * (s ^ 4)⁻¹)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  exact (bound_eq C hs x).symm

lemma integral_bound (C : ℝ) {s : ℝ} (hs : 0 < s) :
    ∫ x : Space, C / (‖x‖ + s) ^ 4 =
      C * (∫ x : Space, (1 + ‖x‖) ^ (-(4 : ℝ))) * s⁻¹ := by
  simp_rw [bound_eq C hs]
  rw [integral_const_mul, Measure.integral_comp_inv_smul volume
      (fun x : Space => (1 + ‖x‖) ^ (-(4 : ℝ))) s, finrank_euclideanSpace_fin, smul_eq_mul,
      abs_of_pos (by positivity)]
  field_simp

end Internal.KernelL1

/-- `LerayKernelBound` and `LerayKernelMeasurable` imply `KernelL1Bound`. The conclusion says that
there is `C` such that for all `i`, `j`, `k` and `τ > 0`, `lerayKernel i j k τ` is integrable and
`∫ |lerayKernel i j k τ| ≤ C τ^{-1/2}`. `LerayKernelBound` is the bound
`|lerayKernel i j k τ x| ≤ C/(‖x‖ + √τ)⁴` and `LerayKernelMeasurable` the joint measurability of the
kernel in `(τ, x)`. -/
theorem kernelL1Bound_of_bound : LerayKernelBound → LerayKernelMeasurable → KernelL1Bound := by
  rintro ⟨C, hC⟩ hM
  refine ⟨C * ∫ x : Space, (1 + ‖x‖) ^ (-(4 : ℝ)), fun i j k τ hτ => ?_⟩
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hmeas : Measurable (lerayKernel i j k τ) :=
    (hM i j k).comp (measurable_const.prodMk measurable_id)
  have hint : Integrable (lerayKernel i j k τ) :=
    (Internal.KernelL1.integrable_bound C hs).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact hC i j k τ x hτ)
  refine ⟨hint, ?_⟩
  calc ∫ x, |lerayKernel i j k τ x| ≤ ∫ x : Space, C / (‖x‖ + Real.sqrt τ) ^ 4 :=
        integral_mono hint.abs (Internal.KernelL1.integrable_bound C hs)
          fun x => hC i j k τ x hτ
    _ = C * (∫ x : Space, (1 + ‖x‖) ^ (-(4 : ℝ))) * (Real.sqrt τ)⁻¹ :=
        Internal.KernelL1.integral_bound C hs
    _ = C * (∫ x : Space, (1 + ‖x‖) ^ (-(4 : ℝ))) * τ ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hτ.le]

end Breakdown.FarField
