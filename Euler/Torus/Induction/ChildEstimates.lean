/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/InductionChildEstimates.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Amplification.PhysicalAmplificationCrossing
public import Euler.Torus.Fourier.PhysicalCutoffEstimates
public import Euler.Torus.Fourier.TruncatedParentResidual
public import Euler.Torus.Hierarchy.ChildFlow
public import Euler.Torus.Hierarchy.ChildFlowDeformation
public import Euler.Torus.Launch.ActivationProfiles
public import Euler.Torus.Phase.WaveProfile

/-!
# The new velocity of a step: the properties (T2), (T3), (T4) and the increments (7.4)

A step adds a wave of frequency `λ` to a parent of size `μ`, and its bounds make the new velocity a
parent again. `TorusEuler.frequencySchedule_child_T2`: if `C_step ≤ λ^(1/32)`, the oscillation is at
most `C_step λ^(-5/4)`, the remaining increment at most `λ⁻¹` in `C^{0,1/2}` and the Jacobians of
the flow at most `C_step λ^(1/4)`, then the new velocity and the Jacobians are at most `λ`. Here
`λ = μ^K`, `μ ≥ 2`, and companion lemmas treat the pressure and the gradient at the origin.
`Euler.Torus.Induction.TruncatedChildStage` and `Euler.Torus.Induction.PhysicalWaveStageClosure`
apply them.

## Motivation

A step of the construction adds a wave to the parent `U_{j-1}`, corrects it and cuts the result
off in frequency. Do the bounds that Section 5 of the paper gives for one step imply the
properties of Theorem 7.1 for the new velocity `U_j`, which the code calls the child? This module
carries the arithmetic of items 5 and 6 of the proof of Theorem 7.1 (Subsection 7.2): the size
bounds (T2), the pressure bound (T3), the splitting (T4) of the gradient at the origin and the
increment bounds (7.4). With (T2), (T3) and (T4) the field `U_j` is a parent for the next step,
and (7.4) is the estimate that the limit of Section 8 sums.

## The idea

The step writes the child as `U_j = V + v_Λ`, where `V = U_{j-1} + O_j + W̄` is the approximate
solution before the cutoff: `O_j` is the oscillation, `W̄` the sum of the mean corrections and
`v_Λ` the Fourier tail. Section 5 bounds each piece by a constant `C_step` times a power of the
frequency `λ = λ_j` of the new wave, or by a power of the next frequency `λ_{j+1}`. The schedule
(1.14) has `λ = μ^K` with `μ = λ_{j-1} ≥ 2` and `K = 320 b (q + 1)`, so `λ ≥ μ^320`, and (7.8)
gives `C_step ≤ λ^{1/32}`. Each constant is then absorbed by a small power of `λ`:
`C_step λ^{-5/4} ≤ λ⁻¹` for the oscillation, `C_step λ^{1/4} ≤ λ` for the deformation of the flow,
`λ^{-3/2} + λ_{j+1}^{-4} ≤ λ⁻¹` for the mean part and the tail,
`C_step λ^{-1/4} + C λ_{j+1}^{-7/2} + λ_{j+1}^{-5} ≤ μ⁻¹` for the Hessian of the pressure, and
`λ^{-1/3} + λ_{j+1}^{-5} ≤ λ^{-1/4}` for the error of the gradient at the origin. At the origin
the leading wave `χ̃ g a F_h` contributes exactly the rank-one matrix `χ̃ a ⊗ κ` of (5.50),
because `F_h(0) = 0`, `F_h'(0) = 1` and the envelope `g` equals one near the origin. The switch
`χ̃` equals one from the crossing time on, because the crossing comes after the first unit of
normalized time.

## Main results

* **lemma** `TorusEuler.spatialHolderHalf_add_exact` and
  `TorusEuler.norm_iteratedFDeriv_le_spatialHolderHalfNorm`: for fields of class `C^{m,1/2}` on
  `ℝ³`, the sum is of this class with norm at most the sum of the norms, and the norm bounds
  every derivative of order `j ≤ m` at every point.
* **family** `TorusEuler.hasFDerivAt_inductionPrimaryWave_origin`: for every label map `A t` that
  is differentiable at the origin and fixes it, every amplitude differentiable at the origin,
  every switch, `0 < h ≤ 1` and `0 < 2 ell < 1/2`, the periodized leading wave `χ̃ g a F_h` has
  the gradient `χ̃(t) a(t, 0) ⊗ (DA)ᵀk` at the origin.
* **lemma** `TorusEuler.induction_approximate_child_center_split` and
  `TorusEuler.induction_child_center_split`: if the remaining oscillatory profiles and the mean
  part have gradients at the origin of total size at most `C_step λ^{-5/12}`, with
  `C_step ≤ λ^{1/32}`, the error `E_c` of (5.50) is at most `λ^{-1/3}`; adding a tail whose
  gradient at the origin is at most `λ_{j+1}^{-5}`, with `2^12 ≤ λ ≤ λ_{j+1}`, keeps the
  splitting with an error at most `λ^{-1/4}`.
* **family** `TorusEuler.frequencySchedule_child_velocity_increment`: for frequencies of the form
  of the schedule, `μ ≥ 2`, `b ≥ 1` and orders `m ≤ q ≤ qNext`, a mean part of `C^{m,1/2}` norm
  at most `C (μ^9)^{b(m+2)} λ^{-5/2}` with `C ≤ μ` and a tail of norm at most
  `λ^{5m} λ_{j+1}^{-5}` give `‖U_j - U_{j-1} - O_j‖_{C^{m,1/2}} ≤ λ⁻¹`, the second bound of (7.4).
* **family** `TorusEuler.frequencySchedule_child_T2`: under `C_step ≤ λ^{1/32}` and
  `max 2 (2C)² ≤ λ_{j+1}`, with `|U_{j-1}| ≤ μ`, the bounds of the step for the oscillation
  (`C_step λ^{-5/4}`), the rest of the increment (`λ⁻¹` in `C^{0,1/2}`), the Jacobians of the
  flow (`C_step λ^{1/4}`) and the residual (`C λ_{j+1}^{-7/2} + λ_{j+1}^{-5}`) give the three
  bounds of (T2) on `[0, T]`: `|U_j| ≤ λ`, both Jacobians at most `λ`, `|R_j| ≤ λ_{j+1}^{-3}`.
* **lemma** `TorusEuler.frequencySchedule_child_pressure_budget`: under the same two conditions,
  `C_step λ^{-1/4} + C λ_{j+1}^{-7/2} + λ_{j+1}^{-5} ≤ μ⁻¹`.
* **family** `TorusEuler.frequencySchedule_child_T3`: let the parent have the index `j` and the
  frequency `λ_j ≥ 2`. If the Hessian of its pressure is at most `(Σ_{i<j} λ_i⁻¹) Id` on
  `[0, S_parent]`, and the Hessian of the child pressure exceeds it by at most the left side of
  the budget on `[0, S_child]`, `S_child ≤ S_parent`, then the Hessian of the child pressure is
  at most `(Σ_{i≤j} λ_i⁻¹) Id` on `[0, S_child]`.
* **family** `TorusEuler.frequencySchedule_child_T4_center`: for every growing crossing of an
  amplification record, the splitting (5.50) of `∇V` at the origin with error at most `λ^{-1/3}`
  and a tail of `C^{2,1/2}` norm at most `λ_{j+1}^{-5}` give the part of (T4) at the origin:
  the splitting of `∇U_j` on the active interval with error at most `λ^{-1/4}`, the switch equal
  to one from the crossing on, and the ratio of the couplings at the crossing.

## Relations

The inequalities use `TorusEuler.truncatedParent_residual_rate`
(`Euler.Torus.Fourier.TruncatedParentResidual`), `TorusEuler.frequencySchedule_lowOrder_mean_budget`
and `TorusEuler.frequencySchedule_lowOrder_tail_budget` (`Euler.Torus.Schedule.InductionBudget`)
and `TorusEuler.child_flow_deformation_scale_le_frequency`
(`Euler.Torus.Hierarchy.ChildFlowDeformation`). The gradient of the leading wave uses
`TorusEuler.hasDerivAt_waveProfile_zero` (`Euler.Torus.Phase.WaveProfile`),
`TorusEuler.hasGradientAt_transportedPhase` and
`TorusEuler.localizedTransportedProfile_eventuallyEq` (folder `Flow`). The time of the crossing
comes from `TorusEuler.MovingWaveVector.PhysicalAmplification.GrowingCrossing.delay_bounds`
(`Euler.Torus.Amplification.PhysicalAmplificationCrossing`).
`frequencySchedule_child_T3` is a corollary of `frequencySchedule_child_pressure_budget`, and
`frequencySchedule_child_T4_center` of `induction_child_center_split`.

`Euler.Torus.Induction.TruncatedChildStage` applies the statements for (T2), (T3) and (7.4) to
the truncated velocity of a step, and `Euler.Torus.Induction.PhysicalWaveStageClosure` applies
`frequencySchedule_child_T4_center`. The gradient of the leading wave at the origin is used in
`Euler.Torus.Launch.FirstWaveHierarchyInput`, `Euler.Torus.Hierarchy.PrimaryPressureCenter` and
`Euler.Torus.Paper.GenericPhysicalPressure`. The two Hölder lemmas are used in this folder and in
the folders `Hierarchy`, `Launch`, `Limit`, `Paper` and `Terminal`.

## What stays open

The module proves no estimate for the fields of a step. Its hypotheses are the bounds of one
step: `C_step ≤ λ^{1/32}`, the size of the oscillation, of the mean part, of the Fourier tail
and of the residual, the Jacobians of the flow, the increment of the pressure Hessian, and the
gradient of the approximate solution at the origin. The folders `Hierarchy` and `Fourier` prove
these bounds, and `Euler.Torus.Induction.TruncatedChildStage` and
`Euler.Torus.Induction.PhysicalWaveStageClosure` supply them at the frequencies of the schedule.
The bounds `π ≤ ν_j ≤ 4π` and the bounds for the strength in (7.3), the rest of (T4), are not
proved here: see `Euler.Torus.Induction.CumulativeCouplings` for the first and
`Euler.Torus.Induction.PhysicalWaveStageClosure` for the second.
-/

@[expose] public section

open ContinuousLinearMap InnerProductSpace Set Filter
open scoped ContDiff InnerProductSpace NNReal Topology

namespace TorusEuler

open ChildFlow (DeformationOn)

noncomputable section

private theorem scheduledChildFrequency_lower {μ : ℝ} {b q : ℕ}
    (hμ : 1 ≤ μ) (hb : 1 ≤ b) {n : ℕ} (hn : n ≤ 320) :
    μ ^ n ≤ μ ^ frequencyExponent b q := by
  have hK : 320 ≤ frequencyExponent b q := by
    change 320 * 1 * 1 ≤ 320 * b * (q + 1)
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 320 hb) (Nat.succ_pos _)
  exact pow_le_pow_right₀ hμ (hn.trans hK)

private theorem scheduledChildFrequencies {μ : ℝ} {b q qNext : ℕ} (hμ : 2 ≤ μ) (hb : 1 ≤ b) :
    let freq := μ ^ frequencyExponent b q
    let next := freq ^ frequencyExponent b qNext
    2 * μ ≤ freq ∧ (2 : ℝ) ^ (12 : ℕ) ≤ freq ∧ freq ≤ next := by
  let freq := μ ^ frequencyExponent b q
  have hμ₁ : 1 ≤ μ := by linarith
  have hFreq : 2 * μ ≤ freq :=
    (show 2 * μ ≤ μ ^ (2 : ℕ) by nlinarith).trans
      (scheduledChildFrequency_lower hμ₁ hb (by decide))
  have hFreq₁ : 1 ≤ freq := by nlinarith
  exact ⟨hFreq,
    (pow_le_pow_left₀ zero_le_two hμ 12).trans
      (scheduledChildFrequency_lower hμ₁ hb (by decide)),
    (pow_one freq).symm.le.trans
      (scheduledChildFrequency_lower hFreq₁ hb (by decide))⟩

/-- The oscillatory size and the child deformation are valid at the
inductive frequency once the step constant has been absorbed. -/
theorem induction_child_oscillation_and_deformation_budget {freq Cstep : ℝ}
    (hfreq : 1 ≤ freq) (hCstep : Cstep ≤ freq ^ (1 / 32 : ℝ)) :
    Cstep * freq ^ (-5 / 4 : ℝ) ≤ freq⁻¹ ∧
      Cstep * freq ^ (1 / 4 : ℝ) ≤ freq := by
  have hf : 0 < freq := zero_lt_one.trans_le hfreq
  constructor
  · calc
      _ ≤ freq ^ (1 / 32 : ℝ) * freq ^ (-5 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right hCstep (by positivity)
      _ = freq ^ (-39 / 32 : ℝ) := by rw [← Real.rpow_add hf]; norm_num
      _ ≤ freq⁻¹ := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hfreq (by norm_num)
  · apply child_flow_deformation_scale_le_frequency hfreq
    calc
      _ ≤ freq ^ (1 / 32 : ℝ) * freq ^ (-1 / 12 : ℝ) :=
        mul_le_mul_of_nonneg_right hCstep (by positivity)
      _ = freq ^ (-5 / 96 : ℝ) := by rw [← Real.rpow_add hf]; norm_num
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hfreq (by norm_num)

/-- The cutoff perturbation fits the smallness hypothesis in Lemma 5.10. -/
theorem induction_child_flow_tail_budget {freq next : ℝ} (hfreq : 1 ≤ freq)
    (hnext : freq ≤ next) : next ^ (-5 : ℝ) ≤ freq ^ (-5 / 2 : ℝ) :=
  (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hfreq) hnext (by norm_num)).trans
    (Real.rpow_le_rpow_of_exponent_le hfreq (by norm_num))

/-- Both contributions to the nonoscillatory part of (7.4) fit in one
inverse power of the child frequency. -/
theorem induction_child_increment_budget {freq next : ℝ} (hfreq : 4 ≤ freq)
    (hnext : freq ≤ next) : freq ^ (-3 / 2 : ℝ) + next ^ (-4 : ℝ) ≤ freq⁻¹ := by
  have hf : 0 < freq := by linarith
  have hf₁ : 1 ≤ freq := by linarith
  have hroot : 2 ≤ freq ^ (1 / 2 : ℝ) := by
    have h := Real.rpow_le_rpow (show 0 ≤ (4 : ℝ) by norm_num) hfreq
      (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rw [← Real.sqrt_eq_rpow] at h
    norm_num at h
    exact h
  have hmean : 2 * freq ^ (-3 / 2 : ℝ) ≤ freq⁻¹ := calc
    _ ≤ freq ^ (1 / 2 : ℝ) * freq ^ (-3 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right hroot (by positivity)
    _ = _ := by rw [← Real.rpow_add hf, ← Real.rpow_neg_one]; norm_num
  have htail : next ^ (-4 : ℝ) ≤ freq ^ (-3 / 2 : ℝ) :=
    (Real.rpow_le_rpow_of_nonpos hf hnext (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le hf₁ (by norm_num))
  linarith only [hmean, htail]

/-- The cutoff gradient adds only a fifth inverse power of the next
frequency to the central error of (5.50). -/
theorem induction_child_center_error_budget {freq next : ℝ}
    (hfreq : (2 : ℝ) ^ (12 : ℕ) ≤ freq) (hnext : freq ≤ next) :
    freq ^ (-1 / 3 : ℝ) + next ^ (-5 : ℝ) ≤ freq ^ (-1 / 4 : ℝ) := by
  have hf : 0 < freq := by linarith [(by norm_num : (0 : ℝ) < 2 ^ (12 : ℕ))]
  have hf₁ : 1 ≤ freq := (by norm_num : (1 : ℝ) ≤ 2 ^ (12 : ℕ)).trans hfreq
  have hroot : 2 ≤ freq ^ (1 / 12 : ℝ) := by
    have h := Real.rpow_le_rpow (show 0 ≤ (2 : ℝ) ^ (12 : ℕ) by positivity) hfreq
      (show (0 : ℝ) ≤ 1 / 12 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (show 0 ≤ (2 : ℝ) by norm_num)] at h
    norm_num at h
    exact h
  have hpre : 2 * freq ^ (-1 / 3 : ℝ) ≤ freq ^ (-1 / 4 : ℝ) := calc
    _ ≤ freq ^ (1 / 12 : ℝ) * freq ^ (-1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right hroot (by positivity)
    _ = _ := by rw [← Real.rpow_add hf]; norm_num
  have htail : next ^ (-5 : ℝ) ≤ freq ^ (-1 / 3 : ℝ) :=
    (Real.rpow_le_rpow_of_nonpos hf hnext (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le hf₁ (by norm_num))
  linarith only [hpre, htail]

/-- The pressure upper bound from (5.57) fits the increment in (T3). Let `μ ≥ 2`, `b ≥ 1`,
`C ≥ 0`, `freq = μ ^ frequencyExponent b q` and `next = freq ^ frequencyExponent b qNext`. If
`Cstep ≤ freq ^ (1/32)` and `max 2 ((2 * C) ^ 2) ≤ next`, then
`Cstep * freq ^ (-1/4) + (C * next ^ (-7/2) + next ^ (-5)) ≤ μ⁻¹`. The left side is the bound of
(5.57) for the increment of the pressure Hessian in one step, and `μ⁻¹` is the term that (T3)
allows for it; `frequencySchedule_child_T3` uses the inequality in this way. In the proof
`freq ≥ μ ^ 10` makes the first term at most `μ ^ (-2)`, the other two are together at most
`next ^ (-3) ≤ μ ^ (-2)`, and `2 * μ ^ (-2) ≤ μ⁻¹`. -/
theorem frequencySchedule_child_pressure_budget
    {μ Cstep C : ℝ} {b q qNext : ℕ} (hμ : 2 ≤ μ) (hb : 1 ≤ b) (hC : 0 ≤ C)
    (hCstep : Cstep ≤ (μ ^ frequencyExponent b q) ^ (1 / 32 : ℝ))
    (hlarge : max 2 ((2 * C) ^ (2 : ℕ)) ≤ (μ ^ frequencyExponent b q) ^ frequencyExponent b qNext) :
    let freq := μ ^ frequencyExponent b q
    let next := freq ^ frequencyExponent b qNext
    Cstep * freq ^ (-1 / 4 : ℝ) + (C * next ^ (-7 / 2 : ℝ) + next ^ (-5 : ℝ)) ≤ μ⁻¹ := by
  let freq := μ ^ frequencyExponent b q
  let next := freq ^ frequencyExponent b qNext
  obtain ⟨hFreq, _, hnext⟩ := scheduledChildFrequencies (q := q) (qNext := qNext) hμ hb
  change 2 * μ ≤ freq at hFreq
  change freq ≤ next at hnext
  have hf : 0 < freq := by linarith
  have hμ₀ : 0 < μ := by linarith
  have hμ₁ : 1 ≤ μ := by linarith
  have hμFreq : μ ≤ next := (by linarith : μ ≤ freq).trans hnext
  have hFreqTen : μ ^ (10 : ℕ) ≤ freq :=
    scheduledChildFrequency_lower hμ₁ hb (by decide)
  have hleading : Cstep * freq ^ (-1 / 4 : ℝ) ≤ μ ^ (-2 : ℝ) := calc
    _ ≤ freq ^ (1 / 32 : ℝ) * freq ^ (-1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right hCstep (by positivity)
    _ = freq ^ (-7 / 32 : ℝ) := by rw [← Real.rpow_add hf]; norm_num
    _ ≤ (μ ^ (10 : ℕ)) ^ (-7 / 32 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hFreqTen (by norm_num)
    _ = μ ^ (-35 / 16 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hμ₀.le]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hμ₁ (by norm_num)
  have htail : C * next ^ (-7 / 2 : ℝ) + next ^ (-5 : ℝ) ≤ μ ^ (-2 : ℝ) :=
    (truncatedParent_residual_rate hC hlarge).trans
      ((Real.rpow_le_rpow_of_nonpos hμ₀ hμFreq (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le hμ₁ (by norm_num)))
  have htwo : 2 * μ ^ (-2 : ℝ) ≤ μ⁻¹ := by
    rw [Real.rpow_neg hμ₀.le, Real.rpow_two]
    have hdiv : 2 / (μ ^ (2 : ℕ)) ≤ 1 / μ :=
      (div_le_div_iff₀ (pow_pos hμ₀ 2) hμ₀).2 (by nlinarith)
    simpa only [div_eq_mul_inv, one_mul] using hdiv
  exact (add_le_add hleading htail).trans (by linarith only [htwo])

/-- A physical crossing occurs after the switching interval. The cutoff has
already reached one at the crossing itself and remains one afterward. -/
theorem MovingWaveVector.PhysicalAmplification.GrowingCrossing.waveSwitch_eq_one_after
    {I : Set ℝ} {t₀ : ℝ} {w : MovingWaveVector.PhysicalAmplification I t₀}
    {T scale Ustar next : ℝ} (d : w.GrowingCrossing T scale Ustar next)
    {t : ℝ} (ht : d.crossing ≤ t) : waveSwitch t₀ w.rate t = 1 := by
  apply waveSwitch_eq_one_of_activation w.rate_pos
  have h := d.delay_bounds.1
  linarith only [h, ht]

/-- The leading transported and periodized primary wave has the rank-one
gradient in (5.50). Let the label map `A t` have the derivative `Ax` at the origin and fix the
origin, let the amplitude `a t` be differentiable at the origin, and let `0 < h ≤ 1` and
`0 < 2 * ell < 1/2`. The leading wave is the field `chi t * g(y) * F_h(k · y) • a t y` at the label
`y = A t x`, with the envelope `g` of radius `ell` and the profile `F_h`, extended periodically
from the centered cell. Its derivative in `x` at the origin is `chi t • (a t 0 ⊗ Axᵀ k)`, and
`Axᵀ k` is the wave vector `κ` at the origin. This is the term `χ̃ a ⊗ κ` of (5.50) and of (T4);
the estimates for the first wave and for the pressure at the origin use it. The vanishing
profile at phase zero eliminates all derivatives of the coefficient, the slope of the profile
at phase zero is one, and near the origin the periodic extension changes nothing because the
envelope vanishes outside the ball of radius `2 * ell`. -/
theorem hasFDerivAt_inductionPrimaryWave_origin
    {A a : Velocity} {k : Vec3} {Ax : Vec3 →L[ℝ] Vec3} {chi : ℝ → ℝ}
    {h ell t : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1)
    (hell : 0 < ell) (hellLarge : 2 * ell < 1 / 2)
    (hA : HasFDerivAt (A t) Ax 0) (hA₀ : A t 0 = 0) (ha : DifferentiableAt ℝ (a t) 0) :
    let V₁ := fun s y q => (chi s * radialEnvelope ell y * waveProfile h q) • a s y
    HasFDerivAt (localizedTransportedProfile A k V₁ t)
      (chi t • rankOne ℝ (a t 0) (Ax.adjoint k)) 0 := by
  let V₁ := fun s y q => (chi s * radialEnvelope ell y * waveProfile h q) • a s y
  -- the wave is `F_h(phase) • B` with the transported phase and the coefficient `B`
  let phase : Vec3 → ℝ := fun x => ⟪k, A t x⟫_ℝ
  let B : Vec3 → Vec3 := fun x => (chi t * radialEnvelope ell (A t x)) • a t (A t x)
  -- the phase vanishes at the origin and has the gradient `Axᵀ k` there
  have hphase₀ : phase 0 = 0 := by simp [phase, hA₀]
  have hphase : HasFDerivAt phase (innerSL ℝ (Ax.adjoint k)) 0 :=
    (hasGradientAt_transportedPhase hA).hasFDerivAt
  -- the profile of the phase has the same gradient, because the slope of `F_h` at zero is one
  have hF : HasFDerivAt (waveProfile h ∘ phase) (innerSL ℝ (Ax.adjoint k)) 0 := by
    simpa only [one_smul] using
      (hasDerivAt_waveProfile_zero hh hh₁).comp_hasFDerivAt_of_eq 0 hphase hphase₀.symm
  -- the coefficient is differentiable at the origin, where it equals `chi t • a t 0`
  have haA : DifferentiableAt ℝ (a t) (A t 0) := by simpa only [hA₀] using ha
  have hB : DifferentiableAt ℝ B 0 := by
    have hchi : DifferentiableAt ℝ (fun _ : Vec3 => chi t) 0 := differentiableAt_const _
    exact (hchi.mul (((contDiff_radialEnvelope hell).differentiable (by simp) (A t 0)).comp 0
      hA.differentiableAt)).smul (haA.comp 0 hA.differentiableAt)
  have hB₀ : B 0 = chi t • a t 0 := by
    simp [B, hA₀, radialEnvelope_eq_one hell (show ‖(0 : Vec3)‖ ≤ ell by simpa using hell.le)]
  -- product rule: the term with the derivative of `B` has the factor `F_h(0) = 0`
  have hd := hF.smul hB.hasFDerivAt
  rw [Function.comp_apply, hphase₀, waveProfile_zero, zero_smul, zero_add, hB₀] at hd
  -- this is the derivative of the wave before the periodic extension
  have hTransport : HasFDerivAt (transportedProfile A k V₁ t)
      (chi t • rankOne ℝ (a t 0) (Ax.adjoint k)) 0 := by
    refine (hd.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    · ext v
      simp [rankOne_apply, smul_smul, mul_comm]
    · simp [transportedProfile, V₁, phase, B, smul_smul, mul_comm]
  -- near the origin the periodic extension is the wave itself: the labels stay inside the
  -- cell, and the envelope vanishes in a neighborhood of its faces, since `2 * ell < 1/2`
  apply hTransport.congr_of_eventuallyEq
  have hz : (0 : Vec3) ∈ interior centeredCell := by
    apply mem_interior_iff_mem_nhds.mpr
    apply mem_of_superset (Metric.ball_mem_nhds (0 : Vec3) (show 0 < 1 / 2 by norm_num))
    intro x hx i
    have hnorm : ‖x‖ < (1 : ℝ) / 2 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    exact abs_le.mp ((PiLp.norm_apply_le x i).trans hnorm.le)
  let delta := (1 / 2 : ℝ) - 2 * ell
  apply localizedTransportedProfile_eventuallyEq hA.continuousAt (hA₀.symm ▸ hz)
    (δ := delta) (by dsimp [delta]; linarith)
  intro y hy
  obtain ⟨i, hi⟩ := hy
  have hyr : 2 * ell ≤ ‖y‖ := by
    have h := hi.trans_le (PiLp.norm_apply_le y i)
    dsimp [delta] at h
    linarith
  simp [radialEnvelope_eq_zero hell hyr]

/-- Adding the cutoff correction to the center splitting of the
approximate child gives the central error in (T4). Let `child t = V t + tail t` with both
terms differentiable at the origin, let `2 ^ 12 ≤ freq ≤ next`, and let `t` lie in
`[start, finish]`. If on this interval the gradient of `V` at the origin is the gradient of the
parent plus `chi • (a ⊗ k)` plus an error `E`, with `‖E t‖ ≤ freq ^ (-1/3)`, and the gradient of
the tail at the origin is at most `next ^ (-5)`, then the gradient of the child at the origin
has the same splitting with the error `E t + ∇tail(t, 0)`, of size at most `freq ^ (-1/4)`. In
the proof of Theorem 7.1 the tail is the difference made by the frequency cutoff;
`frequencySchedule_child_T4_center` applies the statement at every time of the active interval.
The proof adds the two derivatives and uses `induction_child_center_error_budget`. -/
theorem induction_child_center_split
    {V parent child tail : Velocity} {chi : ℝ → ℝ} {a k : ℝ → Vec3}
    {E : ℝ → (Vec3 →L[ℝ] Vec3)} {t start finish freq next : ℝ}
    (ht : t ∈ Icc start finish) (hfreq : (2 : ℝ) ^ (12 : ℕ) ≤ freq) (hnext : freq ≤ next)
    (hchild : child t = V t + tail t)
    (hV : DifferentiableAt ℝ (V t) 0) (hTail : DifferentiableAt ℝ (tail t) 0)
    (hcentral : ∀ s ∈ Icc start finish, fderiv ℝ (V s) 0 =
      fderiv ℝ (parent s) 0 + chi s • rankOne ℝ (a s) (k s) + E s)
    (hpre : ‖E t‖ ≤ freq ^ (-1 / 3 : ℝ))
    (htail : ‖fderiv ℝ (tail t) 0‖ ≤ next ^ (-5 : ℝ)) :
    let Ec := E t + fderiv ℝ (tail t) 0
    fderiv ℝ (child t) 0 = fderiv ℝ (parent t) 0 +
      chi t • rankOne ℝ (a t) (k t) + Ec ∧ ‖Ec‖ ≤ freq ^ (-1 / 4 : ℝ) := by
  dsimp only
  constructor
  · rw [hchild, (hV.hasFDerivAt.add hTail.hasFDerivAt).fderiv, hcentral t ht, add_assoc]
  · exact (norm_add_le _ _).trans
      ((add_le_add hpre htail).trans (induction_child_center_error_budget hfreq hnext))

/-- The sum of two fields of class `C^{m,1/2}` on `ℝ³` is of class `C^{m,1/2}`, and its norm is
at most the sum of the two norms. The increment bound (7.4) adds the mean part and the Fourier
tail of a step with it, and the folders `Hierarchy` and `Terminal` use it for other sums. The
proof adds, for each order `j ≤ m`, the pointwise bounds and the Hölder quotients of the `j`-th
derivatives of the two fields. -/
theorem spatialHolderHalf_add_exact {f g : Vec3 → Vec3} {m : ℕ}
    (hf : SpatialHolderHalf m f) (hg : SpatialHolderHalf m g) :
    SpatialHolderHalf m (f + g) ∧
      spatialHolderHalfNorm m (f + g) ≤
        spatialHolderHalfNorm m f + spatialHolderHalfNorm m g := by
  have hjets (j : ℕ) (hj : j ≤ m) : iteratedFDeriv ℝ j (f + g) =
      iteratedFDeriv ℝ j f + iteratedFDeriv ℝ j g :=
    iteratedFDeriv_add (hf.1.of_le (by exact_mod_cast hj)) (hg.1.of_le (by exact_mod_cast hj))
  have hpoint (j : ℕ) (hj : j ≤ m) (x : Vec3) :
      ‖iteratedFDeriv ℝ j (f + g) x‖ ≤
        spatialSupNorm (iteratedFDeriv ℝ j f) + spatialSupNorm (iteratedFDeriv ℝ j g) := by
    rw [hjets j hj, Pi.add_apply]
    exact (norm_add_le _ _).trans (add_le_add
      (norm_le_spatialSupNorm (hf.2 j hj).1 x) (norm_le_spatialSupNorm (hg.2 j hj).1 x))
  have hquot (j : ℕ) (hj : j ≤ m) (p : Vec3 × Vec3) :
      spatialHolderHalfQuotient (iteratedFDeriv ℝ j (f + g)) p ≤
        spatialHolderHalfSeminorm (iteratedFDeriv ℝ j f) +
          spatialHolderHalfSeminorm (iteratedFDeriv ℝ j g) := by
    have hdiff : iteratedFDeriv ℝ j (f + g) (p.1 + p.2) - iteratedFDeriv ℝ j (f + g) p.1 =
        (iteratedFDeriv ℝ j f (p.1 + p.2) - iteratedFDeriv ℝ j f p.1) +
          (iteratedFDeriv ℝ j g (p.1 + p.2) - iteratedFDeriv ℝ j g p.1) := by
      rw [hjets j hj]
      simp only [Pi.add_apply]
      abel
    unfold spatialHolderHalfQuotient
    rw [hdiff]
    refine (div_le_div_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)).trans ?_
    rw [add_div]
    exact add_le_add (le_ciSup (hf.2 j hj).2 p) (le_ciSup (hg.2 j hj).2 p)
  refine ⟨⟨hf.1.add hg.1, fun j hj =>
    ⟨⟨_, forall_mem_range.mpr (hpoint j hj)⟩, ⟨_, forall_mem_range.mpr (hquot j hj)⟩⟩⟩, ?_⟩
  unfold spatialHolderHalfNorm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j hj
  have hj' : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hs := add_le_add (ciSup_le (hpoint j hj')) (ciSup_le (hquot j hj'))
  exact hs.trans_eq (by abel)

/-- The spatial half-Hölder norm controls each pointwise derivative
through its defining order: for `f` of class `C^{m,1/2}` on `ℝ³`, every `j ≤ m` and every point
`x`, the norm of the `j`-th derivative of `f` at `x` is at most the `C^{m,1/2}` norm of `f`. The
induction and the limit read bounds for a field and for its gradient at a point from Hölder
bounds with it. In the proof the term of order `j` in the sum that defines the norm bounds the
supremum of the `j`-th derivative, and all terms of the sum are nonnegative. -/
theorem norm_iteratedFDeriv_le_spatialHolderHalfNorm {m j : ℕ} {f : Vec3 → Vec3}
    (hf : SpatialHolderHalf m f) (hj : j ≤ m) (x : Vec3) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ spatialHolderHalfNorm m f := by
  have hsemi (i : ℕ) (hi : i ≤ m) : 0 ≤ spatialHolderHalfSeminorm (iteratedFDeriv ℝ i f) := by
    have h := le_ciSup (hf.2 i hi).2 ((0 : Vec3), (0 : Vec3))
    rw [show spatialHolderHalfQuotient (iteratedFDeriv ℝ i f) (0, 0) = 0 by
      simp [spatialHolderHalfQuotient]] at h
    exact h
  have hlevel : spatialSupNorm (iteratedFDeriv ℝ j f) + spatialHolderHalfSeminorm
      (iteratedFDeriv ℝ j f) ≤ spatialHolderHalfNorm m f := by
    unfold spatialHolderHalfNorm
    apply Finset.single_le_sum _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    intro i hi
    have hi' : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact add_nonneg ((norm_nonneg _).trans (norm_le_spatialSupNorm (hf.2 i hi').1 0))
      (hsemi i hi')
  exact (norm_le_spatialSupNorm (hf.2 j hj).1 x).trans
    ((le_add_of_nonneg_right (hsemi j hj)).trans hlevel)

/-- The two Eulerian remainder parts in (7.4), with the frozen scale
and derivative order at the current and following wave. Let `μ ≥ 2`, `b ≥ 1`, `m ≤ q ≤ qNext`,
`freq = μ ^ frequencyExponent b q` and `next = freq ^ frequencyExponent b qNext`. Let
`child = V + tail` and `V = parent + osc + mean`, where `mean` and `tail` are of class
`C^{m,1/2}` with norms at most `Cmean * (μ ^ 9) ^ (b * (m + 2)) * freq ^ (-5/2)`, `Cmean ≤ μ`,
and `freq ^ (5 * m) * next ^ (-5)`. Then `child - parent - osc` is of class `C^{m,1/2}` with
norm at most `freq⁻¹`. This is the second bound of (7.4), for the part of the increment that is
not the oscillation; the limit sums it over the steps. In the proof the schedule turns the two
hypotheses into `freq ^ (-3/2)` and `next ^ (-4)`, the difference is `mean + tail`, and
`induction_child_increment_budget` adds the two bounds. -/
theorem frequencySchedule_child_velocity_increment
    {μ Cmean : ℝ} {b q qNext m : ℕ} {child parent V osc mean tail : Vec3 → Vec3}
    (hμ : 2 ≤ μ) (hb : 1 ≤ b) (hm : m ≤ q) (hq : q ≤ qNext) (hCmean : Cmean ≤ μ)
    (hChild : child = V + tail) (hV : V = parent + osc + mean)
    (hMean : SpatialHolderHalf m mean) (hTail : SpatialHolderHalf m tail)
    (hMeanSize : spatialHolderHalfNorm m mean ≤ Cmean * (μ ^ 9) ^ (b * (m + 2)) *
      (μ ^ frequencyExponent b q) ^ (-5 / 2 : ℝ))
    (hTailSize : let freq := μ ^ frequencyExponent b q
      let next := freq ^ frequencyExponent b qNext
      spatialHolderHalfNorm m tail ≤ freq ^ (5 * m) * next ^ (-5 : ℝ)) :
    SpatialHolderHalf m (child - parent - osc) ∧
      spatialHolderHalfNorm m (child - parent - osc) ≤ (μ ^ frequencyExponent b q)⁻¹ := by
  let freq := μ ^ frequencyExponent b q
  let next := freq ^ frequencyExponent b qNext
  obtain ⟨hμfreq, _, hnext⟩ := scheduledChildFrequencies (q := q) (qNext := qNext) hμ hb
  change 2 * μ ≤ freq at hμfreq
  change freq ≤ next at hnext
  have hfreq : 4 ≤ freq := by linarith
  have hmean : spatialHolderHalfNorm m mean ≤ freq ^ (-3 / 2 : ℝ) := calc
    _ ≤ Cmean * (μ ^ 9) ^ (b * (m + 2)) * freq ^ (-5 / 2 : ℝ) := hMeanSize
    _ ≤ freq ^ (1 / 16 : ℝ) * freq ^ (-5 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right (frequencySchedule_lowOrder_mean_budget
        (q := q) (by linarith) hCmean hb hm) (by positivity)
    _ = freq ^ (-39 / 16 : ℝ) := by rw [← Real.rpow_add (by linarith : 0 < freq)]; norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have htail : spatialHolderHalfNorm m tail ≤ next ^ (-4 : ℝ) :=
    hTailSize.trans (frequencySchedule_lowOrder_tail_budget (qNext := qNext)
      (by linarith : 1 ≤ freq) hb hm hq)
  have hSplit : child - parent - osc = mean + tail := by
    rw [hChild, hV]
    abel
  rw [hSplit]
  obtain ⟨hsmooth, hsum⟩ := spatialHolderHalf_add_exact hMean hTail
  exact ⟨hsmooth, hsum.trans ((add_le_add hmean htail).trans
    (induction_child_increment_budget hfreq hnext))⟩

/-- A primary oscillation with the sharp amplitude bound and the small
nonoscillatory increment give the velocity part of (T2). -/
theorem induction_child_velocity_bound
    {μ freq : ℝ} {child parent osc : Vec3 → Vec3}
    (hμ : 2 ≤ μ) (hfreq : 2 * μ ≤ freq)
    (hParent : ∀ x, ‖parent x‖ ≤ μ) (hOsc : ∀ x, ‖osc x‖ ≤ freq⁻¹)
    (hRest : SpatialHolderHalf 0 (child - parent - osc))
    (hInc : spatialHolderHalfNorm 0 (child - parent - osc) ≤ freq⁻¹) (x : Vec3) :
    ‖child x‖ ≤ freq := by
  have hfreq₀ : 0 < freq := by linarith
  have hpt := (norm_iteratedFDeriv_le_spatialHolderHalfNorm hRest le_rfl x).trans hInc
  rw [norm_iteratedFDeriv_zero] at hpt
  have heq : child x = parent x + osc x + (child - parent - osc) x := by
    simp only [Pi.sub_apply]
    abel
  have hsmall : freq⁻¹ ≤ 1 := (inv_le_one₀ hfreq₀).mpr (by linarith)
  conv_lhs => rw [heq]
  calc
    _ ≤ ‖parent x‖ + ‖osc x‖ + ‖(child - parent - osc) x‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ μ + freq⁻¹ + freq⁻¹ := add_le_add (add_le_add (hParent x) (hOsc x)) hpt
    _ ≤ freq := by linarith

/-- The norms supplied by the physical step and by the truncation give all
three bounds in (T2) on the child's closed time interval. Let `μ ≥ 2`, `b ≥ 1`, `C ≥ 0`,
`freq = μ ^ frequencyExponent b q` and `next = freq ^ frequencyExponent b qNext`, with
`Cstep ≤ freq ^ (1/32)` and `max 2 ((2 * C) ^ 2) ≤ next`. Assume on `[0, T]`: the parent is at
most `μ`; the oscillation is at most `Cstep * freq ^ (-5/4)`; the rest of the increment,
`child - parent - osc`, has `C^{0,1/2}` norm at most `freq⁻¹`; the residual is at most
`C * next ^ (-7/2) + next ^ (-5)`; and `Y` is a flow of the child whose two Jacobians are at
most `Cstep * freq ^ (1/4)`. Then on `[0, T]` the child is at most `freq`, the two Jacobians are
at most `freq`, and the residual is at most `next ^ (-3)`. These are the bounds of (T2) for the
new velocity; the truncated stage of a step is built with them. The proof is the absorption of
the constants: `induction_child_velocity_bound`,
`induction_child_oscillation_and_deformation_budget` and `truncatedParent_residual_rate`. -/
theorem frequencySchedule_child_T2
    {μ Cstep C : ℝ} {b q qNext : ℕ} {T : ℝ}
    {parent child osc residual : Velocity} {Y : ℝ → Velocity}
    (hμ : 2 ≤ μ) (hb : 1 ≤ b) (hC : 0 ≤ C)
    (hCstep : Cstep ≤ (μ ^ frequencyExponent b q) ^ (1 / 32 : ℝ))
    (hlarge : max 2 ((2 * C) ^ (2 : ℕ)) ≤ (μ ^ frequencyExponent b q) ^ frequencyExponent b qNext)
    (hFlow : DeformationOn child Y T (Cstep * (μ ^ frequencyExponent b q) ^ (1 / 4 : ℝ)))
    (hParent : ∀ t ∈ Icc 0 T, ∀ x, ‖parent t x‖ ≤ μ)
    (hOsc : ∀ t ∈ Icc 0 T, ∀ x, ‖osc t x‖ ≤ Cstep * (μ ^ frequencyExponent b q) ^ (-5 / 4 : ℝ))
    (hInc : ∀ t ∈ Icc 0 T, SpatialHolderHalf 0 (child t - parent t - osc t) ∧
      spatialHolderHalfNorm 0 (child t - parent t - osc t) ≤ (μ ^ frequencyExponent b q)⁻¹)
    (hResidual : let next := (μ ^ frequencyExponent b q) ^ frequencyExponent b qNext
      ∀ t ∈ Icc 0 T, ∀ x, ‖residual t x‖ ≤ C * next ^ (-7 / 2 : ℝ) + next ^ (-5 : ℝ)) :
    let freq := μ ^ frequencyExponent b q
    let next := freq ^ frequencyExponent b qNext
    (∀ t ∈ Icc 0 T, ∀ x, ‖child t x‖ ≤ freq) ∧
      DeformationOn child Y T freq ∧
      (∀ t ∈ Icc 0 T, ∀ x, ‖residual t x‖ ≤ next ^ (-3 : ℝ)) := by
  let freq := μ ^ frequencyExponent b q
  obtain ⟨hμfreq, _, _⟩ := scheduledChildFrequencies (q := q) (qNext := qNext) hμ hb
  change 2 * μ ≤ freq at hμfreq
  obtain ⟨hOscBudget, hFlowBudget⟩ :=
    induction_child_oscillation_and_deformation_budget (by linarith : 1 ≤ freq) hCstep
  refine ⟨fun t ht x => induction_child_velocity_bound hμ hμfreq (hParent t ht)
    (fun y => (hOsc t ht y).trans hOscBudget) (hInc t ht).1 (hInc t ht).2 x, ?_, ?_⟩
  · refine ⟨hFlow.flow, hFlow.lattice, fun t ht => ?_⟩
    obtain ⟨hInv, hF, hG⟩ := hFlow.bounds t ht
    exact ⟨hInv, fun x => ⟨(hF x).1, (hF x).2.trans hFlowBudget⟩,
      fun x => ⟨(hG x).1, (hG x).2.trans hFlowBudget⟩⟩
  · intro t ht x
    exact (hResidual t ht x).trans (truncatedParent_residual_rate hC hlarge)

/-- The parent pressure budget on the larger slab passes to the next
stage after adding exactly the preceding frequency's inverse. Let `freq j ≥ 2` be the frequency
of the parent, `f = (freq j) ^ frequencyExponent b q` that of the child and
`next = f ^ frequencyExponent b qNext`, with `Cstep ≤ f ^ (1/32)`, `C ≥ 0` and
`max 2 ((2 * C) ^ 2) ≤ next`. Bounds for a Hessian are bounds for its quadratic form by a
multiple of `‖v‖ ^ 2`. If on `[0, Sparent]` the Hessian of the parent pressure is at most the
sum of `(freq i)⁻¹` over `i < j`, and on `[0, Schild]`, with `Schild ≤ Sparent`, the Hessian of
the child pressure exceeds that of the parent pressure by at most
`Cstep * f ^ (-1/4) + (C * next ^ (-7/2) + next ^ (-5))`, then on `[0, Schild]` the Hessian of the
child pressure is at most the sum of `(freq i)⁻¹` over `i < j + 1`. This is (T3) for the new
velocity, the bound that keeps the endpoint problem of the next step coercive. The proof bounds
the increment by `(freq j)⁻¹` with `frequencySchedule_child_pressure_budget`. -/
theorem frequencySchedule_child_T3
    {freq : ℕ → ℝ} {Cstep C Sparent Schild : ℝ} {b q qNext j : ℕ}
    {pParent pChild : Pressure}
    (hμ : 2 ≤ freq j) (hb : 1 ≤ b) (hC : 0 ≤ C) (hS : Schild ≤ Sparent)
    (hCstep : Cstep ≤ ((freq j) ^ frequencyExponent b q) ^ (1 / 32 : ℝ))
    (hlarge : max 2 ((2 * C) ^ (2 : ℕ)) ≤ ((freq j) ^ frequencyExponent b q) ^ frequencyExponent b qNext)
    (hParent : ∀ t ∈ Icc 0 Sparent, ∀ x v : Vec3,
      ⟪v, fderiv ℝ (gradient (pParent t)) x v⟫_ℝ ≤
        (∑ i ∈ Finset.range j, (freq i)⁻¹) * ‖v‖ ^ 2)
    (hIncrement : let f := (freq j) ^ frequencyExponent b q
      let next := f ^ frequencyExponent b qNext
      ∀ t ∈ Icc 0 Schild, ∀ x v : Vec3,
        ⟪v, fderiv ℝ (gradient (pChild t)) x v⟫_ℝ ≤
          ⟪v, fderiv ℝ (gradient (pParent t)) x v⟫_ℝ +
            (Cstep * f ^ (-1 / 4 : ℝ) + (C * next ^ (-7 / 2 : ℝ) + next ^ (-5 : ℝ))) * ‖v‖ ^ 2) :
    ∀ t ∈ Icc 0 Schild, ∀ x v : Vec3,
      ⟪v, fderiv ℝ (gradient (pChild t)) x v⟫_ℝ ≤
        (∑ i ∈ Finset.range (j + 1), (freq i)⁻¹) * ‖v‖ ^ 2 := by
  intro t ht x v
  have hprev := hParent t ⟨ht.1, ht.2.trans hS⟩ x v
  have hB := frequencySchedule_child_pressure_budget (C := C) (qNext := qNext) hμ hb hC hCstep hlarge
  refine (hIncrement t ht x v).trans ?_
  calc
    _ ≤ (∑ i ∈ Finset.range j, (freq i)⁻¹) * ‖v‖ ^ 2 + (freq j)⁻¹ * ‖v‖ ^ 2 :=
      add_le_add hprev (mul_le_mul_of_nonneg_right hB (sq_nonneg ‖v‖))
    _ = _ := by rw [Finset.sum_range_succ, add_mul]

/-- The full-depth Fourier-tail estimate yields precisely the weaker
low-order tail input needed in (7.4), including orders zero and one. -/
theorem induction_child_cutoffTail_budget {freq next μ K size tail : ℝ} {m P : ℕ}
    (hfreq : 1 ≤ freq) (hμ : 0 ≤ μ) (hsize : 0 ≤ size) (hK : K ≤ μ)
    (hTail : tail ≤ K * (freq ^ (5 : ℕ)) ^ ((m : ℤ) - P) * size)
    (hEpsilon : μ * ((freq ^ (5 : ℕ)) ^ ((2 : ℤ) - P) * (1 + size) ^ (2 : ℕ)) ≤
      next ^ (-5 : ℝ)) :
    tail ≤ freq ^ (5 * m) * next ^ (-5 : ℝ) := by
  let cutoff := freq ^ (5 : ℕ)
  have hcutoff : 1 ≤ cutoff := one_le_pow₀ hfreq
  have hcutoff₀ : 0 < cutoff := zero_lt_one.trans_le hcutoff
  have hpow : cutoff ^ ((m : ℤ) - P) ≤ cutoff ^ m * cutoff ^ ((2 : ℤ) - P) := by
    rw [← zpow_natCast, ← zpow_add₀ hcutoff₀.ne']
    exact zpow_le_zpow_right₀ hcutoff (by omega)
  have hsize' : size ≤ (1 + size) ^ (2 : ℕ) := by nlinarith
  calc
    _ ≤ K * cutoff ^ ((m : ℤ) - P) * size := hTail
    _ ≤ μ * cutoff ^ ((m : ℤ) - P) * size := by gcongr
    _ ≤ μ * (cutoff ^ m * cutoff ^ ((2 : ℤ) - P)) * (1 + size) ^ (2 : ℕ) := by gcongr
    _ = cutoff ^ m * (μ * (cutoff ^ ((2 : ℤ) - P) * (1 + size) ^ (2 : ℕ))) := by ring
    _ ≤ cutoff ^ m * next ^ (-5 : ℝ) := mul_le_mul_of_nonneg_left hEpsilon (by positivity)
    _ = _ := by rw [← pow_mul]

/-- The central error of the approximate child is the derivative of the
remaining oscillatory profiles and the mean field. Let `V = parent + primary + oscRemainder +
mean` with all four fields differentiable at the origin, where the leading wave `primary` has
the derivative `chi • (A ⊗ K)` there. If `freq ≥ 1`, `Cstep ≤ freq ^ (1/32)` and the gradients of
`oscRemainder` and of `mean` at the origin have norms that add up to at most
`Cstep * freq ^ (-5/12)`, then the gradient of `V` at the origin is the gradient of the parent
plus `chi • (A ⊗ K)` plus an error `E` with `‖E‖ ≤ freq ^ (-1/3)`. This is (5.50) of Lemma 5.9,
from which the splitting of the gradient in (T4) starts; the first wave uses it. The proof is
the sum rule and `Cstep ≤ freq ^ (1/12)`. -/
theorem induction_approximate_child_center_split
    {parent primary oscRemainder mean V : Vec3 → Vec3} {A K : Vec3}
    {freq Cstep chi : ℝ}
    (hfreq : 1 ≤ freq) (hCstep : Cstep ≤ freq ^ (1 / 32 : ℝ))
    (hV : V = parent + primary + oscRemainder + mean)
    (hParent : DifferentiableAt ℝ parent 0)
    (hPrimary : HasFDerivAt primary (chi • rankOne ℝ A K) 0)
    (hOsc : DifferentiableAt ℝ oscRemainder 0) (hMean : DifferentiableAt ℝ mean 0)
    (hBound : ‖fderiv ℝ oscRemainder 0‖ + ‖fderiv ℝ mean 0‖ ≤
      Cstep * freq ^ (-5 / 12 : ℝ)) :
    let E := fderiv ℝ oscRemainder 0 + fderiv ℝ mean 0
    fderiv ℝ V 0 = fderiv ℝ parent 0 + chi • rankOne ℝ A K + E ∧
      ‖E‖ ≤ freq ^ (-1 / 3 : ℝ) := by
  dsimp only
  constructor
  · rw [hV, (((hParent.hasFDerivAt.add hPrimary).add hOsc.hasFDerivAt).add
      hMean.hasFDerivAt).fderiv, add_assoc]
  · calc
      _ ≤ ‖fderiv ℝ oscRemainder 0‖ + ‖fderiv ℝ mean 0‖ := norm_add_le _ _
      _ ≤ Cstep * freq ^ (-5 / 12 : ℝ) := hBound
      _ ≤ freq ^ (1 / 12 : ℝ) * freq ^ (-5 / 12 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact hCstep.trans (Real.rpow_le_rpow_of_exponent_le hfreq (by norm_num))
      _ = _ := by rw [← Real.rpow_add (zero_lt_one.trans_le hfreq)]; norm_num

/-- The central statement in (T4) on both active slabs and at the
physical crossing, with the cutoff gradient controlled by the actual tail norm. Let `d` be a
growing crossing of an amplification record `w` on the active interval `[t₀, w.clock T]`, for a
wave of frequency `freq = μ ^ frequencyExponent b q`, `μ ≥ 2`, `b ≥ 1`, and let
`next = freq ^ frequencyExponent b qNext`. Assume on the active interval: `child t = V t + tail t`;
the gradient of `V` at the origin is the gradient of the parent plus the switch times
`amplitude ⊗ waveVector` of `d` plus an error `E t` with `‖E t‖ ≤ freq ^ (-1/3)`; and the tail
has `C^{2,1/2}` norm at most `next ^ (-5)`. Then: on the active interval the gradient of the
child at the origin has the same splitting with the error `E t + ∇tail(t, 0)`, of size at most
`freq ^ (-1/4)`; from the crossing time to the end of the interval the switch equals one, so the
full rank-one term is present; the crossing is not before `t₀` and, by the hypothesis `hhalf`,
at most `half` after it; and at the crossing the ratio of the two couplings of `d` equals
`ratio`. This is the part of (T4) that the next wave needs; the closure of a later step uses
it. The proof applies `induction_child_center_split` at each time, bounds the gradient of the
tail by its Hölder norm, and uses that the crossing comes after the switching interval. -/
theorem frequencySchedule_child_T4_center
    {I : Set ℝ} {t₀ μ T Ustar ratio half : ℝ}
    {w : MovingWaveVector.PhysicalAmplification I t₀} {b q qNext : ℕ}
    {parent V child tail : Velocity} {E : ℝ → Vec3 →L[ℝ] Vec3}
    (d : w.GrowingCrossing T (μ ^ frequencyExponent b q) Ustar ratio)
    (hμ : 2 ≤ μ) (hb : 1 ≤ b) (hhalf : d.crossing - t₀ ≤ half)
    (hChild : ∀ t ∈ w.activeSlab T, child t = V t + tail t)
    (hV : ∀ t ∈ w.activeSlab T, DifferentiableAt ℝ (V t) 0)
    (hTail : let next := (μ ^ frequencyExponent b q) ^ frequencyExponent b qNext
      ∀ t ∈ w.activeSlab T, SpatialHolderHalf 2 (tail t) ∧
        spatialHolderHalfNorm 2 (tail t) ≤ next ^ (-5 : ℝ))
    (hPre : ∀ t ∈ w.activeSlab T,
      fderiv ℝ (V t) 0 = fderiv ℝ (parent t) 0 +
        waveSwitch t₀ w.rate t • rankOne ℝ (d.amplitude t) (d.waveVector t) + E t ∧
      ‖E t‖ ≤ (μ ^ frequencyExponent b q) ^ (-1 / 3 : ℝ)) :
    let freq := μ ^ frequencyExponent b q
    let centerError := fun t => E t + fderiv ℝ (tail t) 0
    (∀ t ∈ w.activeSlab T,
      fderiv ℝ (child t) 0 = fderiv ℝ (parent t) 0 +
        waveSwitch t₀ w.rate t • rankOne ℝ (d.amplitude t) (d.waveVector t) + centerError t ∧
      ‖centerError t‖ ≤ freq ^ (-1 / 4 : ℝ)) ∧
    (∀ t ∈ Icc d.crossing (w.clock T), waveSwitch t₀ w.rate t = 1 ∧
      fderiv ℝ (child t) 0 = fderiv ℝ (parent t) 0 +
        rankOne ℝ (d.amplitude t) (d.waveVector t) + centerError t) ∧
    0 ≤ d.crossing - t₀ ∧ d.crossing - t₀ ≤ half ∧
    w.physicalEta d.waveVector d.amplitude d.crossing /
      w.physicalNu d.waveVector d.amplitude d.crossing = ratio := by
  let freq := μ ^ frequencyExponent b q
  let centerError := fun t => E t + fderiv ℝ (tail t) 0
  obtain ⟨_, hfreq, hnext⟩ := scheduledChildFrequencies (q := q) (qNext := qNext) hμ hb
  have hstage (t : ℝ) (ht : t ∈ w.activeSlab T) :
      fderiv ℝ (child t) 0 = fderiv ℝ (parent t) 0 +
        waveSwitch t₀ w.rate t • rankOne ℝ (d.amplitude t) (d.waveVector t) + centerError t ∧
      ‖centerError t‖ ≤ freq ^ (-1 / 4 : ℝ) := by
    obtain ⟨hTailReg, hTailSize⟩ := hTail t ht
    have hTailDiff : DifferentiableAt ℝ (tail t) 0 :=
      (hTailReg.1.differentiable (by norm_num)) 0
    have hTailJet := norm_iteratedFDeriv_le_spatialHolderHalfNorm hTailReg (by decide : 1 ≤ 2) 0
    rw [norm_iteratedFDeriv_one] at hTailJet
    exact induction_child_center_split ht hfreq hnext (hChild t ht) (hV t ht) hTailDiff
      (fun s hs => (hPre s hs).1) (hPre t ht).2 (hTailJet.trans hTailSize)
  have hcross : t₀ ≤ d.crossing := d.crossing_in_slab.1
  refine ⟨hstage, ?_, sub_nonneg.mpr hcross, hhalf, d.crossing_ratio⟩
  intro t ht
  have hone := d.waveSwitch_eq_one_after ht.1
  refine ⟨hone, ?_⟩
  simpa only [hone, one_smul] using (hstage t ⟨hcross.trans ht.1, ht.2⟩).1

end

end TorusEuler
