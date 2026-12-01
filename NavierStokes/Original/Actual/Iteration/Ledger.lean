/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Iteration.Cycle.ExponentLedger
import NavierStokes.Original.Actual.Stage.Bounds

/-!
# The exponent ledger of the correction cycles

After `J` correction cycles the state has accuracy `sigma J = 1/5 + J/10`, the sequence σⱼ of
(9.8). The increment built in cycle `j - 1` has index `j` and is estimated from the input
accuracy `inputSigma j = sigma (j - 1)`. All physical estimates share the gain
`gain h j = h j / 10`, the gain gⱼ = hj/10 that Lemma 9.8 feeds into the summation (5.30). The
native exponents of the wave potential, the wave pressure and the mean updates exceed
`gain h j / h` by the fixed margins `3/5 - κ`, `11/10 - κ` and `11/10 - 2κ`, so a single gain
works at every stage. The residual after `J` cycles has wave exponent `J/10 + 7/10`.

## Main definitions

* `sigma`, `inputSigma`: the accuracy after `J` cycles and the input accuracy of cycle `j`.
* `gain`: the common gain of the physical estimates.
* `waveNative`, `wavePressureNative`, `meanNative`: the native exponents of the updates.

## Main results

* `gain_le_wave`, `gain_le_wavePressure`, `gain_le_mean`: the gain is below each native
  exponent.
* `gain_le_residualWave`: the gain is below the residual wave exponent.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Definition 9.4: `σj = 1/5 + j/10` in (9.8); the proof of Proposition 9.9, Step 1: Lemma 9.8
  supplies (5.30) with `gj = hj/10`.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes.SelectedIterationLedger

/-- Accuracy σ_J = 1/5 + J/10 of the state after `J` correction cycles, as in (9.8). -/
noncomputable def sigma (J : ℕ) : ℝ := ExponentLedger.stageParameter J

/-- Accuracy `sigma (j - 1)` of the input from which increment `j ≥ 1` is built.
Truncated subtraction makes `inputSigma 0 = sigma 0`; the stage estimates only
use `j ≥ 1`. -/
noncomputable def inputSigma (j : ℕ) : ℝ := sigma (j - 1)

/-- The common physical gain `h j / 10` of increment `j`, shared by every increment type
and by the finite residuals. -/
noncomputable def gain (h : ℝ) (j : ℕ) : ℝ := h * (j : ℝ) / 10

/-- The first accuracy is `1/5`. -/
@[simp] theorem sigma_zero : sigma 0 = 1 / 5 := ExponentLedger.stage_parameter_zero

/-- Closed form of the accuracy sequence. -/
private theorem sigma_formula (J : ℕ) : sigma J = 1 / 5 + (J : ℝ) / 10 := rfl

/-- Each cycle raises the accuracy by `1/10`. -/
theorem sigma_succ (J : ℕ) : sigma (J + 1) = sigma J + 1 / 10 :=
  ExponentLedger.stage_parameter_succ J

/-- Every accuracy is at least the starting value `1/5`. -/
theorem sigma_admissible (J : ℕ) : 1 / 5 ≤ sigma J :=
  ExponentLedger.stage_parameter_admissible J

/-- The input accuracy of stage `j + 1` is the accuracy of stage `j`. -/
@[simp] theorem inputSigma_succ (j : ℕ) : inputSigma (j + 1) = sigma j := by rfl

/-- Closed form `(j + 1)/10` of the input accuracy for `j ≥ 1`. -/
private theorem inputSigma_formula {j : ℕ} (hj : 1 ≤ j) :
    inputSigma j = 1 / 10 + (j : ℝ) / 10 := by
  simp only [inputSigma, sigma_formula, Nat.cast_sub hj, Nat.cast_one]
  ring

/-- The gain is nonnegative for `h ≥ 0`. -/
theorem gain_nonneg {h : ℝ} (hh : 0 ≤ h) (j : ℕ) : 0 ≤ gain h j := by
  unfold gain
  positivity

/-- The gain of a positive increment is positive for `h > 0`. -/
theorem gain_pos {h : ℝ} (hh : 0 < h) {j : ℕ} (hj : 1 ≤ j) : 0 < gain h j := by cas

/-- The gain is monotone in the stage index for `h ≥ 0`. -/
theorem gain_monotone {h : ℝ} (hh : 0 ≤ h) : Monotone (gain h) := by
  intro j k hjk
  have hk : (j : ℝ) ≤ k := by exact_mod_cast hjk
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk hh) (by norm_num)

/-- The gain tends to `+∞` when `h > 0`. -/
theorem gain_tendsto_atTop {h : ℝ} (hh : 0 < h) : Tendsto (gain h) atTop atTop :=
  (tendsto_natCast_atTop_atTop.const_mul_atTop hh).atTop_div_const (by norm_num)

/-! ## The native increment exponents and their physical comparison -/

/-- Native exponent `1/2 + inputSigma j - κ` of the wave potential increment `j`,
with the loss κ of one cycle. The local inverse frequency would give another half
power, which the ledger does not use. -/
noncomputable def waveNative (κ : ℝ) (j : ℕ) : ℝ :=
  ExponentLedger.waveExponent (inputSigma j) - κ

/-- Native exponent of the wave pressure increment, half a power above the potential. -/
noncomputable def wavePressureNative (κ : ℝ) (j : ℕ) : ℝ := waveNative κ j + 1 / 2

/-- Native exponent `1 + inputSigma j - 2κ` of the mean updates (stream, direct
angular and pressure). -/
noncomputable def meanNative (κ : ℝ) (j : ℕ) : ℝ :=
  ExponentLedger.meanUpdateExponent (inputSigma j) κ

/-- Closed form of the wave potential exponent for `j ≥ 1`. -/
private theorem waveNative_formula (κ : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    waveNative κ j = (j : ℝ) / 10 + (3 / 5 - κ) := by
  rw [waveNative, ExponentLedger.waveExponent, inputSigma_formula hj]
  ring

/-- The gain is dominated by the wave potential exponent when `κ ≤ 3/5`. -/
theorem gain_le_wave {h κ : ℝ} (hh : 0 ≤ h) (hκ : κ ≤ 3 / 5) {j : ℕ} (hj : 1 ≤ j) :
    gain h j ≤ h * waveNative κ j := by
  rw [waveNative_formula κ hj, gain]
  nlinarith

/-- The gain is dominated by the wave pressure exponent when `κ ≤ 11/10`. -/
theorem gain_le_wavePressure {h κ : ℝ} (hh : 0 ≤ h) (hκ : κ ≤ 11 / 10) {j : ℕ} (hj : 1 ≤ j) :
    gain h j ≤ h * wavePressureNative κ j := by
  rw [wavePressureNative, waveNative_formula κ hj, gain]
  nlinarith

/-- The gain is dominated by the mean update exponent when `κ ≤ 11/20`. -/
theorem gain_le_mean {h κ : ℝ} (hh : 0 ≤ h) (hκ : κ ≤ 11 / 20) {j : ℕ} (hj : 1 ≤ j) :
    gain h j ≤ h * meanNative κ j := by
  rw [meanNative, ExponentLedger.meanUpdateExponent, ExponentLedger.meanExponent,
    inputSigma_formula hj, gain]
  nlinarith

/-! ## Residual indexing after a finite number of cycles -/

/-- Wave exponent `1/2 + sigma J` of the residual after `J` cycles. -/
noncomputable def residualWave (J : ℕ) : ℝ := ExponentLedger.waveExponent (sigma J)

/-- The gain never exceeds the residual wave exponent times `h`; the margin is `7h/10`. -/
theorem gain_le_residualWave {h : ℝ} (hh : 0 ≤ h) (J : ℕ) :
    gain h J ≤ h * residualWave J := by
  rw [residualWave, ExponentLedger.waveExponent, sigma_formula, gain]
  nlinarith

end NavierStokes.SelectedIterationLedger
