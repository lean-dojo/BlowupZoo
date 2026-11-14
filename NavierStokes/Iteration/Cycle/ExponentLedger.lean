/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Arithmetic of the residual-order ledger

Definition 9.4 and Proposition 9.6 (Section 9.3) track the residual orders `B_j = 1/2 + σ_j` and
`C_j = 1 + σ_j` with `σ_j = 1/5 + j/10`, and Section 9 fixes `κs = 10⁻⁵`. These exponents, the
intermediate exponent `C - 2κ` and the stage parameters are defined, with `σ_0 = 1/5`, an increase
of `1/10` per stage, and `σ_j ≥ 1/5`.

## Main definitions

* `waveExponent`, `meanExponent`, `meanUpdateExponent`: the exponents `B`, `C` and `C - 2κ`.
* `stageParameter`: the stage parameter `σ_n`.

## Main results

* `stage_parameter_zero`, `stage_parameter_succ`, `stage_parameter_admissible`: the stage
  parameters start at `1/5`, grow by `1/10` and stay at least `1/5`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Definition 9.4: the orders (9.8); the proof of Proposition 9.6: `H = C∗ − 2κs` in (9.14); the
  opening of Section 9: `κs = 10⁻⁵`.
-/

public section

namespace NavierStokes.ExponentLedger

noncomputable section

/-- The good-wave residual exponent `B = 1/2 + σ`. -/
def waveExponent (σ : ℝ) : ℝ := 1 / 2 + σ

/-- The mean and defect target exponent `C = 1 + σ`. -/
def meanExponent (σ : ℝ) : ℝ := 1 + σ

/-- The intermediate exponent `H₁ = C - 2κ`. -/
def meanUpdateExponent (σ κ : ℝ) : ℝ := meanExponent σ - 2 * κ

/-! ## The stage parameters -/

/-- The stage parameter `σ_n = 1/5 + n/10`. -/
def stageParameter (n : ℕ) : ℝ := 1 / 5 + (n : ℝ) / 10

/-- The initial stage parameter is `σ_0 = 1/5`. -/
theorem stage_parameter_zero : stageParameter 0 = 1 / 5 := by cas

/-- Each stage raises the parameter by `1/10`. -/
theorem stage_parameter_succ (n : ℕ) :
    stageParameter (n + 1) = stageParameter n + 1 / 10 := by cas

/-- Every stage parameter is at least `1/5`. -/
theorem stage_parameter_admissible (n : ℕ) :
    1 / 5 ≤ stageParameter n := by
  unfold stageParameter
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

end

end NavierStokes.ExponentLedger
