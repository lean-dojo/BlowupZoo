/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Construction.Scales.BaseScales
public import Euler.Construction.Scales.Source.Sequence
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# The base horizon and the coercivity guard

The base horizon is `Sbase = 2 W_J = 6 J² x₀^(2 - D₀/2)` from (5.7), which with `D₀ = 1000` is
`6 J² X^(-498)`, and the core radius is `r = X^(-1000)`. Both tend to zero as the base scale `X`
grows. So does the left side of the coercivity guard (5.17), which is `K S²/2 + Be S + C r³ S`.
The boundary factor `C` grows at most like `X^1000`, and `r³ = X^(-3000)` beats it. Choosing `X`
last, as in §5.5, therefore gives the local existence horizon bound and the coercivity guard with
margin `1/2` at once (`eventually_base_guards`). SymLean's `cas` does the power algebra that
relates the horizon to the first time width.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 15.2 to 15.5.
-/

public section

noncomputable section

namespace Euler.PacketBaseGuardScales

open Filter Real Euler.PacketBaseScales Euler.PacketSourceScaleSequence
  Euler.PacketSourceScaleChoice
open scoped Topology

/-- The base horizon `Sbase = 6 J² X^(-498)` of (5.7), with `D₀ = 1000`. -/
@[expose] def baseHorizon (J : ℕ) (X : ℝ) : ℝ := 6*(J : ℝ)^2*X^(-498 : ℝ)

/-- The core radius `X^(-1000)`. -/
@[expose] def baseRadius (X : ℝ) : ℝ := X^(-1000 : ℝ)

/-- The left side of the coercivity guard (5.17) at `S = Sbase`, with the
boundary factor bounded by `C_M X^1000 + 2`. -/
@[expose] def baseGuardCost (J : ℕ) (K Be CM Cboundary X : ℝ) : ℝ :=
  K*(baseHorizon J X^2/2)+Be*baseHorizon J X+
    Cboundary*(CM*X^1000+2)*baseRadius X^3*baseHorizon J X

/-- The base horizon is positive. -/
theorem baseHorizon_pos (J : ℕ) (hJ : 1 ≤ J) {X : ℝ} (hX : 0 < X) :
    0 < baseHorizon J X := by cas

/-- The core radius is positive. -/
theorem baseRadius_pos {X : ℝ} (hX : 0 < X) : 0 < baseRadius X := rpow_pos_of_pos hX _

/-- The base horizon is twice the first time width `W_J` of (5.7). -/
theorem baseHorizon_eq_timeWidth (J : ℕ) {X : ℝ} (hX : 0 < X) :
    baseHorizon J X=2*timeWidth J X 0 := by
  have hp : X^(1000 : ℕ)=(X^(500 : ℕ))^2 := by rw [← pow_mul]
  have hs : Real.sqrt (X^(1000 : ℕ))=X^(500 : ℕ) := by cas
  unfold baseHorizon timeWidth
  simp only [scaleSequence_succ, scaleSequence_zero, Nat.add_zero, previousShear, hs]
  cas using hX

/-- The base horizon tends to zero as `X` grows. -/
private theorem baseHorizon_tendsto_zero (J : ℕ) : Tendsto (baseHorizon J) atTop (𝓝 0) := by
  have h := horizon_tendsto_zero (J : ℝ)
  norm_num only [show (2-1000/2 : ℝ)= -498 by norm_num] at h
  exact h

/-- The core radius tends to zero as `X` grows. -/
private theorem baseRadius_tendsto_zero : Tendsto baseRadius atTop (𝓝 0) := by
  exact tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1000)

/-- The coercivity guard cost tends to zero as `X` grows. -/
private theorem baseGuardCost_tendsto_zero (J : ℕ) (K Be CM Cboundary : ℝ) :
    Tendsto (baseGuardCost J K Be CM Cboundary) atTop (𝓝 0) := by
  have hS := baseHorizon_tendsto_zero J
  have hr := baseRadius_tendsto_zero
  have hcore := core_volume_cost_tendsto_zero (J : ℝ)
  have hsmall := (hr.pow 3).mul hS
  have h := ((((hS.pow 2).div_const 2).const_mul K).add (hS.const_mul Be)).add
    ((hcore.const_mul (Cboundary*CM)).add (hsmall.const_mul (2*Cboundary)))
  norm_num only [zero_pow (by decide : 2 ≠ 0), zero_div, mul_zero, add_zero,
    zero_pow (by decide : 3 ≠ 0), zero_mul] at h
  convert! h using 1
  funext X
  unfold baseGuardCost baseRadius baseHorizon
  ring

/-- For every large base scale, the horizon is at most `T₀`, the core radius
at most `1/4`, and the coercivity guard (5.17) holds with margin `1/2`. -/
theorem eventually_base_guards (J : ℕ) (hJ : 1 ≤ J)
    (K Be CM Cboundary T₀ : ℝ) (hT₀ : 0 < T₀) :
    ∀ᶠ X : ℝ in atTop,
      1 < X ∧ 0 < baseHorizon J X ∧ baseHorizon J X ≤ T₀ ∧
      0 < baseRadius X ∧ baseRadius X ≤ 1/4 ∧
      baseGuardCost J K Be CM Cboundary X ≤ 1/2 := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (baseHorizon_tendsto_zero J).eventually_le_const hT₀,
    baseRadius_tendsto_zero.eventually_le_const (by norm_num : (0 : ℝ) < 1/4),
    (baseGuardCost_tendsto_zero J K Be CM Cboundary).eventually_le_const
      (by norm_num : (0 : ℝ) < 1/2)] with X hX htime hr hguard
  have hXp : 0 < X := zero_lt_one.trans hX
  exact ⟨hX, baseHorizon_pos J hJ hXp, htime, baseRadius_pos hXp, hr, hguard⟩

end Euler.PacketBaseGuardScales
