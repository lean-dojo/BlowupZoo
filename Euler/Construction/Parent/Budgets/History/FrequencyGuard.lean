/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Construction.Scales.Uniform.FrequencyScales

public import Euler.Construction.Scales.NestedHorizons
import Euler.Construction.Scales.Source.Parameters

/-!
# History times and the previous frequency

The history cost of a stage involves the reciprocal of its activation time. The reciprocal
`12 / baseHorizon` of the base activation time is bounded by the previous frequency of the source
scale sequence, which is the history-time requirement `t₀⁻¹ ≤ K_h^c` of §5.4 (iv) as it is checked
in §5.5 of the paper. The frequency sequence is monotone and starts above `X^D`, so every previous
frequency is at least `X^D` and at least one. For `D ≥ 1001`, `12 / baseHorizon` is below `X^D`,
hence below every previous frequency and its 80th power.

## Main results

* `initial_frequency_le_previous`, `previousFrequency_one_le`: every previous frequency is at least
  `X^D` and at least one.
* `base_inverse_le_previous_frequency`, `base_inverse_le_previous_frequency_pow80`:
  `12 / baseHorizon` is below every previous frequency and its 80th power.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 5.4 and 5.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 15.2 to 15.5 and 17.1.
-/

public section

noncomputable section

namespace Euler.ParentHistoryFrequency

open Real Euler.PacketSourceScaleSequence Euler.PacketSourceParameterScales
  Euler.PacketBaseGuardScales

/-- The first frequency is at least `X^D`. -/
private theorem initial_frequency_le_first (J D : ℕ) (hJ : 3 ≤ J) (X : ℝ) (hX : 0 ≤ X)
    (hbase : X ^ D ≤ exp (X / ((J - 1 : ℕ) : ℝ) ^ 4)) :
    X^D ≤ frequency J X 0 := by
  let j : ℝ := (J-1 : ℕ)
  have hj2 : (2 : ℝ) ≤ j := by
    dsimp [j]
    exact_mod_cast (show 2 ≤ J-1 by omega)
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hadd : (J : ℝ)=j+1 := by
    dsimp [j]
    exact_mod_cast (show J=J-1+1 by omega)
  have hstep : j+1 ≤ j^2 := by nlinarith only [hj2,sq_nonneg (j-2)]
  have hsq : (J : ℝ)^2 ≤ j^4 := by
    rw [hadd]
    simpa only [← pow_mul] using pow_le_pow_left₀ (by positivity) hstep 2
  apply hbase.trans
  change exp (X/j^4) ≤ exp (X/(J : ℝ)^2)
  exact exp_le_exp.mpr (div_le_div_of_nonneg_left hX (sq_pos_of_pos hJ0) hsq)

/-- Every previous frequency is at least `X^D`. -/
private theorem initial_frequency_le_previous (J D : ℕ) (hJ : 3 ≤ J) (X : ℝ) (hX : 0 ≤ X)
    (hbase : X ^ D ≤ exp (X / ((J - 1 : ℕ) : ℝ) ^ 4)) (n : ℕ) :
    X^D ≤ previousFrequency J D X n := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    exact (initial_frequency_le_first J D hJ X hX hbase).trans
      (Euler.PacketUniformFrequencyScales.frequency_monotone J (by omega) X hX (Nat.zero_le n))

/-- Every previous frequency is at least one. -/
theorem previousFrequency_one_le (J D : ℕ) (hJ : 3 ≤ J) (X : ℝ) (hX : 1 ≤ X)
    (hbase : X ^ D ≤ exp (X / ((J - 1 : ℕ) : ℝ) ^ 4)) (n : ℕ) :
    1 ≤ previousFrequency J D X n :=
  (one_le_pow₀ hX).trans
    (initial_frequency_le_previous J D hJ X (zero_le_one.trans hX) hbase n)

/-- For `D ≥ 1001` and `X ≥ 2`, `12 / baseHorizon ≤ 2X¹⁰⁰⁰ ≤ X¹⁰⁰¹ ≤ X^D`. -/
private theorem base_inverse_le_initial_frequency (J D : ℕ) (hJ : 1 ≤ J) (hD : 1001 ≤ D)
    (X : ℝ) (hX : 2 ≤ X) : 12/baseHorizon J X ≤ X^D := by
  have hx1 : 1 ≤ X := by linarith only [hX]
  have hx0 : 0 ≤ X := zero_le_one.trans hx1
  calc
    12/baseHorizon J X ≤ 2*X^1000 := base_inverse_time_le J hJ X hx1
    _ ≤ X*X^1000 := mul_le_mul_of_nonneg_right hX (pow_nonneg hx0 1000)
    _ = X^1001 := by ring
    _ ≤ X^D := pow_le_pow_right₀ hx1 hD

/-- `12 / baseHorizon` is at most every previous frequency. -/
private theorem base_inverse_le_previous_frequency (J D : ℕ) (hJ : 3 ≤ J) (hD : 1001 ≤ D)
    (X : ℝ) (hX : 2 ≤ X)
    (hbase : X ^ D ≤ exp (X / ((J - 1 : ℕ) : ℝ) ^ 4)) (n : ℕ) :
    12/baseHorizon J X ≤ previousFrequency J D X n :=
  (base_inverse_le_initial_frequency J D (by omega) hD X hX).trans
    (initial_frequency_le_previous J D hJ X (by linarith only [hX]) hbase n)

/-- `12 / baseHorizon` is at most the 80th power of every previous frequency. -/
theorem base_inverse_le_previous_frequency_pow80 (J D : ℕ) (hJ : 3 ≤ J) (hD : 1001 ≤ D)
    (X : ℝ) (hX : 2 ≤ X)
    (hbase : X ^ D ≤ exp (X / ((J - 1 : ℕ) : ℝ) ^ 4)) (n : ℕ) :
    12/baseHorizon J X ≤ previousFrequency J D X n^80 := by
  have hk := previousFrequency_one_le J D hJ X (by linarith only [hX]) hbase n
  exact (base_inverse_le_previous_frequency J D hJ hD X hX hbase n).trans (by
    simpa only [pow_one] using pow_le_pow_right₀ hk (by decide : 1 ≤ 80))

end Euler.ParentHistoryFrequency
