/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Construction.Scales.Recurrence

public import Euler.Construction.Scales
import Euler.Construction.Stage.Low.BoundPropagation

/-!
# Consequences of the global scale choice

Once the constants of (5.3) in the Euler paper are fixed by one `Scales`
record, every stage quantity obeys simple pointwise bounds: the scales and
shears are at least one, the spikes `δ_j` and supports `ℓ_j` are at most
one, and consecutive shears separate as in (5.14). The partial sums of the
initial and pressure increments (5.15) stay below fixed multiples of `δ`,
and the localized guard (5.17) holds on the base horizon. These are the
facts the finite-prefix induction of §5.7 consumes at each stage.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.7.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 14 and 17.2.
-/

public section

noncomputable section

namespace Euler.PacketInductionScales.Scales

open Real Finset Euler.Scale Euler.BaseDatum Euler.PacketLowConstants Euler.PacketSourceScaleChoice
  Euler.PacketSourceScaleSequence Euler.PacketSourceScaleNormalForm Euler.PacketSourceScaleGuards
  Euler.PacketBaseGuardScales Euler.ParentRenewalScale Euler.PacketUniformSource
  Euler.PacketSourceFrequency

variable {c B : ℝ} (S : Scales c B)

/-- The base scale is at least one. -/
theorem one_le_X : 1 ≤ S.X := (by norm_num : (1 : ℝ) ≤ 8).trans S.x_large
/-- The base scale is positive. -/
theorem x_pos : 0 < S.X := zero_lt_one.trans_le S.one_le_X
/-- The first stage index is at least one. -/
theorem one_le_J : 1 ≤ S.J := by have h := S.stage_large; omega

/-- Every stage scale `x_j` is at least one. -/
theorem one_le_scaleSequence (n : ℕ) : 1 ≤ scaleSequence S.J S.X n :=
  quadratic_growth_one_le S.J S.one_le_J (scaleSequence S.J S.X) S.one_le_X
    (scaleSequence_succ S.J S.X) n

/-- Every parent shear is at least one. -/
theorem one_le_previousShear (n : ℕ) : 1 ≤ previousShear S.J S.X n :=
  Euler.PacketSourceScaleSequence.one_le_previousShear S.J S.one_le_J S.X S.one_le_X n

/-- Every target shear `h_j` is at least one. -/
theorem one_le_shear (n : ℕ) : 1 ≤ shear S.J S.X n := S.one_le_previousShear (n+1)

/-- Every spike scale `δ_j` is positive. -/
theorem spike_pos (n : ℕ) : 0 < spike S.J S.X n := exp_pos _

/-- Every spike scale `δ_j` is at most one. -/
theorem spike_le_one (n : ℕ) : spike S.J S.X n ≤ 1 := by
  unfold spike
  apply exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (zero_le_one.trans (S.one_le_scaleSequence n)))
    (pow_nonneg (Nat.cast_nonneg _) _)

/-- Every support scale `ℓ_j` is positive. -/
theorem support_pos (n : ℕ) : 0 < supportScale S.J S.X n := exp_pos _

/-- Every support scale `ℓ_j` is at most one. -/
theorem supportScale_le_one (n : ℕ) : supportScale S.J S.X n ≤ 1 := by
  unfold supportScale
  apply exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (zero_le_one.trans (S.one_le_scaleSequence n)))
    (rpow_nonneg (Nat.cast_nonneg _) _)

/-- Every parent frequency is at least one. -/
theorem one_le_previousFrequency (n : ℕ) : 1 ≤ previousFrequency S.J S.D S.X n := by
  cases n with
  | zero => exact S.first.frequency.one_le
  | succ n => exact (S.normal_frequency n).one_le

/-- The prior error is at most one. -/
theorem priorError_le_one (n : ℕ) : priorError S.J S.D S.X n ≤ 1 := by
  cases n with
  | zero => exact S.first.error_small
  | succ n => exact (S.correction_series.term_le n).trans (S.delta_small.trans (by norm_num))

/-- Consecutive shears separate: `h_{j-1}² ≤ h_j / 4`, the separation `h_j ≫ h_{j-1}` of
(5.14). -/
theorem shear_separation (n : ℕ) :
    previousShear S.J S.X n^2 ≤ shear S.J S.X n/4 := by
  have hp := (parentRatio_le S.J S.one_le_J S.X S.x_pos S.normalForm.initial_shear n).trans
    ((S.normalForm.normal.parent.term_le n).trans
      (S.delta_small.trans (by norm_num : (1 : ℝ)/16 ≤ 1/4)))
  have hh : 0 < shear S.J S.X n := exp_pos _
  have h := (div_le_iff₀ hh).mp hp
  linarith only [h]

/-- The older shear is at most the parent shear. -/
theorem olderShear_le (n : ℕ) : olderShear S.J S.X n ≤ previousShear S.J S.X n := by
  cases n with
  | zero => exact S.one_le_previousShear 0
  | succ n =>
    have hp := S.one_le_previousShear n
    have hs := S.shear_separation n
    change previousShear S.J S.X n ≤ shear S.J S.X n
    nlinarith only [hp, hs, sq_nonneg (previousShear S.J S.X n-1)]

/-- The frequency cost of each stage is at most one. -/
private theorem frequency_cost (n : ℕ) :
    (Euler.NormalPacketParameters.frequencySpec 4).cost S.J (scaleSequence S.J S.X) n ≤ 1 :=
  (S.frequency_series.term_le n).trans (S.delta_small.trans (by norm_num))

/-- The frequency `k_j` dominates any fixed power of a data bound below the
stage envelope. -/
theorem source_frequency (n : ℕ) (P : ℝ) (hP : 1 ≤ P)
    (hPE : P ≤ Euler.NormalPacketParameters.envelope S.J 4 S.X n) :
    frequencyConstant*P^frequencyPower ≤ smallPower (frequency S.J S.X n) :=
  Euler.NormalPacketParameters.frequency_guard S.J 4 S.X P n hP hPE (S.frequency_cost n)

/-- The frequency `k_j` dominates constants up to `k_{j-1}^80`, and `ℓ_j⁻¹ ≤ k_j^{3/4}`. -/
theorem secondary_frequency (n : ℕ) (K : ℝ)
    (hK : K ≤ previousFrequency S.J S.D S.X n ^ 80) :
    K ≤ frequency S.J S.X n ∧
      (supportScale S.J S.X n)⁻¹ ≤ (frequency S.J S.X n)^(3/4 : ℝ) :=
  Euler.NormalPacketParameters.secondary_frequency_guards S.J S.D
      (by have h := S.stage_large; omega)
    4 S.X K S.one_le_X n S.normalForm.initial_frequency hK (S.frequency_cost n)
    (S.normal_frequency n).one_le

/-- The partial sums of the initial increments are at most `2δ`. -/
theorem initial_partial_sum (n : ℕ) :
    ∑ i ∈ range n, initialIncrement S.J S.X i ≤ 2*S.δ := S.initial_series.sum_range_le n

/-- The partial sums of the pressure increments are at most `3δ`. -/
theorem pressure_partial_sum (n : ℕ) :
    ∑ i ∈ range n, pressureIncrement S.J S.X i ≤ 3*S.δ := S.pressure_series.sum_range_le n

/-- At every normal stage the frame and prior errors are a small multiple of
the parent shear. -/
theorem activation_small {n : ℕ} (hn : n ≠ 0) :
    frameConstant*(1+olderShear S.J S.X n)+priorError S.J S.D S.X n ≤
      activationMargin*previousShear S.J S.X n := by
  cases n with
  | zero => exact (hn rfl).elim
  | succ n =>
    exact activation_smallness S.one_le_J frame_properties.1 S.one_le_X S.normalForm
      (S.activation_series.weaken S.delta_activation) (priorError S.J S.D S.X (n+1))
      (S.priorError_le_one (n+1)) n

/-- The localized base guard (5.17) holds for every time up to the base
horizon. -/
theorem localized_guard (T K Be Bc : ℝ) (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hBe : 0 ≤ Be) (hBc : 0 ≤ Bc)
    (hKcap : K ≤ initialCoefficientCost + 1) (hBecap : Be ≤ initialCoefficientCost + 1)
    (hBccap : Bc ≤ gradientConstant * S.X ^ 1000 + 2) (hTcap : T ≤ baseHorizon S.J S.X) :
    K*(T^2/2)+Be*T+EulerMeanHarmonic.boundaryLocalizationC2*Bc*(baseRadius S.X)^3*T ≤ 1/2 :=
  Euler.PacketLowBoundPropagation.localized_guard S.J S.X K Be Bc
    (initialCoefficientCost+1) (initialCoefficientCost+1) gradientConstant
    EulerMeanHarmonic.boundaryLocalizationC2 T hK hBe hBc hT
    EulerMeanHarmonic.boundaryLocalizationC2_nonneg (baseRadius_pos S.x_pos).le
    hKcap hBecap hBccap hTcap S.localized

end Euler.PacketInductionScales.Scales
