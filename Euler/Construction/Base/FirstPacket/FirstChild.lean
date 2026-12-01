/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Base.FirstPacket.Choice
public import Euler.Construction.Base.FirstPacket.Scales

/-!
# The first packet at the chosen scales

Under `FirstScaleGuards J D X`, `FirstPacketChoice` at tilt `X⁻²`, radius `baseRadius X`, horizon
`baseHorizon J X`, width `X⁻¹⁰¹⁰`, shear `X¹⁰⁰⁰` and frequency `X^D` gives the first child parent,
its smooth state and its low-order bounds. This is the packet `U_{J−1}` of §5.6 of the paper, with
`β = x₀⁻²`. The low bounds have exterior constant `initialCoefficientCost`, core constant
`initialCoefficientCost + X¹⁰⁰⁰·firstRatio + k^{−1/4}`, core radius `baseRadius X` and curvature
constant `initialCoefficientCost + initialPressureCost D X`.

## Main definitions

* `packet`: a first-packet choice at the chosen scales
* `parent`: the first child parent
* `state`: the smooth state of the first child
* `lowBounds`: low-order bounds for the first child

## Main results

* `tilt_bound`: the tilt `X⁻²` has absolute value at most one
* `state_label`: the label constant of the first child is `(X^D)⁸⁰`
* `lowBounds_values`: the constants of the first-child low bounds

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 16.2 and 16.3.
-/

public section

noncomputable section

namespace Euler.BaseDatum.FirstScaleGuards

open Real Euler.ParentPacketFrames Euler.PacketBaseGuardScales Euler.PacketSourceScaleSequence
  Euler.PacketFirstLowBounds

variable {J D : ℕ} {X : ℝ} (H : FirstScaleGuards J D X)

include H

/-- The scale `X` is positive. -/
theorem x_pos : 0 < X := zero_lt_one.trans_le H.one_le_x

/-- The tilt `X⁻²` has absolute value at most one. -/
theorem tilt_bound : |X^(-2 : ℝ)| ≤ 1 := by
  rw [abs_of_nonneg (rpow_nonneg H.x_pos.le _)]
  exact rpow_le_one_of_one_le_of_nonpos H.one_le_x (by norm_num)

/-- The base radius is positive. -/
theorem core_pos : 0 < baseRadius X := baseRadius_pos H.x_pos

/-- The base radius is at most one. -/
theorem core_le_one : baseRadius X ≤ 1 := H.radius_small.trans (by norm_num)

/-- The base horizon is positive. -/
theorem time_pos (hJ : 1 ≤ J) : 0 < baseHorizon J X := baseHorizon_pos J hJ H.x_pos

/-- The profile width `X⁻¹⁰¹⁰` is positive. -/
theorem spike_pos : 0 < X^(-1010 : ℝ) := rpow_pos_of_pos H.x_pos _

/-- The profile width `X⁻¹⁰¹⁰` is at most one. -/
theorem spike_le_one : X^(-1010 : ℝ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos H.one_le_x (by norm_num)

/-- The shear `X¹⁰⁰⁰` is positive. -/
theorem shear_pos : 0 < X^1000 := pow_pos H.x_pos _

omit H in
/-- The next support scale is positive. -/
theorem nextRadius_pos : 0 < supportScale J X 0 := exp_pos _

/-- The next support scale is at most one. -/
theorem nextRadius_le_one : supportScale J X 0 ≤ 1 := by
  unfold supportScale
  apply exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr H.x_pos.le)
    (rpow_nonneg (Nat.cast_nonneg _) _)

/-- A first-packet choice at the chosen scales. -/
@[expose] def packet (hJ : 1 ≤ J) :
    FirstPacketChoice (X^(-2 : ℝ)) H.tilt_bound (baseRadius X) H.core_pos H.core_le_one
      (baseHorizon J X) (H.time_pos hJ) H.local_time
      (X^(-1010 : ℝ)) H.spike_pos (X^1000) (X^D) H.frequency
      (supportScale J X 0) nextRadius_pos H.nextRadius_le_one :=
  Classical.choice (exists_firstPacketChoice (X^(-2 : ℝ)) H.tilt_bound
    (baseRadius X) H.core_pos H.core_le_one (baseHorizon J X) (H.time_pos hJ) H.local_time
    (X^(-1010 : ℝ)) H.spike_pos (X^1000) (X^D) H.frequency
    (supportScale J X 0) nextRadius_pos H.nextRadius_le_one H.spike_le_one H.shear_pos
    H.source_frequency H.label_frequency H.radius_frequency)

/-- The first child parent. -/
@[expose] def parent (hJ : 1 ≤ J) : Parent := (H.packet hJ).parent

/-- The smooth state of the first child. -/
@[expose] def state (hJ : 1 ≤ J) : SmoothState (H.parent hJ) := (H.packet hJ).state

/-- The label constant of the first child is `(X^D)⁸⁰`. -/
theorem state_label (hJ : 1 ≤ J) : (H.state hJ).labels.K=(X^D)^80 :=
  (H.packet hJ).state_label_constant

/-- Low-order bounds for the first child. -/
@[expose] def lowBounds (hJ : 1 ≤ J) : LowBounds (H.parent hJ) :=
  FirstPacketChoice.lowBounds (X^(-2 : ℝ)) H.tilt_bound (baseRadius X) H.core_pos H.core_le_one
    (baseHorizon J X) (H.time_pos hJ) H.local_time
    (X^(-1010 : ℝ)) H.spike_pos (X^1000) (X^D) H.frequency
    (supportScale J X 0) nextRadius_pos H.nextRadius_le_one (H.packet hJ)
    H.radius_small H.spike_le_one H.shear_pos.le (by
    simpa only [initialPressureCost,initialError,← add_assoc] using H.localized)

/-- The constants of the first-child low bounds. -/
theorem lowBounds_values (hJ : 1 ≤ J) :
    (H.lowBounds hJ).Be=initialCoefficientCost ∧
    (H.lowBounds hJ).Bc=initialCoefficientCost+X^1000*firstRatio+initialError D X ∧
    (H.lowBounds hJ).r=baseRadius X ∧
    (H.lowBounds hJ).K=initialCoefficientCost+initialPressureCost D X := by
  refine ⟨rfl,rfl,rfl,?_⟩
  change initialCoefficientCost+2*initialCoefficientCost*X^(-1010 : ℝ)*(X^1000*firstRatio)+
    (X^D)^(-(1/4 : ℝ))=initialCoefficientCost+initialPressureCost D X
  unfold initialPressureCost initialError
  ring

end Euler.BaseDatum.FirstScaleGuards
