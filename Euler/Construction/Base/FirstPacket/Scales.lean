/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Construction.Scales.BaseScales
public import Euler.Construction.Base.Packet.FrequencyCost
public import Euler.Packets.Scales.UniversalFrequency
public import Euler.Construction.Stage.Low.Constants
import Euler.Construction.Stage.Low.BoundPropagation

/-!
# The first-packet scales

The first packet uses the scales of §5.2 of the paper with `D₀ = 1000`: shear `X¹⁰⁰⁰`, radius
`baseRadius X = X⁻¹⁰⁰⁰`, profile width `X⁻¹⁰¹⁰`, horizon `baseHorizon J X = 6J²X⁻⁴⁹⁸` and frequency
`k = X^D`. `FirstScaleGuards J D X` collects every condition on `X` used to build the first packet:
local time, frequency, label and radius guards, source frequency, and the localized low-bound
inequality. `eventually_firstScaleGuards` shows that all of them hold for large `X` when `D ≥ 1334`
and `firstFrequencyPower < D·θ/100`. The initial error is `(X^D)^{−1/4}`, and the pressure cost adds
`2·initialCoefficientCost·X⁻¹⁰¹⁰·X¹⁰⁰⁰·firstRatio` to it; both tend to zero.

## Main definitions

* `initialError`: the initial error `k^{−1/4}` of the first packet, with `k = X^D`
* `initialPressureCost`: the pressure-Hessian cost
  `2·initialCoefficientCost·δ·h·firstRatio + k^{−1/4}` of the first packet at `δ = X⁻¹⁰¹⁰`,
  `h = X¹⁰⁰⁰`

## Main results

* `baseRadius_inv_le_frequency`: for `D ≥ 1334`, the inverse radius `X¹⁰⁰⁰` is at most
  `(X^D)^{3/4}`, since `1000 ≤ 3D/4` exactly when `D ≥ 4000/3`
* `eventually_firstScaleGuards`: for `J ≥ 1`, `D ≥ 1334` and `firstFrequencyPower < D·θ/100`, the
  first-scale guards hold for all large `X`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 15.1.
-/

public section

noncomputable section

namespace Euler.BaseDatum

open Real Filter Euler.PacketBaseScales Euler.PacketBaseGuardScales Euler.PacketSourceFrequency
  Euler.PacketUniformSource Euler.PacketLowConstants Euler.PacketLowBoundPropagation
  Euler.PacketFirstLowBounds EulerMeanHarmonic
open scoped Topology

/-- The initial error `k^{−1/4}` of the first packet, with `k = X^D`. -/
@[expose] def initialError (D : ℕ) (X : ℝ) : ℝ := (X^D)^(-(1/4 : ℝ))

/-- The pressure-Hessian cost `2·initialCoefficientCost·δ·h·firstRatio + k^{−1/4}` of the first
packet at `δ = X⁻¹⁰¹⁰`, `h = X¹⁰⁰⁰`. -/
@[expose] def initialPressureCost (D : ℕ) (X : ℝ) : ℝ :=
  2*initialCoefficientCost*X^(-1010 : ℝ)*(X^1000*firstRatio)+initialError D X

/-- The initial error is nonnegative. -/
private theorem initialError_nonneg (D : ℕ) (X : ℝ) (hX : 0 ≤ X) :
    0 ≤ initialError D X := rpow_nonneg (pow_nonneg hX D) _

/-- The initial error tends to zero as `X → ∞`. -/
private theorem initialError_tendsto_zero (D : ℕ) (hD : 0 < D) :
    Tendsto (initialError D) atTop (𝓝 0) := by
  exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/4)).comp
    (tendsto_pow_atTop (Nat.ne_of_gt hD))

/-- The pressure cost tends to zero as `X → ∞`. -/
private theorem initialPressureCost_tendsto_zero (D : ℕ) (hD : 0 < D) :
    Tendsto (initialPressureCost D) atTop (𝓝 0) := by
  have hp : Tendsto (fun X : ℝ ↦ X^(-1010 : ℝ)*X^1000) atTop (𝓝 0) := by
    simpa only [pow_zero,mul_one] using power_decay 1 (-1010) 0 1000 (by norm_num)
  have h := (hp.const_mul (2*initialCoefficientCost*firstRatio)).add
    (initialError_tendsto_zero D hD)
  simp only [mul_zero,zero_add] at h
  convert! h using 1
  funext X
  unfold initialPressureCost
  ring

/-- For `D ≥ 1334`, the inverse radius `X¹⁰⁰⁰` is at most `(X^D)^{3/4}`, since `1000 ≤ 3D/4`
exactly when `D ≥ 4000/3`. -/
theorem baseRadius_inv_le_frequency (D : ℕ) (hD : 1334 ≤ D) (X : ℝ) (hX : 1 ≤ X) :
    (baseRadius X)⁻¹ ≤ (X^D)^(3/4 : ℝ) := by
  have hX0 := zero_le_one.trans hX
  have hDr : (1334 : ℝ) ≤ D := by exact_mod_cast hD
  unfold baseRadius
  rw [rpow_neg hX0,inv_inv]
  calc
    _ ≤ X^((D : ℝ)*(3/4 : ℝ)) := rpow_le_rpow_of_exponent_le hX (by linarith)
    _ = _ := by rw [rpow_mul hX0,rpow_natCast]

/-- The conditions on `X` for the first packet: `X ≥ 1`, radius at most `1/4`, horizon at most
`initialTime`, universal frequency, label constant and inverse radius dominated by the
frequency, the source frequency guard, initial error at most `1`, pressure cost at most
`1/4`, and the localized low-bound inequality. -/
structure FirstScaleGuards (J D : ℕ) (X : ℝ) : Prop where
  /-- The scale parameter is at least one. -/
  one_le_x : 1 ≤ X
  /-- The base radius `X⁻¹⁰⁰⁰` is at most `1/4`. -/
  radius_small : baseRadius X ≤ 1/4
  /-- The base horizon is at most `initialTime`. -/
  local_time : baseHorizon J X ≤ initialTime
  /-- The frequency `X^D` is a universal frequency. -/
  frequency : UniversalFrequency (X^D)
  /-- The label constant of the base solution is at most the frequency. -/
  label_frequency : solutionLabelConstant ≤ X^D
  /-- The inverse base radius is at most `(X^D)^{3/4}`. -/
  radius_frequency : (baseRadius X)⁻¹ ≤ (X^D)^(3/4 : ℝ)
  /-- The initialized output cost of the first packet is at most `smallPower (X^D)`. -/
  source_frequency : Euler.PacketInitializedOutputCost.uniformConstant*
    (profileEnvelope (firstParameterSize (baseHorizon J X) (X^(-1010 : ℝ)) (X^1000)))^
      Euler.PacketInitializedOutputCost.uniformPower ≤ smallPower (X^D)
  /-- The initial error is at most one. -/
  error_small : initialError D X ≤ 1
  /-- The initial pressure cost is at most `1/4`. -/
  pressure_small : initialPressureCost D X ≤ 1/4
  /-- The localized low-bound inequality: the strain, pressure and boundary costs over the base
  horizon are at most `1/2`. -/
  localized : (initialCoefficientCost+initialPressureCost D X)*((baseHorizon J X)^2/2)+
    initialCoefficientCost*baseHorizon J X+
    boundaryLocalizationC2*(initialCoefficientCost+X^1000*firstRatio+initialError D X)*
      (baseRadius X)^3*baseHorizon J X ≤ 1/2

/-- For `J ≥ 1`, `D ≥ 1334` and `firstFrequencyPower < D·θ/100`, the first-scale guards hold for
all large `X`. -/
theorem eventually_firstScaleGuards (J : ℕ) (hJ : 1 ≤ J) (D : ℕ) (hD : 1334 ≤ D)
    (hDfreq : (firstFrequencyPower : ℝ) < (D : ℝ) * (theta / 100)) :
    ∀ᶠ X : ℝ in atTop, FirstScaleGuards J D X := by
  have hDpos : 0 < D := by omega
  have hp : Tendsto (fun X : ℝ ↦ X^D) atTop atTop := tendsto_pow_atTop (Nat.ne_of_gt hDpos)
  filter_upwards [eventually_base_guards J hJ (initialCoefficientCost+1) (initialCoefficientCost+1)
      gradientConstant boundaryLocalizationC2 initialTime initialTime_pos,
    hp.eventually universal_frequency_eventually,
    hp.eventually (eventually_ge_atTop solutionLabelConstant),
    first_frequency_guard_eventually J hJ D hDfreq,
    (initialError_tendsto_zero D hDpos).eventually_le_const zero_lt_one,
    (initialPressureCost_tendsto_zero D hDpos).eventually_le_const (by norm_num : (0 : ℝ) < 1/4)]
    with X hb hfreq hlabel hsource herr hpressure
  have hX : 1 ≤ X := hb.1.le
  have hX0 := zero_le_one.trans hX
  have hC0 := initialCoefficientCost_nonneg
  have he0 := initialError_nonneg D X hX0
  have hc0 : 0 ≤ initialCoefficientCost+X^1000*firstRatio+initialError D X := by
    positivity [firstRatio_pos]
  have hp0 : 0 ≤ initialPressureCost D X := by
    unfold initialPressureCost
    positivity [firstRatio_pos]
  have hcore := (initial_bounds (X^1000) (initialError D X) (one_le_pow₀ hX) herr).1
  refine ⟨hX,hb.2.2.2.2.1,hb.2.2.1,hfreq,hlabel,baseRadius_inv_le_frequency D hD X hX,
    hsource,herr,hpressure,?_⟩
  apply localized_guard J X (initialCoefficientCost+initialPressureCost D X)
    initialCoefficientCost (initialCoefficientCost+X^1000*firstRatio+initialError D X)
    (initialCoefficientCost+1) (initialCoefficientCost+1) gradientConstant boundaryLocalizationC2
    (baseHorizon J X) (add_nonneg hC0 hp0) hC0 hc0 hb.2.1.le
    boundaryLocalizationC2_nonneg hb.2.2.2.1.le
  · linarith only [hpressure]
  · linarith
  · linarith only [hcore]
  · exact le_rfl
  · exact hb.2.2.2.2.2

end Euler.BaseDatum
