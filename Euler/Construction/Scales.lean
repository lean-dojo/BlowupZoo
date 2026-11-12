/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Construction.Scales.Common.ScaleChoice

public import Euler.Construction.Base.FirstPacket.Scales
public import Euler.Construction.Scales.FrequencyGuards
import Euler.Construction.Parent.Renewal.Prefix
public import Euler.Construction.Parent.Renewal.ScaleCosts
public import Euler.Construction.Scales.Costs.PressureHessian

/-!
# The scales of §5.2 and the requirements of §5.5

§5.2 of the paper fixes `D₀ = 1000` and then chooses the remaining constants of the scales (5.3)
in order: the first-packet frequency power `D_k`, then the first stage `J`, and last the base
scale `x₀`, taken large. Every stage uses the sequences (5.3) built from these constants, and
§5.5 checks along them the requirements of Proposition 3.1 and Proposition 4.1.

The structure `Scales c B` records one such choice together with every inequality that the
induction consumes: the power `D ≥ 1334` (the paper's `D_k`, so `k_{J-1} = x₀^D`), the first
stage `J ≥ 3`, the base scale `X = x₀ ≥ 8`, a small budget `δ`, the guards of the first packet,
the frequency bounds of every stage, the floor `B ≤ k_{j-1}` of the parent frequencies, and the
summability of each stage cost of §5.5 with sum at most `δ`. The parameter `c` is the exponent
of the cost of the variation across the packet labels in (4.5). The record holds only numerical
inequalities and convergent series, so it assumes no packet or future frame.

The key lemma is `exists_scales`, the order of choices of §5.2 together with the comparisons of
§5.5: a choice exists for every `c ≥ 0` and every floor `B`. `Scales.stage` turns a choice into
the numerical guards of one stage under the frame normalization `a, β x_{j-1}² ∈ [1/2, 2]` of
§5.4 (ii). `Scales.initial_series` and `Scales.pressure_series` bound the summed initial and
pressure increments, which keep the bounds (5.5) along the induction.

## Main definitions

* `Scales`: one choice of the constants of (5.3) with every guard the induction uses.
* `initialIncrement`, `pressureIncrement`: the per-stage increments of the initial-gradient and
  upper Hessian bounds (5.5), the costs (5.15) and (5.16) of §5.5.

## Main results

* `exists_scales`: a scale choice exists for every `c ≥ 0` and floor `B`.
* `Scales.initial_series`, `Scales.pressure_series`: the increments sum to at most `2δ` and `3δ`.
* `Scales.stage`: the guards of one stage under the frame normalization.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 5.2, 5.4 and 5.5; Propositions 3.1 and 4.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1).
  Sections 2 to 6, 13.1, 15.1 to 15.5 and 17.1.
-/

public section

noncomputable section

namespace Euler.PacketInductionScales

open Real Filter Euler.BaseDatum Euler.PacketLowConstants Euler.PacketBaseGuardScales
  Euler.PacketSourceScaleChoice Euler.PacketSourceScaleSequence Euler.PacketSourceScaleNormalForm
  Euler.PacketSourceScaleGuards Euler.PacketUniformFrequencyScales Euler.PacketSourceFrequency
  Euler.PacketPressureScale Euler.ParentRenewalScale Euler.PacketMovingFrame
  Euler.TransverseActivationSelection EulerMeanHarmonic
open scoped Topology

/-- The geometry constant: the neighbor stability constant times the square
of the frame constant. -/
@[expose] def geometryConstant : ℝ := neighborStabilityConstant*frameConstant^2

/-- The geometry constant is at least one. -/
private theorem one_le_geometryConstant : 1 ≤ geometryConstant := by
  have hn : 1 ≤ neighborStabilityConstant := by
    linarith only [neighborStabilityConstant_ge]
  exact one_le_mul_of_one_le_of_one_le hn (one_le_pow₀ frame_properties.1)

/-- The activation margin `1/(32 (C_act + 1))`, where `C_act` is the
activation constant of the gradient and Hessian bounds. -/
@[expose] def activationMargin : ℝ :=
  1/(32*(activationConstant gradientConstant hessianConstant+1))

/-- The activation margin is positive. -/
theorem activationMargin_pos : 0 < activationMargin := by
  unfold activationMargin activationConstant
  positivity [hessian_nonneg]

/-- Sixteen times `C_act + 1` times the activation margin is at most one. -/
theorem activationMargin_small :
    16*(activationConstant gradientConstant hessianConstant+1)*activationMargin ≤ 1 := by
  have hp : 0 < activationConstant gradientConstant hessianConstant+1 := by
    unfold activationConstant
    positivity [hessian_nonneg]
  unfold activationMargin
  field_simp
  linarith only [hp]

/-- The cost specification of the correction error `k_j^{-1/4}`. -/
def correctionCostSpec : CostSpec where
  d := 1
  B := 3
  N := 2
  a := 2
  b := 1/4
  c := 0
  C := 1
  p := 0
  q := 0
  d_le_two := by norm_num
  a_lt_B := by norm_num
  a_le_N := by norm_num
  b_pos := by norm_num
  C_pos := zero_lt_one

/-- The correction cost at stage `n` is `k_n^{-1/4}`. -/
private theorem correctionCost_eq (J : ℕ) (X : ℝ) (n : ℕ) :
    correctionCostSpec.cost J (scaleSequence J X) n =
      (frequency J X n)^(-(1/4 : ℝ)) := by
  simp only [correctionCostSpec, CostSpec.cost, Euler.PacketSourceScaleBounds.monomialCost,
    pow_zero, mul_one, one_mul, zero_mul, add_zero, frequency, ← exp_mul, rpow_ofNat]
  congr 1
  ring

/-- The three stage costs added to the common scale choice: frequency,
activation and correction. -/
private def extraCost : Sum Unit Bool → CostSpec
  | .inl _ => Euler.NormalPacketParameters.frequencySpec 4
  | .inr false => activationCostSpec frameConstant frame_properties.1
  | .inr true => correctionCostSpec

/-- The increment of the initial-gradient bounds of (5.5) at stage `n`: the bad-interval cost
`b_j` of (5.15) plus the correction error `k_j^{-1/4}`. -/
@[expose] def initialIncrement (J : ℕ) (X : ℝ) (n : ℕ) : ℝ :=
  badCost J 4 gradientConstant gradientConstant hessianConstant 80 (scaleSequence J X) n+
    (frequency J X n)^(-(1/4 : ℝ))

/-- The increment of the upper Hessian bound of (5.5) at stage `n`: the good-interval cost, the
`δ_j h_j h_{j-1}` term of (5.16), plus the initial increment. -/
@[expose] def pressureIncrement (J : ℕ) (X : ℝ) (n : ℕ) : ℝ :=
  2*gradientConstant*Euler.PacketGeometryLowBounds.goodRatio*goodCost J (scaleSequence J X) n+
    initialIncrement J X n

/-- One choice of the constants of (5.3), as in §5.2, together with all the numerical guards and
small series of §5.5 that the stage induction consumes. -/
structure Scales (c B : ℝ) where
  /-- The index of the first stage. -/
  J : ℕ
  /-- The first-packet frequency power `D_k` of (5.3): the first parent frequency is
  `k_{J-1} = X^D`. -/
  D : ℕ
  /-- The base scale `x0`, the first term of the scale sequence. -/
  X : ℝ
  /-- The budget bounding every small series of stage costs. -/
  δ : ℝ
  /-- The first stage index is at least three. -/
  stage_large : 3 ≤ J
  /-- The base power is at least `1334`. -/
  base_power : 1334 ≤ D
  /-- The base scale is at least eight. -/
  x_large : 8 ≤ X
  /-- The budget is at most `1/16`. -/
  delta_small : δ ≤ 1/16
  /-- The budget is at most the activation margin. -/
  delta_activation : δ ≤ activationMargin
  /-- The budget is small against the geometry constant. -/
  delta_geometry : 1000000*geometryConstant*δ ≤ 1
  /-- The normal-form bounds of the source scales. -/
  normalForm : NormalFormBounds J D 4 c X δ
  /-- The guards of the first stage. -/
  first : FirstScaleGuards J D X
  /-- Every stage frequency satisfies the universal frequency bounds. -/
  normal_frequency : ∀ n, UniversalFrequency (frequency J X n)
  /-- Every parent frequency is at least the floor `B`. -/
  previous_floor : ∀ n, B ≤ previousFrequency J D X n
  /-- The frequency costs sum to at most `δ`. -/
  frequency_series : SmallSeries
    ((Euler.NormalPacketParameters.frequencySpec 4).cost J (scaleSequence J X)) δ
  /-- The activation costs sum to at most `δ`. -/
  activation_series : SmallSeries
    ((activationCostSpec frameConstant frame_properties.1).cost J (scaleSequence J X)) δ
  /-- The correction errors `k_j^{-1/4}` sum to at most `δ`. -/
  correction_series : SmallSeries (fun n ↦ (frequency J X n)^(-(1/4 : ℝ))) δ
  /-- The bad-interval costs sum to at most `δ`. -/
  bad_series : SmallSeries
    (badCost J 4 gradientConstant gradientConstant hessianConstant 80 (scaleSequence J X)) δ
  /-- The good-interval costs sum to at most `δ`. -/
  good_series : SmallSeries
    (fun n ↦ 2*gradientConstant*Euler.PacketGeometryLowBounds.goodRatio*
      goodCost J (scaleSequence J X) n) δ
  /-- The renewal costs sum to at most `1/4`. -/
  renewal_series : SmallSeries (renewalCost J D 4 c frameConstant X) (1/4)
  /-- The base horizon is at most one. -/
  time_small : baseHorizon J X ≤ 1
  /-- The base localization cost is at most `1/2`. -/
  localized : baseGuardCost J (initialCoefficientCost+1) (initialCoefficientCost+1)
    gradientConstant boundaryLocalizationC2 X ≤ 1/2

/-- The choice of `D_k` in §5.2: some power `D ≥ 1334` makes `D ϑ/100` exceed the exponent of
the first-packet frequency cost. -/
theorem exists_base_power : ∃ D : ℕ, 1334 ≤ D ∧
    (firstFrequencyPower : ℝ) < (D : ℝ)*(theta/100) := by
  have ht : 0 < theta/100 := by
    norm_num [theta]
  obtain ⟨d, hd⟩ := exists_nat_gt ((firstFrequencyPower : ℝ)/(theta/100))
  refine ⟨max 1334 d, le_max_left _ _, ?_⟩
  apply (div_lt_iff₀ ht).mp
  exact hd.trans_le (by exact_mod_cast (le_max_right 1334 d))

/-- The choice of the scales in §5.2, with the comparisons of §5.5: for every exponent `c ≥ 0`
and every frequency floor `B` there is a scale choice. The proof follows the paper's order:
first the power `D = D_k` (`exists_base_power`), then the first stage `J` for all the stage
costs at once (`Euler.PacketCommonScaleChoice.exists_common_guards`), and last a large base
scale `x₀`. -/
theorem exists_scales (c B : ℝ) (hc : 0 ≤ c) : Nonempty (Scales c B) := by
  obtain ⟨D, hD, hDfreq⟩ := exists_base_power
  obtain ⟨J, hJ, hchoice⟩ := Euler.PacketCommonScaleChoice.exists_common_guards extraCost D
    (by omega) 4 c geometryConstant gradientConstant gradientConstant hessianConstant 80
    (by norm_num) hc one_le_geometryConstant gradient_nonneg gradient_nonneg hessian_nonneg
  let η : ℝ := min (1/16) (min activationMargin
    (min (1/(1000000*geometryConstant)) (1/(8*(1+errorConstant frameConstant)))))
  have hη : 0 < η := by
    dsimp only [η]
    positivity [activationMargin_pos, one_le_geometryConstant, errorConstant_nonneg frameConstant]
  have hηsmall : η ≤ 1/16 := min_le_left _ _
  have hηactivation : η ≤ activationMargin :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hηgeom : η ≤ 1/(1000000*geometryConstant) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηrenew : η ≤ 1/(8*(1+errorConstant frameConstant)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨X₀, δ, hX₀, hδ, hδη, _, hall⟩ := hchoice η hη
  have hδgeometry : 1000000*geometryConstant*δ ≤ 1 := by
    have hg : 0 < 1000000*geometryConstant := by positivity [one_le_geometryConstant]
    have hh := (le_div_iff₀ hg).mp (hδη.trans hηgeom)
    nlinarith only [hh]
  have hδrenew : 2*(1+errorConstant frameConstant)*δ ≤ 1/4 := by
    have hg : 0 < 8*(1+errorConstant frameConstant) := by
      positivity [errorConstant_nonneg frameConstant]
    have hh := (le_div_iff₀ hg).mp (hδη.trans hηrenew)
    nlinarith only [hh]
  have hevent : ∀ᶠ X : ℝ in atTop,
      X₀ ≤ X ∧ 48000 ≤ X ∧ FirstScaleGuards J D X ∧
      (∀ n, UniversalFrequency (frequency J X n)) ∧
      (∀ n, B ≤ previousFrequency J D X n) ∧
      baseHorizon J X ≤ 1 ∧
      baseGuardCost J (initialCoefficientCost+1) (initialCoefficientCost+1)
        gradientConstant boundaryLocalizationC2 X ≤ 1/2 := by
    have hp : Tendsto (fun X : ℝ ↦ X^D) atTop atTop :=
      tendsto_pow_atTop (by omega)
    filter_upwards [eventually_ge_atTop X₀, eventually_ge_atTop (48000 : ℝ),
      eventually_firstScaleGuards J (by omega) D hD hDfreq,
      eventually_all_frequency J (by omega) UniversalFrequency universal_frequency_eventually,
      hp.eventually (eventually_ge_atTop B),
      eventually_all_frequency J (by omega) (fun k ↦ B ≤ k) (eventually_ge_atTop B),
      eventually_base_guards J (by omega) (initialCoefficientCost+1) (initialCoefficientCost+1)
        gradientConstant boundaryLocalizationC2 1 zero_lt_one]
      with X hfloor hlarge hfirst hfrequency hprevious hnormal hb
    refine ⟨hfloor, hlarge, hfirst, hfrequency, ?_, hb.2.2.1, hb.2.2.2.2.2⟩
    intro n
    cases n with
    | zero => exact hprevious
    | succ n => exact hnormal n
  obtain ⟨X, hfloor, hlarge, hfirst, hfrequency, hprevious, htime, hlocalized⟩ := hevent.exists
  have hdata := hall X hfloor
  have hX : 8 ≤ X := hX₀.trans hfloor
  have hcorrection : SmallSeries (fun n ↦ (frequency J X n)^(-(1/4 : ℝ))) δ := by
    have hh := hdata.2.1 (Sum.inr true)
    change SmallSeries (correctionCostSpec.cost J (scaleSequence J X)) δ at hh
    convert hh using 1
    funext n
    exact (correctionCost_eq J X n).symm
  refine ⟨{
    J := J, D := D, X := X, δ := δ,
    stage_large := hJ, base_power := hD, x_large := hX,
    delta_small := hδη.trans hηsmall, delta_activation := hδη.trans hηactivation,
    delta_geometry := hδgeometry, normalForm := hdata.1, first := hfirst,
    normal_frequency := hfrequency, previous_floor := hprevious,
    frequency_series := hdata.2.1 (Sum.inl ()),
    activation_series := hdata.2.1 (Sum.inr false),
    correction_series := hcorrection, bad_series := hdata.2.2.1,
    good_series := hdata.2.2.2.1,
    renewal_series := renewal_series_small (by omega) (by linarith only [hX]) hδ.le
      (by norm_num) hdata.1 (by norm_num; exact hlarge) hδrenew,
    time_small := htime, localized := hlocalized }⟩

namespace Scales

variable {c B : ℝ} (S : Scales c B)

/-- The initial increments sum to at most `2δ`. -/
theorem initial_series : SmallSeries (initialIncrement S.J S.X) (2*S.δ) := by
  have h := add_series S.bad_series S.correction_series
  convert h using 1
  · rfl
  · ring

/-- The pressure increments sum to at most `3δ`. -/
theorem pressure_series : SmallSeries (pressureIncrement S.J S.X) (3*S.δ) := by
  have h := add_series S.good_series S.initial_series
  convert h using 1
  · rfl
  · ring

/-- Under the frame normalization, the scale choice gives the guards of
stage `n`. -/
theorem stage (a β : ℕ → ℝ) (n : ℕ)
    (ha : 1 / 2 ≤ a n) (ha2 : a n ≤ 2)
    (hβ : 1 / 2 ≤ β n * (scaleSequence S.J S.X n) ^ 2)
    (hβ2 : β n * (scaleSequence S.J S.X n) ^ 2 ≤ 2) :
    StageGuards S.J S.D 4 c S.X geometryConstant a β n :=
  Euler.ParentRenewalPrefix.stage_guards_at S.J S.D S.stage_large 4 c S.X geometryConstant S.δ
    (by norm_num) S.x_large one_le_geometryConstant (S.delta_small.trans (by norm_num))
    S.delta_geometry S.normalForm a β n ha ha2 hβ hβ2

end Scales
end Euler.PacketInductionScales
