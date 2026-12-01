/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Constants.Propagate
import Euler.Breakdown.FiniteLifespan
import Euler.Vorticity.Confinement.Horizons
import Euler.Amplification
import Euler.Amplification.Growth
import Euler.Amplification.Growth.NormalForm
import Euler.Construction.Stage.Geometry.LowBounds
import Euler.LocalTheory.Continuation.BKM.Basic

/-!
# The numbers of the unforced Euler blowup on ℝ³ in the web of constants

## Motivation

The proof of Theorem 1.1 of OpenAI's Euler paper (`EulerPacketInduction.initialDatum_blowup`)
chooses its scales by an existence argument and evaluates none of them. It still states numbers:
the bound `T* ≤ 1` of the lifespan and the base horizon behind it, the radius of a ball that
holds the datum, the exponents and the size ratio of Proposition 4.1, the constant `c` of (4.26),
the constant of the logarithmic bound (6.7), and the budget of the stage costs of §5 with the
room that (5.5) leaves for it. Where the paper writes an absolute constant, Lean has an explicit
value. This module registers these numbers in the web of constants of `Constants.Web`, with the
theorems of the library that link them, so that `propagate_constants` proves what follows from
the proved values and the site shows what depends on what.

## The idea

Each number is a registered constant whose meaning is a statement of this library: a bound for
the lifespan or a horizon, a radius of a ball that contains the support of the datum, the
exponent or the factor of an estimate of Proposition 4.1 for every stage record
`Euler.PacketMovingFrame.PhysicalGeometryData`, the constant of (4.26) for every pair of
solutions of (4.21), the constant of (6.7) for every divergence-free field, or a bound for a
constant or a series of the chosen scales `EulerPacketInduction.constructionScales`. Each link is
a theorem with its input as a real variable. The tags `bounds` sit on the theorems of the library
whose statement is a value (`EulerPacketInduction.lifespan_le_one`,
`EulerPacketInduction.initialDatum_support`,
`Euler.PacketGrowth.scalarODE_slope_uniform_lower_rational`). The other values are stated here:
projections of Proposition 4.1 (`Euler.PacketMovingFrame.PhysicalGeometryData.exists_geometry`),
fields of the scales, and the values of three constants of the library
(`logarithmicGradientConstant_eq`, `neighbor_value`, `gradient_ge`). The propagation at the end of
the module proves the values that follow.

## Main results

The constants, with the values that the library proves:
* `eulerR3.lifespan`: `T* ≤ 1` (`EulerPacketInduction.lifespan_le_one`).
* `eulerR3.packetHorizon`: some packet horizon `S_{j-1}` is at most the value.
* `eulerR3.baseHorizon`: `S_base = 6 J² x₀^(-498) ≤ 1` (`baseHorizon_le_one`).
* `eulerR3.support`: the datum is supported in the closed ball of radius `2`
  (`EulerPacketInduction.initialDatum_support`).
* `eulerR3.growth`: the exponent `b₀ = 1/4` of the growth (4.22) (`growth_quarter`).
* `eulerR3.amplitude`: the exponent of the amplitude bound of Claim 4.
* `eulerR3.early`: the exponent `b = 1/4` of the early suppression (4.12) (`early_quarter`).
* `eulerR3.size`: the size ratio `C = 64 e⁶` of Claim 3 (`size_le`).
* `eulerR3.slope`: the constant `c = 0.6257391613` of (4.26)
  (`Euler.PacketGrowth.scalarODE_slope_uniform_lower_rational`).
* `eulerR3.logGradient`: the constant `120 √2` of (6.7) (`logGradient_le`).
* `eulerR3.neighbor`: the neighbor stability constant `K = 4·10¹⁴/625739` (`neighbor_value`).
* `eulerR3.gradient`: the gradient constant `C_M ≥ 256 e⁶` of (5.4) (`gradient_ge`).
* `eulerR3.geometry`: the geometry constant `K C_F²` of the scales.
* `eulerR3.budget`: the budget `δ ≤ 1/16` of the stage costs (`budget_le_sixteenth`).
* `eulerR3.initialBudget`, `eulerR3.pressureBudget`: bounds for the sums of the increments of the
  initial-gradient and of the pressure-Hessian bounds (5.5) over all stages.
* `eulerR3.firstPressure`: the pressure cost `≤ 1/4` of the first packet (`firstPressure_le`).

The derivations, each for every value of its input:
* `packetHorizon_le`: `S_base ≤ s` gives a packet horizon at most `s`.
* `lifespan_le`: a packet horizon at most `s` gives `T* ≤ s`.
* `amplitude_le`: the growth with exponent `b` gives the amplitude bound with exponent `b`.
* `geometry_ge`: `k ≤ K` and `0 ≤ g ≤ C_M` give `k g² ≤ K C_F²`.
* `budget_le`: `0 < g ≤ K C_F²` gives `δ ≤ 1/(10⁶ g)`.
* `initialBudget_le`, `pressureBudget_le`: `δ ≤ d` gives the sums `2d` and `3d`.

The conditions:
* `eulerR3.exteriorRoom` (`exteriorRoom_le`): the summed initial increments stay at most `1`, the
  room that (5.5) leaves outside the core.
* `eulerR3.pressureRoom` (`pressureRoom_le`): the pressure cost of the first packet and the summed
  pressure increments stay at most `1`, the room of the upper Hessian bound (5.5).

`propagate_constants` at the end of the module proves, in the namespace `Euler.Constants.certified`:
`eulerR3.packetHorizon` at `1`; `eulerR3.amplitude` at `1/4`; `eulerR3.geometry` at
`6818368680 · 10⁹`, rounded down to nine digits; `eulerR3.budget` at `18332831 / (125 · 10³⁰)`,
below `1.5 · 10⁻²⁵`, where the scales record `δ ≤ 1/16`; the two sums at twice and three times
that value; and both conditions, with margins `1` and `3/4` up to `10⁻²⁴`.

## Relations

The constants are those of `Euler.Outline`, `Euler.Breakdown`,
`Euler.Vorticity.Confinement.Horizons`, `Euler.Amplification` (Proposition 4.1),
`Euler.Amplification.Growth.NormalForm` ((4.26)),
`Euler.LocalTheory.Continuation.BKM.Basic` ((6.7)) and `Euler.Construction.Scales` (§5). The factor
`64 e⁶` of `Euler.PacketGeometryLowBounds.goodRatio`, which bounds `C_M` from below, is the size
ratio of Claim 3. No module of the library imports this one.

## What stays open

The scales are chosen by `Classical.choice`, so `J`, `x₀` and `S_base` have no evaluated values
beyond the inequalities of `Euler.PacketInductionScales.Scales`, and nothing here improves on
`T* ≤ 1`. No positive lower bound of `T*` is proved. The exponent `b₀` is `1/4` because
`Euler.PacketGrowth.scalarODE_exp_le` states that value: a larger one needs a new proof of that
lemma, whose helper lemmas are private to its module, and of
`Euler.PacketMovingFrame.physical_target_exponential_lower`. For the same reason `eulerR3.slope`
has no derivation from the certified integral `Core.CertifiedBounds.euler_reduction_integral_lower`,
and the three costs of the heat split behind (6.7) are not registered. The relative estimates of
§4.5 (`Euler.PacketFrameStability.scalarODE_relative_state_consequences`) use the slope constant
`625739/10⁶`, below the proved `0.6257391613`, and `K` is defined from it. The thresholds of the
stage records of Proposition 4.1 (`β ≤ 1/16`, `x_tar ≥ 2`, the smallness `10⁶ K e Θ⁴⁰ ≤ 1`) are
fields of a structure and have no meaning as constants here.
-/

noncomputable section

namespace Euler.Constants

open Set Real
open EulerPacketInduction Euler.PacketBaseGuardScales Euler.PacketMovingFrame
  Euler.PacketInductionScales Euler.PacketLowConstants Euler.PacketSourceScaleChoice
  EulerOrdinarySobolev

/-! ## The lifespan and the horizons -/

register_constant eulerR3.lifespan "the maximal lifespan T* of the smooth solution from the \
  constructed datum u₀" upper := lifespan.duration
register_constant eulerR3.packetHorizon "the horizons of the packets: some packet horizon \
  S_(j-1) of the construction is at most the value" upper
  mono (fun _ _ h hvw ↦ Exists.imp (fun _ hn ↦ hn.trans hvw) h)
  := fun v ↦ ∃ n, (packets n).parent.T ≤ v
register_constant eulerR3.baseHorizon "the base horizon S_base = 6 J² x₀^(-498) of the chosen \
  scales, the time interval of the first packet" upper
  := baseHorizon constructionScales.J constructionScales.X
register_constant eulerR3.support "the radius of a closed ball about the origin that contains \
  the support of the constructed datum u₀" upper
  mono (fun _ _ h hvw ↦ Set.Subset.trans h (Metric.closedBall_subset_closedBall hvw))
  := fun R ↦ tsupport initialDatum.field ⊆ Metric.closedBall 0 R

constant_source eulerR3.lifespan "OpenAI, Theorem 1.1 and (6.6): 0 < T*(u₀) ≤ T∞ ≤ S_base"
constant_source eulerR3.packetHorizon "OpenAI, (5.8) and (6.4): the retained horizons S_j and \
  T∞ = lim t_j ≤ S_base"
constant_source eulerR3.baseHorizon "OpenAI, (5.7): S_base = 2 W_J = 6 J² x₀^(2 - D₀/2), with \
  D₀ = 1000"
constant_source eulerR3.support "OpenAI, §6.1: the supports of the initial increments lie in a \
  fixed ball"

attribute [bounds eulerR3.lifespan] lifespan_le_one
attribute [bounds eulerR3.support] initialDatum_support

/-- `S_base ≤ 1`: the chosen scales make the base horizon at most one
(`Euler.PacketInductionScales.Scales.time_small`). -/
@[bounds eulerR3.baseHorizon] theorem baseHorizon_le_one :
    baseHorizon constructionScales.J constructionScales.X ≤ 1 :=
  constructionScales.time_small

/-- **A packet horizon from the base horizon.** If `S_base ≤ s`, the horizon of the first packet
is at most `s`, since every stage lives inside the base horizon
(`EulerPacketInduction.Stage.horizon_le`). -/
@[derives eulerR3.packetHorizon] theorem packetHorizon_le (s : ℝ)
    (hs : baseHorizon constructionScales.J constructionScales.X ≤ s) :
    ∃ n, (packets n).parent.T ≤ s :=
  ⟨0, (packets 0).horizon_le.trans hs⟩

/-- **The lifespan from a packet horizon.** If some packet horizon is at most `s`, then
`T* ≤ s`: the lifespan is at most every packet horizon
(`EulerPacketInduction.lifespan_le_packet_horizon`), the analogue of `T*(u₀) ≤ T∞` in (6.6). -/
@[derives eulerR3.lifespan] theorem lifespan_le (s : ℝ) (hs : ∃ n, (packets n).parent.T ≤ s) :
    lifespan.duration ≤ s :=
  hs.elim fun n hn ↦ (lifespan_le_packet_horizon n).trans hn

/-! ## Proposition 4.1 -/

register_constant eulerR3.growth "the exponent b₀ of the growth (4.22) up to the target: \
  s₀ exp(b₀/√β) ≤ 4 Θ A_tar for every stage of Proposition 4.1" lower
  mono (fun _ _ h hwv α D ↦ (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (div_le_div_of_nonneg_right hwv D.sigma_pos.le)) D.ray_scale_pos.le).trans (h α D))
  := fun b ↦ ∀ (α : Type) (D : PhysicalGeometryData α),
    D.s₀ * exp (b / D.σ) ≤ 4 * D.Θ * D.targetSize
register_constant eulerR3.amplitude "the exponent b of the bound α ≤ (4 Θ δ h_child / s₀) \
  exp(-b/√β) on the amplitude of the packet, Claim 4 of Proposition 4.1" lower
  mono (fun _ _ h hwv α D ↦ (h α D).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (neg_le_neg (div_le_div_of_nonneg_right hwv D.sigma_pos.le)))
    (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (zero_le_one.trans D.one_le_Theta)) D.delta_nonneg) D.child_nonneg) D.ray_scale_pos.le)))
  := fun b ↦ ∀ (α : Type) (D : PhysicalGeometryData α),
    D.amplitude ≤ 4 * D.Θ * D.δ * D.hchild / D.s₀ * exp (-(b / D.σ))
register_constant eulerR3.early "the exponent b of the early suppression (4.12): \
  |m||v|/A_tar ≤ 8232 e⁹ Θ⁵ exp(-b/√β) for 0 ≤ τ ≤ 1, at every label of every stage" lower
  mono (fun _ _ h hwv α D ξ τ hτ ↦ (h α D ξ τ hτ).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hwv D.sigma_pos.le)))
    (mul_nonneg earlyPrefactor_pos.le (pow_nonneg (zero_le_one.trans D.one_le_Theta) 5))))
  := fun b ↦ ∀ (α : Type) (D : PhysicalGeometryData α) (ξ : α) (τ : ℝ), τ ∈ Icc 0 1 →
    D.size ξ τ / D.targetSize ≤ earlyPrefactor * D.Θ ^ 5 * exp (-(b / D.σ))
register_constant eulerR3.size "the size ratio C of Claim 3 of Proposition 4.1: |m||v| ≤ C A_tar \
  for τ ≥ 1, at every label of every stage" upper
  mono (fun _ _ h hvw α D ξ τ hτ ↦ (h α D ξ τ hτ).trans
    (mul_le_mul_of_nonneg_right hvw (mul_nonneg (norm_nonneg _) (norm_nonneg _))))
  := fun C ↦ ∀ (α : Type) (D : PhysicalGeometryData α) (ξ : α) (τ : ℝ), τ ∈ Icc 1 D.H →
    D.size ξ τ ≤ C * D.targetSize
register_constant eulerR3.slope "the constant c of (4.26): the solution V_λ of (4.21) with \
  slope λ ≥ 0 has V_λ ≥ c (1 + λ) V₀ after scaled time one" lower
  mono (by
    intro v w h hwv ε F F₁ Z Z₁ hF hZ hfluxF hfluxZ lam hε hεs hlam hF0 hF₁0 hZ0 hZ₁0 t ht
    have hpos := Euler.PacketGrowth.scalarODE_global_positive hF hfluxF hF0 hF₁0.ge t
      (zero_le_one.trans ht)
    have hm : 0 ≤ (1 + lam) * F t := mul_nonneg (by linarith) hpos.le
    have hv := h hF hZ hfluxF hfluxZ hε hεs hlam hF0 hF₁0 hZ0 hZ₁0 t ht
    nlinarith [mul_le_mul_of_nonneg_right hwv hm])
  := fun c ↦ ∀ {ε : ℝ} {F F₁ Z Z₁ : ℝ → ℝ},
    (∀ t : ℝ, 0 ≤ t → HasDerivAt F (F₁ t) t) → (∀ t : ℝ, 0 ≤ t → HasDerivAt Z (Z₁ t) t) →
    (∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * F₁ s)
      (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * F t) t) →
    (∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * Z₁ s)
      (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * Z t) t) →
    ∀ {lam : ℝ}, 0 < ε → ε ≤ 1 / 4 → 0 ≤ lam → F 0 = 1 → F₁ 0 = 0 → Z 0 = 1 → Z₁ 0 = lam →
      ∀ t : ℝ, 1 ≤ t → c * (1 + lam) * F t ≤ Z t

constant_source eulerR3.growth "OpenAI, (4.22): V_λ(x = 1) ≥ exp(b₀/√β) for a positive \
  constant b₀"
constant_source eulerR3.amplitude "OpenAI, Proposition 4.1, Claim 4: α ≤ P^c exp(-b x_prev)"
constant_source eulerR3.early "OpenAI, (4.12): |m||v|/A_tar ≤ K_h^c Θ^c ε^(-c) exp(-b x_prev) \
  for an absolute constant b > 0"
constant_source eulerR3.size "OpenAI, Proposition 4.1, Claim 3: |m||v|/A_tar ≤ C for τ ≥ 1"
constant_source eulerR3.slope "OpenAI, (4.26): V_λ = V₀ (1 + λ I) with I(1) ≥ c > 0"

attribute [bounds eulerR3.slope] Euler.PacketGrowth.scalarODE_slope_uniform_lower_rational

/-- **The growth (4.22) with `b₀ = 1/4`.** Every stage record `D` of Proposition 4.1 has
`s₀ exp((1/4)/√β) ≤ 4 Θ A_tar`: the field `target_growth` of the conclusions of
`Euler.PacketMovingFrame.PhysicalGeometryData.exists_geometry`. -/
@[bounds eulerR3.growth] theorem growth_quarter : eulerR3.growth.holds (1 / 4) := fun _ D ↦ by
  obtain ⟨_, _, _, _, J⟩ := D.exists_geometry
  rw [div_div]
  exact J.target_growth

/-- **The early suppression (4.12) with `b = 1/4`.** At every label of every stage record `D`
of Proposition 4.1 and every `τ ∈ [0, 1]`, `|r||w|/A_tar ≤ 8232 e⁹ Θ⁵ exp(-(1/4)/√β)`: the field
`early_size` of the conclusions of `exists_geometry`. -/
@[bounds eulerR3.early] theorem early_quarter : eulerR3.early.holds (1 / 4) :=
  fun _ D ξ τ hτ ↦ by
    obtain ⟨_, _, _, _, J⟩ := D.exists_geometry
    rw [div_div]
    exact J.early_size ξ τ hτ

/-- **The size ratio of Claim 3 with `C = 64 e⁶`.** At every label of every stage record `D` of
Proposition 4.1 and every `τ ∈ [1, H]`, `|r||w| ≤ 64 e⁶ A_tar`: the field `horizon_size` of the
conclusions of `exists_geometry`. -/
@[bounds eulerR3.size] theorem size_le : eulerR3.size.holds (64 * exp 6) := fun _ D ξ τ hτ ↦ by
  obtain ⟨_, _, _, _, J⟩ := D.exists_geometry
  exact J.horizon_size ξ τ hτ

/-- **The amplitude bound from the growth.** If every stage has `s₀ exp(b/√β) ≤ 4 Θ A_tar`, then
every stage has `α ≤ (4 Θ δ h_child / s₀) exp(-b/√β)`, because `α = δ h_child / A_tar` (4.13)
(`Euler.PacketMovingFrame.ratio_bound_from_target_growth`). At `b = 1/4` this is the field
`amplitude_exponential` of the conclusions of `exists_geometry`. -/
@[derives eulerR3.amplitude] theorem amplitude_le (b : ℝ) (hb : eulerR3.growth.holds b) :
    eulerR3.amplitude.holds b := fun α D ↦ by
  obtain ⟨-, h⟩ := ratio_bound_from_target_growth D.ray_scale_pos
    (zero_lt_one.trans_le D.one_le_Theta) (mul_nonneg D.delta_nonneg D.child_nonneg) le_rfl
    (hb α D)
  calc D.amplitude = D.δ * D.hchild / D.targetSize := rfl
    _ ≤ 4 * D.Θ * (D.δ * D.hchild) / D.s₀ * exp (-(b / D.σ)) := h
    _ = 4 * D.Θ * D.δ * D.hchild / D.s₀ * exp (-(b / D.σ)) := by ring

/-! ## The logarithmic gradient bound (6.7) -/

register_constant eulerR3.logGradient "the constant K of the logarithmic gradient bound (6.7): \
  ‖∇u‖ ≤ K (1 + ‖u‖_L² + ‖curl u‖_∞ log(e + ‖u‖_H³)) for divergence-free smooth L² fields u" upper
  mono (fun _ _ h hvw A hdiv W hW x ↦ (h A hdiv W hW x).trans (mul_le_mul_of_nonneg_right hvw
    (add_nonneg (add_nonneg zero_le_one (norm_nonneg _)) (mul_nonneg ((norm_nonneg _).trans (hW 0))
      (log_nonneg ((one_le_exp zero_le_one).trans
        (le_add_of_nonneg_right (tensorNorm_nonneg 3 A))))))))
  := fun K ↦ ∀ A : EulerLpTranslation.SmoothL2Field (EuclideanSpace ℝ (Fin 3)),
    (∀ y, EulerSmoothLimit.divergence A.field y = 0) → ∀ W : ℝ,
    (∀ y, ‖EulerMeanCutoffCurl.vectorCurl A.field y‖ ≤ W) → ∀ x,
      ‖fderiv ℝ A.field x‖ ≤ K * (1 + ‖A.toLp‖ + W * log (exp 1 + tensorNorm 3 A))

constant_source eulerR3.logGradient "OpenAI, (6.7): ‖∇u‖_∞ ≤ C [1 + ‖u₀‖₂ + ‖ω‖_∞ \
  log(e + ‖u‖_H³)]"

/-- The constant of (6.7) in Lean is `120 √2`: `EulerOrdinarySobolev.logarithmicGradientConstant`
is `12` times the largest of the three costs of the heat split, and the middle cost
`5 · 2^(3/2) = 10 √2` is at least the low cost `√(8 π^(-3/2) 2^(3/2))` and `3`. -/
theorem logarithmicGradientConstant_eq : logarithmicGradientConstant = 120 * √2 := by
  have h2 : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * √2 := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, rpow_add (by norm_num), rpow_one,
      sqrt_eq_rpow]
  have hs : (1 : ℝ) ≤ √2 := one_le_sqrt.mpr (by norm_num)
  have hs2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hmiddle : Euler.WholeSpaceGaussian.middleCost = 10 * √2 := by
    unfold Euler.WholeSpaceGaussian.middleCost
    rw [h2]
    ring
  have hlow : Euler.WholeSpaceGaussian.lowCost ≤ 10 * √2 := by
    unfold Euler.WholeSpaceGaussian.lowCost Euler.WholeSpaceGaussian.normalization
    have hp0 : 0 ≤ (π * 1) ^ (-(3 : ℝ) / 2) := rpow_nonneg (by positivity) _
    have hp1 : (π * 1) ^ (-(3 : ℝ) / 2) ≤ 1 :=
      rpow_le_one_of_one_le_of_nonpos (by linarith [pi_gt_three]) (by norm_num)
    rw [h2, sqrt_le_iff]
    constructor
    · positivity
    · nlinarith [mul_le_mul_of_nonneg_right hp1 (by positivity : (0 : ℝ) ≤ 8 * (2 * √2))]
  unfold logarithmicGradientConstant Euler.WholeSpaceGaussian.splitCost
  rw [hmiddle, max_eq_left (by linarith : (3 : ℝ) ≤ 10 * √2), max_eq_right hlow]
  ring

/-- **The bound (6.7) with `K = 120 √2`**: `EulerOrdinarySobolev.logarithmic_gradient_bound`
with the value of its constant. -/
@[bounds eulerR3.logGradient] theorem logGradient_le : eulerR3.logGradient.holds (120 * √2) :=
  eulerR3.logGradient.mono logarithmicGradientConstant _ logarithmic_gradient_bound
    logarithmicGradientConstant_eq.le

/-! ## The budget of the scales and the rooms of (5.5) -/

register_constant eulerR3.neighbor "the neighbor stability constant K of Proposition 4.1, \
  the factor of e Θ²⁹ in the relative estimates of §4.5" lower := neighborStabilityConstant
register_constant eulerR3.gradient "the gradient constant C_M of the bounds (5.4), \
  ‖M_i‖ ≤ C_M h_i" lower := gradientConstant
register_constant eulerR3.geometry "the geometry constant K C_F² of the scales, with \
  C_F = √(C_M² + C_H)" lower := geometryConstant
register_constant eulerR3.budget "the budget δ that bounds every small series of stage costs of \
  the chosen scales" upper := constructionScales.δ
register_constant eulerR3.initialBudget "a bound for the sum over all stages of the increments of \
  the initial-gradient bounds (5.5), the costs (5.15) and the k^(-1/4) remainders" upper
  mono (fun _ _ h hvw ↦ ⟨h.nonneg, h.summable, h.total_le.trans hvw⟩)
  := fun v ↦ SmallSeries (initialIncrement constructionScales.J constructionScales.X) v
register_constant eulerR3.pressureBudget "a bound for the sum over all stages of the increments \
  of the upper pressure-Hessian bound (5.5), the costs (5.15) and (5.16) and the remainders" upper
  mono (fun _ _ h hvw ↦ ⟨h.nonneg, h.summable, h.total_le.trans hvw⟩)
  := fun v ↦ SmallSeries (pressureIncrement constructionScales.J constructionScales.X) v
register_constant eulerR3.firstPressure "the pressure cost of the first packet of the chosen \
  scales" upper := Euler.BaseDatum.initialPressureCost constructionScales.D constructionScales.X
register_condition eulerR3.exteriorRoom "the summed initial increments stay at most 1, the room \
  that the initial-gradient bound (5.5) leaves outside the core"
  := ∑' n, initialIncrement constructionScales.J constructionScales.X n ≤ 1
register_condition eulerR3.pressureRoom "the pressure cost of the first packet and the summed \
  pressure increments stay at most 1, the room of the upper Hessian bound (5.5)"
  := Euler.BaseDatum.initialPressureCost constructionScales.D constructionScales.X +
    ∑' n, pressureIncrement constructionScales.J constructionScales.X n ≤ 1

constant_source eulerR3.neighbor "OpenAI, (4.28): V/V_λ = 1 + O(e∗ Θ²⁹)"
constant_source eulerR3.gradient "OpenAI, (5.4): ‖M_i‖ ≤ C_M h_i, with C_M chosen above the \
  constant C of Claim 3"
constant_source eulerR3.budget "OpenAI, §5.5: the sums of the stage costs can be made as small as \
  prescribed by choosing x₀ last"
constant_source eulerR3.initialBudget "OpenAI, (5.5) and (5.15)"
constant_source eulerR3.pressureBudget "OpenAI, (5.5), (5.15) and (5.16)"
constant_source eulerR3.firstPressure "OpenAI, §5.6: the first packet over the base flow"

/-- `K = 4·10⁸ · 10⁶/625739`, the value of `Euler.PacketMovingFrame.neighborStabilityConstant`. -/
@[bounds eulerR3.neighbor] theorem neighbor_value :
    (400000000 * (1000000 / 625739) : ℝ) ≤ neighborStabilityConstant :=
  le_rfl

/-- `C_M ≥ 256 e⁶`: the gradient constant is at least `4 goodRatio`
(`Euler.PacketLowConstants.gradient_properties`), and
`Euler.PacketGeometryLowBounds.goodRatio = cutoffBound · 64 e⁶` with `cutoffBound ≥ 1`. -/
@[bounds eulerR3.gradient] theorem gradient_ge : 256 * exp 6 ≤ gradientConstant := by
  have h := gradient_properties.2.2
  have hc : 1 ≤ Euler.PacketGeometryLowBounds.cutoffBound := by
    unfold Euler.PacketGeometryLowBounds.cutoffBound
    have := pow_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 9)
      Euler.GevreyCutoff.rawBump_pos_zero.le) 3
    linarith
  unfold Euler.PacketGeometryLowBounds.goodRatio at h
  nlinarith [mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ 64 * exp 6)]

/-- `δ ≤ 1/16`: the field `delta_small` of the chosen scales. -/
@[bounds eulerR3.budget] theorem budget_le_sixteenth : constructionScales.δ ≤ 1 / 16 :=
  constructionScales.delta_small

/-- The pressure cost of the first packet is at most `1/4`: the field `pressure_small` of the
guards of the first packet. -/
@[bounds eulerR3.firstPressure] theorem firstPressure_le :
    Euler.BaseDatum.initialPressureCost constructionScales.D constructionScales.X ≤ 1 / 4 :=
  constructionScales.first.pressure_small

/-- **The geometry constant from `K` and `C_M`.** If `k ≤ K` and `0 ≤ g ≤ C_M`, then
`k g² ≤ K C_F²`, because `C_M ≤ C_F` (`Euler.PacketLowConstants.frame_properties`). -/
@[derives eulerR3.geometry] theorem geometry_ge (k g : ℝ) (hk : k ≤ neighborStabilityConstant)
    (hg : g ≤ gradientConstant) (hg0 : 0 ≤ g) : k * g ^ 2 ≤ geometryConstant := by
  have hK : 0 ≤ neighborStabilityConstant := by
    unfold neighborStabilityConstant
    norm_num
  have hF : g ^ 2 ≤ frameConstant ^ 2 :=
    pow_le_pow_left₀ hg0 (hg.trans frame_properties.2.1) 2
  unfold geometryConstant
  nlinarith [mul_le_mul_of_nonneg_left hF hK, mul_le_mul_of_nonneg_right hk (sq_nonneg g)]

/-- **The budget from the geometry constant.** If `0 < g ≤ K C_F²`, then `δ ≤ 1/(10⁶ g)`: the
scales record `10⁶ K C_F² δ ≤ 1` (`Euler.PacketInductionScales.Scales.delta_geometry`). -/
@[derives eulerR3.budget] theorem budget_le (g : ℝ) (hg : g ≤ geometryConstant) (hg0 : 0 < g) :
    constructionScales.δ ≤ 1 / (1000000 * g) := by
  have h := constructionScales.delta_geometry
  rw [le_div_iff₀ (mul_pos (by norm_num) hg0)]
  rcases le_or_gt 0 constructionScales.δ with hδ | hδ
  · nlinarith [mul_le_mul_of_nonneg_right hg hδ]
  · nlinarith

/-- **The sum of the initial increments from the budget.** If `δ ≤ d`, the increments of the
initial-gradient bounds sum to at most `2d` (`Euler.PacketInductionScales.Scales.initial_series`).
-/
@[derives eulerR3.initialBudget] theorem initialBudget_le (d : ℝ)
    (hd : constructionScales.δ ≤ d) :
    SmallSeries (initialIncrement constructionScales.J constructionScales.X) (2 * d) :=
  eulerR3.initialBudget.mono _ _ constructionScales.initial_series (by linarith)

/-- **The sum of the pressure increments from the budget.** If `δ ≤ d`, the increments of the
upper Hessian bound sum to at most `3d` (`Euler.PacketInductionScales.Scales.pressure_series`). -/
@[derives eulerR3.pressureBudget] theorem pressureBudget_le (d : ℝ)
    (hd : constructionScales.δ ≤ d) :
    SmallSeries (pressureIncrement constructionScales.J constructionScales.X) (3 * d) :=
  eulerR3.pressureBudget.mono _ _ constructionScales.pressure_series (by linarith)

/-- **The room outside the core.** If the initial increments sum to at most `b ≤ 1`, their sum is
at most `1`, the room that the initial-gradient bound (5.5) leaves.
`EulerPacketInduction.Stage.next_localized` needs this room for the partial sums and gets it from
`δ ≤ 1/16`. -/
@[closes eulerR3.exteriorRoom] theorem exteriorRoom_le (b : ℝ)
    (hb : SmallSeries (initialIncrement constructionScales.J constructionScales.X) b)
    (h : b ≤ 1) : ∑' n, initialIncrement constructionScales.J constructionScales.X n ≤ 1 :=
  hb.total_le.trans h

/-- **The room of the upper Hessian bound.** If the pressure cost of the first packet is at most
`p`, the pressure increments sum to at most `q`, and `p + q ≤ 1`, the two together stay at most
`1`, the room of the bound `λ_max(H) ≤ K_B + 1` of (5.5).
`EulerPacketInduction.Stage.next_localized` needs this room for the partial sums and gets it from
`δ ≤ 1/16` and the bound `1/4` of the first packet. -/
@[closes eulerR3.pressureRoom] theorem pressureRoom_le (p q : ℝ)
    (hp : Euler.BaseDatum.initialPressureCost constructionScales.D constructionScales.X ≤ p)
    (hq : SmallSeries (pressureIncrement constructionScales.J constructionScales.X) q)
    (h : p + q ≤ 1) :
    Euler.BaseDatum.initialPressureCost constructionScales.D constructionScales.X +
      ∑' n, pressureIncrement constructionScales.J constructionScales.X n ≤ 1 := by
  linarith [hq.total_le]

propagate_constants

end Euler.Constants
