/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/InductiveActivationClock.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Amplification.PhysicalAmplificationCrossing
public import Euler.Torus.Limit.TerminalVorticityTransfer
public import Euler.Torus.Schedule.InductionScales

/-!
# The clock of the activation times and the divergence of the vorticity integral

A wave with coupling ratio `L⁻²` grows at rate `r = √(2σν)`, and its crossing has clock time
`r (t - t₀) ≥ 2 L²`. `TorusEuler.curlIntegral_eq_top_of_inductive_physical_crossings` deduces: the
integral over `[0, T)` of the sup norm of `curl u` is infinite if
`‖curl (u t) 0‖ ≥ c μ^(1/8) - B μ^(1/32) - B` on `[activation (j+2), activation (j+3))` for large
`j`, where `μ = freq (j+1)`. The bounds for the strength `σ`, the coupling `ν` and the crossings are
hypotheses. `Euler.Torus.Limit.InductiveStages` applies it to the limit of the stages.

## Motivation

Corollary 8.3 of the paper says that the time integral of the sup norm of the vorticity is
infinite. The paper quotes the Beale, Kato and Majda criterion for this. The library proves it
from the construction instead, and for that it must know how long the interval between two
consecutive activation times is, compared with the vorticity at the origin on that interval. This
module derives the two bounds for the growth rate of a wave in item 2 of the proof of Theorem 7.1
(Section 7.2), the lower bound for the time of a crossing in the clock of its wave, and from them
the divergence of the vorticity integral in Theorem 1.1.
Question `euler-singular-time` of the site.

## The idea

Number the waves as the paper does, and let wave `j` be the current one on `[t_j, t_{j+1})`. Put
`μ = λ_{j-1}`, the frequency of the preceding wave, and `L_j = 4 log λ_{j+1}`. The wave grows at
the rate `r = √(2σν)`, where `σ` is the strength of the preceding wave and `ν` the first coupling
at `t_j`. The bounds `c μ^(1/4) ≤ σ ≤ C μ^(1/4) L_j²` and `π ≤ ν ≤ 4π` of (7.3) give
`√(2cπ) μ^(1/8) ≤ r ≤ √(8Cπ) μ^(1/8) L_j`. The time `t_{j+1}` is a crossing of wave `j`. A crossing
lies after the turning time of the reference solution, which is at least `2/ε` in the clock
`r (t - t_j)`, and `ε = L_j⁻²`. So `r (t_{j+1} - t_j) ≥ 2 L_j²`. On the same interval the vorticity
at the origin is at least `c μ^(1/8)` up to lower order terms. The factor `μ^(1/8)` cancels: the
interval contributes at least a fixed multiple of `L_j` to the integral, and `L_j → ∞`.

## Main results

* **lemma** `TorusEuler.activationGrowthRate_bounds`: for real numbers with `μ > 0`, `L ≥ 0`,
  `c, C > 0`: if `c μ^(1/4) ≤ σ ≤ C μ^(1/4) L²` and `π ≤ ν ≤ 4π`, then
  `√(2cπ) μ^(1/8) ≤ √(2σν) ≤ √(8Cπ) μ^(1/8) L`.
* **lemma** `TorusEuler.crossingHorizon_eq_of_gains`: for `L > 0` and `640 L ≤ L'`, the right end
  `2/√(ε ε')` of the bracket in which the crossing is searched equals `2 L L'` when `ε = L⁻²` and
  `ε' = L'⁻²`.
* **family**
`TorusEuler.MovingWaveVector.PhysicalAmplification.GrowingCrossing.normalized_delay_lower_of_gains`:
  for every growing crossing of a physical amplification that starts at `t₀` with the ratio
  `L⁻²` of its couplings, `2 L² ≤ r (t_cross - t₀)`.
* **family** `TorusEuler.curlIntegral_eq_top_of_inductive_physical_crossings`: let `u` have `C¹`
  time slices on `[0, T)`, let the activation times be nondecreasing, below `T` and nonnegative
  from some index on, and let the frequencies tend to infinity. If for all large `j` the strength
  and coupling bounds of (7.3) hold, the time `t_{j+3}` is the crossing of a growing crossing that
  starts at `t_{j+2}` with these data, and
  `|curl u(t, 0)| ≥ c λ_{j+1}^(1/8) - B λ_{j+1}^(1/32) - B` on `[t_{j+2}, t_{j+3})`, then the
  integral over `[0, T)` of the sup norm of `curl u` is infinite.

## Relations

The last theorem is `TorusEuler.curlIntegral_eq_top_of_activation_bounds_with_errors`
(`Euler.Torus.Limit.TerminalCurlIntegral`) with its two clock hypotheses supplied by the first and
the third result. The ratio `TorusEuler.couplingRatioOfGain` and its step identity are in
`Euler.Torus.Schedule.InductionScales`; the records of a physical amplification and of a growing
crossing are in `Euler.Torus.Amplification.PhysicalAmplification` and
`Euler.Torus.Amplification.PhysicalAmplificationCrossing`.
`TorusEuler.exists_theorem11Witness_of_inductiveEulerStages`
(`Euler.Torus.Limit.InductiveStages`) applies the last theorem to the limit of the
stages. `activationGrowthRate_bounds` is also used for the choice of a later wave
(`Euler.Torus.Amplification.LaterPhysicalAmplification`, with `crossingHorizon_eq_of_gains`) and
for the bound of the switch (`Euler.Torus.Induction.WaveSwitchBound`).

## What stays open

The lower bound for the vorticity at the origin, the bounds (7.3) and the crossings are
hypotheses of the last theorem. `Euler.Torus.Limit.InductiveVorticityBounds` proves the first,
and the stage records of `Euler.Torus.Limit.InductiveStages` carry the other two. The
theorem gives no rate of divergence of the integral. It does not use the Beale, Kato and Majda
criterion, and the library does not prove that criterion.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TorusEuler

open AmplificationCrossing (crossingHorizon)
open MovingWaveVector (amplificationGrowthRate amplificationGrowthRate_sq)

/-- The strength bounds at the preceding crossing and the cumulative first
coupling bound give both normalized rates in item 2 of Theorem 7.1.

For real numbers with `μ > 0`, `L ≥ 0`, `c > 0` and `C > 0`: if
`c μ^(1/4) ≤ σ ≤ C μ^(1/4) L²` and `π ≤ ν ≤ 4π`, then the growth rate `r = √(2σν)` satisfies
`√(2cπ) μ^(1/8) ≤ r ≤ √(8Cπ) μ^(1/8) L`. The upper bound is the speed bound in the direct proof
of the divergence of the vorticity integral, and both bounds place the crossing of a later wave
in its time window. The proof multiplies the bounds for `σ` and `ν` and compares squares. -/
theorem activationGrowthRate_bounds {μ L σ ν c C : ℝ}
    (hμ : 0 < μ) (hL : 0 ≤ L) (hc : 0 < c) (hC : 0 < C)
    (hσlo : c * μ ^ (1 / 4 : ℝ) ≤ σ) (hσhi : σ ≤ C * μ ^ (1 / 4 : ℝ) * L ^ 2)
    (hνlo : Real.pi ≤ ν) (hνhi : ν ≤ 4 * Real.pi) :
    Real.sqrt (2 * c * Real.pi) * μ ^ (1 / 8 : ℝ) ≤ amplificationGrowthRate σ ν ∧
      amplificationGrowthRate σ ν ≤ Real.sqrt (8 * C * Real.pi) * μ ^ (1 / 8 : ℝ) * L := by
  have hσ := (mul_pos hc (Real.rpow_pos_of_pos hμ _)).trans_le hσlo
  have hν := Real.pi_pos.trans_le hνlo
  have hp : (μ ^ (1 / 8 : ℝ)) ^ 2 = μ ^ (1 / 4 : ℝ) := by
    rw [pow_two, ← Real.rpow_add hμ]
    norm_num
  have hlo : 2 * c * Real.pi * μ ^ (1 / 4 : ℝ) ≤ 2 * σ * ν := by
    calc
      _ = 2 * ((c * μ ^ (1 / 4 : ℝ)) * Real.pi) := by ring
      _ ≤ 2 * (σ * ν) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hσlo hνlo Real.pi_pos.le hσ.le) (by norm_num)
      _ = _ := by ring
  have hhi : 2 * σ * ν ≤ (8 * C * Real.pi) * μ ^ (1 / 4 : ℝ) * L ^ 2 := by
    calc
      _ = 2 * (σ * ν) := by ring
      _ ≤ 2 * ((C * μ ^ (1 / 4 : ℝ) * L ^ 2) * (4 * Real.pi)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hσhi hνhi hν.le
          (by positivity [Real.rpow_pos_of_pos hμ (1 / 4 : ℝ)])) (by norm_num)
      _ = _ := by ring
  have hrnonneg : 0 ≤ amplificationGrowthRate σ ν := Real.sqrt_nonneg _
  constructor
  · apply le_of_sq_le_sq _ hrnonneg
    rw [mul_pow, Real.sq_sqrt (by positivity), hp, amplificationGrowthRate_sq hσ hν]
    exact hlo
  · apply le_of_sq_le_sq _ (by positivity [Real.rpow_pos_of_pos hμ (1 / 8 : ℝ)])
    rw [amplificationGrowthRate_sq hσ hν, mul_pow, mul_pow, Real.sq_sqrt (by positivity), hp]
    exact hhi

/-- The normalized right crossing bracket is the product of the two
successive logarithmic gains, multiplied by two.

For `L > 0` and `640 L ≤ LNext`, the horizon `2/√(ε ε')` with the ratios `ε = L⁻²` and
`ε' = LNext⁻²` equals `2 L LNext`. The horizon is the right end, in the clock of the wave, of the
bracket in which the crossing is searched; `exists_frequencySchedule_laterPhysicalWindow` uses the
identity to fit the bracket into the time window of a later wave. The proof is the identity
`(ε ε')^(-1/2) = L LNext` of `couplingRatioOfGain_step`. -/
theorem crossingHorizon_eq_of_gains {L LNext : ℝ} (hL : 0 < L) (hstep : 640 * L ≤ LNext) :
    crossingHorizon (couplingRatioOfGain L) (couplingRatioOfGain LNext) = 2 * (L * LNext) := by
  have hprod : 0 ≤ couplingRatioOfGain L * couplingRatioOfGain LNext := by
    unfold couplingRatioOfGain
    positivity
  rw [crossingHorizon, div_eq_mul_inv, ← (couplingRatioOfGain_step hL hstep).2.2.1,
    show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hprod, ← Real.sqrt_eq_rpow]

namespace MovingWaveVector.PhysicalAmplification

variable {I : Set ℝ} {t₀ T scale Ustar : ℝ} (w : PhysicalAmplification I t₀)

/-- Any crossing in the physical bracket occurs after the lower
normalized clock bound.

Let `w` be a physical amplification that starts at `t₀`, with growth rate `w.rate` and with the
ratio `w.ratio = L⁻²` of its two couplings at `t₀`. For every growing crossing `d` of `w`,
`2 L² ≤ w.rate * (d.crossing - t₀)`. This is the lower bound for the length of the interval
between two activation times in `curlIntegral_eq_top_of_inductive_physical_crossings`. The proof:
the record of a growing crossing places the crossing after the clock time of the turning time
of the reference solution, and that turning time is at least `2 / w.ratio`. -/
theorem GrowingCrossing.normalized_delay_lower_of_gains {L next : ℝ}
    (d : w.GrowingCrossing T scale Ustar next) (hratio : w.ratio = couplingRatioOfGain L) :
    2 * L ^ 2 ≤ w.rate * (d.crossing - t₀) := by
  have hl : d.referenceTurn / w.rate ≤ d.crossing - t₀ := by
    have h := d.crossing_in_bracket.1
    unfold clock at h
    linarith only [h]
  have hlow : 2 / w.ratio ≤ (d.crossing - t₀) * w.rate :=
    d.turning_bounds.1.trans ((div_le_iff₀ w.rate_pos).mp hl)
  rwa [hratio, couplingRatioOfGain, div_inv_eq_mul, mul_comm (d.crossing - t₀)] at hlow

end MovingWaveVector.PhysicalAmplification

open MovingWaveVector (PhysicalAmplification)

/-- The actual physical crossings give the time weights needed to integrate
the central curl lower bound. At index `j` the current wave is `j + 2`,
and this integral uses gain `L_{j+2}`.

The hypotheses: every `u t` with `t ∈ [0, T)` is of class `C¹`; `freq → ∞`; the times
`activation j` are nondecreasing and below `T`; and three conditions hold for all large `j`.
First, the strength bounds `cStrength * freq (j+1)^(1/4) ≤ σ j` and
`σ j ≤ CStrength * freq (j+1)^(1/4) * (4 log (freq (j+3)))²`, and `π ≤ ν j ≤ 4π`.
Second, there are a physical amplification that starts at `activation (j+2)` with initial
strength `σ j`, first coupling `ν j` and ratio `(4 log (freq (j+3)))⁻²`, and a growing crossing of
it whose crossing time is `activation (j+3)`.
Third, `0 ≤ activation (j+2)`, and
`c * freq (j+1)^(1/8) - B * freq (j+1)^(1/32) - B ≤ ‖curl (u t) 0‖` for all
`t ∈ [activation (j+2), activation (j+3))`.

The conclusion: the integral over `[0, T)` of the essential supremum of `curl (u t)` over the
cell is infinite. `exists_theorem11Witness_of_inductiveEulerStages` applies it to the limit of the
stages; it replaces the Beale, Kato and Majda criterion that the paper quotes in Corollary 8.3.
The proof feeds `curlIntegral_eq_top_of_activation_bounds_with_errors` with the clock bound
`2 L² ≤ r (t_{j+3} - t_{j+2})` of `normalized_delay_lower_of_gains` and the upper bound for the
rate `r` of `activationGrowthRate_bounds`. -/
theorem curlIntegral_eq_top_of_inductive_physical_crossings
    {T c B cStrength CStrength : ℝ} {u : Velocity} {activation freq σ ν : ℕ → ℝ}
    (hc : 0 < c) (hcStrength : 0 < cStrength) (hCStrength : 0 < CStrength)
    (hfreq : Tendsto freq atTop atTop) (hmono : Monotone activation)
    (hbefore : ∀ j, activation j < T)
    (hsmooth : ∀ t ∈ Ico 0 T, ContDiff ℝ 1 (u t))
    (hσ : ∀ᶠ j : ℕ in atTop,
      cStrength * freq (j + 1) ^ (1 / 4 : ℝ) ≤ σ j ∧
        σ j ≤ CStrength * freq (j + 1) ^ (1 / 4 : ℝ) *
          (4 * Real.log (freq (j + 3))) ^ 2)
    (hν : ∀ᶠ j : ℕ in atTop, Real.pi ≤ ν j ∧ ν j ≤ 4 * Real.pi)
    (hcrossings : ∀ᶠ j : ℕ in atTop,
      ∃ (I : Set ℝ) (window : ℝ) (w : PhysicalAmplification I (activation (j + 2)))
        (d : w.GrowingCrossing window (freq (j + 2)) (freq (j + 2) ^ (-3 / 4 : ℝ))
          (couplingRatioOfGain (4 * Real.log (freq (j + 4))))),
        d.crossing = activation (j + 3) ∧
        w.initialStrength = σ j ∧ w.firstCoupling = ν j ∧
        w.ratio = couplingRatioOfGain (4 * Real.log (freq (j + 3))))
    (hcurl : ∀ᶠ j : ℕ in atTop, 0 ≤ activation (j + 2) ∧
      ∀ t ∈ Ico (activation (j + 2)) (activation (j + 3)),
        c * freq (j + 1) ^ (1 / 8 : ℝ) - B * freq (j + 1) ^ (1 / 32 : ℝ) - B ≤
          ‖curl (u t) 0‖) :
    (∫⁻ t in Ico 0 T, torusLInf (curl (u t))) = ⊤ := by
  let μ (j : ℕ) := freq (j + 1)
  let L (j : ℕ) := 4 * Real.log (freq (j + 3))
  let t (j : ℕ) := activation (j + 2)
  let r (j : ℕ) := amplificationGrowthRate (σ j) (ν j)
  let CRate := Real.sqrt (8 * CStrength * Real.pi)
  have hshift (s : ℕ) : Tendsto (fun j : ℕ => j + s) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_right j s) tendsto_id
  have hμ : Tendsto μ atTop atTop := hfreq.comp (hshift 1)
  have hL : Tendsto L atTop atTop :=
    (Real.tendsto_log_atTop.comp (hfreq.comp (hshift 3))).const_mul_atTop (by norm_num)
  have ht : Monotone t := hmono.comp (fun _ _ h => Nat.add_le_add_right h 2)
  have hCRate : 0 < CRate := by dsimp [CRate]; positivity [Real.pi_pos]
  apply curlIntegral_eq_top_of_activation_bounds_with_errors (r := r) (B := B)
    hc hCRate ht hμ hL hsmooth
  filter_upwards [hσ, hν, hcrossings, hcurl, hμ.eventually_gt_atTop 0, hL.eventually_ge_atTop 0]
    with j hσj hνj hcross hjcurl hjμ hjL
  obtain ⟨I, window, w, d, hcross, hstrength, hfirst, hratio⟩ := hcross
  have hclock :=
    MovingWaveVector.PhysicalAmplification.GrowingCrossing.normalized_delay_lower_of_gains w d hratio
  have hrate : w.rate = r j := by
    unfold MovingWaveVector.PhysicalAmplification.rate r
    rw [hstrength, hfirst]
  rw [hrate, hcross] at hclock
  have hrUpper := (activationGrowthRate_bounds hjμ hjL hcStrength hCStrength
    hσj.1 hσj.2 hνj.1 hνj.2).2
  exact ⟨hjcurl.1, (hbefore (j + 3)).le, hclock, hrUpper, hjcurl.2⟩

end TorusEuler
