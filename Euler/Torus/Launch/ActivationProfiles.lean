/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/ActivationProfiles.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Statement
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import PDE.Analysis.Calculus.SmoothTransitionGlobalBounds

/-!
# The envelope in the labels and the switch in time

A wave is cut off in the labels by the envelope `g(a) = χ(‖a‖/ℓ)`, one for `‖a‖ ≤ ℓ` and zero for
`‖a‖ ≥ 2ℓ`, and turned on in time by the switch `χ̃(t) = σ(r (t - t₀))`. They are
`TorusEuler.radialEnvelope` and `TorusEuler.waveSwitch`, and by
`TorusEuler.waveSwitch_weighted_derivative_bound`, if `r > 0` and `|γ| ≤ G` on `[t₀, t₀ + 1/r]`,
then `|χ̃' γ| ≤ C r G` at every time. Here `σ` is Mathlib's smooth step, and the proof takes
`C = 36`. `Euler.Torus.Induction.WaveSwitchBound` applies the estimate.

## Motivation

How is a wave cut off in space and turned on in time? The paper fixes one smooth function `χ`,
equal to one on `[0, 1]` and to zero on `[2, ∞)`, and uses it twice. The envelope
`g(a) = χ(|a|/ℓ)` localizes a wave near the origin in the labels (Subsection 5.1). The switch
`χ̃(t) = 1 - χ(1 + r (t - t₀))` turns a wave after the first on during the first unit of the scaled
time `r (t - t₀)` (Subsection 6.2). This module defines the three functions and proves the facts
about them that the construction uses. The last one bounds `χ̃' γ`, the factor that the switch
contributes to the residual bound (5.48), by `C r` times a bound for `γ` such as (6.8).

## The idea

Mathlib has a smooth step `σ` (`Real.smoothTransition`): it is zero on `(-∞, 0]`, one on `[1, ∞)`
and takes values in `[0, 1]`. Put `χ(s) = 1 - σ(s - 1)`. Then `g(a) = χ(|a|/ℓ)` equals one for
`|a| ≤ ℓ`, vanishes for `|a| ≥ 2ℓ`, takes values in `[0, 1]` and is even. It is smooth away from
the origin as a smooth function of the norm, and near the origin because it is constant there.
The switch is `χ̃(t) = σ(r (t - t₀))`, which is the formula of the paper. It vanishes for `t ≤ t₀`
and equals one for `t ≥ t₀ + 1/r`. Its derivative `r σ'(r (t - t₀))` therefore vanishes outside
`(t₀, t₀ + 1/r)` and is at most `36 r`, because `|σ'| ≤ 36`. So a function `γ` that is at most `G`
on `[t₀, t₀ + 1/r]` satisfies `|χ̃' γ| ≤ 36 r G` at all times.

## Main results

* **definition** `TorusEuler.envelopeCutoff`: the cutoff `χ(s) = 1 - σ(s - 1)`.
* **definition** `TorusEuler.radialEnvelope`: the envelope `g(a) = χ(‖a‖/ℓ)` of radius `ℓ`.
* **lemma** `TorusEuler.contDiff_radialEnvelope` and `TorusEuler.tsupport_radialEnvelope_subset`:
  for `ℓ > 0` the envelope is smooth, and its closed support lies in the ball `‖a‖ ≤ 2ℓ`.
* **definition** `TorusEuler.waveSwitch`: the switch `χ̃(t) = σ(r (t - t₀))` with activation time
  `t₀` and rate `r`.
* **lemma** `TorusEuler.waveSwitch_eq_zero_of_le` and
  `TorusEuler.waveSwitch_eq_one_of_activation`: the switch vanishes for `t ≤ t₀` when `r ≥ 0`, and
  equals one for `t ≥ t₀ + 1/r` when `r > 0`.
* **lemma** `TorusEuler.waveSwitch_weighted_derivative_bound`: there is a constant `C ≥ 0` such
  that for all `t₀`, all `r > 0`, all `G ≥ 0` and every function `γ` with `|γ| ≤ G` on
  `[t₀, t₀ + 1/r]`, the product `χ̃' γ` is at most `C r G` in absolute value at every real time.

## Relations

The three facts about `σ'` are lemmas of PDEAtlas, from the module
`PDE.Analysis.Calculus.SmoothTransitionGlobalBounds` outside this library:
`PDE.Analysis.deriv_smoothTransition_zero_of_nonpos` (`σ' = 0` on `(-∞, 0]`),
`PDE.Analysis.deriv_smoothTransition_zero_of_one_le` (`σ' = 0` on `[1, ∞)`) and
`PDE.Analysis.abs_deriv_smoothTransition_le` (`|σ'| ≤ 36`). The module is imported for the proof
only, so the modules that import this one do not see it. Nothing else of the torus library is used
beyond the type `Vec3` of `Euler.Torus.Statement`.

The envelope enters the leading wave `LocalizedAmplitude.SeedOn.leading` and the switch enters
`LocalizedAmplitude.SeedOn.switchedLeading` (`Euler.Torus.Amplification.LocalizedSeedRegularity`),
and both are used in the folders `Hierarchy`, `Induction`, `Launch`, `Paper` and `Terminal`. The
derivatives of the envelope of every order are bounded in
`exists_norm_iteratedFDeriv_radialEnvelope_le` (`Euler.Torus.Hierarchy.SeedDerivativeBudgets`).
`waveSwitch_weighted_derivative_bound` is used by
`exists_waveSwitch_scheduled_weighted_derivative_bound` (`Euler.Torus.Induction.WaveSwitchBound`),
which inserts the gain of the schedule and gives (7.10). `radialEnvelope_eq_one` and
`waveSwitch_eq_one_of_activation` are used in `Euler.Torus.Induction.ChildEstimates` for the
gradient at the origin.

## What stays open

No bound for `γ` is proved here. The bound (6.8), `γ ≤ exp(3 - ε^(-1/2))` during the first unit
of scaled time, is the field `early_gain` of the record
`MovingWaveVector.PhysicalAmplification.GrowingCrossing`
(`Euler.Torus.Amplification.PhysicalAmplificationCrossing`), and it enters the last lemma as the
hypothesis `|γ| ≤ G`. The constant `C` is a bound for `σ'` and is not computed.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace TorusEuler

/-- The cutoff `χ(s) = 1 - σ(s - 1)`, with `σ` the smooth step `Real.smoothTransition`. The cutoff
equals one through radius one and zero from radius two onward. It is the function `χ` that
Subsection 5.1 of the paper fixes; the envelope `radialEnvelope` is `χ(‖a‖ / ℓ)` and the switch
`waveSwitch` is `1 - χ(1 + r * (t - t₀))`. -/
noncomputable def envelopeCutoff (s : ℝ) : ℝ := 1 - Real.smoothTransition (s - 1)

/-- The envelope `g(a) = χ(‖a‖ / ℓ)` of radius `ℓ` in the labels, with `χ = envelopeCutoff`: one
on the ball of radius `ℓ` and zero outside the ball of radius `2 * ℓ`. It localizes a wave near
the origin (Subsection 5.1 of the paper): the leading oscillation is `A₁ = g 𝐚 F_h`. -/
noncomputable def radialEnvelope (ℓ : ℝ) (a : Vec3) : ℝ := envelopeCutoff (‖a‖ / ℓ)

/-- The envelope of radius `ℓ > 0` equals one on the closed ball of radius `ℓ`. -/
theorem radialEnvelope_eq_one {ℓ : ℝ} (hℓ : 0 < ℓ) {a : Vec3} (ha : ‖a‖ ≤ ℓ) :
    radialEnvelope ℓ a = 1 := by
  unfold radialEnvelope envelopeCutoff
  rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one hℓ).mpr ha)), sub_zero]

/-- The envelope of radius `ℓ > 0` vanishes at every label of norm at least `2 * ℓ`. -/
theorem radialEnvelope_eq_zero {ℓ : ℝ} (hℓ : 0 < ℓ) {a : Vec3} (ha : 2 * ℓ ≤ ‖a‖) :
    radialEnvelope ℓ a = 0 := by
  unfold radialEnvelope envelopeCutoff
  have h := (le_div_iff₀ hℓ).mpr ha
  rw [Real.smoothTransition.one_of_one_le (show 1 ≤ ‖a‖ / ℓ - 1 by linarith), sub_self]

/-- The envelope takes values in `[0, 1]`, for every radius. -/
theorem radialEnvelope_mem_Icc (ℓ : ℝ) (a : Vec3) : radialEnvelope ℓ a ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _), sub_le_self _ (Real.smoothTransition.nonneg _)⟩

/-- The envelope is an even function of the label. -/
theorem radialEnvelope_neg (ℓ : ℝ) (a : Vec3) : radialEnvelope ℓ (-a) = radialEnvelope ℓ a := by
  simp only [radialEnvelope, norm_neg]

/-- The envelope of radius `ℓ > 0` is a smooth function of the label. The leading wave and the
oscillatory corrections carry this factor, so their smoothness in the label rests on it. Away
from the origin the envelope is a smooth function of the norm; near the origin it is constant,
equal to one. -/
theorem contDiff_radialEnvelope {ℓ : ℝ} (hℓ : 0 < ℓ) : ContDiff ℝ ∞ (radialEnvelope ℓ) := by
  have hc : ContDiff ℝ ∞ envelopeCutoff := by
    unfold envelopeCutoff
    exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  refine contDiff_iff_contDiffAt.mpr fun a => ?_
  by_cases ha : a = 0
  · subst a
    have heq : radialEnvelope ℓ =ᶠ[𝓝 (0 : Vec3)] fun _ => (1 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : Vec3) hℓ] with x hx
      exact radialEnvelope_eq_one hℓ (le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hx))
    exact contDiffAt_const.congr_of_eventuallyEq heq
  · exact hc.contDiffAt.comp a ((contDiffAt_norm ℝ ha).div_const ℓ)

/-- The closed support of the envelope of radius `ℓ > 0` lies in the ball `‖a‖ ≤ 2 * ℓ`. For
`2 * ℓ < 1 / 2` the support lies inside the label cell, and then the localized wave extends
smoothly and periodically to all labels. The proof: the envelope vanishes outside this ball, and
the ball is closed. -/
theorem tsupport_radialEnvelope_subset {ℓ : ℝ} (hℓ : 0 < ℓ) :
    tsupport (radialEnvelope ℓ) ⊆ {a | ‖a‖ ≤ 2 * ℓ} := by
  apply closure_minimal _ (isClosed_le continuous_norm continuous_const)
  intro x hx
  by_contra hn
  exact (Function.mem_support.mp hx) (radialEnvelope_eq_zero hℓ (le_of_lt (lt_of_not_ge hn)))

/-- The switch of §6.2 written with the same cutoff as the spatial envelope. It is
`χ̃(t) = σ(r * (t - t₀))`, with `σ` the smooth step `Real.smoothTransition`, the activation time
`t₀` and the rate `r`. This is the function `1 - χ(1 + r * (t - t₀))` of the paper for
`χ = envelopeCutoff`. It turns a wave after the first on during the first unit of the scaled time
`r * (t - t₀)`. -/
noncomputable def waveSwitch (t₀ r t : ℝ) : ℝ := Real.smoothTransition (r * (t - t₀))

/-- The switch is a smooth function of time, for every activation time and every rate. -/
theorem contDiff_waveSwitch (t₀ r : ℝ) : ContDiff ℝ ∞ (waveSwitch t₀ r) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

/-- The switch with a rate `r ≥ 0` vanishes at all times `t ≤ t₀`. So a wave after the first and
its oscillatory corrections are absent up to the activation time, and the switched products
extend smoothly by zero. The proof: the smooth step vanishes on `(-∞, 0]`. -/
theorem waveSwitch_eq_zero_of_le {t₀ r t : ℝ} (hr : 0 ≤ r) (ht : t ≤ t₀) :
    waveSwitch t₀ r t = 0 :=
  Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hr (sub_nonpos.mpr ht))

/-- The switch with a rate `r > 0` equals one at all times `t ≥ t₀ + 1 / r`, that is, after one
unit of scaled time. From then on the whole rank-one gradient of the wave is present at the
origin, as the splitting (6.5) for the next wave requires. The proof: the smooth step equals one
on `[1, ∞)`. -/
theorem waveSwitch_eq_one_of_activation {t₀ r t : ℝ} (hr : 0 < r) (ht : t₀ + 1 / r ≤ t) :
    waveSwitch t₀ r t = 1 :=
  Real.smoothTransition.one_of_one_le (by
    have h := (div_le_iff₀ hr).mp (show 1 / r ≤ t - t₀ by linarith)
    rwa [mul_comm] at h)

/-- The derivative of the switch, by the chain rule: `χ̃'(t) = σ'(r * (t - t₀)) * r`. -/
theorem deriv_waveSwitch (t₀ r t : ℝ) :
    deriv (waveSwitch t₀ r) t = deriv Real.smoothTransition (r * (t - t₀)) * r := by
  have h := ((Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).differentiable
    (by simp) (r * (t - t₀))).hasDerivAt
  change deriv (fun x => Real.smoothTransition (r * (x - t₀))) t = _
  simpa only [Function.comp_def, id_eq, mul_one] using
    (h.comp t (((hasDerivAt_id t).sub_const t₀).const_mul r)).deriv

/-- The switch derivative costs one growth rate and is zero outside the first unit
of normalized time. This gives the residual factor in (6.8). There is a constant `C ≥ 0` such that,
for every activation time `t₀`, every rate `r > 0`, every `G ≥ 0` and every function `γ` with
`|γ| ≤ G` on `[t₀, t₀ + 1 / r]`, one has `|χ̃'(t) * γ(t)| ≤ C * r * G` at every real time `t`. With
the bound (6.8) for `γ` in the place of `G`, this bounds the factor `‖χ̃' γ‖` of the residual bound
(5.48); `exists_waveSwitch_scheduled_weighted_derivative_bound` inserts the gain of the schedule.
The proof takes `C = 36`: by PDEAtlas, `σ'` vanishes on `(-∞, 0]` and on `[1, ∞)` and
`|σ'| ≤ 36` everywhere. -/
theorem waveSwitch_weighted_derivative_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t₀ r G : ℝ}, 0 < r → 0 ≤ G → ∀ γ : ℝ → ℝ,
      (∀ t ∈ Icc t₀ (t₀ + 1 / r), |γ t| ≤ G) →
      ∀ t, |deriv (waveSwitch t₀ r) t * γ t| ≤ C * r * G := by
  refine ⟨36, by norm_num, ?_⟩
  intro t₀ r G hr hG γ hγ t
  rw [deriv_waveSwitch, abs_mul, abs_mul, abs_of_pos hr]
  let τ := r * (t - t₀)
  -- before and after the first unit of scaled time the derivative of the step vanishes
  rcases le_or_gt τ 0 with h₀ | h₀
  · rw [PDE.Analysis.deriv_smoothTransition_zero_of_nonpos h₀, abs_zero, zero_mul, zero_mul]
    positivity
  rcases le_or_gt 1 τ with h₁ | h₁
  · rw [PDE.Analysis.deriv_smoothTransition_zero_of_one_le h₁, abs_zero, zero_mul, zero_mul]
    positivity
  -- during it, `|σ'| ≤ 36` and `t` lies in the window on which `γ` is bounded
  have hleft : t₀ ≤ t := sub_nonneg.mp (nonneg_of_mul_nonneg_right h₀.le hr)
  have hright : t - t₀ ≤ 1 / r := (le_div_iff₀ hr).mpr (by simpa only [mul_comm] using h₁.le)
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right (PDE.Analysis.abs_deriv_smoothTransition_le τ) hr.le)
    (hγ t ⟨hleft, by linarith⟩) (abs_nonneg _) (by positivity)

end TorusEuler
