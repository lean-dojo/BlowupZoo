/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import NavierStokes.Robustness.AxisymmetricCore
import PDE.Solution.Singularity.FiniteTime.Riccati.Explicit
import Questions.NavierStokes

/-!
# Lower bounds for the Lebesgue norms of the velocity near the singular time

## Motivation

Question `zoom` (Hou's fifth question; thought experiment `zoom`): how fast does the velocity of
the construction grow near the singular point as the singular time is approached, on how large
a set, and which of its Lebesgue norms must become infinite? A simulation that zooms into the
blowup has to follow this growth. This module proves a lower bound for the speed on boxes of
known volume around the origin and reads off lower bounds for the norms.

## The idea

Between the axis and the active cone the corrections of the iteration vanish, so the velocity of
the construction is the base velocity there. The axial component of the base velocity is a
negative power of the similarity scale `q` times a series in `q`. On the axis the leading
coefficient of the series is `4η + j`, with a positive number `j` and the axial similarity
variable `η`, and the rest of the series tends to zero with `q`. So where `|η|` and `q` are
small the axial velocity is at least a fixed multiple of that power of `q`, on a region around
the axis. For `t` close to `1` the region contains a box around the origin on which `q` lies
between `1 - t` and `2 (1 - t)`. A field that is large on sets of known volume has large
Lebesgue norms; this last step is general and uses nothing of the construction.

Write `τ = 1 - t`, `A = 1/2 + h` and `D = 1/2 - h`. For `t` close to `1` the velocity that the
proof of Theorem 1.1 builds is at least `(j/8) τ^(-A)` on the box `|x₀|, |x₁| ≤ c₁ √τ`,
`|x₂| ≤ c₂ τ^D` around the origin, whose volume is `8 c₁² c₂ τ^(3/2 - h)`. Hence, for every
`0 < p ≤ ∞`,

`‖u(t)‖_{L^p(ℝ³)} ≥ c V^(1/p) (1 - t)^((3/2 - h)/p - (1/2 + h))`.

The right side tends to infinity as `t ↑ 1` when `(3 - 2h)/p < 1 + 2h`, that is for
`p > (3 - 2h)/(1 + 2h)`; at `p = 3` its exponent is `-4h/3`. For `0 < a < ∞`, `0 < b ≤ ∞` and
`T₀ < 1` the integral over `(T₀, 1)` of `‖u(t)‖_{L^b}^a` is infinite when
`2/a + (3 - 2h)/b ≤ 1 + 2h`. All statements are lower bounds.

In Lean the steps are the following.
Off the active cone, that is where `X = r²/(2q) < X_a` or `X > X_b`, at times `3/4 ≤ t < 1`, on
the plateau of the spatial cutoff, below the band threshold of the stages (`q < Q_Nr`) and below
the first cutoff scale of the stage sum (`2 a₀ q < 1`), the compact velocity of Proposition 10.1
is the base velocity of Section 5 (`velocity_eq_base_of_scale`, which is
`NavierStokes.AxisymmetricCore.velocity_eq_base` with its premises in terms of `q`). The boxes lie
between the axis and the cone, where `X < X_a`. The axial component of the base velocity is
`q^(-A)` times the cut series (5.34) of the axial coefficients
(`NavierStokes.SlowBorelBase.baseVelocity_axial`). The series differs from its leading coefficient
by `O(q^(2h))`, uniformly for `X` in a compact interval and `|η| ≤ 1`
(`NavierStokes.SlowBorelBase.normalized_correction_bound`), and the leading coefficient is `4η + j`
on the axis, with `j > 0` (`NavierStokes.EntranceAlignedBase.modulated_leading_axis`). So the axial
velocity is at least `(j/4) q^(-A)` where `X ≤ δ`, `|η| ≤ η₀` and `q ≤ q₀`. In physical variables
this region contains the box above: on a box with `|x₂| ≤ η₀ (1 - t)^D`, `η₀ < 1`, one has
`|η| ≤ η₀` and `1 - t ≤ q ≤ (1 - t)/(1 - η₀²)` (`box_similarity`). No bound for the gradient of
the velocity is used. The bounds for the base flow hold for the base flow of every profile of
Section 5 (`exists_base_concentrates`); the compact velocity inherits them because it equals the
base velocity on the boxes.

The passage from a lower bound on sets of known volume to norms is general:
`Concentrates u μ α β c V T` says that for `T < t < 1` there is a measurable set of measure at
least `V (1 - t)^β` on which `‖u (t, ·)‖ ≥ c (1 - t)^(-α)`.

## Main results

After the first name of a line the names are short; they are in the namespace
`NavierStokes.CriticalNorms`. The compact velocity is `NavierStokes.R3CompactCandidate.velocity`
of the cut sums of a stage sequence with `NavierStokes.SelectedExteriorPrefix.ExteriorStages` and
of a schedule of cutoff scales, at viscosity one; the stage sequence of the proof of Theorem 1.1
is one. A base flow of Section 5 is `NavierStokes.AnnularSlowBase.velocity` for a cone
certificate and a finite modulation.

* **definition** `NavierStokes.CriticalNorms.Concentrates`: `Concentrates u μ α β c V T` is the
  lower bound on sets of known measure, for a field on `ℝ × X`: for `T < t < 1` there is a
  measurable set of measure at least `V (1 - t)^β` on which `‖u (t, ·)‖ ≥ c (1 - t)^(-α)`, with
  `c > 0`, `V > 0`, `T < 1`.
* **definition** `NavierStokes.CriticalNorms.box`, `widths`, `boxAt`: the box `|x i| ≤ b i` in
  `ℝ³`, the half-widths `c₁ √τ`, `c₁ √τ`, `c₂ τ^γ`, and the box moved to a centre.
* **general lemma** `NavierStokes.CriticalNorms.ofReal_rpow_mul_measure_le_lintegral`,
  `ofReal_le_eLpNorm_top`: if `‖f‖ ≥ a` on a measurable set `S`, with `a ≥ 0` (a negative `a` is
  read as `0`), then `∫ ‖f‖^r dμ ≥ a^r μ(S)` for `r ≥ 0`, and `‖f‖_{L^∞(μ)} ≥ a` when
  `μ(S) > 0`. The bound `‖f‖_{L^p(μ)} ≥ a μ(S)^(1/p)` for `0 < p < ∞` is Mathlib's
  `MeasureTheory.le_eLpNorm_of_bddBelow'`.
* **general lemma** `NavierStokes.CriticalNorms.Concentrates.lintegral_ge`,
  `Concentrates.eLpNorm_ge`: for every field that concentrates and `T < t < 1`, the lower bounds
  `c^r V (1 - t)^(β - r α)` for `∫ ‖u(t)‖^r dμ`, `r ≥ 0`, and `c V^(1/p) (1 - t)^(β/p - α)` for the
  `L^p` norm, `0 < p ≤ ∞`.
* **general lemma** `NavierStokes.CriticalNorms.Concentrates.tendsto_eLpNorm`: for `0 < p ≤ ∞` the
  `L^p` norm of a field that concentrates tends to infinity as `t ↑ 1` when `β/p < α`.
* **general lemma** `NavierStokes.CriticalNorms.Concentrates.lintegral_time_eq_top`: for every
  `T₀ < 1` the integral over `(T₀, 1)` of the `a`-th power of the `L^b` norm of a field that
  concentrates is infinite when `a (α - β/b) ≥ 1`, for `0 < a < ∞` and `0 < b ≤ ∞`.
* **general lemma** `NavierStokes.CriticalNorms.Concentrates.tendsto_eLpNorm_of_lt`,
  `Concentrates.tendsto_eLpNorm_three`, `Concentrates.lintegral_time_eq_top_of_le`: the two
  statements above for `α = 1/2 + h`, `β = 3/2 - h`, with the conditions `(3 - 2h)/p < 1 + 2h`
  and `2/a + (3 - 2h)/b ≤ 1 + 2h`; the `L³` norm tends to infinity when `h > 0`, and
  `Concentrates.lintegral_time_eq_top_of_critical` is the case `2/a + 3/b ≤ 1`, for `h ≥ 0`.
* **general lemma** `NavierStokes.CriticalNorms.Concentrates.lintegral_lintegral_eq_top`: for a
  field that concentrates, `r ≥ 0` with `r α - β ≥ 1` and every `T₀ < 1` the lower integral over
  `(T₀, 1)` of `∫ ‖u (t, x)‖^r dμ` is infinite. `Concentrates.lintegral_lintegral_slice_eq_top`: the
  form for the points of a set `U` of space-time and `r > 0`, when the field that is `u` on `U` and
  zero outside concentrates.
* **general lemma** `NavierStokes.CriticalNorms.volume_box`, `concentrates_of_boxAt`,
  `concentrates_of_axial`: the volume of a box, and `Concentrates` from a lower bound for the
  norm on the boxes with half-widths `widths c₁ c₂ γ (1 - t)` around centres `ctr t`
  (`concentrates_of_box`: all centres at the origin), or for the axial component on the boxes
  around the origin.
* **general lemma** `NavierStokes.CriticalNorms.Concentrates.rescale`: if `u` concentrates, so does
  `(t, x) ↦ a • u (t, b • x)` for `a ≠ 0`, `b ≠ 0`, with the same exponents and the constants
  `|a| c`, `V / |b|³`. The rescaling (10.22) to viscosity `ν > 0` is the case `a = √ν`,
  `b = 1/√ν`.
* **general lemma** `NavierStokes.CriticalNorms.box_similarity`: for `0 < h < 1/2`, `κ ≥ 0`,
  `t < 1`, on the box with half-widths `√κ √(1 - t)`, `√κ √(1 - t)`, `η₀ (1 - t)^D`, `η₀ < 1`, the
  similarity variables satisfy `1 - t ≤ q ≤ (1 - t)/(1 - η₀²)`, `r²/2 ≤ κ (1 - t)` and
  `|η| ≤ η₀`.
* **family** `NavierStokes.CriticalNorms.exists_base_axial_ge`, `exists_base_box_lower`,
  `exists_base_concentrates`: for every base flow of Section 5, the axial velocity is at least
  `(j/4) q^(-A)` where `t < 1`, `q ≤ q₀`, `r²/2 ≤ δ q` and `|η| ≤ η₀`, at least
  `(j/8) (1 - t)^(-A)` on the boxes for `t < 1` close to `1`, and the base velocity concentrates
  with `α = 1/2 + h`, `β = 3/2 - h`.
* **family** `NavierStokes.CriticalNorms.velocity_eq_base_of_scale`: for every stage sequence
  with `ExteriorStages` and every strictly increasing schedule, at a point with `3/4 ≤ t < 1`,
  `x` on the plateau of the spatial cutoff, `q < Q_Nr`, `2 a₀ q < 1` and `r²/2 < X_a q` or
  `X_b q < r²/2`, the compact velocity is the base velocity.
* **family** `NavierStokes.CriticalNorms.exists_velocity_origin`: for such stages and every
  strictly increasing schedule with positive first scale, the compact velocity at the origin is
  `j (1 - t)^(-(1/2 + h)) e_z` for `t < 1` close to `1`.
* **family** `NavierStokes.CriticalNorms.exists_velocity_lower`: for such stages and every
  strictly increasing schedule with positive first scale, the compact velocity equals the base
  velocity on the boxes for `t < 1` close to `1`, so its axial component is at least
  `(j/8) (1 - t)^(-A)` there.
* **family** `NavierStokes.CriticalNorms.exists_concentrates`: for such stages and every
  strictly increasing schedule with positive first scale, the compact velocity concentrates
  with `α = 1/2 + h`, `β = 3/2 - h` and the constant `j/8`: for `t < 1` close to `1` its norm
  is at least `(j/8) (1 - t)^(-(1/2 + h))` on a measurable set of volume at least
  `V (1 - t)^(3/2 - h)`. So its `L³` norm tends to infinity as `t ↑ 1`, and the integral over
  `(T₀, 1)` of `‖u(t)‖_{L^b}^a` is infinite for `2/a + 3/b ≤ 1`, `0 < a < ∞`, `0 < b ≤ ∞`.

## Relations

* Uses `NavierStokes.AxisymmetricCore.velocity_eq_base` and
  `NavierStokes.AxisymmetricCore.exists_core` (off the active cone, and on a core, the compact
  velocity is the base velocity), `NavierStokes.SlowBorelBase.baseVelocity_axial`,
  `NavierStokes.SlowBorelBase.normalized_correction_bound` and
  `NavierStokes.EntranceAlignedBase.modulated_leading_axis` (the axial base velocity, its series
  and the leading coefficient on the axis), `NavierStokes.AnnularSlowBase.origin` (the base
  velocity at the origin) and Mathlib's `MeasureTheory.le_eLpNorm_of_bddBelow'`.
* Inside the module, `exists_concentrates` follows from `exists_velocity_lower` by
  `concentrates_of_axial`; `exists_velocity_lower` from `exists_base_box_lower` by
  `velocity_eq_base_of_scale`; `exists_base_box_lower` from `exists_base_axial_ge` by
  `box_similarity`. `Concentrates.tendsto_eLpNorm_three` is the case `p = 3` of
  `Concentrates.tendsto_eLpNorm_of_lt`, which is `Concentrates.tendsto_eLpNorm` for the
  exponents of the construction. `Concentrates.lintegral_time_eq_top_of_critical` is a case of
  `Concentrates.lintegral_time_eq_top_of_le`, which is a case of
  `Concentrates.lintegral_time_eq_top`. `concentrates_of_box` is `concentrates_of_boxAt` with
  all centres at the origin.
* Used later: `NavierStokesR3.QuantitativeProperties.of_flow` takes its field `concentrates`
  from `exists_concentrates`. `NavierStokesR3.QuantitativeProperties.tendsto_eLpNorm_three` and
  `NavierStokesR3.QuantitativeProperties.lintegral_eq_top` are
  `Concentrates.tendsto_eLpNorm_three` and `Concentrates.lintegral_time_eq_top_of_critical` for
  that field, and `NavierStokesR3.QuantitativeProperties.at_viscosity` carries it to every
  viscosity by `Concentrates.rescale`. So `NavierStokesR3.breakdown_quantitative`
  (`NavierStokes/Quantitative/Theorem.lean`) has the concentration among the properties of one
  flow for every viscosity `ν > 0`. `NavierStokes.TruncatedFlow.exists_concentrates` is the case
  of the stage sum cut after finitely many correction cycles. `NavierStokes.ForceClass` uses
  `Concentrates`, `concentrates_of_boxAt` and `box_similarity` for the residual of the base
  flow. `NavierStokes.AnalyticCore` uses `velocity_eq_base_of_scale` and
  `exists_velocity_origin`. `NavierStokes.GappedFlow.Flow.origin`,
  `NavierStokes.TruncatedFlow.origin`, `NavierStokes.LeiRen.HeatExterior`,
  `NavierStokes.SelfSimilar`, `NavierStokes.ScaleMoments` and
  `NavierStokes.Experiments.Circulation` use the velocity at the origin, the velocity on the
  boxes or the lemmas on boxes.
* The tag `answers` names the questions of `Questions.NavierStokes`.

## What stays open

Only lower bounds are proved here. Beyond the energy bound of Theorem 1.1 no upper bound for a
norm of the flow is proved, so no "exactly when" statement is made: the thresholds above are
where the lower bounds blow up. The mixed-norm statement needs `a < ∞`; for `a = ∞` only the
blowup of the norm under the strict inequality is proved. The constants `c₁`, `c₂`, `c`, `V`,
`T`, `h`, `j` come from existence statements and are not evaluated. The results are for the
compact velocity of this construction, for every admissible schedule of cutoff scales; they say
nothing about other flows.

## Implementation notes

Mathlib's `eLpNorm f p μ` is `∞` when `f` is not almost everywhere strongly measurable, so for
such an `f` the statements about `eLpNorm` carry no information. The time slices of a velocity
with `NavierStokesR3.ProblemStatement.CandidateProperties` are continuous for `0 ≤ t < 1`
(field `velocity_smooth`), so for them the `eLpNorm` is the usual norm.
`Concentrates.lintegral_ge` is stated for the integral itself and does not depend on that
convention. In `Concentrates.eLpNorm_ge` the case `p = ∞` uses the conventions `∞.toReal = 0`
and `x / 0 = 0`, under which the formula reads `c (1 - t)^(-α)`.

`velocity_eq_base_of_scale` derives the premises of
`NavierStokes.AxisymmetricCore.velocity_eq_base` that concern the cone and the cutoff scales
(the point lies in the exterior domain of the stages, that is `t < 1`, `q < Q_Nr` and
`r²/(2q)` outside `[X_a, X_b]`, and `|a₀ q| < 1/2`) from inequalities for the similarity scale
`q`. It is used here on the boxes and in `NavierStokes.AnalyticCore.eq_heat_of_scale` beyond the
cone; `NavierStokes.AxisymmetricCore.exists_core` derives the same premises on a ball.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The similarity variables (4.1); Section 5: the cut series (5.34) and Proposition 5.5, whose
  comparison (5.42) with the leading profile is stated there for `X` in a compact interval away
  from the axis (the library lemma used here holds down to the axis); the axial profile
  `4η + j₀` of (B.1); Proposition 9.9, Step 5: the corrections of the iteration vanish inside
  `X_a` (the positive orders of the base series do not); Proposition 10.1: the compact fields,
  and in its proof the bound `q ≤ 2τ` where `1 - η² ≥ 1/2`; Section 10.4: the rescaling (10.22).
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace NavierStokes.CriticalNorms

open ProblemStatement AxisymmetricFields CorrectionInitialization

/-! ## Lower bounds for integrals and `L^p` norms -/

section Measure

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]

/-- **A lower bound for the integral of a power.** If `‖f x‖ ≥ a` on a measurable set `S`, then
`∫ ‖f‖^r dμ ≥ (max a 0)^r μ(S)` for every `r ≥ 0` (the statement has `ENNReal.ofReal a`, which is
`a` for `a ≥ 0`). No measurability of `f` is assumed.

Why it matters: it is the step from a pointwise lower bound on a set to a lower bound for an
integral. `Concentrates.lintegral_ge` applies it at each time.
Proof idea: the integrand is at least the constant `(max a 0)^r` on `S` and at least zero
elsewhere, so the integral is at least the integral of that constant over `S`. -/
theorem ofReal_rpow_mul_measure_le_lintegral {μ : Measure X} {f : X → E} {S : Set X}
    (hS : MeasurableSet S) {a : ℝ} (ha : ∀ x ∈ S, a ≤ ‖f x‖) {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal a ^ r * μ S ≤ ∫⁻ x, ‖f x‖ₑ ^ r ∂μ := by
  rw [← lintegral_indicator_const hS]
  refine lintegral_mono fun x ↦ ?_
  by_cases hx : x ∈ S
  · simp only [indicator_of_mem hx]
    exact ENNReal.rpow_le_rpow
      ((ENNReal.ofReal_le_ofReal (ha x hx)).trans_eq (ofReal_norm (f x))) hr
  · simp only [indicator_of_notMem hx]
    exact zero_le

/-- **A lower bound for the essential supremum.** If `‖f x‖ ≥ a` on a set `S` of positive
measure, then `‖f‖_{L^∞(μ)} ≥ a`.

Why it matters: it is the case `p = ∞` of the lower bound for the `L^p` norm, which Mathlib's
`MeasureTheory.le_eLpNorm_of_bddBelow'` does not cover. `Concentrates.eLpNorm_ge` uses it.
Proof idea: the set where `‖f‖` exceeds its essential supremum has measure zero. If the
essential supremum were below `a`, this set would contain `S`. -/
theorem ofReal_le_eLpNorm_top {μ : Measure X} {f : X → E} {S : Set X} {a : ℝ}
    (ha : ∀ x ∈ S, a ≤ ‖f x‖) (hS : μ S ≠ 0) : ENNReal.ofReal a ≤ eLpNorm f ∞ μ := by
  refine le_trans ?_ eLpNormEssSup_le_eLpNorm_top
  by_contra hlt
  refine hS (measure_mono_null (fun x hx ↦ ?_) (meas_eLpNormEssSup_lt (f := f) (μ := μ)))
  exact (not_le.1 hlt).trans_le
    ((ENNReal.ofReal_le_ofReal (ha x hx)).trans_eq (ofReal_norm (f x)))

/-- A field `u` on `ℝ × X` concentrates at the time `1` with speed exponent `α` and volume
exponent `β`, with constants `c > 0`, `V > 0` and `T < 1`: for every `T < t < 1` there is a
measurable set of measure at least `V (1 - t)^β` on which `‖u (t, ·)‖ ≥ c (1 - t)^(-α)`. The
sets are not located, their measure is bounded from below only, and nothing is said about `u`
outside them. -/
structure Concentrates (u : ℝ × X → E) (μ : Measure X) (α β c V T : ℝ) : Prop where
  /-- The constant of the lower bound is positive. -/
  c_pos : 0 < c
  /-- The constant of the measure is positive. -/
  V_pos : 0 < V
  /-- The lower bound holds on a time interval that ends at `1`. -/
  T_lt : T < 1
  /-- For `T < t < 1` there is a measurable set of measure at least `V (1 - t)^β` on which the
  norm of `u (t, ·)` is at least `c (1 - t)^(-α)`. -/
  exists_set : ∀ t : ℝ, T < t → t < 1 → ∃ S : Set X, MeasurableSet S ∧
    ENNReal.ofReal (V * (1 - t) ^ β) ≤ μ S ∧ ∀ x ∈ S, c * (1 - t) ^ (-α) ≤ ‖u (t, x)‖

/-- `M (1 - t)⁻¹` has infinite integral over every interval `(T, 1)`, for `M > 0`. -/
private theorem lintegral_inv_one_sub {T M : ℝ} (hT : T < 1) (hM : 0 < M) :
    ∫⁻ t in Ioo T 1, ENNReal.ofReal (M * (1 - t)⁻¹) = ∞ := by
  by_contra hne
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ M * (1 - t)⁻¹) (volume.restrict (Ioo T 1)) :=
    (measurable_const.mul (measurable_const.sub measurable_id).inv).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo T 1)] fun t : ℝ ↦ M * (1 - t)⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg hM.le (inv_nonneg.2 (sub_nonneg.2 ht.2.le))
  have hint : IntegrableOn (fun t : ℝ ↦ M * (1 - t)⁻¹) (Ioo T 1) :=
    ⟨hmeas, (hasFiniteIntegral_iff_ofReal hnn).2 (lt_top_iff_ne_top.2 hne)⟩
  have hI : IntervalIntegrable (fun t : ℝ ↦ M * (1 - t)⁻¹) volume T 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 hint
  have hfun : (fun t : ℝ ↦ (t - 1)⁻¹) = fun t : ℝ ↦ -M⁻¹ * (M * (1 - t)⁻¹) := by
    funext t
    rw [← neg_sub t 1, inv_neg,
      show -M⁻¹ * (M * -(t - 1)⁻¹) = M⁻¹ * M * (t - 1)⁻¹ by ring, inv_mul_cancel₀ hM.ne',
      one_mul]
  have hI' : IntervalIntegrable (fun t : ℝ ↦ (t - 1)⁻¹) volume T 1 := by
    rw [hfun]
    exact hI.const_mul (-M⁻¹)
  rcases intervalIntegrable_sub_inv_iff.1 hI' with h | h
  · exact hT.ne h
  · exact h right_mem_uIcc

/-- If `F t ≥ M (1 - t)⁻¹` for all `t < 1` with `T < t` and `0 < t`, where `M > 0` and `T < 1`,
then the lower integral of `F` over `(T₀, 1)` is infinite, for every `T₀ < 1`. -/
theorem lintegral_Ioo_eq_top {F : ℝ → ℝ≥0∞} {T M : ℝ} (hT : T < 1) (hM : 0 < M)
    (hF : ∀ t : ℝ, T < t → 0 < t → t < 1 → ENNReal.ofReal (M * (1 - t)⁻¹) ≤ F t) {T₀ : ℝ}
    (hT₀ : T₀ < 1) : ∫⁻ t in Ioo T₀ 1, F t = ∞ := by
  have hT₁ : max (max T₀ T) 0 < 1 := max_lt (max_lt hT₀ hT) zero_lt_one
  refine top_le_iff.1 ?_
  calc (∞ : ℝ≥0∞)
      = ∫⁻ t in Ioo (max (max T₀ T) 0) 1, ENNReal.ofReal (M * (1 - t)⁻¹) :=
        (lintegral_inv_one_sub hT₁ hM).symm
    _ ≤ ∫⁻ t in Ioo (max (max T₀ T) 0) 1, F t :=
        setLIntegral_mono' measurableSet_Ioo fun t ht ↦ hF t
          (lt_of_le_of_lt ((le_max_right T₀ T).trans (le_max_left _ 0)) ht.1)
          (lt_of_le_of_lt (le_max_right _ _) ht.1) ht.2
    _ ≤ ∫⁻ t in Ioo T₀ 1, F t :=
        lintegral_mono_set
          (Ioo_subset_Ioo ((le_max_left T₀ T).trans (le_max_left _ 0)) le_rfl)

namespace Concentrates

variable {μ : Measure X} {u : ℝ × X → E} {α β c V T : ℝ}

/-- **The integral of a power.** For a field that concentrates, `r ≥ 0` and `T < t < 1`,
`∫ ‖u (t, x)‖^r dμ ≥ c^r V (1 - t)^(β - r α)`.

Why it matters: the infinite integrals over space and time follow from this bound
(`lintegral_lintegral_eq_top`). It needs no measurability of `u`.
Proof idea: `ofReal_rpow_mul_measure_le_lintegral` on the set of the time `t`, with
`(c τ^(-α))^r · V τ^β = c^r V τ^(β - r α)` for `τ = 1 - t`. -/
theorem lintegral_ge (hC : Concentrates u μ α β c V T) {r : ℝ} (hr : 0 ≤ r) {t : ℝ}
    (hT : T < t) (ht : t < 1) :
    ENNReal.ofReal (c ^ r * V * (1 - t) ^ (β - r * α)) ≤ ∫⁻ x, ‖u (t, x)‖ₑ ^ r ∂μ := by
  obtain ⟨S, hS, hV, hl⟩ := hC.exists_set t hT ht
  have hτ : 0 < 1 - t := sub_pos.2 ht
  have h0 : 0 ≤ c * (1 - t) ^ (-α) := mul_nonneg hC.c_pos.le (Real.rpow_nonneg hτ.le _)
  have hid : (c * (1 - t) ^ (-α)) ^ r * (V * (1 - t) ^ β) =
      c ^ r * V * (1 - t) ^ (β - r * α) := by
    rw [Real.mul_rpow hC.c_pos.le (Real.rpow_nonneg hτ.le _), ← Real.rpow_mul hτ.le,
      show β - r * α = -α * r + β by ring, Real.rpow_add hτ]
    ring
  refine le_trans ?_ (ofReal_rpow_mul_measure_le_lintegral (f := fun x ↦ u (t, x)) hS hl hr)
  refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl hV)
  rw [ENNReal.ofReal_rpow_of_nonneg h0 hr, ← ENNReal.ofReal_mul (Real.rpow_nonneg h0 _), hid]

/-- **The `L^p` norm.** For a field that concentrates, `0 < p ≤ ∞` and `T < t < 1`,
`‖u (t, ·)‖_{L^p(μ)} ≥ c V^(1/p) (1 - t)^(β/p - α)`. For `p = ∞` the right side is
`c (1 - t)^(-α)`: in Lean `∞.toReal = 0` and `x / 0 = 0`. No measurability of `u (t, ·)` is
assumed: for a slice that is not almost everywhere strongly measurable `eLpNorm` is `∞` by
convention and the statement carries no information (see the implementation notes).

Why it matters: it is the lower bound for all Lebesgue norms at once. For the velocity of the
construction it reads `‖u(t)‖_{L^p} ≥ c V^(1/p) (1 - t)^((3/2 - h)/p - (1/2 + h))`.
Proof idea: for `p < ∞` Mathlib's `MeasureTheory.le_eLpNorm_of_bddBelow'` on the set of the time
`t`; for `p = ∞` `ofReal_le_eLpNorm_top`, since that set has positive measure. -/
theorem eLpNorm_ge (hC : Concentrates u μ α β c V T) {p : ℝ≥0∞} (hp0 : p ≠ 0) {t : ℝ}
    (hT : T < t) (ht : t < 1) :
    ENNReal.ofReal (c * V ^ (1 / p.toReal) * (1 - t) ^ (β / p.toReal - α)) ≤
      eLpNorm (fun x ↦ u (t, x)) p μ := by
  obtain ⟨S, -, hV, hl⟩ := hC.exists_set t hT ht
  have hτ : 0 < 1 - t := sub_pos.2 ht
  by_cases hp : p = ∞
  · subst hp
    have hS : μ S ≠ 0 := (lt_of_lt_of_le
      (ENNReal.ofReal_pos.2 (mul_pos hC.V_pos (Real.rpow_pos_of_pos hτ _))) hV).ne'
    refine le_trans (le_of_eq ?_) (ofReal_le_eLpNorm_top (f := fun x ↦ u (t, x)) hl hS)
    rw [ENNReal.toReal_top, div_zero, div_zero, Real.rpow_zero, mul_one, zero_sub]
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hinv : 0 ≤ 1 / p.toReal := one_div_nonneg.2 hpos.le
  have h0 : 0 ≤ c * (1 - t) ^ (-α) := mul_nonneg hC.c_pos.le (Real.rpow_nonneg hτ.le _)
  have hV0 : 0 ≤ V * (1 - t) ^ β := mul_nonneg hC.V_pos.le (Real.rpow_nonneg hτ.le _)
  have hid : c * (1 - t) ^ (-α) * (V * (1 - t) ^ β) ^ (1 / p.toReal) =
      c * V ^ (1 / p.toReal) * (1 - t) ^ (β / p.toReal - α) := by
    rw [Real.mul_rpow hC.V_pos.le (Real.rpow_nonneg hτ.le _), ← Real.rpow_mul hτ.le,
      show β / p.toReal - α = -α + β * (1 / p.toReal) by ring, Real.rpow_add hτ]
    ring
  refine le_trans ?_ (le_eLpNorm_of_bddBelow' (f := fun x ↦ u (t, x)) hp0 hp
    (ENNReal.ofReal (c * (1 - t) ^ (-α))) (s := S) (ae_of_all _ fun x hx ↦
      (ENNReal.ofReal_le_ofReal (hl x hx)).trans_eq (ofReal_norm (u (t, x)))))
  refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hV hinv))
  rw [ENNReal.ofReal_rpow_of_nonneg hV0 hinv, ← ENNReal.ofReal_mul h0, hid]

/-- **Blowup of the `L^p` norm.** For a field that concentrates and `0 < p ≤ ∞` with
`β/p < α`, the `L^p` norm of `u (t, ·)` tends to infinity as `t ↑ 1`. For `p = ∞` the condition
is `0 < α`. The norm is `eLpNorm`, which is `∞` by convention at the times at which the slice is
not almost everywhere strongly measurable (see the implementation notes).

Why it matters: it says which Lebesgue norms must become infinite at the singular time: those
with `β/p < α`.
Proof idea: the lower bound of `eLpNorm_ge` is a positive constant times a negative power of
`1 - t`, which tends to infinity as `t ↑ 1`. -/
theorem tendsto_eLpNorm (hC : Concentrates u μ α β c V T) {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hlt : β / p.toReal < α) :
    Tendsto (fun t : ℝ ↦ eLpNorm (fun x ↦ u (t, x)) p μ) (𝓝[<] 1) (𝓝 ∞) := by
  have he : β / p.toReal - α < 0 := sub_neg.2 hlt
  have hK : 0 < c * V ^ (1 / p.toReal) := mul_pos hC.c_pos (Real.rpow_pos_of_pos hC.V_pos _)
  have hsub := PDE.Solution.Singularity.FiniteTime.Riccati.tendsto_const_sub_nhdsLT_nhdsGT 1
  have hlim : Tendsto (fun t : ℝ ↦ c * V ^ (1 / p.toReal) * (1 - t) ^ (β / p.toReal - α))
      (𝓝[<] 1) atTop :=
    ((tendsto_rpow_neg_nhdsGT_zero he).comp hsub).const_mul_atTop hK
  refine tendsto_nhds_top_mono (ENNReal.tendsto_ofReal_atTop.comp hlim) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hC.T_lt)]
    with t ht hTt
  exact hC.eLpNorm_ge hp0 (mem_Ioi.1 hTt) (mem_Iio.1 ht)

/-- **Mixed norms.** For a field that concentrates, `0 < a < ∞` and `0 < b ≤ ∞` with
`a (α - β/b) ≥ 1`, the integral over `(T₀, 1)` of the `a`-th power of the `L^b` norm of
`u (t, ·)` is infinite, for every `T₀ < 1`. For `b = ∞` the condition is `a α ≥ 1`. The case
`a = ∞`, the supremum over time, is not part of this statement; under the strict inequality
`β/b < α` the supremum is infinite by `tendsto_eLpNorm`. The time integral is a lower integral,
and the norm is `eLpNorm`, which is `∞` by convention at the times at which the slice is not
almost everywhere strongly measurable (see the implementation notes).

Why it matters: it is the statement for the mixed norms `L^a` in time of `L^b` in space: under
`a (α - β/b) ≥ 1` such a norm is infinite on every time interval that ends at the singular time.
Proof idea: by `eLpNorm_ge` the integrand is at least a positive constant times `(1 - t)⁻¹` for
`t < 1` close to `1`, and `(1 - t)⁻¹` is not integrable up to `1`. -/
theorem lintegral_time_eq_top (hC : Concentrates u μ α β c V T) {a b : ℝ≥0∞} (ha0 : a ≠ 0)
    (ha : a ≠ ∞) (hb0 : b ≠ 0) (hcrit : 1 ≤ a.toReal * (α - β / b.toReal))
    {T₀ : ℝ} (hT₀ : T₀ < 1) :
    ∫⁻ t in Ioo T₀ 1, eLpNorm (fun x ↦ u (t, x)) b μ ^ a.toReal = ∞ := by
  have hapos : 0 < a.toReal := ENNReal.toReal_pos ha0 ha
  have hK : 0 < c * V ^ (1 / b.toReal) := mul_pos hC.c_pos (Real.rpow_pos_of_pos hC.V_pos _)
  have hM : 0 < (c * V ^ (1 / b.toReal)) ^ a.toReal := Real.rpow_pos_of_pos hK _
  refine lintegral_Ioo_eq_top hC.T_lt hM (fun t hTt ht0 ht ↦ ?_) hT₀
  have hτ : 0 < 1 - t := sub_pos.2 ht
  have hτ1 : 1 - t ≤ 1 := by linarith
  have hK0 : 0 ≤ c * V ^ (1 / b.toReal) * (1 - t) ^ (β / b.toReal - α) :=
    mul_nonneg hK.le (Real.rpow_nonneg hτ.le _)
  have hexp : (β / b.toReal - α) * a.toReal ≤ -1 := by
    have h1 : (β / b.toReal - α) * a.toReal = -(a.toReal * (α - β / b.toReal)) := by ring
    rw [h1]
    linarith
  calc ENNReal.ofReal ((c * V ^ (1 / b.toReal)) ^ a.toReal * (1 - t)⁻¹)
      ≤ ENNReal.ofReal
          ((c * V ^ (1 / b.toReal) * (1 - t) ^ (β / b.toReal - α)) ^ a.toReal) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.mul_rpow hK.le (Real.rpow_nonneg hτ.le _), ← Real.rpow_mul hτ.le,
          ← Real.rpow_neg_one (1 - t)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hτ hτ1 hexp) hM.le
    _ = ENNReal.ofReal (c * V ^ (1 / b.toReal) * (1 - t) ^ (β / b.toReal - α)) ^
          a.toReal := (ENNReal.ofReal_rpow_of_nonneg hK0 hapos.le).symm
    _ ≤ eLpNorm (fun x ↦ u (t, x)) b μ ^ a.toReal :=
        ENNReal.rpow_le_rpow (hC.eLpNorm_ge hb0 hTt ht) hapos.le

/-- **The integral over space and time.** For a field that concentrates and `r ≥ 0` with
`r α - β ≥ 1`, the integral over `(T₀, 1)` of `∫ ‖u (t, x)‖^r dμ` is infinite, for every
`T₀ < 1`. No measurability of `u` is assumed.

Why it matters: it gives the divergence of a moment over space and time.
`NavierStokes.ForceClass.lintegral_residual_eq_top` is its case for the residual of the base
flow.
Proof idea: by `lintegral_ge` the inner integral is at least a positive constant times
`(1 - t)⁻¹` for `t < 1` close to `1`, and `(1 - t)⁻¹` is not integrable up to `1`. -/
theorem lintegral_lintegral_eq_top (hC : Concentrates u μ α β c V T) {r : ℝ}
    (hr : 0 ≤ r) (hcrit : 1 ≤ r * α - β) {T₀ : ℝ} (hT₀ : T₀ < 1) :
    ∫⁻ t in Ioo T₀ 1, ∫⁻ x, ‖u (t, x)‖ₑ ^ r ∂μ = ∞ := by
  have hM : 0 < c ^ r * V := mul_pos (Real.rpow_pos_of_pos hC.c_pos _) hC.V_pos
  refine lintegral_Ioo_eq_top hC.T_lt hM (fun t hTt ht0 ht ↦ ?_) hT₀
  have hτ : 0 < 1 - t := sub_pos.2 ht
  have hτ1 : 1 - t ≤ 1 := by linarith
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hC.lintegral_ge hr hTt ht)
  rw [← Real.rpow_neg_one (1 - t)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hτ hτ1 (by linarith)) hM.le

/-- **The integral over a set of space-time.** If the field that is `u` on a set `U` of
space-time and zero outside concentrates, then for `r > 0` with `r α - β ≥ 1` the integral of
`‖u‖^r` over the points of `U` with `T₀ < t < 1`, taken first over the slice of `U` at the time
`t` and then over `t`, is infinite, for every `T₀ < 1`. No measurability of `u` or of `U` is
assumed.

Why it matters: it is the form for a field that is known only on a neighbourhood `U` of the
singular point. `NavierStokes.ForceClass.lintegral_force_eq_top` uses it for a force.
Proof idea: `lintegral_lintegral_eq_top` for the field that is `u` on `U` and zero outside. For
`r > 0` the `r`-th power of its norm is `‖u‖^r` on the slice of `U` and zero outside. -/
theorem lintegral_lintegral_slice_eq_top {U : Set (ℝ × X)}
    (hC : Concentrates (U.indicator u) μ α β c V T) {r : ℝ} (hr : 0 < r)
    (hcrit : 1 ≤ r * α - β) {T₀ : ℝ} (hT₀ : T₀ < 1) :
    ∫⁻ t in Ioo T₀ 1, ∫⁻ x in {x : X | (t, x) ∈ U}, ‖u (t, x)‖ₑ ^ r ∂μ = ∞ := by
  refine top_le_iff.1 ((hC.lintegral_lintegral_eq_top hr.le hcrit hT₀).ge.trans ?_)
  refine lintegral_mono fun t ↦ ?_
  calc ∫⁻ x, ‖U.indicator u (t, x)‖ₑ ^ r ∂μ
      = ∫⁻ x, {x : X | (t, x) ∈ U}.indicator (fun x ↦ ‖u (t, x)‖ₑ ^ r) x ∂μ := by
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : (t, x) ∈ U
        · rw [Set.indicator_of_mem hx,
            Set.indicator_of_mem (show x ∈ {x : X | (t, x) ∈ U} from hx)]
        · rw [Set.indicator_of_notMem hx,
            Set.indicator_of_notMem (show x ∉ {x : X | (t, x) ∈ U} from hx), eNorm_zero,
            ENNReal.zero_rpow_of_pos hr]
    _ ≤ ∫⁻ x in {x : X | (t, x) ∈ U}, ‖u (t, x)‖ₑ ^ r ∂μ := lintegral_indicator_le _ _

/-! ### The exponents of the construction -/

variable {h : ℝ}

/-- **Where the lower bound blows up.** For a field that concentrates with `α = 1/2 + h` and
`β = 3/2 - h`, the `L^p` norm of `u (t, ·)` tends to infinity as `t ↑ 1` for every `0 < p ≤ ∞`
with `(3 - 2h)/p < 1 + 2h`. For `h > 0` this holds for `p = 3` and for `p = ∞`.

Why it matters: for the exponents of the construction the norms that must become infinite are
those with `p > (3 - 2h)/(1 + 2h)`, a number below `3` when `h > 0`.
Proof idea: `tendsto_eLpNorm`, since `(3/2 - h)/p < 1/2 + h` is the condition
`(3 - 2h)/p < 1 + 2h` divided by two. -/
theorem tendsto_eLpNorm_of_lt (hC : Concentrates u μ (1 / 2 + h) (3 / 2 - h) c V T)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hlt : (3 - 2 * h) / p.toReal < 1 + 2 * h) :
    Tendsto (fun t : ℝ ↦ eLpNorm (fun x ↦ u (t, x)) p μ) (𝓝[<] 1) (𝓝 ∞) := by
  refine hC.tendsto_eLpNorm hp0 ?_
  rw [show (3 / 2 - h) / p.toReal = (3 - 2 * h) / p.toReal / 2 by ring]
  linarith

/-- **Blowup of the `L³` norm.** For a field that concentrates with `α = 1/2 + h` and
`β = 3/2 - h`, `h > 0`, the `L³` norm of `u (t, ·)` tends to infinity as `t ↑ 1`.

Why it matters: the `L³` norm of the velocity is invariant under the scaling of the equations.
The lower bound has the exponent `-4h/3` there.
`NavierStokesR3.QuantitativeProperties.tendsto_eLpNorm_three` is this statement for the flow of
`NavierStokesR3.breakdown_quantitative`.
Proof idea: `tendsto_eLpNorm_of_lt` at `p = 3`: `(3 - 2h)/3 < 1 + 2h` for `h > 0`. -/
theorem tendsto_eLpNorm_three (hC : Concentrates u μ (1 / 2 + h) (3 / 2 - h) c V T)
    (hh : 0 < h) :
    Tendsto (fun t : ℝ ↦ eLpNorm (fun x ↦ u (t, x)) 3 μ) (𝓝[<] 1) (𝓝 ∞) := by
  refine hC.tendsto_eLpNorm_of_lt three_ne_zero ?_
  rw [ENNReal.toReal_ofNat]
  linarith

/-- **Mixed norms of the construction.** For a field that concentrates with `α = 1/2 + h` and
`β = 3/2 - h`, `0 < a < ∞` and `0 < b ≤ ∞` with `2/a + (3 - 2h)/b ≤ 1 + 2h`, the integral over
`(T₀, 1)` of the `a`-th power of the `L^b` norm of `u (t, ·)` is infinite, for every `T₀ < 1`.
For `b = ∞` the condition is `2/a ≤ 1 + 2h`.

Why it matters: it is the condition on the mixed norms in the exponents of the construction.
For `h ≥ 0` it holds for the scale-invariant pairs `2/a + 3/b = 1`
(`lintegral_time_eq_top_of_critical`).
Proof idea: `lintegral_time_eq_top`; multiplied by `a/2` the condition reads
`a ((1/2 + h) - (3/2 - h)/b) ≥ 1`. -/
theorem lintegral_time_eq_top_of_le (hC : Concentrates u μ (1 / 2 + h) (3 / 2 - h) c V T)
    {a b : ℝ≥0∞} (ha0 : a ≠ 0) (ha : a ≠ ∞) (hb0 : b ≠ 0)
    (hle : 2 / a.toReal + (3 - 2 * h) / b.toReal ≤ 1 + 2 * h) {T₀ : ℝ} (hT₀ : T₀ < 1) :
    ∫⁻ t in Ioo T₀ 1, eLpNorm (fun x ↦ u (t, x)) b μ ^ a.toReal = ∞ := by
  refine hC.lintegral_time_eq_top ha0 ha hb0 ?_ hT₀
  have hapos : 0 < a.toReal := ENNReal.toReal_pos ha0 ha
  have h1 : 2 / a.toReal ≤ 1 + 2 * h - (3 - 2 * h) / b.toReal := by linarith
  rw [div_le_iff₀ hapos] at h1
  rw [show (3 / 2 - h) / b.toReal = (3 - 2 * h) / b.toReal / 2 by ring]
  linarith

/-- **The scale-invariant mixed norms and the stronger ones.** For a field that concentrates
with `α = 1/2 + h` and `β = 3/2 - h`, `h ≥ 0`, and `0 < a < ∞`, `0 < b ≤ ∞` with `2/a + 3/b ≤ 1`
(the scale-invariant pairs `2/a + 3/b = 1` and the pairs beyond them), the integral over
`(T₀, 1)` of the `a`-th power of the `L^b` norm of `u (t, ·)` is infinite, for every `T₀ < 1`.
For `b = ∞` the condition is `a ≥ 2`.

Why it matters: the pairs with `2/a + 3/b = 1` are the mixed norms of the velocity that are
invariant under the scaling of the equations.
`NavierStokesR3.QuantitativeProperties.lintegral_eq_top` is this statement for the flow of
`NavierStokesR3.breakdown_quantitative`.
Proof idea: `lintegral_time_eq_top_of_le`, since `(3 - 2h)/b ≤ 3/b` and `1 ≤ 1 + 2h` for
`h ≥ 0`. -/
theorem lintegral_time_eq_top_of_critical (hC : Concentrates u μ (1 / 2 + h) (3 / 2 - h) c V T)
    (hh : 0 ≤ h) {a b : ℝ≥0∞} (ha0 : a ≠ 0) (ha : a ≠ ∞) (hb0 : b ≠ 0)
    (hle : 2 / a.toReal + 3 / b.toReal ≤ 1) {T₀ : ℝ} (hT₀ : T₀ < 1) :
    ∫⁻ t in Ioo T₀ 1, eLpNorm (fun x ↦ u (t, x)) b μ ^ a.toReal = ∞ := by
  refine hC.lintegral_time_eq_top_of_le ha0 ha hb0 ?_ hT₀
  have h1 : (3 - 2 * h) / b.toReal ≤ 3 / b.toReal :=
    div_le_div_of_nonneg_right (by linarith) ENNReal.toReal_nonneg
  linarith

end Concentrates

end Measure

/-! ## Boxes in `ℝ³` -/

section Box

/-- The box `|x i| ≤ b i`, `i = 0, 1, 2`, in `ℝ³`. -/
def box (b : Fin 3 → ℝ) : Set ℝ^3 := {x | ∀ i, |x i| ≤ b i}

/-- The box is the preimage of an interval of `Fin 3 → ℝ`. -/
theorem box_eq_preimage (b : Fin 3 → ℝ) :
    box b = (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹' Icc (-b) b := by
  ext x
  simp only [box, mem_ofPred_eq, mem_preimage, mem_Icc, Pi.le_def, Pi.neg_apply, abs_le]
  exact forall_and

/-- The box is measurable. -/
theorem measurableSet_box (b : Fin 3 → ℝ) : MeasurableSet (box b) := by
  rw [box_eq_preimage]
  exact (PiLp.volume_preserving_ofLp (Fin 3)).measurable measurableSet_Icc

/-- **The volume of a box.** `|box b| = (2 b₀) (2 b₁) (2 b₂)` for nonnegative half-widths; a
negative half-width counts as `0` (the statement has `ENNReal.ofReal (2 b i)`).

Why it matters: the volume of the boxes is the factor `V (1 - t)^β` of the lower bounds for the
norms (`volume_box_widths`).
Proof idea: the box is the preimage of an interval of `Fin 3 → ℝ` under the map `WithLp.ofLp`,
which preserves the volume. -/
theorem volume_box (b : Fin 3 → ℝ) : volume (box b) = ∏ i, ENNReal.ofReal (2 * b i) := by
  rw [box_eq_preimage, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Pi.neg_apply, sub_neg_eq_add, two_mul]

/-- The half-widths `c₁ √τ`, `c₁ √τ`, `c₂ τ^γ` of the boxes around the origin. -/
def widths (c₁ c₂ γ τ : ℝ) : Fin 3 → ℝ := ![c₁ * Real.sqrt τ, c₁ * Real.sqrt τ, c₂ * τ ^ γ]

/-- The box with half-widths `c₁ √τ`, `c₁ √τ`, `c₂ τ^γ`, `c₁ ≥ 0`, `τ > 0`, has volume
`8 c₁² c₂ τ^(1 + γ)` (zero when `c₂ ≤ 0`). -/
theorem volume_box_widths {c₁ τ : ℝ} (hc₁ : 0 ≤ c₁) (hτ : 0 < τ) (c₂ γ : ℝ) :
    volume (box (widths c₁ c₂ γ τ)) = ENNReal.ofReal (8 * c₁ ^ 2 * c₂ * τ ^ (1 + γ)) := by
  have h0 : 0 ≤ 2 * (c₁ * Real.sqrt τ) :=
    mul_nonneg (by norm_num) (mul_nonneg hc₁ (Real.sqrt_nonneg τ))
  have hs : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt hτ.le
  rw [volume_box, Fin.prod_univ_three]
  change ENNReal.ofReal (2 * (c₁ * Real.sqrt τ)) * ENNReal.ofReal (2 * (c₁ * Real.sqrt τ)) *
    ENNReal.ofReal (2 * (c₂ * τ ^ γ)) = _
  rw [← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul (mul_nonneg h0 h0)]
  congr 1
  rw [Real.rpow_add hτ, Real.rpow_one]
  linear_combination (8 * c₁ ^ 2 * c₂ * τ ^ γ) * hs

/-- The box `box b` moved to the centre `c`: the points `x` with
`|x i - c i| ≤ b i` for `i = 0, 1, 2`. -/
def boxAt (c : ℝ^3) (b : Fin 3 → ℝ) : Set ℝ^3 := (fun x : ℝ^3 ↦ x + -c) ⁻¹' box b

/-- A point of the moved box is within `b i` of the centre in the coordinate `i`. -/
theorem abs_sub_le_of_mem_boxAt {c x : ℝ^3} {b : Fin 3 → ℝ} (hx : x ∈ boxAt c b) (i : Fin 3) :
    |x i - c i| ≤ b i := by
  have h : |(x + -c) i| ≤ b i := hx i
  rwa [PiLp.add_apply, PiLp.neg_apply, ← sub_eq_add_neg] at h

/-- The moved box is measurable. -/
theorem measurableSet_boxAt (c : ℝ^3) (b : Fin 3 → ℝ) : MeasurableSet (boxAt c b) :=
  (measurableSet_box b).preimage (measurable_id.add_const (-c))

/-- The moved box has the volume of the box. -/
theorem volume_boxAt (c : ℝ^3) (b : Fin 3 → ℝ) : volume (boxAt c b) = volume (box b) :=
  measure_preimage_add_right volume (-c) (box b)

/-- The box moved to the centre `0` is the box. -/
theorem boxAt_zero (b : Fin 3 → ℝ) : boxAt 0 b = box b := by
  ext x
  simp [boxAt]

/-- **From moved boxes to concentration.** For `c, c₁, c₂ > 0` and `T < 1`, a velocity field
that is at least `c (1 - t)^(-α)` on the boxes with half-widths `c₁ √(1 - t)`, `c₁ √(1 - t)`,
`c₂ (1 - t)^γ` around the points `ctr t`, for `T < t < 1`, concentrates with speed exponent `α`,
volume exponent `1 + γ` and volume constant `8 c₁² c₂`.

Why it matters: it turns a pointwise lower bound on shrinking boxes into `Concentrates`.
`NavierStokes.ForceClass.exists_force_concentrates` uses it with boxes off the axis.
Proof idea: the box of the time `t` is measurable and has the volume
`8 c₁² c₂ (1 - t)^(1 + γ)` (`volume_boxAt`, `volume_box_widths`). -/
theorem concentrates_of_boxAt {u : VelocityField} {α γ c c₁ c₂ T : ℝ} (ctr : ℝ → ℝ^3)
    (hc : 0 < c) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hT : T < 1)
    (hu : ∀ t : ℝ, T < t → t < 1 → ∀ x ∈ boxAt (ctr t) (widths c₁ c₂ γ (1 - t)),
      c * (1 - t) ^ (-α) ≤ ‖u (t, x)‖) :
    Concentrates u volume α (1 + γ) c (8 * c₁ ^ 2 * c₂) T :=
  ⟨hc, mul_pos (mul_pos (by norm_num) (pow_pos hc₁ 2)) hc₂, hT, fun t hTt ht ↦
    ⟨boxAt (ctr t) (widths c₁ c₂ γ (1 - t)), measurableSet_boxAt _ _,
      ((volume_boxAt _ _).trans
        (volume_box_widths hc₁.le (sub_pos.2 ht) c₂ γ)).ge, hu t hTt ht⟩⟩

/-- **From boxes to concentration.** The case of `concentrates_of_boxAt` with all centres at the
origin: a velocity field that is at least `c (1 - t)^(-α)` on the boxes with half-widths
`c₁ √(1 - t)`, `c₁ √(1 - t)`, `c₂ (1 - t)^γ` around the origin, for `T < t < 1`, concentrates.

Why it matters: `concentrates_of_axial` uses this form for the boxes around the origin.
Proof idea: `concentrates_of_boxAt` with the constant centre `0` (`boxAt_zero`). -/
theorem concentrates_of_box {u : VelocityField} {α γ c c₁ c₂ T : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (hT : T < 1)
    (hu : ∀ t : ℝ, T < t → t < 1 → ∀ x ∈ box (widths c₁ c₂ γ (1 - t)),
      c * (1 - t) ^ (-α) ≤ ‖u (t, x)‖) :
    Concentrates u volume α (1 + γ) c (8 * c₁ ^ 2 * c₂) T :=
  concentrates_of_boxAt (fun _ ↦ 0) hc hc₁ hc₂ hT fun t hTt ht x hx ↦
    hu t hTt ht x (by rwa [boxAt_zero] at hx)

/-- **From the axial component to concentration.** For `c, c₁, c₂ > 0` and `T < 1`, a velocity
field whose axial component is at least `c (1 - t)^(-A)` on the boxes with half-widths
`c₁ √(1 - t)`, `c₁ √(1 - t)`, `c₂ (1 - t)^D`, for `T < t < 1`, concentrates with speed exponent
`1/2 + h`, volume exponent `3/2 - h` and volume constant `8 c₁² c₂`. Here `A = 1/2 + h` and
`D = 1/2 - h`.

Why it matters: for the velocity of the construction the lower bound is known for the axial
component. `exists_base_concentrates` and `exists_concentrates` use this form.
Proof idea: `concentrates_of_box` with `α = A` and `γ = D`. The norm of a vector is at least the
absolute value of its axial component, and `1 + D = 3/2 - h`. -/
theorem concentrates_of_axial {u : VelocityField} {h c c₁ c₂ T : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (hT : T < 1)
    (hu : ∀ t : ℝ, T < t → t < 1 → ∀ x ∈ box (widths c₁ c₂ (CoordinateAlgebra.D h) (1 - t)),
      c * (1 - t) ^ (-CoordinateAlgebra.A h) ≤ u (t, x) 2) :
    Concentrates u volume (1 / 2 + h) (3 / 2 - h) c (8 * c₁ ^ 2 * c₂) T := by
  have hC := concentrates_of_box (α := CoordinateAlgebra.A h) hc hc₁ hc₂ hT
    fun t hTt ht x hx ↦ (hu t hTt ht x hx).trans
      ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le _ 2)))
  have hβ : 1 + CoordinateAlgebra.D h = 3 / 2 - h := by
    unfold CoordinateAlgebra.D
    ring
  rw [hβ] at hC
  exact hC

/-- **Rescaling.** If `u` concentrates, the field `ViscosityScaling.rescale a b u`, that is
`(t, x) ↦ a • u (t, b • x)`, with `a ≠ 0` and `b ≠ 0`, concentrates with the same exponents and
the constants `|a| c` and `V / |b|³`. The rescaling (10.22) to viscosity `ν > 0`
(`ViscosityScaling.scaledVelocity`) is the case `a = √ν`, `b = 1/√ν`, with constants `√ν c` and
`ν^(3/2) V`.

Why it matters: `NavierStokesR3.QuantitativeProperties.at_viscosity` uses it, so the
concentration is stated at every viscosity `ν > 0`.
Proof idea: take the preimages of the sets under `x ↦ b • x`. Their volume is the volume of the
sets divided by `|b|³`, and on them the norm of the rescaled field is `|a|` times the norm of
`u` on the sets. -/
theorem Concentrates.rescale {u : VelocityField} {α β c V T : ℝ}
    (hC : Concentrates u volume α β c V T) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Concentrates (NavierStokesR3.ViscosityScaling.rescale a b u) volume α β
      (|a| * c) (V / |b| ^ 3) T := by
  refine ⟨mul_pos (abs_pos.2 ha) hC.c_pos, div_pos hC.V_pos (pow_pos (abs_pos.2 hb) 3), hC.T_lt,
    fun t hT ht ↦ ?_⟩
  obtain ⟨S, hS, hV, hl⟩ := hC.exists_set t hT ht
  refine ⟨(fun x : ℝ^3 ↦ b • x) ⁻¹' S, hS.preimage (continuous_const_smul _).measurable, ?_,
    fun x hx ↦ ?_⟩
  · have hd : Module.finrank ℝ ℝ^3 = 3 := by simp
    have he : V / |b| ^ 3 * (1 - t) ^ β = |(b ^ 3)⁻¹| * (V * (1 - t) ^ β) := by
      rw [abs_inv, abs_pow]
      ring
    rw [Measure.addHaar_preimage_smul volume hb S, hd, he, ENNReal.ofReal_mul (abs_nonneg _)]
    exact mul_le_mul' le_rfl hV
  · have hx' : b • x ∈ S := hx
    change |a| * c * (1 - t) ^ (-α) ≤ ‖a • u (t, b • x)‖
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hl _ hx') (abs_nonneg a)

end Box

/-! ## The box in the similarity variables -/

section Geometry

/-- `τ / (1 - η₀²) ≤ 2 τ` for `τ ≥ 0` and `η₀² ≤ 1/2`. -/
theorem div_one_sub_sq_le {τ η₀ : ℝ} (hτ : 0 ≤ τ) (hη₀ : η₀ ^ 2 ≤ 1 / 2) :
    τ / (1 - η₀ ^ 2) ≤ 2 * τ := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg hτ (sub_nonneg.2 hη₀)]

/-- **The box in the similarity variables.** For `0 < h < 1/2`, `t < 1` and `x` in the box with
half-widths `√κ √(1 - t)`, `√κ √(1 - t)`, `η₀ (1 - t)^D`, with `κ ≥ 0` and `η₀ < 1`, the
similarity scale satisfies `1 - t ≤ q ≤ (1 - t) / (1 - η₀²)`, the radial variable
`r²/2 ≤ κ (1 - t)`, and `|η| ≤ η₀`. For `η₀² ≤ 1/2` the upper bound is at most `2 (1 - t)`.

Why it matters: it translates a box in the physical variables into bounds for the similarity
variables, so that estimates in `q`, `r²/(2q)` and `η` apply on the box. `exists_base_box_lower`,
`exists_velocity_lower`, `NavierStokes.ForceClass.exists_box_residual_ge` and
`NavierStokes.SelfSimilar.zoom_similarity` use it.
Proof idea: `q ≥ 1 - t` at every point, so `|η| = |x₂| / q^D ≤ η₀`. The identity
`1 - t = q (1 - η²)` then gives `q ≤ (1 - t) / (1 - η₀²)`. -/
theorem box_similarity {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) {κ η₀ : ℝ} (hκ : 0 ≤ κ)
    (hη₀ : η₀ < 1) {t : ℝ} (ht : t < 1) {x : ℝ^3}
    (hx : x ∈ box (widths (Real.sqrt κ) η₀ (CoordinateAlgebra.D h) (1 - t))) :
    1 - t ≤ PhysicalWaveSum.physicalQ h (t, x) ∧
      PhysicalWaveSum.physicalQ h (t, x) ≤ (1 - t) / (1 - η₀ ^ 2) ∧
      radialEnergy x ≤ κ * (1 - t) ∧
      |SimilarityProfile.eta h (profilePoint t x)| ≤ η₀ := by
  have hτ : 0 < 1 - t := sub_pos.2 ht
  have hx0 : |x 0| ≤ Real.sqrt κ * Real.sqrt (1 - t) := hx 0
  have hx1 : |x 1| ≤ Real.sqrt κ * Real.sqrt (1 - t) := hx 1
  have hx2 : |x 2| ≤ η₀ * (1 - t) ^ CoordinateAlgebra.D h := hx 2
  have hDpos : 0 < CoordinateAlgebra.D h := by
    unfold CoordinateAlgebra.D
    linarith
  have hD : (1 - 2 * h) / 2 = CoordinateAlgebra.D h := by
    unfold CoordinateAlgebra.D
    ring
  have hτD : 0 < (1 - t) ^ CoordinateAlgebra.D h := Real.rpow_pos_of_pos hτ _
  have hη₀0 : 0 ≤ η₀ := by
    by_contra hneg
    have h1 : η₀ * (1 - t) ^ CoordinateAlgebra.D h < 0 :=
      mul_neg_of_neg_of_pos (not_le.1 hneg) hτD
    linarith [abs_nonneg (x 2)]
  have hqpos : 0 < PhysicalWaveSum.physicalQ h (t, x) :=
    PhysicalWaveSum.physicalQ_pos hh hh1 (w := (t, x)) ht
  -- the similarity scale is at least `1 - t`
  have hqτ : 1 - t ≤ PhysicalWaveSum.physicalQ h (t, x) := by
    have h1 := LocalScaleGeometry.time_dist_le hh hh1 (w := (t, x)) ht
    rwa [abs_sub_comm, abs_of_pos (sub_pos.2 ht)] at h1
  -- the radial variable: `r²/2 ≤ κ (1 - t)`
  have hsq (i : Fin 3) (hi : |x i| ≤ Real.sqrt κ * Real.sqrt (1 - t)) :
      x i ^ 2 ≤ κ * (1 - t) := by
    have h1 : |x i| ^ 2 ≤ (Real.sqrt κ * Real.sqrt (1 - t)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hi 2
    rwa [sq_abs, mul_pow, Real.sq_sqrt hκ, Real.sq_sqrt hτ.le] at h1
  have hrad : radialEnergy x ≤ κ * (1 - t) := by
    have h0 := hsq 0 hx0
    have h1 := hsq 1 hx1
    change (x 0 ^ 2 + x 1 ^ 2) / 2 ≤ κ * (1 - t)
    linarith
  -- the axial variable: `|η| = |x₂| / q^D ≤ η₀`, because `q ≥ 1 - t`
  have hqD : (1 - t) ^ CoordinateAlgebra.D h ≤
      PhysicalWaveSum.physicalQ h (t, x) ^ CoordinateAlgebra.D h :=
    Real.rpow_le_rpow hτ.le hqτ hDpos.le
  have hqDpos : 0 < PhysicalWaveSum.physicalQ h (t, x) ^ CoordinateAlgebra.D h :=
    Real.rpow_pos_of_pos hqpos _
  have hηdef : SimilarityProfile.eta h (profilePoint t x) =
      x 2 / PhysicalWaveSum.physicalQ h (t, x) ^ ((1 - 2 * h) / 2) := rfl
  have hη : |SimilarityProfile.eta h (profilePoint t x)| ≤ η₀ := by
    rw [hηdef, hD, abs_div, abs_of_pos hqDpos, div_le_iff₀ hqDpos]
    exact hx2.trans (mul_le_mul_of_nonneg_left hqD hη₀0)
  -- the identity `1 - t = q (1 - η²)` gives the upper bound for the similarity scale
  have hid : 1 - t = PhysicalWaveSum.physicalQ h (t, x) *
      (1 - SimilarityProfile.eta h (profilePoint t x) ^ 2) :=
    SimilarityCoordinates.tau_coordinate_identity (a := 2 * h) (by linarith) (by linarith)
      (p := (1 - t, x 2)) hτ
  have hη2 : SimilarityProfile.eta h (profilePoint t x) ^ 2 ≤ η₀ ^ 2 := by
    have h1 : |SimilarityProfile.eta h (profilePoint t x)| ^ 2 ≤ η₀ ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hη 2
    rwa [sq_abs] at h1
  have hden : 0 < 1 - η₀ ^ 2 := by nlinarith
  refine ⟨hqτ, ?_, hrad, hη⟩
  rw [le_div_iff₀ hden]
  exact (mul_le_mul_of_nonneg_left (by linarith) hqpos.le).trans_eq hid.symm

end Geometry

/-! ## The base flow near the axis -/

section Base

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld)

/-- **The axial velocity of the base flow near the axis.** For every base flow of Section 5
there are `δ, η₀, q₀ > 0`, `η₀ ≤ 1/2`, such that at every point `(t, x)`, `t < 1`, with similarity
scale `q ≤ q₀`, `r²/2 ≤ δ q` and `|η| ≤ η₀`, the axial component of the base velocity is at least
`(j/4) q^(-A)`, where `j > 0` is the axis amplitude of the profile and `A = 1/2 + h`.

Why it matters: this is the lower bound for the speed of the base flow near the axis, in the
similarity variables. The boxes of `exists_base_box_lower` lie in this region.
Proof idea: the axial velocity is `q^(-A)` times the cut series
(`SlowBorelBase.baseVelocity_axial`). The leading coefficient is `4η + j` on the axis
(`EntranceAlignedBase.modulated_leading_axis`) and is uniformly continuous on a compact box, so
it is at least `j/2` for `r²/(2q) ≤ δ` and `|η| ≤ j/16`. The rest of the series is at most
`C q^(2h)` (`SlowBorelBase.normalized_correction_bound`), which is at most `j/4` for `q ≤ q₀`. -/
theorem exists_base_axial_ge (upper : ℝ) (B : ℕ) :
    ∃ δ η₀ q₀ : ℝ, 0 < δ ∧ 0 < η₀ ∧ η₀ ≤ 1 / 2 ∧ 0 < q₀ ∧ ∀ t : ℝ, t < 1 → ∀ x : ℝ^3,
      PhysicalWaveSum.physicalQ F.data.h (t, x) ≤ q₀ →
      radialEnergy x ≤ δ * PhysicalWaveSum.physicalQ F.data.h (t, x) →
      |SimilarityProfile.eta F.data.h (profilePoint t x)| ≤ η₀ →
      W.axis.j / 4 * PhysicalWaveSum.physicalQ F.data.h (t, x) ^
          (-CoordinateAlgebra.A F.data.h) ≤
        AnnularSlowBase.velocity H v upper B (t, x) 2 := by
  have hh := F.data.h_pos
  have hh1 := F.data.h_lt_half
  have hj := W.axis.small.j_pos
  have hd := AnnularSlowBase.coefficients_smooth H v
  have hX₀ : 0 < AnnularSlowBase.boxRadius W upper :=
    lt_of_lt_of_le (LeadingStressWeights.activeRight_pos W) (le_max_right upper _)
  have hax : SlowBorelBase.AdmissibleScales F.data.h (AnnularSlowBase.coefficients H v).axial
      (SlowBorelBase.innerBox 0 (AnnularSlowBase.boxRadius W upper))
      (AnnularSlowBase.scales H v upper B) :=
    SlowBorelBase.admissible_component hd (AnnularSlowBase.scales_admissible H v upper B) 5
  -- the cut series differs from its leading coefficient by at most `C q^(2h)` on the box
  obtain ⟨C, hC, hCb⟩ := SlowBorelBase.normalized_correction_bound hh hd.axial
    (SlowBorelBase.innerBox_isCompact 0 (AnnularSlowBase.boxRadius W upper)) hax 0
  -- the leading coefficient is uniformly continuous on the box: within `j/4` at distance `δ'`
  obtain ⟨δ', hδ', hunif⟩ := Metric.uniformContinuousOn_iff_le.1
    ((SlowBorelBase.innerBox_isCompact 0
      (AnnularSlowBase.boxRadius W upper)).uniformContinuousOn_of_continuous
      (hd.axial 0).continuous.continuousOn) (W.axis.j / 4) (div_pos hj (by norm_num))
  have h2h : 0 < 2 * F.data.h := mul_pos (by norm_num) hh
  have hbase : 0 < W.axis.j / (4 * C) := div_pos hj (mul_pos (by norm_num) hC)
  -- the constants: `δ` for the radial variable, `η₀ ≤ j/16`, and `q₀` with `C q₀^(2h) ≤ j/4`
  refine ⟨min δ' (AnnularSlowBase.boxRadius W upper), min (1 / 2) (W.axis.j / 16),
    min 1 ((W.axis.j / (4 * C)) ^ (1 / (2 * F.data.h))), lt_min hδ' hX₀,
    lt_min (by norm_num) (div_pos hj (by norm_num)), min_le_left _ _,
    lt_min one_pos (Real.rpow_pos_of_pos hbase _), fun t ht x hq hrad hη ↦ ?_⟩
  have hqpos : 0 < PhysicalWaveSum.physicalQ F.data.h (t, x) :=
    PhysicalWaveSum.physicalQ_pos hh hh1 (w := (t, x)) ht
  have hq1 : PhysicalWaveSum.physicalQ F.data.h (t, x) ≤ 1 := hq.trans (min_le_left _ _)
  have hXnn : 0 ≤ radialEnergy x / PhysicalWaveSum.physicalQ F.data.h (t, x) :=
    div_nonneg (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)) hqpos.le
  have hXle : radialEnergy x / PhysicalWaveSum.physicalQ F.data.h (t, x) ≤
      min δ' (AnnularSlowBase.boxRadius W upper) := (div_le_iff₀ hqpos).2 hrad
  have hηI : SimilarityProfile.eta F.data.h (profilePoint t x) ∈ Icc (-1 : ℝ) 1 :=
    abs_le.1 (hη.trans ((min_le_left _ _).trans (by norm_num)))
  -- the point `(X, η)` and the point `(0, η)` of the axis lie in the box, within `δ'`
  have hw : (radialEnergy x / PhysicalWaveSum.physicalQ F.data.h (t, x),
      SimilarityProfile.eta F.data.h (profilePoint t x)) ∈
      SlowBorelBase.innerBox 0 (AnnularSlowBase.boxRadius W upper) :=
    ⟨⟨hXnn, hXle.trans (min_le_right _ _)⟩, hηI⟩
  have hw0 : ((0 : ℝ), SimilarityProfile.eta F.data.h (profilePoint t x)) ∈
      SlowBorelBase.innerBox 0 (AnnularSlowBase.boxRadius W upper) :=
    ⟨⟨le_rfl, hX₀.le⟩, hηI⟩
  have hdist : dist ((radialEnergy x / PhysicalWaveSum.physicalQ F.data.h (t, x),
      SimilarityProfile.eta F.data.h (profilePoint t x)) : ℝ × ℝ)
      (0, SimilarityProfile.eta F.data.h (profilePoint t x)) ≤ δ' := by
    rw [dist_prod_same_right, Real.dist_eq, sub_zero, abs_of_nonneg hXnn]
    exact hXle.trans (min_le_left _ _)
  have hlead := hunif _ hw _ hw0 hdist
  rw [Real.dist_eq] at hlead
  -- on the axis the leading coefficient is `4η + j`, so it is at least `j/2` at `(X, η)`
  have haxis : (AnnularSlowBase.coefficients H v).axial 0
      (0, SimilarityProfile.eta F.data.h (profilePoint t x)) =
      4 * SimilarityProfile.eta F.data.h (profilePoint t x) + W.axis.j :=
    EntranceAlignedBase.modulated_leading_axis H v hηI
  have hlow : W.axis.j / 2 ≤ (AnnularSlowBase.coefficients H v).axial 0
      (radialEnergy x / PhysicalWaveSum.physicalQ F.data.h (t, x),
        SimilarityProfile.eta F.data.h (profilePoint t x)) := by
    have h1 := (abs_le.1 hlead).1
    have h2 := (abs_le.1 (hη.trans (min_le_right _ _))).1
    rw [haxis] at h1
    linarith
  -- the rest of the series is at most `j/4`, so the series is at least `j/4`
  have hcorr := hCb _ hqpos hq1 _ hw
  simp only [SlowBorelBase.blownJet, norm_iteratedFDeriv_zero, Function.comp_apply,
    SlowBorelBase.scaleMap_apply, mul_one, Real.norm_eq_abs] at hcorr
  have hsmall : C * PhysicalWaveSum.physicalQ F.data.h (t, x) ^ (2 * F.data.h) ≤
      W.axis.j / 4 := by
    have h1 : PhysicalWaveSum.physicalQ F.data.h (t, x) ^ (2 * F.data.h) ≤
        ((W.axis.j / (4 * C)) ^ (1 / (2 * F.data.h))) ^ (2 * F.data.h) :=
      Real.rpow_le_rpow hqpos.le (hq.trans (min_le_right _ _)) h2h.le
    rw [← Real.rpow_mul hbase.le, one_div_mul_cancel h2h.ne', Real.rpow_one] at h1
    calc C * PhysicalWaveSum.physicalQ F.data.h (t, x) ^ (2 * F.data.h)
        ≤ C * (W.axis.j / (4 * C)) := mul_le_mul_of_nonneg_left h1 hC.le
      _ = W.axis.j / 4 := by
        rw [mul_div_assoc', mul_comm C, mul_div_mul_right _ _ hC.ne']
  have hsum : W.axis.j / 4 ≤ SlowBorelBase.slowSum (AnnularSlowBase.scales H v upper B)
      F.data.h (AnnularSlowBase.coefficients H v).axial
      (PhysicalWaveSum.physicalQ F.data.h (t, x),
        (radialEnergy x / PhysicalWaveSum.physicalQ F.data.h (t, x),
          SimilarityProfile.eta F.data.h (profilePoint t x))) := by
    have h1 := (abs_le.1 hcorr).1
    linarith
  -- the axial velocity is `q^(-A)` times the series
  have hvel : AnnularSlowBase.velocity H v upper B (t, x) 2 =
      PhysicalWaveSum.physicalQ F.data.h (t, x) ^ (-CoordinateAlgebra.A F.data.h) *
        SlowBorelBase.slowSum (AnnularSlowBase.scales H v upper B) F.data.h
          (AnnularSlowBase.coefficients H v).axial
          (PhysicalWaveSum.physicalQ F.data.h (t, x),
            (radialEnergy x / PhysicalWaveSum.physicalQ F.data.h (t, x),
              SimilarityProfile.eta F.data.h (profilePoint t x))) :=
    SlowBorelBase.baseVelocity_axial (AnnularSlowBase.scales_strictMono H v upper B) hh hh1 hd
      W.axis.normalization ht x
  rw [hvel, mul_comm]
  exact mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hqpos.le _)

/-- **The axial velocity of the base flow on the boxes.** For every base flow of Section 5 there
are `κ₀, c₂, τ₁ > 0`, `c₂ ≤ 1/16`, such that for every `0 < κ ≤ κ₀`, every `1 - τ₁ < t < 1` and
every `x` in the box `|x₀|, |x₁| ≤ √κ √(1 - t)`, `|x₂| ≤ c₂ (1 - t)^D`, the axial component of
the base velocity is at least `(j/8) (1 - t)^(-A)`.

Why it matters: it is the lower bound in the physical variables, on boxes around the origin
whose size is given by the time alone.
Proof idea: by `box_similarity` the box lies in the region of `exists_base_axial_ge`, with
`1 - t ≤ q ≤ 2 (1 - t)`. Then `q^(-A) ≥ (1 - t)^(-A) / 2`, because `A ≤ 1`. -/
theorem exists_base_box_lower (upper : ℝ) (B : ℕ) :
    ∃ κ₀ c₂ τ₁ : ℝ, 0 < κ₀ ∧ 0 < c₂ ∧ c₂ ≤ 1 / 16 ∧ 0 < τ₁ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∀ t : ℝ, 1 - τ₁ < t → t < 1 →
      ∀ x ∈ box (widths (Real.sqrt κ) c₂ (CoordinateAlgebra.D F.data.h) (1 - t)),
        W.axis.j / 8 * (1 - t) ^ (-CoordinateAlgebra.A F.data.h) ≤
          AnnularSlowBase.velocity H v upper B (t, x) 2 := by
  have hh := F.data.h_pos
  have hh1 := F.data.h_lt_half
  have hj := W.axis.small.j_pos
  obtain ⟨δ, η₀, q₀, hδ, hη₀, -, hq₀, hbase⟩ := exists_base_axial_ge H v upper B
  have hc₂ : 0 < min η₀ (1 / 16) := lt_min hη₀ (by norm_num)
  have hc₂' : min η₀ (1 / 16) ≤ 1 / 16 := min_le_right _ _
  refine ⟨δ, min η₀ (1 / 16), q₀ / 2, hδ, hc₂, hc₂', half_pos hq₀,
    fun κ hκ hκδ t hT ht x hx ↦ ?_⟩
  have hτ : 0 < 1 - t := sub_pos.2 ht
  -- on the box `1 - t ≤ q ≤ 2 (1 - t)`, and the box lies in the region of the lower bound
  obtain ⟨hqτ, hqle, hrad, hη⟩ := box_similarity hh hh1 hκ.le
    (hc₂'.trans_lt (by norm_num)) ht hx
  have hq2 : PhysicalWaveSum.physicalQ F.data.h (t, x) ≤ 2 * (1 - t) :=
    hqle.trans (div_one_sub_sq_le hτ.le (by nlinarith))
  have hqpos : 0 < PhysicalWaveSum.physicalQ F.data.h (t, x) := hτ.trans_le hqτ
  have hb := hbase t ht x (by linarith)
    ((hrad.trans (mul_le_mul_of_nonneg_left hqτ hκ.le)).trans
      (mul_le_mul_of_nonneg_right hκδ hqpos.le)) (hη.trans (min_le_left _ _))
  have hA : CoordinateAlgebra.A F.data.h = 1 / 2 + F.data.h := rfl
  have hApos : 0 < CoordinateAlgebra.A F.data.h := by
    rw [hA]
    linarith
  have hA1 : CoordinateAlgebra.A F.data.h ≤ 1 := by
    rw [hA]
    linarith
  -- from the scale to the time: `q^(-A) ≥ (1 - t)^(-A) / 2`, because `q ≤ 2 (1 - t)` and `A ≤ 1`
  have hpow : (1 - t) ^ (-CoordinateAlgebra.A F.data.h) / 2 ≤
      PhysicalWaveSum.physicalQ F.data.h (t, x) ^ (-CoordinateAlgebra.A F.data.h) := by
    have h1 : (2 * (1 - t)) ^ (-CoordinateAlgebra.A F.data.h) ≤
        PhysicalWaveSum.physicalQ F.data.h (t, x) ^ (-CoordinateAlgebra.A F.data.h) :=
      Real.rpow_le_rpow_of_nonpos hqpos hq2 (neg_nonpos.2 hApos.le)
    have h2 : (2 : ℝ) ^ (-1 : ℝ) ≤ (2 : ℝ) ^ (-CoordinateAlgebra.A F.data.h) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hA1)
    rw [Real.rpow_neg_one] at h2
    rw [Real.mul_rpow (by norm_num) hτ.le] at h1
    have h3 : 0 ≤ (1 - t) ^ (-CoordinateAlgebra.A F.data.h) := Real.rpow_nonneg hτ.le _
    have h4 := mul_le_mul_of_nonneg_right h2 h3
    linarith
  have h5 := mul_le_mul_of_nonneg_left hpow (div_nonneg hj.le (by norm_num : (0 : ℝ) ≤ 4))
  refine le_trans ?_ hb
  linarith

/-- **Concentration of the base flow.** Every base flow of Section 5 concentrates with speed
exponent `1/2 + h`, volume exponent `3/2 - h` and constant `j/8`, where `h` is the exponent and
`j > 0` the axis amplitude of its profile.

Why it matters: the concentration holds for the base flow of every profile of Section 5. The
compact velocity of the construction inherits it, because it is the base velocity on the boxes.
Proof idea: `concentrates_of_axial` with the boxes of `exists_base_box_lower`. -/
theorem exists_base_concentrates (upper : ℝ) (B : ℕ) :
    ∃ V T : ℝ, Concentrates (AnnularSlowBase.velocity H v upper B) volume
      (1 / 2 + F.data.h) (3 / 2 - F.data.h) (W.axis.j / 8) V T := by
  obtain ⟨κ₀, c₂, τ₁, hκ₀, hc₂, -, hτ₁, hbox⟩ := exists_base_box_lower H v upper B
  exact ⟨_, 1 - τ₁, concentrates_of_axial (div_pos W.axis.small.j_pos (by norm_num))
    (Real.sqrt_pos.2 hκ₀) hc₂ (by linarith)
    fun t hT ht x hx ↦ hbox κ₀ hκ₀ le_rfl t hT ht x hx⟩

end Base

/-! ## The compact velocity of the construction -/

section Candidate

variable {B Nr : ℕ} {A D : ℕ → VelocityField} {P : ℕ → PressureField} {a : ℕ → ℕ}

/-- **The velocity off the active cone, in terms of the similarity scale.** For stage sequences
with `ExteriorStages` and a strictly increasing schedule, at a point `(t, x)` with `3/4 ≤ t < 1`,
`x` on the plateau of the spatial cutoff, similarity scale `q < Q_Nr` and `2 a₀ q < 1`, and
`r²/2 < X_a q` or `X_b q < r²/2` (the point is off the active cone `X_a ≤ r²/(2q) ≤ X_b`), the
compact velocity built from the cut sums is the base velocity. This is
`AxisymmetricCore.velocity_eq_base` with its premises in terms of `q`.

Why it matters: where it applies, a statement about the base flow is a statement about the
velocity of the construction. It is used on the boxes here and beyond the cone in
`NavierStokes.AnalyticCore.eq_heat_of_scale`.
Proof idea: the conditions on `q` and on `r²/2` put the point into the exterior domain of the
stages and below the first cutoff scale, where `AxisymmetricCore.velocity_eq_base` applies. -/
theorem velocity_eq_base_of_scale (E : SelectedExteriorPrefix.ExteriorStages B Nr A D P)
    (hmono : StrictMono a) {t : ℝ} {x : ℝ^3} (ht34 : 3 / 4 ≤ t) (ht : t < 1)
    (hx : x ∈ SpatialLocalization.plateau)
    (hQ : PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) < ChartScales.Q Nr)
    (ha : 2 * (a 0 : ℝ) * PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) < 1)
    (hX : radialEnergy x < NominalConeAssembly.activeLeft SelectedPrimary.nominal *
        PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) ∨
      NominalConeAssembly.activeRight SelectedPrimary.nominal *
        PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) < radialEnergy x) :
    R3CompactCandidate.velocity
        (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
          (PhysicalWaveSum.physicalQ SelectedPrimary.h) A)
        (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
          (PhysicalWaveSum.physicalQ SelectedPrimary.h) D) (t, x) =
      AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
        SelectedPrimary.upper B (t, x) := by
  have hqpos : 0 < PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) :=
    PhysicalWaveSum.physicalQ_pos SelectedPrimary.outgoing.data.h_pos
      SelectedPrimary.outgoing.data.h_lt_half (w := (t, x)) ht
  have hout : ((t, x) : SpaceTime) ∉ SelectedPolarCoverage.active := by
    intro hact
    have hchart : (SlowBorelBase.cartesianChart SelectedPrimary.h (t, x)).2.1 =
        radialEnergy x / PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) := rfl
    have hmem : (SlowBorelBase.cartesianChart SelectedPrimary.h (t, x)).2.1 ∈
        Icc (NominalConeAssembly.activeLeft SelectedPrimary.nominal)
          (NominalConeAssembly.activeRight SelectedPrimary.nominal) := hact
    rw [hchart] at hmem
    have h1 := (le_div_iff₀ hqpos).1 hmem.1
    have h2 := (div_le_iff₀ hqpos).1 hmem.2
    rcases hX with h | h <;> linarith
  have hsmall : |((a 0 : ℕ) : ℝ) * PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x)| <
      1 / 2 := by
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hqpos.le)]
    linarith
  exact AxisymmetricCore.velocity_eq_base E hmono
    (SelectedExteriorPrefix.mem_exteriorDomain.2 ⟨ht, hQ, hout⟩) hsmall ht34 hx

/-- **The compact velocity at the origin.** For stage sequences with `ExteriorStages` and a
strictly increasing schedule with `a₀ > 0` there is `T < 1` such that for `T < t < 1` the compact
velocity built from the cut sums is `j (1 - t)^(-(1/2 + h)) e_z` at the origin, with `h` the
exponent and `j` the axis amplitude of the selected profile: there it is the base velocity
(`AxisymmetricCore.exists_core`, `AnnularSlowBase.origin`).

Why it matters: it is the exact velocity at the singular point for `t < 1` close to `1`. Its
norm `j (1 - t)^(-(1/2 + h))` grows faster than the parabolic rate `(1 - t)^(-1/2)`, since
`h > 0`. `NavierStokes.AnalyticCore.not_analyticOnNhd_ball_of_scale` uses the axial component.
Proof idea: the origin lies in the core of `AxisymmetricCore.exists_core`, where the compact
velocity is the base velocity, and `AnnularSlowBase.origin` is the base velocity at the
origin. -/
theorem exists_velocity_origin (E : SelectedExteriorPrefix.ExteriorStages B Nr A D P)
    (hmono : StrictMono a) (ha0 : 0 < a 0) :
    ∃ T : ℝ, T < 1 ∧ ∀ t : ℝ, T < t → t < 1 →
      R3CompactCandidate.velocity
          (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
            (PhysicalWaveSum.physicalQ SelectedPrimary.h) A)
          (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
            (PhysicalWaveSum.physicalQ SelectedPrimary.h) D) (t, 0) =
        (SelectedPrimary.nominal.axis.j * (1 - t) ^ (-(1 / 2 + SelectedPrimary.h))) •
          NavierStokes.ProblemStatement.coordinateVector 2 := by
  obtain ⟨c, hc0, T, hT, hcore⟩ := AxisymmetricCore.exists_core E hmono ha0
  refine ⟨T, hT, fun t hTt ht ↦ ?_⟩
  have h0 : ‖(0 : ℝ^3)‖ < c * Real.sqrt (1 - t) := by
    rw [norm_zero]
    exact mul_pos hc0 (Real.sqrt_pos.2 (sub_pos.2 ht))
  rw [hcore t hTt ht 0 h0, AnnularSlowBase.origin _ _ _ _ ht, mul_comm]
  rfl

/-- **The velocity on the boxes.** For stage sequences with `ExteriorStages` and a strictly
increasing schedule with `a₀ > 0` there are `c₁, c₂ > 0` and `T < 1` such that, for `T < t < 1`
and `x` in the box `|x₀|, |x₁| ≤ c₁ √(1 - t)`, `|x₂| ≤ c₂ (1 - t)^D`, the compact velocity built
from the cut sums is the base velocity at `(t, x)` and its axial component is at least
`(j/8) (1 - t)^(-A)`, with `A = 1/2 + h`, `D = 1/2 - h` and `j > 0` the axis amplitude of the
selected profile.

Why it matters: it is the pointwise form of the concentration, with the sets located: boxes
around the origin of width `√(1 - t)` across the axis and of height `(1 - t)^(1/2 - h)` along
it, up to constants. `NavierStokes.SelfSimilar` uses it.
Proof idea: for `t` close to `1` the box lies on the plateau, below the scales of the stages
and between the axis and the active cone, so the compact velocity is the base velocity there
(`velocity_eq_base_of_scale`). `exists_base_box_lower` bounds the base velocity on the box. -/
theorem exists_velocity_lower (E : SelectedExteriorPrefix.ExteriorStages B Nr A D P)
    (hmono : StrictMono a) (ha0 : 0 < a 0) :
    ∃ c₁ c₂ T : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ T < 1 ∧ ∀ t : ℝ, T < t → t < 1 →
      ∀ x ∈ box (widths c₁ c₂ (CoordinateAlgebra.D SelectedPrimary.h) (1 - t)),
        R3CompactCandidate.velocity
            (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
              (PhysicalWaveSum.physicalQ SelectedPrimary.h) A)
            (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
              (PhysicalWaveSum.physicalQ SelectedPrimary.h) D) (t, x) =
          AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
            SelectedPrimary.upper B (t, x) ∧
        SelectedPrimary.nominal.axis.j / 8 *
            (1 - t) ^ (-CoordinateAlgebra.A SelectedPrimary.h) ≤
          R3CompactCandidate.velocity
            (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
              (PhysicalWaveSum.physicalQ SelectedPrimary.h) A)
            (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
              (PhysicalWaveSum.physicalQ SelectedPrimary.h) D) (t, x) 2 := by
  have hh := SelectedPrimary.outgoing.data.h_pos
  have hh1 := SelectedPrimary.outgoing.data.h_lt_half
  have hXa := NominalConeAssembly.activeLeft_pos SelectedPrimary.nominal
  have ha : (0 : ℝ) < a 0 := Nat.cast_pos.2 ha0
  -- the boxes of the base flow; their width is reduced so that they stay between the axis and
  -- the active cone
  obtain ⟨κ₀, c₂, τ₁, hκ₀, hc₂, hc₂', hτ₁, hbox⟩ := exists_base_box_lower
    SelectedPrimary.certificate SelectedPrimary.modulation SelectedPrimary.upper B
  have hκ0 : 0 < min κ₀ (NominalConeAssembly.activeLeft SelectedPrimary.nominal / 2) :=
    lt_min hκ₀ (half_pos hXa)
  -- how late the time must be: after `3/4`, below the scales of the stages and of the first
  -- cutoff, inside the time range of the base boxes, and with the box on the plateau
  have hτ₀ : 0 < min (min (1 / 4) (ChartScales.Q Nr / 2)) (min (1 / (4 * (a 0 : ℝ)))
      (min τ₁
        (1 / (64 * min κ₀ (NominalConeAssembly.activeLeft SelectedPrimary.nominal / 2))))) :=
    lt_min (lt_min (by norm_num) (half_pos (ChartScales.Q_pos Nr)))
      (lt_min (one_div_pos.2 (mul_pos (by norm_num) ha))
        (lt_min hτ₁ (one_div_pos.2 (mul_pos (by norm_num) hκ0))))
  refine ⟨Real.sqrt (min κ₀ (NominalConeAssembly.activeLeft SelectedPrimary.nominal / 2)),
    c₂, 1 - min (min (1 / 4) (ChartScales.Q Nr / 2)) (min (1 / (4 * (a 0 : ℝ)))
      (min τ₁
        (1 / (64 * min κ₀ (NominalConeAssembly.activeLeft SelectedPrimary.nominal / 2))))),
    Real.sqrt_pos.2 hκ0, hc₂, by linarith, fun t hT ht x hx ↦ ?_⟩
  have hτ : 0 < 1 - t := sub_pos.2 ht
  have hτlt : 1 - t < min (min (1 / 4) (ChartScales.Q Nr / 2)) (min (1 / (4 * (a 0 : ℝ)))
      (min τ₁
        (1 / (64 * min κ₀ (NominalConeAssembly.activeLeft SelectedPrimary.nominal / 2))))) := by
    linarith
  have hτ1 : 1 - t < 1 / 4 := hτlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hτQ : 1 - t < ChartScales.Q Nr / 2 :=
    hτlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hτa : 1 - t < 1 / (4 * (a 0 : ℝ)) :=
    hτlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hττ : 1 - t < τ₁ :=
    hτlt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hτκ : 1 - t <
      1 / (64 * min κ₀ (NominalConeAssembly.activeLeft SelectedPrimary.nominal / 2)) :=
    hτlt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- on the box `1 - t ≤ q ≤ 2 (1 - t)` and `r²/2 ≤ κ (1 - t)`
  obtain ⟨hqτ, hqle, hrad, -⟩ := box_similarity hh hh1 hκ0.le
    (hc₂'.trans_lt (by norm_num)) ht hx
  have hq2 : PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) ≤ 2 * (1 - t) :=
    hqle.trans (div_one_sub_sq_le hτ.le (by nlinarith))
  have hqpos : 0 < PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) := hτ.trans_le hqτ
  -- The point lies between the axis and the active cone.
  have hX : radialEnergy x < NominalConeAssembly.activeLeft SelectedPrimary.nominal *
      PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) := by
    have h1 := hrad.trans (mul_le_mul_of_nonneg_left hqτ hκ0.le)
    have h2 := mul_le_mul_of_nonneg_right
      (min_le_right κ₀ (NominalConeAssembly.activeLeft SelectedPrimary.nominal / 2)) hqpos.le
    have h3 := mul_pos hXa hqpos
    linarith
  -- The point lies below the first cutoff scale.
  have ha2 : 2 * (a 0 : ℝ) * PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) < 1 := by
    have h1 : (a 0 : ℝ) * (1 - t) < 1 / 4 := by
      rw [lt_div_iff₀ (mul_pos (by norm_num) ha)] at hτa
      linarith
    have h2 := mul_le_mul_of_nonneg_left hq2 ha.le
    linarith
  -- The point lies on the plateau of the spatial cutoff.
  have hplateau : x ∈ SpatialLocalization.plateau := by
    refine ⟨?_, ?_⟩
    · change x 0 ^ 2 + x 1 ^ 2 < 1 / 32
      have h1 : radialEnergy x = (x 0 ^ 2 + x 1 ^ 2) / 2 := rfl
      have h2 : min κ₀ (NominalConeAssembly.activeLeft SelectedPrimary.nominal / 2) * (1 - t) <
          1 / 64 := by
        rw [lt_div_iff₀ (mul_pos (by norm_num) hκ0)] at hτκ
        linarith
      linarith
    · have h1 : |x 2| ≤ c₂ * (1 - t) ^ CoordinateAlgebra.D SelectedPrimary.h := hx 2
      have h2 : (1 - t) ^ CoordinateAlgebra.D SelectedPrimary.h ≤ 1 :=
        Real.rpow_le_one hτ.le (by linarith) (by unfold CoordinateAlgebra.D; linarith)
      have h4 := mul_le_mul_of_nonneg_left h2 hc₂.le
      linarith
  -- So the compact velocity is the base velocity, which is bounded from below on the box.
  have heq := velocity_eq_base_of_scale E hmono (by linarith) ht hplateau (by linarith) ha2
    (Or.inl hX)
  refine ⟨heq, ?_⟩
  rw [heq]
  exact hbox _ hκ0 (min_le_left _ _) t (by linarith) ht x hx

/-- **Concentration of the compact velocity.** For stage sequences with `ExteriorStages` and a
strictly increasing schedule with `a₀ > 0`, the compact velocity built from the cut sums
concentrates with speed exponent `1/2 + h`, volume exponent `3/2 - h` and constant `j/8`, where
`h` is the exponent and `j > 0` the axis amplitude of the selected profile. That is: there are
`V > 0` and `T < 1` such that for `T < t < 1` the velocity has norm at least
`(j/8) (1 - t)^(-(1/2 + h))` on a measurable set of volume at least `V (1 - t)^(3/2 - h)`.

The statement is at viscosity one, for a family of velocities: every stage sequence with
`ExteriorStages` (the stages of the proof of Theorem 1.1 are one) and every strictly increasing
schedule with `a₀ > 0`. It is a lower bound. Beyond the energy bound of Theorem 1.1 no upper
bound for a norm of the velocity is proved.

Why it matters: it says what a zoom into the singular point has to follow: a speed of at least
`(j/8) (1 - t)^(-(1/2 + h))` on sets of volume at least `V (1 - t)^(3/2 - h)`; in the proof the
sets are boxes around the origin with that volume up to a constant. Hence the `L³` norm tends
to infinity (`Concentrates.tendsto_eLpNorm_three`) and the scale-invariant mixed norms are
infinite (`Concentrates.lintegral_time_eq_top_of_critical`). It is the field `concentrates` of
`NavierStokesR3.QuantitativeProperties`.
Proof idea: `concentrates_of_axial` with the boxes of `exists_velocity_lower`, on which the
velocity is the base velocity and its axial component is at least `(j/8) (1 - t)^(-(1/2 + h))`. -/
@[answers zoom : family]
theorem exists_concentrates (E : SelectedExteriorPrefix.ExteriorStages B Nr A D P)
    (hmono : StrictMono a) (ha0 : 0 < a 0) :
    ∃ V T : ℝ, Concentrates
      (R3CompactCandidate.velocity
        (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
          (PhysicalWaveSum.physicalQ SelectedPrimary.h) A)
        (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
          (PhysicalWaveSum.physicalQ SelectedPrimary.h) D)) volume
      (1 / 2 + SelectedPrimary.h) (3 / 2 - SelectedPrimary.h)
      (SelectedPrimary.nominal.axis.j / 8) V T := by
  obtain ⟨c₁, c₂, T, hc₁, hc₂, hT, hu⟩ := exists_velocity_lower E hmono ha0
  exact ⟨_, T, concentrates_of_axial
    (div_pos SelectedPrimary.nominal.axis.small.j_pos (by norm_num)) hc₁ hc₂ hT
    fun t hTt ht x hx ↦ (hu t hTt ht x hx).2⟩

end Candidate

end NavierStokes.CriticalNorms

