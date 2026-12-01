/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Quantitative.ScaleMoments
import NavierStokes.Robustness.StageOscillation
import Questions.NavierStokes

/-!
# The residual after `J` correction cycles, and the number of cycles the bound needs

## Motivation

Question `truncation` (Hou's fourth question; thought experiment `truncate-cycles`): if the
correction iteration is stopped after `J` cycles, how large is the force that is left near the
singular point, and how many cycles does a bounded force need? The correction iteration of
Section 9 produces, for every `J`, a stage field: the uncut partial sum of the construction
after `J` cycles. Its Navier–Stokes residual is the force that would make the stage field a
solution, so it measures what a construction truncated after `J` cycles costs. This module
bounds that residual near the singular point `(t, x) = (1, 0)` by a power of the similarity
scale times a power of its logarithm, for the selected profile (`h = SelectedPrimary.h`) and
every number of cycles `J`. For every `h > 0` it computes from which `J` on the exponent of the
bound is positive; the residual of the selected profile is then bounded near that point.

## The idea

In the chart of a band the residual of the stage after `J` cycles is small by a power of the
band scale, and every cycle adds a fixed amount to that power. The way back from the chart to
physical space costs a fixed power of the band scale, the degree of the residual. A point near
the singular point lies in a band whose scale is comparable to its similarity scale. So the two
powers combine to one power of the similarity scale, and the slowly varying factors of the
chart bound become powers of its logarithm. Outside the active cone the stage field is the base
field near the point, and the residual of the base field is at most a constant times every
power of the similarity scale there.

The bound has the form of the paper's (9.18) at order zero, `q^(h σ_J - K₀)` up to logarithms.
The paper states (9.18) with constants `K_m` that do not depend on the cycle and does not
evaluate them. An admissible value, `K₀ = 3/2 + 3h/2`, is derived here: the chart residual of
stage `J` is bounded by `Q_n^(h (1/2 + σ_J))` up to powers of `S_n`, with the order `1/2 + σ_J`
of (9.8), and the physical residual of a band is the chart residual times `Q_n^(-(2A + 1/2))`,
so the exponent is `h (1/2 + σ_J) - (3/2 + 2h) = h σ_J - (3/2 + 3h/2)`. The bounds here are
proved near the singular point, from times `t < 1`, not on the whole common domain
`0 < q < q_big` of the stage fields. The same exponent is printed in the second reference below
(the display after (4.7) there, with `λ² = q` and `δ = 2h`).

## Main results

Here `q` is the similarity scale `PhysicalWaveSum.physicalQ h`, `σ_J = 1/5 + J/10` is the stage
parameter of (9.8), `Q_n = 2^(-n)` and `S_n = n²` are the scales of band `n`, and
`residualDegree h = 2A + 1/2 = 3/2 + 2h` is the degree by which the chart residual of a band is
rescaled. The filter `GlobalBaseError.originPast` is `𝓝[SpacetimeEndpoint.openPast 1] (1, 0)`, the
approach to the singular point from times `t < 1`; it is the filter of
`MixedCandidateAssembly.StageEstimates.finite_residual`. "Near the singular point" means along
this filter. The statements about the stages are above the geometric threshold, at viscosity
one.

* **definition** `NavierStokes.StageResidual.exponent`:
  `exponent h J = h (1/2 + σ_J) - (3/2 + 2h) = h J / 10 - (3/2 + 13 h / 10)`, the exponent of the
  bound after `J` cycles (`NavierStokes.StageResidual.exponent_eq`).
* **definition** `NavierStokes.StageResidual.stageResidual`: `stageResidual B N0 hN J` is the
  Navier–Stokes residual, at viscosity one, of the uncut stage-`J` field of the construction
  with budget `B` and threshold `N0` (`StageOscillation.velocity`, `StageOscillation.pressure`).
* **definition** `NavierStokes.StageResidual.jetExponent`:
  `jetExponent h J m = exponent h J - 1 - m (m + 2 + 2h)`, the exponent of the bound of the
  library for the derivatives of order `m`.
* **construction** `NavierStokes.StageResidual.stage_norm_residual_le_log`: for every stage `J`
  of the selected construction there are `C ≥ 0` and `k` such that the residual of the uncut
  stage-`J` field is at most `C q^(exponent h J) (1 + |log q|)^k` near the singular point, with
  `h = SelectedPrimary.h`. An upper bound; `C` and `k` depend on `J`.
* **general lemma** `NavierStokes.StageResidual.exponent_pos_iff`,
  `NavierStokes.StageResidual.lt_of_exponent_pos`: arithmetic, for every `h > 0`: the exponent
  is positive exactly for `J > 15 / h + 13`, and for `0 < h ≤ h₀` a positive exponent needs
  `J > 15 / h₀ + 13`. A property of the exponent of the upper bound, not a threshold for the
  force.
* **construction** `NavierStokes.StageResidual.selected_le_of_exponent_pos`,
  `NavierStokes.StageResidual.stage_residual_tendsto_zero`: the exponent `h` of the construction
  is at most `1/1000`, so a positive exponent needs `J ≥ 15014`. If `15 / h + 13 < J`, the
  residual of the uncut stage-`J` field tends to zero at the singular point.
* **construction** `NavierStokes.StageResidual.stage_iteratedFDeriv_residual_le`,
  `NavierStokes.StageResidual.stage_iteratedFDeriv_residual_tendsto_zero`: for every order `m`
  the derivative of order `m`, jointly in `(t, x)`, of the residual of the uncut stage-`J` field
  is at most `C q^(jetExponent h J m)` near the singular point: the rate of the library with its
  loss evaluated (`NavierStokes.StageResidual.fixedLoss_eq`,
  `NavierStokes.StageResidual.jetRate_eq`). If `J > (25 + 10 M (M + 2)) / h + 13 + 20 M`, the
  derivatives of every order `m ≤ M` tend to zero at the singular point; for `M = 0` this asks
  for more cycles than `stage_residual_tendsto_zero`.
* **general lemma** `NavierStokes.StageResidual.jetExponent_pos_iff`: arithmetic, for every `h > 0`:
  `jetExponent h J m` is positive exactly for `J > (25 + 10 m (m + 2)) / h + 13 + 20 m`.
* **construction** `NavierStokes.StageResidual.stage_lintegral_residual_lt_top`: for every stage
  `J` there are `T₀ < 1` and `ρ₀ > 0` such that for every `p ≥ 0` with
  `p · (-exponent h J) < 5/2 - h` the iterated lower integral of the `p`-th power of the
  residual of the uncut stage-`J` field, over the closed ball of radius `ρ₀` and then over the
  times `T₀ < t < 1`, is finite.
* **general lemma** `NavierStokes.StageResidual.mul_neg_exponent_lt_iff`,
  `NavierStokes.StageResidual.mul_neg_exponent_five_thirds_lt_iff`: arithmetic, for `h > 0` and
  `p > 0`: `p · (-exponent h J) < 5/2 - h` exactly when
  `J > 15 / h + 13 - (25 - 10 h) / (h p)`. This is the condition under which
  `stage_lintegral_residual_lt_top` and `NavierStokes.TruncatedFlow.lintegral_force_lt_top`
  give a finite `p`-th moment. For `p = 5/3` it is `J > 19`, for every `h > 0`.
* **family** `NavierStokes.StageResidual.norm_residual_le_log`,
  `NavierStokes.StageResidual.norm_residual_le`,
  `NavierStokes.StageResidual.residual_tendsto_zero`,
  `NavierStokes.StageResidual.iteratedFDeriv_residual_tendsto_zero`,
  `NavierStokes.StageResidual.lintegral_residual_lt_top`: the same statements for every state
  with the cycle invariant at accuracy `σ` and the base error of the construction, with physical
  fields of its state from a band `N ≥ 4` on. There are `C` and `k` with
  `‖R‖ ≤ C q^(h (1/2 + σ) - (3/2 + 2h)) (1 + |log q|)^k` near the singular point, and for every
  `δ > 0` a `C` with `‖R‖ ≤ C q^(h (1/2 + σ) - (3/2 + 2h) - δ)`. If `h (1/2 + σ) > 3/2 + 2h`,
  the residual tends to zero at the singular point; if `fixedLoss M < h (1/2 + σ)`, so do its
  derivatives of every order `m ≤ M`. The moments are finite as for the stages, with
  `e = h (1/2 + σ) - (3/2 + 2h)` in place of `exponent h J`.
* **family** `NavierStokes.StageResidual.exists_band_bound`,
  `NavierStokes.StageResidual.norm_residual_le_of_selectedGeometry`: for a state realization
  with the selected band geometry on a set `S` (inner radius `a > 0`) and native bounds of gain
  `γ` and loss `loss` for its chart residual, the physical residual at every point `w` of `S`
  before the singular time and every band `n ≥ N` with `q(w) ≤ Q_n < 2 q(w)` is at most
  `A Q_n^(γ - loss 0 - residualDegree h) S_n^p`, with `A` and `p` independent of the point and
  the band. So it is at most `C q^(γ - loss 0 - residualDegree h) (1 + |log q|)^k` at the points
  of `S` with `q ≤ Q_N`, for `0 < h < 1/2`.
* **family** `NavierStokes.StageResidual.norm_iteratedFDeriv_residual_le_exterior`,
  `NavierStokes.StageResidual.norm_residual_le_exterior`: for all physical fields of a cycle
  state, outside the active cone `X_a ≤ r² / (2 q) ≤ X_b` the residual is that of the base flow
  near the point, so for every real `β` it is at most `D q^β` near the singular point, and so is
  its derivative of every order, with a constant that does not depend on the state; in
  particular it is bounded there.
* **general lemma** `NavierStokes.StageResidual.lintegral_lt_top_of_bounds`: the count
  `ScaleMoments.lintegral_lt_top_of_log_bound` for every field with a bound
  `C q^e (1 + |log q|)^k` near the singular point and a bound outside the active cone of the
  construction.

## Relations

* Strengthened here, at order zero: the default library has
  `NavierStokes.SelectedCycleResidualBounds.Invariant.residual_jetRate` with the rate
  `h (1/2 + σ_J) - fixedLoss 0`, which is `h J / 10 - (5/2 + 13 h / 10)` (`jetRate_eq` at order
  zero) and is positive exactly for `J > 25 / h + 13` (`jetExponent_pos_iff` at order zero).
  `stage_norm_residual_le_log` has `exponent h J = h J / 10 - (3/2 + 13 h / 10)` with a power of
  `1 + |log q|`; it is larger than the retained rate by one and positive exactly for
  `J > 15 / h + 13` (`exponent_pos_iff`). The retained rate carries the loss
  `fixedLoss 0 = residualDegree h + 1` (`fixedLoss_eq` at order zero), one full power of `q`
  more than the degree of the residual: the pullback estimate of the library absorbs the powers
  of `S_n`, which are powers of `|log q|`, into `Q_n^(-1)`
  (`PhysicalGraphBounds.stripped_class_physical_bound`). The chart rate keeps them.
  `norm_residual_le` with `δ = 1` is the statement of the library at order zero.
* Evaluated here, at positive order: for the derivatives of order `m` this module uses the
  retained rate. Its loss is `fixedLoss m = residualDegree h + 1 + m (m + 2 + 2h)`
  (`fixedLoss_eq`), so the rate is `jetExponent h J m = exponent h J - 1 - m (m + 2 + 2h)`
  (`jetRate_eq`), positive exactly for `J > (25 + 10 m (m + 2)) / h + 13 + 20 m`
  (`jetExponent_pos_iff`).
* Inside the module: the statements for the stages are the statements for a state with the
  invariant, applied to the state of stage `J` (`NavierStokes.StageOscillation.stage_invariant`,
  `NavierStokes.SelectedCandidateAssembly.physicalData`). `norm_residual_le` and
  `residual_tendsto_zero` are corollaries of `norm_residual_le_log`.
  `selected_le_of_exponent_pos` is a corollary of `lt_of_exponent_pos`, which is a corollary of
  `exponent_pos_iff`. `mul_neg_exponent_five_thirds_lt_iff` is the case `p = 5/3` of
  `mul_neg_exponent_lt_iff`. The moments are `lintegral_lt_top_of_bounds`, a corollary of
  `NavierStokes.ScaleMoments.lintegral_lt_top_of_log_bound`.
* Used later: `NavierStokes.TruncatedFlow.force_norm_le_log`,
  `NavierStokes.TruncatedFlow.force_tendsto_zero`,
  `NavierStokes.TruncatedFlow.force_iteratedFDeriv_tendsto_zero` and
  `NavierStokes.TruncatedFlow.lintegral_force_lt_top` carry these bounds to the force of the
  stage sum cut after `J` cycles. `NavierStokes.Experiments.Cycles` computes the numbers of
  cycles that follow from `exponent` and `jetExponent`.

## What stays open

All bounds are upper bounds. No lower bound of power type for the residual of a stage field is
proved (the oscillation lower bound of `NavierStokes.StageOscillation` is smaller than every
power of `q`), so nothing here says that the residual is unbounded after at most `15 / h + 13`
cycles, or that a moment is infinite when the condition on `p` and `J` fails: the statements
about `exponent` and `jetExponent` are statements about the exponents of the bounds, and
nothing shows that these exponents cannot be improved. The moments are iterated lower
integrals over a small cylinder that ends at the singular time, space first. At
`J = 15 / h + 13` the exponent is zero and the bound is a power of the logarithm. The constants
`C`, `k` depend on the stage (and on `δ`) and are not evaluated. The exponent `exponent h J` is
proved for the value of the residual only; for its derivatives the rates are those of the
library, with the loss `fixedLoss m`, which is quadratic in the order `m` and is not the loss
(9.19) of the paper. The stage fields are the uncut partial sums on the common domain
`0 < q < q_big`, at viscosity one; nothing is said here about the summed field of Theorem 1.1 or
about a solution of the equations with a truncated force. The stage sum cut after `J` cycles,
with its cutoffs and its localization, is the subject of `NavierStokes.TruncatedFlow`.

## Implementation notes

This file uses the theorems `stateRealization`, `native_residual`, `native_restrict`,
`selectedGeometry_polar`, `realization_native_smooth`, `exterior_germs` and
`origin_positive_small` of `NavierStokes.Actual.Cycle.ResidualBounds`, and `comparable_rpow` of
`NavierStokes.Torus.Coordinates.GraphBounds`. The proof of `norm_residual_le_log` follows
`SelectedCycleResidualBounds.Invariant.residual_jetRate` at order zero. It does not use the
pullback estimate `PhysicalResidualJetBounds.cartesianPull_jet_bound`: at order zero the chart
identity `PhysicalResidualJetBounds.ChartIdentity` is a pointwise identity, the rotating basis is
bounded, and the power `S_n^p` of the native bound is kept.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Definition 9.4: the stage parameters (9.8); Lemma 9.8: the residual bound (9.18) of the finite
  partial sums and the derivative losses (9.19).
* Z. Lei, X. Ren, *Finite-time blowup for Navier–Stokes with smooth forcing. Part II. Residual
  correction via oscillatory pulses*, [arXiv:2611.06869v1](https://arxiv.org/abs/2611.06869v1).
  Section 4, the display after (4.7): the force after stage `j` is bounded by a power of the
  band index times `λ^((0.1 j - 1.3) δ - 3)`; with `λ² = q` and `δ = 2h` this is the exponent
  `exponent h j` of this file.
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.SelectedInitialization (Index)

noncomputable section

namespace NavierStokes.StageResidual

open Set Filter CorrectionState CorrectionStep CorrectionInitialization ProblemStatement
open PhysicalResidualJetBounds (Cylinder polarGraph residual residualDegree rotationBase vectorMap
  NativeBounds StateRealization)
open SelectedCycleResidualBounds (Invariant SelectedGeometry PhysicalData fixedLoss)
open PhysicalWaveSum (preterminal physicalQ)
open ScaleMoments (exists_log_pow_le rpow_mul_log_pow_le lintegral_lt_top_of_log_bound
  tendsto_zero_of_le_rpow)
open scoped Topology

open NavierStokes.SelectedCycleResidualBounds.Invariant (stateRealization native_residual)
open NavierStokes.SelectedCycleResidualBounds (native_restrict selectedGeometry_polar
  realization_native_smooth origin_positive_small)
open NavierStokes.SelectedCycleResidualBounds.PhysicalFields (exterior_germs)
open NavierStokes.PhysicalGraphBounds (comparable_rpow)

/-! ## Scalar facts -/

/-- A power of the slow scale `S_n = n²` is a power of `|log q|` when `q ≤ Q_n = 2^(-n)`:
`S_n^p ≤ (1 / log 2)^(2p) (1 + |log q|)^(2p)`. -/
private theorem S_pow_le_log (p : ℕ) {q : ℝ} {n : ℕ} (hq : 0 < q) (hlo : q ≤ ChartScales.Q n) :
    ChartScales.S n ^ p ≤ (1 / Real.log 2) ^ (2 * p) * (1 + |Real.log q|) ^ (2 * p) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hQ : Real.log (ChartScales.Q n) = -(n : ℝ) * Real.log 2 := by
    change Real.log ((2 : ℝ) ^ (-(n : ℝ))) = _
    rw [Real.log_rpow two_pos]
  have hmono : Real.log q ≤ Real.log (ChartScales.Q n) := Real.log_le_log hq hlo
  rw [hQ] at hmono
  have hn : (n : ℝ) ≤ 1 / Real.log 2 * (1 + |Real.log q|) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hlog2]
    linarith [neg_abs_le (Real.log q), abs_nonneg (Real.log q)]
  change ((n : ℝ) ^ 2) ^ p ≤ _
  rw [← pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg n) hn _

/-- The rotating Cartesian basis of a polar chart has operator norm at most a constant that does
not depend on the chart or on the point. -/
private theorem norm_rotationBase_le (a : ℝ) (j : PolarCharts.Index) (x) :
    ‖rotationBase a j x‖ ≤ (‖CylindricalResidual.horizontal‖ + ‖CylindricalResidual.connection‖ +
      ‖CylindricalResidual.vertical‖) * ‖vectorMap‖ := by
  have hframe (θ : ℝ) : ‖CylindricalResidual.frame θ‖ ≤ ‖CylindricalResidual.horizontal‖ +
      ‖CylindricalResidual.connection‖ + ‖CylindricalResidual.vertical‖ := by
    have hc : ‖Real.cos θ • CylindricalResidual.horizontal‖ ≤
        ‖CylindricalResidual.horizontal‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one θ)
    have hs : ‖Real.sin θ • CylindricalResidual.connection‖ ≤
        ‖CylindricalResidual.connection‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one θ)
    unfold CylindricalResidual.frame
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hc hs)) le_rfl)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (hframe _) (norm_nonneg _))

/-- For `h > 0`, `0 < h J / 10 - (a + b h / 10)` exactly when `J > 10 a / h + b`. -/
private theorem pos_iff_lt {h : ℝ} (hh : 0 < h) (a b : ℝ) (J : ℕ) :
    0 < h * J / 10 - (a + b * h / 10) ↔ 10 * a / h + b < J := by
  have h1 : 10 * a / h + b < (J : ℝ) ↔ 10 * a < ((J : ℝ) - b) * h := by
    rw [← lt_sub_iff_add_lt, div_lt_iff₀ hh]
  have h2 : ((J : ℝ) - b) * h = h * J - b * h := by ring
  rw [h1, h2]
  constructor <;> intro hJ <;> linarith

/-! ## The residual at a point of the selected band -/

section Geometry

variable {a b h gain : ℝ} {loss : ℕ → ℝ} {N Δ : ℕ} {gap : ℕ → ℕ} {U V : Set Cylinder}
  {S : Set SpaceTime} {c : Context Point} {s : State Point} {p₀ : ℕ → Cylinder → ℝ}
  {u : VelocityField} {P : PressureField}

/-- **The physical residual in a band.** Let `(u, P)` realize a correction state on the bands
`n ≥ N`, with the selected band geometry on a set `S` and inner radius `a > 0`, and let the chart
residual of the state have native bounds of gain `γ` with the loss `loss`. Then there are `A ≥ 0`
and `p` such that for every band `n ≥ N` and every point `w` of `S` before the singular time with
`q(w) ≤ Q_n < 2 q(w)`,
`‖R(u, P)(w)‖ ≤ A Q_n^(γ - loss 0 - residualDegree h) S_n^p`. Only the native bound of order
zero is used. The power of `S_n` is the one of that bound; no power of `Q_n` is given away.

Why it matters: this is where the exponent of the residual is one better than the retained rate
of the library, which gives away a full power of `Q_n` for the powers of `S_n`.
Proof idea: the point lies in a polar chart of the band. There the physical residual is the
chart residual, moved by a bounded rotating basis and multiplied by `Q_n^(-residualDegree h)`
(the chart identity); the chart residual has the native bound. -/
theorem exists_band_bound (r : StateRealization h N gap U c s p₀ u P)
    (g : SelectedGeometry a b h N Δ gap U V S) (ha : 0 < a)
    (hf : NativeBounds N V gain loss (fun (_ : Unit) ↦ LiftedMeanResidual.fullResidual c s)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ p : ℕ, ∀ n, N ≤ n → ∀ w, w ∈ preterminal → w ∈ S →
      physicalQ h w ≤ ChartScales.Q n → ChartScales.Q n < 2 * physicalQ h w →
        ‖residual u P w‖ ≤
          A * ChartScales.Q n ^ (gain - loss 0 - residualDegree h) * ChartScales.S n ^ p := by
  obtain ⟨A, hA, p, hb⟩ := hf.bounds 0
  set K : ℝ := (‖CylindricalResidual.horizontal‖ + ‖CylindricalResidual.connection‖ +
    ‖CylindricalResidual.vertical‖) * ‖vectorMap‖ with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K * A, mul_nonneg hK0 hA, p, ?_⟩
  intro n hn w hw hwS hlo hhi
  -- the point lies in a polar chart `j` of band `n`, in the domain of the native bound
  have hann := g.annulus n hn w hw hlo hhi hwS
  obtain ⟨j, hj⟩ := PolarCharts.annulus_covered ha hann
  have hc := PolarCharts.sector_subset_chartDomain ha j hj
  have hdom := g.in_domain n hn w hw hlo hhi hwS j hc
  have hcl := g.in_closure n hn w hw hlo hhi hwS j hc
  have hsmooth := realization_native_smooth r hn
  have hQ := ChartScales.Q_pos n
  have hbound : ‖LiftedMeanResidual.fullResidual c s n (polarGraph a h j n (gap n) w)‖ ≤
      A * ChartScales.Q n ^ (gain - loss 0) * ChartScales.S n ^ p := by
    have h0 := LocalPhysicalCopyBounds.jet_bound_at_closure
      (hsmooth.contDiffAt (r.domain_open.mem_nhds hdom)) hcl 0
      (fun z hz ↦ hb () n hn z hz 0 le_rfl)
    simpa only [norm_iteratedFDeriv_zero] using h0
  -- the chart identity: the physical residual is the rescaled, rotated chart residual
  rw [(r.chartIdentity ha) n hn j w hw hc hdom]
  change ‖ChartScales.Q n ^ (-residualDegree h) •
    rotationBase a j (PhysicalGraphBounds.scaledRadial n w)
      (LiftedMeanResidual.fullResidual c s n (polarGraph a h j n (gap n) w))‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hQ _).le]
  calc
    _ ≤ ChartScales.Q n ^ (-residualDegree h) *
        (K * (A * ChartScales.Q n ^ (gain - loss 0) * ChartScales.S n ^ p)) :=
      mul_le_mul_of_nonneg_left (((rotationBase a j _).le_opNorm _).trans
        (mul_le_mul (norm_rotationBase_le a j _) hbound (norm_nonneg _) hK0))
        (Real.rpow_pos_of_pos hQ _).le
    _ = K * A * ChartScales.Q n ^ (gain - loss 0 - residualDegree h) * ChartScales.S n ^ p := by
      rw [sub_eq_add_neg (gain - loss 0), Real.rpow_add hQ]
      ring

/-- **The physical residual on the selected set.** In the setting of `exists_band_bound`, with
`0 < h < 1/2`, there are `C ≥ 0` and `k` with
`‖R(u, P)(w)‖ ≤ C q(w)^(γ - loss 0 - residualDegree h) (1 + |log q(w)|)^k` at every point `w` of
`S` before the singular time with `q(w) ≤ Q_N`: such a point lies in a band `n ≥ N` with
`q(w) ≤ Q_n < 2 q(w)`, and `S_n = n²` is at most a constant times `(1 + |log q(w)|)²`.

Why it matters: the bound of a band becomes a bound in the similarity scale of the point, which
is the variable in which the residual is measured near the singular point. -/
theorem norm_residual_le_of_selectedGeometry (r : StateRealization h N gap U c s p₀ u P)
    (g : SelectedGeometry a b h N Δ gap U V S) (hh : 0 < h) (hh1 : h < 1 / 2) (ha : 0 < a)
    (hf : NativeBounds N V gain loss (fun (_ : Unit) ↦ LiftedMeanResidual.fullResidual c s)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ w, w ∈ preterminal → physicalQ h w ≤ ChartScales.Q N → w ∈ S →
      ‖residual u P w‖ ≤ C * physicalQ h w ^ (gain - loss 0 - residualDegree h) *
        (1 + |Real.log (physicalQ h w)|) ^ k := by
  obtain ⟨A, hA, p, hb⟩ := exists_band_bound r g ha hf
  set ρ : ℝ := gain - loss 0 - residualDegree h with hρ
  have hlog2 : 0 ≤ (1 / Real.log 2) ^ (2 * p) :=
    pow_nonneg (one_div_pos.2 (Real.log_pos one_lt_two)).le _
  have h2 : (0 : ℝ) ≤ 2 ^ |ρ| := (Real.rpow_pos_of_pos two_pos _).le
  refine ⟨A * 2 ^ |ρ| * (1 / Real.log 2) ^ (2 * p),
    mul_nonneg (mul_nonneg hA h2) hlog2, 2 * p, fun w hw hsmall hwS ↦ ?_⟩
  have hq := PhysicalWaveSum.physicalQ_pos hh hh1 hw
  obtain ⟨n, hn, hlo, hhi⟩ := PhysicalMeanJetBounds.exists_comparable_band N hq hsmall
  have hS : 0 ≤ ChartScales.S n ^ p := pow_nonneg (sq_nonneg (n : ℝ)) p
  have hqρ : 0 ≤ physicalQ h w ^ ρ := (Real.rpow_pos_of_pos hq _).le
  calc
    ‖residual u P w‖ ≤ A * ChartScales.Q n ^ ρ * ChartScales.S n ^ p :=
      hb n hn w hw hwS hlo hhi
    _ ≤ A * (2 ^ |ρ| * physicalQ h w ^ ρ) *
        ((1 / Real.log 2) ^ (2 * p) * (1 + |Real.log (physicalQ h w)|) ^ (2 * p)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (comparable_rpow hq (by linarith) hhi.le _) hA)
        (S_pow_le_log p hq hlo) hS (mul_nonneg hA (mul_nonneg h2 hqρ))
    _ = _ := by ring

end Geometry

/-! ## States with the cycle invariant -/

section Invariant

variable {B N0 N : ℕ} {σ : ℝ} {x : CycleState (Index B N0)} {u : VelocityField}
  {P : PressureField}

/-- Near the singular point, before time one, the similarity scale is below `Q N`. -/
private theorem eventually_q_lt (N : ℕ) : ∀ᶠ w in GlobalBaseError.originPast,
    physicalQ SelectedPrimary.h w < ChartScales.Q N :=
  (GlobalBaseError.originPast_q_tendsto_zero SelectedPrimary.outgoing.data.h_pos
    SelectedPrimary.outgoing.data.h_lt_half).eventually (gt_mem_nhds (ChartScales.Q_pos N))

/-- **Outside the active cone the residual of a state is that of the base flow, with its
derivatives.** For every budget `B`, every order `m` and every real `β` there is `D ≥ 0` such
that, for all physical fields `(u, P)` of a cycle state from a band `N` on, the derivative of
order `m` of the residual `R(u, P)`, jointly in `(t, x)`, has norm at most `D q(w)^β` at the
points `w` near the singular point `(1, 0)`, before time one, outside the active cone
`X_a ≤ r² / (2 q) ≤ X_b`. There the fields are the base fields near `w`, so the residual has the
germ of the residual of the base flow, which has every rate at every order
(`SelectedCycleResidualBounds.base_exterior_jetRate`). The constant is that of the base flow:
it does not depend on the state or on the fields; the neighbourhood does.

Why it matters: near the singular point the corrections of the cycles live in the active cone,
so outside it no number of cycles changes the residual, and the bounds in the cone are the only
ones that depend on the stage. -/
theorem norm_iteratedFDeriv_residual_le_exterior (B m : ℕ) (β : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (N0 N : ℕ) (x : CycleState (Index B N0)) (u : VelocityField)
      (P : PressureField), PhysicalData B N x.state u P →
      ∀ᶠ w in GlobalBaseError.originPast, w ∉ SelectedPolarCoverage.active →
        ‖iteratedFDeriv ℝ m (residual u P) w‖ ≤ D * physicalQ SelectedPrimary.h w ^ β := by
  obtain ⟨D, hD, hout⟩ := SelectedCycleResidualBounds.base_exterior_jetRate B m β
  rw [Filter.eventually_inf_principal] at hout
  refine ⟨D, hD, fun N0 N x u P d ↦ ?_⟩
  filter_upwards [hout, eventually_q_lt N, GlobalBaseError.originPast_before] with w hbw hsw hw hs
  have hg := exterior_germs d hw hsw hs
  have he : residual u P =ᶠ[𝓝 w] _ := ResidualRegularity.residual_eventuallyEq hg.1 hg.2
  rw [(he.iteratedFDeriv ℝ m).eq_of_nhds]
  exact hbw hs

/-- **Outside the active cone the residual of a state is bounded by every power of the scale.** The
case `m = 0` of `norm_iteratedFDeriv_residual_le_exterior` for one state (that theorem also says
that the constant does not depend on the state): for every real `β` there is `D ≥ 0` such that
`‖R(u, P)(w)‖ ≤ D q(w)^β` at the points `w` near the singular point `(1, 0)`, before time one,
outside the active cone `X_a ≤ r² / (2 q) ≤ X_b`. For `β = 0` the residual is bounded there.

Why it matters: the bound in the cone extends to a bound near the singular point
(`norm_residual_le_log`), and the moments need the residual bounded beyond the cone. -/
theorem norm_residual_le_exterior (d : PhysicalData B N x.state u P) (β : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ w in GlobalBaseError.originPast, w ∉ SelectedPolarCoverage.active →
      ‖residual u P w‖ ≤ D * physicalQ SelectedPrimary.h w ^ β := by
  obtain ⟨D, hD, hout⟩ := norm_iteratedFDeriv_residual_le_exterior B 0 β
  exact ⟨D, hD, (hout N0 N x u P d).mono fun w hw hs ↦ by
    simpa only [norm_iteratedFDeriv_zero] using hw hs⟩

/-- **The residual of a state with the invariant.** Above the geometric threshold, let the cycle
state `x` satisfy the invariant at accuracy `σ`, with the base error of the construction, and let
`(u, P)` be physical fields of its state from band `N ≥ 4` on. Then there are `C ≥ 0` and `k`
such that `‖R(u, P)(w)‖ ≤ C q(w)^(h (1/2 + σ) - residualDegree h) (1 + |log q(w)|)^k` for `w`
near the singular point `(1, 0)` before time one. Here `h (1/2 + σ)` is the gain of the chart
residual of the state and `residualDegree h = 3/2 + 2h` (`residualDegree_eq`). This is an upper
bound; `C` and `k` depend on the state.

Why it matters: the size of the residual near the singular point is read from the accuracy `σ`
of the state alone; for the state of stage `J` this is `stage_norm_residual_le_log`.
Proof idea: in the active cone, `norm_residual_le_of_selectedGeometry` for the polar charts of
the construction, with the native bound of the chart residual that the invariant gives;
outside it, `norm_residual_le_exterior` with the same exponent. -/
theorem norm_residual_le_log (H : Invariant σ x)
    (hGeom : SelectedCarrierGeometry.geometricThreshold ≤ N0) (hN : 4 ≤ N)
    (hbase : x.state.errors.base = SelectedInitialMean.baseError B)
    (d : PhysicalData B N x.state u P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ᶠ w in GlobalBaseError.originPast, ‖residual u P w‖ ≤
      C * physicalQ SelectedPrimary.h w ^
        (SelectedPrimary.h * (1 / 2 + σ) - residualDegree SelectedPrimary.h) *
          (1 + |Real.log (physicalQ SelectedPrimary.h w)|) ^ k := by
  have hh := SelectedPrimary.outgoing.data.h_pos
  have hh1 := SelectedPrimary.outgoing.data.h_lt_half
  have hr := stateRealization H SelectedPolarCoverage.nativeDomain_open (fun z hz ↦ hz.1.2)
    (fun z hz ↦ hz.1.1) hbase d
  obtain ⟨C, hC, k, hb⟩ := norm_residual_le_of_selectedGeometry hr (selectedGeometry_polar N) hh
    hh1 SelectedPolarCoverage.inner_pos
    (native_restrict (native_residual H hGeom hbase) hN (Subset.refl _))
  simp only [Nat.cast_zero, mul_zero, sub_zero] at hb
  obtain ⟨D, hD, hout⟩ := norm_residual_le_exterior d
    (SelectedPrimary.h * (1 / 2 + σ) - residualDegree SelectedPrimary.h)
  have hsmall := eventually_q_lt N
  refine ⟨D + C, add_nonneg hD hC, k, ?_⟩
  filter_upwards [hout, hsmall, GlobalBaseError.originPast_before] with w hbw hsw hw
  have hpow := (Real.rpow_pos_of_pos (PhysicalWaveSum.physicalQ_pos hh hh1 hw)
    (SelectedPrimary.h * (1 / 2 + σ) - residualDegree SelectedPrimary.h)).le
  have hlog : 1 ≤ (1 + |Real.log (physicalQ SelectedPrimary.h w)|) ^ k :=
    one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
  by_cases hs : w ∈ SelectedPolarCoverage.active
  · exact (hb w hw hsw.le hs).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD) hpow) (zero_le_one.trans hlog))
  · exact ((hbw hs).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) hpow)).trans
      (le_mul_of_one_le_right (mul_nonneg (add_nonneg hD hC) hpow) hlog)

/-- **The same bound with a pure power.** In the setting of `norm_residual_le_log`, for every
`δ > 0` there is `C ≥ 0` with `‖R(u, P)(w)‖ ≤ C q(w)^(h (1/2 + σ) - residualDegree h - δ)` for `w`
near the singular point before time one. The library's
`SelectedCycleResidualBounds.Invariant.residual_jetRate` at order zero is the case `δ = 1`
(`fixedLoss_eq` at order zero).

Why it matters: a bound by a pure power is the form that gives limits, and it shows that the
rate of the library at order zero loses a full power where any `δ > 0` is enough.
Proof idea: `norm_residual_le_log`, with the logarithm replaced by `M q^(-δ)`
(`ScaleMoments.exists_log_pow_le`). -/
theorem norm_residual_le (H : Invariant σ x)
    (hGeom : SelectedCarrierGeometry.geometricThreshold ≤ N0) (hN : 4 ≤ N)
    (hbase : x.state.errors.base = SelectedInitialMean.baseError B)
    (d : PhysicalData B N x.state u P) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ w in GlobalBaseError.originPast, ‖residual u P w‖ ≤
      C * physicalQ SelectedPrimary.h w ^
        (SelectedPrimary.h * (1 / 2 + σ) - residualDegree SelectedPrimary.h - δ) := by
  obtain ⟨C, hC, k, hb⟩ := norm_residual_le_log H hGeom hN hbase d
  obtain ⟨M, hM, hlog⟩ := exists_log_pow_le k hδ
  refine ⟨C * M, mul_nonneg hC hM, ?_⟩
  filter_upwards [hb, origin_positive_small] with w hw hq
  exact hw.trans (rpow_mul_log_pow_le hC hq.1 (hlog _ hq.1 hq.2) _)

/-- **A state of high accuracy has a residual that tends to zero.** In the setting of
`norm_residual_le_log`, if `h (1/2 + σ) > residualDegree h` then the residual of `(u, P)` tends to
zero at the singular point `(1, 0)` from times before one; in particular it is bounded near that
point.

Why it matters: it names the accuracy from which the force that makes the state a solution is
bounded near the singular point. It is a sufficient accuracy, from an upper bound.
Proof idea: `norm_residual_le` with `δ` half of the positive exponent leaves a positive power of
`q`, and `q` tends to zero (`ScaleMoments.tendsto_zero_of_le_rpow`). -/
theorem residual_tendsto_zero (H : Invariant σ x)
    (hGeom : SelectedCarrierGeometry.geometricThreshold ≤ N0) (hN : 4 ≤ N)
    (hbase : x.state.errors.base = SelectedInitialMean.baseError B)
    (d : PhysicalData B N x.state u P)
    (hσ : residualDegree SelectedPrimary.h < SelectedPrimary.h * (1 / 2 + σ)) :
    Tendsto (residual u P) GlobalBaseError.originPast (𝓝 0) := by
  set ρ : ℝ := SelectedPrimary.h * (1 / 2 + σ) - residualDegree SelectedPrimary.h with hρ
  have hpos : 0 < ρ / 2 := half_pos (sub_pos.2 hσ)
  obtain ⟨C, -, hb⟩ := norm_residual_le H hGeom hN hbase d hpos
  refine tendsto_zero_of_le_rpow hpos (q := physicalQ SelectedPrimary.h) (C := C)
    (GlobalBaseError.originPast_q_tendsto_zero SelectedPrimary.outgoing.data.h_pos
      SelectedPrimary.outgoing.data.h_lt_half) ?_
  filter_upwards [hb] with w hw
  have he : ρ - ρ / 2 = ρ / 2 := by ring
  rwa [he] at hw

open MeasureTheory in
/-- **The count of `NavierStokes.ScaleMoments` for the cone of the construction.** Let `g` be a
field on space-time with `‖g‖ ≤ C q ^ e (1 + |log q|) ^ k` near the singular point `(1, 0)`, before
time one, and `‖g‖ ≤ D` there outside the active cone `X_a ≤ r² / (2 q) ≤ X_b` (in the form
`D q ^ 0` in which the exterior lemmas give it); `C ≥ 0`, `e` and `D` are real and `k` is
natural, `h` and the cone are those of the selected profile. Then there are `T₀ < 1` and
`ρ₀ > 0` such that for every `p ≥ 0` with `p · (-e) < 5/2 - h` the iterated lower integral of
`‖g‖ ^ p`, over the closed ball of radius `ρ₀` and then over the times `T₀ < t < 1`, is finite
(`ScaleMoments.lintegral_lt_top_of_log_bound`: a point with `r² / (2 q) > X_b` is outside the active
cone).

Why it matters: one lemma gives the moments of the residual of a state, of the residual of a
stage and of the force of the cut flow (`lintegral_residual_lt_top`,
`NavierStokes.TruncatedFlow.lintegral_force_lt_top`). -/
theorem lintegral_lt_top_of_bounds {E : Type*} [NormedAddCommGroup E] {g : SpaceTime → E}
    {C D e : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hin : ∀ᶠ w in GlobalBaseError.originPast, ‖g w‖ ≤
      C * physicalQ SelectedPrimary.h w ^ e *
        (1 + |Real.log (physicalQ SelectedPrimary.h w)|) ^ k)
    (hout : ∀ᶠ w in GlobalBaseError.originPast, w ∉ SelectedPolarCoverage.active →
      ‖g w‖ ≤ D * physicalQ SelectedPrimary.h w ^ (0 : ℝ)) :
    ∃ T₀ : ℝ, T₀ < 1 ∧ ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ p : ℝ, 0 ≤ p →
      p * -e < 5 / 2 - SelectedPrimary.h →
      ∫⁻ t in Ioo T₀ 1, ∫⁻ y in Metric.closedBall (0 : ℝ^3) ρ₀, ‖g (t, y)‖ₑ ^ p < ⊤ := by
  have hfar : ∀ᶠ w in GlobalBaseError.originPast,
      NominalConeAssembly.activeRight SelectedPrimary.nominal <
        AxisymmetricFields.radialEnergy w.2 / physicalQ SelectedPrimary.h w →
      ‖g w‖ ≤ D := by
    filter_upwards [hout] with w hw hX
    have h := hw fun hmem : w ∈ SelectedPolarCoverage.active ↦ absurd hmem.2 (not_le.2 hX)
    rwa [Real.rpow_zero, mul_one] at h
  exact lintegral_lt_top_of_log_bound SelectedPrimary.outgoing.data.h_pos
    SelectedPrimary.outgoing.data.h_lt_half
    (LeadingStressWeights.activeRight_pos SelectedPrimary.nominal).le hC
    (hin.mono fun w hw _ ↦ hw) hfar

open MeasureTheory in
/-- **The moments of the residual of a state with the invariant.** In the setting of
`norm_residual_le_log`, let `e = h (1/2 + σ) - residualDegree h` be the exponent of that bound.
There are `T₀ < 1` and `ρ₀ > 0` such that for every `p ≥ 0` with `p · (-e) < 5/2 - h` the
iterated lower integral of the `p`-th power of the residual of `(u, P)`, over the closed ball
of radius `ρ₀` around the origin and then over the times `T₀ < t < 1`, is finite. In the cone
`r² / (2 q) ≤ X_b` the bound of `norm_residual_le_log` is used, beyond the cone the residual is
bounded (`norm_residual_le_exterior`), and the count is `ScaleMoments.lintegral_lt_top_of_log_bound`
(through `lintegral_lt_top_of_bounds`).
This is a sufficient condition from an upper bound: nothing says that a moment is infinite
when it fails. `T₀` and `ρ₀` depend on the state and not on `p`; no measurability is used.

Why it matters: the Lebesgue classes of the residual near the singular point are read from the
accuracy `σ` of the state; a larger `σ` admits larger exponents `p`. -/
theorem lintegral_residual_lt_top (H : Invariant σ x)
    (hGeom : SelectedCarrierGeometry.geometricThreshold ≤ N0) (hN : 4 ≤ N)
    (hbase : x.state.errors.base = SelectedInitialMean.baseError B)
    (d : PhysicalData B N x.state u P) :
    ∃ T₀ : ℝ, T₀ < 1 ∧ ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ p : ℝ, 0 ≤ p →
      p * -(SelectedPrimary.h * (1 / 2 + σ) - residualDegree SelectedPrimary.h) <
        5 / 2 - SelectedPrimary.h →
      ∫⁻ t in Ioo T₀ 1, ∫⁻ y in Metric.closedBall (0 : ℝ^3) ρ₀,
        ‖residual u P (t, y)‖ₑ ^ p < ⊤ := by
  obtain ⟨C, hC, k, hin⟩ := norm_residual_le_log H hGeom hN hbase d
  obtain ⟨D, -, hout⟩ := norm_residual_le_exterior d 0
  exact lintegral_lt_top_of_bounds hC hin hout

end Invariant

/-! ## The exponent after `J` cycles -/

/-- The exponent of the bound for the residual after `J` correction cycles:
`h (1/2 + σ_J) - (3/2 + 2h)` with `σ_J = 1/5 + J/10`. In the notation of (9.18) it is
`h σ_J - K₀` with `K₀ = 3/2 + 3h/2`; the paper does not evaluate `K₀`, and this value is the one
that `stage_norm_residual_le_log` proves. -/
def exponent (h : ℝ) (J : ℕ) : ℝ :=
  h * (1 / 2 + (1 / 5 + (J : ℝ) / 10)) - (3 / 2 + 2 * h)

/-- `exponent h J = h J / 10 - (3/2 + 13 h / 10)`.

Why it matters: in this form one reads that a cycle adds `h / 10` to the exponent, and from
which `J` on it is positive.
Proof idea: expand the definition. -/
theorem exponent_eq (h : ℝ) (J : ℕ) : exponent h J = h * J / 10 - (3 / 2 + 13 * h / 10) := by
  unfold exponent
  ring

/-- The degree of the residual is `residualDegree h = 3/2 + 2h`. -/
theorem residualDegree_eq (h : ℝ) : residualDegree h = 3 / 2 + 2 * h := by
  unfold PhysicalResidualJetBounds.residualDegree CoordinateAlgebra.A
  ring

/-- The exponent is the gain `h (1/2 + σ_J)` of the chart residual of stage `J` minus the degree
of the residual. -/
theorem exponent_eq_sub (h : ℝ) (J : ℕ) :
    exponent h J = h * (1 / 2 + SelectedIterationLedger.sigma J) - residualDegree h := by
  rw [residualDegree_eq]
  rfl

/-- **The number of cycles.** For `h > 0` the exponent after `J` cycles is positive exactly when
`J > 15 / h + 13`. This is arithmetic, for every real `h > 0` and every `J`. So `J ≥ 15014` is
necessary when `h ≤ 1/1000` (`selected_le_of_exponent_pos`), and a smaller `h` needs more
cycles (`lt_of_exponent_pos`).

Why it matters: it says after how many correction cycles the upper bound for the residual of
the stage field tends to zero at the singular point (`stage_residual_tendsto_zero`). It is a
property of the exponent of the upper bound, not a threshold for the force: no lower bound of
power type for a stage residual is proved.
Proof idea: `exponent h J = h J / 10 - (3/2 + 13 h / 10)` (`exponent_eq`) is positive exactly
when `h J > 15 + 13 h`; divide by `h > 0`. -/
@[answers truncation : lemma]
theorem exponent_pos_iff {h : ℝ} (hh : 0 < h) (J : ℕ) :
    0 < exponent h J ↔ 15 / h + 13 < J := by
  rw [exponent_eq, pos_iff_lt hh]
  norm_num

/-- **The condition of the moment theorems, as a condition on the number of cycles.** Algebra,
for all real `h > 0` and `p > 0`: `p · (-exponent h J) < 5/2 - h` holds exactly when
`J > 15 / h + 13 - (25 - 10 h) / (h p)`. For `p = 5/3` this is `J > 19`
(`mul_neg_exponent_five_thirds_lt_iff`); as `p → ∞` the number on the right tends to
`15 / h + 13`, the number of `exponent_pos_iff`. The inequality on the left is the sufficient
condition of `stage_lintegral_residual_lt_top` and of
`NavierStokes.TruncatedFlow.lintegral_force_lt_top` for a finite `p`-th moment near the
singular point; those theorems are for the `h` of the selected profile (`0 < h < 1/2`) and use
the bound for the residual outside the active cone. When `exponent h J ≥ 0` (equality
included) and `h < 5/2`, the left side holds for every `p ≥ 0`. It is not a necessary number
of cycles: no lower bound of power type for a stage residual is proved.

Proof idea: both sides are linear in `J`; multiply by `h p > 0` and compare. -/
theorem mul_neg_exponent_lt_iff {h p : ℝ} (hh : 0 < h) (hp : 0 < p) (J : ℕ) :
    p * -exponent h J < 5 / 2 - h ↔ 15 / h + 13 - (25 - 10 * h) / (h * p) < J := by
  have hhp : 0 < h * p := mul_pos hh hp
  have he : 15 / h + 13 - (25 - 10 * h) / (h * p) =
      (15 * p + 13 * h * p - (25 - 10 * h)) / (h * p) := by
    field_simp
  rw [exponent_eq, he, div_lt_iff₀ hhp]
  constructor <;> intro H <;> nlinarith

/-- For `h > 0`: `(5/3) · (-exponent h J) < 5/2 - h` exactly when `J > 19`. The number `5/3` is
the exponent for which the space-time Lebesgue norm of a force is invariant under the scaling of
the equations.

Why it matters: the sufficient number of cycles for the scale-invariant class does not depend
on `h` (`NavierStokes.TruncatedFlow.memLp_force_five_thirds`).
Proof idea: `mul_neg_exponent_lt_iff` at `p = 5/3`, where
`15 / h + 13 - (25 - 10 h) / (h · 5/3) = 19`. -/
theorem mul_neg_exponent_five_thirds_lt_iff {h : ℝ} (hh : 0 < h) (J : ℕ) :
    (5 / 3 : ℝ) * -exponent h J < 5 / 2 - h ↔ 19 < J := by
  rw [mul_neg_exponent_lt_iff hh (by norm_num : (0 : ℝ) < 5 / 3)]
  have he : 15 / h + 13 - (25 - 10 * h) / (h * (5 / 3)) = 19 := by
    field_simp
    ring
  rw [he]
  exact_mod_cast Iff.rfl

/-- **A smaller `h` needs more cycles.** If `0 < h ≤ h₀` and the exponent after `J` cycles is
positive, then `J > 15 / h₀ + 13`. This is a statement about the exponent of the bound, not a
lower bound for the residual.

Why it matters: an upper bound for `h` alone gives a number of cycles that a positive exponent
needs; the value of `h` of the construction is not evaluated beyond `h ≤ 1/1000`.
Proof idea: `exponent_pos_iff`, and `15 / h₀ ≤ 15 / h`. -/
theorem lt_of_exponent_pos {h h₀ : ℝ} (hh : 0 < h) (hle : h ≤ h₀) {J : ℕ}
    (hJ : 0 < exponent h J) : 15 / h₀ + 13 < J := by
  have h1 := (exponent_pos_iff hh J).1 hJ
  have h2 : 15 / h₀ ≤ 15 / h := div_le_div_of_nonneg_left (by norm_num) hh hle
  linarith

/-! ## The retained rate of the library -/

/-- **The derivative loss of the library.** At order `m` the loss of
`SelectedCycleResidualBounds.Invariant.residual_jetRate` is
`fixedLoss m = residualDegree h + 1 + m (m + 2 + 2h)`: one full power of `q` more than the
degree of the residual, and a term that is quadratic in the order.

Why it matters: with the loss as a formula the rates of the library for the derivatives of the
residual become explicit exponents (`jetRate_eq`).
Proof idea: unfold the losses of the library and collect the terms. -/
theorem fixedLoss_eq (m : ℕ) :
    fixedLoss m = residualDegree SelectedPrimary.h + 1 +
      (m : ℝ) * ((m : ℝ) + 2 + 2 * SelectedPrimary.h) := by
  unfold SelectedCycleResidualBounds.fixedLoss PhysicalResidualJetBounds.physicalLoss
    PhysicalMeanJetBounds.loss PhysicalGraphBounds.graphLoss
  ring

/-- The exponent of the library's bound for the derivatives of order `m` of the residual after
`J` cycles: `jetExponent h J m = exponent h J - 1 - m (m + 2 + 2h)`, that is
`h J / 10 - (5/2 + 13 h / 10) - m (m + 2 + 2h)`. -/
def jetExponent (h : ℝ) (J m : ℕ) : ℝ :=
  exponent h J - 1 - (m : ℝ) * ((m : ℝ) + 2 + 2 * h)

/-- **The rate of the library at every order.** The rate `h (1/2 + σ_J) - fixedLoss m` of
`SelectedCycleResidualBounds.Invariant.residual_jetRate` at order `m`, at stage `J`, is
`jetExponent h J m`.

Why it matters: it turns the bound of the library for the derivatives of a stage residual into
a bound with an exponent that is a formula in `h`, `J` and `m`
(`stage_iteratedFDeriv_residual_le`).
Proof idea: `fixedLoss_eq` and `exponent_eq_sub`. -/
theorem jetRate_eq (J m : ℕ) :
    SelectedPrimary.h * (1 / 2 + SelectedIterationLedger.sigma J) - fixedLoss m =
      jetExponent SelectedPrimary.h J m := by
  rw [fixedLoss_eq, jetExponent, exponent_eq_sub]
  ring

/-- **The number of cycles for the derivatives of order `m`.** For `h > 0` the exponent
`jetExponent h J m` is positive exactly when `J > (25 + 10 m (m + 2)) / h + 13 + 20 m`. For
`m = 0` this is `J > 25 / h + 13`, the number of cycles of the retained rate. This is a
statement about the exponent of an upper bound, with the derivative loss of the library.

Why it matters: it gives the number of cycles from which the bound of the library for the
derivatives of order `m` of the residual tends to zero
(`stage_iteratedFDeriv_residual_tendsto_zero`).
Proof idea: the exponent is linear in `J`; multiply by `h > 0` and compare. -/
theorem jetExponent_pos_iff {h : ℝ} (hh : 0 < h) (J m : ℕ) :
    0 < jetExponent h J m ↔
      (25 + 10 * (m : ℝ) * ((m : ℝ) + 2)) / h + 13 + 20 * (m : ℝ) < J := by
  have he : (25 + 10 * (m : ℝ) * ((m : ℝ) + 2)) / h + 13 + 20 * (m : ℝ) =
      (25 + 10 * (m : ℝ) * ((m : ℝ) + 2) + 13 * h + 20 * (m : ℝ) * h) / h := by
    field_simp
  rw [jetExponent, exponent_eq, he, div_lt_iff₀ hh]
  constructor <;> intro H <;> nlinarith

/-- The derivative loss of the library does not decrease with the order. -/
theorem fixedLoss_mono {m M : ℕ} (hm : m ≤ M) : fixedLoss m ≤ fixedLoss M := by
  have hh : 0 < SelectedPrimary.h := SelectedPrimary.outgoing.data.h_pos
  have h1 : (m : ℝ) ≤ M := by exact_mod_cast hm
  have h2 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h3 : (0 : ℝ) ≤ (M : ℝ) + m + 2 + 2 * SelectedPrimary.h := by linarith
  rw [fixedLoss_eq, fixedLoss_eq]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) h3]

section InvariantJets

variable {B N0 N : ℕ} {σ : ℝ} {x : CycleState (Index B N0)} {u : VelocityField}
  {P : PressureField}

/-- **A state of high accuracy has a residual whose derivatives up to a given order tend to
zero.** In the setting of `norm_residual_le_log`, if `fixedLoss M < h (1/2 + σ)`, where
`fixedLoss M = residualDegree h + 1 + M (M + 2 + 2h)`, then for every order `m ≤ M` the
derivative of order `m`, jointly in `(t, x)`, of the residual of `(u, P)` tends to zero at the
singular point `(1, 0)` from times before one, in the operator norm. The rate is that of the
library (`SelectedCycleResidualBounds.Invariant.residual_jetRate`). At order zero
`residual_tendsto_zero` asks less of `σ`.

Why it matters: it names an accuracy from which the derivatives of the residual up to a given
order are bounded near the singular point, from times before one, and tend to zero there. A
smooth extension of the residual through the singular time is not proved.
Proof idea: the rate `h (1/2 + σ) - fixedLoss m` of the library is positive for `m ≤ M`,
because the loss does not decrease with the order (`fixedLoss_mono`); then
`ScaleMoments.tendsto_zero_of_le_rpow`. -/
theorem iteratedFDeriv_residual_tendsto_zero (H : Invariant σ x)
    (hGeom : SelectedCarrierGeometry.geometricThreshold ≤ N0) (hN : 4 ≤ N)
    (hbase : x.state.errors.base = SelectedInitialMean.baseError B)
    (d : PhysicalData B N x.state u P) {M : ℕ}
    (hσ : fixedLoss M < SelectedPrimary.h * (1 / 2 + σ)) {m : ℕ} (hm : m ≤ M) :
    Tendsto (iteratedFDeriv ℝ m (residual u P)) GlobalBaseError.originPast (𝓝 0) := by
  obtain ⟨C, -, hb⟩ := H.residual_jetRate hGeom hN hbase d m
  exact tendsto_zero_of_le_rpow (by linarith [fixedLoss_mono hm])
    (GlobalBaseError.originPast_q_tendsto_zero SelectedPrimary.outgoing.data.h_pos
      SelectedPrimary.outgoing.data.h_lt_half) hb

end InvariantJets

/-! ## The stages of the construction -/

/-- The Navier–Stokes residual, at viscosity one, of the uncut stage-`J` field of the
construction with budget `B` and threshold `N0`: the velocity is the curl of the sum of the
potential stages `0, …, J` plus the sum of the direct stages `0, …, J`, the pressure is the sum of
the pressure stages `0, …, J`, both without the cutoffs of the stage sum. It is the force that
makes the field after `J` correction cycles a solution. -/
abbrev stageResidual (B N0 : ℕ) (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (J : ℕ) :
    SpaceTime → ℝ^3 :=
  residual (StageOscillation.velocity B N0 hN J) (StageOscillation.pressure B N0 hN J)

variable {B N0 : ℕ}

/-- The residual band of the construction is at least `4`. -/
private theorem four_le_residualBand (B N0 : ℕ) :
    4 ≤ SelectedCandidateConstruction.residualBand B N0 :=
  (SelectedCandidateConstruction.four_le_firstBand B N0).trans
    (SelectedCandidateConstruction.firstBand_le_residualBand B N0)

/-- **The residual after `J` correction cycles.** Above the geometric threshold, for every stage
`J` there are `C ≥ 0` and `k` such that the residual of the uncut stage-`J` field satisfies
`‖R_J(w)‖ ≤ C q(w)^(exponent h J) (1 + |log q(w)|)^k` for `w` near the singular point `(1, 0)`
before time one, where `exponent h J = h J / 10 - (3/2 + 13 h / 10)` and `h` is the exponent of
the construction. This has the form of the bound (9.18) at order zero, with its remainder
included and with the admissible value `K₀ = 3/2 + 3h/2` of its constant, which the paper does
not state.
It is an upper bound: `C` and `k` depend on `J`, and no lower bound of power type is proved.
The statement is for the stages of the selected construction, with `h = SelectedPrimary.h`, at
viscosity one, for every budget and every threshold above the geometric threshold.

Why it matters: it measures what a construction stopped after `J` correction cycles costs: the
force that makes the stage field a solution is at most `q^(h J / 10 - 3/2 - 13 h / 10)` up to
logarithms near the singular point. Every cycle gains the power `h / 10`.
Proof idea: the state of stage `J` has the cycle invariant at the accuracy `σ_J = 1/5 + J/10`
(`NavierStokes.StageOscillation.stage_invariant`), so this is `norm_residual_le_log` for that
state, with `h (1/2 + σ_J) - residualDegree h = exponent h J` (`exponent_eq_sub`). -/
@[answers truncation : construction]
theorem stage_norm_residual_le_log (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ᶠ w in GlobalBaseError.originPast, ‖stageResidual B N0 hN J w‖ ≤
      C * physicalQ SelectedPrimary.h w ^ exponent SelectedPrimary.h J *
        (1 + |Real.log (physicalQ SelectedPrimary.h w)|) ^ k := by
  have h := norm_residual_le_log (StageOscillation.stage_invariant hN J) hN
    (four_le_residualBand B N0) (StageOscillation.stage_base B N0 J)
    (SelectedCandidateAssembly.physicalData B N0 hN J)
  rwa [← exponent_eq_sub] at h

/-- **The derivatives of the residual after `J` correction cycles.** Above the geometric threshold,
for every stage `J` and every order `m` there is `C ≥ 0` such that the derivative of order `m`,
jointly in `(t, x)`, of the residual of the uncut stage-`J` field has norm at most
`C q(w)^(jetExponent h J m)` for `w` near the singular point `(1, 0)` before time one, where
`jetExponent h J m = h J / 10 - (5/2 + 13 h / 10) - m (m + 2 + 2h)`. This is the rate of the library
(`SelectedCycleResidualBounds.Invariant.residual_jetRate`) with its loss evaluated (`fixedLoss_eq`);
at order zero it is weaker by one power of `q` than `stage_norm_residual_le_log`. It is an upper
bound, and the loss is that of this library: the paper's loss (9.19) is not evaluated here.

Why it matters: it is the bound from which the numbers of cycles for bounded derivatives of the
force are computed (`jetExponent_pos_iff`).
Proof idea: the rate of the library for the state of stage `J`, rewritten by `jetRate_eq`. -/
theorem stage_iteratedFDeriv_residual_le (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (J m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ w in GlobalBaseError.originPast,
      ‖iteratedFDeriv ℝ m (stageResidual B N0 hN J) w‖ ≤
        C * physicalQ SelectedPrimary.h w ^ jetExponent SelectedPrimary.h J m := by
  have h := (StageOscillation.stage_invariant hN J).residual_jetRate hN
    (four_le_residualBand B N0) (StageOscillation.stage_base B N0 J)
    (SelectedCandidateAssembly.physicalData B N0 hN J) m
  rw [jetRate_eq] at h
  exact h

/-- **Enough cycles give derivatives of the residual that tend to zero.** Above the geometric
threshold, if `J > (25 + 10 M (M + 2)) / h + 13 + 20 M`, with `h` the exponent of the construction,
then for every order `m ≤ M` the derivative of order `m`, jointly in `(t, x)`, of the residual of
the uncut stage-`J` field tends to zero at the singular point `(1, 0)` from times before one; in
particular these derivatives are bounded near that point. A sufficient number of cycles from an
upper bound, with the derivative loss of this library, which is quadratic in the order and is not
the loss (9.19) of the paper. This is `iteratedFDeriv_residual_tendsto_zero` for the state of stage
`J`. For `M = 0` it asks for more cycles than `stage_residual_tendsto_zero`.

Why it matters: it gives a number of cycles after which the derivatives up to the order `M` of
the force of the stage field tend to zero at the singular point, from times before one. -/
theorem stage_iteratedFDeriv_residual_tendsto_zero
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) {J M : ℕ}
    (hJ : (25 + 10 * (M : ℝ) * ((M : ℝ) + 2)) / SelectedPrimary.h + 13 + 20 * (M : ℝ) < J)
    {m : ℕ} (hm : m ≤ M) :
    Tendsto (iteratedFDeriv ℝ m (stageResidual B N0 hN J)) GlobalBaseError.originPast (𝓝 0) := by
  refine iteratedFDeriv_residual_tendsto_zero (StageOscillation.stage_invariant hN J) hN
    (four_le_residualBand B N0) (StageOscillation.stage_base B N0 J)
    (SelectedCandidateAssembly.physicalData B N0 hN J) ?_ hm
  have h := (jetExponent_pos_iff SelectedPrimary.outgoing.data.h_pos J M).2 hJ
  rw [← jetRate_eq J M] at h
  linarith

open MeasureTheory in
/-- **The moments of the residual after `J` correction cycles.** Above the geometric threshold,
for every stage `J` there are `T₀ < 1` and `ρ₀ > 0` such that for every `p ≥ 0` with
`p · (-exponent h J) < 5/2 - h` the iterated lower integral of the `p`-th power of the residual
of the uncut stage-`J` field, over the closed ball of radius `ρ₀` around the origin and then
over the times `T₀ < t < 1`, is finite (`lintegral_residual_lt_top` for the state of stage `J`).
For `p > 0` the condition is `J > 15 / h + 13 - (25 - 10 h) / (h p)`
(`mul_neg_exponent_lt_iff`). A sufficient condition from an upper bound.

Why it matters: it says which moments of the force of the stage field are finite near the
singular point after `J` cycles; more cycles allow larger exponents `p`. -/
theorem stage_lintegral_residual_lt_top
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (J : ℕ) :
    ∃ T₀ : ℝ, T₀ < 1 ∧ ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ p : ℝ, 0 ≤ p →
      p * -exponent SelectedPrimary.h J < 5 / 2 - SelectedPrimary.h →
      ∫⁻ t in Ioo T₀ 1, ∫⁻ y in Metric.closedBall (0 : ℝ^3) ρ₀,
        ‖stageResidual B N0 hN J (t, y)‖ₑ ^ p < ⊤ := by
  have h := lintegral_residual_lt_top (StageOscillation.stage_invariant hN J) hN
    (four_le_residualBand B N0) (StageOscillation.stage_base B N0 J)
    (SelectedCandidateAssembly.physicalData B N0 hN J)
  rwa [← exponent_eq_sub] at h

/-- **Enough cycles give a residual that tends to zero.** Above the geometric threshold, if
`J > 15 / h + 13`, with `h` the exponent of the construction, then the residual of the uncut
stage-`J` field tends to zero at the singular point `(1, 0)` from times before one; in particular
it is bounded near that point.

Why it matters: after that many cycles the force that makes the stage field a solution is
bounded near the singular point. The number is sufficient, from an upper bound; nothing is
proved for fewer cycles.
Proof idea: `exponent_pos_iff` gives `h (1/2 + σ_J) > residualDegree h`, the premise of
`residual_tendsto_zero` for the state of stage `J`. -/
theorem stage_residual_tendsto_zero (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    {J : ℕ} (hJ : 15 / SelectedPrimary.h + 13 < J) :
    Tendsto (stageResidual B N0 hN J) GlobalBaseError.originPast (𝓝 0) := by
  have hpos := (exponent_pos_iff SelectedPrimary.outgoing.data.h_pos J).2 hJ
  rw [exponent_eq_sub, sub_pos] at hpos
  exact residual_tendsto_zero (StageOscillation.stage_invariant hN J) hN (four_le_residualBand B N0)
    (StageOscillation.stage_base B N0 J) (SelectedCandidateAssembly.physicalData B N0 hN J) hpos

/-- **The construction needs at least `15014` cycles for a positive exponent.** The exponent `h`
of the construction is at most `1/1000`, so the exponent of the bound after `J` cycles is positive
only for `J > 15 / (1/1000) + 13 = 15013` (`lt_of_exponent_pos`). This is a necessary condition:
`stage_residual_tendsto_zero` applies from `J > 15 / h + 13` on, which is later when
`h < 1/1000`. It is not a lower bound for the residual of the earlier stages.

Why it matters: the number does not depend on the value of `h`, which is not evaluated beyond
`h ≤ 1/1000`: with fewer than `15014` cycles the exponent of the bound is not positive. -/
theorem selected_le_of_exponent_pos {J : ℕ} (hJ : 0 < exponent SelectedPrimary.h J) :
    15014 ≤ J := by
  have h := lt_of_exponent_pos SelectedPrimary.outgoing.data.h_pos
    SelectedPrimary.nominal.axis.small.h_le hJ
  have h1 : (15 : ℝ) / (1 / 1000) + 13 = ((15013 : ℕ) : ℝ) := by norm_num
  rw [h1] at h
  exact Nat.succ_le_of_lt (Nat.cast_lt.1 h)

end NavierStokes.StageResidual
