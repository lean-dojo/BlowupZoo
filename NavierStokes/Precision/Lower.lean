/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Precision.Law
import NavierStokes.Robustness.PhysicalOscillation
import NavierStokes.Robustness.ReducedPulse
import Questions.NavierStokes

/-!
# A lower bound for the stage-zero waves and the lower half of the precision law

## Motivation

Question `precision` (Hou's sixth question; the thought experiment `precision`): how many digits
would a computation need to see the waves beside the vortex? The folder bounds the stage-zero
waves from above against the base flow, and it bounds from above the last band `k(p)` whose waves
reach the threshold of `p` digits. Are the waves different from zero at all, how large are they at
least, and is there a lower bound for `k(p)`? This file proves, for the stage-zero seed
oscillation: in every sufficiently large band `n`, the absolute radial seed component is at least
`A ε_n^(1/2)` at some lifted strip point and angle, for one existential `A > 0`; and `k(p)` grows
at least linearly in `p`, with an explicit slope. The lower bound has the same exponential factor
`ε_n^(1/2)` as the upper bound. The upper bound also contains a polynomial factor in `S_n`.

These lower bounds concern the stage-zero seed on the lifted band chart: a strip point with its
auxiliary torus coordinate and the angle chosen freely. They do not establish the same lower
bound at the chart point of a space-time point (the physical graph), for a later stage, or for
the solution of Theorem 1.1.

## The idea

In the chart of band `n` the velocity of one primary piece is the real part of a complex amplitude
times a carrier of modulus one. The amplitude is the cut amplitude (the time cutoff `ψ` times the
amplitude of the pulse) plus the curl correction. The library has a lower bound for the first
component of a pulse in the native coordinates of its label (`GaussianError.abs_rawVelocity_ge`),
and it has, in every large band, chart points whose native copy lies where that bound applies
(`PhysicalOscillation.exists_goodPoint_graph`). Those good points have their clock in the switch-on
window of `ψ`, where the value of `ψ` is not known. Moving the chart point along the fast direction
of the chart changes only the clock of the copy, so one may move the clock to the centre of the
slot, where `ψ = 1` and where the reference envelope of the pulse is at least one. We call the
result a centre point.

For `M > 0`, at a centre point whose label satisfies `GaussianError.LargeLabel`, the modulus of
the first component of the cut amplitude is at least `A ε_n^(1/2) P`, with `A` a constant that
depends on `M` and `P ≥ 1` the reference envelope at the centre of the slot. These conditions hold
at the points used in all sufficiently large bands. The curl correction is bounded by
`C M^k S_n^k ε_n^(1 - κ) P`. For fixed `M`, its ratio to the proved lower bound of the main term
tends to zero, so in large bands it is at most half of the main term. The angle of the chart
point is then chosen so that the real part of amplitude times carrier is the modulus of the
amplitude; this uses that the angular wave number of a label is not zero. At a strip point at
most one piece is not zero, so the seed oscillation is this one piece.

For the base flow, the swirl in the chart of the band of a label is `R F`, with radius `R ≤ M` and
angular frequency `|F| ≤ 5 M` on the carrier of the label, and the change of chart between nearby
bands costs at most `2^(4 A_h)`. In the bands above the threshold of the prepared geometry every
strip point lies in the carrier of some label of a nearby band, because the squares of the masks
sum to one. So the base swirl is at most `U = 2^(4 A_h) · 5 M²` on the whole strip in these bands.
For `n ≥ N₁`, where `N₁` covers both estimates and is at least one, the test
`β^(-p) / 2 · U ≤ A ε_n^(1/2)` implies `Reaches`: band `n` reaches the threshold of precision
`p`. Since `ε_n^(1/2) = 2^(-h n / 2)`, the test holds for
`n ≤ (2 / (h log 2)) (p log β + log 2 + log A - log U)`, which is affine in `p`.

## Main results

The statements marked "construction" concern the selected construction for every budget `B` and
every threshold `N0`; `oscillation` is its stage-zero seed oscillation
`(SelectedInitialCoherence.seed B N0).oscillation`, and `w` stands for it in the last bullets.
The constants `A`, `U`, `c`, `N₁`, `p₀` of the headline statements are existential; `A` and `U`
are given by the formulas `floorConstant B N0 M / 2` and `swirlBound B N0` in terms of constants
that exist by choice, and `N₁`, `p₀` are not computed.

* **family** `abs_frequency_le`: for every phase family with `M ≥ 1` and `h ≥ 0`, every member
  with a large band and every point `p` of its carrier, `|F p| ≤ 5 M`.
* **family** `prepared_abs_swirl_le`: for every prepared geometry, `|p.1 · F p| ≤ 5 M²` on the
  carrier of every label.
* **construction** `abs_base_angular_le_of_carrier`: at a strip point `x` of the chart of band `n`
  whose slow point in the chart of the band `m` of a label `L` lies in the carrier of `L`, with
  `n ≤ m + 4` and `m ≤ n + 4`: `|base.angular n x| ≤ swirlBound B N0 = 2^(4 A_h) · 5 M²`.
* **construction** `abs_base_angular_le` (the base swirl from above): the same bound at every
  strip point of every band `n ≥ N + 1`, with `N` the band threshold of the prepared geometry.
* **definition** `CenterPoint B N0 M n l p k`: a chart point `p` of band `n` whose copy `k` for
  the label `l` has its clock at the centre of the slot, with the shared strip, native-position,
  mask, weight and growth bounds of a good point, but without its cutoff-slope requirement.
* **construction** `exists_center`: every good point (`ResidualOscillation.GoodPoint`) gives a
  centre point with the same constant, band, label and copy.
* **construction** `one_le_pulseEnvelope`: the reference envelope at the centre of the slot is at
  least one.
* **construction** `norm_cut_amplitude_ge`: for `M > 0`, at a centre point whose label satisfies
  `GaussianError.LargeLabel`, the first component of the cut amplitude is at least
  `floorConstant · ε_n^(1/2) · P` in modulus; these conditions hold at the points used in all
  sufficiently large bands.
* **construction** `exists_curl_le`: for `M > 0`, at every centre point, the curl correction is at
  most `C M^k ε_n^(1/2) ε_n^(1/2 - κ) S_n^k P` in norm, with `P` the envelope at the clock.
* **construction** `exists_abs_oscillation_ge`: at a strip point `p` and for a label `l` active in
  band `n` there is an angle `θ` at which the absolute value of component `0` of the seed
  oscillation is at least the modulus of component `0` of the corrected amplitude of the piece of
  `l` at `p`.
* **construction** `exists_centerPoint_oscillation_ge` (the waves at a centre point): for every
  `M > 0` there is a band `N` such that at every centre point with constant `M` of a band `n ≥ N`
  there is an angle `θ` with `floorConstant / 2 · ε_n^(1/2) ≤ |oscillation n (p, θ) 0|`.
* **construction** `exists_oscillation_ge` (the stage-zero seed has a nonzero radial component
  somewhere in each sufficiently large band): there are `A > 0` and `N₁` such that for every band
  `n ≥ N₁` there are a strip point `p` and an angle `θ` with
  `A ε_n^(1/2) ≤ |oscillation n (p, θ) 0|`. No hypothesis on `N0` is needed.
* **construction** `exists_oscillation_ge_base`: a separate theorem gives the relative product
  inequality `c ε_n^(1/2) |base.angular n p| ≤ |oscillation n (p, θ) 0|`, for some `c > 0`, at
  some strip point and angle in each sufficiently large band. Its proof uses the witnesses of the
  absolute bound.
* **general lemma** `reaches_of_le` (every chart field `w`, every radix): a band `n ≥ 1` with a
  strip point where `a ≤ |w|`, `a > 0`, `|base.angular| ≤ U` and `β^(-p) / 2 · U ≤ a` reaches the
  threshold of precision `p`.
* **general lemma** `neg_log_threshold`: for `U > 0`,
  `-log (β^(-p) / 2 · U) = p log β + log 2 - log U`.
* **construction** `exists_le_lastReach` (the lower half of the precision law, band by band):
  there are `A > 0`, `U > 0` and `N₁` such that, for every radix `β` and every integer `p`, every
  band `n ≥ N₁` with `β^(-p) / 2 · U ≤ A ε_n^(1/2)` reaches the threshold and is at most
  `lastReach`.
* **construction** `exists_floor_le_lastReach` (the same as a formula): for such `A`, `U`, `N₁`,
  `⌊(2 / (h log 2)) (p log β + log 2 + log A - log U)⌋₊ ≤ lastReach` whenever this floor is at
  least `N₁`.
* **construction** `exists_eventually_le_lastReach`: there are `A > 0` and `U > 0` such that for
  every radix `β`, for all natural numbers `p` from some `p₀` on,
  `(2 / (h log 2)) (p log β + log 2 + log A - log U) - 1 ≤ lastReach B w β p`.
* **construction** `eventually_le_lastReach` (`k(p)` grows at least linearly): hence, for every
  radix `β`, `(log β / (h log 2)) p ≤ lastReach B w β p` from some `p₀` on. The slope depends only
  on the radix and the fixed exponent `h`; the existential amplitude and swirl constants do not
  appear.
* **construction** `tendsto_lastReach`: for every radix `β`, `lastReach B w β p → ∞` as the
  natural number `p → ∞`.

## Relations

* Uses the robustness modules: `GaussianError.abs_rawVelocity_ge`,
  `GaussianError.attachedRawVelocity_eq`,
  `GaussianError.exists_largeLabel`, `ResidualOscillation.GoodPoint`,
  `ResidualOscillation.amplitudeFloor_ge`, `ResidualOscillation.envelope_eq_pulseEnvelope`,
  `ResidualOscillation.exists_angles`, `ResidualOscillation.active_distance`,
  `ResidualOscillation.exists_label_mask`, `ReducedPulse.referenceP_mid`,
  `PhysicalOscillation.exists_goodPoint_graph`, and the real inequality `two_mul_mul_le_of_lt_div`
  of `NavierStokes.Robustness.ResidualOscillation`.

* The link between the chart and the native coordinates is
  `SelectedPrimaryDynamics.amplitude_germ` (the chart amplitude is the velocity scale times the
  attached raw velocity at the copy point) and `SelectedInitialExcluded.chartCutoff_germ` (the
  chart cutoff is the slot cutoff at the clock of the copy). The clock is moved with
  `SelectedPrimaryDynamics.copyPoint_affine`, `SelectedPrimaryDynamics.copyLinear_fast` and
  `SelectedPrimaryCoherence.absoluteChart_fast`. The curl correction is bounded with
  `SelectedPrimaryBounds.chart_curl_uniform`.

* Complements `WaveSize.abs_seed_oscillation_le_base` (the waves against the base flow from
  above, at every strip point): `exists_oscillation_ge_base` is the bound from below at one point
  of each large band. The lower bound has the same exponential factor `ε_n^(1/2)` as the upper
  bound. The upper bound also contains a polynomial factor in `S_n`. `abs_base_angular_le` is the
  upper counterpart of `WaveSize.abs_base_angular_ge_of_window` and of
  `BaseFloor.prepared_abs_swirl_ge`. The proofs use `WaveSize.velocity_eq_zero_of_ne` (one piece
  per point) and `WaveSize.base_angular_eq` (the base swirl in two charts).

* Complements `WaveSize.lastReach_le` (the upper half of the precision law). The lower estimate
  `exists_floor_le_lastReach` is the natural floor of an affine expression with slope
  `2 log β / (h log 2)`. For the seed, the upper estimate is eventually affine with slope
  `4 log β / (h log 2)`. The lower estimate uses `WaveSize.exists_isWaveBound`,
  `WaveSize.Reaches.le_lastReach` and the identity `epsilon_rpow_half` of
  `NavierStokes.Precision.Law`. `tendsto_lastReach` complements `WaveSize.bddAbove_reaches`: for
  each `p` the bands that reach the threshold are bounded, and the last of them tends to
  infinity with `p`.

* `CenterPoint` shares nine unchanged fields with `ResidualOscillation.GoodPoint`; it replaces
  the clock condition and omits the fields `carrier` and `slope`. It cannot extend
  `GoodPoint`, because `GoodPoint.slope` is false at the centre of the slot: there the slot cutoff
  is locally constant, so its derivative is zero.

## What stays open

The slope of `k(p)` is not determined by the theorems of this file: the lower estimate has slope
`2 log β / (h log 2)` and the upper estimate of `WaveSize.lastReach_le` has slope
`4 log β / (h log 2)`. The factor two between the slopes comes from the allocation of the
exponential decay in `WaveSize.waveRatio_lt_of_exp`. This file does not determine the limit of
`k(p) / p`; the module `Sharp` refines the upper bound with a rate parameter `0 < η < 1` and
proves `k(p) / p → 2 log β / (h log 2)` (`Sharp.tendsto_lastReach_div`).

The constants are not computed: `M` is the constant of the good points, `A = floorConstant B N0 M
/ 2` and `U = swirlBound B N0` depend on constants of the prepared geometry that exist by choice,
and the bands `N₁` and the precision `p₀` come from limits. So no band and no number of digits
follows for a named format.

These lower bounds concern the stage-zero seed on the lifted band chart: a strip point with its
auxiliary torus coordinate and the angle chosen freely. They do not establish the same lower
bound at the chart point of a space-time point (the physical graph), for a later stage, or for
the solution of Theorem 1.1. The statements are in the normalized variables of a band chart, at
one strip point and one angle of each large band, and for component `0` (the radial component).
No lower bound is proved at other points, for the other components, or in the bands below `N₁`.
`Reaches` is a test of size: it compares a wave component with the base swirl and says nothing
about what a rounding returns. The upper bound for the base swirl covers the bands above the
threshold of the prepared geometry.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The cutoff `ψ` of (6.16); Proposition 7.5 and Lemma 7.7: the primary waves and their curl
  correction; Lemma 6.1: the slots; Section 7.1: the frozen frequency.
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.PhaseCalculus (Slow)
open NavierStokes.TorusInverse (Frequency)

noncomputable section

namespace NavierStokes.Precision.Lower

open Set Filter CorrectionInitialization
open FloatLib FloatLib.Floats.Formats FloatLib.Floats.Formats.Flocq
open SelectedPrimaryBounds (strip)
open ResidualOscillation (GoodPoint nativeCopy)
open WaveSize (IsWaveBound Reaches lastReach)

open NavierStokes.ResidualOscillation (two_mul_mul_le_of_lt_div)

open NavierStokes.Precision.WaveSize (epsilon_rpow_half)

/-! ### The angular frequency of the base flow on a carrier, from above -/

section Family

open BasePhaseGeometry

variable {ι : Type*} {D : PhaseJetBounds.Domain ι Slow} {h r0 u M : ℝ}

/-- **The angular frequency of the base flow on a carrier, from above.** For every phase family
with `M ≥ 1` and `h ≥ 0` and every member whose band satisfies `LargeBand h M u`, the normalized
angular frequency satisfies `|F p| ≤ 5 M` at every point `p` of the carrier of the member.

Why it matters: it is the upper counterpart of `BaseFloor.abs_frequency_ge`; with the bound for
the radius it bounds the base swirl from above, which the lower half of the precision law needs.
Proof idea: the frozen value is at most `M`, the frequency differs from its order-zero limit by at
most `M ε² ≤ M`, and the limit has slope at most `M` while the carrier lies within the distance
`3 / S³ ≤ 3` of the frozen point. -/
@[answers precision : family]
theorem abs_frequency_le (a : FamilyData D h r0 u M) (hM : 1 ≤ M) (hh : 0 ≤ h) (i : ι)
    (hn : LargeBand h M u (a.band i)) {p : Slow} (hp : p ∈ D.carrier i) :
    |a.F i p| ≤ 5 * M := by
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hb := a.base i
  have hpU := a.inside i hp
  have hS2 : 2 ≤ ChartScales.S (a.band i) := hn.two_le_scale
  have hS0 : 0 < ChartScales.S (a.band i) := by linarith
  have hdist : ‖p - a.q0 i‖ ≤ 3 := by
    have h1 := a.distance i p hp
    rw [a.scale_eq i] at h1
    have h3 : (1 : ℝ) ≤ ChartScales.S (a.band i) ^ 3 := one_le_pow₀ (by linarith)
    have h2 : 3 / ChartScales.S (a.band i) ^ 3 ≤ 3 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    exact h1.trans h2
  have hmv : ‖a.F0 i p - a.F0 i (a.q0 i)‖ ≤ M * ‖p - a.q0 i‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun x hx ↦ hb.referenceF x hx)
      (fun x hx ↦ hb.firstF_bound x hx) hb.convex (a.representative_inside i) hpU
  rw [Real.norm_eq_abs] at hmv
  have hε0 := (ChartScales.epsilon_pos h (a.band i)).le
  have hε2 : ChartScales.epsilon h (a.band i) ^ 2 ≤ 1 :=
    pow_le_one₀ hε0 (ChartScales.epsilon_le_one h hh (a.band i))
  have h1 : |a.F i p - a.F0 i p| ≤ M :=
    (hb.valueF_error p hpU).trans (mul_le_of_le_one_right hM0.le hε2)
  have h2 : |a.F0 i p - a.F0 i (a.q0 i)| ≤ M * 3 :=
    hmv.trans (mul_le_mul_of_nonneg_left hdist hM0.le)
  have h3 := a.frequency_bound i
  have e : a.F i p = (a.F i p - a.F0 i p) + (a.F0 i p - a.F0 i (a.q0 i)) + a.F0 i (a.q0 i) := by
    ring
  rw [e]
  exact (abs_add_three _ _ _).trans (by linarith)

end Family

section Prepared

open PrimaryGeometryAssembly

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  {H : NominalConeAssembly.Certificate W}
  {ld : ModulatedProfileAssembly.LoopData W} {v : ModulatedProfileAssembly.Witness ld}
  {upper : ℝ} {B : ℕ} {r0 : ℝ} {N0 : ℕ}

/-- **The swirl of the base flow on the carrier of a label, from above.** For every prepared
geometry `a` with constant `M`, every label `L` of band `n` and every point `p` of the carrier of
`L`, the normalized azimuthal velocity component `p.1 · F p` of the base flow in the chart of
band `n` satisfies `|p.1 · F p| ≤ 5 M²`.

Why it matters: it is the upper counterpart of `BaseFloor.prepared_abs_swirl_ge`: on the carrier
of a label the normalized swirl lies between `1 / (4 M³)` and `5 M²` in absolute value. Proof
idea: `abs_frequency_le` at the phase family of sign `0`, times the bound `|p.1| ≤ M` for the
radius on the carrier. -/
@[answers precision : family]
theorem prepared_abs_swirl_le (a : Prepared H v upper B r0 N0)
    (L : PrimaryGeometryAssembly.Index W a.N) {p : Slow} (hp : p ∈ (domain W a.N).carrier L) :
    |p.1 * frequency H v upper B (BaseChartJets.cellBand L) p| ≤ 5 * a.M ^ 2 := by
  have hM0 : 0 < a.M := zero_lt_one.trans_le a.one_le_M
  have h1 := ((family H v a 0).radius L p hp).2
  have h2 := abs_frequency_le (family H v a 0) a.one_le_M F.data.h_pos.le L
    (a.large _ L.property) hp
  rw [abs_mul]
  calc
    |p.1| * |frequency H v upper B (BaseChartJets.cellBand L) p| ≤ a.M * (5 * a.M) :=
      mul_le_mul h1 h2 (abs_nonneg _) hM0.le
    _ = 5 * a.M ^ 2 := by ring

end Prepared

open NavierStokes.SelectedInitialization (Index)

variable {B N0 : ℕ}

/-! ### The base swirl on the strip of a band chart, from above -/

/-- The constant `U = 2^(4 A) · 5 M²` used to bound the base swirl on every strip in the bands
`n ≥ prepared.N + 1` (`abs_base_angular_le`), and under the nearby-carrier hypotheses of
`abs_base_angular_le_of_carrier`: `A = 1/2 + h` is the velocity exponent, `M` the constant of
the prepared geometry, and `powerBound A = 2^(4 A)` the cost of a change of chart between bands
at distance at most four. -/
def swirlBound (B N0 : ℕ) : ℝ :=
  SelectedSignedGeometry.powerBound (CoordinateAlgebra.A SelectedPrimary.h) *
    (5 * (SelectedPrimary.choice B N0).prepared.M ^ 2)

/-- The bound `swirlBound` is positive. -/
theorem swirlBound_pos (B N0 : ℕ) : 0 < swirlBound B N0 := by
  have hM0 : 0 < (SelectedPrimary.choice B N0).prepared.M :=
    zero_lt_one.trans_le (SelectedPrimary.choice B N0).prepared.one_le_M
  exact mul_pos (zero_lt_one.trans_le (SelectedSignedGeometry.powerBound_one _))
    (mul_pos (by norm_num) (pow_pos hM0 2))

/-- **The swirl of the base flow at a point of the carrier of a nearby label, from above.** Let
`x` be a strip point of the chart of band `n` and `L` a label of band `m` with `n ≤ m + 4` and
`m ≤ n + 4`. If the slow point of `x` in the chart of band `m` lies in the carrier of `L`, then
`|base.angular n x| ≤ swirlBound B N0 = 2^(4 A) · 5 M²`.

Why it matters: it is the upper counterpart of `WaveSize.abs_base_angular_ge_of_window`, and the
local step of `abs_base_angular_le`. Proof idea: `prepared_abs_swirl_le` in the chart of band
`m`, the change of chart `WaveSize.base_angular_eq`, and `(Q_n / Q_m)^A ≤ 2^(4 A)`. -/
theorem abs_base_angular_le_of_carrier (L : SelectedPrimary.Label B N0) {n : ℕ}
    (h1 : n ≤ BaseChartJets.cellBand L + 4) (h2 : BaseChartJets.cellBand L ≤ n + 4) {x : Point}
    (hx : x ∈ strip.domain)
    (hcar : SelectedPrimaryCovariance.nativePoint n x L ∈
      (PrimaryGeometryAssembly.domain SelectedPrimary.nominal
        (SelectedPrimary.choice B N0).prepared.N).carrier L) :
    |(SelectedPrimary.commonContext B).base.angular n x| ≤ swirlBound B N0 := by
  have hQn := ChartScales.Q_pos n
  have hQm := ChartScales.Q_pos (BaseChartJets.cellBand L)
  have hratio : ChartScales.Q n ^ CoordinateAlgebra.A SelectedPrimary.h *
      ChartScales.Q (BaseChartJets.cellBand L) ^ (-CoordinateAlgebra.A SelectedPrimary.h) ≤
      SelectedSignedGeometry.powerBound (CoordinateAlgebra.A SelectedPrimary.h) := by
    rw [← SelectedPrimaryDynamics.velocityScale_eq]
    exact SelectedSignedGeometry.dyadic_ratioPower_le h1 h2 _
  have hpos : 0 < ChartScales.Q n ^ CoordinateAlgebra.A SelectedPrimary.h *
      ChartScales.Q (BaseChartJets.cellBand L) ^ (-CoordinateAlgebra.A SelectedPrimary.h) :=
    mul_pos (Real.rpow_pos_of_pos hQn _) (Real.rpow_pos_of_pos hQm _)
  have hswirl := prepared_abs_swirl_le (SelectedPrimary.choice B N0).prepared L hcar
  rw [WaveSize.base_angular_eq n hx L, abs_mul, abs_of_pos hpos]
  exact mul_le_mul hratio hswirl (abs_nonneg _)
    (zero_le_one.trans (SelectedSignedGeometry.powerBound_one _))

/-- **The swirl of the base flow on the strip, from above.** For the selected construction with
budget `B` and threshold `N0`, with `N` the band threshold of its prepared geometry: for every
band `n ≥ N + 1` and every point `x` of the strip of the chart of band `n`,
`|base.angular n x| ≤ swirlBound B N0 = 2^(4 A) · 5 M²`. The bound does not depend on the band or
on the point. Bands `n ≤ N` are not covered.

Why it matters: it is the upper bound for the base part that the lower half of the precision law
divides by; with `WaveSize.abs_base_angular_ge_of_ne` the base swirl is bounded from the two
sides wherever a piece is active. Proof idea: in these bands the squares of the masks of the
labels sum to one at every strip point, so some label of a nearby band has a nonzero mask there
(`ResidualOscillation.exists_label_mask`); then the slow point lies in the carrier of that label
and `abs_base_angular_le_of_carrier` applies. -/
@[answers precision : construction]
theorem abs_base_angular_le {n : ℕ} (hn : (SelectedPrimary.choice B N0).prepared.N + 1 ≤ n)
    {x : Point} (hx : x ∈ strip.domain) :
    |(SelectedPrimary.commonContext B).base.angular n x| ≤ swirlBound B N0 := by
  obtain ⟨L, hL, hmask⟩ := ResidualOscillation.exists_label_mask (B := B) (N0 := N0) hn hx
  have hm : SelectedPrimary.spatialMask L (SelectedPrimaryCovariance.nativePoint n x L) ≠ 0 :=
    abs_pos.1 ((Real.sqrt_pos.2 (by norm_num)).trans_le hmask)
  have hT := SelectedInitialization.strip_time x hx
  have hcar := SelectedGaussianCoverage.slowMaskCore_inside SelectedPrimary.certificate
    SelectedPrimary.modulation (SelectedPrimary.choice B N0).prepared L
    (SelectedPrimary.spatialMask_native_support L _ hm)
    (SelectedPrimaryCovariance.nativePoint_time n hT L)
  have hact : ((L, (0 : Fin 2)) : Index B N0) ∈
      SelectedPrimary.activeLabels SelectedPrimary.standardRegion B N0 n := by
    rw [SelectedPrimaryCovariance.activeLabels_product]
    exact Finset.mem_product.2 ⟨hL, Finset.mem_univ _⟩
  obtain ⟨h1, h2⟩ := ResidualOscillation.active_distance (l := ((L, 0) : Index B N0)) hact
  exact abs_base_angular_le_of_carrier L h1 h2 hx hcar

/-! ### Centre points -/

/-- Moving a chart point along the fast direction of the chart of band `n` changes only the clock
of its copy: for every chart point `p`, label `l`, copy `k` and real `v` there is a chart point
`p'` with the same radius and the same slow coordinates whose copy has the slow point and the
transverse coordinate of the copy of `p` and the clock `v`. -/
private theorem exists_clock (l : Index B N0) (n : ℕ) (k : Frequency) (p : Point) (v : ℝ) :
    ∃ p' : Point, p'.1 = p.1 ∧ p'.2.1 = p.2.1 ∧
      nativeCopy l n k p' = ((nativeCopy l n k p).1, ((nativeCopy l n k p).2.1, v)) := by
  have hQ := ChartScales.Q_pos n
  have hcs : 0 < SelectedPrimaryDynamics.clockScale l.1 n :=
    div_pos (Real.rpow_pos_of_pos hQ _) (Real.rpow_pos_of_pos (ChartScales.Q_pos _) _)
  -- `f`: the fast direction of the chart of band `n` at `(p, 0)`
  obtain ⟨f, hf⟩ : ∃ f : SelectedPrimary.FullPoint, f =
      (PrimaryResidualClass.directions (SelectedPrimary.commonContext B)).fastField n (p, 0) :=
    ⟨_, rfl⟩
  -- in absolute coordinates `f` is a multiple of the fast direction
  have hfast : SelectedPrimaryCoherence.absoluteChart n f =
      ChartScales.Q n ^ (1 + SelectedPrimary.h) •
        SelectedPrimaryCoherence.absoluteFast
          (SelectedPrimaryCoherence.absoluteChart n (p, 0)) := by
    rw [hf]
    exact SelectedPrimaryCoherence.absoluteChart_fast B n (p, 0)
  -- the linear part of the copy map sends `f` to a pure clock direction
  have hlin : SelectedPrimaryDynamics.copyLinear l.2 l.1 n f =
      (0, (0, SelectedPrimaryDynamics.clockScale l.1 n)) := by
    rw [hf]
    exact SelectedPrimaryDynamics.copyLinear_fast l.2 l.1 n (p, 0)
  -- `f` has no radius component and no slow components
  have hf1 : f.1.1 = 0 := by
    have h' : Real.sqrt (ChartScales.Q n) * f.1.1 =
        ChartScales.Q n ^ (1 + SelectedPrimary.h) * 0 :=
      congrArg (fun y : SelectedPrimaryCoherence.Absolute ↦ y.1.1.1) hfast
    rw [mul_zero] at h'
    exact (mul_eq_zero.1 h').resolve_left (Real.sqrt_pos.2 hQ).ne'
  have hf2 : f.1.2.1.2 = 0 := by
    have h' : ChartScales.Q n ^ CoordinateAlgebra.D SelectedPrimary.h * f.1.2.1.2 =
        ChartScales.Q n ^ (1 + SelectedPrimary.h) * 0 :=
      congrArg (fun y : SelectedPrimaryCoherence.Absolute ↦ y.1.1.2.1) hfast
    rw [mul_zero] at h'
    exact (mul_eq_zero.1 h').resolve_left (Real.rpow_pos_of_pos hQ _).ne'
  have hf3 : f.1.2.1.1 = 0 := by
    have h' : ChartScales.Q n * f.1.2.1.1 = ChartScales.Q n ^ (1 + SelectedPrimary.h) * 0 :=
      congrArg (fun y : SelectedPrimaryCoherence.Absolute ↦ y.1.1.2.2) hfast
    rw [mul_zero] at h'
    exact (mul_eq_zero.1 h').resolve_left hQ.ne'
  -- the step `t` along `f` that moves the clock of the copy to `v`
  obtain ⟨t, ht⟩ : ∃ t : ℝ,
      (nativeCopy l n k p).2.2 + t * SelectedPrimaryDynamics.clockScale l.1 n = v :=
    ⟨(v - (nativeCopy l n k p).2.2) / SelectedPrimaryDynamics.clockScale l.1 n, by
      rw [div_mul_cancel₀ _ hcs.ne']
      ring⟩
  -- the copy map is affine: the copy of the moved point differs in the clock only
  have hcopy : SelectedPrimaryDynamics.copyPoint l.2 l.1 n k
        (((p, 0) : SelectedPrimary.FullPoint) + t • f) =
      SelectedPrimaryDynamics.copyPoint l.2 l.1 n k ((p, 0) : SelectedPrimary.FullPoint) +
        t • ((0, (0, SelectedPrimaryDynamics.clockScale l.1 n)) :
          SelectedSignedGeometry.Native) := by
    rw [SelectedPrimaryDynamics.copyPoint_affine l.2 l.1 n k
        (((p, 0) : SelectedPrimary.FullPoint) + t • f),
      SelectedPrimaryDynamics.copyPoint_affine l.2 l.1 n k ((p, 0) : SelectedPrimary.FullPoint),
      map_add, map_smul, hlin]
    abel
  -- the moved point: same radius, same slow coordinates, clock `v`
  refine ⟨(((p, 0) : SelectedPrimary.FullPoint) + t • f).1, ?_, ?_, ?_⟩
  · change p.1 + t * f.1.1 = p.1
    rw [hf1, mul_zero, add_zero]
  · have hz : f.1.2.1 = 0 := Prod.ext hf3 hf2
    change p.2.1 + t • f.1.2.1 = p.2.1
    rw [hz, smul_zero, add_zero]
  · have hrfl : nativeCopy l n k (((p, 0) : SelectedPrimary.FullPoint) + t • f).1 =
        SelectedPrimaryDynamics.copyPoint l.2 l.1 n k
          (((p, 0) : SelectedPrimary.FullPoint) + t • f) := rfl
    rw [hrfl, hcopy]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (nativeCopy l n k p).1 + t • (0 : Slow) = (nativeCopy l n k p).1
      rw [smul_zero, add_zero]
    · change (nativeCopy l n k p).2.1 + t * 0 = (nativeCopy l n k p).2.1
      rw [mul_zero, add_zero]
    · change (nativeCopy l n k p).2.2 + t * SelectedPrimaryDynamics.clockScale l.1 n = v
      exact ht

/-- **Centre points.** `CenterPoint B N0 M n l p k` collects what the lower bound of the velocity
needs from a chart point `p` of band `n`, a label `l` and a lattice copy `k`, with
`(q, (ξ, v)) = nativeCopy l n k p`: the label is active in band `n`, `p` lies in the strip, the
torus coordinates `(ξ, v)` lie in the core of the clock window, the slow point `q` lies in the
positive part of the reference set and in the chart carrier of the label with profile radius
strictly between the two edge radii, the clock `v` is the centre `ell / 2` of the slot (where the
slot cutoff is one), and one constant `M` bounds the mask, the moving weight and the growth
factor as for `ResidualOscillation.GoodPoint`. Every good point gives a centre point
(`exists_center`). -/
structure CenterPoint (B N0 : ℕ) (M : ℝ) (n : ℕ) (l : Index B N0) (p : Point)
    (k : Frequency) : Prop where
  /-- The label is active in band `n`. -/
  active : l ∈ (SelectedInitialization.initialCycleState B N0).coefficients.labels n
  /-- The chart point lies in the strip. -/
  strip : p ∈ SelectedInitialization.geometry.strip.domain
  /-- The torus coordinates of the copy lie in the core of the clock window. -/
  core : (nativeCopy l n k p).2 ∈ (SelectedPrimary.clockWindow l.1).core
  /-- The slow point of the copy lies in the positive part of the reference set. -/
  positive : (nativeCopy l n k p).1 ∈ PositiveRepresentatives.positivePart
    (AlignedProfileSpectralCone.referenceSet SelectedPrimary.nominal)
  /-- The slow point of the copy lies in the chart carrier of the label. -/
  cell : (nativeCopy l n k p).1 ∈ (PrimaryGeometryAssembly.domain SelectedPrimary.nominal
    (SelectedPrimary.choice B N0).prepared.N).carrier l.1
  /-- The profile radius of the copy lies strictly between the two edge radii. -/
  radius : PrimaryTargetBounds.profileRadius SelectedPrimary.h (nativeCopy l n k p).1 ∈
    Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
      (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal)
  /-- The clock of the copy is the centre of the slot. -/
  clock : (nativeCopy l n k p).2.2 = (SelectedPrimary.phases B N0 0).L l.1 / 2
  /-- The spatial mask times the transverse cutoff is at least `1 / M` in absolute value at the
  copy. -/
  mask : 1 / M ≤ |SelectedPrimary.spatialMask l.1 (nativeCopy l n k p).1 *
    PartitionedCovariance.cutoff SelectedPrimary.slots.radius (nativeCopy l n k p).2.1|
  /-- The moving weight is at least `1 / M` at the slow point of the copy. -/
  weight : 1 / M ≤
    PrimaryTargetBounds.movingWeight SelectedPrimary.nominal (nativeCopy l n k p).1
  /-- The growth factor of the strip is at most `M n²` at the chart point. -/
  growth : SelectedInitialization.geometry.strip.growth n p ≤ M * ChartScales.S n

/-- **Every good point gives a centre point.** If `p` is a good point of band `n` for the label
`l`, the copy `k` and the constant `M` (`ResidualOscillation.GoodPoint`), there is a chart point
`p'` that is a centre point for the same band, label, copy and constant. The theorem exports the
resulting `CenterPoint`; it does not export the coordinate equalities of the proof, the label
carrier of the good point, or a relation to the graph of a space-time point.

Why it matters: a good point has its clock in the switch-on window of the slot cutoff, where the
value of the cutoff is not known. At the centre of the slot the cutoff is one and the reference
envelope is at least one, so the lower bound for the amplitude applies there. Proof idea: the
proof constructs `p'` by preserving the radius and the slow coordinates and moving the native
clock to the centre of the slot, along the fast direction of the chart. -/
@[answers precision : construction]
theorem exists_center {M : ℝ} {n : ℕ} {l : Index B N0} {p : Point} {k : Frequency}
    (hg : GoodPoint B N0 M n l p k) : ∃ p' : Point, CenterPoint B N0 M n l p' k := by
  have hell : 0 < (SelectedPrimary.phases B N0 0).L l.1 :=
    (SelectedPrimary.phases B N0 0).L_pos l.1
  obtain ⟨p', h1, h2, hcopy⟩ := exists_clock l n k p ((SelectedPrimary.phases B N0 0).L l.1 / 2)
  have hp' : p' = (p.1, (p.2.1, p'.2.2)) := Prod.ext h1 (Prod.ext h2 rfl)
  have hs := (BaseContextAssembly.nativeStrip_mem SelectedPrimary.nominal
    SelectedPrimary.standardRegion p).mp hg.strip
  have hstrip : p' ∈ SelectedInitialization.geometry.strip.domain := by
    rw [hp']
    exact (BaseContextAssembly.nativeStrip_mem SelectedPrimary.nominal
      SelectedPrimary.standardRegion (p.1, (p.2.1, p'.2.2))).mpr hs
  have hgrowth : SelectedInitialization.geometry.strip.growth n p' =
      SelectedInitialization.geometry.strip.growth n p := by
    rw [hp']
    rfl
  have hcore : (nativeCopy l n k p).2.1 ∈
        Icc (-SelectedPrimary.slots.radius) SelectedPrimary.slots.radius ∧
      (nativeCopy l n k p).2.2 ∈ Icc (0 : ℝ) ((SelectedPrimary.phases B N0 0).L l.1) := hg.core
  refine ⟨p', hg.active, hstrip, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcopy]
    change (nativeCopy l n k p).2.1 ∈
        Icc (-SelectedPrimary.slots.radius) SelectedPrimary.slots.radius ∧
      (SelectedPrimary.phases B N0 0).L l.1 / 2 ∈
        Icc (0 : ℝ) ((SelectedPrimary.phases B N0 0).L l.1)
    exact ⟨hcore.1, ⟨by linarith, by linarith⟩⟩
  · rw [hcopy]
    exact hg.positive
  · rw [hcopy]
    exact hg.cell
  · rw [hcopy]
    exact hg.radius
  · exact congrArg (fun y : SelectedSignedGeometry.Native ↦ y.2.2) hcopy
  · rw [hcopy]
    exact hg.mask
  · rw [hcopy]
    exact hg.weight
  · rw [hgrowth]
    exact hg.growth

/-- At a centre point the normalized clock of the copy is `1 / 2`, so it lies in the middle two
thirds of the slot. -/
private theorem CenterPoint.clock_le {M : ℝ} {n : ℕ} {l : Index B N0} {p : Point}
    {k : Frequency} (hc : CenterPoint B N0 M n l p k) :
    |(nativeCopy l n k p).2.2 / (SelectedPrimary.phases B N0 0).L l.1 - 1 / 2| ≤ 1 / 3 := by
  have hne : (SelectedPrimary.phases B N0 0).L l.1 ≠ 0 :=
    ((SelectedPrimary.phases B N0 0).L_pos l.1).ne'
  have h : (nativeCopy l n k p).2.2 / (SelectedPrimary.phases B N0 0).L l.1 = 1 / 2 := by
    rw [hc.clock]
    field_simp
  rw [h, sub_self, abs_zero]
  norm_num

/-! ### The amplitude at a centre point -/

/-- At a centre point, component `0` of the cut amplitude of the piece is the velocity scale
`Q_n^A / Q_m^A` times component `0` of the raw velocity at the copy: the slot cutoff is one at the
centre of the slot, and the attached raw velocity is the raw velocity there. -/
private theorem cut_amplitude_eq {M : ℝ} {n : ℕ} {l : Index B N0} {p : Point} {k : Frequency}
    (hc : CenterPoint B N0 M n l p k) :
    ((SelectedPrimary.chartCoefficients l.2 l.1).withCutoff
        (SelectedPrimary.chartCutoff l.2 l.1)).amplitude n (p, 0) 0 =
      ((SelectedPrimaryDynamics.velocityScale l.1 n *
        SelectedPrimary.rawVelocity l.2 l.1 (nativeCopy l n k p) 0 : ℝ) : ℂ) := by
  have hell : 0 < (SelectedPrimary.phases B N0 0).L l.1 :=
    (SelectedPrimary.phases B N0 0).L_pos l.1
  have hcore : (SelectedPrimaryDynamics.copyPoint l.2 l.1 n k
      ((p, 0) : SelectedPrimary.FullPoint)).2 ∈ (SelectedPrimary.clockWindow l.1).core := hc.core
  have hamp : (SelectedPrimary.chartCoefficients l.2 l.1).amplitude n (p, 0) =
      SelectedPrimaryDynamics.velocityScale l.1 n •
        CurlClassBounds.complexify
          (SelectedPrimary.attachedRawVelocity l.2 l.1 (nativeCopy l n k p)) :=
    (SelectedPrimaryDynamics.amplitude_germ l.2 l.1 n k hcore).self_of_nhds
  have hcut : SelectedPrimary.chartCutoff l.2 l.1 n (p, 0) =
      SelectedPrimary.gaussian l.1 (nativeCopy l n k p) :=
    (SelectedInitialExcluded.chartCutoff_germ
      ((l.2, l.1) : SelectedPrimaryBounds.SignedLabel B N0) n k hcore).self_of_nhds
  have hψ : SelectedPrimary.gaussian l.1 (nativeCopy l n k p) = 1 := by
    change GaussianTailFlat.slotCutoff ((SelectedPrimary.phases B N0 0).L l.1)
      (nativeCopy l n k p).2.2 = 1
    rw [hc.clock]
    exact GaussianTailFlat.slotCutoff_one hell (by rw [sub_self, abs_zero]; linarith)
  have hraw := GaussianError.attachedRawVelocity_eq l.2 l.1 (x := nativeCopy l n k p) hc.radius
    hc.clock_le
  have h1 : ((SelectedPrimary.chartCoefficients l.2 l.1).withCutoff
      (SelectedPrimary.chartCutoff l.2 l.1)).amplitude n (p, 0) =
      SelectedPrimary.chartCutoff l.2 l.1 n (p, 0) •
        (SelectedPrimary.chartCoefficients l.2 l.1).amplitude n (p, 0) := rfl
  rw [h1, hamp, hcut, hψ, one_smul, hraw, Pi.smul_apply, CurlClassBounds.complexify_apply,
    Complex.real_smul, Complex.ofReal_mul]

/-- The constant `A` of the main term at a centre point with constant `M`:
`√(inverseLower / M) · (1 / M) · pulseFactor`, divided by
`powerBound A_h · powerBound (-h / 2)`, with `powerBound e = 2^(4 |e|)` and
`A_h = CoordinateAlgebra.A h`. -/
def floorConstant (B N0 : ℕ) (M : ℝ) : ℝ :=
  1 / SelectedSignedGeometry.powerBound (CoordinateAlgebra.A SelectedPrimary.h) *
      (Real.sqrt ((SelectedPrimary.choice B N0).inverseLower * (1 / M)) /
        SelectedSignedGeometry.powerBound (-(SelectedPrimary.h * (1 / 2)))) *
      (1 / M) * GaussianError.pulseFactor B N0

/-- For `M > 0`, `floorConstant B N0 M` is positive. -/
theorem floorConstant_pos {M : ℝ} (hM : 0 < M) : 0 < floorConstant B N0 M := by
  have h1 := zero_lt_one.trans_le
    (SelectedSignedGeometry.powerBound_one (CoordinateAlgebra.A SelectedPrimary.h))
  have h2 := zero_lt_one.trans_le
    (SelectedSignedGeometry.powerBound_one (-(SelectedPrimary.h * (1 / 2))))
  have h5 := (SelectedPrimary.choice B N0).inverseLower_pos
  unfold floorConstant
  exact mul_pos (mul_pos (mul_pos (one_div_pos.2 h1)
    (div_pos (Real.sqrt_pos.2 (mul_pos h5 (one_div_pos.2 hM))) h2)) (one_div_pos.2 hM))
    (GaussianError.pulseFactor_pos B N0)

/-- **The cut amplitude at a centre point, from below.** At a centre point with constant `M > 0`
whose label satisfies `GaussianError.LargeLabel`, component `0` of the cut amplitude of the piece
(the slot cutoff times the amplitude of the pulse, before the curl correction) has modulus at
least `floorConstant B N0 M · ε_n^(1/2) · P(v)`, with `P(v)` the reference envelope of the label
at the clock `v = ell / 2` of the copy.

Why it matters: it is the main term of the lower bound for the waves; the curl correction is the
error term (`exists_curl_le`). Proof idea: at a centre point the cut amplitude is the velocity
scale between the two charts times the raw velocity of the pulse at the copy; the scale is at
least `1 / 2^(4 A)`, and `GaussianError.abs_rawVelocity_ge` bounds the raw velocity from below
by the amplitude floor, the mask and the envelope. -/
theorem norm_cut_amplitude_ge {M : ℝ} (hM : 0 < M) {n : ℕ} {l : Index B N0} {p : Point}
    {k : Frequency} (hc : CenterPoint B N0 M n l p k)
    (hlarge : GaussianError.LargeLabel B N0 l.1) :
    floorConstant B N0 M * ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) *
        SelectedPrimaryBounds.pulseEnvelope (l.2, l.1) (nativeCopy l n k p).2.2 ≤
      ‖((SelectedPrimary.chartCoefficients l.2 l.1).withCutoff
        (SelectedPrimary.chartCutoff l.2 l.1)).amplitude n (p, 0) 0‖ := by
  -- the band of an active label is at distance at most four from `n`
  obtain ⟨h1, h2⟩ := ResidualOscillation.active_distance hc.active
  have hell : 0 < (SelectedPrimary.phases B N0 0).L l.1 :=
    (SelectedPrimary.phases B N0 0).L_pos l.1
  have hε := ChartScales.epsilon_pos SelectedPrimary.h n
  have hP := GaussianError.pulseEnvelope_pos (B := B) (N0 := N0) (l.2, l.1)
    (nativeCopy l n k p).2.2
  have hpb₁ := zero_lt_one.trans_le
    (SelectedSignedGeometry.powerBound_one (CoordinateAlgebra.A SelectedPrimary.h))
  have hpb₂ := zero_lt_one.trans_le
    (SelectedSignedGeometry.powerBound_one (-(SelectedPrimary.h * (1 / 2))))
  have hv : (nativeCopy l n k p).2.2 ∈ Icc 0 ((SelectedPrimary.phases B N0 0).L l.1) := by
    rw [hc.clock]
    exact ⟨by linarith, by linarith⟩
  -- the raw velocity of the pulse from below, in the native coordinates of the label
  have hraw := GaussianError.abs_rawVelocity_ge l.2 l.1 (x := nativeCopy l n k p) hc.positive
    hc.cell hlarge hv
  -- the velocity scale between the two charts is at least `1 / 2^(4 A)`
  have ha : 1 / SelectedSignedGeometry.powerBound (CoordinateAlgebra.A SelectedPrimary.h) ≤
      SelectedPrimaryDynamics.velocityScale l.1 n :=
    SelectedSignedGeometry.dyadic_ratioPower_lower h1 h2 _
  have hscale : 0 < SelectedPrimaryDynamics.velocityScale l.1 n :=
    (one_div_pos.2 hpb₁).trans_le ha
  -- the amplitude floor of the label is at least a constant times `ε_n^(1/2)`
  have hfl := ResidualOscillation.amplitudeFloor_ge l.1 h1 h2 (one_div_pos.2 hM).le hc.weight
  have hPf : 0 ≤ GaussianError.pulseFactor B N0 *
      SelectedPrimaryBounds.pulseEnvelope (l.2, l.1) (nativeCopy l n k p).2.2 :=
    (mul_pos (GaussianError.pulseFactor_pos B N0) hP).le
  -- floor, mask and envelope together bound the raw velocity from below
  have hlow : ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) *
        (Real.sqrt ((SelectedPrimary.choice B N0).inverseLower * (1 / M)) /
          SelectedSignedGeometry.powerBound (-(SelectedPrimary.h * (1 / 2)))) * (1 / M) *
        (GaussianError.pulseFactor B N0 *
          SelectedPrimaryBounds.pulseEnvelope (l.2, l.1) (nativeCopy l n k p).2.2) ≤
      |SelectedPrimary.rawVelocity l.2 l.1 (nativeCopy l n k p) 0| :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul hfl hc.mask (one_div_pos.2 hM).le
      (GaussianError.amplitudeFloor_nonneg _ _)) hPf) hraw
  have hlow0 : 0 ≤ ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) *
        (Real.sqrt ((SelectedPrimary.choice B N0).inverseLower * (1 / M)) /
          SelectedSignedGeometry.powerBound (-(SelectedPrimary.h * (1 / 2)))) * (1 / M) *
        (GaussianError.pulseFactor B N0 *
          SelectedPrimaryBounds.pulseEnvelope (l.2, l.1) (nativeCopy l n k p).2.2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hε.le _)
      (div_nonneg (Real.sqrt_nonneg _) hpb₂.le)) (one_div_pos.2 hM).le) hPf
  -- the cut amplitude is the velocity scale times the raw velocity: multiply the two bounds
  rw [cut_amplitude_eq hc, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hscale]
  refine le_trans (le_of_eq ?_) (mul_le_mul ha hlow hlow0 hscale.le)
  unfold floorConstant
  ring

/-- **The curl correction at centre points.** There are `C ≥ 0` and `k₀` such that at every
centre point with constant `M > 0` (every band `n`, label `l`, chart point `p`, copy `k`), the
curl correction of the cut amplitude of the piece of `l` has norm at most
`C M^k₀ ε_n^(1/2) ε_n^(1/2 - κ) S_n^k₀ P(v)`, with `κ = ChartScales.kappa` and `P(v)` the
reference envelope at the clock of the copy. The constants `C` and `k₀` are those of the wave
class of order `1 - κ` of the curl corrections (`SelectedPrimaryBounds.chart_curl_uniform`) and
are not computed.

Why it matters: against the main term `ε_n^(1/2) P` the correction carries the extra factor
`ε_n^(1/2 - κ) S_n^k₀`, which tends to zero with the band; so the correction cannot cancel the
main term in large bands. Proof idea: the class bound at order zero of differentiation, with the
growth factor of the strip at most `M S_n` at a centre point and the edge weight at most one. -/
theorem exists_curl_le (B N0 : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k₀ : ℕ, ∀ M : ℝ, 0 < M → ∀ (n : ℕ) (l : Index B N0) (p : Point)
      (k : Frequency), CenterPoint B N0 M n l p k →
      ‖(SelectedPrimaryBounds.cutCoefficients
            ((l.2, l.1) : SelectedPrimaryBounds.SignedLabel B N0)).curlCorrection
          SelectedPrimaryBounds.fullStrip (SelectedPrimaryBounds.directions B) n (p, 0)‖ ≤
        C * M ^ k₀ *
              (ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) *
                ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 - ChartScales.kappa)) *
            ChartScales.S n ^ k₀ *
          SelectedPrimaryBounds.pulseEnvelope (l.2, l.1) (nativeCopy l n k p).2.2 := by
  -- the constant and the degree of the wave class of the curl corrections, at order zero
  obtain ⟨C, hC, k₀, hb⟩ :=
    (SelectedPrimaryBounds.chart_curl_uniform (B := B) (N0 := N0)).bounds 0
  refine ⟨C, hC, k₀, fun M hM n l p k hc ↦ ?_⟩
  have h0 := hb (l.2, l.1) n (p, 0) hc.strip 0 le_rfl
  rw [norm_iteratedFDeriv_zero] at h0
  refine h0.trans ?_
  have hε := ChartScales.epsilon_pos SelectedPrimary.h n
  have hS : 0 ≤ ChartScales.S n := sq_nonneg _
  have hP := GaussianError.pulseEnvelope_pos (B := B) (N0 := N0) (l.2, l.1)
    (nativeCopy l n k p).2.2
  -- at a centre point the growth factor of the strip is at most `M S_n`
  have hpow : SelectedInitialization.geometry.strip.growth n p ^ k₀ ≤
      (M * ChartScales.S n) ^ k₀ :=
    pow_le_pow_left₀ (SelectedInitialization.geometry.strip.growth_nonneg n p) hc.growth k₀
  -- the edge weight is at most one
  have hroot : Real.sqrt (SelectedInitialization.geometry.strip.zeta p) ≤ 1 :=
    (Real.sqrt_le_sqrt (ResidualOscillation.strip_zeta_le_one p)).trans_eq Real.sqrt_one
  have h0' : 0 ≤ C * (ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) *
      ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 - ChartScales.kappa)) :=
    mul_nonneg hC (mul_nonneg (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg hε.le _))
  -- `ε^(1 - κ) = ε^(1/2) ε^(1/2 - κ)`
  have hexp : ChartScales.epsilon SelectedPrimary.h n ^ (1 - ChartScales.kappa) =
      ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) *
        ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 - ChartScales.kappa) := by
    rw [← Real.rpow_add hε]
    congr 1
    ring
  change C * ChartScales.epsilon SelectedPrimary.h n ^ (1 - ChartScales.kappa) *
      SelectedInitialization.geometry.strip.growth n p ^ k₀ *
      (Real.sqrt (SelectedInitialization.geometry.strip.zeta p) *
        SelectedInitialization.envelope l n p) ≤ _
  -- the weight of the class is the pulse envelope at the clock of the copy
  rw [ResidualOscillation.envelope_eq_pulseEnvelope hc.active k hc.core, hexp]
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hpow h0')
    (mul_le_mul_of_nonneg_right hroot hP.le) (mul_nonneg (Real.sqrt_nonneg _) hP.le)
    (mul_nonneg h0' (pow_nonneg (mul_nonneg hM.le hS) _))) (le_of_eq ?_)
  ring

/-! ### One piece at one angle -/

/-- The velocity of a piece at the chart point `p` and the angle `θ` is
`Re (a_i e^{i(ω Φ(p) + m θ)})`, with `a` the corrected amplitude at `p`, `ω` and `Φ` the
frequency and the phase of the label and `m` its angular wave number. -/
private theorem velocity_eq (l : Index B N0) (n : ℕ) (p : Point) (θ : ℝ) (i : Fin 3) :
    (SelectedPrimary.piece SelectedPrimary.standardRegion l.2 l.1).velocity n (p, θ) i =
      ((SelectedPrimary.piece SelectedPrimary.standardRegion l.2 l.1).exactCoefficients.amplitude
          n (p, 0) i *
        HarmonicFields.character 1
          ((SelectedPrimary.piece SelectedPrimary.standardRegion l.2 l.1).coefficients.frequency
              n * SelectedInitialMean.phase l n p +
            (SelectedInitialMean.angularMode l n : ℝ) * θ)).re := by
  -- the corrected amplitude does not depend on the angle
  have hamp : (SelectedPrimary.piece SelectedPrimary.standardRegion l.2
      l.1).exactCoefficients.amplitude n (p, θ) =
      (SelectedPrimary.piece SelectedPrimary.standardRegion l.2
        l.1).exactCoefficients.amplitude n (p, 0) :=
    SelectedInitialMean.exact_amplitude_angle l n p θ
  -- the phase is its value at angle zero plus the angular wave number times the angle
  have hph : (SelectedPrimary.piece SelectedPrimary.standardRegion l.2
        l.1).coefficients.frequency n *
      (SelectedPrimary.piece SelectedPrimary.standardRegion l.2 l.1).coefficients.phase n
        (p, θ) =
      (SelectedPrimary.piece SelectedPrimary.standardRegion l.2 l.1).coefficients.frequency n *
          SelectedInitialMean.phase l n p +
        (SelectedInitialMean.angularMode l n : ℝ) * θ :=
    SelectedInitialMean.phase_split l n p θ
  -- so the carrier is the character of that sum
  have hcar : HarmonicCalculus.carrier
      ((SelectedPrimary.piece SelectedPrimary.standardRegion l.2 l.1).coefficients.frequency n)
      ((SelectedPrimary.piece SelectedPrimary.standardRegion l.2 l.1).coefficients.phase n)
      (p, θ) =
      HarmonicFields.character 1
        ((SelectedPrimary.piece SelectedPrimary.standardRegion l.2 l.1).coefficients.frequency
            n * SelectedInitialMean.phase l n p +
          (SelectedInitialMean.angularMode l n : ℝ) * θ) := by
    rw [← hph]
    unfold HarmonicCalculus.carrier HarmonicCalculus.phaseFactor HarmonicFields.character
    congr 1
    push_cast
    ring
  change ((SelectedPrimary.piece SelectedPrimary.standardRegion l.2
      l.1).exactCoefficients.amplitude n (p, θ) i *
    HarmonicCalculus.carrier
      ((SelectedPrimary.piece SelectedPrimary.standardRegion l.2 l.1).coefficients.frequency n)
      ((SelectedPrimary.piece SelectedPrimary.standardRegion l.2 l.1).coefficients.phase n)
      (p, θ)).re = _
  rw [hamp, hcar]

/-- **One piece at one angle.** At a strip point `p` of the chart of band `n` and for a label
`l` that is active in band `n`, there is an angle `θ` at which the absolute value of component
`0` of the stage-zero seed oscillation is at least the modulus of component `0` of the corrected
amplitude of the piece of `l` at `p`.

Why it matters: it turns a lower bound for the modulus of a complex amplitude into a lower bound
for a real velocity component of the seed.
Proof idea: the angular wave number of the label is not zero, so the angle can be chosen with
`Re (a e^{iφ}) = ‖a‖` (`ResidualOscillation.exists_angles`); if `a ≠ 0` the piece of `l` is then
not zero at the point, so every other piece vanishes there (`WaveSize.velocity_eq_zero_of_ne`). -/
theorem exists_abs_oscillation_ge {n : ℕ} {l : Index B N0}
    (hl : l ∈ SelectedPrimary.activeLabels SelectedPrimary.standardRegion B N0 n) {p : Point}
    (hp : p ∈ strip.domain) :
    ∃ θ : ℝ, ‖(SelectedPrimary.piece SelectedPrimary.standardRegion l.2
        l.1).exactCoefficients.amplitude n (p, 0) 0‖ ≤
      |(SelectedInitialCoherence.seed B N0).oscillation n (p, θ) 0| := by
  classical
  rcases eq_or_ne ((SelectedPrimary.piece SelectedPrimary.standardRegion l.2
      l.1).exactCoefficients.amplitude n (p, 0) 0) 0 with h0 | h0
  · exact ⟨0, by rw [h0, norm_zero]; exact abs_nonneg _⟩
  -- an angle at which the real part of amplitude times carrier is the modulus of the amplitude
  obtain ⟨θ, -, hθ, -⟩ := ResidualOscillation.exists_angles
    ((SelectedPrimary.piece SelectedPrimary.standardRegion l.2
      l.1).exactCoefficients.amplitude n (p, 0) 0)
    ((SelectedPrimary.piece SelectedPrimary.standardRegion l.2 l.1).coefficients.frequency n *
      SelectedInitialMean.phase l n p) (SelectedInitialMean.angularMode_ne_zero l n)
  refine ⟨θ, le_of_eq ?_⟩
  have hv0 : (SelectedPrimary.piece SelectedPrimary.standardRegion l.2 l.1).velocity n (p, θ) 0 =
      ‖(SelectedPrimary.piece SelectedPrimary.standardRegion l.2
        l.1).exactCoefficients.amplitude n (p, 0) 0‖ := by
    rw [velocity_eq l n p θ 0]
    exact hθ
  -- the piece of `l` is not zero there, so every other piece vanishes and the sum is this piece
  have hv : (SelectedPrimary.piece SelectedPrimary.standardRegion l.2 l.1).velocity n (p, θ) ≠
      0 := by
    intro hz
    have h1 := congrFun hz 0
    rw [hv0] at h1
    exact h0 (norm_eq_zero.1 h1)
  have hsum : (SelectedInitialCoherence.seed B N0).oscillation n (p, θ) 0 =
      ∑ l' ∈ SelectedPrimary.activeLabels SelectedPrimary.standardRegion B N0 n,
        (SelectedPrimary.piece SelectedPrimary.standardRegion l'.2 l'.1).velocity n (p, θ) 0 :=
    rfl
  rw [hsum, Finset.sum_eq_single l (fun b _ hb ↦ by
      rw [WaveSize.velocity_eq_zero_of_ne (Ne.symm hb) n hp θ hv]
      rfl) (fun hna ↦ (hna hl).elim), hv0, abs_of_nonneg (norm_nonneg _)]

/-! ### The waves at a centre point -/

/-- **The reference envelope at the centre of the slot is at least one.** For every signed label
`l` with slot length `ell`, `1 ≤ P(ell / 2)`, with `P` the reference envelope of `l`. The envelope
is equal to one there (`ReducedPulse.referenceP_mid`); the proof is that identity, and only the
inequality is used below.

Why it matters: the bounds at a centre point carry the envelope as a factor; this removes it from
the lower bound. -/
theorem one_le_pulseEnvelope (l : SelectedPrimaryBounds.SignedLabel B N0) :
    1 ≤ SelectedPrimaryBounds.pulseEnvelope l ((SelectedPrimary.phases B N0 0).L l.2 / 2) :=
  (ReducedPulse.referenceP_mid ((SelectedPrimary.phases B N0 l.1).lam l.2)
    ((SelectedPrimary.phases B N0 l.1).u l.2) ((SelectedPrimary.phases B N0 l.1).L l.2)).ge

/-- **The waves at a centre point.** For every `M > 0` there is a band `N` such that, at every
centre point `p` with constant `M` of a band `n ≥ N` (for every label `l` and copy `k`), there is
an angle `θ` with `floorConstant B N0 M / 2 · ε_n^(1/2) ≤ |oscillation n (p, θ) 0|`, where
`oscillation` is the stage-zero seed oscillation, component `0` is the radial component and
`ε_n = Q_n^h = 2^(-h n)`. The band `N` is not computed; it depends on `B`, `N0` and `M`.

Why it matters: it is a lower bound for one component of the waves. The lower bound has the same
exponential factor `ε_n^(1/2)` as the upper bound of `WaveSize.abs_seed_oscillation_le`. The
upper bound also contains a polynomial factor in `S_n`. Proof idea: the modulus of component `0`
of the cut amplitude is at least `floorConstant · ε_n^(1/2) · P` (`norm_cut_amplitude_ge`, for
labels with `GaussianError.LargeLabel`). The curl correction is bounded by
`C M^k S_n^k ε_n^(1 - κ) P` (`exists_curl_le`). For fixed `M`, its ratio to the proved lower
bound of the main term tends to zero, so it is at most half of the main term in large bands. The
envelope at the centre of the slot is at least one (`one_le_pulseEnvelope`), and the angle is
chosen by `exists_abs_oscillation_ge`. -/
@[answers precision : construction]
theorem exists_centerPoint_oscillation_ge {M : ℝ} (hM : 0 < M) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (l : Index B N0) (p : Point) (k : Frequency),
      CenterPoint B N0 M n l p k → ∃ θ : ℝ,
        floorConstant B N0 M / 2 * ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) ≤
          |(SelectedInitialCoherence.seed B N0).oscillation n (p, θ) 0| := by
  -- the labels of the bands from `N₁` on are large labels; the bound for the curl correction
  obtain ⟨N₁, hN₁⟩ := GaussianError.exists_largeLabel B N0
  obtain ⟨C, hC, k₀, hcurl⟩ := exists_curl_le B N0
  have hA := floorConstant_pos (B := B) (N0 := N0) hM
  have hK : 0 ≤ C * M ^ k₀ := mul_nonneg hC (pow_nonneg hM.le _)
  have hδ : (0 : ℝ) < 1 / 2 - ChartScales.kappa := by norm_num [ChartScales.kappa]
  -- for fixed `M`, `S_n^k₀ ε_n^(1/2 - κ)` is below `floorConstant / (2 C M^k₀ + 1)` in late bands
  have hsmall := ChartScales.eventually_slow_power_epsilon_lt SelectedPrimary.h
    SelectedPrimary.outgoing.data.h_pos ((k₀ : ℕ) : ℝ) (1 / 2 - ChartScales.kappa)
    (floorConstant B N0 M / (2 * (C * M ^ k₀) + 1)) hδ (div_pos hA (by linarith))
  obtain ⟨N, hN'⟩ := eventually_atTop.1 (hsmall.and (eventually_ge_atTop (N₁ + 4)))
  refine ⟨N, fun n hn l p k hc ↦ ?_⟩
  obtain ⟨hsm, hn4⟩ := hN' n hn
  -- the label of a centre point of a band `n ≥ N₁ + 4` is a large label
  have hlarge : GaussianError.LargeLabel B N0 l.1 := hN₁ l.1 (by
    have h4 := (ResidualOscillation.active_distance hc.active).1
    omega)
  have hε := ChartScales.epsilon_pos SelectedPrimary.h n
  have hs0 : 0 ≤ ChartScales.S n := sq_nonneg _
  have hP := GaussianError.pulseEnvelope_pos (B := B) (N0 := N0) (l.2, l.1)
    (nativeCopy l n k p).2.2
  have hP1 : 1 ≤ SelectedPrimaryBounds.pulseEnvelope (l.2, l.1) (nativeCopy l n k p).2.2 := by
    rw [hc.clock]
    exact one_le_pulseEnvelope (l.2, l.1)
  rw [Real.rpow_natCast] at hsm
  have hsmall' := two_mul_mul_le_of_lt_div hK hsm
    (mul_nonneg (pow_nonneg hs0 _) (Real.rpow_nonneg hε.le _))
  -- the main term from below and the curl correction from above
  have hmain := norm_cut_amplitude_ge hM hc hlarge
  have herr := hcurl M hM n l p k hc
  -- an angle at which the seed oscillation is at least the modulus of the corrected amplitude
  obtain ⟨θ, hθ⟩ := exists_abs_oscillation_ge (l := l) hc.active hc.strip
  refine ⟨θ, le_trans ?_ hθ⟩
  -- the corrected amplitude is the cut amplitude plus the curl correction
  have hsplit : (SelectedPrimary.piece SelectedPrimary.standardRegion l.2
        l.1).exactCoefficients.amplitude n (p, 0) 0 =
      ((SelectedPrimary.chartCoefficients l.2 l.1).withCutoff
          (SelectedPrimary.chartCutoff l.2 l.1)).amplitude n (p, 0) 0 +
        (SelectedPrimaryBounds.cutCoefficients
            ((l.2, l.1) : SelectedPrimaryBounds.SignedLabel B N0)).curlCorrection
          SelectedPrimaryBounds.fullStrip (SelectedPrimaryBounds.directions B) n (p, 0) 0 := rfl
  have hcomp := norm_le_pi_norm ((SelectedPrimaryBounds.cutCoefficients
      ((l.2, l.1) : SelectedPrimaryBounds.SignedLabel B N0)).curlCorrection
    SelectedPrimaryBounds.fullStrip (SelectedPrimaryBounds.directions B) n (p, 0)) 0
  have htri := norm_sub_norm_le
    (((SelectedPrimary.chartCoefficients l.2 l.1).withCutoff
      (SelectedPrimary.chartCutoff l.2 l.1)).amplitude n (p, 0) 0)
    (-((SelectedPrimaryBounds.cutCoefficients
        ((l.2, l.1) : SelectedPrimaryBounds.SignedLabel B N0)).curlCorrection
      SelectedPrimaryBounds.fullStrip (SelectedPrimaryBounds.directions B) n (p, 0) 0))
  rw [norm_neg, sub_neg_eq_add] at htri
  -- the correction is at most half of the main term, and the envelope is at least one
  have h5 : C * M ^ k₀ * (ChartScales.S n ^ k₀ *
      ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 - ChartScales.kappa)) ≤
      floorConstant B N0 M / 2 := by linarith
  have h6 := mul_le_mul_of_nonneg_right h5
    (mul_nonneg (Real.rpow_nonneg hε.le (1 / 2 : ℝ)) hP.le)
  have h7 : floorConstant B N0 M / 2 * ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) ≤
      floorConstant B N0 M / 2 * ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) *
        SelectedPrimaryBounds.pulseEnvelope (l.2, l.1) (nativeCopy l n k p).2.2 :=
    le_mul_of_one_le_right (mul_nonneg (half_pos hA).le (Real.rpow_nonneg hε.le _)) hP1
  rw [hsplit]
  linarith

/-! ### A nonzero radial component in each sufficiently large band -/

/-- **The stage-zero seed has a nonzero radial component somewhere in each sufficiently large
band.** For the selected construction with every budget `B` and every threshold `N0` there are
`A > 0` and a band `N₁` such that for every band `n ≥ N₁` there are a point `p` of the strip of
the chart of band `n` and an angle `θ` with `A ε_n^(1/2) ≤ |oscillation n (p, θ) 0|`, where
`oscillation` is the stage-zero seed oscillation, component `0` is the radial component and
`ε_n = Q_n^h = 2^(-h n)`. The constants `A` and `N₁` are existential:
`A = floorConstant B N0 M / 2` for the constant `M` of the good points, and `N₁` is not computed.
No hypothesis on `N0` is needed. The point is a point of the lifted band chart: its auxiliary
torus coordinate and the angle are chosen freely, and it is not shown to be the chart point of a
space-time point.

Why it matters: it is the first statement of the folder that gives a point where the stage-zero
waves are not zero. The lower bound has the same exponential factor `ε_n^(1/2)` as the upper
bound `WaveSize.abs_seed_oscillation_le`. The upper bound also contains a polynomial factor in
`S_n`. Proof idea: a good point in every large band
(`PhysicalOscillation.exists_goodPoint_graph`), its centre point (`exists_center`), and the
bound at centre points (`exists_centerPoint_oscillation_ge`). -/
@[answers precision : construction]
theorem exists_oscillation_ge (B N0 : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n → ∃ p ∈ strip.domain, ∃ θ : ℝ,
      A * ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) ≤
        |(SelectedInitialCoherence.seed B N0).oscillation n (p, θ) 0| := by
  obtain ⟨M, hM, N, hN⟩ := PhysicalOscillation.exists_goodPoint_graph B N0
  obtain ⟨N', hN'⟩ := exists_centerPoint_oscillation_ge (B := B) (N0 := N0) hM
  refine ⟨floorConstant B N0 M / 2, half_pos (floorConstant_pos hM), max N N', fun n hn ↦ ?_⟩
  obtain ⟨t, r, l, k, -, -, hg⟩ := hN n ((le_max_left _ _).trans hn)
  obtain ⟨p', hc⟩ := exists_center hg
  obtain ⟨θ, hθ⟩ := hN' n ((le_max_right _ _).trans hn) l p' k hc
  exact ⟨p', hc.strip, θ, hθ⟩

/-- **The waves against the base flow, from below at one point of each large band.** For the
selected construction with every budget `B` and every threshold `N0` there are `c > 0` and a band
`N₁` such that for every band `n ≥ N₁` there are a point `p` of the strip of the chart of band
`n` and an angle `θ` with `c ε_n^(1/2) |base.angular n p| ≤ |oscillation n (p, θ) 0|`. The
constants are existential: `c = A / swirlBound B N0` with `A` of `exists_oscillation_ge`, and
`N₁` is not computed.

Why it matters: it is the lower counterpart, at some strip point and angle of each sufficiently
large band, of `WaveSize.abs_seed_oscillation_le_base`, which states the corresponding product
inequality in the other direction, with the factor `K ε_n^(1/2) (max 1 S_n)^d`, at every strip
point. The statement is a product inequality: it does not assert that the base swirl is not zero
at the point, and it does not export the absolute lower bound of `exists_oscillation_ge`,
although its proof uses the same witnesses. Proof idea: `exists_oscillation_ge` and the upper
bound `abs_base_angular_le` for the base swirl. -/
@[answers precision : construction]
theorem exists_oscillation_ge_base (B N0 : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n → ∃ p ∈ strip.domain, ∃ θ : ℝ,
      c * ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) *
          |(SelectedPrimary.commonContext B).base.angular n p| ≤
        |(SelectedInitialCoherence.seed B N0).oscillation n (p, θ) 0| := by
  obtain ⟨A, hA, N₁, h⟩ := exists_oscillation_ge B N0
  have hU := swirlBound_pos B N0
  refine ⟨A / swirlBound B N0, div_pos hA hU,
    max N₁ ((SelectedPrimary.choice B N0).prepared.N + 1), fun n hn ↦ ?_⟩
  obtain ⟨p, hp, θ, hw⟩ := h n ((le_max_left _ _).trans hn)
  have hbase := abs_base_angular_le (B := B) (N0 := N0) ((le_max_right _ _).trans hn) hp
  have hε := Real.rpow_nonneg (ChartScales.epsilon_pos SelectedPrimary.h n).le (1 / 2 : ℝ)
  refine ⟨p, hp, θ, le_trans ?_ hw⟩
  calc
    A / swirlBound B N0 * ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) *
          |(SelectedPrimary.commonContext B).base.angular n p| ≤
        A / swirlBound B N0 * ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) *
          swirlBound B N0 :=
      mul_le_mul_of_nonneg_left hbase (mul_nonneg (div_pos hA hU).le hε)
    _ = A * ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) := by
      field_simp

/-! ### The lower half of the precision law -/

/-- **A band with a lower bound for a wave and an upper bound for the base reaches the
threshold.** For every chart field `w`, every radix `β`, every integer `p` and every band
`n ≥ 1`: if at a strip point `x` of the chart of band `n`, an angle `θ` and a component `i`,
`a ≤ |w n (x, θ) i|` with `a > 0` and `|base.angular n x| ≤ U`, and if `β^(-p) / 2 · U ≤ a`,
then `Reaches B w β p n`.

Why it matters: it reduces `Reaches` to two one-sided bounds at one point, a lower bound for the
wave and an upper bound for the base swirl. Proof idea: chain the three inequalities; the wave is
not zero at the point because `a > 0`. -/
theorem reaches_of_le {w : CorrectionState.Oscillation Point} {β : Numerics.Radix} {p : ℤ}
    {n : ℕ} (hn : 1 ≤ n) {a U : ℝ} (ha : 0 < a) {x : Point} (hx : x ∈ strip.domain) {θ : ℝ}
    {i : Fin 3} (hw : a ≤ |w n (x, θ) i|)
    (hbase : |(SelectedPrimary.commonContext B).base.angular n x| ≤ U)
    (hp : bpow β (-p) / 2 * U ≤ a) : Reaches B w β p n := by
  have hb : 0 ≤ bpow β (-p) / 2 := (div_pos (bpow.pos β _) two_pos).le
  exact ⟨hn, x, θ, i, hx, abs_pos.1 (ha.trans_le hw),
    ((mul_le_mul_of_nonneg_left hbase hb).trans hp).trans hw⟩

/-- **The lower half of the precision law, band by band.** For the selected construction with
every budget `B` and every threshold `N0` there are `A > 0`, `U > 0` and a band `N₁` such that
for every radix `β`, every integer `p` and every band `n ≥ N₁` with
`β^(-p) / 2 · U ≤ A ε_n^(1/2)`: the stage-zero seed oscillation reaches the threshold of
precision `p` in band `n` (`Reaches`), and `n ≤ lastReach`. The constants are existential:
`A = floorConstant B N0 M / 2`, `U = swirlBound B N0`, and `N₁` is not computed; they do not
depend on `β` or `p`.

Why it matters: every band `n ≥ N₁` passing the test satisfies `Reaches` and is a lower bound for
`k(p) = lastReach`. Later results show that qualifying bands exist for all sufficiently large
natural precisions (`exists_eventually_le_lastReach`). Proof idea: `exists_oscillation_ge` gives a
point with the lower bound for the wave, `abs_base_angular_le` bounds the base swirl there,
`reaches_of_le` gives `Reaches`, and `WaveSize.Reaches.le_lastReach` with a wave bound of
`WaveSize.exists_isWaveBound` gives the inequality. -/
@[answers precision : construction]
theorem exists_le_lastReach (B N0 : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∃ U : ℝ, 0 < U ∧ ∃ N₁ : ℕ, ∀ (β : Numerics.Radix) (p : ℤ) (n : ℕ),
      N₁ ≤ n →
      bpow β (-p) / 2 * U ≤ A * ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) →
      Reaches B (SelectedInitialCoherence.seed B N0).oscillation β p n ∧
        n ≤ lastReach B (SelectedInitialCoherence.seed B N0).oscillation β p := by
  obtain ⟨A, hA, N₁, h⟩ := exists_oscillation_ge B N0
  obtain ⟨K, d, hW⟩ := WaveSize.exists_isWaveBound B N0
  refine ⟨A, hA, swirlBound B N0, swirlBound_pos B N0,
    max (max N₁ 1) ((SelectedPrimary.choice B N0).prepared.N + 1), fun β p n hn hp ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : 1 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn3 : (SelectedPrimary.choice B N0).prepared.N + 1 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨x, hx, θ, hw⟩ := h n hn1
  have hr : Reaches B (SelectedInitialCoherence.seed B N0).oscillation β p n :=
    reaches_of_le hn2 (mul_pos hA (Real.rpow_pos_of_pos (ChartScales.epsilon_pos _ n) _)) hx hw
      (abs_base_angular_le hn3 hx) hp
  exact ⟨hr, hr.le_lastReach hW⟩

/-- **The threshold in logarithms.** For every radix `β`, every integer `p` and every `U > 0`:
`-log (β^(-p) / 2 · U) = p log β + log 2 - log U`.

Why it matters: it shows that the test of `exists_le_lastReach` is affine in `p` after taking
logarithms. Proof idea: the logarithm of a product, a quotient and an integer power. -/
theorem neg_log_threshold (β : Numerics.Radix) (p : ℤ) {U : ℝ} (hU : 0 < U) :
    -Real.log (bpow β (-p) / 2 * U) = p * Real.log β.toReal + Real.log 2 - Real.log U := by
  have hb := bpow.pos β (-p)
  have h : Real.log (bpow β (-p)) = -(p : ℝ) * Real.log β.toReal := by
    change Real.log (β.toReal ^ (-p)) = -(p : ℝ) * Real.log β.toReal
    rw [Real.log_zpow, Int.cast_neg]
  rw [Real.log_mul (div_pos hb two_pos).ne' hU.ne', Real.log_div hb.ne' two_ne_zero, h]
  ring

/-- **The last band that reaches the threshold, from below, as a formula.** For the selected
construction with every budget `B` and every threshold `N0` there are `A > 0`, `U > 0` and a band
`N₁` such that for every radix `β` and every integer `p`: if
`n(p) = ⌊(2 / (h log 2)) (p log β + log 2 + log A - log U)⌋₊` is at least `N₁`, then
`n(p) ≤ lastReach`, the last band in which the stage-zero seed oscillation reaches the threshold
of precision `p`. The constants `A`, `U`, `N₁` are existential (`A = floorConstant B N0 M / 2`,
`U = swirlBound B N0`, `N₁` not computed) and do not depend on `β` or `p`. For `p` so small that
`n(p) < N₁` the statement says nothing.

Why it matters: it is the lower half of the precision law `k(p)` for the stage-zero waves. The
lower estimate is the natural floor of an affine expression with slope `2 log β / (h log 2)`.
For the seed, the upper estimate of `WaveSize.lastReach_le` is eventually affine with slope
`4 log β / (h log 2)`. Proof idea: the band
`n(p)` satisfies `(h log 2 / 2) n ≤ p log β + log 2 + log A - log U`, which is the test
`β^(-p) / 2 · U ≤ A ε_n^(1/2)` of `exists_le_lastReach` in logarithms (`neg_log_threshold`,
`ε_n^(1/2) = exp (-(h log 2 / 2) n)`). -/
@[answers precision : construction]
theorem exists_floor_le_lastReach (B N0 : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∃ U : ℝ, 0 < U ∧ ∃ N₁ : ℕ, ∀ (β : Numerics.Radix) (p : ℤ),
      N₁ ≤ ⌊2 / (SelectedPrimary.h * Real.log 2) *
          (p * Real.log β.toReal + Real.log 2 + Real.log A - Real.log U)⌋₊ →
      ⌊2 / (SelectedPrimary.h * Real.log 2) *
          (p * Real.log β.toReal + Real.log 2 + Real.log A - Real.log U)⌋₊ ≤
        lastReach B (SelectedInitialCoherence.seed B N0).oscillation β p := by
  obtain ⟨A, hA, U, hU, N₁, h⟩ := exists_le_lastReach B N0
  refine ⟨A, hA, U, hU, max N₁ 1, fun β p ↦ ?_⟩
  -- `n`: the floor of the affine expression
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊2 / (SelectedPrimary.h * Real.log 2) *
      (p * Real.log β.toReal + Real.log 2 + Real.log A - Real.log U)⌋₊ := ⟨_, rfl⟩
  rw [← hn]
  intro hN
  have hh0 : SelectedPrimary.h ≠ 0 := SelectedPrimary.outgoing.data.h_pos.ne'
  have hl0 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hc : 0 < SelectedPrimary.h * Real.log 2 :=
    mul_pos SelectedPrimary.outgoing.data.h_pos (Real.log_pos one_lt_two)
  have hq : 0 < bpow β (-p) / 2 * U := mul_pos (div_pos (bpow.pos β _) two_pos) hU
  have hthr := neg_log_threshold β p hU
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hN
  -- the affine expression is nonnegative because `n ≥ 1`, so `n` is at most it
  have hY0 : 0 ≤ 2 / (SelectedPrimary.h * Real.log 2) *
      (p * Real.log β.toReal + Real.log 2 + Real.log A - Real.log U) := by
    by_contra hneg
    rw [Nat.floor_of_nonpos (not_le.1 hneg).le] at hn
    omega
  have hfl : (n : ℝ) ≤ 2 / (SelectedPrimary.h * Real.log 2) *
      (p * Real.log β.toReal + Real.log 2 + Real.log A - Real.log U) := by
    rw [hn]
    exact Nat.floor_le hY0
  -- multiply by `h log 2 / 2`: `(h log 2 / 2) n ≤ p log β + log 2 + log A - log U`
  have hmul := mul_le_mul_of_nonneg_left hfl (div_pos hc two_pos).le
  have e : SelectedPrimary.h * Real.log 2 / 2 * (2 / (SelectedPrimary.h * Real.log 2) *
      (p * Real.log β.toReal + Real.log 2 + Real.log A - Real.log U)) =
      p * Real.log β.toReal + Real.log 2 + Real.log A - Real.log U := by
    field_simp
  rw [e] at hmul
  -- exponentiate: this is the test `β^(-p) / 2 · U ≤ A ε_n^(1/2)` of `exists_le_lastReach`
  have hexp : bpow β (-p) / 2 * U ≤
      A * ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) := by
    rw [epsilon_rpow_half]
    calc
      bpow β (-p) / 2 * U = Real.exp (Real.log (bpow β (-p) / 2 * U)) :=
        (Real.exp_log hq).symm
      _ ≤ Real.exp (Real.log A + -(SelectedPrimary.h * Real.log 2 / 2) * n) :=
        Real.exp_le_exp.2 (by linarith)
      _ = A * Real.exp (-(SelectedPrimary.h * Real.log 2 / 2) * n) := by
        rw [Real.exp_add, Real.exp_log hA]
  exact (h β p n ((le_max_left _ _).trans hN) hexp).2

/-- **The last band that reaches the threshold, from below, for all large precisions.** For the
selected construction with every budget `B` and every threshold `N0` there are `A > 0` and
`U > 0` such that for every radix `β`, for all natural numbers `p` from some `p₀` on,
`(2 / (h log 2)) (p log β + log 2 + log A - log U) - 1 ≤ lastReach B w β p`, with `w` the
stage-zero seed oscillation and `h` the exponent of the construction (`ε_n = 2^(-h n)`). The
constants `A` and `U` are existential (`A = floorConstant B N0 M / 2`, `U = swirlBound B N0`) and
do not depend on `β` or `p`; the number `p₀` is not computed and depends on `B`, `N0` and `β`.

Why it matters: it is the lower half of the precision law without the hypothesis on the floor:
an affine expression with slope `2 log β / (h log 2)`, minus one, is at most `k(p)` for all large
natural `p`. For the seed, the upper estimate of `WaveSize.lastReach_le` is eventually affine
with slope `4 log β / (h log 2)`. Proof idea: the floor of
`exists_floor_le_lastReach` tends to infinity with `p`, so it is at least `N₁` from some `p₀`
on, and a floor is more than its argument minus one. -/
theorem exists_eventually_le_lastReach (B N0 : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∃ U : ℝ, 0 < U ∧ ∀ β : Numerics.Radix, ∀ᶠ p : ℕ in atTop,
      2 / (SelectedPrimary.h * Real.log 2) *
            (p * Real.log β.toReal + Real.log 2 + Real.log A - Real.log U) - 1 ≤
        (lastReach B (SelectedInitialCoherence.seed B N0).oscillation β (p : ℤ) : ℝ) := by
  obtain ⟨A, hA, U, hU, N₁, h⟩ := exists_floor_le_lastReach B N0
  refine ⟨A, hA, U, hU, fun β ↦ ?_⟩
  have hc : 0 < SelectedPrimary.h * Real.log 2 :=
    mul_pos SelectedPrimary.outgoing.data.h_pos (Real.log_pos one_lt_two)
  have hs : 0 < 2 / (SelectedPrimary.h * Real.log 2) * Real.log β.toReal :=
    mul_pos (div_pos two_pos hc) (Real.log_pos (Numerics.Radix.gt_one β))
  -- the affine expression tends to infinity with `p`, because its slope is positive
  have hY : Tendsto (fun p : ℕ ↦ 2 / (SelectedPrimary.h * Real.log 2) *
      (((p : ℤ) : ℝ) * Real.log β.toReal + Real.log 2 + Real.log A - Real.log U))
      atTop atTop := by
    have h1 : Tendsto (fun p : ℕ ↦
        2 / (SelectedPrimary.h * Real.log 2) * Real.log β.toReal * (p : ℝ) +
          2 / (SelectedPrimary.h * Real.log 2) * (Real.log 2 + Real.log A - Real.log U))
        atTop atTop :=
      tendsto_atTop_add_const_right atTop _ (tendsto_natCast_atTop_atTop.const_mul_atTop hs)
    refine h1.congr (fun p ↦ ?_)
    rw [Int.cast_natCast]
    ring
  -- so its floor is at least `N₁` from some `p₀` on, and a floor exceeds its argument minus one
  have hfloor := tendsto_nat_floor_atTop.comp hY
  filter_upwards [hfloor.eventually_ge_atTop N₁] with p hp1
  have hcast : ((p : ℤ) : ℝ) = (p : ℝ) := Int.cast_natCast p
  have h1 : (⌊2 / (SelectedPrimary.h * Real.log 2) *
      (((p : ℤ) : ℝ) * Real.log β.toReal + Real.log 2 + Real.log A - Real.log U)⌋₊ : ℝ) ≤
      (lastReach B (SelectedInitialCoherence.seed B N0).oscillation β (p : ℤ) : ℝ) :=
    Nat.cast_le.2 (h β p hp1)
  have h2 := Nat.lt_floor_add_one (2 / (SelectedPrimary.h * Real.log 2) *
    (((p : ℤ) : ℝ) * Real.log β.toReal + Real.log 2 + Real.log A - Real.log U))
  rw [hcast] at h1 h2
  linarith

/-- **The last band that reaches the threshold grows at least linearly in the precision.** For
the selected construction with every budget `B` and every threshold `N0` and for every radix `β`:
for all natural numbers `p` from some `p₀` on,
`(log β / (h log 2)) p ≤ lastReach B w β p`, with `w` the stage-zero seed oscillation and `h` the
exponent of the construction (`ε_n = 2^(-h n)`). The slope depends only on the radix and the
fixed exponent `h`; the existential amplitude and swirl constants do not appear. The number `p₀`
is not computed and depends on `B`, `N0` and `β`.

Why it matters: with `WaveSize.lastReach_le`, which for the seed gives
`k(p) ≤ (4 log β / (h log 2)) p` plus a constant for large `p`, the last band that reaches the
threshold of `p` digits lies between two constant multiples of `p`. The limit of `k(p) / p` is
not determined here. Proof idea: the bound of `exists_eventually_le_lastReach` has slope
`2 log β / (h log 2)`, so it exceeds `(log β / (h log 2)) p` for large `p`. -/
@[answers precision : construction]
theorem eventually_le_lastReach (B N0 : ℕ) (β : Numerics.Radix) :
    ∀ᶠ p : ℕ in atTop, Real.log β.toReal / (SelectedPrimary.h * Real.log 2) * p ≤
      (lastReach B (SelectedInitialCoherence.seed B N0).oscillation β (p : ℤ) : ℝ) := by
  obtain ⟨A, hA, U, hU, h⟩ := exists_eventually_le_lastReach B N0
  have hc : 0 < SelectedPrimary.h * Real.log 2 :=
    mul_pos SelectedPrimary.outgoing.data.h_pos (Real.log_pos one_lt_two)
  have hs : 0 < Real.log β.toReal / (SelectedPrimary.h * Real.log 2) :=
    div_pos (Real.log_pos (Numerics.Radix.gt_one β)) hc
  have hlin : Tendsto (fun p : ℕ ↦
      Real.log β.toReal / (SelectedPrimary.h * Real.log 2) * (p : ℝ) +
        (2 / (SelectedPrimary.h * Real.log 2) * (Real.log 2 + Real.log A - Real.log U) - 1))
      atTop atTop :=
    tendsto_atTop_add_const_right atTop _ (tendsto_natCast_atTop_atTop.const_mul_atTop hs)
  filter_upwards [h β, hlin.eventually_ge_atTop 0] with p hp1 hp2
  calc
    Real.log β.toReal / (SelectedPrimary.h * Real.log 2) * (p : ℝ) ≤
        Real.log β.toReal / (SelectedPrimary.h * Real.log 2) * (p : ℝ) +
          (Real.log β.toReal / (SelectedPrimary.h * Real.log 2) * (p : ℝ) +
            (2 / (SelectedPrimary.h * Real.log 2) *
              (Real.log 2 + Real.log A - Real.log U) - 1)) := le_add_of_nonneg_right hp2
    _ = 2 / (SelectedPrimary.h * Real.log 2) *
          ((p : ℝ) * Real.log β.toReal + Real.log 2 + Real.log A - Real.log U) - 1 := by
      ring
    _ ≤ _ := hp1

/-- **The last band that reaches the threshold tends to infinity with the precision.** For the
selected construction with every budget `B` and every threshold `N0` and for every radix `β`:
`lastReach B w β p → ∞` as the natural number `p → ∞`, with `w` the stage-zero seed oscillation.

Why it matters: no fixed band bounds `k(p)`: with more digits, the stage-zero waves reach the
threshold in later and later bands. `Reaches` compares sizes; nothing is said about what a
rounding returns. Proof idea: it is a consequence of `eventually_le_lastReach`, because a linear
function of `p` with positive slope tends to infinity. -/
@[answers precision : construction]
theorem tendsto_lastReach (B N0 : ℕ) (β : Numerics.Radix) :
    Tendsto (fun p : ℕ ↦ lastReach B (SelectedInitialCoherence.seed B N0).oscillation β (p : ℤ))
      atTop atTop := by
  have hc : 0 < SelectedPrimary.h * Real.log 2 :=
    mul_pos SelectedPrimary.outgoing.data.h_pos (Real.log_pos one_lt_two)
  have hs : 0 < Real.log β.toReal / (SelectedPrimary.h * Real.log 2) :=
    div_pos (Real.log_pos (Numerics.Radix.gt_one β)) hc
  exact (tendsto_natCast_atTop_iff (R := ℝ)).1 (tendsto_atTop_mono' atTop
    (eventually_le_lastReach B N0 β) (tendsto_natCast_atTop_atTop.const_mul_atTop hs))

end NavierStokes.Precision.Lower
