/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Experiments.Orders
import NavierStokes.Precision.Absorbed
import NavierStokes.Precision.WaveSize
import Questions.NavierStokes

/-!
# What a format with `p` digits keeps of the waves

## Motivation

Question `precision` (Hou's sixth question; the thought experiment `precision`): how many digits
would a computation need to see the waves beside the vortex? If the waves are smaller than the base
flow by the factor `R(n)` at band `n`, which formats still see them, and up to which band? This
file answers with the radix `β`, the precision `p` and the rounding rule as parameters: when
`R(n) < β^(-p) / 2` the stored value is the stored base value up to one unit in the last place, and
the last band whose waves reach that threshold grows at most linearly in `p`.

## The idea

The module `WaveSize` bounds the stage-zero seed oscillation of the forced Navier–Stokes blowup by
`R(n) = K ε_n^(1/2) (max 1 S_n)^d` times the absolute azimuthal component of the base flow, at every
strip point of the chart of every band `n`. The constants `K` and `d` exist but are not computed, so
this file takes the pair `(K, d)` as a parameter (`IsWaveBound`) and proves every statement for
every such pair. The rounding statement is `absorbed_of_ratio` applied to the two chart components;
a common factor `c` multiplies both and does not change their ratio, so the statement also holds for
the components in physical units.

For the law `k(p)`: `ε_n^(1/2) = 2^(-h n / 2)` decays exponentially in `n` and `S_n^d = n^(2d)`
grows like a power, so `R(n) ≤ C 2^(-h n / 4)` with the explicit constant `C = K (2d)! (4 / (h log
2))^(2d)`. A band whose waves reach `β^(-p) / 2` times the base therefore has `2^(h n / 4) ≤ 2 β^p
C`, and the logarithm of this is a bound for `n` that is affine in `p`.

## Main results

The scope word "family" below means: every field `w` given in the band charts and every pair
`(K, d)` with `IsWaveBound B w K d`; the pair is a parameter. The rounding statements are for all
radices, all formats with at most `p` digits and all round-to-nearest rules. The bounds for
`waveRatio` marked "general lemma" are for all `h`, `K`, `d` as stated; they are about numbers.

* **definition** `waveRatio h K d n`: the envelope `R(n) = K ε_n^(1/2) (max 1 S_n)^d`, with
  `ε_n = Q_n^h = 2^(-h n)` and `S_n = n²`.
* **definition** `IsWaveBound B w K d`, for a field `w` given in the band charts in cylindrical
  components (an oscillation of a correction state): `K ≥ 0` and `|w| ≤ R(n) |base.angular|` at
  every strip point of the chart of every band `n`.
* **definition** `Reaches B w β p n`: at some strip point of the chart of band `n ≥ 1` a
  component of `w` is not zero and at least `β^(-p) / 2` times the absolute azimuthal component
  of the base flow. This is a threshold for the size of `w`; it does not say that a rounding
  differs.
* **definition** `lastReach B w β p`: the largest such band, `k(p)`, for a field with a wave bound
  (`reaches_lastReach`, `Reaches.le_lastReach`); it is `0` when there is none
  (`lastReach_eq_zero`).
* **construction** `exists_isWaveBound`: the stage-zero seed oscillation of the selected
  construction, with every budget `B` and threshold `N0`, has a wave bound `(K, d)`.
* **family** `IsWaveBound.absorbed_swirl`: in every format with at most `p ≥ 0` digits, if
  `R(n) < β^(-p) / 2`, then for every strip point, every angle and every common factor `c`,
  `Absorbed` holds for `c base.angular` and `c w₁`: the rounded sum lies between the downward and
  upward roundings of `c base.angular`, within one unit in the last place of every stored value
  of it, and equals it when it is a number of the format.
* **family** `IsWaveBound.lt_half_ulp`: under the same bound, where the base component is not
  zero and `c ≠ 0`, every component of `c w` is below half a unit in the last place of
  `c base.angular`.
* **family** `IsWaveBound.absorbed_swirl_binary`: the statement of `IsWaveBound.absorbed_swirl` in
  the grid of every binary interchange descriptor `fmt` of FloatLib, under
  `R(n) < 2^(-(fmt.fracWidth + 2))`.
* **one example** `IsWaveBound.absorbed_swirl_bf16`, `_fp16`, `_fp32`, `_fp64`, `_fp128`,
  `IsWaveBound.absorbed_swirl_decimal64`: the named formats.
* **family** `IsWaveBound.absorbed_swirl_binary_of_le`: every binary descriptor with at most `P`
  digits, under the one condition `R(n) < 2^(-(P + 1))`.
* **general lemma** `waveRatio_eq_order`: for `n ≥ 1`, `R(n) = K · order (1/2) d h n`, the monomial
  of `NavierStokes.Experiments.Orders`.
* **family** `waveRatio_le_bound`: so for `K ≥ 0`, at every band with
  `BasePhaseGeometry.LargeBand`, `R(n) ≤ K (n⁴ - 1)⁻¹ n^(2d)` (`Orders.order_le`).
* **construction** `waveRatio_le_firstBand`: for `K ≥ 0` and `d ≤ 2`, at every band from the band
  threshold of the selected construction on, `R(n) ≤ K 2^(-(926.9 - 463.46 d))`. The existence
  theorem does not give `d ≤ 2`, and at `d = 2` the exponent is positive.
* **general lemma** `waveRatio_lt_of_exp`: an explicit sufficient test: for `h > 0`, `K ≥ 0` and
  `n ≥ 1`, `2 β^p K (2d)! (4 / (h log 2))^(2d) < 2^(h n / 4)` gives `R(n) < β^(-p) / 2`.
* **general lemma** `eventually_exp_test`, `eventually_waveRatio_lt`: for `h > 0` and `K ≥ 0`,
  `R(n) < β^(-p) / 2` for all bands from some band on.
* **family** `IsWaveBound.exists_band_absorbed_swirl` (eventual `Absorbed` bounds at each fixed
  precision): for every radix and every `p ≥ 0` there is a band `n₀` such that in every format
  with at most `p` digits, for every round-to-nearest rule, `Absorbed` holds for `c base.angular`
  and `c w₁` at every strip point of every band `n ≥ n₀`.
* **family** `Reaches.le_waveRatio`, `Reaches.exp_le`, `Reaches.le_log`: a band `n` with `Reaches`
  has `β^(-p) / 2 ≤ R(n)`, hence `2^(h n / 4) ≤ 2 β^p K (2d)! (4 / (h log 2))^(2d)`, and `n` is
  at most `(4 / (h log 2))` times the logarithm of the right side.
* **family** `reaches_lastReach`, `Reaches.le_lastReach`: if some band reaches the threshold, the
  band `lastReach` reaches it, and every band that reaches it is at most `lastReach`.
* **family** `lastReach_le`:
  `k(p) ≤ max 0 ((4 / (h log 2)) log (2 β^p K (2d)! (4 / (h log 2))^(2d)))`: for fixed `K > 0`
  an affine function of `p` with slope `4 log β / (h log 2)`, clipped at zero.

## Relations

* Uses `abs_seed_oscillation_le_base` (module `WaveSize`; `exists_isWaveBound` is that theorem) and
  `absorbed_of_ratio` with its named instances (module `Absorbed`).

* `waveRatio_eq_order` identifies `R(n)` with `K` times the monomial `Orders.order (1/2) d` of
  `NavierStokes.Experiments.Orders`. `waveRatio_le_bound` and `waveRatio_le_firstBand` then follow
  from `Orders.order_le`, `Orders.bound_anti`, `Orders.selected_band_ge` and
  `Orders.bound_firstBand_le`.

* `waveRatio_lt_of_exp` is a quantitative form, for the order `1/2`, natural powers and `K ≥ 0`,
  of `Orders.eventually_lost`, whose band is not
  computed: `NavierStokes.Precision.Relations.order_lost_of_exp` proves the conclusion of that
  theorem at every band that passes the explicit test.

* The two examples in the module `Sharp` (which imports this file) recover `waveRatio_lt_of_exp`
  and `lastReach_le` from `Sharp.waveRatio_lt_of_rate` and `Sharp.lastReach_le_rate` at `η = 1/2`.
  `Sharp.tendsto_lastReach_div` does not use the case `η = 1/2` alone: it uses the upper bound
  `Sharp.lastReach_le_affine` for every `0 < η < 1`, together with
  `Lower.exists_eventually_le_lastReach`.

* `lastReach_le` is the analogue, for the waves of the construction, of
  `NavierStokes.PrecisionLaw.lastVisible_le` (a Gaussian model perturbation next to the number one).
  The two notions are different and neither statement implies the other.

* Used by the module `Stored` (the physical fields at a space-time point). The predicate
  `IsWaveBound` is stated for an arbitrary chart field so that the oscillation of a later stage can
  be given a wave bound in the same form.

## What stays open

`K` and `d` are not computed, so no number of digits follows: the theorems state what `K` and `d`
must satisfy. This file proves the upper half of the law for `k(p)`. That some band has `Reaches`,
and a lower bound for `k(p)` that is linear in `p`, are proved for the stage-zero seed oscillation
in the module `Lower` (`Lower.exists_le_lastReach`, `Lower.eventually_le_lastReach`). `Reaches`
does not say that the
stored values differ, and `Absorbed` does not say that they are equal. The statements are about
the real fields of the construction and one rounding of one real number, in the normalized
variables of a band chart or a multiple of them. They are not statements about a simulation, a
discretization or the propagation of rounding errors. In this file only the stage-zero seed
oscillation is shown to have a wave bound (every stage: `StageSize.exists_isWaveBound_stage`).

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 6.1: the scales (6.1); Proposition 7.5: the primary waves.
-/

open NavierStokes.LocalSignedRequest (Point)

noncomputable section

namespace NavierStokes.Precision.WaveSize

open FloatLib FloatLib.Floats.Formats FloatLib.Floats.Formats.Flocq
open CorrectionInitialization SelectedPrimaryBounds

variable {B N0 : ℕ}

/-! ### The envelope and the wave bound -/

/-- The envelope `R(n) = K ε_n^(1/2) (max 1 S_n)^d` for the ratio of a wave field of band `n` to
the base flow, with `ε_n = Q_n^h` and `S_n = n²`. `IsWaveBound` relates it to a field. -/
def waveRatio (h K : ℝ) (d n : ℕ) : ℝ :=
  K * ChartScales.epsilon h n ^ (1 / 2 : ℝ) * BaseContextAssembly.slowScale n ^ d

/-- The envelope is nonnegative for `K ≥ 0`. -/
theorem waveRatio_nonneg {h K : ℝ} (hK : 0 ≤ K) (d n : ℕ) : 0 ≤ waveRatio h K d n :=
  mul_nonneg (mul_nonneg hK (Real.rpow_nonneg (ChartScales.epsilon_pos h n).le _))
    (pow_nonneg (zero_le_one.trans (BaseContextAssembly.one_le_slowScale n)) _)

/-- `IsWaveBound B w K d`, for a field `w` given in the band charts in cylindrical components
(an oscillation of a correction state): `K ≥ 0`, and for every band `n`, every strip point `x` of
the chart of band `n`, every angle and every component, `|w|` is at most `waveRatio h K d n` times
the absolute azimuthal component of the base flow at `x`.

Why a predicate: the constants `K` and `d` of the construction are not computed, so every
later theorem is stated for every pair with this property, and the pair is called a parameter. -/
def IsWaveBound (B : ℕ) (w : CorrectionState.Oscillation Point) (K : ℝ) (d : ℕ) : Prop :=
  0 ≤ K ∧ ∀ (n : ℕ) (x : Point), x ∈ strip.domain → ∀ (θ : ℝ) (i : Fin 3),
    |w n (x, θ) i| ≤ waveRatio SelectedPrimary.h K d n *
      |(SelectedPrimary.commonContext B).base.angular n x|

/-- **A wave bound exists for the stage-zero seed oscillation.** For every budget `B` and every
threshold `N0` there are `K` and `d` with
`IsWaveBound B (SelectedInitialCoherence.seed B N0).oscillation K d`.

Why it matters: it gives the predicate `IsWaveBound` an instance, so the theorems of this file
for every field with a wave bound apply to the stage-zero waves. Proof idea: this is
`abs_seed_oscillation_le_base` in the form of the predicate. -/
@[answers precision : construction]
theorem exists_isWaveBound (B N0 : ℕ) :
    ∃ (K : ℝ) (d : ℕ), IsWaveBound B (SelectedInitialCoherence.seed B N0).oscillation K d := by
  obtain ⟨K, hK, d, h⟩ := abs_seed_oscillation_le_base B N0
  exact ⟨K, d, hK, h⟩

/-! ### The stored swirl -/

section Stored

variable {w : CorrectionState.Oscillation Point} {K : ℝ} {d : ℕ} {β : Numerics.Radix}
  {fexp : ℤ → ℤ} [ValidExp fexp] {p : ℤ}

/-- The hypothesis of `absorbed_of_ratio` for the two scaled chart components. -/
private theorem IsWaveBound.abs_mul_le (hW : IsWaveBound B w K d) (n : ℕ) {x : Point}
    (hx : x ∈ strip.domain) (θ c : ℝ) (i : Fin 3) :
    |c * w n (x, θ) i| ≤ waveRatio SelectedPrimary.h K d n *
      |c * (SelectedPrimary.commonContext B).base.angular n x| := by
  rw [abs_mul, abs_mul]
  calc
    _ ≤ |c| * (waveRatio SelectedPrimary.h K d n *
        |(SelectedPrimary.commonContext B).base.angular n x|) :=
      mul_le_mul_of_nonneg_left (hW.2 n x hx θ i) (abs_nonneg c)
    _ = _ := by ring

/-- **The stored swirl with waves, against the stored swirl of the base flow.** Let `(K, d)` be a
wave bound for the field `w`, `n` a band and `x` a strip point of the chart of band `n`. In every
format with at most `p ≥ 0` digits, for every radix and every round-to-nearest rule: if
`waveRatio h K d n < β^(-p) / 2`, then for every angle `θ` and every factor `c`, `Absorbed` holds
for `c base.angular n x` and `c w n (x, θ) 1`: the rounded sum lies between the downward and upward
roundings of `c base.angular n x`, within one unit in the last place of every stored value of it,
and equals it when it is a number of the format.

Why it matters: this is the rounding consequence of the size of the waves, for all formats at once.
Proof idea: `absorbed_of_ratio` with `R = waveRatio h K d n`; the common factor `c` multiplies both
sides of the wave bound. -/
@[answers precision : family]
theorem IsWaveBound.absorbed_swirl (hW : IsWaveBound B w K d) (hp : 0 ≤ p)
    (hfexp : ∀ e, e - p ≤ fexp e) (rnd : ℝ → ℤ) [ValidRndToNearest rnd] (n : ℕ)
    (hR : waveRatio SelectedPrimary.h K d n < bpow β (-p) / 2)
    {x : Point} (hx : x ∈ strip.domain) (θ c : ℝ) :
    Absorbed β fexp rnd (c * (SelectedPrimary.commonContext B).base.angular n x)
      (c * w n (x, θ) 1) :=
  absorbed_of_ratio hp hfexp rnd hR (hW.abs_mul_le n hx θ c 1)

/-- **Every component of the waves is below half a unit in the last place of the swirl.** Let
`(K, d)` be a wave bound for the field `w`. In every format with at most `p` digits, if
`waveRatio h K d n < β^(-p) / 2`, then at every strip point `x` where the azimuthal component of
the base flow is not zero, for every factor `c ≠ 0` and every component `i`:
`|c w n (x, θ) i|` is less than half a unit in the last place of `c base.angular n x`.

Why it matters: it covers all three components of the waves, not only the azimuthal one, in the
unit of the format at the swirl. Proof idea: `abs_lt_half_ulp` with the strict form
`rel_lt_of_le` of the wave bound; the common factor `c` multiplies both sides. -/
theorem IsWaveBound.lt_half_ulp (hW : IsWaveBound B w K d) (hfexp : ∀ e, e - p ≤ fexp e)
    (n : ℕ) (hR : waveRatio SelectedPrimary.h K d n < bpow β (-p) / 2)
    {x : Point} (hx : x ∈ strip.domain) (θ : ℝ) {c : ℝ} (hc0 : c ≠ 0)
    (hb : (SelectedPrimary.commonContext B).base.angular n x ≠ 0) (i : Fin 3) :
    |c * w n (x, θ) i| <
      ulp β fexp (c * (SelectedPrimary.commonContext B).base.angular n x) / 2 :=
  abs_lt_half_ulp hfexp (rel_lt_of_le hR (mul_ne_zero hc0 hb) (hW.abs_mul_le n hx θ c i))

end Stored

/-! ### The named formats -/

section Formats

open FloatLib.Floats.Formats.BinaryInterchange

variable {w : CorrectionState.Oscillation Point} {K : ℝ} {d : ℕ}

/-- **Every binary interchange format.** `IsWaveBound.absorbed_swirl` for the grid of a format
descriptor `fmt` of FloatLib: the condition is `waveRatio h K d n < 2^(-(fmt.fracWidth + 2))`.
In full: let `(K, d)` be a wave bound for the field `w`, `n` a band with that condition and `x` a
strip point of the chart of band `n`. Then for every round-to-nearest rule, every angle `θ` and
every factor `c`, `Absorbed` holds in the grid of `fmt` for `c base.angular n x` and
`c w n (x, θ) 1`.

Why it matters: the descriptor is a parameter, so one statement covers bfloat16, binary16,
binary32, binary64 and binary128, with the thresholds `2⁻⁹`, `2⁻¹²`, `2⁻²⁵`, `2⁻⁵⁴`, `2⁻¹¹⁴`.
Proof idea: `absorbed_binary` for the two scaled chart components. -/
@[answers precision : family]
theorem IsWaveBound.absorbed_swirl_binary (hW : IsWaveBound B w K d) (fmt : FloatFormat)
    (rnd : ℝ → ℤ) [ValidRndToNearest rnd] (n : ℕ)
    (hR : waveRatio SelectedPrimary.h K d n < (2 : ℝ) ^ (-((fmt.fracWidth : ℤ) + 2)))
    {x : Point} (hx : x ∈ strip.domain) (θ c : ℝ) :
    Absorbed Numerics.binaryRadix (Model.fexpOf fmt) rnd
      (c * (SelectedPrimary.commonContext B).base.angular n x) (c * w n (x, θ) 1) :=
  absorbed_binary fmt rnd hR (hW.abs_mul_le n hx θ c 1)

/-- **Every binary interchange format with at most `P` digits.** For every format descriptor
`fmt` whose precision `fmt.fracWidth + 1` is at most `P`: `IsWaveBound.absorbed_swirl` under the
one condition `waveRatio h K d n < 2^(-(P + 1))`.

Why it matters: one test of the envelope covers every binary format up to the precision `P`.
Proof idea: `absorbed_binary_of_le` for the two scaled chart components. -/
theorem IsWaveBound.absorbed_swirl_binary_of_le (hW : IsWaveBound B w K d) (fmt : FloatFormat)
    {P : ℤ} (hP : (fmt.fracWidth : ℤ) + 1 ≤ P) (rnd : ℝ → ℤ) [ValidRndToNearest rnd] (n : ℕ)
    (hR : waveRatio SelectedPrimary.h K d n < (2 : ℝ) ^ (-(P + 1)))
    {x : Point} (hx : x ∈ strip.domain) (θ c : ℝ) :
    Absorbed Numerics.binaryRadix (Model.fexpOf fmt) rnd
      (c * (SelectedPrimary.commonContext B).base.angular n x) (c * w n (x, θ) 1) :=
  absorbed_binary_of_le fmt hP rnd hR (hW.abs_mul_le n hx θ c 1)

/-- bfloat16: the condition is `waveRatio h K d n < 2⁻⁹`. -/
theorem IsWaveBound.absorbed_swirl_bf16 (hW : IsWaveBound B w K d) (rnd : ℝ → ℤ)
    [ValidRndToNearest rnd] (n : ℕ)
    (hR : waveRatio SelectedPrimary.h K d n < (2 : ℝ) ^ (-9 : ℤ))
    {x : Point} (hx : x ∈ strip.domain) (θ c : ℝ) :
    Absorbed Numerics.binaryRadix (Model.fexpOf FloatFormat.bfloat16) rnd
      (c * (SelectedPrimary.commonContext B).base.angular n x) (c * w n (x, θ) 1) :=
  hW.absorbed_swirl_binary FloatFormat.bfloat16 rnd n hR hx θ c

/-- binary16: the condition is `waveRatio h K d n < 2⁻¹²`. -/
theorem IsWaveBound.absorbed_swirl_fp16 (hW : IsWaveBound B w K d) (rnd : ℝ → ℤ)
    [ValidRndToNearest rnd] (n : ℕ)
    (hR : waveRatio SelectedPrimary.h K d n < (2 : ℝ) ^ (-12 : ℤ))
    {x : Point} (hx : x ∈ strip.domain) (θ c : ℝ) :
    Absorbed Numerics.binaryRadix (Model.fexpOf FloatFormat.binary16) rnd
      (c * (SelectedPrimary.commonContext B).base.angular n x) (c * w n (x, θ) 1) :=
  hW.absorbed_swirl_binary FloatFormat.binary16 rnd n hR hx θ c

/-- binary32: the condition is `waveRatio h K d n < 2⁻²⁵`. -/
theorem IsWaveBound.absorbed_swirl_fp32 (hW : IsWaveBound B w K d) (rnd : ℝ → ℤ)
    [ValidRndToNearest rnd] (n : ℕ)
    (hR : waveRatio SelectedPrimary.h K d n < (2 : ℝ) ^ (-25 : ℤ))
    {x : Point} (hx : x ∈ strip.domain) (θ c : ℝ) :
    Absorbed Numerics.binaryRadix (Model.fexpOf FloatFormat.binary32) rnd
      (c * (SelectedPrimary.commonContext B).base.angular n x) (c * w n (x, θ) 1) :=
  hW.absorbed_swirl_binary FloatFormat.binary32 rnd n hR hx θ c

/-- binary64: the condition is `waveRatio h K d n < 2⁻⁵⁴`. -/
theorem IsWaveBound.absorbed_swirl_fp64 (hW : IsWaveBound B w K d) (rnd : ℝ → ℤ)
    [ValidRndToNearest rnd] (n : ℕ)
    (hR : waveRatio SelectedPrimary.h K d n < (2 : ℝ) ^ (-54 : ℤ))
    {x : Point} (hx : x ∈ strip.domain) (θ c : ℝ) :
    Absorbed Numerics.binaryRadix (Model.fexpOf FloatFormat.binary64) rnd
      (c * (SelectedPrimary.commonContext B).base.angular n x) (c * w n (x, θ) 1) :=
  hW.absorbed_swirl_binary FloatFormat.binary64 rnd n hR hx θ c

/-- binary128: the condition is `waveRatio h K d n < 2⁻¹¹⁴`. -/
theorem IsWaveBound.absorbed_swirl_fp128 (hW : IsWaveBound B w K d) (rnd : ℝ → ℤ)
    [ValidRndToNearest rnd] (n : ℕ)
    (hR : waveRatio SelectedPrimary.h K d n < (2 : ℝ) ^ (-114 : ℤ))
    {x : Point} (hx : x ∈ strip.domain) (θ c : ℝ) :
    Absorbed Numerics.binaryRadix (Model.fexpOf FloatFormat.binary128) rnd
      (c * (SelectedPrimary.commonContext B).base.angular n x) (c * w n (x, θ) 1) :=
  hW.absorbed_swirl_binary FloatFormat.binary128 rnd n hR hx θ c

/-- decimal64: `IsWaveBound.absorbed_swirl` in the grid of decimal64, under the condition
`waveRatio h K d n < 10⁻¹⁶ / 2`. It shows the statement in radix ten. Proof idea:
`absorbed_decimal64` for the two scaled chart components. -/
theorem IsWaveBound.absorbed_swirl_decimal64 (hW : IsWaveBound B w K d) (rnd : ℝ → ℤ)
    [ValidRndToNearest rnd] (n : ℕ)
    (hR : waveRatio SelectedPrimary.h K d n < (10 : ℝ) ^ (-16 : ℤ) / 2)
    {x : Point} (hx : x ∈ strip.domain) (θ c : ℝ) :
    Absorbed Numerics.decimalRadix
      (DecimalInterchange.Transcendentals.fexpOf DecimalInterchange.Format.decimal64) rnd
      (c * (SelectedPrimary.commonContext B).base.angular n x) (c * w n (x, θ) 1) :=
  absorbed_decimal64 rnd hR (hW.abs_mul_le n hx θ c 1)

end Formats

/-! ### The budget for the constants -/

section Budget

open BasePhaseGeometry Experiments

/-- For `n ≥ 1` the slow scale of the strip is `S_n = n²`. -/
theorem slowScale_eq {n : ℕ} (hn : 1 ≤ n) :
    BaseContextAssembly.slowScale n = (n : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact max_eq_right (by change (1 : ℝ) ≤ (n : ℝ) ^ 2; nlinarith)

/-- For `n ≥ 1` the envelope is `K` times the monomial `ε^(1/2) S^d` of
`NavierStokes.Experiments.Orders`.

Why it matters: the bounds of that module for the monomial then apply to the envelope. Proof
idea: for `n ≥ 1` the slow scale `max 1 S_n` of the strip is `S_n = n²`. -/
theorem waveRatio_eq_order (h K : ℝ) (d : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    waveRatio h K d n = K * Orders.order (1 / 2) d h n := by
  unfold waveRatio Orders.order
  rw [slowScale_eq hn, Real.rpow_natCast, mul_assoc]
  rfl

/-- **The envelope at a pulse band.** For `K ≥ 0` and a band `n` with `LargeBand h M u n`,
`waveRatio h K d n ≤ K (n⁴ - 1)⁻¹ n^(2d)`, in the form `K · Orders.bound (1/2) d n`. This is
`Orders.order_le`, which uses `√ε (n⁴ - 1) ≤ 1` only.

Why it matters: at a pulse band the envelope is bounded by `K` times a function of the band index
alone, with no reference to the exponent `h`. Proof idea: `waveRatio_eq_order` and
`Orders.order_le`. -/
@[answers precision : family]
theorem waveRatio_le_bound {h K M u : ℝ} {n : ℕ} (hK : 0 ≤ K) (hn : LargeBand h M u n)
    (d : ℕ) : waveRatio h K d n ≤ K * Orders.bound (1 / 2) d n := by
  rw [waveRatio_eq_order h K d (by have := hn.four_le; omega)]
  exact mul_le_mul_of_nonneg_left (Orders.order_le hn (by norm_num) d) hK

/-- **The budget at every pulse band, in binary digits.** For `K ≥ 0` and `d ≤ 2`, at every band
`n` from the band threshold of the selected construction on,
`waveRatio h K d n ≤ K 2^(-(926.9 - 463.46 d))`: the bound of `waveRatio_le_bound` decreases with
the band, and these bands are at least `5708 · 10⁶⁶`. For `d = 2` the exponent is positive and
the statement is no bound of smallness.

Why it matters: it is the budget, in binary digits, that a wave bound `(K, d)` with `d ≤ 2` would
give at the pulse bands. No wave bound with `d ≤ 2` is proved for the seed oscillation, so the
budget is conditional. Proof idea: `waveRatio_le_bound`, the monotonicity `Orders.bound_anti` and
the value `Orders.bound_firstBand_le` at the band `5708 · 10⁶⁶`. -/
@[answers precision : construction]
theorem waveRatio_le_firstBand {K : ℝ} (hK : 0 ≤ K) {d : ℕ} (hd : d ≤ 2) {n : ℕ}
    (hn : (SelectedPrimary.choice B N0).prepared.N ≤ n) :
    waveRatio SelectedPrimary.h K d n ≤ K * (2 : ℝ) ^ (-Orders.bits (1 / 2) d) := by
  have hge : Orders.firstBand ≤ n := Orders.selected_band_ge B N0 hn
  have hd' : (d : ℝ) ≤ 4 * (1 / 2) := by
    have h2 : (d : ℝ) ≤ 2 := by exact_mod_cast hd
    linarith
  have h1 : (1 : ℝ) < (Orders.firstBand : ℝ) := by
    norm_num [Orders.firstBand]
  refine (waveRatio_le_bound hK ((SelectedPrimary.choice B N0).prepared.large n hn) d).trans
    (mul_le_mul_of_nonneg_left ?_ hK)
  exact (Orders.bound_anti (Nat.cast_nonneg d) hd' h1 (by exact_mod_cast hge)).trans
    (Orders.bound_firstBand_le (by norm_num) (Nat.cast_nonneg d))

/-! ### The precision law for the waves -/

variable {β : Numerics.Radix}

/-- `ε_n^(1/2) = exp (-(h log 2 / 2) n)`, from `Orders.epsilon_rpow_eq`. -/
theorem epsilon_rpow_half (h : ℝ) (n : ℕ) :
    ChartScales.epsilon h n ^ (1 / 2 : ℝ) = Real.exp (-(h * Real.log 2 / 2) * n) := by
  rw [Orders.epsilon_rpow_eq, Real.rpow_def_of_pos (by norm_num)]
  ring_nf

/-- **An explicit sufficient test.** For `K ≥ 0`, `h > 0` and `n ≥ 1`: if
`2 β^p K (2d)! (4 / (h log 2))^(2d) < exp ((h log 2 / 4) n) = 2^(h n / 4)`, then
`waveRatio h K d n < β^(-p) / 2`.

Why it matters: it gives a test, explicit in `K`, `d`, `h`, `β` and `p`, for the bands at which the
ratio test of the absorption theorems holds; the test is sufficient, not sharp. Proof idea:
`n^(2d) ≤ (2d)! c^(-2d) e^(c n)` with `c = h log 2 / 4`, and `ε_n^(1/2) = e^(-2 c n)`. -/
@[answers precision : lemma]
theorem waveRatio_lt_of_exp {h K : ℝ} (hK : 0 ≤ K) (hh : 0 < h) (d : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (p : ℤ)
    (hbig : 2 * bpow β p * K * ((2 * d).factorial : ℝ) * (4 / (h * Real.log 2)) ^ (2 * d) <
      Real.exp (h * Real.log 2 / 4 * n)) :
    waveRatio h K d n < bpow β (-p) / 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c : ℝ := h * Real.log 2 / 4 with hc
  have hc0 : 0 < c := by positivity
  have hB := bpow.pos β p
  have hfac : (0 : ℝ) < ((2 * d).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  -- `n^(2d) ≤ (2d)! (1/c)^(2d) exp (c n)`
  have hpow : (n : ℝ) ^ (2 * d) ≤
      ((2 * d).factorial : ℝ) * (1 / c) ^ (2 * d) * Real.exp (c * n) := by
    have h1 := Real.pow_div_factorial_le_exp (x := c * n) (by positivity) (2 * d)
    rw [div_le_iff₀ hfac, mul_pow] at h1
    have h2 : (n : ℝ) ^ (2 * d) = (1 / c) ^ (2 * d) * (c ^ (2 * d) * (n : ℝ) ^ (2 * d)) := by
      rw [← mul_assoc, ← mul_pow, one_div_mul_cancel hc0.ne', one_pow, one_mul]
    rw [h2]
    calc
      (1 / c) ^ (2 * d) * (c ^ (2 * d) * (n : ℝ) ^ (2 * d)) ≤
          (1 / c) ^ (2 * d) * (Real.exp (c * n) * ((2 * d).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have hS : BaseContextAssembly.slowScale n ^ d = (n : ℝ) ^ (2 * d) := by
    rw [slowScale_eq hn, ← pow_mul]
  have he : ChartScales.epsilon h n ^ (1 / 2 : ℝ) = Real.exp (-(2 * c) * n) := by
    rw [epsilon_rpow_half, hc]
    ring_nf
  have hexp : Real.exp (-(2 * c) * n) * Real.exp (c * n) = Real.exp (-(c * n)) := by
    rw [← Real.exp_add]
    ring_nf
  have h1c : (1 / c) = 4 / (h * Real.log 2) := by
    rw [hc]
    field_simp
  -- the envelope is at most `K (2d)! (1/c)^(2d) exp (-c n)`
  have hle : waveRatio h K d n ≤
      K * ((2 * d).factorial : ℝ) * (1 / c) ^ (2 * d) * Real.exp (-(c * n)) := by
    unfold waveRatio
    rw [hS, he]
    calc
      K * Real.exp (-(2 * c) * n) * (n : ℝ) ^ (2 * d) ≤
          K * Real.exp (-(2 * c) * n) *
            (((2 * d).factorial : ℝ) * (1 / c) ^ (2 * d) * Real.exp (c * n)) :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg hK (Real.exp_pos _).le)
      _ = K * ((2 * d).factorial : ℝ) * (1 / c) ^ (2 * d) *
            (Real.exp (-(2 * c) * n) * Real.exp (c * n)) := by ring
      _ = _ := by rw [hexp]
  refine hle.trans_lt ?_
  rw [Real.exp_neg, bpow.neg_exp, h1c]
  have hE := Real.exp_pos (c * n)
  rw [← div_eq_mul_inv, div_lt_div_iff₀ hE (by norm_num), ← div_eq_inv_mul, lt_div_iff₀ hB] at *
  linarith

/-- **Every large band passes the explicit test.** For `h > 0` and every real `X`, the inequality
`X < exp ((h log 2 / 4) n) = 2^(h n / 4)` holds for all bands `n` from some band on.

Why it matters: the test of `waveRatio_lt_of_exp` is of this form, so it holds in all late bands.
Proof idea: the exponential of a positive multiple of `n` tends to infinity. -/
theorem eventually_exp_test {h : ℝ} (hh : 0 < h) (X : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, X < Real.exp (h * Real.log 2 / 4 * n) := by
  have hc : 0 < h * Real.log 2 / 4 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  exact (Real.tendsto_exp_atTop.comp
    (Filter.Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop)).eventually_gt_atTop X

/-- **From some band on the ratio is below every threshold.** For `K ≥ 0`, `h > 0`, every `d`,
every radix `β` and every integer `p`: `waveRatio h K d n < β^(-p) / 2` for all bands `n` from
some band on. The band is not computed here; `waveRatio_lt_of_exp` is an explicit sufficient
test.

Why it matters: the ratio test of the absorption theorems holds in all late bands, whatever the
constants `K` and `d` are. Proof idea: `waveRatio_lt_of_exp` with `eventually_exp_test`. -/
@[answers precision : lemma]
theorem eventually_waveRatio_lt {h K : ℝ} (hK : 0 ≤ K) (hh : 0 < h) (d : ℕ)
    (β : Numerics.Radix) (p : ℤ) :
    ∀ᶠ n : ℕ in Filter.atTop, waveRatio h K d n < bpow β (-p) / 2 := by
  filter_upwards [eventually_exp_test hh
    (2 * bpow β p * K * ((2 * d).factorial : ℝ) * (4 / (h * Real.log 2)) ^ (2 * d)),
    Filter.eventually_ge_atTop 1] with n hn h1
  exact waveRatio_lt_of_exp hK hh d h1 p hn

variable (B) in
/-- The field `w` reaches the threshold of precision `p` in band `n`: `n ≥ 1`, and at some strip
point of the chart of band `n`, at some angle, a component of `w` is not zero and at least
`β^(-p) / 2` times the absolute azimuthal component of the base flow. This compares sizes; it
does not say that a rounded value changes. -/
def Reaches (w : CorrectionState.Oscillation Point) (β : Numerics.Radix) (p : ℤ) (n : ℕ) :
    Prop :=
  1 ≤ n ∧ ∃ (x : Point) (θ : ℝ) (i : Fin 3), x ∈ strip.domain ∧ w n (x, θ) i ≠ 0 ∧
    bpow β (-p) / 2 * |(SelectedPrimary.commonContext B).base.angular n x| ≤ |w n (x, θ) i|

variable (B) in
/-- The last band `k(p)` in which the field `w` reaches the threshold of precision `p`. It is `0`
when there is no such band, and when such bands are unbounded (which a wave bound excludes,
`bddAbove_reaches`). -/
def lastReach (w : CorrectionState.Oscillation Point) (β : Numerics.Radix) (p : ℤ) : ℕ :=
  sSup {n | Reaches B w β p n}

variable {w : CorrectionState.Oscillation Point} {K : ℝ} {d : ℕ} {p : ℤ} {n : ℕ}

/-- A band in which `w` reaches the threshold has `β^(-p) / 2 ≤ waveRatio h K d n`, for every wave
bound `(K, d)` of `w`.

Why it matters: a band that reaches the threshold fails the ratio test of the absorption
theorems. Proof idea: at the point of `Reaches` the field is not zero, so the base swirl is not
zero there, and the two inequalities for `|w|` can be divided by it. -/
theorem Reaches.le_waveRatio (hr : Reaches B w β p n) (hW : IsWaveBound B w K d) :
    bpow β (-p) / 2 ≤ waveRatio SelectedPrimary.h K d n := by
  obtain ⟨-, x, θ, i, hx, hne, hres⟩ := hr
  have hle := hW.2 n x hx θ i
  have hb : 0 < |(SelectedPrimary.commonContext B).base.angular n x| := by
    by_contra hcon
    have h0 : |(SelectedPrimary.commonContext B).base.angular n x| = 0 :=
      le_antisymm (not_lt.1 hcon) (abs_nonneg _)
    rw [h0, mul_zero] at hle
    exact hne (abs_eq_zero.1 (le_antisymm hle (abs_nonneg _)))
  exact le_of_mul_le_mul_right (hres.trans hle) hb

/-- **A band that reaches the threshold is not deep.** For every wave bound `(K, d)` of `w`, a
band `n` in which `w` reaches the threshold of precision `p` satisfies
`exp ((h log 2 / 4) n) ≤ 2 β^p K (2d)! (4 / (h log 2))^(2d)`.

Why it matters: the right side grows like `β^p`, so the band grows at most linearly in `p`. Proof
idea: otherwise `waveRatio_lt_of_exp` gives `waveRatio h K d n < β^(-p) / 2`, against
`Reaches.le_waveRatio`. -/
theorem Reaches.exp_le (hr : Reaches B w β p n) (hW : IsWaveBound B w K d) :
    Real.exp (SelectedPrimary.h * Real.log 2 / 4 * n) ≤
      2 * bpow β p * K * ((2 * d).factorial : ℝ) *
        (4 / (SelectedPrimary.h * Real.log 2)) ^ (2 * d) := by
  by_contra hcon
  exact absurd (waveRatio_lt_of_exp hW.1 SelectedPrimary.outgoing.data.h_pos d hr.1 p
    (lt_of_not_ge hcon)) (not_lt.2 (hr.le_waveRatio hW))

/-- **The upper bound of the precision law for the waves.** For every wave bound `(K, d)` of `w`,
every radix and every precision `p`, a band `n` in which `w` reaches the threshold satisfies
`n ≤ (4 / (h log 2)) log (2 β^p K (2d)! (4 / (h log 2))^(2d))`.

Why it matters: it bounds every band that reaches the threshold, and so `lastReach`
(`lastReach_le`). Proof idea: the logarithm of `Reaches.exp_le`; the exponent `h` of the
construction is positive. -/
theorem Reaches.le_log (hr : Reaches B w β p n) (hW : IsWaveBound B w K d) :
    (n : ℝ) ≤ 4 / (SelectedPrimary.h * Real.log 2) *
      Real.log (2 * bpow β p * K * ((2 * d).factorial : ℝ) *
        (4 / (SelectedPrimary.h * Real.log 2)) ^ (2 * d)) := by
  have hh := SelectedPrimary.outgoing.data.h_pos
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := hr.exp_le hW
  have h2 := Real.log_le_log (Real.exp_pos _) h1
  rw [Real.log_exp] at h2
  have hc : 0 < SelectedPrimary.h * Real.log 2 := mul_pos hh hlog
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith

/-- The bands in which `w` reaches the threshold are bounded, for every wave bound of `w`. -/
theorem bddAbove_reaches (hW : IsWaveBound B w K d) (β : Numerics.Radix) (p : ℤ) :
    BddAbove {n | Reaches B w β p n} :=
  ⟨⌊4 / (SelectedPrimary.h * Real.log 2) *
      Real.log (2 * bpow β p * K * ((2 * d).factorial : ℝ) *
        (4 / (SelectedPrimary.h * Real.log 2)) ^ (2 * d))⌋₊,
    fun _ hn ↦ Nat.le_floor (Reaches.le_log hn hW)⟩

/-- Every band in which `w` reaches the threshold is at most `lastReach`, for a field with a wave
bound.

Why it matters: a band that reaches the threshold is a lower bound for `lastReach`; the module
`Lower` uses this. Proof idea: the set of these bands is bounded above (`bddAbove_reaches`), and
`lastReach` is its supremum. -/
theorem Reaches.le_lastReach (hr : Reaches B w β p n) (hW : IsWaveBound B w K d) :
    n ≤ lastReach B w β p :=
  le_csSup (bddAbove_reaches hW β p) hr

/-- If `w` reaches the threshold in some band, it reaches it in the band `lastReach`, for a field
with a wave bound: `lastReach` is the largest band that reaches the threshold.

Why it matters: with `Reaches.le_lastReach` it shows that `lastReach` is attained: it is the last
band that reaches the threshold, not only a supremum. Proof idea: a nonempty set of natural
numbers that is bounded above (`bddAbove_reaches`) contains its supremum. -/
@[answers precision : family]
theorem reaches_lastReach (hr : Reaches B w β p n) (hW : IsWaveBound B w K d) :
    Reaches B w β p (lastReach B w β p) :=
  Nat.sSup_mem ⟨n, hr⟩ (bddAbove_reaches hW β p)

/-- If `w` reaches the threshold in no band, `lastReach` is zero.

Why it matters: it fixes the meaning of the value `0`; no wave bound is needed. Proof idea: the
supremum of the empty set of natural numbers is zero. -/
theorem lastReach_eq_zero (h : ∀ n, ¬ Reaches B w β p n) : lastReach B w β p = 0 := by
  have he : {n | Reaches B w β p n} = ∅ := Set.eq_empty_iff_forall_notMem.2 h
  rw [lastReach, he, csSup_empty]
  rfl

/-- **The last band that reaches the threshold grows at most linearly in the precision.** For
every wave bound `(K, d)` of `w`, every radix and every precision `p`,
`k(p) ≤ max 0 ((4 / (h log 2)) log (2 β^p K (2d)! (4 / (h log 2))^(2d)))`.

Why it matters: this is the upper half of the precision law `k(p)`: the last band whose waves reach
the threshold grows at most linearly in the number of digits. Proof idea: a band with `Reaches`
fails the test of `waveRatio_lt_of_exp`; take logarithms. -/
@[answers precision : family]
theorem lastReach_le (hW : IsWaveBound B w K d) (β : Numerics.Radix) (p : ℤ) :
    (lastReach B w β p : ℝ) ≤ max 0 (4 / (SelectedPrimary.h * Real.log 2) *
      Real.log (2 * bpow β p * K * ((2 * d).factorial : ℝ) *
        (4 / (SelectedPrimary.h * Real.log 2)) ^ (2 * d))) := by
  refine (Nat.cast_le.2 (csSup_le' fun _ hn ↦ Nat.le_floor (Reaches.le_log hn hW))).trans ?_
  rcases le_total 0 (4 / (SelectedPrimary.h * Real.log 2) *
      Real.log (2 * bpow β p * K * ((2 * d).factorial : ℝ) *
        (4 / (SelectedPrimary.h * Real.log 2)) ^ (2 * d))) with h0 | h0
  · exact (Nat.floor_le h0).trans (le_max_right _ _)
  · rw [Nat.floor_of_nonpos h0, Nat.cast_zero]
    exact le_max_left _ _

/-- **From some band on `Absorbed` holds in every format with at most `p` digits.** Let `w` be a
chart field with a wave bound `(K, d)`. For every radix `β` and every `p ≥ 0` there is a band `n₀`
such that for every format with at most `p` digits, every round-to-nearest rule, every band
`n ≥ n₀`, every strip point `x` of the chart of band `n`, every angle `θ` and every real factor
`c`: `Absorbed` holds for `c · base.angular n x` and `c · w n (x, θ) 1`. No ratio-test hypothesis
appears;
`n₀` is not computed and depends on `K`, `d`, `β` and `p`. Formats with at most `p` digits exist
for `p ≥ 1`; for `p = 0` there is none and the statement is empty.

Why it matters: for each fixed precision bound, the rounded azimuthal value eventually lies between
the downward and upward roundings of the base value. Equality with the rounded base is not
asserted. Proof idea: `eventually_waveRatio_lt` gives
the ratio test of `IsWaveBound.absorbed_swirl` from some band on; the exponent `h` of the
construction is positive. -/
@[answers precision : family]
theorem IsWaveBound.exists_band_absorbed_swirl (hW : IsWaveBound B w K d) (β : Numerics.Radix)
    {p : ℤ} (hp : 0 ≤ p) :
    ∃ n₀ : ℕ, ∀ (fexp : ℤ → ℤ) [ValidExp fexp], (∀ e, e - p ≤ fexp e) →
      ∀ (rnd : ℝ → ℤ) [ValidRndToNearest rnd] (n : ℕ), n₀ ≤ n →
      ∀ x : Point, x ∈ strip.domain → ∀ θ c : ℝ,
        Absorbed β fexp rnd (c * (SelectedPrimary.commonContext B).base.angular n x)
          (c * w n (x, θ) 1) := by
  obtain ⟨n₀, h₀⟩ := Filter.eventually_atTop.1
    (eventually_waveRatio_lt hW.1 SelectedPrimary.outgoing.data.h_pos d β p)
  exact ⟨n₀, fun fexp _ hfexp rnd _ n hn x hx θ c ↦
    hW.absorbed_swirl hp hfexp rnd n (h₀ n hn) hx θ c⟩

end Budget

end NavierStokes.Precision.WaveSize
