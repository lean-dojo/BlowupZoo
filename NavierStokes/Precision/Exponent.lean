/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import FloatLib.Floats.Formats.BinaryInterchange.Format.Catalog
import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Grid
import NavierStokes.Experiments.Orders
import Questions.NavierStokes

/-!
# The exponent wall: two scales of the construction underflow

## Motivation

Question `precision` (Hou's sixth question) and the thought experiment `precision` ask what a
floating-point format keeps of the forced Navier–Stokes blowup. A format meets three walls: its
precision (the main result of this folder: `WaveSize.IsWaveBound`, `Law`, `Stored`), its exponent
range (this file) and the resolution of a grid (`Aliasing`, `Resolution`). This file answers one
question: does the exponent range of a format survive the scales of the construction? For two scales
it does not. The band scale `Q n = 2⁻ⁿ` at the pulse bands and the time left `1 - t` while the flow
is not at rest round to zero. It is these two scales that underflow, not a wave amplitude.

## The idea

A format with a minimal exponent `emin` and gradual underflow (Flocq's FLT, which is the grid of the
binary interchange formats of FloatLib) has a smallest positive number `β^emin`. A real number of
absolute value below `β^emin / 2` is closer to zero than to any other number of the format, so every
round-to-nearest rule sends it to zero (`NavierStokes.Rounding.round_flt_eq_zero`). The band scale
of band `n` is exactly `2⁻ⁿ`, and every pulse of the selected construction lives in a band
`n ≥ 5708 · 10⁶⁶`. For binary64 the smallest positive number is `2^(-1074)` (FloatLib's
`minSubnormalExponent`; IEEE 754 uses the name `emin` for `-1022`), so it loses the band scale
from band
`1076` on, far below the first pulse band. The flow is at rest until the time `1 - 2^(-5 · 10⁶⁹)`,
so whenever the velocity or the pressure is not zero the time left is below `2^(-5 · 10⁶⁹)`, far
below the smallest positive number of every named format. The rounding results specialize
`NavierStokes.Rounding` and `NavierStokes.PrecisionLaw`, using the band bound of
`NavierStokes.Experiments.Orders` and the rest interval of `RefinedProperties`. The precision, the
minimal exponent, the format descriptor and the rounding rule are parameters; the named formats are
one-line corollaries.

## Main results

The scope words mean: "family", every flow with `NavierStokesR3.RefinedProperties` (with every
radix and every format with a minimal exponent) or every binary interchange format descriptor
`fmt` of FloatLib; "construction", every band from the band threshold of the selected
construction on and every label, for every `B` and `N0`; "one example", one named format. Every
statement is for every round-to-nearest rule, except `round_Q`.

The band scale, in radix `2`:

* **family** `round_Q_eq_zero`: `Q n` rounds to zero in the grid of `fmt` at every band
  `n ≥ 2 - fmt.minSubnormalExponent`.
* **one example** `round_Q_eq_zero_bf16`, `_fp16`, `_fp32`, `_fp64`, `_fp128`: from the bands
  `135`, `26`, `151`, `1076` and `16496` on.
* **family** `round_Q`: at every band `n ≤ -fmt.minSubnormalExponent` the band scale is a number
  of the grid of `fmt`: every monotone rounding rule that fixes the integers leaves it unchanged.
* **construction** `band_round_Q_eq_zero` (all formats of radix `2` with a minimal exponent):
  every band `n` from the band threshold of the selected construction on is at least
  `5708 · 10⁶⁶` (`Orders.selected_band_ge`). So for every precision `p ≥ 1` and every minimal
  exponent `emin` with `2 - emin ≤ 5708 · 10⁶⁶`, `Q n` rounds to zero at every such band.
* **construction** `selected_round_Q_eq_zero`: the band of every label of the selected
  construction is such a band.
* **construction** `selected_round_Q_eq_zero_binary`: the band scale of the band of every label
  rounds to zero in the grid of every `fmt` with `2 - fmt.minSubnormalExponent ≤ 5708 · 10⁶⁶`.
* **one example** `selected_round_Q_eq_zero_bf16`, `_fp16`, `_fp32`, `_fp64`, `_fp128`: the five
  named formats. Each of them loses the band scale from a band (`1076` for binary64) far below
  `5708 · 10⁶⁶`.

The time left:

* **family** `time_left_lt`: for every flow with `RefinedProperties`, every time `t < 1` at which
  the velocity or the pressure is not zero at some point satisfies `0 < 1 - t < 2^(-5 · 10⁶⁹)`.
* **family** `exists_time_left`: every flow with `RefinedProperties` has a time `t < 1` at which the
  velocity at the origin is not zero.
* **family** `time_left_rounds_to_zero`: in every radix `β`, for every precision `p ≥ 1` and every
  minimal exponent `emin` with `2^(-5 · 10⁶⁹) ≤ β^emin / 2`, the time left `1 - t` rounds to zero
  at every time of `time_left_lt`.
* **family** `exists_time_left_rounds_to_zero`: under the same conditions there is a time `t < 1` at
  which the velocity at the origin is not zero and `1 - t` rounds to zero, so the statement is
  not empty.
* **family** `time_left_rounds_to_zero_two`: in radix `2` the condition is `1 - 5 · 10⁶⁹ ≤ emin`.
* **family** `time_left_rounds_to_zero_binary`: the same in the grid of every `fmt` with
  `1 - 5 · 10⁶⁹ ≤ fmt.minSubnormalExponent`.
* **one example** `time_left_rounds_to_zero_bf16`, `_fp16`, `_fp32`, `_fp64`, `_fp128`: the five
  named formats.

## Relations

* `round_Q_eq_zero` is `PrecisionLaw.round_flt_Q_eq_zero`, and `round_Q` is
  `PrecisionLaw.round_flt_Q`, at the minimal exponent `fmt.minSubnormalExponent` and the precision
  `fmt.fracWidth + 1`: the grid `Model.fexpOf fmt` is that format by definition.
* `band_round_Q_eq_zero` is `PrecisionLaw.round_flt_Q_eq_zero` with the lower bound
  `Orders.selected_band_ge` for the bands from the band threshold on. `selected_round_Q_eq_zero` is
  its instance at the band of a label, and `selected_round_Q_eq_zero_binary` is the instance of that
  at the minimal exponent and the precision of `fmt`.
* `time_left_lt` uses the field `rest` of `RefinedProperties` (`RefinedProperties.rest`), and
  `exists_time_left` uses `RefinedProperties.typeII`. `time_left_rounds_to_zero` is
  `Rounding.round_flt_eq_zero` applied to the bound of `time_left_lt`, and
  `exists_time_left_rounds_to_zero` is `time_left_rounds_to_zero` at the time of `exists_time_left`.
  `time_left_rounds_to_zero_two` is the instance of `time_left_rounds_to_zero` in radix `2`, and
  `time_left_rounds_to_zero_binary` is the instance of that at the minimal exponent and the
  precision of `fmt`.
* Every theorem with a suffix `_bf16`, `_fp16`, `_fp32`, `_fp64` or `_fp128` is the instance of the
  descriptor form at the named descriptor. Its numerical side condition is evaluated by the kernel.
* `Orders.time_rounds_to_one` is the companion of `time_left_rounds_to_zero` for unbounded
  exponents: there the time `t` itself rounds to `1` when `2^(-5 · 10⁶⁹) ≤ β^(-p) / 2`. Both use
  `RefinedProperties.rest`; neither is derived from the other.

## What stays open

Nothing is proved about an underflow of the wave amplitudes. The library bounds the stage-zero seed
oscillation by `K ε^(1/2) (max 1 S)^d` times the azimuthal component of the base velocity, with a
constant `K` and a power `d` that are not computed (`WaveSize.IsWaveBound`,
`WaveSize.exists_isWaveBound`). For the exponent `h` of `ε = Q^h` the library proves
`0 < h ≤ 1/1000`, but no explicit positive lower bound for `h`. So no bound for an amplitude below a
smallest positive number follows. For the small parameter itself the bound used in this folder is
`√ε ≤ 1 / (n⁴ - 1)` at the pulse bands (`FirstBand.sqrt_epsilon_mul_le`); this file makes no
underflow statement for `ε^(1/2)`.

The real grids of FloatLib have no largest number, so overflow is not modelled. In particular
nothing is said about storing the physical velocity, which is of order `(1 - t)^(-(1/2 + h))` at the
origin.

Every statement is about one rounding of one exact real number, the band scale or the time left.
They are not statements about a simulation of the flow, and a computation need not store either
number in this form. At the single band `n = 1 - emin` the band scale is the midpoint between zero
and the smallest positive number; the result depends on the tie rule and nothing is claimed. The
number `5708 · 10⁶⁶` is a lower bound for the pulse bands, not the first pulse band; that a label
exists is proved elsewhere (`PhysicalOscillation.exists_goodPoint_graph`), not here.
`NavierStokesR3.breakdown_refined` gives flows with `RefinedProperties`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 6.1: the band scale `Q = 2⁻ⁿ` (6.1).
* IEEE Std 754-2019, *IEEE Standard for Floating-Point Arithmetic*: the binary interchange
  formats and gradual underflow.
-/

noncomputable section

open FloatLib FloatLib.Floats.Formats FloatLib.Floats.Formats.Flocq
open FloatLib.Floats.Formats.BinaryInterchange
open NavierStokes.Experiments

namespace NavierStokes.Precision.Exponent

/-! ### The band scale in the binary interchange formats -/

/-- **The band scale underflows in every binary interchange format.** For every format descriptor
`fmt` (radix `2`, precision `fmt.fracWidth + 1`, smallest positive number
`2^fmt.minSubnormalExponent`, gradual underflow) and every round-to-nearest rule, the band scale
`Q n = 2⁻ⁿ` rounds to zero at every band `n ≥ 2 - fmt.minSubnormalExponent`. Why it matters: from
that band on the format cannot tell the band scale from zero, whatever its precision. Proof: `2⁻ⁿ`
is then at most a quarter of the smallest positive number, hence below half of it; this is
`PrecisionLaw.round_flt_Q_eq_zero` for the grid of `fmt`. -/
@[answers precision : family]
theorem round_Q_eq_zero (fmt : FloatFormat) (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {n : ℕ}
    (hn : 2 - fmt.minSubnormalExponent ≤ (n : ℤ)) :
    Flocq.round (β := Numerics.binaryRadix) (fexp := Model.fexpOf fmt) rnd (ChartScales.Q n) =
      0 :=
  PrecisionLaw.round_flt_Q_eq_zero fmt.minSubnormalExponent (fmt.fracWidth + 1) (by positivity)
    rnd hn

/-- **The band scale is a number of the grid for `n ≤ -emin`.** For every format descriptor `fmt`,
with `emin = fmt.minSubnormalExponent`, and every monotone rounding rule that fixes the integers,
the band scale `Q n = 2⁻ⁿ` rounds to itself at every band `n ≤ -emin`. The next band `n = 1 - emin`
is the midpoint between zero and the smallest positive number. Why it matters: with
`round_Q_eq_zero` it locates the wall up to that single band. Proof: a power of two that is at least
the smallest positive number is a number of the grid; this is `PrecisionLaw.round_flt_Q` for the
grid of `fmt`. -/
theorem round_Q (fmt : FloatFormat) (rnd : ℝ → ℤ) [ValidRnd rnd] {n : ℕ}
    (hn : (n : ℤ) ≤ -fmt.minSubnormalExponent) :
    Flocq.round (β := Numerics.binaryRadix) (fexp := Model.fexpOf fmt) rnd (ChartScales.Q n) =
      ChartScales.Q n :=
  PrecisionLaw.round_flt_Q fmt.minSubnormalExponent (fmt.fracWidth + 1) (by positivity) rnd hn

/-- bfloat16 (smallest positive number `2⁻¹³³`): `Q n` rounds to zero at every band `n ≥ 135`,
for every round-to-nearest rule. Why it matters: it shows the wall of `round_Q_eq_zero` as a
number for one format in use. Proof: the instance of `round_Q_eq_zero` at the descriptor of
bfloat16; the kernel checks the side condition `2 - fmt.minSubnormalExponent ≤ 135`. -/
theorem round_Q_eq_zero_bf16 (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {n : ℕ} (hn : 135 ≤ n) :
    Flocq.round (β := Numerics.binaryRadix) (fexp := Model.fexpOf FloatFormat.bfloat16) rnd
      (ChartScales.Q n) = 0 :=
  round_Q_eq_zero _ rnd (le_trans (by decide +kernel) (Nat.cast_le.2 hn))

/-- binary16 (smallest positive number `2⁻²⁴`): `Q n` rounds to zero at every band `n ≥ 26`, for
every round-to-nearest rule. -/
theorem round_Q_eq_zero_fp16 (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {n : ℕ} (hn : 26 ≤ n) :
    Flocq.round (β := Numerics.binaryRadix) (fexp := Model.fexpOf FloatFormat.binary16) rnd
      (ChartScales.Q n) = 0 :=
  round_Q_eq_zero _ rnd (le_trans (by decide +kernel) (Nat.cast_le.2 hn))

/-- binary32 (smallest positive number `2⁻¹⁴⁹`): `Q n` rounds to zero at every band `n ≥ 151`,
for every round-to-nearest rule. -/
theorem round_Q_eq_zero_fp32 (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {n : ℕ} (hn : 151 ≤ n) :
    Flocq.round (β := Numerics.binaryRadix) (fexp := Model.fexpOf FloatFormat.binary32) rnd
      (ChartScales.Q n) = 0 :=
  round_Q_eq_zero _ rnd (le_trans (by decide +kernel) (Nat.cast_le.2 hn))

/-- binary64 (smallest positive number `2⁻¹⁰⁷⁴`): `Q n` rounds to zero at every band `n ≥ 1076`,
for every round-to-nearest rule. -/
theorem round_Q_eq_zero_fp64 (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {n : ℕ} (hn : 1076 ≤ n) :
    Flocq.round (β := Numerics.binaryRadix) (fexp := Model.fexpOf FloatFormat.binary64) rnd
      (ChartScales.Q n) = 0 :=
  round_Q_eq_zero _ rnd (le_trans (by decide +kernel) (Nat.cast_le.2 hn))

/-- binary128 (smallest positive number `2⁻¹⁶⁴⁹⁴`): `Q n` rounds to zero at every band
`n ≥ 16496`, for every round-to-nearest rule. -/
theorem round_Q_eq_zero_fp128 (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {n : ℕ} (hn : 16496 ≤ n) :
    Flocq.round (β := Numerics.binaryRadix) (fexp := Model.fexpOf FloatFormat.binary128) rnd
      (ChartScales.Q n) = 0 :=
  round_Q_eq_zero _ rnd (le_trans (by decide +kernel) (Nat.cast_le.2 hn))

/-! ### The pulse bands of the selected construction -/

section Selected

open CorrectionInitialization

/-- **The band scale underflows at every band from the band threshold on.** In radix `2`, for every
precision `p ≥ 1`, every minimal exponent `emin` with `2 - emin ≤ 5708 · 10⁶⁶` (the smallest
positive number of the format is `2^emin`) and every round-to-nearest rule: at every band `n` from
the band threshold of the selected construction on, the band scale `Q n = 2⁻ⁿ` rounds to zero. Why
it matters: such a format cannot store the band scale of any band in which the construction has
pulses. Proof: every such band is at least `5708 · 10⁶⁶` (`Orders.selected_band_ge`), which is at
least `2 - emin`, so `PrecisionLaw.round_flt_Q_eq_zero` applies. -/
@[answers precision : construction]
theorem band_round_Q_eq_zero (emin p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRndToNearest rnd]
    (hemin : 2 - emin ≤ 5708 * 10 ^ 66) (B N0 : ℕ) {n : ℕ}
    (hn : (SelectedPrimary.choice B N0).prepared.N ≤ n) :
    @Flocq.round Numerics.binaryRadix (fltExp emin p) (validExp_flt emin p hp) rnd
      (ChartScales.Q n) = 0 := by
  have h : Orders.firstBand ≤ n := Orders.selected_band_ge B N0 hn
  have e : ((Orders.firstBand : ℕ) : ℤ) = 5708 * 10 ^ 66 := by
    norm_num [Orders.firstBand]
  exact PrecisionLaw.round_flt_Q_eq_zero emin p hp rnd
    (hemin.trans (e.symm.le.trans (Nat.cast_le.2 h)))

variable {B N0 : ℕ}

/-- **The band scale of every pulse band underflows.** In radix `2`, for every precision `p ≥ 1`,
every minimal exponent `emin` with `2 - emin ≤ 5708 · 10⁶⁶` and every round-to-nearest rule: for
every label `L` of the selected construction, the band scale `Q n = 2⁻ⁿ` of its band
`n = BaseChartJets.cellBand L` rounds to zero. Why it matters: the pulses are indexed by the labels,
so this is the statement for the band of every pulse; it is about the band scale, not about the
amplitude of a pulse. Proof: the band of a label is at least the band threshold (`L.property`), so
`band_round_Q_eq_zero` applies. -/
theorem selected_round_Q_eq_zero (emin p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRndToNearest rnd]
    (hemin : 2 - emin ≤ 5708 * 10 ^ 66) (L : SelectedPrimary.Label B N0) :
    @Flocq.round Numerics.binaryRadix (fltExp emin p) (validExp_flt emin p hp) rnd
      (ChartScales.Q (BaseChartJets.cellBand L)) = 0 :=
  band_round_Q_eq_zero emin p hp rnd hemin B N0 L.property

/-- **The band scale of every pulse band underflows in a binary interchange format.** For every
format descriptor `fmt` with `2 - fmt.minSubnormalExponent ≤ 5708 · 10⁶⁶` and every round-to-nearest
rule: for every label `L` of the selected construction, the band scale of its band rounds to zero in
the grid of `fmt`. Why it matters: this is the form of which the named formats are instances. Proof:
`selected_round_Q_eq_zero` at the minimal exponent and the precision of `fmt`. -/
theorem selected_round_Q_eq_zero_binary (fmt : FloatFormat)
    (hfmt : 2 - fmt.minSubnormalExponent ≤ 5708 * 10 ^ 66) (rnd : ℝ → ℤ)
    [ValidRndToNearest rnd] (L : SelectedPrimary.Label B N0) :
    Flocq.round (β := Numerics.binaryRadix) (fexp := Model.fexpOf fmt) rnd
      (ChartScales.Q (BaseChartJets.cellBand L)) = 0 :=
  selected_round_Q_eq_zero fmt.minSubnormalExponent (fmt.fracWidth + 1) (by positivity) rnd hfmt L

/-- bfloat16: the band scale of the band of every label of the selected construction rounds to
zero, for every round-to-nearest rule. The format loses the band scale from band `135` on, and
every label has band at least `5708 · 10⁶⁶`. Proof: the instance of
`selected_round_Q_eq_zero_binary` at the descriptor of bfloat16; the kernel evaluates the side
condition. -/
theorem selected_round_Q_eq_zero_bf16 (rnd : ℝ → ℤ) [ValidRndToNearest rnd]
    (L : SelectedPrimary.Label B N0) :
    Flocq.round (β := Numerics.binaryRadix) (fexp := Model.fexpOf FloatFormat.bfloat16) rnd
      (ChartScales.Q (BaseChartJets.cellBand L)) = 0 :=
  selected_round_Q_eq_zero_binary _ (by decide +kernel) rnd L

/-- binary16: the band scale of the band of every label of the selected construction rounds to
zero, for every round-to-nearest rule. The format loses the band scale from band `26` on, and
every label has band at least `5708 · 10⁶⁶`. -/
theorem selected_round_Q_eq_zero_fp16 (rnd : ℝ → ℤ) [ValidRndToNearest rnd]
    (L : SelectedPrimary.Label B N0) :
    Flocq.round (β := Numerics.binaryRadix) (fexp := Model.fexpOf FloatFormat.binary16) rnd
      (ChartScales.Q (BaseChartJets.cellBand L)) = 0 :=
  selected_round_Q_eq_zero_binary _ (by decide +kernel) rnd L

/-- binary32: the band scale of the band of every label of the selected construction rounds to
zero, for every round-to-nearest rule. The format loses the band scale from band `151` on, and
every label has band at least `5708 · 10⁶⁶`. -/
theorem selected_round_Q_eq_zero_fp32 (rnd : ℝ → ℤ) [ValidRndToNearest rnd]
    (L : SelectedPrimary.Label B N0) :
    Flocq.round (β := Numerics.binaryRadix) (fexp := Model.fexpOf FloatFormat.binary32) rnd
      (ChartScales.Q (BaseChartJets.cellBand L)) = 0 :=
  selected_round_Q_eq_zero_binary _ (by decide +kernel) rnd L

/-- binary64: the band scale of the band of every label of the selected construction rounds to
zero, for every round-to-nearest rule. The format loses the band scale from band `1076` on, and
every label has band at least `5708 · 10⁶⁶`. Proof: the instance of
`selected_round_Q_eq_zero_binary` at the descriptor of binary64; the kernel evaluates the side
condition. -/
theorem selected_round_Q_eq_zero_fp64 (rnd : ℝ → ℤ) [ValidRndToNearest rnd]
    (L : SelectedPrimary.Label B N0) :
    Flocq.round (β := Numerics.binaryRadix) (fexp := Model.fexpOf FloatFormat.binary64) rnd
      (ChartScales.Q (BaseChartJets.cellBand L)) = 0 :=
  selected_round_Q_eq_zero_binary _ (by decide +kernel) rnd L

/-- binary128: the band scale of the band of every label of the selected construction rounds to
zero, for every round-to-nearest rule. The format loses the band scale from band `16496` on, and
every label has band at least `5708 · 10⁶⁶`. -/
theorem selected_round_Q_eq_zero_fp128 (rnd : ℝ → ℤ) [ValidRndToNearest rnd]
    (L : SelectedPrimary.Label B N0) :
    Flocq.round (β := Numerics.binaryRadix) (fexp := Model.fexpOf FloatFormat.binary128) rnd
      (ChartScales.Q (BaseChartJets.cellBand L)) = 0 :=
  selected_round_Q_eq_zero_binary _ (by decide +kernel) rnd L

end Selected

/-! ### The time left before the singular time -/

section Time

open NavierStokesR3 NavierStokesR3.ProblemStatement

variable {β : Numerics.Radix}

/-- **The time left while the flow is not at rest.** For every flow with `RefinedProperties`, every
time `t < 1` at which the velocity or the pressure does not vanish at some point satisfies
`0 < 1 - t < 2^(-5 · 10⁶⁹)`. Why it matters: all the motion of the flow happens within this distance
of the singular time, so the time left is a number that small. Proof: the flow is at rest until
`1 - 2^(-5 · 10⁶⁹)` (field `rest`), so a time with a nonzero value is later than that. -/
@[answers precision : family]
theorem time_left_lt {u f : VelocityField} {P : PressureField} (r : RefinedProperties u P f)
    {t : ℝ} (ht : t < 1) {x : ℝ^3} (hne : u (t, x) ≠ 0 ∨ P (t, x) ≠ 0) :
    0 < 1 - t ∧ 1 - t < (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ)) := by
  refine ⟨sub_pos.2 ht, lt_of_not_ge fun hcon ↦ ?_⟩
  obtain ⟨hu, hP⟩ := r.rest t (le_sub_iff_add_le'.2 (le_sub_iff_add_le.1 hcon)) x
  exact hne.elim (fun h ↦ h hu) (fun h ↦ h hP)

/-- **The premise of `time_left_lt` holds at some time.** For every flow with `RefinedProperties`
there is a time `t < 1` at which the velocity at the origin is not zero. Why it matters:
`time_left_lt` and the statements after it are not empty. Proof: `√(1 - t) ‖u (t, 0)‖` tends to
infinity as `t` increases to `1` (`RefinedProperties.typeII`), so it is positive at some `t < 1`. -/
theorem exists_time_left {u f : VelocityField} {P : PressureField}
    (r : RefinedProperties u P f) : ∃ t : ℝ, t < 1 ∧ u (t, 0) ≠ 0 := by
  obtain ⟨t, hpos, ht⟩ :=
    ((r.typeII.eventually_gt_atTop 0).and eventually_mem_nhdsWithin).exists
  refine ⟨t, ht, fun h0 ↦ ?_⟩
  have hpos' : 0 < Real.sqrt (1 - t) * ‖u (t, 0)‖ := hpos
  rw [h0, norm_zero, mul_zero] at hpos'
  exact lt_irrefl _ hpos'

/-- **The time left underflows.** For every flow with `RefinedProperties`, in every radix `β`, for
every precision `p ≥ 1`, every minimal exponent `emin` with `2^(-5 · 10⁶⁹) ≤ β^emin / 2` (the
smallest positive number of the format is `β^emin`) and every round-to-nearest rule: at every time
`t < 1` at which the velocity or the pressure does not vanish at some point, the time left `1 - t`
rounds to zero. Why it matters: in such a format the stored time left does not tell a time of the
motion from the singular time. Proof: `time_left_lt` puts `1 - t` below half the smallest positive
number, and `Rounding.round_flt_eq_zero` sends such a number to zero. -/
theorem time_left_rounds_to_zero (emin p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRndToNearest rnd]
    {u f : VelocityField} {P : PressureField} (r : RefinedProperties u P f)
    (hemin : (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ)) ≤ bpow β emin / 2) {t : ℝ} (ht : t < 1) {x : ℝ^3}
    (hne : u (t, x) ≠ 0 ∨ P (t, x) ≠ 0) :
    @Flocq.round β (fltExp emin p) (validExp_flt emin p hp) rnd (1 - t) = 0 := by
  obtain ⟨h0, hlt⟩ := time_left_lt r ht hne
  exact Rounding.round_flt_eq_zero emin p hp rnd (by rw [abs_of_pos h0]; exact hlt.trans_le hemin)

/-- **A time of the motion whose time left underflows.** For every flow with `RefinedProperties`, in
every radix `β`, for every precision `p ≥ 1`, every minimal exponent `emin` with
`2^(-5 · 10⁶⁹) ≤ β^emin / 2` and every round-to-nearest rule: there is a time `t < 1` at which the
velocity at the origin is not zero and the time left `1 - t` rounds to zero. Why it matters: the
underflow of the time left is not an empty statement; it happens at a time at which the flow moves.
Proof: `exists_time_left` gives the time, and `time_left_rounds_to_zero` applies at it. -/
@[answers precision : family]
theorem exists_time_left_rounds_to_zero (emin p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ)
    [ValidRndToNearest rnd] {u f : VelocityField} {P : PressureField}
    (r : RefinedProperties u P f)
    (hemin : (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ)) ≤ bpow β emin / 2) :
    ∃ t : ℝ, t < 1 ∧ u (t, 0) ≠ 0 ∧
      @Flocq.round β (fltExp emin p) (validExp_flt emin p hp) rnd (1 - t) = 0 := by
  obtain ⟨t, ht, hne⟩ := exists_time_left r
  exact ⟨t, ht, hne, time_left_rounds_to_zero emin p hp rnd r hemin ht (Or.inl hne)⟩

/-- **The time left underflows in radix 2.** For every flow with `RefinedProperties`, for every
precision `p ≥ 1`, every minimal exponent `emin ≥ 1 - 5 · 10⁶⁹` and every round-to-nearest rule: at
every time `t < 1` at which the velocity or the pressure does not vanish at some point, the time
left `1 - t` rounds to zero. Why it matters: in radix `2` the condition on the format is a
comparison of two integers. Proof: `2^emin / 2 = 2^(emin - 1)` and `-5 · 10⁶⁹ ≤ emin - 1`, so
`time_left_rounds_to_zero` applies. -/
theorem time_left_rounds_to_zero_two (emin p : ℤ) (hp : 0 < p) (hemin : 1 - 5 * 10 ^ 69 ≤ emin)
    (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {u f : VelocityField} {P : PressureField}
    (r : RefinedProperties u P f) {t : ℝ} (ht : t < 1) {x : ℝ^3}
    (hne : u (t, x) ≠ 0 ∨ P (t, x) ≠ 0) :
    @Flocq.round Numerics.binaryRadix (fltExp emin p) (validExp_flt emin p hp) rnd (1 - t) =
      0 := by
  refine time_left_rounds_to_zero emin p hp rnd r ?_ ht hne
  have hsplit : bpow Numerics.binaryRadix emin / 2 = (2 : ℝ) ^ (emin - 1) := by
    rw [bpow_binaryRadix, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  rw [hsplit]
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- **The time left underflows in a binary interchange format.** For every flow with
`RefinedProperties`, every format descriptor `fmt` with `1 - 5 · 10⁶⁹ ≤ fmt.minSubnormalExponent`
and every round-to-nearest rule: at every time `t < 1` at which the velocity or the pressure does
not vanish at some point, the time left `1 - t` rounds to zero in the grid of `fmt`. Why it matters:
this is the form of which the named formats are instances. Proof: `time_left_rounds_to_zero_two` at
the minimal exponent and the precision of `fmt`. -/
theorem time_left_rounds_to_zero_binary (fmt : FloatFormat)
    (hfmt : 1 - 5 * 10 ^ 69 ≤ fmt.minSubnormalExponent) (rnd : ℝ → ℤ) [ValidRndToNearest rnd]
    {u f : VelocityField} {P : PressureField} (r : RefinedProperties u P f) {t : ℝ} (ht : t < 1)
    {x : ℝ^3} (hne : u (t, x) ≠ 0 ∨ P (t, x) ≠ 0) :
    Flocq.round (β := Numerics.binaryRadix) (fexp := Model.fexpOf fmt) rnd (1 - t) = 0 :=
  time_left_rounds_to_zero_two fmt.minSubnormalExponent (fmt.fracWidth + 1) (by positivity) hfmt
    rnd r ht hne

/-- bfloat16: the time left `1 - t` rounds to zero at every time `t < 1` at which the velocity or
the pressure of a flow with `RefinedProperties` does not vanish at some point, for every
round-to-nearest rule. Proof: the instance of `time_left_rounds_to_zero_binary` at the descriptor
of bfloat16; the kernel evaluates the side condition. -/
theorem time_left_rounds_to_zero_bf16 (rnd : ℝ → ℤ) [ValidRndToNearest rnd]
    {u f : VelocityField} {P : PressureField} (r : RefinedProperties u P f) {t : ℝ} (ht : t < 1)
    {x : ℝ^3} (hne : u (t, x) ≠ 0 ∨ P (t, x) ≠ 0) :
    Flocq.round (β := Numerics.binaryRadix) (fexp := Model.fexpOf FloatFormat.bfloat16) rnd
      (1 - t) = 0 :=
  time_left_rounds_to_zero_binary _ (by decide +kernel) rnd r ht hne

/-- binary16: the time left `1 - t` rounds to zero at every time `t < 1` at which the velocity or
the pressure of a flow with `RefinedProperties` does not vanish at some point, for every
round-to-nearest rule. -/
theorem time_left_rounds_to_zero_fp16 (rnd : ℝ → ℤ) [ValidRndToNearest rnd]
    {u f : VelocityField} {P : PressureField} (r : RefinedProperties u P f) {t : ℝ} (ht : t < 1)
    {x : ℝ^3} (hne : u (t, x) ≠ 0 ∨ P (t, x) ≠ 0) :
    Flocq.round (β := Numerics.binaryRadix) (fexp := Model.fexpOf FloatFormat.binary16) rnd
      (1 - t) = 0 :=
  time_left_rounds_to_zero_binary _ (by decide +kernel) rnd r ht hne

/-- binary32: the time left `1 - t` rounds to zero at every time `t < 1` at which the velocity or
the pressure of a flow with `RefinedProperties` does not vanish at some point, for every
round-to-nearest rule. -/
theorem time_left_rounds_to_zero_fp32 (rnd : ℝ → ℤ) [ValidRndToNearest rnd]
    {u f : VelocityField} {P : PressureField} (r : RefinedProperties u P f) {t : ℝ} (ht : t < 1)
    {x : ℝ^3} (hne : u (t, x) ≠ 0 ∨ P (t, x) ≠ 0) :
    Flocq.round (β := Numerics.binaryRadix) (fexp := Model.fexpOf FloatFormat.binary32) rnd
      (1 - t) = 0 :=
  time_left_rounds_to_zero_binary _ (by decide +kernel) rnd r ht hne

/-- binary64: the time left `1 - t` rounds to zero at every time `t < 1` at which the velocity or
the pressure of a flow with `RefinedProperties` does not vanish at some point, for every
round-to-nearest rule. Proof: the instance of `time_left_rounds_to_zero_binary` at the descriptor
of binary64; the kernel evaluates the side condition. -/
theorem time_left_rounds_to_zero_fp64 (rnd : ℝ → ℤ) [ValidRndToNearest rnd]
    {u f : VelocityField} {P : PressureField} (r : RefinedProperties u P f) {t : ℝ} (ht : t < 1)
    {x : ℝ^3} (hne : u (t, x) ≠ 0 ∨ P (t, x) ≠ 0) :
    Flocq.round (β := Numerics.binaryRadix) (fexp := Model.fexpOf FloatFormat.binary64) rnd
      (1 - t) = 0 :=
  time_left_rounds_to_zero_binary _ (by decide +kernel) rnd r ht hne

/-- binary128: the time left `1 - t` rounds to zero at every time `t < 1` at which the velocity
or the pressure of a flow with `RefinedProperties` does not vanish at some point, for every
round-to-nearest rule. -/
theorem time_left_rounds_to_zero_fp128 (rnd : ℝ → ℤ) [ValidRndToNearest rnd]
    {u f : VelocityField} {P : PressureField} (r : RefinedProperties u P f) {t : ℝ} (ht : t < 1)
    {x : ℝ^3} (hne : u (t, x) ≠ 0 ∨ P (t, x) ≠ 0) :
    Flocq.round (β := Numerics.binaryRadix) (fexp := Model.fexpOf FloatFormat.binary128) rnd
      (1 - t) = 0 :=
  time_left_rounds_to_zero_binary _ (by decide +kernel) rnd r ht hne

end Time

end NavierStokes.Precision.Exponent
