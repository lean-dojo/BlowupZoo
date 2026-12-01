/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Robustness.FirstBand
import NavierStokes.Robustness.Rounding
import NavierStokes.Robustness.SeedLowerBound
import Questions.NavierStokes

/-!
# The precision law: what one rounded addition next to `1` keeps of the envelope of a band

## Motivation

Question `precision` (Hou's sixth question; thought experiment `precision`): how many digits
would a computation need to see the waves beside the vortex? Three numbers of the forced
Navier–Stokes blowup decay with the band index `n`: the reference envelope `P` of a pulse away
from the middle of its slot, which is between two Gaussians in `n` (`NavierStokes.PulseSeed`);
the small parameter `ε^(1/2)` of the wave expansion; and the band scale `Q = 2⁻ⁿ`. For the first
two, this module asks when the number `x` changes the rounded sum `round (1 + x)` in a format
with `p` digits. For the band scale it asks when `Q n` rounds to zero. The statements are about
one rounded addition and not about a simulation.

## The idea

A nonnegative number `x` that is added to `1` in a format with `p` digits in radix `β` does not
change the rounded sum when it is small against the spacing `β^(1-p)` of the numbers of the
format above `1`, and it changes the sum when it is at least that spacing. The reference
envelope of a pulse of band `n` is at most `exp (-4 a² slowRate n²)` at a slot time at distance
at least `a L_s` from the middle of the slot, and at least `exp (-4 b² fastRate n²)` at distance
at most `b L_s`. Taking logarithms compares `n²` with `p log β`. So the envelope is absorbed
from a band of the order of `√p` on, it changes the sum up to a band of the order of `√p`, and
the last band at which it is visible in a window grows like `√p`: the precision law. For the
small parameter, `√ε (n⁴ - 1) ≤ 1` at a pulse band and the pulse bands of the selected
construction have `n ≥ 5 · 10⁶⁹`, which gives absorption for every binary precision up to `925`.
The band scale is a power of two, so in a binary format with a minimal exponent it is either a
number of the format or below half the smallest positive number, up to one band.

The rounding is that of FloatLib's radix-`β` format with `p` digits and unbounded exponents
(Flocq's FLX: no underflow and no overflow), and for the band scale a radix-2 format with
minimal exponent `emin`. The precision `p` is a parameter of every statement; no theorem is
about one named format. The construction is over the real numbers and contains no rounding.

Notation. `ε = Q^h` is the small parameter of the paper, not a machine epsilon, and `u` is the
schedule magnitude of a pulse, not a unit roundoff. With `u_r = β^(1-p) / 2` the unit roundoff of
the format: `x` is *lost* next to `1` when `round (1 + c x) = 1` for every real `c` with
`|c| ≤ 1`, which holds for `|x| < u_r / β`; `x` is *kept* when `round (1 + x) ≥ 1 + β^(1-p)`, which
holds for `x ≥ 2 u_r`. "Kept" says only that the sum changes by at least one unit in the last
place; it does not say that `x` is carried to any relative accuracy.

## Main results

The envelope. For all `lam > 0`, `r₀ > 0`, `h ≥ 0`, all real `u`, all bands `n ≥ 4`, every slot
time `v ∈ [0, L_s]`, every radix `β` and every precision `p ≥ 1` with unbounded exponents:

* **definition** `NavierStokes.PrecisionLaw.Visible`: band `n ≥ 4` is visible in the window
  `[a, b]` when at some slot time `v` with `a L_s ≤ |v - L_s / 2| ≤ b L_s` the rounded sum
  `1 + P(v)` is not `1`. Here `L_s` is the slot length of the band and `L_s / 2` the time of the
  peak of `P`.
* **definition** `NavierStokes.PrecisionLaw.lastVisible`: `k(p)`, the largest visible band.
* **general lemma** `NavierStokes.PrecisionLaw.lost`: if `a ≥ 0`, `a L_s ≤ |v - L_s / 2|` and
  `p log β + log 2 < 4 a² slowRate n²`, then `round (1 + c P(v)) = 1` for every real `c` with
  `|c| ≤ 1` and every round-to-nearest rule.
* **general lemma** `NavierStokes.PrecisionLaw.kept`: if `|v - L_s / 2| ≤ b L_s` and
  `4 b² fastRate n² ≤ (p - 1) log β`, then `1 + β^(1-p) ≤ round (1 + P(v))` for every monotone
  rounding rule that fixes the integers.
* **general lemma** `NavierStokes.PrecisionLaw.lastVisible_le`,
  `NavierStokes.PrecisionLaw.sqrt_sub_one_lt_lastVisible` (the precision law): for `u ≠ 0`,
  `0 < a ≤ b ≤ 1/2` and every round-to-nearest rule,
  `√((p - 1) log β / (4 a² fastRate)) - 1 < k(p) ≤ √((p log β + log 2) / (4 a² slowRate))`,
  the lower bound when `64 a² fastRate ≤ (p - 1) log β`. These are square-root bounds with
  different constants: `fastRate / slowRate ≥ 9 T_g / 2` (a computation by hand from
  `PulseSeed.fastRate_eq` and `PulseSeed.slowRate_eq`, not a theorem). The time cutoff of the
  wave is one for `|v - L_s / 2| ≤ L_s / 5` and zero for `|v - L_s / 2| ≥ L_s / 3`. For the
  window where the time cutoff switches, `a = 1/5` and `b = 1/3`. For the two ends of the slot,
  `a = b = 1/2`; the time cutoff of the wave is zero there, and wherever `a ≥ 1/3`.

The small parameter. For every radix, every precision `p ≥ 1` with unbounded exponents and every
round-to-nearest rule:

* **family** `NavierStokes.PrecisionLaw.epsilon_lost`: at every band `n` with
  `BasePhaseGeometry.LargeBand h M u n` and `2 β^p < n⁴ - 1`, `round (1 + c ε^(1/2)) = 1` for
  every `|c| ≤ 1`.
* **construction** `NavierStokes.PrecisionLaw.selected_epsilon_lost`: this holds at every band
  `n` from the band threshold of the selected construction on when `2 β^p < (5 · 10⁶⁹)⁴ - 1`.
* **construction** `NavierStokes.PrecisionLaw.selected_epsilon_lost_binary`: in radix `2` it
  holds for every `p ≤ 925`. A statement about `ε^(1/2)`, not about the waves.

The band scale, in radix `2`, for every precision `p ≥ 1` and every minimal exponent `emin` in
Flocq's sense (the smallest positive number of the format is `2^emin`):

* **family** `NavierStokes.PrecisionLaw.round_flt_Q_eq_zero`: every round-to-nearest rule sends
  `Q n = 2⁻ⁿ` to zero for `n ≥ 2 - emin`.
* **family** `NavierStokes.PrecisionLaw.round_flt_Q`: for `n ≤ -emin` the band scale is a number
  of the format and rounds to itself, for every monotone rounding rule that fixes the integers.

## Relations

* The Gaussian bounds of the envelope are `NavierStokes.PulseSeed.envelope_le` and
  `NavierStokes.PulseSeed.le_envelope`. The rounding lemmas are
  `NavierStokes.Rounding.round_flx_one_add_mul`, `NavierStokes.Rounding.le_round_flx_one_add`
  and `NavierStokes.Rounding.round_flt_bpow_eq_zero`.
* `NavierStokes.PrecisionLaw.lastVisible_le` follows from `NavierStokes.PrecisionLaw.lost`
  (through `NavierStokes.PrecisionLaw.Visible.le_sqrt`), and
  `NavierStokes.PrecisionLaw.sqrt_sub_one_lt_lastVisible` follows from
  `NavierStokes.PrecisionLaw.kept` (through `NavierStokes.PrecisionLaw.le_lastVisible`).
* `NavierStokes.PrecisionLaw.selected_epsilon_lost` is a corollary of
  `NavierStokes.PrecisionLaw.epsilon_lost` with the bound `n ≥ 5 · 10⁶⁹` of
  `NavierStokes.FirstBand.band_lower_of_radius`, and
  `NavierStokes.PrecisionLaw.selected_epsilon_lost_binary` is a corollary of
  `selected_epsilon_lost`. `epsilon_lost` uses `NavierStokes.FirstBand.sqrt_epsilon_mul_le`.
* `NavierStokes.Precision.Exponent.round_Q_eq_zero` and `NavierStokes.Precision.Exponent.round_Q`
  apply `round_flt_Q_eq_zero` and `round_flt_Q` to the binary formats of FloatLib. The modules
  of `NavierStokes/Precision/` treat the waves themselves, which this module does not.

## What stays open

Every statement is about one rounded addition `round (1 + x)` to the number `1` itself, or
about rounding the band scale, in FloatLib's real-valued rounding model. The summand `x` is the
exact real number: it is not assumed to be a number of the format and is not rounded before the
addition. No discretization in space or time occurs in any statement. They are not statements
about a floating-point simulation of the Navier–Stokes equations, about the flow of the
construction computed in finite precision, or about error propagation through a numerical
scheme.

The envelope `P` is a formula; the pulse is compared with it from below in
`NavierStokes.SeedLowerBound`, at bands with a cone condition. The factor `c` is any real number
with `|c| ≤ 1`. It is not the amplitude of the wave and not the ratio of the pulse to its
envelope: the bounds that the library proves for them (`PrimaryCopyBounds.primaryVelocity_jets`,
Lemma 7.4) carry constants and powers of `S = n²` that come from existence statements, so they do
not give a factor at most `1`. For a band between the two thresholds `lost` and `kept` say
nothing. A band below `k(p)` need not be visible, and a band that is not visible need not be lost
for every factor `c`.

`Visible` and `lastVisible` are defined for one tuple `(lam, u, r₀, h)`, one window and all
`n ≥ 4`; `k(p)` also depends on the radix and the rounding rule. In the construction the
eigenvalue depends on the label, and pulses exist only from the band threshold on. So `k(p)` is
a number of the envelope formula and not of the flow, no theorem evaluates it for the selected
construction, and since `lam`, `u`, `r₀`, `h` and `M` are fixed there by existence proofs, no
numerical value of `k(p)` follows. That a label of a given band exists is not proved here.

`epsilon_lost` is a statement about `ε^(1/2)` and not about the waves. The amplitude of a wave is
`ε^(1/2)` times the square root of a covariance weight times a slow cutoff
(`PartitionedCovariance.amplitude`). The library bounds the weight from below by a multiple of
`√S ζ` and from above only with constants that are not computed. The number `925` comes from the
bound `√ε (n⁴ - 1) ≤ 1` alone; nothing is claimed for `p > 925`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 6.1: the band scales and the small parameter `ε = Q^h` (6.1). Section 6.2: the time
  cutoff (6.16). Section 7.2: the envelope (7.12) and its Gaussian bounds (7.16).
-/

noncomputable section

open Set
open FloatLib FloatLib.Floats.Formats FloatLib.Floats.Formats.Flocq
open NavierStokes.Rounding NavierStokes.PulseSeed
open NavierStokes.ChartScales (slotLength)
open NavierStokes.PrimaryPulseBounds (referenceP)

namespace NavierStokes.PrecisionLaw

variable {β : Numerics.Radix}

/-! ## The envelope of a pulse -/

/-- `exp (-x) < β^(-p) / 2` when `p log β + log 2 < x`. -/
private theorem exp_neg_lt_half_bpow {p : ℤ} {x : ℝ}
    (h : p * Real.log β.toReal + Real.log 2 < x) : Real.exp (-x) < bpow β (-p) / 2 := by
  rw [bpow_eq_exp, lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  calc
    Real.exp (-x) * 2 = Real.exp (-x) * Real.exp (Real.log 2) := by
      rw [Real.exp_log (by norm_num)]
    _ = Real.exp (-x + Real.log 2) := (Real.exp_add _ _).symm
    _ < Real.exp (((-p : ℤ) : ℝ) * Real.log β.toReal) :=
      Real.exp_lt_exp.2 (by push_cast; linarith)

/-- `β^(1-p) ≤ exp (-x)` when `x ≤ (p - 1) log β`. -/
private theorem bpow_le_exp_neg {p : ℤ} {x : ℝ} (h : x ≤ (p - 1) * Real.log β.toReal) :
    bpow β (1 - p) ≤ Real.exp (-x) := by
  rw [bpow_eq_exp]
  exact Real.exp_le_exp.2 (by push_cast; linarith)

section Envelope

variable {lam u r0 h : ℝ} {n : ℕ}

/-- **The envelope far from its peak is absorbed.** For every radix `β`, every precision `p ≥ 1`
(unbounded exponents) and every round-to-nearest rule, and for `lam > 0`, `r₀ > 0`, `h ≥ 0` and
a band `n ≥ 4` with slot length `L_s`: at every slot time `v ∈ [0, L_s]` with
`a L_s ≤ |v - L_s / 2|`, where `a ≥ 0`, if `p log β + log 2 < 4 a² slowRate n²`, then
`1 + c P(v)` rounds to `1` for every real `c` with `|c| ≤ 1`. This is a statement about one
rounded addition of the exact number `c P(v)` to `1`, not about a simulation.

Why it matters: it gives the band from which the envelope of a pulse, away from the middle of
its slot, leaves no trace in a sum with `1`: `n²` larger than a multiple of `p log β`.
Proof idea: the envelope is at most `exp (-4 a² slowRate n²)` there (`PulseSeed.envelope_le`),
which is below `β^(-p) / 2` by the hypothesis; a number below `β^(-p) / 2` in modulus is absorbed
next to `1` (`Rounding.round_flx_one_add_mul`). -/
@[answers precision : lemma]
theorem lost (p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRndToNearest rnd]
    (hlam : 0 < lam) (hr : 0 < r0) (hh : 0 ≤ h) (hn : 4 ≤ n) {a v : ℝ} (ha : 0 ≤ a)
    (hv : v ∈ Icc 0 (slotLength r0 h n))
    (hav : a * slotLength r0 h n ≤ |v - slotLength r0 h n / 2|)
    (hprec : p * Real.log β.toReal + Real.log 2 < 4 * a ^ 2 * slowRate lam u r0 * (n : ℝ) ^ 2)
    {c : ℝ} (hc : |c| ≤ 1) :
    @Flocq.round β (flxExp p) (validExp_flx p hp) rnd
      (1 + c * referenceP lam u (slotLength r0 h n) v) = 1 :=
  round_flx_one_add_mul p hp rnd hc (PrimaryPulseBounds.referenceP_pos lam u _ v).le
    ((envelope_le hlam hr hh hn ha hv hav).trans_lt (exp_neg_lt_half_bpow hprec))

/-- **The envelope near its peak changes the sum.** For every radix `β`, every precision `p ≥ 1`
(unbounded exponents) and every monotone rounding rule that fixes the integers, and for
`lam > 0`, `r₀ > 0`, `h ≥ 0` and a band `n ≥ 4` with slot length `L_s`: at every slot time
`v ∈ [0, L_s]` with `|v - L_s / 2| ≤ b L_s`, if `4 b² fastRate n² ≤ (p - 1) log β`, then
`1 + P(v)` rounds to at least `1 + β^(1-p)`, a number of the format above `1`. The statement
says that the sum changes by at least one unit in the last place, not that `P(v)` is carried
to any relative accuracy.

Why it matters: it is the companion of `lost`: up to a band with `n²` of the order of
`p log β` the envelope near the middle of the slot still changes a sum with `1`.
Proof idea: the envelope is at least `exp (-4 b² fastRate n²)` there (`PulseSeed.le_envelope`),
which is at least `β^(1-p)` by the hypothesis; a number of at least that size moves the rounded
sum to at least `1 + β^(1-p)` (`Rounding.le_round_flx_one_add`). -/
@[answers precision : lemma]
theorem kept (p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRnd rnd]
    (hlam : 0 < lam) (hr : 0 < r0) (hh : 0 ≤ h) (hn : 4 ≤ n) {b v : ℝ}
    (hv : v ∈ Icc 0 (slotLength r0 h n))
    (hvb : |v - slotLength r0 h n / 2| ≤ b * slotLength r0 h n)
    (hprec : 4 * b ^ 2 * fastRate lam u r0 * (n : ℝ) ^ 2 ≤ (p - 1) * Real.log β.toReal) :
    1 + bpow β (1 - p) ≤
      @Flocq.round β (flxExp p) (validExp_flx p hp) rnd
        (1 + referenceP lam u (slotLength r0 h n) v) :=
  le_round_flx_one_add p hp rnd
    ((bpow_le_exp_neg hprec).trans (le_envelope hlam hr hh hn hv hvb))

end Envelope

/-! ## The last visible band -/

/-- Band `n` is visible in the window `[a, b]` in precision `p`: `n ≥ 4`, and at some slot time
`v ∈ [0, L_s]` with `a L_s ≤ |v - L_s / 2| ≤ b L_s` the rounded sum `1 + P(v)` is not `1`. Here
`L_s` is the slot length of band `n` and `P` the reference envelope with eigenvalue `lam` and
schedule magnitude `u`. The definition takes any rule `rnd`; the theorems are for round-to-nearest
rules. One tuple `(lam, u, r₀, h)` serves all bands. -/
def Visible (β : Numerics.Radix) (p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) (lam u r0 h a b : ℝ)
    (n : ℕ) : Prop :=
  4 ≤ n ∧ ∃ v ∈ Icc 0 (slotLength r0 h n),
    a * slotLength r0 h n ≤ |v - slotLength r0 h n / 2| ∧
    |v - slotLength r0 h n / 2| ≤ b * slotLength r0 h n ∧
    @Flocq.round β (flxExp p) (validExp_flx p hp) rnd
      (1 + referenceP lam u (slotLength r0 h n) v) ≠ 1

/-- The last visible band `k(p)`: the largest band that is visible in the window `[a, b]` in
precision `p`. It is `0` when no band is visible, and when the visible bands are unbounded (which
the hypotheses of `bddAbove_visible` exclude). Bands below `k(p)` need not be visible. -/
def lastVisible (β : Numerics.Radix) (p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ)
    (lam u r0 h a b : ℝ) : ℕ :=
  sSup {n | Visible β p hp rnd lam u r0 h a b n}

section LastVisible

variable {p : ℤ} {hp : 0 < p} {rnd : ℝ → ℤ} [ValidRndToNearest rnd] {lam u r0 h a b : ℝ} {n : ℕ}

/-- A visible band satisfies `4 a² slowRate n² ≤ p log β + log 2`, for `lam > 0`, `r₀ > 0`,
`h ≥ 0`, `a ≥ 0` and every round-to-nearest rule. -/
theorem Visible.sq_le (hv : Visible β p hp rnd lam u r0 h a b n) (hlam : 0 < lam)
    (hr : 0 < r0) (hh : 0 ≤ h) (ha : 0 ≤ a) :
    4 * a ^ 2 * slowRate lam u r0 * (n : ℝ) ^ 2 ≤ p * Real.log β.toReal + Real.log 2 := by
  obtain ⟨hn, v, hv, hav, -, hne⟩ := hv
  by_contra hcon
  have hl := lost (β := β) p hp rnd hlam hr hh hn ha hv hav (lt_of_not_ge hcon) (c := 1)
    (by simp)
  rw [one_mul] at hl
  exact hne hl

/-- A visible band is at most `√((p log β + log 2) / (4 a² slowRate))`, for `lam > 0`, `u ≠ 0`,
`r₀ > 0`, `h ≥ 0`, `a > 0` and every round-to-nearest rule. -/
theorem Visible.le_sqrt (hv : Visible β p hp rnd lam u r0 h a b n) (hlam : 0 < lam)
    (hu : u ≠ 0) (hr : 0 < r0) (hh : 0 ≤ h) (ha : 0 < a) :
    (n : ℝ) ≤
      Real.sqrt ((p * Real.log β.toReal + Real.log 2) / (4 * a ^ 2 * slowRate lam u r0)) := by
  have hc : 0 < 4 * a ^ 2 * slowRate lam u r0 :=
    mul_pos (by positivity) (slowRate_pos hlam hu hr)
  have h1 := hv.sq_le hlam hr hh ha.le
  have h2 : (n : ℝ) ^ 2 ≤
      (p * Real.log β.toReal + Real.log 2) / (4 * a ^ 2 * slowRate lam u r0) := by
    rw [le_div_iff₀ hc]
    linarith
  exact (le_abs_self _).trans (Real.abs_le_sqrt h2)

variable (p hp rnd)

/-- The floor of the bound of `Visible.le_sqrt` is an upper bound of the visible bands. -/
private theorem floor_mem_upperBounds (b : ℝ) (hlam : 0 < lam) (hu : u ≠ 0) (hr : 0 < r0)
    (hh : 0 ≤ h) (ha : 0 < a) :
    ⌊Real.sqrt ((p * Real.log β.toReal + Real.log 2) / (4 * a ^ 2 * slowRate lam u r0))⌋₊ ∈
      upperBounds {n | Visible β p hp rnd lam u r0 h a b n} :=
  mem_upperBounds.2 fun n hn ↦
    Nat.le_floor (Visible.le_sqrt (show Visible β p hp rnd lam u r0 h a b n from hn) hlam hu hr
      hh ha)

/-- The visible bands are bounded, for `lam > 0`, `u ≠ 0`, `r₀ > 0`, `h ≥ 0`, `a > 0` and every
round-to-nearest rule. -/
theorem bddAbove_visible (b : ℝ) (hlam : 0 < lam) (hu : u ≠ 0) (hr : 0 < r0) (hh : 0 ≤ h)
    (ha : 0 < a) : BddAbove {n | Visible β p hp rnd lam u r0 h a b n} :=
  ⟨_, floor_mem_upperBounds p hp rnd b hlam hu hr hh ha⟩

/-- **The upper bound of the precision law.** For `lam > 0`, `u ≠ 0`, `r₀ > 0`, `h ≥ 0`, `a > 0`,
every radix, every precision `p ≥ 1` and every round-to-nearest rule,
`k(p) ≤ √((p log β + log 2) / (4 a² slowRate))`.

Why it matters: the last band whose envelope is visible in the window grows at most like `√p`:
doubling the number of digits multiplies this bound by about `√2`.
Proof idea: a visible band is not lost, so by `lost` it satisfies
`4 a² slowRate n² ≤ p log β + log 2` (`Visible.sq_le`); the supremum of the visible bands
inherits the bound. -/
@[answers precision : lemma]
theorem lastVisible_le (b : ℝ) (hlam : 0 < lam) (hu : u ≠ 0) (hr : 0 < r0) (hh : 0 ≤ h)
    (ha : 0 < a) :
    (lastVisible β p hp rnd lam u r0 h a b : ℝ) ≤
      Real.sqrt ((p * Real.log β.toReal + Real.log 2) / (4 * a ^ 2 * slowRate lam u r0)) :=
  (Nat.cast_le.2 (csSup_le' (floor_mem_upperBounds p hp rnd b hlam hu hr hh ha))).trans
    (Nat.floor_le (Real.sqrt_nonneg _))

/-- A band whose envelope `kept` covers at the inner edge of the window is at most `k(p)`: for
`lam > 0`, `u ≠ 0`, `r₀ > 0`, `h ≥ 0`, `0 < a ≤ b ≤ 1/2` and every round-to-nearest rule, if
`n ≥ 4` and `4 a² fastRate n² ≤ (p - 1) log β`, then `n ≤ k(p)`. The witness is the slot time
`v = L_s / 2 - a L_s`. -/
theorem le_lastVisible (hlam : 0 < lam) (hu : u ≠ 0) (hr : 0 < r0) (hh : 0 ≤ h) (ha : 0 < a)
    (hab : a ≤ b) (hb : b ≤ 1 / 2) (hn : 4 ≤ n)
    (hprec : 4 * a ^ 2 * fastRate lam u r0 * (n : ℝ) ^ 2 ≤ (p - 1) * Real.log β.toReal) :
    n ≤ lastVisible β p hp rnd lam u r0 h a b := by
  apply le_csSup (bddAbove_visible p hp rnd b hlam hu hr hh ha)
  change Visible β p hp rnd lam u r0 h a b n
  have hL := PrimaryCovarianceBounds.slotLength_pos hr h n
  have hv : slotLength r0 h n / 2 - a * slotLength r0 h n ∈ Icc 0 (slotLength r0 h n) :=
    ⟨by nlinarith [mul_nonneg (sub_nonneg.2 (hab.trans hb)) hL.le],
      by nlinarith [mul_nonneg ha.le hL.le]⟩
  have habs : |slotLength r0 h n / 2 - a * slotLength r0 h n - slotLength r0 h n / 2| =
      a * slotLength r0 h n := by
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (mul_nonneg ha.le hL.le)]
  refine ⟨hn, _, hv, habs.ge, ?_, fun hone ↦ ?_⟩
  · rw [habs]
    exact mul_le_mul_of_nonneg_right hab hL.le
  · have hk := kept (β := β) p hp rnd hlam hr hh hn hv habs.le hprec
    rw [hone] at hk
    linarith [bpow.pos β (1 - p)]

/-- **The lower bound of the precision law.** For `lam > 0`, `u ≠ 0`, `r₀ > 0`, `h ≥ 0`,
`0 < a ≤ b ≤ 1/2`, every radix, every precision `p` with `64 a² fastRate ≤ (p - 1) log β` and
every round-to-nearest rule, `√((p - 1) log β / (4 a² fastRate)) - 1 < k(p)`.

Why it matters: with `lastVisible_le` it shows that `k(p)` grows like `√p`, between two
square-root bounds with different constants.
Proof idea: the largest natural number `n` below the square root has `n ≥ 4` and
`4 a² fastRate n² ≤ (p - 1) log β`, so by `kept` at the inner edge of the window it is visible
(`le_lastVisible`), and it is more than the square root minus one. -/
@[answers precision : lemma]
theorem sqrt_sub_one_lt_lastVisible (hlam : 0 < lam) (hu : u ≠ 0) (hr : 0 < r0) (hh : 0 ≤ h)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1 / 2)
    (hp64 : 64 * a ^ 2 * fastRate lam u r0 ≤ (p - 1) * Real.log β.toReal) :
    Real.sqrt ((p - 1) * Real.log β.toReal / (4 * a ^ 2 * fastRate lam u r0)) - 1 <
      lastVisible β p hp rnd lam u r0 h a b := by
  have hC : 0 < 4 * a ^ 2 * fastRate lam u r0 :=
    mul_pos (by positivity) (fastRate_pos hlam hu hr)
  set s : ℝ := Real.sqrt ((p - 1) * Real.log β.toReal / (4 * a ^ 2 * fastRate lam u r0))
    with hs
  have hy : (4 : ℝ) ^ 2 ≤ (p - 1) * Real.log β.toReal / (4 * a ^ 2 * fastRate lam u r0) := by
    rw [le_div_iff₀ hC]
    linarith
  have h4 : (4 : ℝ) ≤ s := (le_abs_self _).trans (Real.abs_le_sqrt hy)
  have hy0 : 0 ≤ (p - 1) * Real.log β.toReal / (4 * a ^ 2 * fastRate lam u r0) :=
    le_trans (by norm_num) hy
  have hfloor : (⌊s⌋₊ : ℝ) ≤ s := Nat.floor_le (by linarith)
  have hn4 : 4 ≤ ⌊s⌋₊ := Nat.le_floor (by exact_mod_cast h4)
  have hsq : (⌊s⌋₊ : ℝ) ^ 2 ≤
      (p - 1) * Real.log β.toReal / (4 * a ^ 2 * fastRate lam u r0) := by
    have h0 : (0 : ℝ) ≤ ⌊s⌋₊ := Nat.cast_nonneg _
    calc
      (⌊s⌋₊ : ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ h0 hfloor 2
      _ = (p - 1) * Real.log β.toReal / (4 * a ^ 2 * fastRate lam u r0) := Real.sq_sqrt hy0
  have hprec : 4 * a ^ 2 * fastRate lam u r0 * (⌊s⌋₊ : ℝ) ^ 2 ≤
      (p - 1) * Real.log β.toReal := by
    have h := (le_div_iff₀ hC).1 hsq
    linarith
  have hle := le_lastVisible (β := β) p hp rnd hlam hu hr hh ha hab hb hn4 hprec
  have hlt : s < ⌊s⌋₊ + 1 := Nat.lt_floor_add_one s
  have hcast : (⌊s⌋₊ : ℝ) ≤ lastVisible β p hp rnd lam u r0 h a b := Nat.cast_le.2 hle
  linarith

end LastVisible

/-! ## The small parameter of the wave expansion -/

/-- **The small parameter is lost next to one.** For every radix `β`, every precision `p ≥ 1`
(unbounded exponents) and every round-to-nearest rule: at a band `n` with
`BasePhaseGeometry.LargeBand h M u n`, if `2 β^p < n⁴ - 1`, then `1 + c ε^(1/2)` rounds to `1`
for every real `c` with `|c| ≤ 1`, where `ε = Q^h` is the small parameter of band `n`. This uses
`√ε (n⁴ - 1) ≤ 1` (`FirstBand.sqrt_epsilon_mul_le`). It is a statement about `ε^(1/2)`, not about
the waves: their amplitudes carry covariance weights that are not bounded by one.

Why it matters: the small parameter of the wave expansion is below the resolution of a sum with
`1` as soon as `n⁴` exceeds `2 β^p + 1`, at every band that satisfies the band condition.
Proof idea: `√ε ≤ 1 / (n⁴ - 1) < β^(-p) / 2`, and a number below `β^(-p) / 2` in modulus is
absorbed next to `1` (`Rounding.round_flx_one_add_mul`). -/
theorem epsilon_lost (p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {h M u : ℝ}
    {n : ℕ} (hn : BasePhaseGeometry.LargeBand h M u n)
    (hprec : 2 * bpow β p < (n : ℝ) ^ 4 - 1) {c : ℝ} (hc : |c| ≤ 1) :
    @Flocq.round β (flxExp p) (validExp_flx p hp) rnd
      (1 + c * Real.sqrt (ChartScales.epsilon h n)) = 1 := by
  have hs0 : 0 < Real.sqrt (ChartScales.epsilon h n) :=
    Real.sqrt_pos.2 (ChartScales.epsilon_pos h n)
  have hmul := FirstBand.sqrt_epsilon_mul_le hn
  have hB := bpow.pos β p
  have hinv : bpow β (-p) * bpow β p = 1 := by
    rw [← bpow.add_exp, neg_add_cancel]
    simp [bpow]
  refine round_flx_one_add_mul p hp rnd hc hs0.le ?_
  have h3 : Real.sqrt (ChartScales.epsilon h n) * (2 * bpow β p) < 1 :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left hprec hs0) hmul
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  refine lt_of_mul_lt_mul_right ?_ hB.le
  rw [hinv]
  linarith

section SelectedEpsilon

open CorrectionInitialization

/-- **The small parameter at the pulse bands of the selected construction.** Let `N` be the
band threshold of the prepared geometry `(SelectedPrimary.choice B N0).prepared`; every label of
the selected construction has band at least `N`. For every `n ≥ N`, every radix `β`, every
precision `p ≥ 1` (unbounded exponents) with
`2 β^p < (5 · 10⁶⁹)⁴ - 1` and every round-to-nearest rule, `1 + c ε^(1/2)` rounds to `1` for
every `|c| ≤ 1`. The number `5 · 10⁶⁹` is the lower bound of `FirstBand.band_lower_of_radius` for
the pulse bands.

Why it matters: it is `epsilon_lost` at the pulse bands of the selected construction, with one
condition on the format that does not mention the band.
Proof idea: every pulse band has `n ≥ 5 · 10⁶⁹`, so `2 β^p < (5 · 10⁶⁹)⁴ - 1 ≤ n⁴ - 1`, and
`epsilon_lost` applies. -/
theorem selected_epsilon_lost (p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRndToNearest rnd]
    (B N0 : ℕ) {n : ℕ} (hn : (SelectedPrimary.choice B N0).prepared.N ≤ n)
    (hprec : 2 * bpow β p < (5 * 10 ^ 69) ^ 4 - 1) {c : ℝ} (hc : |c| ≤ 1) :
    @Flocq.round β (flxExp p) (validExp_flx p hp) rnd
      (1 + c * Real.sqrt (ChartScales.epsilon SelectedPrimary.h n)) = 1 := by
  have hlarge := (SelectedPrimary.choice B N0).prepared.large n hn
  have h69 : 5 * 10 ^ 69 ≤ n :=
    FirstBand.band_lower_of_radius hlarge
      (FirstBand.M_lower_of_slots SelectedPrimary.outgoing.data.h_pos.le SelectedPrimary.slots
        (SelectedPrimary.choice B N0).prepared)
  refine epsilon_lost p hp rnd hlarge (hprec.trans_le ?_) hc
  have hcast : ((5 * 10 ^ 69 : ℕ) : ℝ) ≤ n := Nat.cast_le.2 h69
  have h4 : ((5 * 10 ^ 69 : ℕ) : ℝ) ^ 4 ≤ (n : ℝ) ^ 4 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hcast 4
  have e : ((5 * 10 ^ 69 : ℕ) : ℝ) = 5 * 10 ^ 69 := by norm_num
  rw [e] at h4
  exact sub_le_sub_right h4 1

set_option exponentiation.threshold 1000 in
/-- **Radix 2, precisions up to 925.** In radix `2`, for every precision `1 ≤ p ≤ 925`
(unbounded exponents), every round-to-nearest rule and every `n` from the band threshold `N` of
the selected construction on, `1 + c ε^(1/2)` rounds to `1` for every `|c| ≤ 1`:
`2 · 2⁹²⁵ < (5 · 10⁶⁹)⁴ - 1`. The number `925` comes from `√ε (n⁴ - 1) ≤ 1` alone; nothing is
claimed for `p > 925`. This is a statement about `ε^(1/2)` at the pulse bands of the selected
construction, not about the waves.

Why it matters: it names a range of precisions, all binary precisions up to `925` digits, in
which the small parameter of every pulse band is absorbed next to `1`.
Proof idea: `selected_epsilon_lost` with the numerical inequality
`2 · 2⁹²⁵ < (5 · 10⁶⁹)⁴ - 1`. -/
@[answers precision : construction]
theorem selected_epsilon_lost_binary (p : ℤ) (hp : 0 < p) (hp925 : p ≤ 925) (rnd : ℝ → ℤ)
    [ValidRndToNearest rnd] (B N0 : ℕ) {n : ℕ}
    (hn : (SelectedPrimary.choice B N0).prepared.N ≤ n) {c : ℝ} (hc : |c| ≤ 1) :
    @Flocq.round Numerics.binaryRadix (flxExp p) (validExp_flx p hp) rnd
      (1 + c * Real.sqrt (ChartScales.epsilon SelectedPrimary.h n)) = 1 := by
  refine selected_epsilon_lost p hp rnd B N0 hn ?_ hc
  rw [bpow_binaryRadix]
  have h1 : (2 : ℝ) ^ p ≤ (2 : ℝ) ^ (925 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hp925
  have h2 : (2 : ℝ) * (2 : ℝ) ^ (925 : ℤ) < (5 * 10 ^ 69) ^ 4 - 1 := by norm_num
  linarith

end SelectedEpsilon

/-! ## The band scale in binary formats -/

/-- The band scale `Q n = 2⁻ⁿ` of (6.1) is the power `-n` of the binary radix. -/
theorem Q_eq_bpow (n : ℕ) : ChartScales.Q n = bpow Numerics.binaryRadix (-(n : ℤ)) := by
  rw [bpow_binaryRadix, FirstBand.Q_eq_zpow]

/-- **The band scale underflows.** In radix `2` with minimal exponent `emin` (the smallest
positive number of the format is `2^emin`; the smallest normal exponent of the IEEE description
is larger by `p - 1`), the band scale `Q n = 2⁻ⁿ` rounds to zero for every band `n ≥ 2 - emin`,
for every precision `p ≥ 1` and every round-to-nearest rule. At `n = 1 - emin` it is the midpoint
between zero and the smallest positive number, where the result depends on the tie rule.

Why it matters: in a binary format with a minimal exponent the band scale itself is not
representable from the band `2 - emin` on, whatever the precision.
Proof idea: `Q n` is the power `-n` of the radix (`Q_eq_bpow`), and a power of two below half
the smallest positive number rounds to zero (`Rounding.round_flt_bpow_eq_zero`). -/
theorem round_flt_Q_eq_zero (emin p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRndToNearest rnd]
    {n : ℕ} (hn : 2 - emin ≤ (n : ℤ)) :
    @Flocq.round Numerics.binaryRadix (fltExp emin p) (validExp_flt emin p hp) rnd
      (ChartScales.Q n) = 0 := by
  rw [Q_eq_bpow]
  exact round_flt_bpow_eq_zero emin p hp rnd (by omega)

/-- **The band scale is exact above the smallest positive number.** In radix `2` with minimal
exponent `emin` (the smallest positive number of the format is `2^emin`), the band scale
`Q n = 2⁻ⁿ` is a number of the format, and rounds to itself, for every band `n ≤ -emin`, for
every precision `p ≥ 1` and every monotone rounding rule that fixes the integers. With
`round_flt_Q_eq_zero` this locates the underflow of the band scale up to the single band
`n = 1 - emin`.

Why it matters: `NavierStokes.Precision.Exponent.round_Q` applies it to the binary formats of
FloatLib.
Proof idea: a power of the radix whose exponent is at least `emin` is a number of the format,
and rounding fixes the numbers of the format. -/
theorem round_flt_Q (emin p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRnd rnd] {n : ℕ}
    (hn : (n : ℤ) ≤ -emin) :
    @Flocq.round Numerics.binaryRadix (fltExp emin p) (validExp_flt emin p hp) rnd
      (ChartScales.Q n) = ChartScales.Q n := by
  let : ValidExp (fltExp emin p) := validExp_flt emin p hp
  rw [Q_eq_bpow]
  exact round_preserves_generic rnd _
    (genericRepresentable_bpow _ (by simp only [fltExp]; exact max_le (by omega) (by omega)))

end NavierStokes.PrecisionLaw
