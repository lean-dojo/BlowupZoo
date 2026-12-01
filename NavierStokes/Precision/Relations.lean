/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Precision.Law
import NavierStokes.Precision.Sharp
import NavierStokes.Precision.StagePhysical
import NavierStokes.Precision.Stored
import Questions.NavierStokes

/-!
# How the statements of this folder relate to each other and to the earlier ones

## Motivation

Question `precision` (Hou's sixth question; the thought experiment `precision`): how many digits
would a computation need to see the waves beside the vortex? The library already had two rounding
statements before this folder, an absorption next to a power of the radix and a statement that a
term of positive order is lost from some band on. Are the statements of this folder consistent
with them, what do they add, and which statements of this folder are cases of others? This file
answers with theorems, with statements that are proved again from more general ones (the command
`recovers` of `Questions.Answers`, which adds no declaration and records the link) and with
checked examples, so that the kernel checks how the results fit together.

## The idea

Absorption next to a power of the radix is relative absorption (`round_add_eq`) at the number
`b = β^e`, in every generic format of FloatLib (`ValidExp`) with at most `p` digits in which `β^e`
is a number of the format; the earlier statement is the format with `p` digits and unbounded
exponents. The earlier statement "lost from some band on" comes from a limit and gives no band.
The explicit test of `waveRatio_lt_of_exp` is a sufficient inequality for a band: at every band
that passes it, the monomial `ε^(1/2) S^d` times any constant of size at most `K` is absorbed
next to the number one, and every sufficiently large band passes it. The test does not compute
the first band at which the loss occurs.

Inside the folder four relations are made into Lean proofs here. The limit of `k(p) / p` puts
`k(p)` between `c₁ p` and `c₂ p` for all large `p`, for every slope `c₁` below the limit and
every slope `c₂` above it; the linear lower bound and the divergence of `k(p)` are cases of
this. The absorption statement in the grid of a binary interchange format is the generic
absorption statement with the precision of that grid. The two statements for physical fields,
for the stage-zero waves from some band on and for the velocity of stage `J` under the ratio
test, are the chart statements with the common factor `Q_n^(-A)`, because at the chart point of
a space-time point both chart components are `Q_n^A` times the physical components.

## Main results

* **general lemma** `round_bpow_add` (all radices, all generic formats with at most `p` digits in
  which `β^e` is a number of the format, all round-to-nearest rules): if `|x| < β^(e-p) / 2`, then
  `β^e + x` rounds to `β^e`. The `recovers` after it proves the statement of
  `NavierStokes.Rounding.round_flx_bpow_add` again, from `round_bpow_add`.
* **general lemma** `order_lost_of_exp` (all radices, all `h > 0`, `K ≥ 0`, natural `d`, all
  round-to-nearest rules, every precision `p ≥ 1` with unbounded exponents): at every band
  `n ≥ 1` with `2 β^p K (2d)! (4 / (h log 2))^(2d) < 2^(h n / 4)`, the sum `1 + c ε^(1/2) S^d`
  rounds to `1` for every real `c` with `|c| ≤ K`. The example after it is the conclusion of
  `Orders.eventually_lost` for the order `1/2`, a natural power and `K ≥ 0`, proved from
  `order_lost_of_exp` and `eventually_exp_test` (module `Law`: every sufficiently large band
  passes the test).
* **one example** `round_add_ne_round`: in radix `2` with one digit and unbounded exponents, for
  every round-to-nearest rule, `b = 7/5` and `w = 1/5` satisfy `|w| < (2^(-1) / 2) |b|`, and `b`
  rounds to `1` while `b + w` rounds to `2`. So a relatively small term can change the stored
  value, and the four bounds of `Absorbed` are what holds instead.
* **construction** `eventually_lastReach_between`: for the stage-zero seed oscillation of the
  selected construction (every budget `B`, every threshold `N0`), every radix `β` and all real
  `c₁ < 2 log β / (h log 2) < c₂`: `c₁ p ≤ k(p) ≤ c₂ p` for all natural `p` from some `p₀` on,
  with `k(p) = lastReach B w β p`. The two `recovers` after it prove the statements of
  `Lower.eventually_le_lastReach` and of `Lower.tendsto_lastReach` again, from it.

Three more statements are proved again with `recovers`: the statement of
`WaveSize.IsWaveBound.absorbed_swirl_binary` from `WaveSize.IsWaveBound.absorbed_swirl`, the
statement of `WaveSize.exists_band_absorbed_azimuthal` from
`WaveSize.IsWaveBound.exists_band_absorbed_swirl`, and the statement of
`StagePhysical.exists_absorbed_azimuthal` from `StageSize.exists_absorbed_perturbation_stage`.

## Relations

* `round_bpow_add` is a corollary of `round_add_eq` (module `Relative`) and generalizes
  `NavierStokes.Rounding.round_flx_bpow_add` from the unbounded-exponent format to every format
  with at most `p` digits in which the power is a number of the format, for example `fltExp emin p`
  with `p ≥ 1` and `emin ≤ e` (the example after the theorem).
* `order_lost_of_exp` is the quantitative form of `NavierStokes.Experiments.Orders.eventually_lost`
  for the order `α = 1/2` and a natural power `b = d`: that theorem says the conclusion holds
  from some band on, this one gives a sufficient inequality for a band, and
  `eventually_exp_test` (module `Law`) shows that the inequality holds from some band on. It uses
  `waveRatio_lt_of_exp` and `waveRatio_eq_order` (module `Law`) and
  `NavierStokes.Rounding.round_flx_one_add`.
* The statements of the module `Law` about the waves of the construction are not consequences of
  `Orders.eventually_lost`: that theorem is about a monomial next to the number one, the module
  `Law` is about the oscillation of the construction next to its base flow.
* `eventually_lastReach_between` is a corollary of `Sharp.tendsto_lastReach_div`. It implies
  `Lower.eventually_le_lastReach` (the slope `log β / (h log 2)` is below the limit) and
  `Lower.tendsto_lastReach`; in the tree those two keep their own proofs in the module `Lower`,
  which the module `Sharp` uses for the lower side of the limit.
* `WaveSize.IsWaveBound.absorbed_swirl_binary` is the case of
  `WaveSize.IsWaveBound.absorbed_swirl` in the grid of a binary interchange descriptor: the grid
  has at most `fmt.fracWidth + 1` digits. In the module `Law` it is proved from
  `absorbed_binary`; both go back to `absorbed_of_ratio`.
* `WaveSize.exists_band_absorbed_azimuthal` (module `Stored`, physical fields) follows from
  `WaveSize.IsWaveBound.exists_band_absorbed_swirl` (module `Law`, chart fields) with a wave bound
  of `WaveSize.exists_isWaveBound`, through `WaveSize.seed_oscillation_chartPoint` and
  `WaveSize.base_chartPoint`. In the module `Stored` it is proved from
  `WaveSize.IsWaveBound.absorbed_azimuthal` and `WaveSize.eventually_waveRatio_lt`.
* `StagePhysical.exists_absorbed_azimuthal` (physical fields of stage `J`) follows from
  `StageSize.exists_absorbed_perturbation_stage` (chart fields) through
  `StagePhysical.perturbation_chartPoint` and `WaveSize.base_chartPoint`; the residual band is
  at least `N + 1` (`StagePhysical.succ_le_residualBand`). In the module `StagePhysical` it is
  proved from `StagePhysical.abs_sub_base_le`.
* Relations that are already proofs in their modules: the named formats of the modules
  `Absorbed`, `Law`, `Exponent` and `Demo` are instances of the descriptor forms; the statements
  of `WaveSize.waveRatio_lt_of_exp` and `WaveSize.lastReach_le` are the case `η = 1/2` of
  `Sharp.waveRatio_lt_of_rate` and `Sharp.lastReach_le_rate` (two examples in the module
  `Sharp`); the theorems of the module `Resolution` are instances of those of the module
  `Aliasing`; the stage statements of the modules `StageSize` and `StagePhysical` apply
  `absorbed_of_ratio` and the chart identities of the module `Physical`.

No module of the folder imports this one.

## What stays open

`order_lost_of_exp` covers the order `1/2` and natural powers of the slow scale only; the general
real order `α > 0` and real power `b` of `Orders.eventually_lost` are not given an explicit band
here. The test is sufficient, not sharp: it uses `2^(-h n / 4)` to pay for `n^(2d)`.

`eventually_lastReach_between` gives no rate: the number `p₀` depends on `c₁`, `c₂`, `β`, `B` and
`N0` and is not computed. It is not proved that `k(p) - (2 log β / (h log 2)) p` is bounded.

The following comparison is not a Lean proof. The physical statements for the stage-zero
waves (`WaveSize.abs_curl_potential_le_swirl`, module `Physical`) and the statements for the
velocity of stage `J` (`StagePhysical.abs_sub_base_le`) are not related by a theorem: the first
are about the curl of the primary potential in every band, the second about the velocity of
stage `J` minus the base velocity (mean corrections and waves) in the bands from the residual
band on. Neither is proved as a case of the other.
-/

noncomputable section

open FloatLib FloatLib.Floats.Formats FloatLib.Floats.Formats.Flocq
open NavierStokes.Experiments NavierStokes.Precision.WaveSize

namespace NavierStokes.Precision.Relations

variable {β : Numerics.Radix}

/-- **Absorption next to a power of the radix, in every generic format.** In a generic format of
FloatLib (`ValidExp fexp`) with at most `p` digits in which `β^e` is a number of the format
(`fexp (e + 1) ≤ e`), for every radix and every round-to-nearest rule: if `|x| < β^(e-p) / 2`,
then `β^e + x` rounds to `β^e`. The formats have no largest number; overflow is not modelled.

Why it matters: it shows that the earlier absorption statement of the library,
`NavierStokes.Rounding.round_flx_bpow_add`, is the case `b = β^e` of relative absorption, and it
extends that statement to the formats with a minimal exponent. Proof idea: `round_add_eq` at
`b = β^e`, because `(β^(-p) / 2) β^e = β^(e-p) / 2`. -/
@[answers precision : lemma]
theorem round_bpow_add {fexp : ℤ → ℤ} [ValidExp fexp] {p : ℤ} (hfexp : ∀ e, e - p ≤ fexp e)
    (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {e : ℤ} (he : fexp (e + 1) ≤ e) {x : ℝ}
    (hx : |x| < bpow β (e - p) / 2) :
    Flocq.round (β := β) (fexp := fexp) rnd (bpow β e + x) = bpow β e := by
  refine round_add_eq hfexp rnd (genericRepresentable_bpow e he) ?_
  have h : bpow β (e - p) = bpow β (-p) * bpow β e := by
    rw [← bpow.add_exp]
    congr 1
    ring
  rw [abs_of_pos (bpow.pos β e)]
  calc
    |x| < bpow β (e - p) / 2 := hx
    _ = bpow β (-p) / 2 * bpow β e := by rw [h]; ring

/-- The statement of `NavierStokes.Rounding.round_flx_bpow_add`, word for word, from
`round_bpow_add`: the format with `p ≥ 1` digits and unbounded exponents. -/
recovers NavierStokes.Rounding.round_flx_bpow_add :=
  have link {β : Numerics.Radix} (p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRndToNearest rnd]
      (e : ℤ) {x : ℝ}
      (hx : |x| < bpow β (e - p) / 2) :
      @Flocq.round β (flxExp p) (validExp_flx p hp) rnd (bpow β e + x) = bpow β e := by
    let : ValidExp (flxExp p) := validExp_flx p hp
    exact round_bpow_add (fexp := flxExp p) (p := p) (fun _ ↦ le_rfl) rnd
      (show flxExp p (e + 1) ≤ e by simp only [flxExp]; omega) hx
  link

-- The format with `p ≥ 1` digits and a minimal exponent `emin ≤ e`, from `round_bpow_add`.
example (emin p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {e : ℤ} (he : emin ≤ e)
    {x : ℝ} (hx : |x| < bpow β (e - p) / 2) :
    @Flocq.round β (fltExp emin p) (validExp_flt emin p hp) rnd (bpow β e + x) = bpow β e := by
  let : ValidExp (fltExp emin p) := validExp_flt emin p hp
  exact round_bpow_add (fexp := fltExp emin p) (p := p) (fun _ ↦ le_max_left _ _) rnd
    (show fltExp emin p (e + 1) ≤ e from max_le (by omega) he) hx

/-- **The bands at which the monomial of order `1/2` is lost.** In every radix, for every
precision `p ≥ 1` (unbounded exponents), every round-to-nearest rule, every `h > 0`, `K ≥ 0` and
natural `d`: at every band `n ≥ 1` with
`2 β^p K (2d)! (4 / (h log 2))^(2d) < exp ((h log 2 / 4) n) = 2^(h n / 4)`, the sum
`1 + c ε^(1/2) S^d` rounds to `1` for every real `c` with `|c| ≤ K`. Here `ε = Q^h = 2^(-h n)` and
`S = n²`.

Why it matters: `Orders.eventually_lost` proves this conclusion from some band on and does not
compute the band; the test is an explicit sufficient inequality for a band, and every large band
passes it (`eventually_exp_test`). It does not compute the first band at which the loss occurs.
Proof idea: the test gives `K ε^(1/2) S^d < β^(-p) / 2`
(`waveRatio_lt_of_exp` and `waveRatio_eq_order`), and a term below `β^(-p) / 2` is absorbed next
to the number one. -/
@[answers precision : lemma]
theorem order_lost_of_exp (p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {h K : ℝ}
    (hK : 0 ≤ K) (hh : 0 < h) (d : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (hbig : 2 * bpow β p * K * ((2 * d).factorial : ℝ) * (4 / (h * Real.log 2)) ^ (2 * d) <
      Real.exp (h * Real.log 2 / 4 * n)) {c : ℝ} (hc : |c| ≤ K) :
    @Flocq.round β (flxExp p) (validExp_flx p hp) rnd (1 + c * Orders.order (1 / 2) d h n) =
      1 := by
  have h0 := Orders.order_nonneg (1 / 2) (d : ℝ) h n
  have h1 := waveRatio_lt_of_exp (β := β) hK hh d hn p hbig
  rw [waveRatio_eq_order h K d hn] at h1
  refine Rounding.round_flx_one_add p hp rnd ?_
  rw [abs_mul, abs_of_nonneg h0]
  exact (mul_le_mul_of_nonneg_right hc h0).trans_lt h1

-- The conclusion of `NavierStokes.Experiments.Orders.eventually_lost` for the order `1/2`, a
-- natural power `d` and `K ≥ 0`, from `order_lost_of_exp` and `eventually_exp_test`.
example (p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {h K : ℝ} (hK : 0 ≤ K)
    (hh : 0 < h) (d : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ c : ℝ, |c| ≤ K →
      @Flocq.round β (flxExp p) (validExp_flx p hp) rnd (1 + c * Orders.order (1 / 2) d h n) =
        1 := by
  filter_upwards [eventually_exp_test hh _, Filter.eventually_ge_atTop 1] with n hn h1 c hc
  exact order_lost_of_exp p hp rnd hK hh d h1 hn hc

/-- **The stored sum need not be the stored first term.** In radix `2` with one digit and
unbounded exponents, for every round-to-nearest rule: the numbers `b = 7/5` and `w = 1/5` satisfy
`|w| < (2^(-1) / 2) |b|`, the hypothesis of the absorption theorems with `p = 1`, and yet `b`
rounds to `1` and `b + w` rounds to `2`. The midpoint `3/2` of the format lies between them.

Why it matters: relative smallness of a term does not imply that the stored sum equals the stored
first term; `round_add_mem_Icc_round` and `abs_round_add_sub_round_le` say what is true (here: both
values lie in `[1, 2]`, one unit in the last place apart). This is one example with two numbers;
it is not a statement about the fields of the construction. Proof idea: both numbers have
magnitude one, where the grid step is `1`; `7/5` is within `2/5` of `1` and `8/5` within `2/5` of
`2`, and `2/5 < 1/2`. -/
@[answers precision : example]
theorem round_add_ne_round (rnd : ℝ → ℤ) [ValidRndToNearest rnd] :
    |(1 / 5 : ℝ)| < bpow Numerics.binaryRadix (-1) / 2 * |(7 / 5 : ℝ)| ∧
      @Flocq.round Numerics.binaryRadix (flxExp 1) (validExp_flx 1 one_pos) rnd (7 / 5) = 1 ∧
      @Flocq.round Numerics.binaryRadix (flxExp 1) (validExp_flx 1 one_pos) rnd (7 / 5 + 1 / 5) =
        2 := by
  let : ValidExp (flxExp 1) := validExp_flx 1 one_pos
  have hb0 : bpow Numerics.binaryRadix (0 : ℤ) = 1 := by rw [bpow_binaryRadix, zpow_zero]
  have hb1 : bpow Numerics.binaryRadix (1 : ℤ) = 2 := by rw [bpow_binaryRadix, zpow_one]
  have hbm : bpow Numerics.binaryRadix (-1 : ℤ) = 1 / 2 := by
    rw [bpow_binaryRadix, zpow_neg, zpow_one, one_div]
  have hf : flxExp 1 1 = 0 := by simp [flxExp]
  -- both numbers have magnitude one: they lie in `[1, 2)`
  have hmag (y : ℝ) (h1 : 1 ≤ y) (h2 : y < 2) : magnitude Numerics.binaryRadix y = 1 := by
    apply magnitude_eq_of_bpow_bounds
    · rw [sub_self, hb0, abs_of_pos (by linarith)]
      exact h1
    · rw [hb1, abs_of_pos (by linarith)]
      exact h2
  refine ⟨?_, ?_, ?_⟩
  · rw [hbm, abs_of_pos (by norm_num), abs_of_pos (by norm_num)]
    norm_num
  · have h := Rounding.round_eq_of_abs_sub_lt (β := Numerics.binaryRadix) (fexp := flxExp 1) rnd
      (y := 7 / 5) (n := 1) (hmag _ (by norm_num) (by norm_num))
      (by rw [hf, hb0, abs_of_pos (by norm_num)]; norm_num)
    rw [h, hf, hb0]
    norm_num
  · have h := Rounding.round_eq_of_abs_sub_lt (β := Numerics.binaryRadix) (fexp := flxExp 1) rnd
      (y := 7 / 5 + 1 / 5) (n := 2) (hmag _ (by norm_num) (by norm_num))
      (by rw [hf, hb0, abs_of_neg (by norm_num)]; norm_num)
    rw [h, hf, hb0]
    norm_num

/-! ### The sharp precision law and the linear bounds -/

section Slope

open CorrectionInitialization

/-- The slope `log β / (h log 2)` of `Lower.eventually_le_lastReach` is positive and below the
limit `2 log β / (h log 2)` of `Sharp.tendsto_lastReach_div`. -/
private theorem slope_lt (β : Numerics.Radix) :
    0 < Real.log β.toReal / (SelectedPrimary.h * Real.log 2) ∧
      Real.log β.toReal / (SelectedPrimary.h * Real.log 2) <
        2 * Real.log β.toReal / (SelectedPrimary.h * Real.log 2) := by
  have hc : 0 < SelectedPrimary.h * Real.log 2 :=
    mul_pos SelectedPrimary.outgoing.data.h_pos (Real.log_pos one_lt_two)
  have hs : 0 < Real.log β.toReal / (SelectedPrimary.h * Real.log 2) :=
    div_pos (Real.log_pos (Numerics.Radix.gt_one β)) hc
  refine ⟨hs, ?_⟩
  rw [mul_div_assoc]
  linarith

/-- **Linear bounds for the last reaching band, with every pair of slopes around the limit.** For
the selected construction with every budget `B` and every threshold `N0`, every radix `β` and all
real numbers `c₁ < 2 log β / (h log 2) < c₂`: for all natural numbers `p` from some `p₀` on,
`c₁ p ≤ k(p) ≤ c₂ p`. Here `k(p) = lastReach B w β p` is the last band in which the stage-zero
seed oscillation `w` reaches the threshold of precision `p` (`WaveSize.Reaches`, a comparison of
sizes on the lifted band charts), and `h` is the exponent of the construction. The number `p₀`
depends on `c₁`, `c₂`, `β`, `B` and `N0` and is not computed.

Why it matters: it is the sharp law `Sharp.tendsto_lastReach_div` in the form of two inequalities,
and it contains the linear lower bound `Lower.eventually_le_lastReach` as the case
`c₁ = log β / (h log 2)` (the `recovers` below). Proof idea: a sequence that tends to a limit is
eventually above every number below the limit and below every number above it; multiply by
`p > 0`. -/
@[answers precision : construction]
theorem eventually_lastReach_between (B N0 : ℕ) (β : Numerics.Radix) {c₁ c₂ : ℝ}
    (h₁ : c₁ < 2 * Real.log β.toReal / (SelectedPrimary.h * Real.log 2))
    (h₂ : 2 * Real.log β.toReal / (SelectedPrimary.h * Real.log 2) < c₂) :
    ∀ᶠ p : ℕ in Filter.atTop,
      c₁ * p ≤ (lastReach B (SelectedInitialCoherence.seed B N0).oscillation β (p : ℤ) : ℝ) ∧
        (lastReach B (SelectedInitialCoherence.seed B N0).oscillation β (p : ℤ) : ℝ) ≤
          c₂ * p := by
  have h := tendsto_order.1 (Sharp.tendsto_lastReach_div B N0 β)
  filter_upwards [h.1 c₁ h₁, h.2 c₂ h₂, Filter.eventually_gt_atTop 0] with p hp₁ hp₂ h0
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 h0
  exact ⟨((lt_div_iff₀ hp).1 hp₁).le, ((div_lt_iff₀ hp).1 hp₂).le⟩

/-- The statement of `Lower.eventually_le_lastReach`, word for word, from
`eventually_lastReach_between`: the slope `log β / (h log 2)` is below the limit. -/
recovers Lower.eventually_le_lastReach :=
  have link (B N0 : ℕ) (β : Numerics.Radix) :
      ∀ᶠ p : ℕ in Filter.atTop, Real.log β.toReal / (SelectedPrimary.h * Real.log 2) * p ≤
        (lastReach B (SelectedInitialCoherence.seed B N0).oscillation β (p : ℤ) : ℝ) :=
    (eventually_lastReach_between B N0 β (slope_lt β).2 (lt_add_one _)).mono fun _ h ↦ h.1
  link

/-- The statement of `Lower.tendsto_lastReach`, word for word, from `eventually_lastReach_between`:
a positive multiple of `p` tends to infinity. -/
recovers Lower.tendsto_lastReach :=
  have link (B N0 : ℕ) (β : Numerics.Radix) :
      Filter.Tendsto
        (fun p : ℕ ↦ lastReach B (SelectedInitialCoherence.seed B N0).oscillation β (p : ℤ))
        Filter.atTop Filter.atTop := by
    have hle : ∀ᶠ p : ℕ in Filter.atTop,
        Real.log β.toReal / (SelectedPrimary.h * Real.log 2) * p ≤
          (lastReach B (SelectedInitialCoherence.seed B N0).oscillation β (p : ℤ) : ℝ) :=
      (eventually_lastReach_between B N0 β (slope_lt β).2 (lt_add_one _)).mono fun _ h ↦ h.1
    exact (tendsto_natCast_atTop_iff (R := ℝ)).1 (Filter.tendsto_atTop_mono' Filter.atTop hle
      (tendsto_natCast_atTop_atTop.const_mul_atTop (slope_lt β).1))
  link

end Slope

/-! ### The named grids and the physical fields as cases of the chart statements -/

section Cases

open FloatLib.Floats.Formats.BinaryInterchange CorrectionInitialization SelectedPrimaryBounds
open NavierStokes.LocalSignedRequest (Point)

/-- The statement of `WaveSize.IsWaveBound.absorbed_swirl_binary`, word for word, from the generic
statement `WaveSize.IsWaveBound.absorbed_swirl`: the grid of `fmt` has at most `fmt.fracWidth + 1`
digits, and `2^(-(fmt.fracWidth + 1)) / 2 = 2^(-(fmt.fracWidth + 2))`. -/
recovers WaveSize.IsWaveBound.absorbed_swirl_binary :=
  have link {B : ℕ} {w : CorrectionState.Oscillation Point} {K : ℝ} {d : ℕ}
      (hW : IsWaveBound B w K d) (fmt : FloatFormat) (rnd : ℝ → ℤ) [ValidRndToNearest rnd] (n : ℕ)
      (hR : waveRatio SelectedPrimary.h K d n < (2 : ℝ) ^ (-((fmt.fracWidth : ℤ) + 2)))
      {x : Point} (hx : x ∈ strip.domain) (θ c : ℝ) :
      Absorbed Numerics.binaryRadix (Model.fexpOf fmt) rnd
        (c * (SelectedPrimary.commonContext B).base.angular n x) (c * w n (x, θ) 1) := by
    refine hW.absorbed_swirl (β := Numerics.binaryRadix) (fexp := Model.fexpOf fmt)
      (p := (fmt.fracWidth : ℤ) + 1) (by positivity) (fun _ ↦ le_max_left _ _) rnd n ?_ hx θ c
    have e : (2 : ℝ) ^ (-((fmt.fracWidth : ℤ) + 1)) / 2 =
        (2 : ℝ) ^ (-((fmt.fracWidth : ℤ) + 2)) := by
      rw [show -((fmt.fracWidth : ℤ) + 2) = -((fmt.fracWidth : ℤ) + 1) - 1 by ring,
        zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0), div_eq_mul_inv]
    rw [bpow_binaryRadix, e]
    exact hR
  link

/-- The statement of `WaveSize.exists_band_absorbed_azimuthal` (the physical fields), word for word,
from the chart statement `WaveSize.IsWaveBound.exists_band_absorbed_swirl` with the common factor `c
= Q_n^(-A)`: at the chart point of a space-time point the base swirl and the seed oscillation are
`Q_n^A` times the azimuthal components of the two physical fields. -/
recovers WaveSize.exists_band_absorbed_azimuthal :=
  have link (B N0 : ℕ) (β : Numerics.Radix) {p : ℤ} (hp : 0 ≤ p) :
      ∃ n₀ : ℕ, ∀ (fexp : ℤ → ℤ) [ValidExp fexp], (∀ e, e - p ≤ fexp e) →
        ∀ (rnd : ℝ → ℤ) [ValidRndToNearest rnd] (n : ℕ), n₀ ≤ n →
        ∀ z : ProblemStatement.SpaceTime, chartPoint n z ∈ strip.domain →
          Absorbed β fexp rnd
            (CylindricalResidual.frame (-(z.2 1))
              (AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
                SelectedPrimary.upper B (z.1, CylindricalResidual.chart z.2)) 1)
            (CylindricalResidual.frame (-(z.2 1))
              (SpatialCurl.spatialCurl (InitialPhysicalData.potential B N0)
                (z.1, CylindricalResidual.chart z.2)) 1) := by
    obtain ⟨K, d, hW⟩ := exists_isWaveBound B N0
    obtain ⟨n₀, h⟩ := hW.exists_band_absorbed_swirl β hp
    refine ⟨n₀, fun fexp _ hfexp rnd _ n hn z hx ↦ ?_⟩
    obtain ⟨ht, hr⟩ := lt_one_and_pos_of_mem_strip hx
    have hQ : ChartScales.Q n ^ CoordinateAlgebra.A SelectedPrimary.h ≠ 0 :=
      (Real.rpow_pos_of_pos (ChartScales.Q_pos n) _).ne'
    -- the two chart components at the chart point are `Q_n^A` times the physical components
    have hb : (SelectedPrimary.commonContext B).base.angular n (chartPoint n z) = _ :=
      base_chartPoint B n ht hr 1
    have hw := seed_oscillation_chartPoint B N0 n ht hr
      ((BaseContextAssembly.nativeStrip_mem SelectedPrimary.nominal
        SelectedPrimary.standardRegion _).1 hx).1 1
    -- the chart statement at the chart point, the angle of the point and the factor `Q_n^(-A)`
    have h1 := h fexp hfexp rnd n hn (chartPoint n z) hx (z.2 1)
      (ChartScales.Q n ^ CoordinateAlgebra.A SelectedPrimary.h)⁻¹
    rwa [hb, hw, inv_mul_cancel_left₀ hQ, inv_mul_cancel_left₀ hQ] at h1
  link

/-- The statement of `StagePhysical.exists_absorbed_azimuthal` (the velocity of stage `J` at
space-time points), word for word, from the chart statement
`StageSize.exists_absorbed_perturbation_stage` with the common factor `c = Q_n^(-A)`: at the chart
point the base swirl and the perturbation of the state are `Q_n^A` times the azimuthal components of
the base velocity and of the velocity of stage `J` minus the base velocity. -/
recovers StagePhysical.exists_absorbed_azimuthal :=
  have link {B N0 : ℕ} (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (J : ℕ) :
      ∃ K : ℝ, 0 ≤ K ∧ ∃ d : ℕ, ∀ (β : Numerics.Radix) (fexp : ℤ → ℤ) [ValidExp fexp] (p : ℤ),
        0 ≤ p → (∀ e, e - p ≤ fexp e) → ∀ (rnd : ℝ → ℤ) [ValidRndToNearest rnd] (n : ℕ),
        SelectedCandidateConstruction.residualBand B N0 ≤ n →
        waveRatio SelectedPrimary.h K d n < bpow β (-p) / 2 →
        ∀ z : ProblemStatement.SpaceTime, chartPoint n z ∈ strip.domain →
          Absorbed β fexp rnd
            (CylindricalResidual.frame (-(z.2 1))
              (AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
                SelectedPrimary.upper B (z.1, CylindricalResidual.chart z.2)) 1)
            (CylindricalResidual.frame (-(z.2 1))
              (StageOscillation.velocity B N0 hN J (z.1, CylindricalResidual.chart z.2) -
                AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
                  SelectedPrimary.upper B (z.1, CylindricalResidual.chart z.2)) 1) := by
    obtain ⟨K, hK, d, h⟩ := StageSize.exists_absorbed_perturbation_stage (B := B) hN J
    refine ⟨K, hK, d, fun β fexp _ p hp hfexp rnd _ n hn hR z hx ↦ ?_⟩
    obtain ⟨ht, hr⟩ := lt_one_and_pos_of_mem_strip hx
    have hQ : ChartScales.Q n ^ CoordinateAlgebra.A SelectedPrimary.h ≠ 0 :=
      (Real.rpow_pos_of_pos (ChartScales.Q_pos n) _).ne'
    -- the base swirl at the chart point is `Q_n^A` times the azimuthal base velocity
    have hb : (SelectedPrimary.commonContext B).base.angular n (chartPoint n z) = _ :=
      base_chartPoint B n ht hr 1
    -- the chart statement at the chart point, the angle of the point and the factor `Q_n^(-A)`
    have h1 := h β fexp p hp hfexp rnd n ((StagePhysical.succ_le_residualBand B N0).trans hn) hR
      (chartPoint n z) hx (z.2 1) (ChartScales.Q n ^ CoordinateAlgebra.A SelectedPrimary.h)⁻¹
    rwa [hb, StagePhysical.perturbation_chartPoint hN J hn hx 1, inv_mul_cancel_left₀ hQ,
      inv_mul_cancel_left₀ hQ] at h1
  link

end Cases

end NavierStokes.Precision.Relations
