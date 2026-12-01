/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Quantitative.StageResidual
import Questions.NavierStokes

/-!
# The counts of the experiment "keep `N` correction cycles"

## Motivation

Question `truncation` (Hou's fourth question), thought experiment `truncate-cycles` (keep `N`
correction cycles): how many correction cycles make the bounds of the library for the residual
of a stage field, for its derivatives and for its moments finite or small?
`NavierStokes.StageResidual` proves, for the exponent `h` of the selected profile and above the
geometric threshold of the construction, that after `J` correction cycles the residual of the
stage field is at most `C q^e (1 + |log q|)^k` near the singular point, at times before one,
with `e = exponent h J = h J / 10 - (3/2 + 13 h / 10)`, and that its derivatives of order `m`,
jointly in time and space, are at most `C q^(jetExponent h J m)`; the constants depend on the
stage and on the order. The thought experiment quotes numbers that follow from these two
exponents by arithmetic. This module proves that arithmetic, with the exponent `h`, the number
of cycles and the order of the derivative as variables, and the numbers as corollaries.

## The idea

The exponent of the bound after `J` cycles is linear in the number of cycles: each cycle adds
`h / 10`. So `c` further cycles make up for a loss `s` in the exponent exactly when
`h c / 10 ≥ s`. The loss of one derivative, as the paper states it, then gives a number of
cycles per derivative. The exponent that the library proves for the derivatives of order `m`
loses an amount that is quadratic in `m`; its positivity gives a number of cycles for each
order. The hypothesis of the moment theorem of the library is a linear inequality in the order
`p` of the moment, which is solved for `p`. Each count is then evaluated at `h = 1/1000`. For
the derivatives a smaller `h` needs more cycles, so the count at `h = 1/1000` is a lower bound
for the `h` of the selected construction, which is at most `1/1000`.

## Main results

All statements are about the exponents of upper bounds. The exponents `exponent` and
`jetExponent` are those of `NavierStokes.StageResidual`.

* **general lemma** `NavierStokes.Experiments.Cycles.exponent_add`: for all real `h` and all `J`,
  `c`, `exponent h (J + c) = exponent h J + h c / 10`: one cycle gains `h / 10`.
* **general lemma** `NavierStokes.Experiments.Cycles.le_exponent_add_iff`: for `h > 0`, `c` further
  cycles make up for a loss `s` in the exponent if and only if `c ≥ 10 s / h`.
* **general lemma** `NavierStokes.Experiments.Cycles.timeLoss_iff`, `spaceLoss_iff`: for `h > 0` and
  the losses `1 + 3h/2` and `1/2 + h/2` per time and per space derivative (the losses (9.19) of the
  paper, which the library does not prove) this is `c ≥ 10 / h + 15` and `c ≥ 5 / h + 5`.
* **one example** `NavierStokes.Experiments.Cycles.timeLoss_thousandth`, `spaceLoss_thousandth`:
  at `h = 1/1000` these are `10015` and `5005` cycles.
* **general lemma** `NavierStokes.Experiments.Cycles.moment_iff`: for real `h`, `p` and a stage `J`
  with `exponent h J < 0`, the inequality `p · (-exponent h J) < 5/2 - h` (the hypothesis on the
  exponents in the moment theorems) holds if and only if `p < (5/2 - h) / (-exponent h J)`.
* **one example** `NavierStokes.Experiments.Cycles.moment_thousandth_iff`: at `h = 1/1000` and
  `J < 15013` this is `p < 2.499 / (1.5013 - 0.0001 J)`.
* **general lemma** `NavierStokes.Experiments.Cycles.moment_of_exponent_nonneg`: when
  `exponent h J ≥ 0` and `h < 5/2` the inequality holds for every `p ≥ 0` (at `h = 1/1000` from
  `J = 15013` on; at `J = 15013` the exponent is zero, which bounds the residual only up to powers
  of the logarithm).
* **general lemma** `NavierStokes.Experiments.Cycles.jet_count_le`, `lt_of_jetExponent_pos`: if
  `0 < h ≤ 1/1000` and `jetExponent h J m > 0`, then `J ≥ 25014 + 10000 m (m + 2) + 20 m`: that
  is `25014`, `55034`, `105054` for `m = 0, 1, 2`. The general form: if `0 < h ≤ h₀` and
  `jetExponent h J m > 0`, then `J > (25 + 10 m (m + 2)) / h₀ + 13 + 20 m`.
* **construction** `NavierStokes.Experiments.Cycles.selected_jet_count_le`: the same count for
  the `h` of the selected construction.
* **one example** `NavierStokes.Experiments.Cycles.jet_thousandth_iff`: at `h = 1/1000` the
  count is an equivalence.
* **one example** `NavierStokes.Experiments.Cycles.kappa_room`: `κ_s = (1/500) · (1/200)`: the
  loss exponent uses `0.2` percent of the room `κ_s ≤ 1/200` of the cycle.

## Relations

Earlier results used: `NavierStokes.StageResidual.exponent` and
`NavierStokes.StageResidual.jetExponent` (the exponents of the bounds for the stage residual
and for its derivatives), `NavierStokes.StageResidual.exponent_eq`,
`NavierStokes.StageResidual.jetExponent_pos_iff` (the exponent of order `m` is positive if and
only if `J > (25 + 10 m (m + 2)) / h + 13 + 20 m`) and `NavierStokes.ChartScales.kappa`.

Inside the module: `le_exponent_add_iff` follows from `exponent_add`. `timeLoss_iff` and
`spaceLoss_iff` are its cases for the two losses, and `timeLoss_thousandth`,
`spaceLoss_thousandth` are their cases `h = 1/1000`. `moment_thousandth_iff` is `moment_iff`
at `h = 1/1000`. `jet_count_le` is `lt_of_jetExponent_pos` with `h₀ = 1/1000`, and
`selected_jet_count_le` is `jet_count_le` for the `h` of the selected profile.
`jet_thousandth_iff` is `NavierStokes.StageResidual.jetExponent_pos_iff` at `h = 1/1000`; its
direction "only if" is also the case `h = 1/1000` of `jet_count_le`.

Related: the inequality of `moment_iff` is the hypothesis on the exponents of
`NavierStokes.StageResidual.stage_lintegral_residual_lt_top`, for the exponent `h` of the
selected profile, `p ≥ 0` and above the geometric threshold.
`NavierStokes.StageResidual.mul_neg_exponent_lt_iff` solves the same inequality for the number
of cycles. No module of the library imports this one.

## What stays open

These are counts for exponents of upper bounds. No lower bound of power type for a stage residual
is proved, so none of the counts is a necessary number of cycles for the force to be bounded or
to have bounded derivatives. `timeLoss_iff` and `spaceLoss_iff` are arithmetic on the losses
that the paper states; the library proves the bound with the loss of `jetExponent`, which is
quadratic in the order (`NavierStokes.StageResidual.jetExponent_pos_iff`).

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 9: the classes of the residual (9.18) and the losses of a derivative (9.19).
  Section 5: the expansion of the base flow (5.25).
-/

noncomputable section

namespace NavierStokes.Experiments.Cycles

open NavierStokes.StageResidual CorrectionInitialization

/-! ## The gain of a cycle -/

/-- **One cycle gains `h / 10`.** For all real `h` and all `J`, `c`:
`exponent h (J + c) = exponent h J + h c / 10`.

Why it matters: every count of this module is this linear law solved for the number of cycles.
Proof idea: `exponent h J = h J / 10 - (3/2 + 13 h / 10)` is affine in `J`
(`NavierStokes.StageResidual.exponent_eq`). -/
theorem exponent_add (h : ℝ) (J c : ℕ) :
    exponent h (J + c) = exponent h J + h * c / 10 := by
  rw [exponent_eq, exponent_eq]
  push_cast
  ring

/-- **The cycles that make up for a loss.** For `h > 0`, a real loss `s` and all `J`, `c`: the
exponent after `J + c` cycles is at least the exponent after `J` cycles plus `s` if and only if
`c ≥ 10 s / h`.

Why it matters: it turns a loss in the exponent, for instance the loss of one derivative, into
a number of further cycles.
Proof idea: `exponent_add`, then division by `h > 0`. -/
theorem le_exponent_add_iff {h : ℝ} (hh : 0 < h) (s : ℝ) (J c : ℕ) :
    exponent h J + s ≤ exponent h (J + c) ↔ 10 * s / h ≤ c := by
  rw [exponent_add, div_le_iff₀ hh]
  constructor <;> intro H <;> linarith

/-- **Cycles per time derivative, with the loss of the paper.** For `h > 0`: `c` further cycles
make up for the loss `1 + 3h/2` if and only if `c ≥ 10 / h + 15`.

Why it matters: it gives the number of further cycles per time derivative as a law in `h`; at
`h = 1/1000` it is `10015` (`timeLoss_thousandth`). The loss `1 + 3h/2` is the one that the
paper states in (9.19); the library does not prove it.
Proof idea: `le_exponent_add_iff` with the loss `s = 1 + 3h/2`. -/
@[answers truncation : lemma]
theorem timeLoss_iff {h : ℝ} (hh : 0 < h) (J c : ℕ) :
    exponent h J + (1 + 3 * h / 2) ≤ exponent h (J + c) ↔ 10 / h + 15 ≤ c := by
  rw [le_exponent_add_iff hh]
  have he : 10 * (1 + 3 * h / 2) / h = 10 / h + 15 := by
    field_simp
    ring
  rw [he]

/-- **Cycles per space derivative, with the loss of the paper.** For `h > 0`: `c` further cycles
make up for the loss `1/2 + h/2` if and only if `c ≥ 5 / h + 5`.

Why it matters: it gives the number of further cycles per space derivative as a law in `h`; at
`h = 1/1000` it is `5005` (`spaceLoss_thousandth`). The loss `1/2 + h/2` is the one that the
paper states in (9.19); the library does not prove it.
Proof idea: `le_exponent_add_iff` with the loss `s = 1/2 + h/2`. -/
theorem spaceLoss_iff {h : ℝ} (hh : 0 < h) (J c : ℕ) :
    exponent h J + (1 / 2 + h / 2) ≤ exponent h (J + c) ↔ 5 / h + 5 ≤ c := by
  rw [le_exponent_add_iff hh]
  have he : 10 * (1 / 2 + h / 2) / h = 5 / h + 5 := by
    field_simp
    ring
  rw [he]

/-- At `h = 1/1000`, in this exponent arithmetic, `c` further cycles make up for the loss
`1 + 3h/2` that the paper states for a time derivative if and only if `c ≥ 10015`.

Why it matters: it is the number of the experiment, as a corollary of the law in `h`.
Proof idea: `timeLoss_iff` at `h = 1/1000`, where `10 / h + 15 = 10015`. -/
theorem timeLoss_thousandth (J c : ℕ) :
    exponent (1 / 1000) J + (1 + 3 * (1 / 1000) / 2) ≤ exponent (1 / 1000) (J + c) ↔
      10015 ≤ c := by
  rw [timeLoss_iff (by norm_num)]
  have he : (10 : ℝ) / (1 / 1000) + 15 = ((10015 : ℕ) : ℝ) := by norm_num
  rw [he, Nat.cast_le]

/-- At `h = 1/1000`, in this exponent arithmetic, `c` further cycles make up for the loss
`1/2 + h/2` that the paper states for a space derivative if and only if `c ≥ 5005`.

Why it matters: it is the number of the experiment, as a corollary of the law in `h`.
Proof idea: `spaceLoss_iff` at `h = 1/1000`, where `5 / h + 5 = 5005`. -/
theorem spaceLoss_thousandth (J c : ℕ) :
    exponent (1 / 1000) J + (1 / 2 + (1 / 1000) / 2) ≤ exponent (1 / 1000) (J + c) ↔
      5005 ≤ c := by
  rw [spaceLoss_iff (by norm_num)]
  have he : (5 : ℝ) / (1 / 1000) + 5 = ((5005 : ℕ) : ℝ) := by norm_num
  rw [he, Nat.cast_le]

/-! ## The moments -/

/-- **The condition of the moment theorems, solved for the exponent `p`.** For real `h`, `p` and
a stage `J` with `exponent h J < 0`: `p · (-exponent h J) < 5/2 - h` if and only if
`p < (5/2 - h) / (-exponent h J)`. For the exponent `h` of the selected profile, `p ≥ 0` and
above the geometric threshold, the inequality on the left is the hypothesis on the exponents of
`NavierStokes.StageResidual.stage_lintegral_residual_lt_top`.

Why it matters: it gives the range of the orders `p` for which the library proves a finite
moment of the stage residual after `J` cycles. The range comes from an upper bound; a larger
`p` is not excluded.
Proof idea: division by the positive number `-exponent h J`. -/
@[answers truncation : lemma]
theorem moment_iff {h p : ℝ} {J : ℕ} (he : exponent h J < 0) :
    p * -exponent h J < 5 / 2 - h ↔ p < (5 / 2 - h) / -exponent h J := by
  rw [lt_div_iff₀ (by linarith)]

/-- **The moments at `h = 1/1000`.** For `J < 15013` cycles and real `p`:
`p · (-exponent (1/1000) J) < 5/2 - 1/1000` if and only if `p < 2.499 / (1.5013 - 0.0001 J)`.

Why it matters: it gives the range of the orders `p` of `moment_iff` in numbers.
Proof idea: `moment_iff`, with `-exponent (1/1000) J = 1.5013 - 0.0001 J`. -/
theorem moment_thousandth_iff {p : ℝ} {J : ℕ} (hJ : J < 15013) :
    p * -exponent (1 / 1000) J < 5 / 2 - 1 / 1000 ↔
      p < (2499 / 1000) / (15013 / 10000 - (J : ℝ) / 10000) := by
  have hJ' : (J : ℝ) < 15013 := by exact_mod_cast hJ
  have hneg : -exponent (1 / 1000) J = 15013 / 10000 - (J : ℝ) / 10000 := by
    rw [exponent_eq]
    ring
  have he : exponent (1 / 1000) J < 0 := by
    rw [exponent_eq]
    linarith
  rw [moment_iff he, hneg]
  norm_num

/-- **The moments when the exponent is not negative.** If `exponent h J ≥ 0` and `h < 5/2`, then
`p · (-exponent h J) < 5/2 - h` for every `p ≥ 0`.

Why it matters: from the stage at which the exponent is not negative on, the hypothesis of the
moment theorems holds for every order `p ≥ 0`, so `moment_iff` is needed only before it.
Proof idea: the left side is at most zero and the right side is positive. -/
theorem moment_of_exponent_nonneg {h p : ℝ} {J : ℕ} (he : 0 ≤ exponent h J) (hh : h < 5 / 2)
    (hp : 0 ≤ p) : p * -exponent h J < 5 / 2 - h := by
  nlinarith [mul_nonneg hp he]

/-! ## The derivatives -/

/-- **A smaller `h` needs more cycles, at every order.** If `0 < h ≤ h₀` and
`jetExponent h J m > 0`, then `J > (25 + 10 m (m + 2)) / h₀ + 13 + 20 m`.

Why it matters: the count at an upper bound `h₀` for `h` is a lower bound for the cycles at
`h`, so the exact `h` of the construction is not needed.
Proof idea: `NavierStokes.StageResidual.jetExponent_pos_iff` gives the count with `h`, and
`1 / h ≥ 1 / h₀`. -/
theorem lt_of_jetExponent_pos {h h₀ : ℝ} (hh : 0 < h) (hle : h ≤ h₀) {J m : ℕ}
    (hJ : 0 < jetExponent h J m) :
    (25 + 10 * (m : ℝ) * ((m : ℝ) + 2)) / h₀ + 13 + 20 * (m : ℝ) < J := by
  have h1 := (jetExponent_pos_iff hh J m).1 hJ
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h2 : (25 + 10 * (m : ℝ) * ((m : ℝ) + 2)) / h₀ ≤ (25 + 10 * (m : ℝ) * ((m : ℝ) + 2)) / h :=
    div_le_div_of_nonneg_left (by positivity) hh hle
  linarith

/-- **The count for the derivatives of order `m`.** If `0 < h ≤ 1/1000` and
`jetExponent h J m > 0`, then `J ≥ 25014 + 10000 m (m + 2) + 20 m`: `25014`, `55034` and
`105054` for `m = 0`, `1` and `2`.

Why it matters: for every `h ≤ 1/1000` the bound of the library for the derivatives of order
`m` has a positive exponent only after at least this many cycles. This is a count for the
exponent of an upper bound, not a necessary number of cycles for bounded derivatives.
Proof idea: `lt_of_jetExponent_pos` with `h₀ = 1/1000`, and the strict inequality between
natural numbers. -/
@[answers truncation : lemma]
theorem jet_count_le {h : ℝ} (hh : 0 < h) (hle : h ≤ 1 / 1000) {J m : ℕ}
    (hJ : 0 < jetExponent h J m) : 25014 + 10000 * m * (m + 2) + 20 * m ≤ J := by
  have h1 := lt_of_jetExponent_pos hh hle hJ
  have he : (25 + 10 * (m : ℝ) * ((m : ℝ) + 2)) / (1 / 1000) + 13 + 20 * (m : ℝ) =
      ((25013 + 10000 * m * (m + 2) + 20 * m : ℕ) : ℝ) := by
    push_cast
    ring
  rw [he, Nat.cast_lt] at h1
  omega

/-- **The count at `h = 1/1000`.** `jetExponent (1/1000) J m > 0` if and only if
`J ≥ 25014 + 10000 m (m + 2) + 20 m`.

Why it matters: at `h = 1/1000` the count of `jet_count_le` is exactly the condition for a
positive exponent.
Proof idea: `NavierStokes.StageResidual.jetExponent_pos_iff` at `h = 1/1000`. -/
theorem jet_thousandth_iff (J m : ℕ) :
    0 < jetExponent (1 / 1000) J m ↔ 25014 + 10000 * m * (m + 2) + 20 * m ≤ J := by
  rw [jetExponent_pos_iff (by norm_num)]
  have he : (25 + 10 * (m : ℝ) * ((m : ℝ) + 2)) / (1 / 1000) + 13 + 20 * (m : ℝ) =
      ((25013 + 10000 * m * (m + 2) + 20 * m : ℕ) : ℝ) := by
    push_cast
    ring
  rw [he, Nat.cast_lt]
  omega

/-- **The count for the selected construction.** If the exponent `jetExponent h J m` of the bound
for the derivatives of order `m` after `J` cycles is positive for the `h` of the selected
construction, then `J ≥ 25014 + 10000 m (m + 2) + 20 m`.

Why it matters: the count holds for the construction of Theorem 1.1 without the value of its
`h`.
Proof idea: `jet_count_le`, because the `h` of the selected profile is positive and at most
`1/1000`. -/
theorem selected_jet_count_le {J m : ℕ} (hJ : 0 < jetExponent SelectedPrimary.h J m) :
    25014 + 10000 * m * (m + 2) + 20 * m ≤ J :=
  jet_count_le SelectedPrimary.outgoing.data.h_pos SelectedPrimary.nominal.axis.small.h_le hJ

/-! ## The room of the loss exponent -/

/-- The loss exponent `κ_s = 10⁻⁵` is `1/500` of the bound `κ_s ≤ 1/200` that the cycle needs
(`ChartScales.kappa_small`): it uses `0.2` percent of that room.

Why it matters: it measures how far the loss exponent of the construction is from the bound
that a cycle needs.
Proof idea: a computation with `κ_s = 1/100000`. -/
theorem kappa_room : ChartScales.kappa = 1 / 500 * (1 / 200) := by
  norm_num [ChartScales.kappa]

end NavierStokes.Experiments.Cycles
