/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.CrossRadialTable
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.RadialCheck
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.CoefficientSums

/-!
# The constants of the radial rule for the pairs of the functions `ψ̄_a` with a stored odd field

## Motivation

The rule of the ball for a pairing of `Q ψ̄_a`, the image of a retained odd eigenfunction under
the November `Q`, with a field of the stored odd layout has a remainder that is controlled by
bounds of the derivatives of orders `64` and `1` of the radial function of the pair on
`[0, 32]`. Two families of such pairings are used (Hou, Wang and Yang, arXiv:2509.25116v3,
Section 4.5.1): the cross matrix `X` of `Θ_s^v ≤ 33.6` (pp. 40 and 46) pairs `Q ψ̄_a` with the
25 odd inverse fields `Φ_b`, and the centres of (4.87) need the pairings with the stored
eigenfunction. For which stored fields are there bounds for which the remainder constant of
the rule with `40` panels of `32` nodes is at most `1 / (10^7 · 2^σ)`?

## The idea

Take a field with 300 radial modes, 150 columns and scale `22`, with data rows on a grid
`2^-D` (`FieldRows`) whose absolute numerators add up to at most `S` in every component (the
kernel check `stageAbsSumCheck`). The general bound
`Forcing.abs_iteratedDeriv_crossRadialFun_le_of_table` applies: the row budgets of the November
`Q` are the table `gramTable`, the modes of a retained odd eigenfunction have rates at most
`25/4` and the amplitude of `ψ̄_a` is at most `1030`. The field enters the base rate only
through its number of radial modes: `1/32 + 25/4 + 1/32 + 729/22 ≤ 1577955 / 40000`. So the two
kernel sums of `ExactCert/OddCross/RadialCheck.lean` serve every such field, and the
derivatives of orders `64` and `1` are at most `C · 1030 · 1.34 · 10^113` and `C · 1030 · 522`,
with `C = 2^-σ · 32 · 32 · (1210 / 2^11) · √2 · 2^10 · 3 · S / 2^D`. The remainder constant of
the rule is linear in `C`. For `S / 2^D ≤ 16` the constant is `C ≤ 42077799 / 2^σ`, and the
remainder constant is at most `4.3 · 10^-9 / 2^σ`. The 25 odd inverse fields have
`S / 2^D = 2^115 / 2^111 = 16`, and the stored eigenfunction has `2^126 / 2^127 = 1/2`.

## Main results

On the side of `Q` all statements are for one example, the November expansion and its 25
retained odd eigenfunctions. The scope words are for the stored field.

* `CrossRuleConstants B σ` (definition, a proposition; all stored odd fields `B` with 300 radial
  modes and 150 columns, all `σ`): for each of the 25 functions `ψ̄_a` the radial function of
  the pair with `B` has bounds of its derivatives of orders `64` and `1` on `[0, 32]` for which
  the remainder constant of the rule is at most `1 / (10^7 · 2^σ)`.
* `abs_iteratedDeriv_crossRadialFun_oddPsi_le` (all such fields of scale `22` with `FieldRows`
  and a passing check `stageAbsSumCheck wd S`, all `σ`, all `a`, all orders `n ≤ 64` with a
  natural-number check of the sum of order `n`): the bound of the derivative of order `n` of
  the radial function on `[0, 32]`.
* `cross_remainder_le` (all constants `C ≤ 42077799`): the remainder constant of the rule for
  the two numbers.
* `cross_rule_constants_of_rows` (all such fields with `S / 2^D ≤ 16`, all `σ`):
  `CrossRuleConstants B σ` holds.
* Two `example`s (all `σ`): the cases of the 25 odd inverse fields and of the stored
  eigenfunction.

## Relations

Uses `abs_iteratedDeriv_crossRadialFun_le_of_table` (`Exact/Forcing/CrossRadialTable.lean`),
`crossRadialConstant`, `crossTermConstant`, `crossTermConstant_nonneg`, `fieldRadialRate`
(`Exact/Forcing/CrossRadialSums.lean`), `crossRadialFun` (`Exact/Forcing/CrossRadial.lean`),
`oddCrossShiftWeight_64_le`,
`oddCrossShiftWeight_one_le` (`ExactCert/OddCross/RadialCheck.lean`), `gramTable_length`,
`gramBudgets_compensation` (`ExactCert/Forcing/GramBudget.lean`), `oddMode_rate_add_le`,
`oddPsi_gramAmplitude_le` (`Exact/Forcing/NovemberAmplitude.lean`), `stageAbsSumCheck`,
`sum_sum_abs_signedSlot_stageData_eq`, `stageAbsSum_le_of_stageAbsSumCheck`
(`Exact/OddFields/StageSound.lean`) and level 8's `sqrt_two_le_1415`
(`Ball/QGram/QFrameDerivs.lean`). The case of the inverse fields uses `fieldRows`
(`ExactCert/OddFields/Bounds.lean`), `fieldAbsSum_check`
(`ExactCert/OddFields/CoefficientSums.lean`) and `rawInverseOdd_scale`
(`Exact/Candidates/Inverse.lean`); the case of the eigenfunction uses `eigenFieldRows`
(`ExactCert/OddFields/EigenFields.lean`), `eigenAbsSum_check`
(`ExactCert/OddFields/CoefficientSums.lean`) and `rawEigenfunction_scale`
(`Exact/Candidates/Normalization.lean`). Level 8's twins for its data are
`abs_iteratedDeriv_velCrossRadial_le` and `velCross_remainder_le`
(`Determinant/VelBallRule.lean`). The rule for a block of stored odd fields,
`abs_integral_ball_crossBlock_sub_le` (`Exact/OddFields/BallBlockNode.lean`), uses
`cross_rule_constants_of_rows`; the rule of the cross matrix `X`
(`abs_integral_ball_oddCross_sub_le`, `Exact/OddFields/BallCrossNode.lean`) and the rule of the
block of the eigenfunction (`abs_integral_ball_eigenCross_sub_le`) are its instances.

## What stays open

Nothing in these statements. They are for fields with 300 radial modes: the two kernel sums
are at the base rate of 300 modes, and a field with more modes needs two more sums. The
condition `S / 2^D ≤ 16` is the value of the inverse fields; there the bounds are about
`5.8 · 10^123 / 2^σ` for the order `64` and `2.3 · 10^13 / 2^σ` for the order `1`, the rule
allows `1.37 · 10^125 / 2^σ` at the order `64`, and the remainder has a factor `23` of room.
For the stored eigenfunction the bounds are `1/32` of these (computed outside Lean with exact
fractions, not a proof).
-/

@[expose] public noncomputable section

open Real CAS.Numerics
open NavierStokes.Nonuniqueness.Ball (basisRadialRate oddMode oddRoot sqrt_two_le_1415)
open NavierStokes.Nonuniqueness.Exact.Forcing
open NavierStokes.SpectralProfile.Eigenpair
open NavierStokes.Nonuniqueness.Exact.OddFields

namespace NavierStokes.Nonuniqueness.Exact.November

/-- **The constants of the rule for the pairs of the 25 functions `ψ̄_a` with a stored field
`B`**, at the scale `2^-σ`, as a statement: for every `a` the derivatives of orders `64` and
`1` of the radial function of the November `Q`, the retained odd eigenfunction `ψ̄_a` and the
field `B` have bounds `B₆₄`, `D₁` on `[0, 32]` for which the remainder constant of the rule
with `40` panels of `32` nodes is at most `1 / (10^7 · 2^σ)`. The theorem
`cross_rule_constants_of_rows` proves it for the fields with data rows. -/
def CrossRuleConstants (B : CandidateCoefficients 300 150) (σ : ℕ) : Prop :=
  ∀ a : Fin 25, ∃ B₆₄ D₁ c : ℝ,
    (∀ x ∈ Set.Icc (0 : ℝ) 32, |iteratedDeriv 64 (crossRadialFun compensation
      (fun m : Fin 1260 ↦ (oddMode m).kind) (fun m : Fin 1260 ↦ (oddMode m).degree) oddRoot
      (fun m ↦ oddCoeff m a) B σ) x| ≤ B₆₄) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 32, |deriv (crossRadialFun compensation
      (fun m : Fin 1260 ↦ (oddMode m).kind) (fun m : Fin 1260 ↦ (oddMode m).degree) oddRoot
      (fun m ↦ oddCoeff m a) B σ) x| ≤ D₁) ∧
    40 * ((32 / 40 / 2 : ℝ) ^ 2 * D₁ * (1 / 10 ^ 29) +
      (32 / 40 / 2 : ℝ) ^ (2 * 32 + 1) * (B₆₄ / ((2 * 32).factorial : ℝ) * (17 / 10 ^ 20))) ≤ c ∧
    c ≤ 1 / (10 ^ 7 * 2 ^ σ)

/-- **The derivatives of the radial function of the pair of `ψ̄_a` with a stored odd field up
to the order `64`.** Let `B` be a field of the stored odd layout with 300 radial modes, 150
columns and scale `22`, with data rows on the grid `2^-D` whose absolute numerators pass the
check `stageAbsSumCheck wd S`. If `tableShiftNat gramTable 1577955 n ≤ N · 2^40 · 40000^n`
for an order `n ≤ 64`, then on `[0, 32]` the derivative of order `n` of the radial function of
the November `Q`, the retained odd eigenfunction `ψ̄_a` and the field `B` is at most
`crossRadialConstant 300 D S σ · 1030 · N`. It is
`abs_iteratedDeriv_crossRadialFun_le_of_table` with the table of the November `Q`, the rates
and the amplitude of `ψ̄_a`; the base rate `1577955 / 40000` depends on the field only through
its 300 radial modes. -/
theorem abs_iteratedDeriv_crossRadialFun_oddPsi_le {B : CandidateCoefficients 300 150}
    {D wd d S : ℕ} {rad sw : ℕ → ℕ} (hB : FieldRows B D wd d rad sw) (hs : B.scale = 22)
    (hS : stageAbsSumCheck wd S rad sw = true) (σ : ℕ) (a : Fin 25) {n N : ℕ} (hn : n ≤ 64)
    (hnat : tableShiftNat gramTable 1577955 n ≤ N * 2 ^ 40 * 40000 ^ n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 32) :
    |iteratedDeriv n (crossRadialFun compensation (fun m : Fin 1260 ↦ (oddMode m).kind)
        (fun m : Fin 1260 ↦ (oddMode m).degree) oddRoot (fun m ↦ oddCoeff m a) B σ) x| ≤
      crossRadialConstant 300 D (S : ℝ) σ * (1030 * (N : ℝ)) := by
  have hS' : ∀ c : Fin 3, ∑ l' : Fin 150, ∑ t : Fin (stageCount 300 c),
      |(signedSlot wd l' (stageData wd 300 rad sw c t) : ℝ)| ≤ (S : ℝ) :=
    fun c ↦ by
      rw [sum_sum_abs_signedSlot_stageData_eq]
      exact_mod_cast stageAbsSum_le_of_stageAbsSumCheck hS c
  have hρ : ∀ m : Fin 1260, basisRadialRate 32 (oddMode m).degree (oddRoot m) ≤ 25 / 4 :=
    fun m ↦ by
      have h := oddMode_rate_add_le m m
      linarith
  have hr : (1 : ℝ) / 32 + 25 / 4 + fieldRadialRate 300 ≤ ((1577955 : ℕ) : ℝ) / 40000 := by
    unfold fieldRadialRate
    norm_num
  exact abs_iteratedDeriv_crossRadialFun_le_of_table compensation
    (fun m : Fin 1260 ↦ (oddMode m).kind) (fun m : Fin 1260 ↦ (oddMode m).degree) oddRoot
    (fun m ↦ oddCoeff m a) hB hs σ hS' gramTable_length
    gramBudgets_compensation.row (by norm_num) hρ hr (oddPsi_gramAmplitude_le a) hn hnat hx

/-- **The remainder constant of the rule with `40` panels for the cross pairs.** For derivative
bounds `C · 1030 · 522` (order `1`) and `C · 1030 · 134 · 10^111` (order `64`) with
`C ≤ 42077799`, the remainder constant is at most `10^-7`. It is linear in `C`, and the value
at `C = 42077799` is a rational number. -/
theorem cross_remainder_le {C : ℝ} (hC : C ≤ 42077799) :
    40 * ((32 / 40 / 2 : ℝ) ^ 2 * (C * (1030 * 522)) * (1 / 10 ^ 29) +
      (32 / 40 / 2 : ℝ) ^ (2 * 32 + 1) * (C * (1030 * (134 * 10 ^ 111)) /
        ((2 * 32).factorial : ℝ) * (17 / 10 ^ 20))) ≤ 1 / 10 ^ 7 := by
  have hκ : (0 : ℝ) ≤ 40 * ((32 / 40 / 2 : ℝ) ^ 2 * (1030 * 522) * (1 / 10 ^ 29) +
      (32 / 40 / 2 : ℝ) ^ (2 * 32 + 1) * (1030 * (134 * 10 ^ 111) /
        ((2 * 32).factorial : ℝ) * (17 / 10 ^ 20))) := by positivity
  have hf : (2 * 32).factorial =
      126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000 :=
    rfl
  calc 40 * ((32 / 40 / 2 : ℝ) ^ 2 * (C * (1030 * 522)) * (1 / 10 ^ 29) +
        (32 / 40 / 2 : ℝ) ^ (2 * 32 + 1) * (C * (1030 * (134 * 10 ^ 111)) /
          ((2 * 32).factorial : ℝ) * (17 / 10 ^ 20)))
      = C * (40 * ((32 / 40 / 2 : ℝ) ^ 2 * (1030 * 522) * (1 / 10 ^ 29) +
        (32 / 40 / 2 : ℝ) ^ (2 * 32 + 1) * (1030 * (134 * 10 ^ 111) /
          ((2 * 32).factorial : ℝ) * (17 / 10 ^ 20)))) := by ring
    _ ≤ 42077799 * (40 * ((32 / 40 / 2 : ℝ) ^ 2 * (1030 * 522) * (1 / 10 ^ 29) +
        (32 / 40 / 2 : ℝ) ^ (2 * 32 + 1) * (1030 * (134 * 10 ^ 111) /
          ((2 * 32).factorial : ℝ) * (17 / 10 ^ 20)))) := mul_le_mul_of_nonneg_right hC hκ
    _ ≤ 1 / 10 ^ 7 := by
        rw [hf]
        norm_num

/-- **The constants of the rule for every stored odd field with data rows.** Let `B` be a
field of the stored odd layout with 300 radial modes, 150 columns and scale `22`, with data
rows on the grid `2^-D` whose absolute numerators pass the check `stageAbsSumCheck wd S`, and
let `S / 2^D ≤ 16`. Then `CrossRuleConstants B σ` holds for every `σ`: for each of the 25
functions `ψ̄_a` there are bounds of the derivatives of orders `64` and `1` of the radial
function of the pair on `[0, 32]` and a number `c ≤ 1 / (10^7 · 2^σ)` that bounds the remainder
constant of the rule with `40` panels of `32` nodes. The bounds are
`crossRadialConstant 300 D S σ` times `1030 · 134 · 10^111` and `1030 · 522`, from the two
kernel sums of `RadialCheck.lean`. The constant of the terms is
`crossTermConstant 300 · 3 S / 2^D`, at most `crossTermConstant 300 · 48 = 29736960 √2` and so
at most `42077799`, since `√2 ≤ 1.415`; the remainder is `cross_remainder_le`. -/
theorem cross_rule_constants_of_rows {B : CandidateCoefficients 300 150} {D wd d S : ℕ}
    {rad sw : ℕ → ℕ} (hB : FieldRows B D wd d rad sw) (hs : B.scale = 22)
    (hS : stageAbsSumCheck wd S rad sw = true) (hSD : (S : ℝ) / 2 ^ D ≤ 16) (σ : ℕ) :
    CrossRuleConstants B σ := by
  intro a
  have e64 : ((134 * 10 ^ 111 : ℕ) : ℝ) = 134 * 10 ^ 111 := by norm_num
  have e1 : ((522 : ℕ) : ℝ) = 522 := by norm_num
  have h64 : ∀ x ∈ Set.Icc (0 : ℝ) 32, |iteratedDeriv 64 (crossRadialFun compensation
      (fun m : Fin 1260 ↦ (oddMode m).kind) (fun m : Fin 1260 ↦ (oddMode m).degree) oddRoot
      (fun m ↦ oddCoeff m a) B σ) x| ≤
        crossRadialConstant 300 D (S : ℝ) σ * (1030 * (134 * 10 ^ 111)) := fun x hx ↦ by
    have h := abs_iteratedDeriv_crossRadialFun_oddPsi_le hB hs hS σ a (le_refl 64)
      oddCrossShiftWeight_64_le hx
    rw [e64] at h
    exact h
  have h1 : ∀ x ∈ Set.Icc (0 : ℝ) 32, |deriv (crossRadialFun compensation
      (fun m : Fin 1260 ↦ (oddMode m).kind) (fun m : Fin 1260 ↦ (oddMode m).degree) oddRoot
      (fun m ↦ oddCoeff m a) B σ) x| ≤
        crossRadialConstant 300 D (S : ℝ) σ * (1030 * 522) := fun x hx ↦ by
    have h := abs_iteratedDeriv_crossRadialFun_oddPsi_le hB hs hS σ a (by norm_num : 1 ≤ 64)
      oddCrossShiftWeight_one_le hx
    rw [iteratedDeriv_one, e1] at h
    exact h
  have hC : crossTermConstant 300 * (3 * ((S : ℝ) / 2 ^ D)) ≤ 42077799 := by
    have e : crossTermConstant 300 * (3 * 16) = 29736960 * √2 := by
      unfold crossTermConstant
      push_cast
      ring
    have h2 : (29736960 : ℝ) * √2 ≤ 42077799 := by
      linarith [mul_le_mul_of_nonneg_left sqrt_two_le_1415 (by norm_num : (0 : ℝ) ≤ 29736960)]
    have hmono : crossTermConstant 300 * (3 * ((S : ℝ) / 2 ^ D)) ≤
        crossTermConstant 300 * (3 * 16) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSD (by norm_num : (0 : ℝ) ≤ 3))
        (crossTermConstant_nonneg 300)
    rw [e] at hmono
    exact hmono.trans h2
  have hrem := cross_remainder_le hC
  refine ⟨_, _, 1 / (10 ^ 7 * 2 ^ σ), h64, h1, ?_, le_rfl⟩
  calc _ = 1 / 2 ^ σ * (40 * ((32 / 40 / 2 : ℝ) ^ 2 *
        (crossTermConstant 300 * (3 * ((S : ℝ) / 2 ^ D)) * (1030 * 522)) *
          (1 / 10 ^ 29) +
        (32 / 40 / 2 : ℝ) ^ (2 * 32 + 1) *
          (crossTermConstant 300 * (3 * ((S : ℝ) / 2 ^ D)) *
            (1030 * (134 * 10 ^ 111)) / ((2 * 32).factorial : ℝ) * (17 / 10 ^ 20)))) := by
        unfold crossRadialConstant
        ring
    _ ≤ 1 / 2 ^ σ * (1 / 10 ^ 7) := mul_le_mul_of_nonneg_left hrem (by positivity)
    _ = 1 / (10 ^ 7 * 2 ^ σ) := by ring

/-- The 25 odd inverse fields of the November data are cases of
`cross_rule_constants_of_rows`, at every scale `2^-σ`: their data rows are on the grid `2^-111`,
their absolute numerators add up to at most `2^115` in every component, and
`2^115 / 2^111 = 16`. These are the constants of the rule for the cross matrix `X`. -/
example (σ : ℕ) (b : Fin 25) : CrossRuleConstants (rawInverseOdd b) σ :=
  cross_rule_constants_of_rows (fieldRows b) (rawInverseOdd_scale b)
    (fieldAbsSum_check b b.isLt) (by norm_num) σ

/-- The stored eigenfunction is a case of `cross_rule_constants_of_rows` too: its data rows are
on the grid `2^-127` and its absolute numerators add up to at most `2^126` in every component,
so `S / 2^D = 1/2`. -/
example (σ : ℕ) : CrossRuleConstants rawEigenfunction σ :=
  cross_rule_constants_of_rows eigenFieldRows rawEigenfunction_scale eigenAbsSum_check
    (by norm_num) σ

end NavierStokes.Nonuniqueness.Exact.November
