/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/InductiveStepNumericalBudgets.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Induction.ParameterSelection

/-!
# The numerical inequalities of one step, and a schedule that satisfies them at every step

One step uses twenty-eight inequalities between constants and powers of the frequencies, listed in
`TorusEuler.InductiveEulerParameters.StepNumericalBudget`.
`TorusEuler.InductiveEulerParameters.exists_of_inductiveStepCosts`: for every table of costs with
step entries at least one there is `N₁` such that every `N ≥ N₁` is the first frequency of a
schedule with this budget at every step. The table has finitely many analytic rows, and the exponent
parameter `b` is at least `TorusEuler.InductiveEulerParameters.stepExponentFloor`.
`Euler.Torus.Induction.ScheduledConstruction` and `Euler.Torus.Terminal.ScheduleCosts` use it.

## Motivation

The proof of Theorem 7.1 of the paper uses many inequalities between a constant of an estimate
and powers of the frequencies, each valid once the first frequency `N` is large: the bound (7.8)
for the constant of a step, the rates in (7.11) and (7.12), the depth (7.2) and the orders that
it reserves. The paper covers them by the function of (1.13), which bounds the fixed-order
constants at orders and depths up to `7 K(s)` (Section 1.5 and Section 7.1). Which inequalities
does one step use, and is there a schedule (1.14) that satisfies all of them at every step? This
module lists them in one record and constructs the schedule.

## The idea

The constants of the estimates are given as tables indexed by an order of differentiation and by
the depth of the expansion: rows of analytic constants, a row for the tail of the frequency
cutoff, a row for the constant of a step and a row for the mean. The threshold function of the
schedule is built from these tables: its value at `s` is the larger of the sum of the absolute
values of all entries with order and depth at most `7 K(s)` and of `exp (4 K(s + 1)³)`, which
gives the lower bound (1.13). The rule (1.14) for the orders gives `threshold q_{i+2} ≤ λ_i`.
The depth of the step from the stage `i` is `P = 6 K(q_{i+2})`, so `P + 1 ≤ 7 K(q_{i+2})`, and
every entry that the step uses is at most `μ = λ_i`. An analytic row is entered in the table as
a sum over the orders up to `m + 3 P`, because the induction over the levels of the expansion
uses that many orders above `m`.

The remaining inequalities compare powers. With `D = μ⁹` and `λ = μ^K`, `K = 320 b (q + 1)`, a
constant at most `μ` times `D^b` is at most `μ^(10b) ≤ λ^(1/32)`, which is (7.8); the same
computation with other exponents gives the rates for the mean, for the size of the wave and of
the parent at the order of the depth, for the Fourier tail (7.12) and for the residual (7.11).
They hold when the exponent parameter `b` is above a floor that is fixed by the exponents of the
estimates: the exponent `a` of the envelope radius, the exponent of the bounds on the pulled-back
profile, the exponent `r` of the loss of the recurrence and one more absolute exponent. The first
frequency must be at least `e⁴`, at least a constant of the cutoff, and above the threshold of
the lifetime bounds. These are the numerical bounds for the construction of the stages on the
prescribed schedule of frequencies.

## Main results

* **definition** `TorusEuler.InductiveEulerParameters.stepDepth`: the depth
  `P = 6 K(q_{i+2})` of the expansion in the step from the stage `i`, which is (7.2).
* **definition** `TorusEuler.InductiveEulerParameters.StepCosts`, with
  `TorusEuler.InductiveEulerParameters.StepCosts.table`: the constants of the estimates, and the
  finite family of tables indexed by an order and a depth that the threshold function bounds.
* **definition** `TorusEuler.InductiveEulerParameters.StepNumericalBudget`: the twenty-eight
  inequalities that the step from the stage `i` uses, for exponents `a`, `p`, `r`, an absolute
  exponent, a cutoff constant and a table of costs.
* **definition** `TorusEuler.InductiveEulerParameters.stepExponentFloor`: the least exponent
  parameter `b` that the four exponents allow.
* **family** `TorusEuler.InductiveEulerParameters.stepNumericalBudget_of_threshold`: for every
  schedule whose threshold function is `TorusEuler.fixedOrderThreshold` of the tables, whose
  exponent parameter is at least the floor, whose first frequency is at least
  `max 2 ((2 c)²)` for the cutoff constant `c`, and for a table whose step entries are at least
  one, the budget holds at every step `i`.
* **construction** `TorusEuler.InductiveEulerParameters.exists_of_inductiveStepCosts`: for every
  table of costs with finitely many analytic rows and step entries at least one, all exponents,
  every `b` at least the floor, every comparison constant at least `240`, every strength constant
  at least `2`, every cutoff constant and every floor for the first frequency, there is `N₁` such
  that for every `N ≥ N₁` a schedule exists with these constants, with the threshold function of
  the tables, with first frequency `N`, which is at least the floor and at least `e⁴`, with the
  lifetime bounds and with the budget at every step.

## Relations

The schedule itself is constructed by
`TorusEuler.InductiveEulerParameters.exists_of_fixedOrderCosts`
(`Euler.Torus.Induction.ParameterSelection`). The power inequalities are lemmas of
`Euler.Torus.Schedule.ThresholdSelection` and `Euler.Torus.Schedule.InductionBudget`, for example
`TorusEuler.frequencySchedule_step_constant_budget` for (7.8) and
`TorusEuler.frequencySchedule_residual_budget` for (7.11), and
`TorusEuler.frequencySchedule_tail_absorption` (`Euler.Torus.Schedule.FrequencyLattice`) for
(7.12).

The budget is a hypothesis of the estimates of one step: of
`TorusEuler.ScheduledPhysicalStage.of_actual_readout`, of the modules
`Euler.Torus.Induction.StageVelocityBounds` and `Euler.Torus.Induction.StageResidualBounds`, and
of `TorusEuler.UniformPhysicalEstimates`. The theorem `exists_of_inductiveStepCosts` gives the
schedule in `TorusEuler.exists_scheduledEulerConstruction_of_uniformPhysicalEstimates`
(`Euler.Torus.Induction.ScheduledConstruction`). The proof of the auxiliary theorem uses a
variant with more rows in the table,
`TorusEuler.InductiveEulerParameters.exists_of_inductiveStepCosts_withTerminal`
(`Euler.Torus.Terminal.ScheduleCosts`).

## What stays open

The module is arithmetic: it proves no estimate for a field. The table of costs is an input. It
is chosen in `Euler.Torus.Induction.UniformStageEstimates` from the constants of the estimates.
The number `N₁` is not computed. The record is a list of what the Lean proof uses, and several of
its fields are consequences of others or are simple facts kept for convenience.
-/

@[expose] public section

open Set

namespace TorusEuler.InductiveEulerParameters

noncomputable section

/-- The expansion depth in Theorem 7.1 for the step from stage `i`. In the notation of the paper
the step from `U_i` is the step `j = i + 1`, and the depth is `P = 6 K_{j+1}` of (7.2), with
`K_{j+1} = K(q_{i+2})`. With this depth the remainder of the expansion has the factor
`λ_{i+1}^(-2P/3) = λ_{i+2}⁻⁴`. Every expansion of the induction is taken at this depth. -/
def stepDepth (P : InductiveEulerParameters) (i : ℕ) : ℕ :=
  6 * frequencyExponent P.exponentParameter (P.order (i + 2))

/-- Fixed-order constants supplied by the analytic estimates. The record holds the constants that
the threshold function of the schedule must bound, as functions of an order of differentiation
and of the depth of the expansion: a family `analytic` of rows indexed by `ι`, each a function of
an order and a depth; `cutoffTail`, the constant of the tail of the frequency cutoff at a depth;
`step`, the constant `Γ` of a step at a depth; and `mean`, the constant of the bound for the mean
at an order and a depth. In the paper these are the fixed-order constants that the function of
(1.13) bounds. They are chosen before the schedule. -/
structure StepCosts (ι : Type*) where
  analytic : ι → ℕ → ℕ → ℝ
  cutoffTail : ℕ → ℝ
  step : ℕ → ℝ
  mean : ℕ → ℕ → ℝ

/-- The index set of the tables of a `StepCosts`: one index for each analytic row, and one index
each for the row of the cutoff tail, of the step constant and of the mean. It is finite when `ι`
is. -/
inductive StepCostIndex (ι : Type*)
  | analytic (j : ι)
  | cutoffTail
  | step
  | mean
  deriving Fintype

/-- A requested order of `m` reserves the analytic constants through
`m + 3 * p` at expansion depth `p`. The definition turns a `StepCosts` into a finite family of
tables indexed by an order `m` and a depth `p`, which is the form that
`TorusEuler.fixedOrderThreshold` takes. For an analytic row the entry is the sum of the absolute
values of its constants at the orders `0` to `m + 3 p`; for the other rows it is the constant
itself. So a threshold that bounds the entry at `(m, p)` bounds every analytic constant up to the
order `m + 3 p`, which the bounds on the levels of an expansion of depth `p` use. -/
def StepCosts.table {ι : Type*} (cost : StepCosts ι) : StepCostIndex ι → ℕ → ℕ → ℝ
  | .analytic j, m, p => ∑ r ∈ Finset.range (m + 3 * p + 1), |cost.analytic j r p|
  | .cutoffTail, _, p => cost.cutoffTail p
  | .step, _, p => cost.step p
  | .mean, m, p => cost.mean m p

/-- The integer parameter can be fixed once the radius, profile loss,
recurrence loss and other absolute powers are chosen. -/
def stepExponentFloor (a p r absolutePower : ℕ) : ℕ :=
  max 1 (max absolutePower (max (max a 1 + (max a 1 + p) + 1) (6 * r)))

/-- Scale and constant inequalities for one scheduled physical step.
The analytic row bound includes the derivative reserve of the level induction.

For the step from the stage `i` of a schedule, exponents `a`, `p`, `r` and `absolutePower`, a
cutoff constant and a table `cost`, write `μ`, `λ` and `λ₊` for the frequencies of the indices
`i`, `i + 1` and `i + 2`, `D = μ⁹`, `b` for the exponent parameter of the schedule, and, as in
the paper, `P` for the depth of the step. The proposition is the conjunction of twenty-eight
inequalities, in five groups.
Sizes and orders: `μ ≥ 2`, `λ ≥ 2`, `λ ≤ λ₊`, the order does not decrease, `max 2 q ≤ P` for the
order `q` of the step, and `P + 1 ≤ 7 K` for the next exponent `K`.
Constants below the parent frequency: every analytic constant at the depth `P` and at an order
up to `(P + 1) + 3 P`, the tail constant, the step constant and the mean constants up to the
order `P + 1` are at most `μ`; and `max 2 ((2 c)²) ≤ λ₊` for the cutoff constant `c`.
Exponents: `a + 1`, `max a 1 + (max a 1 + p) + 1`, `6 r` and `absolutePower` are at most `b`.
Scales: `μ ≤ D`, and the envelope radius `D⁻ᵃ` and the phase width `λ^(-1/2)` are positive, the
radius at most one.
Rates, with `Γ` the step constant at the depth `P`: `Γ D^b ≤ λ^(1/32)`, which is (7.8);
`Γ D^b μ ≤ λ^(1/16)`; `Γ D^b λ^(-1/12) ≤ 1`, which is (5.43); `(Dʳ)⁶ λ^(-1/12) ≤ 1`, the
smallness condition of Theorem 5.6; the mean constant of the order `m ≤ q` times `D^(b(m+2))` is
at most `λ^(1/16)`; for every `C ≤ μ`, `C D^(b(P+2)) ≤ λ^((P+2)/32)` and
`C μ^(5(P+1)+1) ≤ λ^(P+2)`; `9 μ λ^(5(2-P) + 4(P+1)) ≤ λ₊⁻⁵`, which is (7.12); and
`2 λ^(2 + 1/16) λ₊⁻⁴ ≤ λ₊^(-7/2)`, which is (7.11).

The estimates of one step take this proposition as their hypothesis on the frequencies and the
constants. `TorusEuler.InductiveEulerParameters.stepNumericalBudget_of_threshold` proves it. -/
structure StepNumericalBudget {ι : Type*} (P : InductiveEulerParameters) (i : ℕ)
    (a p r absolutePower : ℕ) (cutoffConstant : ℝ) (cost : StepCosts ι) : Prop where
  parent_ge_two : 2 ≤ P.frequency i
  child_ge_two : 2 ≤ P.frequency (i + 1)
  child_le_next : P.frequency (i + 1) ≤ P.frequency (i + 2)
  order_le_next : P.order (i + 1) ≤ P.order (i + 2)
  order_le_depth : max 2 (P.order (i + 1)) ≤ P.stepDepth i
  depth_succ_le_threshold_order :
    P.stepDepth i + 1 ≤ 7 * frequencyExponent P.exponentParameter (P.order (i + 2))
  analytic_le : ∀ j m, m ≤ (P.stepDepth i + 1) + 3 * P.stepDepth i →
    |cost.analytic j m (P.stepDepth i)| ≤ P.frequency i
  cutoff_tail_le : cost.cutoffTail (P.stepDepth i) ≤ P.frequency i
  cutoff_large : max 2 ((2 * cutoffConstant) ^ (2 : ℕ)) ≤ P.frequency (i + 2)
  gamma_le : cost.step (P.stepDepth i) ≤ P.frequency i
  mean_le : ∀ m ≤ P.stepDepth i + 1, cost.mean m (P.stepDepth i) ≤ P.frequency i
  radius_exponent : a + 1 ≤ P.exponentParameter
  profile_exponent : max a 1 + (max a 1 + p) + 1 ≤ P.exponentParameter
  loss_exponent : 6 * r ≤ P.exponentParameter
  absolute_exponent : absolutePower ≤ P.exponentParameter
  coframe_dominates : P.frequency i ≤ P.frequency i ^ (9 : ℕ)
  radius_pos : 0 < (((P.frequency i ^ (9 : ℕ)) ^ a)⁻¹)
  radius_le_one : (((P.frequency i ^ (9 : ℕ)) ^ a)⁻¹) ≤ 1
  phase_width_pos : 0 < P.frequency (i + 1) ^ (-1 / 2 : ℝ)
  step_rate : cost.step (P.stepDepth i) * (P.frequency i ^ (9 : ℕ)) ^ P.exponentParameter ≤
    P.frequency (i + 1) ^ (1 / 32 : ℝ)
  step_rate_mul_parent :
    (cost.step (P.stepDepth i) * (P.frequency i ^ (9 : ℕ)) ^ P.exponentParameter) * P.frequency i ≤
      P.frequency (i + 1) ^ (1 / 16 : ℝ)
  flow_small : (cost.step (P.stepDepth i) * (P.frequency i ^ (9 : ℕ)) ^ P.exponentParameter) *
    P.frequency (i + 1) ^ (-1 / 12 : ℝ) ≤ 1
  recurrence_small : (((P.frequency i ^ (9 : ℕ)) ^ r) ^ (6 : ℕ)) *
    P.frequency (i + 1) ^ (-1 / 12 : ℝ) ≤ 1
  mean_rate : ∀ m ≤ P.order (i + 1),
    cost.mean m (P.stepDepth i) * (P.frequency i ^ (9 : ℕ)) ^ (P.exponentParameter * (m + 2)) ≤
      P.frequency (i + 1) ^ (1 / 16 : ℝ)
  full_wave_rate : ∀ C ≤ P.frequency i,
    C * (P.frequency i ^ (9 : ℕ)) ^ (P.exponentParameter * (P.stepDepth i + 2)) ≤
      P.frequency (i + 1) ^ (((P.stepDepth i : ℝ) + 2) / 32)
  full_parent_rate : ∀ C ≤ P.frequency i,
    C * P.frequency i ^ (5 * (P.stepDepth i + 1) + 1) ≤
      P.frequency (i + 1) ^ (P.stepDepth i + 2)
  cutoff_tail_rate : 9 * P.frequency i * P.frequency (i + 1) ^
      (5 * (2 - (P.stepDepth i : ℝ)) + 4 * ((P.stepDepth i : ℝ) + 1)) ≤
    P.frequency (i + 2) ^ (-5 : ℝ)
  residual_rate : 2 * P.frequency (i + 1) ^ (2 + 1 / 16 : ℝ) *
      P.frequency (i + 2) ^ (-4 : ℝ) ≤ P.frequency (i + 2) ^ (-7 / 2 : ℝ)

private theorem stepSmall_of_rate {freq C : ℝ} (hf : 1 ≤ freq)
    (hC : C ≤ freq ^ (1 / 32 : ℝ)) : C * freq ^ (-1 / 12 : ℝ) ≤ 1 := by
  calc
    _ ≤ freq ^ (1 / 32 : ℝ) * freq ^ (-1 / 12 : ℝ) :=
      mul_le_mul_of_nonneg_right hC (by positivity)
    _ = freq ^ (-5 / 96 : ℝ) := by
      rw [← Real.rpow_add (zero_lt_one.trans_le hf)]
      norm_num
    _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hf (by norm_num)

set_option maxHeartbeats 1200000 in
/-- The stored order maximum gives the constants and powers for the same
scheduled step.

Statement: let `P` be a schedule and `cost` a table with finitely many analytic rows. Assume that
the threshold function of `P` is `fixedOrderThreshold P.exponentParameter cost.table`, that the
exponent parameter is at least `stepExponentFloor a p r absolutePower`, that
`max 2 ((2 * cutoffConstant) ^ 2) ≤ P.frequency 0`, and that every step entry of the table is at
least one. Then the numerical budget holds at every step `i`.

So a schedule whose threshold function is built from the table satisfies all the numerical
inequalities of the induction, and `exists_of_inductiveStepCosts` only has to produce such a
schedule. The proof has three parts. The rule for the orders gives
`threshold (P.order (i + 2)) ≤ P.frequency i`, and the depth plus one is at most seven times the
next exponent, so every entry of the table at this depth is at most the parent frequency. The
floor gives the four inequalities for the exponent parameter. The rates are the power
inequalities of `Euler.Torus.Schedule.ThresholdSelection` and
`Euler.Torus.Schedule.InductionBudget`, applied with the recurrence of the frequencies. -/
theorem stepNumericalBudget_of_threshold {ι : Type*} [Fintype ι]
    (P : InductiveEulerParameters) (cost : StepCosts ι) (cutoffConstant : ℝ)
    (hThreshold : P.threshold = fixedOrderThreshold P.exponentParameter cost.table)
    {a p r absolutePower : ℕ}
    (hb : stepExponentFloor a p r absolutePower ≤ P.exponentParameter)
    (hZero : max 2 ((2 * cutoffConstant) ^ (2 : ℕ)) ≤ P.frequency 0)
    (hGamma : ∀ depth, 1 ≤ cost.step depth) (i : ℕ) :
    P.StepNumericalBudget i a p r absolutePower cutoffConstant cost := by
  let b := P.exponentParameter
  let depth := P.stepDepth i
  let μ := P.frequency i
  let freq := P.frequency (i + 1)
  let D := μ ^ (9 : ℕ)
  -- the frequencies increase and are at least two
  have hInitial : 2 ≤ P.frequency 0 := (le_max_left _ _).trans hZero
  have hMono := frequencySchedule_frequency_mono b P.order P.frequency P.exponentParameter_ge
    (one_le_two.trans hInitial) P.frequency_step
  have hμ : 2 ≤ μ := hInitial.trans (hMono (Nat.zero_le i))
  have hfreq : 2 ≤ freq := hInitial.trans (hMono (Nat.zero_le _))
  have hμ₁ : 1 ≤ μ := one_le_two.trans hμ
  have hD : 1 ≤ D := one_le_pow₀ hμ₁
  -- the orders do not decrease, and the depth plus one is within the range of the threshold
  have hOrder := (frequencySchedule_order_steps P.threshold P.frequency P.order P.initial_order
    P.initial_threshold hMono P.order_maximum i).1
  have hOrderK : P.order (i + 2) + 1 ≤
      frequencyExponent P.exponentParameter (P.order (i + 2)) := by
    unfold frequencyExponent
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) P.exponentParameter_ge)
  have hDepth : max 2 (P.order (i + 1)) ≤ depth := by
    dsimp only [depth, stepDepth]
    exact max_le (by omega) (by omega)
  have hDepthThreshold : depth + 1 ≤
      7 * frequencyExponent P.exponentParameter (P.order (i + 2)) := by
    dsimp only [depth, stepDepth]
    omega
  -- every entry of the table at this depth is at most the parent frequency
  have hThresholdLe : fixedOrderThreshold b cost.table (P.order (i + 2)) ≤ μ := by
    rw [← hThreshold]
    exact (P.order_maximum i).1.2.2
  have hTable (j : StepCostIndex ι) (m : ℕ) (hm : m ≤ depth + 1) :
      |cost.table j m depth| ≤ μ :=
    (abs_fixedOrderCost_le_threshold b cost.table j (hm.trans hDepthThreshold)
      ((Nat.le_succ depth).trans hDepthThreshold)).trans hThresholdLe
  have hAnalytic (j : ι) (m : ℕ) (hm : m ≤ (depth + 1) + 3 * depth) :
      |cost.analytic j m depth| ≤ μ := by
    have h := hTable (.analytic j) (depth + 1) le_rfl
    change |(∑ n ∈ Finset.range (depth + 1 + 3 * depth + 1), |cost.analytic j n depth|)| ≤ μ at h
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h
    exact (Finset.single_le_sum (fun n _ => abs_nonneg (cost.analytic j n depth))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).trans h
  have hCutoff : cost.cutoffTail depth ≤ μ :=
    (le_abs_self _).trans (hTable .cutoffTail 0 (Nat.zero_le _))
  have hStep : cost.step depth ≤ μ := (le_abs_self _).trans (hTable .step 0 (Nat.zero_le _))
  have hMean (m : ℕ) (hm : m ≤ depth + 1) : cost.mean m depth ≤ μ :=
    (le_abs_self _).trans (hTable .mean m hm)
  -- the four inequalities for the exponent parameter, from the floor
  have hbProfile : max a 1 + (max a 1 + p) + 1 ≤ b :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hb))
  have hbRadius : a + 1 ≤ b := by
    have ha : a ≤ max a 1 := le_max_left _ _
    omega
  have hbLoss : 6 * r ≤ b :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hb))
  have hbAbsolute : absolutePower ≤ b :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  have hfStep : freq = μ ^ frequencyExponent b (P.order (i + 1)) := P.frequency_step i
  have hNextStep : P.frequency (i + 2) = freq ^ frequencyExponent b (P.order (i + 2)) :=
    P.frequency_step (i + 1)
  -- the rate (7.8) for the step constant, alone and times the parent frequency
  obtain ⟨hRate₁, hRate₂, hRate₃⟩ := frequencySchedule_step_constant_budget
    (q := P.order (i + 1)) P.exponentParameter_ge hμ₁ hStep
  rw [← hfStep] at hRate₂ hRate₃
  have hRate : cost.step depth * D ^ b ≤ freq ^ (1 / 32 : ℝ) := hRate₁.trans hRate₂
  have hLossBudget : (D ^ r) ^ (6 : ℕ) ≤ cost.step depth * D ^ b := by
    rw [← pow_mul, Nat.mul_comm r 6]
    exact (pow_le_pow_right₀ hD hbLoss).trans (le_mul_of_one_le_left (by positivity) (hGamma depth))
  refine
    { parent_ge_two := hμ
      child_ge_two := hfreq
      child_le_next := hMono (Nat.le_succ _)
      order_le_next := hOrder
      order_le_depth := hDepth
      depth_succ_le_threshold_order := hDepthThreshold
      analytic_le := hAnalytic
      cutoff_tail_le := hCutoff
      cutoff_large := hZero.trans (hMono (Nat.zero_le _))
      gamma_le := hStep
      mean_le := hMean
      radius_exponent := hbRadius
      profile_exponent := hbProfile
      loss_exponent := hbLoss
      absolute_exponent := hbAbsolute
      coframe_dominates := le_self_pow₀ hμ₁ (by decide)
      radius_pos := inv_pos.mpr (pow_pos (zero_lt_one.trans_le hD) a)
      radius_le_one := (inv_le_one₀ (pow_pos (zero_lt_one.trans_le hD) a)).mpr (one_le_pow₀ hD)
      phase_width_pos := Real.rpow_pos_of_pos (zero_lt_two.trans_le hfreq) _
      step_rate := hRate
      step_rate_mul_parent := hRate₃
      flow_small := stepSmall_of_rate (one_le_two.trans hfreq) hRate
      recurrence_small := stepSmall_of_rate (one_le_two.trans hfreq) (hLossBudget.trans hRate)
      mean_rate := ?_
      full_wave_rate := ?_
      full_parent_rate := ?_
      cutoff_tail_rate := ?_
      residual_rate := ?_ }
  -- the rate for the mean constants at the orders of the step
  · intro m hm
    rw [P.frequency_step i]
    exact frequencySchedule_lowOrder_mean_budget hμ₁
      (hMean m (hm.trans ((le_max_right _ _).trans (hDepth.trans (Nat.le_succ _)))))
      P.exponentParameter_ge hm
  -- the rates for the size of the wave and of the parent at the order of the depth
  · intro C hC
    rw [P.frequency_step i]
    exact frequencySchedule_fullOrder_wave_budget hμ₁ hC P.exponentParameter_ge
  · intro C hC
    rw [P.frequency_step i]
    exact frequencySchedule_fullOrder_parent_budget hμ₁ hC P.exponentParameter_ge
  -- the rate (7.12) for the Fourier tail
  · rw [P.frequency_step (i + 1), P.frequency_step i]
    exact frequencySchedule_tail_absorption hμ P.exponentParameter_ge
  -- the rate (7.11) for the residual
  · rw [hNextStep]
    exact frequencySchedule_residual_budget hfreq P.exponentParameter_ge

set_option maxHeartbeats 550000 in
/-- Choose an initial frequency for the given analytic constants and fixed
powers, with the frequency steps and order maxima of (1.14).

Statement: let `cost` be a table with finitely many analytic rows and step entries at least one,
let `b` be at least `stepExponentFloor a p r absolutePower`, let the comparison constant be at
least `240` and the strength constant at least `2`. Then there is `N₁` such that for every
`N ≥ N₁` there is a schedule `P` with the exponent parameter `b`, with these two constants, with
the threshold function `fixedOrderThreshold b cost.table`, with `P.frequency 0 = N`, at least
`initialFloor` and at least `e⁴`, with the lifetime bounds, and with the numerical budget at
every step.

This is the schedule of Theorem 7.1: one choice of the frequencies and orders on which all steps
close. `TorusEuler.exists_scheduledEulerConstruction_of_uniformPhysicalEstimates` uses it. The
proof takes the schedule of `exists_of_fixedOrderCosts` for the tables of `cost`, with a floor
for the first frequency that also contains `e⁴` and `max 2 ((2 * cutoffConstant) ^ 2)`, and
applies `stepNumericalBudget_of_threshold`. -/
theorem exists_of_inductiveStepCosts {ι : Type*} [Fintype ι]
    (cost : StepCosts ι) (a p r absolutePower b comparison : ℕ)
    (strength cutoffConstant initialFloor : ℝ)
    (hb : stepExponentFloor a p r absolutePower ≤ b)
    (hComparison : 240 ≤ comparison) (hStrength : 2 ≤ strength)
    (hGamma : ∀ depth, 1 ≤ cost.step depth) :
    ∃ N₁ : ℝ, ∀ N ≥ N₁, ∃ P : InductiveEulerParameters,
      P.exponentParameter = b ∧ P.comparisonConstant = comparison ∧ P.strengthConstant = strength ∧
      P.threshold = fixedOrderThreshold b cost.table ∧ P.frequency 0 = N ∧
      initialFloor ≤ P.frequency 0 ∧ Real.exp 4 ≤ P.frequency 0 ∧ P.LifetimeBounds ∧
      ∀ i, P.StepNumericalBudget i a p r absolutePower cutoffConstant cost := by
  let floor := max initialFloor (max (Real.exp 4) (max 2 ((2 * cutoffConstant) ^ (2 : ℕ))))
  have hbOne : 1 ≤ b := (le_max_left _ _).trans hb
  obtain ⟨N₁, hChoose⟩ := exists_of_fixedOrderCosts b comparison strength floor cost.table
    hbOne hComparison hStrength
  refine ⟨N₁, fun N hN => ?_⟩
  obtain ⟨P, hB, hComparisonP, hStrengthP, hThreshold, hInitial, hFloor, hLife, _⟩ := hChoose N hN
  refine ⟨P, hB, hComparisonP, hStrengthP, hThreshold, hInitial, (le_max_left _ _).trans hFloor,
    (le_max_left _ _).trans ((le_max_right _ _).trans hFloor), hLife, fun i => ?_⟩
  exact stepNumericalBudget_of_threshold P cost cutoffConstant (hThreshold.trans (by rw [hB]))
    (hb.trans hB.ge) ((le_max_right _ _).trans ((le_max_right _ _).trans hFloor)) hGamma i

end

end TorusEuler.InductiveEulerParameters
