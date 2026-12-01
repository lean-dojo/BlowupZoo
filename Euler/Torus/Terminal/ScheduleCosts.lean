/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalScheduleCosts.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Induction.StepNumericalBudgets

/-!
# The schedule of the auxiliary theorem and the absorption of powers of the parent frequency

One schedule can serve the main theorem and the time estimates, whose constants are added as rows to
its table. `TorusEuler.InductiveEulerParameters.exists_of_inductiveStepCosts_withTerminal`: every
large first frequency has a schedule that keeps the budget of each step and has
`|terminal j q m d| ≤ λ_i` whenever `q, d ≤ S` and `m ≤ S + reserve q d`, with `S = 7 K(q_{i+2})`.
`TorusEuler.InductiveEulerParameters.eventually_parentPolynomial_le_child_rpow` is the absorption:
on every schedule, `C λ_i^A ≤ λ_{i+1}^ε` for all large `i`, whatever `C`, `A` and `ε > 0`.
`Euler.Torus.Terminal.AuxiliaryAssembly` and `Euler.Torus.Terminal.GraphAbsorption` use them.

## Motivation

Section 1 of the auxiliary note on terminal smoothness chooses the function `ℬ` of
Subsection 1.5 of the paper so that `ℬ(s)` bounds, besides the constants of the main theorem,
the constants of the estimates for time derivatives at all orders and depths up to `7 K(s)`.
The schedule (1.14) of the paper is then defined with this function, and the note records the
consequence (1.1), `ℬ(q_{j+1}) ≤ λ_{j-1}`. Is there one schedule that serves the main theorem
and the time estimates together? This module constructs it. It also proves the facts about a
schedule that the note uses to absorb its old-parent polynomials: the exponents between
consecutive frequencies tend to infinity, so a fixed power of the parent frequency is
eventually below any positive power of the new frequency. The module serves the auxiliary
theorem on terminal smoothness.

## The idea

The schedule of the main theorem is built from a table of constants indexed by an order and a
depth: its threshold function at `s` bounds all entries with order and depth at most `7 K(s)`.
A family of constants of the time estimates depends on a time order `q`, a spatial order `n`
and a depth `d`. It is entered into the table as one more row: the entry at `(m, d)` is the sum
of the absolute values over `q ≤ m` and `n ≤ m + reserve q d`, where the reserve allows the
spatial order to exceed the time order by a fixed function. The threshold function of the
enlarged table is larger than the old one, so every inequality of the main theorem still holds,
and the rule (1.14) for the orders gives `threshold (q_{i+2}) ≤ λ_i`. Hence each new constant
with `q`, `d` at most `7 K(q_{i+2})` is at most `λ_i`, which is (1.1). For the absorption,
`λ_{i+1} = λ_i ^ K` with `K → ∞`: once `λ_i ≥ C` and `K ε ≥ 1 + A`,
`C λ_i^A ≤ λ_i^(1+A) ≤ λ_{i+1}^ε`.

## Main results

* **definition** `TorusEuler.InductiveEulerParameters.StepCosts.withTerminal`: the table of the
  main theorem with one more row for each family of constants of the time estimates.
* **construction** `TorusEuler.InductiveEulerParameters.exists_of_inductiveStepCosts_withTerminal`:
  for every table of costs with finitely many rows and step entries at least one, finitely many
  families `terminal` of further constants, a reserve, and the constants of
  `TorusEuler.InductiveEulerParameters.exists_of_inductiveStepCosts`, there is `N₁` such that for
  every `N ≥ N₁` a schedule exists with first frequency `N`, with the threshold function of the
  enlarged table, with the lifetime bounds and the numerical budget of every step for the
  original table, and with `|terminal j q m d| ≤ λ_i` whenever `q` and `d` are at most
  `S = 7 K(q_{i+2})` and `m ≤ S + reserve q d`.
* **lemma** `TorusEuler.InductiveEulerParameters.abs_terminalCost_le_withTerminalThreshold`: each
  new constant with `q`, `d` at most `7 K(s)` and `m ≤ 7 K(s) + reserve q d` is at most the
  threshold of the enlarged table at `s`.
* **family** `TorusEuler.InductiveEulerParameters.eventually_parentPolynomial_le_child_rpow` and
  `TorusEuler.InductiveEulerParameters.eventually_parentPolynomial_mul_child_rpow_le_one`: on
  every schedule, for all `C`, `A` and `ε > 0`, `C λ_i^A ≤ λ_{i+1}^ε` for all large `i`, and so
  `C λ_i^A λ_{i+1}^(-ε) ≤ 1`.
* **family** `TorusEuler.InductiveEulerParameters.terminal_slab_inv_le`: on every schedule with
  `λ₀ ≥ e`, the slab of the stage `i + 1` with a nonnegative activation time has length at least
  `λ_i^(-1/8)`.
* **family** `TorusEuler.InductiveEulerParameters.terminal_frequencyExponent_tendsto_atTop` and
  `TorusEuler.InductiveEulerParameters.eventually_terminalDerivativeReserve`: the exponents
  `K(q_{i+1})` tend to infinity, and for fixed `m` and `q` the numbers `m`, `q` and the depth of
  the step plus `q + 2` are at most `7 K(q_{i+2})` for all large `i`.

## Relations

The schedule is `TorusEuler.InductiveEulerParameters.exists_of_inductiveStepCosts`
(`Euler.Torus.Induction.StepNumericalBudgets`) applied to the enlarged table; the threshold
function is `TorusEuler.fixedOrderThreshold` (`Euler.Torus.Schedule.ThresholdSelection`), and
the growth of the frequencies and of the orders comes from `Euler.Torus.Schedule.Growth`. Later
use: `TorusEuler.auxiliaryTerminalSmoothness_of_localTimeStep` chooses the schedule with
`exists_of_inductiveStepCosts_withTerminal`, and its hypothesis
`TorusEuler.TerminalCostBounds` is the last conclusion of that theorem.
`TorusEuler.ScheduledEulerConstruction.terminalGraphStep_of_parentPowers` and
`TorusEuler.auxiliaryTerminalSmoothness` use the two absorption statements, and
`TorusEuler.ScheduledEulerConstruction.exists_scheduledMeanTimeBounds` uses `terminal_slab_inv_le`
for the cost of extracting a time derivative.

## What stays open

The module is arithmetic on a schedule and proves no estimate for a field. The families of
constants of the time estimates are inputs; they are produced in the other modules of this
folder and collected in `Euler.Torus.Terminal.AuxiliaryTerminalSmoothness`. The number `N₁` and
the indices from which the eventual statements hold are not computed.
-/

@[expose] public section

open Filter

namespace TorusEuler.InductiveEulerParameters

noncomputable section

/-- Add the auxiliary fixed-order costs to the threshold table. The three
arguments of each new cost are time order, spatial order, and depth. A
requested spatial order `m` can include a reserve depending on time order
and depth. In detail: the new table keeps the rows of `cost` and has one more analytic row for
each index `j` of the family `terminal`; its entry at the order `m` and the depth `d` is the sum
of `|terminal j q n d|` over the time orders `q ≤ m` and the spatial orders
`n ≤ m + reserve q d`. The rows for the cutoff tail, for the step and for the mean are those of
`cost`. The threshold function of this table is the function `ℬ` of Section 1 of the auxiliary
note; `exists_of_inductiveStepCosts_withTerminal` builds the schedule from it. -/
def StepCosts.withTerminal {ι κ : Type*} (cost : StepCosts ι)
    (terminal : κ → ℕ → ℕ → ℕ → ℝ) (reserve : ℕ → ℕ → ℕ) : StepCosts (ι ⊕ κ) where
  analytic
    | .inl j, m, d => cost.analytic j m d
    | .inr j, m, d => ∑ q ∈ Finset.range (m + 1),
        ∑ n ∈ Finset.range (m + reserve q d + 1), |terminal j q n d|
  cutoffTail := cost.cutoffTail
  step := cost.step
  mean := cost.mean

/-- The original physical estimates retain their numerical budget when
the frequency schedule uses the enlarged table: if the numerical budget of the step `i` holds
on a schedule for the table `cost.withTerminal terminal reserve`, then it holds for the table
`cost`. So the estimates of the main theorem remain available on the schedule of the auxiliary
theorem. The proof restricts the bound for the analytic rows to the old rows. -/
theorem StepNumericalBudget.of_withTerminal {ι κ : Type*} {P : InductiveEulerParameters}
    {i a p r power : ℕ} {cutoff : ℝ} {cost : StepCosts ι} {terminal : κ → ℕ → ℕ → ℕ → ℝ}
    {reserve : ℕ → ℕ → ℕ}
    (h : P.StepNumericalBudget i a p r power cutoff (cost.withTerminal terminal reserve)) :
    P.StepNumericalBudget i a p r power cutoff cost := by
  exact { h with analytic_le := fun j m hm => h.analytic_le (.inl j) m hm }

/-- The enlarged threshold bounds each auxiliary cost separately. In detail: for an exponent
parameter `b`, a table `cost`, a finite family `terminal` and a reserve, let
`S = 7 * frequencyExponent b s`. If `q ≤ S`, `d ≤ S` and `m ≤ S + reserve q d`, then
`|terminal j q m d|` is at most the value at `s` of the threshold function
`fixedOrderThreshold b` of the enlarged table. This is the property of the function `ℬ` that
Section 1 of the auxiliary note asks for; `exists_of_inductiveStepCosts_withTerminal` combines
it with `ℬ(q_{i+2}) ≤ λ_i`. The proof bounds the single term by the entry of the new row at the
order `S`, and that entry by the threshold. -/
theorem abs_terminalCost_le_withTerminalThreshold {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : ℕ) (cost : StepCosts ι) (terminal : κ → ℕ → ℕ → ℕ → ℝ)
    (reserve : ℕ → ℕ → ℕ) (j : κ) {s q m d : ℕ}
    (hq : q ≤ 7 * frequencyExponent b s)
    (hm : m ≤ 7 * frequencyExponent b s + reserve q d)
    (hd : d ≤ 7 * frequencyExponent b s) :
    |terminal j q m d| ≤ fixedOrderThreshold b (cost.withTerminal terminal reserve).table s := by
  let S := 7 * frequencyExponent b s
  let timeCost (n k : ℕ) := ∑ v ∈ Finset.range (n + reserve k d + 1), |terminal j k v d|
  let orderCost (n : ℕ) := ∑ k ∈ Finset.range (n + 1), timeCost n k
  have hTime (n k : ℕ) : 0 ≤ timeCost n k := Finset.sum_nonneg fun v _ => abs_nonneg _
  have hOrder (n : ℕ) : 0 ≤ orderCost n := Finset.sum_nonneg fun k _ => hTime n k
  have hTable := abs_fixedOrderCost_le_threshold b (cost.withTerminal terminal reserve).table
    (.analytic (.inr j)) (m := S) (p := d) le_rfl hd
  change |(∑ n ∈ Finset.range (S + 3 * d + 1), |orderCost n|)| ≤ _ at hTable
  rw [abs_of_nonneg (Finset.sum_nonneg fun n _ => abs_nonneg (orderCost n))] at hTable
  calc
    |terminal j q m d| ≤ timeCost S q :=
      Finset.single_le_sum (fun v _ => abs_nonneg (terminal j q v d))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    _ ≤ orderCost S := Finset.single_le_sum (fun k _ => hTime S k)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hq))
    _ = |orderCost S| := (abs_of_nonneg (hOrder S)).symm
    _ ≤ ∑ n ∈ Finset.range (S + 3 * d + 1), |orderCost n| :=
      Finset.single_le_sum (fun n _ => abs_nonneg (orderCost n)) (Finset.mem_range.mpr (by omega))
    _ ≤ _ := hTable

/-- Choose the threshold before the initial frequency, with the physical
and auxiliary constants controlled at every step of the same schedule. In detail: let `cost` be
a table of costs with finitely many analytic rows and step entries at least one, `terminal` a
finite family of further constants, `reserve` a function, `b` an exponent parameter at least
`stepExponentFloor a p r power`, `comparison ≥ 240` and `strength ≥ 2`. Then there is `N₁` such
that for every `N ≥ N₁` there is a schedule `P` with these constants, whose threshold function
is `fixedOrderThreshold b` of the enlarged table, with `P.frequency 0 = N` above the given floor
and above `e⁴`, with the lifetime bounds, with the numerical budget of every step for the
table `cost`, and such that for all `i`, `j`, `q`, `m`, `d`, with
`S = 7 * frequencyExponent b (P.order (i + 2))`: if `q ≤ S`, `m ≤ S + reserve q d` and `d ≤ S`,
then `|terminal j q m d| ≤ P.frequency i`.

This is the choice of the function `ℬ` in Section 1 of the auxiliary note, with its bound
(1.1), and it is an existence statement: the schedule is the one of the main theorem for a
larger table. `auxiliaryTerminalSmoothness_of_localTimeStep` uses it. The proof applies
`exists_of_inductiveStepCosts` to the enlarged table, removes the new rows from the budget by
`StepNumericalBudget.of_withTerminal`, and bounds the new constants by
`abs_terminalCost_le_withTerminalThreshold` and the rule for the orders. -/
theorem exists_of_inductiveStepCosts_withTerminal {ι κ : Type*} [Fintype ι] [Fintype κ]
    (cost : StepCosts ι) (terminal : κ → ℕ → ℕ → ℕ → ℝ) (reserve : ℕ → ℕ → ℕ)
    (a p r power b comparison : ℕ) (strength cutoffConstant initialFloor : ℝ)
    (hb : stepExponentFloor a p r power ≤ b) (hComparison : 240 ≤ comparison)
    (hStrength : 2 ≤ strength) (hGamma : ∀ depth, 1 ≤ cost.step depth) :
    ∃ N₁ : ℝ, ∀ N ≥ N₁, ∃ P : InductiveEulerParameters,
      P.exponentParameter = b ∧ P.comparisonConstant = comparison ∧ P.strengthConstant = strength ∧
      P.threshold = fixedOrderThreshold b (cost.withTerminal terminal reserve).table ∧
      P.frequency 0 = N ∧ initialFloor ≤ P.frequency 0 ∧ Real.exp 4 ≤ P.frequency 0 ∧
      P.LifetimeBounds ∧ (∀ i, P.StepNumericalBudget i a p r power cutoffConstant cost) ∧
      ∀ i j q m d, let S := 7 * frequencyExponent b (P.order (i + 2))
        q ≤ S → m ≤ S + reserve q d → d ≤ S → |terminal j q m d| ≤ P.frequency i := by
  obtain ⟨N₁, hChoose⟩ := exists_of_inductiveStepCosts (cost.withTerminal terminal reserve)
    a p r power b comparison strength cutoffConstant initialFloor hb hComparison hStrength hGamma
  refine ⟨N₁, fun N hN => ?_⟩
  obtain ⟨P, hB, hComparisonP, hStrengthP, hThreshold, hN', hFloor, hExp, hLife, hStep⟩ := hChoose N hN
  refine ⟨P, hB, hComparisonP, hStrengthP, hThreshold, hN', hFloor, hExp, hLife,
    fun i => (hStep i).of_withTerminal, ?_⟩
  intro i j q m d S hq hm hd
  have hThresholdLe : fixedOrderThreshold b (cost.withTerminal terminal reserve).table (P.order (i + 2))
      ≤ P.frequency i := by
    rw [← hThreshold]
    exact (P.order_maximum i).1.2.2
  exact (abs_terminalCost_le_withTerminalThreshold b cost terminal reserve j hq hm hd).trans hThresholdLe

/-- On every schedule the first frequency is larger than one, because it is at least the
threshold at `1`, whose logarithm is positive by the lower bound (1.13) of the paper. -/
theorem terminal_frequency_zero_gt_one (P : InductiveEulerParameters) : 1 < P.frequency 0 := by
  have hb : 0 < P.exponentParameter := P.exponentParameter_ge
  have hLog : 0 < Real.log (P.threshold 1) :=
    (show 0 < 4 * (frequencyExponent P.exponentParameter 2 : ℝ) ^ 3 by
      unfold frequencyExponent; positivity).trans_le (P.threshold_floor 1 le_rfl)
  exact ((Real.log_pos_iff (P.threshold_pos 1 le_rfl).le).1 hLog).trans_le P.initial_threshold

/-- On every schedule the frequencies `λ_i` are nondecreasing in `i`. -/
theorem terminal_frequency_mono (P : InductiveEulerParameters) : Monotone P.frequency :=
  frequencySchedule_frequency_mono P.exponentParameter P.order P.frequency P.exponentParameter_ge
    P.terminal_frequency_zero_gt_one.le P.frequency_step

/-- On every schedule the frequencies `λ_i` tend to infinity. -/
theorem terminal_frequency_tendsto_atTop (P : InductiveEulerParameters) :
    Tendsto P.frequency atTop atTop :=
  frequencySchedule_frequency_tendsto_atTop P.exponentParameter P.order P.frequency
    P.exponentParameter_ge P.terminal_frequency_zero_gt_one P.frequency_step

/-- On every schedule the orders `q_i` tend to infinity. This is part of Lemma 1.3 of the paper,
which the auxiliary note quotes in its Section 1. -/
theorem terminal_order_tendsto_atTop (P : InductiveEulerParameters) : Tendsto P.order atTop atTop :=
  frequencySchedule_order_tendsto_atTop P.threshold P.frequency P.order P.initial_order P.initial_threshold
    P.terminal_frequency_mono P.terminal_frequency_tendsto_atTop P.order_maximum

/-- The exponent separating two adjacent frequencies tends to infinity: on every schedule, the
exponent `K(q_{i+1})` with `λ_{i+1} = λ_i ^ K(q_{i+1})` tends to infinity with `i`. The auxiliary
note uses this each time it says that a statement holds for `j` large because `K_j → ∞`. The
proof uses that `K` is at least its argument and that the orders tend to infinity. -/
theorem terminal_frequencyExponent_tendsto_atTop (P : InductiveEulerParameters) :
    Tendsto (fun i : ℕ => frequencyExponent P.exponentParameter (P.order (i + 1))) atTop atTop := by
  refine tendsto_atTop_mono (fun i => ?_) ((tendsto_add_atTop_iff_nat 1).2 P.terminal_order_tendsto_atTop)
  have h := Nat.le_mul_of_pos_left (P.order (i + 1) + 1)
    (Nat.mul_pos (by decide : 0 < (320 : ℕ)) P.exponentParameter_ge)
  exact (Nat.le_succ _).trans h

/-- Every fixed temporal or spatial order fits the enlarged threshold
eventually, including time conversion at the full hierarchy depth. In detail: on every
schedule, for fixed `m` and `q` and for all large `i`, with `K = K(q_{i+2})`, the numbers `m` and
`q` are at most `7 * K`, and the depth `P.stepDepth i = 6 * K` of the step plus `q + 2` is at
most `7 * K`. So the constants of the time estimates at these orders are among those that the
threshold function bounds, as Section 2 of the auxiliary note requires for the orders up to
`P + q + 2`. `Euler.Torus.Terminal.GraphSchedule` uses it. The proof takes `i` so large that
`K ≥ max m (q + 2)`. -/
theorem eventually_terminalDerivativeReserve (P : InductiveEulerParameters) (m q : ℕ) :
    ∀ᶠ i : ℕ in atTop, let K := frequencyExponent P.exponentParameter (P.order (i + 2))
      m ≤ 7 * K ∧ q ≤ 7 * K ∧ P.stepDepth i + q + 2 ≤ 7 * K := by
  have hK : Tendsto (fun i : ℕ => frequencyExponent P.exponentParameter (P.order (i + 2))) atTop atTop :=
    (tendsto_add_atTop_iff_nat 1).2 P.terminal_frequencyExponent_tendsto_atTop
  filter_upwards [hK.eventually_ge_atTop (max m (q + 2))] with i hi
  intro K
  dsimp only [stepDepth]
  have hm := (le_max_left m (q + 2)).trans hi
  have hq := (le_max_right m (q + 2)).trans hi
  dsimp only [K]
  omega

/-- A fixed polynomial in the parent frequency is eventually bounded by
any prescribed positive power of the new frequency: on every schedule, for all real `C`, `A`
and every `ε > 0`, `C * λ_i ^ A ≤ λ_{i+1} ^ ε` for all large `i`. This is how the auxiliary note
absorbs an old-parent polynomial `C_q μ^(a_q)` into a small power of `λ = μ^(K_j)`;
`ScheduledEulerConstruction.terminalGraphStep_of_parentPowers` uses it. The proof takes `i` so
large that `λ_i ≥ C` and `K(q_{i+1}) * ε ≥ 1 + A`, and uses `λ_{i+1} = λ_i ^ K(q_{i+1})`. -/
theorem eventually_parentPolynomial_le_child_rpow (P : InductiveEulerParameters)
    (C A ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, C * P.frequency i ^ A ≤ P.frequency (i + 1) ^ ε := by
  obtain ⟨k, hk⟩ := exists_nat_ge ((1 + A) / ε)
  filter_upwards [P.terminal_frequency_tendsto_atTop.eventually_ge_atTop C,
    P.terminal_frequencyExponent_tendsto_atTop.eventually_ge_atTop k] with i hC hK
  let μ := P.frequency i
  let K := frequencyExponent P.exponentParameter (P.order (i + 1))
  have hμ : 1 ≤ μ := P.terminal_frequency_zero_gt_one.le.trans (P.terminal_frequency_mono (Nat.zero_le i))
  have hK' : (1 + A) / ε ≤ (K : ℝ) := hk.trans (by exact_mod_cast hK)
  have hExp : 1 + A ≤ (K : ℝ) * ε := (div_le_iff₀ hε).1 hK'
  calc
    C * μ ^ A ≤ μ * μ ^ A := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (zero_le_one.trans hμ) _)
    _ = μ ^ (1 + A) := by nth_rw 1 [← Real.rpow_one μ]; rw [← Real.rpow_add (zero_lt_one.trans_le hμ)]
    _ ≤ μ ^ ((K : ℝ) * ε) := Real.rpow_le_rpow_of_exponent_le hμ hExp
    _ = P.frequency (i + 1) ^ ε := by
      rw [P.frequency_step i, ← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hμ)]

/-- The adjacent-frequency separation absorbs a fixed parent polynomial
in the smallness conditions on the mixed recurrence: on every schedule, for all real `C`, `A`
and every `ε > 0`, `C * λ_i ^ A * λ_{i+1} ^ (-ε) ≤ 1` for all large `i`. With `ε = 1/12` this is
the condition `C_q μ^(a_q) λ^(-1/12) ≤ 1` under which the auxiliary note applies the proof of
Theorem 5.6 of the paper in the norms with time derivatives;
`TorusEuler.auxiliaryTerminalSmoothness` uses it. It is a corollary of
`eventually_parentPolynomial_le_child_rpow`. -/
theorem eventually_parentPolynomial_mul_child_rpow_le_one (P : InductiveEulerParameters)
    (C A ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, C * P.frequency i ^ A * P.frequency (i + 1) ^ (-ε) ≤ 1 := by
  filter_upwards [P.eventually_parentPolynomial_le_child_rpow C A ε hε] with i hCost
  have hF : 0 < P.frequency (i + 1) :=
    (zero_lt_one.trans P.terminal_frequency_zero_gt_one).trans_le (P.terminal_frequency_mono (Nat.zero_le _))
  calc
    _ ≤ P.frequency (i + 1) ^ ε * P.frequency (i + 1) ^ (-ε) :=
      mul_le_mul_of_nonneg_right hCost (Real.rpow_nonneg hF.le _)
    _ = 1 := by rw [← Real.rpow_add hF, add_neg_cancel, Real.rpow_zero]

/-- Extracting a time derivative from the scaled norms incurs at most
a fixed power of the parent frequency at each time order. The statement is the bound for the
length of the time slab behind this: on every schedule with `λ₀ ≥ e`, for every `i` and every
activation time `t ≥ 0`, the inverse of the length `P.slab (i + 1) t` of the slab of the stage
`i + 1` is at most `λ_i ^ (1/8)`. This is the inequality `S_j ≥ 2 τ_j ≥ μ^(-1/8)` of Section 2 of
the auxiliary note, so the cost `q! / T^q` of a time derivative is at most `q! μ^(q/8)`.
`ScheduledEulerConstruction.exists_scheduledMeanTimeBounds` uses it. The proof uses that the
slab is longer than twice the half length `λ_i^(-1/8) (4 log λ_{i+3})³` and that the logarithm
is at least one. -/
theorem terminal_slab_inv_le (P : InductiveEulerParameters)
    (hInitial : Real.exp 1 ≤ P.frequency 0) (i : ℕ) {activation : ℝ} (hActivation : 0 ≤ activation) :
    (P.slab (i + 1) activation)⁻¹ ≤ P.frequency i ^ (1 / 8 : ℝ) := by
  have hF : 0 < P.frequency i :=
    (zero_lt_one.trans P.terminal_frequency_zero_gt_one).trans_le (P.terminal_frequency_mono (Nat.zero_le _))
  have hLog : 1 ≤ Real.log (P.frequency (i + 3)) := by
    have h := Real.log_le_log (Real.exp_pos 1)
      (hInitial.trans (P.terminal_frequency_mono (Nat.zero_le (i + 3))))
    rwa [Real.log_exp] at h
  have hGain : 1 ≤ (4 * Real.log (P.frequency (i + 3))) ^ 3 := one_le_pow₀ (by linarith)
  have hHalf : P.frequency i ^ (-1 / 8 : ℝ) ≤ inductionHalfLength P.frequency i :=
    le_mul_of_one_le_right (Real.rpow_nonneg hF.le _) hGain
  have hSlab : P.frequency i ^ (-1 / 8 : ℝ) ≤ P.slab (i + 1) activation := by
    rw [P.slab_succ]
    linarith only [hActivation, hHalf, Real.rpow_nonneg hF.le (-1 / 8 : ℝ)]
  calc
    _ ≤ (P.frequency i ^ (-1 / 8 : ℝ))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hF _) hSlab
    _ = _ := by rw [← Real.rpow_neg hF.le]; norm_num

end

end TorusEuler.InductiveEulerParameters
