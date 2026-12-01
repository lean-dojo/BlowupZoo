/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/InductiveScheduledConstruction.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Induction.FirstStageAssembly
public import Euler.Torus.Induction.LaterStageAssembly

/-!
# The construction on a schedule: one sequence of stages for every large first frequency

Constants first, then a schedule of frequencies above them, then the waves one by one: in this order
the estimates of one step give the whole sequence of stages.
`TorusEuler.finiteTimeSingularity_of_uniformPhysicalEstimates`: if
`TorusEuler.UniformPhysicalEstimates` holds for a table with finitely many rows, then
`TorusEuler.FiniteTimeSingularity` holds, and the solution is the limit of these stages. Under the
same hypothesis and a rule for the schedule, `TorusEuler.exists_scheduledEulerConstruction` builds
the sequence as a
`TorusEuler.ScheduledEulerConstruction`, which keeps the wave, the expansion and the cutoff of every
step. `Euler.Torus.Induction.UniformStageEstimates` applies the first and
`Euler.Torus.Terminal.AuxiliaryAssembly` the second.

## Motivation

Theorem 7.1 of the paper (Section 7) says that for every sufficiently large first frequency `N`
there is one sequence of approximate solutions `U₀, U₁, U₂, …` with the properties (T1) to (T4).
In which order must the constants, the schedule of frequencies and the waves be chosen so that
such a sequence exists? This module makes these choices, and so it carries the existence part of
Theorem 7.1. It then hands the sequence to the limit theorem of Section 8, which reduces
Theorem 1.1 to the estimates of one step.

## The idea

The estimates of one step contain constants that depend on an order of differentiation and on the
depth of the expansion, and each frequency of the schedule must exceed the constants that are used
at its step. So the constants come first. The estimates are assumed in a uniform form: there is a
table of constants, fixed before any frequency, such that on every schedule that satisfies the
numerical inequalities of a step for this table, every selected wave has its expansion, truncated
in frequency, with all the bounds of the step. Then a schedule is chosen for this table, with a
threshold function that bounds its entries and with a large first frequency. On that schedule the
first wave is selected over the stationary shear and gives the first two stages. For every finite
sequence of steps that has been made, the next wave is selected over its last two stages, its
expansion is truncated, and this gives the next step. A rule that assigns a step to every finite
sequence of steps defines the whole sequence by recursion.

The record of the construction keeps, at every step, the selected wave, its expansion and its
frequency cutoff, with equations that identify them with the fields of the stage. So one physical
sequence retains the selected data behind every cutoff. The proof of the auxiliary theorem on
terminal smoothness needs this, because it estimates time derivatives of the same expansions.

## Main results

* **definition** `TorusEuler.ScheduledEulerConstruction`: for parameters `P`, the choices that fix
  one sequence: the lifetime bounds, an exponent `a` of the envelope radius, a constant of the
  seeds on the envelope, the first wave with its truncated expansion and the base made from them
  (`TorusEuler.ScheduledEulerBase`), and for every finite sequence of steps a later wave with its
  truncated expansion and the step made from them (`TorusEuler.ScheduledEulerStep`).
* **definition** `TorusEuler.ScheduledEulerConstruction.construction`: the construction in the
  sense of the induction (`TorusEuler.InductiveEulerConstruction`), which keeps only the base and
  the steps.
* **family** `TorusEuler.ScheduledEulerConstruction.stage_velocity_eq`,
  `TorusEuler.ScheduledEulerConstruction.stage_residual_eq` and
  `TorusEuler.ScheduledEulerConstruction.stage_oscillation_eq`: for every scheduled construction
  and every `n`, the velocity and the residual of the stage `n + 2` are those of the truncated
  field selected at the step `n`, and its oscillation is the oscillatory part of the expansion
  selected there.
* **definition** `TorusEuler.UniformPhysicalEstimates`: the proposition that the estimates of one
  step hold with constants fixed before the schedule. For every strength constant `C ≥ 2`, every
  envelope constant `Cenv ≥ 0` and every floor `aMin` there are a radius exponent `a ≥ aMin`,
  three exponents, a cutoff constant, a floor for the first frequency and a table of costs whose
  step entries are at least one, with two properties. On every schedule with first frequency at
  least the floor, with strength constant `C` and with the numerical budget of the step `0` for
  these numbers, every selection of a first wave has a truncated expansion with the bounds of
  `TorusEuler.ScheduledPhysicalStage`. The same holds for every selection of a later wave over the
  tip of a finite sequence of steps, with the budget of its step. In both cases the cutoff
  function is `TorusEuler.dyadicMultiplierCutoff`.
* **construction** `TorusEuler.exists_scheduledEulerConstruction`: assume the uniform estimates
  and a rule that gives, for each table of costs and each choice of the fixed numbers, a
  nondecreasing threshold function and, for every large `N`, a schedule with first frequency `N`
  that has the lifetime bounds, the numerical budget of every step and one more given property.
  Then there are an exponent `b`, a nondecreasing threshold function and a number `N₁` such that
  for every `N ≥ N₁` there are parameters with first frequency `N`, with strength constant
  `18 e³` and with that property, and a scheduled construction over them whose radius exponent is
  at least a given number.
* **construction** `TorusEuler.exists_scheduledEulerConstruction_of_uniformPhysicalEstimates`: the
  same from the uniform estimates alone, when the table has finitely many rows: the rule is the
  schedule whose threshold function is `TorusEuler.fixedOrderThreshold` of the table.
* **construction** `TorusEuler.finiteTimeSingularity_of_uniformPhysicalEstimates`: the uniform
  estimates imply `TorusEuler.FiniteTimeSingularity`. The solution is the limit of the stages of one
  scheduled construction.

## Relations

The module uses the two selections and the two assemblies of this folder:
`TorusEuler.exists_inductiveFirstWaveSelection_threshold` and
`TorusEuler.InductiveFirstWaveSelection.exists_base` for the first wave,
`TorusEuler.InductiveEulerTip.exists_selectedLaterInput_threshold` and
`TorusEuler.InductiveEulerTip.SelectedLaterInput.exists_inductiveEulerStep` for a later wave. The
schedule comes from `TorusEuler.InductiveEulerParameters.exists_of_inductiveStepCosts`
(`Euler.Torus.Induction.StepNumericalBudgets`), and the limit from
`TorusEuler.finiteTimeSingularity_of_inductiveEulerStages` (`Euler.Torus.Limit.InductiveStages`).

`TorusEuler.uniformPhysicalEstimates_of_laterPrimaryCosts`
(`Euler.Torus.Induction.UniformStageEstimates`) proves the uniform estimates, and
`TorusEuler.finiteTimeSingularity_of_laterPrimaryCosts` there is a corollary of
`finiteTimeSingularity_of_uniformPhysicalEstimates`. `TorusEuler.finiteTimeSingularity`
(`Euler.Torus.FiniteTimeSingularity`) is in turn a corollary of that theorem.
`TorusEuler.paperTheorem71`
(`Euler.Torus.Paper.SequenceStatements`) states Theorem 7.1 for the scheduled constructions of
`exists_scheduledEulerConstruction_of_uniformPhysicalEstimates`. The proof of the auxiliary
theorem (`Euler.Torus.Terminal.AuxiliaryAssembly`) applies `exists_scheduledEulerConstruction` to
a schedule whose threshold function also bounds the constants of the time derivatives. The
modules of the folder `Terminal/`, for example `Euler.Torus.Terminal.ScheduledStages`, read the
retained selections through `TorusEuler.ScheduledEulerConstruction.selectedStep` and the three
equations above.

## What stays open

The uniform estimates are a hypothesis of every theorem here. They are proved in
`Euler.Torus.Induction.UniformStageEstimates` from two estimates for the leading wave of a later
step, which `Euler.Torus.FiniteTimeSingularity` supplies. The numbers `b` and `N₁` and the threshold
function are not computed. The base and the steps are taken by the axiom of choice among those that
exist. So the theorems give a sequence for every `N ≥ N₁`, and they say nothing about its uniqueness
or about its dependence on `N`.
-/

@[expose] public section

namespace TorusEuler

open InductiveEulerParameters

noncomputable section

/-- The first selected hierarchy, its cutoff, and the certified base built from it. For parameters
`P` and a radius exponent `a` the record holds: the first wave over the stationary shear with its
expansion (`selected`); the truncation of that expansion with the bounds of one step (`stage`),
whose cutoff function is the fixed dyadic one; the base of the induction (`base`); and four
equations. They say that the velocity and the pressure of the stage `1` of the base are those of
the truncated field, that the stage `0` is the shear of the selection, and that the oscillation
of the first wave is the oscillatory part of the expansion.
`TorusEuler.ScheduledEulerConstruction` stores one such record, so that later modules can estimate
the same expansion again. -/
structure ScheduledEulerBase (P : InductiveEulerParameters) (a : ℕ) where
  selected : InductiveFirstWaveSelection P a
  stage : ScheduledPhysicalStage (activation := 0) selected.parent selected.approximation selected.properties a
  cutoff_symbol : stage.symbol = dyadicMultiplierCutoff
  base : InductiveEulerBase P
  velocity_eq : base.first.velocity = stage.cutoff.velocity
  pressure_eq : base.first.pressure = stage.cutoff.pressure
  parent_eq : base.stationary = selected.parent
  oscillation_eq : base.wave.oscillation = selected.approximation.oscillation

/-- The later selected hierarchy and the certified step at the exact preceding tip. A tip is two
consecutive stages, the wave between them and the next activation time. For a tip, an envelope
constant `Cenv` and a radius exponent `a` the record holds: the later wave over the tip with its
seed and its expansion (`selected`); the truncation of that expansion with the bounds of one step
(`stage`), with the fixed dyadic cutoff function; the step of the induction over the tip (`step`);
and three equations. They say that the velocity and the pressure of the new stage are those of the
truncated field, and that the oscillation of the new wave is the oscillatory part of the
expansion. -/
structure ScheduledEulerStep {P : InductiveEulerParameters} {n : ℕ}
    (tip : InductiveEulerTip P n) (Cenv : ℝ) (a : ℕ) where
  selected : tip.SelectedLaterInput Cenv a
  stage : ScheduledPhysicalStage tip.parent selected.approximation selected.properties a
  cutoff_symbol : stage.symbol = dyadicMultiplierCutoff
  step : InductiveEulerStep tip
  velocity_eq : step.child.velocity = stage.cutoff.velocity
  pressure_eq : step.child.pressure = stage.cutoff.pressure
  oscillation_eq : step.wave.oscillation = selected.approximation.oscillation

/-- The stage choices that determine one physical construction on the common schedule: the
lifetime bounds of the schedule, the exponent `a` of the envelope radius `D⁻ᵃ`, the envelope
constant of the later seeds, a scheduled base, and a rule that gives a scheduled step over the tip
of every finite sequence of steps. The sequence of stages is defined from it by recursion
(`TorusEuler.ScheduledEulerConstruction.construction`). This is the sequence whose existence
Theorem 7.1 asserts, kept together with the waves, the expansions and the cutoffs that made its
stages. The auxiliary theorem on terminal smoothness is stated for such a record, because its
proof estimates the same expansions once more. -/
structure ScheduledEulerConstruction (P : InductiveEulerParameters) where
  lifetime : P.LifetimeBounds
  radiusExponent : ℕ
  envelopeConstant : ℝ
  base : ScheduledEulerBase P radiusExponent
  successor : ∀ (n : ℕ) (tip : InductiveEulerTip P n),
    InductiveEulerPrefix P lifetime n tip → ScheduledEulerStep tip envelopeConstant radiusExponent

namespace ScheduledEulerConstruction

variable {P : InductiveEulerParameters} (c : ScheduledEulerConstruction P)

/-- The physical stage sequence uses the exact selected successors. This is the construction in
the sense of the induction that has the same lifetime bounds, the base of the scheduled base and,
over every finite sequence of steps, the step of the scheduled step. Its stages and waves are the
sequence of Theorem 7.1, and the limit theorem is applied to them. -/
def construction : InductiveEulerConstruction P :=
  ⟨c.lifetime, c.base.base, fun n tip prior => (c.successor n tip prior).step⟩

/-- The actual hierarchy used at the given prefix, with its physical fields retained. -/
def selectedStep (n : ℕ) : ScheduledEulerStep (c.construction.tip n) c.envelopeConstant c.radiusExponent :=
  c.successor n (c.construction.trace n).1 (c.construction.trace n).2

/-- The velocity of the stage `n + 2` of a scheduled construction is the truncated velocity of the
step selected at the index `n`. It is one of the equations that the scheduled step stores. The
module `Euler.Torus.Terminal.ScheduledStages` uses it to pass from a stage to the expansion and
the cutoff that made it, for the estimates of the time derivatives. -/
theorem stage_velocity_eq (n : ℕ) :
    (c.construction.stage (n + 2)).velocity = (c.selectedStep n).stage.cutoff.velocity :=
  (c.selectedStep n).velocity_eq

/-- The residual of the stage `n + 2` of a scheduled construction is the residual of the truncated
field of the step selected at the index `n`. Both are the residual of the momentum equation for
the same velocity and the same pressure, by the two equations that the scheduled step stores. It
is used with `stage_velocity_eq` in `Euler.Torus.Terminal.ScheduledStages`. -/
theorem stage_residual_eq (n : ℕ) :
    (c.construction.stage (n + 2)).residual = (c.selectedStep n).stage.cutoff.residual := by
  change momentumResidual _ (c.construction.stage (n + 2)).velocity
    (c.selectedStep n).step.child.pressure = _
  rw [c.stage_velocity_eq n, (c.selectedStep n).pressure_eq]
  rfl

/-- The oscillation that the limit argument records for the stage `n + 2` is the oscillatory part
of the expansion selected at the index `n`, before the frequency cutoff. It is the third equation
that the scheduled step stores, and it is used with `stage_velocity_eq` in
`Euler.Torus.Terminal.ScheduledStages`. -/
theorem stage_oscillation_eq (n : ℕ) :
    c.construction.stages.oscillation (n + 2) = (c.selectedStep n).selected.approximation.oscillation :=
  (c.selectedStep n).oscillation_eq

end ScheduledEulerConstruction

/-- Uniform physical estimates supply the cutoffs before the choice of the
common frequency and order schedule. The proposition says: for every strength constant `C ≥ 2`,
every envelope constant `Cenv ≥ 0` and every floor `aMin` there are a radius exponent `a ≥ aMin`,
exponents `p`, `r` and `power`, a cutoff constant, a floor for the first frequency and a table of
costs indexed by `ι` whose step entries are at least one, with the following two properties. If a
schedule `P` has its first frequency at least the floor, the strength constant `C` and the
numerical budget of the step `0` for these numbers, then every selection of a first wave on `P`
has a scheduled stage: its expansion, truncated in frequency, with all the bounds of the step. If
`P` has the budget of the step `n + 1` instead, the same holds for every selection of a later
wave over the tip of a finite sequence of `n` steps. In both cases the cutoff function is the
fixed dyadic one.

The order of the quantifiers is the point: the constants do not depend on the schedule, so a
schedule can be chosen afterwards whose frequencies exceed them. In the paper this is the role of
the nondecreasing function of (1.13), which bounds the fixed-order constants.
`TorusEuler.exists_scheduledEulerConstruction` takes this proposition as its hypothesis, and
`TorusEuler.uniformPhysicalEstimates_of_laterPrimaryCosts` proves it. -/
def UniformPhysicalEstimates (ι : Type*) : Prop :=
  ∀ (C Cenv : ℝ) (aMin : ℕ), 2 ≤ C → 0 ≤ Cenv →
    ∃ (a p r power : ℕ) (cutoffConstant initialFloor : ℝ) (cost : StepCosts ι),
      aMin ≤ a ∧ (∀ depth, 1 ≤ cost.step depth) ∧
      (∀ (P : InductiveEulerParameters), initialFloor ≤ P.frequency 0 →
        P.strengthConstant = C → P.StepNumericalBudget 0 a p r power cutoffConstant cost →
        ∀ d : InductiveFirstWaveSelection P a,
        ∃ s : ScheduledPhysicalStage (activation := 0) d.parent d.approximation d.properties a,
          s.symbol = dyadicMultiplierCutoff) ∧
      (∀ {P : InductiveEulerParameters} {n : ℕ} {h : P.LifetimeBounds}
        {tip : InductiveEulerTip P n}, InductiveEulerPrefix P h n tip →
        initialFloor ≤ P.frequency 0 → P.strengthConstant = C →
        P.StepNumericalBudget (n + 1) a p r power cutoffConstant cost →
        ∀ d : tip.SelectedLaterInput Cenv a,
        ∃ s : ScheduledPhysicalStage tip.parent d.approximation d.properties a,
          s.symbol = dyadicMultiplierCutoff)

set_option maxHeartbeats 1500000 in
/-- A schedule can also bound further fixed-order constants. Its output
still determines the same physical stages and cutoffs for every prefix.

Assume the uniform estimates and a rule `schedule` with this property: for every table of costs
with step entries at least one, all exponents `a`, `p`, `r` and `power`, every comparison constant
at least `240`, every strength constant at least `2`, every cutoff constant and every floor for
the first frequency, there are an exponent `b`, a nondecreasing threshold function and `N₁` such
that for every `N ≥ N₁` some schedule with these data has the first frequency `N`, above the floor
and above `e⁴`, the lifetime bounds, the numerical budget of every step and the property
`additional`. Then there are `b`, a nondecreasing threshold function and `N₁` such that for every
`N ≥ N₁` there are parameters `P` with first frequency `N ≥ N₀`, with strength constant `18 e³`
and with the property `additional`, and a scheduled construction over `P` whose radius exponent
is at least `radiusFloor`.

This is the existence part of Theorem 7.1. It is used for Theorem 1.1 and, with a property
`additional` that bounds further constants, for the auxiliary theorem. In the proof the strength
constant is fixed first; it fixes the comparison constant and the envelope constant of the later
waves. The uniform estimates then give the table of costs, and the rule gives the schedule. On
that schedule the first wave and, over every finite sequence of steps, the next wave are selected.
The estimates give their scheduled stages, and the two assembly theorems turn these into the base
and into the steps. -/
theorem exists_scheduledEulerConstruction {ι : Type*} (hEstimates : UniformPhysicalEstimates ι)
    (additional : ℕ → InductiveEulerParameters → Prop)
    (schedule : ∀ (cost : StepCosts ι) (a p r power comparison : ℕ)
      (strength cutoffConstant initialFloor : ℝ), 240 ≤ comparison → 2 ≤ strength →
      (∀ depth, 1 ≤ cost.step depth) →
      ∃ (b : ℕ) (threshold : ℕ → ℝ) (N₁ : ℝ), Monotone threshold ∧ ∀ N ≥ N₁,
        ∃ P : InductiveEulerParameters, P.exponentParameter = b ∧ P.threshold = threshold ∧
          P.frequency 0 = N ∧ P.comparisonConstant = comparison ∧
          P.strengthConstant = strength ∧ initialFloor ≤ P.frequency 0 ∧
          Real.exp 4 ≤ P.frequency 0 ∧ P.LifetimeBounds ∧
          (∀ i, P.StepNumericalBudget i a p r power cutoffConstant cost) ∧ additional a P)
    (N₀ : ℝ) (radiusFloor : ℕ) :
    ∃ (b : ℕ) (threshold : ℕ → ℝ) (N₁ : ℝ), Monotone threshold ∧ ∀ N ≥ N₁,
      ∃ (P : InductiveEulerParameters) (c : ScheduledEulerConstruction P),
        P.exponentParameter = b ∧ P.threshold = threshold ∧ P.frequency 0 = N ∧
          N₀ ≤ P.frequency 0 ∧ P.strengthConstant = 18 * Real.exp 3 ∧
          radiusFloor ≤ c.radiusExponent ∧ additional c.radiusExponent P := by
  let C : ℝ := 18 * Real.exp 3
  have hC : 2 ≤ C := by
    dsimp [C]
    linarith [Real.add_one_le_exp (3 : ℝ)]
  -- the thresholds and constants of the two selections, for the strength constant `18 e³`
  obtain ⟨NF, _, hFirst⟩ := exists_inductiveFirstWaveSelection_threshold
  obtain ⟨C₀, NS, Cenv, A, hC₀, _, hCenv, hA, hLater⟩ :=
    InductiveEulerTip.exists_selectedLaterInput_threshold C hC
  -- the table of costs and the fixed exponents, chosen before any schedule
  obtain ⟨a,p,r,power,cutoffConstant,NA,cost,ha,hΓ,hFirstEstimates,hLaterEstimates⟩ :=
    hEstimates C Cenv (max A radiusFloor) hC hCenv
  have ha₀ : A ≤ a := (le_max_left _ _).trans ha
  have ha₁ : radiusFloor ≤ a := (le_max_right _ _).trans ha
  -- a schedule for this table whose first frequency is above all the floors
  let init := max N₀ (max NF (max NS NA))
  obtain ⟨b, threshold, N₁, hMono, hSchedule⟩ :=
    schedule cost a p r power C₀ C cutoffConstant init hC₀ hC hΓ
  refine ⟨b, threshold, N₁, hMono, fun N hN => ?_⟩
  obtain ⟨P, hb, hThreshold, hFrequency, hCompare, hStrength, hInit, hLarge, hLife, hBudget, hAdditional⟩ :=
    hSchedule N hN
  have hNF : NF ≤ P.frequency 0 := (le_max_left _ _).trans ((le_max_right _ _).trans hInit)
  have hNS : NS ≤ P.frequency 0 :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hInit))
  have hNA : NA ≤ P.frequency 0 :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hInit))
  -- the base: the first wave, its scheduled stage and the first two stages
  have first : Nonempty (ScheduledEulerBase P a) := by
    obtain ⟨d⟩ := hFirst P hNF hLife a (hA.trans ha₀)
    obtain ⟨s, hSymbol⟩ := hFirstEstimates P hNA hStrength (hBudget 0) d
    obtain ⟨base, hVelocity, hPressure, hParent, hOscillation⟩ := d.exists_base hLife s
    exact ⟨⟨d, s, hSymbol, base, hVelocity, hPressure, hParent, hOscillation⟩⟩
  -- a step over every finite sequence of steps: the later wave, its scheduled stage, the new stage
  have later (n : ℕ) (tip : InductiveEulerTip P n) (pre : InductiveEulerPrefix P hLife n tip) :
      Nonempty (ScheduledEulerStep tip Cenv a) := by
    obtain ⟨d⟩ := hLater tip pre hNS hStrength hCompare a ha₀
    obtain ⟨s, hSymbol⟩ := hLaterEstimates pre hNA hStrength (hBudget (n + 1)) d
    obtain ⟨step, hVelocity, hPressure, hOscillation⟩ :=
      d.exists_inductiveEulerStep pre s hLarge (le_of_eq hStrength.symm)
    exact ⟨⟨d, s, hSymbol, step, hVelocity, hPressure, hOscillation⟩⟩
  exact ⟨P, ⟨hLife, a, Cenv, Classical.choice first, fun n tip pre => Classical.choice (later n tip pre)⟩,
    hb, hThreshold, hFrequency, (le_max_left _ _).trans hInit, hStrength, ha₁, hAdditional⟩

/-- The basic fixed-order costs are selected once for all sufficiently large initial frequencies.
If the uniform estimates hold for a table with finitely many rows, then for every number `N₀`
there are an exponent `b`, a nondecreasing threshold function and `N₁` such that for every
`N ≥ N₁` there are parameters `P` with this exponent and this threshold function, with first
frequency `N ≥ N₀` and with strength constant `18 e³`, and a scheduled construction over `P`.
This is the form of the existence part of Theorem 7.1 that the main theorem and the paper-facing
statement `TorusEuler.paperTheorem71` use. It is `TorusEuler.exists_scheduledEulerConstruction`
with no additional property, for the schedule of
`TorusEuler.InductiveEulerParameters.exists_of_inductiveStepCosts`: the exponent `b` is the
smallest one that the fixed powers allow, and the threshold function is the one that bounds the
table. -/
theorem exists_scheduledEulerConstruction_of_uniformPhysicalEstimates {ι : Type*} [Finite ι]
    (hEstimates : UniformPhysicalEstimates ι) (N₀ : ℝ) :
    ∃ (b : ℕ) (threshold : ℕ → ℝ) (N₁ : ℝ), Monotone threshold ∧ ∀ N ≥ N₁,
      ∃ (P : InductiveEulerParameters) (_c : ScheduledEulerConstruction P),
        P.exponentParameter = b ∧ P.threshold = threshold ∧ P.frequency 0 = N ∧ N₀ ≤ P.frequency 0 ∧
        P.strengthConstant = 18 * Real.exp 3 := by
  have := Fintype.ofFinite ι
  obtain ⟨b, threshold, N₁, hMono, hSchedule⟩ := exists_scheduledEulerConstruction hEstimates (fun _ _ => True) (by
    intro cost a p r power comparison strength cutoffConstant initialFloor hComparison hStrength hΓ
    let b := stepExponentFloor a p r power
    obtain ⟨N₁, hChoose⟩ := exists_of_inductiveStepCosts cost a p r power b comparison strength
      cutoffConstant initialFloor le_rfl hComparison hStrength hΓ
    refine ⟨b, fixedOrderThreshold b cost.table, N₁, fixedOrderThreshold_mono b cost.table, fun N hN => ?_⟩
    obtain ⟨Q, hb, hc, hs, hThreshold, hFreq, hFloor, hLarge, hLife, hBudget⟩ := hChoose N hN
    exact ⟨Q, hb, hThreshold, hFreq, hc, hs, hFloor, hLarge, hLife, hBudget, trivial⟩) N₀ 0
  refine ⟨b, threshold, N₁, hMono, fun N hN => ?_⟩
  obtain ⟨P, c, hb, hThreshold, hFreq, hFloor, hC, _, _⟩ := hSchedule N hN
  exact ⟨P, c, hb, hThreshold, hFreq, hFloor, hC⟩

/-- The physical stages with their basic numerical schedule prove the main theorem: if the uniform
estimates hold for a table with finitely many rows, then `TorusEuler.FiniteTimeSingularity` holds.
This reduces Theorem 1.1 to the estimates of one step, and
`TorusEuler.finiteTimeSingularity_of_laterPrimaryCosts` and `TorusEuler.finiteTimeSingularity` are
corollaries. The limit theorem
`TorusEuler.finiteTimeSingularity_of_inductiveEulerStages` asks for stages and central waves on a
schedule whose first frequency is above a fixed number. The scheduled construction with that number
as floor supplies them, and the solution is the limit of its stages. -/
theorem finiteTimeSingularity_of_uniformPhysicalEstimates {ι : Type*} [Finite ι]
    (hEstimates : UniformPhysicalEstimates ι) : FiniteTimeSingularity := by
  obtain ⟨N₀, hLimit⟩ := finiteTimeSingularity_of_inductiveEulerStages
  obtain ⟨_, _, N₁, _, hSchedule⟩ := exists_scheduledEulerConstruction_of_uniformPhysicalEstimates hEstimates N₀
  obtain ⟨P, c, _, _, _, hN, _⟩ := hSchedule N₁ le_rfl
  exact hLimit c.construction.stages c.construction.centralWaves hN

end

end TorusEuler
