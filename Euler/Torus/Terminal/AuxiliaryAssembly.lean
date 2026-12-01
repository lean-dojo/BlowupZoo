/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalAuxiliaryAssembly.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Terminal.MixedStageLimits
public import Euler.Torus.Terminal.ScheduleCosts
public import Euler.Torus.Terminal.ScheduledStages
public import Euler.Torus.Terminal.SeeleyExtension
public import Euler.Torus.FiniteTimeSingularity

/-!
# The auxiliary theorem on terminal smoothness: its statement, and its reduction to one time step

The proposition `TorusEuler.AuxiliaryTerminalSmoothness` says that, away from the lattice, the
constructed solution agrees before the blowup time `T` with a periodic field that is smooth there at
all times. `TorusEuler.auxiliaryTerminalSmoothness_of_localTimeStep` reduces it to one step of the
induction on the time order, `TerminalTimeStep`, taken as a hypothesis. The step is assumed for
every scheduled construction with strength constant `18 e³`, first frequency and radius exponent
above given floors, and `TorusEuler.TerminalCostBounds` for a given table.
`Euler.Torus.Terminal.GraphSchedule` applies the reduction.

## Motivation

Can the solution of Theorem 1.1 be continued as a smooth field through the blowup time `T`, away
from the singular point? Remark 1.2 of the paper says that the construction can be chosen so, and
the auxiliary note of the authors, *Smooth terminal regularity away from the origin*, proves it
(its Theorem 1.1, with its Lemmas 1.2 and 1.3). This module states that theorem for the
construction and reduces it to one step of the induction on the number of time derivatives
(Section 2 of the note). Question `euler-singular-time` of the site.

## The idea

The solution is the limit of the stage velocities `U_j`, and `U_j - U_{j-1}` is an oscillation
`O_j`, supported in balls of radius `λ_{j-1}⁻¹` about the lattice, plus a small increment. Suppose
that for all `q` and `m` the time derivative of order `q` of the increment, taken at a fixed point
of space, is at most `λ_j⁻¹` in `C^{m,1/2}` at every time of the stage, for all large `j` (Lemma
1.2 of the note). Near a compact set that avoids the lattice only finitely many oscillations are
present, so the series of the increments converges there with all derivatives in time and space,
up to and including the time `T`. The limit is then smooth on `[0, T] × (ℝ³ ∖ ℤ³)`, and a field
that is smooth up to a time slice extends smoothly across it.

Lemma 1.2 is proved together with Lemma 1.3 (bounds for the time derivatives of `U_j` and of its
residual `R_j`) by induction on `q`: the bounds at the order `q` for the stage `j - 1` give the
bounds at the order `q + 1` for the stage `j`. This module takes that step as a hypothesis. The
constants of the step depend only on the orders of differentiation and on the depth of the
expansion. They are added to the table of constants from which the threshold function `B` of the
schedule (Subsection 1.5 of the paper) is built, so they lie below the frequencies, which is (1.1)
of the note, and the threshold is still chosen before the first frequency. So the main theorem and
the auxiliary theorem are about the same stages and the same solution.

## Main results

* **definition** `TorusEuler.AuxiliaryTerminalSmoothness`: the proposition. There are an exponent
  parameter `b`, a nondecreasing threshold function and a number `N₁` such that for every first
  frequency `N ≥ N₁` the schedule with these parameters carries a construction for whose stages:
  for every `q` there is `ψ` with `|∂ₜⁱU_j| ≤ λ_j^ψ` and `|∂ₜⁱR_j| ≤ λ_{j+1}^(-5/2)` for `i ≤ q`
  and all large `j` (Lemma 1.3); the mixed increment bounds hold (Lemma 1.2); and there are
  `T > 0`, `u` and `p` such that the activation times tend to `T`, every stage is defined beyond
  `T`, `(u, p)` has all the properties of Theorem 1.1 of the paper with the datum `u 0`, and `u`
  agrees on `[0, T) × (ℝ³ ∖ ℤ³)` with a periodic field that is smooth on `ℝ × (ℝ³ ∖ ℤ³)`.
* **definition** `TorusEuler.TerminalCostBounds`: a table of constants, indexed by a row, a time
  order `q`, a spatial order `m` and a depth `d`, lies below the frequency `λ_i` at all orders and
  depths up to `7 K(q_{i+2})`, with a reserve of spatial orders, for every `i`.
* **construction** `TorusEuler.auxiliaryTerminalSmoothness_of_localTimeStep`: let a finite table of
  constants be given. If, for every scheduled construction whose first frequency and radius
  exponent are above given floors, whose strength constant is `18 e³` and whose schedule satisfies
  `TerminalCostBounds` for that table, the stages satisfy the step
  `InductiveEulerStages.TerminalTimeStep`, then `AuxiliaryTerminalSmoothness` holds. The witness
  is the construction of the main theorem on a schedule whose threshold also bounds the table.

## Relations

The reduction uses, in this order: the limit theorem
`TorusEuler.exists_theorem11Witness_of_inductiveEulerStages` (`Euler.Torus.Limit`), which gives
`T`, the solution and the uniform convergence of the stages; the uniform estimates of the main
theorem, `TorusEuler.uniformPhysicalEstimates_of_laterPrimaryCosts` and
`TorusEuler.nonempty_laterPrimaryCosts`; the scheduled construction with an additional condition
on the schedule, `TorusEuler.exists_scheduledEulerConstruction` (`Euler.Torus.Induction`), with
`InductiveEulerParameters.exists_of_inductiveStepCosts_withTerminal` for the enlarged table; the
induction on the time order, `InductiveEulerStages.terminalTimeBounds_of_step`; the smoothness of
the limit up to the time `T`, `InductiveEulerStages.terminal_contDiffOn_of_mixed_increment_bounds`;
and the extension, `IsEulerSolution.hasSmoothOffOriginExtension`.

`TorusEuler.auxiliaryTerminalSmoothness_of_graphStep` (`Euler.Torus.Terminal.GraphSchedule`)
derives the hypothesis of the reduction from estimates before the frequency cutoff, and
`TorusEuler.auxiliaryTerminalSmoothness` proves the proposition. `Euler.Torus.Outline` shows that
it implies Theorem 1.1 (`TorusEuler.finiteTimeSingularity_of_auxiliary`), and
`Euler.Torus.Paper.AuxiliaryStatements` restates Lemmas 1.2 and 1.3 of the note
(`TorusEuler.auxiliaryLemma12`, `TorusEuler.auxiliaryLemma13`). `TerminalCostBounds` is the
hypothesis on the schedule in `ScheduledEulerConstruction.exists_terminalCutoffCosts`.

## What stays open

The step of the induction on the time order is a hypothesis here. It is proved in
`Euler.Torus.Terminal.StageFromGraph` (the frequency cutoff) and in the modules that
`Euler.Torus.Terminal.AuxiliaryTerminalSmoothness` imports (the estimates before the cutoff). The
proposition gives no equation for the extension at times `t ≥ T`, no rate, and no explicit index
from which the bounds of the two lemmas hold. The extension is defined for all times. The
proposition says that one exists and does not single one out, and it says nothing at the points
of the lattice.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace TorusEuler

open InductiveEulerParameters

/-- The two auxiliary estimates and the smooth extension for the exact
solution produced by an augmented fixed-order schedule. This is the statement of the auxiliary
theorem on terminal smoothness (Theorem 1.1 of the auxiliary note) together with the two
estimates of the note. There are an exponent parameter `b`, a nondecreasing threshold function
and a number `N₁` such that for every first frequency `N ≥ N₁` there are a schedule `P` with
these parameters and a construction `c` on it for whose stages `s` three things hold. For every
time order `q` there is an exponent `ψ` such that all large stages satisfy
`s.StageTimeBounds q ψ`: the time derivatives up to the order `q` of the velocity are at most
`λ_j^ψ` and those of the residual at most `λ_{j+1}^(-5/2)` (Lemma 1.3 of the note). The
increments satisfy `s.HasTerminalMixedIncrementBounds` (Lemma 1.2). And there are `T > 0`, a
velocity `u` and a pressure `p` such that the activation times tend to `T`, every stage is
defined on a time interval longer than `[0, T]`, `EulerSingularityWitness (u 0) T u p` holds,
which is the conclusion of Theorem 1.1 of the paper, and `HasSmoothOffOriginExtension T u`
holds: `u` agrees on `[0, T)`, away from the lattice, with a periodic field that is smooth in
time and space on `ℝ × (ℝ³ ∖ ℤ³)`. The schedule is that of the main theorem with a threshold
function that also bounds the constants of the time estimates.
`TorusEuler.auxiliaryTerminalSmoothness` proves this proposition, and
`TorusEuler.finiteTimeSingularity_of_auxiliary` shows that it implies Theorem 1.1. -/
def AuxiliaryTerminalSmoothness : Prop :=
  ∃ (b : ℕ) (threshold : ℕ → ℝ) (N₁ : ℝ),
    Monotone threshold ∧ ∀ N ≥ N₁,
    ∃ (P : InductiveEulerParameters) (c : ScheduledEulerConstruction P),
      P.exponentParameter = b ∧ P.threshold = threshold ∧ P.frequency 0 = N ∧
      let s := c.construction.stages
      (∀ q, ∃ ψ : ℕ, ∀ᶠ n in atTop, s.StageTimeBounds q ψ n) ∧
      s.HasTerminalMixedIncrementBounds ∧
      ∃ (T : ℝ) (u : Velocity) (p : Pressure),
        0 < T ∧ Tendsto s.activation atTop (𝓝 T) ∧ (∀ j, T < s.slab j) ∧
        EulerSingularityWitness (u 0) T u p ∧ HasSmoothOffOriginExtension T u

/-- The auxiliary fixed-order coefficients fit the same threshold used to select the physical
steps. In detail: the constants of the time estimates lie below the frequencies of the schedule
`P`, the same schedule that selects the steps of the main theorem. `cost j q m d` is the
constant of the row `j` at the time order `q`, the spatial order `m` and the depth `d`. Let `S`
be seven times the frequency exponent of the order `P.order (i + 2)`, which is `7 K(q_{i+2})` in
the notation of the paper. The condition is `|cost j q m d| ≤ P.frequency i` for every `i` and
all `q ≤ S`, `d ≤ S` and `m ≤ S + reserve q d`. This is inequality (1.1) of the auxiliary note.
The reserve allows a row to ask for spatial orders above `S` by an amount that depends on the
time order and the depth. It is the hypothesis on the schedule under which the frequency cutoff
closes the step of the time induction
(`ScheduledEulerConstruction.exists_terminalCutoffCosts`). -/
def TerminalCostBounds {κ : Type*} (P : InductiveEulerParameters)
    (cost : κ → ℕ → ℕ → ℕ → ℝ) (reserve : ℕ → ℕ → ℕ) : Prop :=
  ∀ i j q m d, let S := 7 * frequencyExponent P.exponentParameter (P.order (i + 2))
    q ≤ S → m ≤ S + reserve q d → d ≤ S → |cost j q m d| ≤ P.frequency i

/-- Local time-step estimates for the selected hierarchies imply both
auxiliary lemmas and smooth terminal extension on a single schedule. So the auxiliary theorem
follows from one step of the induction on the time order. Let `cost` be a table of constants
with finitely many rows, which may depend on the radius exponent, and let `reserve`, a
frequency floor `Naux` and a floor `radiusFloor` for the radius exponent be given. Suppose that
for every scheduled construction `c` with `Naux ≤ P.frequency 0`,
`radiusFloor ≤ c.radiusExponent`, strength constant `18 * Real.exp 3` and
`TerminalCostBounds P (cost c.radiusExponent) reserve`, the stages of `c` satisfy
`TerminalTimeStep`: bounds at the time order `q` for a stage give bounds at the order `q + 1` for
the next stage and for the increment. Then `AuxiliaryTerminalSmoothness` holds, with one schedule
and one construction for the two lemmas of the note, for Theorem 1.1 and for the extension.
`TorusEuler.auxiliaryTerminalSmoothness_of_graphStep` applies this theorem.

The proof builds the schedule of the main theorem from the table of its constants enlarged by
`cost`, so the threshold function is fixed before the first frequency. On it the limit theorem
gives `T`, the solution and the uniform convergence of the stage velocities. The step gives the
two lemmas by induction on the time order. The summable increments make the limit smooth on
`[0, T]` away from the lattice, and a field that is smooth up to the time `T` has a smooth
periodic extension. -/
theorem auxiliaryTerminalSmoothness_of_localTimeStep
    {κ : Type*} [Finite κ] (cost : ℕ → κ → ℕ → ℕ → ℕ → ℝ) (reserve : ℕ → ℕ → ℕ)
    (Naux : ℝ) (radiusFloor : ℕ)
    (steps : ∀ {P : InductiveEulerParameters} (c : ScheduledEulerConstruction P),
      Naux ≤ P.frequency 0 → radiusFloor ≤ c.radiusExponent → P.strengthConstant = 18 * Real.exp 3 →
      TerminalCostBounds P (cost c.radiusExponent) reserve → c.construction.stages.TerminalTimeStep) :
    AuxiliaryTerminalSmoothness := by
  have := Fintype.ofFinite κ
  -- the limit theorem: stages on a schedule with a large first frequency give Theorem 1.1
  obtain ⟨N₀, hLimit⟩ := exists_theorem11Witness_of_inductiveEulerStages
  have physical := uniformPhysicalEstimates_of_laterPrimaryCosts (Classical.choice nonempty_laterPrimaryCosts)
  -- a scheduled construction whose threshold function also bounds the table `cost`
  obtain ⟨b, threshold, N₁, hMono, hSchedule⟩ :=
    exists_scheduledEulerConstruction physical (fun a P => TerminalCostBounds P (cost a) reserve) (by
      intro base a p r power comparison strength cutoffConstant initialFloor hComparison hStrength hΓ
      let b := stepExponentFloor a p r power
      obtain ⟨N₁, hChoose⟩ := exists_of_inductiveStepCosts_withTerminal base (cost a) reserve
        a p r power b comparison strength cutoffConstant initialFloor le_rfl hComparison hStrength hΓ
      let table := (base.withTerminal (cost a) reserve).table
      refine ⟨b, fixedOrderThreshold b table, N₁, fixedOrderThreshold_mono b table, fun N hN => ?_⟩
      obtain ⟨P, hb, hCompare, hC, hThreshold, hFreq, hFloor, hLarge, hLife, hBudget, hCosts⟩ := hChoose N hN
      refine ⟨P, hb, hThreshold, hFreq, hCompare, hC, hFloor, hLarge, hLife, hBudget, ?_⟩
      intro i j q m d
      simpa only [hb] using hCosts i j q m d) (max N₀ Naux) radiusFloor
  refine ⟨b, threshold, N₁, hMono, fun N hN => ?_⟩
  obtain ⟨P, c, hb, hThreshold, hFreq, hBase, hStrength, hRadius, hCosts⟩ := hSchedule N hN
  let s := c.construction.stages
  -- the time `T`, the solution `(u, p)` and the uniform convergence of the stage velocities
  obtain ⟨hInit, T, u, p, hT, hSlab, hActivation, hTheorem11, hConverge⟩ :=
    hLimit s c.construction.centralWaves ((le_max_left _ _).trans hBase)
  have hFreqOne (n : ℕ) : 1 ≤ s.frequency n :=
    (one_le_two.trans hInit).trans (P.terminal_frequency_mono (Nat.zero_le n))
  -- the two lemmas of the note, by induction on the time order from the hypothesis `steps`
  obtain ⟨hTime, hMixed⟩ :=
    s.terminalTimeBounds_of_step hFreqOne (s.order_tendsto hInit)
      (steps c ((le_max_right _ _).trans hBase) hRadius hStrength hCosts)
  -- the limit is smooth on `[0, T]` away from the lattice
  have hSmooth :=
    s.terminal_contDiffOn_of_mixed_increment_bounds hT (fun j => (hSlab j).le)
      (fun j => (c.construction.slab_succ_lt j).le) hInit (s.frequency_square_gap hInit) hMixed hConverge
  have hEuler : IsEulerSolution T u p := hTheorem11.2.2.2.2.1.1
  -- extend it through the time `T` as a smooth periodic field
  exact ⟨P, c, hb, hThreshold, hFreq, hTime, hMixed, T, u, p, hT, hActivation,
    hSlab, hTheorem11, hEuler.hasSmoothOffOriginExtension hSmooth⟩

end TorusEuler
