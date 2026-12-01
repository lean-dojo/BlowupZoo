/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalStageFromGraph.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Terminal.AuxiliaryAssembly
public import Euler.Torus.Terminal.TimeCutoffBounds
public import Euler.Torus.Terminal.TimeVelocityCutoff

/-!
# The step of the induction on the time order, from the bounds before the truncation

The Fourier cutoff that ends a step turns bounds for the time derivatives before the truncation into
bounds for the new stage. `TorusEuler.ScheduledEulerConstruction.exists_terminalCutoffCosts`: there
is a table of constants `cutoffCost` such that, if the schedule satisfies
`TerminalCostBounds P cutoffCost reserve`, then `TerminalGraphStep` implies `TerminalTimeStep` for
the stages. `TerminalGraphStep` asks, for large `n`, that the time bounds of the parent at the order
`q` give those of the approximate solution, its residual and the mean correction of step `n` at the
order `q+1`. `Euler.Torus.Terminal.GraphSchedule` applies the theorem.

## Motivation

The proof of Lemmas 1.2 and 1.3 of the auxiliary note on terminal smoothness ends with the
Fourier cutoff. Before the cutoff the note has three bounds for step `j`: the bounds (2.5) for the
time derivatives of the approximate solution `V` and of its residual `R_V`, and the bound (2.4)
for the mean part `W̄`. How do they give the bounds of the two lemmas for the stage `U_j = S_Λ V`,
its residual `R_j` and the increment `U_j - U_{j-1} - O_j`? This is the content of the last two
paragraphs of Section 2 of the note, on the truncation difference and on the residual and the
new velocity. This module proves it for every scheduled construction: the three bounds before
the truncation imply the step of the induction on the time order. The module serves the
auxiliary theorem on terminal smoothness, not Theorem 1.1.

## The idea

The cutoff commutes with the time derivative, so the time derivatives of `U_j` are cutoffs of
those of `V`. The cutoff is bounded in `C^{0,1/2}` with a fixed constant, which is below
`λ = λ_j`, and this gives the bound for the velocity with the exponent raised by three. The
truncation difference `S_Λ V - V` is small in `C^{m,1/2}` by the tail bound (B.2) of the paper at
the order of the depth `P`: it gains `Λ^(m - P)` with `Λ = λ⁵`, against the bound
`λ^(2(P + 1) + e)` for `V` in `C^{P,1/2}`, and since `P = 6 K_{j+1}` tends to infinity the result is
below `½ λ⁻¹`. With the bound `½ λ⁻¹` for the mean part this is the bound of Lemma 1.2. For the
residual, the formula (5.58) of the paper expresses `R_j` by the cutoff of `R_V` and by terms in
which `Id - S_Λ` acts on `V` or on `V ⊗ V`. Differentiated in time, the first is small by the
bound for `R_V` and the others by the tail bound, and `λ_{j+1} = λ^{K_{j+1}}` turns the result
into `λ_{j+1}^(-5/2)`.

All this holds for large `j`, when the exponent `K_{j+1}` exceeds a number that depends on the
orders. The constants of the cutoff, which depend on the time order and on the depth, must be
below `λ`. They form a table that is fixed before the schedule, and the schedule is asked to
dominate it: this is `TerminalCostBounds`, inequality (1.1) of the note.

## Main results

Step `n` of a scheduled construction builds the stage `n + 2`; `λ = λ_{n+2}`, `T` is the length of
its slab and `P = 6 K_{n+3}` its depth.

* **definition** `TorusEuler.ScheduledEulerConstruction.ApproximationTimeBounds`: the bounds
  (2.5) of the note for step `n`, at the time order `q` with the exponent `e`. For `i ≤ q` and all
  times of the slab, the time derivative of order `i` of the approximate velocity is at most
  `λ^(2(m + 1) + e)` in `C^{m,1/2}` for every `m ≤ P`, and that of the approximate residual is at
  most `λ^e λ_{n+3}^(-4)` in `C^{1,1/2}`.
* **definition** `TorusEuler.ScheduledEulerConstruction.MeanTimeBound`: the bound (2.4) of the
  note for step `n`: the time derivative of order `q` of the mean correction is at most `½ λ⁻¹`
  in `C^{m,1/2}` at every time of the slab.
* **definition** `TorusEuler.ScheduledEulerConstruction.TerminalGraphStep`: for all `q` and `A`
  there is `e` such that, for all large `n`, the time bounds `StageTimeBounds q A (n + 1)` of the
  parent imply `ApproximationTimeBounds (q + 1) e n`; and for all `q`, `m`, `A` and all large `n`
  they imply `MeanTimeBound (q + 1) m n`.
* **family** `TorusEuler.ScheduledEulerConstruction.exists_terminalCutoffCosts`: there is a table
  of constants `cutoffCost` such that, for every scheduled construction whose schedule satisfies
  `TerminalCostBounds P cutoffCost reserve` for some `reserve`, `TerminalGraphStep` implies the
  step `TerminalTimeStep` of the induction on the time order for its sequence of stages.

## Relations

The cutoff of a step, with its frequency `λ⁵` and its symbol, is
`TorusEuler.ScheduledEulerConstruction.exists_selectedDyadicCutoff`, and the passage from the
cutoffs to the stages is
`TorusEuler.ScheduledEulerConstruction.terminalTimeStep_of_selectedCutoffs`
(`Euler.Torus.Terminal.ScheduledStages`). The three estimates for the cutoff are
`TorusEuler.TruncatedChildStage.slabTimeJet_cutoffVelocity_rate`,
`TorusEuler.exists_terminalTimeCutoffResidualBudget` with
`TorusEuler.slabTimeJet_cutoffResidual_rate` (`Euler.Torus.Terminal.TimeCutoffBounds`), and
`TorusEuler.TruncatedChildStage.slabTimeJet_increment_rate`
(`Euler.Torus.Terminal.TimeVelocityCutoff`). The condition on the schedule is
`TorusEuler.TerminalCostBounds` (`Euler.Torus.Terminal.AuxiliaryAssembly`), and the step is
`TorusEuler.InductiveEulerStages.TerminalTimeStep` (`Euler.Torus.Terminal.StageTimeBounds`).

`TorusEuler.ScheduledEulerConstruction.terminalGraphStep_of_parentPowers`
(`Euler.Torus.Terminal.GraphAbsorption`) proves `TerminalGraphStep` from bounds with powers of the
parent frequency, and `TorusEuler.auxiliaryTerminalSmoothness_of_graphStep`
(`Euler.Torus.Terminal.GraphSchedule`) applies `exists_terminalCutoffCosts`.

## What stays open

`TerminalGraphStep` is a hypothesis. It is the analytic part of the note before the truncation,
and it is proved in `TorusEuler.auxiliaryTerminalSmoothness`. The condition `TerminalCostBounds`
is a condition on the schedule, and it is met by the choice of the threshold function. The
statements hold for large `n` only, with a starting index that depends on the orders, as in the
note.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace TorusEuler

open InductiveEulerParameters

namespace ScheduledEulerConstruction

variable {P : InductiveEulerParameters} (c : ScheduledEulerConstruction P)

/-- The uncut velocity and residual estimates through a common time order.

For step `n` of the scheduled construction, with `λ = λ_{n+2}`, the slab `[0, T]` of the stage
`n + 2` and the depth `P` of the step: for every `i ≤ q` and every time of the slab, the time
derivative of order `i` of the approximate velocity `V` of the step, taken at a fixed point, is at
most `λ^(2(m + 1) + e)` in `C^{m,1/2}` for every `m ≤ P`, and the time derivative of order `i` of
the approximate residual is at most `λ^e · λ_{n+3}^(-4)` in `C^{1,1/2}`. These are the bounds (2.5)
of the auxiliary note, before the Fourier cutoff, with `e` in the place of the exponent `ψ'_q`.
They are one of the two hypotheses from which the cutoff closes the step of the time induction. -/
def ApproximationTimeBounds (q e n : ℕ) : Prop :=
  let b := (c.selectedStep n).selected.approximation
  let T := c.construction.stages.slab (n + 2)
  ∀ i ≤ q, ∀ t ∈ Icc 0 T,
    (∀ m ≤ (P.stepDepth (n + 1)), spatialHolderHalfNorm m (slabTimeJet 0 T i b.velocity t) ≤
      (P.frequency (n + 2)) ^ (2 * ((m : ℝ) + 1) + (e : ℝ))) ∧
    spatialHolderHalfNorm 1 (slabTimeJet 0 T i b.residual t) ≤
      (P.frequency (n + 2)) ^ (e : ℝ) * (P.frequency (n + 3)) ^ (-4 : ℝ)

/-- The mean portion of the uncut correction contributes half the allowed
mixed increment at the requested time and spatial orders.

For step `n` of the scheduled construction: at every time of the slab of the stage `n + 2`, the
time derivative of order `q` of the mean correction of the step, taken at a fixed point, is in
`C^{m,1/2}` with norm at most `½ λ_{n+2}⁻¹`. This is the bound (2.4) of the auxiliary note. With the
bound for the truncation difference it gives the bound of Lemma 1.2 of the note for the
increment of the stages. -/
def MeanTimeBound (q m n : ℕ) : Prop :=
  let b := (c.selectedStep n).selected.approximation
  let T := c.construction.stages.slab (n + 2)
  ∀ t ∈ Icc 0 T,
    let jet := slabTimeJet 0 T q b.meanCorrection t
    SpatialHolderHalf m jet ∧ spatialHolderHalfNorm m jet ≤ (1 / 2 : ℝ) * (P.frequency (n + 2))⁻¹

/-- Time estimates for the graph before truncation, on the chosen later
steps of the same physical sequence.

The structure has two clauses. `approximate`: for all `q` and `A` there is an exponent `e` such
that for all large `n`, if the stage `n + 1` satisfies the time bounds
`StageTimeBounds q A (n + 1)`, then step `n` satisfies `ApproximationTimeBounds (q + 1) e n`.
`mean`: for all `q`, `m`, `A` and all large `n`, the same hypothesis gives
`MeanTimeBound (q + 1) m n`. So the time bounds of the parent at the order `q` give the bounds
(2.5) and (2.4) of the auxiliary note for the step at the order `q + 1`. This is the part of the
induction on the time order that comes before the Fourier cutoff, and
`exists_terminalCutoffCosts` takes it as its hypothesis. -/
structure TerminalGraphStep : Prop where
  approximate : ∀ q A : ℕ, ∃ e : ℕ, ∀ᶠ n in atTop,
    c.construction.stages.StageTimeBounds q A (n + 1) → c.ApproximationTimeBounds (q + 1) e n
  mean : ∀ q m A : ℕ, ∀ᶠ n in atTop,
    c.construction.stages.StageTimeBounds q A (n + 1) → c.MeanTimeBound (q + 1) m n

private theorem eventual_childFrequency_ge (P : InductiveEulerParameters) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C ≤ (P.frequency (n + 2)) :=
  (P.terminal_frequency_tendsto_atTop.comp (tendsto_add_atTop_nat 2)).eventually_ge_atTop C

private theorem eventual_nextExponent_ge (P : InductiveEulerParameters) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, C ≤ (frequencyExponent P.exponentParameter (P.order (n + 3))) :=
  (P.terminal_frequencyExponent_tendsto_atTop.comp (tendsto_add_atTop_nat 2)).eventually_ge_atTop C

set_option maxHeartbeats 2000000 in
/-- The fixed cutoff costs can be chosen before the schedule. The cutoff
estimates then apply to the same fields as the selected graph bounds.

There is a table of constants `cutoffCost`, with two rows indexed by a time order and a depth,
such that for every scheduled construction `c` and every `reserve`: if the schedule satisfies
`TerminalCostBounds P cutoffCost reserve`, so that the constants of the table are below the
frequencies, and `c` satisfies `TerminalGraphStep`, then the sequence of stages of `c` satisfies
`TerminalTimeStep`. In words, the bounds (2.5) and (2.4) of the auxiliary note before the
truncation give, for all large stages, the bounds of its Lemma 1.3 for the truncated velocity
and its residual at the next time order, and the bound of its Lemma 1.2 for the increment.

This is the end of the proof of the two lemmas in Section 2 of the note, and
`auxiliaryTerminalSmoothness_of_graphStep` applies it. The proof treats the two clauses of
`TerminalTimeStep` for large `n`. For the first, the time derivatives of the truncated velocity
are bounded by the cutoff of those of `V`, and those of the residual by the formula for the
residual of a truncated field, with the tail bound at the order of the depth. For the second,
the increment is the mean correction plus the truncation difference, and the latter is small by
the tail bound. -/
theorem exists_terminalCutoffCosts :
    ∃ cutoffCost : Bool → ℕ → ℕ → ℕ → ℝ,
      ∀ {P : InductiveEulerParameters} (c : ScheduledEulerConstruction P) (reserve : ℕ → ℕ → ℕ),
      TerminalCostBounds P cutoffCost reserve → c.TerminalGraphStep →
      c.construction.stages.TerminalTimeStep := by
  -- the constants of the cutoff: `Cr`, `Ct` for the residual and the tail constants
  obtain ⟨Cr, Ct, hCr, _, hCutoff⟩ := exists_terminalTimeCutoffResidualBudget
  let cutoffCost : Bool → ℕ → ℕ → ℕ → ℝ := fun isStress q _ depth =>
    if isStress then Ct q depth else terminalCutoffTailCost depth
  refine ⟨cutoffCost, ?_⟩
  intro P c reserve hCosts hGraph
  -- on the schedule both rows of the table are below the frequency of the new wave
  have hCost (n j : ℕ) (row : Bool) (hj : j ≤ 7 * (frequencyExponent P.exponentParameter (P.order (n + 3)))) :
      cutoffCost row j 0 (P.stepDepth (n + 1)) ≤ (P.frequency (n + 2)) := by
    have hd : (P.stepDepth (n + 1)) ≤ 7 * (frequencyExponent P.exponentParameter (P.order (n + 3))) := by
      change 6 * frequencyExponent P.exponentParameter (P.order (n + 3)) ≤ _
      omega
    exact (le_abs_self _).trans ((hCosts (n + 1) row j 0 (P.stepDepth (n + 1)) hj (Nat.zero_le _) hd).trans
      (P.terminal_frequency_mono (by omega)))
  -- it is enough to bound the cutoffs of the steps
  apply c.terminalTimeStep_of_selectedCutoffs
  -- the truncated velocity and its residual at the time order `q + 1`
  · intro q ψ
    obtain ⟨e, hApprox⟩ := hGraph.approximate q ψ
    refine ⟨e + 3, ?_⟩
    -- for large `n` the frequency exceeds the constants and the next exponent exceeds the orders
    filter_upwards [hApprox,
      eventual_childFrequency_ge P (max 2 (max Cr (1 + terminalCutoffTailCost 0))),
      eventual_nextExponent_ge P (max (q + 1) (16 + 2 * e))] with n hApprox hF hK
    intro hParent
    let d := c.selectedStep n
    let b := d.selected.approximation
    let T := c.construction.stages.slab (n + 2)
    let freq := (P.frequency (n + 2))
    let depth := (P.stepDepth (n + 1))
    let K := (frequencyExponent P.exponentParameter (P.order (n + 3)))
    let prop := d.selected.properties
    have hT : 0 < T := d.selected.time_pos
    have hf : 2 ≤ freq := (le_max_left _ _).trans hF
    have hCrF : Cr ≤ freq := (le_max_left _ _).trans ((le_max_right _ _).trans hF)
    have hTailF : 1 + terminalCutoffTailCost 0 ≤ freq :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hF)
    have hqK : q + 1 ≤ K := (le_max_left _ _).trans hK
    have hLarge : 16 + 2 * e ≤ K := (le_max_right _ _).trans hK
    have hK' : (16 : ℝ) + 2 * (e : ℝ) ≤ (K : ℝ) := by exact_mod_cast hLarge
    have hCtF : Ct (q + 1) depth ≤ freq := by
      exact hCost n (q + 1) true (by change q + 1 ≤ 7 * K; omega)
    have hDepth : 2 ≤ depth := by
      change 2 ≤ 6 * K
      omega
    have hBounds := hApprox hParent
    obtain ⟨s, hsV, hsR⟩ := c.exists_selectedDyadicCutoff n
    dsimp only
    intro i hi t ht x
    rw [← hsV, ← hsR]
    have hVper (r : ℝ) (hr : r ∈ Icc 0 T) : SpatiallyPeriodic (b.velocity r) :=
      (prop.periodic r hr).1
    have hRper (r : ℝ) (hr : r ∈ Icc 0 T) : SpatiallyPeriodic (b.residual r) :=
      (prop.periodic r hr).2.2.1
    -- the velocity: the cutoff of the time derivatives of the approximate velocity
    have hV := s.slabTimeJet_cutoffVelocity_rate (i := i) (exponent := (e : ℝ)) hT prop.velocity_smooth hVper ht hf hTailF
      (by simpa using (hBounds i hi t ht).1 0 (Nat.zero_le depth)) x
    have hVpow : freq ^ ((e : ℝ) + 3) = freq ^ (e + 3) := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using (Real.rpow_natCast freq (e + 3))
    refine ⟨hV.trans_eq hVpow, ?_⟩
    -- the residual: the cutoff of the approximate residual plus the quadratic tail terms
    have hR := hCutoff s hT (pow_pos (zero_lt_two.trans_le hf) (5 : ℕ))
      prop.velocity_smooth prop.residual_smooth hVper hRper (q + 1) i depth hi hDepth t ht
      (freq ^ (2 * ((depth : ℝ) + 1) + (e : ℝ)))
      (fun j hj => (hBounds j (hj.trans hi) t ht).1 depth le_rfl)
    simpa only [neg_div] using slabTimeJet_cutoffResidual_rate hf (Nat.cast_nonneg e)
      (P.frequency_step (n + 2)) hK' hCr hCrF hCtF (hBounds i hi t ht).2 hR x
  -- the increment: the mean correction plus the truncation difference
  · intro q m ψ
    obtain ⟨e, hApprox⟩ := hGraph.approximate q ψ
    filter_upwards [hApprox, hGraph.mean q m ψ, eventual_childFrequency_ge P 2,
      eventual_nextExponent_ge P (m + e + 5)] with n hApprox hMean hf hK
    intro hParent t ht
    let d := c.selectedStep n
    let b := d.selected.approximation
    let T := c.construction.stages.slab (n + 2)
    let freq := (P.frequency (n + 2))
    let depth := (P.stepDepth (n + 1))
    let K := (frequencyExponent P.exponentParameter (P.order (n + 3)))
    let prop := d.selected.properties
    have hT : 0 < T := d.selected.time_pos
    have hK' : ((m : ℝ) + (e : ℝ) + 5) ≤ (K : ℝ) := by exact_mod_cast hK
    have hDepth : depth = 6 * K := rfl
    have hm : m ≤ depth := by omega
    have hDepthRate : 5 * (m : ℝ) + 5 + (e : ℝ) ≤ 3 * depth := by
      rw [hDepth, Nat.cast_mul, Nat.cast_ofNat]
      linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) e]
    have hTailF : terminalCutoffTailCost depth ≤ freq :=
      hCost n 0 false (Nat.zero_le _)
    have hBounds := hApprox hParent
    have hM := hMean hParent t ht
    obtain ⟨s, hsV, _⟩ := c.exists_selectedDyadicCutoff n
    have hSplit (r : ℝ) (_ : r ∈ Icc 0 T) :
        b.velocity r =
          (c.construction.tip n).parent.velocity r + b.oscillation r + b.meanCorrection r :=
      congrFun b.velocity_eq_parent_add_oscillation_add_mean r
    -- the truncation difference is at most `½ λ⁻¹` by the tail bound at the order of the depth
    have hRate := s.slabTimeJet_increment_rate hT prop.velocity_smooth
      (fun r hr => (prop.periodic r hr).1) prop.mean_smooth hSplit hm ht hf hDepthRate hTailF
      ((hBounds (q + 1) le_rfl t ht).1 depth le_rfl) hM
    have hIncrement :
        (fun r x => s.velocity r x - (c.construction.tip n).parent.velocity r x - b.oscillation r x) =
          (fun r x => b.meanCorrection r x + (d.stage.cutoff.velocity r x - b.velocity r x)) := by
      rw [hsV]
      funext r x
      have hV := congrFun (congrFun b.velocity_eq_parent_add_oscillation_add_mean r) x
      change b.velocity r x =
        (c.construction.tip n).parent.velocity r x + b.oscillation r x + b.meanCorrection r x at hV
      rw [hV]
      abel
    rw [hIncrement] at hRate
    exact hRate

end ScheduledEulerConstruction

end TorusEuler
