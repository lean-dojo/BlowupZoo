/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/AuxiliaryTerminalSmoothness.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Terminal.GraphSchedule
public import Euler.Torus.Terminal.ScheduledGraphFromProfiles
public import Euler.Torus.Terminal.ScheduledParentJets

/-!
# The auxiliary theorem: the solution is smooth through the blowup time away from the origin

Time derivatives of every order of the stages are bounded by induction on the order, with constants
fixed before the schedule. `TorusEuler.auxiliaryTerminalSmoothness` proves
`TorusEuler.AuxiliaryTerminalSmoothness` with no hypothesis: for every large first frequency, the
constructed solution agrees before the blowup time, off the lattice, with a periodic field that is
smooth there at all times. The proposition also contains the conclusions
`EulerSingularityWitness (u 0) T u p` for the same solution. `Euler.Torus.Outline` and
`Euler.Torus.Paper.AuxiliaryStatements` use it.

## Motivation

Does the solution of Theorem 1.1 extend as a smooth field in time and space through the blowup
time, away from the singular point? This module proves that it does, for the construction on a
suitable schedule: `TorusEuler.auxiliaryTerminalSmoothness` is Theorem 1.1 of the auxiliary note
*Smooth terminal regularity away from the origin* (Remark 1.2 of the paper), together with its
Lemmas 1.2 and 1.3 on the time derivatives of the stages. Question `euler-singular-time` of the
site.

## The idea

The induction of the main theorem bounds the space derivatives of the stage velocities `U_j`.
The auxiliary theorem needs their time derivatives too, of every order `q`. They are bounded by
induction on `q`, following Section 2 of the note. Assume the bounds of Lemma 1.3 at the order
`q` for the parent `U_{j-1}`, with `μ = λ_{j-1}` and `λ = λ_j`. Then:

* the equation `∂ₜU = -ℙ div (U ⊗ U) + R_U` and the Bernstein inequality bound the time
  derivatives of the parent up to the order `q + 1`, with all space derivatives, by powers of `μ`
  ((2.1) of the note);
* the profiles of the expansion of step `j` are bounded in norms that sum the time derivatives
  up to the order `q + 1`, taken at a fixed label and phase, with the powers of `λ` of Theorem
  5.6 of the paper and a fixed power of `μ` in front; the mean parts need the residual of the parent
  only to the time order `q`, and this is why the induction closes;
* reading the profiles at fixed points of space gives the bounds (2.4) and (2.5) of the note
  for the approximate solution, its residual and the mean part of the correction, again up to a
  power of `μ`;
* since `λ = μ^K` with exponents `K` that tend to infinity, every fixed power of `μ` is at most
  a small power of `λ` for large `j`, and the powers of `μ` disappear.

The frequency cutoff then gives the bounds for `U_j` and `R_j` at the order `q + 1` and the bound
for the increment, and the limit and the extension follow as in
`TorusEuler.auxiliaryTerminalSmoothness_of_localTimeStep`. The constants of all these estimates
are produced before the schedule. The proof collects them in one table, indexed by the radius
exponent, the time order, the exponent of the bound for the parent and the depth, and the
threshold function of the schedule is built to bound this table.

## Main results

* **construction** `TorusEuler.auxiliaryTerminalSmoothness`: `AuxiliaryTerminalSmoothness` holds.
  There are an exponent parameter, a nondecreasing threshold function and `N₁` such that for
  every first frequency `N ≥ N₁` the schedule carries a construction whose stages satisfy the
  bounds of Lemmas 1.3 and 1.2 of the note at every time order, and whose limit `(u, p)` on
  `[0, T)` has all the properties of Theorem 1.1 of the paper and agrees on
  `[0, T) × (ℝ³ ∖ ℤ³)` with a periodic field that is smooth on `ℝ × (ℝ³ ∖ ℤ³)`. It is an
  existence statement about the constructed solutions, one for each large `N`.

## Relations

The proof applies `TorusEuler.auxiliaryTerminalSmoothness_of_graphStep`
(`Euler.Torus.Terminal.GraphSchedule`) to a table built from four families of constants:
`ScheduledEulerConstruction.exists_scheduledProfileBounds` (the profiles of the expansion),
`InductiveEulerTip.SelectedLaterInput.exists_switchTimeJetBudget` (the switch),
`ScheduledEulerConstruction.exists_scheduledGraphCoframeBounds` (the inverse flow gradient) and
`ScheduledEulerConstruction.exists_scheduledParentMixedJetBounds` (the parent). On the schedule,
`TerminalGraphCostBounds.eventually_le_at_depth` puts the table below the parent frequency,
`InductiveEulerParameters.eventually_parentPolynomial_mul_child_rpow_le_one` and
`InductiveEulerParameters.eventually_parentPolynomial_le_child_rpow` give the two smallness
conditions, `ScheduledEulerConstruction.polynomialTimeBounds_of_scheduledMixedProfileBounds`
reads the profiles at fixed points of space, and
`ScheduledEulerConstruction.terminalGraphStep_of_parentPowers` removes the powers of the parent
frequency.

`Euler.Torus.Outline` derives from this theorem Theorem 1.1 with the extension
(`TorusEuler.theorem11WithExtension`), and `Euler.Torus.Paper.AuxiliaryStatements` derives the
two lemmas of the note with continuity in time (`TorusEuler.auxiliaryLemma12`,
`TorusEuler.auxiliaryLemma13`). The main theorem `TorusEuler.finiteTimeSingularity` does not use
this module.

## What stays open

Nothing is taken as a hypothesis. The limits of the statement are those of
`AuxiliaryTerminalSmoothness`: no equation is asserted for the extension at times `t ≥ T`, no
extension is singled out, the exponents `ψ` and the indices from which the bounds hold are not
computed, and the threshold function is the one that the proof builds, not an arbitrary
admissible one. The note obtains the extension from Seeley's extension theorem. The Lean proof
uses Borel's lemma with parameters and a gluing along the time slice instead
(`Euler.Torus.Terminal.SeeleyExtension`).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace TorusEuler

open InductiveEulerParameters ScheduledEulerConstruction

set_option maxHeartbeats 2500000 in
/-- The frozen auxiliary theorem and its two quantitative lemmas. It is Theorem 1.1 of the
auxiliary note on terminal smoothness (Remark 1.2 of the paper) with its Lemmas 1.2 and 1.3.
There are an exponent parameter, a nondecreasing threshold function and a number `N₁` such that
for every first frequency `N ≥ N₁` the schedule carries a construction with these properties.
For every time order `q` the time derivatives up to the order `q` of the stage velocities are
at most a fixed power of the frequency of the stage, and those of the residuals at most
`λ_{j+1}^(-5/2)`, for all large stages (Lemma 1.3 of the note). The time derivatives of every
order of the increments `U_j - U_{j-1} - O_j` are at most `λ_j⁻¹` in every `C^{m,1/2}`, for all
large stages (Lemma 1.2). And the limit `(u, p)` on `[0, T)` satisfies all conclusions of
Theorem 1.1 of the paper, and `u` agrees on `[0, T) × (ℝ³ ∖ ℤ³)` with a periodic field that is
smooth in time and space on all of `ℝ × (ℝ³ ∖ ℤ³)`. It is an existence statement for the
constructed solutions. It implies Theorem 1.1 of the paper
(`TorusEuler.finiteTimeSingularity_of_auxiliary`), and `TorusEuler.theorem11WithExtension` states
the two conclusions for one and the same solution.

The proof fixes, before the schedule, the constants of the time estimates for the parent, the
coefficients, the profiles of the expansion and the switch, and puts them in one table. On a
schedule whose threshold bounds the table, the bounds of Lemma 1.3 at the order `q` for a stage
give the bounds (2.4) and (2.5) of the note at the order `q + 1` for the approximate solution of
the next step, up to a power of the parent frequency, which the growth of the frequencies
absorbs. `TorusEuler.auxiliaryTerminalSmoothness_of_graphStep` does the rest: the frequency
cutoff, the induction on `q`, the limit and the extension. -/
theorem auxiliaryTerminalSmoothness : AuxiliaryTerminalSmoothness := by
  let strength : ℝ := 18 * Real.exp 3
  have hStrength : 2 ≤ strength := by
    dsimp [strength]
    linarith [Real.add_one_le_exp (3 : ℝ)]
  -- constants fixed before the schedule: profiles, switch, inverse flow gradient, parent
  obtain ⟨a₀, Nprofile, ha₀, hNprofile, hProfiles⟩ := exists_scheduledProfileBounds strength hStrength
  obtain ⟨_, Nswitch, _, _, hSwitch⟩ :=
    InductiveEulerTip.SelectedLaterInput.exists_switchTimeJetBudget strength hStrength
  obtain ⟨L, hL, hCoframe⟩ := exists_scheduledGraphCoframeBounds
  choose B Kparent _hB hKparent hParent using exists_scheduledParentMixedJetBounds
  choose e K _hK _hMono hProfile using
    fun (a q A : ℕ) => hProfiles (max a₀ a) q A (le_max_left a₀ a)
  -- the table of constants that the threshold function of the schedule has to bound
  let readoutOrder (q d : ℕ) := d + (q + 1) + 1
  let hierarchyOrder (q d : ℕ) := readoutOrder q d + 3 * d
  let cost (a : ℕ) (_ : Unit) (q A _m d : ℕ) :=
    terminalProfileGraphReadoutCost (q + 1) d (K a q A (hierarchyOrder q d))
      (L (readoutOrder q d)) (Kparent q A)
  let N₀ := max Nprofile Nswitch
  -- it remains to prove the estimates before the frequency cutoff on such a schedule
  apply auxiliaryTerminalSmoothness_of_graphStep cost (fun _ _ => 0) N₀ a₀
  intro P c hBase ha hC hBudget
  have hBaseProfile : Nprofile ≤ P.frequency 0 := (le_max_left _ _).trans hBase
  have hBaseSwitch : Nswitch ≤ P.frequency 0 := (le_max_right _ _).trans hBase
  have hExp : Real.exp 1 ≤ P.frequency 0 := hNprofile.trans hBaseProfile
  have ha7 : 7 ≤ c.radiusExponent := (by decide : 7 ≤ 16).trans (ha₀.trans ha)
  have haEq : c.radiusExponent = max a₀ c.radiusExponent := (max_eq_right ha).symm
  let a := c.radiusExponent
  let power (q A : ℕ) := terminalGraphReadoutPower (q + 1) (B q A) (54 * e a q A)
  -- for large `n`: the bounds of step `n` at the time order `q + 1`, up to a power of the
  -- frequency of the parent
  have hReadout (q A : ℕ) : ∀ᶠ n : ℕ in atTop,
      c.construction.stages.StageTimeBounds q A (n + 1) →
      c.PolynomialApproximationTimeBounds (q + 1) (power q A) n ∧
        ∀ m ≤ P.stepDepth (n + 1), c.PolynomialMeanTimeBound (q + 1) m
          (power q A + 9 * (a + 1) * (m + 1 + (q + 1))) n := by
    let loss := e a q A
    -- eventually the table is below the parent frequency and the two smallness conditions hold
    have hCost := (tendsto_add_atTop_nat 1).eventually (hBudget.eventually_le_at_depth q A 0)
    have hSmall := (tendsto_add_atTop_nat 1).eventually
      (P.eventually_parentPolynomial_mul_child_rpow_le_one 1 (↑(54 * loss : ℕ)) (1/12) (by norm_num))
    have hWave := (tendsto_add_atTop_nat 1).eventually
      (P.eventually_parentPolynomial_le_child_rpow 1 (↑(9 * (max a 1 + 1) : ℕ)) (1/2) (by norm_num))
    filter_upwards [hCost, hSmall, hWave] with n hCost hSmall hWave
    intro hOld
    let d := (c.selectedStep n).selected
    let depth := P.stepDepth (n + 1)
    let H := hierarchyOrder q depth
    let mRead := readoutOrder q depth
    let μ := P.frequency (n + 1)
    let freq := P.frequency (n + 2)
    let D := μ ^ (9 : ℕ)
    have hDecay : -1 / 12 = -(1 / 12 : ℝ) := by ring
    have hExpLoss : (D ^ loss) ^ (6 : ℕ) = μ ^ (54 * loss) := by
      dsimp only [D]
      rw [← pow_mul, ← pow_mul]
      congr 1
      omega
    have hRecurrence : (D ^ loss) ^ (6 : ℕ) * freq ^ (-1/12 : ℝ) ≤ 1 := by
      simpa only [hExpLoss, hDecay, one_mul, Real.rpow_natCast] using hSmall
    have hRate : D ^ (max a 1 + 1) ≤ freq ^ (1/2 : ℝ) := by
      rw [show D ^ (max a 1 + 1) = μ ^ (9 * (max a 1 + 1)) from (pow_mul _ _ _).symm]
      simpa only [one_mul, Real.rpow_natCast] using hWave
    have hCostHere : terminalProfileGraphReadoutCost (q + 1) depth (K a q A H)
        (L mRead) (Kparent q A) ≤ μ :=
      (le_abs_self _).trans (hCost () 0 (Nat.zero_le _))
    -- the time derivatives of the profiles of the expansion, of the parent velocity, and the switch
    have hMeasured := hProfile a q A c n H haEq hBaseProfile hC hOld hRecurrence
    have hParentVelocity := (hParent q A c n d.parent_frequency_ge_two hOld).1
    have hEnvelope := (hSwitch d hBaseSwitch hC).2.1
    have hReserve : depth + (q+1) + 1 + 3 * depth ≤ H := le_rfl
    have hActiveReserve : depth + (q+1) + 2 ≤ H := by
      have hd : 2 ≤ depth := d.depth_ge_two
      dsimp only [H, hierarchyOrder, readoutOrder]
      omega
    -- read the profiles at fixed points of space
    exact c.polynomialTimeBounds_of_scheduledMixedProfileBounds n hExp (hL mRead) (hKparent q A)
      hRate hCostHere (hCoframe c ha7 n mRead) hParentVelocity hEnvelope hReserve hActiveReserve hMeasured
  -- absorb the powers of the parent frequency into the new frequency
  apply c.terminalGraphStep_of_parentPowers
  · intro q A
    exact ⟨power q A, (hReadout q A).mono fun _ h hOld => (h hOld).1⟩
  · intro q m A
    refine ⟨power q A + 9 * (a + 1) * (m + 1 + (q + 1)), ?_⟩
    filter_upwards [hReadout q A,
      (P.terminal_frequencyExponent_tendsto_atTop.comp (tendsto_add_atTop_nat 2)).eventually_ge_atTop m]
      with n h hDepth
    intro hOld
    have hm : m ≤ P.stepDepth (n + 1) := by
      change m ≤ frequencyExponent P.exponentParameter (P.order (n + 3)) at hDepth
      exact hDepth.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 6))
    exact (h hOld).2 m hm

end TorusEuler
