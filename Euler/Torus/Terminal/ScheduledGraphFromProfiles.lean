/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalScheduledGraphFromProfiles.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Terminal.ScheduledGraphReadout
public import Euler.Torus.Terminal.ScheduledProfileBounds

/-!
# From the profile bounds of a scheduled step to its Eulerian time derivatives

For a scheduled step with parent frequency `μ`, the profile bounds
`ScheduledMixedProfileBounds n q H K ((μ⁹)^e)` give the bounds for the time derivatives of its
Eulerian fields, with a power of `μ` in front. This is
`TorusEuler.ScheduledEulerConstruction.polynomialTimeBounds_of_scheduledMixedProfileBounds`, which
asks that `terminalProfileGraphReadoutCost q depth K L Kparent ≤ μ`. For the approximate solution
and its residual the power is `μ^Ψ`, `Ψ = terminalGraphReadoutPower q B (54*e)`, and bounds for the
parent, its inverse flow and the weight of the wave are hypotheses too.
`TorusEuler.auxiliaryTerminalSmoothness` applies it at every large step.

## Motivation

For a later step of a scheduled construction the profiles of the expansion are bounded in the
norms with time derivatives: the oscillatory part, the sum of the means, the remainder and the
error of the time cutoff, as at the end of the paragraph on the sources and the expansion in
Section 2 of the auxiliary note on terminal smoothness. The next paragraph of the note passes
to the Eulerian fields and obtains its bounds (2.4) and (2.5) for the approximate solution
`V`, its residual `R_V` and the mean part `W̄`. Which constants does this passage use, and can
they be put under one entry of the threshold table of the schedule, so that a single power of
the parent frequency remains? This module joins the profile bounds to the Eulerian readout and
names that entry. It serves the auxiliary theorem on terminal smoothness.

## The idea

The profile bounds come with a cost `K` and a loss `L = D^e`, where `D = μ⁹` and `μ` is the
frequency of the parent: the sum of the means is at most a constant times `L⁶ λ^(-5/2)`, the
oscillatory part and the error of the time cutoff are at most constants times `L² λ^(-5/4)`, and
the remainder has no loss. Since `L² ≤ L⁶ = μ^(54 e)`, all four have the form of a constant, a
common power `μ^(54 e)` and the right power of the new frequency `λ`. This is the hypothesis of
the readout of the previous module, which returns the Eulerian bounds with the factor
`μ^Ψ`, `Ψ = 1 + B q + max B (q + 54 e)`, as soon as one number is at most `μ`. That number is a
product of the constants of the readout, of the parent, of the flow and of the four profile
bounds at the depth of the step; it depends on the time order, on the depth and on the tables
of constants, and on nothing else. It is one row of the table that the threshold function of
the schedule bounds.

## Main results

* **family**
  `TorusEuler.ScheduledEulerConstruction.polynomialTimeBounds_of_scheduledMixedProfileBounds`:
  for every scheduled construction and every step `n`, with `μ = λ_{n+1}`, `λ = λ_{n+2}`,
  `D = μ⁹`, depth `P` and radius exponent `a`: assume `λ₀ ≥ e`, `D^(max a 1 + 1) ≤ λ^(1/2)`, the
  bound `terminalProfileGraphReadoutCost q P K L Kparent ≤ μ`, the weighted bounds `L * D` for
  the Jacobian of the inverse flow up to the order `P + q + 1`, the bounds
  `TerminalMixedJetBound` for the parent with the size `μ^B` and the slope `5`, the bound
  `γ ≤ e³ λ_{n+3}^(-4)` for the weight during the time cutoff, and
  `ScheduledMixedProfileBounds n q H K (D^e)` with `4 P + q + 1 ≤ H` and `P + q + 2 ≤ H`. Then
  `PolynomialApproximationTimeBounds q Ψ n` holds, and `PolynomialMeanTimeBound q m Ψ' n` holds
  for every `m ≤ P`, with `Ψ = terminalGraphReadoutPower q B (54 e)` and
  `Ψ' = Ψ + 9 (a + 1) (m + 1 + q)`.
* **family** `selectedProfileGraphTimeBounds_of_scheduledMixedProfileBounds`, in the namespace
  `TorusEuler.ScheduledEulerConstruction`: under the same order reserves, the profile bounds
  imply the four bounds `SelectedProfileGraphTimeBounds n q (54 e)` with explicit constants.
* **definition** `TorusEuler.ScheduledEulerConstruction.terminalProfileGraphReadoutCost`: the
  number that must be at most `μ`, as a function of the time order `q`, the depth, the cost `K`
  of the profile bounds, the constant `L` of the flow and the constants of the parent.
* **definition** `TorusEuler.ScheduledEulerConstruction.terminalGraphProfileSumCost`: the
  constant of the sums over the levels: the number of levels times the level constant of
  Theorem 5.6 at the depth.

## Relations

The hypothesis `TorusEuler.ScheduledEulerConstruction.ScheduledMixedProfileBounds` is proved by
`TorusEuler.ScheduledEulerConstruction.exists_scheduledProfileBounds`
(`Euler.Torus.Terminal.ScheduledProfileBounds`). The readout is
`TorusEuler.ScheduledEulerConstruction.polynomialTimeBounds_of_selectedProfileGraphTimeBounds`
(`Euler.Torus.Terminal.ScheduledGraphReadout`), of which the main theorem here is a corollary,
and the conclusions `TorusEuler.ScheduledEulerConstruction.PolynomialApproximationTimeBounds`
and `TorusEuler.ScheduledEulerConstruction.PolynomialMeanTimeBound` are defined in
`Euler.Torus.Terminal.GraphAbsorption`. `TorusEuler.auxiliaryTerminalSmoothness` applies the main
theorem at every large step, takes `terminalProfileGraphReadoutCost` as the row of the table of
its schedule, and removes the factor `μ^Ψ` with
`TorusEuler.ScheduledEulerConstruction.terminalGraphStep_of_parentPowers`.

## What stays open

Every analytic input is a hypothesis: the profile bounds, the bounds for the parent
(`TorusEuler.ScheduledEulerConstruction.exists_scheduledParentMixedJetBounds`), for the flow
(`TorusEuler.ScheduledEulerConstruction.exists_scheduledGraphCoframeBounds`) and for the weight
during the time cutoff, and the inequality between the row of constants and `μ`, which the
schedule provides. The conclusion still has the factor `μ^Ψ`; it is the note's (2.4) and (2.5)
before the old-parent polynomial is absorbed.
-/

@[expose] public section

open Set

namespace TorusEuler.ScheduledEulerConstruction

open HierarchyTwistedProfile

noncomputable section

set_option quotPrecheck false

variable {P : InductiveEulerParameters} (c : ScheduledEulerConstruction P) (n : ℕ)

local notation "Tip" => c.construction.tip n
local notation "Input" => (c.selectedStep n).selected
local notation "Schild" => c.construction.slab (n+2)
local notation "μ" => P.frequency (n+1)
local notation "freq" => P.frequency (n+2)
local notation "next" => P.frequency (n+3)
local notation "depth" => P.stepDepth (n+1)
local notation "a" => c.radiusExponent
local notation "D" => μ ^ (9 : ℕ)
local notation "ell" => (c.selectedStep n).selected.radius
local notation "t₀" => (c.construction.tip n).nextActivation

/-- The common fixed part of the mean and oscillation profile sums: the number of the levels
`1, …, d` times the level constant `hierarchyLevelConstant d K d` of Theorem 5.6 of the paper at
the depth `d`, for the cost `K`. The bounds for the sum of the means and for the oscillatory
part in `ScheduledMixedProfileBounds` have this constant and twice this constant. -/
def terminalGraphProfileSumCost (d : ℕ) (K : ℝ) : ℝ :=
  ((Finset.Icc 1 d).card : ℝ) * hierarchyLevelConstant d K d

/-- The threshold row for the entire measured-to-physical graph estimate.
Here the reserve has already been included in the supplied recurrence
constant K. In detail: for a time order `q`, a depth `d`, the cost `K` of the profile bounds, the
constant `L` of the flow and the constants `Kparent` of the parent, this is
`terminalGraphReadoutCost` at the spatial order `d + q + 1`, with the constants of the four
profile bounds of `ScheduledMixedProfileBounds`: `terminalGraphProfileSumCost d K` for the sum
of the means, twice that for the oscillatory part, `terminalProfileTailFactor d K` for the
remainder and `2 * K ^ 2` for the error of the time cutoff. When this number is at most the
frequency of the parent, `polynomialTimeBounds_of_scheduledMixedProfileBounds` applies.
`TorusEuler.auxiliaryTerminalSmoothness` puts it into the table of its schedule. -/
def terminalProfileGraphReadoutCost (q d : ℕ) (K L : ℝ) (Kparent : ℕ → ℝ) : ℝ :=
  terminalGraphReadoutCost q (d+q+1) L (InductiveEulerStage.stageCoframeOrderConstant Kparent (d+q+1))
    (terminalGraphProfileSumCost d K) (2 * terminalGraphProfileSumCost d K)
    (terminalProfileTailFactor d K) (2 * K ^ 2)

private theorem terminalGraphProfileSumCost_nonneg (d : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ terminalGraphProfileSumCost d K :=
  mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (hierarchyLevelConstant_one_le hK d))

private theorem terminalGraphProfileTailCost_nonneg (d : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ terminalProfileTailFactor d K := by
  unfold terminalProfileTailFactor
  positivity

set_option maxHeartbeats 1700000 in
/-- Extract the four concrete factorial norms from the measured hierarchy.
The sixth power in the mean row supplies the common exponent `54 * e`
when the recurrence loss is `(μ ^ 9) ^ e`. In detail: for a scheduled construction and a step
`n` with parent frequency `μ`, depth `P` and `D = μ ^ 9`, let the profile bounds
`ScheduledMixedProfileBounds n q H K (D ^ e)` hold with `(P + q + 1) + 3 * P ≤ H` and
`P + q + 2 ≤ H`. Then `SelectedProfileGraphTimeBounds n q (54 * e)` holds with the constants
`terminalGraphProfileSumCost P K` for the sum of the means, twice that for the oscillatory
part, `terminalProfileTailFactor P K` for the remainder and `2 * K ^ 2` for the error of the
time cutoff: at the order `P + q + 1`, each of the four norms is at most its constant times
`μ ^ (54 * e)` times its power of the new frequency. This puts the profile bounds into the form
that the readout takes. The proof uses `(D ^ e) ^ 6 = μ ^ (54 * e)` and
`(D ^ e) ^ 2 ≤ (D ^ e) ^ 6`. -/
theorem selectedProfileGraphTimeBounds_of_scheduledMixedProfileBounds {q H e : ℕ} {K : ℝ}
    (hReserve : (depth + q + 1) + 3 * depth ≤ H)
    (hActivationReserve : depth + q + 2 ≤ H)
    (bounds : c.ScheduledMixedProfileBounds n q H K (D ^ e)) :
    c.SelectedProfileGraphTimeBounds n q (54*e)
      (terminalGraphProfileSumCost depth K) (2 * terminalGraphProfileSumCost depth K)
      (terminalProfileTailFactor depth K) (2 * K ^ 2) := by
  let N := depth+q+1
  have hμ : 1 ≤ μ := one_le_two.trans (Input).parent_frequency_ge_two
  have hK : 0 ≤ K := zero_le_one.trans bounds.one_le_cost
  have hM : 0 ≤ terminalGraphProfileSumCost depth K := terminalGraphProfileSumCost_nonneg depth hK
  have hR : 0 ≤ terminalProfileTailFactor depth K := terminalGraphProfileTailCost_nonneg depth hK
  have hFreq : ∀ x : ℝ, 0 ≤ freq ^ x :=
    Real.rpow_nonneg (zero_le_one.trans (Input).child_frequency_ge_one)
  have hLoss6 : (D^e) ^ (6 : ℕ) = μ ^ (54*e) := by
    simp only [← pow_mul]
    congr 1
    ring
  have hLoss2 : (D^e) ^ (2 : ℕ) ≤ μ ^ (54*e) := by
    exact (pow_le_pow_right₀ bounds.one_le_loss (by decide : 2 ≤ (6 : ℕ))).trans_eq hLoss6
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [terminalGraphProfileSumCost, hLoss6] using! bounds.mean N hReserve
  · calc
      _ ≤ (2 * terminalGraphProfileSumCost depth K) * ((D^e)^2) * freq ^ (-5/4 : ℝ) := by
        simpa only [terminalGraphProfileSumCost, mul_assoc] using! bounds.oscillation N hReserve
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hLoss2 (mul_nonneg zero_le_two hM)) (hFreq _)
  · refine (bounds.remainder N hReserve).trans ?_
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hR (one_le_pow₀ hμ)) (hFreq _)
  · calc
      _ ≤ (2 * K ^ 2) * ((D^e)^2) * freq ^ (-5/4 : ℝ) := by
        simpa only [mul_pow, mul_assoc] using! bounds.activation N hActivationReserve
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hLoss2 (by positivity)) (hFreq _)

set_option maxHeartbeats 1200000 in
/-- The actual scheduled mixed profile data give exactly the old-parent
polynomial graph bounds required by the cutoff step. In detail: let `c` be a scheduled
construction and `n` a step, with parent frequency `μ = P.frequency (n + 1)`, new frequency
`λ = P.frequency (n + 2)`, `D = μ ^ 9`, depth `P.stepDepth (n + 1)` and radius exponent `a`.
Assume `P.frequency 0 ≥ e`, `L ≥ 1`, `Kparent m ≥ 0`, `D ^ (max a 1 + 1) ≤ λ ^ (1/2)`, and
`terminalProfileGraphReadoutCost q depth K L Kparent ≤ μ`. Assume the bounds `hCoframe` for the
Jacobian of the inverse flow of the parent, `hParent` for the time derivatives of the parent
velocity with the size `μ ^ B`, and `hEnvelope` for the weight of the wave during the time
cutoff. Assume the profile bounds `ScheduledMixedProfileBounds n q H K (D ^ e)` with the two
order reserves. Then, with `Ψ = terminalGraphReadoutPower q B (54 * e)`, the approximate
solution and its residual satisfy `PolynomialApproximationTimeBounds q Ψ n`, and for every
`m ≤ depth` the mean part satisfies `PolynomialMeanTimeBound q m (Ψ + 9 * (a + 1) * (m + 1 + q)) n`.

These are the bounds (2.4) and (2.5) of the auxiliary note with an explicit power of the
parent frequency in place of the old-parent polynomial; `TorusEuler.auxiliaryTerminalSmoothness`
applies the theorem at every large step. It is a corollary of
`polynomialTimeBounds_of_selectedProfileGraphTimeBounds` by
`selectedProfileGraphTimeBounds_of_scheduledMixedProfileBounds`. -/
theorem polynomialTimeBounds_of_scheduledMixedProfileBounds
    {q B e H : ℕ} {K L : ℝ} {Kparent : ℕ → ℝ}
    (hBase : Real.exp 1 ≤ P.frequency 0)
    (hL : 1 ≤ L) (hKparent : ∀ m, 0 ≤ Kparent m)
    (hOldWave : D ^ (max a 1 + 1) ≤ freq ^ (1 / 2 : ℝ))
    (hCost : terminalProfileGraphReadoutCost q depth K L Kparent ≤ μ)
    (hCoframe : ∀ t ∈ Icc 0 Schild, ∀ m ≤ depth + q + 1, ∀ x, ell ^ m *
      ‖iteratedFDeriv ℝ m (fun y => fderiv ℝ ((Tip).parent.flow t 0)
        ((Tip).parent.flow 0 t y)) x‖ ≤ L * D)
    (hParent : TerminalMixedJetBound 0 Schild q 5 μ (μ ^ B) Kparent (Tip).parent.velocity)
    (hEnvelope : ∀ t ∈ Icc t₀ (t₀ + 1 / (Input).window.physical.rate),
      (Input).centerWeight t ≤ Real.exp 3 * next ^ (-4 : ℝ))
    (hReserve : (depth + q + 1) + 3 * depth ≤ H) (hActivationReserve : depth + q + 2 ≤ H)
    (bounds : c.ScheduledMixedProfileBounds n q H K (D ^ e)) :
    c.PolynomialApproximationTimeBounds q (terminalGraphReadoutPower q B (54*e)) n ∧
      ∀ m ≤ depth, c.PolynomialMeanTimeBound q m
        (terminalGraphReadoutPower q B (54*e) + 9*(a+1)*(m+1+q)) n := by
  have hK := zero_le_one.trans bounds.one_le_cost
  have hM := terminalGraphProfileSumCost_nonneg depth hK
  have hR := terminalGraphProfileTailCost_nonneg depth hK
  exact c.polynomialTimeBounds_of_selectedProfileGraphTimeBounds n
    hBase hL hKparent hM (mul_nonneg zero_le_two hM) hR (by positivity)
    hOldWave hCost hCoframe hParent hEnvelope
    (c.selectedProfileGraphTimeBounds_of_scheduledMixedProfileBounds n hReserve hActivationReserve bounds)

end

end TorusEuler.ScheduledEulerConstruction
