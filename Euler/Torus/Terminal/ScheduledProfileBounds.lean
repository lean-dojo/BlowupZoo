/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalScheduledProfileBounds.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.StageCoefficientCaps
public import Euler.Torus.Terminal.InductiveTerminalLeadingTime
public import Euler.Torus.Terminal.InductiveTerminalSwitchTime
public import Euler.Torus.Terminal.ScheduledMeanBounds
public import Euler.Torus.Terminal.ScheduledRelayCoefficients
public import Euler.Torus.Terminal.ScheduledSourceCoefficients
public import Euler.Torus.Terminal.ScheduledTransverseTime
public import Euler.Torus.Terminal.SelectedHierarchyTime
public import Euler.Torus.Terminal.SelectedRelayTime

/-!
# The bounds of the expansion for the time derivatives of its profiles

Differentiated in time, the profiles of a scheduled step keep their sizes up to a power of the
parent frequency `μ`. `TorusEuler.ScheduledEulerConstruction.exists_scheduledProfileBounds`: if the
parent satisfies `StageTimeBounds q A (j+1)` and `L⁶ λ^(-1/12) ≤ 1` for `L = (μ⁹)^e` and the new
frequency `λ`, then `ScheduledMixedProfileBounds j (q+1) H (K H) L` holds. The structure bounds the
oscillatory part, the sum of the means, the remainder and the error of the time cutoff. The theorem
needs a radius exponent and a first frequency above two floors, and
`TorusEuler.auxiliaryTerminalSmoothness` applies it.

## Motivation

Do the profiles of the expansion of step `j` keep their sizes when they are differentiated in
time? Section 2 of the auxiliary note on terminal smoothness, in its paragraph on the sources and
the expansion, says that the proof of Theorem 5.6 of the paper applies in the norms
`J_q(f) = ∑_{i ≤ q} Tⁱ ‖∂ₜ^i f‖ / i!` when each power of the parent bound `𝖣` is replaced by a
constant times a power of the parent frequency `μ = λ_{j-1}`. It concludes that the oscillatory
part of the expansion is of size `λ^(-5/4)`, the sum of the means of size `λ^(-5/2)`, the
remainder of size `λ^(-5/4) λ^(-2P/3)` and the error of the time cutoff of size `λ^(-5/4)`, with
`λ = λ_j` and `P` the depth. This module proves these four bounds for every later step of a
scheduled construction, from the time bounds of the parent. The passage to Eulerian fields starts
from them. The module serves the auxiliary theorem on terminal smoothness, not Theorem 1.1.

## The idea

The time derivative of a profile is taken at a fixed label and a fixed phase. The proof of
Theorem 5.6 uses the parent and the wave only through a short list of estimates: for the
coefficients, for the residual of the parent along the flow, for the leading profile, for the mean
solve, for the transverse solve, for the divergence correction and for the relay term, which are
the bounds (5.8), (5.10), (5.22), (5.12), (5.21), (5.31) and (5.32) of the paper. Each of them holds
in the norms `J_q` at the price of a constant times a power of `D = μ⁹`. The factorials in `J_q`
turn the Leibniz rule in time into a convolution, so a product costs what it costs without time
derivatives. The mean solve gains one time order: the mean at the order `q` needs its source at
the order `q - 1` only. The residual of the parent enters the expansion through the source of the
first mean alone, so it is needed at the order `q - 1` only, and this is what the induction on the
time order provides.

The module has two parts. The first takes the estimates of the list as hypotheses, all with one
cost `K` and one loss `L` such that `L⁶ λ^(-1/12) ≤ 1`, and concludes by the induction over the
levels of the expansion. The second proves each estimate of the list for a scheduled step from
the time bounds of its parent. Each comes with its own table of constants and its own power of
`D`. The loss `L` is `D^e` with `e` the sum of the exponents, and the cost at the order reserve
`H` is a constant `K H` that dominates the seven tables up to the order `H`.

## Main results

Step `j` of a scheduled construction builds the stage `j + 2` from the stage `j + 1`, so
`μ = λ_{j+1}` and `λ = λ_{j+2}` below; `T` is the length of the time slab of the child.

* **definition** `TorusEuler.ScheduledEulerConstruction.terminalProfileTimeNorm`: the norm `J_q`
  built on the unweighted norm of order `m` of Appendix D, over all of `[0, T]`, with the label
  length and the phase length of the step.
* **definition** `TorusEuler.ScheduledEulerConstruction.terminalAmplitudeTimeNorm`: the norm `J_q`
  built on the weighted norm of order `m`, over the times `[t₀, T]` after the activation time `t₀`
  of the wave, with the weight `1/γ`. Here `γ(t) = λ^(3/4) |a(t, 0)|` is the amplitude of the wave
  at the origin divided by its peak value. The time derivatives do not act on the weight.
* **definition** `TorusEuler.ScheduledEulerConstruction.terminalMeasuredLevels`: the table of the
  norms of the profiles and sources of the expansion, level by level. The oscillatory ones are
  measured in the weighted `J_q`, the means in the unweighted `J_q` and the sources of the means
  in the unweighted `J_{q-1}`.
* **definition** `TorusEuler.ScheduledEulerConstruction.ScheduledMixedProfileBounds`: the four
  bounds of step `j` at the time order `q`, with a cost `K ≥ 1`, a loss `L ≥ 1` and an order
  reserve `H`. For the orders `m` with `m + 3P ≤ H`: the oscillatory part of the expansion is at
  most a constant times `L² λ^(-5/4)` in the weighted norm, the sum of the means at most a
  constant times `L⁶ λ^(-5/2)` and the remainder at most a constant times `λ^(-5/4 - 2P/3)` in the
  unweighted norm. For `m + 1 ≤ H` the error of the time cutoff is at most `2 (K L)² λ^(-5/4)` in
  the weighted norm. The constants depend on `K` and `P` only.
* **family** `TorusEuler.ScheduledEulerConstruction.scheduledMixedProfileBounds_of_rows`: for
  every step of a scheduled construction, if `1 ≤ K`, `1 ≤ L`, `L⁶ λ^(-1/12) ≤ 1` and the
  estimates of the list hold in the norms above with the constant `K L`, then
  `ScheduledMixedProfileBounds j q H K L` holds.
* **family** `TorusEuler.ScheduledEulerConstruction.exists_scheduledProfileBounds`: there are a
  floor `a₀ ≥ 16` for the radius exponent and a floor `N` for the first frequency such that, for
  all `a ≥ a₀`, `q` and `A`, there are an exponent `e` and costs `K H ≥ 1`, nondecreasing in `H`,
  with the following property. For every scheduled construction with radius exponent `a`, first
  frequency at least `N` and the given strength constant, every step `j` and every `H`: if the
  parent satisfies `StageTimeBounds q A (j + 1)` and `L = D^e` satisfies `L⁶ λ^(-1/12) ≤ 1`, then
  `ScheduledMixedProfileBounds j (q + 1) H (K H) L` holds.

## Relations

The second theorem collects the estimates of the list from
`TorusEuler.ScheduledEulerConstruction.exists_scheduledParentCoefficientTimeBounds` (coefficients
of the parent), `TorusEuler.ScheduledEulerConstruction.scheduledTimeSourceCoefficientBounds`
(coefficients of the sources and the residual),
`TorusEuler.ScheduledEulerConstruction.exists_scheduledMeanTimeBounds` (mean solve),
`TorusEuler.ScheduledEulerConstruction.exists_scheduledTransverseTimeBudget` (transverse solve),
`TorusEuler.InductiveEulerTip.SelectedLaterInput.exists_leadingTimeJetBudget` and
`TorusEuler.InductiveEulerTip.SelectedLaterInput.exists_switchTimeJetBudget` (leading profile and
time cutoff), and `TorusEuler.ScheduledEulerConstruction.exists_scheduledWaveRelayTimeCoefficients`
with `TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.selectedLinearTimeEstimates`
(divergence correction and relay). The induction over the levels is
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.selectedTimeHierarchyBounds`. The
common cost is `TorusEuler.InductiveEulerStage.stageCoframeOrderConstant`.

`ScheduledMixedProfileBounds` is the hypothesis of
`TorusEuler.ScheduledEulerConstruction.polynomialTimeBounds_of_scheduledMixedProfileBounds`
(`Euler.Torus.Terminal.ScheduledGraphFromProfiles`), which passes to Eulerian fields. The proof of
`TorusEuler.auxiliaryTerminalSmoothness` applies `exists_scheduledProfileBounds` and that theorem.

## What stays open

The time bounds of the parent, `StageTimeBounds q A (j + 1)`, are a hypothesis: they are the
hypothesis of the induction on the time order. The smallness `L⁶ λ^(-1/12) ≤ 1` is a hypothesis
too. It holds for all large `j` on the schedules of the auxiliary theorem, and it is proved where
the theorem is applied. The bounds are for the profiles, as functions of time, label and phase;
nothing is said here about Eulerian fields. The mean pressures are not bounded, and they are not
used. The costs `K H` and the exponent `e` are not computed.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler.ScheduledEulerConstruction

open HierarchyTwistedProfile

local notation "Q²(" m ")" => hierarchyQuadraticConstant (Fin 4) m ^ (2 : ℕ)

noncomputable section

section

set_option quotPrecheck false

variable {P : InductiveEulerParameters} (c : ScheduledEulerConstruction P) (j : ℕ)

local notation "d" => (c.selectedStep j).selected
local notation "tip" => c.construction.tip j
local notation "cfg" => (c.selectedStep j).selected.approximation
local notation "geom" => (c.selectedStep j).selected.parent.geometry
local notation "freq" => P.frequency (j+2)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The full-slab mixed seminorm in the selected label and phase scales. For a profile `f` of
step `j` it is `∑_{i ≤ q} Tⁱ ‖∂ₜ^i f‖_[m] / i!`, the norm `J_q` of the auxiliary note built on the
unweighted norm of order `m` of Appendix D of the paper, with the envelope radius of the step as
label length and the width of its wave profile as phase length; `T` is the length of the time
slab of the child. The means, the remainder and the residual of the parent are measured in it. -/
abbrev terminalProfileTimeNorm (q m : ℕ) :
    Seminorm ℝ (HierarchyTwistedProfile (c.construction.slab (j+2)) (d).carrier E) :=
  timeJetSeminorm (d).time_pos q (unweightedSeminorm False (d).radius (d).width m (d).time_pos)

/-- The active-slab mixed seminorm with the actual central amplitude weight. For a profile `f`
of step `j` it is `∑_{i ≤ q} Tⁱ ‖∂ₜ^i f‖_[m],γ / i!`, the norm `J_q` of the auxiliary note built on
the weighted norm of order `m` of Appendix D of the paper. That norm uses the times from the
activation of the wave to the end of the slab and divides the profile at each time by the
amplitude of the wave at the origin relative to its peak. The division is made after the time
derivative is taken. The oscillatory profiles and the error of the time cutoff are measured in
it. -/
abbrev terminalAmplitudeTimeNorm (q m : ℕ) :
    Seminorm ℝ (HierarchyTwistedProfile (c.construction.slab (j+2)) (d).carrier E) :=
  timeJetSeminorm (d).time_pos q
    (amplitudeSeminorm False (d).radius (d).width m (d).time_pos (tip).next_activation_nonnegative
      (d).regularity.start_lt_end.le (d).centerWeight (d).centerWeight_continuous (d).centerWeight_pos)

/-- The mean force uses a time derivative less than the retained profiles. This is the table of
the norms of the profiles and sources of the expansion of step `j`, by order and level, in the form
that the induction over the levels takes: the oscillatory profiles, their pressures and their
sources in `terminalAmplitudeTimeNorm` at the time order `q`, the means in
`terminalProfileTimeNorm` at the order `q`, and the sources of the means, with the residual of the
parent, in `terminalProfileTimeNorm` at the order `q - 1`. The hypotheses on the transverse solve
and on the relay in `scheduledMixedProfileBounds_of_rows` are stated with its entries. -/
abbrev terminalMeasuredLevels (q : ℕ) : HierarchyMeasuredLevels :=
  HierarchyMeasuredLevels.ofProfilesWithMeanForce (cfg).operators (cfg).profiles (d).depth
    (cfg).leading.completionSwitch (cfg).parentResidual freq
    (zero_le_one.trans (d).child_frequency_ge_one) (terminalProfileTimeNorm c j q)
    (terminalProfileTimeNorm c j (q-1)) (terminalAmplitudeTimeNorm c j q)
    (terminalAmplitudeTimeNorm c j q)

/-- The final scalar is determined by the retained depth and the fixed
analytic cost at the derivative reserve. -/
def terminalProfileTailFactor (depth : ℕ) (K : ℝ) : ℝ :=
  let C := hierarchyLevelConstant depth K depth
  2 * K * (C+1)^2 * (1 + ((hierarchyTailPairs depth 0).card : ℝ) +
    2 * ((hierarchyTailPairs depth 1).card : ℝ))

/-- Quantitative bounds for all available spatial orders on the actual
selected finite expansion and its activation correction.

The statement is for step `j` at the time order `q`, with a cost `K ≥ 1`, a loss `L ≥ 1` and an
order reserve `H`; `λ` is the frequency of the new wave, `P` the depth of the expansion `W` and
`C` the level constant `hierarchyLevelConstant P K P`. For every order `m` with `m + 3P ≤ H`: the
oscillatory part `W - ⟨W⟩` is at most `2 P C L² λ^(-5/4)` in `terminalAmplitudeTimeNorm`
(`oscillation`), the phase average `⟨W⟩`, which is the sum of the means, is at most
`P C L⁶ λ^(-5/2)` in `terminalProfileTimeNorm` (`mean`), and the remainder `R_P` of (5.30) is at
most `terminalProfileTailFactor P K · λ^(-5/4 - 2P/3)` in `terminalProfileTimeNorm` (`remainder`).
For every `m` with `m + 1 ≤ H` the sum of the two terms that the derivative of the time cutoff
leaves is at most `2 (K L)² λ^(-5/4)` in `terminalAmplitudeTimeNorm` (`activation`).

These are the bounds (5.37) and (5.38) of Theorem 5.6 of the paper and the bound for the error of
the time cutoff, for the time derivatives through order `q`, as the auxiliary note states them at
the end of its paragraph on the sources and the expansion. The passage to Eulerian fields takes
this structure as its hypothesis. -/
structure ScheduledMixedProfileBounds (q H : ℕ) (K L : ℝ) : Prop where
  one_le_cost : 1 ≤ K
  one_le_loss : 1 ≤ L
  oscillation : ∀ m, m + 3 * (d).depth ≤ H →
    terminalAmplitudeTimeNorm c j q m
      ((cfg).profiles.velocity (d).depth - (cfg).operators.average ((cfg).profiles.velocity (d).depth)) ≤
      2 * ((Finset.Icc 1 (d).depth).card : ℝ) * hierarchyLevelConstant (d).depth K (d).depth *
        L ^ 2 * freq ^ (-5 / 4 : ℝ)
  mean : ∀ m, m + 3 * (d).depth ≤ H →
    terminalProfileTimeNorm c j q m ((cfg).operators.average ((cfg).profiles.velocity (d).depth)) ≤
      ((Finset.Icc 1 (d).depth).card : ℝ) * hierarchyLevelConstant (d).depth K (d).depth *
        L ^ 6 * freq ^ (-5 / 2 : ℝ)
  remainder : ∀ m, m + 3 * (d).depth ≤ H →
    terminalProfileTimeNorm c j q m ((cfg).operators.remainder (cfg).profiles (d).depth) ≤
      terminalProfileTailFactor (d).depth K * freq ^ hierarchyOscExponent ((d).depth+1)
  activation : ∀ m, m + 1 ≤ H →
    terminalAmplitudeTimeNorm c j q m ((cfg).leading.leadingSwitch + (cfg).leading.completionSwitch) ≤
      2 * (K * L) ^ 2 * freq ^ (-5 / 4 : ℝ)

set_option maxHeartbeats 4500000 in
/-- Aggregate the fitted primitive rows on the same selected profiles.

For step `j` of a scheduled construction, let `1 ≤ K`, `1 ≤ L` and `L⁶ λ^(-1/12) ≤ 1`, and assume
the following estimates in the norms `terminalProfileTimeNorm` and `terminalAmplitudeTimeNorm` at
the time order `q`, each with the constant `K L` and for the orders up to `H`. The scaled rows of
the inverse Jacobian of the flow and the scaled wave vector, which are the coefficients of the
label and phase derivatives in the sources, are bounded so that the products of (5.39) cost at
most `K L` for a label derivative and `K L λ^(3/2)` for a phase derivative (`hrow`, `hRowCap`,
`hFastCap`). The residual of the parent along the flow is at most `K L λ^(-5/2)` at the time
order `q - 1` (`hResidual`). The leading profile with `λ` times its pressure, and the first term
left by the time cutoff, are at most `K L λ^(-5/4)` (`hSeed`, `hSwitch`). The mean solve is
bounded from the time order `q - 1` of its source at one more order (`hMean`), and the transverse
solve at each level from its source (`hOsc`). The divergence correction and the relay term gain
the factor `λ⁻¹` at the cost of one order (`hComplete`, `hRelay`). Then
`ScheduledMixedProfileBounds j q H K L` holds.

This separates the induction over the levels from the proof of the single estimates, which
`exists_scheduledProfileBounds` supplies. The first three bounds are those of
`selectedTimeHierarchyBounds`. The bound for the error of the time cutoff adds the first term
and its divergence correction, which is bounded by `hComplete` and `hSwitch`. -/
theorem scheduledMixedProfileBounds_of_rows {q H : ℕ} {K L : ℝ}
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hSmall : L ^ 6 * freq ^ (-1 / 12 : ℝ) ≤ 1)
    (rowCap : ℕ → ℝ)
    (hrow : ∀ m, m + 1 ≤ H → ∀ i : Fin 3,
      terminalProfileTimeNorm c j q m (scaledCoframeRowProfile (d).radius (geom).inverse i) ≤ rowCap m)
    (hRowCap : ∀ m, m + 1 ≤ H → 2 * (3 * Q²(m) * rowCap m) ≤ K * L)
    (hFastCap : ∀ m, m + 1 ≤ H →
      (2 * Q²(m)) * terminalProfileTimeNorm c j q m
          (scaledPhaseCoefficientProfile (d).width (geom).covector) ≤ K * L * freq ^ (3 / 2 : ℝ))
    (hResidual : ∀ m, m + 1 ≤ H → terminalProfileTimeNorm c j (q - 1) m (cfg).parentResidual ≤
      K * L * freq ^ hierarchyMeanExponent 2)
    (hSeed : ∀ m ≤ H, terminalAmplitudeTimeNorm c j q m (cfg).leading.output.V +
      freq * terminalAmplitudeTimeNorm c j q m (cfg).leading.output.p ≤ K * L * freq ^ hierarchyOscExponent 1)
    (hSwitch : ∀ m ≤ H, terminalAmplitudeTimeNorm c j q m (cfg).leading.leadingSwitch ≤
      K * L * freq ^ (-5 / 4 : ℝ))
    (hMean : ∀ m, m + 1 ≤ H → ∀ f hf,
      terminalProfileTimeNorm c j q m ((cfg).solvers.solveMean f hf).val.B ≤
        K * L * terminalProfileTimeNorm c j (q - 1) (m+1) f)
    (hOsc : ∀ m ≤ H, ∀ i ∈ Finset.Icc 2 (d).depth,
      (terminalMeasuredLevels c j q).osc m i ≤ K * L * (terminalMeasuredLevels c j q).oscSource m i)
    (hComplete : ∀ m, m + 1 ≤ H → ∀ v, (cfg).operators.average v = 0 →
      terminalAmplitudeTimeNorm c j q m ((cfg).solvers.complete v) ≤
        K * L * freq ^ (-1 : ℝ) * terminalAmplitudeTimeNorm c j q (m+1) v)
    (hRelay : ∀ m, m + 1 ≤ H → ∀ i ∈ Finset.Icc 2 ((d).depth+1),
      terminalAmplitudeTimeNorm c j q m ((cfg).operators.relayAtLevel (cfg).profiles (cfg).leading.completionSwitch i) ≤
        K * L * (freq ^ (-1 : ℝ) * ((terminalMeasuredLevels c j q).osc (m+1) (i-1) +
          (terminalMeasuredLevels c j q).oscSource (m+1) (i-1)))) :
    c.ScheduledMixedProfileBounds j q H K L := by
  -- the induction over the levels, at each order `m` that leaves the reserve `3 * depth`
  let data (m : ℕ) (hm : m + 3 * (d).depth ≤ H) :=
    (cfg).selectedTimeHierarchyBounds (d).leadingRelayData q (d).depth_ge_two hm
      (d).parent.deformationOn.flow (d).parent.smooth_velocity (fun t _ => (tip).parent.periodic_velocity t)
      (tip).next_activation_nonnegative (d).regularity.start_lt_end.le (isClosed_tsupport _) (d).leading_inactive
      (d).radius (d).width (d).regularity.envelope_pos.ne' (d).regularity.phase_pos.ne' (d).centerWeight
      (d).centerWeight_continuous (d).centerWeight_pos (d).centerWeight_le_one
      (d).child_frequency_ge_one hL hK hSmall rowCap hrow hRowCap hFastCap hResidual hSeed
      hMean hOsc hComplete hRelay
  -- its last three conclusions are the bounds for the oscillatory part, the means, the remainder
  refine ⟨hK,hL,fun m hm => (data m hm).2.2.1,fun m hm => (data m hm).2.2.2.1,
    fun m hm => (data m hm).2.2.2.2,?_⟩
  -- the error of the time cutoff: its first term plus the divergence correction of that term
  intro m hm
  let W := terminalAmplitudeTimeNorm (E := Vec3) c j q m
  let A := K * L
  let R := freq ^ (-5 / 4 : ℝ)
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le hK hL
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hR : 0 ≤ R := Real.rpow_nonneg (zero_le_one.trans (d).child_frequency_ge_one) _
  have hF : freq ^ (-1 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (d).child_frequency_ge_one (by norm_num)
  -- the divergence correction costs `A / λ ≤ A` and one more order of the first term
  have hs : W (cfg).leading.completionSwitch ≤ A * (A * R) := by
    rw [(d).leadingRelayData.completion_switch]
    have h := hComplete m hm _ (d).leadingRelayData.activation_mean
    have hnext := hSwitch (m+1) hm
    refine h.trans ?_
    calc
      _ ≤ (A * 1) * (A * R) := mul_le_mul
        (mul_le_mul_of_nonneg_left hF hA₀) hnext (apply_nonneg _ _) (by positivity)
      _ = _ := by ring
  calc
    W ((cfg).leading.leadingSwitch + (cfg).leading.completionSwitch) ≤
        W (cfg).leading.leadingSwitch + W (cfg).leading.completionSwitch := map_add_le_add _ _ _
    _ ≤ A * R + A * (A * R) :=
      add_le_add (hSwitch m ((Nat.le_succ _).trans hm)) hs
    _ ≤ 2 * A ^ 2 * R := by
      calc
        _ ≤ A * (A * R) + A * (A * R) :=
          add_le_add (le_mul_of_one_le_left (mul_nonneg hA₀ hR) hA) le_rfl
        _ = _ := by ring

end

set_option maxHeartbeats 9000000 in
open InductiveEulerTip.SelectedLaterInput in
/-- At every actual later stage, the parent jet bound supplies a single
polynomial loss for the complete mixed hierarchy and activation profile.
Its degree is independent of the derivative reserve and the selected depth.

Fix a strength constant at least `2`. There are a floor `a₀ ≥ 16` for the radius exponent and a
floor `N ≥ exp 1` for the first frequency such that, for all `a ≥ a₀`, `q` and `A`, there are an
exponent `e` and costs `K H ≥ 1`, nondecreasing in `H`, for which the following holds. Let `c` be
a scheduled construction with radius exponent `a`, first frequency at least `N` and the given
strength constant, let `j` be a step and `H` an order reserve, and put `L = (λ_{j+1}⁹)^e`. If the
parent satisfies the time bounds `StageTimeBounds q A (j + 1)` and `L⁶ λ_{j+2}^(-1/12) ≤ 1`, then
`ScheduledMixedProfileBounds j (q + 1) H (K H) L` holds: the bounds of the expansion hold for the
time derivatives through order `q + 1`, with the loss `L`.

This is the step of the auxiliary note from the time order `q` of the parent to the time order
`q + 1` of the profiles of the child, before the passage to Eulerian fields; the proof of
`auxiliaryTerminalSmoothness` applies it. The proof bounds the coefficients of the step from the
time bounds of the parent, derives from them each hypothesis of
`scheduledMixedProfileBounds_of_rows` with its own table of constants and its own power of
`λ_{j+1}⁹`, and takes for `e` the sum of the exponents and for `K H` a constant above the seven
tables at all orders up to `H`. -/
theorem exists_scheduledProfileBounds (strength : ℝ) (hStrength : 2 ≤ strength) :
    ∃ (a₀ : ℕ) (N : ℝ), 16 ≤ a₀ ∧ Real.exp 1 ≤ N ∧
      ∀ (a q A : ℕ), a₀ ≤ a → ∃ (e : ℕ) (K : ℕ → ℝ),
        (∀ H, 1 ≤ K H) ∧ Monotone K ∧
        ∀ {P : InductiveEulerParameters} (c : ScheduledEulerConstruction P) (j H : ℕ),
          c.radiusExponent = a → N ≤ P.frequency 0 → P.strengthConstant = strength →
          c.construction.stages.StageTimeBounds q A (j+1) →
          ((P.frequency (j+1) ^ (9 : ℕ)) ^ e)^6 * P.frequency (j+2)^(-1 / 12 : ℝ) ≤ 1 →
          c.ScheduledMixedProfileBounds j (q+1) H (K H) ((P.frequency (j+1) ^ (9 : ℕ)) ^ e) := by
  -- thresholds that do not depend on the time order: mean solve, transverse solve, leading
  -- profile and time cutoff
  obtain ⟨aMean, haMean, mean⟩ := exists_scheduledMeanTimeBounds
  obtain ⟨aOsc, Krec, _, hKrec, osc⟩ := exists_scheduledTransverseTimeBudget
  obtain ⟨aSeed, haSeed, seed⟩ := exists_leadingTimeJetBudget 16
  obtain ⟨Cswitch, Nswitch, hCswitch, _, sw⟩ := exists_switchTimeJetBudget strength hStrength
  let a₀ := max aMean (max aOsc aSeed)
  let N := max (Real.exp 1) Nswitch
  refine ⟨a₀, N, haMean.trans (le_max_left _ _), le_max_left _ _, ?_⟩
  intro a q A ha
  -- at the time order `q`: the coefficients of the parent, then the constants of each estimate
  obtain ⟨E, C, hC, parent⟩ := exists_scheduledParentCoefficientTimeBounds q A
  obtain ⟨eMean, Kmean, hKmean, mean⟩ := mean q E C hC
  obtain ⟨Kosc, hKosc, osc⟩ := osc q E C hC
  obtain ⟨Kcoeff, hKcoeff, coeff⟩ := exists_scheduledTransverseTimeCoefficientBounds q E C hC
  obtain ⟨Kseed, hKseed, seed⟩ := seed (q+1) (4*E) Kcoeff Cswitch hKcoeff hCswitch
  obtain ⟨Krelay, hKrelay, relay⟩ := exists_scheduledWaveRelayTimeCoefficients q E C hC
  -- the seven tables of constants: label coefficients, phase coefficient, residual, mean solve,
  -- transverse solve, leading profile, divergence correction and relay
  let Kslow (m : ℕ) := 2 * (3 * Q²(m) * terminalLabelTimeSeminormCost C (q+1) m)
  let Kfast (m : ℕ) := 2 * Q²(m) * terminalLabelTimeSeminormCost C (q+1) m
  let Kres (m : ℕ) := terminalLabelTimeSeminormCost C q m
  let Ktrans (m : ℕ) := transverseTimeCost 1 m (q+1) (Krec m) (Kosc m)
  let Klin (m : ℕ) := WaveRelayTimeCoefficients.terminalWaveRelayTimeOrderCost m * (Krelay m)^2
  let rows : Fin 7 → ℕ → ℝ := ![Kslow, Kfast, Kres, Kmean, Ktrans, Kseed, Klin]
  have hKs (m : ℕ) : 0 ≤ Kslow m := by
    exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (terminalLabelTimeSeminormCost_nonneg hC _ _))
  have hKf (m : ℕ) : 0 ≤ Kfast m :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (terminalLabelTimeSeminormCost_nonneg hC _ _)
  have hKr (m : ℕ) : 0 ≤ Kres m := terminalLabelTimeSeminormCost_nonneg hC _ _
  have hKt (m : ℕ) : 0 ≤ Ktrans m := by
    have hv := terminalApplyFieldCost_nonneg Vec3 Vec3 m
    have hp := terminalApplyFieldCost_nonneg Vec3 ℝ m
    have hr := hKrec m
    have ho := hKosc m
    unfold Ktrans transverseTimeCost
    positivity
  have hKl (m : ℕ) : 0 ≤ Klin m := mul_nonneg
    (WaveRelayTimeCoefficients.terminalWaveRelayTimeOrderCost_nonneg m) (sq_nonneg _)
  have hRows (i : Fin 7) (m : ℕ) : 0 ≤ rows i m := by
    fin_cases i
    · exact hKs m
    · exact hKf m
    · exact hKr m
    · exact hKmean m
    · exact hKt m
    · exact hKseed m
    · exact hKl m
  -- one cost above the seven tables up to each order, and one exponent above all powers of `D`
  let rowCost (m : ℕ) := ∑ i : Fin 7, rows i m
  have hCost (m : ℕ) : 0 ≤ rowCost m := Finset.sum_nonneg (fun i _ => hRows i m)
  let K := InductiveEulerStage.stageCoframeOrderConstant rowCost
  have hK (H : ℕ) : 1 ≤ K H := InductiveEulerStage.stageCoframeOrderConstant_ge_one rowCost hCost H
  let eOsc := 20 + 4 * E * (q + 2)
  let eSeed := leadingTimeParentPower (q+1) (4*E)
  let eRelay := max (6 * E) (a + 2 * E)
  let e := a + E + (eMean + a) + eOsc + eSeed + 2 * eRelay
  refine ⟨e, K, hK, InductiveEulerStage.stageCoframeOrderConstant_mono hCost, ?_⟩
  intro P c j H haEq hBase hStrengthEq hParent hSmall
  -- step `j` of a scheduled construction: frequency `freq` of the new wave, parent scale `D`
  let d := (c.selectedStep j).selected
  let tip := c.construction.tip j
  let cfg := d.approximation
  let geom := d.parent.geometry
  let freq := P.frequency (j+2)
  let D := P.frequency (j+1) ^ (9 : ℕ)
  have hrMean : aMean ≤ c.radiusExponent := (le_max_left aMean (max aOsc aSeed)).trans (ha.trans haEq.ge)
  have hrOsc : aOsc ≤ c.radiusExponent := (le_max_left aOsc aSeed).trans
    ((le_max_right aMean _).trans (ha.trans haEq.ge))
  have hrSeed : aSeed ≤ c.radiusExponent := (le_max_right aOsc aSeed).trans
    ((le_max_right aMean _).trans (ha.trans haEq.ge))
  have hr : 16 ≤ c.radiusExponent := haSeed.trans hrSeed
  have hμ : 2 ≤ P.frequency (j+1) := d.parent_frequency_ge_two
  -- the time bounds of the parent give the bounds for the coefficients of the step
  have hRaw := parent c j hμ hParent
  have hD : 1 ≤ D := one_le_two.trans d.parent_scale_ge_two
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hf : 0 < freq := zero_lt_one.trans_le d.child_frequency_ge_one
  let L := D ^ e
  have hK₀ : 0 ≤ K H := zero_le_one.trans (hK H)
  -- an entry of a table at an order up to `H` times a power `D^b` with `b ≤ e` is below `K H * L`
  have hFit (i : Fin 7) {m b : ℕ} (hm : m ≤ H) (hb : b ≤ e) :
      rows i m * D ^ b ≤ K H * L := by
    have hRow : rows i m ≤ rowCost m := Finset.single_le_sum
      (fun k _ => hRows k m) (Finset.mem_univ i)
    exact mul_le_mul (hRow.trans (InductiveEulerStage.le_stageCoframeOrderConstant rowCost hCost hm))
      (pow_le_pow_right₀ hD hb) (pow_nonneg hD₀ _) hK₀
  -- the single estimates on this step: source coefficients, mean solve, transverse solve and
  -- its coefficients, time cutoff, relay coefficients
  have hSources := c.scheduledTimeSourceCoefficientBounds j q E hC hr hRaw
  have hMean := mean c j hrMean ((le_max_left _ _).trans hBase) hμ hRaw
  have hOsc := osc c j hrOsc hRaw
  have hCoeff := coeff c j hr hRaw
  have hSwitch := (sw d ((le_max_right _ _).trans hBase) hStrengthEq).2.2.1
  obtain ⟨R, hRelay⟩ := relay c j hr hRaw
  -- the leading profile: the coefficients of its amplitude equation are those of the step
  let osc := geom.oscillation
  let gen (t : ℝ) (x : Vec3) := affineWaveAmplitudeOperator
    (fderiv ℝ (tip.parent.velocity t) (tip.parent.flow 0 t x)) (labelWaveVector tip.parent.flow 0 x d.carrier t)
  let pre (t : ℝ) (x : Vec3) := hierarchyRelayPressureAmplitudeCoefficient
    (fderiv ℝ (tip.parent.velocity t) (tip.parent.flow 0 t x))
    (freq⁻¹ • labelWaveVector tip.parent.flow 0 x d.carrier t)
  have hGenEq (t : ℝ) (ht : t ∈ Icc 0 (c.construction.slab (j+2))) (x : Vec3) :
      affineWaveAmplitudeOperator (osc.strain t x) (osc.covector t x) = gen t x := by
    have hv := geom.transverse_values ht x
    exact congrArg₂ affineWaveAmplitudeOperator hv.2.1 hv.2.2
  have hPreEq (t : ℝ) (ht : t ∈ Icc 0 (c.construction.slab (j+2))) (x : Vec3) :
      hierarchyRelayPressureAmplitudeCoefficient (osc.strain t x) (freq⁻¹ • osc.covector t x) = pre t x := by
    have hv := geom.transverse_values ht x
    exact congrArg₂ hierarchyRelayPressureAmplitudeCoefficient hv.2.1
      (congrArg (fun z : Vec3 => freq⁻¹ • z) hv.2.2)
  have hSmooth := contDiffOn_transverseTimeCoefficients osc freq hf.ne'
  have hGenSmooth := hSmooth.1.congr (fun x hx => (hGenEq x.1 hx.1 x.2).symm)
  have hPreSmooth := hSmooth.2.2.1.congr (fun x hx => (hPreEq x.1 hx.1 x.2).symm)
  have hLead := seed d hrSeed hGenSmooth hPreSmooth (hCoeff.1.congr hGenEq)
    (hCoeff.2.1.congr hPreEq) (fun i _ t => hSwitch i t)
  -- the divergence correction and the relay term, from the bounds for the relay coefficients
  have hLin (m : ℕ) (hm : m + 1 ≤ H) := by
    have hRelayPower : max (6 * E) (c.radiusExponent + 2 * E) = eRelay := by simp [eRelay, haEq]
    let B := Krelay m * D ^ max (6 * E) (c.radiusExponent + 2 * E)
    have hB : 0 ≤ B := mul_nonneg (hKrelay m) (pow_nonneg hD₀ _)
    have hCap : WaveRelayTimeCoefficients.terminalWaveRelayTimeOrderCost m * B ^ 2 ≤ K H * L := by
      have hb : 2 * eRelay ≤ e := by dsimp only [e]; omega
      calc
        _ = Klin m * D ^ (2 * eRelay) := by
          rw [show B = Krelay m * D ^ eRelay by simp [B, hRelayPower], mul_pow, ← pow_mul, Nat.mul_comm eRelay 2]
          unfold Klin
          ring
        _ ≤ _ := hFit 6 (by omega) hb
    exact cfg.selectedLinearTimeEstimates d.leadingRelayData d.parent.deformationOn.flow
      d.parent.smooth_velocity (fun t _ => tip.parent.periodic_velocity t) d.radius d.width
      d.regularity.envelope_pos.ne' (q+1) m hf tip.next_activation_nonnegative d.regularity.start_lt_end.le
      d.centerWeight d.centerWeight_continuous d.centerWeight_pos R (hRelay m) hB hCap
  let rowCap (m : ℕ) := terminalLabelTimeSeminormCost C (q+1) m * D ^ (c.radiusExponent + E)
  -- the hypotheses of `scheduledMixedProfileBounds_of_rows`, in its order
  apply c.scheduledMixedProfileBounds_of_rows j (hK H) (one_le_pow₀ hD) hSmall rowCap
  · intro m _ i
    exact (hSources m).1 i
  · intro m hm
    have he : a+E ≤ e := by dsimp only [e]; omega
    calc
      _ = Kslow m * D ^ (a+E) := by unfold Kslow rowCap; rw [haEq]; ring
      _ ≤ _ := hFit 0 (by omega) he
  · intro m hm
    have he : E ≤ e := by dsimp only [e]; omega
    calc
      _ ≤ (2 * Q²(m)) * (terminalLabelTimeSeminormCost C (q+1) m * D ^ E * freq ^ (3/2:ℝ)) :=
        mul_le_mul_of_nonneg_left (hSources m).2.1 (by positivity)
      _ = (Kfast m * D ^ E) * freq ^ (3/2:ℝ) := by unfold Kfast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hFit 1 (by omega) he) (Real.rpow_nonneg hf.le _)
  · intro m hm
    have he : E ≤ e := by dsimp only [e]; omega
    rw [show hierarchyMeanExponent 2 = (-5/2:ℝ) by norm_num [hierarchyMeanExponent]]
    simpa only [Nat.add_sub_cancel] using (hSources m).2.2.trans
      (mul_le_mul_of_nonneg_right (hFit 2 (by omega) he) (Real.rpow_nonneg hf.le _))
  · intro m hm
    have he : eSeed ≤ e := by dsimp only [e]; omega
    rw [show hierarchyOscExponent 1 = (-5/4:ℝ) by norm_num [hierarchyOscExponent]]
    exact (hLead m).1.trans (mul_le_mul_of_nonneg_right (hFit 5 hm he) (Real.rpow_nonneg hf.le _))
  · intro m hm
    have he : eSeed ≤ e := by dsimp only [e]; omega
    exact (hLead m).2.trans (mul_le_mul_of_nonneg_right (hFit 5 hm he) (Real.rpow_nonneg hf.le _))
  · intro m hm f hf'
    have he : eMean+a ≤ e := by dsimp only [e]; omega
    have hcap : Kmean m * D ^ (eMean+c.radiusExponent) ≤ K H * L := by
      rw [haEq]
      exact hFit 3 (by omega) he
    rw [Nat.add_sub_cancel]
    exact (hMean m f hf').trans (mul_le_mul_of_nonneg_right hcap
      (apply_nonneg (terminalProfileTimeNorm (E := Vec3) c j q (m+1)) f))
  · intro m hm i hi
    have he : eOsc ≤ e := by dsimp only [e]; omega
    exact (hOsc m i hi).trans (mul_le_mul_of_nonneg_right (hFit 4 hm he)
      ((terminalMeasuredLevels c j (q+1)).nonneg m i).1)
  · intro m hm v hv
    rw [Real.rpow_neg_one]
    exact (hLin m hm).1 v hv
  · intro m hm i hi
    rw [Real.rpow_neg_one]
    exact (hLin m hm).2 i hi

end

end TorusEuler.ScheduledEulerConstruction
