/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/InductiveStageResidualBounds.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.PhysicalVelocityBounds
public import Euler.Torus.Induction.ProfileBounds
public import Euler.Torus.Induction.StepNumericalBudgets

/-!
# The residual of the approximate solution of a step on the schedule: (5.48) and (7.11)

Before the cutoff, the residual `R_V` of a step is the remainder of the expansion plus, for a later
wave, a term with the derivative `χ̃'` of the switch.
`TorusEuler.InductiveEulerStage.OnSlab.residual_of_scheduledLaterSwitch`: if the remainder and the
leading profile have their bounds, `|χ̃'| γ ≤ μ λ₊^(-4)` and the budget of the step holds, then
`‖R_V‖ ≤ λ₊^(-7/2)` in `C^{1,1/2}`. Here `μ`, `λ` and `λ₊` are consecutive frequencies,
`γ(t) = λ^(3/4) |a(t, 0)|`, and the stage satisfies
`TorusEuler.InductiveEulerStage.StageCoefficientCaps`.
`TorusEuler.InductiveEulerStage.OnSlab.residual_of_scheduledZeroSwitch` is the case of the first
wave, and `Euler.Torus.Induction.UniformStageEstimates` uses both.

## Motivation

Before the frequency cutoff, the approximate solution `V` of a step has the residual
`R_V = ∂ₜV + (V·∇)V + ∇Π`. Item 4 of the proof of Theorem 7.1 of the paper (Section 7.2) needs it
small on the scale of the next frequency: `‖R_V‖ ≤ λ₊^(-7/2)` in `C^{1,1/2}`, which is (7.11).
The residual of the new stage and the bound (T3) for its pressure both follow from this after the
cutoff. Does (7.11) hold for the expansion that the induction selects, with a constant taken from
the table of costs? This module proves it, for the first wave and for a later wave.

## The idea

By Lemma 5.8 the residual has two parts. The first is the remainder of the expansion beyond its
depth `P`. In the profile norm of the order two it is at most a constant times
`λ^(-5/4) λ^(-2P/3)`, and reading it in Eulerian variables with two derivatives costs `λ³` up to
a power of `D`, which leaves `λ^(7/4) λ^(-2P/3) ≤ λ² λ^(-2P/3)`. The second part is present for a
later wave only: the derivative `χ̃'` of the switch times the leading wave with its divergence
correction. That profile has the size `γ λ^(-5/4)`, where `γ` is the size of the seed at the
origin relative to its peak, so this part is at most a constant times `λ² |χ̃'| γ`. Together this
is the bound for `R_V` in (5.48).

On the schedule the depth is `P = 6 K` for the next exponent `K`, so `λ^(-2P/3) = λ₊⁻⁴`. The
switch acts while the seed is still small, which gives `|χ̃'| γ ≤ μ λ₊⁻⁴`, the bound (7.10). The
constant times `μ` is at most `λ^(1/16)` by the numerical budget of the step. So
`‖R_V‖ ≤ 2 λ^(2 + 1/16) λ₊⁻⁴ ≤ λ₊^(-7/2)`. The constant of the bound is explicit: a number, times
the square of a coefficient constant of the stage of the order two, times the sum of sixteen
times the constant of the remainder and of the constant of the leading profile. It is one of the
summands of the step entry of the table. This is the scheduled residual bound for the selected
expansion.

## Main results

* **definition** `TorusEuler.InductiveEulerStage.scheduledResidualStepCost`, with
  `TorusEuler.InductiveEulerStage.scheduledResidualTailCost` and
  `TorusEuler.InductiveEulerStage.scheduledResidualParentExponent`: the constant of the bound, the
  constant of the remainder of the order two at the given depth, and the exponent
  `2 (max a 1 + 1) + p` of `D`, where `D⁻ᵃ` is the envelope radius and `Dᵖ` the power in the bound
  for the leading profile.
* **lemma** `TorusEuler.InductiveEulerStage.scheduledResidualGraphCaps`: for `D ≥ 1`, if `Γ` is
  at least the constant and `b` at least the exponent, then the two Eulerian prefactors, of the
  remainder and of the leading profile, are at most `Γ Dᵇ`.
* **family** `TorusEuler.InductiveEulerStage.OnSlab.residual_of_scheduledZeroSwitch`: for every
  stage on a slab with its coefficient bounds, every expansion at the depth of the step whose two
  switching terms are zero, and every numerical budget of the step whose step entry and absolute
  exponent are at least the constant and the exponent above: if the remainder satisfies
  `‖R_P‖_[2] ≤ scheduledResidualTailCost · λ^(-5/4 - 2P/3)`, then `R_V` is of class `C^{1,1/2}`
  with norm at most `λ₊^(-7/2)` at every time of the slab. This is the case of the first wave.
* **family** `TorusEuler.InductiveEulerStage.OnSlab.residual_of_scheduledLaterSwitch`: the same
  conclusion when the leading wave is the later wave of a seed with the switch
  `TorusEuler.waveSwitch`, under two more hypotheses on `[t₀, T]`: the scaled derivatives through
  the order two of the leading profile without the switch are at most
  `γ(t) · primaryCost · Dᵖ λ^(-5/4)`, and `|χ̃'(t)| γ(t) ≤ μ λ₊⁻⁴`, with
  `γ(t) = λ^(3/4) |a(t, 0)|`.

## Relations

Both theorems are corollaries of theorems of `Euler.Torus.Hierarchy.PhysicalVelocityBounds` in the
namespace `TorusEuler.HierarchyTwistedProfile`:
`PhysicalApproximationData.residual_size_of_zeroSwitchGraph` and
`PhysicalApproximationData.residual_size_of_actualLaterGraph`. They insert the coefficient bounds
`TorusEuler.InductiveEulerStage.StageCoefficientCaps` and the inequalities of the budget
`TorusEuler.InductiveEulerParameters.StepNumericalBudget`.

`TorusEuler.uniformPhysicalEstimates_of_laterPrimaryCosts`
(`Euler.Torus.Induction.UniformStageEstimates`) uses the first theorem for the first wave and the
second for every later wave. There the bound for the remainder comes from
`TorusEuler.InductiveEulerStage.OnSlab.exists_inductiveProfileBounds`, the bound for the leading
profile from `TorusEuler.LaterPrimaryCosts`, and the bound for the switch from
`TorusEuler.InductiveEulerTip.SelectedLaterInput.exists_centerWeight_switch_bound`.

## What stays open

The bound for the remainder, the bound for the leading profile and the bound (7.10) for the switch
are hypotheses. They are proved in `Euler.Torus.Induction.ProfileBounds`,
`Euler.Torus.Induction.LaterActivationJetBounds` and `Euler.Torus.Induction.WaveSwitchBound`. The
bound is for the residual before the frequency cutoff; the residual of the new stage is bounded
in `Euler.Torus.Induction.TruncatedChildStage`.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler

open HierarchyTwistedProfile LocalizedAmplitude

noncomputable section

namespace InductiveEulerStage

/-- The measured tail prefactor at the derivative reserve of the scheduled depth. It is the
constant in the bound `‖R_P‖_[2] ≤ cost · λ^(-5/4 - 2P/3)` for the remainder of the expansion of
depth `P`, built from the constants `K` of the recurrence between the levels at the order
`(P + 1) + 3 P`, from the level constant, and from the numbers of products in the remainder. -/
def scheduledResidualTailCost (K : ℕ → ℝ) (depth : ℕ) : ℝ :=
  let Kdepth := K ((depth + 1) + 3 * depth)
  let C := hierarchyLevelConstant depth Kdepth depth
  2 * Kdepth * (C + 1) ^ 2 *
    (1 + ((hierarchyTailPairs depth 0).card : ℝ) + 2 * ((hierarchyTailPairs depth 1).card : ℝ))

/-- The joint graph prefactor for the depth tail and the primary switch profile. It is the
constant of the residual bound of a step: a number times the square of the coefficient constant
of a stage of the order two, times the sum of sixteen times the constant of the remainder and of
the constant `primaryCost` of the leading profile. The step entry of the table of costs is chosen
at least this large. -/
def scheduledResidualStepCost (coefficient K : ℕ → ℝ) (primaryCost : ℝ) (depth : ℕ) : ℝ :=
  6 * ((3 : ℝ) * 2 ^ (2 : ℕ) * (2 * stageCoframeOrderConstant coefficient 2)) ^ (2 : ℕ) *
    (4 ^ (2 : ℕ) * scheduledResidualTailCost K depth + primaryCost)

/-- The common parent power for the two order-two graph estimates. -/
def scheduledResidualParentExponent (a primaryPower : ℕ) : ℕ :=
  (max a 1 + 1) * 2 + primaryPower

/-- The constant of the remainder is not negative when the constants `K` of the recurrence are not
negative. -/
theorem scheduledResidualTailCost_nonneg {K : ℕ → ℝ}
    (hK : ∀ m, 0 ≤ K m) (depth : ℕ) : 0 ≤ scheduledResidualTailCost K depth := by
  have h := hK ((depth + 1) + 3 * depth)
  unfold scheduledResidualTailCost
  positivity

/-- The constant of the residual bound is not negative when the constants `K` of the recurrence
and the constant of the leading profile are not negative. -/
theorem scheduledResidualStepCost_nonneg {coefficient K : ℕ → ℝ} {primaryCost : ℝ}
    (hK : ∀ m, 0 ≤ K m) (hPrimary : 0 ≤ primaryCost) (depth : ℕ) :
    0 ≤ scheduledResidualStepCost coefficient K primaryCost depth := by
  have h := scheduledResidualTailCost_nonneg hK depth
  unfold scheduledResidualStepCost
  positivity

/-- The separate graph factors lie under the common scheduled residual cap: for `D ≥ 1`,
nonnegative constants, `Γ` at least `scheduledResidualStepCost` and `b` at least
`scheduledResidualParentExponent a primaryPower`, the Eulerian prefactor of the remainder, with
the power `D ^ ((max a 1 + 1) * 2)`, and that of the leading profile, with `primaryPower` more,
are both at most `Γ * D ^ b`. The two residual theorems below use it to pass from the two
separate constants to the step entry of the table. Each prefactor is one summand of the cost
times a smaller power of `D`. -/
theorem scheduledResidualGraphCaps (coefficient K : ℕ → ℝ) (primaryCost : ℝ) (depth : ℕ)
    {D Γ : ℝ} {a primaryPower b : ℕ} (hD : 1 ≤ D)
    (hK : ∀ m, 0 ≤ K m) (hPrimary : 0 ≤ primaryCost)
    (hCost : scheduledResidualStepCost coefficient K primaryCost depth ≤ Γ)
    (hPower : scheduledResidualParentExponent a primaryPower ≤ b) :
    (6 * (((3 : ℝ) * 2 ^ (2 : ℕ) * (2 * stageCoframeOrderConstant coefficient 2)) ^ (2 : ℕ)) *
      ((4 : ℝ) ^ (2 : ℕ) * scheduledResidualTailCost K depth) * D ^ ((max a 1 + 1) * 2) ≤ Γ * D ^ b) ∧
    (6 * (((3 : ℝ) * 2 ^ (2 : ℕ) * (2 * stageCoframeOrderConstant coefficient 2)) ^ (2 : ℕ)) *
      primaryCost * D ^ ((max a 1 + 1) * 2 + primaryPower) ≤ Γ * D ^ b) := by
  let G := 6 * ((3 : ℝ) * 2 ^ (2 : ℕ) * (2 * stageCoframeOrderConstant coefficient 2)) ^ (2 : ℕ)
  let tail := (4 : ℝ) ^ (2 : ℕ) * scheduledResidualTailCost K depth
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hTail : 0 ≤ tail :=
    mul_nonneg (by norm_num) (scheduledResidualTailCost_nonneg hK depth)
  have hΓ : 0 ≤ Γ := (scheduledResidualStepCost_nonneg (coefficient := coefficient) hK hPrimary depth).trans hCost
  have hT : G * tail ≤ Γ :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hPrimary) hG).trans hCost
  have hP : G * primaryCost ≤ Γ :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hTail) hG).trans hCost
  have hPowTail : (max a 1 + 1) * 2 ≤ b :=
    (Nat.le_add_right _ _).trans hPower
  exact ⟨mul_le_mul hT (pow_le_pow_right₀ hD hPowTail)
      (pow_nonneg (zero_le_one.trans hD) _) hΓ,
    mul_le_mul hP (pow_le_pow_right₀ hD hPower)
      (pow_nonneg (zero_le_one.trans hD) _) hΓ⟩


/-- At every scheduled depth the order reserve for an order-two tail
is already included in the one used for the velocity readout. -/
theorem scheduledResidualTailCost_eq_of_profileBounds (K : ℕ → ℝ) {depth : ℕ}
    (hDepth : 2 ≤ depth) :
    let H := max (depth + 1) 3 + 3 * depth
    let C := hierarchyLevelConstant depth (K H) depth
    2 * K H * (C + 1) ^ 2 *
      (1 + ((hierarchyTailPairs depth 0).card : ℝ) + 2 * ((hierarchyTailPairs depth 1).card : ℝ)) =
      scheduledResidualTailCost K depth := by
  have hOrder : 3 ≤ depth + 1 := by omega
  simp [scheduledResidualTailCost, max_eq_left hOrder]

namespace OnSlab

variable {P : InductiveEulerParameters} {i : ℕ} {activationOld T : ℝ}
  {parent : InductiveEulerStage P i activationOld} {hT : 0 < T} {k : Vec3}
  {ι : Type*} {cost : InductiveEulerParameters.StepCosts ι}
  {a jetPower lossPower absolutePower primaryPower : ℕ}
  {cutoffConstant primaryCost : ℝ} {coefficient K : ℕ → ℝ}

local notation "depth" => P.stepDepth i
local notation "parentFreq" => P.frequency i
local notation "freq" => P.frequency (i + 1)
local notation "nextFreq" => P.frequency (i + 2)
local notation "D" => parentFreq ^ (9 : ℕ)
local notation "radius" => (D ^ a)⁻¹
local notation "width" => freq ^ (-1 / 2 : ℝ)
local notation "I" => Icc (0 : ℝ) T
local notation "graphConstant" => stageCoframeOrderConstant coefficient 2

set_option maxHeartbeats 1200000 in
/-- The exact order-two depth tail gives the scheduled residual estimate
for the selected first wave with both activation sources zero.

Statement: let `d` be a stage of index `i` on a slab `[0, T]`, `cfg` an expansion over it at the
depth of the step, `num` the numerical budget of the step `i` for a table `cost`, and `caps` the
coefficient bounds of the stage with the radius `(D ^ a)⁻¹` and the phase width
`freq ^ (-1 / 2)`. Assume that the step entry of the table at this depth is at least
`scheduledResidualStepCost coefficient K primaryCost depth`, that the absolute exponent of the
budget is at least `scheduledResidualParentExponent a primaryPower`, that the remainder of the
expansion has norm of the order two at most
`scheduledResidualTailCost K depth * freq ^ hierarchyOscExponent (depth + 1)`, and that the two
switching terms of the leading input are zero. Then at every time of the slab the residual of the
approximate solution is of class `C^{1,1/2}` with norm at most `nextFreq ^ (-7 / 2)`.

This is (7.11) for the first wave, whose switch is identically one, and
`TorusEuler.uniformPhysicalEstimates_of_laterPrimaryCosts` uses it for the residual of the first
step. The proof applies the bound for the Eulerian reading of the remainder, in which two
derivatives cost `freq ^ 3` up to a power of `D`, and the two inequalities of the budget that
turn the depth and the constant into powers of the next frequency. -/
theorem residual_of_scheduledZeroSwitch
    (d : parent.OnSlab hT k) (cfg : PhysicalApproximationData d.geometry parent.pressure depth)
    (num : P.StepNumericalBudget i a jetPower lossPower absolutePower cutoffConstant cost)
    (caps : StageCoefficientCaps d a D radius width freq coefficient)
    (hCoefficient : ∀ m, 0 ≤ coefficient m) (hK : ∀ m, 0 ≤ K m)
    (hPrimaryCost : 0 ≤ primaryCost)
    (hCost : scheduledResidualStepCost coefficient K primaryCost depth ≤ cost.step depth)
    (hPower : scheduledResidualParentExponent a primaryPower ≤ absolutePower)
    (hTail : unweightedSeminorm False radius width 2 hT (cfg.operators.remainder cfg.profiles depth) ≤
      scheduledResidualTailCost K depth * freq ^ hierarchyOscExponent (depth + 1))
    (hLeading : cfg.leading.leadingSwitch = 0) (hCompletion : cfg.leading.completionSwitch = 0) :
    ∀ t ∈ I, SpatialHolderHalf 1 (cfg.residual t) ∧
      spatialHolderHalfNorm 1 (cfg.residual t) ≤ nextFreq ^ (-7 / 2 : ℝ) := by
  have hμ : 1 ≤ parentFreq := one_le_two.trans num.parent_ge_two
  have hD : 1 ≤ D := one_le_pow₀ hμ
  have hCaps := scheduledResidualGraphCaps coefficient K primaryCost depth hD hK hPrimaryCost
    hCost (hPower.trans num.absolute_exponent)
  have hRaw := cfg.residual_size_of_zeroSwitchGraph
    (a := a) (bExp := P.exponentParameter) (qNext := P.order (i + 2))
    (Ctail := scheduledResidualTailCost K depth) (L := graphConstant) (μ := parentFreq)
    hLeading hCompletion d.deformationOn.flow d.smooth_velocity (fun t _ => parent.periodic_velocity t)
    caps.label_pos caps.phase_pos hD num.child_ge_two (stageCoframeOrderConstant_ge_one coefficient hCoefficient 2)
    (scheduledResidualTailCost_nonneg hK depth) caps.label_inverse.le rfl caps.carrier
    (caps.scaledCoframe 2) hTail (by simpa only [mul_assoc] using hCaps.1)
    P.exponentParameter_ge hμ rfl num.step_rate_mul_parent
  simpa only [← P.frequency_step (i + 1)] using hRaw

set_option maxHeartbeats 1500000 in
/-- The same tail budget and the exact primary-curl activation estimate
give the scheduled residual bound for the chosen later wave.

Statement: under the hypotheses of `residual_of_scheduledZeroSwitch` on the stage, the budget,
the costs and the remainder, let the leading input of the expansion be the later wave of a seed
`w` on the envelope with the switch `waveSwitch t₀ r`, and write
`γ t = freq ^ (3 / 4) * ‖center t‖` for the size of the seed at the origin relative to its peak.
Assume on `[t₀, T]` that the leading profile without the switch, with its divergence correction,
has all scaled derivatives through the order two at most
`γ t * (primaryCost * D ^ primaryPower * freq ^ (-5 / 4))`, and that
`|deriv (waveSwitch t₀ r) t| * γ t ≤ parentFreq * nextFreq ^ (-4)`. Then at every time of the
slab the residual of the approximate solution is of class `C^{1,1/2}` with norm at most
`nextFreq ^ (-7 / 2)`.

This is (7.11) for a later wave, and `TorusEuler.uniformPhysicalEstimates_of_laterPrimaryCosts`
uses it for the residual of every later step. The residual is the reading of the remainder plus
the derivative of the switch times the reading of the leading profile. The first part is bounded
as for the first wave. The second is at most a constant times `freq ^ 2 * |χ̃'| γ`, and the
hypothesis on the switch is the bound (7.10) of the paper. -/
theorem residual_of_scheduledLaterSwitch
    (d : parent.OnSlab hT k) (cfg : PhysicalApproximationData d.geometry parent.pressure depth)
    (num : P.StepNumericalBudget i a jetPower lossPower absolutePower cutoffConstant cost)
    (caps : StageCoefficientCaps d a D radius width freq coefficient)
    (hCoefficient : ∀ m, 0 ≤ coefficient m) (hK : ∀ m, 0 ≤ K m)
    (hPrimaryCost : 0 ≤ primaryCost)
    (hCost : scheduledResidualStepCost coefficient K primaryCost depth ≤ cost.step depth)
    (hPower : scheduledResidualParentExponent a primaryPower ≤ absolutePower)
    (hTail : unweightedSeminorm False radius width 2 hT (cfg.operators.remainder cfg.profiles depth) ≤
      scheduledResidualTailCost K depth * freq ^ hierarchyOscExponent (depth + 1))
    {t₀ r Cenv : ℝ} {center : ℝ → Vec3}
    (w : SeedOn (fun t x => fderiv ℝ (parent.velocity t) (parent.flow 0 t x))
      (fun t x => labelWaveVector parent.flow 0 x k t) center t₀ T radius D Cenv)
    (reg : w.HierarchyRegularity r width)
    (hEven : ∀ t ∈ Icc t₀ T, Function.Even (w.amplitude t))
    (hLeading : cfg.leading = PhysicalLeadingInput.ofLaterWave d.geometry w reg
      d.deformationOn.flow d.smooth_velocity (fun t _ => parent.periodic_velocity t)
      (fun t ht => parent.odd_velocity t (d.subset ht)) hEven)
    (hPrimary : ∀ t ∈ Icc t₀ T, PhaseJetBound 2
      ((freq ^ (3 / 4 : ℝ) * ‖center t‖) * (primaryCost * D ^ primaryPower * freq ^ (-5 / 4 : ℝ)))
      (scaledPhaseProfile radius width (PhysicalApproximationData.activationPrimary
        (h := width) w d.geometry.inverse t)))
    (hSwitch : ∀ t ∈ Icc t₀ T,
      |deriv (waveSwitch t₀ r) t| * (freq ^ (3 / 4 : ℝ) * ‖center t‖) ≤
        parentFreq * nextFreq ^ (-4 : ℝ)) :
    ∀ t ∈ I, SpatialHolderHalf 1 (cfg.residual t) ∧
      spatialHolderHalfNorm 1 (cfg.residual t) ≤ nextFreq ^ (-7 / 2 : ℝ) := by
  have hμ : 1 ≤ parentFreq := one_le_two.trans num.parent_ge_two
  have hD : 1 ≤ D := one_le_pow₀ hμ
  have hΓ (t : ℝ) (_ : t ∈ Icc t₀ T) : 0 ≤ freq ^ (3 / 4 : ℝ) * ‖center t‖ :=
    mul_nonneg (Real.rpow_nonneg (zero_le_two.trans num.child_ge_two) _) (norm_nonneg _)
  have hCaps := scheduledResidualGraphCaps coefficient K primaryCost depth hD hK hPrimaryCost
    hCost (hPower.trans num.absolute_exponent)
  have hRaw := cfg.residual_size_of_actualLaterGraph
    (a := a) (p := primaryPower) (bExp := P.exponentParameter) (qNext := P.order (i + 2))
    (Ctail := scheduledResidualTailCost K depth) (L := graphConstant) (μ := parentFreq)
    w reg d.deformationOn.flow d.smooth_velocity (fun t _ => parent.periodic_velocity t)
    (fun t ht => parent.odd_velocity t (d.subset ht)) hEven hLeading
    hD num.child_ge_two (stageCoframeOrderConstant_ge_one coefficient hCoefficient 2)
    (scheduledResidualTailCost_nonneg hK depth) hPrimaryCost caps.label_inverse.le rfl caps.carrier
    (caps.scaledCoframe 2) hTail hPrimary hΓ
    (fun t ht => by simpa only [← P.frequency_step (i + 1)] using hSwitch t ht)
    (by simpa only [mul_assoc] using hCaps.1) (by simpa only [mul_assoc] using hCaps.2)
    P.exponentParameter_ge hμ rfl num.step_rate_mul_parent
  simpa only [← P.frequency_step (i + 1)] using hRaw

end OnSlab
end InductiveEulerStage

end

end TorusEuler
