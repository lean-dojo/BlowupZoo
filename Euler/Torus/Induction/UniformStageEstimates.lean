/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/InductiveUniformStageEstimates.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Induction.MeasuredStageReadout
public import Euler.Torus.Induction.ProfileBounds
public import Euler.Torus.Induction.ScheduledConstruction
public import Euler.Torus.Induction.StagePressureBounds
public import Euler.Torus.Induction.StageResidualBounds
public import Euler.Torus.Launch.FirstWavePrimaryPressureBound

/-!
# The estimates of one step with constants fixed before the schedule

One table of costs, fixed before the schedule of frequencies, serves the estimates of every step.
`TorusEuler.uniformPhysicalEstimates_of_laterPrimaryCosts` proves this from a record
`TorusEuler.LaterPrimaryCosts` of two estimates for the leading wave of a later step: every selected
wave has a scheduled stage on every schedule with a large first frequency and the numerical budget
for the table. `TorusEuler.finiteTimeSingularity_of_laterPrimaryCosts` derives
`TorusEuler.FiniteTimeSingularity` from the same record, and `Euler.Torus.FiniteTimeSingularity`
applies it.

## Motivation

The paper chooses the function of (1.13) so that it bounds every fixed-order constant of the
estimates of Sections 3 to 7 (Section 1.5), and the proof of Theorem 7.1 then replaces these
constants by powers of the frequencies. This is possible only if the constants do not depend on
the schedule. Is that true for the estimates that items 4 to 6 of the proof of Theorem 7.1 use,
for the first wave and for every later wave? This module proves it. It chooses one table of
constants and a few exponents from the estimates of the earlier modules, and shows that on every
schedule that satisfies the numerical inequalities of a step for this table, every selected wave
has its expansion, truncated in frequency, with all the bounds of the step. It then reduces
Theorem 1.1 to two estimates for the leading wave of a later step.

## The idea

Each estimate of a step is proved in its own module with an explicit constant: the sizes of the
approximate velocity, the bounds on the pulled-back profile for the flow, the residual, and the
Hessian of the pressure. Each constant is a function of the depth and of constants that do not
depend on the schedule: those of the coefficients of a stage, those of the recurrence between the
levels of the expansion, the Bernstein constants, the constants of the frequency cutoff, and the
constants of the leading wave. The table of costs is built from them. Its step entry at a depth
is the sum of the four constants at that depth, its mean entry is the constant of the mean, its
analytic row is the Bernstein constant of the parent, and its tail entry is the tail constant of
the cutoff. The exponent `a` of the envelope radius is the largest of the floors of the
estimates. The loss of the recurrence is `Dʳ` with `r = 2a + b₀`, and one more exponent is the
largest of the three exponents of `D` in the estimates of the velocity, the residual and the
pressure.

With these choices one argument serves every selected wave. The bounds on the levels of the
expansion come from the recurrence. They give the bound for the Hessian of the pressure, the
frequency cutoff with its bounds, the sizes of the velocity and the bounds for the flow, and
these are assembled into a scheduled stage. The first wave and a later wave differ in two inputs
only, which belong to the leading wave: the upper bound for the Hessian of its pressure, and the
residual, which for a later wave contains the derivative of the switch. For the first wave the
bound for the pressure is proved in the folder `Launch/`, and there is no switch. For a later
wave the bound for the pressure and the bound for the profile that the derivative of the switch
multiplies are the two hypotheses of this module. These are the same quantitative estimates and
the same cutoff at every selected stage.

## Main results

* **definition** `TorusEuler.LaterPrimaryCosts`: two estimates for the leading wave of every later
  step, with constants fixed before the schedule: a floor for the radius exponent `a`; a constant
  and an exponent `e(a)` such that the Hessian of the leading pressure is at most
  `C D^(e(a)) λ^(-1/4)` as a quadratic form; and a constant such that the leading profile without
  the switch, with its divergence correction, has scaled derivatives through the order two at
  most `γ(t) C D^(a+27) λ^(-5/4)`. Here `D = μ⁹` for the parent frequency `μ`, `λ` is the new
  frequency and `γ(t) = λ^(3/4) |a(t, 0)|`.
* **family** `TorusEuler.uniformPhysicalEstimates_of_laterPrimaryCosts`: given these two
  estimates, `TorusEuler.UniformPhysicalEstimates` holds for a table with one analytic row. That
  is: for every strength constant `C ≥ 2`, envelope constant `Cenv ≥ 0` and floor for `a` there are
  the exponents, a cutoff constant, a floor for the first frequency and a table of costs such that,
  on every schedule with first frequency at least the floor and with the numerical budget of the
  step, every selected first wave and every selected later wave over the tip of a finite sequence
  of steps has a scheduled stage with the fixed dyadic cutoff function.
* **construction** `TorusEuler.finiteTimeSingularity_of_laterPrimaryCosts`: the two estimates imply
  `TorusEuler.FiniteTimeSingularity`.

## Relations

The proof collects the constants of
`TorusEuler.InductiveEulerStage.OnSlab.exists_inductiveProfileBounds`
(`Euler.Torus.Induction.ProfileBounds`),
`TorusEuler.InductiveEulerStage.exists_stageCoefficientCaps`
(`Euler.Torus.Hierarchy.StageCoefficientCaps`),
`TorusEuler.InductiveEulerStage.exists_stagePressureGeometryCaps`,
`TorusEuler.exists_inductiveCutoffBudget` (`Euler.Torus.Induction.CutoffBudget`), and of the two
leading seeds, `TorusEuler.InductiveFirstWaveSelection.exists_leadingSeedCost` and
`TorusEuler.InductiveEulerTip.SelectedLaterInput.exists_leadingSeedCost`. It then applies
`TorusEuler.InductiveEulerStage.potential_hessian_upper_of_actualStageLevels`, the two residual
theorems of `Euler.Torus.Induction.StageResidualBounds`, and
`TorusEuler.SelectedPhysicalStageSeed.exists_scheduledPhysicalStage_of_levels`
(`Euler.Torus.Induction.MeasuredStageReadout`). For the first wave the bound for the leading
pressure is `TorusEuler.InductiveFirstWaveSelection.exists_leading_pressure_hessian_bound`
(`Euler.Torus.Launch.FirstWavePrimaryPressureBound`). For a later wave the bound for the switch
is `TorusEuler.InductiveEulerTip.SelectedLaterInput.exists_centerWeight_switch_bound`.

`finiteTimeSingularity_of_laterPrimaryCosts` is a corollary of
`TorusEuler.finiteTimeSingularity_of_uniformPhysicalEstimates`
(`Euler.Torus.Induction.ScheduledConstruction`). `TorusEuler.nonempty_laterPrimaryCosts`
(`Euler.Torus.FiniteTimeSingularity`) proves the two estimates, and
`TorusEuler.finiteTimeSingularity` is the corollary. `TorusEuler.paperTheorem71` and the proof of
the auxiliary theorem (`Euler.Torus.Terminal.AuxiliaryAssembly`) use the uniform estimates of this
module.

## What stays open

The two estimates of `LaterPrimaryCosts` are hypotheses here. They are proved in
`Euler.Torus.Launch.LaterWavePrimaryPressureBound` and
`Euler.Torus.Induction.LaterActivationJetBounds`. The table of costs and the exponents are not
computed. The schedule is not chosen here; that is done in
`Euler.Torus.Induction.ScheduledConstruction`.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace TorusEuler

open HierarchyTwistedProfile InductiveEulerParameters InductiveEulerStage
open HierarchyTwistedProfile.PhysicalApproximationData

noncomputable section

/-- The remaining wave-specific estimates have fixed costs and parent
powers before the common stage schedule is chosen.

The record holds a floor `radiusFloor` for the exponent `a` of the envelope radius, two constants
`pressureCost ≥ 0` and `activationCost ≥ 0`, an exponent `pressurePower a`, and two estimates
for every selected later wave `d` over a tip of any schedule, with `a ≥ radiusFloor`. Write `μ`
for the frequency of the parent, `λ` for the new frequency and `D = μ⁹`.
`pressure`: on the slab of the new stage the pressure `p₁` of the leading wave satisfies
`v·D²p₁(t, x)v ≤ pressureCost * D ^ (pressurePower a) * λ ^ (-1 / 4) * |v|²` for all `v`. This is
the upper bound for the leading tensor in the proof of Lemma 5.9 of the paper.
`activation`: from the activation time on, the leading profile without the switch, with its
divergence correction, has all scaled derivatives through the order two at most
`d.centerWeight t * (activationCost * D ^ (a + 27) * λ ^ (-5 / 4))`, where `d.centerWeight t` is
`λ ^ (3 / 4)` times the length of the seed at the origin. This bounds the switching term of the
residual in Lemma 5.8.

These are the two estimates that `TorusEuler.uniformPhysicalEstimates_of_laterPrimaryCosts` takes
as hypotheses. `TorusEuler.nonempty_laterPrimaryCosts` proves that the record has an instance. -/
structure LaterPrimaryCosts where
  radiusFloor : ℕ
  pressureCost : ℝ
  pressurePower : ℕ → ℕ
  activationCost : ℝ
  pressure_nonneg : 0 ≤ pressureCost
  activation_nonneg : 0 ≤ activationCost
  pressure : ∀ {P : InductiveEulerParameters} {n : ℕ} {tip : InductiveEulerTip P n}
    {Cenv : ℝ} {a : ℕ} (d : tip.SelectedLaterInput Cenv a), radiusFloor ≤ a →
    ∀ t ∈ Icc 0 (P.slab (n + 2) tip.nextActivation), ∀ x v : Vec3,
      ⟪v, fderiv ℝ (gradient (d.approximation.leadingPressure t)) x v⟫_ℝ ≤
        (pressureCost * (P.frequency (n + 1) ^ (9 : ℕ)) ^ (pressurePower a) *
          P.frequency (n + 2) ^ (-1 / 4 : ℝ)) * ‖v‖ ^ 2
  activation : ∀ {P : InductiveEulerParameters} {n : ℕ} {tip : InductiveEulerTip P n}
    {Cenv : ℝ} {a : ℕ} (d : tip.SelectedLaterInput Cenv a), radiusFloor ≤ a →
    ∀ t ∈ Icc tip.nextActivation (P.slab (n + 2) tip.nextActivation), PhaseJetBound 2
      (d.centerWeight t * (activationCost * (P.frequency (n + 1) ^ (9 : ℕ)) ^ (a + 27) *
        P.frequency (n + 2) ^ (-5 / 4 : ℝ)))
      (scaledPhaseProfile d.radius d.width (activationPrimary (h := d.width) d.seed d.parent.geometry.inverse t))

set_option maxHeartbeats 5500000 in
/-- Choose the shared costs from the analytic estimates, and use the exact
first and later leading inputs to produce the two physical constructors.

Statement: if the two estimates of `LaterPrimaryCosts` hold, then
`UniformPhysicalEstimates Unit` holds. So for every strength constant at least `2`, every
envelope constant `Cenv ≥ 0` and every floor for the radius exponent there are an exponent `a` at
least the floor, three exponents, a cutoff constant, a floor for the first frequency and a table
of costs with step entries at least one, such that on every schedule with first frequency at
least the floor and with the numerical budget of the step, every selected first wave and every
selected later wave has a scheduled stage whose cutoff function is the fixed dyadic one.

This is the statement that the constants of items 4 to 6 of the proof of Theorem 7.1 do not
depend on the schedule, which is what allows the schedule to be chosen after them.
`TorusEuler.finiteTimeSingularity_of_uniformPhysicalEstimates` and the scheduled constructions use
it. The proof first takes the constants of the estimates and defines the exponents and the table:
the step entry is the sum of the costs of the velocity, of the flow, of the residual and of the
pressure. A common argument then treats any selected wave given two inputs, the upper bound for
the Hessian of its leading pressure and the bound for its residual: it takes the level bounds
from the recurrence, the pressure bound, the cutoff with its bounds, and assembles the scheduled
stage. The first wave supplies the two inputs from its own bounds, with no switch. A later wave
supplies them from the two hypotheses and from the bound for the derivative of the switch. -/
theorem uniformPhysicalEstimates_of_laterPrimaryCosts (primary : LaterPrimaryCosts) : UniformPhysicalEstimates Unit := by
  intro strength Cenv aMin hStrength _
  -- the thresholds and constants of the estimates for the leading waves and for the recurrence
  obtain ⟨Nswitch, hNswitch, hSwitch⟩ := InductiveEulerTip.SelectedLaterInput.exists_centerWeight_switch_bound
    strength hStrength
  obtain ⟨seedFirst, hSeedFirst, hFirst⟩ := InductiveFirstWaveSelection.exists_leadingSeedCost
  obtain ⟨Aseed, seedLater, _, _, hLater⟩ := InductiveEulerTip.SelectedLaterInput.exists_leadingSeedCost
  obtain ⟨Cfirst, hCfirst, hFirstPressure⟩ := InductiveFirstWaveSelection.exists_leading_pressure_hessian_bound
  obtain ⟨aRec, bRec, haRec, _, hProfileSelect⟩ := OnSlab.exists_inductiveProfileBounds
  -- the radius exponent, the loss exponent and the common exponent of the powers of `D`
  let a := max aRec (max aMin (max Aseed primary.radiusFloor))
  let r := 2 * a + bRec
  let eLead := max (2 * a) (primary.pressurePower a)
  let eRes := scheduledResidualParentExponent a (a + 27)
  let eVel := max a 1 + 1 + 6 * r
  let ePressure := stagePressureExponent a r eLead
  let power := max eVel (max eRes ePressure)
  let seedCost m := max (seedFirst m) (seedLater m)
  have hSeedCost m : 0 ≤ seedCost m := (hSeedFirst m).trans (le_max_left _ _)
  have haA : aRec ≤ a := le_max_left _ _
  have haMin : aMin ≤ a := (le_max_left _ _).trans (le_max_right _ _)
  have haSeed : Aseed ≤ a := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have haPrimary : primary.radiusFloor ≤ a := (le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have ha₇ : 7 ≤ a := (by decide : 7 ≤ 30).trans (haRec.trans haA)
  -- the constants of the recurrence, of the coefficients, of the parent and of the cutoff
  obtain ⟨K, hK, _, hProfile⟩ := hProfileSelect seedCost hSeedCost
  have hK₀ (m : ℕ) : 0 ≤ K m := zero_le_one.trans (hK m)
  obtain ⟨coefficient, hCoefficient, hCaps⟩ := exists_stageCoefficientCaps
  obtain ⟨bernstein, _, hBernsteinBounds⟩ := exists_velocity_bernstein_bounds_through_depth
  obtain ⟨Kgeom, Kparent, hKgeom, hKparent, hPressureCaps⟩ := exists_stagePressureGeometryCaps
  obtain ⟨Ccutoff, Kcutoff, hCcutoff, hKcutoff, hCutoff⟩ := exists_inductiveCutoffBudget
  -- the table of costs: its step entry is the sum of the four costs of a step
  let Clead := max Cfirst primary.pressureCost
  have hClead : 0 ≤ Clead := hCfirst.trans (le_max_left _ _)
  let Clevel depth := scheduledVelocityLevelConstant K depth
  have hLevel₀ (depth : ℕ) : 0 ≤ Clevel depth :=
    zero_le_one.trans (hierarchyLevelConstant_one_le (hK₀ _) depth)
  let velCost depth := scheduledVelocityStepCost coefficient K depth
  let jetCost depth := 1 + 40 * profileFlowJetConstant coefficient depth (Clevel depth)
  let resCost depth := scheduledResidualStepCost coefficient K primary.activationCost depth
  let presCost depth := stagePressureCost depth Kgeom Kparent (Clevel depth) Clead
  let cost : StepCosts Unit :=
    { analytic := fun _ _ depth => scheduledVelocityParentCost bernstein depth
      cutoffTail := Kcutoff
      step := fun depth => velCost depth + jetCost depth + resCost depth + presCost depth
      mean := scheduledVelocityMeanCost coefficient K }
  have hVelNonneg depth : 0 ≤ velCost depth :=
    (scheduledVelocityCosts_nonneg hCoefficient hK₀ depth).1
  have hJetOne depth : 1 ≤ jetCost depth := by
    have hb := one_le_profileFlowJetConstant coefficient hCoefficient depth (hLevel₀ depth)
    dsimp [jetCost]
    linarith only [hb]
  have hResNonneg depth : 0 ≤ resCost depth := scheduledResidualStepCost_nonneg hK₀ primary.activation_nonneg depth
  have hPresNonneg depth : 0 ≤ presCost depth :=
    stagePressureCost_nonneg depth (zero_le_one.trans hKgeom) hKparent (hLevel₀ depth) hClead
  have hMajorizes depth : 1 ≤ cost.step depth ∧ velCost depth ≤ cost.step depth ∧
      jetCost depth ≤ cost.step depth ∧ resCost depth ≤ cost.step depth ∧ presCost depth ≤ cost.step depth := by
    dsimp only [cost]
    have hv := hVelNonneg depth
    have hj := hJetOne depth
    have hr := hResNonneg depth
    have hp := hPresNonneg depth
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  -- one argument for any selected wave, given the bounds for its leading pressure and residual
  have common {P : InductiveEulerParameters} {i : ℕ} {oldActivation activation : ℝ}
      {parent : InductiveEulerStage P i oldActivation} {k : Vec3} {hT : 0 < P.slab (i + 1) activation}
      {d : parent.OnSlab hT k} {b : PhysicalApproximationData d.geometry parent.pressure (P.stepDepth i)}
      (s : SelectedPhysicalStageSeed d b a seedCost) (properties : PhysicalApproximationProperties b)
      (hBase : 1 ≤ P.frequency 0)
      (num : P.StepNumericalBudget i a (profileFlowJetPower r) r power Ccutoff cost)
      (hLead : ∀ t ∈ Icc 0 (P.slab (i + 1) activation), ∀ x v : Vec3,
        ⟪v, fderiv ℝ (gradient (b.leadingPressure t)) x v⟫_ℝ ≤
          (Clead * (P.frequency i ^ (9 : ℕ)) ^ eLead * P.frequency (i + 1) ^ (-1 / 4 : ℝ)) * ‖v‖ ^ 2)
      (hResidual : ∀
        (caps : StageCoefficientCaps d a (P.frequency i ^ (9 : ℕ))
          (((P.frequency i ^ (9 : ℕ)) ^ a)⁻¹) (P.frequency (i + 1) ^ (-1 / 2 : ℝ))
          (P.frequency (i + 1)) coefficient),
        unweightedSeminorm False (((P.frequency i ^ (9 : ℕ)) ^ a)⁻¹)
          (P.frequency (i + 1) ^ (-1 / 2 : ℝ)) 2 hT (b.operators.remainder b.profiles (P.stepDepth i)) ≤
          scheduledResidualTailCost K (P.stepDepth i) *
            P.frequency (i + 1) ^ hierarchyOscExponent (P.stepDepth i + 1) →
        ∀ t ∈ Icc 0 (P.slab (i + 1) activation),
          spatialHolderHalfNorm 1 (b.residual t) ≤ P.frequency (i + 2) ^ (-7 / 2 : ℝ)) :
      ∃ stage : ScheduledPhysicalStage parent b properties a, stage.symbol = dyadicMultiplierCutoff := by
    let depth := P.stepDepth i
    have hμ := one_le_two.trans num.parent_ge_two
    have hf := one_le_two.trans num.child_ge_two
    have hDepth : 2 ≤ depth := (le_max_left _ _).trans num.order_le_depth
    have hOrder : 3 ≤ depth + 1 := by omega
    have ht : activation ∈ Icc 0 (P.slab (i + 1) activation) := ⟨s.activation_nonneg, s.activation_lt.le⟩
    -- the bounds on the coefficients of the parent
    have cap := hCaps d b.time_le_one hμ (zero_lt_one.trans_le hf) ht s.label_covector_norm a ha₇
    have capP := hPressureCaps d b.time_le_one hμ (zero_lt_one.trans_le hf) ht s.label_covector_norm a ha₇
    -- the bounds on the levels of the expansion and on its remainder
    obtain ⟨_, hLevelsRaw, hTailRaw⟩ := hProfile d hBase num.parent_ge_two a haA (depth + 1) hDepth
      b s.relay s.activation_nonneg s.activation_lt s.covector_norm s.carrier_eq s.center_wave
      s.leading_inactive s.weight_continuous s.weight_pos s.weight_le_one
      (fun j _ => s.seed_le j) num.recurrence_small
    have hLevels : ∀ m ≤ depth + 1, ∀ j ∈ Finset.Icc 1 depth,
        HierarchyLevelBound (s.measured (zero_le_two.trans num.child_ge_two))
          (P.frequency (i + 1)) ((P.frequency i ^ (9 : ℕ)) ^ r) (Clevel depth) m j := by
      simpa only [max_eq_left hOrder, Clevel, scheduledVelocityLevelConstant] using hLevelsRaw
    have hTailEq := scheduledResidualTailCost_eq_of_profileBounds K hDepth
    rw [hTailEq] at hTailRaw
    -- the upper bound for the Hessian of the pressure of the expansion
    have hPress := potential_hessian_upper_of_actualStageLevels d b properties
      (by omega : 1 ≤ depth) capP hμ hf (hLevel₀ depth) hClead (isClosed_tsupport _)
      s.leading_inactive s.activation_nonneg s.activation_lt.le s.gamma s.weight_continuous
      s.weight_pos s.weight_le_one (fun m hm j hj =>
        hLevels m ((Finset.mem_Icc.mp hm).2.trans (by omega))
          j (Finset.mem_Icc.mpr ⟨(by decide : 1 ≤ 2).trans (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2⟩))
      hLead ((le_max_right eRes ePressure).trans ((le_max_right eVel _).trans num.absolute_exponent))
      (hMajorizes depth).2.2.2.2
    -- the frequency cutoff with its bounds, and the assembly of the scheduled stage
    have hCut := hCutoff b properties hDepth (one_le_pow₀ hf : 1 ≤ P.frequency (i + 1) ^ (5 : ℕ))
    exact s.exists_scheduledPhysicalStage_of_levels properties num hCoefficient hK cap
      (hBernsteinBounds parent hμ depth) ()
      (le_abs_self _) (hMajorizes depth).2.1 le_rfl (le_max_left _ _) (hMajorizes depth).2.2.1
      hLevels (hKcutoff _) hCcutoff hCut (hResidual cap hTailRaw)
      (fun t ht x v => by rw [← b.potential_eq properties ht]; exact hPress t ht x v)
  refine ⟨a, profileFlowJetPower r, r, power, Ccutoff, Nswitch, cost, haMin,
    fun depth => (hMajorizes depth).1, ?_, ?_⟩
  -- the first wave: its leading pressure bound, and its residual without a switch
  · intro P hN _ num d
    have hBase := hNswitch.le.trans hN
    have hD : 1 ≤ P.frequency 0 ^ (9 : ℕ) := one_le_pow₀ hBase
    let s : SelectedPhysicalStageSeed (activation := 0) d.onSlab d.approximation a seedCost :=
      { center := d.origin.amplitude
        covector := d.origin.covector
        activation_nonneg := le_rfl
        activation_lt := d.time_pos
        covector_norm := d.launch_covector_length
        carrier_eq := d.carrier_eq_at_activation
        carrier_le := by
          rw [d.launch_covector_norm]
          exact le_mul_of_one_le_left d.frequency_pos.le hD
        center_wave := d.centerWaveOn
        weight_continuous := d.gamma_continuous
        weight_pos := d.gamma_pos
        weight_le_one := d.gamma_le_one
        leading_inactive := d.leading_inactive
        relay := d.leadingRelayData
        seed_le := fun m => (hFirst d m).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
          (Real.rpow_nonneg d.frequency_pos.le _)) }
    refine common s d.properties hBase num ?_ ?_
    · intro t ht x v
      refine (hFirstPressure P a d t ht x v).trans ?_
      have hPower := pow_le_pow_right₀ hD (le_max_left (2 * a) (primary.pressurePower a))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_left Cfirst primary.pressureCost) hPower (by positivity) hClead)
        (Real.rpow_nonneg d.frequency_pos.le _)) (sq_nonneg _)
    · intro caps hTail t ht
      exact (OnSlab.residual_of_scheduledZeroSwitch d.onSlab d.approximation num caps
        hCoefficient hK₀ primary.activation_nonneg (hMajorizes _).2.2.2.1
        ((le_max_left eRes ePressure).trans (le_max_right eVel _))
        hTail d.leadingSwitch_eq_zero d.completionSwitch_eq_zero t ht).2
  -- a later wave: the two hypotheses and the bound for the derivative of the switch
  · intro P n hLife tip _ hN hStrengthP num d
    have hBase := hNswitch.le.trans hN
    have hD : 1 ≤ P.frequency (n + 1) ^ (9 : ℕ) := one_le_two.trans d.parent_scale_ge_two
    have hf : 0 ≤ P.frequency (n + 2) := zero_le_one.trans d.child_frequency_ge_one
    let s : SelectedPhysicalStageSeed d.parent d.approximation a seedCost :=
      { center := d.selection.crossing.amplitude
        covector := d.selection.crossing.waveVector
        activation_nonneg := tip.next_activation_nonnegative
        activation_lt := d.regularity.start_lt_end
        covector_norm := d.launch_covector_norm
        carrier_eq := d.carrier_eq_launch_pullback
        carrier_le := d.carrier_bound
        center_wave := d.centerWaveOn
        weight_continuous := d.centerWeight_continuous
        weight_pos := d.centerWeight_pos
        weight_le_one := d.centerWeight_le_one
        leading_inactive := d.leading_inactive
        relay := d.leadingRelayData
        seed_le := fun m => (hLater d haSeed m).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (Real.rpow_nonneg hf _)) }
    refine common s d.properties hBase num ?_ ?_
    · intro t ht x v
      refine (primary.pressure d haPrimary t ht x v).trans ?_
      have hPower := pow_le_pow_right₀ hD (le_max_right (2 * a) (primary.pressurePower a))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_right Cfirst primary.pressureCost) hPower (by positivity) hClead)
        (Real.rpow_nonneg hf _)) (sq_nonneg _)
    · intro caps hTail t ht
      exact (OnSlab.residual_of_scheduledLaterSwitch d.parent d.approximation num caps
        hCoefficient hK₀ primary.activation_nonneg (hMajorizes _).2.2.2.1
        ((le_max_left eRes ePressure).trans (le_max_right eVel _)) hTail
        d.seed d.regularity d.seed_even rfl (primary.activation d haPrimary)
        (fun u _ => hSwitch d hN hStrengthP u) t ht).2

end

/-- The selected first and later estimates prove the main theorem on the basic schedule: if the
two estimates of `LaterPrimaryCosts` hold, then `TorusEuler.FiniteTimeSingularity` holds. This
reduces Theorem 1.1 of the paper to an upper bound for the Hessian of the leading pressure and a
bound for the leading profile of every later wave; `TorusEuler.finiteTimeSingularity` applies it to
`TorusEuler.nonempty_laterPrimaryCosts`. It is
`TorusEuler.finiteTimeSingularity_of_uniformPhysicalEstimates` applied to
`uniformPhysicalEstimates_of_laterPrimaryCosts`. -/
theorem finiteTimeSingularity_of_laterPrimaryCosts (primary : LaterPrimaryCosts) :
    FiniteTimeSingularity :=
  finiteTimeSingularity_of_uniformPhysicalEstimates
      (uniformPhysicalEstimates_of_laterPrimaryCosts primary)

end TorusEuler
