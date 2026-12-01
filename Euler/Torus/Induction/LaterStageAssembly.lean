/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/InductiveLaterStageAssembly.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.CenterWeight
public import Euler.Torus.Hierarchy.InductiveTransverseBudget
public import Euler.Torus.Hierarchy.ParentSeedJetBudgets
public import Euler.Torus.Hierarchy.SelectedLinearEstimates
public import Euler.Torus.Induction.LaterWaveSelection
public import Euler.Torus.Induction.ScheduledPhysicalStage
public import Euler.Torus.Induction.WaveSwitchBound

/-!
# A later wave: its weight in time, the bound for its switch, and the step of the induction

For a wave after the first we prove what its step uses beyond the selection: the weight
`0 < γ(t) = λ^(3/4) |a(t, 0)| ≤ 1`, a bound for its switch and a bound for its leading profile. By
`TorusEuler.InductiveEulerTip.SelectedLaterInput.exists_inductiveEulerStep`, a truncation of its
expansion with the estimates of a step then gives the next step of the induction. This needs
`λ_0 ≥ e⁴` and a strength constant at least `18 e³`. `Euler.Torus.Induction.ScheduledConstruction`
uses it for every step after the base, and `Euler.Torus.Induction.UniformStageEstimates` uses the
other facts.

## Motivation

A wave after the first is selected over the last two stages of the induction. Which facts
about it does the step need beyond the selection, and do they give the next step of the
induction once the estimates of the step are known? This module carries the case `j ≥ 2` of the
proof of Theorem 7.1 of the paper (Subsection 7.2): the two conditions (5.5) in label
coordinates, the weight `γ(t) = λ^{3/4} |a(t, 0)|` in which the expansion is measured, the
bound (7.10) for the switch, the bound (5.22) for the leading profile, the bound
`|E_c| ≤ λ^{-1/3}` of (5.50), and the step itself.

## The idea

Write `μ = λ_{j-1}` for the frequency of the parent `U_{j-1}`, `λ = λ_j` for that of the new
wave and `[t_j, S_j]` for its active interval. The selection gives the wave vector `κ` and the
seed `a` at the origin. They solve the wave equations over the gradient of the parent at the
origin, they satisfy (5.5) with `D = μ^9`, `|κ(t_j)| = λ`, and the largest length of `a` on
`[t_j, S_j]` is `λ^{-3/4}`. So `γ` is positive and at most one, and it is continuously
differentiable in time. The constant vector `k_*` of the phase is `κ(t_j)` pulled back to the
labels by the flow of the parent, and the wave vector that the flow transports from `k_*` is
`κ` at the origin; this turns (5.5) into the form that the expansion uses.

For the switch `χ̃`, (6.8) bounds `γ` by `e^3 λ_{j+1}^{-4}` while `χ̃` changes, and
`|χ̃'| ≤ C r` with the growth rate `r`; for a large first frequency `C e^3 r ≤ μ`, which gives
(7.10). The leading profile satisfies (5.22) with a constant times `D^20`. The error of the
gradient at the origin is the sum of the gradients of the remaining oscillation and of the mean
part, at most `C_step λ^{-5/12} ≤ λ^{-1/3}`. Finally, given a truncation of the expansion with
the estimates of a step, the closure theorem for a later wave returns the step: the new stage
`U_j` and the wave between `U_{j-1}` and `U_j`.

## Main results

* **family** `TorusEuler.InductiveEulerTip.SelectedLaterInput.centerWaveOn_labels`: for every
  selected later wave, the wave vector transported from the carrier and the seed at the origin
  solve the wave equations over the gradient of the parent along the path of the origin, on
  `[t_j, S_j]`, and satisfy (5.5) with `D = μ^9`.
* **definition** `TorusEuler.InductiveEulerTip.SelectedLaterInput.centerWeight`: the weight
  `γ(t) = λ^{3/4} |a(t, 0)|`. By
  `TorusEuler.InductiveEulerTip.SelectedLaterInput.centerWeight_properties` it is continuous on
  `[t_j, S_j]`, positive, at most one, and has a continuous derivative there.
* **family** `TorusEuler.InductiveEulerTip.SelectedLaterInput.leadingRelayData`: the leading
  pressure has phase average zero, the switching term has phase average zero and is
  perpendicular to the wave vector, and its divergence correction is that of the expansion.
* **family** `TorusEuler.InductiveEulerTip.SelectedLaterInput.exists_centerWeight_switch_bound`:
  for every constant `C ≥ 2` of (7.3) there is `N > 1` such that, for every selected later wave
  of a schedule with `λ_0 ≥ N` and this constant, `|χ̃'(t)| γ(t) ≤ μ λ_{j+1}^{-4}` at all times.
* **family** `TorusEuler.InductiveEulerTip.SelectedLaterInput.exists_leadingSeedCost`: there are
  `A ≥ 30` and constants `cost m ≥ 0` such that, for every selected later wave with a radius
  exponent `a ≥ A` and every order `m`,
  `‖V_1‖_[m],γ + λ ‖p_1‖_[m],γ ≤ cost m · (μ^9)^20 · λ^{-5/4}`.
* **family** `TorusEuler.InductiveEulerTip.SelectedLaterInput.norm_centralError_le`: if
  `C_step ≤ λ^{1/32}` and the gradients at the origin of the remaining oscillation and of the
  mean part add up to at most `C_step λ^{-5/12}`, the error at the origin is at most `λ^{-1/3}`.
* **family** `TorusEuler.InductiveEulerTip.SelectedLaterInput.exists_inductiveEulerStep`: for
  every selected later wave over the tip of a finite sequence of steps, a truncation of its
  expansion with the estimates of a step, `λ_0 ≥ e⁴` and a constant `C ≥ 18 e³` in (7.3), there
  is a step of the induction over that tip: the truncated field with its pressure as the new
  stage, and the wave with the oscillation of the expansion.

## Relations

The selection is `TorusEuler.InductiveEulerTip.SelectedLaterInput`
(`Euler.Torus.Induction.LaterWaveSelection`). The weight comes from
`TorusEuler.LocalizedAmplitude.CenterWaveOn.normalizedWeight`
(`Euler.Torus.Hierarchy.CenterWeight`), the conditions in label coordinates from
`TorusEuler.InductiveEulerStage.OnSlab.centerWaveOn_labelWaveVector`
(`Euler.Torus.Hierarchy.InductiveTransverseBudget`), the bound for the switch from
`TorusEuler.exists_inductiveEulerTip_scheduled_switch_bound`
(`Euler.Torus.Induction.WaveSwitchBound`), and the bound for the leading profile from
`TorusEuler.LocalizedAmplitude.exists_parent_seed_twistedLeading_ampSeminorm_le`
(`Euler.Torus.Hierarchy.ParentSeedJetBudgets`). `exists_inductiveEulerStep` is a corollary of
`TorusEuler.exists_inductiveEulerStep_of_actualHierarchy`
(`Euler.Torus.Induction.PhysicalWaveStageClosure`), applied to the fields of a
`TorusEuler.ScheduledPhysicalStage`.

`Euler.Torus.Induction.UniformStageEstimates` uses the weight, the switch bound, the seed cost
and the normalizations to measure the expansion of a later wave, and
`Euler.Torus.Induction.ScheduledConstruction` uses `exists_inductiveEulerStep` for every step
after the base. `Euler.Torus.Launch.LaterWavePrimaryPressureBound` and several modules of the
folder `Terminal` use the weight and the wave at the origin. The statements for the first wave
are in `Euler.Torus.Induction.FirstStageAssembly`.

## What stays open

The estimates of the step are an input of `exists_inductiveEulerStep`, as a
`TorusEuler.ScheduledPhysicalStage`; `Euler.Torus.Induction.UniformStageEstimates` constructs
such a stage under the numerical inequalities of the schedule. The thresholds `N` and `A` and
the constants `cost m` are not computed. The bounds for the strength and for the first coupling
at the next crossing are proved in `Euler.Torus.Induction.PhysicalWaveStageClosure` and
`Euler.Torus.Induction.StageConstruction`, not here.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace TorusEuler.InductiveEulerTip.SelectedLaterInput

noncomputable section

open MovingWaveVector HierarchyTwistedProfile LocalizedAmplitude

variable {P : InductiveEulerParameters} {n : ℕ} {tip : InductiveEulerTip P n}
  {Cenv : ℝ} {a : ℕ} (d : tip.SelectedLaterInput Cenv a)

local notation "T₊" => P.slab (n + 2) tip.nextActivation
local notation "λ₊" => P.frequency (n + 2)

local notation "A₊" => Icc tip.nextActivation T₊

include d in
/-- The frequency of a selected later wave is at least one. -/
theorem child_frequency_ge_one : 1 ≤ λ₊ := by
  rw [P.frequency_step (n + 1)]
  exact one_le_pow₀ (one_le_two.trans d.parent_frequency_ge_two)

include d in
/-- The activation time of a selected later wave lies in the time interval `[0, T₊]` of its
step. -/
theorem launch_time_mem : tip.nextActivation ∈ Icc 0 T₊ :=
  ⟨tip.next_activation_nonnegative, d.regularity.start_lt_end.le⟩

/-- The selected center covector starts with the exact scheduled frequency. -/
theorem launch_covector_norm : ‖d.selection.crossing.waveVector tip.nextActivation‖ = λ₊ :=
  (d.selection.crossing.launch_geometry (zero_lt_one.trans_le d.child_frequency_ge_one)).2.1

/-- The carrier is the activation covector pulled back to the parent labels. -/
theorem carrier_eq_launch_pullback :
    d.carrier = (fderiv ℝ (tip.parent.flow 0 tip.nextActivation) (0 : Vec3)).adjoint
      (d.selection.crossing.waveVector tip.nextActivation) := rfl

/-- The same selected pair satisfies the center equations on the active slab. -/
theorem centerWaveOn : CenterWaveOn (fun t => fderiv ℝ (tip.parent.velocity t) 0)
    d.selection.crossing.waveVector d.selection.crossing.amplitude tip.nextActivation T₊
    (P.frequency (n + 1) ^ 9) := d.selection.center

/-- In label coordinates the central wave uses the actual transported covector of the same
carrier. For every selected later wave, the wave vector that the flow of the parent transports
from the
carrier, taken at the origin, and the seed at the origin solve the wave equations on the active
interval over the gradient of the parent along the path of the origin, and they satisfy the two
conditions (5.5) with `D` the ninth power of the parent frequency. The estimates of the
expansion are stated for the wave in this form, with the transported wave vector `κ` of
Subsection 5.1. The proof is `centerWaveOn_labelWaveVector`: the carrier is the wave vector at
the activation time pulled back to the labels, and the flow fixes the origin. -/
theorem centerWaveOn_labels :
    CenterWaveOn (fun t => fderiv ℝ (tip.parent.velocity t) (tip.parent.flow 0 t 0))
      (fun t => labelWaveVector tip.parent.flow 0 0 d.carrier t)
      d.selection.crossing.amplitude tip.nextActivation T₊ (P.frequency (n + 1) ^ 9) :=
  d.parent.centerWaveOn_labelWaveVector d.launch_time_mem d.carrier_eq_launch_pullback d.centerWaveOn

/-- The transported covector also has the scheduled norm in the initial center label. -/
theorem label_launch_covector_norm : ‖labelWaveVector tip.parent.flow 0 0 d.carrier tip.nextActivation‖ = λ₊ := by
  rw [d.carrier_transport (show tip.nextActivation ∈ A₊ from ⟨le_rfl, d.launch_time_mem.2⟩),
    d.launch_covector_norm]

/-- The weight of the selected later wave in the measured hierarchy. It is the function
`γ(t) = λ^{3/4} |a(t, 0)|` of Subsection 5.1, where `λ` is the frequency of the wave and
`a(t, 0)` its seed at the origin. The oscillatory profiles of the expansion of this wave are
measured relative to it, in the norms `‖·‖_[n],γ`, and the bound (7.10) for the switch is a
bound for `|χ̃'| γ`. -/
def centerWeight (t : ℝ) : ℝ := λ₊ ^ (3 / 4 : ℝ) * ‖d.selection.crossing.amplitude t‖

/-- The exact center amplitude obeys the prescribed peak on the active slab. -/
theorem center_amplitude_le_peak (t : ℝ) (ht : t ∈ A₊) :
    ‖d.selection.crossing.amplitude t‖ ≤ λ₊ ^ (-(3 / 4) : ℝ) := by
  have hSlab : d.window.physical.activeSlab d.selection.window = A₊ := by
    rw [PhysicalAmplification.activeSlab, d.selection.clock_eq]
  have hBound := d.selection.crossing.peak.2 ⟨t, hSlab.symm ▸ ht, rfl⟩
  simpa only [neg_div] using hBound

/-- The actual selected peak makes the central weight positive and at most one,
with a continuous derivative throughout the active slab. In detail: on the active interval
`[t_j, S_j]` the weight `γ` is continuous, `0 < γ(t) ≤ 1`, and there is a continuous function
`dg` such that `γ` has the derivative `dg(t)` within the interval at each of its times. The
norms `‖·‖_[n],γ` of the expansion use the first three facts, through `centerWeight_continuous`,
`centerWeight_pos` and `centerWeight_le_one`. The proof is `CenterWaveOn.normalizedWeight`,
with the gradient of the parent at the origin continuous in time and the seed at most
`λ^{-3/4}` (`center_amplitude_le_peak`). -/
theorem centerWeight_properties :
    ContinuousOn d.centerWeight A₊ ∧ (∀ t ∈ A₊, 0 < d.centerWeight t ∧ d.centerWeight t ≤ 1) ∧
      ∃ dg : ℝ → ℝ, ContinuousOn dg A₊ ∧ ∀ t ∈ A₊, HasDerivWithinAt d.centerWeight (dg t) A₊ t := by
  have hJoint := contDiffOn_spatialDerivative_of_joint_contDiff (n := 0)
    (uniqueDiffOn_Icc d.time_pos) (d.parent.smooth_velocity.of_le (by simp))
  have hM : ContinuousOn (fun t => fderiv ℝ (tip.parent.velocity t) (0 : Vec3)) A₊ :=
    hJoint.continuousOn.comp ((continuous_id.prodMk continuous_const).continuousOn)
      (fun t ht => ⟨⟨tip.next_activation_nonnegative.trans ht.1,ht.2⟩,mem_univ _⟩)
  exact d.selection.center.normalizedWeight (zero_lt_one.trans_le d.child_frequency_ge_one)
    hM d.center_amplitude_le_peak

/-- The weight `γ` of a selected later wave is continuous on its active interval. -/
theorem centerWeight_continuous : ContinuousOn d.centerWeight A₊ := d.centerWeight_properties.1

/-- The weight `γ` of a selected later wave is positive on its active interval. -/
theorem centerWeight_pos (t : ℝ) (ht : t ∈ A₊) : 0 < d.centerWeight t :=
  (d.centerWeight_properties.2.1 t ht).1

/-- The weight `γ` of a selected later wave is at most one on its active interval. -/
theorem centerWeight_le_one (t : ℝ) (ht : t ∈ A₊) : d.centerWeight t ≤ 1 :=
  (d.centerWeight_properties.2.1 t ht).2

/-- Normalization and completion identities for the actual level-one relay. The statement
collects four facts about the leading term of the expansion of a selected later wave: its
pressure has phase average zero at every time and label; the term that the switch adds to the
momentum equation, `χ̃'` times the leading wave without its switch, has phase average zero and
is perpendicular to the wave vector; and the second switching term is the divergence
correction of the first, taken with the operator of the expansion. The estimates of the first
correction, at level two, are stated under these four facts. They are proved with the selection
in `Euler.Torus.Induction.LaterWaveSelection`; here they are put in the form of the record. -/
theorem leadingRelayData : PhysicalApproximationData.LeadingRelayData d.approximation := by
  refine ⟨d.leading_pressure_phaseMean, d.leadingSwitch_average, ?_, d.completionSwitch_eq_complete⟩
  intro t ht x s
  have hw := d.leadingSwitch_transverse (t,x,s) ⟨ht, mem_univ _⟩
  rw [d.parent.geometry.oscillation.covector_independent (t,x,0) ⟨ht, mem_univ _⟩ s] at hw
  exact hw

/-- After selecting a common initial threshold, the scheduled switch
estimate holds with the exact normalized center weight used by the norms. The statement: for
every `Cstrength ≥ 2` there is `N > 1` such that, for every schedule `P` with
`N ≤ P.frequency 0` and `P.strengthConstant = Cstrength` and every selected later wave `d` over
a tip of index `n`, at every time `t` the absolute value of the derivative of the switch times
the weight `γ(t)` is at most `P.frequency (n + 1) * P.frequency (n + 3) ^ (-4)`. This is (7.10),
`‖χ̃' γ‖ ≤ μ λ_{j+1}^{-4}`: the wave is small while it is switched on, which makes the error of
the switch in the residual small on the scale of the next frequency. The proof is
`exists_inductiveEulerTip_scheduled_switch_bound` for the window and the selection of `d`. -/
theorem exists_centerWeight_switch_bound (Cstrength : ℝ) (hCstrength : 2 ≤ Cstrength) :
    ∃ N : ℝ, 1 < N ∧
      ∀ {P : InductiveEulerParameters} {n : ℕ} {tip : InductiveEulerTip P n}
        {Cenv : ℝ} {a : ℕ} (d : tip.SelectedLaterInput Cenv a),
        N ≤ P.frequency 0 → P.strengthConstant = Cstrength →
        ∀ t, |deriv (waveSwitch tip.nextActivation d.window.physical.rate) t| * d.centerWeight t ≤
          P.frequency (n + 1) * P.frequency (n + 3) ^ (-4 : ℝ) := by
  obtain ⟨N, hN, hBound⟩ := exists_inductiveEulerTip_scheduled_switch_bound Cstrength hCstrength
  refine ⟨N, hN, ?_⟩
  intro P n tip Cenv a d hBase hStrength t
  have h := hBound tip hBase hStrength d.window d.selection t
  have hWeight : 0 ≤ d.centerWeight t :=
    mul_nonneg (Real.rpow_nonneg (by
      rw [P.frequency_step (n + 1)]
      exact pow_nonneg (zero_le_two.trans d.parent_frequency_ge_two) _) _) (norm_nonneg _)
  change |deriv (waveSwitch tip.nextActivation d.window.physical.rate) t| * |d.centerWeight t| ≤ _ at h
  rwa [abs_of_nonneg hWeight] at h


/-- A common radius exponent meets every smaller inverse-power requirement. -/
theorem radius_le_inverse_power {j : ℕ} (hj : j ≤ a) :
    d.radius ≤ ((P.frequency (n + 1) ^ (9 : ℕ)) ^ j)⁻¹ := by
  have hD := one_le_two.trans d.parent_scale_ge_two
  exact inv_anti₀ (pow_pos (zero_lt_one.trans_le hD) _) (pow_le_pow_right₀ hD hj)

set_option maxHeartbeats 900000 in
/-- The exact later seed has the level-one weighted norm used by the common
recurrence, at every fixed order and one common radius exponent. The statement: there are
`A ≥ 30` and constants `cost m ≥ 0` such that, for every selected later wave with a radius
exponent `a ≥ A` and every order `m`, the norm of order `m` of the leading velocity plus the
frequency of the wave times that of the leading pressure, both weighted by `γ`, is at most
`cost m * D ^ 20 * freq ^ (-5/4)`, where `D` is the ninth power of the parent frequency and
`freq` the frequency of the wave. This is (5.22) for the leading term of the expansion, with the
power of `D` explicit; the bounds for all levels start from it. The proof applies
`exists_parent_seed_twistedLeading_ampSeminorm_le` to the parent of the tip, whose derivatives
are bounded by `exists_velocity_jet_bounds`. -/
theorem exists_leadingSeedCost :
    ∃ (A : ℕ) (cost : ℕ → ℝ), 30 ≤ A ∧ (∀ m, 0 ≤ cost m) ∧
      ∀ {P : InductiveEulerParameters} {n : ℕ} {tip : InductiveEulerTip P n}
        {Cenv : ℝ} {a : ℕ} (d : tip.SelectedLaterInput Cenv a), A ≤ a → ∀ m : ℕ,
        let h₀ := tip.next_activation_nonnegative
        let hT := d.regularity.start_lt_end.le
        let V := amplitudeSeminorm False d.radius d.width m d.time_pos h₀ hT
          d.centerWeight d.centerWeight_continuous d.centerWeight_pos d.leading.output.V
        let p := amplitudeSeminorm False d.radius d.width m d.time_pos h₀ hT
          d.centerWeight d.centerWeight_continuous d.centerWeight_pos d.leading.output.p
        V + P.frequency (n + 2) * p ≤ cost m * (P.frequency (n + 1) ^ (9 : ℕ)) ^ (20 : ℕ) *
          P.frequency (n + 2) ^ hierarchyOscExponent 1 := by
  obtain ⟨W, hW, hJets⟩ := InductiveEulerStage.exists_velocity_jet_bounds
  obtain ⟨A, hA, hSeedAll⟩ := exists_parent_seed_twistedLeading_ampSeminorm_le W hW
  choose cost hCost hSeed using hSeedAll
  refine ⟨A, cost, hA, hCost, ?_⟩
  intro P n tip Cenv a d ha m
  let T := P.slab (n + 2) tip.nextActivation
  let D := P.frequency (n + 1) ^ (9 : ℕ)
  have hParentOne : 1 ≤ P.frequency (n + 1) := one_le_two.trans d.parent_frequency_ge_two
  have hF (t : ℝ) (ht : t ∈ Icc 0 T) (x : Vec3) : ‖fderiv ℝ (tip.parent.flow 0 t) x‖ ≤ D :=
    ((d.parent.deformationOn.bounds t ht).2.1 x).2.trans d.parent_frequency_le_scale
  have hG (t : ℝ) (ht : t ∈ Icc 0 T) (x : Vec3) :
      ‖fderiv ℝ (tip.parent.flow t 0) (tip.parent.flow 0 t x)‖ ≤ D :=
    ((d.parent.deformationOn.bounds t ht).2.2 (tip.parent.flow 0 t x)).2.trans d.parent_frequency_le_scale
  have hBound := hSeed m d.time_le_one d.parent_scale_ge_two d.regularity.envelope_pos (d.radius_le_inverse_power ha)
    d.child_frequency_ge_one d.label_launch_covector_norm d.parent.deformationOn.flow
    d.parent.smooth_velocity (fun t _ => tip.parent.periodic_velocity t) hF hG
    (fun q j hj hq t ht x => hJets tip.parent hParentOne q j hj hq t (d.parent.subset ht) x)
    d.centerWaveOn_labels d.seed d.regularity
  have hExponent : hierarchyOscExponent 1 = (-5 / 4 : ℝ) := by norm_num [hierarchyOscExponent]
  rw [hExponent]
  exact hBound

/-- The scheduled central remainder bound controls the operator error
of the actual approximate velocity at the rate required by T4. If `Cstep ≤ λ^{1/32}` and, at a
time `t`, the gradients at the origin of the remaining oscillation and of the mean part have
norms that add up to at most `Cstep * λ^{-5/12}`, then the error `d.centralError t` has norm at
most `λ^{-1/3}`. This is the bound `|E_c| ≤ λ^{-1/3}` of (5.50) for the approximate solution of
a later step; the step of the induction uses it with `gradient_split`. The proof is the
triangle inequality and `Cstep ≤ λ^{1/12}`. -/
theorem norm_centralError_le {Cstep : ℝ}
    (hStep : Cstep ≤ λ₊ ^ (1 / 32 : ℝ)) {t : ℝ}
    (hCenter : ‖fderiv ℝ (d.approximation.oscillationRemainder t) 0‖ +
      ‖fderiv ℝ (d.approximation.meanCorrection t) 0‖ ≤ Cstep * λ₊ ^ (-5 / 12 : ℝ)) :
    ‖d.centralError t‖ ≤ λ₊ ^ (-1 / 3 : ℝ) := by
  have hf := d.child_frequency_ge_one
  calc
    ‖d.centralError t‖ ≤ ‖fderiv ℝ (d.approximation.oscillationRemainder t) 0‖ +
        ‖fderiv ℝ (d.approximation.meanCorrection t) 0‖ := norm_add_le _ _
    _ ≤ Cstep * λ₊ ^ (-5 / 12 : ℝ) := hCenter
    _ ≤ λ₊ ^ (1 / 12 : ℝ) * λ₊ ^ (-5 / 12 : ℝ) :=
      mul_le_mul_of_nonneg_right (hStep.trans (Real.rpow_le_rpow_of_exponent_le hf (by norm_num))) (by positivity)
    _ = λ₊ ^ (-1 / 3 : ℝ) := by
      rw [← Real.rpow_add (zero_lt_one.trans_le hf)]
      norm_num

/-- The selected later wave, measured hierarchy, and actual Fourier cutoff
supply the next certified step of the same prefix. Let `d` be a later wave selected over the
tip of a finite sequence of steps `prior`, let `stage` be a truncation of the expansion of `d`
with the estimates of a step, and let `exp 4 ≤ P.frequency 0` and
`18 * exp 3 ≤ P.strengthConstant`. Then there is a step of the induction over the same tip
whose new stage has the velocity and the pressure of the truncation and whose wave has the
oscillation of the expansion. The step carries (T1) to (T3) for the new velocity and (T4) and
(7.4) for the new wave, and the construction of the sequence appends it to `prior`. The proof
applies `exists_inductiveEulerStep_of_actualHierarchy` to the fields of `stage`, with the
splitting of the gradient at the origin from `gradient_split` and `norm_centralError_le`. -/
theorem exists_inductiveEulerStep {hLife : P.LifetimeBounds}
    (prior : InductiveEulerPrefix P hLife n tip)
    (stage : ScheduledPhysicalStage tip.parent d.approximation d.properties a)
    (hLarge : Real.exp 4 ≤ P.frequency 0) (hStrength : 18 * Real.exp 3 ≤ P.strengthConstant) :
    ∃ step : InductiveEulerStep tip,
      step.child.velocity = stage.cutoff.velocity ∧ step.child.pressure = stage.cutoff.pressure ∧
      step.wave.oscillation = d.approximation.oscillation :=
  exists_inductiveEulerStep_of_actualHierarchy prior d.window d.selection d.approximation d.properties
    stage.cutoff stage.cutoffBounds stage.bounds hLarge hStrength stage.cutoff_nonneg stage.tail_nonneg
    stage.tail_le_parent stage.mean_le_parent stage.step_le_child stage.cutoff_le_next
    stage.parent_le_scale stage.radius_pos stage.jet_nonneg stage.radius_inv rfl stage.carrier_le
    stage.flow_exponent stage.flow_constant stage.jets d.oscillation_vanishes d.oscillation_support
    d.centralError (fun t ht => ⟨d.gradient_split t ht,
      d.norm_centralError_le stage.step_le_child (stage.center t ht)⟩)

end

end TorusEuler.InductiveEulerTip.SelectedLaterInput
