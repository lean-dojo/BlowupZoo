/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/InductiveFirstStageAssembly.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.CenterWeight
public import Euler.Torus.Hierarchy.SelectedLinearEstimates
public import Euler.Torus.Induction.FirstWaveSelection
public import Euler.Torus.Induction.ScheduledPhysicalStage
public import Euler.Torus.Launch.FirstWaveDerivativeBudgets

/-!
# The first wave: its weight in time and the base of the induction

For the first wave we prove what its step uses: the conditions on the wave at the origin, the weight
`0 < γ(t) = λ_1^(3/4) |a(t, 0)| ≤ 1` and a bound for the leading profile. By
`TorusEuler.InductiveFirstWaveSelection.exists_base`, a truncation of the first expansion with the
estimates of a step gives the base of the induction: the stationary shear, the truncated field and
the first wave. The lifetime bounds of the schedule are assumed.
`Euler.Torus.Induction.ScheduledConstruction` starts the sequence from this base, and
`Euler.Torus.Induction.UniformStageEstimates` uses the other facts.

## Motivation

The induction of Theorem 7.1 of the paper starts from two fields, the stationary shear `U_0` and
the first new velocity `U_1`, joined by the first wave. Which facts about the first wave does
the first step need, and do they give the base of the induction once the estimates of the step
are known? This module carries the case `j = 1` of the proof of Theorem 7.1 (Subsection 7.2),
on top of Lemma 6.1: the two conditions (5.5) for the pair at the origin, the weight
`γ(t) = λ_1^{3/4} |a(t, 0)|` in which the first expansion is measured, the bound (5.22) for the
leading profile, and the base itself.

## The idea

The first wave lives over the stationary shear, whose flow and whose gradient are explicit, and
it is present from time zero, so its switch is identically one. Its wave vector and its seed at
the origin solve the wave equations over the constant gradient of the shear, and Lemma 6.1
gives the two conditions (5.5) for them with `D = λ_0^9`. The seed is normalized so that its
largest length on `[0, S_1]` is `λ_1^{-3/4}`; so `γ` is continuous, positive and at most one.
Because the switch is constant, the two terms that the switching of a later wave adds to the
expansion vanish, and the identities that the first correction needs hold for trivial reasons.
The leading profile is explicit, so its weighted norms are at most a constant that depends on
the order of differentiation alone, times `λ_1^{-5/4}`. Finally, given a truncation of the
first expansion with the estimates of a step, the closure theorem for the first wave returns
the base: the shear, the truncated field `U_1` and the wave between them.

## Main results

* **family** `TorusEuler.InductiveFirstWaveSelection.centerWaveOn`: for every selection of the
  first wave, the wave vector and the seed at the origin solve the wave equations over the
  gradient of the parent at the origin on `[0, S_1]` and satisfy (5.5) with `D = λ_0^9`.
* **definition** `TorusEuler.InductiveFirstWaveSelection.gamma`: the weight
  `γ(t) = λ_1^{3/4} |a(t, 0)|`. It is continuous, positive and at most one on `[0, S_1]`
  (`gamma_continuous`, `gamma_pos`, `gamma_le_one`).
* **family** `TorusEuler.InductiveFirstWaveSelection.leadingRelayData`: the leading pressure has
  phase average zero, and the two switching terms vanish, so the normalizations that the first
  correction uses hold.
* **family** `TorusEuler.InductiveFirstWaveSelection.exists_leadingSeedCost`: there are constants
  `cost m ≥ 0` such that, for every selection of the first wave and every order `m`,
  `‖V_1‖_[m],γ + λ_1 ‖p_1‖_[m],γ ≤ cost m · (λ_0^9)^20 · λ_1^{-5/4}`.
* **family** `TorusEuler.InductiveFirstWaveSelection.exists_base`: for every selection of the
  first wave, if the lengths of the time intervals satisfy (7.7) and a truncation of the first
  expansion with the estimates of a step is given, there is a base of the induction: the shear
  as `U_0`, the truncated field with its pressure as `U_1`, and the first wave with the
  oscillation of the expansion.

## Relations

`centerWaveOn` is `TorusEuler.LocalizedAmplitude.firstWave_centerWaveOn`
(`Euler.Torus.Amplification.LocalizedSeed`), which is Lemma 6.1, read over the gradient of the
stationary stage. The bound for the leading profile is
`TorusEuler.exists_firstWaveHierarchyLeading_ampSeminorm_le`
(`Euler.Torus.Launch.FirstWaveDerivativeBudgets`); `exists_leadingSeedCost` weakens it to the
form that the later waves have. `exists_base` is a corollary of
`TorusEuler.exists_inductiveEulerBase_of_actualHierarchy`
(`Euler.Torus.Induction.PhysicalWaveStageClosure`), applied to the fields of a
`TorusEuler.ScheduledPhysicalStage`. The selection itself is
`TorusEuler.InductiveFirstWaveSelection` (`Euler.Torus.Induction.FirstWaveSelection`).

`Euler.Torus.Induction.UniformStageEstimates` uses the weight, the conditions at the origin, the
normalizations and the seed cost to measure the first expansion, and
`Euler.Torus.Induction.ScheduledConstruction` uses `exists_base` for the base of the
construction. `Euler.Torus.Induction.LaterStageAssembly` has the same statements for a later
wave.

## What stays open

The estimates of the first step are an input of `exists_base`, as a
`TorusEuler.ScheduledPhysicalStage`. `TorusEuler.uniformPhysicalEstimates_of_laterPrimaryCosts`
(`Euler.Torus.Induction.UniformStageEstimates`) constructs such a stage for every selection,
under the numerical inequalities of the schedule. The inequalities (7.7) for the lengths of the
time intervals are a hypothesis, proved for a large first frequency by
`TorusEuler.InductiveEulerParameters.exists_lifetime_threshold`. The constants `cost m` are not
computed.
-/

@[expose] public section

open Set
open scoped ContDiff InnerProductSpace

namespace TorusEuler.InductiveFirstWaveSelection

open HierarchyTwistedProfile LocalizedAmplitude

noncomputable section

variable {P : InductiveEulerParameters} {a : ℕ} (d : InductiveFirstWaveSelection P a)

local notation "T" => P.slab 1 0
local notation "I" => Icc (0 : ℝ) T
local notation "J" => Set.prod I (univ : Set Vec3)
local notation "parentScale" => P.frequency 0 ^ (9 : ℕ)

/-- The center solution uses the actual stationary parent's central gradient. For every
selection of the first wave, its wave vector and its seed at the origin solve the wave equations
over the gradient of the parent at the origin on `[0, S_1]`, they are nonzero and perpendicular,
and they satisfy the two conditions (5.5) with `D = λ_0^9`: every transverse solution grows at
most `D` times as much as the seed, and the first coupling is at least `1/D`. These are the
hypotheses on the pair at the origin under which the expansion over the shear is estimated. The
proof is Lemma 6.1 in the form `firstWave_centerWaveOn`, with the gradient of the stationary
stage at the origin identified with the matrix `B_s` of (6.1). -/
theorem centerWaveOn : CenterWaveOn (fun t => fderiv ℝ (d.parent.velocity t) 0)
    d.origin.covector d.origin.amplitude 0 T parentScale := by
  have hBase : 2 ≤ P.frequency 0 := (by norm_num : (2 : ℝ) ≤ 4).trans d.frequency_base_ge_four
  have hD : 2 ≤ parentScale := hBase.trans (le_self_pow₀ (one_le_two.trans hBase) (by decide : (9 : ℕ) ≠ 0))
  refine (firstWave_centerWaveOn d.origin d.frequency_pos d.tilt_small d.shear_small hD).congr_gradient ?_
  intro t _
  simp only [d.parent_velocity, stationaryShearGradient_origin]

/-- At time zero the wave vector of the first wave at the origin has length `λ_1`, the frequency
of the wave. -/
theorem launch_covector_length : ‖d.origin.covector 0‖ = P.frequency 1 := by
  rw [d.launch_covector_initial, d.launch_covector_norm]

/-- The carrier equals the pullback of the actual central covector at activation. -/
theorem carrier_eq_at_activation :
    firstWaveLaunchCovector (P.frequency 1) =
      (fderiv ℝ (d.parent.flow 0 0) (0 : Vec3)).adjoint (d.origin.covector 0) := by
  have hFlow : d.parent.flow 0 0 = id := by
    funext x
    simp only [d.parent_flow, sub_self, stationaryShearFlow, zero_smul, add_zero, id_eq]
  rw [hFlow, fderiv_id, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
    d.launch_covector_initial]

/-- The prescribed peak normalization fixes the first hierarchy's time weight. It is the
function `γ(t) = λ_1^{3/4} |a(t, 0)|` of Subsection 5.1, where `a(t, 0)` is the seed of the
first wave at the origin. The oscillatory profiles of the first expansion are measured relative
to it, in the norms `‖·‖_[n],γ`. -/
def gamma (t : ℝ) : ℝ := P.frequency 1 ^ (3 / 4 : ℝ) * ‖d.origin.amplitude t‖

/-- The weight `γ` of the first wave is continuous on `[0, S_1]`, because the seed at the origin
solves a differential equation there. -/
theorem gamma_continuous : ContinuousOn d.gamma I :=
  (HasDerivWithinAt.continuousOn d.origin.amplitude_equation).norm.const_mul _

/-- The weight `γ` of the first wave is positive on `[0, S_1]`, because the seed at the origin
does not vanish. -/
theorem gamma_pos (t : ℝ) (ht : t ∈ I) : 0 < d.gamma t :=
  mul_pos (Real.rpow_pos_of_pos d.frequency_pos _)
    (norm_pos_iff.mpr (d.origin.transverse t ht).2.1)

/-- The weight `γ` of the first wave is at most one on `[0, S_1]`, because the seed at the
origin has length at most `λ_1^{-3/4}`. -/
theorem gamma_le_one (t : ℝ) (ht : t ∈ I) : d.gamma t ≤ 1 := by
  unfold gamma
  calc
    _ ≤ P.frequency 1 ^ (3 / 4 : ℝ) * P.frequency 1 ^ (-(3 / 4) : ℝ) :=
      mul_le_mul_of_nonneg_left (d.origin.norm_le_peak t ht) (Real.rpow_nonneg d.frequency_pos.le _)
    _ = 1 := by rw [← Real.rpow_add d.frequency_pos, add_neg_cancel, Real.rpow_zero]

/-- The leading solution has the pressure and forcing normalizations needed
by the linear relay. Its two switches are zero because activation is at zero. The statement
collects four facts about the leading term of the first expansion: its pressure has phase
average zero at every time and label; the term that the switch adds to the momentum equation
has phase average zero and is perpendicular to the wave vector; and the second switching term
is the divergence correction of the first, taken with the operator of the expansion. The
estimates of the first correction, at level two, are stated under these four facts. For the
first wave the switch is identically one, so the last three hold because both switching terms
are zero. -/
theorem leadingRelayData : PhysicalApproximationData.LeadingRelayData d.approximation := by
  refine ⟨d.leading_pressure_phaseMean_zero, ?_, ?_, d.completionSwitch_eq_selected⟩
  · change d.approximation.operators.average d.leading.leadingSwitch = 0
    rw [d.leadingSwitch_eq_zero, map_zero]
  · intro t _ x z
    change ⟪d.onSlab.geometry.covector.val.val.val (t, x, 0),
      d.leading.leadingSwitch.val.val.val (t, x, z)⟫_ℝ = 0
    rw [d.leadingSwitch_eq_zero]
    exact inner_zero_right _

/-- The actual leading velocity and pressure obey (5.22) at the common
envelope radius, phase width, and time weight: for each order `m` there is a constant `C ≥ 0`
such that, for every selection of the first wave, the norm of order `m` of the leading velocity
plus `λ_1` times that of the leading pressure, both weighted by `γ`, is at most
`C * λ_1^{-5/4}`. The constant does not depend on the schedule, because the geometry of the
stationary shear is explicit. -/
theorem exists_leading_ampSeminorm_bound (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P : InductiveEulerParameters} {a : ℕ} (s : InductiveFirstWaveSelection P a),
      let V := amplitudeSeminorm False (radius P a) (width P) m s.time_pos le_rfl s.time_pos.le
        s.gamma s.gamma_continuous s.gamma_pos s.leading.output.V
      let p := amplitudeSeminorm False (radius P a) (width P) m s.time_pos le_rfl s.time_pos.le
        s.gamma s.gamma_continuous s.gamma_pos s.leading.output.p
      V + P.frequency 1 * p ≤ C * P.frequency 1 ^ (-5 / 4 : ℝ) := by
  obtain ⟨C, hC, hLeading⟩ := exists_firstWaveHierarchyLeading_ampSeminorm_le m
  refine ⟨C, hC, ?_⟩
  intro P a s
  exact hLeading s.origin s.tilt_small s.time_pos s.time_le_one s.frequency_ge_one
    s.radius_pos s.radius_cell

/-- The first seed budget has the form used by the common selected recurrence. There are
constants `cost m ≥ 0` such that, for every selection of the first wave and every order `m`,
the norm of order `m` of the leading velocity plus `λ_1` times that of the leading pressure,
both weighted by `γ`, is at most `cost m * (λ_0^9)^20 * λ_1^{-5/4}`. This is the bound (5.22) for
level one of the first expansion, in the form in which the later waves have it, so that one
table of constants serves all steps. The proof takes the constants of
`exists_leading_ampSeminorm_bound` and uses `(λ_0^9)^20 ≥ 1`. -/
theorem exists_leadingSeedCost :
    ∃ cost : ℕ → ℝ, (∀ m, 0 ≤ cost m) ∧
      ∀ {P : InductiveEulerParameters} {a : ℕ} (s : InductiveFirstWaveSelection P a) (m : ℕ),
        let V := amplitudeSeminorm False (radius P a) (width P) m s.time_pos le_rfl s.time_pos.le
          s.gamma s.gamma_continuous s.gamma_pos s.leading.output.V
        let p := amplitudeSeminorm False (radius P a) (width P) m s.time_pos le_rfl s.time_pos.le
          s.gamma s.gamma_continuous s.gamma_pos s.leading.output.p
        V + P.frequency 1 * p ≤ cost m * (P.frequency 0 ^ (9 : ℕ)) ^ (20 : ℕ) *
          P.frequency 1 ^ hierarchyOscExponent 1 := by
  choose cost hCost hBound using exists_leading_ampSeminorm_bound
  refine ⟨cost, hCost, ?_⟩
  intro P a s m
  have hBase : 1 ≤ P.frequency 0 := (by norm_num : (1 : ℝ) ≤ 4).trans s.frequency_base_ge_four
  have hD : 1 ≤ (P.frequency 0 ^ (9 : ℕ)) ^ (20 : ℕ) := one_le_pow₀ (one_le_pow₀ hBase)
  have hExp : hierarchyOscExponent 1 = (-5 / 4 : ℝ) := by norm_num [hierarchyOscExponent]
  rw [hExp]
  exact (hBound m s).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (hCost m) hD) (Real.rpow_nonneg s.frequency_pos.le _))

/-- The actual higher oscillations are differentiable at the origin on the
full first slab, including the initial endpoint. -/
theorem oscillationRemainder_differentiableAt (t : ℝ) (ht : t ∈ I) :
    DifferentiableAt ℝ (d.approximation.oscillationRemainder t) 0 := by
  have hJoint := d.approximation.oscillationRemainder_smooth d.onSlab.deformationOn.flow
    d.onSlab.smooth_velocity (fun r _ => d.parent.periodic_velocity r)
  have hSlice : ContDiff ℝ ∞ (d.approximation.oscillationRemainder t) :=
    contDiffOn_univ.mp (hJoint.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨ht, mem_univ x⟩))
  exact hSlice.differentiable (by simp) 0

/-- The cutoff and its estimates for the selected first hierarchy produce
the initial certified pair of stages. Let `d` be a selection of the first wave for a schedule
whose time intervals satisfy (7.7), and let `q` be a truncation of the expansion of `d` with
the estimates of a step. Then there is a base of the induction whose first stage has the
velocity and the pressure of the truncation, whose stationary stage is the shear of `d`, and
whose wave has the oscillation of the expansion. The base carries (T1) to (T3) for `U_0` and
`U_1` and (T4) and (7.4) for the first wave; the construction of the sequence starts from it.
The proof applies `exists_inductiveEulerBase_of_actualHierarchy` to the fields of `q` and to
the facts about the first wave proved above. -/
theorem exists_base (hLife : P.LifetimeBounds)
    (q : ScheduledPhysicalStage (activation := 0) d.parent d.approximation d.properties a) :
    ∃ base : InductiveEulerBase P, base.first.velocity = q.cutoff.velocity ∧
      base.first.pressure = q.cutoff.pressure ∧ base.stationary = d.parent ∧
      base.wave.oscillation = d.approximation.oscillation := by
  have hBase : 2 ≤ P.frequency 0 := (by norm_num : (2 : ℝ) ≤ 4).trans d.frequency_base_ge_four
  exact exists_inductiveEulerBase_of_actualHierarchy
    (radius := radius P a) (D := parentScale) (ell := radius P a) (h := width P) (a := a)
    d.parent d.approximation d.properties q.cutoff d.origin hLife hBase
    q.cutoffBounds q.bounds q.cutoff_nonneg q.tail_nonneg q.tail_le_parent q.mean_le_parent
    q.step_le_child q.cutoff_le_next q.parent_le_scale q.radius_pos q.jet_nonneg q.radius_inv rfl
    q.carrier_le q.flow_exponent q.flow_constant q.jets rfl d.tilt_small d.gain_ge_one
    d.parent_velocity d.radius_pos d.radius_cell d.shear_small d.oscillation_support
    d.approximation.oscillationRemainder d.velocity_split d.oscillationRemainder_differentiableAt
    q.center

end

end TorusEuler.InductiveFirstWaveSelection
