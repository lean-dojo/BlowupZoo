/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/InductiveFirstWaveSelection.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.TwistedSelectedRelay
public import Euler.Torus.Induction.PhysicalApproximation
public import Euler.Torus.Launch.FirstPhysicalLeadingInput

/-!
# The first wave over the stationary shear, and its expansion

We select the data of the first step: the stationary shear with tilt `(4 log λ_3)⁻²` as parent, the
first wave of frequency `λ_1` over it on `[0, S_1]`, and their finite expansion.
`TorusEuler.exists_inductiveFirstWaveSelection_threshold` gives `N ≥ 4` such that every schedule
with `λ_0 ≥ N` and the lifetime bounds has such a selection for every radius exponent `a ≥ 6`.
`Euler.Torus.Induction.FirstStageAssembly` builds the base of the induction from the selection, a
`TorusEuler.InductiveFirstWaveSelection`, and the estimates of the first step, and
`Euler.Torus.Induction.ScheduledConstruction` uses the threshold.

## Motivation

Which wave does the construction add first, and over which field? This module fixes the data of
step `j = 1` of Theorem 7.1 of the paper: the stationary shear (6.1) with `s = ε_1` as the
parent `U_0`, the first wave (6.3) of frequency `λ_1` over it on `[0, S_1]`, and the finite
expansion of Section 5 over this pair at the depth (7.2). It proves that these data exist when
the first frequency `N = λ_0` is large, which is item 2 of Subsection 7.2 for `j = 1`. The base
of the induction is built on them.

## The idea

All choices are those of Subsection 6.1. The tilt of the shear is `ε_1 = (4 log λ_3)⁻²`, the
ratio of couplings at which the second wave starts. The wave vector at time zero is `λ_1 e_1`.
The seed at the origin starts in the direction `e_2` and is scaled so that its largest length
on `[0, S_1]` is `λ_1^{-3/4}`. The envelope has the radius `ℓ = (λ_0^9)^{-a}`, a negative power
of the bound `D = λ_0^9` for the parent, and the profile has the width `h = λ_1^{-1/2}`. The
final time is `S_1 = 2 τ_1 ≤ 1`.

For `N` large the interval is so short that `S_1 |B_s| ≤ 1/8`, the hypothesis of Lemma 6.1, and
the shear restricted to `[0, S_1]` is a parent in the sense of Subsection 5.1. The leading term
of the expansion is then the explicit wave `g a F_h` with the switch identically one, and the
expansion is that of Proposition 5.4 at the depth `P = 6 K_2`. The module records what the
estimates use later: the approximate velocity is the shear plus the leading wave plus the
remaining oscillation plus the mean part; the oscillation vanishes outside the points within
`λ_0⁻¹` of the lattice; the leading pressure has phase average zero; and the two terms that a
switch would add are zero.

## Main results

* **definition** `TorusEuler.InductiveEulerParameters.firstWaveTilt`: the tilt
  `ε_1 = (4 log λ_3)⁻²` of the stationary shear.
* **definition** `TorusEuler.InductiveFirstWaveSelection`: the data of the first wave for a
  schedule `P` and a radius exponent `a ≥ 6`: `0 < S_1 ≤ 1`, `λ_0 ≥ 1 + 4π`, `|ε_1| ≤ 1`,
  `4 log λ_3 ≥ 1`, `S_1 |B_s| ≤ 1/8`, the wave vector and the seed at the origin, and the shear
  as a parent on `[0, S_1]` with the carrier `λ_1 e_1`.
* **definition** `TorusEuler.InductiveFirstWaveSelection.approximation`: the expansion of
  Proposition 5.4 over the shear, with this leading wave, at the depth `6 K_2`.
* **family** `TorusEuler.InductiveFirstWaveSelection.properties`: for every selection of the
  first wave, the fields of this expansion are smooth and periodic, have the parities of the
  construction, the velocity is divergence free, and the approximate equation (5.46) holds.
* **family** `TorusEuler.InductiveFirstWaveSelection.velocity_split`: on `[0, S_1]` the
  approximate velocity is the shear plus the periodized leading wave plus the remaining
  oscillation plus the mean part.
* **family** `TorusEuler.InductiveFirstWaveSelection.oscillation_support`: on `[0, S_1]` every
  point where the oscillation does not vanish is within `λ_0⁻¹` of a lattice point.
* **family** `TorusEuler.InductiveFirstWaveSelection.leading_pressure_phaseMean_zero`: the
  leading pressure has phase average zero at every time of `[0, S_1]` and every label.
* **family** `TorusEuler.exists_inductiveFirstWaveSelection_threshold`: there is `N ≥ 4` such
  that for every schedule with `λ_0 ≥ N` whose time intervals satisfy (7.7), and every `a ≥ 6`,
  a selection of the first wave exists.

## Relations

The stationary stage is `TorusEuler.stationaryInductiveEulerStage`
(`Euler.Torus.Induction.StageConstruction`), and its restriction to `[0, S_1]` comes from
`TorusEuler.InductiveEulerStage.exists_onSlab_threshold`
(`Euler.Torus.Induction.ParentGeometry`). The pair at the origin is
`TorusEuler.FirstWaveOrigin` with `TorusEuler.firstWaveOrigin_exists`
(`Euler.Torus.Launch.FirstWaveInitialization`), and the smallness of `S_1 |B_s|` is
`TorusEuler.firstWave_stationaryShear_window_small`
(`Euler.Torus.Launch.FirstWaveHierarchyInput`). The expansion and its properties are those of
`Euler.Torus.Induction.PhysicalApproximation`, applied to the leading input of
`Euler.Torus.Launch.FirstPhysicalLeadingInput`.

`Euler.Torus.Induction.FirstStageAssembly` proves the further facts about the selection and
turns it into the base of the induction. `Euler.Torus.Induction.UniformStageEstimates` and
`Euler.Torus.Launch.FirstWavePrimaryPressureBound` estimate its expansion, and
`Euler.Torus.Induction.ScheduledConstruction` uses the threshold. The corresponding module for
the later waves is `Euler.Torus.Induction.LaterWaveSelection`.

## What stays open

No estimate for the expansion is proved here; the module only selects it and records its
structure. The inequalities (7.7) for the lengths of the time intervals are a hypothesis of the
existence statement. The threshold `N` is not computed: it is the largest of the threshold of
`exists_onSlab_threshold`, `1 + 4π`, `e` and `(64π)^16`.
-/

@[expose] public section

open Set
open scoped InnerProductSpace Topology

namespace TorusEuler

open HierarchyTwistedProfile InductiveEulerParameters

noncomputable section

/-- The logarithmic gain sets the tilt of the stationary parent. The value is
`(4 log λ_3)⁻²`, the number `ε_1` of (1.14). Theorem 7.1 takes the stationary shear (6.1) with
`s = ε_1` as `U_0`, so that the ratio of the two couplings at which the second wave starts, at
time zero, is the scheduled one. -/
def InductiveEulerParameters.firstWaveTilt (P : InductiveEulerParameters) : ℝ :=
  couplingRatioOfGain (4 * Real.log (P.frequency 3))

/-- Data for the first wave on the actual restricted stationary parent slab. For a schedule `P`
and a radius exponent `a ≥ 6` the record holds: the final time `S_1 = P.slab 1 0` with
`0 < S_1 ≤ 1`; the bounds `1 + 4π ≤ λ_0`, `|ε_1| ≤ 1` and `1 ≤ 4 log λ_3`; the hypothesis
`S_1 |B_s| ≤ 1/8` of Lemma 6.1; the wave vector and the seed of the first wave at the origin,
normalized as in (6.3) (`origin`); and the stationary stage restricted to `[0, S_1]` as a
parent of Subsection 5.1 with the carrier `λ_1 e_1` (`onSlab`). The first expansion and the base
of the induction are built from such a record, and
`exists_inductiveFirstWaveSelection_threshold` shows that one exists when `λ_0` is large. -/
structure InductiveFirstWaveSelection (P : InductiveEulerParameters) (a : ℕ) where
  exponent_ge : 6 ≤ a
  time_pos : 0 < P.slab 1 0
  time_le_one : P.slab 1 0 ≤ 1
  base_size : 1 + 4 * Real.pi ≤ P.frequency 0
  tilt_small : |P.firstWaveTilt| ≤ 1
  gain_ge_one : 1 ≤ 4 * Real.log (P.frequency 3)
  shear_small : P.slab 1 0 * ‖stationaryShearGradient P.firstWaveTilt‖ ≤ 1 / 8
  origin : FirstWaveOrigin P.firstWaveTilt (P.slab 1 0) (P.frequency 1)
  onSlab : (stationaryInductiveEulerStage P tilt_small base_size).OnSlab time_pos
    (firstWaveLaunchCovector (P.frequency 1))

namespace InductiveFirstWaveSelection

variable {P : InductiveEulerParameters} {a : ℕ} (d : InductiveFirstWaveSelection P a)

/-- The parent is the stationary stage with the scheduled tilt. -/
def parent : InductiveEulerStage P 0 0 :=
  stationaryInductiveEulerStage P d.tilt_small d.base_size

/-- The velocity of the parent is the stationary shear with the tilt `ε_1`, at every time. -/
theorem parent_velocity : d.parent.velocity = fun _ => stationaryShear P.firstWaveTilt := by
  funext t x
  exact stationaryInductiveEulerStage_velocity P d.tilt_small d.base_size t x

/-- The flow of the parent from time `r` to time `t` is the explicit flow (6.2) of the shear
over the time `t - r`. -/
theorem parent_flow : d.parent.flow = fun r t => stationaryShearFlow P.firstWaveTilt (t - r) :=
  rfl

include d in
/-- The first frequency of a schedule that carries a selection of the first wave is at least
four. -/
theorem frequency_base_ge_four : 4 ≤ P.frequency 0 := by
  linarith only [d.base_size, Real.pi_gt_three]

include d in
/-- The frequency `λ_1` of the first wave is at least one. -/
theorem frequency_ge_one : 1 ≤ P.frequency 1 := by
  rw [P.frequency_step 0]
  exact one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 4).trans d.frequency_base_ge_four)

include d in
/-- The frequency `λ_1` of the first wave is positive. -/
theorem frequency_pos : 0 < P.frequency 1 := zero_lt_one.trans_le d.frequency_ge_one

/-- At time zero the wave vector of the first wave at the origin is `λ_1 e_1`, as in (6.3). -/
theorem launch_covector_initial : d.origin.covector 0 = firstWaveLaunchCovector (P.frequency 1) :=
  d.origin.covector_initial

include d in
/-- The vector `λ_1 e_1` has length `λ_1`. -/
theorem launch_covector_norm : ‖firstWaveLaunchCovector (P.frequency 1)‖ = P.frequency 1 := by
  simp [firstWaveLaunchCovector, norm_smul, EuclideanSpace.single, PiLp.norm_single,
    Real.norm_eq_abs, abs_of_pos d.frequency_pos]

/-- The first envelope radius at the parent power prescribed by the schedule. -/
def radius (P : InductiveEulerParameters) (a : ℕ) : ℝ :=
  ((P.frequency 0 ^ 9) ^ a)⁻¹

/-- The phase width at the child frequency. -/
def width (P : InductiveEulerParameters) : ℝ :=
  P.frequency 1 ^ (-1 / 2 : ℝ)

include d in
/-- The radius `(λ_0^9)^{-a}` of the first envelope is positive. -/
theorem radius_pos : 0 < radius P a :=
  inv_pos.mpr (pow_pos (pow_pos ((by norm_num : (0 : ℝ) < 4).trans_le d.frequency_base_ge_four) _) _)

include d in
/-- The radius of the first envelope is at most `(λ_0^9)^{-j}` for every `j ≤ a`: a larger
exponent gives a smaller envelope. -/
theorem radius_le_inverse_power {j : ℕ} (hj : j ≤ a) :
    radius P a ≤ ((P.frequency 0 ^ 9) ^ j)⁻¹ := by
  have hD : 1 ≤ P.frequency 0 ^ 9 := one_le_pow₀
    ((by norm_num : (1 : ℝ) ≤ 4).trans d.frequency_base_ge_four)
  exact inv_anti₀ (pow_pos (zero_lt_one.trans_le hD) _) (pow_le_pow_right₀ hD hj)

include d in
/-- The radius of the first envelope absorbs every power `(λ_0^9)^j` with `j ≤ a`: the product
is at most one. This is how a label derivative, which costs a power of `D = λ_0^9`, is paid by
the radius. -/
theorem radius_mul_parent_power {j : ℕ} (hj : j ≤ a) :
    radius P a * (P.frequency 0 ^ 9) ^ j ≤ 1 := by
  have hDpos : 0 < P.frequency 0 ^ 9 :=
    pow_pos ((by norm_num : (0 : ℝ) < 4).trans_le d.frequency_base_ge_four) _
  exact (mul_le_mul_of_nonneg_right (d.radius_le_inverse_power hj) (pow_nonneg hDpos.le _)).trans_eq
    (inv_mul_cancel₀ (pow_ne_zero _ hDpos.ne'))

include d in
/-- Twice the radius of the first envelope is less than `1/2`, so the support of the envelope,
the ball of radius `2ℓ`, lies in the interior of the cell `[-1/2, 1/2]³`. -/
theorem radius_cell : 2 * radius P a < 1 / 2 := by
  have hD : 4 ≤ P.frequency 0 ^ 9 :=
    d.frequency_base_ge_four.trans (le_self_pow₀
      ((by norm_num : (1 : ℝ) ≤ 4).trans d.frequency_base_ge_four) (by decide : (9 : ℕ) ≠ 0))
  have hR : radius P a ≤ ((4 : ℝ) ^ 2)⁻¹ :=
    (d.radius_le_inverse_power (by have ha := d.exponent_ge; omega)).trans
      (inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hD 2))
  linarith

include d in
/-- The width `h = λ_1^{-1/2}` of the profile of the first wave is positive. -/
theorem width_pos : 0 < width P := Real.rpow_pos_of_pos d.frequency_pos _

include d in
/-- The width `h = λ_1^{-1/2}` of the profile of the first wave is at most one, the range of
Lemma 3.1. -/
theorem width_le_one : width P ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos d.frequency_ge_one (by norm_num)

/-- The first typed input uses the same origin scale, radius, and width
in its velocity and pressure. Both switch sources are zero. It is level one of the first
expansion: the leading wave `g a F_h` over the shear with its pressure, as profiles of time,
label and phase, with the envelope of radius `radius P a` and the profile of width `width P`. -/
def leading : PhysicalLeadingInput d.onSlab.geometry :=
  d.onSlab.geometry.firstPhysicalLeadingInput d.parent_velocity d.parent_flow d.origin.scale
    d.frequency_pos.ne' d.radius_pos d.radius_cell d.width_pos d.width_le_one

/-- The leading wave of the first expansion, its pressure and its two switching terms vanish at
every label outside the support of the periodized envelope. The activation time is zero, so no
time is excluded. -/
theorem leading_inactive :
    d.leading.Inactive 0 (tsupport (periodizeCentered (radialEnvelope (radius P a)))) :=
  d.onSlab.geometry.firstPhysicalLeadingInput_inactive d.parent_velocity d.parent_flow d.origin.scale
    d.frequency_pos.ne' d.radius_pos d.radius_cell d.width_pos d.width_le_one subset_closure

/-- The hierarchy is solved to the depth required for the first cutoff. It is the depth
`P = 6 K_2` of (7.2) for the first step, with `K_2 = 320 b (q_2 + 1)`. -/
def depth (P : InductiveEulerParameters) : ℕ :=
  6 * frequencyExponent P.exponentParameter (P.order 2)

/-- The depth of the first expansion is at least two, the least depth at which the expansion of
Proposition 5.4 is defined. -/
theorem depth_ge_two (P : InductiveEulerParameters) : 2 ≤ depth P := by
  have hExponent : 0 < frequencyExponent P.exponentParameter (P.order 2) := by
    unfold frequencyExponent
    exact Nat.mul_pos (Nat.mul_pos (by decide) (zero_lt_one.trans_le P.exponentParameter_ge))
      (Nat.succ_pos _)
  unfold depth
  omega

/-- Select the physical hierarchy over this exact leading wave and parent. This is the data of
the finite expansion of Proposition 5.4 over the shear on `[0, S_1]`, at the depth `depth P`:
the leading wave `d.leading` and the residual of the shear in label coordinates. Its
approximate velocity, pressure and residual are the fields `V`, `Π` and `R_V` of Lemma 5.8 for
the first step; the first new velocity `U_1` is the truncation of this `V`. -/
def approximation : PhysicalApproximationData d.onSlab.geometry d.parent.pressure (depth P) :=
  d.onSlab.physicalApproximationData d.time_le_one d.leading (depth P)

/-- The fields of the first expansion are smooth on `[0, S_1] × ℝ³` and periodic, the velocity,
the residual, the oscillation and the mean part are odd and the pressure is even, the velocity
is divergence free, and the approximate equation (5.46) holds with the stated residual. This is
Lemma 5.8 without its bounds, for the first step; the frequency cutoff is applied to fields
with these properties. It is the statement `physicalApproximationProperties` for expansions
over a stage, applied to the stationary stage on `[0, S_1]`. -/
theorem properties : PhysicalApproximationProperties d.approximation :=
  d.onSlab.physicalApproximationProperties d.time_le_one d.leading (depth_ge_two P)

/-- At each time of `[0, S_1]`, every point where the oscillation of the first expansion does
not vanish is within distance `λ_0⁻¹` of a point of the lattice. This is the statement of
Theorem 7.1 about the support of `O_1`, on the lift of the torus. The oscillation lives on the
image of the envelope under the flow of the shear, and the radius of the envelope is at most
`(λ_0^9)^{-3}`. -/
theorem oscillation_support (t : ℝ) (ht : t ∈ Icc 0 (P.slab 1 0)) (x : Vec3)
    (hOsc : d.approximation.oscillation t x ≠ 0) :
    ∃ z : Fin 3 → ℤ, dist (latticeVector z) x ≤ (P.frequency 0)⁻¹ := by
  have hRadius := d.radius_le_inverse_power (j := 3) (by have ha := d.exponent_ge; omega)
  have hF : P.frequency 0 ≤ P.frequency 0 ^ 9 :=
    le_self_pow₀ ((by norm_num : (1 : ℝ) ≤ 4).trans d.frequency_base_ge_four)
      (by decide : (9 : ℕ) ≠ 0)
  exact d.onSlab.physicalApproximation_oscillation_support d.time_le_one d.leading
    ((by decide : 1 ≤ 2).trans (depth_ge_two P)) d.radius_pos
    ((by norm_num : (2 : ℝ) ≤ 4).trans d.frequency_base_ge_four)
    hF hRadius d.leading_inactive t ht x hOsc

/-- At each time of `[0, S_1]` the approximate velocity of the first expansion is the sum of
four fields: the stationary shear, the leading wave carried by the flow of the shear and
extended periodically from the cell, the remaining oscillation, and the mean part. The gradient
of the leading wave at the origin is the rank-one term of (5.50), and the other two corrections
give the error `E_c` there; the base of the induction uses the splitting in this way. The proof
is the decomposition of the expansion into its levels, with level one written as the explicit
first wave. -/
theorem velocity_split (t : ℝ) (ht : t ∈ Icc 0 (P.slab 1 0)) :
    d.approximation.velocity t = stationaryShear P.firstWaveTilt +
      localizedTransportedProfile (fun u => stationaryShearFlow P.firstWaveTilt (-u))
        (firstWaveLaunchCovector (P.frequency 1))
        (firstWaveLeadingProfile P.firstWaveTilt d.origin.scale (radius P a) (width P)) t +
      d.approximation.oscillationRemainder t + d.approximation.meanCorrection t :=
  PhysicalApproximationData.velocity_eq_first_leading d.onSlab.geometry
    d.parent_velocity d.parent_flow d.origin.scale d.frequency_pos.ne'
    d.radius_pos d.radius_cell d.width_pos d.width_le_one d.approximation
    ((by decide : 1 ≤ 2).trans (depth_ge_two P)) rfl ht

/-- The phase pressure remains mean zero after the lattice phase shift: at every time of
`[0, S_1]` and every label, the average over one period of the phase of the leading pressure of
the first expansion is zero. The first correction is normalized with this fact. In the proof
the leading pressure is a coefficient times the primitive `P_h` of the profile, evaluated at a
shifted phase; `P_h` is periodic with mean zero, and a shift of the phase does not change the
mean. -/
theorem leading_pressure_phaseMean_zero (t : ℝ) (ht : t ∈ Icc 0 (P.slab 1 0))
    (x : Vec3) : phaseMean (fun z => d.leading.output.p.val.val.val (t, x, z)) = 0 := by
  let a₀ := centeredLabel x
  let k := firstWaveLaunchCovector (P.frequency 1)
  let b := -⟪k, x⟫_ℝ + ⟪k, a₀⟫_ℝ
  let f := firstWaveLeadingPressureProfile P.firstWaveTilt d.origin.scale (P.frequency 1)
    (radius P a) (width P) t a₀
  let c := -wavePressureCoefficient (radialEnvelope (radius P a) a₀)
    (firstWaveTransportedCovector P.firstWaveTilt (P.frequency 1) t a₀)
    (firstWaveSmoothSeed P.firstWaveTilt d.origin.scale t a₀)
    (firstWaveMaterialGradient P.firstWaveTilt a₀)
  have hf : f = fun z => c • wavePressurePrimitive (width P) z := by
    unfold f c
    rw [firstWaveLeadingPressureProfile_eq_phasePressure]
    change oscillatoryPhasePressure _ _ (fun _ => 0)
      (fun z => (radialEnvelope (radius P a) a₀ * waveProfile (width P) z) •
        firstWaveSmoothSeed P.firstWaveTilt d.origin.scale t a₀) = _
    exact oscillatoryPhasePressure_primary_eq _ _ _ _ _
  have hper : Function.Periodic f 1 := by
    rw [hf]
    exact fun z => congrArg (c • ·) (periodic_wavePressurePrimitive d.width_pos d.width_le_one z)
  have hvalue : (fun z => d.leading.output.p.val.val.val (t, x, z)) = fun z => f (z + b) := by
    funext z
    change (firstWaveHierarchyLeadingPressure P.firstWaveTilt d.origin.scale d.frequency_pos.ne'
      d.radius_pos d.radius_cell d.width_pos d.width_le_one).val.val.val (t, x, z) = _
    rw [firstWaveHierarchyLeadingPressure_eval _ _ d.frequency_pos.ne' d.radius_pos d.radius_cell
      d.width_pos d.width_le_one ⟨ht, mem_univ _⟩]
    unfold phaseTwistedPeriodizeCentered f
    congr 1
    simp only [b, k, a₀, sub_eq_add_neg, add_assoc]
  rw [hvalue, phaseMean_translate_periodic hper, hf, phaseMean_const_smul,
    phaseMean_wavePressurePrimitive d.width_pos d.width_le_one, smul_zero]

/-- The first wave has no switching term in the momentum equation of its leading wave: its
switch is identically one. -/
@[simp] theorem leadingSwitch_eq_zero : d.leading.leadingSwitch = 0 := rfl

/-- The first wave has no switching term in its divergence correction either. -/
@[simp] theorem completionSwitch_eq_zero : d.leading.completionSwitch = 0 := rfl

/-- The first wave uses the physical completion of its zero activation force. -/
theorem completionSwitch_eq_selected :
    d.leading.completionSwitch = d.approximation.solvers.complete d.leading.leadingSwitch := by
  let g := d.onSlab.geometry
  change 0 = complete d.time_pos g.inverse g.covector
    g.oscillation.covector_independent g.oscillation.covector_ne_zero 0
  exact (complete_zero_of_phaseIndependent d.time_pos g.inverse g.covector
    g.mean.inverse_independent g.oscillation.covector_independent g.oscillation.covector_ne_zero).symm

end InductiveFirstWaveSelection

/-- A single base-frequency threshold selects the first origin, geometry,
and physical leading input at any prescribed envelope exponent. The statement: there is a
number `N ≥ 4` such that for every schedule `P` with `N ≤ P.frequency 0` whose time intervals
satisfy (7.7), and for every radius exponent `a ≥ 6`, an `InductiveFirstWaveSelection P a`
exists. This is the choice of the first wave in item 2 of the proof of Theorem 7.1, for `N`
large; the scheduled construction starts from it. In the proof the bound `τ_1 ≤ λ_0^{-1/16}`
and `λ_0 ≥ (64π)^16` give `S_1 |B_s| ≤ 1/8`, `λ_0 ≥ e` gives `4 log λ_3 ≥ 1` and so `ε_1 ≤ 1`,
the threshold of `exists_onSlab_threshold` gives the shear as a parent on `[0, S_1]`, and
`firstWaveOrigin_exists` gives the pair at the origin. -/
theorem exists_inductiveFirstWaveSelection_threshold :
    ∃ N : ℝ, 4 ≤ N ∧ ∀ (P : InductiveEulerParameters), N ≤ P.frequency 0 →
      P.LifetimeBounds → ∀ a : ℕ, 6 ≤ a → Nonempty (InductiveFirstWaveSelection P a) := by
  obtain ⟨Ngeom, hNgeom, hGeometry⟩ := InductiveEulerStage.exists_onSlab_threshold
  let N := max Ngeom (max (1 + 4 * Real.pi) (max (Real.exp 1) ((64 * Real.pi) ^ (16 : ℕ))))
  refine ⟨N, hNgeom.trans (le_max_left _ _), ?_⟩
  intro P hN hLife a ha
  have hNgeom' : Ngeom ≤ P.frequency 0 := (le_max_left _ _).trans hN
  have hBase : 1 + 4 * Real.pi ≤ P.frequency 0 :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hExp : Real.exp 1 ≤ P.frequency 0 :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hLarge : (64 * Real.pi) ^ (16 : ℕ) ≤ P.frequency 0 :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hMono := frequencySchedule_frequency_mono P.exponentParameter P.order P.frequency
    P.exponentParameter_ge (by linarith only [hBase, Real.pi_gt_three]) P.frequency_step
  have hGain : 1 ≤ 4 * Real.log (P.frequency 3) := by
    have hg := Real.log_le_log (Real.exp_pos 1) (hExp.trans (hMono (Nat.zero_le 3)))
    rw [Real.log_exp] at hg
    linarith
  have hTilt : |P.firstWaveTilt| ≤ 1 := by
    rw [firstWaveTilt, couplingRatioOfGain, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    exact (inv_le_one₀ (sq_pos_of_pos (zero_lt_one.trans_le hGain))).2 (one_le_pow₀ hGain)
  have hTime : P.slab 1 0 = 2 * inductionHalfLength P.frequency 0 := by
    rw [P.slab_succ, zero_add]
  have hT : 0 < P.slab 1 0 := by
    rw [hTime]
    exact mul_pos zero_lt_two (hLife.step 0).1
  have hT₁ : P.slab 1 0 ≤ 1 := by
    rw [hTime]
    linarith only [hLife.first]
  have hSmall := firstWave_stationaryShear_window_small hTilt hT.le hTime.le (hLife.step 0).2.1 hLarge
  have hf : 0 < P.frequency 1 :=
    (show 0 < P.frequency 0 by linarith only [hBase, Real.pi_gt_three]).trans_le (hMono (Nat.zero_le 1))
  have hk : firstWaveLaunchCovector (P.frequency 1) ≠ 0 :=
    smul_ne_zero hf.ne' (by simp [EuclideanSpace.single])
  obtain ⟨d⟩ := hGeometry P hNgeom' (stationaryInductiveEulerStage P hTilt hBase)
    hT (by simpa only [P.slab_zero] using hT₁) hk
  obtain ⟨w⟩ := firstWaveOrigin_exists (s := P.firstWaveTilt) hT.le hf
  exact ⟨⟨ha, hT, hT₁, hBase, hTilt, hGain, hSmall, w, d⟩⟩

end

end TorusEuler
