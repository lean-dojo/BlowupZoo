/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/InductiveLaterWaveSelection.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.PhysicalInitialSlice
public import Euler.Torus.Hierarchy.PrimaryPressureCenter
public import Euler.Torus.Hierarchy.TwistedLeadingSwitch
public import Euler.Torus.Induction.PhysicalApproximation
public import Euler.Torus.Induction.StageVelocityJetBounds
public import Euler.Torus.Launch.LaterPhysicalLeadingInput

/-!
# A later wave over the last two stages, and its expansion

Over the last two stages and their wave we select the next wave: its wave vector and seed at the
origin with the next crossing, its seed on the envelope and its expansion.
`TorusEuler.InductiveEulerTip.exists_selectedLaterInput_threshold`: for every strength constant
`C ≥ 2` there is `N ≥ 4` such that for `λ_0 ≥ N` a selection exists over the tip of every finite
sequence of steps. The comparison constant and the least radius exponent depend on `C`.
`Euler.Torus.Induction.LaterStageAssembly` builds a step from a
`TorusEuler.InductiveEulerTip.SelectedLaterInput` and its estimates, and
`Euler.Torus.Induction.ScheduledConstruction` uses the threshold.

## Motivation

Given two consecutive stages of the induction and the wave between them, which wave is added
next, and what is its expansion? This module fixes the data of a step `j ≥ 2` of Theorem 7.1
of the paper: the wave of Subsection 6.2 over the parent `U_{j-1}`, switched on at the time
`t_j` at which the wave before it reached the prescribed ratio of couplings, with its next
crossing, its seed on the envelope and the finite expansion of Section 5 at the depth (7.2).
It proves that these data exist over every tip of a finite sequence of steps when the first
frequency is large, which is the choice of the wave in items 2 and 3 of Subsection 7.2. The
step of the induction is built on them.

## The idea

A tip of index `n` holds the older stage `U_n`, the parent `U_{n+1}` and the wave between
them, which selected the activation time of the next wave. In the numbering of the paper these
are `U_{j-2}`, `U_{j-1}` and wave `j - 1`, with `j = n + 2`. Write `μ = λ_{j-1}`, `λ = λ_j`,
`D = μ^9`, and `[t_j, S_j]` for the active interval of the new wave.

By (T4) for wave `j - 1` the gradient of the parent at the origin has the splitting (6.5): the
gradient of the older stage, the rank-one term of the wave before, and an error. The
amplification results of Section 2 (Lemma 2.5 and Proposition 2.6 in the numbering of the
frozen manuscript) then give a new pair at the origin: a wave vector that starts as `λ E_3`
and a seed in the growing direction, normalized to the largest length `λ^{-3/4}`. The pair
satisfies (5.5) with `D`, and the ratio of its couplings first reaches `ε_j` at a time
`t_{j+1}` with `t_{j+1} - t_j ≤ τ_j`. The constant vector of the phase, called the carrier, is
`k_* = (D_a X(t_j, 0))ᵀ κ(t_j)`; the flow of the parent transports it back to `κ` at the
origin.

The rest follows Subsection 5.1. The parent is restricted to `[0, S_j]`. The seed is extended
from the origin to the labels of the envelope of radius `ℓ = D^{-a}` by (5.4), with the bounds
of Lemma 5.3, and it is smooth and even in the label. The leading term of the expansion is the
localized wave `χ̃ g a F_h` with `h = λ^{-1/2}`, and the expansion of Proposition 5.4 is taken
at the depth `P = 6 K_{j+1}`. The module records what the estimates use later: the oscillation
vanishes on `[0, t_j]` and outside the points within `μ⁻¹` of the lattice; the gradient of the
approximate velocity at the origin is the gradient of the parent plus `χ̃ a ⊗ κ` plus the
gradients of the remaining oscillation and of the mean part; and the strength of the wave at
its crossing satisfies (7.3).

## Main results

* **definition** `TorusEuler.InductiveEulerTip.SelectedLaterInput`: the data of a later wave
  over a tip, for an envelope constant `Cenv` and a radius exponent `a ≥ 6`: `0 < S_j ≤ 1`,
  `μ ≥ 4`, the splitting of the gradient of the parent and the selected pair with its crossing,
  the carrier with `|k_*| ≤ D λ`, the parent restricted to `[0, S_j]`, and the seed on the
  envelope with its regularity and its parity.
* **definition** `TorusEuler.InductiveEulerTip.SelectedLaterInput.approximation`: the expansion
  of Proposition 5.4 over the parent with this leading wave at the depth `6 K_{j+1}`.
* **family** `TorusEuler.InductiveEulerTip.SelectedLaterInput.properties`: for every selected
  later wave, the fields of this expansion are smooth and periodic, have the parities of the
  construction, the velocity is divergence free, and the approximate equation (5.46) holds.
* **family** `TorusEuler.InductiveEulerTip.SelectedLaterInput.oscillation_vanishes`: the
  oscillation of the expansion is zero at every time of `[0, t_j]`.
* **family** `TorusEuler.InductiveEulerTip.SelectedLaterInput.oscillation_support`: on
  `[0, S_j]` every point where the oscillation does not vanish is within `μ⁻¹` of a lattice
  point.
* **family** `TorusEuler.InductiveEulerTip.SelectedLaterInput.gradient_split`: on `[t_j, S_j]`
  the gradient of the approximate velocity at the origin is the gradient of the parent plus
  `χ̃ a ⊗ κ` plus `centralError`.
* **family** `TorusEuler.InductiveEulerTip.SelectedLaterInput.strength_at_crossing`: if
  `λ_0 ≥ e` and the constant `C` of (7.3) is at least `18 e³`, then at the crossing
  `C⁻¹ λ^{1/4} ≤ |κ| |a| ≤ C λ^{1/4} (4 log λ_{j+2})²`.
* **family** `TorusEuler.InductiveEulerTip.exists_selectedLaterInput_threshold`: for every
  `C ≥ 2` there are a comparison constant `C₀ ≥ 240`, a threshold `N ≥ 4`, an envelope constant
  `Cenv ≥ 0` and an exponent `A ≥ 6` such that over the tip of every finite sequence of steps
  of a schedule with `λ_0 ≥ N` and these two constants, and for every `a ≥ A`, a selection of
  the later wave exists.

## Relations

The pair at the origin and its crossing come from
`TorusEuler.exists_inductiveEulerTip_laterWave_threshold`
(`Euler.Torus.Induction.StageConstruction`), which applies the amplification results of
Section 2 to the tip. The parent on the shorter interval is
`TorusEuler.InductiveEulerStage.exists_onSlab_threshold`
(`Euler.Torus.Induction.ParentGeometry`). The seed on the envelope is
`TorusEuler.LocalizedAmplitude.exists_seedOn_of_parent_bounds`
(`Euler.Torus.Amplification.LocalizedSeed`), with the bounds for the parent from
`TorusEuler.InductiveEulerStage.exists_velocity_jet_bounds` and
`TorusEuler.InductiveEulerStage.exists_velocity_gradient_bound`
(`Euler.Torus.Induction.StageVelocityJetBounds`); its regularity is
`TorusEuler.LocalizedAmplitude.SeedOn.hierarchyRegularity_of_parent`
(`Euler.Torus.Launch.LaterWaveHierarchyInput`). The leading term is
`TorusEuler.HierarchyTwistedProfile.PhysicalLeadingInput.ofLaterWave`
(`Euler.Torus.Launch.LaterPhysicalLeadingInput`), and the expansion and its properties are
those of `Euler.Torus.Induction.PhysicalApproximation`.

`Euler.Torus.Induction.LaterStageAssembly` proves the further facts about a selection and turns
it into a step of the induction. `Euler.Torus.Induction.LaterActivationJetBounds`,
`Euler.Torus.Induction.UniformStageEstimates`, `Euler.Torus.Launch.LaterWavePrimaryPressureBound`
and modules of the folder `Terminal` estimate its expansion, and
`Euler.Torus.Induction.ScheduledConstruction` uses the threshold. The corresponding module for
the first wave is `Euler.Torus.Induction.FirstWaveSelection`.

## What stays open

No estimate for the expansion is proved here; the module selects it and records its structure.
The bound `|E_c| ≤ λ^{-1/3}` for `centralError`, the bound for the switch and the bound
`π ≤ ν ≤ 4π` for the first coupling at the crossing are proved elsewhere in this folder. The
thresholds and the constants `C₀`, `N`, `Cenv` and `A` are not computed. The existence
statement needs a tip that comes from a finite sequence of steps, because the bound `S_j ≤ 1`
uses all earlier steps.
-/

@[expose] public section

open Set
open scoped ContDiff InnerProductSpace

namespace TorusEuler

open MovingWaveVector LocalizedAmplitude HierarchyTwistedProfile

noncomputable section

variable {P : InductiveEulerParameters} {n : ℕ}

/-- The parent's slab of every exact finite prefix still lies in the initial unit slab. -/
theorem InductiveEulerPrefix.tip_parent_slab_le_one {h : P.LifetimeBounds}
    {p : InductiveEulerTip P n} (prior : InductiveEulerPrefix P h n p) :
    P.slab (n + 1) p.activation ≤ 1 := by
  induction prior with
  | initial b =>
    change 0 + 2 * inductionHalfLength P.frequency 0 ≤ 1
    linarith only [h.first]
  | @append i tip prior step ih =>
    exact (tip.next_slab_lt h).le.trans ih

namespace InductiveEulerTip

variable (p : InductiveEulerTip P n)

local notation "T₊" => P.slab (n + 2) p.nextActivation
local notation "D₊" => P.frequency (n + 1) ^ 9
local notation "λ₊" => P.frequency (n + 2)
local notation "I₊" => Icc (0 : ℝ) T₊
local notation "A₊" => Icc p.nextActivation T₊

/-- The physical comparison uses the actual previous wave and two actual stages. -/
abbrev LaterWindow := LaterPhysicalWindow p.older.velocity p.parent.velocity p.wave.waveVector
  p.wave.amplitude p.wave.error p.nextActivation T₊

/-- The selected crossing uses the next scheduled frequency and gain. -/
abbrev LaterSelection (w : p.LaterWindow) := LaterWaveSelection p.parent.velocity w.physical
  P.comparisonConstant (inductionHalfLength P.frequency (n + 1)) λ₊ (4 * Real.log (P.frequency (n + 4))) D₊

/-- Pull back the selected wave's activation covector to the initial label coordinates. -/
abbrev laterCarrier {w : p.LaterWindow} (s : p.LaterSelection w) : Vec3 :=
  (fderiv ℝ (p.parent.flow 0 p.nextActivation) (0 : Vec3)).adjoint (s.crossing.waveVector p.nextActivation)

local notation "Radius(" a ")" => (D₊ ^ a)⁻¹
local notation "Width" => λ₊ ^ (-1 / 2 : ℝ)
local notation "Slope(" C ")" => amplitudeLabelSlope D₊ (C * D₊ ^ 24) (C * D₊ ^ 24)
  (C * D₊ ^ 24) (C * D₊ ^ 24)

/-- All qualitative inputs for the later wave, with its selected crossing,
label seed and restricted parent tied to the same certified prefix tip. For a tip `p`, an
envelope constant `Cenv` and a radius exponent `a ≥ 6` the record holds: the final time `T₊` of
the step with `0 < T₊ ≤ 1`; the bound `4 ≤ μ` for the frequency `μ` of the parent; the
splitting of the gradient of the parent at the origin (`window`); the pair at the origin with
its first crossing and the conditions (5.5) (`selection`); the carrier `k_*`, which is not
zero, has norm at most `D₊ * λ₊` and is transported by the flow of the parent to the wave
vector of the selection at the origin; the parent restricted to `[0, T₊]` with this carrier;
and the seed on the envelope of radius `(D₊ ^ a)⁻¹`, with the bounds of Lemma 5.3, its
smoothness, and its evenness in the label. Here `D₊ = μ ^ 9` and `λ₊` is the frequency of the new
wave. The expansion and the step of the induction for a later wave are built from such a
record, and `exists_selectedLaterInput_threshold` shows that one exists. -/
structure SelectedLaterInput (Cenv : ℝ) (a : ℕ) where
  time_pos : 0 < T₊
  time_le_one : T₊ ≤ 1
  radiusExponent_ge_six : 6 ≤ a
  parent_frequency_ge_four : 4 ≤ P.frequency (n + 1)
  window : p.LaterWindow
  selection : p.LaterSelection window
  carrier_nonzero : p.laterCarrier selection ≠ 0
  carrier_transport : EqOn (labelWaveVector p.parent.flow 0 0 (p.laterCarrier selection))
    selection.crossing.waveVector A₊
  carrier_bound : ‖p.laterCarrier selection‖ ≤ D₊ * λ₊
  parent : p.parent.OnSlab time_pos (p.laterCarrier selection)
  seed : SeedOn (fun t x => fderiv ℝ (p.parent.velocity t) (p.parent.flow 0 t x))
    (fun t x => labelWaveVector p.parent.flow 0 x (p.laterCarrier selection) t)
    selection.crossing.amplitude p.nextActivation T₊ (Radius(a)) D₊ (Slope(Cenv))
  regularity : seed.HierarchyRegularity window.physical.rate Width
  seed_even : ∀ t ∈ A₊, Function.Even (seed.amplitude t)

namespace SelectedLaterInput

variable {p} {Cenv : ℝ} {a : ℕ} (d : p.SelectedLaterInput Cenv a)

/-- The carrier of a selected later wave: the constant vector `k_*` of its phase, which is the
wave vector at the activation time pulled back to the labels. -/
abbrev carrier : Vec3 := p.laterCarrier d.selection

/-- The radius `ℓ = (D₊ ^ a)⁻¹` of the envelope of a selected later wave, a negative power of the
bound `D₊` for the parent. -/
abbrev radius (_input : p.SelectedLaterInput Cenv a) : ℝ := Radius(a)

/-- The width `h = λ₊ ^ (-1/2)` of the profile of a selected later wave. -/
abbrev width (_input : p.SelectedLaterInput Cenv a) : ℝ := Width

/-- Level one of the expansion of a selected later wave: the localized wave `χ̃ g a F_h` with its
pressure, as profiles of time, label and phase, together with the two terms that the switch
`χ̃` adds. -/
abbrev leading : PhysicalLeadingInput d.parent.geometry :=
  PhysicalLeadingInput.ofLaterWave d.parent.geometry d.seed d.regularity d.parent.deformationOn.flow
    d.parent.smooth_velocity (fun t _ => p.parent.periodic_velocity t)
    (fun t ht => p.parent.odd_velocity t (d.parent.subset ht)) d.seed_even

/-- The depth of the expansion of a selected later wave: the number `P = 6 K` of (7.2), with `K`
the frequency exponent of the next order. -/
abbrev depth (_input : p.SelectedLaterInput Cenv a) : ℕ :=
  6 * frequencyExponent P.exponentParameter (P.order (n + 3))

/-- The actual approximation at the scheduled retained depth. This is the data of the finite
expansion of Proposition 5.4 over the parent on `[0, T₊]`: the leading wave `d.leading` and the
residual of the parent in label coordinates. Its approximate velocity, pressure and residual
are the fields `V`, `Π` and `R_V` of Lemma 5.8 for this step; the new velocity of the step is
the truncation of this `V`. -/
def approximation : PhysicalApproximationData d.parent.geometry p.parent.pressure d.depth :=
  d.parent.physicalApproximationData d.time_le_one d.leading d.depth

/-- The depth of the expansion of a selected later wave is at least two, the least depth at
which the expansion of Proposition 5.4 is defined. -/
theorem depth_ge_two : 2 ≤ d.depth := by
  have hb : 0 < P.exponentParameter := P.exponentParameter_ge
  have hPositive : 0 < frequencyExponent P.exponentParameter (P.order (n + 3)) := by
    unfold frequencyExponent
    positivity
  change 2 ≤ 6 * frequencyExponent P.exponentParameter (P.order (n + 3))
  omega

/-- The selected input already supplies all exact qualitative cutoff premises. The fields of the
expansion of a selected later wave are smooth on `[0, T₊] × ℝ³` and periodic, the velocity, the
residual, the oscillation and the mean part are odd and the pressure is even, the velocity is
divergence free, and the approximate equation (5.46) holds with the stated residual. This is
Lemma 5.8 without its bounds, for a later step; the frequency cutoff is applied to fields with
these properties. It is the statement `physicalApproximationProperties` for expansions over a
stage, applied to the parent of the tip on `[0, T₊]`. -/
theorem properties : PhysicalApproximationProperties d.approximation :=
  d.parent.physicalApproximationProperties d.time_le_one d.leading d.depth_ge_two

/-- The wrapped wave and both switch sources have the same closed support envelope. -/
theorem leading_inactive : d.leading.Inactive p.nextActivation
    (tsupport (periodizeCentered (radialEnvelope d.radius))) :=
  PhysicalLeadingInput.ofLaterWave_inactive d.parent.geometry d.seed d.regularity
    d.parent.deformationOn.flow d.parent.smooth_velocity (fun t _ => p.parent.periodic_velocity t)
    (fun t ht => p.parent.odd_velocity t (d.parent.subset ht)) d.seed_even
    (isClosed_tsupport _) (subset_tsupport _)

/-- The normalized phase pressure belongs to the same selected leading wave. -/
theorem leading_pressure_phaseMean (t : ℝ) (ht : t ∈ I₊) (x : Vec3) :
    phaseMean (fun s => d.leading.output.p.val.val.val (t, x, s)) = 0 :=
  d.seed.twistedPressure_phaseMean_zero d.regularity d.carrier ht x

/-- The selected activation force has zero phase average. -/
theorem leadingSwitch_average : d.approximation.operators.average d.leading.leadingSwitch = 0 :=
  d.seed.twistedLeadingSwitch_average_zero d.regularity d.carrier

/-- The selected activation force is transverse on the full profile slab. -/
theorem leadingSwitch_transverse (z : HierarchyProfilePoint) (hz : z ∈ hierarchyProfileSlab T₊) :
    ⟪d.parent.geometry.covector.val.val.val z, d.leading.leadingSwitch.val.val.val z⟫_ℝ = 0 :=
  d.seed.twistedLeadingSwitch_transverse d.regularity d.parent.geometry.covector
    d.parent.geometry.covector_value z hz

/-- The activation completion is the same curl operator as in the finite hierarchy. -/
theorem completionSwitch_eq_complete :
    d.leading.completionSwitch = d.approximation.solvers.complete d.leading.leadingSwitch := rfl

/-- At the activation time, the selected leading velocity is zero at every label and phase. -/
theorem leading_eq_zero_through_activation (t : ℝ) (ht : t ∈ I₊) (ht₀ : t ≤ p.nextActivation)
    (x : Vec3) (s : ℝ) : d.leading.output.V.val.val.val (t, x, s) = 0 :=
  d.seed.twistedLeading_before_activation d.regularity d.carrier ht ht₀ x s

/-- The correction vanishes through the activation time, including stage two. At every time
`t` with `0 ≤ t ≤ t_j`, the activation time of the selected later wave, the oscillation of its
expansion is the zero field. This is the statement of Theorem 7.1 that `O_j` vanishes on
`[0, t_j]` for `j ≥ 2`; with it the whole increment of the velocity on `[0, t_j]` is the part
that (7.4) bounds in Hölder norms, the estimate that the limit sums. In the proof the leading
wave vanishes up to the activation time, because its switch does, and the higher oscillatory
profiles solve their equations from zero data. -/
theorem oscillation_vanishes (t : ℝ) (ht : t ∈ Icc 0 p.nextActivation) : d.approximation.oscillation t = 0 := by
  have ht₀ : p.nextActivation ≤ T₊ := d.regularity.start_lt_end.le
  funext x
  exact d.approximation.oscillation_eq_zero_through_nonnegative_activation
    ((by decide : 1 ≤ 2).trans d.depth_ge_two) (isClosed_tsupport _) p.next_activation_nonnegative
    d.leading_inactive (fun _ a s => d.leading_eq_zero_through_activation 0
      (left_mem_Icc.mpr d.time_pos.le) p.next_activation_nonnegative a s)
    ⟨ht.1, ht.2.trans ht₀⟩ x (Or.inl ht.2)

include d in
/-- The frequency of the parent of a selected later wave is at least two. -/
theorem parent_frequency_ge_two : 2 ≤ P.frequency (n + 1) :=
  (by norm_num : (2 : ℝ) ≤ 4).trans d.parent_frequency_ge_four

include d in
/-- The frequency `μ` of the parent is at most the bound `D₊ = μ ^ 9` that the step uses for the
parent. -/
theorem parent_frequency_le_scale : P.frequency (n + 1) ≤ D₊ := by
  have hμ₁ := (by norm_num : (1 : ℝ) ≤ 2).trans d.parent_frequency_ge_two
  simpa only [pow_one] using pow_le_pow_right₀ hμ₁ (by decide : (1 : ℕ) ≤ 9)

include d in
/-- The bound `D₊` for the parent of a selected later wave is at least two, as Subsection 5.1
asks. -/
theorem parent_scale_ge_two : 2 ≤ D₊ :=
  d.parent_frequency_ge_two.trans d.parent_frequency_le_scale

/-- The reciprocal of the radius of the envelope is `D₊ ^ a`. -/
theorem radius_inv : d.radius⁻¹ = D₊ ^ a := inv_inv _

/-- Every power of the coframe scale through the chosen envelope exponent is absorbed. -/
theorem radius_mul_parent_power {j : ℕ} (hj : j ≤ a) : d.radius * D₊ ^ j ≤ 1 := by
  have hD := (by norm_num : (1 : ℝ) ≤ 2).trans d.parent_scale_ge_two
  have hPow : 0 < D₊ ^ j := pow_pos (zero_lt_one.trans_le hD) j
  have hRadius : d.radius ≤ (D₊ ^ j)⁻¹ := inv_anti₀ hPow (pow_le_pow_right₀ hD hj)
  exact (mul_le_mul_of_nonneg_right hRadius hPow.le).trans_eq (inv_mul_cancel₀ hPow.ne')

/-- The chosen envelope gives the exact lattice-distance bound in T4. At each time of
`[0, T₊]`, every point where the oscillation of the expansion does not vanish is within
distance `μ⁻¹` of a point of the lattice, where `μ` is the frequency of the parent. In the paper
this is the statement of Theorem 7.1 that `O_j` is supported in the ball of radius `λ_{j-1}⁻¹`
about the origin, read on the lift of the torus; the limits away from the origin rest on it.
The oscillation lives on the image of the envelope under the flow of the parent, whose
Jacobian is at most `D₊`, and the radius of the envelope is at most `(D₊ ^ 3)⁻¹`. -/
theorem oscillation_support (t : ℝ) (ht : t ∈ I₊) (x : Vec3)
    (hx : d.approximation.oscillation t x ≠ 0) :
    ∃ z : Fin 3 → ℤ, dist (latticeVector z) x ≤ (P.frequency (n + 1))⁻¹ := by
  have hD := (by norm_num : (1 : ℝ) ≤ 2).trans d.parent_scale_ge_two
  have hRadius : d.radius ≤ (D₊ ^ (3 : ℕ))⁻¹ :=
    inv_anti₀ (pow_pos (zero_lt_one.trans_le hD) _) (pow_le_pow_right₀ hD
      ((by decide : 3 ≤ 6).trans d.radiusExponent_ge_six))
  exact d.parent.physicalApproximation_oscillation_support d.time_le_one d.leading
    ((by decide : 1 ≤ 2).trans d.depth_ge_two) d.regularity.envelope_pos
    d.parent_frequency_ge_two d.parent_frequency_le_scale hRadius d.leading_inactive t ht x hx

/-- The physical contribution of the higher oscillations and mean to the
central gradient of the actual approximate field. -/
def centralError (t : ℝ) : Vec3 →L[ℝ] Vec3 :=
  fderiv ℝ (d.approximation.oscillationRemainder t) 0 + fderiv ℝ (d.approximation.meanCorrection t) 0

/-- Differentiating the actual Eulerian hierarchy at the center gives the
selected wave term and the exact two-profile error. At every time `t` of the active interval
of a selected later wave, the gradient at the origin of the approximate velocity equals the
gradient of the parent, plus the value of the switch times `a ⊗ κ` for the selected seed and
wave vector at the origin, plus `d.centralError t`, the sum of the gradients at the origin of
the remaining oscillation and of the mean part. This is the identity in (5.50) of Lemma 5.9,
before the bound for the error; (T4) for the new wave starts from it. In the proof the
approximate velocity is the parent plus the leading wave plus the remaining oscillation plus
the mean part, the leading wave has the rank-one gradient at the origin, and the transported
wave vector of the carrier is the selected wave vector. -/
theorem gradient_split (t : ℝ) (ht : t ∈ A₊) :
    fderiv ℝ (d.approximation.velocity t) 0 = fderiv ℝ (p.parent.velocity t) 0 +
      waveSwitch p.nextActivation d.window.physical.rate t •
        InnerProductSpace.rankOne ℝ (d.selection.crossing.amplitude t) (d.selection.crossing.waveVector t) +
      d.centralError t := by
  let b := d.approximation
  have htSlab : t ∈ I₊ := ⟨p.next_activation_nonnegative.trans ht.1, ht.2⟩
  have hper (r : ℝ) (_ : r ∈ I₊) : SpatiallyPeriodic (p.parent.velocity r) := p.parent.periodic_velocity r
  have hodd (r : ℝ) (hr : r ∈ I₊) : Function.Odd (p.parent.velocity r) := p.parent.odd_velocity r (d.parent.subset hr)
  have hSlice {U : Velocity}
      (hU : ContDiffOn ℝ ∞ (Function.uncurry U) (I₊ ×ˢ (univ : Set Vec3))) :
      DifferentiableAt ℝ (U t) 0 := by
    have hSmooth : ContDiff ℝ ∞ (U t) := contDiffOn_univ.mp
      (hU.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x _ => ⟨htSlab, mem_univ x⟩)
    exact hSmooth.differentiable (by simp) 0
  have hL : HasFDerivAt (b.leadingVelocity t)
      (waveSwitch p.nextActivation d.window.physical.rate t • InnerProductSpace.rankOne ℝ
        (d.selection.crossing.amplitude t) (labelWaveVector p.parent.flow 0 0 d.carrier t)) 0 :=
    SeedOn.hasFDerivAt_twistedLeading_parentGraph_origin d.regularity d.parent.deformationOn.flow
      d.parent.smooth_velocity hper hodd htSlab
  rw [d.carrier_transport ht] at hL
  have hOsc := hSlice (b.oscillationRemainder_smooth d.parent.deformationOn.flow d.parent.smooth_velocity hper)
  have hMean := hSlice d.properties.mean_smooth
  have hSplit := congrFun (b.velocity_eq_parent_add_leading_add_remainder_add_mean
    ((by decide : 1 ≤ 2).trans d.depth_ge_two)) t
  have hD := ((((hSlice d.parent.smooth_velocity).hasFDerivAt.add hL).add hOsc.hasFDerivAt).add
    hMean.hasFDerivAt).fderiv
  rw [show d.approximation.velocity t = p.parent.velocity t + b.leadingVelocity t + b.oscillationRemainder t +
    b.meanCorrection t from hSplit]
  change fderiv ℝ (p.parent.velocity t + b.leadingVelocity t + b.oscillationRemainder t + b.meanCorrection t) 0 = _
  rw [hD]
  unfold centralError
  abel

/-- The common strength constant applies to the actual selected pair at its crossing. If
`exp 1 ≤ P.frequency 0` and `18 * exp 3 ≤ P.strengthConstant`, then at the crossing time of a
selected later wave the strength `σ = ‖κ‖ * ‖a‖` of its pair at the origin lies between
`C⁻¹ * λ₊ ^ (1/4)` and `C * λ₊ ^ (1/4) * L ^ 2`, where `C` is the strength constant, `λ₊` the
frequency of the wave and `L` the gain `4 * log` of the frequency two steps later. These are the
strength bounds of (7.3); the next wave grows at a rate fixed by this strength. The proof takes
the bounds `exp (-1) / 4` and `18 * exp 3` of Proposition 2.6 for the peak `λ₊ ^ (-3/4)`
(`strength_bounds_for_next`) and enlarges them to `C⁻¹` and `C`. -/
theorem strength_at_crossing (hBase : Real.exp 1 ≤ P.frequency 0)
    (hC : 18 * Real.exp 3 ≤ P.strengthConstant) :
    let t := d.selection.crossing.crossing
    let σ := ‖d.selection.crossing.waveVector t‖ * ‖d.selection.crossing.amplitude t‖
    P.strengthConstant⁻¹ * λ₊ ^ (1 / 4 : ℝ) ≤ σ ∧
      σ ≤ P.strengthConstant * λ₊ ^ (1 / 4 : ℝ) * (4 * Real.log (P.frequency (n + 4))) ^ 2 := by
  let w := d.window
  let s := d.selection
  have hbase : 1 < P.frequency 0 := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hBase
  have hmono := frequencySchedule_frequency_mono P.exponentParameter P.order P.frequency
    P.exponentParameter_ge hbase.le P.frequency_step
  obtain ⟨_,hLogL,hStep,_⟩ := frequencySchedule_laterWindow_gains
    P.exponentParameter P.order P.threshold P.frequency P.exponentParameter_ge P.initial_order
    P.initial_threshold hbase P.frequency_step P.order_maximum P.threshold_pos P.threshold_floor n
  have hL : 1 ≤ 4 * Real.log (P.frequency (n + 3)) := by
    have hlog := Real.log_le_log (Real.exp_pos 1) (hBase.trans (hmono (Nat.zero_le (n + 1))))
    rw [Real.log_exp] at hlog
    exact hlog.trans hLogL
  have hScale : 0 < λ₊ := (zero_lt_one.trans hbase).trans_le (hmono (Nat.zero_le (n + 2)))
  have hRatio : w.physical.ratio = couplingRatioOfGain (4 * Real.log (P.frequency (n + 3))) := by
    unfold PhysicalAmplification.ratio PhysicalAmplification.thirdCoupling
      PhysicalAmplification.firstCoupling PhysicalAmplification.basis
    rw [w.preceding_vector_eq, w.preceding_amplitude_eq, w.older_gradient_eq]
    exact p.wave.ratio_at_crossing
  have hBounds (peak : ℝ) (hpeak : peak = λ₊ ^ (-(3 / 4 : ℝ)))
      (crossing : w.physical.GrowingCrossing s.window λ₊ peak
        (couplingRatioOfGain (4 * Real.log (P.frequency (n + 4))))) :
      (Real.exp (-1) / 4) * λ₊ ^ (1 / 4 : ℝ) ≤
        ‖crossing.waveVector crossing.crossing‖ * ‖crossing.amplitude crossing.crossing‖ ∧
      ‖crossing.waveVector crossing.crossing‖ * ‖crossing.amplitude crossing.crossing‖ ≤
        (18 * Real.exp 3) * λ₊ ^ (1 / 4 : ℝ) * (4 * Real.log (P.frequency (n + 4))) ^ 2 := by
    subst peak
    exact PhysicalAmplification.GrowingCrossing.strength_bounds_for_next hScale hL hStep hRatio crossing
  obtain ⟨hl,hu⟩ := hBounds _ (by rw [neg_div]) s.crossing
  have hInv : P.strengthConstant⁻¹ ≤ Real.exp (-1) / 4 :=
    (inv_anti₀ (by positivity : 0 < (18 : ℝ) * Real.exp 3) hC).trans inductionCrossingStrengthConstants.2
  exact ⟨(mul_le_mul_of_nonneg_right hInv (by positivity)).trans hl,
    hu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) (sq_nonneg _))⟩

end SelectedLaterInput

set_option maxHeartbeats 1600000 in
/-- A common initial threshold selects the actual later wave, its launch
coframe, its local seed and the same parent residual for every prefix. The statement: for every
`C ≥ 2` there are `C₀ ≥ 240`, `N ≥ 4`, `Cenv ≥ 0` and `A ≥ 6` such that, for every schedule `P`
with `N ≤ P.frequency 0`, `P.strengthConstant = C` and `P.comparisonConstant = C₀`, every tip `p`
of a finite sequence of steps of `P`, and every radius exponent `a ≥ A`, a
`p.SelectedLaterInput Cenv a` exists. This is the choice of wave `j ≥ 2` in items 2 and 3 of the
proof of Theorem 7.1, for a large first frequency and with constants that do not depend on the
step; the scheduled construction uses it at every step after the first. The proof takes the
pair at the origin and its crossing from `exists_inductiveEulerTip_laterWave_threshold`,
restricts the parent to the new interval with `exists_onSlab_threshold`, and extends the seed
to the envelope with `exists_seedOn_of_parent_bounds`, using the bounds for the derivatives of
the parent and for the Jacobians of its flow. -/
theorem exists_selectedLaterInput_threshold (C : ℝ) (hC : 2 ≤ C) :
    ∃ (C₀ : ℕ) (N Cenv : ℝ) (A : ℕ), 240 ≤ C₀ ∧ 4 ≤ N ∧ 0 ≤ Cenv ∧ 6 ≤ A ∧
      ∀ {P : InductiveEulerParameters} {n : ℕ} (p : InductiveEulerTip P n) {h : P.LifetimeBounds},
        InductiveEulerPrefix P h n p → N ≤ P.frequency 0 → P.strengthConstant = C →
        P.comparisonConstant = C₀ → ∀ a : ℕ, A ≤ a → Nonempty (p.SelectedLaterInput Cenv a) := by
  -- thresholds and constants that do not depend on the step: the pair at the origin, the
  -- parent on a shorter interval, the derivatives of a stage, and the seed on the envelope
  obtain ⟨C₀,Nwave,hC₀,_,hWave⟩ := exists_inductiveEulerTip_laterWave_threshold C hC
  obtain ⟨Nparent,hNparent,hParent⟩ := InductiveEulerStage.exists_onSlab_threshold
  obtain ⟨R,hR,hJet⟩ := InductiveEulerStage.exists_velocity_jet_bounds
  obtain ⟨Ngrad,_,hGrad⟩ := InductiveEulerStage.exists_velocity_gradient_bound
  obtain ⟨Cenv,A,hCenv,_,hSeed⟩ := exists_seedOn_of_parent_bounds R hR
  let N := max Nparent (max Nwave Ngrad)
  refine ⟨C₀, N, Cenv, max 6 A, hC₀, hNparent.trans (le_max_left _ _), hCenv, le_max_left _ _, ?_⟩
  intro P n p h prior hBase hStrength hComparison a ha
  let T := P.slab (n + 2) p.nextActivation
  let D := P.frequency (n + 1) ^ 9
  let freq := P.frequency (n + 2)
  let radius (j : ℕ) := (D ^ j)⁻¹
  have hBase4 : 4 ≤ P.frequency 0 := hNparent.trans ((le_max_left _ _).trans hBase)
  have hmono := frequencySchedule_frequency_mono P.exponentParameter P.order P.frequency
    P.exponentParameter_ge ((by norm_num : (1 : ℝ) ≤ 4).trans hBase4) P.frequency_step
  have hμ : 4 ≤ P.frequency (n + 1) := hBase4.trans (hmono (Nat.zero_le _))
  have hμ₁ : 1 ≤ P.frequency (n + 1) := (by norm_num : (1 : ℝ) ≤ 4).trans hμ
  have hf : 1 ≤ freq := hμ₁.trans (hmono (by omega : n + 1 ≤ n + 2))
  have hfp : 0 < freq := zero_lt_one.trans_le hf
  -- the interval `[0, T]` of the new step lies in the interval of the parent and in `[0, 1]`,
  -- and the activation time lies in it
  have hT : 0 < T := p.next_slab_pos h
  have hTold : T ≤ P.slab (n + 1) p.activation := (p.next_slab_lt h).le
  have hT₁ : T ≤ 1 := hTold.trans prior.tip_parent_slab_le_one
  have ht₀T : p.nextActivation < T := by
    change p.nextActivation < p.nextActivation + 2 * inductionHalfLength P.frequency (n + 1)
    linarith only [(h.step (n + 1)).1]
  have ht₀ : p.nextActivation ∈ (Icc 0 T) := ⟨p.next_activation_nonnegative, ht₀T.le⟩
  have hsub : (Icc 0 T) ⊆ Icc 0 (P.slab (n + 1) p.activation) := Icc_subset_Icc_right hTold
  have hX : IsLabelFlowOn p.parent.velocity p.parent.flow (Icc 0 T) := p.parent.deformation.flow.mono hsub
  have hU : ContDiffOn ℝ ∞ (Function.uncurry p.parent.velocity) ((Icc 0 T) ×ˢ (univ : Set Vec3)) :=
    p.parent.smooth_velocity.mono (prod_mono_left hsub)
  have hper (t : ℝ) (_ : t ∈ (Icc 0 T)) : SpatiallyPeriodic (p.parent.velocity t) := p.parent.periodic_velocity t
  have hodd (t : ℝ) (ht : t ∈ (Icc 0 T)) : Function.Odd (p.parent.velocity t) := p.parent.odd_velocity t (hsub ht)
  -- the splitting of the gradient of the parent at the origin, and the selected pair with its
  -- crossing
  obtain ⟨w,⟨s⟩⟩ := hWave p h (((le_max_left Nwave Ngrad).trans (le_max_right _ _)).trans hBase)
    hStrength hComparison
  -- bounds for the parent on `[0, T]` at the scale `D`: the Jacobians of its flow, its gradient
  have hμD : P.frequency (n + 1) ≤ D := by
    simpa only [pow_one] using pow_le_pow_right₀ hμ₁ (by decide : (1 : ℕ) ≤ 9)
  have hD : 2 ≤ D := ((by norm_num : (2 : ℝ) ≤ 4).trans hμ).trans hμD
  have hF (t : ℝ) (ht : t ∈ (Icc 0 T)) (x : Vec3) : ‖fderiv ℝ (p.parent.flow 0 t) x‖ ≤ D :=
    ((p.parent.deformation.bounds t (hsub ht)).2.1 x).2.trans hμD
  have hG (t : ℝ) (ht : t ∈ (Icc 0 T)) (x : Vec3) : ‖fderiv ℝ (p.parent.flow t 0) (p.parent.flow 0 t x)‖ ≤ D :=
    ((p.parent.deformation.bounds t (hsub ht)).2.2 (p.parent.flow 0 t x)).2.trans hμD
  have hNg : Ngrad ≤ P.frequency (n + 1) :=
    (((le_max_right Nwave Ngrad).trans (le_max_right _ _)).trans hBase).trans (hmono (Nat.zero_le _))
  have hM (t : ℝ) (ht : t ∈ (Icc 0 T)) (x : Vec3) : ‖fderiv ℝ (p.parent.velocity t) x‖ ≤ D :=
    hGrad p.parent hNg t (hsub ht) x
  -- the carrier is the wave vector at the activation time pulled back to the labels; it is not
  -- zero, the flow transports it to the selected wave vector, and its norm is at most `D * freq`
  have hLaunch := s.crossing.launch_geometry hfp
  have hKexpr : p.laterCarrier s = freq • (fderiv ℝ (p.parent.flow 0 p.nextActivation) (0 : Vec3)).adjoint
      (w.physical.basis p.nextActivation 2) := by
    simp only [laterCarrier, hLaunch.1, map_smul, freq]
  have hTransport := s.crossing.transport_launch_covector hX hT (hU.of_le (by simp)) hper hodd ht₀
    s.clock_eq w.parent_gradient_eq
  dsimp only at hTransport
  rw [← hKexpr] at hTransport
  have hKnorm : ‖p.laterCarrier s‖ ≤ D * freq := by
    unfold laterCarrier
    calc
      _ ≤ ‖(fderiv ℝ (p.parent.flow 0 p.nextActivation) (0 : Vec3)).adjoint‖ *
          ‖s.crossing.waveVector p.nextActivation‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ D * freq := by
        rw [hLaunch.2.1, ContinuousLinearMap.adjoint.norm_map]
        exact mul_le_mul_of_nonneg_right (hF _ ht₀ _) hfp.le
  -- the parent restricted to `[0, T]`, with this carrier
  obtain ⟨parent⟩ := hParent P ((le_max_left _ _).trans hBase) p.parent hT hTold hTransport.1
  -- the radius `D ^ (-a)` of the envelope: positive, decreasing in `a`, and small against the cell
  have hD₁ : 1 ≤ D := (by norm_num : (1 : ℝ) ≤ 2).trans hD
  have hEll : 0 < radius a := inv_pos.mpr (pow_pos (zero_lt_one.trans_le hD₁) _)
  have hRadius (j : ℕ) (hj : j ≤ a) : radius a ≤ radius j :=
    inv_anti₀ (pow_pos (zero_lt_one.trans_le hD₁) _) (pow_le_pow_right₀ hD₁ hj)
  have ha₆ : 6 ≤ a := (le_max_left _ _).trans ha
  have haA : A ≤ a := (le_max_right _ _).trans ha
  have hEllFit : 2 * radius a < 1 / 2 := by
    have hCube : (2 : ℝ) ^ 3 ≤ D ^ 3 := pow_le_pow_left₀ zero_le_two hD _
    have hEighth : radius a ≤ (1 / 8 : ℝ) := (hRadius 3 (by omega)).trans (by
      simpa only [show ((2 : ℝ) ^ 3)⁻¹ = 1 / 8 by norm_num] using
        inv_anti₀ (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 3) hCube)
    linarith only [hEighth]
  -- the seed on the envelope with the bounds of Lemma 5.3, then its smoothness and its parity
  obtain ⟨seed⟩ := hSeed hT hT₁ ht₀ hD hX hU hper hodd hF hG hM
    (fun j k h₁ hj t ht x => hJet p.parent hμ₁ j k h₁ hj t (hsub ht) x) s.center hEll (hRadius A haA)
  obtain ⟨reg,hEven,_,_⟩ := SeedOn.hierarchyRegularity_of_parent p.next_activation_nonnegative ht₀T
    hX hU hper hodd hTransport.1 seed w.physical.rate_pos.le hEll hEllFit
    (Real.rpow_pos_of_pos hfp _) (Real.rpow_le_one_of_one_le_of_nonpos hf (by norm_num : (-1 / 2 : ℝ) ≤ 0))
  exact ⟨{
    time_pos := hT
    time_le_one := hT₁
    radiusExponent_ge_six := ha₆
    parent_frequency_ge_four := hμ
    window := w
    selection := s
    carrier_nonzero := hTransport.1
    carrier_transport := hTransport.2
    carrier_bound := hKnorm
    parent := parent
    seed := seed
    regularity := reg
    seed_even := hEven }⟩

end InductiveEulerTip

end

end TorusEuler
