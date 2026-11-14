/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3
import NavierStokes.Actual.Iteration.ExteriorPrefix
import NavierStokes.Base.Bounds.AngularGrowth

-- OpenAI's sources state no copyright holder (see NOTICE), so the header above has no copyright
-- line in Mathlib's form.
set_option linter.style.header false

/-!
# Angular growth of the selected solution in the inner core

The proof of the growth (3.6) of Theorem 3.1(iv) follows Step 5 of
Proposition 9.9 (Section 9.5). The ray starts at the radius `innerRadius`,
half the left edge of the active annulus, so every correction stage vanishes
there and the diagonal velocity equals the slow base once the zeroth cutoff
is on its plateau. As in Section 3.5, the growth path eventually lies where
the spatial and time cutoffs equal one, so the localized velocity keeps the
base asymptotic. The last theorem combines this with the whole-space
candidate properties of Theorem 1.1.

## Main definitions

* `innerRadius`: the starting radius of the growth ray.
* `selectedVelocity`, `selectedRawVelocity`: the selected localized and raw velocities.
* `AngularGrowth`: the growth property (3.6).

## Main results

* `selectedVelocity_angularGrowth`: the selected velocity has the growth (3.6).
* `selected_candidate_one_with_angular_growth`: the whole-space candidate with
  angular growth.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Theorem 3.1(iv) and the proof of Proposition 9.9, Step 5; Section 3.5: the growth path where the
  cutoffs equal one.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes.LocalAngularGrowth

open ProblemStatement CorrectionInitialization

/-- The mixed velocity of the uncut diagonal sums of potentials `A` and direct fields `D` with
cutoff sequence `a`. -/
def rawVelocity (A D : ℕ → VelocityField) (a : ℕ → ℝ) : VelocityField :=
  MixedPeriodicAssembly.velocity
    (SolenoidalDiagonal.potentialSum a (PhysicalWaveSum.physicalQ SelectedPrimary.h) A)
    (SolenoidalDiagonal.potentialSum a (PhysicalWaveSum.physicalQ SelectedPrimary.h) D)

/-- On either component of the complement of the correction annulus, the
whole diagonal velocity agrees with the same slow base once the
zeroth cutoff is on its plateau. -/
theorem rawVelocity_eq_base {B Nr : ℕ} {A D : ℕ → VelocityField}
    {P : ℕ → PressureField} (H : SelectedExteriorPrefix.ExteriorStages B Nr A D P)
    {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) {w : SpaceTime}
    (hw : w ∈ SelectedExteriorPrefix.exteriorDomain Nr)
    (hsmall : |a 0 * PhysicalWaveSum.physicalQ SelectedPrimary.h w| < 1 / 2) :
    rawVelocity A D a w =
      AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
        SelectedPrimary.upper B w := by
  have ht := hw.1.1
  have hq := (PhysicalWaveSum.physicalQ_smoothAt
    SelectedPrimary.outgoing.data.h_pos SelectedPrimary.outgoing.data.h_lt_half ht).continuousAt
  have hpos := PhysicalWaveSum.physicalQ_pos
    SelectedPrimary.outgoing.data.h_pos SelectedPrimary.outgoing.data.h_lt_half ht
  have hzero : ∀ j : ℕ, j ≠ 0 → A j =ᶠ[𝓝 w] fun _ ↦ 0 := by
    intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    exact SelectedExteriorPrefix.eqOn_exterior_germ (H.potential_succ k) hw
  have hcurl := AxisPreservation.velocitySum_eq_first ha hq hpos hzero hsmall
  have hbase := SpatialCurl.spatialCurl_eq_of_eventuallyEq
    (SelectedExteriorPrefix.eqOn_exterior_germ H.potential_zero hw)
  have hD : SolenoidalDiagonal.potentialSum a (PhysicalWaveSum.physicalQ SelectedPrimary.h) D w =
      0 := by
    have hz (j : ℕ) : D j w = 0 := H.direct_zero j hw
    simp only [SolenoidalDiagonal.potentialSum, SolenoidalDiagonal.cutStage, hz,
      smul_zero, tsum_zero]
  change SolenoidalDiagonal.velocitySum a (PhysicalWaveSum.physicalQ SelectedPrimary.h) A w +
    SolenoidalDiagonal.potentialSum a (PhysicalWaveSum.physicalQ SelectedPrimary.h) D w = _
  rw [hD, add_zero, hcurl, hbase]
  exact TailGaugePotential.entranceAlignedPotential_sameCurl SelectedPrimary.certificate
    SelectedPrimary.modulation SelectedPrimary.upper B ht

/-- After time `3/4` and on the spatial plateau, the localized candidate velocity equals the uncut
mixed velocity. -/
private theorem localized_eq_raw {A D : VelocityField} {t : ℝ} (ht : 3 / 4 ≤ t)
    {x : ℝ^3} (hx : x ∈ SpatialLocalization.plateau) :
    R3CompactCandidate.velocity A D (t, x) = MixedPeriodicAssembly.velocity A D (t, x) := by
  rw [R3CompactCandidate.velocity, TimeLocalization.activatedVelocity_eq_late _ ht]
  have hA := SpatialCurl.spatialCurl_eq_of_eventuallyEq
    (SpatialLocalization.cutPotential_eventuallyEq A (z := (t, x)) hx)
  have hD := (SpatialLocalization.cutPotential_eventuallyEq D (z := (t, x)) hx).self_of_nhds
  change SpatialCurl.spatialCurl (SpatialLocalization.cutPotential A) (t, x) +
    SpatialLocalization.cutPotential D (t, x) = SpatialCurl.spatialCurl A (t, x) + D (t, x)
  rw [hA, hD]

/-- The radius of the growth ray, half the left edge of the active annulus. -/
def innerRadius : ℝ := NominalConeAssembly.activeLeft SelectedPrimary.nominal / 2

/-- The growth radius is positive. -/
theorem innerRadius_pos : 0 < innerRadius :=
  half_pos (NominalConeAssembly.activeLeft_pos SelectedPrimary.nominal)

/-- The growth radius lies inside the left edge of the active annulus. -/
theorem innerRadius_lt_left : innerRadius <
    NominalConeAssembly.activeLeft SelectedPrimary.nominal :=
  half_lt_self (NominalConeAssembly.activeLeft_pos SelectedPrimary.nominal)

/-- One positive time interval satisfies every cutoff and correction-support
condition needed along the fixed inner ray. -/
private theorem exists_ray_interval (a : ℕ → ℝ) (Nr : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ τ : ℝ, 0 < τ → τ < δ →
      (1 - τ, BaseAngularGrowth.ray innerRadius τ) ∈ SelectedExteriorPrefix.exteriorDomain Nr ∧
      |a 0 * PhysicalWaveSum.physicalQ SelectedPrimary.h
        (1 - τ, BaseAngularGrowth.ray innerRadius τ)| < 1 / 2 ∧
      3 / 4 ≤ 1 - τ ∧ BaseAngularGrowth.ray innerRadius τ ∈ SpatialLocalization.plateau := by
  let δ : ℝ := min (1 / 8) (min (ChartScales.Q Nr)
    (min ((1 / 2) / (|a 0| + 1)) ((1 / 32) / (2 * innerRadius + 1))))
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact lt_min (by norm_num) (lt_min (ChartScales.Q_pos Nr)
      (lt_min (div_pos (by norm_num) (by positivity))
        (div_pos (by norm_num) (by linarith [innerRadius_pos]))))
  have hδt : δ ≤ 1 / 8 := min_le_left _ _
  have hδq : δ ≤ ChartScales.Q Nr := (min_le_right _ _).trans (min_le_left _ _)
  have hδa : δ ≤ (1 / 2) / (|a 0| + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδx : δ ≤ (1 / 32) / (2 * innerRadius + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ, hδ, hδt.trans (by norm_num), ?_⟩
  intro τ hτ hτδ
  have hq : PhysicalWaveSum.physicalQ SelectedPrimary.h
      (1 - τ, BaseAngularGrowth.ray innerRadius τ) = τ :=
    BaseAngularGrowth.physicalQ_ray SelectedPrimary.outgoing.data.h_pos
      SelectedPrimary.outgoing.data.h_lt_half hτ
  have hchart := BaseAngularGrowth.cartesianChart_ray SelectedPrimary.outgoing.data.h_pos
    SelectedPrimary.outgoing.data.h_lt_half innerRadius_pos.le hτ
  have haτ : τ * (|a 0| + 1) < 1 / 2 :=
    (lt_div_iff₀ (by positivity)).mp (hτδ.trans_le hδa)
  have hxτ : τ * (2 * innerRadius + 1) < 1 / 32 :=
    (lt_div_iff₀ (by linarith [innerRadius_pos])).mp (hτδ.trans_le hδx)
  refine ⟨?_, ?_, by linarith, ?_⟩
  · apply SelectedExteriorPrefix.mem_exteriorDomain.mpr
    refine ⟨by change 1 - τ < 1; linarith, ?_, ?_⟩
    · rw [hq]
      exact hτδ.trans_le hδq
    · intro hactive
      change (SlowBorelBase.cartesianChart SelectedPrimary.h
        (1 - τ, BaseAngularGrowth.ray innerRadius τ)).2.1 ∈
          Icc (NominalConeAssembly.activeLeft SelectedPrimary.nominal)
            (NominalConeAssembly.activeRight SelectedPrimary.nominal) at hactive
      rw [hchart] at hactive
      exact (not_le_of_gt innerRadius_lt_left) hactive.1
  · rw [hq, abs_mul, abs_of_pos hτ]
    nlinarith
  · change SpatialLocalization.radialSquare (BaseAngularGrowth.ray innerRadius τ) < 1 / 32 ∧
      |BaseAngularGrowth.ray innerRadius τ 2| < 1 / 8
    constructor
    · simp only [SpatialLocalization.radialSquare, BaseAngularGrowth.ray_apply_zero,
        BaseAngularGrowth.ray_apply_one, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, add_zero]
      rw [Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) innerRadius_pos.le) hτ.le)]
      nlinarith
    · simp only [BaseAngularGrowth.ray_apply_two, abs_zero]
      norm_num

/-- The diagonal potential sum of the selected potential stages for the schedule `a`. -/
def selectedPotential (a : ℕ → ℕ) : VelocityField :=
  SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
    (PhysicalWaveSum.physicalQ SelectedPrimary.h) SelectedCandidateAssembly.selectedPotentialStages

/-- The diagonal sum of the selected direct angular stages for the schedule `a`. -/
def selectedDirect (a : ℕ → ℕ) : VelocityField :=
  SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
    (PhysicalWaveSum.physicalQ SelectedPrimary.h) SelectedCandidateAssembly.selectedDirectStages

/-- The localized whole-space velocity of the selected stages for the schedule `a`. -/
def selectedVelocity (a : ℕ → ℕ) : VelocityField :=
  R3CompactCandidate.velocity (selectedPotential a) (selectedDirect a)

/-- The growth radius lies inside the box radius of the slow base. -/
private theorem innerRadius_le_boxRadius : innerRadius ≤
    AnnularSlowBase.boxRadius SelectedPrimary.nominal SelectedPrimary.upper := by
  have hord : NominalConeAssembly.activeLeft SelectedPrimary.nominal <
      NominalConeAssembly.activeRight SelectedPrimary.nominal :=
    (Real.log_lt_log_iff (NominalConeAssembly.activeLeft_pos SelectedPrimary.nominal)
      (LeadingStressWeights.activeRight_pos SelectedPrimary.nominal)).mp
      (LeadingStressWeights.edges_ordered SelectedPrimary.nominal)
  exact innerRadius_lt_left.le.trans (hord.le.trans (le_max_right _ _))

/-- The error form of `uθ = τ⁻ᴬ (e₀ + O(τ^(2h)))` at one fixed radius
in the inner core. The exponent, radius and coefficient are
the ones belonging to the selected profile. -/
def AngularGrowth (u : VelocityField) : Prop :=
  ∃ e₀ C δ : ℝ, 0 < e₀ ∧ 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧
    ∀ τ : ℝ, 0 < τ → τ < δ →
      |τ ^ CoordinateAlgebra.A SelectedPrimary.h *
        u (1 - τ, BaseAngularGrowth.ray innerRadius τ) 1 - e₀| ≤
          C * τ ^ (2 * SelectedPrimary.h)

/-- The selected local velocity before the spatial and initial-time cutoffs. -/
def selectedRawVelocity (a : ℕ → ℕ) : VelocityField :=
  MixedPeriodicAssembly.velocity (selectedPotential a) (selectedDirect a)

/-- A velocity that equals the slow base on the growth ray for small `τ` has the angular growth
of the base. -/
private theorem angularGrowth_of_eq_base {u : VelocityField} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (heq : ∀ τ : ℝ, 0 < τ → τ < δ →
      u (1 - τ, BaseAngularGrowth.ray innerRadius τ) =
        AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
          SelectedPrimary.upper SelectedCandidateConstruction.selectedBudget
          (1 - τ, BaseAngularGrowth.ray innerRadius τ)) :
    AngularGrowth u := by
  obtain ⟨C, hC, hb⟩ := BaseAngularGrowth.normalized_velocity_ray_bound
    SelectedPrimary.certificate SelectedPrimary.modulation SelectedPrimary.upper
    SelectedCandidateConstruction.selectedBudget innerRadius_pos innerRadius_le_boxRadius
  refine ⟨BaseAngularGrowth.leadingAmplitude SelectedPrimary.modulation innerRadius, C, δ,
    BaseAngularGrowth.leadingAmplitude_pos SelectedPrimary.modulation innerRadius_pos,
    hC, hδ, hδ1, fun τ hτ hτδ ↦ ?_⟩
  rw [heq τ hτ hτδ]
  exact hb τ hτ (hτδ.le.trans hδ1)

/-- The quantitative angular estimate already holds for the local fields. -/
theorem selectedRawVelocity_angularGrowth {a : ℕ → ℕ}
    (ha : Tendsto (fun j ↦ (a j : ℝ)) atTop atTop) :
    AngularGrowth (selectedRawVelocity a) := by
  obtain ⟨δ, hδ, hδ1, hconditions⟩ := exists_ray_interval (fun j ↦ (a j : ℝ))
    (SelectedCandidateConstruction.residualBand SelectedCandidateConstruction.selectedBudget
      SelectedCandidateConstruction.selectedThreshold)
  refine angularGrowth_of_eq_base hδ hδ1 fun τ hτ hτδ ↦ ?_
  obtain ⟨hw, hsmall, _, _⟩ := hconditions τ hτ hτδ
  exact rawVelocity_eq_base
    (SelectedCandidateAssembly.exteriorStages SelectedCandidateConstruction.selectedBudget
      SelectedCandidateConstruction.selectedThreshold
          SelectedCandidateConstruction.selectedThreshold_geometry)
    ha hw hsmall

/-- The selected velocity has the angular growth of Theorem 3.1(iv): on the growth ray it equals
the uncut mixed velocity, hence the slow base. -/
theorem selectedVelocity_angularGrowth {a : ℕ → ℕ}
    (ha : Tendsto (fun j ↦ (a j : ℝ)) atTop atTop) : AngularGrowth (selectedVelocity a) := by
  obtain ⟨δ, hδ, hδ1, hconditions⟩ := exists_ray_interval (fun j ↦ (a j : ℝ))
    (SelectedCandidateConstruction.residualBand SelectedCandidateConstruction.selectedBudget
      SelectedCandidateConstruction.selectedThreshold)
  refine angularGrowth_of_eq_base hδ hδ1 fun τ hτ hτδ ↦ ?_
  obtain ⟨hw, hsmall, ht, hx⟩ := hconditions τ hτ hτδ
  rw [selectedVelocity, localized_eq_raw ht hx]
  exact rawVelocity_eq_base
    (SelectedCandidateAssembly.exteriorStages SelectedCandidateConstruction.selectedBudget
      SelectedCandidateConstruction.selectedThreshold
          SelectedCandidateConstruction.selectedThreshold_geometry)
    ha hw hsmall

/-- The selected similarity exponent satisfies `0 < h < 1/100`, as in Theorem 3.1. -/
theorem selected_exponent_small : 0 < SelectedPrimary.h ∧ SelectedPrimary.h < 1 / 100 := by
  refine ⟨SelectedPrimary.outgoing.data.h_pos, ?_⟩
  have hsmall := SelectedPrimary.nominal.axis.small.h_le
  linarith

/-- A single unconditional selected whole-space candidate has every
Theorem 1.1 property and the local theorem's quantitative angular growth.
Both velocity and pressure also retain their initial rest interval. -/
theorem selected_candidate_one_with_angular_growth :
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField, ∃ K : Set ℝ^3,
      NavierStokesR3.ProblemStatement.CandidateProperties 1 u p f K ∧
      AngularGrowth u ∧
      (∀ t : ℝ, |t| ≤ 3 / 8 → ∀ x : ℝ^3, u (t, x) = 0 ∧ p (t, x) = 0) := by
  obtain ⟨a, hs, ea, eb, ep, forcing, hc, hf, _⟩ := SelectedCandidateAssembly.selected_witness
  have ha : Tendsto (fun j ↦ (a j : ℝ)) atTop atTop := hs.2.2.2.2.1
  refine ⟨_, _, _, _, NavierStokesR3.SelectedCandidate.of_localized_fields hc hf,
    selectedVelocity_angularGrowth ha, ?_⟩
  intro t ht x
  exact ⟨TimeLocalization.activatedVelocity_zero_early _ ht x,
    TimeLocalization.activatedPressure_zero_early _ ht x⟩

end NavierStokes.LocalAngularGrowth
