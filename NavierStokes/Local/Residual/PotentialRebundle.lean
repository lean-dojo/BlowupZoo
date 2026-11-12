/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Local.Angular.Growth
import NavierStokes.Local.Heat.Exterior
import NavierStokes.Local.Angular.Scalar

/-!
# The local paper's potential representation

The selected construction stores the base swirl in an axial potential, and
Theorem 3.1 has `u = curl A + B e_θ` with `A = 0` and `B = K` in the heat
exterior (3.5). The axial part of the base potential moves
into the direct angular field: `potential` subtracts it and `direct` adds
its curl, so the velocity is unchanged. The direct field is then one
axisymmetric scalar times `e_θ`, and both new fields keep their smoothness
and one-sided extensions. In the exterior the new potential vanishes, as
in Step 4 of Proposition 9.9 (Section 9.5).

## Main definitions

* `potential`, `direct`, `pressure`, `velocity`: the rebundled fields.
* `angularScalar`: the cylindrical scalar magnitude of `direct`.

## Main results

* `velocity_eq_original`: the rebundled velocity equals the original one.
* `direct_eq_angularField`: before time `1`, `direct` is the angular field of
  `angularScalar`.
* `exterior`: the heat-exterior representation (3.5).
* `awayExtensions`: the one-sided extensions.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Theorem 3.1: the decomposition (3.3) and the exterior formula (3.5); the proof of Proposition 9.9,
  Step 4.
-/

noncomputable section

namespace NavierStokes.LocalPotentialRebundle

open Set Filter ProblemStatement CorrectionInitialization
open scoped Topology ContDiff

/-- The final gauged potential of the selected slow base. -/
abbrev basePotential : VelocityField :=
  TailGaugePotential.entranceAlignedPotential SelectedPrimary.certificate SelectedPrimary.modulation
    SelectedPrimary.upper SelectedCandidateConstruction.selectedBudget

/-- The axial part of the base potential, moved into the direct field. -/
def removedPotential : VelocityField := LocalHeatExterior.axialPart basePotential

/-- The potential `A` of Theorem 3.1: the selected potential sum minus the axial base part. -/
def potential (a : ℕ → ℕ) : VelocityField :=
  fun w ↦ LocalAngularGrowth.selectedPotential a w - removedPotential w

/-- The direct field `B e_θ` of Theorem 3.1: the selected direct sum plus the curl of the axial base
part. -/
def direct (a : ℕ → ℕ) : VelocityField :=
  fun w ↦ LocalAngularGrowth.selectedDirect a w + SpatialCurl.spatialCurl removedPotential w

/-- The pressure of Theorem 3.1: the diagonal sum of the selected pressure stages. -/
def pressure (a : ℕ → ℕ) : PressureField :=
  SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
    (PhysicalWaveSum.physicalQ SelectedPrimary.h) SelectedCandidateAssembly.selectedPressureStages

/-- The velocity `curl A + B e_θ` of the rebundled fields. -/
def velocity (a : ℕ → ℕ) : VelocityField :=
  MixedPeriodicAssembly.velocity (potential a) (direct a)

/-- The tangential magnitude is a scalar in cylindrical `(t,r,z)` coordinates. -/
def angularScalar (a : ℕ → ℕ) : DirectAngularDiagonal.Coefficient :=
  fun p ↦ LocalAngularScalar.selectedScalar a p +
    LocalAngularScalar.magnitudeOfProfile
      (LocalHeatExterior.axialCurlCoefficient SelectedPrimary.certificate
        SelectedPrimary.modulation SelectedPrimary.upper
            SelectedCandidateConstruction.selectedBudget) p

/-- Before time `1` the direct field is the angular field of `angularScalar`. -/
theorem direct_eq_angularField {a : ℕ → ℕ}
    (ha : Tendsto (fun j ↦ (a j : ℝ)) atTop atTop) {w : SpaceTime}
    (hw : w ∈ PhysicalWaveSum.preterminal) :
    direct a w = DirectAngularDiagonal.angularField (angularScalar a) w := by
  change direct a w = DirectAngularDiagonal.angularField
    (fun p ↦ LocalAngularScalar.selectedScalar a p +
      LocalAngularScalar.magnitudeOfProfile
        (LocalHeatExterior.axialCurlCoefficient SelectedPrimary.certificate
          SelectedPrimary.modulation SelectedPrimary.upper
              SelectedCandidateConstruction.selectedBudget) p) w
  rw [LocalAngularScalar.angularField_add]
  dsimp only
  change LocalAngularGrowth.selectedDirect a w + SpatialCurl.spatialCurl removedPotential w = _
  rw [LocalAngularScalar.selectedDirect_eq_angularField ha hw,
    LocalAngularScalar.angularField_magnitudeOfProfile]
  exact congrArg (fun v : ℝ^3 ↦
    DirectAngularDiagonal.angularField (LocalAngularScalar.selectedScalar a) w + v)
    (LocalHeatExterior.axialPart_finalPotential_curl_angular SelectedPrimary.certificate
      SelectedPrimary.modulation SelectedPrimary.upper
          SelectedCandidateConstruction.selectedBudget hw)

/-- The axial base part is smooth before time `1`. -/
private theorem removedPotential_smooth :
    ContDiffOn ℝ ∞ removedPotential PhysicalWaveSum.preterminal :=
  LocalHeatExterior.axialPart_smooth
    ((TailGaugePotential.entranceAlignedPotential_smooth SelectedPrimary.certificate
        SelectedPrimary.modulation
      SelectedPrimary.upper SelectedCandidateConstruction.selectedBudget).mono
        (fun _ hw ↦ ⟨hw, mem_univ _⟩))

/-- The rebundled potential is smooth before time `1`. -/
theorem potential_smooth {a : ℕ → ℕ}
    (hs : ∀ c, ContDiffOn ℝ ∞
      (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
        (PhysicalWaveSum.physicalQ SelectedPrimary.h)
        (MixedDiagonalSchedule.family SelectedCandidateAssembly.selectedPotentialStages
          SelectedCandidateAssembly.selectedDirectStages
              SelectedCandidateAssembly.selectedPressureStages c))
      PhysicalWaveSum.preterminal) :
    ContDiffOn ℝ ∞ (potential a) PhysicalWaveSum.preterminal :=
  (hs MixedDiagonalSchedule.Component.potential).sub removedPotential_smooth

/-- The rebundled direct field is smooth before time `1`. -/
theorem direct_smooth {a : ℕ → ℕ}
    (hs : ∀ c, ContDiffOn ℝ ∞
      (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
        (PhysicalWaveSum.physicalQ SelectedPrimary.h)
        (MixedDiagonalSchedule.family SelectedCandidateAssembly.selectedPotentialStages
          SelectedCandidateAssembly.selectedDirectStages
              SelectedCandidateAssembly.selectedPressureStages c))
      PhysicalWaveSum.preterminal) :
    ContDiffOn ℝ ∞ (direct a) PhysicalWaveSum.preterminal := by
  intro w hw
  exact (((hs MixedDiagonalSchedule.Component.direct).contDiffAt
    (PhysicalWaveSum.preterminal_open.mem_nhds hw)).add
    (SpatialCurl.contDiffAt_spatialCurl
      (removedPotential_smooth.contDiffAt (PhysicalWaveSum.preterminal_open.mem_nhds hw))
      (by simp))).contDiffWithinAt

/-- Before time `1` the rebundling leaves the velocity unchanged. -/
theorem velocity_eq_original {a : ℕ → ℕ}
    (hs : ∀ c, ContDiffOn ℝ ∞
      (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
        (PhysicalWaveSum.physicalQ SelectedPrimary.h)
        (MixedDiagonalSchedule.family SelectedCandidateAssembly.selectedPotentialStages
          SelectedCandidateAssembly.selectedDirectStages
              SelectedCandidateAssembly.selectedPressureStages c))
      PhysicalWaveSum.preterminal) {w : SpaceTime}
    (hw : w ∈ PhysicalWaveSum.preterminal) :
    velocity a w = MixedPeriodicAssembly.velocity
      (LocalAngularGrowth.selectedPotential a) (LocalAngularGrowth.selectedDirect a) w := by
  change SpatialCurl.spatialCurl
    (fun z ↦ LocalAngularGrowth.selectedPotential a z - removedPotential z) w + direct a w = _
  rw [BaseResidual.spatialCurl_sub (F := LocalAngularGrowth.selectedPotential a)
    (((hs MixedDiagonalSchedule.Component.potential).contDiffAt
      (PhysicalWaveSum.preterminal_open.mem_nhds hw)).differentiableAt (by simp))
    ((removedPotential_smooth.contDiffAt
      (PhysicalWaveSum.preterminal_open.mem_nhds hw)).differentiableAt (by simp))]
  simp only [direct, MixedPeriodicAssembly.velocity]
  abel

/-- If only the zeroth stage is nonzero at `w` and the zeroth cutoff is on its plateau, the diagonal
sum at `w` is the zeroth stage. -/
private theorem sum_eq_first {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : ℕ → SpaceTime → V} {f : SpaceTime → V} {a : ℕ → ℝ}
    {q : SpaceTime → ℝ} {w : SpaceTime}
    (h0 : A 0 w = f w) (hz : ∀ k, A (k + 1) w = 0)
    (hsmall : |a 0 * q w| < 1 / 2) :
    SolenoidalDiagonal.potentialSum a q A w = f w := by
  rw [SolenoidalDiagonal.potentialSum, tsum_eq_single 0]
  · simp only [SolenoidalDiagonal.cutStage,
      (SmoothCutoffs.scaledCutoff_eventually_one hsmall).self_of_nhds, one_smul, h0]
  · intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp only [SolenoidalDiagonal.cutStage, hz k, smul_zero]

/-- In the stage exterior, with the zeroth cutoff on its plateau, the selected potential sum is the
base potential. -/
private theorem selectedPotential_eq_base {a : ℕ → ℕ} {w : SpaceTime}
    (hw : w ∈ SelectedExteriorPrefix.exteriorDomain
      (SelectedCandidateConstruction.residualBand SelectedCandidateConstruction.selectedBudget
        SelectedCandidateConstruction.selectedThreshold))
    (hsmall : |(a 0 : ℝ) * PhysicalWaveSum.physicalQ SelectedPrimary.h w| < 1 / 2) :
    LocalAngularGrowth.selectedPotential a w = basePotential w := by
  have H := SelectedCandidateAssembly.exteriorStages SelectedCandidateConstruction.selectedBudget
    SelectedCandidateConstruction.selectedThreshold
        SelectedCandidateConstruction.selectedThreshold_geometry
  exact sum_eq_first (H.potential_zero hw) (fun k ↦ H.potential_succ k hw) hsmall

/-- In the stage exterior the selected direct sum vanishes. -/
private theorem selectedDirect_eq_zero {a : ℕ → ℕ} {w : SpaceTime}
    (hw : w ∈ SelectedExteriorPrefix.exteriorDomain
      (SelectedCandidateConstruction.residualBand SelectedCandidateConstruction.selectedBudget
        SelectedCandidateConstruction.selectedThreshold)) :
    LocalAngularGrowth.selectedDirect a w = 0 := by
  have H := SelectedCandidateAssembly.exteriorStages SelectedCandidateConstruction.selectedBudget
    SelectedCandidateConstruction.selectedThreshold
        SelectedCandidateConstruction.selectedThreshold_geometry
  have hz (j : ℕ) : SelectedCandidateAssembly.selectedDirectStages j w = 0 := H.direct_zero j hw
  simp only [LocalAngularGrowth.selectedDirect, SolenoidalDiagonal.potentialSum,
    SolenoidalDiagonal.cutStage, hz, smul_zero, tsum_zero]

/-- In the stage exterior, with the zeroth cutoff on its plateau, the pressure is the base pressure.
-/
theorem pressure_eq_base {a : ℕ → ℕ} {w : SpaceTime}
    (hw : w ∈ SelectedExteriorPrefix.exteriorDomain
      (SelectedCandidateConstruction.residualBand SelectedCandidateConstruction.selectedBudget
        SelectedCandidateConstruction.selectedThreshold))
    (hsmall : |(a 0 : ℝ) * PhysicalWaveSum.physicalQ SelectedPrimary.h w| < 1 / 2) :
    pressure a w = AnnularSlowBase.pressure SelectedPrimary.certificate SelectedPrimary.modulation
      SelectedPrimary.upper SelectedCandidateConstruction.selectedBudget w := by
  have H := SelectedCandidateAssembly.exteriorStages SelectedCandidateConstruction.selectedBudget
    SelectedCandidateConstruction.selectedThreshold
        SelectedCandidateConstruction.selectedThreshold_geometry
  exact sum_eq_first (H.pressure_zero hw) (fun k ↦ H.pressure_succ k hw) hsmall

/-- All three fields have the heat-exterior representation from
the local theorem, after transferring the axial potential to direct swirl. -/
theorem exterior {a : ℕ → ℕ} {w : SpaceTime}
    (hw : w ∈ SelectedExteriorPrefix.exteriorDomain
      (SelectedCandidateConstruction.residualBand SelectedCandidateConstruction.selectedBudget
        SelectedCandidateConstruction.selectedThreshold))
    (he : w ∈ BaseExterior.cartesianExterior SelectedPrimary.h
      (BaseExterior.nominalExteriorRadius SelectedPrimary.nominal))
    (hsmall : |(a 0 : ℝ) * PhysicalWaveSum.physicalQ SelectedPrimary.h w| < 1 / 2) :
    potential a w = 0 ∧
      direct a w = BaseExterior.heatVelocity
        (BaseExterior.nominalHeatNormalization SelectedPrimary.nominal) SelectedPrimary.h w ∧
      pressure a w = BaseExterior.heatPressureField
        (BaseExterior.nominalHeatNormalization SelectedPrimary.nominal) SelectedPrimary.h w := by
  refine ⟨?_, ?_, ?_⟩
  · rw [potential, selectedPotential_eq_base hw hsmall]
    exact sub_eq_zero.mpr (LocalHeatExterior.finalPotential_eq_axialPart
      SelectedPrimary.certificate SelectedPrimary.modulation SelectedPrimary.upper
      SelectedCandidateConstruction.selectedBudget he)
  · rw [direct, selectedDirect_eq_zero hw, zero_add]
    exact (LocalHeatExterior.axialPart_finalPotential_curl SelectedPrimary.certificate
      SelectedPrimary.modulation SelectedPrimary.upper
          SelectedCandidateConstruction.selectedBudget he).trans
      ((AnnularSlowBase.exterior_fields_eq_heat SelectedPrimary.certificate
        SelectedPrimary.modulation SelectedPrimary.upper
            SelectedCandidateConstruction.selectedBudget).1 he)
  · exact (pressure_eq_base hw hsmall).trans
      ((AnnularSlowBase.exterior_fields_eq_heat SelectedPrimary.certificate
        SelectedPrimary.modulation SelectedPrimary.upper
            SelectedCandidateConstruction.selectedBudget).2 he)

/-- One-sided extensions of two fields give one of their difference. -/
private theorem extension_sub {A J : VelocityField} {x : ℝ^3}
    (eA : JointResidualLimits.OneSidedExtension A x)
    (eJ : JointResidualLimits.OneSidedExtension J x) :
    Nonempty (JointResidualLimits.OneSidedExtension (fun w ↦ A w - J w) x) := by
  refine ⟨{ value := fun w ↦ eA.value w - eJ.value w
            domain := eA.domain ∩ eJ.domain
            isOpen := eA.isOpen.inter eJ.isOpen
            mem := ⟨eA.mem, eJ.mem⟩
            smooth := (eA.smooth.mono inter_subset_left).sub (eJ.smooth.mono inter_subset_right)
            agrees := ?_ }⟩
  intro w hw
  dsimp only
  rw [eA.agrees ⟨hw.1.1, hw.2⟩, eJ.agrees ⟨hw.1.2, hw.2⟩]

/-- The axial base part has one-sided extensions away from the singular point. -/
private theorem removedPotential_awayExtensions :
    JointResidualLimits.AwayExtensions removedPotential :=
  LocalHeatExterior.axialPart_awayExtensions
    (TailGaugePotential.entranceAlignedPotential_awayExtensions SelectedPrimary.certificate
      SelectedPrimary.modulation SelectedPrimary.upper SelectedCandidateConstruction.selectedBudget)

/-- The rebundled potential and direct field keep one-sided extensions away from the singular point.
-/
theorem awayExtensions {a : ℕ → ℕ}
    (eA : JointResidualLimits.AwayExtensions (LocalAngularGrowth.selectedPotential a))
    (eD : JointResidualLimits.AwayExtensions (LocalAngularGrowth.selectedDirect a)) :
    JointResidualLimits.AwayExtensions (potential a) ∧
      JointResidualLimits.AwayExtensions (direct a) := by
  constructor
  · intro x hx
    exact extension_sub (Classical.choice (eA x hx))
      (Classical.choice (removedPotential_awayExtensions x hx))
  · intro x hx
    exact OffplaneJetExtensions.extension_add (eD x hx)
      ⟨AnnularEndpoint.curlExtension (Classical.choice (removedPotential_awayExtensions x hx))⟩

end NavierStokes.LocalPotentialRebundle
