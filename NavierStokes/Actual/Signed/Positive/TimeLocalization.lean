/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Signed.Physical.Binding
import NavierStokes.Actual.Waves.RegularityData
import NavierStokes.Actual.Stage.InitialData

/-!
# Localization of the signed inputs at positive native time

The signed waves of §7.3 in the paper are built from the same fixed
primary as the leading waves, so their inputs inherit its localization. The
fixed primary's dyadic mask and target localize its native point in the band
and the moving strip. Positive native time is an explicit premise, and no
support assertion is made for the totalized formulas outside that domain.
-/

open NavierStokes.SelectedSignedPhysicalBinding (Label)
open NavierStokes.CartesianCopySource (Native)

noncomputable section

namespace NavierStokes.PositiveTimeSignedLocalization

open Set Function
open CorrectionInitialization
open CorrectionInitialization.SelectedPrimary hiding Label

variable {B N0 : ℕ}

/-- The profile radius of a native point is its radius over the square root of the
band coordinate. -/
private theorem profileRadius_eq (y : Native) :
    PrimaryTargetBounds.profileRadius h (SelectedSignedPhysicalData.nativeSlow y) =
      y.1 / Real.sqrt (SimilarityCoordinates.coordinateQ (2 * h) y.2.1) := by
  rw [PrimaryTargetBounds.profileRadius, BaseChartJets.normalizedCoordinates_eq]
  rfl

/-- The dyadic mask is supported strictly inside its two endpoints. -/
private theorem mask_q_mem (l : Label B N0) (y : Native)
    (hm : (SelectedSignedPhysicalBinding.primary l).mask
      (SelectedSignedPhysicalBinding.reference l) (SelectedSignedPhysicalData.nativeCylinder y) ≠
        0) :
    SimilarityCoordinates.coordinateQ (2 * h) y.2.1 ∈ Ioo (1 / 2 : ℝ) 2 :=
  spatialMask_q_range l.1 (SelectedSignedPhysicalData.nativeSlow y) hm

/-- Positivity comes from the same chosen prepared carrier, without an
additional nondegeneracy premise on the signed output. -/
private theorem mask_radius_pos (l : Label B N0) (y : Native) (hT : 0 < y.2.1.1)
    (hm : (SelectedSignedPhysicalBinding.primary l).mask
      (SelectedSignedPhysicalBinding.reference l) (SelectedSignedPhysicalData.nativeCylinder y) ≠
        0) :
    0 < y.1 :=
  (choice B N0).prepared.radius_pos l.1 (SelectedSignedPhysicalData.nativeSlow y)
    (spatialMask_carrier l.1 hT hm)

/-- Nonzero target forces the normalized radius into the open
nominal active annulus. The endpoint zeros are used exactly. -/
private theorem normalized_radius_mem (l : Label B N0) (y : Native) (hT : 0 < y.2.1.1)
    (hm : (SelectedSignedPhysicalBinding.primary l).mask
      (SelectedSignedPhysicalBinding.reference l) (SelectedSignedPhysicalData.nativeCylinder y) ≠ 0)
    (ht : (SelectedSignedPhysicalBinding.primary l).target
      (SelectedSignedPhysicalBinding.reference l) (SelectedSignedPhysicalData.nativeCylinder y) ≠
        0) :
    y.1 / Real.sqrt (SimilarityCoordinates.coordinateQ (2 * h) y.2.1) ∈
      Ioo (PrimaryTargetBounds.leftRadius nominal) (PrimaryTargetBounds.rightRadius nominal) := by
  by_contra ho
  have hz := SelectedWaveRegularityData.target_zero_outside
    (p := SelectedSignedPhysicalData.nativeSlow y) hT (mask_radius_pos l y hT hm)
    (by simpa only [profileRadius_eq] using ho)
  apply ht
  change (fun j ↦ PrimaryTargetBounds.leadingTarget modulation
    (SelectedSignedPhysicalData.nativeSlow y) j) = 0
  simp only [hz, WithLp.ofLp_zero, Pi.zero_apply]
  rfl

/-- The inequalities in the positive-time localization interface. -/
theorem normalized_bounds (l : Label B N0) (y : Native) (hT : 0 < y.2.1.1)
    (hm : (SelectedSignedPhysicalBinding.primary l).mask
      (SelectedSignedPhysicalBinding.reference l) (SelectedSignedPhysicalData.nativeCylinder y) ≠ 0)
    (ht : (SelectedSignedPhysicalBinding.primary l).target
      (SelectedSignedPhysicalBinding.reference l) (SelectedSignedPhysicalData.nativeCylinder y) ≠
        0) :
    1 / 2 ≤ SimilarityCoordinates.coordinateQ (2 * h) y.2.1 ∧
      SimilarityCoordinates.coordinateQ (2 * h) y.2.1 ≤ 2 ∧
      PrimaryTargetBounds.leftRadius nominal ≤
        y.1 / Real.sqrt (SimilarityCoordinates.coordinateQ (2 * h) y.2.1) ∧
      y.1 / Real.sqrt (SimilarityCoordinates.coordinateQ (2 * h) y.2.1) ≤
        PrimaryTargetBounds.rightRadius nominal :=
  ⟨(mask_q_mem l y hm).1.le, (mask_q_mem l y hm).2.le,
    (normalized_radius_mem l y hT hm ht).1.le, (normalized_radius_mem l y hT hm ht).2.le⟩

/-- Membership is in the moving strip, with the same fixed primary
annulus and slow region used by the native signed estimates. -/
theorem native_mem_strip (l : Label B N0) (y : Native) (hT : 0 < y.2.1.1)
    (hm : (SelectedSignedPhysicalBinding.primary l).mask
      (SelectedSignedPhysicalBinding.reference l) (SelectedSignedPhysicalData.nativeCylinder y) ≠ 0)
    (ht : (SelectedSignedPhysicalBinding.primary l).target
      (SelectedSignedPhysicalBinding.reference l) (SelectedSignedPhysicalData.nativeCylinder y) ≠
        0) :
    y ∈ SelectedPrimaryBounds.strip.domain := by
  apply (BaseContextAssembly.nativeStrip_mem nominal SelectedPrimaryBounds.region y).mpr
  refine ⟨⟨hT, mask_q_mem l y hm⟩, ?_⟩
  change PrimaryTargetBounds.profileRadius h (SelectedSignedPhysicalData.nativeSlow y) ∈ _
  rw [profileRadius_eq]
  exact normalized_radius_mem l y hT hm ht

/-- The same selected mask pulls back to the physical label mask
at every preterminal Cartesian point. -/
theorem mask_pullback (l : Label B N0) (w : ProblemStatement.SpaceTime)
    (hw : w ∈ PhysicalWaveSum.preterminal) :
    (SelectedSignedPhysicalBinding.primary l).mask (SelectedSignedPhysicalBinding.reference l)
        (SelectedSignedPhysicalData.cylinderZero
          (PhysicalGraphBounds.physicalLift h (SelectedSignedPhysicalBinding.reference l) w)) =
      PhysicalWaveSum.physicalMask (CoordinateAlgebra.D h)
        (SelectedSignedPhysicalBinding.spatialLabel l) (PhysicalWaveSum.physicalParams h w) := by
  have hm := InitialPhysicalData.spatialMask_physical (l.2, l.1) 0 hw
  rw [SelectedSignedPhysicalData.commonLift_zero] at hm
  exact hm

end NavierStokes.PositiveTimeSignedLocalization
