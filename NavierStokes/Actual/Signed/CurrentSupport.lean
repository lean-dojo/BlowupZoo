/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual
import NavierStokes.Actual.Current.SignedCurl

/-!
# Omitted labels in the current signed fields

The current potential and pressure are built from the same signed copy sum as the correction cycle.
They vanish for every label outside the active-label set of the band, at every point of the geometry
domain. The statements hold for an arbitrary current state and need no smoothness or residual
bounds. They are used to write the canonical sum over all labels as the finite sum over active
labels.
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.SelectedInitialization (Index)

noncomputable section

namespace NavierStokes.SelectedSignedCurrentSupport

open Set Function Filter CorrectionState CorrectionStep HarmonicCalculus
open CorrectionInitialization CorrectionInitialization.SelectedPrimary
open scoped Topology ContDiff BigOperators

variable {B N0 : ℕ}

/-- The pulled-back potential and pressure mode vanish for an inactive label. -/
theorem cylindrical_zero (l : Index B N0) (u : State Point) (n : ℕ)
    {z : ProblemStatement.SpaceTime}
    (hz : z ∈ SelectedSignedPotentialCoherence.physicalDomain n)
    (hn : l ∉ activeLabels standardRegion B N0 n) :
    SelectedSignedPotentialCoherence.cylindricalPotential l u n z = 0 ∧
      SelectedSignedPotentialCoherence.cylindricalPressureMode l u n z = 0 := by
  obtain ⟨ha, hp⟩ : (SelectedSignedCoherence.copies l u).common.amplitude n
      (SelectedSignedPotentialCoherence.nativePoint n z) = 0 ∧
      (SelectedSignedCoherence.copies l u).common.pressure n
        (SelectedSignedPotentialCoherence.nativePoint n z) = 0 :=
    SelectedCycleAssembly.refined_signed_common_zero l
      SelectedInitialization.geometry.strip (SelectedSignedCoherence.request B u) n hz.2
      fun hc ↦ hn (SelectedCyclePreservation.core_active l n hz.2 hc)
  constructor
  · funext i
    simp only [SelectedSignedPotentialCoherence.cylindricalPotential,
      SelectedSignedPotentialCoherence.rescaledPotential,
      SelectedSignedPotentialCoherence.potential_eq_mode,
      SelectedSignedPotentialCoherence.potentialCoefficient, vectorMode, mode, ha,
      CurlClassBounds.normalCoefficient, CurlClassBounds.normalCross, map_zero, smul_zero,
      Pi.smul_apply, Pi.zero_apply, zero_mul]
  · simp only [SelectedSignedPotentialCoherence.cylindricalPressureMode,
      SelectedSignedPotentialCoherence.rescaledPressureMode,
      SelectedSignedPotentialCoherence.pressureMode,
      mode, hp, zero_mul, smul_zero]

/-- Points in the band-`n` source region lie in the band-`n` physical domain. -/
theorem physicalDomain_of_source (n : ℕ) {z : ProblemStatement.SpaceTime}
    (hz : z ∈ SelectedPhysicalPrefixFields.source n) :
    z ∈ SelectedSignedPotentialCoherence.physicalDomain n :=
  ⟨hz.1, (CurrentSignedCurl.nativePoint_mem n hz).1.1⟩

end NavierStokes.SelectedSignedCurrentSupport
