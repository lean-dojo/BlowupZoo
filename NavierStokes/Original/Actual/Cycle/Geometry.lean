/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Actual.Initial.Initialization
import NavierStokes.Original.Iteration.Cycle.Excluded

/-!
# The fixed geometry of every correction cycle

Every cycle uses the strip, gauge, patch radii and operators of the initialization.
`similarityData` packages them, with the edge weights `ε/4` and `1`, the common index
of the finite window and the slow scale, as the data of the excluded-alias similarity
estimates. `compatible` shows that any cycle parameters built from the initialized
geometry satisfy these estimates, whatever particular and signed wave parameters are
plugged in. The operator and base bounds of the common context are restated on the
strip of the certificate.
-/

noncomputable section

namespace NavierStokes.SelectedCycleGeometry

open CorrectionInitialization CorrectionStep WeightedClasses

/-- The similarity data of the cycle: exponent `h`, patch radii, edge weights, the
finite-window common index with its gap, and the slow scale, all taken from the
initialization. -/
noncomputable def similarityData : SelectedCycleExcluded.SimilarityData where
  h := SelectedPrimary.h
  h_pos := SelectedPrimary.outgoing.data.h_pos
  inner := PrimaryTargetBounds.leftRadius SelectedPrimary.nominal
  outer := PrimaryTargetBounds.rightRadius SelectedPrimary.nominal
  inner_pos := PrimaryTargetBounds.leftRadius_pos SelectedPrimary.nominal
  inner_lt_outer := PrimaryTargetBounds.radii_ordered SelectedPrimary.nominal
  leftWeight := AnnularSlowBase.edgeExponent SelectedPrimary.nominal / 4
  rightWeight := 1
  left_pos := div_pos (AnnularSlowBase.edgeExponent_pos SelectedPrimary.nominal) (by norm_num)
  right_pos := zero_lt_one
  baseScale := 1
  baseScale_ne := one_ne_zero
  region := SelectedPrimary.standardRegion
  index := CommonWindow.index SelectedPrimary.h
  gap := CommonWindow.gap SelectedPrimary.h
  index_lower :=
    CommonWindow.native_le_index_add SelectedPrimary.h SelectedPrimary.outgoing.data.h_pos.le
  index_upper := fun n ↦
    (CommonWindow.index_le_native SelectedPrimary.h n).trans (Nat.le_add_right _ _)
  slow := BaseContextAssembly.slowScale
  slow_one := BaseContextAssembly.one_le_slowScale
  slow_scale := fun _ ↦ le_max_right _ _

/-- The similarity gauge is the initialized gauge, which is the common gauge; the
normalization factor is `1`. -/
theorem gauge_eq_geometry : similarityData.gauge = SelectedInitialization.geometry.gauge :=
  SelectedInitialCoherence.commonGauge_eq_similarity.symm

end NavierStokes.SelectedCycleGeometry
