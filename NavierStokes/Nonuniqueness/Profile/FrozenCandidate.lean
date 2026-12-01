/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FrozenParameters
public import NavierStokes.Nonuniqueness.Profile.PublishedData
public import NavierStokes.Nonuniqueness.Profile.ResidualCoordinates
public import NavierStokes.Nonuniqueness.Profile.RefinedData

/-!
# The frozen stationary candidate

Every certificate about the approximate profile `Ū` is stated for `frozenCandidate`, the refined
coefficient candidate with `1200` radial and `150` angular modes at scale `22`, decoded exactly
from its binary64 words. The residual certificate bounds the compactified energy of its
stationary residual by `Frozen.residualEnergyBound`, and
`lintegral_sq_frozenStationaryResidual_le_of_energy` turns that bound into the Euclidean bound
`ε_U²` used by the profile correction. This transport and `memLp_two_frozenStationaryResidual`
use only the generic results for coefficient candidates, `frozenCandidate_scale` and
`Frozen.pow_three_mul_residualEnergyBound`. The published candidate `publishedCandidate` is not
used by the certificates.

Lemmas about `refinedCandidate` transfer to `frozenCandidate` by `rw [frozenCandidate_eq]` or
`simp only [frozenCandidate]`. Passing such a lemma directly, relying on the abbreviation, works for
statements about the candidate as a whole, but every real-valued pointwise equality or inequality,
such as `refinedCandidate.cartesianVelocity x 0 ≤ 1` or a bound on a norm, exceeds the recursion
limit.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness

open MeasureTheory SpectralProfile

/-- The stationary candidate of all certificates: the refined coefficients. -/
abbrev frozenCandidate : CandidateCoefficients 1200 150 := refinedCandidate

/-- The frozen candidate is the refined candidate. -/
theorem frozenCandidate_eq : frozenCandidate = refinedCandidate := rfl

/-- The frozen candidate has the source compactification scale. -/
theorem frozenCandidate_scale : frozenCandidate.scale = 22 := rfl

/-- The stationary residual of the frozen candidate. -/
abbrev frozenStationaryResidual : ℝ^3 → ℝ^3 := frozenCandidate.stationaryResidual

/-- The stationary residual of the frozen candidate is in `L²`. -/
theorem memLp_two_frozenStationaryResidual : MemLp frozenStationaryResidual 2 volume :=
  frozenCandidate.memLp_two_stationaryResidual (by rw [frozenCandidate_scale]; norm_num)

/-- A certified compactified energy bound gives the Euclidean bound `ε_U²` of the residual. -/
theorem lintegral_sq_frozenStationaryResidual_le_of_energy
    (hcert : frozenCandidate.compactifiedResidualEnergy ≤
      ENNReal.ofReal (Frozen.residualEnergyBound : ℝ)) :
    (∫⁻ x, ENNReal.ofReal (‖frozenStationaryResidual x‖ ^ 2)) ≤
      ENNReal.ofReal ((Frozen.epsU : ℝ) ^ 2) := by
  have h := frozenCandidate.lintegral_sq_stationaryResidual_le
    (by rw [frozenCandidate_scale]; norm_num) _ hcert
  rwa [frozenCandidate_scale, Frozen.pow_three_mul_residualEnergyBound] at h

end NavierStokes.Nonuniqueness
