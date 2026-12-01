/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.CoordinateSystems.Spherical.Integration
public import NavierStokes.Nonuniqueness.Profile.StationaryResidual

/-!
# Exact compactified norm of the stationary residual

The weighted residual is reconstructed from the full Cartesian momentum
operator. Its sphere–radius squared norm differs from the physical norm by
the cubic scale factor. This provides the analytic transport for a numerical
certificate; equality with the source's finite operator and reduction to its
angular quadrant are separate obligations.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open MeasureTheory Set Metric PDE.CoordinateSystems.Spherical
open scoped ENNReal

/-- The full physical residual in the source's weighted compactified radial coordinate. -/
def CandidateCoefficients.compactifiedStationaryResidual {M L : ℕ}
    (B : CandidateCoefficients M L) (β : ℝ) (ω : ℝ^3) : ℝ^3 :=
  (Real.sin β / Real.cos β ^ 2) • B.stationaryResidual ((B.scale * Real.tan β) • ω)

/-- Squared residual norm integrated over the full sphere and compactified radius.
The angular measure is induced by Euclidean volume and has total mass `4π`. -/
def CandidateCoefficients.compactifiedResidualEnergy {M L : ℕ}
    (B : CandidateCoefficients M L) : ℝ≥0∞ :=
  ∫⁻ ω : sphere (0 : ℝ^3) 1, ∫⁻ β in Ioo (0 : ℝ) (Real.pi / 2),
    ENNReal.ofReal (‖B.compactifiedStationaryResidual β ω‖ ^ 2)
    ∂volume ∂(volume : Measure (ℝ^3)).toSphere

/-- The physical squared residual norm is exactly `scale³` times its compactified energy. -/
theorem CandidateCoefficients.lintegral_sq_stationaryResidual_eq {M L : ℕ}
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) :
    (∫⁻ x, ENNReal.ofReal (‖B.stationaryResidual x‖ ^ 2)) =
      ENNReal.ofReal (B.scale ^ 3) * B.compactifiedResidualEnergy :=
  lintegral_sq_norm_comp_scaled_tan hscale
    (B.memLp_two_stationaryResidual hscale).aestronglyMeasurable

/-- A compactified squared-energy bound transports to physical Euclidean volume
with the exact cubic scale factor. -/
theorem CandidateCoefficients.lintegral_sq_stationaryResidual_le {M L : ℕ}
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) (δ : ℝ)
    (hcert : B.compactifiedResidualEnergy ≤ ENNReal.ofReal δ) :
    (∫⁻ x, ENNReal.ofReal (‖B.stationaryResidual x‖ ^ 2)) ≤
      ENNReal.ofReal (B.scale ^ 3 * δ) := by
  rw [B.lintegral_sq_stationaryResidual_eq hscale,
    ENNReal.ofReal_mul (pow_nonneg hscale.le 3)]
  gcongr

end NavierStokes.SpectralProfile
