/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.Damping
public import DeGregorio.Stability.Nonlocal.Canonical.EndpointDomains
public import DeGregorio.Stability.Nonlocal.Canonical.Multipliers
public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Global
public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Certificate

/-!
# The canonical profile certificate from a Gram trace bound

The exact Hermite profile supplies both multiplier bounds, bounded damping,
the singular origin floor, positive reserve on the full support, and all six
normalized L² vectors. The constructor `profileCertificateOfTrace` takes the
strict fourth-power trace bound for their signed paired Gram matrix as its only
argument.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.2, the reserve `R(ω̄) = -D(ω̄) - A(ω̄) - 0.3 > 0` of (4.33) and the bound `C_opt < 1` of
  (4.34); Section 4.3, the Schatten bound (4.36) with `p = 4`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set PDE.Analysis
open DeGregorio.Profiles
open _root_.DeGregorio.LinearStability

namespace DeGregorio.Stability.Nonlocal.Canonical

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10
local notation "φ" => energyWeight 10 (1 / 200) (1 / 250)
  originCutoff rightCutoff f₀ (deriv f₀)
local notation "R₀" => interactionReserve 10 c₀ c₀ u₀ (deriv u₀) (deriv f₀)
  originCutoff rightCutoff φ (deriv φ)
local notation "n₀" => VelocityMoments.numerators 10 (deriv f₀) originCutoff rightCutoff φ

/-- All six fixed vectors have their global normalized L² domains. -/
theorem memLp_normalized_numerators (i : Fin 3 × Bool) :
    MemLp (fun x ↦ n₀ i x / √(R₀ x * φ x)) 2 (volume.restrict (Ioo 0 10)) :=
  memLp_numerators_div_sqrt_reserve_weight (fun _ hx ↦ ReserveCells.reserve_pos hx) i

/-- The fixed profile certificate, once the signed Gram trace is certified. -/
def profileCertificateOfTrace
    (htrace : Matrix.trace (pairedMomentMatrix (volume.restrict (Ioo 0 10))
      (fun x ↦ R₀ x * φ x) n₀ momentPairSwap ^ 4) < 16) :
    TimeDerivative.Coercivity.ProfileCertificate c₀ where
  originBound := exists_originMultiplier_bound.choose
  endpointBound := exists_endpointMultiplier_bound.choose
  dampingBound := exists_dampingCoefficient_bound.choose
  origin_bound := exists_originMultiplier_bound.choose_spec.2
  endpoint_bound := exists_endpointMultiplier_bound.choose_spec.2
  damping_bound := exists_dampingCoefficient_bound.choose_spec.2
  reserve_pos := fun _ hx ↦ ReserveCells.reserve_pos hx
  vectors := memLp_normalized_numerators
  trace_lt := htrace
  originFloor := 23 / 20
  originFloor_pos := by norm_num
  origin_floor := fun _ hx ↦ TimeDerivative.Coercivity.MixedMoment.origin_floor_of_comparison
    (TimeDerivative.Coercivity.MixedMoment.OriginFloor.comparisonPhi_le_weight hx)

end DeGregorio.Stability.Nonlocal.Canonical
