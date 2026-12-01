/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.EndpointReserve.Origin
public import DeGregorio.Stability.Nonlocal.Canonical.EndpointReserve.Right
public import DeGregorio.Stability.Nonlocal.Canonical.ReserveTraces
public import DeGregorio.Certificates.Residual.Normalization
public import DeGregorio.Profiles.Approximation.Error
public import CAS.CEGA
public meta import DeGregorio.Stability.Nonlocal.Canonical.EndpointReserve.Origin
public meta import DeGregorio.Stability.Nonlocal.Canonical.EndpointReserve.Right
public meta import DeGregorio.Stability.Nonlocal.Canonical.ReserveTraces
public meta import DeGregorio.Certificates.Residual.Normalization
public meta import DeGregorio.Profiles.Approximation.Error

/-!
# Positive canonical reserve traces at both endpoints

The finite panel checks enclose the candidate's two endpoint Hilbert values.
The certified slope error then transfers these intervals to the canonical
profile. Combined with the exact reserve traces, they show that the reserve
trace exceeds `1` at the origin and `3/100` at `10`.

The panel checks use `cega [fast]`, which evaluates their exact rational
predicates natively and additionally trusts Lean's compiler and runtime.
The analytic transfer includes the slope error and remains kernel checked.
The kernel build profile evaluates the same predicates by kernel reduction.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.2, the endpoint values `D(ω̄)(0) = -(c̄_l + ū_x(0))/2` and
  `D(ω̄)(L) = (c̄_l + ū_x(L))/2` after (4.8), and the reserve `R(ω̄) = -D(ω̄) - A(ω̄) - 0.3` of
  (4.33).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace DeGregorio.Stability.Nonlocal.Canonical.EndpointReserve

open Profiles Certificates.Residual _root_.DeGregorio.LinearStability
open CAS.Continuum RationalInterval

local notation "u₀" => interpolatedVelocity exactSlopes
local notation "uᶜ" => interpolatedVelocity GlobalReplay.candidateSlopes
local notation "c₀" => -u₀ 10 / 10

private theorem candidate_deriv_mem_of_numerator_bounds (q : ℚ) (I : RationalInterval)
    (hI : ∀ {z : ℝ}, (candidateEvenLogInterval 50 20 1 q).MemReal z → I.MemReal z) :
    (I.divPositive piInterval piInterval_lo_pos).MemReal (deriv uᶜ q) := by
  rw [(hasDerivAt_interpolatedVelocity GlobalReplay.candidateSlopes q).deriv,
    hilbertPV_interpolatedProfile_eq_panels]
  simpa only [Function.iterate_one, div_eq_mul_inv, mul_comm] using
    divPositive_sound piInterval_lo_pos
      (hI (candidateEvenLogInterval_sound 50 20 1 q)) piInterval_sound

/-- The derivative of the candidate velocity at the origin lies in `[1797/500, 899/250]`, that is in
`[3.594, 3.596]`. The proof encloses it with `candidate_deriv_mem_of_numerator_bounds` at `0` and
the interval `Origin.numerator`, and `cega [fast]` compares the ends of the quotient of this
interval by the interval of `π` with the two fractions. -/
private theorem candidate_origin_deriv_mem :
    deriv uᶜ 0 ∈ Icc (1797 / 500 : ℝ) (899 / 250) := by
  have h := candidate_deriv_mem_of_numerator_bounds 0 Origin.numerator Origin.numerator_mem
  have hlo : (1797 / 500 : ℚ) ≤
      (Origin.numerator.divPositive piInterval piInterval_lo_pos).lo := by cega [fast]
  have hhi : (Origin.numerator.divPositive piInterval piInterval_lo_pos).hi ≤
      (899 / 250 : ℚ) := by cega [fast]
  convert mem_Icc_of_bounds h hlo hhi using 1 <;> norm_num

/-- The derivative of the candidate velocity at the right endpoint `10` lies in
`[-1221/1000, -12187/10000]`, that is in `[-1.221, -1.2187]`. The proof is the one of
`candidate_origin_deriv_mem`, at `10` and with the interval `Right.numerator`. -/
private theorem candidate_right_deriv_mem :
    deriv uᶜ 10 ∈ Icc (-1221 / 1000 : ℝ) (-12187 / 10000) := by
  have h := candidate_deriv_mem_of_numerator_bounds 10 Right.numerator Right.numerator_mem
  have hlo : (-1221 / 1000 : ℚ) ≤
      (Right.numerator.divPositive piInterval piInterval_lo_pos).lo := by cega [fast]
  have hhi : (Right.numerator.divPositive piInterval piInterval_lo_pos).hi ≤
      (-12187 / 10000 : ℚ) := by cega [fast]
  convert mem_Icc_of_bounds h hlo hhi using 1 <;> norm_num

private theorem abs_deriv_error_le {x : ℝ} (hx : |x| ≤ 10) :
    |deriv u₀ x - deriv uᶜ x| ≤ 3 * GlobalReplay.slopeError := by
  rw [(hasDerivAt_interpolatedVelocity exactSlopes x).deriv,
    (hasDerivAt_interpolatedVelocity GlobalReplay.candidateSlopes x).deriv]
  exact Approximation.abs_hilbert_error_le hx

/-- A concrete interval for the exact profile's origin Hilbert derivative. -/
private theorem canonical_origin_deriv_mem :
    deriv u₀ 0 ∈ Icc (359 / 100 : ℝ) (18 / 5) := by
  have hc := candidate_origin_deriv_mem
  have he := abs_le.mp (abs_deriv_error_le (x := 0) (by norm_num))
  norm_num [GlobalReplay.slopeError,
    GlobalReplay.residualBudget, GlobalReplay.denominator] at he
  constructor <;> linarith [hc.1, hc.2, he.1, he.2]

/-- The certified endpoint derivative interval retains the sign needed for the reserve. -/
theorem canonical_right_deriv_mem :
    deriv u₀ 10 ∈ Icc (-123 / 100 : ℝ) (-609 / 500) := by
  have hc := candidate_right_deriv_mem
  have he := abs_le.mp (abs_deriv_error_le (x := 10) (by norm_num))
  norm_num [GlobalReplay.slopeError,
    GlobalReplay.residualBudget, GlobalReplay.denominator] at he
  constructor <;> linarith [hc.1, hc.2, he.1, he.2]

/-- The already checked velocity normalization transfers to a convenient exact interval. -/
private theorem canonical_normalization_mem :
    c₀ ∈ Icc (-7 / 10 : ℝ) (-699 / 1000) := by
  have hc := candidateNormalization_mem
  have he := abs_le.mp Approximation.abs_normalization_error_le
  change candidateNormalization ∈ Icc _ _ at hc
  change - (3 * GlobalReplay.slopeError) ≤ c₀ - candidateNormalization ∧
    c₀ - candidateNormalization ≤ 3 * GlobalReplay.slopeError at he
  norm_num [GlobalReplay.slopeError,
    GlobalReplay.residualBudget, GlobalReplay.denominator] at he
  constructor <;> linarith [hc.1, hc.2, he.1, he.2]

private theorem origin_slope_lower : -1 ≤ exactSlopes 0 := by
  have hz : GlobalReplay.slopeInteger 0 = -73786840830144659456 := by cega [fast]
  have h := (GlobalReplay.exact_slopes_mem 0).1
  change (GlobalReplay.slopeInteger 0 : ℝ) / GlobalReplay.denominator -
    GlobalReplay.slopeError ≤ exactSlopes 0 at h
  rw [hz] at h
  norm_num [GlobalReplay.slopeError,
    GlobalReplay.residualBudget, GlobalReplay.denominator] at h
  linarith

/-- The canonical reserve approaches a value strictly greater than one at the origin. -/
theorem one_lt_origin_reserve_trace :
    1 < (c₀ + deriv u₀ 0) / 2 + (2 / 15) * exactSlopes 0 - 3 / 10 := by
  linarith [canonical_normalization_mem.1, canonical_origin_deriv_mem.1,
    origin_slope_lower]

/-- The right reserve trace exceeds `3/100` after all exact-profile errors are included. -/
theorem right_reserve_trace_gt :
    3 / 100 < -(c₀ + deriv u₀ 10) / 2 -
      (14 / 15) * exactSlopes (Fin.last 8000) - 3 / 10 := by
  have hs : exactSlopes (Fin.last 8000) < (83 / 125 : ℝ) := by
    rw [exactSlopes_last_eq]
    norm_num
  linarith [canonical_normalization_mem.2, canonical_right_deriv_mem.2]

end DeGregorio.Stability.Nonlocal.Canonical.EndpointReserve
