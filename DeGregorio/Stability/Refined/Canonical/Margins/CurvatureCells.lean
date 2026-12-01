/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.Margins.CurvatureTransfer
public import DeGregorio.Stability.Refined.Canonical.JetRanges
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.VelocityValues
public import CAS.Continuum.Interval.Elementary.Log
public import CAS.Continuum.Interval.Rational.DyadicHull

/-!
# Closed-cell enclosures of the canonical velocity curvature

The checked second-source convolution supplies a midpoint interval. The integral
translation estimate widens its regular part over the closed cell; the exact
support slope multiplies a separate logarithm. Thus the bound includes interior
knots and retains the logarithmic singularity at the right support endpoint.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical.Margins

open Set PDE.Analysis CAS.Splines CAS.Continuum RationalInterval
open Profiles Certificates.Residual

local notation "candidate" => GlobalReplay.candidateSlopes
local notation "u₀" => interpolatedVelocity exactSlopes

/-- The checked midpoint interval for the regular part of the frozen curvature. -/
def midpointRegularRange (i : Fin 8000) : RationalInterval :=
  ((Nonlocal.Canonical.Convolution.sourceSumInterval 2 false i).sub
    (Nonlocal.Canonical.Convolution.sourceSumInterval 2 true i)).divPositive
      piInterval piInterval_lo_pos

/-- The canonical regular curvature range throughout a closed paper panel. -/
def regularCurvatureRange (i : Fin 8000) : RationalInterval :=
  ((midpointRegularRange i).inflate (271 / 100000) (by norm_num)).dyadicHull 32

/-- The final slope, including the verified slope uncertainty. -/
def finalSlopeRange : RationalInterval :=
  (const (candidateSlopeQ (Fin.last 8000))).inflate slopeErrorQ (by norm_num [slopeErrorQ,
    GlobalReplay.slopeError, GlobalReplay.residualBudget, GlobalReplay.denominator])

/-- A rational enclosure of the support logarithm on a positive argument box. -/
def supportLogRange (X : RationalInterval) : Option RationalInterval :=
  let P := X.add (const 10)
  let R := (const 10).sub X
  if hP : 0 < P.lo then
    if hR : 0 < R.lo then
      some (((logRangeWith P 6 hP).sub (logRangeWith R 6 hR)).dyadicHull 32)
    else none
  else none

/-- The canonical curvature range, with its support logarithm evaluated separately. -/
def curvatureRange (i : Fin 8000) : Option RationalInterval :=
  (supportLogRange (coordinateRange i.val)).map fun L ↦
    ((regularCurvatureRange i).add
      ((finalSlopeRange.divPositive piInterval piInterval_lo_pos).mul L)).dyadicHull 32

noncomputable section

/-- The midpoint regular range contains the frozen logarithmic convolution. -/
private theorem midpointRegularRange_sound (i : Fin 8000) :
    (midpointRegularRange i).MemReal (regularCurvature candidate (referenceMidpointQ i)) := by
  have h := divPositive_sound piInterval_lo_pos
    (sub_sound (Nonlocal.Canonical.Convolution.sourceSumInterval_sound 2 false i)
      (Nonlocal.Canonical.Convolution.sourceSumInterval_sound 2 true i)) piInterval_sound
  simpa only [midpointRegularRange, regularCurvature, reflectedPolynomialLogSum,
    show (2 : Fin 3).val = 2 by rfl, Function.iterate_succ_apply',
    Function.iterate_zero_apply, Bool.false_eq_true, ↓reduceIte,
    neg_one_mul, ← sub_eq_add_neg, ← Finset.sum_sub_distrib] using h

/-- The regular curvature enclosure holds at every point of the closed cell. -/
theorem regularCurvatureRange_sound (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    (regularCurvatureRange i).MemReal (regularCurvature exactSlopes x) := by
  apply dyadicHull_sound 32
  apply inflate_sound _ (midpointRegularRange_sound i)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using
    abs_regularCurvature_sub_candidate_midpoint_le i hx

/-- The final slope interval encloses the exact canonical support slope. -/
theorem finalSlopeRange_sound :
    finalSlopeRange.MemReal (exactSlopes (Fin.last 8000)) := by
  apply inflate_sound _ (memReal_const _)
  rw [candidateSlopeQ_cast, slopeErrorQ_cast]
  exact Approximation.abs_slope_error_le _

/-- Soundness of the separate logarithm box, without a midpoint assumption. -/
private theorem supportLogRange_sound {X L : RationalInterval}
    (hL : supportLogRange X = some L) {x : ℝ} (hx : X.MemReal x) :
    L.MemReal (Real.log (x + 10) - Real.log (x - 10)) := by
  dsimp only [supportLogRange] at hL
  split at hL
  next hP =>
    split at hL
    next hR =>
      cases hL
      have h := dyadicHull_sound 32
        (sub_sound (logRangeWith_sound _ 6 hP (add_sound hx (memReal_const 10)))
          (logRangeWith_sound _ 6 hR (sub_sound (memReal_const 10) hx)))
      norm_num only [Rat.cast_ofNat] at h
      rwa [show (10 : ℝ) - x = -(x - 10) by cas, Real.log_neg_eq_log] at h
    next => cases hL
  next => cases hL

/-- The computed curvature range is valid on the closed cell, including every interior knot. -/
theorem curvatureRange_sound (i : Fin 8000) {U : RationalInterval}
    (hU : curvatureRange i = some U) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10)
    (hpanel : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    U.MemReal (deriv (deriv u₀) x) := by
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp hU
  rw [velocity_curvature_eq_regular hx]
  exact dyadicHull_sound 32 (add_sound (regularCurvatureRange_sound i hpanel)
    (mul_sound (divPositive_sound piInterval_lo_pos finalSlopeRange_sound piInterval_sound)
      (supportLogRange_sound hL (ranges_mem_actual i hx hpanel).1)))

end

end DeGregorio.Stability.Refined.Canonical.Margins
