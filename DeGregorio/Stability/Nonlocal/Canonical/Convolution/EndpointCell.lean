/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.Curvature.EndpointVariation
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.VelocityCells
public import CAS.CEGA
public meta import DeGregorio.Stability.Nonlocal.Canonical.Curvature.EndpointVariation
public meta import DeGregorio.Stability.Nonlocal.Canonical.Convolution.VelocityCells

/-!
# Canonical velocity derivative on the closed last panel

The midpoint is enclosed by the exact signed convolution. The integrated
logarithm estimate propagates this enclosure to ten, and the existing slope
transfer supplies the canonical, rather than frozen, derivative.
-/

@[expose] public section

open Set PDE.Analysis CAS.Continuum RationalInterval
open DeGregorio.Profiles DeGregorio.Certificates.Residual

namespace DeGregorio.Stability.Nonlocal.Canonical.Convolution

/-- A convenient enclosure for the canonical first derivative on the final cell. -/
def endpointFirst : RationalInterval := ⟨⟨-154 / 125, -121 / 100⟩, by norm_num⟩

/-- The last frozen midpoint lies in a narrow exact rational interval. -/
theorem candidateFirst_last_bounds :
    -611 / 500 ≤ (candidateFirst ⟨7999, by norm_num⟩).lo ∧
      (candidateFirst ⟨7999, by norm_num⟩).hi ≤ -61 / 50 := by
  cega [fast]

/-- The canonical derivative enclosure holds throughout the final closed cell. -/
private theorem endpointFirst_sound {x : ℝ} (hx : x ∈ Icc (7999 / 800 : ℝ) 10) :
    endpointFirst.MemReal (deriv (interpolatedVelocity exactSlopes) x) := by
  have hm := candidateFirst_sound ⟨7999, by norm_num⟩
  have hlo : (-611 / 500 : ℝ) ≤ (candidateFirst ⟨7999, by norm_num⟩).lo := by
    exact_mod_cast candidateFirst_last_bounds.1
  have hhi : ((candidateFirst ⟨7999, by norm_num⟩).hi : ℝ) ≤ -61 / 50 := by
    exact_mod_cast candidateFirst_last_bounds.2
  have hl := hlo.trans hm.1
  have hh := hm.2.trans hhi
  norm_num [referenceMidpointQ] at hl hh
  have hv := abs_le.mp (Curvature.abs_candidateFirst_sub_last_midpoint_le hx)
  have herror := Approximation.abs_hilbert_error_le (x := x)
    (by rw [abs_of_nonneg (by linarith [hx.1])]; exact hx.2)
  rw [← (hasDerivAt_interpolatedVelocity exactSlopes x).deriv,
    ← (hasDerivAt_interpolatedVelocity GlobalReplay.candidateSlopes x).deriv] at herror
  have he := abs_le.mp herror
  norm_num [GlobalReplay.slopeError,
    GlobalReplay.residualBudget, GlobalReplay.denominator] at he
  norm_num only [endpointFirst, MemReal, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat]
  constructor <;> linarith [hv.1, hv.2, he.1, he.2]

/-- First-derivative enclosure on any paper cell, including the support endpoint. -/
def closedFirstCell (i : Fin 8000) : RationalInterval :=
  if i.val < 7999 then firstCell i else endpointFirst

/-- Every closed first-derivative cell encloses the derivative of the interpolated velocity on
its paper cell. -/
theorem closedFirstCell_sound (i : Fin 8000) {x : ℝ}
    (hx : (referencePanelCell i).MemReal x) :
    (closedFirstCell i).MemReal (deriv (interpolatedVelocity exactSlopes) x) := by
  unfold closedFirstCell
  split_ifs with hi
  · exact firstCell_sound i hi hx
  · have hi' : i.val = 7999 := by omega
    have he : i = ⟨7999, by norm_num⟩ := Fin.ext hi'
    subst i
    apply endpointFirst_sound
    norm_num [referencePanelCell, panelLeftQ, panelRightQ, MemReal] at hx
    exact hx

end DeGregorio.Stability.Nonlocal.Canonical.Convolution
