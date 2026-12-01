/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.Transfer
public import DeGregorio.Certificates.Residual.Normalization
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.VelocityValues

/-!
# Canonical residual values from the checked global convolutions

The stored polynomial products supply the velocity and its derivative at every
paper midpoint. Their moment errors, the endpoint normalization enclosure, and
the certified canonical slope error are retained in the interval arithmetic.
The resulting residual enclosures concern the canonical interpolant.
They require no new source-panel quadrature.

These are point enclosures. A finite sum of their squares still needs a
continuum quadrature remainder before it bounds a residual integral.
-/

@[expose] public section

open Set PDE.Analysis CAS.Continuum RationalInterval
open DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual.Convolution

open DeGregorio.Stability.Nonlocal.Canonical.Convolution
  (candidateVelocity candidateVelocity_sound candidateFirst candidateFirst_sound)

/-- A small explicit enclosure avoids reevaluating the endpoint quadrature in every row. -/
def normalizationInterval : RationalInterval :=
  ⟨⟨-699137110468373 / 10 ^ 15, -699137110468372 / 10 ^ 15⟩, by norm_num⟩

/-- The displayed normalization bounds follow from the checked endpoint certificate. -/
theorem normalizationInterval_sound : normalizationInterval.MemReal candidateNormalization := by
  simpa only [normalizationInterval, MemReal, Rat.cast_neg, Rat.cast_div,
    Rat.cast_ofNat, Rat.cast_pow, mem_Icc] using candidateNormalization_mem

/-- Each midpoint belongs to its open paper panel. -/
theorem referenceMidpoint_mem_panel (j : Fin 8000) :
    (referenceMidpointQ j : ℝ) ∈ Ioo (referenceMesh.panelLeft j) (referenceMesh.panelRight j) := by
  rw [← panelLeftQ_cast, ← panelRightQ_cast]
  change (panelLeftQ j : ℝ) < referenceMidpointQ j ∧
    (referenceMidpointQ j : ℝ) < panelRightQ j
  exact_mod_cast (show panelLeftQ j < referenceMidpointQ j ∧
      referenceMidpointQ j < panelRightQ j by
    unfold panelLeftQ panelRightQ referenceMidpointQ
    constructor <;> linarith)

/-- At its own center, the polynomial jet is its constant centered coefficient. -/
theorem panelJet_midpoint (k : ℕ) (j : Fin 8000) :
    (Polynomial.derivative^[k] (profilePanel GlobalReplay.candidateSlopes j)).eval
        (referenceMidpointQ j : ℝ) = (candidateCenteredCoefficients k j 0 : ℝ) := by
  simpa [Fin.sum_univ_four] using candidateCenteredCoefficients_sound k j 0

/-- Canonical midpoint residuals, including all slope and normalization errors. -/
def residualInterval (j : Fin 8000) : RationalInterval :=
  let X := const (referenceMidpointQ j)
  let A := normalizationInterval.add (candidateFirst j)
  let B := (normalizationInterval.mul X).add (candidateVelocity j)
  let P := const (candidateCenteredCoefficients 0 j 0)
  let Q := const (candidateCenteredCoefficients 1 j 0)
  ((A.add reactionErrorInterval).mul (P.add profileValueErrorInterval)).sub
    ((B.add (transportCellErrorInterval X)).mul (Q.add profileFirstErrorInterval))

/-- One soundness theorem covers the canonical residual at all 8000 midpoints. -/
theorem residualInterval_sound (j : Fin 8000) :
    (residualInterval j).MemReal (canonicalResidual (referenceMidpointQ j)) := by
  have hj := referenceMidpoint_mem_panel j
  have hs := mem_support_of_mem_referencePanel j ⟨hj.1.le, hj.2.le⟩
  have ha := add_sound (add_sound normalizationInterval_sound (candidateFirst_sound j))
    (reactionErrorInterval_sound hs)
  have hb := add_sound
    (add_sound (mul_sound normalizationInterval_sound (memReal_const (referenceMidpointQ j)))
      (candidateVelocity_sound j))
    (transportCellErrorInterval_sound (memReal_const (referenceMidpointQ j)) hs)
  have hp := add_sound (memReal_const (candidateCenteredCoefficients 0 j 0))
    (symmetricErrorInterval_sound (r := slopeErrorQ / 400) (by norm_num [slopeErrorQ,
    GlobalReplay.slopeError, GlobalReplay.residualBudget, GlobalReplay.denominator])
      (by simpa only [Rat.cast_div, Rat.cast_ofNat, slopeErrorQ_cast] using
        abs_panel_value_error_le j ⟨hj.1.le, hj.2.le⟩))
  have hq := add_sound (memReal_const (candidateCenteredCoefficients 1 j 0))
    (symmetricErrorInterval_sound (r := 2 * slopeErrorQ) (by norm_num [slopeErrorQ,
    GlobalReplay.slopeError, GlobalReplay.residualBudget, GlobalReplay.denominator])
      (by simpa only [Rat.cast_mul, Rat.cast_ofNat, slopeErrorQ_cast] using
        abs_panel_first_error_le j ⟨hj.1.le, hj.2.le⟩))
  rw [← panelJet_midpoint 0 j] at hp
  rw [← panelJet_midpoint 1 j] at hq
  have hcancel (a b : ℝ) : a + (b - a) = b := by cas
  simp only [Function.iterate_zero_apply, Function.iterate_one, hcancel] at ha hb hp hq
  rw [canonicalResidual_eq_panel j hj]
  exact sub_sound (mul_sound ha hp) (mul_sound hb hq)

end DeGregorio.Certificates.Residual.Convolution
