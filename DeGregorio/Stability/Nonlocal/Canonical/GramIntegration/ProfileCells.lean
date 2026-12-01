/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.Coefficients
public import DeGregorio.Certificates.Residual.Canonical.Transfer
public import PDE.Analysis.Approximation.Splines.HermiteFactorAssembly

/-!
# Centered polynomial cancellation for profile cells

Form the coefficients of `P - k * (x - a) * P'` before interval evaluation.
Signed Horner arithmetic then preserves the cancellation in each coefficient.
The source coefficients are the exact integer Hermite data, with no new fit.
-/

@[expose] public section

open Set CAS.Splines CAS.Continuum RationalInterval
open DeGregorio.Profiles
open DeGregorio.Certificates.Residual

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.ProfileCells

/-- Signed interval Horner evaluation of a cubic coefficient vector. -/
def cubicHorner (c : Fin 4 → ℚ) (Z : RationalInterval) : RationalInterval :=
  (const (c 0)).add (Z.mul ((const (c 1)).add
    (Z.mul ((const (c 2)).add (Z.mul (const (c 3)))))))

/-- Horner evaluation encloses the cubic at every point of the displacement interval. -/
private theorem cubicHorner_sound (c : Fin 4 → ℚ) {Z : RationalInterval} {z : ℝ}
    (hz : Z.MemReal z) :
    (cubicHorner c Z).MemReal
      ((c 0 : ℝ) + z * ((c 1 : ℝ) + z * ((c 2 : ℝ) + z * (c 3 : ℝ)))) :=
  add_sound (memReal_const (c 0)) (mul_sound hz
    (add_sound (memReal_const (c 1)) (mul_sound hz
      (add_sound (memReal_const (c 2)) (mul_sound hz (memReal_const (c 3)))))))

/-- Coefficients of `P - k * (x - a) * P'`, in powers of `x - m`. -/
def correctedCoefficients (c : Fin 4 → ℚ) (m a k : ℚ) : Fin 4 → ℚ :=
  ![c 0 - k * (m - a) * c 1,
    (1 - k) * c 1 - 2 * k * (m - a) * c 2,
    (1 - 2 * k) * c 2 - 3 * k * (m - a) * c 3,
    (1 - 3 * k) * c 3]

/-- Polynomial cancellation is exact before any interval operations are performed. -/
private theorem correctedCoefficients_sound (p : Polynomial ℝ) (c : Fin 4 → ℚ)
    (m a k : ℚ)
    (hp : ∀ y : ℝ, p.eval y = ∑ r : Fin 4, (c r : ℝ) * (y - (m : ℝ)) ^ r.val)
    (x : ℝ) :
    p.eval x - (k : ℝ) * (x - (a : ℝ)) * p.derivative.eval x =
      let q := correctedCoefficients c m a k
      (q 0 : ℝ) + (x - (m : ℝ)) *
        ((q 1 : ℝ) + (x - (m : ℝ)) *
          ((q 2 : ℝ) + (x - (m : ℝ)) * (q 3 : ℝ))) := by
  rw [polynomial_derivative_eval_translated (fun r ↦ (c r : ℝ)) m hp x, hp x]
  simp only [correctedCoefficients, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, pow_zero,
    mul_one, zero_mul, add_zero, Rat.cast_sub, Rat.cast_mul]
  cas

/-- Executable midpoint coefficients, using the common integer source denominator. -/
def sourceCoefficients (i : Fin 8000) (r : Fin 4) : ℚ :=
  (Convolution.sourceNumerator r i.val : ℚ) / Convolution.sourceDenominator

/-- The integer source representation is exactly the candidate coefficient vector. -/
private theorem sourceCoefficients_eq (i : Fin 8000) :
    sourceCoefficients i = candidateCenteredCoefficients 0 i := by
  funext r
  exact (Convolution.sourceNumerator_eq r i).symm

/-- The candidate polynomial in powers of displacement from its own midpoint. -/
private theorem sourceCoefficients_sound (i : Fin 8000) (x : ℝ) :
    (profilePanel GlobalReplay.candidateSlopes i).eval x =
      ∑ r : Fin 4, (sourceCoefficients i r : ℝ) *
        (x - (referenceMidpointQ i : ℝ)) ^ r.val := by
  simpa only [sourceCoefficients_eq, Function.iterate_zero_apply, sub_add_cancel] using
    candidateCenteredCoefficients_sound 0 i (x - (referenceMidpointQ i : ℝ))

/-- The displacement interval covers an entire paper panel, including both endpoints. -/
def displacementCell : RationalInterval := ⟨⟨-1 / 1600, 1 / 1600⟩, by norm_num⟩

/-- Every point of a closed paper panel lies in its centered displacement cell. -/
private theorem displacementCell_sound (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    displacementCell.MemReal (x - (referenceMidpointQ i : ℝ)) := by
  rw [← panelLeftQ_cast, ← panelRightQ_cast] at hx
  simp only [panelLeftQ, panelRightQ, referenceMidpointQ] at hx ⊢
  change ((-1 / 1600 : ℚ) : ℝ) ≤ _ ∧ _ ≤ ((1 / 1600 : ℚ) : ℝ)
  push_cast at hx ⊢
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- The candidate corrected polynomial range over the whole closed paper panel. -/
def candidateCell (i : Fin 8000) (a k : ℚ) : RationalInterval :=
  cubicHorner (correctedCoefficients (sourceCoefficients i) (referenceMidpointQ i) a k)
    displacementCell

/-- The range preserves polynomial cancellation before enclosing the displacement. -/
private theorem candidateCell_sound (i : Fin 8000) (a k : ℚ) {x : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    (candidateCell i a k).MemReal
      ((profilePanel GlobalReplay.candidateSlopes i).eval x -
        (k : ℝ) * (x - (a : ℝ)) *
          (profilePanel GlobalReplay.candidateSlopes i).derivative.eval x) := by
  rw [correctedCoefficients_sound _ _ (referenceMidpointQ i) a k
    (sourceCoefficients_sound i) x]
  exact cubicHorner_sound _ (displacementCell_sound i hx)

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.ProfileCells
end

/-!
# Exact-slope transfer for corrected profile cells

The certified slope residual controls both the value and derivative on closed
panels. For `0 ≤ a ≤ 10` and `|k| ≤ 1`, transferring `P - k * (x - a) * P'`
costs at most `transferRadius` in absolute value: the value error
`slopeErrorQ / 400` plus ten times the derivative error `2 * slopeErrorQ`. This
also holds at interior knots: the canonical classical derivative agrees with
either adjacent panel derivative.
-/

@[expose] public section

open Set CAS.Splines
open DeGregorio.Profiles
open DeGregorio.Certificates.Residual

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.ProfileCells

/-- Uniform transfer radius for centers in `[0,10]` and factors of magnitude at most one. -/
def transferRadius : ℚ := slopeErrorQ / 400 + 20 * slopeErrorQ

/-- The frozen slope certificate gives a nonnegative rational transfer radius. -/
theorem transferRadius_nonneg : 0 ≤ transferRadius := by
  norm_num [transferRadius, slopeErrorQ,
    GlobalReplay.slopeError, GlobalReplay.residualBudget, GlobalReplay.denominator]

/-- The derivative agrees with each containing closed panel inside the support. -/
private theorem deriv_profile_eq_closedPanel (slopes : Fin 8001 → ℝ) (i : Fin 8000)
    {x : ℝ} (hx : x ∈ Ioo 0 10)
    (hpanel : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    deriv (interpolatedProfile slopes) x = (profilePanel slopes i).derivative.eval x := by
  exact (referenceInput slopes).deriv_compactOddProfile_eq_panel referenceMesh
    referenceMesh_endpoints.1 (referenceInput_endpoints slopes).1 i
    (by simpa only [referenceMesh_endpoints.2] using hx) hpanel

/-- Cancel before estimating the difference between the exact and candidate panel corrections. -/
private theorem abs_correctedPanel_error_le (i : Fin 8000) {x a k : ℝ}
    (hpanel : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i))
    (ha : a ∈ Icc 0 10) (hk : |k| ≤ 1) :
    |((profilePanel exactSlopes i).eval x -
        k * (x - a) * (profilePanel exactSlopes i).derivative.eval x) -
      ((profilePanel GlobalReplay.candidateSlopes i).eval x -
        k * (x - a) * (profilePanel GlobalReplay.candidateSlopes i).derivative.eval x)| ≤
      (transferRadius : ℝ) := by
  have hx := mem_support_of_mem_referencePanel i hpanel
  have hxa : |x - a| ≤ 10 := abs_le.mpr ⟨by linarith [hx.1, ha.2],
    by linarith [hx.2, ha.1]⟩
  have hfactor : |k * (x - a)| ≤ 10 := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul hk hxa (abs_nonneg (x - a)) (by norm_num)
  calc
    _ = |((profilePanel exactSlopes i).eval x -
          (profilePanel GlobalReplay.candidateSlopes i).eval x) -
        k * (x - a) * ((profilePanel exactSlopes i).derivative.eval x -
          (profilePanel GlobalReplay.candidateSlopes i).derivative.eval x)| := by
      congr 1
      cas
    _ ≤ |(profilePanel exactSlopes i).eval x -
          (profilePanel GlobalReplay.candidateSlopes i).eval x| +
        |k * (x - a)| * |(profilePanel exactSlopes i).derivative.eval x -
          (profilePanel GlobalReplay.candidateSlopes i).derivative.eval x| := by
      simpa only [abs_mul] using abs_sub
        ((profilePanel exactSlopes i).eval x -
          (profilePanel GlobalReplay.candidateSlopes i).eval x)
        (k * (x - a) * ((profilePanel exactSlopes i).derivative.eval x -
          (profilePanel GlobalReplay.candidateSlopes i).derivative.eval x))
    _ ≤ GlobalReplay.slopeError / 400 + 10 * (2 * GlobalReplay.slopeError) :=
      add_le_add (abs_panel_value_error_le i hpanel)
        (mul_le_mul hfactor (abs_panel_first_error_le i hpanel)
          (abs_nonneg _) (by norm_num))
    _ = (transferRadius : ℝ) := by
      unfold transferRadius
      push_cast
      rw [slopeErrorQ_cast]
      cas

/-- Exact-slope transfer for the classical profile, including interior knots. -/
private theorem abs_correctedProfile_error_le (i : Fin 8000) {x a k : ℝ}
    (hx : x ∈ Ioo 0 10)
    (hpanel : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i))
    (ha : a ∈ Icc 0 10) (hk : |k| ≤ 1) :
    |(interpolatedProfile exactSlopes x -
        k * (x - a) * deriv (interpolatedProfile exactSlopes) x) -
      ((profilePanel GlobalReplay.candidateSlopes i).eval x -
        k * (x - a) * (profilePanel GlobalReplay.candidateSlopes i).derivative.eval x)| ≤
      (transferRadius : ℝ) := by
  rw [interpolatedProfile_eq_panel exactSlopes i hpanel,
    deriv_profile_eq_closedPanel exactSlopes i hx hpanel]
  exact abs_correctedPanel_error_le i hpanel ha hk

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.ProfileCells
end

/-!
# Closed-panel enclosures of the canonical profile corrections

`originCell`, `rightCell`, and `rightThirdCell` enclose, respectively,
`f - x f'`, `f - (x - 10) f'`, and `f - (x - 10) f' / 3` for the exact
canonical profile. Each range uses signed Horner evaluation of the already
cancelled midpoint polynomial and the certified exact-slope transfer radius.

Soundness holds on each closed paper panel, intersected with `(0,10)`, so an
interior knot may be assigned to either neighboring panel. No lower cutoff
such as `x ≥ 1/50`, sampled-value hypothesis, or new numerical certificate is
needed. Endpoint integrability and the subsequent weighted Gram integration
are separate analytic steps.
-/

@[expose] public section

open Set CAS.Continuum RationalInterval
open DeGregorio.Profiles
open DeGregorio.Certificates.Residual

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.ProfileCells

/-- Whole-panel enclosure with the certified exact-slope error added after cancellation. -/
def correctedCell (i : Fin 8000) (a k : ℚ) : RationalInterval :=
  (candidateCell i a k).add (symmetricErrorInterval transferRadius transferRadius_nonneg)

/-- Whole closed-panel soundness for the canonical correction. -/
theorem correctedCell_sound (i : Fin 8000) (a k : ℚ)
    (ha : a ∈ Icc 0 10) (hk : |k| ≤ 1) {x : ℝ}
    (hx : x ∈ Ioo 0 10)
    (hpanel : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    (correctedCell i a k).MemReal
      (interpolatedProfile exactSlopes x -
        (k : ℝ) * (x - (a : ℝ)) * deriv (interpolatedProfile exactSlopes) x) := by
  have he := abs_correctedProfile_error_le i (a := (a : ℝ)) (k := (k : ℝ)) hx hpanel
    ⟨by exact_mod_cast ha.1, by exact_mod_cast ha.2⟩ (by exact_mod_cast hk)
  have h := add_sound (candidateCell_sound i a k hpanel)
    (symmetricErrorInterval_sound transferRadius_nonneg he)
  unfold correctedCell
  convert h using 1
  cas

/-- Signed enclosure of the origin correction `f - x f'`. -/
def originCell (i : Fin 8000) : RationalInterval := correctedCell i 0 1

/-- The origin correction is enclosed throughout the closed paper panel. -/
theorem originCell_sound (i : Fin 8000) {x : ℝ} (hx : x ∈ Ioo 0 10)
    (hpanel : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    (originCell i).MemReal
      (interpolatedProfile exactSlopes x - x * deriv (interpolatedProfile exactSlopes) x) := by
  simpa only [originCell, Rat.cast_zero, Rat.cast_one, sub_zero, one_mul] using
    correctedCell_sound i 0 1 (by norm_num) (by norm_num) hx hpanel

/-- Signed enclosure of the full right correction `f - (x - 10) f'`. -/
def rightCell (i : Fin 8000) : RationalInterval := correctedCell i 10 1

/-- The full right correction is enclosed throughout the closed paper panel. -/
theorem rightCell_sound (i : Fin 8000) {x : ℝ} (hx : x ∈ Ioo 0 10)
    (hpanel : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    (rightCell i).MemReal
      (interpolatedProfile exactSlopes x -
        (x - 10) * deriv (interpolatedProfile exactSlopes) x) := by
  simpa only [rightCell, Rat.cast_ofNat, Rat.cast_one, one_mul] using
    correctedCell_sound i 10 1 (by norm_num) (by norm_num) hx hpanel

/-- Signed enclosure of the one-third right correction `f - (x - 10) f' / 3`. -/
def rightThirdCell (i : Fin 8000) : RationalInterval := correctedCell i 10 (1 / 3)

/-- The one-third right correction is enclosed throughout the closed paper panel. -/
theorem rightThirdCell_sound (i : Fin 8000) {x : ℝ} (hx : x ∈ Ioo 0 10)
    (hpanel : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    (rightThirdCell i).MemReal
      (interpolatedProfile exactSlopes x -
        (x - 10) * deriv (interpolatedProfile exactSlopes) x / 3) := by
  unfold rightThirdCell
  convert correctedCell_sound i 10 (1 / 3) (by norm_num) (by norm_num) hx hpanel using 1
  push_cast
  cas

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.ProfileCells
end
