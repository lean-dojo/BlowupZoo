/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.Margins.CurvatureCells
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.ProfileCells
public import DeGregorio.Profiles.EnergyWeights.Comparison

/-!
# Signed rational ranges for the two comparison margins

The corrected profile polynomial is evaluated after cancelling its affine
derivative term. The comparison coefficient is bounded by weighted curvature
on the same coarse cell, or on the cell containing its constant clamp value.
The fine interpolation mesh refines these coarse cells.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical.Margins

open Set CAS.Splines CAS.Continuum RationalInterval Profiles
open _root_.DeGregorio.LinearStability

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "ψ" => derivativeEnergyWeight 10 f₀

/-- A range for weighted curvature on one coarse panel. -/
def weightedCurvatureRange (i : Fin 8000) : Option RationalInterval := do
  let U ← curvatureRange i
  let X := coordinateRange i.val
  let F := valueRange i.val
  if hX : 0 < X.lo then
    if hF : 0 < F.neg.lo then
      return (U.mul ((F.neg.invPositive hF).mul
        ((X.invPositive hX).sub ((const (1 / 100)).mul X)))).dyadicHull 32
    else none
  else none

/-- The coarse panel used to bound the clamped comparison coefficient. -/
def coefficientPanel (i : Fin 8000) : Fin 8000 :=
  if i.val < 400 then ⟨400, by omega⟩
  else if 7600 ≤ i.val then ⟨7599, by omega⟩
  else i

/-- A signed enclosure of the comparison coefficient on a coarse paper panel. -/
def coefficientRange (i : Fin 8000) : Option RationalInterval :=
  weightedCurvatureRange (coefficientPanel i)

/-- Rational interval evaluation of the denominator-free comparison margin. -/
def marginRange (X F D U K : RationalInterval) : RationalInterval :=
  let X₂ := X.powNat 2
  let P := ((const 100).sub ((const (1 / 2)).mul X₂)).add
    ((const (3 / 1000)).mul (X.powNat 4))
  let R := (U.mul ((const 100).sub X₂)).add
    ((((const 100).mul X).mul K).mul F)
  (P.mul F.neg).sub ((D.neg.mul X₂).mul (R.powNat 2))

/-- The origin factor retains polynomial cancellation before interval evaluation. -/
def originFactorRange (i : Fin 8000) : RationalInterval :=
  (Nonlocal.Canonical.GramIntegration.ProfileCells.correctedCell i 0 (1 / 5)).dyadicHull 40

/-- The one-third right factor retains its vanishing endpoint value. -/
def rightFactorRange (i : Fin 8000) : RationalInterval :=
  (Nonlocal.Canonical.GramIntegration.ProfileCells.correctedCell i 10 (1 / 3)).dyadicHull 40

/-- Both finite-cell comparisons, restricted to the supports of their factors. -/
def marginCellCheck (j : ℕ) : Bool :=
  if hj : j < 8000 then
    if 1 ≤ j ∧ j < 7999 then
      let i : Fin 8000 := ⟨j, hj⟩
      match curvatureRange i, coefficientRange i with
      | some U, some K =>
        (if j < 4800 then
          decide (0 ≤ (marginRange (coordinateRange j) (valueRange j)
            (originFactorRange i) U K).lo) else true) &&
        (if 3200 ≤ j then
          decide (0 ≤ (marginRange (coordinateRange j) (valueRange j)
            (rightFactorRange i) U K).lo) else true)
      | _, _ => false
    else true
  else true

noncomputable section

/-- The weighted curvature range contains the value on every closed cell. -/
theorem weightedCurvatureRange_sound (i : Fin 8000) {K : RationalInterval}
    (hK : weightedCurvatureRange i = some K) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10)
    (hpanel : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    K.MemReal (deriv (deriv u₀) x * ψ x) := by
  obtain ⟨hX, hF, _, _⟩ := ranges_mem_actual i hx hpanel
  dsimp only [weightedCurvatureRange] at hK
  cases hU : curvatureRange i with
  | none => simp [hU] at hK
  | some U =>
    simp only [hU] at hK
    split at hK
    next hXp =>
      split at hK
      next hFp =>
        cases hK
        have h := dyadicHull_sound 32 (mul_sound (curvatureRange_sound i hU hx hpanel)
          (mul_sound (invPositive_sound hFp (neg_sound hF))
            (sub_sound (invPositive_sound hXp hX)
              (mul_sound (memReal_const (1 / 100)) hX))))
        norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h
        simpa only [derivativeEnergyWeight, inv_neg, one_div, one_mul,
          div_eq_mul_inv, mul_comm x, show (10 : ℝ) ^ 2 = 100 by norm_num] using h
      next => cases hK
    next => cases hK

/-- The signed interval calculation encloses the exact polynomial margin. -/
theorem marginRange_sound {X F D U K : RationalInterval} {x f d u k : ℝ}
    (hX : X.MemReal x) (hF : F.MemReal f) (hD : D.MemReal d)
    (hU : U.MemReal u) (hK : K.MemReal k) :
    (marginRange X F D U K).MemReal (Comparison.margin x f d u k) := by
  have hX₂ := powNat_sound hX 2
  have hP := add_sound (sub_sound (memReal_const 100)
    (mul_sound (memReal_const (1 / 2)) hX₂))
    (mul_sound (memReal_const (3 / 1000)) (powNat_sound hX 4))
  have hR := add_sound (mul_sound hU (sub_sound (memReal_const 100) hX₂))
    (mul_sound (mul_sound (mul_sound (memReal_const 100) hX) hK) hF)
  have h := sub_sound (mul_sound hP (neg_sound hF))
    (mul_sound (mul_sound (neg_sound hD) hX₂) (powNat_sound hR 2))
  change (marginRange X F D U K).MemReal _ at h
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] at h
  convert h using 1
  unfold Comparison.margin Comparison.kernelNumerator
  cas

/-- The origin correction is enclosed on the entire closed cell. -/
theorem originFactorRange_sound (i : Fin 8000) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10)
    (hpanel : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    (originFactorRange i).MemReal (originProfileFactor f₀ (deriv f₀) x) := by
  have h := dyadicHull_sound 40
    (Nonlocal.Canonical.GramIntegration.ProfileCells.correctedCell_sound i 0 (1 / 5)
      (by norm_num) (by norm_num) hx hpanel)
  simpa only [originFactorRange, originProfileFactor, Rat.cast_zero, Rat.cast_div,
    Rat.cast_one, Rat.cast_ofNat, sub_zero] using h

/-- The right correction is enclosed on the entire closed cell. -/
theorem rightFactorRange_sound (i : Fin 8000) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10)
    (hpanel : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    (rightFactorRange i).MemReal (rightProfileFactor 10 f₀ (deriv f₀) x) := by
  have h := dyadicHull_sound 40
    (Nonlocal.Canonical.GramIntegration.ProfileCells.correctedCell_sound i 10 (1 / 3)
      (by norm_num) (by norm_num) hx hpanel)
  simpa only [rightFactorRange, rightProfileFactor, Rat.cast_div,
    Rat.cast_one, Rat.cast_ofNat] using h

end

end DeGregorio.Stability.Refined.Canonical.Margins
