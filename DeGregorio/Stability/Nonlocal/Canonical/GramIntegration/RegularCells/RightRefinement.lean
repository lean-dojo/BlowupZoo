/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.Evaluation
public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Right.NormalizedInputs
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.Inputs

/-!
# Cancelling the right profile factor and proving its refined bounds

Removing the linear profile term before division preserves the quadratic
remainder on the final short panels. The resulting factor refines the earlier
tail-average range; its exact identities yield continuum enclosures for the
normalized weight, logarithmic derivative, and reserve.
-/

/-! ## Refined interval ranges -/

@[expose] public section

open CAS.Continuum RationalInterval

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.Refinement

open ReserveCells

local notation "C" => RationalInterval.const

/-- The normalized profile factor, with its linear part removed before division. -/
def remainderFactor (j : Fin 64) : RationalInterval :=
  compact (((C (2 / 3)).mul (inputs (Right.cellIndex j)).p).sub
    (divPositiveOrZero (ProfileCells.rightCell (Right.cellIndex j)) (Right.positiveDistance j)))

/-- Keep both the tail-average enclosure and the cancelled polynomial enclosure. -/
def factor (j : Fin 64) : RationalInterval :=
  let old := Right.factor j
  let fine := remainderFactor j
  if h : max old.lo fine.lo ≤ min old.hi fine.hi then old.intersect fine h else old

/-- The denominator after cancelling the weight's double pole. -/
def weightDenominator (j : Fin 64) : RationalInterval :=
  (((Right.coordinate j).powNat 3).mul ((Right.coordinate j).add (C 10))).mul (factor j)

/-- Refined enclosure of `(10-x)^2 φ`. -/
def scaledWeight (j : Fin 64) : RationalInterval :=
  compact (divPositiveOrZero (Right.numerator j) (weightDenominator j))

/-- Refined logarithmic derivative after removing its endpoint pole. -/
def scaledLogarithm (j : Fin 64) : RationalInterval :=
  compact ((((divPositiveOrZero ((Right.distance j).mul (Right.numeratorDerivative j))
    (Right.numerator j)).sub (divPositiveOrZero ((C 3).mul (Right.distance j))
      (Right.coordinate j))).sub
        (divPositiveOrZero ((C 2).mul (Right.coordinate j)) ((Right.coordinate j).add (C 10)))).sub
          (divPositiveOrZero (Right.factorDerivative j) (factor j)))

/-- The same endpoint transport estimate with the refined logarithmic derivative. -/
def damping (j : Fin 64) : RationalInterval :=
  compact (((C (3 / 2)).mul
    (normalization.add (Convolution.closedFirstCell (Right.cellIndex j)))).add
      (((C (1 / 2)).mul (normalization.add (Right.velocityTail j.val))).mul
        (scaledLogarithm j)))

/-- All nonlocal interaction terms evaluated against the refined weight. -/
def interaction (j : Fin 64) : RationalInterval :=
  compact ((divPositiveOrZero (Right.scaledKernelTerms j) (scaledWeight j)).add
    ((((C (625 / 126)).mul ((Right.distance j).powNat 2)).mul
      ((inputs (Right.cellIndex j)).p.powNat 2)).mul (scaledWeight j)))

/-- Refined reserve with the paper's fixed loss unchanged. -/
def reserve (j : Fin 64) : RationalInterval :=
  compact (((damping j).neg.sub (interaction j)).sub (C (3 / 10)))

/-- The finite positivity checks introduced by the refined factor. -/
def Valid (j : Fin 64) : Prop :=
  0 < (Right.positiveDistance j).lo ∧ 0 < (factor j).lo ∧
    0 < (weightDenominator j).lo ∧ 0 < (scaledWeight j).lo

instance (j : Fin 64) : Decidable (Valid j) := by
  unfold Valid
  infer_instance

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.Refinement

end

/-! ## Continuum soundness -/

@[expose] public section

noncomputable section

open Set CAS.Continuum RationalInterval
open DeGregorio.Profiles DeGregorio.Certificates.Residual
open DeGregorio.Profiles.NonlinearWeightBounds
open _root_.DeGregorio.LinearStability

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.Refinement

open ReserveCells

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10
local notation "H" => profileCombination 10 originCutoff rightCutoff f₀ (deriv f₀)
local notation "φ" => energyWeight 10 (1 / 200) (1 / 250)
  originCutoff rightCutoff f₀ (deriv f₀)
local notation "R₀" => interactionReserve 10 c₀ c₀ u₀ (deriv u₀) (deriv f₀)
  originCutoff rightCutoff φ (deriv φ)

/-- The quadratic remainder gives the normalized factor throughout the closed cell. -/
private theorem remainderFactor_mem {j : Fin 64} (hd : 0 < (Right.positiveDistance j).lo)
    {x : ℝ} (hx : (Right.coordinate j).MemReal x) (hx10 : x < 10) :
    (remainderFactor j).MemReal (f₀ x / (x - 10) - deriv f₀ x / 3) := by
  have hr := Right.cell_mem_right j hx hx10
  have hs : x ∈ Ioo (0 : ℝ) 10 := ⟨by linarith [hr.1], hx10⟩
  have h := compact_sound (sub_sound
    (mul_sound (memReal_const (2 / 3)) (inputs_jets_sound (Right.cellIndex j) hs hx).2.1)
    (divPositiveOrZero_sound hd
      (ProfileCells.rightCell_sound (Right.cellIndex j) hs (mem_panel hx))
      (Right.positiveDistance_mem j hx)))
  change (remainderFactor j).MemReal _ at h
  convert h using 1
  norm_num only [Rat.cast_div, Rat.cast_ofNat]
  generalize f₀ x = f, deriv f₀ x = p
  cas using (sub_pos.mpr hx10).ne'

/-- Intersecting two sound enclosures preserves the normalized factor. -/
private theorem factor_mem {j : Fin 64} (hv : Valid j) {x : ℝ}
    (hx : (Right.coordinate j).MemReal x) (hx10 : x < 10) :
    (factor j).MemReal (f₀ x / (x - 10) - deriv f₀ x / 3) := by
  unfold factor
  dsimp only
  split
  next h =>
    exact intersect_sound h (Right.factor_mem j hx hx10)
      (remainderFactor_mem hv.1 hx hx10)
  next _ => exact Right.factor_mem j hx hx10

/-- The refined factor encloses the weight with its double pole cancelled. -/
theorem scaledWeight_mem {j : Fin 64} (hv : Valid j) {x : ℝ}
    (hx : (Right.coordinate j).MemReal x) (hx10 : x < 10) :
    (scaledWeight j).MemReal ((10 - x) ^ 2 * φ x) := by
  have h := compact_sound (divPositiveOrZero_sound hv.2.2.1 (Right.numerator_mem j hx)
    (mul_sound (mul_sound (powNat_sound hx 3) (add_sound hx (memReal_const 10)))
      (factor_mem hv hx hx10)))
  change (scaledWeight j).MemReal _ at h
  convert h using 1
  have hr := Right.cell_mem_right j hx hx10
  have hs : x ∈ Ioo (0 : ℝ) 10 := ⟨by linarith [hr.1], hx10⟩
  rw [energyWeight_exactSlopes_eq_kernel_quotient hs, Right.profileCombination_eq hr]
  norm_num only [Rat.cast_ofNat]
  have hx0 : x ≠ 0 := by linarith [hr.1]
  have hxp : x + 10 ≠ 0 := by linarith [hr.1]
  have ha := ((Rat.cast_pos.mpr hv.2.1).trans_le (factor_mem hv hx hx10).1).ne'
  simpa only [sub_sq_comm 10 x, Comparison.kernelNumerator] using
    Right.scaledWeight_cancel x _ _ hx0 (sub_ne_zero.mpr hx10.ne) hxp ha

/-- The refined factor also controls the logarithmic derivative with its pole cancelled. -/
private theorem scaledLogarithm_mem {j : Fin 64} (hv : Valid j) {x : ℝ}
    (hx : (Right.coordinate j).MemReal x) (hx10 : x < 10) :
    (scaledLogarithm j).MemReal ((x - 10) * deriv φ x / φ x) := by
  obtain ⟨_, hn, hc, hp, _, _, _, _⟩ := (Right.checked j).1
  have h := compact_sound (sub_sound (sub_sound (sub_sound
    (divPositiveOrZero_sound hn
      (mul_sound (Right.distance_mem j hx) (Right.numeratorDerivative_mem j hx))
      (Right.numerator_mem j hx))
    (divPositiveOrZero_sound hc (mul_sound (memReal_const 3) (Right.distance_mem j hx)) hx))
    (divPositiveOrZero_sound hp (mul_sound (memReal_const 2) hx) (add_sound hx (memReal_const 10))))
    (divPositiveOrZero_sound hv.2.1 (Right.factorDerivative_mem j hx hx10)
      (factor_mem hv hx hx10)))
  change (scaledLogarithm j).MemReal _ at h
  convert h using 1
  have hr := Right.cell_mem_right j hx hx10
  have hs : x ∈ Ioo (0 : ℝ) 10 := ⟨by linarith [hr.1], hx10⟩
  rw [mul_div_assoc, logDeriv_energyWeight_eq hs, Right.profileCombination_eq hr]
  norm_num only [Rat.cast_ofNat]
  have hx0 : x ≠ 0 := by linarith [hr.1]
  have hxp : x + 10 ≠ 0 := by linarith [hr.1]
  have hn0 := ((Rat.cast_pos.mpr hn).trans_le (Right.numerator_mem j hx).1).ne'
  have ha := ((Rat.cast_pos.mpr hv.2.1).trans_le (factor_mem hv hx hx10).1).ne'
  exact Right.logDeriv_cancel _ _ _ _ _ hx0 (sub_ne_zero.mpr hx10.ne) hxp hn0 ha

/-- The refined damping estimate still uses the exact endpoint normalization. -/
private theorem damping_mem {j : Fin 64} (hv : Valid j) {x : ℝ}
    (hx : (Right.coordinate j).MemReal x) (hx10 : x < 10) :
    (damping j).MemReal (dampingCoefficient c₀ c₀ u₀ (deriv u₀) φ (deriv φ) x) := by
  have h := compact_sound (add_sound (mul_sound (memReal_const (3 / 2))
    (add_sound normalization_sound (Convolution.closedFirstCell_sound (Right.cellIndex j) hx)))
    (mul_sound (mul_sound (memReal_const (1 / 2))
      (add_sound normalization_sound
        (Right.velocity_div_mem j (Right.cell_mem_tail j hx hx10))))
      (scaledLogarithm_mem hv hx hx10)))
  change (damping j).MemReal _ at h
  convert h using 1
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one]
  have hφ : φ x ≠ 0 := (mul_ne_zero_iff.mp
    ((Rat.cast_pos.mpr hv.2.2.2).trans_le (scaledWeight_mem hv hx hx10).1).ne').2
  have htφ := mul_ne_zero (sub_ne_zero.mpr hx10.ne) hφ
  unfold dampingCoefficient transportWeightDerivative transportProfile
  cas using htφ

/-- The interaction estimate retains both multipliers and all three kernels. -/
private theorem interaction_mem {j : Fin 64} (hv : Valid j) {x : ℝ}
    (hx : (Right.coordinate j).MemReal x) (hx10 : x < 10) :
    (interaction j).MemReal
      (interiorInteractionCoefficient 10 (deriv f₀) originCutoff rightCutoff φ x) := by
  have hr := Right.cell_mem_right j hx hx10
  have hs : x ∈ Ioo (0 : ℝ) 10 := ⟨by linarith [hr.1], hx10⟩
  have h := compact_sound (add_sound
    (divPositiveOrZero_sound hv.2.2.2 (Right.scaledKernelTerms_mem j hx)
      (scaledWeight_mem hv hx hx10))
    (mul_sound (mul_sound
      (mul_sound (memReal_const (625 / 126)) (powNat_sound (Right.distance_mem j hx) 2))
      (powNat_sound (inputs_jets_sound (Right.cellIndex j) hs hx).2.1 2))
      (scaledWeight_mem hv hx hx10)))
  change (interaction j).MemReal _ at h
  convert h using 1
  unfold interiorInteractionCoefficient
  rw [rightCutoff, originCutoff_eq_zero hr.1]
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one]
  cas using (sub_ne_zero.mpr hx10.ne)

/-- The complete refined range encloses the canonical reserve. -/
theorem reserve_mem {j : Fin 64} (hv : Valid j) {x : ℝ}
    (hx : (Right.coordinate j).MemReal x) (hx10 : x < 10) :
    (reserve j).MemReal (R₀ x) := by
  have h := compact_sound (sub_sound
    (sub_sound (neg_sound (damping_mem hv hx hx10)) (interaction_mem hv hx hx10))
    (memReal_const (3 / 10)))
  change (reserve j).MemReal _ at h
  simpa only [interactionReserve, Rat.cast_div, Rat.cast_ofNat] using h

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.Refinement

end
end
