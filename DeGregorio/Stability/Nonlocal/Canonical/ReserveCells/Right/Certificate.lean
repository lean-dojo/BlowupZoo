/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Right.Data
public import CAS.CEGA
public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Right.Bounds
public import DeGregorio.Profiles.NonlinearWeightBounds.Spatial
public import DeGregorio.LinearStability.Coercivity
public meta import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Right.Data

/-!
# Rational reserve evaluation at the support endpoint

Writing `t = x - 10`, we evaluate `t² φ` and `t φ'/φ`. The tail quotients
supply the common zero of the profile and the transport velocity. All
denominators in these normalized expressions stay positive on the closed
cells, including the last one.
-/

@[expose] public section

open CAS.Continuum RationalInterval

namespace DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Right

local notation "C" => RationalInterval.const

/-- A closed cell in the right collar. -/
def coordinate (j : Fin 64) : RationalInterval := (inputs (cellIndex j)).x

/-- Signed distance from the support endpoint. -/
def distance (j : Fin 64) : RationalInterval := (coordinate j).sub (C 10)

/-- The right profile factor divided by `x - 10`. -/
def factor (j : Fin 64) : RationalInterval :=
  (profileTail j.val).sub ((C (1 / 3)).mul (inputs (cellIndex j)).p)

/-- Derivative of the right profile factor. -/
def factorDerivative (j : Fin 64) : RationalInterval :=
  ((C (2 / 3)).mul (inputs (cellIndex j)).p).sub
    (((C (1 / 3)).mul (distance j)).mul (inputs (cellIndex j)).q)

/-- Polynomial numerator shared by both endpoint descriptions of the weight. -/
def numerator (j : Fin 64) : RationalInterval :=
  ((C 100).sub ((C (1 / 2)).mul ((coordinate j).powNat 2))).add
    ((C (3 / 1000)).mul ((coordinate j).powNat 4))

/-- Derivative of the weight numerator. -/
def numeratorDerivative (j : Fin 64) : RationalInterval :=
  (coordinate j).neg.add ((C (3 / 250)).mul ((coordinate j).powNat 3))

/-- The weight after removing its double pole at ten. -/
def scaledWeight (j : Fin 64) : RationalInterval :=
  divPositiveOrZero (numerator j)
    ((((coordinate j).powNat 3).mul ((coordinate j).add (C 10))).mul (factor j))

/-- Logarithmic derivative after removing its simple pole. -/
def scaledLogarithm (j : Fin 64) : RationalInterval :=
  (((divPositiveOrZero ((distance j).mul (numeratorDerivative j)) (numerator j)).sub
    (divPositiveOrZero ((C 3).mul (distance j)) (coordinate j))).sub
    (divPositiveOrZero ((C 2).mul (coordinate j)) ((coordinate j).add (C 10)))).sub
      (divPositiveOrZero (factorDerivative j) (factor j))

/-- Damping computed with the normalized transport. -/
def damping (j : Fin 64) : RationalInterval :=
  ((C (3 / 2)).mul
    (normalization.add (Convolution.closedFirstCell (cellIndex j)))).add
      (((C (1 / 2)).mul (normalization.add (velocityTail j.val))).mul (scaledLogarithm j))

/-- The three nonlocal kernels multiplied by the squared endpoint distance. -/
def scaledKernelTerms (j : Fin 64) : RationalInterval :=
  ((divPositiveOrZero ((C (1 / 6)).mul ((distance j).powNat 2))
    ((coordinate j).powNat 4)).add (C (7 / 1250))).add
      (divPositiveOrZero ((C (7 / 1250)).mul ((distance j).powNat 2))
        (((coordinate j).add (C 10)).powNat 2))

/-- Interaction with all endpoint powers canceled. -/
def interaction (j : Fin 64) : RationalInterval :=
  (divPositiveOrZero (scaledKernelTerms j) (scaledWeight j)).add
    ((((C (625 / 126)).mul ((distance j).powNat 2)).mul
      ((inputs (cellIndex j)).p.powNat 2)).mul (scaledWeight j))

/-- Remaining reserve on a closed cell after desingularization. -/
def reserve (j : Fin 64) : RationalInterval :=
  ((damping j).neg.sub (interaction j)).sub (C (3 / 10))

/-- Strict denominator conditions required for the rational interval divisions. -/
def Valid (j : Fin 64) : Prop :=
  0 < ((((coordinate j).powNat 3).mul ((coordinate j).add (C 10))).mul (factor j)).lo ∧
    0 < (numerator j).lo ∧ 0 < (coordinate j).lo ∧
    0 < ((coordinate j).add (C 10)).lo ∧ 0 < (factor j).lo ∧
    0 < ((coordinate j).powNat 4).lo ∧
    0 < (((coordinate j).add (C 10)).powNat 2).lo ∧ 0 < (scaledWeight j).lo

instance (j : Fin 64) : Decidable (Valid j) := by
  unfold Valid
  infer_instance

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Right
end

/-!
# Finite checks of the normalized right-collar reserve

All sixty-four cells admit the same positive reserve floor, `1/100`.
The check includes every denominator condition used in the soundness proof.
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Right

/-- Exact rational arithmetic certifies the reserve and all its denominators. -/
theorem checked (j : Fin 64) : Valid j ∧ 1 / 100 < (reserve j).lo := by
  have h : ∀ k : Fin 64, Valid k ∧ 1 / 100 < (reserve k).lo := by cega [fast]
  exact h j

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Right
end

/-!
# Soundness of the normalized right-collar weight

The closed-cell ranges enclose the weight after multiplication by the squared
endpoint distance. They apply up to the last cell; their soundness assertions
exclude ten, where the original weight has a pole.
-/

@[expose] public section

noncomputable section

open Set CAS.Continuum RationalInterval
open DeGregorio.Profiles DeGregorio.Certificates.Residual
open DeGregorio.Profiles.NonlinearWeightBounds
open _root_.DeGregorio.LinearStability

namespace DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Right

local notation "f₀" => interpolatedProfile exactSlopes
local notation "H" => profileCombination 10 originCutoff rightCutoff f₀ (deriv f₀)
local notation "φ" => energyWeight 10 (1 / 200) (1 / 250)
  originCutoff rightCutoff f₀ (deriv f₀)
local notation "N" => Comparison.kernelNumerator

/-- A punctured right-collar cell is contained in its derivative tail. -/
theorem cell_mem_tail (j : Fin 64) {x : ℝ}
    (hx : (coordinate j).MemReal x) (hx10 : x < 10) :
    x ∈ Ico (((7936 + j.val : ℕ) : ℝ) / 800) 10 := by
  refine ⟨?_, hx10⟩
  simpa [coordinate, inputs, referencePanelCell, panelLeftQ, cellIndex] using hx.1

/-- All collar cells lie in the region where the right cutoff equals one. -/
theorem cell_mem_right (j : Fin 64) {x : ℝ}
    (hx : (coordinate j).MemReal x) (hx10 : x < 10) : x ∈ Ico (6 : ℝ) 10 := by
  have h := (cell_mem_tail j hx hx10).1
  have hj : (0 : ℝ) ≤ (j.val : ℝ) := by positivity
  norm_num only [Nat.cast_add, Nat.cast_ofNat] at h
  exact ⟨by linarith, hx10⟩

/-- The signed endpoint distance belongs to the corresponding interval. -/
theorem distance_mem (j : Fin 64) {x : ℝ} (hx : (coordinate j).MemReal x) :
    (distance j).MemReal (x - 10) := by
  simpa [distance] using sub_sound hx (memReal_const 10)

/-- The profile factor loses its common endpoint zero before evaluation. -/
theorem factor_mem (j : Fin 64) {x : ℝ} (hx : (coordinate j).MemReal x)
    (hx10 : x < 10) :
    (factor j).MemReal (f₀ x / (x - 10) - deriv f₀ x / 3) := by
  have hs : x ∈ Ioo (0 : ℝ) 10 := ⟨by linarith [(cell_mem_right j hx hx10).1], hx10⟩
  simpa [factor, div_eq_mul_inv, mul_comm] using
    sub_sound (profile_div_mem j (cell_mem_tail j hx hx10))
      (mul_sound (memReal_const (1 / 3)) (inputs_jets_sound (cellIndex j) hs hx).2.1)

/-- The factor derivative retains the exact second spline derivative. -/
theorem factorDerivative_mem (j : Fin 64) {x : ℝ} (hx : (coordinate j).MemReal x)
    (hx10 : x < 10) : (factorDerivative j).MemReal (deriv H x) := by
  have hs : x ∈ Ioo (0 : ℝ) 10 := ⟨by linarith [(cell_mem_right j hx hx10).1], hx10⟩
  obtain ⟨-, hp, hq⟩ := inputs_jets_sound (cellIndex j) hs hx
  have h := sub_sound (mul_sound (memReal_const (2 / 3)) hp)
    (mul_sound (mul_sound (memReal_const (1 / 3)) (distance_mem j hx)) hq)
  change (factorDerivative j).MemReal _ at h
  convert h using 1
  have hx6 := (cell_mem_right j hx hx10).1
  rw [deriv_profileCombination_eq hs, originCutoff_eq_zero hx6,
    deriv_originCutoff_eq_zero_of_ge hx6]
  norm_num
  ring

/-- The exact polynomial numerator belongs to its cell range. -/
theorem numerator_mem (j : Fin 64) {x : ℝ} (hx : (coordinate j).MemReal x) :
    (numerator j).MemReal (N x) := by
  have h := add_sound (sub_sound (memReal_const 100)
    (mul_sound (memReal_const (1 / 2)) (powNat_sound hx 2)))
    (mul_sound (memReal_const (3 / 1000)) (powNat_sound hx 4))
  change (numerator j).MemReal _ at h
  convert h using 1
  norm_num [Comparison.kernelNumerator]
  ring

/-- Cell range for the derivative of the polynomial numerator. -/
theorem numeratorDerivative_mem (j : Fin 64) {x : ℝ} (hx : (coordinate j).MemReal x) :
    (numeratorDerivative j).MemReal (-x + 3 * x ^ 3 / 250) := by
  have h := add_sound (neg_sound hx)
    (mul_sound (memReal_const (3 / 250)) (powNat_sound hx 3))
  change (numeratorDerivative j).MemReal _ at h
  convert h using 1
  norm_num
  ring

/-- On `[6, 10)` the profile combination factors through the distance to the right endpoint. -/
theorem profileCombination_eq {x : ℝ} (hx : x ∈ Ico (6 : ℝ) 10) :
    H x = (x - 10) * (f₀ x / (x - 10) - deriv f₀ x / 3) := by
  have hxt : x - 10 ≠ 0 := sub_ne_zero.mpr hx.2.ne
  simp only [profileCombination, originProfileFactor, rightProfileFactor,
    rightCutoff, originCutoff_eq_zero hx.1]
  cas

/-- Clearing the double zero of the scaled weight at the right endpoint. -/
theorem scaledWeight_cancel (x n a : ℝ) (hx : x ≠ 0) (ht : x - 10 ≠ 0)
    (hp : x + 10 ≠ 0) (ha : a ≠ 0) :
    (x - 10) ^ 2 * (-n / (x ^ 3 * (100 - x ^ 2) * ((x - 10) * a))) =
      n / (x ^ 3 * (x + 10) * a) := by
  have hg : 100 - x ^ 2 ≠ 0 := by
    have he : 100 - x ^ 2 = -((x - 10) * (x + 10)) := by cas
    rw [he]
    exact neg_ne_zero.mpr (mul_ne_zero ht hp)
  have hd := mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hx) hg) (mul_ne_zero ht ha)
  have hd' := mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hx) hp) ha
  cas using And.intro hd hd'

/-- The checked cell interval encloses `(x - 10)² φ`. -/
private theorem scaledWeight_signed_mem (j : Fin 64) {x : ℝ} (hx : (coordinate j).MemReal x)
    (hx10 : x < 10) : (scaledWeight j).MemReal ((x - 10) ^ 2 * φ x) := by
  have h := divPositiveOrZero_sound (checked j).1.1 (numerator_mem j hx)
    (mul_sound (mul_sound (powNat_sound hx 3)
      (add_sound hx (memReal_const 10))) (factor_mem j hx hx10))
  change (scaledWeight j).MemReal _ at h
  convert h using 1
  have hr := cell_mem_right j hx hx10
  have hx0 : x ≠ 0 := ne_of_gt (by linarith [hr.1])
  have hxp : x + 10 ≠ 0 := ne_of_gt (by linarith [hr.1])
  have ha := ((Rat.cast_pos.mpr (checked j).1.2.2.2.2.1).trans_le
    (factor_mem j hx hx10).1).ne'
  rw [energyWeight_exactSlopes_eq_kernel_quotient ⟨by linarith [hr.1], hx10⟩,
    profileCombination_eq hr]
  norm_num only [Rat.cast_ofNat]
  exact scaledWeight_cancel _ _ _ hx0 (sub_ne_zero.mpr hx10.ne) hxp ha

/-- The normalized weight range in the positive-distance convention used for integration. -/
theorem scaledWeight_mem (j : Fin 64) {x : ℝ} (hx : (coordinate j).MemReal x)
    (hx10 : x < 10) : (scaledWeight j).MemReal ((10 - x) ^ 2 * φ x) := by
  simpa only [sub_sq_comm 10 x] using scaledWeight_signed_mem j hx hx10

/-- Clearing the simple zero of the scaled logarithmic derivative at the right endpoint. -/
theorem logDeriv_cancel (x nx n h a : ℝ)
    (hx : x ≠ 0) (ht : x - 10 ≠ 0) (hp : x + 10 ≠ 0) (hn : n ≠ 0) (ha : a ≠ 0) :
    (x - 10) * (nx / n - 3 / x + 2 * x / (100 - x ^ 2) - h / ((x - 10) * a)) =
      (x - 10) * nx / n - 3 * (x - 10) / x - 2 * x / (x + 10) - h / a := by
  have hg : 100 - x ^ 2 ≠ 0 := by
    have he : 100 - x ^ 2 = -((x - 10) * (x + 10)) := by cas
    rw [he]
    exact neg_ne_zero.mpr (mul_ne_zero ht hp)
  have hta := mul_ne_zero ht ha
  cas using And.intro hg hta

/-- The normalized logarithmic derivative has a finite range on each endpoint cell. -/
theorem scaledLogarithm_mem (j : Fin 64) {x : ℝ} (hx : (coordinate j).MemReal x)
    (hx10 : x < 10) :
    (scaledLogarithm j).MemReal ((x - 10) * deriv φ x / φ x) := by
  obtain ⟨_, hn, hc, hp, hf, _, _, _⟩ := (checked j).1
  have h := sub_sound (sub_sound (sub_sound
    (divPositiveOrZero_sound hn (mul_sound (distance_mem j hx) (numeratorDerivative_mem j hx))
      (numerator_mem j hx))
    (divPositiveOrZero_sound hc (mul_sound (memReal_const 3) (distance_mem j hx)) hx))
    (divPositiveOrZero_sound hp (mul_sound (memReal_const 2) hx)
      (add_sound hx (memReal_const 10))))
    (divPositiveOrZero_sound hf (factorDerivative_mem j hx hx10) (factor_mem j hx hx10))
  change (scaledLogarithm j).MemReal _ at h
  convert h using 1
  have hr := cell_mem_right j hx hx10
  have hx0 : x ≠ 0 := ne_of_gt (by linarith [hr.1])
  have hxp : x + 10 ≠ 0 := ne_of_gt (by linarith [hr.1])
  have hn0 := ((Rat.cast_pos.mpr hn).trans_le (numerator_mem j hx).1).ne'
  have ha := ((Rat.cast_pos.mpr hf).trans_le (factor_mem j hx hx10).1).ne'
  rw [mul_div_assoc, logDeriv_energyWeight_eq ⟨by linarith [hr.1], hx10⟩, profileCombination_eq hr]
  norm_num only [Rat.cast_ofNat]
  exact logDeriv_cancel _ _ _ _ _ hx0 (sub_ne_zero.mpr hx10.ne) hxp hn0 ha

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Right
end
end

/-!
# Certified reserve ranges throughout the right collar

Each interval encloses the canonical reserve on its closed cell below
ten. The numerical check leaves more than `1/100` on every cell. The ranges
also retain the information needed to integrate the signed Gram entries.
-/

@[expose] public section

noncomputable section

open Set CAS.Continuum RationalInterval
open DeGregorio.Profiles
open _root_.DeGregorio.LinearStability

namespace DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Right

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10
local notation "φ" => energyWeight 10 (1 / 200) (1 / 250)
  originCutoff rightCutoff f₀ (deriv f₀)
local notation "D₀" => dampingCoefficient c₀ c₀ u₀ (deriv u₀) φ (deriv φ)
local notation "A₀" =>
  interiorInteractionCoefficient 10 (deriv f₀) originCutoff rightCutoff φ
local notation "R₀" => interactionReserve 10 c₀ c₀ u₀ (deriv u₀) (deriv f₀)
  originCutoff rightCutoff φ (deriv φ)

/-- Damping enclosure, with the endpoint transport zero canceled exactly. -/
theorem damping_mem (j : Fin 64) {x : ℝ} (hx : (coordinate j).MemReal x)
    (hx10 : x < 10) : (damping j).MemReal (D₀ x) := by
  have h := add_sound
    (mul_sound (memReal_const (3 / 2))
      (add_sound normalization_sound (Convolution.closedFirstCell_sound (cellIndex j) hx)))
    (mul_sound (mul_sound (memReal_const (1 / 2))
      (add_sound normalization_sound (velocity_div_mem j (cell_mem_tail j hx hx10))))
      (scaledLogarithm_mem j hx hx10))
  change (damping j).MemReal _ at h
  convert h using 1
  have ht : x - 10 ≠ 0 := sub_ne_zero.mpr hx10.ne
  have hφ : φ x ≠ 0 := (mul_ne_zero_iff.mp
    ((Rat.cast_pos.mpr (checked j).1.2.2.2.2.2.2.2).trans_le
      (scaledWeight_signed_mem j hx hx10).1).ne').2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one]
  unfold dampingCoefficient transportWeightDerivative transportProfile
  cas

/-- All three nonlocal kernels remain in the normalized calculation. -/
theorem scaledKernelTerms_mem (j : Fin 64) {x : ℝ} (hx : (coordinate j).MemReal x) :
    (scaledKernelTerms j).MemReal
      ((1 / 6 : ℝ) * (x - 10) ^ 2 / x ^ 4 + (7 / 1250 : ℝ) +
        (7 / 1250 : ℝ) * (x - 10) ^ 2 / (x + 10) ^ 2) := by
  obtain ⟨_, _, _, _, _, hc, hp, _⟩ := (checked j).1
  have h := add_sound (add_sound
    (divPositiveOrZero_sound hc (mul_sound (memReal_const (1 / 6))
      (powNat_sound (distance_mem j hx) 2)) (powNat_sound hx 4))
    (memReal_const (7 / 1250)))
    (divPositiveOrZero_sound hp (mul_sound (memReal_const (7 / 1250))
      (powNat_sound (distance_mem j hx) 2))
      (powNat_sound (add_sound hx (memReal_const 10)) 2))
  change (scaledKernelTerms j).MemReal _ at h
  convert h using 1
  norm_num

/-- The interaction range contains the full canonical coefficient. -/
theorem interaction_mem (j : Fin 64) {x : ℝ} (hx : (coordinate j).MemReal x)
    (hx10 : x < 10) : (interaction j).MemReal (A₀ x) := by
  have hr := cell_mem_right j hx hx10
  have hs : x ∈ Ioo (0 : ℝ) 10 := ⟨by linarith [hr.1], hx10⟩
  have h := add_sound
    (divPositiveOrZero_sound (checked j).1.2.2.2.2.2.2.2
      (scaledKernelTerms_mem j hx) (scaledWeight_signed_mem j hx hx10))
    (mul_sound (mul_sound
      (mul_sound (memReal_const (625 / 126)) (powNat_sound (distance_mem j hx) 2))
      (powNat_sound (inputs_jets_sound (cellIndex j) hs hx).2.1 2))
      (scaledWeight_signed_mem j hx hx10))
  change (interaction j).MemReal _ at h
  convert h using 1
  have ht : x - 10 ≠ 0 := sub_ne_zero.mpr hx10.ne
  unfold interiorInteractionCoefficient
  rw [rightCutoff, originCutoff_eq_zero hr.1]
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one]
  cas

/-- Soundness of the complete normalized reserve interval on each collar cell. -/
theorem reserve_mem (j : Fin 64) {x : ℝ} (hx : (coordinate j).MemReal x)
    (hx10 : x < 10) : (reserve j).MemReal (R₀ x) := by
  have h := sub_sound
    (sub_sound (neg_sound (damping_mem j hx hx10)) (interaction_mem j hx hx10))
    (memReal_const (3 / 10))
  change (reserve j).MemReal _ at h
  simpa only [interactionReserve, Rat.cast_div, Rat.cast_ofNat] using h

/-- A common positive reserve floor for all sixty-four normalized cells. -/
theorem one_hundredth_lt_reserve (j : Fin 64) {x : ℝ}
    (hx : (coordinate j).MemReal x) (hx10 : x < 10) : (1 / 100 : ℝ) < R₀ x := by
  have h := (Rat.cast_lt.mpr (checked j).2).trans_le (reserve_mem j hx hx10).1
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h
  exact h

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Right
end
end
