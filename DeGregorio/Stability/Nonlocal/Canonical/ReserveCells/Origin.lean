/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Cover
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import CAS.CEGA
public meta import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Cover
public meta import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import DeGregorio.Profiles.NonlinearWeightBounds.Spatial
public import DeGregorio.LinearStability.Coercivity
public meta import CAS.CEGA

/-!
# Explicit canonical bounds on the origin collar

Sixteen closed cells give derivative bounds up to `1/50`. The mean value
theorem transfers them to the two quotients by `x`, using the exact zero
values at the origin. These quotients preserve the transport and weight
cancellations in the reserve.
-/

@[expose] public section

noncomputable section

open Set CAS.Continuum RationalInterval
open DeGregorio.Profiles DeGregorio.Certificates.Residual
open DeGregorio.Profiles.NonlinearWeightBounds

namespace DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Origin

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes

/-- Spatial collar, including its limiting endpoint. -/
def coordinate : RationalInterval := ⟨⟨0, 1 / 50⟩, by norm_num⟩

/-- Enclosure of the first profile derivative and of the profile divided by `x`. -/
def profileSlope : RationalInterval := ⟨⟨-101 / 100, -99 / 100⟩, by norm_num⟩

/-- Enclosure of the second profile derivative on the collar. -/
def profileCurvature : RationalInterval := ⟨⟨-1, 1⟩, by norm_num⟩

/-- Enclosure of the first velocity derivative and of velocity divided by `x`. -/
def velocitySlope : RationalInterval := ⟨⟨7 / 2, 37 / 10⟩, by norm_num⟩

/-- All sixteen whole-cell derivative enclosures fit inside the stated ranges. -/
private theorem checked : ∀ j : Fin 16,
    let i : Fin 8000 := ⟨j.val, by omega⟩
    profileSlope.lo ≤ (inputs i).p.lo ∧ (inputs i).p.hi ≤ profileSlope.hi ∧
      profileCurvature.lo ≤ (inputs i).q.lo ∧
      (inputs i).q.hi ≤ profileCurvature.hi ∧
      velocitySlope.lo ≤ (inputs i).v.lo ∧ (inputs i).v.hi ≤ velocitySlope.hi := by
  cega [fast]

/-- Canonical derivatives satisfy the checked bounds throughout the explicit collar. -/
private theorem derivatives_mem {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 50)) :
    profileSlope.MemReal (deriv f₀ x) ∧
      profileCurvature.MemReal (deriv (deriv f₀) x) ∧
      velocitySlope.MemReal (deriv u₀ x) := by
  have hblock : x ∈ Icc (((0 : ℕ) : ℝ) / 800) (((0 + 16 : ℕ) : ℝ) / 800) := by
    norm_num
    exact ⟨hx.1.le, hx.2⟩
  obtain ⟨i, _, hi, hcell⟩ :=
    exists_cell_mem_block (base := 0) (count := 16) (by norm_num) (by norm_num) hblock
  have hcheck := checked ⟨i.val, hi⟩
  obtain ⟨-, hp, hq⟩ := inputs_jets_sound i ⟨hx.1, by linarith [hx.2]⟩ hcell
  exact ⟨memReal_of_bounds hcheck.1 hcheck.2.1 hp,
    memReal_of_bounds hcheck.2.2.1 hcheck.2.2.2.1 hq,
    memReal_of_bounds hcheck.2.2.2.2.1 hcheck.2.2.2.2.2
      (Convolution.firstCell_sound i (by omega) hcell)⟩

/-- The mean value theorem gives the profile quotient without a singular interval division. -/
private theorem profile_div_mem {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 50)) :
    profileSlope.MemReal (f₀ x / x) := by
  have hs : Icc 0 x ⊆ Ioo (-10 : ℝ) 10 := by
    intro y hy
    constructor <;> linarith [hy.1, hy.2, hx.2]
  have hreg := contDiffOn_two_interpolatedProfile_exactSlopes
  obtain ⟨y, hy, he⟩ := exists_deriv_eq_slope f₀ hx.1
    (hreg.continuousOn.mono hs)
    ((hreg.differentiableOn (by norm_num)).mono
      (Ioo_subset_Icc_self.trans hs))
  have h := (derivatives_mem ⟨hy.1, hy.2.le.trans hx.2⟩).1
  simpa only [he, (odd_interpolatedProfile exactSlopes).map_zero, sub_zero] using h

/-- The same argument bounds normalized velocity using its exact value at zero. -/
private theorem velocity_div_mem {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 50)) :
    velocitySlope.MemReal (u₀ x / x) := by
  obtain ⟨y, hy, he⟩ := exists_deriv_eq_slope u₀ hx.1
    (contDiff_one_interpolatedVelocity exactSlopes).continuous.continuousOn
    (fun z _ ↦
      (hasDerivAt_interpolatedVelocity exactSlopes z).differentiableAt.differentiableWithinAt)
  have h := (derivatives_mem ⟨hy.1, hy.2.le.trans hx.2⟩).2.2
  simpa only [he, interpolatedVelocity_zero, sub_zero] using h

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Origin
end
end

/-!
# Rational reserve evaluation after origin cancellation

The weight is evaluated as `x⁴ φ`, its logarithmic derivative as `x φ'/φ`,
and transport as `c + u/x`. All interval denominators stay positive on the
closed collar, even at the origin. Soundness on the punctured collar is
proved separately from the finite arithmetic check.
-/

@[expose] public section

open CAS.Continuum RationalInterval

namespace DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Origin

local notation "C" => RationalInterval.const

/-- The profile factor divided by the spatial coordinate. -/
def factor : RationalInterval := profileSlope.sub ((C (1 / 5)).mul profileSlope)

/-- The derivative of the origin profile factor. -/
def factorDerivative : RationalInterval :=
  ((C (4 / 5)).mul profileSlope).sub
    (((C (1 / 5)).mul coordinate).mul profileCurvature)

/-- Polynomial numerator of the weight. -/
def numerator : RationalInterval :=
  ((C 100).sub ((C (1 / 2)).mul (coordinate.powNat 2))).add
    ((C (3 / 1000)).mul (coordinate.powNat 4))

/-- Derivative of the polynomial numerator. -/
def numeratorDerivative : RationalInterval :=
  coordinate.neg.add ((C (3 / 250)).mul (coordinate.powNat 3))

/-- Squared support gap, uniformly positive on the collar. -/
def gap : RationalInterval := (C 100).sub (coordinate.powNat 2)

/-- Enclosure of `x⁴ φ`, with the origin singularity removed. -/
def scaledWeight : RationalInterval := divPositiveOrZero numerator (gap.mul factor.neg)

/-- Enclosure of `x φ'/φ`, retaining the factor's finite logarithmic derivative. -/
def scaledLogarithm : RationalInterval :=
  (((divPositiveOrZero (coordinate.mul numeratorDerivative) numerator).sub (C 3)).add
    (divPositiveOrZero ((C 2).mul (coordinate.powNat 2)) gap)).add
      (divPositiveOrZero factorDerivative factor.neg)

/-- Damping in terms of the normalized transport and logarithmic derivative. -/
def damping : RationalInterval :=
  ((C (3 / 2)).mul (normalization.add velocitySlope)).add
    (((C (1 / 2)).mul (normalization.add velocitySlope)).mul scaledLogarithm)

/-- The three singular interaction kernels after multiplication by `x⁴`. -/
def scaledKernelTerms : RationalInterval :=
  ((C (1 / 6)).add
    (divPositiveOrZero ((C (7 / 1250)).mul (coordinate.powNat 4))
      ((coordinate.sub (C 10)).powNat 2))).add
    (divPositiveOrZero ((C (7 / 1250)).mul (coordinate.powNat 4))
      ((coordinate.add (C 10)).powNat 2))

/-- The complete interaction coefficient after cancellation of the origin powers. -/
def interaction : RationalInterval :=
  (divPositiveOrZero scaledKernelTerms scaledWeight).add
    ((((C (3 / 50)).mul (coordinate.powNat 2)).mul
      (profileSlope.powNat 2)).mul scaledWeight)

/-- The remaining reserve on the explicit origin collar. -/
def reserve : RationalInterval := (damping.neg.sub interaction).sub (C (3 / 10))

/-- Every division in the normalized calculation has a positive denominator. -/
private theorem denominators_pos :
    0 < (gap.mul factor.neg).lo ∧ 0 < numerator.lo ∧ 0 < gap.lo ∧
      0 < factor.neg.lo ∧ 0 < ((coordinate.sub (C 10)).powNat 2).lo ∧
      0 < ((coordinate.add (C 10)).powNat 2).lo ∧ 0 < scaledWeight.lo := by
  cega [fast]

/-- The normalized whole-collar interval leaves a strictly positive reserve. -/
private theorem reserve_lower_pos : 0 < reserve.lo := by
  cega [fast]

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Origin
end

/-!
# Soundness of the normalized origin weight

The profile quotient comes from the mean value theorem, so the interval
calculation never divides by an interval containing zero. The exact rational
weight identity then restores `x⁴ φ` and `x φ'/φ` on the punctured collar.
-/

@[expose] public section

noncomputable section

open Set CAS.Continuum RationalInterval
open DeGregorio.Profiles
open DeGregorio.Profiles.NonlinearWeightBounds
open _root_.DeGregorio.LinearStability

namespace DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Origin

local notation "f₀" => interpolatedProfile exactSlopes
local notation "H" => profileCombination 10 originCutoff rightCutoff f₀ (deriv f₀)
local notation "φ" => energyWeight 10 (1 / 200) (1 / 250)
  originCutoff rightCutoff f₀ (deriv f₀)
local notation "N" => Comparison.kernelNumerator

/-- The coordinate interval includes every point of the punctured collar. -/
private theorem coordinate_mem {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 50)) :
    coordinate.MemReal x := by
  simpa [coordinate, MemReal] using And.intro hx.1.le hx.2

/-- The normalized profile factor has no origin singularity. -/
private theorem factor_sound {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 50)) :
    factor.MemReal (f₀ x / x - deriv f₀ x / 5) := by
  simpa [factor, div_eq_mul_inv, mul_comm] using
    sub_sound (profile_div_mem hx)
      (mul_sound (memReal_const (1 / 5)) (derivatives_mem hx).1)

/-- The factor derivative includes the exact canonical second spline jet. -/
private theorem factorDerivative_sound {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 50)) :
    factorDerivative.MemReal (deriv H x) := by
  obtain ⟨hp, hq, _⟩ := derivatives_mem hx
  have h := sub_sound (mul_sound (memReal_const (4 / 5)) hp)
    (mul_sound (mul_sound (memReal_const (1 / 5)) (coordinate_mem hx)) hq)
  change factorDerivative.MemReal _ at h
  convert h using 1
  have hx4 : x ≤ 4 := by linarith [hx.2]
  rw [deriv_profileCombination_eq ⟨hx.1, by linarith [hx.2]⟩,
    originCutoff_eq_one hx4, deriv_originCutoff_eq_zero_of_le hx4]
  norm_num
  ring

/-- The normalized weight uses the same exact polynomial numerator as the full weight. -/
private theorem numerator_sound {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 50)) :
    numerator.MemReal (N x) := by
  have h := add_sound (sub_sound (memReal_const 100)
    (mul_sound (memReal_const (1 / 2)) (powNat_sound (coordinate_mem hx) 2)))
    (mul_sound (memReal_const (3 / 1000)) (powNat_sound (coordinate_mem hx) 4))
  change numerator.MemReal _ at h
  convert h using 1
  norm_num [Comparison.kernelNumerator]
  ring

/-- Exact polynomial derivative enclosure on the collar. -/
private theorem numeratorDerivative_sound {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 50)) :
    numeratorDerivative.MemReal (-x + 3 * x ^ 3 / 250) := by
  have h := add_sound (neg_sound (coordinate_mem hx))
    (mul_sound (memReal_const (3 / 250)) (powNat_sound (coordinate_mem hx) 3))
  change numeratorDerivative.MemReal _ at h
  convert h using 1
  norm_num
  ring

/-- The support gap stays bounded away from zero on this collar. -/
private theorem gap_sound {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 50)) :
    gap.MemReal (100 - x ^ 2) := by
  simpa [gap] using sub_sound (memReal_const 100) (powNat_sound (coordinate_mem hx) 2)

private theorem factor_eq {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 50)) :
    H x = x * (f₀ x / x - deriv f₀ x / 5) := by
  have hx0 := hx.1.ne'
  have hx4 : x ≤ 4 := by linarith [hx.2]
  simp only [profileCombination, originProfileFactor, rightProfileFactor,
    rightCutoff, originCutoff_eq_one hx4]
  cas

private theorem cancel_weight (x n g a : ℝ) (hx : x ≠ 0) :
    x ^ 4 * (-n / (x ^ 3 * g * (x * a))) = n / (g * -a) := by
  cas

/-- The checked interval contains the desingularized weight. -/
theorem scaledWeight_sound {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 50)) :
    scaledWeight.MemReal (x ^ 4 * φ x) := by
  have h := divPositiveOrZero_sound denominators_pos.1 (numerator_sound hx)
    (mul_sound (gap_sound hx) (neg_sound (factor_sound hx)))
  change scaledWeight.MemReal _ at h
  convert h using 1
  rw [energyWeight_exactSlopes_eq_kernel_quotient ⟨hx.1, by linarith [hx.2]⟩,
    factor_eq hx]
  exact cancel_weight _ _ _ _ hx.1.ne'

private theorem cancel_logarithm (x nx n h a : ℝ) (hx : x ≠ 0) :
    x * (nx / n - 3 / x + 2 * x / (100 - x ^ 2) - h / (x * a)) =
      x * nx / n - 3 + 2 * x ^ 2 / (100 - x ^ 2) + h / -a := by
  cas

/-- The logarithmic derivative also has a certified finite enclosure at the origin. -/
private theorem scaledLogarithm_sound {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 50)) :
    scaledLogarithm.MemReal (x * deriv φ x / φ x) := by
  obtain ⟨_, hN, hG, hF, _⟩ := denominators_pos
  have h := add_sound (add_sound
    (sub_sound
      (divPositiveOrZero_sound hN (mul_sound (coordinate_mem hx) (numeratorDerivative_sound hx))
        (numerator_sound hx))
      (memReal_const 3))
    (divPositiveOrZero_sound hG
      (mul_sound (memReal_const 2) (powNat_sound (coordinate_mem hx) 2)) (gap_sound hx)))
    (divPositiveOrZero_sound hF (factorDerivative_sound hx) (neg_sound (factor_sound hx)))
  change scaledLogarithm.MemReal _ at h
  convert h using 1
  rw [mul_div_assoc, logDeriv_energyWeight_eq ⟨hx.1, by linarith [hx.2]⟩, factor_eq hx]
  norm_num only [Rat.cast_ofNat]
  exact cancel_logarithm _ _ _ _ _ hx.1.ne'

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Origin
end
end

/-!
# Positive canonical reserve on an explicit origin collar

The whole collar `0 < x ≤ 1/50` is covered by one normalized reserve
calculation. Its inputs are the sixteen checked derivative cells and their
mean value bounds; no unproved endpoint width or numerical premise is used.
-/

@[expose] public section

noncomputable section

open Set CAS.Continuum RationalInterval
open DeGregorio.Profiles
open _root_.DeGregorio.LinearStability

namespace DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Origin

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

/-- The desingularized damping calculation contains the damping. -/
theorem damping_sound {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 50)) :
    damping.MemReal (D₀ x) := by
  have h := add_sound
    (mul_sound (memReal_const (3 / 2))
      (add_sound normalization_sound (derivatives_mem hx).2.2))
    (mul_sound (mul_sound (memReal_const (1 / 2))
      (add_sound normalization_sound (velocity_div_mem hx))) (scaledLogarithm_sound hx))
  change damping.MemReal _ at h
  convert h using 1
  have hx0 := hx.1.ne'
  have hφ : φ x ≠ 0 := (mul_ne_zero_iff.mp
    ((Rat.cast_pos.mpr denominators_pos.2.2.2.2.2.2).trans_le
      (scaledWeight_sound hx).1).ne').2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one]
  unfold dampingCoefficient transportWeightDerivative transportProfile
  cas

/-- All three interaction kernels are retained after multiplication by `x⁴`. -/
private theorem scaledKernelTerms_sound {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 50)) :
    scaledKernelTerms.MemReal
      ((1 / 6 : ℝ) + (7 / 1250 : ℝ) * x ^ 4 / (x - 10) ^ 2 +
        (7 / 1250 : ℝ) * x ^ 4 / (x + 10) ^ 2) := by
  obtain ⟨_, _, _, _, hm, hp, _⟩ := denominators_pos
  have h := add_sound (add_sound (memReal_const (1 / 6))
    (divPositiveOrZero_sound hm
      (mul_sound (memReal_const (7 / 1250)) (powNat_sound (coordinate_mem hx) 4))
      (powNat_sound (sub_sound (coordinate_mem hx) (memReal_const 10)) 2)))
    (divPositiveOrZero_sound hp
      (mul_sound (memReal_const (7 / 1250)) (powNat_sound (coordinate_mem hx) 4))
      (powNat_sound (add_sound (coordinate_mem hx) (memReal_const 10)) 2))
  change scaledKernelTerms.MemReal _ at h
  convert h using 1
  norm_num

/-- The normalized interaction interval contains the complete canonical coefficient. -/
theorem interaction_sound {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 50)) :
    interaction.MemReal (A₀ x) := by
  have h := add_sound
    (divPositiveOrZero_sound denominators_pos.2.2.2.2.2.2
      (scaledKernelTerms_sound hx) (scaledWeight_sound hx))
    (mul_sound (mul_sound
      (mul_sound (memReal_const (3 / 50)) (powNat_sound (coordinate_mem hx) 2))
      (powNat_sound (derivatives_mem hx).1 2)) (scaledWeight_sound hx))
  change interaction.MemReal _ at h
  convert h using 1
  have hx0 := hx.1.ne'
  have hx4 : x ≤ 4 := by linarith [hx.2]
  unfold interiorInteractionCoefficient
  rw [rightCutoff, originCutoff_eq_one hx4]
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one]
  cas

/-- The canonical reserve is positive on the entire explicit origin collar. -/
theorem reserve_pos {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 50)) : 0 < R₀ x := by
  have h := sub_sound
    (sub_sound (neg_sound (damping_sound hx)) (interaction_sound hx))
    (memReal_const (3 / 10))
  change reserve.MemReal _ at h
  have hpos := (Rat.cast_pos.mpr reserve_lower_pos).trans_le h.1
  simpa only [interactionReserve, Rat.cast_div, Rat.cast_ofNat] using hpos

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Origin
end
end
