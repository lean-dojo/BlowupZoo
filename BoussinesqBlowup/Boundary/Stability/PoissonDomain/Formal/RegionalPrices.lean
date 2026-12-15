module

public import BoussinesqBlowup.Boundary.Stability.PoissonDomain.Formal.BinaryPrices
public import BoussinesqBlowup.Boundary.Stability.PoissonError
public import BoussinesqBlowup.Boundary.Interfaces.ScalarInterval
import BoussinesqBlowup.Boundary.Analysis.InitialData
import BoussinesqBlowup.Boundary.Blowup.EnergyBound

/-!
# Regional Poisson prices before energy normalization

## Motivation
Does division by the computational energy interval pay for the printed regional elliptic weights?

## The idea
Oddness removes the vertical axis. Off it the same relative weight estimate holds on every
source region. The lower binary64 endpoint of the energy is small enough to pay the increase.

## Main results
* `FrozenProfile.Spec.regionNorm_of_binary_price` (all): the one-point and pair-region suprema.
* `normalizedRegionalSum_le` (all): normalization of a nonnegative operator sum.

## Relations
Uses `ellipticWeight_le_regional_price` and `Model.mul_one_add_roundoff_lt_of_lt` for the
optional one-point and pair-indexed sup-norm prices.

## What stays open
A singular seminorm or a separately optimized velocity price does not follow from these suprema.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

open PDE PDE.Common FloatLib.Floats.Formats.BinaryInterchange
open scoped ENNReal

/-- The same regional price works for one observation or an ordered pair, even if the source
region meets the axis, provided the source vanishes there. -/
theorem regionNorm_of_binary_elliptic {region : Set (ℝ^2)}
    {field : ℝ^2 → ℝ} (trace : ∀ point ∈ region, point 0 = 0 → field point = 0)
    {price : ℝ} (hn : 0 ≤ price)
    (hb : supNormOn region (fun point ↦ field point * binaryEllipticWeight point) ≤
      ENNReal.ofReal price) : supNormOn region (fun point ↦ field point * ellipticWeight point) ≤
      ENNReal.ofReal ((regionalEllipticFactor : ℝ) * price) := by
  apply supNormOn_le_ofReal
  intro point hp
  by_cases onAxis : point 0 = 0
  · rw [trace point hp onAxis, zero_mul, abs_zero]
    exact mul_nonneg (by norm_num [regionalEllipticFactor, binaryVorticityTailCoeff]) hn
  have h := (le_iSup₂ (f := fun y (_ : y ∈ region) ↦ ‖field y * binaryEllipticWeight y‖ₑ)
    point hp).trans hb
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hn, abs_mul] at h
  rw [abs_mul, abs_of_nonneg (show 0 ≤ ellipticWeight point by unfold ellipticWeight; positivity)]
  refine (mul_le_mul_of_nonneg_left (ellipticWeight_le_regional_price onAxis)
    (abs_nonneg _)).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num [regionalEllipticFactor, binaryVorticityTailCoeff])
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)).trans h

/-- For the frozen Poisson source the zero trace is a theorem of the profile, including on a
closed region. The observation indexing the region is arbitrary. -/
theorem FrozenProfile.Spec.regionNorm_of_binary_price {P : FrozenProfile} (hP : P.Spec)
    {region : Set (ℝ^2)} (hhalf : ∀ point ∈ region, 0 ≤ point 1) {price : ℝ} (hn : 0 ≤ price)
    (hb : supNormOn region (fun point ↦
      P.poissonErrorRemainder point * binaryEllipticWeight point) ≤
      ENNReal.ofReal price) :
    supNormOn region (fun point ↦ P.poissonErrorRemainder point * ellipticWeight point) ≤
      ENNReal.ofReal ((regionalEllipticFactor : ℝ) * price) :=
  regionNorm_of_binary_elliptic (fun point hp hx ↦
    hP.isTangentiallyOdd_poissonErrorRemainder.apply_eq_zero hx (hhalf point hp)) hn hb

/-- The predecessor of the exact threshold leaves enough room for the entire coefficient
conversion. -/
theorem regionalFactor_mul_energyLower_le {lower : Model FloatFormat.binary64}
    (hf : lower.isFinite = true) (he : lower.toReal ≤ energyThreshold) :
    (regionalEllipticFactor : ℝ) * lower.toReal ≤ energyThreshold := by
  let base : Model FloatFormat.binary64 := Model.ofNatBits energyThresholdFloorWord
  have hb : base.isFinite = true := by decide +kernel
  have hq : base.toRat? = some (368934881474191 / 2^66) := by decide +kernel
  have hreal := Model.Algebraic.toReal_of_toRat?_eq_some hq
  have hfloor : lower.toReal ≤ base.toReal := by
    by_contra! h
    have hsep := Model.mul_one_add_roundoff_lt_of_lt hb hf
      (show 0 ≤ base.toReal by rw [hreal]; norm_num) h
    norm_num [hreal, FloatFormat.binary64, energyThreshold,
      FloatLib.Floats.Formats.Flocq.bpow_binaryRadix] at he hsep
    linarith
  rw [hreal] at hfloor
  norm_num [regionalEllipticFactor, binaryVorticityTailCoeff, energyThreshold] at hfloor ⊢
  linarith

/-- The upper price from division by the energy interval pays for the inflated nonnegative cost
before any signed subtraction. -/
theorem normalizedRegionalPrice_le {lower : Model FloatFormat.binary64} {raw : ℝ}
    (hf : lower.isFinite = true) (hp : 0 < lower.toReal) (he : lower.toReal ≤ energyThreshold)
    (hu : 0 ≤ raw) : (regionalEllipticFactor : ℝ) * raw / energyThreshold ≤ raw / lower.toReal := by
  rw [div_le_div_iff₀ (by norm_num [energyThreshold]) hp, mul_right_comm, mul_comm raw]
  exact mul_le_mul_of_nonneg_right (regionalFactor_mul_energyLower_le hf he) hu

/-- The lower energy endpoint pays once for a whole nonnegative operator sum. The other
charges need not be changed. The coefficients and the observations on both sides agree. -/
theorem normalizedRegionalSum_le {regions : ℕ} (weight raw : Fin regions → ℝ) {rest : ℝ}
    (hw : ∀ j, 0 ≤ weight j) (hr : ∀ j, 0 ≤ raw j) (hn : 0 ≤ rest)
    {lower : Model FloatFormat.binary64} (hf : lower.isFinite = true)
    (hp : 0 < lower.toReal) (he : lower.toReal ≤ energyThreshold) :
    ((∑ j, weight j * ((regionalEllipticFactor : ℝ) * raw j)) + rest) / energyThreshold ≤
      ((∑ j, weight j * raw j) + rest) / lower.toReal := by
  refine le_trans (div_le_div_of_nonneg_right ?_ (by norm_num [energyThreshold]))
    (normalizedRegionalPrice_le hf hp he (add_nonneg (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hw j) (hr j)) hn))
  simp_rw [mul_left_comm (weight _) (regionalEllipticFactor : ℝ)]
  rw [mul_add, Finset.mul_sum]
  exact add_le_add_right (le_mul_of_one_le_left hn
    (show (1 : ℝ) ≤ (regionalEllipticFactor : ℝ) by
      norm_num [regionalEllipticFactor, binaryVorticityTailCoeff])) _

end Boussinesq.BoundaryBlowup
