/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Topology.Order.ExtendFrom
public import PDE.Analysis.Approximation.Splines.HermiteDifferentialControls
public import PDE.Analysis.Approximation.Splines.HermiteRightRegularity
public import DeGregorio.Certificates.SlopeResidual.Data
public import DeGregorio.Profiles.Approximation.Error
public import DeGregorio.Profiles.EnergyWeights.Comparison
public import DeGregorio.Profiles.Perturbations.Domains
public import DeGregorio.Profiles.EnergyWeights.Profile

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import CAS.ExactTactic
import DeGregorio.Stability.Nonlocal.ProfileDomain

/-!
# Panel controls and regularity of the nonlinear weights

Integer Bernstein controls transfer differential inequalities to the exact
profile. Scaled logarithmic derivatives and endpoint limits explain the
cancellation needed before the regional numerical checks.
-/

/-!
## Integer controls for the vorticity weight's logarithmic derivative

The two outer regions reduce to signs of cubic differential expressions.
The controls use the existing nodal arrays and subtract the certified error
radius for both slope entries. No floating-point evaluation enters the checks.
-/

@[expose] public section

namespace DeGregorio.Profiles.NonlinearWeightBounds

open CAS.Splines GlobalReplay

/-- A lower differential control, scaled by `2400 * denominator`. -/
def differentialLower (a b d center : ℤ) (i : ℕ) (k : Fin 4) : ℤ :=
  let s := (i : ℤ) - center
  hermiteDifferentialControl a b d s (800 * valueInteger i)
      (800 * valueInteger (i + 1)) (slopeInteger i) (slopeInteger (i + 1)) k -
    (|hermiteDifferentialControl a b d s 0 0 1 0 k| +
      |hermiteDifferentialControl a b d s 0 0 0 1 k|) * residualBudget

/-- The two sign conditions used on `[0,4]`. The natural origin row treats
the first panel's vanishing control separately. -/
def OriginPanelCheck (i : ℕ) : Prop :=
  (∀ k, 0 ≤ differentialLower 0 (-4) 1 0 i k) ∧
    (0 < i → ∀ k, 0 ≤ differentialLower (-5) 5 (-1) 0 i k)

instance (i : ℕ) : Decidable (OriginPanelCheck i) := by
  unfold OriginPanelCheck
  infer_instance

/-- The two sign conditions used on `[6,10]`, retaining the zero at `10`. -/
def RightPanelCheck (i : ℕ) : Prop :=
  (∀ k, 0 ≤ differentialLower 0 (-2) 1 8000 i k) ∧
    (∀ k, 0 ≤ differentialLower (-6) 4 (-1) 8000 i k)

instance (i : ℕ) : Decidable (RightPanelCheck i) := by
  unfold RightPanelCheck
  infer_instance

end DeGregorio.Profiles.NonlinearWeightBounds
end

/-!
## Soundness of the logarithmic-weight control replay

The residual theorem bounds the exact slopes against the stored integers.
Applying the affine control error estimate turns a finite integer check into
a differential inequality on a whole closed panel, including its knots.
-/

@[expose] public section

open CAS.Splines.HermiteSlopeSystem CAS.Numerics

noncomputable section

namespace DeGregorio.Profiles.NonlinearWeightBounds

open CAS.Splines GlobalReplay Set
open FloatLib.Floats.Formats.BinaryInterchange

/-- The global residual estimate expressed in the integer data's common scale. -/
theorem abs_scaled_exactSlope_sub_le (i : Fin 8001) :
    |(denominator : ℝ) * exactSlopes i - slopeInteger i.val| ≤ residualBudget := by
  have h := mul_le_mul_of_nonneg_left (Approximation.abs_slope_error_le i)
    (show (0 : ℝ) ≤ denominator by norm_num [denominator])
  have he : (denominator : ℝ) *
      |exactSlopes i - candidateSlopes i| =
      |(denominator : ℝ) * exactSlopes i - slopeInteger i.val| := by
    rw [← abs_of_nonneg (show (0 : ℝ) ≤ denominator by norm_num [denominator]),
      ← abs_mul]
    congr 1
    unfold candidateSlopes realVector rationalVector denominator
    cas
  rw [he] at h
  norm_num [slopeError, residualBudget, denominator] at h ⊢
  exact h

/-- Integer casts commute with the cubic differential control. -/
private theorem cast_hermiteDifferentialControl (a b d s A B da db : ℤ) (k : Fin 4) :
    ((hermiteDifferentialControl a b d s A B da db k : ℤ) : ℝ) =
      hermiteDifferentialControl (a : ℝ) b d s A B da db k := by
  fin_cases k <;> simp [hermiteDifferentialControl, cubicDifferentialControl]

/-- A lower integer control bounds the corresponding exact control from below. -/
theorem differentialLower_le_exact (a b d center : ℤ) (i : Fin 8000) (k : Fin 4) :
    (differentialLower a b d center i.val k : ℝ) ≤
      hermiteDifferentialControl (a : ℝ) b d ((i.val : ℤ) - center)
        (800 * (valueInteger i.val : ℝ)) (800 * (valueInteger (i.val + 1) : ℝ))
        ((denominator : ℝ) * exactSlopes i.castSucc)
        ((denominator : ℝ) * exactSlopes i.succ) k := by
  have h := abs_hermiteDifferentialControl_sub_le (a : ℝ) b d
    (((i.val : ℤ) - center : ℤ) : ℝ)
    (800 * (valueInteger i.val : ℝ)) (800 * (valueInteger (i.val + 1) : ℝ))
    ((denominator : ℝ) * exactSlopes i.castSucc)
    ((denominator : ℝ) * exactSlopes i.succ)
    (slopeInteger i.val : ℝ) (slopeInteger (i.val + 1) : ℝ) residualBudget k
    (abs_scaled_exactSlope_sub_le i.castSucc) (abs_scaled_exactSlope_sub_le i.succ)
  have hlo := (abs_le.mp h).1
  unfold differentialLower
  dsimp only
  push_cast
  simp only [cast_hermiteDifferentialControl, Int.cast_zero, Int.cast_one,
    Int.cast_mul, Int.cast_ofNat, Int.cast_sub, Int.cast_natCast]
  push_cast at hlo
  linarith

/-- Nonnegative real controls give the differential inequality on a closed physical panel. -/
theorem differential_nonneg_of_controls (a b d center : ℤ) (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo 0 10)
    (hpanel : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i))
    (hc : ∀ k, 0 ≤ hermiteDifferentialControl (a : ℝ) b d
      ((referenceMesh.panelLeft i - (center : ℝ) / 800) / (1 / 800))
      ((referenceInput exactSlopes).value i.castSucc) ((referenceInput exactSlopes).value i.succ)
      ((1 / 800) * exactSlopes i.castSucc) ((1 / 800) * exactSlopes i.succ) k) :
    (a : ℝ) * interpolatedProfile exactSlopes x +
      b * (x - (center : ℝ) / 800) * deriv (interpolatedProfile exactSlopes) x +
      d * (x - (center : ℝ) / 800) ^ 2 *
        deriv (deriv (interpolatedProfile exactSlopes)) x ≥ 0 := by
  let z := (x - referenceMesh.panelLeft i) / (1 / 800)
  have hz : z ∈ Icc (0 : ℝ) 1 := by
    dsimp [z]
    constructor
    · exact div_nonneg (sub_nonneg.mpr hpanel.1) (by norm_num)
    · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1 / 800)]
      linarith [referenceMesh_panel_width i, hpanel.2]
  have hxz : x = referenceMesh.panelLeft i + (1 / 800) * z := by dsimp [z]; cas
  have h := hermite_differential_nonneg_of_controls (a : ℝ) b d ((center : ℝ) / 800)
    (referenceMesh.panelLeft i) (1 / 800)
    ((referenceInput exactSlopes).value i.castSucc) ((referenceInput exactSlopes).value i.succ)
    (exactSlopes i.castSucc) (exactSlopes i.succ) (by norm_num) hz hc
  have hx' : x ∈ Ioo 0 (referenceMesh.knot (Fin.last 8000)) := by
    simpa only [referenceMesh_endpoints.2] using hx
  unfold interpolatedProfile
  rw [(referenceInput exactSlopes).compactOddProfile_eq_piece referenceMesh
      referenceMesh_endpoints.1 (referenceInput_endpoints exactSlopes).1 i hpanel,
    (referenceInput exactSlopes).deriv_compactOddProfile_eq_panel referenceMesh
      referenceMesh_endpoints.1 (referenceInput_endpoints exactSlopes).1 i hx' hpanel,
    (referenceInput exactSlopes).deriv_deriv_compactOddProfile_eq_piece referenceMesh
      referenceMesh_endpoints.1 (referenceInput_endpoints exactSlopes).1
      c2SlopeEquations_exactSlopes i hx' hpanel]
  simpa only [HermiteData.polynomialData, referenceMesh_panel_width, hxz,
    polynomialJet_succ, polynomialJet_zero, referenceInput] using h


/-- A checked differential expression is nonnegative throughout its closed physical panel. -/
theorem differential_nonneg_of_integer (a b d center : ℤ) (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo 0 10)
    (hpanel : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i))
    (hc : ∀ k, 0 ≤ differentialLower a b d center i.val k) :
    (a : ℝ) * interpolatedProfile exactSlopes x +
      b * (x - (center : ℝ) / 800) * deriv (interpolatedProfile exactSlopes) x +
      d * (x - (center : ℝ) / 800) ^ 2 *
        deriv (deriv (interpolatedProfile exactSlopes)) x ≥ 0 := by
  have hcontrols (k : Fin 4) :
      0 ≤ hermiteDifferentialControl (a : ℝ) b d
        ((referenceMesh.panelLeft i - (center : ℝ) / 800) / (1 / 800))
        ((referenceInput exactSlopes).value i.castSucc)
        ((referenceInput exactSlopes).value i.succ)
        ((1 / 800) * exactSlopes i.castSucc) ((1 / 800) * exactSlopes i.succ) k := by
    have hcast : (0 : ℝ) ≤ differentialLower a b d center i.val k :=
      by exact_mod_cast hc k
    have hn := hcast.trans (differentialLower_le_exact a b d center i k)
    have he : hermiteDifferentialControl (a : ℝ) b d ((i.val : ℤ) - center)
        (800 * (valueInteger i.val : ℝ)) (800 * (valueInteger (i.val + 1) : ℝ))
        ((denominator : ℝ) * exactSlopes i.castSucc)
        ((denominator : ℝ) * exactSlopes i.succ) k =
      (800 * denominator : ℝ) *
        hermiteDifferentialControl (a : ℝ) b d
          ((referenceMesh.panelLeft i - (center : ℝ) / 800) / (1 / 800))
          ((referenceInput exactSlopes).value i.castSucc)
          ((referenceInput exactSlopes).value i.succ)
          ((1 / 800) * exactSlopes i.castSucc) ((1 / 800) * exactSlopes i.succ) k := by
      simp only [referenceInput, all_values_eq]
      change _ = _ * hermiteDifferentialControl _ _ _
        (((i.val : ℝ) / 800 - (center : ℝ) / 800) / (1 / 800))
        ((valueInteger i.val : ℝ) / denominator)
        ((valueInteger (i.val + 1) : ℝ) / denominator) _ _ k
      fin_cases k <;>
        simp only [hermiteDifferentialControl, cubicDifferentialControl, denominator] <;>
        push_cast <;> cas
    rw [he] at hn
    exact nonneg_of_mul_nonneg_right hn (by norm_num [denominator])
  exact differential_nonneg_of_controls a b d center i hx hpanel hcontrols

end DeGregorio.Profiles.NonlinearWeightBounds
end
end

/-!
## Nonlinear bounds for the canonical energy weights

Multiplication by `x (10-x)` removes the poles of the logarithmic derivatives of
the vorticity weight and of its denominator. Their endpoint limits and interior
continuity give the vorticity component of the nonlinear logarithmic-weight
certificate.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace DeGregorio.Profiles

open _root_.DeGregorio.LinearStability

local notation "f₀" => interpolatedProfile exactSlopes

local notation "H" => profileCombination 10 originCutoff rightCutoff f₀ (deriv f₀)
local notation "RH" => (fun x : ℝ ↦ x * (10 - x) * deriv H x / H x)

/-- The weight denominator is C¹ across the interior spline knots. -/
private theorem contDiffOn_one_profileCombination_exactSlopes :
    ContDiffOn ℝ 1 H (Ioo (-10) 10) := by
  have hf : ContDiffOn ℝ 1 f₀ (Ioo (-10) 10) :=
    contDiffOn_two_interpolatedProfile_exactSlopes.of_le (by norm_num)
  have hfX : ContDiffOn ℝ 1 (deriv f₀) (Ioo (-10) 10) :=
    contDiffOn_two_interpolatedProfile_exactSlopes.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have ho := (contDiff_originCutoff (n := 1)).contDiffOn (s := Ioo (-10 : ℝ) 10)
  have hr := (contDiff_rightCutoff (n := 1)).contDiffOn (s := Ioo (-10 : ℝ) 10)
  unfold profileCombination originProfileFactor rightProfileFactor
  fun_prop

/-- The denominator retains four fifths of the certified origin slope. -/
private theorem hasDerivAt_profileCombination_exactSlopes_zero :
    HasDerivAt H ((4 / 5 : ℝ) * exactSlopes 0) 0 := by
  have hc := contDiffOn_two_interpolatedProfile_exactSlopes.contDiffAt
    (Ioo_mem_nhds (by norm_num : (-10 : ℝ) < 0) (by norm_num : (0 : ℝ) < 10))
  have hf := (hc.differentiableAt two_ne_zero).hasDerivAt
  have hfX := ((hc.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have he : H =ᶠ[𝓝 0] (fun x ↦ f₀ x - (1 / 5 : ℝ) * x * deriv f₀ x) := by
    filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 4)] with x hx
    simp only [profileCombination, originProfileFactor, originCutoff_eq_one hx.le,
      rightCutoff_eq_zero hx.le, one_mul, zero_mul, add_zero]
  have hd := (hf.sub (((hasDerivAt_id 0).const_mul (1 / 5 : ℝ)).mul hfX)
    ).congr_of_eventuallyEq he
  convert hd using 1
  rw [deriv_interpolatedProfile_exactSlopes_zero]
  cas

/-- The derivative of the denominator has the certified left slope at ten. -/
private theorem tendsto_deriv_profileCombination_exactSlopes_left :
    Tendsto (deriv H) (𝓝[<] 10) (𝓝 ((2 / 3 : ℝ) * exactSlopes (Fin.last 8000))) := by
  let p := lastProfilePolynomial exactSlopes
  let h := fun x ↦ p.eval x - (1 / 3 : ℝ) * (x - 10) * p.derivative.eval x
  have hp : ContDiff ℝ 1 p.eval := by
    simpa only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] using
      p.contDiff_aeval (𝕜 := ℝ) 1
  have hpX : ContDiff ℝ 1 p.derivative.eval := by
    simpa only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] using
      p.derivative.contDiff_aeval (𝕜 := ℝ) 1
  have hc : ContDiff ℝ 1 h := by
    dsimp only [h]
    fun_prop
  have hd : HasDerivAt h ((2 / 3 : ℝ) * exactSlopes (Fin.last 8000)) 10 := by
    have hh := (p.hasDerivAt 10).sub
      ((((hasDerivAt_id 10).sub_const 10).const_mul (1 / 3 : ℝ)).mul
        (p.derivative.hasDerivAt 10))
    convert hh using 1
    · rfl
    · dsimp only [p]
      rw [lastProfilePolynomial_derivative_eval_ten]
      cas
  have ht : Tendsto (deriv h) (𝓝[<] 10) (𝓝 (deriv h 10)) :=
    (hc.continuous_deriv_one.tendsto 10).mono_left nhdsWithin_le_nhds
  rw [hd.deriv] at ht
  apply ht.congr'
  filter_upwards [(mem_nhdsLT_iff_exists_Ioo_subset).mpr
    ⟨7999 / 800, by norm_num, subset_rfl⟩] with x hx
  have he : H =ᶠ[𝓝 x] h := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    have hy6 : 6 ≤ y := by linarith [hy.1]
    simp only [profileCombination, rightProfileFactor, originCutoff_eq_zero hy6,
      rightCutoff_eq_one hy6, zero_mul, one_mul, zero_add, h, p,
      interpolatedProfile_eq_lastPolynomial exactSlopes ⟨hy.1.le, hy.2.le⟩,
      deriv_interpolatedProfile_eq_lastPolynomial exactSlopes hy]
  exact he.deriv_eq.symm

/-- The rescaled logarithmic denominator derivative has the origin trace `10`. -/
private theorem tendsto_scaled_logDeriv_profileCombination_exactSlopes_origin :
    Tendsto RH (𝓝[>] 0) (𝓝 10) := by
  have hd := hasDerivAt_profileCombination_exactSlopes_zero
  have hs : (4 / 5 : ℝ) * exactSlopes 0 ≠ 0 :=
    mul_ne_zero (by norm_num) (exactSlopes_zero_lt_neg_one_half.trans (by norm_num)).ne
  have hzero : H 0 = 0 := by
    simp [profileCombination, originProfileFactor, rightProfileFactor,
      originCutoff_eq_one (by norm_num : (0 : ℝ) ≤ 4),
      rightCutoff_eq_zero (by norm_num : (0 : ℝ) ≤ 4),
      (odd_interpolatedProfile exactSlopes).map_zero]
  have hq : Tendsto (fun x ↦ H x / x) (𝓝[>] 0)
      (𝓝 ((4 / 5 : ℝ) * exactSlopes 0)) :=
    tendsto_div_nhdsGT_zero_of_hasDerivAt hd hzero
  have hX : Tendsto (deriv H) (𝓝[>] 0) (𝓝 ((4 / 5 : ℝ) * exactSlopes 0)) := by
    have hc : ContinuousAt (deriv H) 0 :=
      (contDiffOn_one_profileCombination_exactSlopes.continuousOn_deriv_of_isOpen
        isOpen_Ioo le_rfl).continuousAt (Ioo_mem_nhds (by norm_num) (by norm_num))
    simpa only [hd.deriv] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := ((hid.const_sub 10).mul hX).div hq hs
  simp only [sub_zero, mul_div_cancel_right₀ _ hs] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := hx.ne'
  simp only [Pi.div_apply]
  cas

/-- The denominator has logarithmic order minus one when approached from the left at ten. -/
private theorem tendsto_scaled_logDeriv_profileCombination_exactSlopes_left :
    Tendsto RH (𝓝[<] 10) (𝓝 (-10)) := by
  have hs : (2 / 3 : ℝ) * exactSlopes (Fin.last 8000) ≠ 0 :=
    mul_ne_zero (by norm_num) (ne_of_gt (by linarith [one_half_lt_exactSlopes_last]))
  have ho : HasDerivAt originCutoff 0 10 := by
    apply (hasDerivAt_const (10 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds (by norm_num : (6 : ℝ) < 10)] with x hx
    exact originCutoff_eq_zero hx.le
  have hd := hasDerivWithinAt_profileCombination_interpolatedProfile_ten exactSlopes ho
    ((contDiff_rightCutoff (n := 1)).differentiable one_ne_zero 10)
    (originCutoff_eq_zero (by norm_num)) (rightCutoff_eq_one (by norm_num))
  have hzero : H 10 = 0 := profileCombination_endpoint_eq_zero
    (originCutoff_eq_zero (by norm_num)) (interpolatedProfile_eq_zero exactSlopes (by norm_num))
  have hq : Tendsto (fun x ↦ H x / (x - 10)) (𝓝[<] 10)
      (𝓝 ((2 / 3 : ℝ) * exactSlopes (Fin.last 8000))) := by
    have ht := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (10 : ℝ) ∉ Iio 10)).mp hd
    apply ht.congr'
    exact Eventually.of_forall fun x ↦ by rw [slope_def_field, hzero, sub_zero]
  have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[<] 10) (𝓝 10) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := ((hid.neg.mul tendsto_deriv_profileCombination_exactSlopes_left).div hq hs)
  simp only [mul_div_cancel_right₀ _ hs] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx10 : x - 10 ≠ 0 := sub_ne_zero.mpr hx.ne
  simp only [Pi.div_apply]
  cas

local notation "φ" => energyWeight 10 (1 / 200) (1 / 250)
  originCutoff rightCutoff f₀ (deriv f₀)
local notation "N" => (fun x : ℝ ↦ 100 - x ^ 2 / 2 + 3 * x ^ 4 / 1000)
local notation "NX" => (fun x : ℝ ↦ -x + 3 * x ^ 3 / 250)
local notation "Rφ" => (fun x : ℝ ↦ x * (10 - x) * deriv φ x / φ x)
local notation "RK" => (fun x : ℝ ↦
  x * (10 - x) * NX x / N x - 3 * (10 - x) + 2 * x ^ 2 / (10 + x))

/-- Clearing the canonical kernel's poles exposes its polynomial numerator. -/
theorem energyWeight_exactSlopes_eq_kernel_quotient {x : ℝ} (hx : x ∈ Ioo 0 10) :
    φ x = -N x / (x ^ 3 * (100 - x ^ 2) * H x) := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hk : 100 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
  unfold energyWeight
  rw [Comparison.singularKernel_eq hx0 hk, ← div_eq_mul_inv, div_div]
  rfl

/-- The vorticity logarithmic derivative splits into its explicit kernel and profile parts. -/
theorem scaled_logDeriv_energyWeight_exactSlopes {x : ℝ} (hx : x ∈ Ioo 0 10) :
    Rφ x = RK x - RH x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx10 : 10 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hxp : 10 + x ≠ 0 := ne_of_gt (by linarith [hx.1])
  have hk : 100 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
  have hH : H x ≠ 0 := (profileCombination_exactSlopes_neg hx).ne
  have hN : N x ≠ 0 :=
    ne_of_gt ((by norm_num : (0 : ℝ) < 475 / 6).trans_le
      (Comparison.kernelNumerator_lowerBound x))
  have hdH : HasDerivAt H (deriv H x) x :=
    ((contDiffOn_one_profileCombination_exactSlopes.contDiffAt
      (Ioo_mem_nhds (by linarith [hx.1]) hx.2)).differentiableAt one_ne_zero).hasDerivAt
  have hdN : HasDerivAt N (NX x) x := by
    dsimp only
    cas
  have hdK : HasDerivAt (fun y : ℝ ↦ 100 - y ^ 2) (-2 * x) x := by
    cas
  have he : φ =ᶠ[𝓝 x] (fun y ↦ -N y / (y ^ 3 * (100 - y ^ 2) * H y)) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact energyWeight_exactSlopes_eq_kernel_quotient hy
  have hl := (logDeriv_congr_nhds he).eq_of_nhds
  rw [logDeriv_fun_div (f := fun y ↦ -N y)
      (g := fun y ↦ y ^ 3 * (100 - y ^ 2) * H y) x (neg_ne_zero.mpr hN)
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hx0) hk) hH)
      hdN.neg.differentiableAt
      (((differentiableAt_id.pow 3).mul hdK.differentiableAt).mul hdH.differentiableAt),
    logDeriv_neg,
    logDeriv_fun_mul (f := fun y ↦ y ^ 3 * (100 - y ^ 2)) (g := H)
      x (mul_ne_zero (pow_ne_zero 3 hx0) hk) hH
      ((differentiableAt_id.pow 3).mul hdK.differentiableAt) hdH.differentiableAt,
    logDeriv_fun_mul (f := fun y ↦ y ^ 3) (g := fun y ↦ 100 - y ^ 2)
      x (pow_ne_zero 3 hx0) hk
      (differentiableAt_id.pow 3) hdK.differentiableAt,
    logDeriv_pow] at hl
  simp only [logDeriv_apply, hdN.deriv, hdK.deriv] at hl
  dsimp only
  rw [mul_div_assoc, hl]
  generalize H x = z at *
  generalize deriv H x = zX at *
  cas

/-- Interior continuity of the rescaled vorticity logarithmic derivative includes all knots. -/
theorem continuousOn_scaled_logDeriv_energyWeight_exactSlopes :
    ContinuousOn Rφ (Ioo 0 10) := by
  have hHc : ContinuousOn H (Ioo 0 10) :=
    contDiffOn_one_profileCombination_exactSlopes.continuousOn.mono
      (fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩)
  have hHX : ContinuousOn (deriv H) (Ioo 0 10) :=
    (contDiffOn_one_profileCombination_exactSlopes.continuousOn_deriv_of_isOpen
      isOpen_Ioo le_rfl).mono (fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩)
  have hRH : ContinuousOn RH (Ioo 0 10) :=
    (((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul hHX).div hHc
      (fun _ hx ↦ (profileCombination_exactSlopes_neg hx).ne))
  have hN : ∀ x ∈ Ioo (0 : ℝ) 10, N x ≠ 0 := fun x _ ↦
    ne_of_gt ((by norm_num : (0 : ℝ) < 475 / 6).trans_le
      (Comparison.kernelNumerator_lowerBound x))
  have hNc : Continuous N := by fun_prop
  have hNXc : Continuous NX := by fun_prop
  have hRK : ContinuousOn RK (Ioo 0 10) := by
    apply ((((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul
      hNXc.continuousOn).div hNc.continuousOn hN).sub
        ((continuousOn_const.sub continuousOn_id).const_mul 3)).add
    exact ((continuousOn_id.pow 2).const_mul 2).div
      (continuousOn_const.add continuousOn_id) (fun _ hx ↦ ne_of_gt (by linarith [hx.1]))
  exact (hRK.sub hRH).congr fun _ hx ↦ scaled_logDeriv_energyWeight_exactSlopes hx

/-- The vorticity weight has logarithmic order minus four at the origin. -/
theorem tendsto_scaled_logDeriv_energyWeight_exactSlopes_origin :
    Tendsto Rφ (𝓝[>] 0) (𝓝 (-40)) := by
  have hc : ContinuousAt RK 0 := by
    fun_prop (disch := norm_num)
  have hk : Tendsto RK (𝓝[>] 0) (𝓝 (-30)) := by
    convert hc.tendsto.mono_left nhdsWithin_le_nhds using 1
    norm_num
  have ht := hk.sub tendsto_scaled_logDeriv_profileCombination_exactSlopes_origin
  norm_num only at ht
  apply ht.congr'
  filter_upwards [(mem_nhdsGT_iff_exists_Ioo_subset).mpr
    ⟨10, by norm_num, subset_rfl⟩] with x hx
  exact (scaled_logDeriv_energyWeight_exactSlopes hx).symm

/-- The left logarithmic order of the vorticity weight at ten is two. -/
theorem tendsto_scaled_logDeriv_energyWeight_exactSlopes_left :
    Tendsto Rφ (𝓝[<] 10) (𝓝 20) := by
  have hc : ContinuousAt RK 10 := by
    fun_prop (disch := norm_num)
  have hk : Tendsto RK (𝓝[<] 10) (𝓝 10) := by
    convert hc.tendsto.mono_left nhdsWithin_le_nhds using 1
    norm_num
  have ht := hk.sub tendsto_scaled_logDeriv_profileCombination_exactSlopes_left
  norm_num only at ht
  apply ht.congr'
  filter_upwards [(mem_nhdsLT_iff_exists_Ioo_subset).mpr
    ⟨0, by norm_num, subset_rfl⟩] with x hx
  exact (scaled_logDeriv_energyWeight_exactSlopes hx).symm

/-- The vorticity component of the nonlinear logarithmic-weight certificate is automatic. -/
theorem exists_logBound_energyWeight_exactSlopes :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Ioo 0 10, min x (10 - x) * |deriv φ x| ≤ B * φ x := by
  have hc := continuousOn_scaled_logDeriv_energyWeight_exactSlopes
  have he := continuousOn_Icc_extendFrom_Ioo hc
    tendsto_scaled_logDeriv_energyWeight_exactSlopes_origin
    tendsto_scaled_logDeriv_energyWeight_exactSlopes_left
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn he
  refine ⟨max C 0 / 5, by positivity, fun x hx ↦ ?_⟩
  have hφ : 0 < φ x := Stability.EvolvedSpatial.energyWeight_pos hx
  have hb := hC x ⟨hx.1.le, hx.2.le⟩
  rw [extendFrom_extends hc x hx, Real.norm_eq_abs] at hb
  have hprod : 5 * min x (10 - x) ≤ x * (10 - x) := by
    rcases le_total x 5 with h | h
    · rw [min_eq_left (by linarith)]
      nlinarith [hx.1]
    · rw [min_eq_right (by linarith)]
      nlinarith [hx.2]
  have hscaled : x * (10 - x) * |deriv φ x| ≤ max C 0 * φ x := by
    have hh := hb.trans (le_max_left C 0)
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hx.1, abs_of_pos (sub_pos.mpr hx.2),
      abs_of_pos hφ] at hh
    exact (div_le_iff₀ hφ).mp hh
  have hh := mul_le_mul_of_nonneg_right hprod (abs_nonneg (deriv φ x))
  nlinarith

end DeGregorio.Profiles
end
end
