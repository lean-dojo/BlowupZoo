/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Approximation.Splines.ClampedLinearComparison
public import DeGregorio.Profiles.EnergyWeights.Profile
public import DeGregorio.Certificates.ProfileFactors.Signs
public import PDE.Analysis.Approximation.Splines.NonnegativeBernsteinCertificate

/-!
# The weighted comparison estimate

A clamped piecewise linear coefficient `K` is built from nodal values for the
exact profile. At each point of the support, clearing the singular denominators
reduces the singular-kernel comparison to the sign of a scalar polynomial margin.
-/

/-!
# A comparison coefficient for the exact profile

The knots are `1/2 + i/40000`, from `1/2` to `19/2`. Nodal values are the
velocity curvature times the derivative-energy weight.
Their clamped linear interpolant gives concrete `K` and `KX` for the
spatial energy estimate and the refined domain.

The exact interval is the one stated in the comment of `H1_Crossterms.m`.
Monotonicity is a finite nodal certificate hypothesis.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace DeGregorio.Profiles.Comparison

open CAS.Splines _root_.DeGregorio.LinearStability

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "ψ" => derivativeEnergyWeight 10 f₀

/-- The exact fine comparison mesh, with 360000 panels in `[1/2,19/2]`. -/
def knot (i : ℕ) : ℝ := 1 / 2 + (i : ℝ) / 40000

/-- The comparison mesh is strictly increasing. -/
theorem strictMono_knot : StrictMono knot := by
  intro i j hij
  have hij' : (i : ℝ) < j := Nat.cast_lt.mpr hij
  dsimp [knot]
  linarith

/-- The first and last interpolation nodes are exact rational endpoints. -/
private theorem knot_endpoints : knot 0 = 1 / 2 ∧ knot 360000 = 19 / 2 := by
  norm_num [knot]

/-- Every finite interpolation node lies strictly inside the profile support. -/
theorem knot_mem_support {i : ℕ} (hi : i ≤ 360000) :
    knot i ∈ Ioo (0 : ℝ) 10 := by
  have hl := strictMono_knot.monotone (Nat.zero_le i)
  have hr := strictMono_knot.monotone hi
  rw [knot_endpoints.1] at hl
  rw [knot_endpoints.2] at hr
  constructor <;> linarith

/-- All comparison panels have the same positive width. -/
private theorem knot_width (i : ℕ) : knot (i + 1) - knot i = 1 / 40000 := by
  simp only [knot, Nat.cast_add, Nat.cast_one]
  cas

/-- The values sampled by the comparison construction. -/
def nodalValue (i : ℕ) : ℝ :=
  deriv (deriv u₀) (knot i) * ψ (knot i)

/-- Concrete globally continuous `K`, with constant endpoint extensions. -/
def coefficient : ℝ → ℝ :=
  clampedLinear knot nodalValue 360000

/-- Concrete `KX`: the right derivative of `K`. -/
def rightDeriv : ℝ → ℝ :=
  clampedLinearRightDeriv knot nodalValue 360000

/-- Each panel slope is an exact scaled consecutive nodal difference. -/
private theorem interpolationSlope_eq (i : ℕ) :
    interpolationSlope knot nodalValue i = 40000 * (nodalValue (i + 1) - nodalValue i) := by
  rw [interpolationSlope, knot_width]
  cas

/-- The global continuity required by the refined initializer domain. -/
theorem continuous_coefficient : Continuous coefficient :=
  continuous_clampedLinear knot nodalValue 360000

/-- The right derivative at all real points, including both clamps. -/
theorem hasDerivWithinAt_coefficient_right (x : ℝ) :
    HasDerivWithinAt coefficient (rightDeriv x) (Ioi x) x :=
  hasDerivWithinAt_clampedLinear_right strictMono_knot nodalValue 360000 x

/-- The right derivative is globally measurable. -/
theorem measurable_rightDeriv : Measurable rightDeriv :=
  measurable_clampedLinearRightDeriv knot nodalValue 360000

/-- The explicit affine formula is valid on each closed panel. -/
theorem coefficient_eq_panel {i : ℕ} (hi : i < 360000) {x : ℝ}
    (hx : x ∈ Icc (knot i) (knot (i + 1))) :
    coefficient x = nodalValue i +
      40000 * (nodalValue (i + 1) - nodalValue i) * (x - knot i) := by
  exact (clampedLinear_eq_panel strictMono_knot nodalValue hi hx).trans
    (by rw [interpolationSlope_eq])

/-- Certified endpoint boxes give affine lower and upper bounds for K
everywhere on a closed comparison panel. -/
theorem coefficient_enclosure_of_nodal {i : ℕ} (hi : i < 360000) {x l₀ l₁ upper₀ upper₁ : ℝ}
    (hx : x ∈ Icc (knot i) (knot (i + 1)))
    (h₀ : nodalValue i ∈ Icc l₀ upper₀)
    (h₁ : nodalValue (i + 1) ∈ Icc l₁ upper₁) :
    coefficient x ∈ Icc
      (l₀ + 40000 * (l₁ - l₀) * (x - knot i))
      (upper₀ + 40000 * (upper₁ - upper₀) * (x - knot i)) := by
  have ht : 0 ≤ 40000 * (x - knot i) := by
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr hx.1)
  have ht' : 0 ≤ 1 - 40000 * (x - knot i) := by
    linarith [knot_width i, hx.2]
  have h (a b : ℝ) : a + 40000 * (b - a) * (x - knot i) =
      (1 - 40000 * (x - knot i)) * a + (40000 * (x - knot i)) * b := by
    cas
  rw [coefficient_eq_panel hi hx, h, h, h]
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left h₀.1 ht')
      (mul_le_mul_of_nonneg_left h₁.1 ht),
    add_le_add (mul_le_mul_of_nonneg_left h₀.2 ht')
      (mul_le_mul_of_nonneg_left h₁.2 ht)⟩

/-- Half-open membership selects the outgoing slope, including at an interior knot. -/
private theorem rightDeriv_eq_panel {i : ℕ} (hi : i < 360000) {x : ℝ}
    (hx : x ∈ Ico (knot i) (knot (i + 1))) :
    rightDeriv x = 40000 * (nodalValue (i + 1) - nodalValue i) := by
  exact (clampedLinearRightDeriv_eq_slope strictMono_knot nodalValue hi hx).trans
    (interpolationSlope_eq i)

/-- Left extension, including its value at the first knot. -/
theorem coefficient_eq_left {x : ℝ} (hx : x ≤ 1 / 2) :
    coefficient x = nodalValue 0 :=
  clampedLinear_eq_left strictMono_knot nodalValue 360000
    (by rwa [knot_endpoints.1])

/-- Right extension, including its value at the last knot. -/
theorem coefficient_eq_right {x : ℝ} (hx : 19 / 2 ≤ x) :
    coefficient x = nodalValue 360000 :=
  clampedLinear_eq_right strictMono_knot nodalValue 360000
    (by rwa [knot_endpoints.2])

/-- A crude bound on `KX`: the sum of the absolute panel slopes. -/
def slopeBound : ℝ :=
  ∑ i ∈ Finset.range 360000, |interpolationSlope knot nodalValue i|

/-- `KX` is bounded, as the refined domain requires. -/
theorem abs_rightDeriv_le (x : ℝ) : |rightDeriv x| ≤ slopeBound :=
  abs_clampedLinearRightDeriv_le strictMono_knot nodalValue 360000 x

/-- Nonnegative `KX` on the support is equivalent to finitely many nodal signs. -/
theorem rightDeriv_nonneg_iff :
    (∀ x ∈ Ioo (0 : ℝ) 10, 0 ≤ rightDeriv x) ↔
      ∀ i < 360000, nodalValue i ≤ nodalValue (i + 1) := by
  constructor
  · intro h i hi
    have hd := h (knot i) (knot_mem_support hi.le)
    rw [rightDeriv_eq_panel hi
      ⟨le_rfl, strictMono_knot (Nat.lt_succ_self i)⟩] at hd
    linarith
  · intro h x _
    exact clampedLinearRightDeriv_nonneg strictMono_knot nodalValue 360000 h x

end DeGregorio.Profiles.Comparison
end
end

/-!
# Exact polynomial reductions for the pointwise comparison

Certified signs of the profile and its D factor justify clearing all
singular denominators on `(0,10)`. The resulting margin is polynomial in
`x`, profile value, D, velocity curvature, and K. The smooth cutoff can be
removed from sufficient obligations by checking the two constituent factors
on their supports. Numerical velocity enclosures are separate hypotheses.
-/

@[expose] public section

noncomputable section

open Set

namespace DeGregorio.Profiles.Comparison

open CAS.Splines _root_.DeGregorio.LinearStability

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "ψ" => derivativeEnergyWeight 10 f₀
local notation "φ" =>
  energyWeight 10 (1 / 200) (1 / 250) originCutoff rightCutoff f₀ (deriv f₀)
local notation "D₀" => profileCombination 10 originCutoff rightCutoff f₀ (deriv f₀)

/-- The positive polynomial numerator of the paper's singular kernel. -/
def kernelNumerator (x : ℝ) : ℝ :=
  100 - x ^ 2 / 2 + 3 * x ^ 4 / 1000

/-- The denominator-free comparison margin.
Here `w` is profile value, `d` the D factor, `u` velocity curvature, and `k` K. -/
def margin (x w d u k : ℝ) : ℝ :=
  kernelNumerator x * (-w) -
    (-d) * x ^ 2 * (u * (100 - x ^ 2) + 100 * x * k * w) ^ 2

/-- A uniform analytic lower bound, obtained by completing the square in `x²`. -/
theorem kernelNumerator_lowerBound (x : ℝ) :
    475 / 6 ≤ kernelNumerator x := by
  unfold kernelNumerator
  nlinarith [sq_nonneg (x ^ 2 - 250 / 3)]

/-- Squaring the weighted comparison is reversible because the right side is nonnegative. -/
private theorem weighted_abs_le_iff {p q b k : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    |b - k| ≤ (1 / 10 : ℝ) * Real.sqrt p * Real.sqrt q ↔
      0 ≤ p * q - 100 * (b - k) ^ 2 := by
  have hnonneg : 0 ≤ (1 / 10 : ℝ) * Real.sqrt p * Real.sqrt q := by positivity
  rw [← sq_le_sq₀ (abs_nonneg (b - k)) hnonneg, sq_abs]
  have hsq : ((1 / 10 : ℝ) * Real.sqrt p * Real.sqrt q) ^ 2 = p * q / 100 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hp, Real.sq_sqrt hq]
    cas
  rw [hsq]
  constructor <;> intro h <;> nlinarith

/-- The singular kernel has a single polynomial numerator. -/
theorem singularKernel_eq {x : ℝ} (hx : x ≠ 0) (hL : 100 - x ^ 2 ≠ 0) :
    singularKernel 10 (1 / 200) (1 / 250) x =
      -kernelNumerator x / (x ^ 3 * (100 - x ^ 2)) := by
  unfold singularKernel kernelNumerator
  simp only [zpow_neg, zpow_ofNat, pow_one]
  norm_num only [show (10 : ℝ) ^ 2 = 100 by norm_num]
  have hden := mul_ne_zero (pow_ne_zero 3 hx) hL
  cas using hden

/-- The derivative weight in scalar form. -/
private theorem scalarPsi_eq {x w : ℝ} (hx : x ≠ 0) (hw : w ≠ 0) :
    -w⁻¹ * (1 / x - x / 10 ^ 2) = -(100 - x ^ 2) / (100 * x * w) := by
  cas

/-- The two singular weights have a particularly simple product. -/
private theorem scalar_weight_product {x w d : ℝ} (hx : x ≠ 0) (hL : 100 - x ^ 2 ≠ 0)
    (hw : w ≠ 0) (hd : d ≠ 0) :
    singularKernel 10 (1 / 200) (1 / 250) x / d *
      (-w⁻¹ * (1 / x - x / 10 ^ 2)) =
        kernelNumerator x / (100 * x ^ 4 * d * w) := by
  rw [singularKernel_eq hx hL, scalarPsi_eq hx hw]
  generalize kernelNumerator x = p
  cas

/-- The coefficient error has a polynomial numerator on each affine K panel. -/
private theorem scalar_error_eq {x w : ℝ} (hx : x ≠ 0) (hw : w ≠ 0) (u k : ℝ) :
    u * (-w⁻¹ * (1 / x - x / 10 ^ 2)) - k =
      -(u * (100 - x ^ 2) + 100 * x * k * w) / (100 * x * w) := by
  rw [scalarPsi_eq hx hw]
  cas

/-- Clearing the two scalar denominators preserves the precise margin. -/
private theorem scaled_margin_identity {x w d : ℝ} (hx : x ≠ 0) (hw : w ≠ 0) (hd : d ≠ 0)
    (p r : ℝ) :
    (p / (100 * x ^ 4 * d * w) - 100 * (-r / (100 * x * w)) ^ 2) *
      (100 * x ^ 4 * (-d) * w ^ 2) = p * (-w) - (-d) * x ^ 2 * r ^ 2 := by
  cas

/-- The exact algebraic identity clearing the singular weights.
No comparison inequality is a hypothesis. -/
private theorem margin_identity {x w d : ℝ} (hx : x ≠ 0) (hL : 100 - x ^ 2 ≠ 0)
    (hw : w ≠ 0) (hd : d ≠ 0) (u k : ℝ) :
    (singularKernel 10 (1 / 200) (1 / 250) x / d *
        (-w⁻¹ * (1 / x - x / 10 ^ 2)) -
      100 * (u * (-w⁻¹ * (1 / x - x / 10 ^ 2)) - k) ^ 2) *
      (100 * x ^ 4 * (-d) * w ^ 2) = margin x w d u k := by
  rw [scalar_weight_product hx hL hw hd, scalar_error_eq hx hw]
  exact scaled_margin_identity hx hw hd _ _

/-- The pointwise comparison is equivalent to the polynomial margin.
The profile and D-factor signs come from the finite certificates. -/
private theorem comparison_iff_margin {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10) (k : ℝ) :
    |deriv (deriv u₀) x * ψ x - k| ≤
      (1 / 10 : ℝ) * Real.sqrt (φ x) * Real.sqrt (ψ x) ↔
        0 ≤ margin x (f₀ x) (D₀ x) (deriv (deriv u₀) x) k := by
  have hf := interpolatedProfile_exactSlopes_neg hx
  have hd := profileCombination_exactSlopes_neg hx
  have hphi := energyWeight_pos (singularKernel_neg hx) hd
  have hpsi := derivativeEnergyWeight_pos hx hf
  rw [weighted_abs_le_iff hphi.le hpsi.le]
  have hL : 100 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
  have heq := margin_identity hx.1.ne' hL hf.ne hd.ne (deriv (deriv u₀) x) k
  have hidentity :
      (φ x * ψ x - 100 * (deriv (deriv u₀) x * ψ x - k) ^ 2) *
        (100 * x ^ 4 * (-D₀ x) * f₀ x ^ 2) =
          margin x (f₀ x) (D₀ x) (deriv (deriv u₀) x) k := by
    simpa only [energyWeight, derivativeEnergyWeight, div_eq_mul_inv] using heq
  have hscale : 0 < 100 * x ^ 4 * (-D₀ x) * f₀ x ^ 2 := by
    exact mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hx.1 4)) (neg_pos.mpr hd))
      (sq_pos_of_ne_zero hf.ne)
  rw [← hidentity]
  exact (mul_nonneg_iff_of_pos_right hscale).symm

/-- The margin is affine in the D factor. This identity eliminates the smooth
partition from sufficient certificate checks. -/
private theorem margin_blend (x w d₁ d₂ u k c : ℝ) :
    margin x w (c * d₁ + (1 - c) * d₂) u k =
      c * margin x w d₁ u k + (1 - c) * margin x w d₂ u k := by
  unfold margin
  cas

/-- Two polynomial margin checks imply the check for any convex blend.
The cutoff itself needs no exponential enclosure. -/
private theorem margin_nonneg_of_factors {x w d₁ d₂ u k c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1)
    (h₁ : 0 ≤ margin x w d₁ u k) (h₂ : 0 ≤ margin x w d₂ u k) :
    0 ≤ margin x w (c * d₁ + (1 - c) * d₂) u k := by
  rw [margin_blend]
  exact add_nonneg (mul_nonneg hc.1 h₁) (mul_nonneg (sub_nonneg.mpr hc.2) h₂)

/-- Pointwise factor margins on their cutoff supports suffice for comparison. -/
theorem comparison_of_factor_margins {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10) (k : ℝ)
    (hleft : x < 6 →
      0 ≤ margin x (f₀ x) (originProfileFactor f₀ (deriv f₀) x) (deriv (deriv u₀) x) k)
    (hright : 4 < x →
      0 ≤ margin x (f₀ x) (rightProfileFactor 10 f₀ (deriv f₀) x)
        (deriv (deriv u₀) x) k) :
    |deriv (deriv u₀) x * ψ x - k| ≤
      (1 / 10 : ℝ) * Real.sqrt (φ x) * Real.sqrt (ψ x) := by
  apply (comparison_iff_margin hx k).mpr
  rcases le_or_gt x 4 with hl | hl
  · simpa only [profileCombination, originCutoff_eq_one hl, rightCutoff_eq_zero hl,
      one_mul, zero_mul, add_zero] using hleft (by linarith)
  rcases le_or_gt 6 x with hr | hr
  · simpa only [profileCombination, originCutoff_eq_zero hr, rightCutoff_eq_one hr,
      zero_mul, one_mul, zero_add] using hright (by linarith)
  exact margin_nonneg_of_factors ⟨originCutoff_nonneg x, originCutoff_le_one x⟩
    (hleft hr) (hright hl)

end DeGregorio.Profiles.Comparison
end
end
