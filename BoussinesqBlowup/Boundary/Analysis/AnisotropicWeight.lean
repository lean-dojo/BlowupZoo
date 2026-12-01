/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Spaces.Holder.DirectionalReflection

/-!
# The anisotropic Hölder gap weights of the boundary blowup energy

## Motivation

Which weights measure the Hölder regularity of the perturbation in the energy, and how do the
weighted seminorms compare with the `C^{1/2}` seminorms in `x₁` and in `x₂`? (step 3 of the
outline, the energy; the comparison is used in step 5 for the closeness to the profile; question
`bb-steps`)

## The idea

Chen and Hou measure the Hölder regularity of the perturbation `(ω₁, η₁, ξ₁)` with the
`(-1/2)`-homogeneous gap weights of Part I, (5.11) and (C.1b),

`g(h) = g₀(h) / g₀(1, 0)`, `g₀(h) = (√(|h₁| + q₁ |h₂|) + q₃ √(|h₂| + q₂ |h₁|))⁻¹`,

for parameters `q = (q₁, q₂, q₃)`. `anisotropicWeight q` is this family. Every fact here holds for
all positive `q`, so it applies to the decimals of (C.1b) and to any other positive parameters.

The normalization gives `g(±1, 0) = 1`, so `g(h₁, 0) = |h₁|^{-1/2}`, and
`g(0, h₂) = g(0, 1) |h₂|^{-1/2}` with `g(0, 1) = (1 + q₃ √q₂) / (√q₁ + q₃)`. An increment along an
axis therefore sees the usual `C^{1/2}` quotient, up to the constant `g(0, 1)` in `x₂`, and the
weighted seminorm bounds the two directional seminorms. On the half-plane a function odd in `x₁`
is controlled by its values in the quadrant `ℝ²₊₊`: the seminorm in `x₂` is the same on both
sides, and the seminorm in `x₁` costs in addition `√2` times the pointwise supremum of
`|F| |x₁|^{-1/2}` on the quadrant (Part I, (5.26)).

## Main results

* `anisotropicWeight`: the weight `g` with parameters `q` (definition).
* `anisotropicWeight_pos`, `anisotropicWeight_nonneg`: `g > 0` off the origin and `g ≥ 0` (all
  positive `q`); `anisotropicWeight_smul`: `(-1/2)`-homogeneity (all `q`).
* `anisotropicWeight_single_zero`, `anisotropicWeight_single_one`: the values on the axes,
  `g(±1, 0) = 1` (all positive `q`) and the formula of `g(0, 1)` (all `q`).
* `anisotropicWeight_mul_sqrt_le_one`, `anisotropicWeight_mul_sqrt_le`: the `0`-homogeneous
  bounds `g(h) |h₁|^{1/2} ≤ 1` and `g(h) |h₂|^{1/2} ≤ g(0, 1)` (all positive `q` and all `h`).
* `directionalSeminorm_le_weightedSeminorm_anisotropicWeight`,
  `ofReal_mul_directionalSeminorm_le_weightedSeminorm_anisotropicWeight`:
  `[f]_{C_x^{1/2}(D)} ≤ [f]_{C_g(D)}` and `g(0, 1) [f]_{C_y^{1/2}(D)} ≤ [f]_{C_g(D)}` (all sets
  `D` and all functions `f`).
* `directionalSeminorm_upperHalfPlane_le`, `ofReal_mul_directionalSeminorm_upperHalfPlane_le`:
  the conversion (5.26) for a function odd in `x₁`: the `C_x^{1/2}` seminorm on the half-plane
  is at most `max([F]_{C_g(ℝ²₊₊)}, √2 sup_{ℝ²₊₊} |F| |x₁|^{-1/2})` (a pointwise supremum), and
  `g(0, 1)` times the `C_y^{1/2}` seminorm on the half-plane is at most `[F]_{C_g(ℝ²₊₊)}` (all
  functions odd in `x₁`).

## Relations

The module uses no other module of this library. The seminorms `HolderSpace.weightedSeminorm` and
`HolderSpace.directionalSeminorm` and the lemmas `HolderSpace.ofReal_mul_directionalSeminorm_le`,
`HolderSpace.directionalSeminorm_le_max_of_odd` and
`HolderSpace.directionalSeminorm_eq_of_odd_of_ne` are of PDEAtlas.

`Interfaces/Weights.lean` defines the weights `g_i` of the energy as
`holderGap i = anisotropicWeight (holderGapCoeff i)`. `Analysis/HolderGap.lean` uses positivity
and the two conversions on the half-plane, `Analysis/EnergyContinuity.lean` the two
`0`-homogeneous bounds, `Stability/HolderLargeDistance.lean` the value `g(0, 1)`, and
`Stability/NonlinearHolderBounds.lean` and `Blowup/EnergyBound.lean` nonnegativity. For 3D Euler,
`EulerBlowup/Boundary/Stability/FiniteRankVorticity.lean` uses the homogeneity and
`EulerBlowup/Boundary/Localized/SourceNorm.lean` the `0`-homogeneous bounds.

## What stays open

Nothing in this module.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (5.11), (5.25), (5.26), (C.1b).
-/

@[expose] public section

noncomputable section

open Set HolderSpace PDE.Common
open scoped ENNReal NNReal

namespace Boussinesq.BoundaryBlowup

/-- The normalized anisotropic gap weight of Part I (5.11) and (C.1b) with parameters
`q = (q₁, q₂, q₃)`: `g(h) = g₀(h) / g₀(1, 0)` with
`g₀(h) = (√(|h₁| + q₁ |h₂|) + q₃ √(|h₂| + q₂ |h₁|))⁻¹`, so that
`g₀(1, 0)⁻¹ = 1 + q₃ √q₂`. -/
def anisotropicWeight (q : Fin 3 → ℝ) (h : ℝ^2) : ℝ :=
  (1 + q 2 * √(q 1)) / (√(|h 0| + q 0 * |h 1|) + q 2 * √(|h 1| + q 1 * |h 0|))

variable {q : Fin 3 → ℝ}

/-- The denominator of `g_i`, positive away from the origin. -/
private theorem anisotropicWeight_den_pos (hq : ∀ j, 0 < q j) {h : ℝ^2} (hh : h ≠ 0) :
    0 < √(|h 0| + q 0 * |h 1|) +
      q 2 * √(|h 1| + q 1 * |h 0|) := by
  have hq₀ := hq 0
  have hq₁ := hq 1
  have hq₂ := hq 2
  by_cases h0 : h 0 = 0
  · have h1 : h 1 ≠ 0 := by
      intro h1
      apply hh
      ext j
      fin_cases j
      · exact h0
      · exact h1
    have : 0 < √(|h 1| + q 1 * |h 0|) :=
      Real.sqrt_pos.2 (by positivity)
    positivity
  · have : 0 < √(|h 0| + q 0 * |h 1|) := Real.sqrt_pos.2 (by positivity)
    positivity

/-- The Hölder weights are positive away from the origin. The weighted Hölder seminorms need it
to control differences of the function. Proof: the numerator `1 + q₃ √q₂` is positive, and one of
the two square roots of the denominator is positive when `h ≠ 0`. -/
theorem anisotropicWeight_pos (hq : ∀ j, 0 < q j) {h : ℝ^2} (hh : h ≠ 0) :
    0 < anisotropicWeight q h := by
  have hq₁ := hq 1
  have hq₂ := hq 2
  exact div_pos (by positivity) (anisotropicWeight_den_pos hq hh)

/-- The Hölder weights are nonnegative, at the origin too, where the quotient is `0` by the
convention on division by zero. Proof: numerator and denominator are nonnegative. -/
theorem anisotropicWeight_nonneg (hq : ∀ j, 0 < q j) (h : ℝ^2) : 0 ≤ anisotropicWeight q h := by
  have hq₀ := hq 0
  have hq₁ := hq 1
  have hq₂ := hq 2
  unfold anisotropicWeight
  positivity

/-- The Hölder weights are `(-1/2)`-homogeneous: `g(t h) = t^{-1/2} g(h)` for `t > 0`. This is
what reduces a weighted seminorm along an axis to a `C^{1/2}` seminorm. Proof: each square root
of the denominator takes out the factor `√t`. -/
theorem anisotropicWeight_smul {t : ℝ} (ht : 0 < t) (h : ℝ^2) :
    anisotropicWeight q (t • h) = t ^ (-(1 / 2 : ℝ)) * anisotropicWeight q h := by
  have hs : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → √(t * a + q 0 * (t * b)) =
      √t * √(a + q 0 * b) := fun a b ha hb => by
    rw [← Real.sqrt_mul ht.le]; ring_nf
  have hs' : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → √(t * a + q 1 * (t * b)) =
      √t * √(a + q 1 * b) := fun a b ha hb => by
    rw [← Real.sqrt_mul ht.le]; ring_nf
  simp only [anisotropicWeight, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht]
  rw [hs _ _ (abs_nonneg _) (abs_nonneg _), hs' _ _ (abs_nonneg _) (abs_nonneg _),
    Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow, mul_left_comm (q 2), ← mul_add,
    div_mul_eq_div_div_swap, div_eq_mul_inv _ √t, mul_comm]

/-- `g_i(±1, 0) = 1`, the normalization of (C.1b). With the homogeneity it gives
`g_i(h₁, 0) = |h₁|^{-1/2}`. Proof: at `(±1, 0)` the denominator is the numerator
`1 + q_{i3} √q_{i2}`. -/
theorem anisotropicWeight_single_zero (hq : ∀ j, 0 < q j) {t : ℝ} (ht : |t| = 1) :
    anisotropicWeight q (EuclideanSpace.single 0 t) = 1 := by
  have hq₁ := hq 1
  have hq₂ := hq 2
  have h₀ : (EuclideanSpace.single 0 t : ℝ^2) 0 = t := by simp
  have h₁ : (EuclideanSpace.single 0 t : ℝ^2) 1 = 0 := by simp
  rw [anisotropicWeight, h₀, h₁, ht]
  simp only [abs_zero, mul_zero, add_zero, zero_add, mul_one, Real.sqrt_one]
  exact div_self (ne_of_gt (by positivity))

/-- `g_i(0, 1) = (1 + q_{i3} √q_{i2}) / (√q_{i1} + q_{i3})`. This is the constant in front of
the `C_y^{1/2}` seminorm in the conversion (5.26). Proof: evaluate the definition at `(0, 1)`. -/
theorem anisotropicWeight_single_one :
    anisotropicWeight q (EuclideanSpace.single 1 1) =
      (1 + q 2 * √(q 1)) /
        (√(q 0) + q 2) := by
  have h₀ : (EuclideanSpace.single 1 1 : ℝ^2) 0 = 0 := by simp
  have h₁ : (EuclideanSpace.single 1 1 : ℝ^2) 1 = 1 := by simp
  rw [anisotropicWeight, h₀, h₁]
  simp only [abs_zero, abs_one, mul_zero, mul_one, add_zero, zero_add, Real.sqrt_one]

/-- The `0`-homogeneous bound `g_i(h) |h₁|^{1/2} ≤ 1`: the weight is largest, relative to
`|h₁|^{-1/2}`, on the axis `h₂ = 0`. It bounds a weighted difference quotient by a quotient in
`x₁`. Proof: each square root of the denominator decreases when `h₂` is replaced by `0`. -/
theorem anisotropicWeight_mul_sqrt_le_one (hq : ∀ j, 0 < q j) (h : ℝ^2) :
    anisotropicWeight q h * √|h 0| ≤ 1 := by
  have hq₀ := hq 0
  have hq₁ := hq 1
  have hq₂ := hq 2
  set N := 1 + q 2 * √(q 1)
  set den := √(|h 0| + q 0 * |h 1|) +
    q 2 * √(|h 1| + q 1 * |h 0|)
  have hden : N * √|h 0| ≤ den := by
    have e₁ : √|h 0| ≤ √(|h 0| + q 0 * |h 1|) :=
      Real.sqrt_le_sqrt (by nlinarith [abs_nonneg (h 1)])
    have e₂ : √(q 1) * √|h 0| ≤ √(|h 1| + q 1 * |h 0|) := by
      rw [← Real.sqrt_mul hq₁.le]
      exact Real.sqrt_le_sqrt (by nlinarith [abs_nonneg (h 1)])
    nlinarith
  change N / den * √|h 0| ≤ 1
  rcases eq_or_lt_of_le (show 0 ≤ den by positivity) with h0 | hpos
  · rw [← h0, div_zero, zero_mul]
    exact zero_le_one
  · rw [div_mul_eq_mul_div, div_le_one hpos]
    exact hden

/-- The `0`-homogeneous bound `g_i(h) |h₂|^{1/2} ≤ g_i(0, 1)`: the same with the axis `h₁ = 0`.
Proof: each square root of the denominator decreases when `h₁` is replaced by `0`, and the
value at `(0, 1)` is `anisotropicWeight_single_one`. -/
theorem anisotropicWeight_mul_sqrt_le (hq : ∀ j, 0 < q j) (h : ℝ^2) :
    anisotropicWeight q h * √|h 1| ≤ anisotropicWeight q (EuclideanSpace.single 1 1) := by
  have hq₀ := hq 0
  have hq₁ := hq 1
  have hq₂ := hq 2
  rw [anisotropicWeight_single_one]
  set N := 1 + q 2 * √(q 1)
  set den := √(|h 0| + q 0 * |h 1|) +
    q 2 * √(|h 1| + q 1 * |h 0|)
  have hN : 0 ≤ N := by positivity
  have ha : 0 < √(q 0) + q 2 := by positivity
  have hden : √|h 1| * (√(q 0) + q 2) ≤ den := by
    have e₁ : √(q 0) * √|h 1| ≤ √(|h 0| + q 0 * |h 1|) := by
      rw [← Real.sqrt_mul hq₀.le]
      exact Real.sqrt_le_sqrt (by nlinarith [abs_nonneg (h 0)])
    have e₂ : √|h 1| ≤ √(|h 1| + q 1 * |h 0|) :=
      Real.sqrt_le_sqrt (by nlinarith [abs_nonneg (h 0)])
    nlinarith
  change N / den * √|h 1| ≤ N / (√(q 0) + q 2)
  rcases eq_or_lt_of_le (show 0 ≤ den by positivity) with h0 | hpos
  · rw [← h0, div_zero, zero_mul]
    positivity
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ hpos ha, mul_assoc]
    exact mul_le_mul_of_nonneg_left hden hN

/-! ### Comparison with the directional Hölder seminorms (Part I, (5.26)) -/

/-- The exponent `1/2` of the Hölder weights as a nonnegative real. -/
private theorem coe_half : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num

/-- `(-1/2)`-homogeneity in the form used by the seminorm comparisons. -/
private theorem anisotropicWeight_smul' :
    ∀ t : ℝ, 0 < t → ∀ h : ℝ^2,
      anisotropicWeight q (t • h) = t ^ (-((1 / 2 : ℝ≥0) : ℝ)) * anisotropicWeight q h := by
  intro t ht h
  rw [coe_half, anisotropicWeight_smul ht]

variable {E : Type*} [PseudoEMetricSpace E]

/-- `[f]_{C_x^{1/2}(D)} ≤ [f]_{C_{g_i}(D)}`, since `g_i(h₁, 0) = |h₁|^{-1/2}`. It is the first
inequality behind the conversion (5.26). Proof: the comparison of a directional seminorm with a
seminorm of a `(-1/2)`-homogeneous weight (`HolderSpace.ofReal_mul_directionalSeminorm_le` of
PDEAtlas) and the normalization `g_i(1, 0) = 1`. -/
theorem directionalSeminorm_le_weightedSeminorm_anisotropicWeight (hq : ∀ j, 0 < q j)
    {D : Set (ℝ^2)} {f : ℝ^2 → E} :
    directionalSeminorm 0 (1 / 2) D f ≤ weightedSeminorm (anisotropicWeight q) D f := by
  have := ofReal_mul_directionalSeminorm_le (D := D) (f := f) 0 (anisotropicWeight_smul' (q := q))
  rwa [anisotropicWeight_single_zero hq (by norm_num), ENNReal.ofReal_one, one_mul] at this

/-- `g_i(0, 1) [f]_{C_y^{1/2}(D)} ≤ [f]_{C_{g_i}(D)}`, since `g_i(0, h₂) = g_i(0, 1) |h₂|^{-1/2}`;
the second inequality of Chen and Hou (5.26). Proof: the same comparison of PDEAtlas in the
direction `x₂`. -/
theorem ofReal_mul_directionalSeminorm_le_weightedSeminorm_anisotropicWeight
    {D : Set (ℝ^2)} {f : ℝ^2 → E} :
    ENNReal.ofReal (anisotropicWeight q (EuclideanSpace.single 1 1)) *
        directionalSeminorm 1 (1 / 2) D f ≤ weightedSeminorm (anisotropicWeight q) D f :=
  ofReal_mul_directionalSeminorm_le (D := D) (f := f) 1 (anisotropicWeight_smul' (q := q))

/-- The upper half-plane is invariant under the reflection `x₁ ↦ -x₁`. -/
private theorem reflect_mem {x : ℝ^2} (hx : x ∈ coordinateUpperHalfSpace (1 : Fin 2)) :
    coordinateReflection 0 x ∈ coordinateUpperHalfSpace (1 : Fin 2) :=
  (coordinateReflection_mem_coordinateUpperHalfSpace_iff_of_ne 0 1 (by decide) x).2 hx

/-- The conversion (5.26) of Chen and Hou in the `x₁` direction. For `F` odd in `x₁`, the
`C_x^{1/2}` seminorm on the upper half-plane `ℝ²₊ = {x₂ > 0}` is at most the larger of
`[F]_{C_{g_i}(ℝ²₊₊)}` and `√2 sup_{ℝ²₊₊} |F| |x₁|^{-1/2}` (a pointwise supremum), where
`ℝ²₊₊ = ℝ²₊ ∩ {x₁ > 0}`. This is why `√2 ‖ω₁ φ₄‖_∞` with `φ₄ = ψ₁ |x₁|^{-1/2}` enters the energy
`E₁` of (5.25). Proof: the reduction of the seminorm of an odd function to the quadrant
(`HolderSpace.directionalSeminorm_le_max_of_odd` of PDEAtlas, with the factor `2^{1 - 1/2}`), then
`directionalSeminorm_le_weightedSeminorm_anisotropicWeight` on the quadrant. -/
theorem directionalSeminorm_upperHalfPlane_le (hq : ∀ j, 0 < q j) {F : ℝ^2 → ℝ}
    (hF : IsOddUnderCoordinateReflection 0 F) :
    directionalSeminorm 0 (1 / 2) (coordinateUpperHalfSpace 1) F ≤
      max (weightedSeminorm (anisotropicWeight q) (coordinateUpperHalfSpace 1 ∩ {x | 0 < x 0}) F)
        (ENNReal.ofReal √2 * ⨆ x ∈ coordinateUpperHalfSpace 1 ∩ {x | 0 < x 0},
          ‖F x‖ₑ / ‖x 0‖ₑ ^ (1 / 2 : ℝ)) := by
  have h := directionalSeminorm_le_max_of_odd (α := 1 / 2) (i := 0)
    (fun x hx => reflect_mem hx) hF (by norm_num)
  have h2 : (2 : ℝ≥0∞) ^ (1 - ((1 / 2 : ℝ≥0) : ℝ)) = ENNReal.ofReal √2 := by
    rw [coe_half, two_rpow_eq_ofReal, Real.sqrt_eq_rpow]
    norm_num
  rw [h2, coe_half] at h
  exact h.trans (max_le_max (directionalSeminorm_le_weightedSeminorm_anisotropicWeight hq) le_rfl)

/-- The conversion (5.26) of Chen and Hou in the `x₂` direction. For `F` odd in `x₁`,
`g_i(0, 1) [F]_{C_y^{1/2}(ℝ²₊)} ≤ [F]_{C_{g_i}(ℝ²₊₊)}`. Proof: the seminorm in `x₂` of a function
odd in `x₁` is the same on the half-plane and on the quadrant
(`HolderSpace.directionalSeminorm_eq_of_odd_of_ne` of PDEAtlas), then the comparison on the
quadrant. -/
theorem ofReal_mul_directionalSeminorm_upperHalfPlane_le {F : ℝ^2 → ℝ}
    (hF : IsOddUnderCoordinateReflection 0 F) :
    ENNReal.ofReal (anisotropicWeight q (EuclideanSpace.single 1 1)) *
        directionalSeminorm 1 (1 / 2) (coordinateUpperHalfSpace 1) F ≤
      weightedSeminorm (anisotropicWeight q) (coordinateUpperHalfSpace 1 ∩ {x | 0 < x 0}) F := by
  rw [directionalSeminorm_eq_of_odd_of_ne (j := 1) (i := 0) (by decide)
    (fun x hx => reflect_mem hx) hF]
  exact ofReal_mul_directionalSeminorm_le_weightedSeminorm_anisotropicWeight

end Boussinesq.BoundaryBlowup
