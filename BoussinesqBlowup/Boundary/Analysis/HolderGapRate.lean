/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.Certificates
public import PDE.Hyperbolic.Transport.WeightedDifference
public import Upstream.PDEAtlas.Analysis.Scalar.AbsoluteLoss
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import BoussinesqBlowup.Boundary.Analysis.HolderGap

/-!
# The damping of the Hölder gap weights along two-point characteristics

## Motivation

The gap weights `g_i` are not differentiable on the gap axes. What is the rate of `g_i(x - z)`
along a pair of characteristics, and how much does it change when the transport field changes?
(step 3 of the outline, the energy: the equations of the Hölder components; question `bb-steps`)

## The idea

The gap weights `g_i` of Chen and Hou, Part I (C.1b), depend on `|h₁|` and `|h₂|` and are not
differentiable on the gap axes `h₁ = 0`, `h₂ = 0`. Along a pair of characteristics, with
`h(s) = x(s) - z(s) ≠ 0`, the function `s ↦ g_i(h(s))` still has a right derivative, because
`s ↦ |y(s)|` has the right derivative `|y'|` where `y = 0`. `holderGapRate i h h'` (the damping
`d_{g_i}` of (D.16)) is the logarithmic right derivative: this is the rate `r` of the two-point
transport identity `IsTangentLipschitzField.solvesAlongPaths_weightedDifference` (Part I,
Lemma 2.4). The version of 9 December 2026 asks the weight of Lemma 2.4 to be Lipschitz away from
the origin, `g ∈ C^{0,1}`; the gap weights are not `C¹`, and the identity here uses the
continuity of `g_i` and this right derivative.

At a cusp the rate is not additive in the increment `h'`: for `h = (0, 1)` the rate of `(1, 0)`
and of `(-1, 0)` are both negative while the rate of their sum is zero. The damping of the tables
uses the numerical transport `b = c̄_l x + ū^N`, while the characteristics of the nonlinear
equation move with `b + U`. The rate is still Lipschitz in the increment, because the right
derivative of `|y|` is: this bounds the change of the rate by the increment `U(x) - U(z)`.

## Main results

* `hasDerivWithinAt_holderGap`: `(g_i ∘ h)' = holderGapRate i h h' · g_i(h)` from the right, for
  `h(s) ≠ 0` (all curves `h` differentiable at `s`).
* `continuousOn_holderGap`: continuity away from the origin (all `i`).
* `holderGap_neg`, `holderGapRate_neg`: both are even, so a pair `(x, z)` and its swap `(z, x)`
  have the same weight and the same rate (all `h`, `h'`).
* `abs_holderGapRate_add_sub_le`: the rate is Lipschitz in the increment,
  `|r(h, d + e) - r(h, d)| ≤ κ₁(h) |e₁| + κ₂(h) |e₂|`, with the coefficients
  `holderGapRateModulus` (all `h`, `d`, `e`).
* `quadrant_eq_openOrthant`: the open quadrant `ℝ²₊₊` is the open orthant of the general flow
  results of PDEAtlas.

## Relations

`FrozenProfile.holderGapRate` and `holderGapRateModulus` are defined in
`Interfaces/Certificates.lean`; the positivity of the gap parameters is `holderGapCoeff_pos` of
`Analysis/HolderGap.lean`.

`Analysis/EnergyBootstrap.lean` uses `continuousOn_holderGap` and `hasDerivWithinAt_holderGap`
as the two inputs on the gap weight of Lemma 2.4 (`EnergyComponent.solvesAlongPaths_holder`).
`Stability/HolderEstimate.lean` and `Stability/HolderLargeDistance.lean` use
`abs_holderGapRate_add_sub_le` for the change of the damping under the nonlinear velocity (the
nonlinear Hölder budget) and the two symmetries to exchange the points of a pair.
`Stability/WeightedCharacteristics.lean` and, for 3D Euler,
`EulerBlowup/Boundary/Stability/InnerCharacteristics.lean` and
`EulerBlowup/Boundary/Stability/FarFieldCharacteristics.lean` use `quadrant_eq_openOrthant`.

## What stays open

Nothing in this module.
-/

@[expose] public section

noncomputable section

open Set PDE.Hyperbolic.Transport

namespace Boussinesq.BoundaryBlowup

/-- The open quadrant is the open orthant `{x | 0 < x j for all j}` of
`PDE.Hyperbolic.Transport`. -/
theorem quadrant_eq_openOrthant : quadrant = openOrthant (univ : Set (Fin 2)) := by
  ext x
  simp [quadrant, openOrthant, Fin.forall_fin_two]

/-- The gap weights are even. So the two orders of a pair of points give the same weight. Proof:
the weight depends on `|h₁|` and `|h₂|` only. -/
theorem holderGap_neg (i : Fin 3) (h : ℝ^2) : holderGap i (-h) = holderGap i h := by
  simp [holderGap, anisotropicWeight]

/-- The right derivative of `|y|` along `y' = d` at a point where `y = a`. -/
private def absRate (a d : ℝ) : ℝ :=
  if a = 0 then |d| else if 0 < a then d else -d

private theorem absRate_neg (a d : ℝ) : absRate (-a) (-d) = absRate a d := by
  unfold absRate
  by_cases h0 : a = 0
  · simp [h0]
  · rcases lt_or_gt_of_ne h0 with hn | hp
    · simp [h0, hn, not_lt.mpr hn.le]
    · simp [h0, hp, not_lt.mpr hp.le]

/-- The rate `absRate a` changes by at most `|e|` when `d` moves to `d + e`. -/
private theorem abs_absRate_add_sub_le (a d e : ℝ) :
    |absRate a (d + e) - absRate a d| ≤ |e| := by
  unfold absRate
  by_cases h0 : a = 0
  · simp only [h0, ↓reduceIte]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by ring_nf)
  · by_cases hp : 0 < a
    · simp only [h0, hp, ↓reduceIte, add_sub_cancel_left, le_refl]
    · simp only [h0, hp, ↓reduceIte]
      rw [show -(d + e) - -d = -e by ring, abs_neg]

/-- `holderGapRate` with its rates written through `absRate`. -/
private theorem holderGapRate_eq (i : Fin 3) (h δ : ℝ^2) :
    FrozenProfile.holderGapRate i h δ =
      ((1 / (2 * √(|h 0| + (holderGapCoeff i 0 : ℝ) * |h 1|)) +
          (holderGapCoeff i 2 : ℝ) * (holderGapCoeff i 1 : ℝ) /
            (2 * √(|h 1| + (holderGapCoeff i 1 : ℝ) * |h 0|))) * absRate (h 0) (δ 0) +
        ((holderGapCoeff i 0 : ℝ) / (2 * √(|h 0| + (holderGapCoeff i 0 : ℝ) * |h 1|)) +
          (holderGapCoeff i 2 : ℝ) / (2 * √(|h 1| + (holderGapCoeff i 1 : ℝ) * |h 0|))) *
            absRate (h 1) (δ 1)) /
      -(√(|h 0| + (holderGapCoeff i 0 : ℝ) * |h 1|) +
        (holderGapCoeff i 2 : ℝ) * √(|h 1| + (holderGapCoeff i 1 : ℝ) * |h 0|)) :=
  rfl

/-- The rate of the gap weights is even in the pair `(h, h')`: swapping the two points of a pair
changes the sign of both. Proof: the right derivative of `|y|` along `y' = d` does not change
when `y` and `d` change sign together. -/
theorem holderGapRate_neg (i : Fin 3) (h δ : ℝ^2) :
    FrozenProfile.holderGapRate i (-h) (-δ) = FrozenProfile.holderGapRate i h δ := by
  rw [holderGapRate_eq, holderGapRate_eq]
  simp only [PiLp.neg_apply, abs_neg, absRate_neg]

/-- The positive denominator terms of `g_i` away from the origin. -/
theorem holderGap_radicands_pos (i : Fin 3) {h : ℝ^2} (hh : h ≠ 0) :
    0 < |h 0| + (holderGapCoeff i 0 : ℝ) * |h 1| ∧
      0 < |h 1| + (holderGapCoeff i 1 : ℝ) * |h 0| := by
  have hq₀ := holderGapCoeff_pos i 0
  have hq₁ := holderGapCoeff_pos i 1
  by_cases h0 : h 0 = 0
  · have h1 : h 1 ≠ 0 := by
      intro h1
      apply hh
      ext j
      fin_cases j
      · exact h0
      · exact h1
    have : 0 < |h 1| := abs_pos.mpr h1
    constructor <;> positivity
  · have : 0 < |h 0| := abs_pos.mpr h0
    constructor <;> positivity

/-- The gap weights are continuous away from the origin. Lemma 2.4 asks for it. Proof: the weight
is a constant divided by a continuous denominator that is positive for `h ≠ 0`. -/
theorem continuousOn_holderGap (i : Fin 3) : ContinuousOn (holderGap i) {h | h ≠ 0} := by
  have hq₂ := holderGapCoeff_pos i 2
  have hc (j : Fin 2) : Continuous fun h : ℝ^2 ↦ |h j| :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.abs
  refine continuousOn_const.div (Continuous.continuousOn
    (((hc 0).add (continuous_const.mul (hc 1))).sqrt.add
      (continuous_const.mul ((hc 1).add (continuous_const.mul (hc 0))).sqrt))) fun h hh ↦ ?_
  obtain ⟨hA, hB⟩ := holderGap_radicands_pos i hh
  have := Real.sqrt_pos.mpr hA
  have := Real.sqrt_pos.mpr hB
  positivity

/-- **The right derivative of the gap weight along a curve.** If `h` is differentiable at `s`
with `h(s) ≠ 0`, then `s ↦ g_i(h(s))` has the right derivative
`holderGapRate i (h s) h'(s) · g_i(h(s))`. This identifies the two-point damping `d_{g_i}` of
Part I, (D.16), with the rate of the gap weight in Lemma 2.4 along the characteristics. Proof:
`|h₁|` and `|h₂|` have right derivatives along the curve; the chain rule for the square roots
and the inverse applies because the terms under the roots are positive for `h(s) ≠ 0`. -/
theorem hasDerivWithinAt_holderGap {i : Fin 3} {h : ℝ → ℝ^2} {δ : ℝ^2} {s : ℝ}
    (hh : HasDerivAt h δ s) (h0 : h s ≠ 0) :
    HasDerivWithinAt (fun u ↦ holderGap i (h u))
      (FrozenProfile.holderGapRate i (h s) δ * holderGap i (h s)) (Ici s) s := by
  have hq₁ := holderGapCoeff_pos i 0
  have hq₂ := holderGapCoeff_pos i 1
  have hq₃ := holderGapCoeff_pos i 2
  have hcoord (j : Fin 2) : HasDerivAt (fun u ↦ h u j) (δ j) s :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt s hh
  have ha : HasDerivWithinAt (fun u ↦ |h u 0|) (absRate (h s 0) (δ 0)) (Ici s) s :=
    (hcoord 0).hasDerivWithinAt_abs_Ici
  have hb : HasDerivWithinAt (fun u ↦ |h u 1|) (absRate (h s 1) (δ 1)) (Ici s) s :=
    (hcoord 1).hasDerivWithinAt_abs_Ici
  obtain ⟨hA, hB⟩ := holderGap_radicands_pos i h0
  have hs₁ := (ha.add (hb.const_mul (holderGapCoeff i 0 : ℝ))).sqrt hA.ne'
  have hs₂ := (hb.add (ha.const_mul (holderGapCoeff i 1 : ℝ))).sqrt hB.ne'
  have hS₁ := Real.sqrt_pos.mpr hA
  have hS₂ := Real.sqrt_pos.mpr hB
  have hD : 0 < √(|h s 0| + (holderGapCoeff i 0 : ℝ) * |h s 1|) +
      (holderGapCoeff i 2 : ℝ) * √(|h s 1| + (holderGapCoeff i 1 : ℝ) * |h s 0|) := by
    positivity
  have hG := ((hs₁.add (hs₂.const_mul (holderGapCoeff i 2 : ℝ))).inv hD.ne').const_mul
    (1 + (holderGapCoeff i 2 : ℝ) * √(holderGapCoeff i 1 : ℝ))
  have hfun : (fun u ↦ holderGap i (h u)) = fun u ↦
      (1 + (holderGapCoeff i 2 : ℝ) * √(holderGapCoeff i 1 : ℝ)) *
        (√(|h u 0| + (holderGapCoeff i 0 : ℝ) * |h u 1|) +
          (holderGapCoeff i 2 : ℝ) * √(|h u 1| + (holderGapCoeff i 1 : ℝ) * |h u 0|))⁻¹ := by
    funext u
    simp only [holderGap, anisotropicWeight, div_eq_mul_inv]
  rw [hfun, holderGapRate_eq]
  convert hG using 1
  simp only [Pi.add_apply, holderGap, anisotropicWeight]
  field_simp
  ring

/-- **The gap rate is Lipschitz in the increment.** For every `h`,
`|holderGapRate i h (d + e) - holderGapRate i h d| ≤ holderGapRateModulus i h e`. With
`d = b(x) - b(z)` the numerical transport of the certificates and `e = U(x) - U(z)` the
nonlinear velocity, this bounds the change of the two-point damping of Part I, (D.16). Proof:
the rate is a combination with nonnegative coefficients of the right derivatives of `|h₁|` and
`|h₂|`, and each of them changes by at most `|e_j|`. -/
theorem abs_holderGapRate_add_sub_le (i : Fin 3) (h d e : ℝ^2) :
    |FrozenProfile.holderGapRate i h (d + e) - FrozenProfile.holderGapRate i h d| ≤
      holderGapRateModulus i h e := by
  have hq₁ := holderGapCoeff_pos i 0
  have hq₂ := holderGapCoeff_pos i 1
  have hq₃ := holderGapCoeff_pos i 2
  rw [holderGapRate_eq, holderGapRate_eq, holderGapRateModulus]
  simp only [PiLp.add_apply]
  set s₁ := √(|h 0| + (holderGapCoeff i 0 : ℝ) * |h 1|)
  set s₂ := √(|h 1| + (holderGapCoeff i 1 : ℝ) * |h 0|)
  set N₁ := 1 / (2 * s₁) + (holderGapCoeff i 2 : ℝ) * (holderGapCoeff i 1 : ℝ) / (2 * s₂)
  set N₂ := (holderGapCoeff i 0 : ℝ) / (2 * s₁) + (holderGapCoeff i 2 : ℝ) / (2 * s₂)
  have hN₁ : 0 ≤ N₁ := by positivity
  have hN₂ : 0 ≤ N₂ := by positivity
  have hden : 0 ≤ s₁ + (holderGapCoeff i 2 : ℝ) * s₂ := by positivity
  have h₀ := abs_absRate_add_sub_le (h 0) (d 0) (e 0)
  have h₁ := abs_absRate_add_sub_le (h 1) (d 1) (e 1)
  rw [← sub_div, abs_div, abs_neg, abs_of_nonneg hden]
  gcongr
  calc |N₁ * absRate (h 0) (d 0 + e 0) + N₂ * absRate (h 1) (d 1 + e 1) -
        (N₁ * absRate (h 0) (d 0) + N₂ * absRate (h 1) (d 1))| =
        |N₁ * (absRate (h 0) (d 0 + e 0) - absRate (h 0) (d 0)) +
          N₂ * (absRate (h 1) (d 1 + e 1) - absRate (h 1) (d 1))| := by ring_nf
    _ ≤ |N₁ * (absRate (h 0) (d 0 + e 0) - absRate (h 0) (d 0))| +
          |N₂ * (absRate (h 1) (d 1 + e 1) - absRate (h 1) (d 1))| := abs_add_le _ _
    _ = N₁ * |absRate (h 0) (d 0 + e 0) - absRate (h 0) (d 0)| +
          N₂ * |absRate (h 1) (d 1 + e 1) - absRate (h 1) (d 1)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hN₁, abs_of_nonneg hN₂]
    _ ≤ N₁ * |e 0| + N₂ * |e 1| := by gcongr

/-- The signed damping loss on a zero coordinate costs at most the smaller of the numerical
increment and the perturbation budget; other coordinates pay the full budget. Unlike the
absolute estimate this retains the sign of an improvement in the damping. -/
theorem holderGapRate_add_sub_le_signed (i : Fin 3) (h d e b : ℝ^2) (hb : ∀ k, |e k| ≤ b k) :
    FrozenProfile.holderGapRate i h (d + e) - FrozenProfile.holderGapRate i h d ≤
      holderGapRateModulus i h (WithLp.toLp 2 fun k ↦
        if h k = 0 then min |d k| (b k) else b k) := by
  let loss (k : Fin 2) := if h k = 0 then min |d k| (b k) else b k
  have hp k : 0 ≤ loss k := by
    have hk := (abs_nonneg _).trans (hb k)
    dsimp [loss]; split
    · exact le_min (abs_nonneg _) hk
    · exact hk
  have hl k : absRate (h k) (d k) - absRate (h k) (d k + e k) ≤ loss k := by
    by_cases hz : h k = 0
    · simpa [loss, hz, absRate] using (PDE.Analysis.isGreatest_abs_loss (d k)
        ((abs_nonneg _).trans (hb k))).2 ⟨e k, hb k, rfl⟩
    · rw [show loss k = b k by simp [loss, hz]]
      have hb' := (abs_le.mp ((abs_absRate_add_sub_le (h k) (d k) (e k)).trans (hb k))).1
      linarith
  change _ ≤ holderGapRateModulus i h (WithLp.toLp 2 loss)
  rw [holderGapRate_eq, holderGapRate_eq, holderGapRateModulus, ← sub_div, div_neg, ← neg_div]
  simp only [PiLp.add_apply, abs_of_nonneg (hp _)]
  have hq₁ := holderGapCoeff_pos i 0
  have hq₂ := holderGapCoeff_pos i 1
  have hq₃ := holderGapCoeff_pos i 2
  apply div_le_div_of_nonneg_right _ (by positivity)
  set s₁ := √(|h 0| + (holderGapCoeff i 0 : ℝ) * |h 1|)
  set s₂ := √(|h 1| + (holderGapCoeff i 1 : ℝ) * |h 0|)
  set N₁ := 1 / (2 * s₁) + (holderGapCoeff i 2 : ℝ) * (holderGapCoeff i 1 : ℝ) / (2 * s₂)
  set N₂ := (holderGapCoeff i 0 : ℝ) / (2 * s₁) + (holderGapCoeff i 2 : ℝ) / (2 * s₂)
  have h₀ := mul_le_mul_of_nonneg_left (hl 0) (by positivity : 0 ≤ N₁)
  have h₁ := mul_le_mul_of_nonneg_left (hl 1) (by positivity : 0 ≤ N₂)
  linarith

/-- The modulus of the gap rate is positively homogeneous in the increment. -/
theorem holderGapRateModulus_smul (i : Fin 3) (h e : ℝ^2) {q : ℝ} (hq : 0 ≤ q) :
    holderGapRateModulus i h (q • e) = q * holderGapRateModulus i h e := by
  simp only [holderGapRateModulus, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hq]
  ring

/-- The modulus of the gap rate is monotone in the increment: if `|e₀| ≤ ε₀` and `|e₁| ≤ ε₁` then
`holderGapRateModulus i h e ≤ holderGapRateModulus i h ε`. With `e = U(x) - U(z)` this bounds
the nonlinear part of the two-point damping `d_{gᵢ,U}` by bounds of the differences of the
nonlinear velocity. Proof: the modulus is increasing in `|e₀|` and `|e₁|`. -/
theorem holderGapRateModulus_le_of_abs_le (i : Fin 3) (h : ℝ^2) {e ε : ℝ^2}
    (h0 : |e 0| ≤ ε 0) (h1 : |e 1| ≤ ε 1) :
    holderGapRateModulus i h e ≤ holderGapRateModulus i h ε := by
  have hq₁ := holderGapCoeff_pos i 0
  have hq₂ := holderGapCoeff_pos i 1
  have hq₃ := holderGapCoeff_pos i 2
  have hε0 : |e 0| ≤ |ε 0| := h0.trans (le_abs_self _)
  have hε1 : |e 1| ≤ |ε 1| := h1.trans (le_abs_self _)
  simp only [holderGapRateModulus]
  gcongr

end Boussinesq.BoundaryBlowup
