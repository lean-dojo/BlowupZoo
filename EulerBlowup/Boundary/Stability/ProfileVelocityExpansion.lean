/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.ProfileVelocityExpansionHessian
import EulerBlowup.Boundary.Stability.ResidualNearTools

/-!
# The second-order expansion of the profile velocity near the origin

## Motivation

Near the origin the weights of the energy are singular, so a first-order closeness of the 3D
velocity of the truncated profile to the Boussinesq profile velocity is not enough there. To
which order does the difference of the two velocities vanish at the origin, once its strain
part is removed, and with which constant? (step 4 of the Euler outline, the comparison of
Part I, Section 6.4.5; question `bb-euler`)

## The idea

At every comparison time of a bootstrap history, the strain-free difference
`δũ = u(Ψ̄) - ∇^⊥ψ̄ - d (x₀, -x₁)` of the 3D velocity of the truncated profile and the Boussinesq
profile velocity has the near bounds of `IsProfileVelocityExpansion` with constant
`K (δ + ν^{-1/4})` (`exists_isProfileVelocityExpansion`). By
`ProfileVelocityExpansionStream.lean`, on `B(0, R₄)`

`δũ₀ = -∂₁Ê w + G`, `G = (c/2) Ê w³ + Φ₁ g + (c/2) w³ f`, `δũ₁ = ∂₀Ê w + Φ₀ (w - 1)`

with `f = ψ̄ - x₁ ∂₁ψ̄`. The factors have point bounds of an order (`HasOrderBounds`): `Ê` of
order `4` and `∂ₖÊ` of order `3` with constant `O(M + C_l)`, `Φⱼ` and `w - 1` of order `1`, `g` of
order `2` with constant `O(C_l²)` and `f` of order `3`. So `δũ₀` and `δũ₁` have point bounds of
orders `3` and `2`, hence near bounds of orders `5/2` and `3/2`. In their gradients the terms
`∂ₖ∂ⱼÊ w` have near bounds of order `3/2` (`exists_isNearBound_hessian_profileStreamError`) and
the rest has point bounds of orders `2` and `1`.

## Main results

* `exists_isProfileVelocityExpansion`: there are `K ≥ 0` and `ν₁ ≥ 1` such that at every
  comparison time, for `ν ≥ ν₁` and `δ ≤ ν₁⁻¹`, `δũ` has the near bounds of
  `IsProfileVelocityExpansion` with constant `K (δ + ν^{-1/4})` (all profiles with `P.Spec`,
  all `χ` and `ν₂`, all split histories).
* `exists_isProfileVelocityExpansion_of_isSource`: the expansion with constant `K (M + c)` for
  `0 < c < 1/384`, a corrected source with `‖Ω̃‖_{X₁} ≤ M` and `|Ψ_xy(0)| ≤ B` (all profiles
  with `P.Spec`, all truncation cutoffs, all supported rescaled streams).
* `hasOrderBounds_horizontal`, `hasOrderBounds_vertical`, `hasOrderBounds_horizontal_deriv`,
  `hasOrderBounds_vertical_deriv`: the orders of the two parts and of their gradients from the
  orders of the factors (all factors with the stated point bounds).
* `hasOrderBounds_inverseFactor_pow`, `hasOrderBounds_inverseFactor_sub_one`,
  `hasOrderBounds_wallCancellation` and their derivative forms: the factors `w`, `w - 1`, `g`.
* `IsProfileVelocityExpansion.mono`: a larger constant.

## Relations

The formulas of `δũ` are `correctedVelocityDifference_zero_eq` and
`correctedVelocityDifference_one_eq` (`ProfileVelocityExpansionStream.lean`). The bounds of the
error stream are `exists_profileStreamError_bounds` and
`exists_isNearBound_hessian_profileStreamError` (`ProfileVelocityExpansionHessian.lean`), the
corrected source is bounded by `exists_isSource_correctedProfileSource`
(`ProfileVelocityExpansionSource.lean`), and the bounds of the profile stream are
`exists_streamFunction_near_bounds` (`ProfileVelocityExpansionFactors.lean`). The predicate
`IsProfileVelocityExpansion` and the near bounds are defined in `NearBounds.lean`.

`FiniteRankLocalNear.lean` and `ResidualEstimate.lean` use
`exists_isProfileVelocityExpansion` for the terms of the comparisons near the origin that
contain the profile velocity.

## What stays open

Nothing in this module beyond the hypothesis `P.Spec`. The constants `K` and `ν₁` are not
computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Section 6.4.5.
-/

@[expose] public noncomputable section

open PDE (partialDeriv_add partialDeriv_congr_nhds)

open PDE (partialDeriv_coord partialDeriv_mul)

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow PDE.Common
open GreenFunction (quadrantPotential)
open scoped Topology

set_option linter.missingDocs true

variable {P : FrozenProfile} {D : FiniteRankData} {c : ℝ}

/-! ### The algebra of the expansion -/

section Algebra

variable {E w g Φ f : ℝ^2 → ℝ} {y : ℝ^2} {e a q : ℝ}

/-- `∂ₖ(-(u v) + G) = -(∂ₖu v) + (-(u ∂ₖv) + ∂ₖG)` at a point of differentiability. -/
theorem partialDeriv_neg_mul_add {u v G : ℝ^2 → ℝ} {x : ℝ^2} (k : Fin 2)
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (hG : DifferentiableAt ℝ G x) :
    (∂[k] fun z ↦ -(u z * v z) + G z) x =
      -((∂[k] u) x * v x) + (-(u x * (∂[k] v) x) + (∂[k] G) x) := by
  rw [partialDeriv_add (f := fun z ↦ -(u z * v z)) (hu.mul hv).neg hG]
  simp only [PDE.partialDeriv_neg_fun]
  rw [partialDeriv_mul hu hv]
  ring

/-- `∂ₖ(u v + G) = ∂ₖu v + (u ∂ₖv + ∂ₖG)` at a point of differentiability. -/
theorem partialDeriv_mul_add {u v G : ℝ^2 → ℝ} {x : ℝ^2} (k : Fin 2)
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (hG : DifferentiableAt ℝ G x) :
    (∂[k] fun z ↦ u z * v z + G z) x = (∂[k] u) x * v x + (u x * (∂[k] v) x + (∂[k] G) x) := by
  rw [partialDeriv_add (f := fun z ↦ u z * v z) (hu.mul hv) hG, partialDeriv_mul hu hv]
  ring

/-- `∂ₖ(φ + m xⱼ) = ∂ₖφ + m δₖⱼ` at a point of differentiability of `φ`. -/
theorem partialDeriv_add_const_mul_coord {φ : ℝ^2 → ℝ} {x : ℝ^2} (hφ : DifferentiableAt ℝ φ x)
    (m : ℝ) (j k : Fin 2) :
    (∂[k] fun z ↦ φ z + m * z j) x = (∂[k] φ) x + m * (if k = j then 1 else 0) := by
  rw [partialDeriv_add (g := fun z ↦ m * z j) hφ
    ((differentiableAt_const m).mul (EuclideanSpace.proj j : ℝ^2 →L[ℝ] ℝ).differentiableAt)]
  simp only [PDE.partialDeriv_const_mul_fun, partialDeriv_coord]

/-- Point bounds of `φ + m xⱼ` of order `1`. -/
theorem HasOrderBounds.add_const_mul_coord {φ : ℝ^2 → ℝ} (h : HasOrderBounds φ y 1 a) (m : ℝ)
    (j : Fin 2) : HasOrderBounds (fun z ↦ φ z + m * z j) y 1 (a + |m|) :=
  (h.add ((hasOrderBounds_coord j y).const_mul m)).mono (le_of_eq (by ring))

/-- Point bounds of `∂ₖ(φ + m xⱼ)` of order `0`. -/
theorem HasOrderBounds.partialDeriv_add_const_mul_coord {φ : ℝ^2 → ℝ} {k : Fin 2}
    (hφ : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ φ z) (h : HasOrderBounds (∂[k] φ) y 0 a) (m : ℝ)
    (j : Fin 2) : HasOrderBounds (∂[k] fun z ↦ φ z + m * z j) y 0 (a + |m|) := by
  have hc : HasOrderBounds (fun _ : ℝ^2 ↦ m * (if k = j then 1 else 0)) y 0 |m| :=
    ⟨abs_nonneg m, (PDE.HasPointBounds.const _).mono
      (by rw [pow_zero, mul_one, abs_mul]; split_ifs <;> simp) (by positivity)⟩
  exact (h.add hc).congr (hφ.mono fun z hz ↦
    (_root_.Euler.BoundaryBlowup.partialDeriv_add_const_mul_coord hz m j k).symm)

/-- **The horizontal part has point bounds of order `3`**. -/
theorem hasOrderBounds_horizontal (hy : ‖y‖ ≤ 2) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hE0 : HasOrderBounds E y 4 e) (hE1 : HasOrderBounds (∂[1] E) y 3 e)
    (hw : HasOrderBounds w y 0 8) (hw3 : HasOrderBounds (fun z ↦ w z ^ 3) y 0 64)
    (hΦ : HasOrderBounds Φ y 1 a) (hg : HasOrderBounds g y 2 (24 * c ^ 2))
    (hf : HasOrderBounds f y 3 q) :
    HasOrderBounds (fun z ↦ -((∂[1] E) z * w z) +
      (c / 2 * (E z * w z ^ 3) + Φ z * g z + c / 2 * (w z ^ 3 * f z))) y 3
      (300 * e + 100 * a * c ^ 2 + 200 * q * c) := by
  have he := hE0.nonneg
  have ha := hΦ.nonneg
  have hq := hf.nonneg
  have h2 := ((hE0.mul hw3 hy).lower (n := 3) (m := 1) hy).const_mul (c / 2)
  have h4 := (hw3.mul hf hy).const_mul (c / 2)
  refine ((hE1.mul hw hy).neg.add ((h2.add (hΦ.mul hg hy)).add h4)).mono ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ c / 2)]
  have : c * e ≤ e := mul_le_of_le_one_left he hc1
  nlinarith [mul_nonneg ha (sq_nonneg c), mul_nonneg hc0 hq]

/-- **The vertical part has point bounds of order `2`**. -/
theorem hasOrderBounds_vertical (hy : ‖y‖ ≤ 2) (hE1 : HasOrderBounds (∂[0] E) y 3 e)
    (hw : HasOrderBounds w y 0 8) (hΦ : HasOrderBounds Φ y 1 a)
    (hw1 : HasOrderBounds (fun z ↦ w z - 1) y 1 (4 * c)) :
    HasOrderBounds (fun z ↦ (∂[0] E) z * w z + Φ z * (w z - 1)) y 2 (64 * e + 16 * a * c) :=
  (((hE1.mul hw hy).lower (n := 2) (m := 1) hy).add (hΦ.mul hw1 hy)).mono (le_of_eq (by ring))

/-- **The gradient of the horizontal part without `-∂ₖ∂₁Ê w` has point bounds of order `2`**. -/
theorem hasOrderBounds_horizontal_deriv (hy : ‖y‖ ≤ 2) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {k : Fin 2}
    (hdE : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ E z)
    (hdw3 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ (fun z ↦ w z ^ 3) z)
    (hdΦ : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ Φ z) (hdg : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ g z)
    (hdf : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z)
    (hE0 : HasOrderBounds E y 4 e) (hE1 : ∀ j : Fin 2, HasOrderBounds (∂[j] E) y 3 e)
    (hw3 : HasOrderBounds (fun z ↦ w z ^ 3) y 0 64) (hDw : HasOrderBounds (∂[k] w) y 0 (24 * c))
    (hDw3 : HasOrderBounds (∂[k] fun z ↦ w z ^ 3) y 0 (480 * c))
    (hΦ : HasOrderBounds Φ y 1 a) (hDΦ : HasOrderBounds (∂[k] Φ) y 0 a)
    (hg : HasOrderBounds g y 2 (24 * c ^ 2)) (hDg : HasOrderBounds (∂[k] g) y 1 (84 * c ^ 2))
    (hf : HasOrderBounds f y 3 q) (hDf : HasOrderBounds (∂[k] f) y 2 q) :
    HasOrderBounds (fun z ↦ -((∂[1] E) z * (∂[k] w) z) +
      (∂[k] fun z ↦ c / 2 * (E z * w z ^ 3) + Φ z * g z + c / 2 * (w z ^ 3 * f z)) z) y 2
      (4500 * e + 500 * a * c ^ 2 + 2100 * q * c) := by
  have he := hE0.nonneg
  have ha := hΦ.nonneg
  have hq := hf.nonneg
  have hd₁ : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ (fun z ↦ c / 2 * (E z * w z ^ 3)) z :=
    (hdE.and hdw3).mono fun z hz ↦ (hz.1.mul hz.2).const_mul _
  have hd₂ : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ (fun z ↦ Φ z * g z) z :=
    (hdΦ.and hdg).mono fun z hz ↦ hz.1.mul hz.2
  have hd₃ : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ (fun z ↦ c / 2 * (w z ^ 3 * f z)) z :=
    (hdw3.and hdf).mono fun z hz ↦ (hz.1.mul hz.2).const_mul _
  have h₁ := ((HasOrderBounds.partialDeriv_mul hdE hdw3 (hE1 k) hw3
    (hE0.lower (n := 3) (m := 1) hy) hDw3 rfl hy).lower (n := 2) (m := 1) hy).partialDeriv_const_mul
      (c / 2)
  have h₂ := HasOrderBounds.partialDeriv_mul hdΦ hdg hDΦ hg hΦ hDg rfl hy
  have h₃ := (HasOrderBounds.partialDeriv_mul hdw3 hdf hDw3 (hf.lower (n := 2) (m := 1) hy) hw3 hDf
    rfl hy).partialDeriv_const_mul (c / 2)
  have hG := HasOrderBounds.partialDeriv_add
    (f := fun z ↦ c / 2 * (E z * w z ^ 3) + Φ z * g z)
    ((hd₁.and hd₂).mono fun z hz ↦ hz.1.add hz.2) hd₃
    (HasOrderBounds.partialDeriv_add hd₁ hd₂ h₁ h₂) h₃
  refine ((((hE1 1).mul hDw hy).lower (n := 2) (m := 1) hy).neg.add hG).mono ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ c / 2)]
  have h1 : c * e ≤ e := mul_le_of_le_one_left he hc1
  have h2 : c * (c * e) ≤ e := (mul_le_of_le_one_left (mul_nonneg hc0 he) hc1).trans h1
  have h3 : c * (c * q) ≤ c * q := mul_le_of_le_one_left (mul_nonneg hc0 hq) hc1
  nlinarith [mul_nonneg ha (sq_nonneg c), mul_nonneg hc0 hq]

/-- **The gradient of the vertical part without `∂ₖ∂₀Ê w` has point bounds of order `1`**. -/
theorem hasOrderBounds_vertical_deriv (hy : ‖y‖ ≤ 2) {k : Fin 2}
    (hdΦ : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ Φ z)
    (hdw1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ (fun z ↦ w z - 1) z)
    (hE1 : HasOrderBounds (∂[0] E) y 3 e) (hDw : HasOrderBounds (∂[k] w) y 0 (24 * c))
    (hw1 : HasOrderBounds (fun z ↦ w z - 1) y 1 (4 * c))
    (hDw1 : HasOrderBounds (∂[k] fun z ↦ w z - 1) y 0 (24 * c))
    (hΦ : HasOrderBounds Φ y 1 a) (hDΦ : HasOrderBounds (∂[k] Φ) y 0 a) :
    HasOrderBounds (fun z ↦ (∂[0] E) z * (∂[k] w) z + (∂[k] fun z ↦ Φ z * (w z - 1)) z) y 1
      (384 * e * c + 112 * a * c) :=
  ((((hE1.mul hDw hy).lower (n := 1) (m := 2) hy)).add
    (HasOrderBounds.partialDeriv_mul hdΦ hdw1 hDΦ hw1 hΦ hDw1 rfl hy)).mono (le_of_eq (by ring))

end Algebra

/-! ### The factors `w`, `w - 1` and `g` -/

/-- The powers of `w` have point bounds of order `0` for `|c x₁| ≤ 1/4`. -/
theorem hasOrderBounds_inverseFactor_pow (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {y : ℝ^2}
    (hy : |c * y 1| ≤ 1 / 4) (n : ℕ) :
    HasOrderBounds (fun z ↦ inverseFactor c z ^ n) y 0 ((n + 1) * 2 ^ (n + 1)) := by
  have h := hasPointBounds_inverseFactor_pow hy n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 : (0 : ℝ) ≤ 2 ^ n := by positivity
  refine HasOrderBounds.of_hasPointBounds h (by positivity) ?_ ?_
  · rw [pow_zero, mul_one, pow_succ]; nlinarith
  · rw [Nat.zero_sub, pow_zero, mul_one, abs_of_nonneg hc0, pow_succ]
    have : (n : ℝ) * c * (2 ^ n * 2) ≤ n * 1 * (2 ^ n * 2) := by gcongr
    linarith

/-- The partial derivatives of the powers of `w` have point bounds of order `0` for
`|c x₁| < 1/4`. -/
theorem hasOrderBounds_partialDeriv_inverseFactor_pow (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {y : ℝ^2}
    (hy : |c * y 1| < 1 / 4) (n : ℕ) (k : Fin 2) :
    HasOrderBounds (∂[k] fun z ↦ inverseFactor c z ^ n) y 0 (n * (n + 2) * c * 2 ^ (n + 2)) := by
  have hopen : ∀ᶠ z in 𝓝 y, |c * z 1| < 1 / 4 := by
    have hcont : Continuous fun z : ℝ^2 ↦ |c * z 1| := by fun_prop
    exact hcont.continuousAt.eventually (gt_mem_nhds hy)
  have hr : ∀ z : ℝ^2, |c * z 1| < 1 / 4 → 0 < radius c z := fun z hz ↦ by
    linarith [(radius_bounds_of_abs_le hz.le).1]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hP : (0 : ℝ) ≤ 2 ^ (n + 2) := by positivity
  by_cases hk : k = 1
  · subst hk
    have hev : (fun z ↦ n * (c / 2) * inverseFactor c z ^ (n + 2)) =ᶠ[𝓝 y]
        ∂[1] fun z ↦ inverseFactor c z ^ n :=
      hopen.mono fun z hz ↦ by rw [partialDeriv_inverseFactor_pow (hr z hz) n 1]; simp
    refine HasOrderBounds.congr ?_ hev
    have h := (hasPointBounds_inverseFactor_pow hy.le (n + 2)).const_mul (n * (c / 2))
    refine HasOrderBounds.of_hasPointBounds h (by positivity) ?_ ?_
    · rw [abs_of_nonneg (by positivity), pow_zero, mul_one]
      have := mul_nonneg (mul_nonneg (mul_nonneg hn hc0) hP) (by positivity : (0 : ℝ) ≤ n + 3 / 2)
      nlinarith
    · rw [abs_of_nonneg (by positivity), Nat.zero_sub, pow_zero, mul_one, abs_of_nonneg hc0,
        pow_succ 2 (n + 2)]
      push_cast
      have := mul_nonneg (mul_nonneg (mul_nonneg hn (by positivity : (0 : ℝ) ≤ n + 2))
        (mul_nonneg hc0 hP)) (sub_nonneg.2 hc1)
      nlinarith
  · have hev : (fun _ : ℝ^2 ↦ (0 : ℝ)) =ᶠ[𝓝 y] ∂[k] fun z ↦ inverseFactor c z ^ n :=
      hopen.mono fun z hz ↦ by rw [partialDeriv_inverseFactor_pow (hr z hz) n k]; simp [hk]
    exact ⟨by positivity, ((PDE.HasPointBounds.const (x := y) (0 : ℝ)).mono
      (by rw [abs_zero]; positivity) (by positivity)).congr hev⟩

/-- `w - 1` has point bounds of order `1` for `|c x₁| ≤ 1/4`. -/
theorem hasOrderBounds_inverseFactor_sub_one (hc0 : 0 ≤ c) {y : ℝ^2} (hy : |c * y 1| ≤ 1 / 4) :
    HasOrderBounds (fun z ↦ inverseFactor c z - 1) y 1 (4 * c) := by
  have h := (hasPointBounds_inverseFactor_pow hy 1).congr
    (Filter.Eventually.of_forall fun z ↦ pow_one (inverseFactor c z))
  obtain ⟨-, -, hw⟩ := inverseFactor_bounds_of_abs_le hy
  have hy1 : |y 1| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y 1
  refine ⟨by positivity, ⟨h.differentiableAt.sub_const 1, ?_, ?_⟩⟩
  · rw [pow_one]
    calc |inverseFactor c y - 1| ≤ 2 * |c * y 1| := hw
      _ = 2 * c * |y 1| := by rw [abs_mul, abs_of_nonneg hc0]; ring
      _ ≤ 4 * c * ‖y‖ := by nlinarith [abs_nonneg (y 1)]
  · rw [fderiv_sub_const, Nat.sub_self, pow_zero, mul_one]
    refine h.norm_fderiv_le.trans (le_of_eq ?_)
    rw [abs_of_nonneg hc0]; push_cast; ring

/-- `∂ₖ(w - 1) = ∂ₖw`. -/
theorem partialDeriv_inverseFactor_sub_one (k : Fin 2) :
    (∂[k] fun z ↦ inverseFactor c z - 1) = ∂[k] (inverseFactor c) := by
  funext z
  change fderiv ℝ (fun z ↦ inverseFactor c z - 1) z (EuclideanSpace.single k 1) =
    fderiv ℝ (inverseFactor c) z (EuclideanSpace.single k 1)
  rw [fderiv_sub_const]

/-- The cancellation `g` has point bounds of order `2` for `|c x₁| ≤ 1/4`. -/
theorem hasOrderBounds_wallCancellation {y : ℝ^2} (hy : |c * y 1| ≤ 1 / 4) :
    HasOrderBounds (wallCancellation c) y 2 (24 * c ^ 2) := by
  have hy1 : |y 1| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y 1
  have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
  refine HasOrderBounds.of_hasPointBounds (hasPointBounds_wallCancellation hy) (by positivity)
    ?_ ?_
  · have h : y 1 ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy1 2
    have := mul_le_mul_of_nonneg_left h hc2
    nlinarith [mul_nonneg hc2 (sq_nonneg ‖y‖)]
  · rw [show 2 - 1 = 1 from rfl, pow_one]
    exact mul_le_mul_of_nonneg_left hy1 (by positivity)

/-- The partial derivatives of `g` have point bounds of order `1` for `|c x₁| ≤ 1/4`. -/
theorem hasOrderBounds_partialDeriv_wallCancellation {y : ℝ^2} (hy : |c * y 1| ≤ 1 / 4)
    (k : Fin 2) : HasOrderBounds (∂[k] (wallCancellation c)) y 1 (84 * c ^ 2) := by
  have hy1 : |y 1| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y 1
  refine HasOrderBounds.of_hasPointBounds (hasPointBounds_partialDeriv_wallCancellation hy k)
    (by positivity) ?_ ?_
  · rw [pow_one]
    have := mul_le_mul_of_nonneg_left hy1 (by positivity : (0 : ℝ) ≤ 24 * c ^ 2)
    nlinarith [mul_nonneg (sq_nonneg c) (norm_nonneg y)]
  · rw [Nat.sub_self, pow_zero, mul_one]

/-! ### The expansion -/

/-- The open set `{x₁ > 0, |x| < 2, |c x₁| < 1/4, |x| < R₄}` on which the formulas of `δũ` and
the point bounds of the factors hold. -/
private def expansionDomain (c : ℝ) : Set (ℝ^2) :=
  {z | 0 < z 1 ∧ ‖z‖ < 2 ∧ |c * z 1| < 1 / 4 ∧ ‖z‖ < cutoffRadius c 4}

private theorem isOpen_expansionDomain (c : ℝ) : IsOpen (expansionDomain c) := by
  have h1 : Continuous fun z : ℝ^2 ↦ z 1 :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous
  exact (isOpen_lt continuous_const h1).inter ((isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_lt (continuous_const.mul h1).abs continuous_const).inter
      (isOpen_lt continuous_norm continuous_const)))

private theorem mem_expansionDomain (hc : 0 < c) (hc1 : c < 1 / 384) {x : ℝ^2} (hx1 : 0 < x 1)
    (hx3 : ‖x‖ ≤ 3 / 2) : x ∈ expansionDomain c := by
  have hx : |x 1| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x 1
  have hcx : c * ‖x‖ < 1 / 256 := by nlinarith [norm_nonneg x]
  have hR : c * cutoffRadius c 4 = 1 / 256 := by rw [mul_cutoffRadius hc.ne']; norm_num
  change 0 < x 1 ∧ ‖x‖ < 2 ∧ |c * x 1| < 1 / 4 ∧ ‖x‖ < cutoffRadius c 4
  refine ⟨hx1, by linarith, ?_, lt_of_mul_lt_mul_left (hcx.trans_eq hR.symm) hc.le⟩
  rw [abs_mul, abs_of_pos hc]
  nlinarith [abs_nonneg (x 1)]

/-- Monotonicity of `IsProfileVelocityExpansion` in the constant. -/
theorem IsProfileVelocityExpansion.mono {Ψ : ℝ^2 → ℝ} {A B : ℝ}
    (h : IsProfileVelocityExpansion P c Ψ A) (hAB : A ≤ B) :
    IsProfileVelocityExpansion P c Ψ B :=
  ⟨h.horizontal.mono hAB, h.vertical.mono hAB, fun k ↦ (h.horizontal_deriv k).mono hAB,
    fun k ↦ (h.vertical_deriv k).mono hAB⟩

/-- The order bounds of the inverse factor `w`, of `w³` and of `w - 1`, and of their first
derivatives, at a point with `|c x₁| < 1/4`, for `0 ≤ c ≤ 1`. -/
private theorem inverseFactor_orderBounds (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {z : ℝ^2}
    (hcz : |c * z 1| < 1 / 4) :
    HasOrderBounds (inverseFactor c) z 0 8 ∧
      HasOrderBounds (fun x ↦ inverseFactor c x ^ 3) z 0 64 ∧
      (∀ k : Fin 2, HasOrderBounds (∂[k] (inverseFactor c)) z 0 (24 * c)) ∧
      (∀ k : Fin 2, HasOrderBounds (∂[k] fun x ↦ inverseFactor c x ^ 3) z 0 (480 * c)) ∧
      HasOrderBounds (fun x ↦ inverseFactor c x - 1) z 1 (4 * c) ∧
      ∀ k : Fin 2, HasOrderBounds (∂[k] fun x ↦ inverseFactor c x - 1) z 0 (24 * c) := by
  have bDw : ∀ k : Fin 2, HasOrderBounds (∂[k] (inverseFactor c)) z 0 (24 * c) := by
    intro k
    have h := hasOrderBounds_partialDeriv_inverseFactor_pow hc0 hc1 hcz 1 k
    rw [show (fun x ↦ inverseFactor c x ^ 1) = inverseFactor c from
      funext fun x ↦ pow_one _] at h
    exact h.mono (le_of_eq (by push_cast; ring))
  refine ⟨((hasOrderBounds_inverseFactor_pow hc0 hc1 hcz.le 1).mono (by norm_num)).congr
      (Filter.Eventually.of_forall fun x ↦ pow_one _),
    (hasOrderBounds_inverseFactor_pow hc0 hc1 hcz.le 3).mono (by norm_num), bDw,
    fun k ↦ (hasOrderBounds_partialDeriv_inverseFactor_pow hc0 hc1 hcz 3 k).mono
      (le_of_eq (by push_cast; ring)),
    hasOrderBounds_inverseFactor_sub_one hc0 hcz.le, fun k ↦ ?_⟩
  rw [partialDeriv_inverseFactor_sub_one]
  exact bDw k

/-- The order bounds of the profile stream near the origin: there is `Kψ ≥ 0` such that for
every `m` and every `z` with `z₁ > 0` and `|z| < 2`, `∂₁ψ̄ + m x₀` and `∂₀ψ̄ + m x₁` vanish to
order one with constant `Kψ + |m|` and so do their derivatives to order zero, and
`ψ̄ - x₁ ∂₁ψ̄` and its derivatives vanish to the orders three and two with constant `Kψ`. -/
private theorem exists_profileStream_orderBounds (hP : P.Spec) {χ : ℝ → ℝ}
    (hχ : IsTruncationCutoff χ) :
    ∃ Kψ, 0 ≤ Kψ ∧ ∀ (m : ℝ) (z : ℝ^2), 0 < z 1 → ‖z‖ < 2 →
      HasOrderBounds (fun x ↦ (∂[1] P.streamFunction) x + m * x 0) z 1 (Kψ + |m|) ∧
      HasOrderBounds (fun x ↦ (∂[0] P.streamFunction) x + m * x 1) z 1 (Kψ + |m|) ∧
      (∀ j k : Fin 2, HasOrderBounds (∂[k] fun x ↦ (∂[j] P.streamFunction) x + m * x (1 - j))
        z 0 (Kψ + |m|)) ∧
      HasOrderBounds (fun x ↦ P.streamFunction x - x 1 * (∂[1] P.streamFunction) x) z 3 Kψ ∧
      ∀ k : Fin 2, HasOrderBounds
        (∂[k] fun x ↦ P.streamFunction x - x 1 * (∂[1] P.streamFunction) x) z 2 Kψ := by
  obtain ⟨Kψ, hKψ, hψ⟩ := hP.exists_streamFunction_factor_bounds hχ
  refine ⟨Kψ, hKψ, fun m z hz1 hz2 ↦ ?_⟩
  obtain ⟨h1, h0, h2, h3, h4⟩ := hψ z hz1 hz2
  have hU : ∀ᶠ x in 𝓝 z, 0 < x 1 ∧ ‖x‖ < 2 := by
    have hc : Continuous fun x : ℝ^2 ↦ x 1 :=
      (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous
    exact ((isOpen_lt continuous_const hc).inter
      (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hz1, hz2⟩
  refine ⟨(HasOrderBounds.of_hasPointBounds h1 hKψ (by rw [pow_one])
      (by rw [Nat.sub_self, pow_zero, mul_one])).add_const_mul_coord m 0,
    (HasOrderBounds.of_hasPointBounds h0 hKψ (by rw [pow_one])
      (by rw [Nat.sub_self, pow_zero, mul_one])).add_const_mul_coord m 1, fun j k ↦ ?_,
    HasOrderBounds.of_hasPointBounds h3 hKψ le_rfl (le_of_eq (by norm_num)),
    fun k ↦ HasOrderBounds.of_hasPointBounds (h4 k) hKψ le_rfl (le_of_eq (by norm_num))⟩
  refine HasOrderBounds.partialDeriv_add_const_mul_coord ?_
    (HasOrderBounds.of_hasPointBounds (h2 k j) hKψ (by rw [pow_zero, mul_one])
      (by rw [Nat.zero_sub, pow_zero, mul_one])) m (1 - j)
  refine hU.mono fun x hx ↦ ?_
  obtain ⟨h1', h0', -⟩ := hψ x hx.1 hx.2
  fin_cases j
  · exact h0'.differentiableAt
  · exact h1'.differentiableAt

/-- **The expansion for an `X₁` corrected source**: for `0 < c < 1/384`, `‖Ω̃‖_{X₁} ≤ M` and
`|Ψ_xy(0)| ≤ B`, the difference `δũ` has the near bounds of `IsProfileVelocityExpansion` with
constant `K (M + c)`. -/
theorem exists_isProfileVelocityExpansion_of_isSource (hP : P.Spec) {χ : ℝ → ℝ}
    (hχ : IsTruncationCutoff χ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ K, 0 ≤ K ∧ ∀ ⦃c M S : ℝ⦄ ⦃ω Ψ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S ω Ψ →
      c < 1 / 384 → IsSource (correctedProfileSource P c ω Ψ) M →
      IsHalfPlaneStream (mainSource c ω Ψ) (quadrantPotential (mainSource c ω Ψ)) →
      |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] Ψ)) 0| ≤ B →
      IsProfileVelocityExpansion P c Ψ (K * (M + c)) := by
  obtain ⟨KE, hKE, hEb⟩ := exists_profileStreamError_bounds (P := P) B hB
  obtain ⟨KD, hKD, hD2⟩ := exists_isNearBound_hessian_profileStreamError (P := P) B hB
  obtain ⟨Kψ, hKψ, hψ⟩ := exists_profileStream_orderBounds hP hχ
  set K := 40000 * KE + 12000 * (Kψ + 66) + 200 * KD with hK
  refine ⟨K, by positivity, fun c M S ω Ψ hS hc hsrc hΩ hBs ↦ ?_⟩
  have hc0 : 0 < c := hS.scale_pos
  have hc1 : c ≤ 1 := by linarith
  have hM := hsrc.nonneg
  have hm := (abs_coefficients_le hM hsrc.continuousOn hsrc.odd
    ((weightedNorm_growWeight_le_sourceNorm _).trans hsrc.norm_le)).1
  have hEz := hEb hc0.le hc1 hsrc hBs
  have hHess := hD2 hc0.le hc1 hsrc hBs
  -- the formulas of `δũ` on the domain
  have hF0 : ∀ z ∈ expansionDomain c, correctedVelocityDifference P c Ψ 0 z =
      -((∂[1] (profileStreamError P c ω Ψ)) z * inverseFactor c z) +
        (c / 2 * (profileStreamError P c ω Ψ z * inverseFactor c z ^ 3) +
          ((∂[1] P.streamFunction) z + mixedCoefficient (correctedProfileSource P c ω Ψ) * z 0) *
            wallCancellation c z +
          c / 2 * (inverseFactor c z ^ 3 *
            (P.streamFunction z - z 1 * (∂[1] P.streamFunction) z))) := by
    intro z hz
    obtain ⟨hz1, -, -, hzR⟩ := hz
    rw [correctedVelocityDifference_zero_eq hP hS hsrc hΩ hz1 hzR]
    ring
  have hF1 : ∀ z ∈ expansionDomain c, correctedVelocityDifference P c Ψ 1 z =
      (∂[0] (profileStreamError P c ω Ψ)) z * inverseFactor c z +
        ((∂[0] P.streamFunction) z + mixedCoefficient (correctedProfileSource P c ω Ψ) * z 1) *
          (inverseFactor c z - 1) := by
    intro z hz
    obtain ⟨hz1, -, -, hzR⟩ := hz
    exact correctedVelocityDifference_one_eq hP hS hsrc hΩ hz1 hzR
  generalize profileStreamError P c ω Ψ = E at hEz hHess hF0 hF1
  generalize mixedCoefficient (correctedProfileSource P c ω Ψ) = m at hm hF0 hF1
  have hopen := isOpen_expansionDomain c
  have hnb : ∀ z ∈ expansionDomain c, ∀ᶠ x in 𝓝 z, x ∈ expansionDomain c :=
    fun z hz ↦ hopen.mem_nhds hz
  have hnorm : ∀ z ∈ expansionDomain c, ‖z‖ ≤ 2 := fun z hz ↦ by
    obtain ⟨-, h, -⟩ := hz; exact h.le
  have hzψ : ∀ z ∈ expansionDomain c, 0 < z 1 ∧ ‖z‖ < 2 := fun z hz ↦ by
    obtain ⟨h1, h2, -⟩ := hz; exact ⟨h1, h2⟩
  have hcz : ∀ z ∈ expansionDomain c, |c * z 1| < 1 / 4 := fun z hz ↦ by
    obtain ⟨-, -, h, -⟩ := hz; exact h
  -- the error stream
  have bE0 : ∀ z ∈ expansionDomain c, HasOrderBounds E z 4 (2 * KE * (M + c)) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := hzψ z hz
    obtain ⟨hr, -, h1, h0⟩ := hEz z hz1 hz2
    have hp : 0 ≤ KE * (M + c) * ‖z‖ ^ 4 := by positivity
    refine ⟨by positivity, ⟨hr.differentiableAt (by norm_num), by linarith, ?_⟩⟩
    refine (norm_fderiv_le_abs_add_abs E z).trans ?_
    rw [show (4 - 1 : ℕ) = 3 from rfl]
    linarith [h1 0, h1 1]
  have bE1 : ∀ z ∈ expansionDomain c, ∀ j : Fin 2,
      HasOrderBounds (∂[j] E) z 3 (2 * KE * (M + c)) := by
    intro z hz j
    obtain ⟨hz1, hz2⟩ := hzψ z hz
    obtain ⟨hr, h2, h1, -⟩ := hEz z hz1 hz2
    have hp : 0 ≤ KE * (M + c) * ‖z‖ ^ 3 := by positivity
    refine ⟨by positivity, ⟨(hr.partialDeriv j (k := 1) (by norm_num)).differentiableAt
      (by norm_num), by linarith [h1 j], ?_⟩⟩
    refine (norm_fderiv_le_abs_add_abs _ z).trans ?_
    rw [show (3 - 1 : ℕ) = 2 from rfl]
    linarith [h2 j 0, h2 j 1]
  -- the factors `w`, `w - 1` and `g`
  have hfac := fun z hz ↦ inverseFactor_orderBounds hc0.le hc1 (hcz z hz)
  have bw := fun z hz ↦ (hfac z hz).1
  have bw3 := fun z hz ↦ (hfac z hz).2.1
  have bDw := fun z hz ↦ (hfac z hz).2.2.1
  have bDw3 := fun z hz ↦ (hfac z hz).2.2.2.1
  have bw1 := fun z hz ↦ (hfac z hz).2.2.2.2.1
  have bDw1 := fun z hz ↦ (hfac z hz).2.2.2.2.2
  have bg : ∀ z ∈ expansionDomain c, HasOrderBounds (wallCancellation c) z 2 (24 * c ^ 2) :=
    fun z hz ↦ hasOrderBounds_wallCancellation (hcz z hz).le
  have bDg : ∀ z ∈ expansionDomain c, ∀ k : Fin 2,
      HasOrderBounds (∂[k] (wallCancellation c)) z 1 (84 * c ^ 2) :=
    fun z hz k ↦ hasOrderBounds_partialDeriv_wallCancellation (hcz z hz).le k
  -- the profile stream
  have hΦ := fun z hz ↦ hψ m z (hzψ z hz).1 (hzψ z hz).2
  have bΦ₁ := fun z hz ↦ (hΦ z hz).1
  have bΦ₀ := fun z hz ↦ (hΦ z hz).2.1
  have bDΦ := fun z hz ↦ (hΦ z hz).2.2.1
  have bf := fun z hz ↦ (hΦ z hz).2.2.2.1
  have bDf := fun z hz ↦ (hΦ z hz).2.2.2.2
  -- differentiability on the domain
  have evE : ∀ z ∈ expansionDomain c, ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ E x := fun z hz ↦
    (hnb z hz).mono fun x hx ↦ (bE0 x hx).bounds.differentiableAt
  have evw3 : ∀ z ∈ expansionDomain c, ∀ᶠ x in 𝓝 z,
      DifferentiableAt ℝ (fun x ↦ inverseFactor c x ^ 3) x := fun z hz ↦
    (hnb z hz).mono fun x hx ↦ (bw3 x hx).bounds.differentiableAt
  have evw1 : ∀ z ∈ expansionDomain c, ∀ᶠ x in 𝓝 z,
      DifferentiableAt ℝ (fun x ↦ inverseFactor c x - 1) x := fun z hz ↦
    (hnb z hz).mono fun x hx ↦ (bw1 x hx).bounds.differentiableAt
  have evg : ∀ z ∈ expansionDomain c, ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ (wallCancellation c) x :=
    fun z hz ↦ (hnb z hz).mono fun x hx ↦ (bg x hx).bounds.differentiableAt
  have evΦ₁ : ∀ z ∈ expansionDomain c, ∀ᶠ x in 𝓝 z,
      DifferentiableAt ℝ (fun x ↦ (∂[1] P.streamFunction) x + m * x 0) x := fun z hz ↦
    (hnb z hz).mono fun x hx ↦ (bΦ₁ x hx).bounds.differentiableAt
  have evΦ₀ : ∀ z ∈ expansionDomain c, ∀ᶠ x in 𝓝 z,
      DifferentiableAt ℝ (fun x ↦ (∂[0] P.streamFunction) x + m * x 1) x := fun z hz ↦
    (hnb z hz).mono fun x hx ↦ (bΦ₀ x hx).bounds.differentiableAt
  have evf : ∀ z ∈ expansionDomain c, ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ
      (fun x ↦ P.streamFunction x - x 1 * (∂[1] P.streamFunction) x) x := fun z hz ↦
    (hnb z hz).mono fun x hx ↦ (bf x hx).bounds.differentiableAt
  have hev0 : ∀ z ∈ expansionDomain c, correctedVelocityDifference P c Ψ 0 =ᶠ[𝓝 z] fun z ↦
      -((∂[1] E) z * inverseFactor c z) +
        (c / 2 * (E z * inverseFactor c z ^ 3) +
          ((∂[1] P.streamFunction) z + m * z 0) * wallCancellation c z +
          c / 2 * (inverseFactor c z ^ 3 *
            (P.streamFunction z - z 1 * (∂[1] P.streamFunction) z))) := fun z hz ↦
    (hnb z hz).mono fun x hx ↦ hF0 x hx
  have hev1 : ∀ z ∈ expansionDomain c, correctedVelocityDifference P c Ψ 1 =ᶠ[𝓝 z] fun z ↦
      (∂[0] E) z * inverseFactor c z + ((∂[0] P.streamFunction) z + m * z 1) *
        (inverseFactor c z - 1) := fun z hz ↦
    (hnb z hz).mono fun x hx ↦ hF1 x hx
  have hw : IsNearBound (-(1 / 2)) (3 * 8) (inverseFactor c) :=
    IsNearBound.of_hasOrderBounds_zero (by norm_num) fun x _ hx1 hx3 ↦
      bw x (mem_expansionDomain hc0 hc hx1 hx3)
  -- the four near bounds
  have hH : IsNearBound (5 / 2)
      (4 * (300 * (2 * KE * (M + c)) + 100 * (Kψ + |m|) * c ^ 2 + 200 * Kψ * c))
      (correctedVelocityDifference P c Ψ 0) := by
    have h := IsNearBound.of_hasOrderBounds (n := 3)
      (A := 300 * (2 * KE * (M + c)) + 100 * (Kψ + |m|) * c ^ 2 + 200 * Kψ * c)
      (by norm_num) le_rfl (by positivity) fun x _ hx1 hx3 ↦ by
        have hx := mem_expansionDomain hc0 hc hx1 hx3
        exact (hasOrderBounds_horizontal (hnorm x hx) hc0.le hc1 (bE0 x hx) (bE1 x hx 1)
          (bw x hx) (bw3 x hx) (bΦ₁ x hx) (bg x hx) (bf x hx)).congr (hev0 x hx).symm
    rwa [show ((3 : ℕ) : ℝ) - 1 / 2 = 5 / 2 by norm_num] at h
  have hV : IsNearBound (3 / 2) (4 * (64 * (2 * KE * (M + c)) + 16 * (Kψ + |m|) * c))
      (correctedVelocityDifference P c Ψ 1) := by
    have h := IsNearBound.of_hasOrderBounds (n := 2)
      (A := 64 * (2 * KE * (M + c)) + 16 * (Kψ + |m|) * c)
      (by norm_num) (by norm_num) (by positivity) fun x _ hx1 hx3 ↦ by
        have hx := mem_expansionDomain hc0 hc hx1 hx3
        exact (hasOrderBounds_vertical (hnorm x hx) (bE1 x hx 0) (bw x hx) (bΦ₀ x hx)
          (bw1 x hx)).congr (hev1 x hx).symm
    rwa [show ((2 : ℕ) : ℝ) - 1 / 2 = 3 / 2 by norm_num] at h
  have hHD : ∀ k : Fin 2, IsNearBound (3 / 2) (2 * (KD * (M + c)) * (3 * 8) +
      4 * (4500 * (2 * KE * (M + c)) + 500 * (Kψ + |m|) * c ^ 2 + 2100 * Kψ * c))
      (∂[k] (correctedVelocityDifference P c Ψ 0)) := by
    intro k
    have hR := IsNearBound.of_hasOrderBounds (n := 2)
      (A := 4500 * (2 * KE * (M + c)) + 500 * (Kψ + |m|) * c ^ 2 + 2100 * Kψ * c)
      (by norm_num) (by norm_num) (by positivity) fun x _ hx1 hx3 ↦ by
        have hx := mem_expansionDomain hc0 hc hx1 hx3
        exact hasOrderBounds_horizontal_deriv (hnorm x hx) hc0.le hc1 (evE x hx) (evw3 x hx)
          (evΦ₁ x hx) (evg x hx) (evf x hx) (bE0 x hx) (bE1 x hx) (bw3 x hx) (bDw x hx k)
          (bDw3 x hx k) (bΦ₁ x hx) (bDΦ x hx 1 k) (bg x hx) (bDg x hx k) (bf x hx) (bDf x hx k)
    rw [show ((2 : ℕ) : ℝ) - 1 / 2 = 3 / 2 by norm_num] at hR
    refine (((hHess 1 k).mul_bounded hw).neg.add hR).congr_near fun x _ hx1 hx3 ↦ ?_
    have hx := mem_expansionDomain hc0 hc hx1 hx3
    have hdG := (((((bE0 x hx).bounds.differentiableAt.mul
      (bw3 x hx).bounds.differentiableAt).const_mul (c / 2)).add
        ((bΦ₁ x hx).bounds.differentiableAt.mul (bg x hx).bounds.differentiableAt)).add
      (((bw3 x hx).bounds.differentiableAt.mul (bf x hx).bounds.differentiableAt).const_mul
        (c / 2)))
    rw [partialDeriv_congr_nhds k (hev0 x hx)]
    exact (partialDeriv_neg_mul_add k (bE1 x hx 1).bounds.differentiableAt
      (bw x hx).bounds.differentiableAt hdG).symm
  have hVD : ∀ k : Fin 2, IsNearBound (1 / 2) (3 * (2 * (KD * (M + c)) * (3 * 8)) +
      4 * (384 * (2 * KE * (M + c)) * c + 112 * (Kψ + |m|) * c))
      (∂[k] (correctedVelocityDifference P c Ψ 1)) := by
    intro k
    have hR := IsNearBound.of_hasOrderBounds (n := 1)
      (A := 384 * (2 * KE * (M + c)) * c + 112 * (Kψ + |m|) * c)
      le_rfl (by norm_num) (by positivity) fun x _ hx1 hx3 ↦ by
        have hx := mem_expansionDomain hc0 hc hx1 hx3
        exact hasOrderBounds_vertical_deriv (hnorm x hx) (evΦ₀ x hx) (evw1 x hx) (bE1 x hx 0)
          (bDw x hx k) (bw1 x hx) (bDw1 x hx k) (bΦ₀ x hx) (bDΦ x hx 0 k)
    rw [show ((1 : ℕ) : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hR
    have hmain := ((hHess 0 k).mul_bounded hw).of_le_order (p := 1 / 2) (by norm_num)
    rw [show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, Real.rpow_one] at hmain
    refine (hmain.add hR).congr_near fun x _ hx1 hx3 ↦ ?_
    have hx := mem_expansionDomain hc0 hc hx1 hx3
    rw [partialDeriv_congr_nhds k (hev1 x hx)]
    exact (partialDeriv_mul_add k (bE1 x hx 0).bounds.differentiableAt
      (bw x hx).bounds.differentiableAt
      ((bΦ₀ x hx).bounds.differentiableAt.mul (bw1 x hx).bounds.differentiableAt)).symm
  -- the constants
  have hmc : |m| * c ≤ 66 * M := (mul_le_of_le_one_right (abs_nonneg m) hc1).trans hm
  have hac : (Kψ + |m|) * c ≤ (Kψ + 66) * (M + c) := by
    nlinarith [mul_nonneg hKψ hM]
  have hac2 : (Kψ + |m|) * c ^ 2 ≤ (Kψ + |m|) * c := by
    have : c ^ 2 ≤ c := by nlinarith
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hqc : Kψ * c ≤ Kψ * (M + c) := mul_le_mul_of_nonneg_left (by linarith) hKψ
  have hec : 2 * KE * (M + c) * c ≤ 2 * KE * (M + c) :=
    mul_le_of_le_one_right (by positivity) hc1
  have hp1 : 0 ≤ KE * (M + c) := by positivity
  have hp2 : 0 ≤ KD * (M + c) := by positivity
  have hp3 : 0 ≤ Kψ * (M + c) := by positivity
  have hp4 : 0 ≤ M + c := by positivity
  refine ⟨hH.mono ?_, hV.mono ?_, fun k ↦ (hHD k).mono ?_, fun k ↦ (hVD k).mono ?_⟩ <;>
    rw [hK] <;> linarith

/-- **The second-order expansion of the profile velocity** (Part I, Section 6.4.5): from `P.Spec`,
at every comparison time the strain-free difference `δũ` of the 3D velocity of the truncated
profile and the Boussinesq profile velocity has the near bounds of `IsProfileVelocityExpansion`
with constant `K (δ + ν^{-1/4})`. The comparisons near the origin use it for every term that
contains the profile velocity. Proof: `exists_isProfileVelocityExpansion_of_isSource`; the
corrected source has `‖Ω̃‖_{X₁} ≲ C_l (2ν + 2) + ν^{-1/4}` and `C_l (2ν + 2) < 2δ`. -/
theorem exists_isProfileVelocityExpansion (hP : P.Spec) {χ : ℝ → ℝ} {ν₂ : ℝ} :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsComparisonTime P D χ ν ν₂ δ t →
        IsProfileVelocityExpansion P (S.scale t) (S.profileStream t)
          (K * (δ + ν ^ (-(1 / 4) : ℝ))) := by
  by_cases hχ : IsTruncationCutoff χ
  swap
  · refine ⟨0, 1, le_rfl, le_rfl, fun ν _ δ _ S t ht ↦ ?_⟩
    obtain ⟨_, _, _, _, _, _, hA, _⟩ := ht.history.toIsSupportedHistory.admissible
    exact absurd hA.cutoff hχ
  obtain ⟨νs, Cs, hνs, -, hCs, hstr⟩ := exists_abs_rescaledStrain_le
  obtain ⟨νw, Cw, hνw, -, hCw, hwt⟩ := exists_sourceNorm_weight_mainSource_sub_le
  obtain ⟨MP, hMP, hPM⟩ := exists_sourceNorm_truncatedProfile_le hP hχ
  obtain ⟨ν₀, C₀, hν₀, hC₀, hsrc⟩ := exists_isSource_correctedProfileSource hP hχ
  obtain ⟨K₁, hK₁, hexp⟩ :=
    exists_isProfileVelocityExpansion_of_isSource hP hχ (Cs * MP) (by positivity)
  set ρ := min (min νs νw) (min ν₀ (1 / 384)) with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min hνs hνw) (lt_min hν₀ (by norm_num))
  refine ⟨K₁ * (2 * C₀ + 1), max 2 (2 / ρ), by positivity,
    le_trans (by norm_num) (le_max_left _ _), fun ν hν δ hδ S t ht ↦ ?_⟩
  have hν2 : 2 ≤ ν := (le_max_left _ _).trans hν
  have hν1 : 1 ≤ ν := by linarith
  have hν0 : 0 < ν := by linarith
  have hS := ht.history.toIsSupportedHistory
  have hδ0 : 0 < δ := hS.delta_pos
  have hδρ : 2 * δ ≤ ρ := by
    have h := hδ.trans (inv_anti₀ (by positivity) (le_max_right _ _))
    rw [inv_div, le_div_iff₀ (by norm_num)] at h
    linarith
  have hIP := hS.isSupportedRescaledStream_profile hP hν1 ht.mem
  have hc := hIP.scale_pos
  have hcS : S.scale t * (1 + S.support t) < δ :=
    (hS.support t ht.mem).trans_le (min_le_left _ _)
  have hνS : ν ≤ S.support t := hS.support_ge.trans (SplitHistory.support_zero_le S t)
  have hc2 : S.scale t * (2 * ν + 2) < 2 * δ := by
    have : S.scale t * (2 * ν + 2) ≤ 2 * (S.scale t * (1 + S.support t)) := by nlinarith
    linarith
  have hc1 : S.scale t * (1 + 2 * ν) < ρ := by linarith
  -- the truncated profile in the weighted class
  set ωp := (truncatedProfile P χ ν).1 with hωpdef
  set ωp' := PDE.Analysis.evenReflection ωp with hωp'def
  have he : ∀ y : ℝ^2, 0 ≤ y 1 → ωp' y = ωp y := fun y hy ↦
    PDE.Analysis.evenReflection_of_nonneg hy
  obtain ⟨hPX, hPL⟩ := hPM ν hν1
  have hw : EqOn (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ωp x)
      (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ωp' x) quadrant := fun y hy ↦ by
    simp only [he y hy.2.le]
  have hn : sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ωp' x) ≤ ENNReal.ofReal MP := by
    rw [← sourceNorm_congr hw]; exact hPX
  have hlin : ∀ y : ℝ^2, 0 < y 1 → |ωp' y| ≤ MP * ‖y‖ := fun y hy ↦ by
    rw [he y hy.le]; exact hPL y hy.le
  -- the thresholds
  have hcs : S.scale t * (1 + 2 * ν) < νs :=
    hc1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hcw : S.scale t * (1 + 2 * ν) < νw :=
    hc1.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hc0' : S.scale t * (2 * ν + 2) < ν₀ :=
    (hc2.trans_le hδρ).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hc384 : S.scale t < 1 / 384 := by
    have : S.scale t * (2 * ν + 2) < 1 / 384 :=
      (hc2.trans_le hδρ).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    nlinarith [mul_nonneg hc.le (by linarith : (0 : ℝ) ≤ 2 * ν + 1)]
  have hBs : |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (S.profileStream t))) 0| ≤ Cs * MP := by
    have h := (hstr hIP hcs hn hlin).1
    rwa [show rescaledStrain (S.scale t) (S.profileStream t) =
      -(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (S.profileStream t))) 0 from
        partialDeriv_rescaledVelocity_zero_zero hIP.stream, abs_neg] at h
  have hΩ : IsHalfPlaneStream (mainSource (S.scale t) ωp' (S.profileStream t))
      (quadrantPotential (mainSource (S.scale t) ωp' (S.profileStream t))) :=
    isHalfPlaneStream_quadrantPotential_of_mul (by positivity)
      (continuous_mainSource hIP).continuousOn (fun y hy ↦ mainSource_coordinateReflection hIP hy)
      (hwt hIP hcw hn hlin).2
  refine (hexp hIP hc384 (hsrc hν2 hIP hc0') hΩ hBs).mono ?_
  have hν4 : 0 ≤ ν ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg hν0.le _
  have hcδ : S.scale t < δ := by
    nlinarith [mul_nonneg hc.le (by linarith : (0 : ℝ) ≤ S.support t)]
  have h1 : C₀ * (S.scale t * (2 * ν + 2) + ν ^ (-(1 / 4) : ℝ)) + S.scale t ≤
      (2 * C₀ + 1) * (δ + ν ^ (-(1 / 4) : ℝ)) := by
    nlinarith [mul_le_mul_of_nonneg_left hc2.le hC₀, mul_nonneg hC₀ hν4]
  calc K₁ * (C₀ * (S.scale t * (2 * ν + 2) + ν ^ (-(1 / 4) : ℝ)) + S.scale t)
      ≤ K₁ * ((2 * C₀ + 1) * (δ + ν ^ (-(1 / 4) : ℝ))) := mul_le_mul_of_nonneg_left h1 hK₁
    _ = K₁ * (2 * C₀ + 1) * (δ + ν ^ (-(1 / 4) : ℝ)) := by ring

end Euler.BoundaryBlowup
