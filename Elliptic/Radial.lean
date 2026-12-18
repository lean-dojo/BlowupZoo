/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Elliptic.WeakGradient
import PDE.Spaces.Sobolev.Calculus.IsolatedPoint
import PDE.Analysis.Calculus.Radial.RealPower
import PDE.Analysis.MeasureTheory.Lp.RadialPower

/-!
# The map `x |x|^(-γ)`: its gradient, its Sobolev class and its singularity

## Motivation

For which exponents `γ` is the map `u(x) = x |x|^(-γ)` on `ℝⁿ` weakly differentiable, for which
is it in `W^{1,2}` of a bounded set, and when is it unbounded, discontinuous or continuous at the
origin?

## The idea

Away from the origin `u` is smooth, with the symmetric gradient
`∇u(x) = |x|^(-γ) (I - γ x ⊗ x / |x|²)`, so `|u| = |x|^(1-γ)` and `|∇u| ≤ (1 + |γ|) |x|^(-γ)`.
A power `|x|^(-α)` is locally integrable on `ℝⁿ` when `α < n`. So for `γ < n` both `u` and
`∇u` are locally integrable, and in dimension at least two a function that is `C¹` off one point,
with locally integrable derivative, has that derivative as its weak derivative: this is the
theorem of PDEAtlas on isolated points, applied to each component. For `2γ < n` the squares are
integrable on bounded sets, which is `W^{1,2}`.

At the origin the exponent `1` separates three cases. For `γ > 1` the norm `|x|^(1-γ)` exceeds
every bound on a small ball without its centre, which has positive measure. For `γ = 1` the map
is `x / |x|`: bounded, with opposite values at `x` and `-x`, so no function that agrees with it
almost everywhere is continuous at the origin. For `γ < 1` the map tends to zero at the origin
and is continuous.

## Main results

* `Elliptic.hasFDerivAt_radial`, `Elliptic.contDiffAt_radial` (family): the gradient of
  `x |x|^(-γ)` at `x ≠ 0`, and smoothness there, for every `γ`. The gradient is a symmetric
  matrix (`Elliptic.radialGrad_symm`, `Elliptic.inner_radialGrad_comm`).
* `Elliptic.hasWeakGradient_radial` (family): for `n ≥ 2` and `γ < n`, `radialGrad γ` is the weak
  gradient of `radial γ` on every open set, the origin included.
* `Elliptic.memLp_radial`, `Elliptic.memLp_radialGrad` (family): `u ∈ L²` and `∇u ∈ L²` on
  bounded sets, for `2 (γ - 1) < n` and `2γ < n`.
* `Elliptic.unboundedNear_radial` (family): for `γ > 1` the map is essentially unbounded on
  every ball around the origin.
* `Elliptic.not_continuousAt_radial` (family): for `γ ≥ 1` no function that agrees with the map
  almost everywhere on a ball around the origin is continuous at the origin;
  `Elliptic.not_continuousAt_radial_one` is the case `x / |x|`, which is bounded.
* `Elliptic.continuous_radial` (family): for `γ < 1` the map is continuous.
* `Elliptic.UnboundedNear.not_continuousAt` (all): a map that is essentially unbounded near a
  point agrees almost everywhere near the point with no function that is continuous there.
  `Elliptic.not_continuousAt_of_ae_eq_ball` (all) passes from agreement almost everywhere to
  agreement almost everywhere on a ball.

## Relations

Uses `Elliptic.hasWeakGradient_of_partial`, and from PDEAtlas
`SobolevSpace.hasWeakDerivativeOn_partialDeriv_of_contDiffAt_off_zero`,
`PDE.Analysis.Radial.hasFDerivAt_norm_rpow_of_ne_zero`,
`PDE.Analysis.Radial.contDiffAt_norm_rpow` and
`MeasureTheory.memLp_norm_sub_rpow_of_isBounded`; from Mathlib
`MeasureTheory.locallyIntegrable_of_norm_le_rpow`. `Elliptic.DeGiorgi.Family`,
`Elliptic.DeGiorgi.Counterexample` and `Elliptic.GiustiMiranda` use it. The results are about one
family of maps, with no equation: candidates for PDEAtlas, next to
`SobolevSpace.GraphSpace.exists_w1p_mul_norm_rpow`, which asks more of the exponent.

## What stays open

The conditions for the weak gradient and for `W^{1,2}` are sufficient ones. That `γ < n` and
`2γ < n` are also necessary is not proved.
-/

open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace Topology ENNReal

namespace Elliptic

variable {n : ℕ} {γ : ℝ}

/-! ## The gradient away from the origin -/

/-- The gradient of `x |x|^(-γ)` at a point `x ≠ 0` is `|x|^(-γ) (I - γ x ⊗ x / |x|²)`. -/
theorem hasFDerivAt_radial (γ : ℝ) {x : ℝ^n} (hx : x ≠ 0) :
    HasFDerivAt (radial γ) (radialGrad γ x) x := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have h := (PDE.Analysis.Radial.hasFDerivAt_norm_rpow_of_ne_zero (-γ) hx).smul (hasFDerivAt_id x)
  refine h.congr_fderiv ?_
  ext1 v
  have hpow : ‖x‖ ^ (-γ - 2) = ‖x‖ ^ (-γ) * (‖x‖ ^ 2)⁻¹ := by
    rw [Real.rpow_sub (norm_pos_iff.mpr hx), Real.rpow_two, div_eq_mul_inv]
  simp only [radialGrad, outer, add_apply, smul_apply, sub_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, InnerProductSpace.rankOne_apply,
    ContinuousLinearMap.id_apply, id_eq, hpow, div_eq_mul_inv]
  module

/-- Away from the origin `x |x|^(-γ)` is smooth: it is `C^k` at every `x ≠ 0`, for every `k`. -/
theorem contDiffAt_radial (γ : ℝ) {x : ℝ^n} (hx : x ≠ 0) {k : WithTop ℕ∞} :
    ContDiffAt ℝ k (radial γ) x :=
  (PDE.Analysis.Radial.contDiffAt_norm_rpow (-γ) hx).smul contDiffAt_id

/-- Away from the origin every component of `x |x|^(-γ)` is smooth. -/
theorem contDiffAt_radial_apply (γ : ℝ) (j : Fin n) {x : ℝ^n} (hx : x ≠ 0) {k : WithTop ℕ∞} :
    ContDiffAt ℝ k (fun y ↦ radial γ y j) x := by
  change ContDiffAt ℝ k (EuclideanSpace.proj j ∘ radial γ) x
  exact (EuclideanSpace.proj j).contDiff.contDiffAt.comp x (contDiffAt_radial γ hx)

/-- The coordinate derivative `∂ᵢuʲ` of `u(x) = x |x|^(-γ)` at `x ≠ 0` is the entry of
`radialGrad γ x`. -/
theorem partialDeriv_radial_apply (γ : ℝ) (i j : Fin n) {x : ℝ^n} (hx : x ≠ 0) :
    (∂[i] (fun y ↦ radial γ y j)) x = radialGrad γ x (EuclideanSpace.single i 1) j := by
  rw [← PDE.partialDeriv_apply i j (hasFDerivAt_radial γ hx).differentiableAt]
  unfold PDE.partialDeriv
  rw [(hasFDerivAt_radial γ hx).fderiv]

/-- The entries of the gradient: `∂ᵢuʲ = |x|^(-γ) (δᵢⱼ - γ xᵢ xⱼ / |x|²)`. -/
theorem radialGrad_apply_single (γ : ℝ) (x : ℝ^n) (i j : Fin n) :
    radialGrad γ x (EuclideanSpace.single i 1) j =
      ‖x‖ ^ (-γ) * ((if j = i then 1 else 0) - γ / ‖x‖ ^ 2 * (x i * x j)) := by
  simp [radialGrad, outer, EuclideanSpace.inner_single_right, PiLp.single_apply]

/-- The gradient `|x|^(-γ) (I - γ x ⊗ x / |x|²)` is a symmetric matrix. -/
theorem radialGrad_symm (γ : ℝ) (x : ℝ^n) (i j : Fin n) :
    radialGrad γ x (EuclideanSpace.single i 1) j =
      radialGrad γ x (EuclideanSpace.single j 1) i := by
  rw [radialGrad_apply_single, radialGrad_apply_single, mul_comm (x i) (x j)]
  simp only [eq_comm]

/-- At the origin the formula for the gradient gives the zero matrix when `γ ≠ 0`. -/
theorem radialGrad_zero (hγ : γ ≠ 0) : radialGrad γ (0 : ℝ^n) = 0 := by
  rw [radialGrad, norm_zero, Real.zero_rpow (neg_ne_zero.mpr hγ)]
  ext1 v
  simp

/-- The trace of the gradient: `div u = (n - γ) |x|^(-γ)` for `u(x) = x |x|^(-γ)`, `x ≠ 0`. -/
theorem frob_id_radialGrad (γ : ℝ) {x : ℝ^n} (hx : x ≠ 0) :
    frob (ContinuousLinearMap.id ℝ (ℝ^n)) (radialGrad γ x) = (n - γ) * ‖x‖ ^ (-γ) := by
  have hr : ‖x‖ ^ 2 ≠ 0 := by positivity
  rw [radialGrad, frob_smul_right, frob_sub_right, frob_smul_right, frob_id_id, frob_id_outer,
    div_mul_cancel₀ γ hr]
  ring

/-- `∇u(x) x = (1 - γ) |x|^(-γ) x`: the radial direction is an eigenvector of the gradient. -/
theorem radialGrad_apply_self (γ : ℝ) {x : ℝ^n} (hx : x ≠ 0) :
    radialGrad γ x x = (‖x‖ ^ (-γ) * (1 - γ)) • x := by
  have hr : ‖x‖ ^ 2 ≠ 0 := by positivity
  simp only [radialGrad, outer, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
    InnerProductSpace.rankOne_apply, real_inner_self_eq_norm_sq]
  rw [smul_smul, div_mul_cancel₀ γ hr]
  module

/-- The gradient of `u(x) = x / |x|` sends the value `u(x)` to zero: `∇u(x) u(x) = 0` at every
point `x`. -/
theorem radialGrad_one_apply_radial (x : ℝ^n) : radialGrad 1 x (radial 1 x) = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [radialGrad_zero one_ne_zero, zero_apply]
  · rw [radial, map_smul, radialGrad_apply_self 1 hx, sub_self, mul_zero, zero_smul, smul_zero]

/-- The gradient `|x|^(-γ) (I - γ x ⊗ x / |x|²)` is self-adjoint: `⟨∇u(x) v, w⟩ = ⟨v, ∇u(x) w⟩`
for all vectors `v` and `w`. -/
theorem inner_radialGrad_comm (γ : ℝ) (x v w : ℝ^n) :
    ⟪radialGrad γ x v, w⟫_ℝ = ⟪v, radialGrad γ x w⟫_ℝ := by
  simp only [radialGrad, outer, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
    InnerProductSpace.rankOne_apply, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
    inner_sub_right]
  rw [real_inner_comm x v]
  ring

/-! ## Bounds -/

/-- `|u(x)| = |x|^(1-γ)` for `u(x) = x |x|^(-γ)` and `x ≠ 0`. -/
theorem norm_radial (γ : ℝ) {x : ℝ^n} (hx : x ≠ 0) : ‖radial γ x‖ = ‖x‖ ^ (1 - γ) := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [radial, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), sub_eq_add_neg,
    Real.rpow_add hpos, Real.rpow_one, mul_comm]

/-- `|u(x)| ≤ |x|^(1-γ)` at every point, the origin included. -/
theorem norm_radial_le (γ : ℝ) (x : ℝ^n) : ‖radial γ x‖ ≤ ‖x‖ ^ (1 - γ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa [radial] using Real.rpow_nonneg (le_refl (0 : ℝ)) (1 - γ)
  · exact (norm_radial γ hx).le

/-- `|∇u(x)| ≤ (1 + |γ|) |x|^(-γ)` at every point, in the operator norm. -/
theorem norm_radialGrad_le (γ : ℝ) (x : ℝ^n) : ‖radialGrad γ x‖ ≤ (1 + |γ|) * ‖x‖ ^ (-γ) := by
  have hρ : 0 ≤ ‖x‖ ^ (-γ) := Real.rpow_nonneg (norm_nonneg x) _
  have houter : ‖outer x‖ ≤ ‖x‖ ^ 2 := (norm_outer x).le
  have h2 : ‖(γ / ‖x‖ ^ 2) • outer x‖ ≤ |γ| := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖x‖)]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hpos : 0 < ‖x‖ ^ 2 := by positivity
      calc |γ| / ‖x‖ ^ 2 * ‖outer x‖ ≤ |γ| / ‖x‖ ^ 2 * ‖x‖ ^ 2 :=
            mul_le_mul_of_nonneg_left houter (by positivity)
        _ = |γ| := div_mul_cancel₀ _ hpos.ne'
  calc ‖radialGrad γ x‖
      = ‖x‖ ^ (-γ) * ‖ContinuousLinearMap.id ℝ (ℝ^n) - (γ / ‖x‖ ^ 2) • outer x‖ := by
        rw [radialGrad, norm_smul, Real.norm_of_nonneg hρ]
    _ ≤ ‖x‖ ^ (-γ) * (1 + |γ|) := by
        refine mul_le_mul_of_nonneg_left ?_ hρ
        exact (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le h2)
    _ = (1 + |γ|) * ‖x‖ ^ (-γ) := mul_comm _ _

/-! ## Measurability and local integrability -/

/-- `x ↦ x ⊗ x` is continuous. -/
theorem continuous_outer : Continuous fun x : ℝ^n ↦ outer x := by
  have h : Continuous fun x : ℝ^n ↦
      ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ^n) (ℝ^n) (innerSL ℝ x) x :=
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ^n) (ℝ^n)).continuous.comp
      (innerSL ℝ (E := ℝ^n)).continuous).clm_apply continuous_id
  simpa [outer, InnerProductSpace.rankOne_def] using h

/-- The map `x |x|^(-γ)` is measurable. -/
theorem measurable_radial (γ : ℝ) : Measurable (radial (n := n) γ) :=
  (measurable_norm.pow_const (-γ)).smul measurable_id

/-- The matrix field `|x|^(-γ) (I - γ x ⊗ x / |x|²)` is measurable. -/
theorem measurable_radialGrad (γ : ℝ) : Measurable (radialGrad (n := n) γ) :=
  (measurable_norm.pow_const (-γ)).smul
    (measurable_const.sub
      ((measurable_const.div (measurable_norm.pow_const 2)).smul continuous_outer.measurable))

/-- For `γ < n` the map `x |x|^(-γ)` is locally integrable on `ℝⁿ`. -/
theorem locallyIntegrable_radial (hn : 1 ≤ n) (hγ : γ < n) :
    LocallyIntegrable (radial (n := n) γ) := by
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := γ - 1) (by simpa using hn)
    (by simp only [finrank_euclideanSpace_fin]; linarith) (ae_of_all _ fun x ↦ ?_)
    (measurable_radial γ).aestronglyMeasurable
  simpa [neg_sub] using norm_radial_le γ x

/-- `|x|^(-γ)` is locally integrable on `ℝⁿ` for `γ < n`. -/
theorem locallyIntegrable_norm_rpow_neg (hn : 1 ≤ n) (hγ : γ < n) :
    LocallyIntegrable fun x : ℝ^n ↦ ‖x‖ ^ (-γ) :=
  locallyIntegrable_of_norm_le_rpow (C := 1) (α := γ) (by simpa using hn) (by simpa using hγ)
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), one_mul])
    (measurable_norm.pow_const (-γ)).aestronglyMeasurable

/-- For `γ < n` the gradient `|x|^(-γ) (I - γ x ⊗ x / |x|²)` is locally integrable on `ℝⁿ`. -/
theorem locallyIntegrable_radialGrad (hn : 1 ≤ n) (hγ : γ < n) :
    LocallyIntegrable (radialGrad (n := n) γ) :=
  locallyIntegrable_of_norm_le_rpow (C := 1 + |γ|) (α := γ) (by simpa using hn)
    (by simpa using hγ) (ae_of_all _ fun x ↦ norm_radialGrad_le γ x)
    (measurable_radialGrad γ).aestronglyMeasurable

/-! ## The weak gradient through the origin -/

/-- For `n ≥ 2` and `γ < n`, the classical derivative `∂ᵢuʲ` of `u(x) = x |x|^(-γ)` is its weak
derivative on all of `ℝⁿ`: the origin is a removable point. -/
theorem hasWeakDerivativeOn_radial_apply (hn : 2 ≤ n) (hγ : γ < n) (i j : Fin n) :
    SobolevSpace.HasWeakDerivativeOn univ [i] (fun x ↦ radial γ x j)
      (fun x ↦ radialGrad γ x (EuclideanSpace.single i 1) j) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have : NeZero k := ⟨by omega⟩
  have h1 : 1 ≤ k + 1 := by omega
  -- the classical partial derivative agrees with the entry of `radialGrad` off the origin
  have hae : (∂[i] (fun y ↦ radial γ y j)) =ᵐ[volume]
      fun x ↦ radialGrad γ x (EuclideanSpace.single i 1) j := by
    have h0 : ∀ᵐ x : ℝ^(k + 1) ∂volume, x ≠ 0 := by
      simp [ae_iff, measure_singleton]
    filter_upwards [h0] with x hx using partialDeriv_radial_apply γ i j hx
  have hu : LocallyIntegrableOn (fun x ↦ radial (n := k + 1) γ x j) univ :=
    (EuclideanSpace.proj j : ℝ^(k + 1) →L[ℝ] ℝ).locallyIntegrableOn_comp
      ((locallyIntegrable_radial h1 hγ).locallyIntegrableOn univ)
  have hG : LocallyIntegrable
      (fun x ↦ radialGrad (n := k + 1) γ x (EuclideanSpace.single i 1) j) :=
    locallyIntegrableOn_univ.mp
      (locallyIntegrableOn_entry
        ((locallyIntegrable_radialGrad h1 hγ).locallyIntegrableOn univ) i j)
  have hpartial : LocallyIntegrableOn (∂[i] (fun y ↦ radial γ y j)) univ :=
    (hG.congr hae.symm).locallyIntegrableOn univ
  -- the theorem of PDEAtlas on a function that is `C¹` off one point
  have h := SobolevSpace.hasWeakDerivativeOn_partialDeriv_of_contDiffAt_off_zero
    (f := fun y ↦ radial γ y j) (fun x hx ↦ contDiffAt_radial_apply γ j hx) hu i hpartial
  exact h.congr_ae Filter.EventuallyEq.rfl (by simpa [SobolevSpace.domainMeasure] using hae)

/-- **The weak gradient of `x |x|^(-γ)`.** For `n ≥ 2` and `γ < n` the matrix field
`|x|^(-γ) (I - γ x ⊗ x / |x|²)` is the weak gradient of `x |x|^(-γ)` on every open set of `ℝⁿ`,
whether or not it contains the origin. The singular point is removable because `u` and its
classical gradient are locally integrable and the dimension is at least two. -/
theorem hasWeakGradient_radial (hn : 2 ≤ n) (hγ : γ < n) {Ω : Set (ℝ^n)} (hΩ : IsOpen Ω) :
    HasWeakGradient Ω (radial γ) (radialGrad γ) :=
  hasWeakGradient_of_partial
    ((locallyIntegrable_radial (by omega) hγ).locallyIntegrableOn Ω)
    ((locallyIntegrable_radialGrad (by omega) hγ).locallyIntegrableOn Ω)
    fun i j ↦ (hasWeakDerivativeOn_radial_apply hn hγ i j).mono hΩ.measurableSet (subset_univ Ω)

/-! ## Square integrability on bounded sets -/

/-- For `2 (γ - 1) < n` the map `x |x|^(-γ)` is square integrable on every bounded set. -/
theorem memLp_radial (hn : 1 ≤ n) (hγ : 2 * (γ - 1) < n) {Ω : Set (ℝ^n)}
    (hΩ : Bornology.IsBounded Ω) : MemLp (radial γ) 2 (volume.restrict Ω) := by
  have h := memLp_norm_sub_rpow_of_isBounded (μ := (volume : Measure (ℝ^n)))
    (by simpa using hn) (p := 2) (by norm_num) (by norm_num) (a := 1 - γ)
    (by simp only [finrank_euclideanSpace_fin, ENNReal.toReal_ofNat]; linarith) (0 : ℝ^n) hΩ
  refine h.mono (measurable_radial γ).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [sub_zero, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
  exact norm_radial_le γ x

/-- For `2γ < n` the gradient of `x |x|^(-γ)` is square integrable on every bounded set. -/
theorem memLp_radialGrad (hn : 1 ≤ n) (hγ : 2 * γ < n) {Ω : Set (ℝ^n)}
    (hΩ : Bornology.IsBounded Ω) : MemLp (radialGrad γ) 2 (volume.restrict Ω) := by
  have h := memLp_norm_sub_rpow_of_isBounded (μ := (volume : Measure (ℝ^n)))
    (by simpa using hn) (p := 2) (by norm_num) (by norm_num) (a := -γ)
    (by simp only [finrank_euclideanSpace_fin, ENNReal.toReal_ofNat]; linarith) (0 : ℝ^n) hΩ
  refine (h.const_mul (1 + |γ|)).mono (measurable_radialGrad γ).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [sub_zero, Real.norm_of_nonneg
    (mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg x) _))]
  exact norm_radialGrad_le γ x

/-! ## The singularity -/

/-- **The map `x |x|^(-γ)` is unbounded at the origin for `γ > 1`.** On every ball around the
origin no bound holds almost everywhere, because `|u(x)| = |x|^(1-γ)` exceeds any given `M` on a
small ball that avoids the origin, and that ball has positive measure. -/
theorem unboundedNear_radial (hn : 1 ≤ n) (hγ : 1 < γ) : UnboundedNear (radial (n := n) γ) 0 := by
  intro ε hε M hM
  -- a radius `δ ≤ ε` below which `|x|^(1-γ) > M`
  set K : ℝ := max M 1 with hK
  have hKpos : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  set δ : ℝ := min ε (K ^ (1 / (1 - γ))) with hδ
  have hδpos : 0 < δ := lt_min hε (Real.rpow_pos_of_pos hKpos _)
  -- a ball of radius `δ / 4` around a point at distance `δ / 2` from the origin
  set p : ℝ^n := EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (δ / 2) with hp
  have hpn : ‖p‖ = δ / 2 := by
    rw [hp, PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
  have hsub : ball p (δ / 4) ⊆ {x | ¬(x ∈ ball (0 : ℝ^n) ε → ‖radial γ x‖ ≤ M)} := by
    intro x hx
    rw [mem_ball, dist_eq_norm] at hx
    have hx1 : δ / 4 < ‖x‖ := by
      have h := norm_sub_norm_le p x
      rw [norm_sub_rev] at h
      linarith
    have hx2 : ‖x‖ < δ := by
      have h := norm_le_norm_add_norm_sub' x p
      linarith
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hx1
      linarith
    have hxε : x ∈ ball (0 : ℝ^n) ε := by
      rw [mem_ball, dist_zero_right]
      exact hx2.trans_le (min_le_left _ _)
    have hM' : M < ‖radial γ x‖ := by
      rw [norm_radial γ hx0]
      have h1 : ‖x‖ < K ^ (1 / (1 - γ)) := hx2.trans_le (min_le_right _ _)
      have h2 := Real.rpow_lt_rpow_of_neg (norm_pos_iff.mpr hx0) h1 (by linarith : 1 - γ < 0)
      rw [← Real.rpow_mul hKpos.le, one_div_mul_cancel (by linarith : 1 - γ ≠ 0),
        Real.rpow_one] at h2
      exact (le_max_left M 1).trans_lt h2
    exact fun himp ↦ absurd (himp hxε) (not_le.mpr hM')
  have hnull : volume {x | ¬(x ∈ ball (0 : ℝ^n) ε → ‖radial γ x‖ ≤ M)} = 0 :=
    ae_iff.mp ((ae_restrict_iff' measurableSet_ball).mp hM)
  exact (measure_ball_pos volume p (by positivity)).ne' (measure_mono_null hsub hnull)

/-- Continuity at a point is a property of the function near the point: if no function that
agrees with `u` almost everywhere is continuous at `x₀`, then no function that agrees with `u`
almost everywhere on a ball around `x₀` is continuous there. So a statement about the
representatives of a Sobolev class on a ball follows from one on the whole space. -/
theorem not_continuousAt_of_ae_eq_ball {m : ℕ} {u : ℝ^n → ℝ^m} {x₀ : ℝ^n}
    (h : ∀ w : ℝ^n → ℝ^m, w =ᵐ[volume] u → ¬ContinuousAt w x₀) {v : ℝ^n → ℝ^m} {ε : ℝ}
    (hε : 0 < ε) (hv : v =ᵐ[volume.restrict (ball x₀ ε)] u) : ¬ContinuousAt v x₀ := by
  classical
  intro hc
  -- the function that is `v` on the ball and `u` outside agrees with `u` almost everywhere
  have hv' : (ball x₀ ε).piecewise v u =ᵐ[volume] u := by
    filter_upwards [(ae_restrict_iff' measurableSet_ball).mp hv] with x hx
    by_cases hxb : x ∈ ball x₀ ε
    · rw [Set.piecewise_eq_of_mem _ _ _ hxb]
      exact hx hxb
    · rw [Set.piecewise_eq_of_notMem _ _ _ hxb]
  -- and it is `v` near `x₀`, so it is continuous at `x₀`
  refine h _ hv' (hc.congr ?_)
  exact Filter.eventually_of_mem (ball_mem_nhds x₀ hε)
    fun x hx ↦ (Set.piecewise_eq_of_mem _ _ _ hx).symm

/-- A map that is essentially unbounded near a point agrees almost everywhere near that point
with no function that is continuous there: a continuous function is bounded on a small ball. -/
theorem UnboundedNear.not_continuousAt {m : ℕ} {u : ℝ^n → ℝ^m} {x₀ : ℝ^n}
    (h : UnboundedNear u x₀) {v : ℝ^n → ℝ^m} {ε : ℝ} (hε : 0 < ε)
    (hv : v =ᵐ[volume.restrict (ball x₀ ε)] u) : ¬ContinuousAt v x₀ := by
  refine not_continuousAt_of_ae_eq_ball (fun w hw hc ↦ ?_) hε hv
  have hb : ∀ᶠ x in 𝓝 x₀, ‖w x‖ ≤ ‖w x₀‖ + 1 :=
    (hc.norm.eventually_lt continuousAt_const (lt_add_one _)).mono fun x hx ↦ hx.le
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hb
  refine h δ hδ (‖w x₀‖ + 1) ?_
  filter_upwards [ae_restrict_of_ae hw, ae_restrict_mem measurableSet_ball] with x hx hmem
  rw [← hx]
  exact hball x hmem

/-! ## The exponent one: continuity below it, and the bounded singularity of `x / |x|` -/

/-- For `γ < 1` the map `x |x|^(-γ)` is continuous, also at the origin, where it vanishes:
`|u(x)| ≤ |x|^(1-γ)` tends to zero. -/
theorem continuous_radial (hγ : γ < 1) : Continuous (radial (n := n) γ) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have h0 : radial γ (0 : ℝ^n) = 0 := by simp [radial]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    have hpos : 0 < 1 - γ := by linarith
    have h1 : Tendsto (fun y : ℝ^n ↦ ‖y‖) (𝓝 0) (𝓝 0) := tendsto_norm_zero
    have h2 : Tendsto (fun t : ℝ ↦ t ^ (1 - γ)) (𝓝 0) (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const (0 : ℝ) (1 - γ) (Or.inr hpos.le)).tendsto
      rwa [Real.zero_rpow hpos.ne'] at h
    have hpow : Tendsto (fun y : ℝ^n ↦ ‖y‖ ^ (1 - γ)) (𝓝 0) (𝓝 0) := h2.comp h1
    exact squeeze_zero (fun y ↦ norm_nonneg _) (norm_radial_le γ) hpow
  · exact (contDiffAt_radial γ hx (k := 1)).continuousAt

/-- The map `x / |x|` has norm `1` away from the origin. -/
theorem norm_radial_one {x : ℝ^n} (hx : x ≠ 0) : ‖radial 1 x‖ = 1 := by
  rw [norm_radial 1 hx, sub_self, Real.rpow_zero]

/-- A function that agrees with `x / |x|` almost everywhere on `ℝⁿ` is not continuous at the
origin: near the origin it would stay within `1 / 2` of one value, while near two opposite points
`x / |x|` stays close to two opposite values of norm one, on sets of positive measure in every
ball. `not_continuousAt_radial_one` is the same for agreement on a ball only. -/
theorem not_continuousAt_of_ae_eq_radial_one (hn : 1 ≤ n) {v : ℝ^n → ℝ^n}
    (hv : v =ᵐ[volume] radial 1) : ¬ContinuousAt v 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  intro hc
  -- near the origin `v` stays within `1 / 2` of `v 0`
  have hb : ∀ᶠ x in 𝓝 (0 : ℝ^(k + 1)), ‖v x - v 0‖ < 1 / 2 := by
    have h := hc.tendsto.eventually (Metric.ball_mem_nhds (v 0) (by norm_num : (0 : ℝ) < 1 / 2))
    simpa [dist_eq_norm] using h
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hb
  -- almost every point of the ball is nonzero and has `u` within `1 / 2` of `v 0`
  have h0 : ∀ᵐ x : ℝ^(k + 1) ∂volume, x ≠ 0 := by simp [ae_iff, measure_singleton]
  have hgood : ∀ᵐ x : ℝ^(k + 1) ∂volume,
      x ≠ 0 ∧ (x ∈ ball (0 : ℝ^(k + 1)) δ → ‖radial 1 x - v 0‖ < 1 / 2) := by
    filter_upwards [h0, hv] with x hx hvx
    exact ⟨hx, fun hxb ↦ hvx ▸ hball x hxb⟩
  -- every ball holds such a point, since it has positive measure
  have hpick : ∀ (p : ℝ^(k + 1)) (ρ : ℝ), 0 < ρ → ∃ x ∈ ball p ρ,
      x ≠ 0 ∧ (x ∈ ball (0 : ℝ^(k + 1)) δ → ‖radial 1 x - v 0‖ < 1 / 2) := by
    intro p ρ hρ
    by_contra hcon
    have hsub : ball p ρ ⊆
        {x | ¬(x ≠ 0 ∧ (x ∈ ball (0 : ℝ^(k + 1)) δ → ‖radial 1 x - v 0‖ < 1 / 2))} :=
      fun x hx hx' ↦ hcon ⟨x, hx, hx'⟩
    exact (measure_ball_pos volume p hρ).ne' (measure_mono_null hsub (ae_iff.mp hgood))
  -- a first point `x₁`, with direction `ν = x₁ / |x₁|`
  obtain ⟨x₁, hx₁b, hx₁0, hx₁⟩ := hpick 0 δ hδ
  have hν := norm_radial_one hx₁0
  have hν1 := hx₁ hx₁b
  -- near `-x₁` the map is within `1 / 2` of `-ν`, by continuity away from the origin
  have hneg0 : -x₁ ≠ 0 := neg_ne_zero.mpr hx₁0
  have hnegb : -x₁ ∈ ball (0 : ℝ^(k + 1)) δ := by simpa using hx₁b
  have hcont : ContinuousAt (radial (n := k + 1) 1) (-x₁) :=
    (contDiffAt_radial 1 hneg0 (k := 1)).continuousAt
  have hval : radial 1 (-x₁) = -radial 1 x₁ := by simp [radial]
  have hnear : ∀ᶠ y in 𝓝 (-x₁),
      y ∈ ball (0 : ℝ^(k + 1)) δ ∧ ‖radial 1 y - -radial 1 x₁‖ < 1 / 2 := by
    have h1 := isOpen_ball.mem_nhds hnegb
    have h2 := hcont.tendsto.eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 2))
    rw [hval] at h2
    filter_upwards [h1, h2] with y hy1 hy2
    exact ⟨hy1, by simpa [dist_eq_norm] using hy2⟩
  obtain ⟨ρ, hρ, hρball⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  -- a second point `x₂` there
  obtain ⟨x₂, hx₂b, -, hx₂⟩ := hpick (-x₁) ρ hρ
  have h3 := hx₂ (hρball x₂ hx₂b).1
  have h4 := (hρball x₂ hx₂b).2
  -- `2 ν = (ν - v 0) - (u(x₂) - v 0) + (u(x₂) + ν)` has norm below `3 / 2`, and `|2 ν| = 2`
  have hsum : (2 : ℝ) • radial 1 x₁ =
      (radial 1 x₁ - v 0) - (radial 1 x₂ - v 0) + (radial 1 x₂ - -radial 1 x₁) := by module
  have hlt : ‖(2 : ℝ) • radial 1 x₁‖ < 2 := by
    rw [hsum]
    calc _ ≤ ‖radial 1 x₁ - v 0 - (radial 1 x₂ - v 0)‖ + ‖radial 1 x₂ - -radial 1 x₁‖ :=
          norm_add_le _ _
      _ ≤ ‖radial 1 x₁ - v 0‖ + ‖radial 1 x₂ - v 0‖ + ‖radial 1 x₂ - -radial 1 x₁‖ := by
          gcongr
          exact norm_sub_le _ _
      _ < 2 := by linarith
  rw [norm_smul, hν] at hlt
  norm_num at hlt

/-- **No representative of `x / |x|` is continuous at the origin.** A function that agrees with
`x / |x|` almost everywhere on a ball around the origin is not continuous at the origin. The map
is bounded, so this singularity is of another kind than that of `unboundedNear_radial`. -/
theorem not_continuousAt_radial_one (hn : 1 ≤ n) {v : ℝ^n → ℝ^n} {ε : ℝ} (hε : 0 < ε)
    (hv : v =ᵐ[volume.restrict (ball 0 ε)] radial 1) : ¬ContinuousAt v 0 :=
  not_continuousAt_of_ae_eq_ball (fun _ hw ↦ not_continuousAt_of_ae_eq_radial_one hn hw) hε hv

/-- **For `γ ≥ 1` the map `x |x|^(-γ)` is discontinuous at the origin.** No function that agrees
with it almost everywhere on a ball around the origin is continuous there: for `γ > 1` the map is
unbounded (`unboundedNear_radial`), and for `γ = 1` it is `x / |x|`
(`not_continuousAt_radial_one`). With `continuous_radial` this settles every exponent. -/
theorem not_continuousAt_radial (hn : 1 ≤ n) (hγ : 1 ≤ γ) {v : ℝ^n → ℝ^n} {ε : ℝ} (hε : 0 < ε)
    (hv : v =ᵐ[volume.restrict (ball 0 ε)] radial γ) : ¬ContinuousAt v 0 := by
  rcases hγ.eq_or_lt with rfl | h1
  · exact not_continuousAt_radial_one hn hε hv
  · exact (unboundedNear_radial hn h1).not_continuousAt hε hv

end Elliptic
