/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.LocalTheory.WallLaw
public import EulerBlowup.Boundary.LocalTheory.WallLawLogLipschitz

/-!
# The derivative of the velocity law of the wall

## Motivation

The velocity law of the wall is a pointwise limit of cut-off velocities. Is it differentiable
up to the wall for Hölder data, and do the bounds of the gradient of the cut-off velocities
hold for it? (step 1 of the Euler outline, the local theory near the wall; question `bb-euler`)

## The idea

For `α`-Hölder data `f` on the closed upper half-plane `H̄`, supported in the disc of radius
`1/16`, the derivatives of the approximations `wallLawApprox f n` are uniformly Cauchy on `H̄`:
the differences are the cut-off velocities of the differences of the smoothings, which are
`2M`-Hölder and uniformly small, so the homogeneous Kato bound `C (φ_{2+2M}(δ) + δ)` applies,
and `φ_{2+2M}(δ) → 0` as `δ → 0`. Hence the wall law is `C¹` within `H̄` and its derivative is
the limit of the derivatives of the approximations (a uniform limit of derivatives on a convex
set). The Kato bound, its homogeneous form and, for `C¹` data, the log-Lipschitz bound of the
derivative pass to the limit.

## Main results

* `contDiffOn_wallLaw`: for **all** `α ∈ (0, 1)` and all `α`-Hölder data continuous on `H̄` and
  supported in a disc of radius `R ≤ 1/16`, the wall law is `C¹` within `H̄`, and its derivative
  at every point of `H̄` is the limit of the derivatives of the approximations.
* `forall_norm_fderiv_wallLawApprox_sub_le`: the derivatives of the approximations are uniformly
  Cauchy on `H̄` (the same data).
* `exists_norm_fderivWithin_wallLaw_le`: the Kato bound
  `|D wallLaw f| ≤ C (1 + B log (2 + M) + B)` on `H̄` (the same data, bounded by `B`).
* `exists_norm_fderivWithin_wallLaw_le_osgood`: the homogeneous Kato bound `C (φ_{2A+M}(η) + η)` for
  data bounded by `η ≤ A` (**all** such data).
* `exists_norm_fderivWithin_wallLaw_sub_le`: the log-Lipschitz bound of the derivative, for
  **all** data that are `C¹` within `H̄` with gradient bounded by `B₁`.
* `abs_lawSmoothing_sub_le`: the smoothings keep the Hölder constant of the datum.
  `lipschitz_and_abs_le_of_fderivWithin_le`: a `C¹` datum supported in the disc of radius `1/16`
  with gradient bounded by `B₁` is `B₁`-Lipschitz and bounded by `B₁`. Both hold for **all** such
  data.

## Relations

The approximations and their convergence are from `WallLaw.lean`. The bounds of the cut-off
velocity that pass to the limit are `exists_norm_fderiv_cutVelocity_le` and
`exists_norm_fderiv_cutVelocity_le_osgood` (`WallLawVelocity.lean`) and
`exists_norm_fderiv_cutVelocity_sub_le` (`WallLawLogLipschitz.lean`). The limit theorem for
derivatives and the properties of the smoothing are from the library.

`WallLawRegularity.lean` uses the four results on the law as fields of
`HalfPlaneSystem.IsVelocityLaw` (`isVelocityLaw_wall`). `WallLawHolder.lean` uses
`contDiffOn_wallLaw` and `abs_lawSmoothing_sub_le` to pass the Schauder estimate to the limit.

## What stays open

The constants are those of the cut-off velocity and are not computed. Data that are continuous
without a Hölder bound are not covered: for them the law is defined, and its differentiability
is not proved.
-/

@[expose] public noncomputable section

open Set Filter Metric PDE.Common PDE.Analysis
open scoped Topology

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

set_option quotPrecheck false in
local notation "H̄" => {y : ℝ^2 | 0 ≤ y 1}

variable {f : ℝ^2 → ℝ} {R : ℝ}

/-- The approximations of the wall law are `C¹`. -/
theorem contDiff_wallLawApprox (hf : ContinuousOn f H̄) (hR : R ≤ 1 / 16)
    (hfR : ∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → f y = 0) (n : ℕ) :
    ContDiff ℝ 1 (wallLawApprox f n) :=
  contDiff_cutVelocity (isRescaledStream_lawStream hf hR hfR n).contDiff

/-- The smoothings keep the Hölder constant of the datum. -/
theorem abs_lawSmoothing_sub_le (hf : ContinuousOn f H̄) {M α : ℝ} (hα : 0 < α)
    (hM : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |f y - f z| ≤ M * ‖y - z‖ ^ α) (n : ℕ)
    (y z : ℝ^2) :
    |halfPlaneSmoothing (lawScale n) f y - halfPlaneSmoothing (lawScale n) f z| ≤
      M * ‖y - z‖ ^ α :=
  abs_halfPlaneSmoothing_sub_le (lawScale_pos n) hf hα.le hM y z

/-- **The derivatives of the approximations are uniformly Cauchy on `H̄`** for `α`-Hölder
data. -/
theorem forall_norm_fderiv_wallLawApprox_sub_le (hf : ContinuousOn f H̄) (hR : R ≤ 1 / 16)
    (hfR : ∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → f y = 0) {M α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hM0 : 0 ≤ M) (hM : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |f y - f z| ≤ M * ‖y - z‖ ^ α) :
    ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m ≥ n₀, ∀ x : ℝ^2, 0 ≤ x 1 →
      ‖fderiv ℝ (wallLawApprox f n) x - fderiv ℝ (wallLawApprox f m) x‖ ≤ ε := by
  obtain ⟨C, -, h⟩ := exists_norm_fderiv_cutVelocity_le_osgood hα hα1
  intro ε hε
  have hcont : Continuous fun δ : ℝ ↦ C * (osgoodModulus (2 * 1 + 2 * M) δ + δ) :=
    continuous_const.mul ((continuous_osgoodModulus (by linarith)).add continuous_id)
  obtain ⟨δ₀, hδ₀, hδ⟩ := Metric.continuous_iff.1 hcont 0 ε hε
  set δ := min (δ₀ / 2) 1
  have hδpos : 0 < δ := lt_min (half_pos hδ₀) one_pos
  have hδe : C * (osgoodModulus (2 * 1 + 2 * M) δ + δ) < ε := by
    have := hδ δ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδpos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ₀))
    rw [osgoodModulus_zero, Real.dist_eq, add_zero, mul_zero, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  set s : ℕ → ℝ^2 → ℝ := fun n ↦ halfPlaneSmoothing (lawScale n) f
  have hs := tendstoUniformlyOn_lawSmoothing hf hfR
  obtain ⟨n₀, hn₀⟩ := forall_abs_sub_le_of_tendstoUniformlyOn hs hs δ hδpos
  refine ⟨n₀, fun n hn m hm x hx ↦ ?_⟩
  have hφ := isRescaledStream_lawStream hf hR hfR n
  have hψ := isRescaledStream_lawStream hf hR hfR m
  have hd1 := (hφ.contDiff.differentiable (by norm_num))
  have hd2 := (hψ.contDiff.differentiable (by norm_num))
  have heq : fderiv ℝ (wallLawApprox f n) x - fderiv ℝ (wallLawApprox f m) x =
      fderiv ℝ (cutVelocity (cellStream (s n) - cellStream (s m))) x := by
    rw [cutVelocity_sub hd1 hd2, fderiv_sub
      ((contDiff_cutVelocity hφ.contDiff).differentiable (by norm_num) x)
      ((contDiff_cutVelocity hψ.contDiff).differentiable (by norm_num) x)]
    rfl
  rw [heq]
  have hsc (k : ℕ) : ContinuousOn (s k) H̄ :=
    (contDiff_halfPlaneSmoothing (lawScale_pos k) hf).continuous.continuousOn
  refine (h ((hsc n).sub (hsc m)) (M := 2 * M) (fun y z _ _ ↦ ?_) (by positivity)
    (fun y hy ↦ hn₀ n hn m hm y hy) (min_le_right _ _) (hφ.sub hψ) x hx).trans hδe.le
  have h1 := abs_lawSmoothing_sub_le hf hα hM n y z
  have h2 := abs_lawSmoothing_sub_le hf hα hM m y z
  simp only [Pi.sub_apply]
  calc |s n y - s m y - (s n z - s m z)| = |(s n y - s n z) - (s m y - s m z)| := by ring_nf
    _ ≤ |s n y - s n z| + |s m y - s m z| := abs_sub _ _
    _ ≤ 2 * M * ‖y - z‖ ^ α := by linarith

/-- **The wall law is `C¹` within `H̄`** for `α`-Hölder data, and its derivative is the limit of
the derivatives of the approximations. Every bound of the gradient of the law is obtained
through this limit. Proof: the approximations converge pointwise on `H̄` and their derivatives
converge uniformly there, by the homogeneous Kato bound for differences; the limit theorem for
derivatives on the convex set `H̄` applies. -/
theorem contDiffOn_wallLaw (hf : ContinuousOn f H̄) (hR : R ≤ 1 / 16)
    (hfR : ∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → f y = 0) {M α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hM0 : 0 ≤ M) (hM : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |f y - f z| ≤ M * ‖y - z‖ ^ α) :
    ContDiffOn ℝ 1 (wallLaw f) H̄ ∧ ∀ x : ℝ^2, 0 ≤ x 1 →
      Tendsto (fun n ↦ fderiv ℝ (wallLawApprox f n) x) atTop
        (𝓝 (fderivWithin ℝ (wallLaw f) H̄ x)) := by
  have hc := forall_norm_fderiv_wallLawApprox_sub_le hf hR hfR hα hα1 hM0 hM
  set G : ℕ → ℝ^2 → ℝ^2 →L[ℝ] ℝ^2 := fun n x ↦ fderiv ℝ (wallLawApprox f n) x
  set G₀ : ℝ^2 → ℝ^2 →L[ℝ] ℝ^2 := fun x ↦ limUnder atTop fun n ↦ G n x
  have hG₀ : ∀ x : ℝ^2, 0 ≤ x 1 → Tendsto (fun n ↦ G n x) atTop (𝓝 (G₀ x)) := fun x hx ↦
    tendsto_limUnder_of_forall_norm_sub_le fun ε hε ↦
      (hc ε hε).imp fun n₀ h n hn m hm ↦ h n hn m hm x hx
  have hunif : TendstoUniformlyOn G G₀ atTop H̄ := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := hc (ε / 2) (half_pos hε)
    refine eventually_atTop.2 ⟨n₀, fun n hn x hx ↦ ?_⟩
    have : ‖G n x - G₀ x‖ ≤ ε / 2 := le_of_tendsto ((tendsto_const_nhds.sub (hG₀ x hx)).norm)
      (eventually_atTop.2 ⟨n₀, fun m hm ↦ hn₀ n hn m hm x hx⟩)
    rw [dist_eq_norm, norm_sub_rev]
    linarith
  have hV := contDiff_wallLawApprox hf hR hfR
  obtain ⟨hcd, hder⟩ := contDiffOn_one_of_tendstoUniformlyOn_of_convex
    convex_closedUpperHalfPlane (g := wallLawApprox f)
    (fun n x _ ↦ ((hV n).differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt)
    (fun n ↦ ((hV n).continuous_fderiv (by norm_num)).continuousOn)
    (fun x hx ↦ tendsto_wallLawApprox hf hR hfR hx) hunif
  refine ⟨hcd, fun x hx ↦ ?_⟩
  rw [(hder x hx).fderivWithin (uniqueDiffOn_coordinateHalfSpace (1 : Fin 2) x hx)]
  exact hG₀ x hx

/-- **The Kato bound of the wall law** for `α`-Hölder data supported in a disc of radius
`R ≤ 1/16`, bounded by `B` and with Hölder constant `M`:
`|D wallLaw f| ≤ C (1 + B log (2 + M) + B)` on `H̄`. Proof: the bound holds for the cut-off
velocity of every approximation, whose smoothing keeps the bound and the Hölder constant of the
datum, and it passes to the limit of the derivatives. -/
theorem exists_norm_fderivWithin_wallLaw_le {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℝ^2 → ℝ} {R B M : ℝ}, R ≤ 1 / 16 → ContinuousOn f H̄ →
      (∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → f y = 0) →
      (∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |f y - f z| ≤ M * ‖y - z‖ ^ α) → 0 ≤ M →
      (∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ B) →
      ∀ x : ℝ^2, 0 ≤ x 1 →
        ‖fderivWithin ℝ (wallLaw f) H̄ x‖ ≤ C * (1 + B * Real.log (2 + M) + B) := by
  obtain ⟨C, hC, h⟩ := exists_norm_fderiv_cutVelocity_le hα hα1
  refine ⟨C, hC, fun {f R B M} hR hf hfR hM hM0 hB x hx ↦ ?_⟩
  refine le_of_tendsto ((contDiffOn_wallLaw hf hR hfR hα hα1 hM0 hM).2 x hx).norm
    (Eventually.of_forall fun n ↦ ?_)
  exact h le_rfl (contDiff_halfPlaneSmoothing (lawScale_pos n) hf).continuous.continuousOn
    (fun y _ hy ↦ halfPlaneSmoothing_lawScale_eq_zero hR hfR n hy)
    (fun y z _ _ ↦ abs_lawSmoothing_sub_le hf hα hM n y z) hM0
    (fun y _ ↦ abs_halfPlaneSmoothing_le (lawScale_pos n) hB y)
    (isRescaledStream_lawStream hf hR hfR n) x hx

/-- **The homogeneous Kato bound of the wall law** for `α`-Hölder data bounded by `η ≤ A`:
`|D wallLaw f| ≤ C (φ_{2A+M}(η) + η)` on `H̄`, with `φ` the Osgood modulus. Proof: as for the Kato
bound, through the approximations. -/
theorem exists_norm_fderivWithin_wallLaw_le_osgood {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℝ^2 → ℝ} {R M η A : ℝ}, R ≤ 1 / 16 → ContinuousOn f H̄ →
      (∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → f y = 0) →
      (∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |f y - f z| ≤ M * ‖y - z‖ ^ α) → 0 ≤ M →
      (∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ η) → η ≤ A →
      ∀ x : ℝ^2, 0 ≤ x 1 → ‖fderivWithin ℝ (wallLaw f) H̄ x‖ ≤
        C * (osgoodModulus (2 * A + M) η + η) := by
  obtain ⟨C, hC, h⟩ := exists_norm_fderiv_cutVelocity_le_osgood hα hα1
  refine ⟨C, hC, fun {f R M η A} hR hf hfR hM hM0 hη hηA x hx ↦ ?_⟩
  refine le_of_tendsto ((contDiffOn_wallLaw hf hR hfR hα hα1 hM0 hM).2 x hx).norm
    (Eventually.of_forall fun n ↦ ?_)
  exact h (contDiff_halfPlaneSmoothing (lawScale_pos n) hf).continuous.continuousOn
    (fun y z _ _ ↦ abs_lawSmoothing_sub_le hf hα hM n y z) hM0
    (fun y _ ↦ abs_halfPlaneSmoothing_le (lawScale_pos n) hη y) hηA
    (isRescaledStream_lawStream hf hR hfR n) x hx

/-- A `C¹` datum on `H̄` with gradient bounded by `B₁`, supported in the disc of radius `1/16`, is
`B₁`-Lipschitz on `H̄` and bounded by `B₁` there. -/
theorem lipschitz_and_abs_le_of_fderivWithin_le (hR : R ≤ 1 / 16) (hf : ContDiffOn ℝ 1 f H̄)
    (hfR : ∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → f y = 0) {B₁ : ℝ}
    (hB₁ : ∀ y : ℝ^2, 0 ≤ y 1 → ‖fderivWithin ℝ f H̄ y‖ ≤ B₁) :
    (∀ y ∈ H̄, ∀ z ∈ H̄, ‖f y - f z‖ ≤ B₁ * ‖y - z‖) ∧ ∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ B₁ := by
  have hB0 : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ 0 (by simp))
  have hL : ∀ y ∈ H̄, ∀ z ∈ H̄, ‖f y - f z‖ ≤ B₁ * ‖y - z‖ := fun y hy z hz ↦
    convex_closedUpperHalfPlane.norm_image_sub_le_of_norm_fderivWithin_le
      (hf.differentiableOn (by norm_num)) hB₁ hz hy
  refine ⟨hL, fun y hy ↦ ?_⟩
  rcases lt_or_ge R ‖y‖ with hyR | hyR
  · rw [hfR y hy hyR, abs_zero]
    exact hB0
  set v : ℝ^2 := EuclideanSpace.single (0 : Fin 2) (1 / 4 : ℝ)
  have hv : ‖v‖ = 1 / 4 :=
    (PiLp.norm_single 2 (fun _ : Fin 2 ↦ ℝ) 0 (1 / 4 : ℝ)).trans (by norm_num)
  have hz : 0 ≤ (y + v) 1 := by simpa [v] using hy
  have hzR : R < ‖y + v‖ := by
    have := norm_sub_norm_le v (-y)
    rw [sub_neg_eq_add, norm_neg, add_comm] at this
    linarith
  have := hL y hy (y + v) hz
  rw [hfR _ hz hzR, sub_zero, Real.norm_eq_abs, sub_add_cancel_left, norm_neg, hv] at this
  linarith

/-- **The log-Lipschitz bound of the derivative of the wall law** for `C¹` data supported in a
disc of radius `R ≤ 1/16` with gradient bounded by `B₁`:
`‖D wallLaw f (y) - D wallLaw f (z)‖ ≤ C B₁ |y - z| (1 + log⁺ (1 / |y - z|))` on `H̄`. Proof: the
datum is Lipschitz, hence Hölder of exponent `1/2`, so the derivatives of the approximations
converge; the smoothings keep the gradient bound, and the bound of the cut-off velocity passes
to the limit. -/
theorem exists_norm_fderivWithin_wallLaw_sub_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℝ^2 → ℝ} {R B₁ : ℝ}, R ≤ 1 / 16 → ContDiffOn ℝ 1 f H̄ →
      (∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → f y = 0) →
      (∀ y : ℝ^2, 0 ≤ y 1 → ‖fderivWithin ℝ f H̄ y‖ ≤ B₁) →
      ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
        ‖fderivWithin ℝ (wallLaw f) H̄ y - fderivWithin ℝ (wallLaw f) H̄ z‖ ≤
          C * B₁ * ‖y - z‖ * (1 + Real.posLog (1 / ‖y - z‖)) := by
  obtain ⟨C, hC, h⟩ := exists_norm_fderiv_cutVelocity_sub_le
  refine ⟨C, hC, fun {f R B₁} hR hf hfR hB₁ y z hy hz ↦ ?_⟩
  have hB0 : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ 0 (by simp))
  obtain ⟨hL, hb⟩ := lipschitz_and_abs_le_of_fderivWithin_le hR hf hfR hB₁
  have hfc : ContinuousOn f H̄ := hf.continuousOn
  have hH : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
      |f y - f z| ≤ (B₁ + 2 * B₁) * ‖y - z‖ ^ (1 / 2 : ℝ) := fun y z hy hz ↦ by
    have h := norm_sub_le_max_mul_rpow (S := H̄) (f := f)
      (fun y hy z hz ↦ by rw [dist_eq_norm]; exact hL y hy z hz)
      (fun y hy ↦ by rw [Real.norm_eq_abs]; exact hb y hy)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hy hz
    rw [Real.norm_eq_abs, dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_right (max_le_add_of_nonneg hB0 (by positivity))
      (by positivity))
  have hd := (contDiffOn_wallLaw hfc hR hfR (by norm_num) (by norm_num) (by positivity) hH).2
  refine le_of_tendsto ((hd y hy).sub (hd z hz)).norm (Eventually.of_forall fun n ↦ ?_)
  have hsn := contDiff_halfPlaneSmoothing (lawScale_pos n) hfc
  have hLip : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |f y - f z| ≤ B₁ * ‖y - z‖ ^ (1 : ℝ) :=
    fun y z hy hz ↦ by rw [Real.rpow_one, ← Real.norm_eq_abs]; exact hL y hy z hz
  have hgrad : ∀ x : ℝ^2, 0 ≤ x 1 →
      ‖fderivWithin ℝ (halfPlaneSmoothing (lawScale n) f) H̄ x‖ ≤ B₁ := fun x hx ↦ by
    rw [(hsn.differentiable (by simp) x).fderivWithin
      (uniqueDiffOn_coordinateHalfSpace (1 : Fin 2) x hx)]
    refine norm_fderiv_le_of_lip' ℝ hB0 (Eventually.of_forall fun w ↦ ?_)
    have := abs_halfPlaneSmoothing_sub_le (lawScale_pos n) hfc zero_le_one hLip w x
    rwa [Real.rpow_one, ← Real.norm_eq_abs] at this
  exact h le_rfl (hsn.of_le (by exact_mod_cast le_top)).contDiffOn
    (fun x _ hx ↦ halfPlaneSmoothing_lawScale_eq_zero hR hfR n hx)
    (fun x _ ↦ abs_halfPlaneSmoothing_le (lawScale_pos n) hb x) hgrad
    (isRescaledStream_lawStream hfc hR hfR n) y z hy hz

end Euler.BoundaryBlowup
