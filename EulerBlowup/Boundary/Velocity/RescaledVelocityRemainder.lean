/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Velocity.RescaledVelocityHolder
import PDE.FDeriv.Reflection.Coordinate

/-!
# The main stream at the origin: the expansion behind Part I, Remark 6.10

## Motivation

Near the origin the remainder `(u_R, v_R)` of the 3D velocity (`velocityRemainder`, (6.46),
(6.49)) vanishes like `C_l |x|³` and `C_l |x|²`, the orders of Part I, Remark 6.10. These orders
rest on the main stream `Ψ` at the origin. How close is `Ψ` to its mixed jet `Ψ_xy(0) x y`
there, in value, in gradient and in Hessian? (step 2 of the Euler outline, the elliptic estimates;
question `bb-euler`)

## The idea

For `v_R = (r^{-1/2} - 1) Ψ_x + r^{-1/2} Ψ₂,x` the orders of the remark use `|Ψ_x| ≲ x₂`,
`|r^{-1/2} - 1| ≲ C_l |x₂|` and `κ = y³ g`. For `u_R` they use the cancellation (6.48): with the
expansions `Ψ_y = Ψ_xy(0) x + O(|x|³)` and `Ψ = Ψ_xy(0) x y + O(|x|⁴)` of Lemma 6.11
(`exists_mainStream_expansion`), the two leading terms of `u_R` combine into
`Ψ_xy(0) x (-(r^{-1/2} - 1) + (C_l/2) y r^{-3/2}) = O(C_l² x y²)`.

This module proves the expansions. On the open half-plane the main stream has the germ of the
quadrant potential of the main source `Ω`, so the Hessian expansion of the potential of an `X₁`
source (the second estimate of Lemma 6.11) gives `|∂ₗ∂ₖΨ - a (1 - δₖₗ)| ≤ C M |y|²` there, with
`a` the integral coefficient of `Ω`. The Hessian of `Ψ` is continuous, so the bound extends to
the wall, and at the origin it says `a = Ψ_xy(0)`, which is `φ_xy(0)` by (6.43). The gradient of
`Ψ` vanishes at the origin: `Ψ = 0` on the wall gives `Ψ_x(0) = 0`, and the decay bound of
`Ψ_y` by the distance to the vertical axis gives `Ψ_y(0) = 0`. Integration along the segment
from the origin, inside the closed half-plane, gives the expansions of the gradient with `|x|³`,
and one more integration the expansion of `Ψ` with `|x|⁴`. In the statements below `x₀` is the
horizontal and `x₁` the normal coordinate, `x` and `y` in the formulas above.

## Main results

The scope is **all** scales, vorticities and streams with `IsSupportedRescaledStream c S ω φ`
and `IsSource (mainSource c ω φ) M`; the constants do not depend on them.

* `exists_hessian_mainStream_sub_le`: on the closed half-plane
  `|∂ₗ∂ₖΨ - a (1 - δₖₗ)| ≤ C M |y|²`, `a = mixedCoefficient Ω`.
* `exists_mainStream_expansion`: `a = φ_xy(0)`, and on the closed half-plane
  `|Ψ_y - φ_xy(0) x₀| ≤ C M |x|³`, `|Ψ_x - φ_xy(0) x₁| ≤ C M |x|³` and
  `|Ψ - φ_xy(0) x₀ x₁| ≤ C M |x|⁴`.
* `le_of_forall_add_smul_single`: a bound `F ≤ G` at the points `y + t e₂`, `t > 0`, passes to
  `y` when `F` and `G` are continuous at `y` (all such functions).

## Relations

The Hessian expansion is `exists_hessian_expansion` (`HessianExpansion.lean`). The germ of the
main stream (`mainStream_eventuallyEq`) and its decay (`exists_decay_mainStream_of_source`) are
in `RescaledVelocityBounds.lean`; `mixedDeriv_mainStream_zero` and `mainStream_boundary` are in
`MainTerms.lean`. The remainder `velocityRemainder` is defined in `RescaledVelocity.lean`.

`RemainderPowerBounds.lean` turns the two results into the two-scale bounds of `Ψ - a x₀ x₁`
(`exists_isPowerBoundOn_mainStream`), and `RemainderDecomposition.lean` uses the identity
`a = φ_xy(0)`. The orders of Remark 6.10 are proved there as two-scale bounds
(`exists_isPowerBoundOn_velocityRemainder`), with the cancellation (6.48) as `cancellation_eq`
and `isPowerBoundOn_cancellation`.

## What stays open

Nothing in this module. The constants are not computed. The orders of the remainder are not
proved here but in `RemainderDecomposition.lean`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.46)-(6.49), Remark 6.10.
-/

@[expose] public section

noncomputable section

open Set Filter Metric Boussinesq.BoundaryBlowup
open scoped Topology

open PDE (partialDeriv_comp_coord partialDeriv_congr_nhds partialDeriv_const_smul partialDeriv_mul
  partialDeriv_sub)

open PDE (partialDeriv_const partialDeriv_coord)

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

variable {c S : ℝ} {ω φ : ℝ^2 → ℝ}

/-! ### The expansion of the main stream (Lemma 6.11 integrated) -/

/-- A bound `F ≤ G` at the points `y + t e₂`, `t > 0`, passes to `y` for `F`, `G` continuous at
`y`. -/
theorem le_of_forall_add_smul_single {F G : ℝ^2 → ℝ} {y : ℝ^2} (hF : ContinuousAt F y)
    (hG : ContinuousAt G y)
    (h : ∀ t : ℝ, 0 < t → F (y + t • EuclideanSpace.single 1 1) ≤
      G (y + t • EuclideanSpace.single 1 1)) : F y ≤ G y := by
  have hline : Tendsto (fun t : ℝ ↦ y + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      (𝓝[>] 0) (𝓝 y) := by
    have : Continuous (fun t : ℝ ↦ y + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
      fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto (hF.tendsto.comp hline) (hG.tendsto.comp hline)
    (eventually_nhdsWithin_of_forall fun t ht ↦ h t ht)

/-- The points `y + t e₂`, `t > 0`, of the closed half-plane lie in the open half-plane. -/
private theorem add_smul_single_pos {y : ℝ^2} (hy : 0 ≤ y 1) {t : ℝ} (ht : 0 < t) :
    0 < (y + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 := by
  have h1 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 1 := by simp
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h1, mul_one]
  linarith

/-- **The second estimate of Lemma 6.11 for the main stream on the closed half-plane**:
`|∂ₗ∂ₖΨ - Ψ_xy(0) m_kl| ≤ C M |y|²` with the integral coefficient `Ψ_xy(0)` of the main source
and `m_kl = 1 - δₖₗ`. Proof: on the open half-plane the main stream has the germ of the quadrant
potential of the main source, for which this is `exists_hessian_expansion`; the Hessian of the
main stream is continuous, so the bound passes to the wall. -/
theorem exists_hessian_mainStream_sub_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ⦃c S M : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S ω φ →
      IsSource (mainSource c ω φ) M → ∀ y : ℝ^2, 0 ≤ y 1 → ∀ k l : Fin 2,
        |(∂[l] (∂[k] (mainStream c φ))) y -
          IncompressibleFlow.mixedCoefficient (mainSource c ω φ) * (if k = l then 0 else 1)| ≤
          C * M * ‖y‖ ^ 2 := by
  obtain ⟨C, hC, hE⟩ := exists_hessian_expansion
  refine ⟨C, hC, fun c S M ω φ hS hΩ y hy k l ↦ ?_⟩
  have hM := hΩ.nonneg
  have hint (z : ℝ^2) (hz : 0 < z 1) :
      |(∂[l] (∂[k] (mainStream c φ))) z -
        IncompressibleFlow.mixedCoefficient (mainSource c ω φ) * (if k = l then 0 else 1)| ≤
        C * M * ‖z‖ ^ 2 := by
    rw [secondPartialDeriv_congr (mainStream_eventuallyEq hS hz) l k]
    refine ((hE hΩ).2 z hz k l).trans ?_
    gcongr
    exact min_le_left _ _
  rcases hy.lt_or_eq with hy | hy
  · exact hint y hy
  · have hΨ : ContDiff ℝ 2 (mainStream c φ) :=
      contDiff_mainStream hS.scale_pos hS.stream.contDiff
    have hcont : Continuous (∂[l] (∂[k] (mainStream c φ))) :=
      ((hΨ.partialDeriv k (k := 1)).partialDeriv l (k := 0)).continuous
    refine le_of_forall_add_smul_single (F := fun z ↦ |(∂[l] (∂[k] (mainStream c φ))) z -
      IncompressibleFlow.mixedCoefficient (mainSource c ω φ) * (if k = l then 0 else 1)|)
      (G := fun z ↦ C * M * ‖z‖ ^ 2) ((hcont.sub continuous_const).abs.continuousAt)
      (by fun_prop) fun t ht ↦ hint _ (add_smul_single_pos hy.symm.ge ht)

/-- The closed half-plane inside a closed disc is convex. -/
private theorem convex_closedRegion (ρ : ℝ) :
    Convex ℝ {y : ℝ^2 | 0 ≤ y 1 ∧ ‖y‖ ≤ ρ} := by
  have h1 : Convex ℝ {y : ℝ^2 | 0 ≤ y 1} :=
    convex_halfSpace_ge (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).isLinear 0
  have h2 : Convex ℝ (closedBall (0 : ℝ^2) ρ) := convex_closedBall _ _
  have := h1.inter h2
  convert this using 1
  ext y; simp

/-- Mean value bound from the origin on the closed half-plane. -/
private theorem abs_le_of_partialDeriv_le_zero {g : ℝ^2 → ℝ} (hg : Differentiable ℝ g)
    (h0 : g 0 = 0) {x : ℝ^2} (hx : 0 ≤ x 1) {K : ℝ}
    (hb : ∀ y : ℝ^2, 0 ≤ y 1 → ‖y‖ ≤ ‖x‖ → |(∂[(0 : Fin 2)] g) y| + |(∂[(1 : Fin 2)] g) y| ≤ K) :
    |g x| ≤ K * ‖x‖ := by
  have h := (convex_closedRegion ‖x‖).norm_image_sub_le_of_norm_fderiv_le (f := g) (C := K)
    (x := 0) (y := x) (fun y _ ↦ hg y)
    (fun y hy ↦ ((PDE.norm_fderiv_le_sum_norm_partialDeriv g y).trans_eq
      (Fin.sum_univ_two _)).trans (hb y (And.left hy) (And.right hy)))
    ⟨by simp, by simp⟩ ⟨hx, le_refl _⟩
  rwa [h0, sub_zero, sub_zero, Real.norm_eq_abs] at h

/-- The first-derivative expansion from the Hessian bound: if `|∂ₗ∂ₖΨ - a m_kl| ≤ K |y|²` on the
closed half-plane, `Ψ` is `C²` and `∂ᵢΨ(0) = 0`, then `|∂ᵢΨ(x) - a x_j| ≤ 2 K |x|³` for `{i, j} =
{0, 1}`. -/
private theorem abs_partialDeriv_sub_linear_le {Ψ : ℝ^2 → ℝ} (hΨ : ContDiff ℝ 2 Ψ) {a K : ℝ}
    (hK : 0 ≤ K)
    (hA : ∀ y : ℝ^2, 0 ≤ y 1 → ∀ k l : Fin 2,
      |(∂[l] (∂[k] Ψ)) y - a * (if k = l then 0 else 1)| ≤ K * ‖y‖ ^ 2)
    {i j : Fin 2} (hij : j ≠ i) (h0 : (∂[i] Ψ) 0 = 0) {x : ℝ^2} (hx : 0 ≤ x 1) :
    |(∂[i] Ψ) x - a * x j| ≤ 2 * K * ‖x‖ ^ 3 := by
  have hd : Differentiable ℝ (∂[i] Ψ) := (hΨ.partialDeriv i (k := 1)).differentiable (by norm_num)
  have hlin : Differentiable ℝ (fun y : ℝ^2 ↦ a * y j) :=
    (differentiable_const _).mul (EuclideanSpace.proj j : ℝ^2 →L[ℝ] ℝ).differentiable
  have hpl (l : Fin 2) (y : ℝ^2) :
      (∂[l] (fun y : ℝ^2 ↦ a * y j)) y = a * (if i = l then 0 else 1) := by
    rw [show (fun y : ℝ^2 ↦ a * y j) = fun y ↦ a • (fun z : ℝ^2 ↦ z j) y from rfl,
      partialDeriv_const_smul, partialDeriv_coord, smul_eq_mul]
    congr 1
    fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all
  have h := abs_le_of_partialDeriv_le_zero (g := fun y ↦ (∂[i] Ψ) y - a * y j) (hd.sub hlin)
    (by simp [h0]) hx (K := 2 * K * ‖x‖ ^ 2) fun y hy hyx ↦ by
      rw [partialDeriv_sub (hd y) (hlin y), partialDeriv_sub (hd y) (hlin y), hpl, hpl]
      have hyx2 : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hyx 2
      have e0 := hA y hy i 0
      have e1 := hA y hy i 1
      have : K * ‖y‖ ^ 2 ≤ K * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left hyx2 hK
      linarith
  calc |(∂[i] Ψ) x - a * x j| ≤ 2 * K * ‖x‖ ^ 2 * ‖x‖ := h
    _ = 2 * K * ‖x‖ ^ 3 := by ring

/-- **The expansion of the main stream (Lemma 6.11, integrated)**: on the closed half-plane,
`|Ψ_y - Ψ_xy(0) x| ≤ C M |x|³`, `|Ψ_x - Ψ_xy(0) y| ≤ C M |x|³` and
`|Ψ - Ψ_xy(0) x y| ≤ C M |x|⁴`, where `Ψ_xy(0) = φ_xy(0)` is the integral coefficient of the main
source.

These are the expansions from which the orders of the velocity remainder at the origin follow.
Proof: the Hessian bound `exists_hessian_mainStream_sub_le` at the origin identifies the
coefficient; `Ψ` and its gradient vanish at the origin; and the bounds follow by integrating the
Hessian bound twice along segments from the origin. -/
theorem exists_mainStream_expansion : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ⦃c S M : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S ω φ →
      IsSource (mainSource c ω φ) M →
      IncompressibleFlow.mixedCoefficient (mainSource c ω φ) =
          (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 ∧
      ∀ x : ℝ^2, 0 ≤ x 1 →
        |(∂[(1 : Fin 2)] (mainStream c φ)) x -
            (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 * x 0| ≤ C * M * ‖x‖ ^ 3 ∧
        |(∂[(0 : Fin 2)] (mainStream c φ)) x -
            (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 * x 1| ≤ C * M * ‖x‖ ^ 3 ∧
        |mainStream c φ x - (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 * (x 0 * x 1)| ≤
          C * M * ‖x‖ ^ 4 := by
  obtain ⟨C, hC, hA⟩ := exists_hessian_mainStream_sub_le
  obtain ⟨Cd, hCd, hD⟩ := exists_decay_mainStream_of_source
  refine ⟨4 * C, by positivity, fun c S M ω φ hS hΩ ↦ ?_⟩
  have hM := hΩ.nonneg
  have hc := hS.scale_pos
  have hΨ : ContDiff ℝ 2 (mainStream c φ) := contDiff_mainStream hc hS.stream.contDiff
  set cm := IncompressibleFlow.mixedCoefficient (mainSource c ω φ)
  have hA' := hA hS hΩ
  have hcm : cm = (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 := by
    have h := hA' 0 (by simp) 1 0
    have hif : (if (1 : Fin 2) = 0 then (0 : ℝ) else 1) = 1 := by simp
    rw [hif, mul_one, norm_zero] at h
    have h' : |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (mainStream c φ))) 0 - cm| ≤ 0 := by
      simpa using h
    rw [← mixedDeriv_mainStream_zero hS]
    linarith [abs_nonpos_iff.mp h', abs_nonneg ((∂[(0 : Fin 2)] (∂[(1 : Fin 2)]
      (mainStream c φ))) 0 - cm)]
  refine ⟨hcm, fun x hx ↦ ?_⟩
  rw [← hcm]
  have hd1 : Differentiable ℝ (∂[(1 : Fin 2)] (mainStream c φ)) :=
    (hΨ.partialDeriv 1 (k := 1)).differentiable (by norm_num)
  -- `∂ᵢΨ(0) = 0`
  have h1zero : (∂[(1 : Fin 2)] (mainStream c φ)) 0 = 0 := by
    have hρc : Continuous (fun z : ℝ^2 ↦ (1 + ‖z‖) ^ (-(1 / 32) : ℝ)) :=
      (continuous_const.add continuous_norm).rpow_const fun z ↦
        Or.inl (by positivity : (0 : ℝ) < 1 + ‖z‖).ne'
    have hle := le_of_forall_add_smul_single (y := 0)
      (F := fun z ↦ |(∂[(1 : Fin 2)] (mainStream c φ)) z|)
      (G := fun z ↦ Cd * M * |z 0| * (1 + ‖z‖) ^ (-(1 / 32) : ℝ))
      (hd1.continuous.abs.continuousAt)
      (((continuous_const.mul (EuclideanSpace.proj (0 : Fin 2) :
        ℝ^2 →L[ℝ] ℝ).continuous.abs).mul hρc).continuousAt)
      fun t ht ↦ (hD hS hΩ _ (add_smul_single_pos (le_refl _) ht)).2.1
    simpa using hle
  have hwall : PDE.Common.VanishesOnCoordinateHyperplane (1 : Fin 2) (mainStream c φ) :=
    fun y hy ↦ mainStream_boundary hS.stream hy
  have h0zero : (∂[(0 : Fin 2)] (mainStream c φ)) 0 = 0 :=
    PDE.Common.VanishesOnCoordinateHyperplane.partialDeriv_eq_zero_of_ne (by decide) hwall
      (by simp [PDE.Common.coordinateHyperplane]) (hΨ.differentiable (by norm_num) 0)
  have hΨ0 : mainStream c φ 0 = 0 := mainStream_boundary hS.stream (by simp)
  have hKM : 0 ≤ C * M := by positivity
  have hg1 (y : ℝ^2) (hy : 0 ≤ y 1) :
      |(∂[(1 : Fin 2)] (mainStream c φ)) y - cm * y 0| ≤ 2 * (C * M) * ‖y‖ ^ 3 :=
    abs_partialDeriv_sub_linear_le hΨ hKM (fun z hz k l ↦ by simpa [mul_assoc] using hA' z hz k l)
      (by decide) h1zero hy
  have hg0 (y : ℝ^2) (hy : 0 ≤ y 1) :
      |(∂[(0 : Fin 2)] (mainStream c φ)) y - cm * y 1| ≤ 2 * (C * M) * ‖y‖ ^ 3 :=
    abs_partialDeriv_sub_linear_le hΨ hKM (fun z hz k l ↦ by simpa [mul_assoc] using hA' z hz k l)
      (by decide) h0zero hy
  have hn : 0 ≤ ‖x‖ := norm_nonneg _
  have hC3 : 0 ≤ C * M * ‖x‖ ^ 3 := by positivity
  refine ⟨(hg1 x hx).trans (by nlinarith), (hg0 x hx).trans (by nlinarith), ?_⟩
  -- the stream expansion
  have hmono : Differentiable ℝ (fun y : ℝ^2 ↦ cm * (y 0 * y 1)) :=
    (differentiable_const _).mul (((EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ)
      ).differentiable.mul (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiable)
  have hΨd : Differentiable ℝ (mainStream c φ) := hΨ.differentiable (by norm_num)
  have hh := abs_le_of_partialDeriv_le_zero (g := fun y ↦ mainStream c φ y - cm * (y 0 * y 1))
    (hΨd.sub hmono) (by simp [hΨ0]) hx (K := 4 * (C * M) * ‖x‖ ^ 3) fun y hy hyx ↦ by
      rw [partialDeriv_sub (hΨd y) (hmono y), partialDeriv_sub (hΨd y) (hmono y),
        IncompressibleFlow.partialDeriv_zero_mixedMonomial,
        IncompressibleFlow.partialDeriv_one_mixedMonomial]
      have hy3 : ‖y‖ ^ 3 ≤ ‖x‖ ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hyx 3
      have : (C * M) * ‖y‖ ^ 3 ≤ (C * M) * ‖x‖ ^ 3 := mul_le_mul_of_nonneg_left hy3 hKM
      linarith [hg1 y hy, hg0 y hy]
  calc |mainStream c φ x - cm * (x 0 * x 1)| ≤ 4 * (C * M) * ‖x‖ ^ 3 * ‖x‖ := hh
    _ = 4 * C * M * ‖x‖ ^ 4 := by ring

end Euler.BoundaryBlowup
