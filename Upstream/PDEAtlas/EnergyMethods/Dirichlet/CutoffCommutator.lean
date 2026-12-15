module

public import PDE.EnergyMethods.Dirichlet.Box
import PDE.FDeriv.Laplacian.Product
import PDE.FDeriv.Laplacian.Regularity
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# A Laplacian cutoff commutator on a box

## Motivation
How can one estimate the shell error without a bound for the gradient of the stream?

## The idea
Expand the Laplacian of the product. Moving the remaining first derivative from the stream
onto the kernel adds a divergence, whose integral is zero by the Dirichlet trace.

## Main results
* `Energy.integral_cutoff_laplacian_commutator_box` (all positive coordinate dimensions).

## Relations
Uses `Energy.integral_gradient_add_mul_laplacian_eq_boxFlux_Icc` and the product rule.

## What stays open
There is no estimate on a family of expanding boxes in this identity.
-/

@[expose] public noncomputable section

open PDE MeasureTheory Set
namespace Energy

/-- Integrating a cutoff commutator against a kernel costs only first derivatives of the
kernel: the flux vanishes because the stream has zero trace on every face. -/
theorem integral_cutoff_laplacian_commutator_box {m : ℕ} {a b : ℝ^(m + 1)}
    (hab : a.ofLp ≤ b.ofLp) {u χ K : ℝ^(m + 1) → ℝ}
    (hu : ContDiff ℝ 2 u) (hχ : ContDiff ℝ 2 χ) (hK : ContDiff ℝ 1 K)
    (hface : VanishesOnBoxFaces a b u) :
    let Q := (fun x : ℝ^(m + 1) ↦ x.ofLp) ⁻¹' Icc a.ofLp b.ofLp
    ∫ x in Q, (χ x * laplacian u x - laplacian (fun z ↦ χ z * u z) x) * K x =
      ∫ x in Q, u x * (K x * laplacian χ x +
        2 * ∑ i, ∂[i] K x * ∂[i] χ x) := by
  intro Q
  have compact : IsCompact Q :=
    (EuclideanSpace.equiv (Fin (m + 1)) ℝ).toHomeomorph.isCompact_preimage.mpr isCompact_Icc
  have hp (v : ℝ^(m + 1) → ℝ) (hv : ContDiff ℝ 1 v) (i : Fin (m + 1)) :
      Continuous (∂[i] v) := (contDiff_partialDeriv_of_succ (m := 0) (i := i) hv).continuous
  have hu₁ : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hc : ContDiff ℝ 1 (fun x ↦ u x * K x) := hu₁.mul hK
  let div := fun x ↦ (∑ i, ∂[i] (fun y ↦ u y * K y) x * ∂[i] χ x) + u x * K x * laplacian χ x
  let rhs := fun x ↦ u x * (K x * laplacian χ x + 2 * ∑ i, ∂[i] K x * ∂[i] χ x)
  have hl : Continuous (laplacian χ) := (hχ.coordinate_laplacian (k := 0) (by norm_num)).continuous
  have hχ₁ : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  have hd : IntegrableOn div Q :=
    ((continuous_finsetSum _ (fun i _ ↦ (hp _ hc i).mul (hp χ hχ₁ i))).add
      ((hu.continuous.mul hK.continuous).mul hl)).continuousOn.integrableOn_compact compact
  have hr : IntegrableOn rhs Q := (hu.continuous.mul ((hK.continuous.mul hl).add
    (continuous_const.mul (continuous_finsetSum _ (fun i _ ↦ (hp _ hK i).mul
      (hp χ hχ₁ i)))))).continuousOn.integrableOn_compact compact
  have hflux : ∫ x in Q, div x = 0 := by
    have h := integral_gradient_add_mul_laplacian_eq_boxFlux_Icc a b hab hc hχ
    apply h.trans
    simpa only [mul_assoc] using (boxFlux_mul_eq_zero_of_vanishesOnBoxFaces a b hface
      (fun i x ↦ K x * ∂[i] χ x))
  calc ∫ x in Q, (χ x * laplacian u x - laplacian (fun z ↦ χ z * u z) x) * K x =
      ∫ x in Q, rhs x - 2 * div x := by
        apply integral_congr_ae; filter_upwards with x
        dsimp only [rhs, div]
        rw [laplacian_mul hχ.contDiffAt hu.contDiffAt]
        have prod (i : Fin (m + 1)) : ∂[i] (fun y ↦ u y * K y) x * ∂[i] χ x =
            (∂[i] χ x * ∂[i] u x) * K x + u x * (∂[i] K x * ∂[i] χ x) := by
          rw [partialDeriv_mul (hu.differentiable (by norm_num)).differentiableAt
            (hK.differentiable (by norm_num)).differentiableAt]; ring
        simp only [prod, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        ring
    _ = _ := by rw [integral_sub hr (hd.const_mul 2), integral_const_mul, hflux, mul_zero, sub_zero]

end Energy
