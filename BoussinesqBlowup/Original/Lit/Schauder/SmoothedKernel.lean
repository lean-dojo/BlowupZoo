/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Basic
import PDE.FDeriv.PartialDeriv.Support

public import BoussinesqBlowup.Original.Hypotheses
import BoussinesqBlowup.Original.Lit.Newtonian
import CAS.CEGA
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Second derivatives of the Newtonian potential

The second derivatives of `NF` are singular integrals, so they are approached through the smoothed
kernel `Greg δ = (4π)⁻¹ log (|z|^2 + δ^2)` with derivatives `dG`, `d2G`. Minus half the bump `ρδ`
of mass one on the diagonal, `d2G` gives kernels `kδ` whose integral over every disc about the
origin is zero (`setIntegral_kδ_ball`). The convolution with `kδ` is bounded on `C^α` uniformly in
`δ` by splitting a difference into a near part, a far part and a shell (`Sδ_diff_identity`,
`far_bound`, `shell_bound`, `unif_holder_bound`), and letting `δ → 0` gives the bounds for
`∂ᵢ∂ⱼ NF` (`sup_bound`, `holder_bound`). Iterated partials of `NF` fall on the source
(`iterPartial_newtonPotential`).

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer, Berlin, 2001,
  [doi:10.1007/978-3-642-61798-0](https://doi.org/10.1007/978-3-642-61798-0). Chapter 4, Poisson's
  Equation and the Newtonian Potential.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric InnerProductSpace
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup.Lit

open PDE

/-- The partial `∂ᵢ Greg δ = (2π)⁻¹ zᵢ / (|z|^2 + δ^2)`. -/
def dG (i : Fin 2) (δ : ℝ) (z : R2) : ℝ := (2 * π)⁻¹ * (z i / (‖z‖ ^ 2 + δ ^ 2))

/-- The second partial `∂ⱼ∂ᵢ Greg δ = (2π)⁻¹ (δᵢⱼ / (|z|^2 + δ^2) - 2 zᵢ zⱼ / (|z|^2 + δ^2)^2)`. -/
def d2G (i j : Fin 2) (δ : ℝ) (z : R2) : ℝ :=
  (2 * π)⁻¹ * ((if i = j then (1 : ℝ) else 0) / (‖z‖ ^ 2 + δ ^ 2)
    - 2 * z i * z j / (‖z‖ ^ 2 + δ ^ 2) ^ 2)

/-- The bump `ρδ δ z = π⁻¹ δ^2 / (|z|^2 + δ^2)^2`, of mass one, which concentrates at the origin
as `δ → 0`. -/
def ρδ (δ : ℝ) (z : R2) : ℝ := π⁻¹ * (δ ^ 2 / (‖z‖ ^ 2 + δ ^ 2) ^ 2)

/-- The cancelling kernel `kδ = ∂ⱼ∂ᵢ Greg δ - (δᵢⱼ / 2) ρδ`, whose integral over every disc about
the origin vanishes. -/
def kδ (i j : Fin 2) (δ : ℝ) (z : R2) : ℝ :=
  d2G i j δ z - (if i = j then (1 : ℝ) else 0) / 2 * ρδ δ z

/-- Convolution with the second derivative of the smoothed kernel, `x ↦ ∫ d2G y h (x - y) dy`. -/
def Tδ (i j : Fin 2) (δ : ℝ) (h : R2 → ℝ) (x : R2) : ℝ := ∫ y, d2G i j δ y * h (x - y)

/-- Convolution with the cancelling kernel, `x ↦ ∫ kδ y h (x - y) dy`. -/
def Sδ (i j : Fin 2) (δ : ℝ) (h : R2 → ℝ) (x : R2) : ℝ := ∫ y, kδ i j δ y * h (x - y)

/-- For `δ ≠ 0` the smoothed kernel, its first and second derivatives, the bump and the cancelling
kernels are all smooth. -/
private theorem kernels_smooth (δ : ℝ) (hδ : δ ≠ 0) :
    ContDiff ℝ ∞ (Greg δ) ∧ (∀ i : Fin 2, ContDiff ℝ ∞ (dG i δ)) ∧
      (∀ i j : Fin 2, ContDiff ℝ ∞ (d2G i j δ)) ∧ ContDiff ℝ ∞ (ρδ δ) ∧
      (∀ i j : Fin 2, ContDiff ℝ ∞ (kδ i j δ)) := by
  have hc : ∀ i : Fin 2, ContDiff ℝ ∞ (fun z : R2 ↦ z i) := fun i ↦
    (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).contDiff
  have hs : ContDiff ℝ ∞ (fun z : R2 ↦ ‖z‖ ^ 2 + δ ^ 2) := (contDiff_norm_sq ℝ).add contDiff_const
  have hne : ∀ z : R2, ‖z‖ ^ 2 + δ ^ 2 ≠ 0 := fun z ↦ by positivity
  have hne2 : ∀ z : R2, (‖z‖ ^ 2 + δ ^ 2) ^ 2 ≠ 0 := fun z ↦ pow_ne_zero _ (hne z)
  have hdG : ∀ i, ContDiff ℝ ∞ (dG i δ) := fun i ↦ by
    unfold dG; exact contDiff_const.mul ((hc i).div hs hne)
  have hd2G : ∀ i j, ContDiff ℝ ∞ (d2G i j δ) := fun i j ↦ by
    unfold d2G
    exact contDiff_const.mul ((contDiff_const.div hs hne).sub
      (((contDiff_const.mul (hc i)).mul (hc j)).div (hs.pow 2) hne2))
  have hρ : ContDiff ℝ ∞ (ρδ δ) := by
    unfold ρδ; exact contDiff_const.mul (contDiff_const.div (hs.pow 2) hne2)
  refine ⟨Greg_contDiff δ hδ, hdG, hd2G, hρ, fun i j ↦ ?_⟩
  unfold kδ
  exact (hd2G i j).sub (contDiff_const.mul hρ)

/-- The first partials of the smoothed kernel are `dG`. -/
private theorem pd_kernels_aux1 (δ : ℝ) (hδ : δ ≠ 0) (i : Fin 2) : pd i (Greg δ) = dG i δ :=
  funext fun z ↦ (pd_Greg δ hδ i z).trans (mul_div_assoc _ _ _)

/-- The partials of `dG i δ` are `d2G i j δ`. -/
private theorem pd_kernels_aux2 (δ : ℝ) (hδ : δ ≠ 0) (i j : Fin 2) : pd j (dG i δ) = d2G i j δ := by
  funext z
  have hne : ‖z‖ ^ 2 + δ ^ 2 ≠ 0 := by positivity
  have hs : HasFDerivAt (fun z : R2 ↦ ‖z‖ ^ 2 + δ ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt.add_const (δ ^ 2)
  have hc : HasFDerivAt (fun z : R2 ↦ z i) (EuclideanSpace.proj i : R2 →L[ℝ] ℝ) z :=
    (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).hasFDerivAt
  have hq : HasFDerivAt (fun y : R2 ↦ (2 * π)⁻¹ * (y i * (‖y‖ ^ 2 + δ ^ 2)⁻¹)) _ z :=
    (hc.mul ((hasDerivAt_inv hne).comp_hasFDerivAt z hs)).const_mul ((2 * π)⁻¹)
  have hfun : dG i δ = fun z : R2 ↦ (2 * π)⁻¹ * (z i * (‖z‖ ^ 2 + δ ^ 2)⁻¹) := by rfl
  unfold pd
  rw [hfun, hq.fderiv]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  simp [e, EuclideanSpace.inner_single_right, d2G]
  split_ifs with hij
  · subst hij
    field_simp
    ring
  · field_simp
    ring

/-- The first and second partials of the smoothed kernel are `dG` and `d2G`. -/
private theorem pd_kernels (δ : ℝ) (hδ : δ ≠ 0) (i j : Fin 2) :
    pd i (Greg δ) = dG i δ ∧ pd j (dG i δ) = d2G i j δ := by
  exact ⟨pd_kernels_aux1 δ hδ i, pd_kernels_aux2 δ hδ i j⟩

/-- `|d2G i j δ z| ≤ (2π)⁻¹ · 3 / (|z|^2 + δ^2)`. -/
private theorem kernel_bounds_aux_d2G (δ : ℝ) (i j : Fin 2) (z : R2) (hs : 0 < ‖z‖ ^ 2 + δ ^ 2) :
    |d2G i j δ z| ≤ (2 * π)⁻¹ * (3 / (‖z‖ ^ 2 + δ ^ 2)) := by
  have hi : |z i| ≤ ‖z‖ := abs_apply_le_norm z i
  have hj : |z j| ≤ ‖z‖ := abs_apply_le_norm z j
  have hij : |z i * z j| ≤ ‖z‖ ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)
  have h1 : |(if i = j then (1 : ℝ) else 0) / (‖z‖ ^ 2 + δ ^ 2)| ≤ 1 / (‖z‖ ^ 2 + δ ^ 2) := by
    rw [abs_div, abs_of_pos hs]
    refine div_le_div_of_nonneg_right ?_ hs.le
    split_ifs <;> simp
  have h2 : |2 * z i * z j / (‖z‖ ^ 2 + δ ^ 2) ^ 2| ≤ 2 / (‖z‖ ^ 2 + δ ^ 2) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (‖z‖ ^ 2 + δ ^ 2) ^ 2),
      show |2 * z i * z j| = 2 * |z i * z j| by
        rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)],
      div_le_div_iff₀ (by positivity) hs]
    calc 2 * |z i * z j| * (‖z‖ ^ 2 + δ ^ 2) ≤ 2 * ‖z‖ ^ 2 * (‖z‖ ^ 2 + δ ^ 2) := by gcongr
      _ ≤ 2 * (‖z‖ ^ 2 + δ ^ 2) ^ 2 := by nlinarith [sq_nonneg δ, hs]
  have hπ : 0 < (2 * π)⁻¹ := by positivity
  unfold d2G
  rw [abs_mul, abs_of_pos hπ]
  refine mul_le_mul_of_nonneg_left ?_ hπ.le
  calc |(if i = j then (1 : ℝ) else 0) / (‖z‖ ^ 2 + δ ^ 2) - 2 * z i * z j / (‖z‖ ^ 2 + δ ^ 2) ^ 2|
      ≤ |(if i = j then (1 : ℝ) else 0) / (‖z‖ ^ 2 + δ ^ 2)| +
        |2 * z i * z j / (‖z‖ ^ 2 + δ ^ 2) ^ 2| :=
        abs_sub _ _
    _ ≤ 1 / (‖z‖ ^ 2 + δ ^ 2) + 2 / (‖z‖ ^ 2 + δ ^ 2) := add_le_add h1 h2
    _ = 3 / (‖z‖ ^ 2 + δ ^ 2) := by ring

/-- `0 ≤ ρδ δ z ≤ π⁻¹ / (|z|^2 + δ^2)`. -/
private theorem kernel_bounds_aux_ρ (δ : ℝ) (z : R2) (hs : 0 < ‖z‖ ^ 2 + δ ^ 2) :
    0 ≤ ρδ δ z ∧ ρδ δ z ≤ π⁻¹ * (1 / (‖z‖ ^ 2 + δ ^ 2)) := by
  unfold ρδ
  refine ⟨by positivity, mul_le_mul_of_nonneg_left ?_ (by positivity)⟩
  rw [div_le_div_iff₀ (by positivity) hs]
  nlinarith [sq_nonneg ‖z‖, sq_nonneg δ, hs]

/-- `|kδ i j δ z| ≤ (2 / π) / (|z|^2 + δ^2)`. -/
private theorem kernel_bounds_aux_k (δ : ℝ) (i j : Fin 2) (z : R2) (hs : 0 < ‖z‖ ^ 2 + δ ^ 2) :
    |kδ i j δ z| ≤ (2 / π) * (1 / (‖z‖ ^ 2 + δ ^ 2)) := by
  have h1 := kernel_bounds_aux_d2G δ i j z hs
  obtain ⟨hρ0, hρ⟩ := kernel_bounds_aux_ρ δ z hs
  have h2 : |(if i = j then (1 : ℝ) else 0) / 2 * ρδ δ z| ≤
      1 / 2 * (π⁻¹ * (1 / (‖z‖ ^ 2 + δ ^ 2))) := by
    rw [abs_mul, abs_of_nonneg hρ0]
    refine mul_le_mul ?_ hρ hρ0 (by norm_num)
    split_ifs <;> simp
  unfold kδ
  calc |d2G i j δ z - (if i = j then (1 : ℝ) else 0) / 2 * ρδ δ z|
      ≤ |d2G i j δ z| + |(if i = j then (1 : ℝ) else 0) / 2 * ρδ δ z| := abs_sub _ _
    _ ≤ (2 * π)⁻¹ * (3 / (‖z‖ ^ 2 + δ ^ 2)) + 1 / 2 * (π⁻¹ * (1 / (‖z‖ ^ 2 + δ ^ 2))) :=
        add_le_add h1 h2
    _ = (2 / π) * (1 / (‖z‖ ^ 2 + δ ^ 2)) := by ring

/-- Kernel bounds uniform in `δ`: `|dG j δ z| ≤ 1 / (2π |z|)`, `ρδ ≥ 0`, and
`|kδ i j δ z| ≤ 1 / |z|^2` for `z ≠ 0`. -/
private theorem kernel_bounds (δ : ℝ) (i j : Fin 2) (z : R2) :
    |dG j δ z| ≤ (2 * π)⁻¹ * ‖z‖⁻¹ ∧ 0 ≤ ρδ δ z ∧ (z ≠ 0 → |kδ i j δ z| ≤ 1 / ‖z‖ ^ 2) := by
  have hs0 : 0 ≤ ‖z‖ ^ 2 + δ ^ 2 := by positivity
  have hπ : 0 < (2 * π)⁻¹ := by positivity
  refine ⟨?_, by unfold ρδ; positivity, fun hz ↦ ?_⟩
  · unfold dG
    rw [abs_mul, abs_of_pos hπ]
    refine mul_le_mul_of_nonneg_left ?_ hπ.le
    rw [abs_div, abs_of_nonneg hs0]
    rcases eq_or_lt_of_le (norm_nonneg z) with hn | hn
    · have h0 : z = 0 := norm_eq_zero.mp hn.symm
      subst h0
      simp
    · have hs : 0 < ‖z‖ ^ 2 + δ ^ 2 := by positivity
      calc |z j| / (‖z‖ ^ 2 + δ ^ 2) ≤ ‖z‖ / ‖z‖ ^ 2 :=
            div_le_div₀ (norm_nonneg _) (abs_apply_le_norm z j) (by positivity) (by nlinarith)
        _ = ‖z‖⁻¹ := by field_simp
  · have hs : 0 < ‖z‖ ^ 2 + δ ^ 2 := by positivity
    refine (kernel_bounds_aux_k δ i j z hs).trans ?_
    have hπ2 : 2 / π ≤ 1 := by cega
    have hs' : 1 / (‖z‖ ^ 2 + δ ^ 2) ≤ 1 / ‖z‖ ^ 2 :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith [sq_nonneg δ])
    calc 2 / π * (1 / (‖z‖ ^ 2 + δ ^ 2)) ≤ 1 * (1 / ‖z‖ ^ 2) :=
          mul_le_mul hπ2 hs' (by positivity) zero_le_one
      _ = 1 / ‖z‖ ^ 2 := one_mul _

/-- For `δ > 0` the bump and the cancelling kernels are continuous and bounded by `1 / δ^2`. -/
private theorem kernels_bounded (δ : ℝ) (hδ : 0 < δ) :
    Continuous (ρδ δ) ∧ (∀ z : R2, ρδ δ z ≤ 1 / δ ^ 2) ∧
      ∀ i j : Fin 2, Continuous (kδ i j δ) ∧ ∀ z : R2, |kδ i j δ z| ≤ 1 / δ ^ 2 := by
  obtain ⟨-, -, -, hρ, hk⟩ := kernels_smooth δ hδ.ne'
  have hsd : ∀ z : R2, 1 / (‖z‖ ^ 2 + δ ^ 2) ≤ 1 / δ ^ 2 := fun z ↦
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith [sq_nonneg ‖z‖])
  have hπ1 : π⁻¹ ≤ 1 := by cega
  have hπ2 : 2 / π ≤ 1 := by cega
  refine ⟨hρ.continuous, fun z ↦ ?_, fun i j ↦ ⟨(hk i j).continuous, fun z ↦ ?_⟩⟩
  · have hs : 0 < ‖z‖ ^ 2 + δ ^ 2 := by positivity
    calc ρδ δ z ≤ π⁻¹ * (1 / (‖z‖ ^ 2 + δ ^ 2)) := (kernel_bounds_aux_ρ δ z hs).2
      _ ≤ 1 * (1 / δ ^ 2) := mul_le_mul hπ1 (hsd z) (by positivity) zero_le_one
      _ = 1 / δ ^ 2 := one_mul _
  · have hs : 0 < ‖z‖ ^ 2 + δ ^ 2 := by positivity
    calc |kδ i j δ z| ≤ 2 / π * (1 / (‖z‖ ^ 2 + δ ^ 2)) := kernel_bounds_aux_k δ i j z hs
      _ ≤ 1 * (1 / δ ^ 2) := mul_le_mul hπ2 (hsd z) (by positivity) zero_le_one
      _ = 1 / δ ^ 2 := one_mul _

/-- The derivative of `kδ i j δ` in the direction `e l`, written out. -/
private theorem fderiv_kδ_bound_aux_pd (δ : ℝ) (hδ : δ ≠ 0) (i j l : Fin 2) (z : R2) :
    fderiv ℝ (kδ i j δ) z (e l) =
      -π⁻¹ * (if i = j then (1 : ℝ) else 0) * z l * ((‖z‖ ^ 2 + δ ^ 2)⁻¹) ^ 2
        - π⁻¹ * ((if i = l then (1 : ℝ) else 0) * z j + (if j = l then (1 : ℝ) else 0) * z i)
            * ((‖z‖ ^ 2 + δ ^ 2)⁻¹) ^ 2
        + 4 * π⁻¹ * z i * z j * z l * ((‖z‖ ^ 2 + δ ^ 2)⁻¹) ^ 3
        + 2 * π⁻¹ * (if i = j then (1 : ℝ) else 0) * δ ^ 2 * z l * ((‖z‖ ^ 2 + δ ^ 2)⁻¹) ^ 3 := by
  have hne : ‖z‖ ^ 2 + δ ^ 2 ≠ 0 := by positivity
  have hs : HasFDerivAt (fun z : R2 ↦ ‖z‖ ^ 2 + δ ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt.add_const (δ ^ 2)
  have hu : HasFDerivAt (fun y : R2 ↦ (‖y‖ ^ 2 + δ ^ 2)⁻¹)
      (-((‖z‖ ^ 2 + δ ^ 2) ^ 2)⁻¹ • (2 • innerSL ℝ z)) z :=
    (hasDerivAt_inv hne).comp_hasFDerivAt z hs
  have hci : HasFDerivAt (fun z : R2 ↦ z i) (EuclideanSpace.proj i : R2 →L[ℝ] ℝ) z :=
    (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).hasFDerivAt
  have hcj : HasFDerivAt (fun z : R2 ↦ z j) (EuclideanSpace.proj j : R2 →L[ℝ] ℝ) z :=
    (EuclideanSpace.proj j : R2 →L[ℝ] ℝ).hasFDerivAt
  have hK : HasFDerivAt (fun y : R2 ↦
      (2 * π)⁻¹ * ((if i = j then (1 : ℝ) else 0) * (‖y‖ ^ 2 + δ ^ 2)⁻¹
        - 2 * y i * y j * ((‖y‖ ^ 2 + δ ^ 2)⁻¹) ^ 2)
      - (if i = j then (1 : ℝ) else 0) / 2 * (π⁻¹ * (δ ^ 2 * ((‖y‖ ^ 2 + δ ^ 2)⁻¹) ^ 2))) _ z :=
    (((hu.const_mul _).sub (((hci.const_mul 2).mul hcj).mul (hu.pow 2))).const_mul ((2 * π)⁻¹)).sub
      ((((hu.pow 2).const_mul (δ ^ 2)).const_mul π⁻¹).const_mul _)
  have hfun : kδ i j δ = fun y : R2 ↦
      (2 * π)⁻¹ * ((if i = j then (1 : ℝ) else 0) * (‖y‖ ^ 2 + δ ^ 2)⁻¹
        - 2 * y i * y j * ((‖y‖ ^ 2 + δ ^ 2)⁻¹) ^ 2)
      - (if i = j then (1 : ℝ) else 0) / 2 * (π⁻¹ * (δ ^ 2 * ((‖y‖ ^ 2 + δ ^ 2)⁻¹) ^ 2)) := by
    funext y
    simp only [kδ, d2G, ρδ, div_eq_mul_inv, inv_pow]
  rw [hfun, hK.fderiv]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  simp only [mul_inv_rev, neg_smul, smul_neg, ite_smul, one_smul, zero_smul, Pi.mul_apply,
      Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat, inv_pow, smul_add, sub_neg_eq_add,
      e, add_apply, smul_apply, sub_apply, neg_apply, coe_innerSL_apply,
      EuclideanSpace.inner_single_right, ringHom_apply, one_mul, smul_eq_mul, PiLp.proj_apply,
      PiLp.single_apply, mul_ite, mul_one, mul_zero, ite_mul, neg_mul, zero_mul]
  split_ifs <;> (try subst_vars) <;> (try contradiction) <;>
    (try simp [EuclideanSpace.inner_single_right]) <;> field_simp <;> ring

/-- The derivative of `kδ` in a coordinate direction is at most `3 / |z|^3`. -/
private theorem fderiv_kδ_bound_aux_est (δ : ℝ) (i j l : Fin 2) (z : R2) (hz : z ≠ 0) :
    |(-π⁻¹ * (if i = j then (1 : ℝ) else 0) * z l * ((‖z‖ ^ 2 + δ ^ 2)⁻¹) ^ 2
        - π⁻¹ * ((if i = l then (1 : ℝ) else 0) * z j + (if j = l then (1 : ℝ) else 0) * z i)
            * ((‖z‖ ^ 2 + δ ^ 2)⁻¹) ^ 2
        + 4 * π⁻¹ * z i * z j * z l * ((‖z‖ ^ 2 + δ ^ 2)⁻¹) ^ 3
        + 2 * π⁻¹ * (if i = j then (1 : ℝ) else 0) * δ ^ 2 * z l * ((‖z‖ ^ 2 + δ ^ 2)⁻¹) ^ 3)|
      ≤ 3 / ‖z‖ ^ 3 := by
  set n := ‖z‖
  set u := (‖z‖ ^ 2 + δ ^ 2)⁻¹ with hu
  set dij := (if i = j then (1 : ℝ) else 0) with hdij
  set dil := (if i = l then (1 : ℝ) else 0) with hdil
  set djl := (if j = l then (1 : ℝ) else 0) with hdjl
  have hs0 : 0 < ‖z‖ ^ 2 + δ ^ 2 := by positivity
  have hu0 : 0 < u := inv_pos.mpr hs0
  have hnu : n ^ 2 * u ≤ 1 := by
    rw [hu, ← div_eq_mul_inv, div_le_one hs0]; nlinarith [sq_nonneg δ]
  have hδu : δ ^ 2 * u ≤ 1 := by
    rw [hu, ← div_eq_mul_inv, div_le_one hs0]; nlinarith [sq_nonneg ‖z‖]
  have habs1 : |dij| ≤ 1 := by rw [hdij]; split_ifs <;> simp
  have habs2 : |dil| ≤ 1 := by rw [hdil]; split_ifs <;> simp
  have habs3 : |djl| ≤ 1 := by rw [hdjl]; split_ifs <;> simp
  have hzl : |z l| ≤ n := abs_apply_le_norm z l
  have hzi : |z i| ≤ n := abs_apply_le_norm z i
  have hzj : |z j| ≤ n := abs_apply_le_norm z j
  set A := 1 / n ^ 3 with hA
  have hx : 0 ≤ n ^ 2 * u := by positivity
  have h1 : n * u ^ 2 ≤ A := by
    rw [hA, le_div_iff₀ (by positivity)]
    calc n * u ^ 2 * n ^ 3 = (n ^ 2 * u) ^ 2 := by ring
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ hx hnu 2
      _ = 1 := by norm_num
  have h2 : n ^ 3 * u ^ 3 ≤ A := by
    rw [hA, le_div_iff₀ (by positivity)]
    calc n ^ 3 * u ^ 3 * n ^ 3 = (n ^ 2 * u) ^ 3 := by ring
      _ ≤ 1 ^ 3 := pow_le_pow_left₀ hx hnu 3
      _ = 1 := by norm_num
  have hπ0 : 0 < π⁻¹ := inv_pos.mpr Real.pi_pos
  have e1 : |-π⁻¹ * dij * z l * u ^ 2| ≤ π⁻¹ * A := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hπ0, abs_of_pos (pow_pos hu0 2)]
    calc π⁻¹ * |dij| * |z l| * u ^ 2 ≤ π⁻¹ * 1 * n * u ^ 2 := by gcongr
      _ = π⁻¹ * (n * u ^ 2) := by ring
      _ ≤ π⁻¹ * A := by gcongr
  have e2 : |π⁻¹ * (dil * z j + djl * z i) * u ^ 2| ≤ π⁻¹ * (2 * A) := by
    rw [abs_mul, abs_mul, abs_of_pos hπ0, abs_of_pos (pow_pos hu0 2)]
    have : |dil * z j + djl * z i| ≤ n + n := by
      calc |dil * z j + djl * z i| ≤ |dil * z j| + |djl * z i| := abs_add_le _ _
        _ = |dil| * |z j| + |djl| * |z i| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * n + 1 * n := by gcongr
        _ = n + n := by ring
    calc π⁻¹ * |dil * z j + djl * z i| * u ^ 2 ≤ π⁻¹ * (n + n) * u ^ 2 := by gcongr
      _ = π⁻¹ * (2 * (n * u ^ 2)) := by ring
      _ ≤ π⁻¹ * (2 * A) := by gcongr
  have e3 : |4 * π⁻¹ * z i * z j * z l * u ^ 3| ≤ π⁻¹ * (4 * A) := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hπ0, abs_of_pos (pow_pos hu0 3),
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    calc 4 * π⁻¹ * |z i| * |z j| * |z l| * u ^ 3 ≤ 4 * π⁻¹ * n * n * n * u ^ 3 := by gcongr
      _ = π⁻¹ * (4 * (n ^ 3 * u ^ 3)) := by ring
      _ ≤ π⁻¹ * (4 * A) := by gcongr
  have e4 : |2 * π⁻¹ * dij * δ ^ 2 * z l * u ^ 3| ≤ π⁻¹ * (2 * A) := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hπ0, abs_of_pos (pow_pos hu0 3),
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg δ)]
    calc 2 * π⁻¹ * |dij| * δ ^ 2 * |z l| * u ^ 3 ≤ 2 * π⁻¹ * 1 * δ ^ 2 * n * u ^ 3 := by gcongr
      _ = π⁻¹ * (2 * ((δ ^ 2 * u) * (n * u ^ 2))) := by ring
      _ ≤ π⁻¹ * (2 * (1 * A)) := by gcongr
      _ = π⁻¹ * (2 * A) := by ring
  have hπ3 : π⁻¹ * (9 * A) ≤ 3 * A := by
    rw [inv_mul_le_iff₀ Real.pi_pos]
    nlinarith [Real.pi_gt_three, hA ▸ (by positivity : (0 : ℝ) < 1 / n ^ 3)]
  have tri : ∀ a b c d : ℝ, |a - b + c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d ↦ by
    have h1 := abs_add_le (a - b + c) d
    have h2 := abs_add_le (a - b) c
    have h3 := abs_sub a b
    linarith
  calc _ ≤ |-π⁻¹ * dij * z l * u ^ 2| + |π⁻¹ * (dil * z j + djl * z i) * u ^ 2|
        + |4 * π⁻¹ * z i * z j * z l * u ^ 3| + |2 * π⁻¹ * dij * δ ^ 2 * z l * u ^ 3| := tri _ _ _ _
    _ ≤ π⁻¹ * A + π⁻¹ * (2 * A) + π⁻¹ * (4 * A) + π⁻¹ * (2 * A) := by gcongr
    _ = π⁻¹ * (9 * A) := by ring
    _ ≤ 3 * A := hπ3
    _ = 3 / ‖z‖ ^ 3 := by rw [hA]; ring

/-- The derivative of the cancelling kernel is at most `8 / |z|^3` in norm, uniformly in `δ > 0`. -/
private theorem fderiv_kδ_bound (δ : ℝ) (hδ : 0 < δ) (i j : Fin 2) (z : R2) (hz : z ≠ 0) :
    ‖fderiv ℝ (kδ i j δ) z‖ ≤ 8 / ‖z‖ ^ 3 := by
  have h0 := fderiv_kδ_bound_aux_est δ i j 0 z hz
  have h1 := fderiv_kδ_bound_aux_est δ i j 1 z hz
  rw [← fderiv_kδ_bound_aux_pd δ hδ.ne' i j 0 z] at h0
  rw [← fderiv_kδ_bound_aux_pd δ hδ.ne' i j 1 z] at h1
  calc ‖fderiv ℝ (kδ i j δ) z‖ ≤ |fderiv ℝ (kδ i j δ) z (e 0)| + |fderiv ℝ (kδ i j δ) z (e 1)| :=
        BoussinesqBlowup.norm_le_abs_apply_e_add _
    _ ≤ 3 / ‖z‖ ^ 3 + 3 / ‖z‖ ^ 3 := add_le_add h0 h1
    _ ≤ 8 / ‖z‖ ^ 3 := by grind

/-- If the segment from `a` to `b` stays at distance at least `r` from the origin, then
`|kδ a - kδ b| ≤ 8 / r^3 · |a - b|`. -/
private theorem kδ_lipschitz (δ : ℝ) (hδ : 0 < δ) (i j : Fin 2) (a b : R2) (r : ℝ) (hr : 0 < r)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, r ≤ ‖a + t • (b - a)‖) :
    |kδ i j δ a - kδ i j δ b| ≤ 8 / r ^ 3 * ‖a - b‖ := by
  obtain ⟨-, -, -, -, hk⟩ := kernels_smooth δ hδ.ne'
  have hdiff : Differentiable ℝ (kδ i j δ) := (hk i j).differentiable (by simp)
  have hbound : ∀ z ∈ segment ℝ a b, ‖fderiv ℝ (kδ i j δ) z‖ ≤ 8 / r ^ 3 := by
    intro z hz
    rw [segment_eq_image'] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    have hzr := hseg t ht
    have hz0 : a + t • (b - a) ≠ 0 := by
      intro h; rw [h, norm_zero] at hzr; linarith
    refine (fderiv_kδ_bound δ hδ i j _ hz0).trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hr.le hzr 3)
  have h := (convex_segment a b).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hdiff.differentiableAt) hbound (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
  rw [Real.norm_eq_abs, abs_sub_comm, norm_sub_rev] at h
  exact h

/-- The unit disc has area `π`. -/
private theorem radial_integral_aux_ball : (volume : Measure R2).real (ball 0 1) = π := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_two]
  simp [ENNReal.toReal_ofReal Real.pi_pos.le]

/-- Polar coordinates for radial functions in the plane: `z ↦ F |z|` is integrable on the plane or
on a disc exactly when `t ↦ t F t` is on the matching interval, and
`∫ F |z| dz = 2π ∫_0^∞ t F t dt`. -/
private theorem radial_integral (F : ℝ → ℝ) :
    (Integrable (fun z : R2 ↦ F ‖z‖) ↔ IntegrableOn (fun t : ℝ ↦ t * F t) (Ioi 0)) ∧
      (∀ r : ℝ, IntegrableOn (fun z : R2 ↦ F ‖z‖) (ball 0 r) ↔
        IntegrableOn (fun t : ℝ ↦ t * F t) (Ioo 0 r)) ∧
      ∫ z : R2, F ‖z‖ = 2 * π * ∫ t in Ioi 0, t * F t := by
  refine ⟨?_, fun r ↦ ?_, ?_⟩
  · have h := integrable_fun_norm_addHaar (volume : Measure R2) (f := F)
    rw [finrank_euclideanSpace_fin] at h
    simpa [smul_eq_mul] using h
  · have h := integrableOn_fun_norm_addHaar (volume : Measure R2) (f := F) (r := r)
    rw [finrank_euclideanSpace_fin] at h
    simpa [smul_eq_mul] using h
  · rw [integral_fun_norm_addHaar (volume : Measure R2) F, finrank_euclideanSpace_fin,
      radial_integral_aux_ball]
    simp [smul_eq_mul]
    ring

/-- The radial integral of the bump: `∫_0^∞ t π⁻¹ δ^2 / (t^2 + δ^2)^2 dt = (2π)⁻¹`. -/
private theorem integral_ρδ_aux_radial (δ : ℝ) (hδ : 0 < δ) :
    IntegrableOn (fun t : ℝ ↦ t * (π⁻¹ * (δ ^ 2 / (t ^ 2 + δ ^ 2) ^ 2))) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t * (π⁻¹ * (δ ^ 2 / (t ^ 2 + δ ^ 2) ^ 2)) = (2 * π)⁻¹ := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun t : ℝ ↦ -(π⁻¹ * δ ^ 2 / (2 * (t ^ 2 + δ ^ 2))))
      (t * (π⁻¹ * (δ ^ 2 / (t ^ 2 + δ ^ 2) ^ 2))) t := by
    intro t _
    have h1 : (2 * (t ^ 2 + δ ^ 2) : ℝ) ≠ 0 := by positivity
    have h := ((((hasDerivAt_pow 2 t).add_const (δ ^ 2)).const_mul 2).inv h1).const_mul
      (π⁻¹ * δ ^ 2) |>.neg
    refine h.congr_deriv ?_
    have h2 : (t ^ 2 + δ ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hcont : ContinuousWithinAt (fun t : ℝ ↦ -(π⁻¹ * δ ^ 2 / (2 * (t ^ 2 + δ ^ 2))))
      (Ici 0) 0 := by
    refine Continuous.continuousWithinAt ?_
    exact (Continuous.div continuous_const (by fun_prop) (fun t ↦ by positivity)).neg
  have hlim : Tendsto (fun t : ℝ ↦ -(π⁻¹ * δ ^ 2 / (2 * (t ^ 2 + δ ^ 2)))) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = -(π⁻¹ * δ ^ 2 * 0) by simp]
    refine Tendsto.neg ?_
    simp_rw [div_eq_mul_inv]
    refine Tendsto.const_mul _ ?_
    refine tendsto_inv_atTop_zero.comp ?_
    refine Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) ?_
    exact tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero)
  have hpos : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ t * (π⁻¹ * (δ ^ 2 / (t ^ 2 + δ ^ 2) ^ 2)) := fun t ht ↦ by
    have : 0 ≤ t := le_of_lt (mem_Ioi.mp ht)
    positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont hderiv hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hpos hlim]
  field_simp
  ring

/-- The bump `ρδ δ` is integrable with integral one. -/
private theorem integral_ρδ (δ : ℝ) (hδ : 0 < δ) :
    Integrable (ρδ δ) ∧ ∫ z : R2, ρδ δ z = 1 := by
  obtain ⟨hI, hval⟩ := integral_ρδ_aux_radial δ hδ
  obtain ⟨h1, -, h3⟩ := radial_integral (fun t : ℝ ↦ π⁻¹ * (δ ^ 2 / (t ^ 2 + δ ^ 2) ^ 2))
  have hfun : ρδ δ = fun z : R2 ↦ (fun t : ℝ ↦ π⁻¹ * (δ ^ 2 / (t ^ 2 + δ ^ 2) ^ 2)) ‖z‖ := by rfl
  rw [hfun]
  refine ⟨h1.mpr hI, ?_⟩
  rw [h3, hval]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Restricting a radial function to a disc is restricting its profile to `t < r`. -/
private theorem integral_rpow_ball_aux_indicator (r : ℝ) (F : ℝ → ℝ) (z : R2) :
    (ball (0 : R2) r).indicator (fun z : R2 ↦ F ‖z‖) z = (Iio r).indicator F ‖z‖ := by
  by_cases hz : z ∈ ball (0 : R2) r
  · have : ‖z‖ ∈ Iio r := by simpa [mem_ball_zero_iff] using hz
    rw [indicator_of_mem hz, indicator_of_mem this]
  · have : ‖z‖ ∉ Iio r := by simpa [mem_ball_zero_iff] using hz
    rw [indicator_of_notMem hz, indicator_of_notMem this]

/-- Polar coordinates on a disc: `∫_{|z| < r} F |z| dz = 2π ∫_0^r t F t dt`. -/
private theorem integral_rpow_ball_aux_set (r : ℝ) (F : ℝ → ℝ) :
    ∫ z in ball (0 : R2) r, F ‖z‖ = 2 * π * ∫ t in Ioo 0 r, t * F t := by
  rw [← integral_indicator measurableSet_ball]
  simp_rw [integral_rpow_ball_aux_indicator]
  rw [(radial_integral ((Iio r).indicator F)).2.2]
  congr 1
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
  congr 1
  funext t
  simp only [indicator, mem_Ioi, mem_Ioo, mem_Iio]
  split_ifs <;> simp_all

/-- `∫_{|z| < r} |z|^(β - 2) dz = 2π r^β / β` for `β > 0`, and the integrand is integrable there. -/
private theorem integral_rpow_ball (r : ℝ) (hr : 0 < r) (β : ℝ) (hβ : 0 < β) :
    IntegrableOn (fun z : R2 ↦ ‖z‖ ^ (β - 2)) (ball 0 r) ∧
      ∫ z in ball (0 : R2) r, ‖z‖ ^ (β - 2) = 2 * π * r ^ β / β := by
  have hcongr : ∀ t ∈ Ioo (0 : ℝ) r, t * t ^ (β - 2) = t ^ (β - 1) := by
    intro t ht
    rw [show β - 1 = (β - 2) + 1 by ring, Real.rpow_add_one ht.1.ne']
    ring
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (β - 1)) (Ioo 0 r) := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r) (r := β - 1)
      (by linarith)).1
    exact h.mono_set Ioo_subset_Ioc_self
  refine ⟨?_, ?_⟩
  · rw [(radial_integral (fun t : ℝ ↦ t ^ (β - 2))).2.1 r]
    exact hint.congr_fun (fun t ht ↦ (hcongr t ht).symm) measurableSet_Ioo
  · rw [integral_rpow_ball_aux_set r (fun t : ℝ ↦ t ^ (β - 2)),
      setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hr.le, integral_rpow (Or.inl (by linarith))]
    rw [show β - 1 + 1 = β by ring, Real.zero_rpow hβ.ne']
    ring

/-- Restricting a radial function to the outside of a disc is restricting its profile to
`t ≥ r`. -/
private theorem integral_rpow_compl_ball_aux_indicator (r : ℝ) (F : ℝ → ℝ) (z : R2) :
    (ball (0 : R2) r)ᶜ.indicator (fun z : R2 ↦ F ‖z‖) z = (Ici r).indicator F ‖z‖ := by
  by_cases hz : z ∈ (ball (0 : R2) r)ᶜ
  · have : ‖z‖ ∈ Ici r := by simpa [mem_ball_zero_iff] using hz
    rw [indicator_of_mem hz, indicator_of_mem this]
  · have : ‖z‖ ∉ Ici r := by simpa [mem_ball_zero_iff] using hz
    rw [indicator_of_notMem hz, indicator_of_notMem this]

/-- Polar coordinates outside a disc: `∫_{|z| ≥ r} F |z| dz = 2π ∫_r^∞ t F t dt`. -/
private theorem integral_rpow_compl_ball_aux_set (r : ℝ) (hr : 0 < r) (F : ℝ → ℝ) :
    ∫ z in (ball (0 : R2) r)ᶜ, F ‖z‖ = 2 * π * ∫ t in Ioi r, t * F t := by
  rw [← integral_indicator measurableSet_ball.compl]
  simp_rw [integral_rpow_compl_ball_aux_indicator]
  rw [(radial_integral ((Ici r).indicator F)).2.2]
  congr 1
  rw [show (∫ t in Ioi r, t * F t) = ∫ t in Ici r, t * F t from integral_Ici_eq_integral_Ioi.symm,
    ← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ioi]
  congr 1
  funext t
  by_cases ht : t ∈ Ici r
  · have ht0 : t ∈ Ioi 0 := mem_Ioi.mpr (hr.trans_le (mem_Ici.mp ht))
    rw [indicator_of_mem ht0, indicator_of_mem ht, indicator_of_mem ht]
  · rw [indicator_of_notMem ht]
    by_cases ht0 : t ∈ Ioi 0
    · rw [indicator_of_mem ht0, indicator_of_notMem ht, mul_zero]
    · rw [indicator_of_notMem ht0]

/-- A radial function with `t F t` integrable on `(r, ∞)` is integrable outside the disc of
radius `r`. -/
private theorem integral_rpow_compl_ball_aux_int (r : ℝ) (F : ℝ → ℝ)
    (hF : IntegrableOn (fun t ↦ t * F t) (Ioi r)) :
    IntegrableOn (fun z : R2 ↦ F ‖z‖) (ball (0 : R2) r)ᶜ := by
  rw [← integrable_indicator_iff measurableSet_ball.compl]
  have hfun : (ball (0 : R2) r)ᶜ.indicator (fun z : R2 ↦ F ‖z‖) = fun z ↦ (Ici r).indicator F ‖z‖ :=
    funext (integral_rpow_compl_ball_aux_indicator r F)
  rw [hfun, (radial_integral ((Ici r).indicator F)).1]
  have h2 : IntegrableOn (fun t ↦ t * F t) (Ici r) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (f := fun t ↦ t * F t) (b := r)).mpr hF
  rw [← integrable_indicator_iff measurableSet_Ici] at h2
  refine (h2.integrableOn (s := Ioi 0)).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [indicator, mem_Ici]
  split_ifs <;> simp

/-- `∫_{|z| ≥ r} |z|^(γ - 2) dz = 2π r^γ / (-γ)` for `γ < 0`, and the integrand is integrable
there. -/
private theorem integral_rpow_compl_ball (r : ℝ) (hr : 0 < r) (γ : ℝ) (hγ : γ < 0) :
    IntegrableOn (fun z : R2 ↦ ‖z‖ ^ (γ - 2)) (ball 0 r)ᶜ ∧
      ∫ z in (ball (0 : R2) r)ᶜ, ‖z‖ ^ (γ - 2) = 2 * π * r ^ γ / (-γ) := by
  have hcongr : ∀ t ∈ Ioi r, t * t ^ (γ - 2) = t ^ (γ - 1) := by
    intro t ht
    have ht0 : 0 < t := hr.trans (mem_Ioi.mp ht)
    rw [show γ - 1 = (γ - 2) + 1 by ring, Real.rpow_add_one ht0.ne']
    ring
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (γ - 1)) (Ioi r) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hr
  refine ⟨?_, ?_⟩
  · exact integral_rpow_compl_ball_aux_int r _
      (hint.congr_fun (fun t ht ↦ (hcongr t ht).symm) measurableSet_Ioi)
  · rw [integral_rpow_compl_ball_aux_set r hr (fun t : ℝ ↦ t ^ (γ - 2)),
      setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_Ioi_rpow_of_lt (by linarith) hr]
    rw [show γ - 1 + 1 = γ by ring]
    have hγ0 : γ ≠ 0 := hγ.ne
    field_simp

/-- The preimage of the disc of radius `r` about the origin under `y ↦ c - y` is the disc about
`c`. -/
private theorem setIntegral_sub_left_aux (c : R2) (r : ℝ) :
    (fun y : R2 ↦ c - y) ⁻¹' (ball (0 : R2) r) = ball c r := by
  ext y
  simp [mem_ball, dist_eq_norm, norm_sub_rev]

/-- The change of variables `y ↦ c - y` turns integrals and integrability over the disc about `c`
and its complement into those over the disc about the origin and its complement. -/
private theorem setIntegral_sub_left (f : R2 → ℝ) (c : R2) (r : ℝ) :
    (∫ y in ball c r, f (c - y) = ∫ z in ball (0 : R2) r, f z) ∧
      (∫ y in (ball c r)ᶜ, f (c - y) = ∫ z in (ball (0 : R2) r)ᶜ, f z) ∧
      (IntegrableOn (fun y ↦ f (c - y)) (ball c r) ↔ IntegrableOn f (ball (0 : R2) r)) ∧
      (IntegrableOn (fun y ↦ f (c - y)) (ball c r)ᶜ ↔ IntegrableOn f (ball (0 : R2) r)ᶜ) := by
  have hT : MeasurePreserving (fun y : R2 ↦ c - y) volume volume :=
    Measure.measurePreserving_sub_left volume c
  have hTe : MeasurableEmbedding (fun y : R2 ↦ c - y) :=
    (MeasurableEquiv.subLeft c).measurableEmbedding
  have hpre := setIntegral_sub_left_aux c r
  have hprec : (fun y : R2 ↦ c - y) ⁻¹' (ball (0 : R2) r)ᶜ = (ball c r)ᶜ := by grind
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hT.setIntegral_preimage_emb hTe f (ball 0 r), hpre]
  · rw [← hT.setIntegral_preimage_emb hTe f (ball 0 r)ᶜ, hprec]
  · have h3 := hT.integrableOn_comp_preimage hTe (f := f) (s := ball (0 : R2) r)
    rw [hpre] at h3
    exact h3
  · have h3 := hT.integrableOn_comp_preimage hTe (f := f) (s := (ball (0 : R2) r)ᶜ)
    rw [hprec] at h3
    exact h3

/-- A kernel that changes sign under a linear isometry has integral zero over every disc about the
origin. -/
private theorem setIntegral_kδ_ball_aux_sym (δ : ℝ) (i j : Fin 2) (r : ℝ) (L : R2 ≃ₗᵢ[ℝ] R2)
    (hL : ∀ z, kδ i j δ (L z) = -kδ i j δ z) : ∫ z in ball (0 : R2) r, kδ i j δ z = 0 := by
  have hmp : MeasurePreserving L volume volume := L.measurePreserving
  have hme : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  have hpre : L ⁻¹' (ball (0 : R2) r) = ball 0 r := by norm_num
  have h1 : ∫ z in ball (0 : R2) r, kδ i j δ z = ∫ z in ball (0 : R2) r, kδ i j δ (L z) := by
    rw [← hmp.setIntegral_preimage_emb hme (kδ i j δ) (ball 0 r), hpre]
  have h2 : ∫ z in ball (0 : R2) r, kδ i j δ (L z) = -∫ z in ball (0 : R2) r, kδ i j δ z := by
    simp_rw [hL]
    rw [integral_neg]
  linarith

/-- Swapping the two coordinates changes the sign of `kδ i i δ`. -/
private theorem setIntegral_kδ_ball_aux_swap (δ : ℝ) (i : Fin 2) (z : R2) :
    kδ i i δ (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1) z) =
      -kδ i i δ z := by
  set L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1) with hLdef
  have hn : ‖L z‖ = ‖z‖ := L.norm_map z
  have h0 : L z 0 = z 1 := by rfl
  have h1 : L z 1 = z 0 := by rfl
  have hz : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := normSq_coord z
  have hπ : π ≠ 0 := Real.pi_ne_zero
  by_cases hs : ‖z‖ ^ 2 + δ ^ 2 = 0
  · have hz0 : ‖z‖ = 0 := by nlinarith [sq_nonneg ‖z‖, sq_nonneg δ]
    have hδ0 : δ = 0 := by nlinarith [sq_nonneg ‖z‖, sq_nonneg δ]
    have : z = 0 := norm_eq_zero.mp hz0
    subst this; subst hδ0
    simp [kδ, d2G, ρδ]
  fin_cases i <;>
  · simp only [kδ, d2G, ρδ, Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one, hn, h0, h1]
    rw [hz] at hs ⊢
    field_simp
    ring

/-- The reflection that fixes `e 1` changes the sign of the off-diagonal kernels `kδ 0 1 δ` and
`kδ 1 0 δ`. -/
private theorem setIntegral_kδ_ball_aux_refl (δ : ℝ) (z : R2) :
    kδ 0 1 δ ((ℝ ∙ (e 1 : R2)).reflection z) = -kδ 0 1 δ z ∧
      kδ 1 0 δ ((ℝ ∙ (e 1 : R2)).reflection z) = -kδ 1 0 δ z := by
  set L := (ℝ ∙ (e 1 : R2)).reflection with hLdef
  have hn : ‖L z‖ = ‖z‖ := L.norm_map z
  have h0 : L z 0 = -z 0 := by
    simp [hLdef, Submodule.reflection_singleton_apply, e, EuclideanSpace.inner_single_left]
  have h1 : L z 1 = z 1 := by
    simp [hLdef, Submodule.reflection_singleton_apply, e, EuclideanSpace.inner_single_left]; ring
  constructor <;>
  · simp only [kδ, d2G, ρδ, Fin.isValue, hn, h0, h1, show ((0 : Fin 2) = 1) = False by decide,
      show ((1 : Fin 2) = 0) = False by decide, ite_false]
    ring

/-- The cancellation of the kernel: `∫_{B(c, r)} kδ i j δ (c - y) dy = 0` for every disc. -/
private theorem setIntegral_kδ_ball (δ : ℝ) (i j : Fin 2) (c : R2) (r : ℝ) :
    ∫ y in ball c r, kδ i j δ (c - y) = 0 := by
  rw [(setIntegral_sub_left (kδ i j δ) c r).1]
  by_cases hij : i = j
  · subst hij
    exact setIntegral_kδ_ball_aux_sym δ i i r _ (setIntegral_kδ_ball_aux_swap δ i)
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact setIntegral_kδ_ball_aux_sym δ 0 1 r _ (fun z ↦ (setIntegral_kδ_ball_aux_refl δ z).1)
    · exact setIntegral_kδ_ball_aux_sym δ 1 0 r _ (fun z ↦ (setIntegral_kδ_ball_aux_refl δ z).2)
    · exact absurd rfl hij

/-- For `δ > 0`, `kδ (c - y)` times a bounded continuous function is integrable on every set of
finite measure. -/
private theorem kδ_integrable_aux_bdd (δ : ℝ) (hδ : 0 < δ) (i j : Fin 2) (c : R2) (S : Set R2)
    (hS : volume S ≠ ⊤) (φ : R2 → ℝ) (hφ : Continuous φ) (M : ℝ) (hM : ∀ y, |φ y| ≤ M) :
    IntegrableOn (fun y ↦ kδ i j δ (c - y) * φ y) S := by
  obtain ⟨-, -, hk⟩ := kernels_bounded δ hδ
  obtain ⟨hkc, hkb⟩ := hk i j
  have hcont : Continuous (fun y ↦ kδ i j δ (c - y) * φ y) :=
    (hkc.comp (continuous_const.sub continuous_id)).mul hφ
  have hfin : IsFiniteMeasure ((volume : Measure R2).restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hS.lt_top⟩
  refine Integrable.mono' (integrable_const (1 / δ ^ 2 * M)) hcont.aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hkb _) (hM y) (abs_nonneg _) (by positivity)

/-- Integrability of the cancelling kernel for `δ > 0`: on sets of finite measure, against
continuous compactly supported `g`, and against `g - a` on sets of finite measure. -/
private theorem kδ_integrable (δ : ℝ) (hδ : 0 < δ) (i j : Fin 2) (c : R2) :
    (∀ S : Set R2, volume S ≠ ⊤ → IntegrableOn (fun y ↦ kδ i j δ (c - y)) S) ∧
      (∀ g : R2 → ℝ, Continuous g → HasCompactSupport g →
        Integrable (fun y ↦ kδ i j δ (c - y) * g y)) ∧
      (∀ g : R2 → ℝ, Continuous g → HasCompactSupport g → ∀ (a : ℝ) (S : Set R2),
        volume S ≠ ⊤ → IntegrableOn (fun y ↦ kδ i j δ (c - y) * (g y - a)) S) := by
  obtain ⟨-, -, hk⟩ := kernels_bounded δ hδ
  obtain ⟨hkc, -⟩ := hk i j
  refine ⟨fun S hS ↦ ?_, fun g hg hgc ↦ ?_, fun g hg hgc a S hS ↦ ?_⟩
  · have h := kδ_integrable_aux_bdd δ hδ i j c S hS (fun _ ↦ (1 : ℝ)) continuous_const 1
      (fun _ ↦ by simp)
    simpa using h
  · exact ((hkc.comp (continuous_const.sub continuous_id)).mul hg).integrable_of_hasCompactSupport
      hgc.mul_left
  · obtain ⟨C, hC⟩ := hgc.exists_bound_of_continuous hg
    refine kδ_integrable_aux_bdd δ hδ i j c S hS (fun y ↦ g y - a) (hg.sub continuous_const)
      (C + |a|) (fun y ↦ ?_)
    calc |g y - a| ≤ |g y| + |a| := abs_sub _ _
      _ ≤ C + |a| := by have := hC y; rw [Real.norm_eq_abs] at this; linarith

/-- The partial in `y` of `g (x - y)` is `-∂ᵢg (x - y)`. -/
private theorem integral_mul_pd_sub_aux (g : R2 → ℝ) (hg : ContDiff ℝ 1 g) (i : Fin 2) (x y : R2) :
    pd i (fun y ↦ g (x - y)) y = -pd i g (x - y) := by
  have hG : DifferentiableAt ℝ g (x - y) := (hg.differentiable one_ne_zero) (x - y)
  have h1 : HasFDerivAt (fun y : R2 ↦ x - y) (-(ContinuousLinearMap.id ℝ R2)) y :=
    (hasFDerivAt_id y).const_sub x
  have h2 : HasFDerivAt (fun y : R2 ↦ g (x - y))
      ((fderiv ℝ g (x - y)).comp (-(ContinuousLinearMap.id ℝ R2))) y :=
    hG.hasFDerivAt.comp y h1
  unfold pd
  rw [h2.fderiv]
  simp

/-- Integration by parts in a convolution: `∫ k y ∂ᵢg (x - y) dy = ∫ ∂ᵢk y g (x - y) dy` for `C^1`
functions `k` and `g` with `g` compactly supported. -/
private theorem integral_mul_pd_sub (k g : R2 → ℝ) (hk : ContDiff ℝ 1 k) (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (i : Fin 2) (x : R2) :
    ∫ y, k y * pd i g (x - y) = ∫ y, pd i k y * g (x - y) := by
  have hGd : ContDiff ℝ 1 (fun y : R2 ↦ g (x - y)) := hg.comp (contDiff_const.sub contDiff_id)
  have hGc : HasCompactSupport (fun y : R2 ↦ g (x - y)) := by
    simpa [Function.comp_def] using hgc.comp_homeomorph (Homeomorph.subLeft x)
  have hkc : Continuous k := hk.continuous
  have hGcont : Continuous (fun y : R2 ↦ g (x - y)) := hGd.continuous
  have hdk : Continuous (fun y ↦ fderiv ℝ k y (e i)) :=
    (hk.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdG : Continuous (fun y ↦ fderiv ℝ (fun y ↦ g (x - y)) y (e i)) :=
    (hGd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdGc : HasCompactSupport (fun y ↦ fderiv ℝ (fun y ↦ g (x - y)) y (e i)) :=
    hGc.fderiv_apply (𝕜 := ℝ) (e i)
  have h1 : (∫ y, k y * pd i g (x - y)) = -∫ y, k y * pd i (fun y ↦ g (x - y)) y := by
    rw [← integral_neg]; congr 1; funext y
    rw [integral_mul_pd_sub_aux g hg i x y]; ring
  rw [h1]
  change -∫ y, k y * fderiv ℝ (fun y ↦ g (x - y)) y (e i) = ∫ y, fderiv ℝ k y (e i) * g (x - y)
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable, neg_neg]
  · exact (hdk.mul hGcont).integrable_of_hasCompactSupport hGc.mul_left
  · exact (hkc.mul hdG).integrable_of_hasCompactSupport hdGc.mul_left
  · exact (hkc.mul hGcont).integrable_of_hasCompactSupport hGc.mul_left
  · exact fun y _ ↦ (hk.differentiable one_ne_zero) y
  · exact fun y _ ↦ (hGd.differentiable one_ne_zero) y

/-- Two integrations by parts: `Tδ i j δ h x = ∫ Greg δ y ∂ᵢ∂ⱼh (x - y) dy` for smooth compactly
supported `h`. -/
private theorem Tδ_eq_integral_Greg (δ : ℝ) (hδ : δ ≠ 0) (h : R2 → ℝ) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) (i j : Fin 2) (x : R2) :
    Tδ i j δ h x = ∫ y, Greg δ y * pd i (pd j h) (x - y) := by
  obtain ⟨hG, hdG, -, -, -⟩ := kernels_smooth δ hδ
  have h1 : ContDiff ℝ 1 h := hh.of_le (mod_cast le_top)
  have hp : ContDiff ℝ ∞ (pd j h) := contDiff_top_partialDeriv (i := j) hh
  have hpc : HasCompactSupport (pd j h) := HasCompactSupport.partialDeriv hhc j
  unfold Tδ
  calc ∫ y, d2G i j δ y * h (x - y) = ∫ y, pd j (dG i δ) y * h (x - y) := by
        rw [(pd_kernels δ hδ i j).2]
    _ = ∫ y, dG i δ y * pd j h (x - y) :=
        (integral_mul_pd_sub (dG i δ) h ((hdG i).of_le (mod_cast le_top)) h1 hhc j x).symm
    _ = ∫ y, pd i (Greg δ) y * pd j h (x - y) := by rw [(pd_kernels δ hδ i j).1]
    _ = ∫ y, Greg δ y * pd i (pd j h) (x - y) :=
        (integral_mul_pd_sub (Greg δ) (pd j h) (hG.of_le (mod_cast le_top))
          (hp.of_le (mod_cast le_top)) hpc i x).symm

/-- Convolutions with the smoothed kernel tend to the Newtonian potential as `δ → 0⁺`. -/
private theorem tendsto_integral_Greg (g : R2 → ℝ) (hg : Continuous g)
    (hgc : HasCompactSupport g) (x : R2) :
    Tendsto (fun δ : ℝ ↦ ∫ y, Greg δ y * g (x - y)) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ y, Gfun y * g (x - y))) := by
  have h1 : ∀ δ : ℝ, (∫ y, Greg δ y * g (x - y)) = ∫ y, Greg δ (x - y) * g y := by
    intro δ
    rw [← integral_sub_left_eq_self (fun y ↦ Greg δ y * g (x - y)) volume x]
    simp only [sub_sub_cancel]
  have h2 : (∫ y, Gfun y * g (x - y)) = ∫ y, Gfun (x - y) * g y := by
    rw [← integral_sub_left_eq_self (fun y ↦ Gfun y * g (x - y)) volume x]
    congr 1; funext y
    simp only [sub_sub_cancel]
  simp_rw [h1, h2]
  exact Greg_integral_tendsto g hg hgc x

/-- As `δ → 0⁺`, the convolutions with `dG j δ` and `d2G i j δ` tend to `∫ G y ∂ⱼh (x - y) dy` and
`∫ G y ∂ᵢ∂ⱼh (x - y) dy`. -/
private theorem tendsto_kernels (h : R2 → ℝ) (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h)
    (i j : Fin 2) (x : R2) :
    Tendsto (fun δ : ℝ ↦ ∫ y, dG j δ y * h (x - y)) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ y, Gfun y * pd j h (x - y))) ∧
      Tendsto (fun δ : ℝ ↦ Tδ i j δ h x) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ y, Gfun y * pd i (pd j h) (x - y))) := by
  have hp : ContDiff ℝ ∞ (pd j h) := contDiff_top_partialDeriv (i := j) hh
  have hpc : HasCompactSupport (pd j h) := HasCompactSupport.partialDeriv hhc j
  have hpp : ContDiff ℝ ∞ (pd i (pd j h)) := contDiff_top_partialDeriv (i := i) hp
  have hppc : HasCompactSupport (pd i (pd j h)) := HasCompactSupport.partialDeriv hpc i
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  constructor
  · have heq : (fun δ : ℝ ↦ ∫ y, Greg δ y * pd j h (x - y)) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun δ ↦ ∫ y, dG j δ y * h (x - y)) := by
      filter_upwards [hpos] with δ hδ
      obtain ⟨hG, -, -, -, -⟩ := kernels_smooth δ hδ.ne'
      rw [← (pd_kernels δ hδ.ne' j j).1]
      exact integral_mul_pd_sub (Greg δ) h (hG.of_le (mod_cast le_top))
        (hh.of_le (mod_cast le_top)) hhc j x
    exact (tendsto_integral_Greg (pd j h) hp.continuous hpc x).congr' heq
  · have heq : (fun δ : ℝ ↦ ∫ y, Greg δ y * pd i (pd j h) (x - y)) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun δ ↦ Tδ i j δ h x) := by
      filter_upwards [hpos] with δ hδ
      exact (Tδ_eq_integral_Greg δ hδ.ne' h hh hhc i j x).symm
    exact (tendsto_integral_Greg (pd i (pd j h)) hpp.continuous hppc x).congr' heq

/-- A bound uniform in `δ` for the first order kernel: for `h` supported in `B_R` and bounded by
`H0`, `|∫ dG j δ y h (x - y) dy| ≤ 3 R H0` on `B_{2R}`. -/
private theorem unif_first_order_bound (R : ℝ) (hR : 0 < R) (δ : ℝ) (h : R2 → ℝ)
    (hhR : tsupport h ⊆ ball (0 : R2) R)
    (H0 : ℝ) (hH0 : ∀ y, |h y| ≤ H0) (j : Fin 2) (x : R2) (hx : x ∈ ball (0 : R2) (2 * R)) :
    |∫ y, dG j δ y * h (x - y)| ≤ 3 * R * H0 := by
  have hsupp : ∀ y, y ∉ ball (0 : R2) (3 * R) → dG j δ y * h (x - y) = 0 := by
    intro y hy
    have hzero : h (x - y) = 0 := by
      by_contra hne
      have hmem : x - y ∈ ball (0 : R2) R := hhR (subset_tsupport _ (Function.mem_support.2 hne))
      rw [mem_ball_zero_iff] at hmem
      have hx' := mem_ball_zero_iff.1 hx
      apply hy
      rw [mem_ball_zero_iff]
      calc ‖y‖ = ‖x - (x - y)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
        _ < 3 * R := by linarith
    rw [hzero, mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp, ← Real.norm_eq_abs]
  obtain ⟨hint, hval⟩ := integral_rpow_ball (3 * R) (by positivity) 1 one_pos
  have hexp : ∀ z : R2, ‖z‖ ^ ((1 : ℝ) - 2) = ‖z‖⁻¹ := fun z ↦ by cas
  simp_rw [hexp] at hint hval
  calc ‖∫ y in ball (0 : R2) (3 * R), dG j δ y * h (x - y)‖
      ≤ ∫ y in ball (0 : R2) (3 * R), ‖y‖⁻¹ * ((2 * π)⁻¹ * H0) := by
        refine norm_integral_le_of_norm_le (hint.mul_const _) (Eventually.of_forall fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        calc |dG j δ y| * |h (x - y)| ≤ ((2 * π)⁻¹ * ‖y‖⁻¹) * H0 :=
              mul_le_mul (kernel_bounds δ j j y).1 (hH0 _) (abs_nonneg _) (by positivity)
          _ = ‖y‖⁻¹ * ((2 * π)⁻¹ * H0) := by ring
    _ = 3 * R * H0 := by
        rw [integral_mul_const, hval, Real.rpow_one]
        field_simp

/-- `|∫ G y ∂ⱼh (x - y) dy| ≤ 3 R H0` on `B_{2R}` for smooth `h` supported in `B_R` and bounded by
`H0`. -/
theorem first_order_bound (R : ℝ) (hR : 0 < R) (h : R2 → ℝ) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) (hhR : tsupport h ⊆ ball (0 : R2) R)
    (H0 : ℝ) (hH0 : ∀ y, |h y| ≤ H0) (j : Fin 2) (x : R2) (hx : x ∈ ball (0 : R2) (2 * R)) :
    |∫ y, Gfun y * pd j h (x - y)| ≤ 3 * R * H0 := by
  have ht := ((tendsto_kernels h hh hhc j j x).1).abs
  refine le_of_tendsto ht (eventually_nhdsWithin_of_forall fun δ _ ↦ ?_)
  exact unif_first_order_bound R hR δ h hhR H0 hH0 j x hx

/-- `Tδ` splits into the cancelling part `Sδ` and half the bump average on the diagonal, and `Sδ`
is the convolution with the shift on the kernel. -/
private theorem Tδ_eq_Sδ_add (δ : ℝ) (hδ : 0 < δ) (h : R2 → ℝ) (hh : Continuous h)
    (hhc : HasCompactSupport h) (i j : Fin 2) (x : R2) :
    Tδ i j δ h x = Sδ i j δ h x + (if i = j then (1 : ℝ) else 0) / 2 * ∫ y, ρδ δ y * h (x - y) ∧
      Sδ i j δ h x = ∫ y, kδ i j δ (x - y) * h y := by
  obtain ⟨hρc, -, hk⟩ := kernels_bounded δ hδ
  have hkc : Continuous (kδ i j δ) := (hk i j).1
  have hIk := (kernel_integrable (kδ i j δ) hkc.locallyIntegrable h hh hhc x).1
  have hIρ := (kernel_integrable (ρδ δ) hρc.locallyIntegrable h hh hhc x).1
  constructor
  · unfold Tδ Sδ
    have hpt : ∀ y, d2G i j δ y * h (x - y) = kδ i j δ y * h (x - y)
        + (if i = j then (1 : ℝ) else 0) / 2 * (ρδ δ y * h (x - y)) := fun y ↦ by cas
    simp_rw [hpt]
    rw [integral_add hIk (hIρ.const_mul _), integral_const_mul]
  · unfold Sδ
    have e := integral_sub_left_eq_self (fun y ↦ kδ i j δ y * h (x - y)) (volume : Measure R2) x
    simp only [sub_sub_cancel] at e
    exact e.symm

/-- The near part: for `g` `α`-Hölder with constant `Hα` and `B(c, r) ⊆ B(c', r')`,
`|∫_{B(c, r)} kδ (c' - y) (g y - g c') dy| ≤ 7 / α · Hα r'^α`. -/
private theorem holder_ball_bound (δ : ℝ) (α : ℝ) (hα : 0 < α) (i j : Fin 2)
    (g : R2 → ℝ) (Hα : ℝ) (hHα0 : 0 ≤ Hα)
    (hHα : ∀ y y', |g y - g y'| ≤ Hα * ‖y - y'‖ ^ α)
    (c c' : R2) (r r' : ℝ) (hr' : 0 < r') (hsub : ball c r ⊆ ball c' r') :
    |∫ y in ball c r, kδ i j δ (c' - y) * (g y - g c')| ≤ 7 / α * Hα * r' ^ α := by
  have hpt : ∀ y, |kδ i j δ (c' - y) * (g y - g c')| ≤ Hα * ‖c' - y‖ ^ (α - 2) := by
    intro y
    by_cases hy : y = c'
    · subst hy
      simp only [sub_self, mul_zero, abs_zero]; positivity
    · have ht : 0 < ‖c' - y‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hy))
      have hk := (kernel_bounds δ i j (c' - y)).2.2 (sub_ne_zero.2 (Ne.symm hy))
      have hgy := hHα y c'
      rw [norm_sub_rev] at hgy
      rw [abs_mul]
      calc |kδ i j δ (c' - y)| * |g y - g c'| ≤ (1 / ‖c' - y‖ ^ 2) * (Hα * ‖c' - y‖ ^ α) :=
            mul_le_mul hk hgy (abs_nonneg _) (by positivity)
        _ = Hα * ‖c' - y‖ ^ (α - 2) := by
            rw [Real.rpow_sub ht, Real.rpow_two]; field_simp
  obtain ⟨hI0, hval⟩ := integral_rpow_ball r' hr' α hα
  have hIbig : IntegrableOn (fun y ↦ Hα * ‖c' - y‖ ^ (α - 2)) (ball c' r') :=
    (((setIntegral_sub_left (fun z : R2 ↦ ‖z‖ ^ (α - 2)) c' r').2.2.1).2 hI0).const_mul Hα
  have hIsmall : IntegrableOn (fun y ↦ Hα * ‖c' - y‖ ^ (α - 2)) (ball c r) := hIbig.mono_set hsub
  rw [← Real.norm_eq_abs]
  calc ‖∫ y in ball c r, kδ i j δ (c' - y) * (g y - g c')‖
      ≤ ∫ y in ball c r, Hα * ‖c' - y‖ ^ (α - 2) :=
        norm_integral_le_of_norm_le hIsmall
          (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hpt y)
    _ ≤ ∫ y in ball c' r', Hα * ‖c' - y‖ ^ (α - 2) :=
        setIntegral_mono_set hIbig
          (Eventually.of_forall fun y ↦ (by positivity : (0 : ℝ) ≤ Hα * ‖c' - y‖ ^ (α - 2)))
          (Eventually.of_forall fun y hy ↦ hsub hy)
    _ = Hα * (2 * π * r' ^ α / α) := by
        rw [integral_const_mul, (setIntegral_sub_left (fun z : R2 ↦ ‖z‖ ^ (α - 2)) c' r').1, hval]
    _ ≤ 7 / α * Hα * r' ^ α := by
        have hπ : 2 * π ≤ 7 := by linarith [Real.pi_lt_d2]
        rw [show 7 / α * Hα * r' ^ α = Hα * (7 * r' ^ α / α) by ring]
        gcongr

/-- Averaging with the bump `ρδ` keeps a sup bound `H0` and a Hölder bound `Hα`. -/
private theorem ρδ_conv_bounds (δ : ℝ) (hδ : 0 < δ) (α : ℝ) (g : R2 → ℝ) (hg : Continuous g)
    (hgc : HasCompactSupport g) (H0 Hα : ℝ) (hH0 : ∀ y, |g y| ≤ H0)
    (hHα : ∀ y y', |g y - g y'| ≤ Hα * ‖y - y'‖ ^ α) (x x' : R2) :
    |∫ y, ρδ δ y * g (x - y)| ≤ H0 ∧
      |(∫ y, ρδ δ y * g (x - y)) - ∫ y, ρδ δ y * g (x' - y)| ≤ Hα * ‖x - x'‖ ^ α := by
  obtain ⟨hρi, hρ1⟩ := integral_ρδ δ hδ
  have hρ0 : ∀ y, 0 ≤ ρδ δ y := fun y ↦ (kernel_bounds δ 0 0 y).2.1
  have hI1 := (kernel_integrable (ρδ δ) hρi.locallyIntegrable g hg hgc x).1
  have hI2 := (kernel_integrable (ρδ δ) hρi.locallyIntegrable g hg hgc x').1
  constructor
  · rw [← Real.norm_eq_abs]
    calc ‖∫ y, ρδ δ y * g (x - y)‖ ≤ ∫ y, ρδ δ y * H0 := by
          refine norm_integral_le_of_norm_le (hρi.mul_const H0) (Eventually.of_forall fun y ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ0 y)]
          exact mul_le_mul_of_nonneg_left (hH0 _) (hρ0 y)
      _ = H0 := by rw [integral_mul_const, hρ1, one_mul]
  · rw [← integral_sub hI1 hI2, ← Real.norm_eq_abs]
    calc ‖∫ y, (ρδ δ y * g (x - y) - ρδ δ y * g (x' - y))‖
        ≤ ∫ y, ρδ δ y * (Hα * ‖x - x'‖ ^ α) := by
          refine norm_integral_le_of_norm_le (hρi.mul_const _) (Eventually.of_forall fun y ↦ ?_)
          rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ0 y)]
          refine mul_le_mul_of_nonneg_left ?_ (hρ0 y)
          have key := hHα (x - y) (x' - y)
          rwa [sub_sub_sub_cancel_right] at key
      _ = Hα * ‖x - x'‖ ^ α := by rw [integral_mul_const, hρ1, one_mul]

/-- A sup bound uniform in `δ`: `|Tδ i j δ h x| ≤ (21 / α · R^α + 1)(H0 + Hα)` on `B_{2R}` for `h`
supported in `B_R`, bounded by `H0` and `α`-Hölder with constant `Hα`. -/
private theorem unif_sup_bound (R : ℝ) (hR : 0 < R) (α : ℝ) (hα : 0 < α) (hα1 : α < 1) (δ : ℝ)
    (hδ : 0 < δ) (i j : Fin 2) (h : R2 → ℝ) (hh : Continuous h) (hhc : HasCompactSupport h)
    (hhR : tsupport h ⊆ ball (0 : R2) R) (H0 Hα : ℝ) (hH00 : 0 ≤ H0) (hHα0 : 0 ≤ Hα)
    (hH0 : ∀ y, |h y| ≤ H0) (hHα : ∀ y y', |h y - h y'| ≤ Hα * ‖y - y'‖ ^ α)
    (x : R2) (hx : x ∈ ball (0 : R2) (2 * R)) :
    |Tδ i j δ h x| ≤ (21 / α * R ^ α + 1) * (H0 + Hα) := by
  obtain ⟨hT, hS⟩ := Tδ_eq_Sδ_add δ hδ h hh hhc i j x
  obtain ⟨hkS, -, hkga⟩ := kδ_integrable δ hδ i j x
  have hBfin : volume (ball x (3 * R)) ≠ ⊤ := measure_ball_lt_top.ne
  have hsupp : ∀ y, y ∉ ball x (3 * R) → kδ i j δ (x - y) * h y = 0 := by
    intro y hy
    have hzero : h y = 0 := by
      by_contra hne
      have hmem : y ∈ ball (0 : R2) R := hhR (subset_tsupport _ (Function.mem_support.2 hne))
      rw [mem_ball_zero_iff] at hmem
      have hx' := mem_ball_zero_iff.1 hx
      apply hy
      rw [mem_ball, dist_eq_norm]
      calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le _ _
        _ < 3 * R := by linarith
    rw [hzero, mul_zero]
  have hS' : Sδ i j δ h x = ∫ y in ball x (3 * R), kδ i j δ (x - y) * (h y - h x) := by
    rw [hS, ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
    have hsplit : ∀ y, kδ i j δ (x - y) * h y
        = kδ i j δ (x - y) * (h y - h x) + kδ i j δ (x - y) * h x := fun y ↦ by ring
    simp_rw [hsplit]
    rw [integral_add (hkga h hh hhc (h x) _ hBfin) ((hkS _ hBfin).mul_const _),
      integral_mul_const, setIntegral_kδ_ball δ i j x (3 * R), zero_mul, add_zero]
  have hSb : |Sδ i j δ h x| ≤ 21 / α * R ^ α * Hα := by
    rw [hS']
    have hb := holder_ball_bound δ α hα i j h Hα hHα0 hHα x x (3 * R) (3 * R)
      (by positivity) subset_rfl
    have h3 : (3 * R) ^ α ≤ 3 * R ^ α := by
      rw [Real.mul_rpow (by norm_num) hR.le]
      have h31 : (3 : ℝ) ^ α ≤ 3 := by
        calc (3 : ℝ) ^ α ≤ 3 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1.le
          _ = 3 := Real.rpow_one 3
      exact mul_le_mul_of_nonneg_right h31 (by positivity)
    calc |∫ y in ball x (3 * R), kδ i j δ (x - y) * (h y - h x)| ≤ 7 / α * Hα * (3 * R) ^ α := hb
      _ ≤ 7 / α * Hα * (3 * R ^ α) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 21 / α * R ^ α * Hα := by ring
  have hρb := (ρδ_conv_bounds δ hδ α h hh hhc H0 Hα hH0 hHα x x).1
  have hc : |(if i = j then (1 : ℝ) else 0) / 2| ≤ 1 := by split_ifs <;> norm_num
  rw [hT]
  calc |Sδ i j δ h x + (if i = j then (1 : ℝ) else 0) / 2 * ∫ y, ρδ δ y * h (x - y)|
      ≤ |Sδ i j δ h x| + |(if i = j then (1 : ℝ) else 0) / 2| * |∫ y, ρδ δ y * h (x - y)| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ 21 / α * R ^ α * Hα + 1 * H0 :=
        add_le_add hSb (mul_le_mul hc hρb (abs_nonneg _) zero_le_one)
    _ ≤ (21 / α * R ^ α + 1) * (H0 + Hα) := by
        have h21 : 0 ≤ 21 / α * R ^ α := by positivity
        nlinarith

/-- The sup bound for `∂ᵢ∂ⱼ NF`: `|∫ G y ∂ᵢ∂ⱼh (x - y) dy| ≤ (21 / α · R^α + 1)(H0 + Hα)` on
`B_{2R}`. -/
theorem sup_bound (R : ℝ) (hR : 0 < R) (α : ℝ) (hα : 0 < α) (hα1 : α < 1) (i j : Fin 2) (h : R2 → ℝ)
    (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h) (hhR : tsupport h ⊆ ball (0 : R2) R)
    (H0 Hα : ℝ) (hH00 : 0 ≤ H0) (hHα0 : 0 ≤ Hα) (hH0 : ∀ y, |h y| ≤ H0)
    (hHα : ∀ y y', |h y - h y'| ≤ Hα * ‖y - y'‖ ^ α) (x : R2) (hx : x ∈ ball (0 : R2) (2 * R)) :
    |∫ y, Gfun y * pd i (pd j h) (x - y)| ≤ (21 / α * R ^ α + 1) * (H0 + Hα) := by
  have ht := ((tendsto_kernels h hh hhc i j x).2).abs
  refine le_of_tendsto ht (eventually_nhdsWithin_of_forall fun δ hδ ↦ ?_)
  exact unif_sup_bound R hR α hα hα1 δ hδ i j h hh.continuous hhc hhR H0 Hα hH00 hHα0 hH0 hHα x hx

/-- The splitting of a difference `Sδ h x - Sδ h x'` into two near parts on the disc of radius
`2 |x - x'|` about `x`, a far part on the rest of the disc of radius `10 R`, and `h x'` times the
shell integral `∫_{B(x, 10R)} kδ (x' - y) dy`. -/
private theorem Sδ_diff_identity (δ : ℝ) (hδ : 0 < δ) (R : ℝ) (hR : 0 < R) (i j : Fin 2)
    (h : R2 → ℝ)
    (hh : Continuous h) (hhc : HasCompactSupport h) (hhR : tsupport h ⊆ ball (0 : R2) R)
    (x x' : R2) (hx : x ∈ ball (0 : R2) (2 * R)) (hx' : x' ∈ ball (0 : R2) (2 * R)) :
    (∫ y, kδ i j δ (x - y) * h y) - (∫ y, kδ i j δ (x' - y) * h y) =
      (∫ y in ball x (2 * ‖x - x'‖), kδ i j δ (x - y) * (h y - h x))
        - (∫ y in ball x (2 * ‖x - x'‖), kδ i j δ (x' - y) * (h y - h x'))
        + (∫ y in ball x (10 * R) \ ball x (2 * ‖x - x'‖),
            (kδ i j δ (x - y) - kδ i j δ (x' - y)) * (h y - h x'))
        - h x' * ∫ y in ball x (10 * R), kδ i j δ (x' - y) := by
  set d : ℝ := ‖x - x'‖
  have hxn : ‖x‖ < 2 * R := mem_ball_zero_iff.1 hx
  have hx'n : ‖x'‖ < 2 * R := mem_ball_zero_iff.1 hx'
  have hd4 : d < 4 * R := by
    have := norm_sub_le x x'
    linarith
  have hBD : ball x (2 * d) ⊆ ball x (10 * R) := ball_subset_ball (by linarith)
  have hzero : ∀ y, y ∉ ball x (10 * R) → h y = 0 := by
    intro y hy
    apply image_eq_zero_of_notMem_tsupport
    intro hy'
    have h1 : ‖y‖ < R := mem_ball_zero_iff.1 (hhR hy')
    apply hy
    rw [mem_ball, dist_eq_norm]
    calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le _ _
      _ < 10 * R := by linarith
  have hfinD : volume (ball x (10 * R)) ≠ ⊤ := measure_ball_lt_top.ne
  have hfinB : volume (ball x (2 * d)) ≠ ⊤ := measure_ball_lt_top.ne
  have hfinDB : volume (ball x (10 * R) \ ball x (2 * d)) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono sdiff_subset) measure_ball_lt_top).ne
  have hmB : MeasurableSet (ball x (2 * d)) := measurableSet_ball
  have Ik : ∀ (c : R2) (S : Set R2), volume S ≠ ⊤ →
      IntegrableOn (fun y ↦ kδ i j δ (c - y)) S :=
    fun c S hS ↦ (kδ_integrable δ hδ i j c).1 S hS
  have Ikh : ∀ c : R2, Integrable (fun y ↦ kδ i j δ (c - y) * h y) :=
    fun c ↦ (kδ_integrable δ hδ i j c).2.1 h hh hhc
  have hA : ∀ c : R2, ∫ y, kδ i j δ (c - y) * h y =
      ∫ y in ball x (10 * R), kδ i j δ (c - y) * h y := by
    intro c
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro y hy
    rw [hzero y hy, mul_zero]
  have hsplit : ∀ c : R2, ∫ y in ball x (10 * R), kδ i j δ (c - y) * h y =
      (∫ y in ball x (2 * d), kδ i j δ (c - y) * h y) +
        ∫ y in ball x (10 * R) \ ball x (2 * d), kδ i j δ (c - y) * h y := by
    intro c
    rw [setIntegral_sdiff hmB (Ikh c).integrableOn hBD]
    ring
  have hsplitk : ∫ y in ball x (10 * R) \ ball x (2 * d), kδ i j δ (x' - y) =
      (∫ y in ball x (10 * R), kδ i j δ (x' - y)) - ∫ y in ball x (2 * d), kδ i j δ (x' - y) :=
    setIntegral_sdiff hmB (Ik x' _ hfinD) hBD
  have hc1 : ∫ y in ball x (2 * d), kδ i j δ (x - y) = 0 := setIntegral_kδ_ball δ i j x _
  have hc2 : ∫ y in ball x (10 * R), kδ i j δ (x - y) = 0 := setIntegral_kδ_ball δ i j x _
  have hc3 : ∫ y in ball x (10 * R) \ ball x (2 * d), kδ i j δ (x - y) = 0 := by
    rw [setIntegral_sdiff hmB (Ik x _ hfinD) hBD, hc1, hc2, sub_zero]
  have hE1 : ∀ (c : R2) (a : ℝ) (S : Set R2), volume S ≠ ⊤ →
      ∫ y in S, kδ i j δ (c - y) * (h y - a) =
        (∫ y in S, kδ i j δ (c - y) * h y) - a * ∫ y in S, kδ i j δ (c - y) := by
    intro c a S hS
    simp_rw [mul_sub]
    rw [integral_sub (Ikh c).integrableOn ((Ik c S hS).mul_const a), integral_mul_const]
    ring
  have hE2 : ∀ (S : Set R2), volume S ≠ ⊤ →
      ∫ y in S, (kδ i j δ (x - y) - kδ i j δ (x' - y)) * (h y - h x') =
        (∫ y in S, kδ i j δ (x - y) * (h y - h x')) -
          ∫ y in S, kδ i j δ (x' - y) * (h y - h x') := by
    intro S hS
    simp_rw [sub_mul]
    rw [integral_sub ((kδ_integrable δ hδ i j x).2.2 h hh hhc _ S hS)
      ((kδ_integrable δ hδ i j x').2.2 h hh hhc _ S hS)]
  rw [hA x, hA x', hsplit x, hsplit x', hE2 _ hfinDB, hE1 x (h x) _ hfinB, hE1 x' (h x') _ hfinB,
    hE1 x (h x') _ hfinDB, hE1 x' (h x') _ hfinDB, hsplitk, hc1, hc3]
  ring

/-- The far part: on a measurable set outside the disc of radius `2 |x - x'|` about `x`,
`|∫ (kδ (x - y) - kδ (x' - y)) (g y - g x') dy| ≤ 1000 / (1 - α) · Hα |x - x'|^α`. -/
private theorem far_bound (δ : ℝ) (hδ : 0 < δ) (α : ℝ) (hα : 0 < α) (hα1 : α < 1) (i j : Fin 2)
    (g : R2 → ℝ) (Hα : ℝ) (hHα0 : 0 ≤ Hα)
    (hHα : ∀ y y', |g y - g y'| ≤ Hα * ‖y - y'‖ ^ α) (x x' : R2) (hxx' : x ≠ x')
    (S : Set R2) (hSm : MeasurableSet S) (hS : S ⊆ (ball x (2 * ‖x - x'‖))ᶜ) :
    |∫ y in S, (kδ i j δ (x - y) - kδ i j δ (x' - y)) * (g y - g x')| ≤
      1000 / (1 - α) * Hα * ‖x - x'‖ ^ α := by
  set d : ℝ := ‖x - x'‖
  have hd0 : 0 < d := norm_sub_pos_iff.2 hxx'
  set bnd : R2 → ℝ := fun y ↦ 96 * Hα * d * ‖x - y‖ ^ (α - 3) with hbnd
  have hpt : ∀ y ∈ S, ‖(kδ i j δ (x - y) - kδ i j δ (x' - y)) * (g y - g x')‖ ≤ bnd y := by
    intro y hy
    have hy2 : 2 * d ≤ ‖x - y‖ := by
      have h1 := hS hy
      rw [mem_compl_iff, mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at h1
      exact h1
    have hxy0 : 0 < ‖x - y‖ := by linarith
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ‖x - y‖ / 2 ≤ ‖(x - y) + t • ((x' - y) - (x - y))‖ := by
      intro t ht
      have hsimp : (x' - y) - (x - y) = x' - x := by abel
      rw [hsimp]
      have h1 : ‖x - y‖ ≤ ‖(x - y) + t • (x' - x)‖ + ‖t • (x' - x)‖ := by
        have := norm_sub_le ((x - y) + t • (x' - x)) (t • (x' - x))
        simpa using this
      have h2 : ‖t • (x' - x)‖ ≤ d := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, norm_sub_rev]
        nlinarith [ht.2, norm_nonneg (x - x')]
      linarith
    have hk := kδ_lipschitz δ hδ i j (x - y) (x' - y) (‖x - y‖ / 2) (by positivity) hseg
    have hab : (x - y) - (x' - y) = x - x' := by abel
    rw [hab] at hk
    have hg' : |g y - g x'| ≤ 3 / 2 * Hα * ‖x - y‖ ^ α := by
      have h1 := hHα y x'
      have hyx' : ‖y - x'‖ ≤ 3 / 2 * ‖x - y‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub y x x'
        rw [norm_sub_rev y x] at this
        linarith
      have h32 : (3 / 2 : ℝ) ^ α ≤ 3 / 2 := by
        calc (3 / 2 : ℝ) ^ α ≤ (3 / 2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1.le
          _ = 3 / 2 := Real.rpow_one _
      calc |g y - g x'| ≤ Hα * ‖y - x'‖ ^ α := h1
        _ ≤ Hα * (3 / 2 * ‖x - y‖) ^ α := by
            gcongr
        _ = Hα * ((3 / 2) ^ α * ‖x - y‖ ^ α) := by
            rw [Real.mul_rpow (by norm_num) (norm_nonneg _)]
        _ ≤ Hα * ((3 / 2) * ‖x - y‖ ^ α) := by
            gcongr
        _ = 3 / 2 * Hα * ‖x - y‖ ^ α := by ring
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |kδ i j δ (x - y) - kδ i j δ (x' - y)| * |g y - g x'|
        ≤ (8 / (‖x - y‖ / 2) ^ 3 * d) * (3 / 2 * Hα * ‖x - y‖ ^ α) :=
          mul_le_mul hk hg' (abs_nonneg _) (by positivity)
      _ = 96 * Hα * d * (‖x - y‖ ^ α / ‖x - y‖ ^ 3) := by ring
      _ = bnd y := by
          simp only [hbnd]
          rw [Real.rpow_sub hxy0, Real.rpow_ofNat]
  have hI := integral_rpow_compl_ball (2 * d) (by positivity) (α - 1) (by linarith)
  have hexp : α - 1 - 2 = α - 3 := by ring
  rw [hexp] at hI
  obtain ⟨_, hT2, _, hT4⟩ := setIntegral_sub_left (fun z ↦ ‖z‖ ^ (α - 3)) x (2 * d)
  have hbndInt : IntegrableOn bnd (ball x (2 * d))ᶜ := by
    have := (hT4.2 hI.1).const_mul (96 * Hα * d)
    exact this
  have hbndS : IntegrableOn bnd S := hbndInt.mono_set hS
  have step1 : ‖∫ y in S, (kδ i j δ (x - y) - kδ i j δ (x' - y)) * (g y - g x')‖ ≤
      ∫ y in S, bnd y := by
    apply norm_integral_le_of_norm_le hbndS
    exact (ae_restrict_mem hSm).mono hpt
  have step2 : ∫ y in S, bnd y ≤ ∫ y in (ball x (2 * d))ᶜ, bnd y := by
    apply setIntegral_mono_set hbndInt
    · exact Eventually.of_forall fun y ↦ by positivity
    · exact hS.eventuallyLE
  have step3 : ∫ y in (ball x (2 * d))ᶜ, bnd y =
      96 * Hα * d * (2 * π * (2 * d) ^ (α - 1) / (-(α - 1))) := by
    simp only [hbnd]
    rw [integral_const_mul, hT2, hI.2]
  rw [← Real.norm_eq_abs]
  refine step1.trans (step2.trans ?_)
  rw [step3]
  have h2d : (2 * d) ^ (α - 1) ≤ d ^ (α - 1) := by
    rw [Real.mul_rpow (by norm_num) hd0.le]
    have : (2 : ℝ) ^ (α - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have hpos : 0 ≤ d ^ (α - 1) := by positivity
    nlinarith
  have hdd : d * d ^ (α - 1) = d ^ α := by
    rw [Real.rpow_sub_one hd0.ne']
    field_simp
  have hπ4 : π ≤ 4 := Real.pi_le_four
  have h1α : 0 < 1 - α := by linarith
  rw [show -(α - 1) = 1 - α by ring, ← hdd]
  have key : 96 * Hα * d * (2 * π * (2 * d) ^ (α - 1)) ≤ 1000 * Hα * (d * d ^ (α - 1)) := by
    have hdp : 0 ≤ d ^ (α - 1) := by positivity
    have e1 : 2 * π * (2 * d) ^ (α - 1) ≤ 8 * d ^ (α - 1) := by
      nlinarith [Real.pi_pos, h2d, mul_nonneg Real.pi_pos.le hdp]
    have hc : 0 ≤ 96 * Hα * d := by positivity
    calc 96 * Hα * d * (2 * π * (2 * d) ^ (α - 1)) ≤ 96 * Hα * d * (8 * d ^ (α - 1)) :=
          mul_le_mul_of_nonneg_left e1 hc
      _ = 768 * (Hα * (d * d ^ (α - 1))) := by ring
      _ ≤ 1000 * (Hα * (d * d ^ (α - 1))) := by nlinarith
      _ = 1000 * Hα * (d * d ^ (α - 1)) := by ring
  calc 96 * Hα * d * (2 * π * (2 * d) ^ (α - 1) / (1 - α))
      = (96 * Hα * d * (2 * π * (2 * d) ^ (α - 1))) / (1 - α) := by ring
    _ ≤ (1000 * Hα * (d * d ^ (α - 1))) / (1 - α) :=
        div_le_div_of_nonneg_right key h1α.le
    _ = 1000 / (1 - α) * Hα * (d * d ^ (α - 1)) := by ring

/-- The shell: `|∫_{B(x, 10R)} kδ (x' - y) dy| ≤ 2 |x - x'| / R` when `|x - x'| ≤ 4R`. -/
private theorem shell_bound (δ : ℝ) (hδ : 0 < δ) (R : ℝ) (hR : 0 < R) (i j : Fin 2) (x x' : R2)
    (hd : ‖x - x'‖ ≤ 4 * R) :
    |∫ y in ball x (10 * R), kδ i j δ (x' - y)| ≤ 2 * ‖x - x'‖ / R := by
  set d : ℝ := ‖x - x'‖
  have hd0 : 0 ≤ d := norm_nonneg _
  have hdist : dist x' x = d := by rw [dist_comm, dist_eq_norm]
  have hsub : ball x' (10 * R - d) ⊆ ball x (10 * R) := by
    intro y hy
    rw [mem_ball] at hy ⊢
    calc dist y x ≤ dist y x' + dist x' x := dist_triangle _ _ _
      _ < (10 * R - d) + d := by rw [hdist]; linarith
      _ = 10 * R := by ring
  have hint : IntegrableOn (fun y ↦ kδ i j δ (x' - y)) (ball x (10 * R)) :=
    (kδ_integrable δ hδ i j x').1 _ measure_ball_lt_top.ne
  have h0 : ∫ y in ball x' (10 * R - d), kδ i j δ (x' - y) = 0 :=
    setIntegral_kδ_ball δ i j x' (10 * R - d)
  have hsplit : ∫ y in ball x (10 * R), kδ i j δ (x' - y) =
      ∫ y in ball x (10 * R) \ ball x' (10 * R - d), kδ i j δ (x' - y) := by
    rw [setIntegral_sdiff measurableSet_ball hint hsub, h0, sub_zero]
  rw [hsplit]
  have hfin : volume (ball x (10 * R) \ ball x' (10 * R - d)) < ⊤ :=
    lt_of_le_of_lt (measure_mono sdiff_subset) measure_ball_lt_top
  have hC : ∀ y ∈ ball x (10 * R) \ ball x' (10 * R - d), ‖kδ i j δ (x' - y)‖ ≤
      1 / (6 * R) ^ 2 := by
    intro y hy
    have hy2 : 10 * R - d ≤ ‖x' - y‖ := by
      have h2 := hy.2
      rw [mem_ball, not_lt, dist_comm, dist_eq_norm] at h2
      exact h2
    have h6 : 6 * R ≤ ‖x' - y‖ := by linarith
    have hne : x' - y ≠ 0 := by
      intro h
      rw [h, norm_zero] at h6
      linarith
    have hk := (kernel_bounds δ i j (x' - y)).2.2 hne
    rw [Real.norm_eq_abs]
    refine hk.trans ?_
    have h6pos : 0 < 6 * R := by positivity
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h6pos.le h6 2)
  have hbound := norm_setIntegral_le_of_norm_le_const hfin hC
  rw [Real.norm_eq_abs] at hbound
  refine hbound.trans ?_
  have hvol : volume.real (ball x (10 * R) \ ball x' (10 * R - d)) =
      (10 * R) ^ 2 * π - (10 * R - d) ^ 2 * π := by
    rw [measureReal_def, measure_sdiff hsub measurableSet_ball.nullMeasurableSet
        measure_ball_lt_top.ne,
      ENNReal.toReal_sub_of_le (measure_mono hsub) measure_ball_lt_top.ne]
    simp only [EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 10 * R),
        ENNReal.toReal_ofReal Real.pi_pos.le,
      ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 10 * R - d)]
  rw [hvol]
  have hπ := Real.pi_lt_d2
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg hd0 (sq_nonneg R)) (by linarith : (0 : ℝ) ≤ 72 - 20 * π),
    mul_nonneg (mul_nonneg (sq_nonneg d) hR.le) Real.pi_pos.le]

/-- The arithmetic that adds the five pieces of `unif_holder_bound`. -/
private theorem unif_holder_bound_aux (X Y Z A H0 Hα T n1 n2 f s r : ℝ) (hX : 1 ≤ X) (hY : 0 ≤ Y)
    (hZ : 0 ≤ Z) (hA : 0 ≤ A) (hH0 : 0 ≤ H0) (hHα : 0 ≤ Hα) (hT : T ≤ n1 + n2 + f + s + r)
    (hn1 : n1 ≤ 7 * X * Hα * (2 * A)) (hn2 : n2 ≤ 7 * X * Hα * (3 * A))
    (hf : f ≤ 1000 * Y * Hα * A) (hs : s ≤ 8 * Z * H0 * A) (hr : r ≤ 1 / 2 * (Hα * A)) :
    T ≤ (36 * X + 1000 * Y + 8 * Z) * (H0 + Hα) * A := by
  nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ X) hH0) hA,
    mul_nonneg (mul_nonneg hY hH0) hA, mul_nonneg (mul_nonneg hZ hHα) hA,
    mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ X - 1 / 2) hHα) hA]

/-- `(a d)^α ≤ a d^α` for `a ≥ 1`, `d ≥ 0` and `α ≤ 1`. -/
private theorem unif_holder_bound_aux2 (d a α : ℝ) (hd : 0 ≤ d) (ha : 1 ≤ a) (hα1 : α ≤ 1) :
    (a * d) ^ α ≤ a * d ^ α := by
  rw [Real.mul_rpow (by linarith) hd]
  have h1 : a ^ α ≤ a := by
    calc a ^ α ≤ a ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ha hα1
      _ = a := Real.rpow_one _
  have h2 : 0 ≤ d ^ α := by positivity
  nlinarith

/-- A Hölder bound uniform in `δ`: `|Tδ h x - Tδ h x'|` is at most
`(36 / α + 1000 / (1 - α) + 8 R^(-α))(H0 + Hα) |x - x'|^α` on `B_{2R}`. -/
private theorem unif_holder_bound (R : ℝ) (hR : 0 < R) (α : ℝ) (hα : 0 < α) (hα1 : α < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (i j : Fin 2) (h : R2 → ℝ) (hh : Continuous h) (hhc : HasCompactSupport h)
    (hhR : tsupport h ⊆ ball (0 : R2) R) (H0 Hα : ℝ) (hH00 : 0 ≤ H0) (hHα0 : 0 ≤ Hα)
    (hH0 : ∀ y, |h y| ≤ H0) (hHα : ∀ y y', |h y - h y'| ≤ Hα * ‖y - y'‖ ^ α)
    (x x' : R2) (hx : x ∈ ball (0 : R2) (2 * R)) (hx' : x' ∈ ball (0 : R2) (2 * R)) :
    |Tδ i j δ h x - Tδ i j δ h x'| ≤
      (36 / α + 1000 / (1 - α) + 8 * R ^ (-α)) * (H0 + Hα) * ‖x - x'‖ ^ α := by
  by_cases hxx' : x = x'
  · subst hxx'
    simp [Real.zero_rpow hα.ne']
  have hd0 : 0 < ‖x - x'‖ := norm_sub_pos_iff.2 hxx'
  have hxn : ‖x‖ < 2 * R := mem_ball_zero_iff.1 hx
  have hx'n : ‖x'‖ < 2 * R := mem_ball_zero_iff.1 hx'
  have hd4 : ‖x - x'‖ < 4 * R := by
    have := norm_sub_le x x'
    linarith
  obtain ⟨hT, hS⟩ := Tδ_eq_Sδ_add δ hδ h hh hhc i j x
  obtain ⟨hT', hS'⟩ := Tδ_eq_Sδ_add δ hδ h hh hhc i j x'
  have hid := Sδ_diff_identity δ hδ R hR i j h hh hhc hhR x x' hx hx'
  have hsub3 : ball x (2 * ‖x - x'‖) ⊆ ball x' (3 * ‖x - x'‖) := by
    intro y hy
    rw [mem_ball] at hy ⊢
    calc dist y x' ≤ dist y x + dist x x' := dist_triangle _ _ _
      _ < 2 * ‖x - x'‖ + ‖x - x'‖ := by rw [dist_eq_norm x x']; linarith
      _ = 3 * ‖x - x'‖ := by ring
  have hnear1 := holder_ball_bound δ α hα i j h Hα hHα0 hHα x x (2 * ‖x - x'‖)
    (2 * ‖x - x'‖) (by linarith) Subset.rfl
  have hnear2 := holder_ball_bound δ α hα i j h Hα hHα0 hHα x x' (2 * ‖x - x'‖)
    (3 * ‖x - x'‖) (by linarith) hsub3
  have hfar := far_bound δ hδ α hα hα1 i j h Hα hHα0 hHα x x' hxx'
    (ball x (10 * R) \ ball x (2 * ‖x - x'‖)) (measurableSet_ball.diff measurableSet_ball)
    (fun y hy ↦ hy.2)
  have hshell := shell_bound δ hδ R hR i j x x' hd4.le
  have hρ := (ρδ_conv_bounds δ hδ α h hh hhc H0 Hα hH0 hHα x x').2
  set d : ℝ := ‖x - x'‖
  set N1 : ℝ := ∫ y in ball x (2 * d), kδ i j δ (x - y) * (h y - h x)
  set N2 : ℝ := ∫ y in ball x (2 * d), kδ i j δ (x' - y) * (h y - h x')
  set F : ℝ := ∫ y in ball x (10 * R) \ ball x (2 * d),
    (kδ i j δ (x - y) - kδ i j δ (x' - y)) * (h y - h x')
  set Sh : ℝ := ∫ y in ball x (10 * R), kδ i j δ (x' - y)
  set Iρ : ℝ := ∫ y, ρδ δ y * h (x - y)
  set Iρ' : ℝ := ∫ y, ρδ δ y * h (x' - y)
  set c : ℝ := (if i = j then (1 : ℝ) else 0) / 2 with hc_def
  have hdα : 0 ≤ d ^ α := by positivity
  have h2α : (2 * d) ^ α ≤ 2 * d ^ α := unif_holder_bound_aux2 d 2 α hd0.le (by norm_num) hα1.le
  have h3α : (3 * d) ^ α ≤ 3 * d ^ α := unif_holder_bound_aux2 d 3 α hd0.le (by norm_num) hα1.le
  have hdR : d / R ≤ 4 * (d ^ α * R ^ (-α)) := by
    have hq0 : 0 < d / R := by positivity
    have hsplit : d / R = (d / R) ^ α * (d / R) ^ (1 - α) := by
      rw [← Real.rpow_add hq0]
      norm_num
    have h1 : (d / R) ^ (1 - α) ≤ 4 := by
      calc (d / R) ^ (1 - α) ≤ (4 : ℝ) ^ (1 - α) :=
            Real.rpow_le_rpow hq0.le (by rw [div_le_iff₀ hR]; linarith) (by linarith)
        _ ≤ (4 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 4 := Real.rpow_one _
    have h2 : (d / R) ^ α = d ^ α * R ^ (-α) := by
      rw [Real.div_rpow hd0.le hR.le, Real.rpow_neg hR.le, div_eq_mul_inv]
    calc d / R = (d / R) ^ α * (d / R) ^ (1 - α) := hsplit
      _ ≤ (d / R) ^ α * 4 := by gcongr
      _ = 4 * (d ^ α * R ^ (-α)) := by rw [h2]; ring
  have hshell' : |h x'| * |Sh| ≤ 8 * R ^ (-α) * H0 * d ^ α := by
    have e1 : |h x'| * |Sh| ≤ H0 * (2 * d / R) :=
      mul_le_mul (hH0 x') hshell (abs_nonneg _) hH00
    have e2 : H0 * (2 * d / R) ≤ H0 * (2 * (4 * (d ^ α * R ^ (-α)))) := by
      apply mul_le_mul_of_nonneg_left _ hH00
      rw [mul_div_assoc]
      linarith
    calc |h x'| * |Sh| ≤ H0 * (2 * (4 * (d ^ α * R ^ (-α)))) := e1.trans e2
      _ = 8 * R ^ (-α) * H0 * d ^ α := by ring
  have hc : |c| ≤ 1 / 2 := by grind
  have hdiff : Tδ i j δ h x - Tδ i j δ h x' = (N1 - N2 + F - h x' * Sh) + c * (Iρ - Iρ') := by
    linarith
  have habs : |Tδ i j δ h x - Tδ i j δ h x'| ≤
      |N1| + |N2| + |F| + |h x'| * |Sh| + |c| * |Iρ - Iρ'| := by
    rw [hdiff]
    have e1 := abs_add_le (N1 - N2 + F - h x' * Sh) (c * (Iρ - Iρ'))
    have e2 := abs_sub (N1 - N2 + F) (h x' * Sh)
    have e3 := abs_add_le (N1 - N2) F
    have e4 := abs_sub N1 N2
    rw [abs_mul] at e1 e2
    linarith
  have hX : 1 ≤ 1 / α := by
    rw [le_div_iff₀ hα]
    linarith
  have hn1 : |N1| ≤ 7 * (1 / α) * Hα * (2 * d ^ α) := by
    calc |N1| ≤ 7 / α * Hα * (2 * d) ^ α := hnear1
      _ ≤ 7 / α * Hα * (2 * d ^ α) := by gcongr
      _ = 7 * (1 / α) * Hα * (2 * d ^ α) := by ring
  have hn2 : |N2| ≤ 7 * (1 / α) * Hα * (3 * d ^ α) := by
    calc |N2| ≤ 7 / α * Hα * (3 * d) ^ α := hnear2
      _ ≤ 7 / α * Hα * (3 * d ^ α) := by gcongr
      _ = 7 * (1 / α) * Hα * (3 * d ^ α) := by ring
  have hf : |F| ≤ 1000 * (1 / (1 - α)) * Hα * d ^ α := by grind
  have hr : |c| * |Iρ - Iρ'| ≤ 1 / 2 * (Hα * d ^ α) :=
    mul_le_mul hc hρ (abs_nonneg _) (by norm_num)
  have fin := unif_holder_bound_aux (1 / α) (1 / (1 - α)) (R ^ (-α)) (d ^ α) H0 Hα _ _ _ _ _ _
    hX (by positivity) (by positivity) hdα hH00 hHα0 habs hn1 hn2 hf hshell' hr
  calc |Tδ i j δ h x - Tδ i j δ h x'|
      ≤ (36 * (1 / α) + 1000 * (1 / (1 - α)) + 8 * R ^ (-α)) * (H0 + Hα) * d ^ α := fin
    _ = (36 / α + 1000 / (1 - α) + 8 * R ^ (-α)) * (H0 + Hα) * d ^ α := by ring

/-- The Hölder bound for `∂ᵢ∂ⱼ NF` on `B_{2R}`, with the constant of `unif_holder_bound`. -/
theorem holder_bound (R : ℝ) (hR : 0 < R) (α : ℝ) (hα : 0 < α) (hα1 : α < 1) (i j : Fin 2)
    (h : R2 → ℝ) (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h)
    (hhR : tsupport h ⊆ ball (0 : R2) R) (H0 Hα : ℝ) (hH00 : 0 ≤ H0) (hHα0 : 0 ≤ Hα)
    (hH0 : ∀ y, |h y| ≤ H0) (hHα : ∀ y y', |h y - h y'| ≤ Hα * ‖y - y'‖ ^ α)
    (x x' : R2) (hx : x ∈ ball (0 : R2) (2 * R)) (hx' : x' ∈ ball (0 : R2) (2 * R)) :
    |(∫ y, Gfun y * pd i (pd j h) (x - y)) - ∫ y, Gfun y * pd i (pd j h) (x' - y)| ≤
      (36 / α + 1000 / (1 - α) + 8 * R ^ (-α)) * (H0 + Hα) * ‖x - x'‖ ^ α := by
  have h1 := (tendsto_kernels h hh hhc i j x).2
  have h2 := (tendsto_kernels h hh hhc i j x').2
  refine le_of_tendsto ((continuous_abs.tendsto _).comp (h1.sub h2)) ?_
  refine eventually_nhdsWithin_of_forall fun δ hδ ↦ ?_
  exact unif_holder_bound R hR α hα hα1 δ hδ i j h hh.continuous hhc hhR H0 Hα hH00 hHα0 hH0 hHα
    x x' hx hx'

/-- The iterated partials of a smooth function supported in `Ω` are smooth and supported in `Ω`. -/
theorem iterPartial_supported (Ω : Set R2) (F : R2 → ℝ) (hF : IsSmoothSupportedIn Ω F)
    (w : List (Fin 2)) : IsSmoothSupportedIn Ω (iteratedPartialDeriv w F) := by
  induction w with
  | nil => exact hF
  | cons i w ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    exact ⟨(contDiff_top_partialDeriv (i := i) h1), HasCompactSupport.partialDeriv h2 i,
      (PDE.tsupport_partialDeriv_subset i).trans h3⟩

/-- Iterated partials of the Newtonian potential fall on the source: `∂^w NF = N(∂^w F)`. -/
private theorem iterPartial_newtonPotential_aux (F : R2 → ℝ) (hF : ContDiff ℝ ∞ F)
    (hFc : HasCompactSupport F) (w : List (Fin 2)) :
    iteratedPartialDeriv w (newtonPotential F) = newtonPotential (iteratedPartialDeriv w F) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have hs := iterPartial_supported univ F ⟨hF, hFc, subset_univ _⟩ w
    funext x
    change pd i (iteratedPartialDeriv w (newtonPotential F)) x =
        newtonPotential (pd i (iteratedPartialDeriv w F)) x
    rw [ih]
    exact pd_newtonPotential _ hs.1 hs.2.1 i x

/-- `∂^w NF x = ∫ G y ∂^w F (x - y) dy` for smooth compactly supported `F`. -/
theorem iterPartial_newtonPotential (F : R2 → ℝ) (hF : ContDiff ℝ ∞ F)
    (hFc : HasCompactSupport F) (w : List (Fin 2)) (x : R2) :
    iteratedPartialDeriv w (newtonPotential F) x = ∫ y,
      Gfun y * iteratedPartialDeriv w F (x - y) := by
  rw [iterPartial_newtonPotential_aux F hF hFc w, newtonPotential_eq_shift]

end BoussinesqBlowup.Lit
