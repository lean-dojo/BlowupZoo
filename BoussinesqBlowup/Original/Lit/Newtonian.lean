/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import PDE.FDeriv.PartialDeriv.Support

public import BoussinesqBlowup.Original.Hypotheses
public import PDE.Elliptic.Classical.Poisson.PlanarFundamentalSolution
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Geometry.Euclidean.Volume.Basic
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
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The Newtonian potential

Proves the field `newtonian` of `PotentialTheoryR2`: for `F` smooth with compact support, the
Newtonian potential `NF = G * F` with `G = (2π)⁻¹ log |z|` is smooth, `Δ NF = F`, and
`∂ᵢ NF x = ∫ (∇G)(x - y)ᵢ F y dy`. Smoothness and `∂ᵢ NF = N(∂ᵢ F)` come from Mathlib's
derivatives of convolutions, and `Δ NF = F` (`laplacian_newtonPotential_eq`) from LeanPDE's
planar fundamental solution after a change of sign. The gradient formula moves the derivative
back onto the kernel through the smoothed kernels `Greg δ = (4π)⁻¹ log (|z|^2 + δ^2)`: an
integration by parts with nothing in the way (`Greg_ibp`) and the limit `δ → 0`
(`Greg_integral_tendsto`, `gradGreg_integral_tendsto`).

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer, Berlin, 2001,
  [doi:10.1007/978-3-642-61798-0](https://doi.org/10.1007/978-3-642-61798-0). Chapter 4, Poisson's
  Equation and the Newtonian Potential.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010, [doi:10.1090/gsm/019](https://doi.org/10.1090/gsm/019).
  Section 2.2, Laplace's Equation.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric InnerProductSpace Laplacian
open scoped ContDiff ENNReal NNReal Convolution

namespace BoussinesqBlowup.Lit

open PDE

/-- `z ↦ |log |z||` is locally integrable on the plane. -/
private theorem abs_log_norm_locallyIntegrable :
    LocallyIntegrable (fun z : R2 ↦ |Real.log ‖z‖|) (volume : Measure R2) := by
  have h1 : LocallyIntegrable (fun z : R2 ↦ ‖z‖⁻¹ + ‖z‖) volume :=
    biotSavart_kernel_aux3.add continuous_norm.locallyIntegrable
  refine h1.mono (continuous_abs.measurable.comp
    (Real.measurable_log.comp measurable_norm)).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
  have hnn : (0 : ℝ) ≤ ‖z‖⁻¹ + ‖z‖ := by positivity
  rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs, abs_of_nonneg hnn]
  exact Gfun_locallyIntegrable_aux1 z

/-- The components of the kernel gradient `gradG z = z / (2π |z|^2)`. -/
private theorem gradG_apply (z : R2) (i : Fin 2) :
    gradG z i = (2 * π)⁻¹ * (‖z‖ ^ 2)⁻¹ * z i := by rfl

/-- A locally integrable kernel against a continuous compactly supported function gives integrable
products `k y h (x - y)` and `k (x - y) h y`. -/
theorem kernel_integrable (k : R2 → ℝ) (hk : LocallyIntegrable k (volume : Measure R2))
    (h : R2 → ℝ) (hh : Continuous h) (hhc : HasCompactSupport h) (x : R2) :
    Integrable (fun y ↦ k y * h (x - y)) (volume : Measure R2) ∧
      Integrable (fun y ↦ k (x - y) * h y) (volume : Measure R2) := by
  have hc' : Continuous (fun y : R2 ↦ h (x - y)) := hh.comp (continuous_const.sub continuous_id)
  have hcs' : HasCompactSupport (fun y : R2 ↦ h (x - y)) :=
    hhc.comp_homeomorph (Homeomorph.subLeft x)
  have h1 : Integrable (fun y ↦ k y * h (x - y)) (volume : Measure R2) :=
    hk.integrable_smul_right_of_hasCompactSupport hc' hcs'
  refine ⟨h1, ?_⟩
  have h2 := h1.comp_sub_left x
  simpa [sub_sub_cancel] using h2

/-- The Newtonian potential is the convolution `Gfun * F`. -/
private theorem newtonPotential_eq_convolution (F : R2 → ℝ) :
    newtonPotential F = Gfun ⋆[ContinuousLinearMap.mul ℝ ℝ, (volume : Measure R2)] F :=
  funext (biotSavart_contDiff_param_aux1 F)

/-- The Newtonian potential with the shift on `F`: `NF x = ∫ G y F (x - y) dy`. -/
theorem newtonPotential_eq_shift (F : R2 → ℝ) (x : R2) :
    newtonPotential F x = ∫ y, Gfun y * F (x - y) := by
  rw [newtonPotential_eq_convolution, convolution_mul]

/-- The Newtonian potential of a smooth compactly supported function is smooth. -/
private theorem newtonPotential_contDiff (F : R2 → ℝ) (hF : ContDiff ℝ ∞ F)
    (hFc : HasCompactSupport F) :
    ContDiff ℝ ∞ (newtonPotential F) := by
  rw [newtonPotential_eq_convolution]
  exact hFc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) Gfun_locallyIntegrable hF

/-- A partial derivative of the Newtonian potential falls on the source:
`∂ᵢ NF = N(∂ᵢ F)` for smooth compactly supported `F`. -/
theorem pd_newtonPotential (F : R2 → ℝ) (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F)
    (i : Fin 2) (x : R2) :
    pd i (newtonPotential F) x = newtonPotential (pd i F) x := by
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by exact_mod_cast le_top)
  have hd := hFc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (μ := (volume : Measure R2)) Gfun_locallyIntegrable hF1 x
  have hint : Integrable (fun t ↦ ((ContinuousLinearMap.mul ℝ ℝ).precompR R2) (Gfun t)
      (fderiv ℝ F (x - t))) (volume : Measure R2) :=
    (hFc.fderiv ℝ).convolutionExists_right ((ContinuousLinearMap.mul ℝ ℝ).precompR R2)
      Gfun_locallyIntegrable (hF1.continuous_fderiv one_ne_zero) x
  rw [pd, newtonPotential_eq_convolution F, newtonPotential_eq_convolution (pd i F), hd.fderiv,
    convolution_mul, convolution_def, ContinuousLinearMap.integral_apply hint]
  simp [pd]

/-- The Poisson equation `Δ NF = F` for smooth compactly supported `F`. -/
theorem laplacian_newtonPotential_eq (F : R2 → ℝ) (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F)
    (x : R2) :
    Δ (newtonPotential F) x = F x := by
  let f : TestFunction (⊤ : TopologicalSpace.Opens R2) ℝ 2 := ⟨F,
      hF.of_le (by norm_cast), hFc, subset_univ _⟩
  have hN : newtonPotential F = -PoissonEquation.fundamentalSolutionConvolution 2 f := by
    funext y
    rw [newtonPotential_eq_shift, Pi.neg_apply, PoissonEquation.fundamentalSolutionConvolution,
      convolution_mul, ← integral_neg]
    congr 1
    funext z
    rw [PotentialTheory.fundamentalSolution_two, Gfun]
    change _ * F (y - z) = -(_ * F (y - z))
    ring
  rw [hN, InnerProductSpace.laplacian_neg, Pi.neg_apply,
    ← (PoissonEquation.contDiff_two_fundamentalSolutionConvolution 2
      f).contDiffAt.coordinate_laplacian_eq_laplacian]
  exact PoissonEquation.negative_laplacian_fundamentalSolutionConvolution_two f x

/-- The smoothed kernel `Greg δ z = (4π)⁻¹ log (|z|^2 + δ^2)`, which tends to `Gfun` as `δ → 0`. -/
def Greg (δ : ℝ) (z : R2) : ℝ := (4 * π)⁻¹ * Real.log (‖z‖ ^ 2 + δ ^ 2)

/-- The components `(2π)⁻¹ zᵢ / (|z|^2 + δ^2)` of the gradient of the smoothed kernel. -/
@[expose] def gradGreg (δ : ℝ) (i : Fin 2) (z : R2) : ℝ := (2 * π)⁻¹ * z i / (‖z‖ ^ 2 + δ ^ 2)

/-- The smoothed kernel is smooth for `δ ≠ 0`. -/
theorem Greg_contDiff (δ : ℝ) (hδ : δ ≠ 0) : ContDiff ℝ ∞ (Greg δ) := by
  have hs : ContDiff ℝ ∞ (fun h : R2 ↦ ‖h‖ ^ 2 + δ ^ 2) := (contDiff_norm_sq ℝ).add contDiff_const
  have hne : ∀ h : R2, ‖h‖ ^ 2 + δ ^ 2 ≠ 0 := fun h ↦ by positivity
  unfold Greg
  exact contDiff_const.mul (hs.log hne)

/-- The partial derivatives of the smoothed kernel are `gradGreg`. -/
theorem pd_Greg (δ : ℝ) (hδ : δ ≠ 0) (i : Fin 2) (z : R2) : pd i (Greg δ) z = gradGreg δ i z := by
  have hne : ‖z‖ ^ 2 + δ ^ 2 ≠ 0 := by positivity
  have hs : HasFDerivAt (fun h : R2 ↦ ‖h‖ ^ 2 + δ ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt.add_const (δ ^ 2)
  have hL : HasFDerivAt (Greg δ) ((4 * π)⁻¹ • ((‖z‖ ^ 2 + δ ^ 2)⁻¹ • (2 • innerSL ℝ z))) z := by
    unfold Greg
    exact (hs.log hne).const_mul (4 * π)⁻¹
  unfold pd
  rw [hL.fderiv]
  simp only [smul_apply, innerSL_apply_apply, e, EuclideanSpace.inner_single_right,
    smul_eq_mul, gradGreg]
  simp only [conj_trivial, one_mul, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp
  ring

/-- The partial derivative in `y` of `Greg δ (x - y)` is `-gradGreg δ i (x - y)`. -/
private theorem Greg_ibp_aux (δ : ℝ) (hδ : δ ≠ 0) (i : Fin 2) (x y : R2) :
    pd i (fun y ↦ Greg δ (x - y)) y = -gradGreg δ i (x - y) := by
  have hG : DifferentiableAt ℝ (Greg δ) (x - y) :=
    ((Greg_contDiff δ hδ).differentiable (by simp)).differentiableAt
  have h1 : HasFDerivAt (fun y : R2 ↦ x - y) (-(ContinuousLinearMap.id ℝ R2)) y :=
    (hasFDerivAt_id y).const_sub x
  have h2 : HasFDerivAt (fun y : R2 ↦ Greg δ (x - y))
      ((fderiv ℝ (Greg δ) (x - y)).comp (-(ContinuousLinearMap.id ℝ R2))) y :=
    hG.hasFDerivAt.comp y h1
  rw [← pd_Greg δ hδ i (x - y)]
  unfold pd
  rw [h2.fderiv]
  simp

/-- Integration by parts against the smoothed kernel:
`∫ Greg δ (x - y) ∂ᵢF y dy = ∫ gradGreg δ i (x - y) F y dy` for smooth compactly supported `F`. -/
theorem Greg_ibp (δ : ℝ) (hδ : δ ≠ 0) (F : R2 → ℝ) (hF : ContDiff ℝ ∞ F)
    (hFc : HasCompactSupport F) (i : Fin 2) (x : R2) :
    ∫ y, Greg δ (x - y) * pd i F y = ∫ y, gradGreg δ i (x - y) * F y := by
  have hg : ContDiff ℝ ∞ (fun y : R2 ↦ Greg δ (x - y)) :=
    (Greg_contDiff δ hδ).comp (contDiff_const.sub contDiff_id)
  have h := lerayQ_ker_auxIBP F (fun y ↦ Greg δ (x - y)) hF hFc hg i
  have h1 : ∫ y, Greg δ (x - y) * pd i F y = ∫ y, pd i F y * (fun y ↦ Greg δ (x - y)) y := by grind
  have h3 : -∫ y, F y * pd i (fun y ↦ Greg δ (x - y)) y = ∫ y, gradGreg δ i (x - y) * F y := by
    rw [← integral_neg]
    congr 1
    funext y
    rw [Greg_ibp_aux δ hδ i x y]
    ring
  rw [h1, ← h3, h, neg_neg]

/-- `|log (r^2 + δ^2)| ≤ 2 |log r| + 2 r^2` for `r > 0` and `0 < δ ≤ 1`. -/
private theorem abs_Greg_le_aux (δ r : ℝ) (hr : 0 < r) (hδ1 : δ ≤ 1) (hδ : 0 < δ) :
    |Real.log (r ^ 2 + δ ^ 2)| ≤ 2 * |Real.log r| + 2 * r ^ 2 := by
  have hs : 0 < r ^ 2 + δ ^ 2 := by positivity
  have hlr : Real.log (r ^ 2) = 2 * Real.log r := by norm_num
  have hr2 : Real.log (r ^ 2) ≤ Real.log (r ^ 2 + δ ^ 2) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
  rcases le_or_gt 1 (r ^ 2 + δ ^ 2) with h1 | h1
  · have hnn : 0 ≤ Real.log (r ^ 2 + δ ^ 2) := Real.log_nonneg h1
    rw [abs_of_nonneg hnn]
    have h2 := Real.log_le_sub_one_of_pos hs
    have h3 : 0 ≤ |Real.log r| := abs_nonneg _
    nlinarith
  · have hneg : Real.log (r ^ 2 + δ ^ 2) < 0 := Real.log_neg hs h1
    rw [abs_of_neg hneg]
    have h3 : -Real.log r ≤ |Real.log r| := neg_le_abs _
    nlinarith

/-- A bound on the smoothed kernel uniform in `0 < δ ≤ 1`:
`|Greg δ z| ≤ (2π)⁻¹ (|log |z|| + |z|^2)` for `z ≠ 0`. -/
private theorem abs_Greg_le (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (z : R2) (hz : z ≠ 0) :
    |Greg δ z| ≤ (2 * π)⁻¹ * (|Real.log ‖z‖| + ‖z‖ ^ 2) := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hπ : 0 < (4 * π)⁻¹ := by positivity
  have h := abs_Greg_le_aux δ ‖z‖ hr hδ1 hδ
  unfold Greg
  rw [abs_mul, abs_of_pos hπ]
  have h4 : (4 * π)⁻¹ * (2 * |Real.log ‖z‖| + 2 * ‖z‖ ^ 2) =
      (2 * π)⁻¹ * (|Real.log ‖z‖| + ‖z‖ ^ 2) := by
    ring
  rw [← h4]
  exact mul_le_mul_of_nonneg_left h hπ.le

/-- The smoothed kernel tends to `Gfun z` as `δ → 0`, at every `z ≠ 0`. -/
theorem Greg_tendsto (z : R2) (hz : z ≠ 0) :
    Tendsto (fun δ : ℝ ↦ Greg δ z) (𝓝 0) (𝓝 (Gfun z)) := by
  have hc : Continuous (fun δ : ℝ ↦ Greg δ z) := by
    unfold Greg
    refine continuous_const.mul (Continuous.log ?_ ?_)
    · fun_prop
    · intro δ; positivity
  have h0 : Greg 0 z = Gfun z := by
    unfold Greg Gfun
    rw [zero_pow two_ne_zero, add_zero, Real.log_pow]
    push_cast
    ring
  rw [← h0]
  exact hc.tendsto 0

/-- The gradient of the smoothed kernel is bounded by `1 / (2π |z|)` uniformly in `δ`. -/
private theorem abs_gradGreg_le (δ : ℝ) (i : Fin 2) (z : R2) :
    |gradGreg δ i z| ≤ (2 * π)⁻¹ * ‖z‖⁻¹ := by
  have hs0 : 0 ≤ ‖z‖ ^ 2 + δ ^ 2 := by positivity
  have hπ : 0 < (2 * π)⁻¹ := by positivity
  unfold gradGreg
  rw [mul_div_assoc, abs_mul, abs_of_pos hπ]
  refine mul_le_mul_of_nonneg_left ?_ hπ.le
  rw [abs_div, abs_of_nonneg hs0]
  rcases eq_or_lt_of_le (norm_nonneg z) with hn | hn
  · have h0 : z = 0 := norm_eq_zero.mp hn.symm
    subst h0
    simp
  · calc |z i| / (‖z‖ ^ 2 + δ ^ 2) ≤ ‖z‖ / ‖z‖ ^ 2 :=
          div_le_div₀ (norm_nonneg _) (abs_apply_le_norm z i) (by positivity) (by nlinarith)
      _ = ‖z‖⁻¹ := by field_simp

/-- The gradient of the smoothed kernel tends to `gradG z` as `δ → 0`. -/
private theorem gradGreg_tendsto (i : Fin 2) (z : R2) :
    Tendsto (fun δ : ℝ ↦ gradGreg δ i z) (𝓝 0) (𝓝 (gradG z i)) := by
  by_cases hz : z = 0
  · subst hz
    have h1 : (fun δ : ℝ ↦ gradGreg δ i 0) = fun _ ↦ 0 := by cas
    have h2 : gradG (0 : R2) i = 0 := by simp [gradG_apply]
    rw [h1, h2]
    exact tendsto_const_nhds
  · have hc : Continuous (fun δ : ℝ ↦ gradGreg δ i z) := by
      unfold gradGreg
      exact continuous_const.div (continuous_const.add (continuous_pow 2)) (fun δ ↦ by positivity)
    have h0 : gradGreg 0 i z = gradG z i := by
      rw [gradG_apply]; unfold gradGreg
      rw [zero_pow two_ne_zero, add_zero]
      field_simp
    rw [← h0]
    exact hc.tendsto 0

/-- The integrals against the smoothed kernel tend to the Newtonian potential as `δ → 0⁺`, for
continuous compactly supported `h`. -/
theorem Greg_integral_tendsto (h : R2 → ℝ) (hh : Continuous h)
    (hhc : HasCompactSupport h) (x : R2) :
    Tendsto (fun δ : ℝ ↦ ∫ y, Greg δ (x - y) * h y) (𝓝[>] 0) (𝓝 (∫ y, Gfun (x - y) * h y)) := by
  have hk : LocallyIntegrable (fun z : R2 ↦ |Real.log ‖z‖| + ‖z‖ ^ 2) (volume : Measure R2) :=
    abs_log_norm_locallyIntegrable.add ((continuous_norm.pow 2).locallyIntegrable)
  have hb0 := (kernel_integrable (fun z : R2 ↦ |Real.log ‖z‖| + ‖z‖ ^ 2) hk (fun y ↦ |h y|)
    (continuous_abs.comp hh) hhc.abs x).2
  have hbound : Integrable (fun y : R2 ↦ (2 * π)⁻¹ * ((|Real.log ‖x - y‖| + ‖x - y‖ ^ 2) * |h y|))
      (volume : Measure R2) := hb0.const_mul _
  have hdom : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ y : R2, y ≠ x →
      ‖Greg δ (x - y) * h y‖ ≤ (2 * π)⁻¹ * ((|Real.log ‖x - y‖| + ‖x - y‖ ^ 2) * |h y|) := by
    intro δ hδ hδ1 y hy
    rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (abs_Greg_le δ hδ hδ1 (x - y) (sub_ne_zero.mpr hy.symm))
      (abs_nonneg _)
  have hmeas : ∀ δ : ℝ, δ ≠ 0 →
      AEStronglyMeasurable (fun y : R2 ↦ Greg δ (x - y) * h y) (volume : Measure R2) :=
    fun δ hδ ↦ (((Greg_contDiff δ hδ).continuous.comp (continuous_const.sub continuous_id)).mul
      hh).aestronglyMeasurable
  have hae : ∀ᵐ y ∂(volume : Measure R2), y ≠ x := by
    rw [ae_iff]
    simp
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y ↦ (2 * π)⁻¹ * ((|Real.log ‖x - y‖| + ‖x - y‖ ^ 2) * |h y|)) ?_ ?_ hbound ?_
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact hmeas δ (ne_of_gt hδ)
  · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ
    filter_upwards [hae] with y hy
    exact hdom δ hδ.1 hδ.2 y hy
  · filter_upwards [hae] with y hy
    exact ((Greg_tendsto (x - y) (sub_ne_zero.mpr hy.symm)).mono_left
        nhdsWithin_le_nhds).mul_const _

/-- The gradient of the smoothed kernel is continuous for `δ ≠ 0`. -/
private theorem gradGreg_integral_tendsto_aux (δ : ℝ) (hδ : δ ≠ 0) (i : Fin 2) :
    Continuous (gradGreg δ i) := by
  unfold gradGreg
  refine Continuous.div ?_ ?_ (fun z ↦ by positivity)
  · exact continuous_const.mul (PiLp.continuous_apply 2 _ i)
  · fun_prop

/-- The integrals against the gradient of the smoothed kernel tend to those against `gradG` as
`δ → 0⁺`, for continuous compactly supported `h`. -/
private theorem gradGreg_integral_tendsto (h : R2 → ℝ) (hh : Continuous h)
    (hhc : HasCompactSupport h) (i : Fin 2) (x : R2) :
    Tendsto (fun δ : ℝ ↦ ∫ y, gradGreg δ i (x - y) * h y) (𝓝[>] 0)
      (𝓝 (∫ y, (gradG (x - y)) i * h y)) := by
  have hb0 := (kernel_integrable (fun z : R2 ↦ ‖z‖⁻¹) biotSavart_kernel_aux3 (fun y ↦ |h y|)
    (continuous_abs.comp hh) hhc.abs x).2
  have hbound : Integrable (fun y : R2 ↦ (2 * π)⁻¹ * (‖x - y‖⁻¹ * |h y|)) (volume : Measure R2) :=
    hb0.const_mul _
  have hdom : ∀ δ : ℝ, ∀ y : R2, ‖gradGreg δ i (x - y) * h y‖ ≤
      (2 * π)⁻¹ * (‖x - y‖⁻¹ * |h y|) := by
    intro δ y
    rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (abs_gradGreg_le δ i (x - y)) (abs_nonneg _)
  have hmeas : ∀ δ : ℝ, δ ≠ 0 →
      AEStronglyMeasurable (fun y : R2 ↦ gradGreg δ i (x - y) * h y) (volume : Measure R2) :=
    fun δ hδ ↦
      (((gradGreg_integral_tendsto_aux δ hδ i).comp (continuous_const.sub continuous_id)).mul
      hh).aestronglyMeasurable
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ (2 * π)⁻¹ * (‖x - y‖⁻¹ * |h y|))
    ?_ ?_ hbound ?_
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact hmeas δ (ne_of_gt hδ)
  · exact Eventually.of_forall fun δ ↦ Eventually.of_forall (hdom δ)
  · exact Eventually.of_forall fun y ↦
      ((gradGreg_tendsto i (x - y)).mono_left nhdsWithin_le_nhds).mul_const _

/-- The gradient formula `∂ᵢ NF x = ∫ (gradG (x - y))ᵢ F y dy` for smooth compactly supported `F`.
-/
private theorem pd_newtonPotential_eq_gradG (F : R2 → ℝ) (hF : ContDiff ℝ ∞ F)
    (hFc : HasCompactSupport F) (x : R2) (i : Fin 2) :
    pd i (newtonPotential F) x = ∫ y, (gradG (x - y)) i * F y := by
  rw [pd_newtonPotential F hF hFc i x]
  unfold newtonPotential
  have h1 := Greg_integral_tendsto (pd i F) (contDiff_top_partialDeriv (i := i) hF).continuous
    (HasCompactSupport.partialDeriv hFc i) x
  have h2 := gradGreg_integral_tendsto F hF.continuous hFc i x
  have heq : (fun δ : ℝ ↦ ∫ y, Greg δ (x - y) * pd i F y) =ᶠ[𝓝[>] 0]
      (fun δ : ℝ ↦ ∫ y, gradGreg δ i (x - y) * F y) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact Greg_ibp δ (ne_of_gt hδ) F hF hFc i x
  exact tendsto_nhds_unique (h1.congr' heq) h2

/-- The Newtonian potential in the plane: for smooth compactly supported `F`, `NF` is smooth,
solves `Δ NF = F`, and has gradient `∫ gradG (x - y) F y dy`. -/
theorem newtonian : ∀ F : R2 → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
    ContDiff ℝ ∞ (newtonPotential F) ∧
    (∀ x, Δ (newtonPotential F) x = F x) ∧
    (∀ x, ∀ i : Fin 2, pd i (newtonPotential F) x = ∫ y, (gradG (x - y)) i * F y) := by
  intro F hF hFc
  exact ⟨newtonPotential_contDiff F hF hFc, fun x ↦ laplacian_newtonPotential_eq F hF hFc x,
    fun x i ↦ pd_newtonPotential_eq_gradG F hF hFc x i⟩

end BoussinesqBlowup.Lit
