/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import PDE.FDeriv.PartialDeriv.Support

public import EulerBlowup.Ring3D.Potential
import PDE.Analysis.Calculus.Laplacian.Composition
import PDE.Analysis.Calculus.Laplacian.Dilation
import PDE.Analysis.Integration.CompactByParts
import PDE.DistributionTheory.TestFunction.IntegrationByParts
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.PiTensorProduct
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
import Mathlib.Topology.UniformSpace.Uniformizable
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Potential theory in three dimensions

We prove `potential_theory_R3`, the three facts of `PotentialTheoryR3`. The Newtonian potential
`newton3 F = G3 * F` of a smooth compactly supported `F` is smooth, commutes with derivatives, has
the gradient `gradG3 * F` and solves `Δ (G3 * F) = F`; it decays with its first two derivatives; and
a square integrable weakly harmonic function vanishes almost everywhere.

## Main results

* `newton3_smooth`: `G3 * F` is smooth and commutes with iterated partial derivatives.
* `newton3_kernel_deriv`: the gradient of `G3 * F` is the convolution with `gradG3`.
* `newton3_poisson`: the Poisson equation `Δ (G3 * F) = F`.
* `newton3_decay`: for `F` supported in a ball and bounded by `M`, `|G3 * F| ≤ C M / (1 + |x|)`, its
  first derivatives are at most `C M / (1 + |x|)²`, and its second derivatives at most
  `C M / (1 + |x|)³` when the first derivatives of `F` are bounded by `M`.
* `weylLiouville3`: Weyl's lemma with Liouville's theorem, for square integrable functions.
* `potential_theory_R3`: the three facts together.

## How it works

The statements are classical; we prove them directly. Smoothness and the commutation with
derivatives come from differentiating the convolution on the side of `F`. For `newton3_poisson` the
Laplacian moves onto `F`, the singular kernel is replaced by the smooth kernel `Gdelta δ` whose
Laplacian is a bump of mass 1 (`newton3_poisson_aux_mass`), and the bump concentrates as `δ → 0`.
For `weylLiouville3` we mollify. A mollification of a weakly harmonic function is smooth, harmonic
and square integrable, a Caccioppoli energy estimate with the cutoff `g (x / R)` makes its gradient
vanish as `R → ∞`, and a constant in `L²` is zero. So `∫ ψ v = 0` for every test function `ψ`, and
`v` vanishes almost everywhere. LeanPDE supplies the calculus of partial derivatives, the coordinate
form of the Laplacian and the integration by parts against compactly supported functions.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer, Berlin, 2001,
  [doi:10.1007/978-3-642-61798-0](https://doi.org/10.1007/978-3-642-61798-0). Chapter 2, Laplace's
  Equation, and Chapter 4, Poisson's Equation and the Newtonian Potential.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010, [doi:10.1090/gsm/019](https://doi.org/10.1090/gsm/019).
  Section 2.2, Laplace's Equation.
* H. Weyl, *The method of orthogonal projection in potential theory*, Duke Math. J. 7 (1940),
  411–444, [doi:10.1215/S0012-7094-40-00725-6](https://doi.org/10.1215/S0012-7094-40-00725-6).
  As its review JFM 66.0444.01 summarises, square integrable vector fields on a domain in space that
  are weakly divergence free and weakly curl free have derivatives of every order and harmonic
  components. `weylLiouville3` is the analogous statement for one function on all of `R^3`, where
  square integrability forces it to vanish; we prove it by mollification.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric InnerProductSpace Laplacian
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup

namespace Ring3D
namespace Lit3

open PDE

/-- The regularised Newtonian kernel `-(4π)⁻¹ (|y|² + δ²)^(-1/2)`. -/
def Gdelta (δ : ℝ) (y : R3) : ℝ := -(4 * π)⁻¹ * (‖y‖ ^ 2 + δ ^ 2)⁻¹ ^ (1 / 2 : ℝ)

/-- `newton3 F` is the convolution of `F` with `G3`. -/
private theorem s_lit3_1_aux_conv (F : R3 → ℝ) :
    newton3 F = MeasureTheory.convolution F G3 (ContinuousLinearMap.mul ℝ ℝ) volume := by
  funext x
  rw [MeasureTheory.convolution_def]
  simp only [newton3, ContinuousLinearMap.mul_apply', mul_comm]

/-- The Newtonian potential of a smooth compactly supported function is smooth. -/
private theorem s_lit3_1_aux_smooth (F : R3 → ℝ) (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    ContDiff ℝ ∞ (newton3 F) := by
  rw [s_lit3_1_aux_conv]
  exact hc.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hF G3_locallyIntegrable.1

/-- Partial derivatives commute with the Newtonian potential: `∂_i (G3 * F) = G3 * ∂_i F`. -/
private theorem s_lit3_1_aux_pd (F : R3 → ℝ) (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F)
    (i : Fin 3) (x : R3) : pd3 i (newton3 F) x = newton3 (pd3 i F) x := by
  have hG := G3_locallyIntegrable.1
  have h1 : ContDiff ℝ 1 F := hF.of_le (by exact_mod_cast le_top)
  have hd := hc.hasFDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℝ) h1 hG x
  unfold pd3
  rw [s_lit3_1_aux_conv, hd.fderiv, s_lit3_1_aux_conv, MeasureTheory.convolution_def,
    ContinuousLinearMap.integral_apply]
  · rw [MeasureTheory.convolution_def]
    simp only [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.mul_apply']
  · exact (hc.fderiv ℝ).convolutionExists_left _ (hF.continuous_fderiv (by simp)) hG x

/-- A partial derivative of a smooth compactly supported function is smooth and compactly
supported. -/
private theorem s_lit3_1_aux_pd_smooth (g : R3 → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (i : Fin 3) : ContDiff ℝ ∞ (pd3 i g) ∧ HasCompactSupport (pd3 i g) := by
  refine ⟨?_, ?_⟩
  · have h := (contDiff_infty_iff_fderiv.mp hg).2
    exact h.clm_apply contDiff_const
  · exact hc.fderiv_apply (𝕜 := ℝ) (e3 i)

/-- Iterated partial derivatives of a smooth compactly supported function are smooth and compactly
supported. -/
private theorem s_lit3_1_aux_iter (w : List (Fin 3)) :
    ∀ g : R3 → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ContDiff ℝ ∞ (iteratedPartialDeriv w g) ∧ HasCompactSupport (iteratedPartialDeriv w g) := by
  induction w with
  | nil => intro g hg hc; exact ⟨hg, hc⟩
  | cons i w ih =>
    intro g hg hc
    obtain ⟨h1, h2⟩ := ih g hg hc
    exact s_lit3_1_aux_pd_smooth _ h1 h2 i

/-- The Newtonian potential of a smooth compactly supported `F` is smooth, and iterated partial
derivatives commute with it. -/
theorem newton3_smooth (F : R3 → ℝ) (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    ContDiff ℝ ∞ (newton3 F) ∧
    (∀ (w : List (Fin 3)) (x : R3), iteratedPartialDeriv w (newton3 F) x =
      newton3 (iteratedPartialDeriv w F) x) := by
  refine ⟨s_lit3_1_aux_smooth F hF hc, ?_⟩
  intro w
  induction w with
  | nil => intro x; rfl
  | cons i w ih =>
    intro x
    have hfun : iteratedPartialDeriv w (newton3 F) = newton3 (iteratedPartialDeriv w F) := funext ih
    obtain ⟨h1, h2⟩ := s_lit3_1_aux_iter w F hF hc
    change pd3 i (iteratedPartialDeriv w (newton3 F)) x =
        newton3 (pd3 i (iteratedPartialDeriv w F)) x
    rw [hfun]
    exact s_lit3_1_aux_pd _ h1 h2 i x

/-- The Laplacian of a smooth function on `R^3` is the sum of its second partial derivatives. -/
theorem newton3_poisson_aux_lap (φ : R3 → ℝ) (hφ : ContDiff ℝ ∞ φ) (x : R3) :
    Δ φ x = ∑ i : Fin 3, pd3 i (pd3 i φ) x :=
  (hφ.contDiffAt.of_le ENat.LEInfty.out).coordinate_laplacian_eq_laplacian.symm

/-- The Laplacian of a test function is continuous and compactly supported. -/
private theorem newton3_poisson_aux_lapCont (φ : R3 → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    Continuous (fun x ↦ Δ φ x) ∧ HasCompactSupport (fun x ↦ Δ φ x) := by
  have hfun : (fun x ↦ Δ φ x) = fun x ↦ ∑ i : Fin 3, pd3 i (pd3 i φ) x :=
    funext fun x ↦ newton3_poisson_aux_lap φ hφ x
  rw [hfun]
  refine ⟨continuous_finsetSum _ fun i _ ↦
    (contDiff_top_partialDeriv (i := i) (contDiff_top_partialDeriv (i := i) hφ)).continuous, ?_⟩
  refine HasCompactSupport.intro hc fun x hx ↦ ?_
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  exact PDE.partialDeriv_eq_zero_of_notMem_tsupport i (fun h ↦
      hx ((PDE.tsupport_partialDeriv_subset (f := φ) i) h))

/-- Integration by parts against a smooth compactly supported function. -/
theorem newton3_poisson_aux_ibp (f g : R3 → ℝ) (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (i : Fin 3) :
    ∫ x, f x * pd3 i g x = - ∫ x, pd3 i f x * g x := by
  apply PDE.Analysis.integral_mul_partialDeriv_eq_neg <;>
      first | assumption | (apply ContDiff.of_le <;> first | assumption | simp)

/-- Moving a second partial derivative from a test function onto a smooth function under the
integral. -/
private theorem newton3_poisson_aux_ibp2 (φ g : R3 → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ)
    (hg : ContDiff ℝ ∞ g) (i : Fin 3) :
    ∫ y, g y * pd3 i (pd3 i φ) y = ∫ y, pd3 i (pd3 i g) y * φ y := by
  have h1 := newton3_poisson_aux_ibp (pd3 i φ) g (contDiff_top_partialDeriv (i := i) hφ)
    (HasCompactSupport.partialDeriv hc i) hg i
  have h2 := newton3_poisson_aux_ibp φ (pd3 i g) hφ hc (contDiff_top_partialDeriv (i := i) hg) i
  have e1 : ∫ y, g y * pd3 i (pd3 i φ) y = ∫ y, pd3 i (pd3 i φ) y * g y := by grind
  have e2 : ∫ y, pd3 i (pd3 i g) y * φ y = ∫ y, φ y * pd3 i (pd3 i g) y := by grind
  have e3' : ∫ y, pd3 i φ y * pd3 i g y = ∫ y, pd3 i g y * pd3 i φ y := by cas
  rw [e1, e2, h2]
  linarith [h1, e3']

/-- The Laplacian of the Newtonian potential is the Newtonian potential of the Laplacian. -/
private theorem newton3_poisson_aux_lapNewton (F : R3 → ℝ) (hF : ContDiff ℝ ∞ F)
    (hc : HasCompactSupport F)
    (x : R3) : Δ (newton3 F) x = ∫ y, G3 (x - y) * Δ F y := by
  obtain ⟨hsm, hcomm⟩ := newton3_smooth F hF hc
  have hs : ∀ j, ContDiff ℝ ∞ (pd3 j F) := fun j ↦ contDiff_top_partialDeriv (i := j) hF
  have hcs : ∀ j, HasCompactSupport (pd3 j F) := fun j ↦ HasCompactSupport.partialDeriv hc j
  have hs2 : ∀ j, ContDiff ℝ ∞ (pd3 j (pd3 j F)) :=
    fun j ↦ contDiff_top_partialDeriv (i := j) (hs j)
  have hc2 : ∀ j, HasCompactSupport (pd3 j (pd3 j F)) :=
    fun j ↦ HasCompactSupport.partialDeriv (hcs j) j
  have h2 : ∀ j, pd3 j (pd3 j (newton3 F)) x = newton3 (pd3 j (pd3 j F)) x := by
    intro j
    have := hcomm [j, j] x
    simpa [iteratedPartialDeriv_word_pd3] using this
  rw [newton3_poisson_aux_lap _ hsm]
  simp only [h2, newton3]
  have hint : ∀ j, Integrable (fun y ↦ G3 (x - y) * pd3 j (pd3 j F) y) := fun j ↦
    (G3_locallyIntegrable.2.2.2.2 _ (hs2 j).continuous (hc2 j) x).1
  rw [← integral_finsetSum _ (fun j _ ↦ hint j)]
  congr 1
  funext y
  rw [newton3_poisson_aux_lap F hF y, Finset.mul_sum]

/-- `Gdelta δ (x - y)` written as a power of `|y - x|² + δ²`. -/
private theorem newton3_poisson_aux_Gdelta_eq (δ : ℝ) (x y : R3) :
    Gdelta δ (x - y) = -(4 * π)⁻¹ * (‖y - x‖ ^ 2 + δ ^ 2) ^ (-(1 / 2 : ℝ)) := by
  unfold Gdelta
  rw [norm_sub_rev, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]

/-- The derivative of `y ↦ |y - a|² + δ²`. -/
private theorem newton3_poisson_aux_hasFDerivAt_s (a : R3) (δ : ℝ) (y : R3) :
    HasFDerivAt (fun y : R3 ↦ ‖y - a‖ ^ 2 + δ ^ 2) (2 • innerSL ℝ (y - a)) y := by
  have h1 : HasFDerivAt (fun y : R3 ↦ y - a) (ContinuousLinearMap.id ℝ R3) y :=
    (hasFDerivAt_id y).sub_const a
  have h2 := ((hasStrictFDerivAt_norm_sq (y - a)).hasFDerivAt.comp y h1).add_const (δ ^ 2)
  simpa using h2

/-- The inner product with a basis vector is a coordinate. -/
private theorem newton3_poisson_aux_inner_e3 (v : R3) (i : Fin 3) : (innerSL ℝ v) (e3 i) = v i := by
  simp [e3, EuclideanSpace.inner_single_right]

/-- The derivative of `y ↦ y i - a i`. -/
private theorem newton3_poisson_aux_hasFDerivAt_coord (a : R3) (i : Fin 3) (y : R3) :
    HasFDerivAt (fun y : R3 ↦ (y i : ℝ) - a i) (EuclideanSpace.proj i : R3 →L[ℝ] ℝ) y := by
  have h := ((EuclideanSpace.proj i : R3 →L[ℝ] ℝ).hasFDerivAt (x := y)).sub_const (a i)
  simpa using h

/-- The partial derivative `∂_i` of `(|y - a|² + δ²)^q (y i - a i)`. -/
private theorem newton3_poisson_aux_pd2 (a : R3) (δ q : ℝ) (hδ : δ ≠ 0) (i : Fin 3) (y : R3) :
    pd3 i (fun y : R3 ↦ (‖y - a‖ ^ 2 + δ ^ 2) ^ q * (y i - a i)) y
      = 2 * q * (‖y - a‖ ^ 2 + δ ^ 2) ^ (q - 1) * (y i - a i) ^ 2 + (‖y - a‖ ^ 2 + δ ^ 2) ^ q := by
  have hne : ‖y - a‖ ^ 2 + δ ^ 2 ≠ 0 := by positivity
  have h1 := (newton3_poisson_aux_hasFDerivAt_s a δ y).rpow_const (p := q) (Or.inl hne)
  have h2 := newton3_poisson_aux_hasFDerivAt_coord a i y
  have h : HasFDerivAt (fun y : R3 ↦ (‖y - a‖ ^ 2 + δ ^ 2) ^ q * ((y i : ℝ) - a i)) _ y := h1.mul h2
  unfold pd3
  rw [h.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat, newton3_poisson_aux_inner_e3, WithLp.ofLp_sub, Pi.sub_apply]
  have hp : (EuclideanSpace.proj i : R3 →L[ℝ] ℝ) (e3 i) = 1 := by simp [e3]
  rw [hp]
  ring

/-- For `δ ≠ 0`, `y ↦ Gdelta δ (x - y)` is smooth. -/
private theorem newton3_poisson_aux_Gdelta_contDiff (δ : ℝ) (hδ : δ ≠ 0) (x : R3) :
    ContDiff ℝ ∞ (fun y : R3 ↦ Gdelta δ (x - y)) := by
  have hfun : (fun y : R3 ↦ Gdelta δ (x - y)) =
      fun y ↦ -(4 * π)⁻¹ * (‖y - x‖ ^ 2 + δ ^ 2) ^ (-(1 / 2 : ℝ)) :=
    funext fun y ↦ newton3_poisson_aux_Gdelta_eq δ x y
  rw [hfun]
  have hs : ContDiff ℝ ∞ (fun y : R3 ↦ ‖y - x‖ ^ 2 + δ ^ 2) :=
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).add contDiff_const
  exact contDiff_const.mul (hs.rpow_const_of_ne fun y ↦ by positivity)

/-- The first partial derivatives of the regularised kernel. -/
private theorem newton3_poisson_aux_pdG (δ : ℝ) (hδ : δ ≠ 0) (x : R3) (i : Fin 3) :
    pd3 i (fun y : R3 ↦ Gdelta δ (x - y)) =
      fun y ↦ (4 * π)⁻¹ * ((‖y - x‖ ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ)) * (y i - x i)) := by
  funext y
  have hfun : (fun y : R3 ↦ Gdelta δ (x - y)) =
      fun y ↦ -(4 * π)⁻¹ * (‖y - x‖ ^ 2 + δ ^ 2) ^ (-(1 / 2 : ℝ)) :=
    funext fun y ↦ newton3_poisson_aux_Gdelta_eq δ x y
  rw [hfun]
  have hne : ‖y - x‖ ^ 2 + δ ^ 2 ≠ 0 := by positivity
  have h := ((newton3_poisson_aux_hasFDerivAt_s x δ y).rpow_const (p := -(1 / 2 : ℝ))
    (Or.inl hne)).const_mul (-(4 * π)⁻¹)
  unfold pd3
  rw [h.fderiv, smul_apply, smul_apply,
    smul_apply, newton3_poisson_aux_inner_e3]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, WithLp.ofLp_sub, Pi.sub_apply]
  have he : (-(1 / 2 : ℝ)) - 1 = -(3 / 2 : ℝ) := by norm_num
  rw [he]
  ring

/-- The pure second partial derivatives of the regularised kernel. -/
private theorem newton3_poisson_aux_pd2G (δ : ℝ) (hδ : δ ≠ 0) (x : R3) (i : Fin 3) (y : R3) :
    pd3 i (pd3 i (fun y : R3 ↦ Gdelta δ (x - y))) y =
      (4 * π)⁻¹ * (2 * (-(3 / 2 : ℝ)) * (‖y - x‖ ^ 2 + δ ^ 2) ^ (-(5 / 2 : ℝ)) * (y i - x i) ^ 2
        + (‖y - x‖ ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ))) := by
  rw [newton3_poisson_aux_pdG δ hδ x i]
  have hd : DifferentiableAt ℝ (fun y : R3 ↦
      (‖y - x‖ ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ)) * (y i - x i)) y := by
    have hne : ‖y - x‖ ^ 2 + δ ^ 2 ≠ 0 := by positivity
    exact (((newton3_poisson_aux_hasFDerivAt_s x δ y).rpow_const (p := -(3 / 2 : ℝ))
      (Or.inl hne)).mul (newton3_poisson_aux_hasFDerivAt_coord x i y)).differentiableAt
  unfold pd3
  rw [fderiv_const_mul hd, smul_apply, smul_eq_mul]
  have h2 := newton3_poisson_aux_pd2 x δ (-(3 / 2 : ℝ)) hδ i y
  unfold pd3 at h2
  rw [h2]
  have he : (-(3 / 2 : ℝ)) - 1 = -(5 / 2 : ℝ) := by norm_num
  rw [he]

/-- The Laplacian of the regularised kernel is the bump `3 δ² (4π)⁻¹ (|y - x|² + δ²)^(-5/2)`. -/
private theorem newton3_poisson_aux_lapG (δ : ℝ) (hδ : δ ≠ 0) (x y : R3) :
    ∑ i : Fin 3, pd3 i (pd3 i (fun y : R3 ↦ Gdelta δ (x - y))) y =
      3 * δ ^ 2 * (4 * π)⁻¹ * (‖y - x‖ ^ 2 + δ ^ 2) ^ (-(5 / 2 : ℝ)) := by
  simp only [newton3_poisson_aux_pd2G δ hδ x]
  have hn : ‖y - x‖ ^ 2 = ∑ i : Fin 3, (y i - x i) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp
  have hne : ‖y - x‖ ^ 2 + δ ^ 2 ≠ 0 := by positivity
  have h35 : (‖y - x‖ ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ)) =
      (‖y - x‖ ^ 2 + δ ^ 2) ^ (-(5 / 2 : ℝ)) * (‖y - x‖ ^ 2 + δ ^ 2) := by
    rw [← Real.rpow_add_one hne]
    norm_num
  rw [h35]
  simp only [Fin.sum_univ_three] at hn ⊢
  rw [hn]
  ring

/-- Green's identity for the regularised kernel: pairing it with `Δφ` is pairing the bump with
`φ`. -/
private theorem newton3_poisson_aux_green (δ : ℝ) (hδ : δ ≠ 0) (φ : R3 → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (x : R3) :
    ∫ y, Gdelta δ (x - y) * Δ φ y =
      ∫ y, (3 * δ ^ 2 * (4 * π)⁻¹ * (‖y - x‖ ^ 2 + δ ^ 2) ^ (-(5 / 2 : ℝ))) * φ y := by
  have hg := newton3_poisson_aux_Gdelta_contDiff δ hδ x
  have hs : ∀ j, ContDiff ℝ ∞ (pd3 j φ) := fun j ↦ contDiff_top_partialDeriv (i := j) hφ
  have hcs : ∀ j, HasCompactSupport (pd3 j φ) := fun j ↦ HasCompactSupport.partialDeriv hc j
  have hs2 : ∀ j, ContDiff ℝ ∞ (pd3 j (pd3 j φ)) :=
    fun j ↦ contDiff_top_partialDeriv (i := j) (hs j)
  have hc2 : ∀ j, HasCompactSupport (pd3 j (pd3 j φ)) :=
    fun j ↦ HasCompactSupport.partialDeriv (hcs j) j
  have hint : ∀ j, Integrable (fun y ↦ Gdelta δ (x - y) * pd3 j (pd3 j φ) y) := fun j ↦
    (hg.continuous.mul (hs2 j).continuous).integrable_of_hasCompactSupport (hc2 j).mul_left
  have hint2 : ∀ j, Integrable (fun y ↦ pd3 j (pd3 j (fun y ↦ Gdelta δ (x - y))) y * φ y) := fun j ↦
    ((contDiff_top_partialDeriv (i := j) (contDiff_top_partialDeriv (i := j) hg)).continuous.mul
      hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  calc ∫ y, Gdelta δ (x - y) * Δ φ y
      = ∫ y, ∑ j : Fin 3, Gdelta δ (x - y) * pd3 j (pd3 j φ) y := by
        congr 1; funext y; rw [newton3_poisson_aux_lap φ hφ y, Finset.mul_sum]
    _ = ∑ j : Fin 3, ∫ y, Gdelta δ (x - y) * pd3 j (pd3 j φ) y :=
        integral_finsetSum _ (fun j _ ↦ hint j)
    _ = ∑ j : Fin 3, ∫ y, pd3 j (pd3 j (fun y ↦ Gdelta δ (x - y))) y * φ y := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact newton3_poisson_aux_ibp2 φ _ hφ hc hg j
    _ = ∫ y, ∑ j : Fin 3, pd3 j (pd3 j (fun y ↦ Gdelta δ (x - y))) y * φ y :=
        (integral_finsetSum _ (fun j _ ↦ hint2 j)).symm
    _ = _ := by
        congr 1; funext y; rw [← Finset.sum_mul, newton3_poisson_aux_lapG δ hδ x y]

/-- `|G3 z| = (4π)⁻¹ |z|⁻¹`. -/
private theorem newton3_poisson_aux_abs_G3 (z : R3) : |G3 z| = (4 * π)⁻¹ * ‖z‖⁻¹ := by
  unfold G3
  rw [abs_neg, mul_inv, abs_of_nonneg (by positivity)]

/-- The regularised kernel is dominated by the Newtonian kernel away from 0. -/
private theorem newton3_poisson_aux_abs_Gdelta_le (δ : ℝ) (z : R3) (hz : z ≠ 0) :
    |Gdelta δ z| ≤ |G3 z| := by
  rw [newton3_poisson_aux_abs_G3]
  unfold Gdelta
  rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (4 * π)⁻¹),
    abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
  calc ((‖z‖ ^ 2 + δ ^ 2)⁻¹) ^ (1 / 2 : ℝ) ≤ ((‖z‖ ^ 2)⁻¹) ^ (1 / 2 : ℝ) := by
        apply Real.rpow_le_rpow (by positivity)
        · exact inv_anti₀ (by positivity) (le_add_of_nonneg_right (sq_nonneg δ))
        · norm_num
    _ = ‖z‖⁻¹ := by cas

/-- `Gdelta δ z → G3 z` as `δ → 0`, for `z ≠ 0`. -/
private theorem newton3_poisson_aux_Gdelta_tendsto (z : R3) (hz : z ≠ 0) :
    Tendsto (fun δ : ℝ ↦ Gdelta δ z) (𝓝 0) (𝓝 (G3 z)) := by
  have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hcont : Continuous (fun δ : ℝ ↦ Gdelta δ z) := by
    unfold Gdelta
    refine continuous_const.mul ?_
    refine Continuous.rpow_const ?_ (fun δ ↦ Or.inr (by norm_num))
    exact (continuous_const.add (continuous_pow 2)).inv₀
      (fun δ ↦ (add_pos_of_pos_of_nonneg (pow_pos hz' 2) (sq_nonneg δ)).ne')
  have h0 : Gdelta 0 z = G3 z := by
    unfold Gdelta G3
    have h1 : ((‖z‖ ^ 2 + (0 : ℝ) ^ 2)⁻¹) ^ (1 / 2 : ℝ) = ‖z‖⁻¹ := by
      rw [zero_pow two_ne_zero, add_zero, Real.inv_rpow (by positivity),
        show (1 / 2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num,
          Real.pow_rpow_inv_natCast hz'.le two_ne_zero]
    rw [h1]
    ring
  rw [← h0]
  exact hcont.tendsto 0

/-- Convolutions with the regularised kernel converge to the Newtonian potential as `δ → 0⁺`, for
continuous compactly supported `h`. -/
private theorem newton3_poisson_aux_tendsto_G (h : R3 → ℝ) (hh : Continuous h)
    (hhc : HasCompactSupport h) (x : R3) :
    Tendsto (fun δ : ℝ ↦ ∫ y, Gdelta δ (x - y) * h y) (𝓝[>] 0) (𝓝 (∫ y, G3 (x - y) * h y)) := by
  have hb0 : Integrable (fun y ↦ G3 (x - y) * |h y|) :=
    (G3_locallyIntegrable.2.2.2.2 (fun y ↦ |h y|) (continuous_abs.comp hh) hhc.abs x).1
  have hbound : Integrable (fun y ↦ ‖G3 (x - y) * |h y|‖) := hb0.norm
  have hdom : ∀ δ : ℝ, ∀ y : R3, y ≠ x → ‖Gdelta δ (x - y) * h y‖ ≤ ‖G3 (x - y) * |h y|‖ := by
    intro δ y hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_abs]
    exact mul_le_mul_of_nonneg_right
      (newton3_poisson_aux_abs_Gdelta_le δ (x - y) (sub_ne_zero.mpr hy.symm)) (abs_nonneg _)
  have hmeas : ∀ δ : ℝ, δ ≠ 0 →
      AEStronglyMeasurable (fun y : R3 ↦ Gdelta δ (x - y) * h y) volume :=
    fun δ hδ ↦ ((newton3_poisson_aux_Gdelta_contDiff δ hδ x).continuous.mul hh).aestronglyMeasurable
  have hae : ∀ᵐ y ∂(volume : Measure R3), y ≠ x := by
    rw [ae_iff]
    simp
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖G3 (x - y) * |h y|‖) ?_ ?_
    hbound ?_
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact hmeas δ (ne_of_gt hδ)
  · refine Eventually.of_forall fun δ ↦ ?_
    filter_upwards [hae] with y hy
    exact hdom δ y hy
  · filter_upwards [hae] with y hy
    exact ((newton3_poisson_aux_Gdelta_tendsto (x - y) (sub_ne_zero.mpr hy.symm)).mono_left
      nhdsWithin_le_nhds).mul_const _

/-- The change of variables `y = x - δ w` in the pairing with the bump. -/
private theorem newton3_poisson_aux_subst (δ : ℝ) (hδ : 0 < δ) (φ : R3 → ℝ) (x : R3) :
    ∫ y, (3 * δ ^ 2 * (4 * π)⁻¹ * (‖y - x‖ ^ 2 + δ ^ 2) ^ (-(5 / 2 : ℝ))) * φ y =
      ∫ w, (3 * (4 * π)⁻¹ * (‖w‖ ^ 2 + 1) ^ (-(5 / 2 : ℝ))) * φ (x - δ • w) := by
  have h1 := integral_sub_left_eq_self
    (fun y ↦ (3 * δ ^ 2 * (4 * π)⁻¹ * (‖y - x‖ ^ 2 + δ ^ 2) ^ (-(5 / 2 : ℝ))) * φ y) volume x
  rw [← h1]
  simp only [sub_sub_cancel_left, norm_neg]
  have h2 := Measure.integral_comp_smul_of_nonneg volume
    (fun z : R3 ↦ (3 * δ ^ 2 * (4 * π)⁻¹ * (‖z‖ ^ 2 + δ ^ 2) ^ (-(5 / 2 : ℝ))) * φ (x - z)) δ
    (hR := hδ.le)
  have hfin : Module.finrank ℝ R3 = 3 := by simp
  rw [hfin] at h2
  have h3 : ∫ z : R3, (3 * δ ^ 2 * (4 * π)⁻¹ * (‖z‖ ^ 2 + δ ^ 2) ^ (-(5 / 2 : ℝ))) * φ (x - z) =
      δ ^ 3 * ∫ w : R3, (3 * δ ^ 2 * (4 * π)⁻¹ * (‖δ • w‖ ^ 2 + δ ^ 2) ^ (-(5 / 2 : ℝ))) *
        φ (x - δ • w) := by
    rw [h2, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hδ.ne'), one_mul]
  rw [h3, ← integral_const_mul]
  congr 1
  funext w
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
  have h4 : (δ * ‖w‖) ^ 2 + δ ^ 2 = δ ^ 2 * (‖w‖ ^ 2 + 1) := by ring
  rw [h4, Real.mul_rpow (by positivity) (by positivity)]
  have h5 : (δ ^ 2) ^ (-(5 / 2 : ℝ)) = (δ ^ 5)⁻¹ := by cas
  rw [h5]
  field_simp

/-- `∫₀^∞ s² (s² + 1)^(-5/2) ds = 1/3`. -/
private theorem newton3_poisson_aux_radial :
    ∫ y in Ioi (0 : ℝ), y ^ 2 * (y ^ 2 + 1) ^ (-(5 / 2 : ℝ)) = 1 / 3 := by
  have key := integral_Ioi_of_hasDerivAt_of_nonneg (a := 0)
    (g := fun y : ℝ ↦ y ^ 3 * (y ^ 2 + 1) ^ (-(3 / 2 : ℝ)) / 3)
    (g' := fun y ↦ y ^ 2 * (y ^ 2 + 1) ^ (-(5 / 2 : ℝ))) (l := 1 / 3) ?_ ?_ ?_ ?_
  · rw [key]; norm_num
  · refine Continuous.continuousWithinAt ?_
    refine Continuous.div_const (Continuous.mul (continuous_pow 3) ?_) _
    exact Continuous.rpow_const (by fun_prop) fun y ↦ Or.inl (by positivity)
  · intro y _
    have hne : y ^ 2 + 1 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 + 1) (2 * y) y := by cas
    have h2 := h1.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hne)
    have h3 : HasDerivAt (fun y : ℝ ↦ y ^ 3 * (y ^ 2 + 1) ^ (-(3 / 2 : ℝ)) / 3) _ y :=
      ((hasDerivAt_pow 3 y).mul h2).div_const 3
    refine h3.congr_deriv ?_
    have h35 : (y ^ 2 + 1) ^ (-(3 / 2 : ℝ)) = (y ^ 2 + 1) ^ (-(5 / 2 : ℝ)) * (y ^ 2 + 1) := by
      rw [← Real.rpow_add_one hne]; norm_num
    rw [show (-(3 / 2 : ℝ)) - 1 = -(5 / 2 : ℝ) by norm_num, h35]
    push_cast
    ring
  · intro y _; positivity
  · have hlim1 : Tendsto (fun y : ℝ ↦ (y ^ 2 + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero))
    have hlim2 : Tendsto (fun y : ℝ ↦ 1 - (y ^ 2 + 1)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim1
    have hlim3 : Tendsto (fun y : ℝ ↦ (1 - (y ^ 2 + 1)⁻¹) ^ (3 / 2 : ℝ) / 3) atTop (𝓝 (1 / 3)) := by
      have hc : ContinuousAt (fun t : ℝ ↦ t ^ (3 / 2 : ℝ)) 1 :=
        Real.continuousAt_rpow_const 1 (3 / 2) (Or.inl one_ne_zero)
      have := (hc.tendsto.comp hlim2).div_const 3
      simpa using this
    refine hlim3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    have hne : y ^ 2 + 1 ≠ 0 := by positivity
    have e1 : 1 - (y ^ 2 + 1)⁻¹ = y ^ 2 / (y ^ 2 + 1) := by field_simp; ring
    have e2 : (y ^ 2 / (y ^ 2 + 1)) ^ (3 / 2 : ℝ) = y ^ 3 * (y ^ 2 + 1) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity),
        div_eq_mul_inv, ← Real.rpow_natCast y 2, ← Real.rpow_mul hy.le,
        show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [e1, e2]

/-- The bump `3 (4π)⁻¹ (|w|² + 1)^(-5/2)` has total mass 1 on `R^3`. -/
private theorem newton3_poisson_aux_mass :
    ∫ w : R3, 3 * (4 * π)⁻¹ * (‖w‖ ^ 2 + 1) ^ (-(5 / 2 : ℝ)) = 1 := by
  have h := integral_fun_norm_addHaar (volume : Measure R3)
    (fun r : ℝ ↦ (r ^ 2 + 1) ^ (-(5 / 2 : ℝ)))
  have hfin : Module.finrank ℝ R3 = 3 := by simp
  have hball : (volume : Measure R3).real (ball 0 1) = π * 4 / 3 := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_three]
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
      ENNReal.toReal_ofReal (by positivity)]
    ring
  rw [integral_const_mul, h, hfin, hball]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  norm_num
  rw [newton3_poisson_aux_radial]
  field_simp

/-- The bump concentrates at `x`: the pairing with `φ (x - δ w)` tends to `φ x` as `δ → 0`. -/
private theorem newton3_poisson_aux_tendsto_rho (φ : R3 → ℝ) (hφc : Continuous φ)
    (hc : HasCompactSupport φ) (x : R3) :
    Tendsto (fun δ : ℝ ↦ ∫ w, (3 * (4 * π)⁻¹ * (‖w‖ ^ 2 + 1) ^ (-(5 / 2 : ℝ))) * φ (x - δ • w))
      (𝓝 0) (𝓝 (φ x)) := by
  obtain ⟨C, hC⟩ := hφc.bounded_above_of_compact_support hc
  have hρc : Continuous (fun w : R3 ↦ 3 * (4 * π)⁻¹ * (‖w‖ ^ 2 + 1) ^ (-(5 / 2 : ℝ))) :=
    continuous_const.mul (Continuous.rpow_const (f := fun w : R3 ↦ ‖w‖ ^ 2 + 1) (by fun_prop)
      fun w ↦ Or.inl (by positivity))
  have hρ : Integrable (fun w : R3 ↦ 3 * (4 * π)⁻¹ * (‖w‖ ^ 2 + 1) ^ (-(5 / 2 : ℝ))) := by
    have h5 : (Module.finrank ℝ R3 : ℝ) < 5 := by simp; norm_num
    have := (integrable_rpow_neg_one_add_norm_sq (E := R3) (μ := volume) h5).const_mul
      (3 * (4 * π)⁻¹)
    refine this.congr (Eventually.of_forall fun w ↦ ?_)
    simp only
    rw [add_comm, show (-5 / 2 : ℝ) = -(5 / 2 : ℝ) by norm_num]
  have hlim : φ x = ∫ w : R3, (3 * (4 * π)⁻¹ * (‖w‖ ^ 2 + 1) ^ (-(5 / 2 : ℝ))) * φ x := by
    rw [integral_mul_const, newton3_poisson_aux_mass, one_mul]
  rw [hlim]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun w ↦ ‖3 * (4 * π)⁻¹ * (‖w‖ ^ 2 + 1) ^ (-(5 / 2 : ℝ))‖ * C) ?_ ?_ (hρ.norm.mul_const C) ?_
  · refine Eventually.of_forall fun δ ↦ ?_
    have hcw : Continuous (fun w : R3 ↦ φ (x - δ • w)) := hφc.comp (by fun_prop)
    exact (hρc.mul hcw).aestronglyMeasurable
  · exact Eventually.of_forall fun δ ↦ Eventually.of_forall fun w ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  · refine Eventually.of_forall fun w ↦ ?_
    refine Tendsto.const_mul _ ?_
    have hcd : Continuous (fun δ : ℝ ↦ φ (x - δ • w)) := hφc.comp (by fun_prop)
    simpa using hcd.tendsto 0

/-- `∫ G3 (x - y) Δφ(y) dy = φ x` for every test function `φ`. -/
private theorem newton3_poisson_aux_pairing (φ : R3 → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (x : R3) :
    ∫ y, G3 (x - y) * Δ φ y = φ x := by
  obtain ⟨hΔc, hΔs⟩ := newton3_poisson_aux_lapCont φ hφ hc
  have h1 := newton3_poisson_aux_tendsto_G (fun y ↦ Δ φ y) hΔc hΔs x
  have h2 : Tendsto (fun δ : ℝ ↦ ∫ y, Gdelta δ (x - y) * Δ φ y) (𝓝[>] 0) (𝓝 (φ x)) := by
    have h3 := (newton3_poisson_aux_tendsto_rho φ hφ.continuous hc x).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    rw [← newton3_poisson_aux_subst δ hδ φ x, newton3_poisson_aux_green δ (ne_of_gt hδ) φ hφ hc x]
  exact tendsto_nhds_unique h1 h2

/-- The Poisson equation `Δ (G3 * F) = F` for smooth compactly supported `F`. -/
theorem newton3_poisson (F : R3 → ℝ) (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    ∀ x, Δ (newton3 F) x = F x := by
  intro x
  rw [newton3_poisson_aux_lapNewton F hF hc x]
  exact newton3_poisson_aux_pairing F hF hc x

/-- The line derivative of `y ↦ (|x - y|² + δ²)^(-1/2)` along a basis vector. -/
private theorem s_lit3_4_aux1 (δ : ℝ) (hδ : 0 < δ) (x y : R3) (i : Fin 3) :
    HasLineDerivAt ℝ (fun y : R3 ↦ (Real.sqrt (‖x - y‖ ^ 2 + δ ^ 2))⁻¹)
      ((Real.sqrt (‖x - y‖ ^ 2 + δ ^ 2))⁻¹ ^ 3 * (x - y) i) y (e3 i) := by
  unfold HasLineDerivAt
  have h1 : HasDerivAt (fun t : ℝ ↦ x - (y + t • e3 i)) (-(e3 i)) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const (e3 i)).const_add y
    simpa using this.const_sub x
  have h2 := h1.norm_sq
  have h3 : HasDerivAt (fun t : ℝ ↦ ‖x - (y + t • e3 i)‖ ^ 2 + δ ^ 2)
      (2 * inner ℝ (x - (y + (0 : ℝ) • e3 i)) (-(e3 i))) 0 := by
    simpa using h2.add_const (δ ^ 2)
  have hpos : ‖x - (y + (0 : ℝ) • e3 i)‖ ^ 2 + δ ^ 2 ≠ 0 := by positivity
  have h4 := (h3.sqrt hpos).inv (by positivity)
  simp only [zero_smul, add_zero] at h4
  refine h4.congr_deriv ?_
  have hin : inner ℝ (x - y) (-(e3 i)) = -((x - y) i) := by
    rw [inner_neg_right]; simp [e3, EuclideanSpace.inner_single_right]
  rw [hin]
  field_simp

/-- Integration by parts with the regularised kernel `(|x - y|² + δ²)^(-1/2)`. -/
private theorem s_lit3_4_aux2 (F : R3 → ℝ) (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F)
    (δ : ℝ) (hδ : 0 < δ) (x : R3) (i : Fin 3) :
    ∫ y, (Real.sqrt (‖x - y‖ ^ 2 + δ ^ 2))⁻¹ * pd3 i F y =
      -∫ y, ((Real.sqrt (‖x - y‖ ^ 2 + δ ^ 2))⁻¹ ^ 3 * (x - y) i) * F y := by
  have hsc : Continuous fun y : R3 ↦ (Real.sqrt (‖x - y‖ ^ 2 + δ ^ 2))⁻¹ := by
    have h0 : Continuous fun y : R3 ↦ Real.sqrt (‖x - y‖ ^ 2 + δ ^ 2) := by fun_prop
    exact h0.inv₀ (fun y ↦ (Real.sqrt_pos.2 (by positivity)).ne')
  have hf'c : Continuous fun y : R3 ↦ (Real.sqrt (‖x - y‖ ^ 2 + δ ^ 2))⁻¹ ^ 3 * (x - y) i := by
    fun_prop
  have hFc : Continuous F := hF.continuous
  have hdF : Differentiable ℝ F := hF.differentiable (by simp)
  have hpdc : Continuous (pd3 i F) := by
    unfold pd3; exact (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  have hpdcs : HasCompactSupport (pd3 i F) := by
    unfold pd3; exact hc.fderiv_apply (𝕜 := ℝ) (e3 i)
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (μ := (volume : Measure R3))
    (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := fun y : R3 ↦ (Real.sqrt (‖x - y‖ ^ 2 + δ ^ 2))⁻¹)
    (f' := fun y : R3 ↦ (Real.sqrt (‖x - y‖ ^ 2 + δ ^ 2))⁻¹ ^ 3 * (x - y) i)
    (g := F) (g' := pd3 i F) (v := e3 i) ?_ ?_ ?_ ?_ ?_
  · simpa using h
  · exact ((hf'c.mul hFc).integrable_of_hasCompactSupport (hc.mul_left))
  · exact ((hsc.mul hpdc).integrable_of_hasCompactSupport (hpdcs.mul_left))
  · exact ((hsc.mul hFc).integrable_of_hasCompactSupport (hc.mul_left))
  · intro y _; exact s_lit3_4_aux1 δ hδ x y i
  · intro y _; exact (hdF y).hasFDerivAt.hasLineDerivAt (e3 i)

/-- The gradient of the Newtonian potential is the convolution with `gradG3`. -/
theorem newton3_kernel_deriv (F : R3 → ℝ) (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    ∀ (i : Fin 3) (x : R3), pd3 i (newton3 F) x = ∫ y, gradG3 (x - y) i * F y := by
  intro i x
  have hπ : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hFc : Continuous F := hF.continuous
  have hpdc : Continuous (pd3 i F) := by
    unfold pd3; exact (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  have hpdcs : HasCompactSupport (pd3 i F) := by
    unfold pd3; exact hc.fderiv_apply (𝕜 := ℝ) (e3 i)
  have h0 : pd3 i (newton3 F) x = ∫ y, G3 (x - y) * pd3 i F y := by
    have := (newton3_smooth F hF hc).2 [i] x
    simpa [iteratedPartialDeriv_word_pd3, newton3] using this
  have hIG : Integrable (fun y ↦ G3 (x - y) * pd3 i F y) :=
    (G3_locallyIntegrable.2.2.2.2 (pd3 i F) hpdc hpdcs x).1
  have hIgrad : Integrable (fun y ↦ gradG3 (x - y) i * F y) :=
    ((G3_locallyIntegrable.2.2.2.2 F hFc hc x).2 i)
  have hae : ∀ᵐ y ∂(volume : Measure R3), y ≠ x := by
    have h1 : (volume : Measure R3) {x} = 0 := measure_singleton x
    rw [← compl_mem_ae_iff] at h1
    filter_upwards [h1] with y hy
    simpa using hy
  set d : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) with hd
  have hdpos : ∀ n, 0 < d n := fun n ↦ by rw [hd]; positivity
  have hdlim : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hsqlim : ∀ y, y ≠ x → Tendsto (fun n ↦ (Real.sqrt (‖x - y‖ ^ 2 + d n ^ 2))⁻¹) atTop
      (𝓝 ‖x - y‖⁻¹) := by
    intro y hy
    have hz : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (Ne.symm hy))
    have h1 : Tendsto (fun n ↦ ‖x - y‖ ^ 2 + d n ^ 2) atTop (𝓝 (‖x - y‖ ^ 2 + 0 ^ 2)) :=
      tendsto_const_nhds.add (hdlim.pow 2)
    have h2 := h1.sqrt
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg _)] at h2
    exact h2.inv₀ hz
  have hsqle : ∀ n y, y ≠ x → (Real.sqrt (‖x - y‖ ^ 2 + d n ^ 2))⁻¹ ≤ ‖x - y‖⁻¹ := by
    intro n y hy
    have hz : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hy))
    apply inv_anti₀ hz
    calc ‖x - y‖ = Real.sqrt (‖x - y‖ ^ 2) := (Real.sqrt_sq hz.le).symm
      _ ≤ Real.sqrt (‖x - y‖ ^ 2 + d n ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (d n)])
  have hL : Tendsto (fun n ↦ ∫ y, (Real.sqrt (‖x - y‖ ^ 2 + d n ^ 2))⁻¹ * pd3 i F y) atTop
      (𝓝 (∫ y, ‖x - y‖⁻¹ * pd3 i F y)) := by
    refine tendsto_integral_of_dominated_convergence (fun y ↦ (4 * π) * ‖G3 (x - y) * pd3 i F y‖)
      ?_ (hIG.norm.const_mul _) ?_ ?_
    · intro n
      have h0 : Continuous fun y : R3 ↦ Real.sqrt (‖x - y‖ ^ 2 + d n ^ 2) := by fun_prop
      exact ((h0.inv₀ (fun y ↦ (Real.sqrt_pos.2 (by positivity)).ne')).mul
          hpdc).aestronglyMeasurable
    · intro n
      filter_upwards [hae] with y hy
      have hz : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hy))
      have hs : 0 < Real.sqrt (‖x - y‖ ^ 2 + d n ^ 2) := Real.sqrt_pos.2 (by positivity)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hs), norm_mul, Real.norm_eq_abs,
        Real.norm_eq_abs, G3]
      have : (4 * π) * (|-(4 * π * ‖x - y‖)⁻¹| * |pd3 i F y|) = ‖x - y‖⁻¹ * |pd3 i F y| := by
        rw [abs_neg, abs_of_pos (by positivity)]
        field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_right (hsqle n y hy) (abs_nonneg _)
    · filter_upwards [hae] with y hy
      exact (hsqlim y hy).mul_const _
  have hR : Tendsto (fun n ↦ ∫ y, ((Real.sqrt (‖x - y‖ ^ 2 + d n ^ 2))⁻¹ ^ 3 * (x - y) i) * F y)
      atTop (𝓝 (∫ y, (‖x - y‖⁻¹ ^ 3 * (x - y) i) * F y)) := by
    refine tendsto_integral_of_dominated_convergence (fun y ↦ (4 * π) * ‖gradG3 (x - y) i * F y‖)
      ?_ (hIgrad.norm.const_mul _) ?_ ?_
    · intro n
      have h0 : Continuous fun y : R3 ↦ Real.sqrt (‖x - y‖ ^ 2 + d n ^ 2) := by fun_prop
      have h1 : Continuous fun y : R3 ↦ (Real.sqrt (‖x - y‖ ^ 2 + d n ^ 2))⁻¹ :=
        h0.inv₀ (fun y ↦ (Real.sqrt_pos.2 (by positivity)).ne')
      have h2 : Continuous fun y : R3 ↦ (x - y) i := by fun_prop
      exact (((h1.pow 3).mul h2).mul hFc).aestronglyMeasurable
    · intro n
      filter_upwards [hae] with y hy
      have hz : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hy))
      have hs : 0 < Real.sqrt (‖x - y‖ ^ 2 + d n ^ 2) := Real.sqrt_pos.2 (by positivity)
      have hg : gradG3 (x - y) i = ((4 * π)⁻¹ * (‖x - y‖ ^ 3)⁻¹) * (x - y) i := by rfl
      have eqL : ‖(Real.sqrt (‖x - y‖ ^ 2 + d n ^ 2))⁻¹ ^ 3 * (x - y) i * F y‖ =
          (Real.sqrt (‖x - y‖ ^ 2 + d n ^ 2))⁻¹ ^ 3 * (|(x - y) i| * |F y|) := by cas
      have eqR : (4 * π) * ‖gradG3 (x - y) i * F y‖ = ‖x - y‖⁻¹ ^ 3 * (|(x - y) i| * |F y|) := by
        rw [hg]
        simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_inv, abs_norm, abs_of_pos Real.pi_pos,
          Nat.abs_ofNat, inv_pow]
        field_simp
      rw [eqL, eqR]
      have h3 : (Real.sqrt (‖x - y‖ ^ 2 + d n ^ 2))⁻¹ ^ 3 ≤ ‖x - y‖⁻¹ ^ 3 :=
        pow_le_pow_left₀ (inv_pos.2 hs).le (hsqle n y hy) 3
      exact mul_le_mul_of_nonneg_right h3 (by positivity)
    · filter_upwards [hae] with y hy
      exact (((hsqlim y hy).pow 3).mul_const _).mul_const _
  have hRneg := hR.neg
  have heq : (fun n ↦ ∫ y, (Real.sqrt (‖x - y‖ ^ 2 + d n ^ 2))⁻¹ * pd3 i F y) =
      fun n ↦ -∫ y, ((Real.sqrt (‖x - y‖ ^ 2 + d n ^ 2))⁻¹ ^ 3 * (x - y) i) * F y := by
    funext n; exact s_lit3_4_aux2 F hF hc (d n) (hdpos n) x i
  rw [heq] at hL
  have hlim : ∫ y, ‖x - y‖⁻¹ * pd3 i F y = -∫ y, (‖x - y‖⁻¹ ^ 3 * (x - y) i) * F y :=
    tendsto_nhds_unique hL hRneg
  rw [h0]
  have e1 : (fun y ↦ G3 (x - y) * pd3 i F y) = fun y ↦ -(4 * π)⁻¹ * (‖x - y‖⁻¹ * pd3 i F y) := by
    funext y; simp only [G3, mul_inv_rev]; ring
  have e2 : (fun y ↦ gradG3 (x - y) i * F y) =
      fun y ↦ (4 * π)⁻¹ * ((‖x - y‖⁻¹ ^ 3 * (x - y) i) * F y) := by
    funext y; simp [gradG3, inv_pow]; ring
  rw [e1, e2, integral_const_mul, integral_const_mul, hlim]
  ring

/-- `(4π)⁻¹ ≤ 1`. -/
private theorem s_lit3_1_auxD_pi : (4 * π)⁻¹ ≤ (1 : ℝ) :=
  inv_le_one_of_one_le₀ (by nlinarith [Real.pi_gt_three])

/-- `|G3 z| ≤ |z|⁻¹`. -/
private theorem s_lit3_1_auxD_G3_le (z : R3) : |G3 z| ≤ ‖z‖⁻¹ := by
  have h : |G3 z| = (4 * π)⁻¹ * ‖z‖⁻¹ := by
    simp only [G3, abs_neg, mul_inv, abs_mul, abs_inv, abs_of_pos (show (0 : ℝ) < 4 by norm_num),
      abs_of_pos Real.pi_pos, abs_norm]
  rw [h]
  calc (4 * π)⁻¹ * ‖z‖⁻¹ ≤ 1 * ‖z‖⁻¹ := by gcongr; exact s_lit3_1_auxD_pi
    _ = ‖z‖⁻¹ := one_mul _

/-- `|gradG3 z| ≤ |z|⁻²`. -/
private theorem s_lit3_1_auxD_grad_le (z : R3) : ‖gradG3 z‖ ≤ (‖z‖ ^ 2)⁻¹ := by
  by_cases hz : z = 0
  · subst hz; simp [gradG3]
  unfold gradG3
  rw [norm_smul, norm_mul, norm_inv, norm_inv, norm_pow, norm_norm,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * π)]
  calc (4 * π)⁻¹ * (‖z‖ ^ 3)⁻¹ * ‖z‖ ≤ 1 * (‖z‖ ^ 3)⁻¹ * ‖z‖ := by
        gcongr; exact s_lit3_1_auxD_pi
    _ = (‖z‖ ^ 2)⁻¹ := by field_simp

/-- Outside the ball of radius `r`, `gradG3` is Lipschitz with constant `4 / r³`. -/
private theorem s_lit3_1_auxD_lip (a b : R3) (r : ℝ) (hr : 0 < r) (ha : r ≤ ‖a‖) (hb : r ≤ ‖b‖) :
    ‖gradG3 a - gradG3 b‖ ≤ 4 * ‖a - b‖ / r ^ 3 := by
  have hpa : 0 < ‖a‖ := hr.trans_le ha
  have hpb : 0 < ‖b‖ := hr.trans_le hb
  have hr3 : 0 < r ^ 3 := by positivity
  have hdec : gradG3 a - gradG3 b =
      (4 * π)⁻¹ • ((‖a‖ ^ 3)⁻¹ • (a - b) + ((‖a‖ ^ 3)⁻¹ - (‖b‖ ^ 3)⁻¹) • b) := by
    simp only [gradG3, smul_sub, sub_smul, smul_add, smul_smul]
    abel
  have key : |(‖a‖ ^ 3)⁻¹ - (‖b‖ ^ 3)⁻¹| * ‖b‖ ≤ 3 * ‖a - b‖ / r ^ 3 := by
    have hpq : |‖a‖ - ‖b‖| ≤ ‖a - b‖ := abs_norm_sub_norm_le a b
    have e : ((‖a‖ ^ 3)⁻¹ - (‖b‖ ^ 3)⁻¹) * ‖b‖ =
        (‖b‖ - ‖a‖) * (1 / ‖a‖ ^ 3 + 1 / (‖a‖ ^ 2 * ‖b‖) + 1 / (‖a‖ * ‖b‖ ^ 2)) := by grind
    have h1 : 1 / ‖a‖ ^ 3 ≤ 1 / r ^ 3 :=
      one_div_le_one_div_of_le hr3 (pow_le_pow_left₀ hr.le ha 3)
    have h2 : 1 / (‖a‖ ^ 2 * ‖b‖) ≤ 1 / r ^ 3 := by
      apply one_div_le_one_div_of_le hr3
      calc r ^ 3 = r ^ 2 * r := by ring
        _ ≤ ‖a‖ ^ 2 * ‖b‖ := by gcongr
    have h3 : 1 / (‖a‖ * ‖b‖ ^ 2) ≤ 1 / r ^ 3 := by
      apply one_div_le_one_div_of_le hr3
      calc r ^ 3 = r * r ^ 2 := by ring
        _ ≤ ‖a‖ * ‖b‖ ^ 2 := by gcongr
    have hS : 0 ≤ 1 / ‖a‖ ^ 3 + 1 / (‖a‖ ^ 2 * ‖b‖) + 1 / (‖a‖ * ‖b‖ ^ 2) := by positivity
    have hb' : |(‖a‖ ^ 3)⁻¹ - (‖b‖ ^ 3)⁻¹| * ‖b‖ = |((‖a‖ ^ 3)⁻¹ - (‖b‖ ^ 3)⁻¹) * ‖b‖| := by
      norm_num
    rw [hb', e, abs_mul, abs_of_nonneg hS, abs_sub_comm]
    calc |‖a‖ - ‖b‖| * (1 / ‖a‖ ^ 3 + 1 / (‖a‖ ^ 2 * ‖b‖) + 1 / (‖a‖ * ‖b‖ ^ 2))
        ≤ ‖a - b‖ * (1 / r ^ 3 + 1 / r ^ 3 + 1 / r ^ 3) := by gcongr
      _ = 3 * ‖a - b‖ / r ^ 3 := by ring
  have hfirst : ‖(‖a‖ ^ 3)⁻¹ • (a - b)‖ ≤ ‖a - b‖ / r ^ 3 := by
    rw [norm_smul, norm_inv, norm_pow, norm_norm, div_eq_inv_mul]
    gcongr
  rw [hdec, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (4 * π)⁻¹)]
  calc (4 * π)⁻¹ * ‖(‖a‖ ^ 3)⁻¹ • (a - b) + ((‖a‖ ^ 3)⁻¹ - (‖b‖ ^ 3)⁻¹) • b‖
      ≤ 1 * (‖(‖a‖ ^ 3)⁻¹ • (a - b)‖ + ‖((‖a‖ ^ 3)⁻¹ - (‖b‖ ^ 3)⁻¹) • b‖) := by
        gcongr
        · exact s_lit3_1_auxD_pi
        · exact norm_add_le _ _
    _ ≤ ‖a - b‖ / r ^ 3 + 3 * ‖a - b‖ / r ^ 3 := by
        rw [one_mul]; gcongr
        rw [norm_smul, Real.norm_eq_abs]; exact key
    _ = 4 * ‖a - b‖ / r ^ 3 := by ring

/-- For `|x| ≥ 2ρ` and `|y| ≤ ρ`, `|x - y| ≥ |x| / 2`. -/
private theorem s_lit3_1_auxD_dist (ρ : ℝ) (x y : R3) (hx : 2 * ρ ≤ ‖x‖)
    (hy : y ∈ closedBall (0 : R3) ρ) :
    ‖x‖ / 2 ≤ ‖x - y‖ := by
  rw [mem_closedBall_zero_iff] at hy
  have := norm_sub_norm_le x y
  linarith

/-- A partial derivative of a smooth compactly supported function has integral zero. -/
private theorem s_lit3_1_auxD_int_pd (F : R3 → ℝ) (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F)
    (j : Fin 3) : ∫ y, pd3 j F y = 0 := by
  apply PDE.DistributionTheory.integral_partialDeriv_eq_zero_of_hasCompactSupport <;>
      first | assumption | (apply ContDiff.of_le <;> first | assumption | simp)

/-- A kernel bounded by `k` on the support ball pairs with `h`, bounded by `M`, to at most
`k M |B_ρ|`. -/
private theorem s_lit3_1_auxD_far (ρ : ℝ) (Φ h : R3 → ℝ) (M k : ℝ) (hk : 0 ≤ k)
    (hsupp : tsupport h ⊆ closedBall (0 : R3) ρ) (hM : ∀ y, |h y| ≤ M)
    (hΦ : ∀ y ∈ closedBall (0 : R3) ρ, |Φ y| ≤ k) :
    |∫ y, Φ y * h y| ≤ k * M * (volume (closedBall (0 : R3) ρ)).toReal := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0 : R3) ρ) ?_]
  · have := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure R3))
        (s := closedBall (0 : R3) ρ)
      (f := fun y ↦ Φ y * h y) (C := k * M) measure_closedBall_lt_top ?_
    · simpa [Real.norm_eq_abs, measureReal_def] using this
    · intro y hy
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (hΦ y hy) (hM y) (abs_nonneg _) hk
  · intro y hy
    have : h y = 0 := image_eq_zero_of_notMem_tsupport (fun h' ↦ hy (hsupp h'))
    simp [this]

/-- Near the support, the convolution is at most `M` times the integral of `|K|` over the ball of
radius `3ρ`. -/
private theorem s_lit3_1_auxD_near (ρ : ℝ) (K h : R3 → ℝ)
    (hK : IntegrableOn K (closedBall (0 : R3) (3 * ρ)) volume)
    (M : ℝ) (x : R3) (hx : ‖x‖ ≤ 2 * ρ)
    (hsupp : tsupport h ⊆ closedBall (0 : R3) ρ) (hM : ∀ y, |h y| ≤ M) :
    |∫ y, K (x - y) * h y| ≤ M * ∫ z,
      (closedBall (0 : R3) (3 * ρ)).indicator (fun z ↦ ‖K z‖) z := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set g : R3 → ℝ := (closedBall (0 : R3) (3 * ρ)).indicator (fun z ↦ ‖K z‖) with hg_def
  have hg0 : ∀ z, 0 ≤ g z := fun z ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) z
  have hKn : IntegrableOn (fun z ↦ ‖K z‖) (closedBall (0 : R3) (3 * ρ)) volume := hK.norm
  have hg : Integrable g volume := hKn.integrable_indicator measurableSet_closedBall
  have hg' : Integrable (fun y ↦ M * g (x - y)) volume := (hg.comp_sub_left x).const_mul M
  have hbound : ∀ y, ‖K (x - y) * h y‖ ≤ M * g (x - y) := by
    intro y
    by_cases hy : y ∈ tsupport h
    · have hy' : x - y ∈ closedBall (0 : R3) (3 * ρ) := by
        rw [mem_closedBall_zero_iff]
        calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
          _ ≤ 2 * ρ + ρ := add_le_add hx (mem_closedBall_zero_iff.1 (hsupp hy))
          _ = 3 * ρ := by ring
      rw [hg_def, indicator_of_mem hy', norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM y) (abs_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero, norm_zero]
      exact mul_nonneg hM0 (hg0 _)
  calc |∫ y, K (x - y) * h y| = ‖∫ y, K (x - y) * h y‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y, M * g (x - y) := norm_integral_le_of_norm_le hg' (Eventually.of_forall hbound)
    _ = M * ∫ y, g (x - y) := integral_const_mul _ _
    _ = M * ∫ z, g z := by rw [integral_sub_left_eq_self g volume x]

/-- Arithmetic step of `newton3_decay` near the support: `I M ≤ C M / (1 + |x|)^k` for
`|x| < 2ρ`. -/
private theorem s_lit3_1_auxD_conv_near (ρ I M C : ℝ) (k : ℕ) (x : R3) (hI : 0 ≤ I) (hM : 0 ≤ M)
    (hx : ‖x‖ < 2 * ρ) (hC : I * (1 + 2 * ρ) ^ k ≤ C) : I * M ≤ C * M / (1 + ‖x‖) ^ k := by
  have hd : 0 < (1 + ‖x‖) ^ k := by positivity
  rw [le_div_iff₀ hd]
  calc I * M * (1 + ‖x‖) ^ k ≤ I * M * (1 + 2 * ρ) ^ k := by gcongr
    _ = I * (1 + 2 * ρ) ^ k * M := by ring
    _ ≤ C * M := by gcongr

/-- Arithmetic step of `newton3_decay` far from the support: `c M V / |x|^k ≤ C M / (1 + |x|)^k`. -/
private theorem s_lit3_1_auxD_conv_far (ρ c M V C : ℝ) (k : ℕ) (x : R3) (hρ : 0 < ρ)
    (hc : 0 ≤ c) (hM : 0 ≤ M)
    (hV : 0 ≤ V) (hx : 2 * ρ ≤ ‖x‖) (hC : c * (1 + (2 * ρ)⁻¹) ^ k * V ≤ C) :
    c / ‖x‖ ^ k * M * V ≤ C * M / (1 + ‖x‖) ^ k := by
  have hxpos : 0 < ‖x‖ := by linarith
  have hd : 0 < (1 + ‖x‖) ^ k := by positivity
  have hA : 1 + ‖x‖ ≤ (1 + (2 * ρ)⁻¹) * ‖x‖ := by
    rw [add_mul, one_mul, add_comm]
    gcongr
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    linarith
  rw [le_div_iff₀ hd]
  calc c / ‖x‖ ^ k * M * V * (1 + ‖x‖) ^ k ≤ c / ‖x‖ ^ k * M * V * ((1 + (2 * ρ)⁻¹) * ‖x‖) ^ k := by
        gcongr
    _ = c * (1 + (2 * ρ)⁻¹) ^ k * V * M := by
        rw [mul_pow]; field_simp
    _ ≤ C * M := by gcongr

/-- Decay of the Newtonian potential: for `F` supported in the ball of radius `ρ` and bounded by
`M`, `|G3 * F| ≤ C M / (1 + |x|)`, the first derivatives are at most `C M / (1 + |x|)²`, and the
second derivatives are at most `C M / (1 + |x|)³` when the first derivatives of `F` are bounded by
`M`. -/
theorem newton3_decay (ρ : ℝ) (hρ : 0 < ρ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ F : R3 → ℝ, ContDiff ℝ ∞ F →
    tsupport F ⊆ closedBall (0 : R3) ρ → ∀ M : ℝ, (∀ y, |F y| ≤ M) → ∀ x : R3,
      |newton3 F x| ≤ C * M / (1 + ‖x‖) ∧
          (∀ i : Fin 3, |pd3 i (newton3 F) x| ≤ C * M / (1 + ‖x‖) ^ 2) ∧
      ((∀ k y, |pd3 k F y| ≤ M) → ∀ i j : Fin 3, |pd3 i (pd3 j (newton3 F)) x| ≤
          C * M / (1 + ‖x‖) ^ 3) := by
  obtain ⟨V, hV0, hVdef⟩ : ∃ V : ℝ, 0 ≤ V ∧ V = (volume (closedBall (0 : R3) ρ)).toReal :=
    ⟨_, ENNReal.toReal_nonneg, rfl⟩
  obtain ⟨I₁, hI₁0, hI₁def⟩ : ∃ I : ℝ, 0 ≤ I ∧
      I = ∫ z, (closedBall (0 : R3) (3 * ρ)).indicator (fun z ↦ ‖G3 z‖) z :=
    ⟨_, integral_nonneg (fun z ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) z), rfl⟩
  obtain ⟨I₂, hI₂0, hI₂def⟩ : ∃ I : ℝ, 0 ≤ I ∧
      I = ∫ z, (closedBall (0 : R3) (3 * ρ)).indicator (fun z ↦ ‖gradG3 z‖) z :=
    ⟨_, integral_nonneg (fun z ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) z), rfl⟩
  have ht1 : 0 ≤ I₁ * (1 + 2 * ρ) := by positivity
  have ht2 : 0 ≤ 2 * (1 + (2 * ρ)⁻¹) * V := by positivity
  have ht3 : 0 ≤ I₂ * (1 + 2 * ρ) ^ 2 := by positivity
  have ht4 : 0 ≤ 4 * (1 + (2 * ρ)⁻¹) ^ 2 * V := by positivity
  have ht5 : 0 ≤ I₂ * (1 + 2 * ρ) ^ 3 := by positivity
  have ht6 : 0 ≤ 32 * ρ * (1 + (2 * ρ)⁻¹) ^ 3 * V := by positivity
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = I₁ * (1 + 2 * ρ) + 2 * (1 + (2 * ρ)⁻¹) * V + I₂ * (1 + 2 * ρ) ^ 2
      + 4 * (1 + (2 * ρ)⁻¹) ^ 2 * V + I₂ * (1 + 2 * ρ) ^ 3 + 32 * ρ * (1 + (2 * ρ)⁻¹) ^ 3 * V :=
        ⟨_, rfl⟩
  refine ⟨C, by rw [hCdef]; positivity, ?_⟩
  intro F hF hsupp M hM x
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hcF : HasCompactSupport F :=
    IsCompact.of_isClosed_subset (isCompact_closedBall _ _) (isClosed_tsupport F) hsupp
  have hG3on : IntegrableOn G3 (closedBall (0 : R3) (3 * ρ)) volume :=
    G3_locallyIntegrable.1.integrableOn_isCompact (isCompact_closedBall _ _)
  have hgrad : IntegrableOn gradG3 (closedBall (0 : R3) (3 * ρ)) volume :=
    G3_locallyIntegrable.2.1.integrableOn_isCompact (isCompact_closedBall _ _)
  have hgradon : ∀ i : Fin 3,
      IntegrableOn (fun z ↦ gradG3 z i) (closedBall (0 : R3) (3 * ρ)) volume := by
    intro i
    have h := (EuclideanSpace.proj (𝕜 := ℝ) i : R3 →L[ℝ] ℝ).integrable_comp hgrad
    simpa [IntegrableOn] using h
  have hI₂i : ∀ i : Fin 3, ∫ z, (closedBall (0 : R3) (3 * ρ)).indicator (fun z ↦ ‖gradG3 z i‖) z ≤
      I₂ := by
    intro i
    rw [hI₂def]
    have hgn : IntegrableOn (fun z ↦ ‖gradG3 z‖) (closedBall (0 : R3) (3 * ρ)) volume := hgrad.norm
    apply integral_mono_of_nonneg
    · exact Eventually.of_forall (fun z ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) z)
    · exact hgn.integrable_indicator measurableSet_closedBall
    · refine Eventually.of_forall (fun z ↦ Set.indicator_le_indicator ?_)
      rw [Real.norm_eq_abs]
      exact s_cyl_0_aux_coord_le _ _
  refine ⟨?_, ?_, ?_⟩
  · rcases lt_or_ge ‖x‖ (2 * ρ) with hx | hx
    · have h1 := s_lit3_1_auxD_near ρ G3 F hG3on M x hx.le hsupp hM
      rw [← hI₁def] at h1
      calc |newton3 F x| = |∫ y, G3 (x - y) * F y| := rfl
        _ ≤ M * I₁ := h1
        _ = I₁ * M := mul_comm _ _
        _ ≤ C * M / (1 + ‖x‖) ^ 1 :=
          s_lit3_1_auxD_conv_near ρ I₁ M C 1 x hI₁0 hM0 hx (by rw [hCdef, pow_one]; linarith)
        _ = C * M / (1 + ‖x‖) := by rw [pow_one]
    · have hxpos : 0 < ‖x‖ := by linarith
      have h1 := s_lit3_1_auxD_far ρ (fun y ↦ G3 (x - y)) F M (2 / ‖x‖ ^ 1)
          (by positivity) hsupp hM ?_
      · rw [← hVdef] at h1
        calc |newton3 F x| = |∫ y, G3 (x - y) * F y| := rfl
          _ ≤ 2 / ‖x‖ ^ 1 * M * V := h1
          _ ≤ C * M / (1 + ‖x‖) ^ 1 :=
            s_lit3_1_auxD_conv_far ρ 2 M V C 1 x hρ (by norm_num) hM0 hV0 hx
              (by rw [hCdef, pow_one]; linarith)
          _ = C * M / (1 + ‖x‖) := by rw [pow_one]
      · intro y hy
        have hd := s_lit3_1_auxD_dist ρ x y hx hy
        calc |G3 (x - y)| ≤ ‖x - y‖⁻¹ := s_lit3_1_auxD_G3_le _
          _ ≤ (‖x‖ / 2)⁻¹ := inv_anti₀ (by positivity) hd
          _ = 2 / ‖x‖ ^ 1 := by rw [pow_one, inv_div]
  · intro i
    rw [newton3_kernel_deriv F hF hcF i x]
    rcases lt_or_ge ‖x‖ (2 * ρ) with hx | hx
    · have h1 := s_lit3_1_auxD_near ρ (fun z ↦ gradG3 z i) F (hgradon i) M x hx.le hsupp hM
      calc |∫ y, gradG3 (x - y) i * F y|
          ≤ M * ∫ z, (closedBall (0 : R3) (3 * ρ)).indicator (fun z ↦ ‖gradG3 z i‖) z := h1
        _ ≤ M * I₂ := by gcongr; exact hI₂i i
        _ = I₂ * M := mul_comm _ _
        _ ≤ C * M / (1 + ‖x‖) ^ 2 :=
          s_lit3_1_auxD_conv_near ρ I₂ M C 2 x hI₂0 hM0 hx (by rw [hCdef]; linarith)
    · have hxpos : 0 < ‖x‖ := by linarith
      have h1 := s_lit3_1_auxD_far ρ (fun y ↦ gradG3 (x - y) i) F M (4 / ‖x‖ ^ 2)
          (by positivity) hsupp hM ?_
      · rw [← hVdef] at h1
        calc |∫ y, gradG3 (x - y) i * F y| ≤ 4 / ‖x‖ ^ 2 * M * V := h1
          _ ≤ C * M / (1 + ‖x‖) ^ 2 :=
            s_lit3_1_auxD_conv_far ρ 4 M V C 2 x hρ (by norm_num) hM0 hV0 hx
              (by rw [hCdef]; linarith)
      · intro y hy
        have hd := s_lit3_1_auxD_dist ρ x y hx hy
        calc |gradG3 (x - y) i| ≤ ‖gradG3 (x - y)‖ := s_cyl_0_aux_coord_le _ _
          _ ≤ (‖x - y‖ ^ 2)⁻¹ := s_lit3_1_auxD_grad_le _
          _ ≤ ((‖x‖ / 2) ^ 2)⁻¹ := inv_anti₀ (by positivity) (by gcongr)
          _ = 4 / ‖x‖ ^ 2 := by field_simp; ring
  · intro hpd i j
    have hFj : ContDiff ℝ ∞ (pd3 j F) :=
      (contDiff_infty_iff_fderiv.mp hF).2.clm_apply contDiff_const
    have hcFj : HasCompactSupport (pd3 j F) := hcF.fderiv_apply (𝕜 := ℝ) (e3 j)
    have hsuppj : tsupport (pd3 j F) ⊆ closedBall (0 : R3) ρ :=
      (tsupport_fderiv_apply_subset (𝕜 := ℝ) (f := F) (e3 j)).trans hsupp
    have hMj : ∀ y, |pd3 j F y| ≤ M := hpd j
    have hfun : pd3 j (newton3 F) = newton3 (pd3 j F) := by
      funext y; exact (newton3_smooth F hF hcF).2 [j] y
    rw [hfun, newton3_kernel_deriv (pd3 j F) hFj hcFj i x]
    rcases lt_or_ge ‖x‖ (2 * ρ) with hx | hx
    · have h1 := s_lit3_1_auxD_near ρ (fun z ↦ gradG3 z i) (pd3 j F) (hgradon i) M x
          hx.le hsuppj hMj
      calc |∫ y, gradG3 (x - y) i * pd3 j F y|
          ≤ M * ∫ z, (closedBall (0 : R3) (3 * ρ)).indicator (fun z ↦ ‖gradG3 z i‖) z := h1
        _ ≤ M * I₂ := by gcongr; exact hI₂i i
        _ = I₂ * M := mul_comm _ _
        _ ≤ C * M / (1 + ‖x‖) ^ 3 :=
          s_lit3_1_auxD_conv_near ρ I₂ M C 3 x hI₂0 hM0 hx (by rw [hCdef]; linarith)
    · have hxpos : 0 < ‖x‖ := by linarith
      have hint1 : Integrable (fun y ↦ gradG3 (x - y) i * pd3 j F y) volume :=
        (G3_locallyIntegrable.2.2.2.2 (pd3 j F) hFj.continuous hcFj x).2 i
      have hintF : Integrable (pd3 j F) volume :=
        hFj.continuous.integrable_of_hasCompactSupport hcFj
      have hzero : ∫ y, pd3 j F y = 0 := s_lit3_1_auxD_int_pd F hF hcF j
      have hrw : ∫ y, gradG3 (x - y) i * pd3 j F y = ∫ y,
          (gradG3 (x - y) i - gradG3 x i) * pd3 j F y := by
        simp_rw [sub_mul]
        rw [integral_sub hint1 (hintF.const_mul _), integral_const_mul, hzero, mul_zero, sub_zero]
      rw [hrw]
      have h1 := s_lit3_1_auxD_far ρ (fun y ↦ gradG3 (x - y) i - gradG3 x i) (pd3 j F) M
        (32 * ρ / ‖x‖ ^ 3) (by positivity) hsuppj hMj ?_
      · rw [← hVdef] at h1
        calc |∫ y, (gradG3 (x - y) i - gradG3 x i) * pd3 j F y| ≤ 32 * ρ / ‖x‖ ^ 3 * M * V := h1
          _ ≤ C * M / (1 + ‖x‖) ^ 3 :=
            s_lit3_1_auxD_conv_far ρ (32 * ρ) M V C 3 x hρ (by positivity) hM0 hV0 hx
              (by rw [hCdef]; linarith)
      · intro y hy
        have hd := s_lit3_1_auxD_dist ρ x y hx hy
        have hr : 0 < ‖x‖ / 2 := by positivity
        have hlip := s_lit3_1_auxD_lip (x - y) x (‖x‖ / 2) hr hd (by linarith)
        have hy' : ‖x - y - x‖ ≤ ρ := by
          rw [sub_sub_cancel_left, norm_neg]; exact mem_closedBall_zero_iff.1 hy
        calc |gradG3 (x - y) i - gradG3 x i| = |(gradG3 (x - y) - gradG3 x) i| := by simp
          _ ≤ ‖gradG3 (x - y) - gradG3 x‖ := s_cyl_0_aux_coord_le _ _
          _ ≤ 4 * ‖x - y - x‖ / (‖x‖ / 2) ^ 3 := hlip
          _ ≤ 4 * ρ / (‖x‖ / 2) ^ 3 := by gcongr
          _ = 32 * ρ / ‖x‖ ^ 3 := by field_simp; ring

/-- The integral `x ↦ ∫ f y g (x - y)` is Mathlib's convolution. -/
private theorem s_lit3_6_aux_conv_eq (f g : R3 → ℝ) :
    (fun x ↦ ∫ y, f y * g (x - y)) =
      MeasureTheory.convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume := by rfl

/-- Convolving a locally integrable function with a smooth compactly supported one gives a smooth
function. -/
private theorem s_lit3_6_aux_conv_smooth (f g : R3 → ℝ) (hf : LocallyIntegrable f volume)
    (hg : ContDiff ℝ ∞ g) (hcg : HasCompactSupport g) :
    ContDiff ℝ ∞ (fun x ↦ ∫ y, f y * g (x - y)) := by
  rw [s_lit3_6_aux_conv_eq]
  exact hcg.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf hg

/-- Partial derivatives of such a convolution fall on the smooth factor. -/
private theorem s_lit3_6_aux_conv_pd (f g : R3 → ℝ) (hf : LocallyIntegrable f volume)
    (hg : ContDiff ℝ ∞ g) (hcg : HasCompactSupport g) (i : Fin 3) :
    pd3 i (fun x ↦ ∫ y, f y * g (x - y)) = fun x ↦ ∫ y, f y * pd3 i g (x - y) := by
  funext x
  have h1 := (hcg.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) (μ := volume) hf
    (hg.of_le (by norm_cast)) x).fderiv
  unfold pd3
  rw [s_lit3_6_aux_conv_eq, h1, convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℝ) hf
    (hcg.fderiv ℝ) (hg.continuous_fderiv (by simp)) x (e3 i)]
  exact (congrFun (s_lit3_6_aux_conv_eq f (fun z ↦ fderiv ℝ g z (e3 i))) x).symm

/-- The convolution integrand of a locally integrable and a continuous compactly supported function
is integrable. -/
private theorem s_lit3_6_aux_conv_exists (f g : R3 → ℝ) (hf : LocallyIntegrable f volume)
    (hg : Continuous g) (hcg : HasCompactSupport g) (x : R3) :
    Integrable (fun y ↦ f y * g (x - y)) volume := by
  have := hcg.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hf hg x
  simpa [ConvolutionExistsAt] using this

/-- The Laplacian of such a convolution falls on the smooth factor. -/
private theorem s_lit3_6_aux_conv_laplacian (f g : R3 → ℝ) (hf : LocallyIntegrable f volume)
    (hg : ContDiff ℝ ∞ g) (hcg : HasCompactSupport g) (x : R3) :
    Δ (fun x ↦ ∫ y, f y * g (x - y)) x = ∫ y, f y * Δ g (x - y) := by
  have h2 : ∀ u : R3 → ℝ, ContDiff ℝ ∞ u → ContDiff ℝ 2 u := fun u hu ↦ hu.of_le (by norm_cast)
  rw [calc3_kit.1 _ (h2 _ (s_lit3_6_aux_conv_smooth f g hf hg hcg)) x]
  have hΔ : ∀ z, Δ g z = ∑ i : Fin 3, pd3 i (pd3 i g) z := calc3_kit.1 g (h2 g hg)
  simp_rw [hΔ, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ ↦ s_lit3_6_aux_conv_exists f (pd3 i (pd3 i g)) hf
    (contDiff_top_partialDeriv (i := i) (contDiff_top_partialDeriv (i := i) hg)).continuous
    (HasCompactSupport.partialDeriv (HasCompactSupport.partialDeriv hcg i) i) x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [s_lit3_6_aux_conv_pd f g hf hg hcg i,
    s_lit3_6_aux_conv_pd f (pd3 i g) hf (contDiff_top_partialDeriv (i := i) hg)
      (HasCompactSupport.partialDeriv hcg i) i]

/-- The mollification of a weakly harmonic locally integrable function is harmonic. -/
private theorem s_lit3_6_aux_moll_harmonic (v ρ : R3 → ℝ) (hv : LocallyIntegrable v volume)
    (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hweak : ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x, v x * Δ φ x = 0)
    (x : R3) : Δ (fun x ↦ ∫ y, v y * ρ (x - y)) x = 0 := by
  rw [s_lit3_6_aux_conv_laplacian v ρ hv hρ hcρ x]
  have hφ : ContDiff ℝ ∞ (fun z ↦ ρ (x - z)) := hρ.comp (contDiff_const.sub contDiff_id)
  have hcφ : HasCompactSupport (fun z ↦ ρ (x - z)) := hcρ.comp_homeomorph (Homeomorph.subLeft x)
  have := hweak _ hφ hcφ
  simp_rw [InnerProductSpace.laplacian_comp_const_sub ρ x] at this
  exact this

/-- The product rule for `pd3` on smooth functions. -/
private theorem s_lit3_6_aux_pd_mul (f g : R3 → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin 3) (x : R3) :
    pd3 i (fun y ↦ f y * g y) x = pd3 i f x * g x + f x * pd3 i g x := by
  apply partialDeriv_mul <;> (apply ContDiff.differentiable <;> first | assumption | simp)

/-- A continuous compactly supported function is integrable. -/
private theorem s_lit3_6_aux_cc_int (F : R3 → ℝ) (hF : Continuous F) (hc : HasCompactSupport F) :
    Integrable F volume :=
  hF.integrable_of_hasCompactSupport hc

/-- Caccioppoli identity for a harmonic `u` and a test function `η`:
`∑ ∫ η (∂_i u)² = (1/2) ∫ u² Δη`. -/
private theorem s_lit3_6_aux_cacc (u η : R3 → ℝ) (hu : ContDiff ℝ ∞ u) (hΔ : ∀ x, Δ u x = 0)
    (hη : ContDiff ℝ ∞ η) (hcη : HasCompactSupport η) :
    ∑ i : Fin 3, ∫ x, η x * pd3 i u x ^ 2 = (1 / 2) * ∫ x, u x ^ 2 * Δ η x := by
  have hΔ' : ∀ x, ∑ i : Fin 3, pd3 i (pd3 i u) x = 0 := fun x ↦ by
    rw [← calc3_kit.1 u (hu.of_le (by norm_cast)) x]; exact hΔ x
  have hus : ∀ i, ContDiff ℝ ∞ (pd3 i u) := fun i ↦ contDiff_top_partialDeriv (i := i) hu
  have hηs : ∀ i, ContDiff ℝ ∞ (pd3 i η) := fun i ↦ contDiff_top_partialDeriv (i := i) hη
  have hηc : ∀ i, HasCompactSupport (pd3 i η) := fun i ↦ HasCompactSupport.partialDeriv hcη i
  have iA : ∀ i, Integrable (fun x ↦ pd3 i η x * pd3 i u x * u x) volume := fun i ↦
    s_lit3_6_aux_cc_int _ (((hηs i).continuous.mul (hus i).continuous).mul hu.continuous)
      ((hηc i).mul_right.mul_right)
  have iB : ∀ i, Integrable (fun x ↦ η x * pd3 i (pd3 i u) x * u x) volume := fun i ↦
    s_lit3_6_aux_cc_int _
      ((hη.continuous.mul (contDiff_top_partialDeriv (i := i) (hus i)).continuous).mul
      hu.continuous) (hcη.mul_right.mul_right)
  have iC : ∀ i, Integrable (fun x ↦ pd3 i (pd3 i η) x * u x * u x) volume := fun i ↦
    s_lit3_6_aux_cc_int _
      (((contDiff_top_partialDeriv (i := i) (hηs i)).continuous.mul hu.continuous).mul
      hu.continuous) ((HasCompactSupport.partialDeriv (hηc i) i).mul_right.mul_right)
  have h1 : ∀ i, ∫ x, η x * pd3 i u x ^ 2 =
      -(∫ x, pd3 i η x * pd3 i u x * u x) - ∫ x, η x * pd3 i (pd3 i u) x * u x := by
    intro i
    have hibp := newton3_poisson_aux_ibp (fun y ↦ η y * pd3 i u y) u (hη.mul (hus i))
        hcη.mul_right hu i
    have e1 : (fun x ↦ η x * pd3 i u x ^ 2) = fun x ↦ η x * pd3 i u x * pd3 i u x :=
      funext fun x ↦ by ring
    have e2 : (fun x ↦ pd3 i (fun y ↦ η y * pd3 i u y) x * u x) =
        fun x ↦ pd3 i η x * pd3 i u x * u x + η x * pd3 i (pd3 i u) x * u x := by
      funext x
      rw [s_lit3_6_aux_pd_mul η (pd3 i u) hη (hus i) i x]
      ring
    rw [e1, hibp, e2, integral_add (iA i) (iB i)]
    ring
  have h2 : ∀ i, ∫ x, pd3 i η x * pd3 i u x * u x =
      -(1 / 2) * ∫ x, pd3 i (pd3 i η) x * u x * u x := by
    intro i
    have hibp := newton3_poisson_aux_ibp (fun y ↦ pd3 i η y * u y) u ((hηs i).mul hu)
        (hηc i).mul_right hu i
    have e2 : (fun x ↦ pd3 i (fun y ↦ pd3 i η y * u y) x * u x) =
        fun x ↦ pd3 i (pd3 i η) x * u x * u x + pd3 i η x * pd3 i u x * u x := by
      funext x
      rw [s_lit3_6_aux_pd_mul (pd3 i η) u (hηs i) hu i x]
      ring
    have e3' : (fun x ↦ pd3 i η x * u x * pd3 i u x) = fun x ↦ pd3 i η x * pd3 i u x * u x :=
      funext fun x ↦ by ring
    rw [e2, integral_add (iC i) (iA i), e3'] at hibp
    linarith
  have h3 : ∑ i : Fin 3, ∫ x, η x * pd3 i (pd3 i u) x * u x = 0 := by
    rw [← integral_finsetSum _ (fun i _ ↦ iB i)]
    have : ∀ x, ∑ i : Fin 3, η x * pd3 i (pd3 i u) x * u x = 0 := fun x ↦ by
      have e : ∑ i : Fin 3, η x * pd3 i (pd3 i u) x * u x
          = η x * u x * ∑ i : Fin 3, pd3 i (pd3 i u) x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [e, hΔ' x, mul_zero]
    simp_rw [this, integral_zero]
  have h4 : ∑ i : Fin 3, ∫ x, pd3 i (pd3 i η) x * u x * u x = ∫ x, u x ^ 2 * Δ η x := by
    rw [← integral_finsetSum _ (fun i _ ↦ iC i)]
    congr 1
    funext x
    rw [calc3_kit.1 η (hη.of_le (by norm_cast)) x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  calc ∑ i : Fin 3, ∫ x, η x * pd3 i u x ^ 2
      = ∑ i : Fin 3, (-(∫ x, pd3 i η x * pd3 i u x * u x) - ∫ x, η x * pd3 i (pd3 i u) x * u x) :=
        Finset.sum_congr rfl fun i _ ↦ h1 i
    _ = -(∑ i : Fin 3, ∫ x, pd3 i η x * pd3 i u x * u x)
          - ∑ i : Fin 3, ∫ x, η x * pd3 i (pd3 i u) x * u x := by norm_num
    _ = -(∑ i : Fin 3, -(1 / 2) * ∫ x, pd3 i (pd3 i η) x * u x * u x) := by cas
    _ = (1 / 2) * ∫ x, u x ^ 2 * Δ η x := by
        rw [← Finset.mul_sum, h4]
        ring

/-- The square of the mollification of an `L²` function is integrable. -/
private theorem s_lit3_6_aux_moll_sq_int (v ρ : R3 → ℝ) (hv : MemLp v 2 volume)
    (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ) :
    Integrable (fun x ↦ (∫ y, v y * ρ (x - y)) ^ 2) volume := by
  have hvl : LocallyIntegrable v volume := hv.locallyIntegrable (by norm_num)
  have hv2 : Integrable (fun y ↦ v y ^ 2) volume := hv.integrable_sq
  have hρc : Continuous ρ := hρ.continuous
  have hρi : Integrable (fun y ↦ |ρ y|) volume := (hρc.integrable_of_hasCompactSupport hcρ).abs
  have hρac : Continuous (fun y ↦ |ρ y|) := hρc.abs
  have hρas : HasCompactSupport (fun y ↦ |ρ y|) := hcρ.norm
  have hA : Integrable (fun x ↦ ∫ y, v y ^ 2 * |ρ (x - y)|) volume := by
    have := hv2.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hρi
    refine this.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [MeasureTheory.convolution_def]
  have hpt : ∀ x, (∫ y, v y * ρ (x - y)) ^ 2 ≤ (∫ y, |ρ y|) * ∫ y, v y ^ 2 * |ρ (x - y)| := by
    intro x
    have i1 : Integrable (fun y ↦ v y ^ 2 * |ρ (x - y)|) volume :=
      s_lit3_6_aux_conv_exists (fun y ↦ v y ^ 2) (fun y ↦ |ρ y|) hv2.locallyIntegrable hρac hρas x
    have i2 : Integrable (fun y ↦ |v y * ρ (x - y)|) volume :=
      (s_lit3_6_aux_conv_exists v ρ hvl hρc hcρ x).abs
    have i3 : Integrable (fun y ↦ |ρ (x - y)|) volume := hρi.comp_sub_left x
    have hm : ∫ y, |ρ (x - y)| = ∫ y, |ρ y| := integral_sub_left_eq_self (fun y ↦ |ρ y|) volume x
    have hB : |∫ y, v y * ρ (x - y)| ≤ ∫ y, |v y * ρ (x - y)| := abs_integral_le_integral_abs
    have hquad : ∀ s : ℝ, 0 ≤ (∫ y, |ρ y|) * (s * s) + (-2 * ∫ y, |v y * ρ (x - y)|) * s
        + ∫ y, v y ^ 2 * |ρ (x - y)| := by
      intro s
      have h0 : 0 ≤ ∫ y, |ρ (x - y)| * (|v y| - s) ^ 2 := integral_nonneg fun y ↦ by positivity
      have e : (fun y ↦ |ρ (x - y)| * (|v y| - s) ^ 2) = fun y ↦
          v y ^ 2 * |ρ (x - y)| - (2 * s) * |v y * ρ (x - y)| + s ^ 2 * |ρ (x - y)| := by grind
      have i2' : Integrable (fun y ↦ (2 * s) * |v y * ρ (x - y)|) volume := i2.const_mul _
      have i3' : Integrable (fun y ↦ s ^ 2 * |ρ (x - y)|) volume := i3.const_mul _
      have i12 : Integrable (fun y ↦ v y ^ 2 * |ρ (x - y)| - (2 * s) * |v y * ρ (x - y)|) volume :=
        i1.sub i2'
      rw [e, integral_add i12 i3', integral_sub i1 i2', integral_const_mul,
          integral_const_mul, hm] at h0
      nlinarith [h0]
    have hd := discrim_le_zero hquad
    rw [discrim] at hd
    have hB2 : (∫ y, v y * ρ (x - y)) ^ 2 ≤ (∫ y, |v y * ρ (x - y)|) ^ 2 := by
      rw [← sq_abs (∫ y, v y * ρ (x - y))]
      exact pow_le_pow_left₀ (abs_nonneg _) hB 2
    nlinarith [hd, hB2]
  have hcont : Continuous (fun x ↦ ∫ y, v y * ρ (x - y)) :=
    (s_lit3_6_aux_conv_smooth v ρ hvl hρ hcρ).continuous
  refine (hA.const_mul (∫ y, |ρ y|)).mono' ((hcont.pow 2).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact hpt x

/-- `Δ (g ∘ (c ·)) (y) = c² Δg (c y)`. -/
private theorem s_lit3_6_aux_lap_scale (g : R3 → ℝ) (hg : ContDiff ℝ ∞ g) (c : ℝ) (y : R3) :
    Δ (fun z ↦ g (c • z)) y = c ^ 2 * Δ g (c • y) :=
  (hg.contDiffAt.of_le ENat.LEInfty.out).laplacian_comp_const_smul c

/-- Rescaling the argument by `R⁻¹` keeps compact support. -/
private theorem s_lit3_6_aux_scale_supp (g : R3 → ℝ) (hgc : HasCompactSupport g)
    (R : ℝ) (hR : 0 < R) :
    HasCompactSupport (fun x ↦ g (R⁻¹ • x)) := by
  obtain ⟨r, hr⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : R3)
  refine HasCompactSupport.intro (isCompact_closedBall (0 : R3) (R * r)) fun x hx ↦ ?_
  have hx' : R⁻¹ • x ∉ tsupport g := by
    intro h
    apply hx
    have := hr h
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR),
      inv_mul_le_iff₀ hR] at this
    rwa [mem_closedBall, dist_zero_right]
  exact image_eq_zero_of_notMem_tsupport hx'

/-- Energy estimate for a square integrable harmonic `u` with the cutoff `g (x / R)`: the weighted
integral of `(∂_i u)²` is at most `(1/2) C ‖u‖² R⁻²`. -/
private theorem s_lit3_6_aux_energy (u : R3 → ℝ) (hu : ContDiff ℝ ∞ u) (hΔ : ∀ x, Δ u x = 0)
    (hL2 : Integrable (fun x ↦ u x ^ 2) volume) (g : R3 → ℝ) (hgs : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (hg0 : ∀ z, 0 ≤ g z) (hΔgc : Continuous (Δ g)) (C : ℝ)
    (hC : ∀ z, |Δ g z| ≤ C) (R : ℝ) (hR : 0 < R) (i : Fin 3) :
    ∫ x, g (R⁻¹ • x) * pd3 i u x ^ 2 ≤ (1 / 2) * C * (∫ x, u x ^ 2) * R⁻¹ ^ 2 := by
  have hηs : ContDiff ℝ ∞ (fun x ↦ g (R⁻¹ • x)) := hgs.comp (contDiff_const_smul R⁻¹)
  have hηc : HasCompactSupport (fun x ↦ g (R⁻¹ • x)) := s_lit3_6_aux_scale_supp g hgc R hR
  have hcacc := s_lit3_6_aux_cacc u (fun x ↦ g (R⁻¹ • x)) hu hΔ hηs hηc
  have hΔη : ∀ x, Δ (fun z ↦ g (R⁻¹ • z)) x = R⁻¹ ^ 2 * Δ g (R⁻¹ • x) :=
    fun x ↦ s_lit3_6_aux_lap_scale g hgs R⁻¹ x
  have hnonneg : ∀ j : Fin 3, 0 ≤ ∫ x, g (R⁻¹ • x) * pd3 j u x ^ 2 := fun j ↦
    integral_nonneg fun x ↦ mul_nonneg (hg0 _) (sq_nonneg _)
  have hle : ∫ x, g (R⁻¹ • x) * pd3 i u x ^ 2 ≤ ∑ j : Fin 3, ∫ x, g (R⁻¹ • x) * pd3 j u x ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i)
  have hΔηc : Continuous (fun x ↦ Δ (fun z ↦ g (R⁻¹ • z)) x) := by
    have : (fun x ↦ Δ (fun z ↦ g (R⁻¹ • z)) x) = fun x ↦ R⁻¹ ^ 2 * Δ g (R⁻¹ • x) := funext hΔη
    rw [this]
    exact continuous_const.mul (hΔgc.comp (continuous_const_smul R⁻¹))
  have hint : Integrable (fun x ↦ u x ^ 2 * Δ (fun z ↦ g (R⁻¹ • z)) x) volume := by
    refine hL2.mul_bdd hΔηc.aestronglyMeasurable (c := R⁻¹ ^ 2 * C)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, hΔη, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hC _) (sq_nonneg _)
  have hmono : ∫ x, u x ^ 2 * Δ (fun z ↦ g (R⁻¹ • z)) x ≤ ∫ x, u x ^ 2 * (R⁻¹ ^ 2 * C) := by
    refine integral_mono hint (hL2.mul_const _) fun x ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [hΔη]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC _)) (sq_nonneg _)
  rw [integral_mul_const] at hmono
  calc ∫ x, g (R⁻¹ • x) * pd3 i u x ^ 2 ≤ ∑ j : Fin 3, ∫ x, g (R⁻¹ • x) * pd3 j u x ^ 2 := hle
    _ = (1 / 2) * ∫ x, u x ^ 2 * Δ (fun z ↦ g (R⁻¹ • z)) x := hcacc
    _ ≤ (1 / 2) * ((∫ x, u x ^ 2) * (R⁻¹ ^ 2 * C)) := by linarith
    _ = (1 / 2) * C * (∫ x, u x ^ 2) * R⁻¹ ^ 2 := by ring

/-- A smooth, square integrable harmonic function on `R^3` has zero gradient, letting `R → ∞` in the
energy estimate. -/
private theorem s_lit3_6_aux_grad_zero (u : R3 → ℝ) (hu : ContDiff ℝ ∞ u) (hΔ : ∀ x, Δ u x = 0)
    (hL2 : Integrable (fun x ↦ u x ^ 2) volume) (i : Fin 3) (x₀ : R3) : pd3 i u x₀ = 0 := by
  let χ : ContDiffBump (0 : R3) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨g, hg⟩ : ∃ g : R3 → ℝ, g = fun z ↦ χ z * χ z := ⟨_, rfl⟩
  have hgs : ContDiff ℝ ∞ g := by rw [hg]; exact χ.contDiff.mul χ.contDiff
  have hgc : HasCompactSupport g := by rw [hg]; exact χ.hasCompactSupport.mul_right
  have hg0 : ∀ z, 0 ≤ g z := fun z ↦ by rw [hg]; exact mul_nonneg χ.nonneg χ.nonneg
  have hg1 : ∀ z, g z ≤ 1 := fun z ↦ by
    rw [hg]; exact (mul_le_of_le_one_left χ.nonneg χ.le_one).trans χ.le_one
  have hgone : ∀ z : R3, ‖z‖ ≤ 1 → g z = 1 := fun z hz ↦ by
    rw [hg]
    simp only
    rw [χ.one_of_mem_closedBall (by simpa using hz), mul_one]
  have hgnz : ∀ z : R3, g z ≠ 0 → ‖z‖ < 2 := fun z hz ↦ by
    by_contra h
    push Not at h
    exact hz (by rw [hg]; simp only; rw [χ.zero_of_le_dist (by simpa using h), mul_zero])
  have hΔg : ∀ z, Δ g z = ∑ j : Fin 3, pd3 j (pd3 j g) z := calc3_kit.1 g (hgs.of_le (by norm_cast))
  have hΔgc : Continuous (Δ g) := by
    have : Δ g = fun z ↦ ∑ j : Fin 3, pd3 j (pd3 j g) z := funext hΔg
    rw [this]
    exact continuous_finsetSum _ fun j _ ↦
      (contDiff_top_partialDeriv (i := j) (contDiff_top_partialDeriv (i := j) hgs)).continuous
  have hbd : ∀ j : Fin 3, ∃ C, ∀ z, ‖pd3 j (pd3 j g) z‖ ≤ C := fun j ↦
    (contDiff_top_partialDeriv (i := j)
      (contDiff_top_partialDeriv (i := j) hgs)).continuous.bounded_above_of_compact_support
      (HasCompactSupport.partialDeriv (HasCompactSupport.partialDeriv hgc j) j)
  choose C hC using hbd
  have hCbd : ∀ z, |Δ g z| ≤ ∑ j, C j := fun z ↦ by
    rw [hΔg]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
      have := hC j z
      rwa [Real.norm_eq_abs] at this)
  have hK0 : 0 ≤ (1 / 2) * (∑ j, C j) * ∫ x, u x ^ 2 := by
    have h1 : 0 ≤ ∑ j, C j := le_trans (abs_nonneg _) (hCbd 0)
    have h2 : 0 ≤ ∫ x, u x ^ 2 := integral_nonneg fun x ↦ sq_nonneg _
    positivity
  have hE : ∀ R, 0 < R → ∫ x, g (R⁻¹ • x) * pd3 i u x ^ 2
      ≤ (1 / 2) * (∑ j, C j) * (∫ x, u x ^ 2) * R⁻¹ ^ 2 := fun R hR ↦
    s_lit3_6_aux_energy u hu hΔ hL2 g hgs hgc hg0 hΔgc _ hCbd R hR i
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, R₀ = max 1 ‖x₀‖ := ⟨_, rfl⟩
  have hR₀1 : 1 ≤ R₀ := hR₀ ▸ le_max_left _ _
  have hR₀x : ‖x₀‖ ≤ R₀ := hR₀ ▸ le_max_right _ _
  have hR₀pos : 0 < R₀ := by linarith
  have hpds : ContDiff ℝ ∞ (pd3 i u) := contDiff_top_partialDeriv (i := i) hu
  have hf0 : ∀ x, 0 ≤ g (R₀⁻¹ • x) * pd3 i u x ^ 2 := fun x ↦ mul_nonneg (hg0 _) (sq_nonneg _)
  have hfc : Continuous (fun x ↦ g (R₀⁻¹ • x) * pd3 i u x ^ 2) :=
    (hgs.continuous.comp (continuous_const_smul R₀⁻¹)).mul (hpds.continuous.pow 2)
  have hfi : Integrable (fun x ↦ g (R₀⁻¹ • x) * pd3 i u x ^ 2) volume :=
    hfc.integrable_of_hasCompactSupport (s_lit3_6_aux_scale_supp g hgc R₀ hR₀pos).mul_right
  have hfle : ∀ R, 2 * R₀ ≤ R → ∫ x, g (R₀⁻¹ • x) * pd3 i u x ^ 2
      ≤ (1 / 2) * (∑ j, C j) * (∫ x, u x ^ 2) * R⁻¹ ^ 2 := by
    intro R hR
    have hRpos : 0 < R := by linarith
    refine le_trans (integral_mono hfi ((hgs.continuous.comp (continuous_const_smul R⁻¹)).mul
      (hpds.continuous.pow 2) |>.integrable_of_hasCompactSupport
      (s_lit3_6_aux_scale_supp g hgc R hRpos).mul_right) fun x ↦ ?_) (hE R hRpos)
    change g (R₀⁻¹ • x) * pd3 i u x ^ 2 ≤ g (R⁻¹ • x) * pd3 i u x ^ 2
    by_cases hz : g (R₀⁻¹ • x) = 0
    · simp only [hz, zero_mul]
      exact mul_nonneg (hg0 _) (sq_nonneg _)
    · have hx2 : ‖x‖ < 2 * R₀ := by
        have := hgnz _ hz
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR₀pos),
            inv_mul_lt_iff₀ hR₀pos] at this
        linarith
      have hx1 : ‖R⁻¹ • x‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hRpos), inv_mul_le_iff₀ hRpos]
        linarith
      rw [hgone _ hx1]
      exact mul_le_mul_of_nonneg_right (hg1 _) (sq_nonneg _)
  have hI0 : ∫ x, g (R₀⁻¹ • x) * pd3 i u x ^ 2 = 0 := by
    have hIge : 0 ≤ ∫ x, g (R₀⁻¹ • x) * pd3 i u x ^ 2 := integral_nonneg hf0
    by_contra hne
    have hIpos : 0 < ∫ x, g (R₀⁻¹ • x) * pd3 i u x ^ 2 := lt_of_le_of_ne hIge (Ne.symm hne)
    obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (1 / 2) * (∑ j, C j) * ∫ x, u x ^ 2 := ⟨_, rfl⟩
    obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ x, g (R₀⁻¹ • x) * pd3 i u x ^ 2 := ⟨_, rfl⟩
    rw [← hI] at hIpos
    rw [← hK] at hK0 hfle
    have hR : 2 * R₀ ≤ max (2 * R₀) (K / I + 1) := le_max_left _ _
    have hRge1 : 1 ≤ max (2 * R₀) (K / I + 1) := by linarith
    have hRpos : 0 < max (2 * R₀) (K / I + 1) := by linarith
    have hRgt : K / I < max (2 * R₀) (K / I + 1) := by norm_num
    have h1 := hfle _ hR
    rw [← hI] at h1
    have h2 : K * (max (2 * R₀) (K / I + 1))⁻¹ ^ 2 ≤ K * (max (2 * R₀) (K / I + 1))⁻¹ := by
      refine mul_le_mul_of_nonneg_left ?_ hK0
      have hinv1 : (max (2 * R₀) (K / I + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hRge1
      have hinv0 : 0 ≤ (max (2 * R₀) (K / I + 1))⁻¹ := inv_nonneg.2 hRpos.le
      nlinarith
    have h3 : K * (max (2 * R₀) (K / I + 1))⁻¹ < I := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hRpos]
      calc K = I * (K / I) := by field_simp
        _ < I * max (2 * R₀) (K / I + 1) := mul_lt_mul_of_pos_left hRgt hIpos
    linarith
  have hfz : (fun x ↦ g (R₀⁻¹ • x) * pd3 i u x ^ 2) = fun _ ↦ 0 := by
    have hae := (integral_eq_zero_iff_of_nonneg hf0 hfi).1 hI0
    exact (Continuous.ae_eq_iff_eq volume hfc continuous_const).1 hae
  have := congrFun hfz x₀
  have this : g (R₀⁻¹ • x₀) * pd3 i u x₀ ^ 2 = 0 := this
  have hg1x : g (R₀⁻¹ • x₀) = 1 := hgone _ (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR₀pos), inv_mul_le_iff₀ hR₀pos]
    linarith)
  rw [hg1x, one_mul] at this
  exact pow_eq_zero_iff two_ne_zero |>.1 this

/-- A smooth, square integrable harmonic function on `R^3` is zero. -/
private theorem s_lit3_6_aux_liouville (u : R3 → ℝ) (hu : ContDiff ℝ ∞ u) (hΔ : ∀ x, Δ u x = 0)
    (hL2 : Integrable (fun x ↦ u x ^ 2) volume) : ∀ x, u x = 0 := by
  have hpd : ∀ (i : Fin 3) x, pd3 i u x = 0 := fun i x ↦ s_lit3_6_aux_grad_zero u hu hΔ hL2 i x
  have hfd : ∀ x, fderiv ℝ u x = 0 := fun x ↦ by
    ext y
    have hy : y = ∑ j : Fin 3, y j • e3 j := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr y]
      simp [EuclideanSpace.basisFun_apply, e3]
    calc fderiv ℝ u x y = fderiv ℝ u x (∑ j : Fin 3, y j • e3 j) := by rw [← hy]
      _ = ∑ j : Fin 3, y j * fderiv ℝ u x (e3 j) := by simp [map_sum, map_smul]
      _ = 0 := Finset.sum_eq_zero fun j _ ↦ by
          rw [show fderiv ℝ u x (e3 j) = pd3 j u x from rfl, hpd, mul_zero]
      _ = (0 : R3 →L[ℝ] ℝ) y := by simp
  have hconst : ∀ x, u x = u 0 := fun x ↦
    is_const_of_fderiv_eq_zero (hu.differentiable (by simp)) hfd x 0
  have hc2 : (fun x ↦ u x ^ 2) = fun _ ↦ u 0 ^ 2 := funext fun x ↦ by rw [hconst x]
  rw [hc2] at hL2
  rcases integrable_const_iff.1 hL2 with h | h
  · intro x
    rw [hconst x]
    exact pow_eq_zero_iff two_ne_zero |>.1 h
  · exfalso
    have h1 := measure_univ_of_isAddLeftInvariant (volume : Measure R3)
    exact absurd h1 (measure_lt_top volume univ).ne

/-- Weyl's lemma with Liouville's theorem: a square integrable function with `∫ v Δφ = 0` for every
test function `φ` is zero almost everywhere. -/
theorem weylLiouville3 (v : R3 → ℝ) (hv : MemLp v 2 volume)
    (hweak : ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x, v x * Δ φ x = 0) :
    v =ᵐ[volume] 0 := by
  have hvl : LocallyIntegrable v volume := hv.locallyIntegrable (by norm_num)
  have key : ∀ ρ : R3 → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ →
      ∀ x, (∫ y, v y * ρ (x - y)) = 0 := fun ρ hρ hcρ ↦
    s_lit3_6_aux_liouville (fun x ↦ ∫ y, v y * ρ (x - y)) (s_lit3_6_aux_conv_smooth v ρ hvl hρ hcρ)
      (s_lit3_6_aux_moll_harmonic v ρ hvl hρ hcρ hweak) (s_lit3_6_aux_moll_sq_int v ρ hv hρ hcρ)
  have hint : ∀ ψ : R3 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∫ y, ψ y • v y = 0 := by
    intro ψ hψ hcψ
    have h := key (fun z ↦ ψ (-z)) (hψ.comp contDiff_neg)
      (hcψ.comp_homeomorph (Homeomorph.neg R3)) 0
    simp only [zero_sub, neg_neg] at h
    simpa [smul_eq_mul, mul_comm] using h
  exact ae_eq_zero_of_integral_contDiff_smul_eq_zero hvl hint

/-- The three facts of `PotentialTheoryR3` hold. -/
theorem potential_theory_R3 : PotentialTheoryR3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro F hF hc
    exact ⟨(newton3_smooth F hF hc).1, newton3_poisson F hF hc, (newton3_smooth F hF hc).2,
      newton3_kernel_deriv F hF hc⟩
  · exact newton3_decay
  · exact weylLiouville3

end Lit3
end Ring3D
end EulerBlowup
