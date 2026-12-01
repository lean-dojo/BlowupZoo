/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import PDE.FDeriv.PartialDeriv.Support

public import BoussinesqBlowup.Main
public import BoussinesqBlowup.Analysis.Kit
import PDE.FDeriv.PartialDeriv
import PDE.FDeriv.Operators
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Function.L2Space
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Harmonic.Liouville
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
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
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The literature propositions and the planar Biot-Savart law

States the two propositions of planar analysis that the blowup theorem takes as hypotheses:
`PotentialTheoryR2` bundles the Newtonian potential, the Schauder estimate, interior bounds for
harmonic functions, Weyl's lemma and a Sobolev embedding, and `BogovskiiAnnulusR2` asks for a
Bogovskii operator on every annulus. Both are proved in the literature layer `Lit`. Defines the
norms they use (`cnorm`, `cHolderNorm`, `sobolevNorm`), the Newtonian kernel `Gfun`, the potential
`newtonPotential`, the Biot-Savart kernel `Kker` and velocity `biotSavart`, and the projection
`lerayQ` onto curl-free fields in `L^2`. The Biot-Savart velocity of a smooth compactly supported
vorticity is smooth, divergence free, has curl the vorticity (`biotSavart_curl`) and is a
convolution with `Kker` (`biotSavart_kernel`), with sup, decay, `L^2` and derivative bounds, and
Liouville's theorem is proved for bounded and for square integrable harmonic functions
(`liouville_bounded`, `liouville_L2`).

## Implementation notes

Both Liouville theorems move the function to `ℂ` by the isometry
`Complex.orthonormalBasisOneI.repr`. For bounded functions Mathlib has the result
(`InnerProductSpace.bounded_harmonic_on_complex_plane_is_constant`). For a square integrable
harmonic `f` and a point `c` we integrate the mean value inequality on the circles about `c` over
the radii in `(R/2, R)` and apply the Cauchy-Schwarz inequality on the disc of radius `R`. This
gives `π |f c| R / 2 ≤ √π ‖f‖₂` for every `R > 0`, so `f c = 0`.

## References

* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2001, [doi:10.1017/CBO9780511613203](https://doi.org/10.1017/CBO9780511613203).
  Chapter 2, The Vorticity-Stream Formulation of the Euler and the Navier–Stokes Equations.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010, [doi:10.1090/gsm/019](https://doi.org/10.1090/gsm/019).
  Section 2.2, Laplace's Equation.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric InnerProductSpace Laplacian
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup

open PDE

/-- The defining equations of `iteratedPartialDeriv` on planar words, with the outer derivative
written as `pd`, as one `simp` argument. -/
theorem iteratedPartialDeriv_word_pd :
    (∀ g : R2 → ℝ, iteratedPartialDeriv [] g = g) ∧
      ∀ (i : Fin 2) (w : List (Fin 2)) (g : R2 → ℝ),
        iteratedPartialDeriv (i :: w) g = pd i (iteratedPartialDeriv w g) :=
  ⟨fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-! LeanPDE's rules for `∂[i]`, stated for `pd` so that `rw` and `simp` find them. -/

/-- The partial derivative `pd i` is LeanPDE's `∂[i]`. -/
theorem pd_eq_partialDeriv (i : Fin 2) (g : R2 → ℝ) : pd i g = ∂[i] g := by rfl

/-- The sum rule for the partial derivative `pd i` at a point. -/
theorem pd_add {f g : R2 → ℝ} {x : R2} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i : Fin 2) : pd i (fun y ↦ f y + g y) x = pd i f x + pd i g x :=
  partialDeriv_add hf hg

/-- The difference rule for the partial derivative `pd i` at a point. -/
theorem pd_sub {f g : R2 → ℝ} {x : R2} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i : Fin 2) : pd i (fun y ↦ f y - g y) x = pd i f x - pd i g x :=
  partialDeriv_sub hf hg

/-- The product rule `pd i (f g) = pd i f g + f pd i g` at a point. -/
theorem pd_mul {f g : R2 → ℝ} {x : R2} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i : Fin 2) : pd i (fun y ↦ f y * g y) x = pd i f x * g x + f x * pd i g x :=
  partialDeriv_mul hf hg

/-- `pd i` commutes with multiplication by a constant. -/
theorem pd_const_mul (c : ℝ) (f : R2 → ℝ) (i : Fin 2) (x : R2) :
    pd i (fun y ↦ c * f y) x = c * pd i f x :=
  partialDeriv_const_smul c

/-- `pd i` commutes with negation. -/
theorem pd_neg (f : R2 → ℝ) (x : R2) (i : Fin 2) : pd i (fun y ↦ -f y) x = -pd i f x :=
  partialDeriv_neg

/-- The partial derivative `pd i f x` depends only on the germ of `f` at `x`. -/
theorem pd_congr_nhds {f g : R2 → ℝ} {x : R2} (h : f =ᶠ[𝓝 x] g) (i : Fin 2) :
    pd i f x = pd i g x := by
  unfold pd; rw [h.fderiv_eq]

/-- The perpendicular gradient of zero is zero. -/
theorem perpGrad_zero (x : R2) : perpGrad (fun _ : R2 ↦ (0 : ℝ)) x = 0 := by
  unfold perpGrad pd; simp

/-- The first coordinate of the perpendicular gradient is `-∂₁ ψ`. -/
theorem perpGrad_apply_zero (ψ : R2 → ℝ) (x : R2) : perpGrad ψ x 0 = -pd 1 ψ x := by
  simp [perpGrad, e]

/-- The second coordinate of the perpendicular gradient is `∂₀ ψ`. -/
theorem perpGrad_apply_one (ψ : R2 → ℝ) (x : R2) : perpGrad ψ x 1 = pd 0 ψ x := by
  simp [perpGrad, e]

/-- The coordinates of `A e₀ + B e₁` are `A` and `B`. -/
theorem e_comb_apply (A B : ℝ) : (A • e 0 + B • e 1 : R2) 0 = A ∧
    (A • e 0 + B • e 1 : R2) 1 = B := by
  constructor <;> simp [e]

/-- `|⟨a, b⟩ - ⟨a', b'⟩| ≤ ‖a - a'‖ ‖b‖ + ‖a'‖ ‖b - b'‖`. -/
theorem abs_inner_sub_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a a' b b' : E) :
    |inner ℝ a b - inner ℝ a' b'| ≤ ‖a - a'‖ * ‖b‖ + ‖a'‖ * ‖b - b'‖ := by
  have h : inner ℝ a b - inner ℝ a' b' = inner ℝ (a - a') b + inner ℝ a' (b - b') := by
    simp only [inner_sub_left, inner_sub_right]; ring
  rw [h]
  exact (abs_add_le _ _).trans
      (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))

/-- The product of a compactly supported `C^n` function with a function that is `C^n` on an open set
containing its support is `C^n` and compactly supported, with support inside that of `f`. -/
theorem contDiff_mul_of_contDiffOn_tsupport {n : ℕ} {f q : R2 → ℝ} {U : Set R2} (hU : IsOpen U)
    (hsub : tsupport f ⊆ U) (hf : ContDiff ℝ n f) (hfc : HasCompactSupport f)
    (hq : ContDiffOn ℝ n q U) :
    ContDiff ℝ n (fun x ↦ f x * q x) ∧ HasCompactSupport (fun x ↦ f x * q x) ∧
      tsupport (fun x ↦ f x * q x) ⊆ tsupport f := by
  refine ⟨?_, hfc.mul_right, closure_mono (Function.support_mul_subset_left _ _)⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport f
  · exact hf.contDiffAt.mul (hq.contDiffAt (hU.mem_nhds (hsub hx)))
  · have h0 : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
    have h1 : (fun x ↦ f x * q x) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [h0] with y hy; simp [hy]
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq h1

/-- The curl of `(u · ∇) u` is `u · ∇ (curl u)` for a divergence-free planar field of class `C²`. -/
theorem curl_advect (u : R2 → R2) (hu : ContDiff ℝ 2 u) (hdiv : ∀ x, div2 u x = 0) (x : R2) :
    curl2 (fun y ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ advect u (fun z ↦ (u z) i) y)) x =
      advect u (curl2 u) x := by
  set u0 : R2 → ℝ := fun y ↦ (u y) 0 with hu0
  set u1 : R2 → ℝ := fun y ↦ (u y) 1 with hu1
  have hc0 : ContDiff ℝ 2 u0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.comp hu
  have hc1 : ContDiff ℝ 2 u1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.comp hu
  have hd0 : Differentiable ℝ u0 := hc0.differentiable (by simp)
  have hd1 : Differentiable ℝ u1 := hc1.differentiable (by simp)
  have hpdd : ∀ f : R2 → ℝ, ContDiff ℝ 2 f → ∀ i, Differentiable ℝ (pd i f) := fun f hf i ↦
    ((hf.fderiv_right (m := 1) (by norm_cast)).clm_apply contDiff_const).differentiable (by simp)
  have hcomp : ∀ j : Fin 2,
      (fun y ↦ (WithLp.toLp 2 (fun i : Fin 2 ↦ advect u (fun z ↦ (u z) i) y) : R2) j) =
      fun y ↦ u0 y * pd 0 (fun z ↦ (u z) j) y + u1 y * pd 1 (fun z ↦ (u z) j) y := by
    intro j; funext y; simp [advect, hu0, hu1]
  unfold curl2
  rw [hcomp 1, hcomp 0]
  change pd 0 (fun y ↦ u0 y * pd 0 u1 y + u1 y * pd 1 u1 y) x -
      pd 1 (fun y ↦ u0 y * pd 0 u0 y + u1 y * pd 1 u0 y) x =
    advect u (curl2 u) x
  have hadd : ∀ (f g : R2 → ℝ) (i : Fin 2), Differentiable ℝ f → Differentiable ℝ g →
      pd i (fun y ↦ f y + g y) x = pd i f x + pd i g x := fun f g i hf hg ↦ pd_add (hf x) (hg x) i
  rw [hadd (fun y ↦ u0 y * pd 0 u1 y) (fun y ↦ u1 y * pd 1 u1 y) 0 (hd0.mul (hpdd u1 hc1 0))
      (hd1.mul (hpdd u1 hc1 1)),
    hadd (fun y ↦ u0 y * pd 0 u0 y) (fun y ↦ u1 y * pd 1 u0 y) 1 (hd0.mul (hpdd u0 hc0 0))
      (hd1.mul (hpdd u0 hc0 1))]
  rw [pd_mul (hd0 x) (hpdd u1 hc1 0 x), pd_mul (hd1 x) (hpdd u1 hc1 1 x),
    pd_mul (hd0 x) (hpdd u0 hc0 0 x), pd_mul (hd1 x) (hpdd u0 hc0 1 x)]
  have hadv : advect u (curl2 u) x = u0 x * pd 0 (curl2 u) x + u1 x * pd 1 (curl2 u) x := rfl
  have hsub : ∀ i : Fin 2, pd i (curl2 u) x = pd i (pd 0 u1) x - pd i (pd 1 u0) x := fun i ↦
    pd_sub ((hpdd u1 hc1 0) x) ((hpdd u0 hc0 1) x) i
  rw [hadv, hsub 0, hsub 1]
  have hdivx : pd 0 u0 x + pd 1 u1 x = 0 := hdiv x
  have hs1 : pd 0 (pd 1 u1) x = pd 1 (pd 0 u1) x := partialDeriv_partialDeriv_comm 0 1 hc1 x
  have hs0 : pd 1 (pd 0 u0) x = pd 0 (pd 1 u0) x := partialDeriv_partialDeriv_comm 1 0 hc0 x
  have e1 : pd 0 u1 x * pd 1 u1 x = -(pd 0 u0 x * pd 0 u1 x) := by
    rw [show pd 1 u1 x = -pd 0 u0 x by linarith]; ring
  have e2 : pd 1 u0 x * pd 0 u0 x = -(pd 1 u1 x * pd 1 u0 x) := by
    rw [show pd 0 u0 x = -pd 1 u1 x by linarith]; ring
  rw [hs1, hs0]
  linarith [e1, e2]

/-- The `C^j` norm of a planar function, `Analysis.cnormOn` over the whole plane. -/
@[expose] def cnorm (j : ℕ) (g : R2 → ℝ) : ℝ≥0∞ := Analysis.cnormOn univ j g

/-- The two `C^k` norms `cnorm` and `Analysis.cnorm` agree. -/
theorem cnorm_eq_cm24 (k : ℕ) (g : R2 → ℝ) : cnorm k g = Analysis.cnorm k g := by
  unfold cnorm
  rw [Analysis.cnormOn_univ]

/-- A partial costs one order of the `C^k` norm. -/
theorem cm24_cnorm_pd_le (k : ℕ) (g : R2 → ℝ) (i : Fin 2) : Analysis.cnorm k (pd i g) ≤
    Analysis.cnorm (k + 1) g := by
  unfold Analysis.cnorm
  refine iSup₂_le fun w hw ↦ iSup_le fun x ↦ ?_
  have e : iteratedPartialDeriv w (pd i g) = iteratedPartialDeriv (w ++ [i]) g := by
    rw [Analysis.iterPartial_append]; rfl
  rw [e]
  exact le_iSup₂_of_le (f := fun w (_ : w.length ≤ k + 1) ↦
      ⨆ y : R2, ((‖iteratedPartialDeriv w g y‖₊ : NNReal) : ENNReal))
    (w ++ [i]) (by simp; omega)
      (le_iSup (fun y : R2 ↦ ((‖iteratedPartialDeriv (w ++ [i]) g y‖₊ : NNReal) : ENNReal)) x)

/-- The Hölder seminorm of exponent `γ` on `S`: the supremum of `|g x - g y| / |x - y|^γ` over
distinct points of `S`. -/
@[expose] def holderSeminormOn (S : Set R2) (γ : ℝ) (g : R2 → ℝ) : ℝ≥0∞ :=
  ⨆ (x : R2) (_ : x ∈ S) (y : R2) (_ : y ∈ S) (_ : x ≠ y),
    (‖g x - g y‖₊ : ℝ≥0∞) / ENNReal.ofReal (‖x - y‖ ^ γ)

/-- The `C^(m,γ)` norm on `S`: the `C^m` norm plus the Hölder seminorms of the partials of order
`m`. -/
@[expose] def cHolderNormOn (S : Set R2) (m : ℕ) (γ : ℝ) (g : R2 → ℝ) : ℝ≥0∞ :=
  Analysis.cnormOn S m g + ⨆ (w : List (Fin 2)) (_ : w.length = m),
    holderSeminormOn S γ (iteratedPartialDeriv w g)

/-- The `C^(m,γ)` norm on the whole plane. -/
@[expose] def cHolderNorm (m : ℕ) (γ : ℝ) (g : R2 → ℝ) : ℝ≥0∞ := cHolderNormOn univ m γ g

section Sobolev
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The `L^2` norm of the `j`-th derivative. -/
@[expose] def sobolevSeminorm (j : ℕ) (f : R2 → F) : ℝ≥0∞ := eLpNorm (iteratedFDeriv ℝ j f) 2 volume

/-- The `H^k` norm, the sum over `j ≤ k` of the `L^2` norms of the `j`-th derivatives. -/
@[expose]
def sobolevNorm (k : ℕ) (f : R2 → F) : ℝ≥0∞ := ∑ j ∈ Finset.range (k + 1), sobolevSeminorm j f

/-- `f` is smooth with compact support inside `Ω`. -/
@[expose] def IsSmoothSupportedIn (Ω : Set R2) (f : R2 → F) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω

end Sobolev

/-- The open annulus `r₁ < |x| < r₂`. -/
@[expose] def annulus (r₁ r₂ : ℝ) : Set R2 := {x | r₁ < ‖x‖ ∧ ‖x‖ < r₂}

/-- The Bogovskii proposition: on every annulus `0 < r₁ < r₂` there is an operator `B`, linear on
smooth mean zero data supported in the annulus, that maps such data to smooth fields supported in
the annulus with `div (B g) = g`, and gains one derivative: `|B g|_{H^(m+1)} ≤ C_m |g|_{H^m}`. -/
@[expose] def BogovskiiAnnulusR2 : Prop :=
  ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
    ∃ B : (R2 → ℝ) → (R2 → R2),
      (∀ g h : R2 → ℝ, ∀ a b : ℝ,
          IsSmoothSupportedIn (annulus r₁ r₂) g → IsSmoothSupportedIn (annulus r₁ r₂) h →
          ∫ x, g x = 0 → ∫ x, h x = 0 → B (a • g + b • h) = a • B g + b • B h) ∧
      (∀ g : R2 → ℝ, IsSmoothSupportedIn (annulus r₁ r₂) g → ∫ x, g x = 0 →
          IsSmoothSupportedIn (annulus r₁ r₂) (B g) ∧ ∀ x, div2 (B g) x = g x) ∧
      ∀ m : ℕ, ∃ C : ℝ≥0, ∀ g : R2 → ℝ, IsSmoothSupportedIn (annulus r₁ r₂) g → ∫ x, g x = 0 →
          sobolevNorm (m + 1) (B g) ≤ C * sobolevNorm m g

/-- The Newtonian kernel `G z = (2π)⁻¹ log |z|` of the plane. -/
@[expose] def Gfun (z : R2) : ℝ := (2 * π)⁻¹ * Real.log ‖z‖

/-- The gradient `z / (2π |z|^2)` of the Newtonian kernel. -/
@[expose] def gradG (z : R2) : R2 := ((2 * π)⁻¹ * (‖z‖ ^ 2)⁻¹) • z

/-- The quarter turn `ξ ↦ (-ξ₁, ξ₀)`. -/
@[expose] def Jrot (ξ : R2) : R2 := -(ξ 1) • e 0 + (ξ 0) • e 1

/-- The Biot-Savart kernel, the rotated gradient `z^⊥ / (2π |z|^2)` of the Newtonian kernel. -/
@[expose] def Kker (z : R2) : R2 := Jrot (gradG z)

/-- The Newtonian potential `NF x = ∫ G (x - y) F y dy`. -/
@[expose] def newtonPotential (F : R2 → ℝ) (x : R2) : ℝ := ∫ y, Gfun (x - y) * F y

/-- The Biot-Savart velocity of a vorticity `ζ`, the rotated gradient of its Newtonian potential. -/
@[expose] def biotSavart (ζ : R2 → ℝ) : R2 → R2 := perpGrad (newtonPotential ζ)

/-- The Hilbert space of square integrable planar vector fields. -/
abbrev L2Vec : Type := Lp R2 2 (volume : Measure R2)

/-- The `L^2` class of a planar vector field, and zero if it is not square integrable. -/
@[expose] def toL2Vec (v : R2 → R2) : L2Vec := by
  classical
  exact if h : MemLp v 2 (volume : Measure R2) then h.toLp v else 0

/-- The span of the rotated gradients of smooth compactly supported functions. -/
@[expose] def perpGradTests : Submodule ℝ L2Vec :=
  Submodule.span ℝ
    {v | ∃ φ : R2 → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ v = toL2Vec (perpGrad φ)}

/-- The span of the gradients of smooth compactly supported functions. -/
@[expose] def gradTests : Submodule ℝ L2Vec :=
  Submodule.span ℝ {v | ∃ φ : R2 → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
    v = toL2Vec (fun x ↦ (pd 0 φ x) • e 0 + (pd 1 φ x) • e 1)}

/-- The weakly curl-free fields, those orthogonal to every rotated gradient. -/
abbrev curlFreeL2 : Submodule ℝ L2Vec := perpGradTestsᗮ

/-- The weakly divergence-free fields, those orthogonal to every gradient. -/
abbrev divFreeL2 : Submodule ℝ L2Vec := gradTestsᗮ

/-- The orthogonal projection onto the curl-free fields exists, the subspace being closed. -/
instance instHasOrthogonalProjectionCurlFree : curlFreeL2.HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- The orthogonal projection onto the curl-free fields, the gradient part of a field. The Leray
projection is `1 - lerayQ`. -/
@[expose]
def lerayQ : L2Vec →L[ℝ] L2Vec := curlFreeL2.subtypeL ∘L curlFreeL2.orthogonalProjectionOnto

/-- The potential theory proposition: the five facts of planar potential theory the construction
reads. -/
structure PotentialTheoryR2 : Prop where
  /-- The Newtonian potential of a smooth compactly supported `F` is smooth, solves `Δ NF = F`, and
  has gradient `∫ gradG (x - y) F y dy`. -/
  newtonian : ∀ F : R2 → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
    ContDiff ℝ ∞ (newtonPotential F) ∧
    (∀ x, Δ (newtonPotential F) x = F x) ∧
    (∀ x, ∀ i : Fin 2, pd i (newtonPotential F) x = ∫ y, (gradG (x - y)) i * F y)
  /-- The Schauder estimate: for `F` smooth and supported in `B_R` and `0 < α < 1`, each `∂ⱼ NF` has
  `C^(k+1,α)` norm on `B_{2R}` at most `C` times the `C^(k,α)` norm of `F`. -/
  schauder : ∀ R : ℝ, 0 < R → ∀ k : ℕ, ∀ α : ℝ, 0 < α → α < 1 → ∃ C : ℝ≥0,
    ∀ F : R2 → ℝ, IsSmoothSupportedIn (ball (0 : R2) R) F → ∀ j : Fin 2,
      cHolderNormOn (ball (0 : R2) (2 * R)) (k + 1) α (pd j (newtonPotential F))
        ≤ C * cHolderNorm k α F
  /-- Interior bounds: a harmonic function bounded by `M` on `Ω` has `|∂^w u x| ≤ (2|w| / d)^|w| M`
  where the closed `d`-ball about `x` lies in `Ω`. -/
  harmonicInterior : ∀ (u : R2 → ℝ) (Ω Ω' : Set R2) (d M : ℝ), 0 < d → IsOpen Ω →
    HarmonicOnNhd u Ω → (∀ x ∈ Ω', closedBall x d ⊆ Ω) → (∀ x ∈ Ω, |u x| ≤ M) →
    ∀ (w : List (Fin 2)) (x : R2), x ∈ Ω' →
      |iteratedPartialDeriv w u x| ≤ (2 * (w.length : ℝ) / d) ^ w.length * M
  /-- Weyl's lemma: a weakly harmonic locally integrable function is a.e. equal to a harmonic one.
  -/
  weyl : ∀ v : R2 → ℝ, LocallyIntegrable v volume →
    (∀ φ : R2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x, v x * Δ φ x = 0) →
    ∃ h : R2 → ℝ, HarmonicOnNhd h univ ∧ v =ᵐ[volume] h
  /-- The Sobolev embedding: `|f|_{C^(k,α)} ≤ C |f|_{H^(k+2)}` for smooth compactly supported `f`
  and `0 < α < 1`. -/
  sobolevEmbedding : ∀ k : ℕ, ∀ α : ℝ, 0 < α → α < 1 → ∃ C : ℝ≥0,
    ∀ f : R2 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      cHolderNorm k α f ≤ C * sobolevNorm (k + 2) f

/-- The Laplacian commutes with a linear isometry from `ℂ` onto the plane. -/
private theorem liouville_bounded_aux1 (L : ℂ ≃ₗᵢ[ℝ] R2) (u : R2 → ℝ) (z : ℂ) :
    Δ (u ∘ L) z = Δ u (L z) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (u ∘ ⇑L) Complex.orthonormalBasisOneI,
    laplacian_eq_iteratedFDeriv_orthonormalBasis u (Complex.orthonormalBasisOneI.map L)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := L.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right u uniqueDiffOn_univ
    (Set.mem_univ (L.toContinuousLinearEquiv z)) 2
  simp only [Set.preimage_univ, iteratedFDerivWithin_univ] at h
  simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv] at h
  rw [h, ContinuousMultilinearMap.compContinuousLinearMap_apply, OrthonormalBasis.map_apply]
  congr 1
  funext j
  fin_cases j <;> simp

/-- Composing a harmonic function on the plane with such an isometry gives a harmonic function on
`ℂ`. -/
private theorem liouville_bounded_aux2 (L : ℂ ≃ₗᵢ[ℝ] R2) (u : R2 → ℝ) (hu : HarmonicOnNhd u univ) :
    HarmonicOnNhd (u ∘ L) univ := by
  intro z _
  constructor
  · exact (hu (L z) trivial).1.comp z L.contDiff.contDiffAt
  · have hc : Tendsto L (𝓝 z) (𝓝 (L z)) := L.continuous.continuousAt
    filter_upwards [hc.eventually (hu (L z) trivial).2] with w hw
    rw [liouville_bounded_aux1]
    simpa using hw

/-- Liouville's theorem: a bounded harmonic function on the plane is constant. -/
private theorem liouville_bounded (u : R2 → ℝ) (hu : HarmonicOnNhd u univ) (M : ℝ)
    (hb : ∀ x, |u x| ≤ M) : ∃ c : ℝ, ∀ x, u x = c := by
  have hf := liouville_bounded_aux2 Complex.orthonormalBasisOneI.repr u hu
  have hbd : Bornology.IsBounded (range (u ∘ ⇑Complex.orthonormalBasisOneI.repr)) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨M, ?_⟩
    rintro _ ⟨z, rfl⟩
    simpa [Real.norm_eq_abs] using hb (Complex.orthonormalBasisOneI.repr z)
  have hc := InnerProductSpace.bounded_harmonic_on_complex_plane_is_constant _ hf hbd
  refine ⟨u (Complex.orthonormalBasisOneI.repr 0), fun x ↦ ?_⟩
  have h := hc (Complex.orthonormalBasisOneI.repr.symm x) 0
  simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply] at h
  exact h

/-- A bounded harmonic function on the plane that tends to zero at infinity vanishes. -/
theorem liouville_vanishing (u : R2 → ℝ) (hu : HarmonicOnNhd u univ) (M : ℝ)
    (hb : ∀ x, |u x| ≤ M) (h0 : Tendsto u (cocompact R2) (𝓝 0)) : ∀ x, u x = 0 := by
  obtain ⟨c, hc⟩ := liouville_bounded u hu M hb
  have hfun : u = fun _ ↦ c := funext hc
  rw [hfun] at h0
  have hc0 : c = 0 := tendsto_const_nhds_iff.mp h0
  intro x
  rw [hc x, hc0]

/-- The mean value inequality on a circle: `2π |f c| ≤ ∫_{-π}^{π} |f (c + r e^(iθ))| dθ` for `f`
harmonic on `ℂ`. -/
private theorem liouville_L2_aux1 (f : ℂ → ℝ) (hf : HarmonicOnNhd f univ) (c : ℂ) (r : ℝ) :
    2 * π * |f c| ≤ ∫ θ in (-π)..π, |f (circleMap c r θ)| := by
  have h1 : circleAverage f c r = f c :=
    InnerProductSpace.HarmonicOnNhd.circleAverage_eq (hf.mono (Set.subset_univ _))
  have h2 : |f c| ≤ circleAverage |f| c r := h1 ▸ abs_circleAverage_le_circleAverage_abs
  have hper : Function.Periodic (fun θ ↦ |f (circleMap c r θ)|) (2 * π) := fun θ ↦ by
    simp [periodic_circleMap c r θ]
  have h3 := hper.intervalIntegral_add_eq (-π) 0
  rw [zero_add, show -π + 2 * π = π by ring] at h3
  have h4 : circleAverage |f| c r = (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π,
      |f (circleMap c r θ)| := by rfl
  have h5 : ∫ θ in (-π)..π, |f (circleMap c r θ)| =
      ∫ θ in (0 : ℝ)..2 * π, |f (circleMap c r θ)| := by linarith
  rw [h5]
  rw [h4] at h2
  have hπ : 0 < 2 * π := Real.two_pi_pos
  calc 2 * π * |f c| ≤ 2 * π * ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, |f (circleMap c r θ)|) := by
        nlinarith
    _ = ∫ θ in (0 : ℝ)..2 * π, |f (circleMap c r θ)| := by field_simp

/-- The same inequality with a lower integral over `(-π, π)`. -/
private theorem liouville_L2_aux2 (f : ℂ → ℝ) (hf : HarmonicOnNhd f univ) (c : ℂ) (r : ℝ) :
    ENNReal.ofReal (2 * π * |f c|) ≤ ∫⁻ θ in Ioo (-π) π, ‖f (circleMap c r θ)‖ₑ := by
  have hcont : Continuous f := continuousOn_univ.1 hf.continuousOn
  have hg : Continuous (fun θ : ℝ ↦ f (circleMap c r θ)) := hcont.comp (continuous_circleMap c r)
  have hint : IntegrableOn (fun θ ↦ f (circleMap c r θ)) (Ioc (-π) π) volume :=
    hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_norm_eq_lintegral_eNorm hint]
  apply ENNReal.ofReal_le_ofReal
  have h := liouville_L2_aux1 f hf c r
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])] at h
  simpa only [Real.norm_eq_abs] using h

/-- Integrating the circle inequality over the radii in `(R/2, R)`: `(R/2)^2 2π |f c|` is at most
`∫_{B(c, R)} |f|`. -/
private theorem liouville_L2_aux3 (f : ℂ → ℝ) (hf : HarmonicOnNhd f univ) (c : ℂ)
    (R : ℝ) (hR : 0 < R) :
    ENNReal.ofReal (R / 2) * ENNReal.ofReal (2 * π * |f c|) * ENNReal.ofReal (R / 2) ≤
      ∫⁻ z in ball c R, ‖f z‖ₑ := by
  have hcont : Continuous f := continuousOn_univ.1 hf.continuousOn
  have hcirc : Continuous (fun p : ℝ × ℝ ↦ circleMap c p.1 p.2) := by fun_prop
  have hH : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (R / 2) * ‖f (circleMap c p.1 p.2)‖ₑ) :=
    ((hcont.comp hcirc).measurable.eNorm).const_mul _
  have hcm : ∀ p : ℝ × ℝ, c + Complex.polarCoord.symm p = circleMap c p.1 p.2 := by
    intro p
    simp [circleMap, Complex.exp_mul_I]
  have hball : ∫⁻ z in ball c R, ‖f z‖ₑ =
      ∫⁻ z, (ball (0 : ℂ) R).indicator (fun z ↦ ‖f (c + z)‖ₑ) z := by
    rw [← lintegral_indicator measurableSet_ball,
      ← lintegral_add_left_eq_self (μ := (volume : Measure ℂ))
        ((ball c R).indicator fun z ↦ ‖f z‖ₑ) c]
    congr 1
    funext z
    simp only [Set.indicator, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero]
  have hsub : Ioo (R / 2) R ×ˢ Ioo (-π) π ⊆ polarCoord.target := by
    rw [polarCoord_target]
    exact Set.prod_mono (fun r hr ↦ lt_trans (by positivity) hr.1) le_rfl
  have hmeas : MeasurableSet (Ioo (R / 2) R ×ˢ Ioo (-π) π) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  rw [hball, ← Complex.lintegral_comp_polarCoord_symm]
  calc ENNReal.ofReal (R / 2) * ENNReal.ofReal (2 * π * |f c|) * ENNReal.ofReal (R / 2)
      = ENNReal.ofReal (R / 2) * ENNReal.ofReal (2 * π * |f c|) * volume (Ioo (R / 2) R) := by
        rw [Real.volume_Ioo]
        congr 2
        ring
    _ = ∫⁻ _ in Ioo (R / 2) R, ENNReal.ofReal (R / 2) * ENNReal.ofReal (2 * π * |f c|) := by
        norm_num
    _ ≤ ∫⁻ r in Ioo (R / 2) R, ENNReal.ofReal (R / 2) * ∫⁻ θ in Ioo (-π) π,
        ‖f (circleMap c r θ)‖ₑ := by
        refine lintegral_mono fun r ↦ ?_
        gcongr
        exact liouville_L2_aux2 f hf c r
    _ = ∫⁻ r in Ioo (R / 2) R, ∫⁻ θ in Ioo (-π) π,
        ENNReal.ofReal (R / 2) * ‖f (circleMap c r θ)‖ₑ := by
        refine lintegral_congr fun r ↦ ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ∫⁻ p in Ioo (R / 2) R ×ˢ Ioo (-π) π,
        ENNReal.ofReal (R / 2) * ‖f (circleMap c p.1 p.2)‖ₑ := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hH.aemeasurable]
    _ ≤ ∫⁻ p in Ioo (R / 2) R ×ˢ Ioo (-π) π,
          ENNReal.ofReal p.1 • (ball (0 : ℂ) R).indicator (fun z ↦ ‖f (c + z)‖ₑ)
            (Complex.polarCoord.symm p) := by
        refine setLIntegral_mono' hmeas fun p hp ↦ ?_
        have hp1 : R / 2 < p.1 := hp.1.1
        have hp2 : p.1 < R := hp.1.2
        have hp0 : 0 < p.1 := lt_trans (by positivity) hp1
        have hmem : Complex.polarCoord.symm p ∈ ball (0 : ℂ) R := by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hp0]
          exact hp2
        rw [Set.indicator_of_mem hmem, hcm, smul_eq_mul]
        gcongr
    _ ≤ ∫⁻ p in polarCoord.target,
          ENNReal.ofReal p.1 • (ball (0 : ℂ) R).indicator (fun z ↦ ‖f (c + z)‖ₑ)
            (Complex.polarCoord.symm p) :=
        lintegral_mono_set hsub

/-- A square integrable harmonic function on `ℂ` vanishes, since its value at each point is an
average over discs of growing radius. -/
private theorem liouville_L2_aux4 (f : ℂ → ℝ) (hf : HarmonicOnNhd f univ)
    (hL2 : MemLp f 2 volume) (c : ℂ) :
    f c = 0 := by
  have hcont : Continuous f := continuousOn_univ.1 hf.continuousOn
  have hmeas : Measurable f := hcont.measurable
  set S : ℝ≥0∞ := ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) with hS
  have hStop : S < ⊤ := by
    have h := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      hL2.eLpNorm_lt_top
    simp only [ENNReal.toReal_ofNat] at h
    exact h
  set T : ℝ≥0∞ := ((NNReal.pi : ℝ≥0) : ℝ≥0∞) ^ (1 / 2 : ℝ) * S ^ (1 / 2 : ℝ) with hT
  have hTtop : T ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.coe_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hStop.ne)
  have hCS : ∀ R : ℝ, 0 < R → ∫⁻ z in ball c R, ‖f z‖ₑ ≤ ENNReal.ofReal R * T := by
    intro R hR
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (ball c R))
      Real.HolderConjugate.two_two (f := fun _ ↦ (1 : ℝ≥0∞)) (g := fun z ↦ ‖f z‖ₑ)
      aemeasurable_const hmeas.eNorm.aemeasurable
    simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const,
        Measure.restrict_apply_univ,
      Complex.volume_ball] at h
    refine h.trans ?_
    have h1 : (ENNReal.ofReal R ^ 2 * ((NNReal.pi : ℝ≥0) : ℝ≥0∞)) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal R * ((NNReal.pi : ℝ≥0) : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      congr 1
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    have h2 : (∫⁻ z in ball c R, ‖f z‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ S ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by norm_num)
    rw [h1, hT, mul_assoc]
    gcongr
  have key : ∀ R : ℝ, 0 < R → π * |f c| / 2 * R ≤ T.toReal := by
    intro R hR
    have h := (liouville_L2_aux3 f hf c R hR).trans (hCS R hR)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at h
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hTtop) h
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hR.le] at h'
    have h'' : (π * |f c| / 2 * R) * R ≤ T.toReal * R := by nlinarith [h']
    exact le_of_mul_le_mul_right h'' hR
  by_contra hne
  have ha : 0 < |f c| := abs_pos.mpr hne
  have hT0 : 0 ≤ T.toReal := ENNReal.toReal_nonneg
  have h := key ((T.toReal + 1) / (π * |f c| / 2)) (by positivity)
  have hR : π * |f c| / 2 * ((T.toReal + 1) / (π * |f c| / 2)) = T.toReal + 1 := by
    field_simp
  linarith

/-- A square integrable harmonic function on the plane is zero. -/
theorem liouville_L2 (w : R2 → ℝ) (hw : HarmonicOnNhd w univ) (hL2 : MemLp w 2 volume) :
    ∀ x, w x = 0 := by
  intro x
  have hf := liouville_bounded_aux2 Complex.orthonormalBasisOneI.repr w hw
  have hf2 : MemLp (w ∘ ⇑Complex.orthonormalBasisOneI.repr) 2 volume :=
    hL2.comp_measurePreserving Complex.orthonormalBasisOneI.measurePreserving_repr
  have h := liouville_L2_aux4 _ hf hf2 (Complex.orthonormalBasisOneI.repr.symm x)
  simpa only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply] using h

/-- The quarter turn is linear and preserves norms. -/
theorem Kker_norm_aux (a : ℝ) (v : R2) : Jrot (a • v) = a • Jrot v ∧ ‖Jrot v‖ = ‖v‖ := by
  constructor
  · ext i; fin_cases i <;> simp [Jrot, e]
  · rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [Fin.sum_univ_two, Jrot, e]
    ring

/-- `|Kker z| = 1 / (2π |z|)` for `z ≠ 0`. -/
theorem Kker_norm (z : R2) (hz : z ≠ 0) : ‖Kker z‖ = (2 * π * ‖z‖)⁻¹ := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  unfold Kker gradG
  rw [(Kker_norm_aux _ z).1, norm_smul, (Kker_norm_aux 0 z).2, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  field_simp

/-- The Biot-Savart velocity of a smooth compactly supported vorticity is smooth. -/
theorem biotSavart_contDiff (hP : PotentialTheoryR2) (ζ : R2 → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (hc : HasCompactSupport ζ) : ContDiff ℝ ∞ (biotSavart ζ) := by
  have hψ : ContDiff ℝ ∞ (newtonPotential ζ) := (hP.newtonian ζ hζ hc).1
  have h1 : ContDiff ℝ ∞ (fderiv ℝ (newtonPotential ζ)) := (contDiff_infty_iff_fderiv.mp hψ).2
  have hpd : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ pd i (newtonPotential ζ) x) := by
    intro i
    exact (ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp h1
  unfold biotSavart perpGrad
  exact ((hpd 1).neg.smul contDiff_const).add ((hpd 0).smul contDiff_const)

/-- The Biot-Savart velocity is divergence free. -/
theorem biotSavart_div (hP : PotentialTheoryR2) (ζ : R2 → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (hc : HasCompactSupport ζ) : ∀ x, div2 (biotSavart ζ) x = 0 := by
  intro x
  have hψ : ContDiff ℝ ∞ (newtonPotential ζ) := (hP.newtonian ζ hζ hc).1
  have hdf : Differentiable ℝ (fderiv ℝ (newtonPotential ζ)) :=
    (contDiff_infty_iff_fderiv.mp hψ).2.differentiable (by simp)
  have h0 : (fun y ↦ (biotSavart ζ y) 0) = fun y ↦ -(pd 1 (newtonPotential ζ) y) := by
    funext y; simp [biotSavart, perpGrad, e]
  have h1 : (fun y ↦ (biotSavart ζ y) 1) = fun y ↦ pd 0 (newtonPotential ζ) y := by
    funext y; simp [biotSavart, perpGrad, e]
  have hmix : ∀ i j : Fin 2, pd i (fun y ↦ pd j (newtonPotential ζ) y) x
      = fderiv ℝ (fderiv ℝ (newtonPotential ζ)) x (e i) (e j) := by
    intro i j
    change fderiv ℝ (fun y ↦ fderiv ℝ (newtonPotential ζ) y (e j)) x (e i) = _
    rw [fderiv_clm_apply (hdf x) (differentiableAt_const _)]
    simp
  have hsymm : IsSymmSndFDerivAt ℝ (newtonPotential ζ) x :=
    hψ.contDiffAt.isSymmSndFDerivAt
      (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
  have hneg : pd 0 (fun y ↦ -(pd 1 (newtonPotential ζ) y)) x
      = -(pd 0 (fun y ↦ pd 1 (newtonPotential ζ) y) x) := by
    change fderiv ℝ (fun y ↦ -(pd 1 (newtonPotential ζ) y)) x (e 0) = _
    rw [show (fun y ↦ -(pd 1 (newtonPotential ζ) y)) =
        -(fun y ↦ pd 1 (newtonPotential ζ) y) from rfl,
      fderiv_neg]
    rfl
  unfold div2
  rw [h0, h1, hneg, hmix 0 1, hmix 1 0, hsymm (e 0) (e 1)]
  ring

/-- The Laplacian of a smooth planar function is `∂₀∂₀ f + ∂₁∂₁ f`. -/
theorem biotSavart_curl_aux (f : R2 → ℝ) (hf : ContDiff ℝ ∞ f) (x : R2) :
    Δ f x = pd 0 (pd 0 f) x + pd 1 (pd 1 f) x :=
  (hf.contDiffAt.of_le ENat.LEInfty.out).coordinate_laplacian_eq_laplacian.symm.trans
    (Fin.sum_univ_two _)

/-- The curl of the Biot-Savart velocity is the vorticity. -/
theorem biotSavart_curl (hP : PotentialTheoryR2) (ζ : R2 → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (hc : HasCompactSupport ζ) : ∀ x, curl2 (biotSavart ζ) x = ζ x := by
  intro x
  obtain ⟨hψ, hΔ, -⟩ := hP.newtonian ζ hζ hc
  have h0 : (fun y ↦ (biotSavart ζ y) 0) = fun y ↦ -(pd 1 (newtonPotential ζ) y) := by
    funext y; simp [biotSavart, perpGrad, e]
  have h1 : (fun y ↦ (biotSavart ζ y) 1) = fun y ↦ pd 0 (newtonPotential ζ) y := by
    funext y; simp [biotSavart, perpGrad, e]
  have hneg : pd 1 (fun y ↦ -(pd 1 (newtonPotential ζ) y)) x
      = -(pd 1 (fun y ↦ pd 1 (newtonPotential ζ) y) x) := by
    change fderiv ℝ (fun y ↦ -(pd 1 (newtonPotential ζ) y)) x (e 1) = _
    rw [show (fun y ↦ -(pd 1 (newtonPotential ζ) y)) =
        -(fun y ↦ pd 1 (newtonPotential ζ) y) from rfl,
      fderiv_neg]
    rfl
  unfold curl2
  rw [h0, h1, hneg, ← hΔ x, biotSavart_curl_aux (newtonPotential ζ) hψ x]
  ring

/-- `∫_{|z| < ρ} |z|⁻¹ ≤ 2π ρ` in `ℂ`. -/
private theorem biotSavart_kernel_aux1 (ρ : ℝ) :
    ∫⁻ z in ball (0 : ℂ) ρ, ENNReal.ofReal (‖z‖⁻¹) ≤ ENNReal.ofReal ρ * ENNReal.ofReal (2 * π) := by
  rw [← lintegral_indicator measurableSet_ball, ← Complex.lintegral_comp_polarCoord_symm,
    polarCoord_target]
  calc ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 •
          (ball (0 : ℂ) ρ).indicator (fun z ↦ ENNReal.ofReal ‖z‖⁻¹) (Complex.polarCoord.symm p)
      = ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, (Ioo 0 ρ ×ˢ Ioo (-π) π).indicator 1 p := by
        refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
        have hp0 : 0 < p.1 := hp.1
        have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by cas
        by_cases h : p.1 < ρ
        · have hmem : Complex.polarCoord.symm p ∈ ball (0 : ℂ) ρ := by
            rw [Metric.mem_ball, dist_zero_right, hnorm]
            exact h
          have hmem' : p ∈ Ioo 0 ρ ×ˢ Ioo (-π) π := ⟨⟨hp0, h⟩, hp.2⟩
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem', hnorm, smul_eq_mul,
            Pi.one_apply, ← ENNReal.ofReal_mul hp0.le, mul_inv_cancel₀ hp0.ne', ENNReal.ofReal_one]
        · have hnmem : Complex.polarCoord.symm p ∉ ball (0 : ℂ) ρ := by
            rw [Metric.mem_ball, dist_zero_right, hnorm]
            exact h
          have hnmem' : p ∉ Ioo 0 ρ ×ˢ Ioo (-π) π := fun hq ↦ h hq.1.2
          rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hnmem', smul_zero]
    _ ≤ ∫⁻ p, (Ioo 0 ρ ×ˢ Ioo (-π) π).indicator 1 p := setLIntegral_le_lintegral _ _
    _ = volume (Ioo 0 ρ ×ˢ Ioo (-π) π) :=
        lintegral_indicator_one (measurableSet_Ioo.prod measurableSet_Ioo)
    _ = ENNReal.ofReal ρ * ENNReal.ofReal (2 * π) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
        have h1 : ρ - 0 = ρ := sub_zero ρ
        have h2 : π - -π = 2 * π := by ring
        rw [h1, h2]

/-- `∫_{|z| < ρ} |z|⁻¹ ≤ 2π ρ` in the plane. -/
theorem biotSavart_kernel_aux2 (ρ : ℝ) :
    ∫⁻ z in ball (0 : R2) ρ, ENNReal.ofReal (‖z‖⁻¹) ≤
      ENNReal.ofReal ρ * ENNReal.ofReal (2 * π) := by
  have hmp := Complex.orthonormalBasisOneI.measurePreserving_repr
  have hpre : ⇑Complex.orthonormalBasisOneI.repr ⁻¹' ball (0 : R2) ρ = ball (0 : ℂ) ρ := by norm_num
  have hmeas : Measurable (fun z : R2 ↦ ENNReal.ofReal (‖z‖⁻¹)) :=
    (measurable_norm.inv).ennreal_ofReal
  rw [← hmp.setLIntegral_comp_preimage measurableSet_ball hmeas, hpre]
  simp only [LinearIsometryEquiv.norm_map]
  exact biotSavart_kernel_aux1 ρ

/-- `z ↦ |z|⁻¹` is locally integrable on the plane. -/
theorem biotSavart_kernel_aux3 : LocallyIntegrable (fun z : R2 ↦ ‖z‖⁻¹) volume := by
  refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
  obtain ⟨ρ, hρ⟩ := hK.isBounded.subset_ball 0
  refine IntegrableOn.mono_set ?_ hρ
  refine ⟨(measurable_norm.inv).aestronglyMeasurable, ?_⟩
  change ∫⁻ z in ball (0 : R2) ρ, ‖‖z‖⁻¹‖ₑ < ⊤
  calc ∫⁻ z in ball (0 : R2) ρ, ‖‖z‖⁻¹‖ₑ = ∫⁻ z in ball (0 : R2) ρ, ENNReal.ofReal ‖z‖⁻¹ := by
        refine lintegral_congr fun z ↦ ?_
        rw [Real.eNorm_eq_ofReal (inv_nonneg.2 (norm_nonneg _))]
    _ ≤ ENNReal.ofReal ρ * ENNReal.ofReal (2 * π) := biotSavart_kernel_aux2 ρ
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- `|gradG z| = (2π)⁻¹ |z|⁻¹`. -/
theorem biotSavart_kernel_aux4 (z : R2) : ‖gradG z‖ = (2 * π)⁻¹ * ‖z‖⁻¹ := by
  rw [gradG, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  by_cases hz : z = 0
  · simp [hz]
  · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    field_simp

/-- The quarter turn preserves norms. -/
theorem biotSavart_kernel_aux5 (ξ : R2) : ‖Jrot ξ‖ = ‖ξ‖ := (Kker_norm_aux 0 ξ).2

/-- The gradient of the Newtonian kernel and the Biot-Savart kernel are locally integrable. -/
theorem biotSavart_kernel_aux6 :
    LocallyIntegrable gradG volume ∧ LocallyIntegrable Kker volume := by
  have hb : LocallyIntegrable (fun z : R2 ↦ (2 * π)⁻¹ * ‖z‖⁻¹) volume :=
    biotSavart_kernel_aux3.smul ((2 * π)⁻¹ : ℝ)
  have hmg : Measurable gradG := by
    unfold gradG
    fun_prop
  have hJ : Continuous Jrot := by
    unfold Jrot
    fun_prop
  have hn : ∀ z : R2, ‖(2 * π)⁻¹ * ‖z‖⁻¹‖ = (2 * π)⁻¹ * ‖z‖⁻¹ := fun z ↦ by norm_num
  refine ⟨hb.mono hmg.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_),
    hb.mono (hJ.measurable.comp hmg).aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)⟩
  · rw [hn, biotSavart_kernel_aux4]
  · change ‖Jrot (gradG z)‖ ≤ _
    rw [hn, biotSavart_kernel_aux5, biotSavart_kernel_aux4]

/-- The Biot-Savart law as a convolution: `u x = ∫ ζ y Kker (x - y) dy`. -/
theorem biotSavart_kernel (hP : PotentialTheoryR2) (ζ : R2 → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (hc : HasCompactSupport ζ) : ∀ x, biotSavart ζ x = ∫ y, (ζ y) • Kker (x - y) := by
  intro x
  obtain ⟨-, -, hker⟩ := hP.newtonian ζ hζ hc
  have hint : ∀ i : Fin 2, Integrable (fun y ↦ ζ y * gradG (x - y) i) volume := by
    intro i
    have h := (hc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] R2 →L[ℝ] R2)
      hζ.continuous biotSavart_kernel_aux6.1 x).integrable
    simp only [ContinuousLinearMap.lsmul_apply] at h
    have h2 := (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).integrable_comp h
    simpa using h2
  simp only [biotSavart, perpGrad, hker x]
  simp only [Kker, Jrot, smul_add, smul_smul]
  rw [integral_add ((hint 1).neg.smul_const (e 0) |>.congr ?_) ((hint 0).smul_const (e 1)),
    integral_smul_const, integral_smul_const, ← integral_neg]
  · congr 1
    · congr 1
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp only
      ring
    · congr 1
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp only
      ring
  · exact Eventually.of_forall fun y ↦ by simp only [Pi.neg_apply, neg_smul, mul_neg]

/-- `∫_{|z| < R} |z|⁻¹ = 2π R`. -/
private theorem biotSavart_sup_aux1 (R : ℝ) (hR : 0 < R) :
    ∫ z in ball (0 : R2) R, ‖z‖⁻¹ = 2 * π * R := by
  rw [← integral_indicator measurableSet_ball]
  let E : R2 ≃ᵐ ℝ × ℝ := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hE : MeasurePreserving E volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (volume_preserving_finTwoArrow ℝ)
  let g : ℝ × ℝ → ℝ := fun p ↦
    if p.1 ^ 2 + p.2 ^ 2 < R ^ 2 then (Real.sqrt (p.1 ^ 2 + p.2 ^ 2))⁻¹ else 0
  have hEz : ∀ z : R2, E z = (z 0, z 1) := by
    intro z; rfl
  have hg : ∀ z : R2, (ball (0 : R2) R).indicator (fun z ↦ ‖z‖⁻¹) z = g (E z) := by
    intro z
    have hn : ‖z‖ = Real.sqrt ((z 0) ^ 2 + (z 1) ^ 2) := by
      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, sq_abs]
    have hball : z ∈ ball (0 : R2) R ↔ (z 0) ^ 2 + (z 1) ^ 2 < R ^ 2 := by
      rw [mem_ball, dist_zero_right, hn, Real.sqrt_lt' hR]
    rw [hEz]
    by_cases h : z ∈ ball (0 : R2) R
    · rw [indicator_of_mem h]; simp only [g, ite_eq_left (hball.mp h), hn]
    · rw [indicator_of_notMem h]; simp only [g, ite_eq_right (fun h' ↦ h (hball.mpr h'))]
  simp_rw [hg]
  rw [hE.integral_comp' (g := g), ← integral_comp_polarCoord_symm g]
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  have hint : ∀ p ∈ polarCoord.target,
      p.1 • g (polarCoord.symm p) = (Iio R ×ˢ (univ : Set ℝ)).indicator (fun _ ↦ (1 : ℝ)) p := by
    intro p hp
    rw [htarget] at hp
    have hr : 0 < p.1 := hp.1
    have hsq : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      nlinarith [Real.cos_sq_add_sin_sq p.2]
    simp only [g, polarCoord_symm_apply, hsq, Real.sqrt_sq hr.le, smul_eq_mul]
    by_cases h : p.1 < R
    · rw [ite_eq_left (by nlinarith), indicator_of_mem (by exact ⟨h, mem_univ _⟩)]
      field_simp
    · rw [ite_eq_right (by nlinarith), indicator_of_notMem (fun h' ↦ h (And.left h'))]
      ring
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hint, htarget,
    integral_indicator (measurableSet_Iio.prod MeasurableSet.univ), Measure.restrict_restrict
      (measurableSet_Iio.prod MeasurableSet.univ)]
  rw [show (Iio R ×ˢ (univ : Set ℝ)) ∩ (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) = Ioo 0 R ×ˢ Ioo (-π) π by
    ext p; simp [and_comm, and_assoc, and_left_comm]]
  simp only [integral_const, smul_eq_mul, mul_one]
  rw [measureReal_restrict_apply_univ, measureReal_def, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioo, Real.volume_Ioo, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  ring

/-- `z ↦ |z|⁻¹` is integrable on every disc about the origin. -/
private theorem biotSavart_sup_aux2 (R : ℝ) (hR : 0 < R) :
    IntegrableOn (fun z : R2 ↦ ‖z‖⁻¹) (ball (0 : R2) R) volume := by
  apply Integrable.of_integral_ne_zero
  rw [biotSavart_sup_aux1 R hR]
  positivity

/-- `y ↦ |x - y|⁻¹` restricted to the disc of radius `R` about `x` is integrable with integral
`2π R`. -/
theorem biotSavart_sup_aux3 (x : R2) (R : ℝ) (hR : 0 < R) :
    Integrable ((ball x R).indicator (fun y : R2 ↦ ‖x - y‖⁻¹)) volume ∧
    ∫ y, (ball x R).indicator (fun y : R2 ↦ ‖x - y‖⁻¹) y = 2 * π * R := by
  have hshift : ∀ z : R2, (ball x R).indicator (fun y : R2 ↦ ‖x - y‖⁻¹) (z + x)
      = (ball (0 : R2) R).indicator (fun z : R2 ↦ ‖z‖⁻¹) z := by
    intro z
    have hmem : z + x ∈ ball x R ↔ z ∈ ball (0 : R2) R := by norm_num
    by_cases h : z ∈ ball (0 : R2) R
    · rw [indicator_of_mem (hmem.mpr h), indicator_of_mem h]
      simp
    · rw [indicator_of_notMem (fun h' ↦ h (hmem.mp h')), indicator_of_notMem h]
  have hint0 : Integrable ((ball (0 : R2) R).indicator (fun z : R2 ↦ ‖z‖⁻¹)) volume :=
    (biotSavart_sup_aux2 R hR).integrable_indicator measurableSet_ball
  constructor
  · have heq : (ball x R).indicator (fun y : R2 ↦ ‖x - y‖⁻¹)
        = fun y ↦ (ball (0 : R2) R).indicator (fun z : R2 ↦ ‖z‖⁻¹) (y + -x) := by
      funext y
      rw [← hshift (y + -x)]
      simp
    rw [heq]
    exact hint0.comp_add_right (-x)
  · rw [← integral_add_right_eq_self _ x]
    simp_rw [hshift]
    rw [integral_indicator measurableSet_ball, biotSavart_sup_aux1 R hR]

/-- The sup bound `|u x| ≤ 2 ρ M` for a vorticity bounded by `M` and supported in `B_ρ`. -/
theorem biotSavart_sup (hP : PotentialTheoryR2) (ρ : ℝ) (hρ : 0 < ρ) (ζ : R2 → ℝ)
    (hζ : ContDiff ℝ ∞ ζ)
    (hs : tsupport ζ ⊆ ball (0 : R2) ρ) (M : ℝ) (hM : ∀ y, |ζ y| ≤ M) :
    ∀ x : R2, ‖biotSavart ζ x‖ ≤ 2 * ρ * M := by
  intro x
  have hc : HasCompactSupport ζ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) ρ) (isClosed_tsupport ζ)
      (hs.trans ball_subset_closedBall)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  rw [biotSavart_kernel hP ζ hζ hc x]
  set g : R2 → ℝ := fun y ↦ M * (2 * π)⁻¹ *
    ((ball x ρ).indicator (fun y : R2 ↦ ‖x - y‖⁻¹) y + (ball (0 : R2) ρ).indicator (fun _ ↦ ρ⁻¹) y)
    with hgdef
  have hg_nonneg : ∀ y, 0 ≤ g y := by
    intro y
    have h1 : 0 ≤ (ball x ρ).indicator (fun y : R2 ↦ ‖x - y‖⁻¹) y :=
      indicator_nonneg (fun z _ ↦ by positivity) y
    have h2 : 0 ≤ (ball (0 : R2) ρ).indicator (fun _ : R2 ↦ ρ⁻¹) y :=
      indicator_nonneg (fun z _ ↦ by positivity) y
    positivity
  have hkey : ∀ y, ‖ζ y • Kker (x - y)‖ ≤ g y := by
    intro y
    by_cases hy : y ∈ ball (0 : R2) ρ
    · rw [norm_smul, Real.norm_eq_abs]
      have hK : ‖Kker (x - y)‖ ≤ (2 * π)⁻¹ *
          ((ball x ρ).indicator (fun y : R2 ↦ ‖x - y‖⁻¹) y
            + (ball (0 : R2) ρ).indicator (fun _ ↦ ρ⁻¹) y) := by
        rw [indicator_of_mem hy]
        by_cases hxy : x = y
        · subst hxy
          have : Kker (0 : R2) = 0 := by simp [Kker, gradG, Jrot]
          rw [sub_self, this, norm_zero]
          have h1 : 0 ≤ (ball x ρ).indicator (fun y : R2 ↦ ‖x - y‖⁻¹) x :=
            indicator_nonneg (fun z _ ↦ by positivity) x
          positivity
        · have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
          rw [Kker_norm (x - y) hne]
          by_cases hlt : y ∈ ball x ρ
          · rw [indicator_of_mem hlt]
            have : 0 < ‖x - y‖ := norm_pos_iff.mpr hne
            rw [mul_inv, mul_add]
            have h2 : 0 ≤ (2 * π)⁻¹ * ρ⁻¹ := by positivity
            linarith
          · rw [indicator_of_notMem hlt, zero_add]
            have hge : ρ ≤ ‖x - y‖ := by
              rw [mem_ball, dist_comm, dist_eq_norm] at hlt
              exact not_lt.mp hlt
            rw [mul_inv]
            gcongr
      calc |ζ y| * ‖Kker (x - y)‖ ≤ M * ((2 * π)⁻¹ *
          ((ball x ρ).indicator (fun y : R2 ↦ ‖x - y‖⁻¹) y
            + (ball (0 : R2) ρ).indicator (fun _ ↦ ρ⁻¹) y)) := by
            gcongr
            exact hM y
        _ = g y := by rw [hgdef]; ring
    · have hζ0 : ζ y = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hs h))
      rw [hζ0, zero_smul, norm_zero]
      exact hg_nonneg y
  obtain ⟨hI1, hV1⟩ := biotSavart_sup_aux3 x ρ hρ
  have hI2 : Integrable ((ball (0 : R2) ρ).indicator (fun _ : R2 ↦ (ρ⁻¹ : ℝ))) volume := by
    apply IntegrableOn.integrable_indicator _ measurableSet_ball
    exact integrableOn_const (by
      rw [EuclideanSpace.volume_ball_fin_two]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
  have hgi : Integrable g volume := by fun_prop
  have hV2 : ∫ y, (ball (0 : R2) ρ).indicator (fun _ : R2 ↦ (ρ⁻¹ : ℝ)) y = ρ⁻¹ * (π * ρ ^ 2) := by
    rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_comm]
    congr 1
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
      ← ENNReal.ofReal_pow hρ.le, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal Real.pi_pos.le]
    ring
  calc ‖∫ y, ζ y • Kker (x - y)‖ ≤ ∫ y, ‖ζ y • Kker (x - y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, g y := integral_mono_of_nonneg (Eventually.of_forall fun y ↦ norm_nonneg _) hgi
        (Eventually.of_forall hkey)
    _ = M * (2 * π)⁻¹ * (2 * π * ρ + ρ⁻¹ * (π * ρ ^ 2)) := by
        rw [hgdef, integral_const_mul, integral_add hI1 hI2, hV1, hV2]
    _ = (3 / 2) * ρ * M := by field_simp; ring
    _ ≤ 2 * ρ * M := by nlinarith

/-- First order decay `|u x| ≤ ρ^2 M / |x|` for `|x| ≥ 2ρ`. -/
theorem biotSavart_decay_one (hP : PotentialTheoryR2) (ρ : ℝ) (hρ : 0 < ρ) (ζ : R2 → ℝ)
    (hζ : ContDiff ℝ ∞ ζ) (hs : tsupport ζ ⊆ ball (0 : R2) ρ) (M : ℝ) (hM : ∀ y, |ζ y| ≤ M) :
    ∀ x : R2, 2 * ρ ≤ ‖x‖ → ‖biotSavart ζ x‖ ≤ ρ ^ 2 * M / ‖x‖ := by
  intro x hx
  have hc : HasCompactSupport ζ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) ρ) (isClosed_tsupport ζ)
      (hs.trans ball_subset_closedBall)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hxpos : 0 < ‖x‖ := by linarith
  rw [biotSavart_kernel hP ζ hζ hc x]
  set g : R2 → ℝ := fun y ↦ (ball (0 : R2) ρ).indicator (fun _ ↦ M * (π * ‖x‖)⁻¹) y with hgdef
  have hg_nonneg : ∀ y, 0 ≤ g y := fun y ↦ indicator_nonneg (fun z _ ↦ by positivity) y
  have hkey : ∀ y, ‖ζ y • Kker (x - y)‖ ≤ g y := by
    intro y
    by_cases hy : y ∈ ball (0 : R2) ρ
    · rw [hgdef]
      simp only [indicator_of_mem hy]
      rw [norm_smul, Real.norm_eq_abs]
      have hy' : ‖y‖ < ρ := by simpa [mem_ball, dist_zero_right] using hy
      have hxy : ‖x‖ / 2 ≤ ‖x - y‖ := by
        have := norm_sub_norm_le x y
        linarith
      have hne : x - y ≠ 0 := fun h ↦ by rw [h, norm_zero] at hxy; linarith
      rw [Kker_norm (x - y) hne]
      have hK : (2 * π * ‖x - y‖)⁻¹ ≤ (π * ‖x‖)⁻¹ := by
        rw [inv_le_inv₀ (by positivity) (by positivity)]
        nlinarith [Real.pi_pos]
      calc |ζ y| * (2 * π * ‖x - y‖)⁻¹ ≤ M * (π * ‖x‖)⁻¹ := by gcongr; exact hM y
        _ = M * (π * ‖x‖)⁻¹ := rfl
    · have hζ0 : ζ y = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hs h))
      rw [hζ0, zero_smul, norm_zero]
      exact hg_nonneg y
  have hgi : Integrable g volume := by
    rw [hgdef]
    apply IntegrableOn.integrable_indicator _ measurableSet_ball
    exact integrableOn_const (by
      rw [EuclideanSpace.volume_ball_fin_two]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
  have hV : ∫ y, g y = M * (π * ‖x‖)⁻¹ * (π * ρ ^ 2) := by
    rw [hgdef, integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_comm]
    congr 1
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
      ← ENNReal.ofReal_pow hρ.le, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal Real.pi_pos.le]
    ring
  calc ‖∫ y, ζ y • Kker (x - y)‖ ≤ ∫ y, ‖ζ y • Kker (x - y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, g y := integral_mono_of_nonneg (Eventually.of_forall fun y ↦ norm_nonneg _) hgi
        (Eventually.of_forall hkey)
    _ = M * (π * ‖x‖)⁻¹ * (π * ρ ^ 2) := hV
    _ = ρ ^ 2 * M / ‖x‖ := by field_simp

/-- The Biot-Savart kernel is measurable. -/
private theorem biotSavart_decay_two_aux0 : Measurable Kker := by
  have hJ : Continuous Jrot := by
    unfold Jrot
    fun_prop
  have hg : Measurable gradG := by
    unfold gradG
    exact (measurable_const.mul ((measurable_norm.pow_const 2).inv)).smul measurable_id
  exact hJ.measurable.comp hg

/-- The quarter turn is linear. -/
private theorem biotSavart_decay_two_aux2 (a : ℝ) (v w : R2) :
    Jrot (a • v) = a • Jrot v ∧ Jrot (v - w) = Jrot v - Jrot w := by
  constructor
  · ext i; fin_cases i <;> simp [Jrot, e]
  · ext i; fin_cases i <;> simp [Jrot, e]; ring

/-- `|Kker z - Kker x| ≤ 3 |z - x| / |x|^2` for `|x| / 2 ≤ |z| ≤ 3|x| / 2`. -/
private theorem biotSavart_decay_two_aux3 (x z : R2) (hx : x ≠ 0) (hz1 : ‖x‖ / 2 ≤ ‖z‖)
    (hz2 : ‖z‖ ≤ 3 / 2 * ‖x‖) : ‖Kker z - Kker x‖ ≤ 3 * ‖z - x‖ / ‖x‖ ^ 2 := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hzn : 0 < ‖z‖ := by linarith
  have hz : z ≠ 0 := norm_pos_iff.mp hzn
  have hK : ∀ v : R2, Kker v = ((2 * π)⁻¹ * (‖v‖ ^ 2)⁻¹) • Jrot v := by
    intro v; unfold Kker gradG; exact (biotSavart_decay_two_aux2 _ v v).1
  rw [hK z, hK x]
  set cz := (2 * π)⁻¹ * (‖z‖ ^ 2)⁻¹ with hcz
  set cx := (2 * π)⁻¹ * (‖x‖ ^ 2)⁻¹ with hcx
  have hsplit : cz • Jrot z - cx • Jrot x = cz • Jrot (z - x) + (cz - cx) • Jrot x := by
    rw [(biotSavart_decay_two_aux2 cz z x).2, smul_sub, sub_smul]; abel
  rw [hsplit]
  have hcz0 : 0 ≤ cz := by positivity
  have h1 : ‖cz • Jrot (z - x)‖ ≤ (2 * π)⁻¹ * (4 / ‖x‖ ^ 2) * ‖z - x‖ := by
    rw [norm_smul, biotSavart_kernel_aux5, Real.norm_eq_abs, abs_of_nonneg hcz0, hcz]
    gcongr
    rw [inv_le_comm₀ (by positivity) (by positivity)]
    have : ‖x‖ ^ 2 / 4 ≤ ‖z‖ ^ 2 := by nlinarith
    calc (4 / ‖x‖ ^ 2)⁻¹ = ‖x‖ ^ 2 / 4 := by rw [inv_div]
      _ ≤ ‖z‖ ^ 2 := this
  have h2 : ‖(cz - cx) • Jrot x‖ ≤ (2 * π)⁻¹ * (10 / ‖x‖ ^ 2) * ‖z - x‖ := by
    rw [norm_smul, biotSavart_kernel_aux5, Real.norm_eq_abs, hcz, hcx, ← mul_sub, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * π)⁻¹)]
    have hdiff : |(‖z‖ ^ 2)⁻¹ - (‖x‖ ^ 2)⁻¹| = |‖x‖ ^ 2 - ‖z‖ ^ 2| / (‖z‖ ^ 2 * ‖x‖ ^ 2) := by
      rw [inv_sub_inv (by positivity) (by positivity), abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < ‖z‖ ^ 2 * ‖x‖ ^ 2)]
    have hsq : |‖x‖ ^ 2 - ‖z‖ ^ 2| ≤ (5 / 2 * ‖x‖) * ‖z - x‖ := by
      have h := abs_norm_sub_norm_le x z
      rw [show ‖x‖ ^ 2 - ‖z‖ ^ 2 = (‖x‖ - ‖z‖) * (‖x‖ + ‖z‖) by ring, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < ‖x‖ + ‖z‖), norm_sub_rev z x]
      calc |‖x‖ - ‖z‖| * (‖x‖ + ‖z‖) ≤ ‖x - z‖ * (5 / 2 * ‖x‖) := by gcongr; linarith
        _ = 5 / 2 * ‖x‖ * ‖x - z‖ := by ring
    rw [hdiff]
    have hzx : ‖x‖ ^ 2 / 4 ≤ ‖z‖ ^ 2 := by nlinarith
    calc (2 * π)⁻¹ * (|‖x‖ ^ 2 - ‖z‖ ^ 2| / (‖z‖ ^ 2 * ‖x‖ ^ 2)) * ‖x‖
        ≤ (2 * π)⁻¹ * ((5 / 2 * ‖x‖) * ‖z - x‖ / (‖x‖ ^ 2 / 4 * ‖x‖ ^ 2)) * ‖x‖ := by
          gcongr
      _ = (2 * π)⁻¹ * (10 / ‖x‖ ^ 2) * ‖z - x‖ := by field_simp; ring
  calc ‖cz • Jrot (z - x) + (cz - cx) • Jrot x‖
      ≤ ‖cz • Jrot (z - x)‖ + ‖(cz - cx) • Jrot x‖ := norm_add_le _ _
    _ ≤ (2 * π)⁻¹ * (4 / ‖x‖ ^ 2) * ‖z - x‖ + (2 * π)⁻¹ * (10 / ‖x‖ ^ 2) * ‖z - x‖ := by linarith
    _ = (7 / π) * (‖z - x‖ / ‖x‖ ^ 2) := by field_simp; ring
    _ ≤ 3 * (‖z - x‖ / ‖x‖ ^ 2) := by
        gcongr
        rw [div_le_iff₀ Real.pi_pos]
        nlinarith [Real.pi_gt_three]
    _ = 3 * ‖z - x‖ / ‖x‖ ^ 2 := by ring

/-- Second order decay for mean zero vorticity: `|u x| ≤ C M / |x|^2` for `|x| ≥ 2ρ`. -/
theorem biotSavart_decay_two (hP : PotentialTheoryR2) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ C : ℝ, ∀ ζ : R2 → ℝ, ContDiff ℝ ∞ ζ → tsupport ζ ⊆ ball (0 : R2) ρ → ∫ y, ζ y = 0 →
      ∀ M : ℝ, (∀ y, |ζ y| ≤ M) → ∀ x : R2, 2 * ρ ≤ ‖x‖ → ‖biotSavart ζ x‖ ≤ C * M / ‖x‖ ^ 2 := by
  refine ⟨3 * ρ * (π * ρ ^ 2), ?_⟩
  intro ζ hζ hs h0 M hM x hx
  have hc : HasCompactSupport ζ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) ρ) (isClosed_tsupport ζ)
      (hs.trans ball_subset_closedBall)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hxpos : 0 < ‖x‖ := by linarith
  have hx0 : x ≠ 0 := norm_pos_iff.mp hxpos
  rw [biotSavart_kernel hP ζ hζ hc x]
  have hζi : Integrable ζ volume := hζ.continuous.integrable_of_hasCompactSupport hc
  have hmeas : AEStronglyMeasurable (fun y ↦ ζ y • Kker (x - y)) volume := by
    apply (hζ.continuous.aestronglyMeasurable).smul
    exact (biotSavart_decay_two_aux0.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  set g : R2 → ℝ := fun y ↦ (ball (0 : R2) ρ).indicator (fun _ ↦ M * (3 * ρ / ‖x‖ ^ 2)) y with hgdef
  have hg_nonneg : ∀ y, 0 ≤ g y := fun y ↦ indicator_nonneg (fun z _ ↦ by positivity) y
  have hkey : ∀ y, ‖ζ y • Kker (x - y) - ζ y • Kker x‖ ≤ g y := by
    intro y
    by_cases hy : y ∈ ball (0 : R2) ρ
    · rw [hgdef]
      simp only [indicator_of_mem hy]
      rw [← smul_sub, norm_smul, Real.norm_eq_abs]
      have hy' : ‖y‖ < ρ := by simpa [mem_ball, dist_zero_right] using hy
      have hz1 : ‖x‖ / 2 ≤ ‖x - y‖ := by
        have := norm_sub_norm_le x y; linarith
      have hz2 : ‖x - y‖ ≤ 3 / 2 * ‖x‖ := by
        have := norm_sub_le x y; linarith
      have hKd := biotSavart_decay_two_aux3 x (x - y) hx0 hz1 hz2
      rw [show x - y - x = -y by abel, norm_neg] at hKd
      calc |ζ y| * ‖Kker (x - y) - Kker x‖ ≤ M * (3 * ‖y‖ / ‖x‖ ^ 2) := by
            gcongr; exact hM y
        _ ≤ M * (3 * ρ / ‖x‖ ^ 2) := by gcongr
    · have hζ0 : ζ y = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hs h))
      rw [hζ0, zero_smul, zero_smul, sub_zero, norm_zero]
      exact hg_nonneg y
  have hgi : Integrable g volume := by
    rw [hgdef]
    apply IntegrableOn.integrable_indicator _ measurableSet_ball
    exact integrableOn_const (by
      rw [EuclideanSpace.volume_ball_fin_two]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
  have hV : ∫ y, g y = M * (3 * ρ / ‖x‖ ^ 2) * (π * ρ ^ 2) := by
    rw [hgdef, integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_comm]
    congr 1
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
      ← ENNReal.ofReal_pow hρ.le, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal Real.pi_pos.le]
    ring
  have h2i : Integrable (fun y ↦ ζ y • Kker x) volume := hζi.smul_const _
  have h2v : ∫ y, ζ y • Kker x = 0 := by rw [integral_smul_const, h0, zero_smul]
  have hdi : Integrable (fun y ↦ ζ y • Kker (x - y) - ζ y • Kker x) volume :=
    Integrable.mono' hgi (hmeas.sub h2i.aestronglyMeasurable) (Eventually.of_forall hkey)
  have h1i : Integrable (fun y ↦ ζ y • Kker (x - y)) volume := by
    have := hdi.add h2i
    refine this.congr (Eventually.of_forall fun y ↦ ?_)
    simp
  have hrew : ∫ y, ζ y • Kker (x - y) = ∫ y, (ζ y • Kker (x - y) - ζ y • Kker x) := by
    rw [integral_sub h1i h2i, h2v, sub_zero]
  rw [hrew]
  calc ‖∫ y, (ζ y • Kker (x - y) - ζ y • Kker x)‖
      ≤ ∫ y, ‖ζ y • Kker (x - y) - ζ y • Kker x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, g y := integral_mono_of_nonneg (Eventually.of_forall fun y ↦ norm_nonneg _) hgi
        (Eventually.of_forall hkey)
    _ = M * (3 * ρ / ‖x‖ ^ 2) * (π * ρ ^ 2) := hV
    _ = 3 * ρ * (π * ρ ^ 2) * M / ‖x‖ ^ 2 := by field_simp

/-- `x ↦ A / (1 + |x|)^2` is square integrable on the plane. -/
private theorem biotSavart_memLp_aux (A : ℝ) : MemLp (fun x : R2 ↦ A / (1 + ‖x‖) ^ 2) 2 volume := by
  have hcont : Continuous (fun x : R2 ↦ A / (1 + ‖x‖) ^ 2) := by
    apply Continuous.div continuous_const (by fun_prop)
    intro x; positivity
  rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
  have h := (integrable_one_add_norm (E := R2) (μ := volume) (r := 4)
    (by rw [finrank_euclideanSpace, Fintype.card_fin]; norm_num)).const_mul (A ^ 2)
  refine h.congr (Eventually.of_forall fun x ↦ ?_)
  have hpos : 0 < 1 + ‖x‖ := by positivity
  simp only
  rw [Real.rpow_neg hpos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp

/-- The velocity of a mean zero vorticity bounded by `M` and supported in `B_ρ` is square integrable
with `|u|_{L^2} ≤ C M`. -/
theorem biotSavart_memLp (hP : PotentialTheoryR2) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ C : ℝ≥0, ∀ ζ : R2 → ℝ, ContDiff ℝ ∞ ζ → tsupport ζ ⊆ ball (0 : R2) ρ → ∫ y, ζ y = 0 →
      ∀ M : ℝ, (∀ y, |ζ y| ≤ M) →
        MemLp (biotSavart ζ) 2 volume ∧ eLpNorm (biotSavart ζ) 2 volume ≤ C * ENNReal.ofReal M := by
  obtain ⟨C₂, hC₂⟩ := biotSavart_decay_two hP ρ hρ
  set A : ℝ := 2 * ρ * (1 + 2 * ρ) ^ 2 + max C₂ 0 * (1 + (2 * ρ)⁻¹) ^ 2 with hAdef
  have hA0 : 0 ≤ A := by positivity
  set h : R2 → ℝ := fun x ↦ A / (1 + ‖x‖) ^ 2 with hhdef
  have hh : MemLp h 2 volume := biotSavart_memLp_aux A
  have hhnn : ∀ x, 0 ≤ h x := fun x ↦ by positivity
  refine ⟨(eLpNorm h 2 volume).toNNReal, ?_⟩
  intro ζ hζ hs h0 M hM
  have hc : HasCompactSupport ζ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) ρ) (isClosed_tsupport ζ)
      (hs.trans ball_subset_closedBall)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hpt : ∀ x, ‖biotSavart ζ x‖ ≤ M * h x := by
    intro x
    have hxn : 0 ≤ ‖x‖ := norm_nonneg x
    by_cases hx : 2 * ρ ≤ ‖x‖
    · have h1 := hC₂ ζ hζ hs h0 M hM x hx
      have hxpos : 0 < ‖x‖ := by linarith
      have hfrac : 1 / ‖x‖ ^ 2 ≤ (1 + (2 * ρ)⁻¹) ^ 2 / (1 + ‖x‖) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have hle : 1 + ‖x‖ ≤ (1 + (2 * ρ)⁻¹) * ‖x‖ := by
          have : 1 ≤ (2 * ρ)⁻¹ * ‖x‖ := by
            rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
          nlinarith
        calc (1 + ‖x‖) ^ 2 ≤ ((1 + (2 * ρ)⁻¹) * ‖x‖) ^ 2 := by gcongr
          _ = (1 + (2 * ρ)⁻¹) ^ 2 * ‖x‖ ^ 2 := by ring
      calc ‖biotSavart ζ x‖ ≤ C₂ * M / ‖x‖ ^ 2 := h1
        _ ≤ max C₂ 0 * M / ‖x‖ ^ 2 := by gcongr; exact le_max_left _ _
        _ = max C₂ 0 * M * (1 / ‖x‖ ^ 2) := by ring
        _ ≤ max C₂ 0 * M * ((1 + (2 * ρ)⁻¹) ^ 2 / (1 + ‖x‖) ^ 2) := by gcongr
        _ = M * ((max C₂ 0 * (1 + (2 * ρ)⁻¹) ^ 2) / (1 + ‖x‖) ^ 2) := by ring
        _ ≤ M * h x := by
            apply mul_le_mul_of_nonneg_left _ hM0
            change _ ≤ A / (1 + ‖x‖) ^ 2
            apply div_le_div_of_nonneg_right _ (by positivity)
            rw [hAdef]
            nlinarith [sq_nonneg (1 + 2 * ρ)]
    · rw [not_le] at hx
      have h1 := biotSavart_sup hP ρ hρ ζ hζ hs M hM x
      calc ‖biotSavart ζ x‖ ≤ 2 * ρ * M := h1
        _ = M * (2 * ρ * (1 + 2 * ρ) ^ 2 / (1 + 2 * ρ) ^ 2) := by field_simp
        _ ≤ M * (2 * ρ * (1 + 2 * ρ) ^ 2 / (1 + ‖x‖) ^ 2) := by gcongr
        _ ≤ M * h x := by
            apply mul_le_mul_of_nonneg_left _ hM0
            change _ ≤ A / (1 + ‖x‖) ^ 2
            apply div_le_div_of_nonneg_right _ (by positivity)
            rw [hAdef]
            nlinarith [sq_nonneg (1 + (2 * ρ)⁻¹), le_max_right C₂ 0]
  have hmeasB : AEStronglyMeasurable (biotSavart ζ) volume :=
    (biotSavart_contDiff hP ζ hζ hc).continuous.aestronglyMeasurable
  have hle : ∀ᵐ x ∂volume, ‖biotSavart ζ x‖ ≤ ‖(M • h) x‖ := Eventually.of_forall fun x ↦ by
    rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hM0 (hhnn x))]
    exact hpt x
  constructor
  · exact (hh.const_smul M).of_le hmeasB hle
  · calc eLpNorm (biotSavart ζ) 2 volume ≤ eLpNorm (M • h) 2 volume :=
        eLpNorm_mono_ae hmeasB hle
      _ = ‖M‖ₑ * eLpNorm h 2 volume := eLpNorm_const_smul M h 2 volume
      _ = ((eLpNorm h 2 volume).toNNReal : ℝ≥0∞) * ENNReal.ofReal M := by
          rw [ENNReal.coe_toNNReal hh.eLpNorm_ne_top, Real.eNorm_eq_ofReal hM0, mul_comm]

/-- The Biot-Savart velocity as the convolution `ζ * Kker`. -/
private theorem biotSavart_fderiv_bounded_aux2 (hP : PotentialTheoryR2) (ζ : R2 → ℝ)
    (hζ : ContDiff ℝ ∞ ζ)
    (hc : HasCompactSupport ζ) :
    biotSavart ζ = MeasureTheory.convolution ζ Kker (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
  funext x
  rw [biotSavart_kernel hP ζ hζ hc x]
  simp [MeasureTheory.convolution]

/-- The derivative of the velocity in the direction `v` is the velocity of `Dζ v`. -/
private theorem biotSavart_fderiv_bounded_aux3 (hP : PotentialTheoryR2) (ζ : R2 → ℝ)
    (hζ : ContDiff ℝ ∞ ζ)
    (hc : HasCompactSupport ζ) (x v : R2) :
    DifferentiableAt ℝ (biotSavart ζ) x ∧
      fderiv ℝ (biotSavart ζ) x v = biotSavart (fun y ↦ fderiv ℝ ζ y v) x := by
  have hζ1 : ContDiff ℝ 1 ζ := hζ.of_le (by exact_mod_cast le_top)
  have hD := hc.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume) hζ1
    biotSavart_kernel_aux6.2 x
  rw [← biotSavart_fderiv_bounded_aux2 hP ζ hζ hc] at hD
  refine ⟨hD.differentiableAt, ?_⟩
  rw [hD.fderiv]
  have hcf : HasCompactSupport (fderiv ℝ ζ) := hc.fderiv ℝ
  have hex := hcf.convolutionExists_left ((ContinuousLinearMap.lsmul ℝ ℝ).precompL R2)
    (μ := volume) (hζ.continuous_fderiv (by simp)) biotSavart_kernel_aux6.2 x
  have hv_smooth : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ ζ y v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (contDiff_infty_iff_fderiv.mp hζ).2
  have hv_c : HasCompactSupport (fun y ↦ fderiv ℝ ζ y v) := hc.fderiv_apply ℝ v
  rw [biotSavart_kernel hP _ hv_smooth hv_c x]
  unfold MeasureTheory.convolution
  rw [ContinuousLinearMap.integral_apply hex v]
  simp

/-- `|Du| ≤ C M` when the first partials of the vorticity are bounded by `M` and it is supported in
`B_ρ`. -/
theorem biotSavart_fderiv_bounded (hP : PotentialTheoryR2) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ C : ℝ, ∀ ζ : R2 → ℝ, ContDiff ℝ ∞ ζ → tsupport ζ ⊆ ball (0 : R2) ρ →
      ∀ M : ℝ, (∀ y, ∀ i : Fin 2, |pd i ζ y| ≤ M) → ∀ x, ‖fderiv ℝ (biotSavart ζ) x‖ ≤ C * M := by
  refine ⟨4 * ρ, ?_⟩
  intro ζ hζ hs M hM x
  have hc : HasCompactSupport ζ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) ρ) (isClosed_tsupport ζ)
      (hs.trans ball_subset_closedBall)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [(biotSavart_fderiv_bounded_aux3 hP ζ hζ hc x v).2]
  have hv_smooth : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ ζ y v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (contDiff_infty_iff_fderiv.mp hζ).2
  have hv_s : tsupport (fun y ↦ fderiv ℝ ζ y v) ⊆ ball (0 : R2) ρ :=
    (tsupport_fderiv_apply_subset ℝ v).trans hs
  have hvi : ∀ i : Fin 2, |v i| ≤ ‖v‖ := fun i ↦ by
    have := PiLp.norm_apply_le v i; simpa using this
  have hbound : ∀ y, |fderiv ℝ ζ y v| ≤ 2 * ‖v‖ * M := by
    intro y
    have hv : v = (v 0) • e 0 + (v 1) • e 1 := by
      ext i; fin_cases i <;> simp [e]
    have hlin : fderiv ℝ ζ y v = v 0 * fderiv ℝ ζ y (e 0) + v 1 * fderiv ℝ ζ y (e 1) := by
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hlin]
    have h0 := hM y 0; have h1 := hM y 1
    unfold pd at h0 h1
    calc |v 0 * fderiv ℝ ζ y (e 0) + v 1 * fderiv ℝ ζ y (e 1)|
        ≤ |v 0| * |fderiv ℝ ζ y (e 0)| + |v 1| * |fderiv ℝ ζ y (e 1)| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ ‖v‖ * M + ‖v‖ * M := by gcongr <;> exact hvi _
      _ = 2 * ‖v‖ * M := by ring
  have := biotSavart_sup hP ρ hρ _ hv_smooth hv_s (2 * ‖v‖ * M) hbound x
  calc ‖biotSavart (fun y ↦ fderiv ℝ ζ y v) x‖ ≤ 2 * ρ * (2 * ‖v‖ * M) := this
    _ = 4 * ρ * M * ‖v‖ := by ring

/-- Iterated partials of a smooth compactly supported function are smooth and compactly supported.
-/
private theorem biotSavart_iterPartial_comm_aux (w : List (Fin 2)) :
    ∀ g : R2 → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ContDiff ℝ ∞ (iteratedPartialDeriv w g) ∧ HasCompactSupport (iteratedPartialDeriv w g) := by
  induction w with
  | nil => intro g hg hc; exact ⟨hg, hc⟩
  | cons j w ih =>
    intro g hg hc
    obtain ⟨h1, h2⟩ := ih g hg hc
    refine ⟨?_, ?_⟩
    · change ContDiff ℝ ∞ (fun x ↦ fderiv ℝ (iteratedPartialDeriv w g) x (e j))
      exact (ContinuousLinearMap.apply ℝ ℝ (e j)).contDiff.comp (contDiff_infty_iff_fderiv.mp h1).2
    · change HasCompactSupport (fun x ↦ fderiv ℝ (iteratedPartialDeriv w g) x (e j))
      exact h2.fderiv_apply ℝ (e j)

/-- Iterated partials commute with the Biot-Savart law, componentwise. -/
theorem biotSavart_iterPartial_comm (hP : PotentialTheoryR2) (r : R2 → ℝ) (hr : ContDiff ℝ ∞ r)
    (hc : HasCompactSupport r) (w : List (Fin 2)) (i : Fin 2) :
    iteratedPartialDeriv w (fun x ↦ biotSavart r x i) = fun x ↦
      biotSavart (iteratedPartialDeriv w r) x i := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    obtain ⟨h1, h2⟩ := biotSavart_iterPartial_comm_aux w r hr hc
    change pd j (iteratedPartialDeriv w fun x ↦ biotSavart r x i) = fun x ↦
        biotSavart (pd j (iteratedPartialDeriv w r)) x i
    rw [ih]
    funext x
    obtain ⟨hD, hv⟩ := biotSavart_fderiv_bounded_aux3 hP (iteratedPartialDeriv w r) h1 h2 x (e j)
    have hcomp : fderiv ℝ (fun y ↦ biotSavart (iteratedPartialDeriv w r) y i) x
        = (EuclideanSpace.proj i).comp (fderiv ℝ (biotSavart (iteratedPartialDeriv w r)) x) := by
      have := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hD.hasFDerivAt).fderiv
      rw [← this]
      rfl
    change fderiv ℝ (fun y ↦ biotSavart (iteratedPartialDeriv w r) y i) x (e j) = _
    rw [hcomp, ContinuousLinearMap.comp_apply, hv]
    rfl

/-- A partial derivative vanishes outside the closed support. -/
theorem lerayQ_ker_auxPdZero (φ : R2 → ℝ) (x : R2) (hx : x ∉ tsupport φ) (i : Fin 2) :
    pd i φ x = 0 := PDE.partialDeriv_eq_zero_of_notMem_tsupport i hx

/-- Partials of a smooth function commute. -/
theorem lerayQ_ker_auxPdComm (φ : R2 → ℝ) (hφ : ContDiff ℝ ∞ φ) (i j : Fin 2) (x : R2) :
    pd i (pd j φ) x = pd j (pd i φ) x := by
  apply partialDeriv_partialDeriv_comm; (apply ContDiff.of_le <;> first | assumption | simp)

end BoussinesqBlowup
