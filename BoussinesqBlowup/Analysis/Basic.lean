/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import PDE.FDeriv.PartialDeriv
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Basic vocabulary of the Cm24 library

Defines the `C^j` norms `cnorm` and `cnormOn`, suprema of `|∂^w g|` over derivative words `w` of
length at most `j`, the mixed partials `mixedPartial`, the Taylor polynomials `taylorTrunc` at the
origin and `taylorBracket` at a point, oddness `IsOdd`, smooth functions supported in the unit disc
(`SmoothCompactSupportInBall`), the advection term `advect`, and the Jacobian matrix
`jacobianAtZero` of a planar vector field at the origin. The opening lemmas give the defining
equations of LeanPDE's `iteratedPartialDeriv` between functions, so that `rw` and `simp` can use
them, and `mul_rpow_le_mul_rpow_of_le` says that the constants `C (log N)^C` of the estimates grow
with `C`.

A few calculus facts shared by the libraries follow: iterated derivatives within sets that agree
near a point, within a subinterval, and of a function that vanishes on the set
(`iteratedDerivWithin_congr_set`, `iteratedDerivWithin_Icc_subset`,
`iteratedDerivWithin_eq_zero_of_eqOn_zero`), the smoothness of the time slices of a function smooth
on a slab (`contDiff_time_slice`), the closure of the interior of a slab
(`closure_interior_Icc_prod_univ`), and the smoothness of a product whose smooth factor has its
support where the other factor is smooth (`contDiff_mul_of_tsupport_subset`).

## Implementation notes

Beyond Mathlib, the library uses LeanPDE for the partial derivatives `∂[i]` and
`iteratedPartialDeriv`, their calculus rules and some of their support lemmas, and SymLean for the
`cas` tactic, which closes a few routine goals.

## References

* D. Córdoba and L. Martínez-Zoroa, *Finite time singularities of smooth solutions for the 2D
  incompressible porous media (IPM) equation with a smooth source*,
  [arXiv:2410.22920v3](https://arxiv.org/abs/2410.22920v3). Definition 2.1 for odd functions.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

open PDE

section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The defining equation of `iteratedPartialDeriv` on a nonempty word, between functions. -/
theorem iteratedPartialDeriv_cons (i : Fin n) (w : List (Fin n)) (f : ℝ^n → E) :
    iteratedPartialDeriv (i :: w) f = ∂[i] (iteratedPartialDeriv w f) := by rfl

/-- The defining equation of `iteratedPartialDeriv` on the empty word, between functions. -/
private theorem iteratedPartialDeriv_nil (f : ℝ^n → E) : iteratedPartialDeriv [] f = f := rfl

/-- Both defining equations of `iteratedPartialDeriv` between functions, as one `simp` argument. -/
theorem iteratedPartialDeriv_word :
    (∀ f : ℝ^n → E, iteratedPartialDeriv [] f = f) ∧
      ∀ (i : Fin n) (w : List (Fin n)) (f : ℝ^n → E),
        iteratedPartialDeriv (i :: w) f = ∂[i] (iteratedPartialDeriv w f) :=
  ⟨iteratedPartialDeriv_nil, iteratedPartialDeriv_cons⟩

end

namespace BoussinesqBlowup

/-- `C L ^ C ≤ Cu L ^ Cu` for `Cu ≥ max C 0` and `L ≥ 1`. -/
theorem mul_rpow_le_mul_rpow_of_le {C Cu L : ℝ} (hC : max C 0 ≤ Cu) (hL : 1 ≤ L) :
    C * L ^ C ≤ Cu * L ^ Cu := by
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hCu : 0 ≤ Cu := (le_max_right _ _).trans hC
  rcases le_or_gt 0 C with h | h
  · rw [max_eq_left h] at hC
    exact mul_le_mul hC (Real.rpow_le_rpow_of_exponent_le hL hC) (Real.rpow_nonneg hL0 _) hCu
  · have h1 : C * L ^ C ≤ 0 := by nlinarith only [h, Real.rpow_nonneg hL0 C]
    exact h1.trans (mul_nonneg hCu (Real.rpow_nonneg hL0 _))

section Calculus

open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Iterated derivatives within two sets that agree near `x` coincide at `x`. -/
theorem iteratedDerivWithin_congr_set {f : ℝ → F} {s t : Set ℝ} {x : ℝ} (h : s =ᶠ[𝓝 x] t)
    (n : ℕ) : iteratedDerivWithin n f s x = iteratedDerivWithin n f t x := by
  simp only [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedFDerivWithin_congr_set h]

/-- Iterated derivatives within a subinterval `[a, b] ⊆ [a₀, b₀]` agree with those within
`[a₀, b₀]`, for functions smooth on `[a₀, b₀]`. -/
theorem iteratedDerivWithin_Icc_subset {f : ℝ → F} {a₀ b₀ a b x : ℝ} {i : ℕ} (hab : a < b)
    (h₀ : a₀ ≤ a) (h₁ : b ≤ b₀) (hf : ContDiffOn ℝ ∞ f (Icc a₀ b₀)) (hx : x ∈ Icc a b) :
    iteratedDerivWithin i f (Icc a b) x = iteratedDerivWithin i f (Icc a₀ b₀) x := by
  have hsub : Icc a b ⊆ Icc a₀ b₀ := Icc_subset_Icc h₀ h₁
  simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
  rw [iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc hab)
      (uniqueDiffOn_Icc (by linarith [hx.1, hx.2]))
    (hf.of_le (by norm_cast; exact le_top)) hx]

/-- A function that vanishes on `J` has all its derivatives within `J` zero at every point of
`J`. -/
theorem iteratedDerivWithin_eq_zero_of_eqOn_zero {φ : ℝ → ℝ} {J : Set ℝ} {t : ℝ} (ht : t ∈ J)
    (n : ℕ) (h : ∀ s ∈ J, φ s = 0) : iteratedDerivWithin n φ J t = 0 := by
  have h0 : EqOn φ (fun _ ↦ (0 : ℝ)) J := fun s hs ↦ h s hs
  rw [iteratedDerivWithin_congr h0 ht, iteratedDerivWithin_const]
  split_ifs <;> simp

/-- A time slice of a function smooth on the slab `S ×ˢ univ` is smooth. -/
theorem contDiff_time_slice {S : Set ℝ} {g : ℝ → E → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × E ↦ g z.1 z.2) (S ×ˢ univ)) {t : ℝ} (ht : t ∈ S) :
    ContDiff ℝ ∞ (g t) := by
  rw [← contDiffOn_univ]
  exact hg.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y _ ↦ ⟨ht, mem_univ y⟩)

/-- The closure of the interior of the slab `[a, b] × X` is the slab, for `a < b`. -/
theorem closure_interior_Icc_prod_univ {X : Type*} [TopologicalSpace X] {a b : ℝ} (hab : a < b) :
    closure (interior (Icc a b ×ˢ (univ : Set X))) = Icc a b ×ˢ univ := by
  rw [interior_prod_eq, interior_Icc, interior_univ, closure_prod_eq, closure_Ioo hab.ne,
    closure_univ]

/-- A product `h f` is smooth when `f` is smooth with closed support inside an open set `U` on
which `h` is smooth. -/
theorem contDiff_mul_of_tsupport_subset {f h : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hh : ContDiffOn ℝ ∞ h U) (hf : ContDiff ℝ ∞ f) (hfU : tsupport f ⊆ U) :
    ContDiff ℝ ∞ (fun x ↦ h x * f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact (hh.contDiffAt (hU.mem_nhds hx)).mul hf.contDiffAt
  · have hx' : x ∉ tsupport f := fun h' ↦ hx (hfU h')
    have h0 : (fun y ↦ h y * f y) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      have : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx'
      filter_upwards [this] with y hy
      simp [hy]
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq h0

end Calculus

end BoussinesqBlowup

namespace BoussinesqBlowup.Analysis

/-- The `C^j` norm of a planar function: the supremum of `|∂^w g x|` over derivative words `w` of
length at most `j` and all points `x`, with values in `ℝ≥0∞` so that every function has one. -/
@[expose] def cnorm (j : ℕ) (g : ℝ^2 → ℝ) : ℝ≥0∞ :=
  ⨆ (w : List (Fin 2)) (_ : w.length ≤ j) (x : ℝ^2), (‖iteratedPartialDeriv w g x‖₊ : ℝ≥0∞)

/-- The `C^j` norm of `g` on `S`: the supremum of `|∂^w g x|` over words `w` of length at most `j`
and points `x ∈ S`. -/
@[expose] def cnormOn {n : ℕ} (S : Set (ℝ^n)) (j : ℕ) (g : ℝ^n → ℝ) : ℝ≥0∞ :=
  ⨆ (w : List (Fin n)) (_ : w.length ≤ j) (x : ℝ^n) (_ : x ∈ S),
    (‖iteratedPartialDeriv w g x‖₊ : ℝ≥0∞)

/-- The mixed partial derivative `∂₀^p ∂₁^q g`, as the iterated partial derivative along the word of
`p` zeros followed by `q` ones. -/
@[expose] def mixedPartial (p q : ℕ) (g : ℝ^2 → ℝ) : ℝ^2 → ℝ :=
  iteratedPartialDeriv (List.replicate p (0 : Fin 2) ++ List.replicate q (1 : Fin 2)) g

/-- The Taylor polynomial of degree `k` of `g` at the origin, evaluated at `x`: the sum over total
degrees `i ≤ k` of `x₀^j x₁^(i-j) / (j! (i-j)!)` times the mixed partial `∂₀^j ∂₁^(i-j) g 0`. -/
@[expose] def taylorTrunc (k : ℕ) (g : ℝ^2 → ℝ) (x : ℝ^2) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (i + 1),
    (x 0) ^ j * (x 1) ^ (i - j) / ((Nat.factorial j : ℝ) * (Nat.factorial (i - j) : ℝ))
      * mixedPartial j (i - j) g 0

/-- The Taylor polynomial of degree `k` at the origin of a planar vector field, componentwise. -/
@[expose] def taylorTruncVec (k : ℕ) (u : ℝ^2 → ℝ^2) (x : ℝ^2) : ℝ^2 :=
  !₂[taylorTrunc k (fun y ↦ u y 0) x, taylorTrunc k (fun y ↦ u y 1) x]

/-- The Taylor polynomial of degree `K` of `f` at `x`, evaluated at the increment `h`: the sum over
`i ≤ K` and `j ≤ i` of `∂₀^(i-j) ∂₁^j f x · h₀^(i-j) h₁^j / ((i-j)! j!)`. -/
@[expose] def taylorBracket (K : ℕ) (f : ℝ^2 → ℝ) (x h : ℝ^2) : ℝ :=
  ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (i + 1),
    mixedPartial (i - j) j f x * (h 0) ^ (i - j) * (h 1) ^ j /
      ((Nat.factorial (i - j) : ℝ) * (Nat.factorial j : ℝ))

/-- A planar function is odd when `f (-x) = -f x` for every `x`. -/
@[expose] def IsOdd (f : ℝ^2 → ℝ) : Prop := ∀ x, f (-x) = -f x

/-- A planar function is smooth, compactly supported, and has its closed support inside the open
unit disc. -/
structure SmoothCompactSupportInBall (f : ℝ^2 → ℝ) : Prop where
  /-- The function is smooth. -/
  smooth : ContDiff ℝ (⊤ : ℕ∞) f
  /-- The function has compact support. -/
  compact : HasCompactSupport f
  /-- The closed support lies in the open unit disc. -/
  support_subset : tsupport f ⊆ Metric.ball (0 : ℝ^2) 1

/-- The advection term `w · ∇ρ` of the velocity field `w` acting on `ρ` at the point `x`. -/
@[expose] def advect (w : ℝ^2 → ℝ^2) (ρ : ℝ^2 → ℝ) (x : ℝ^2) : ℝ :=
  w x 0 * ∂[0] ρ x + w x 1 * ∂[1] ρ x

/-- The Jacobian matrix of a planar vector field at the origin, with entries `J i j = ∂ⱼ uᵢ 0`. -/
@[expose] def jacobianAtZero (u : ℝ^2 → ℝ^2) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ ∂[j] (fun y ↦ u y i) 0

/-- A pointwise bound `b` on all iterated partials of order at most `n` on `S` is a `C^n` bound. -/
theorem cnormOn_le_of_forall {S : Set (ℝ^2)} {n : ℕ} {f : ℝ^2 → ℝ} {b : ℝ}
    (h : ∀ w : List (Fin 2), w.length ≤ n → ∀ x ∈ S, |iteratedPartialDeriv w f x| ≤ b) :
    cnormOn S n f ≤ ENNReal.ofReal b := by
  unfold cnormOn
  refine iSup₂_le fun w hw ↦ iSup₂_le fun x hx ↦ ?_
  calc (‖iteratedPartialDeriv w f x‖₊ : ℝ≥0∞) =
        ENNReal.ofReal ‖iteratedPartialDeriv w f x‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal b := ENNReal.ofReal_le_ofReal ((Real.norm_eq_abs _).le.trans (h w hw x hx))

end BoussinesqBlowup.Analysis
