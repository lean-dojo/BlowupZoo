/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.ParamConvolution

import BoussinesqBlowup.Main
import BoussinesqBlowup.Hypotheses
public import EulerBlowup.Ring3D.Cyl
import PDE.Analysis.Normed.PiLp.CompareExp
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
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
# The Biot–Savart law of space

We define the Newtonian kernel `G3 z = -1 / (4π |z|)` of `R^3`, the vector potential and the
Biot–Savart velocity of a vorticity, and the meridional velocity law `Kaxi` they give on the
half-plane, and we prove the properties of the velocity that the ring construction uses. All the
analysis rests on the hypothesis `PotentialTheoryR3`, which `Lit3.potential_theory_R3` proves.

## Main definitions

* `G3`, `gradG3`: the Newtonian kernel and its gradient.
* `newton3`: the Newtonian potential `G3 * F`.
* `vecPot`, `biotSavart3`: the vector potential `-G3 * ξ`, taken componentwise, and its curl, the
  Biot–Savart velocity.
* `PotentialTheoryR3`: the three facts of potential theory in `R^3` that the construction uses.
* `Kaxi`: the meridional velocity law, the Biot–Savart velocity of an azimuthal lift read in the
  plane `φ = 0`.
* `stokesStream`: the Stokes stream function `r A_φ` of an azimuthal lift.
* `uDes`: the velocity in space of a swirl and a meridional vorticity.

## Main results

* `biotSavart3_div_curl`: for a smooth, compactly supported, divergence-free `ξ` the Biot–Savart
  velocity is divergence free with curl `ξ`.
* `biotSavart3_contDiff`: the vector potential and the velocity are smooth.
* `biotSavart3_decay`, `biotSavart3_cnorm`, `biotSavart3_memLp`: the velocity decays like
  `(1 + |x|)⁻²` and its derivative like `(1 + |x|)⁻³`, its `C^j` norms are bounded by a constant
  times those of `ξ`, and it has finite energy.
* `biotSavart3_axisymmetric`: an axisymmetric vorticity has an axisymmetric vector potential and
  velocity.
* `vecPot_azimuthal`: off the axis the vector potential of an azimuthal lift is the swirl lift of
  `stokesStream`.
* `G3_locallyIntegrable`, `paramKernel3_contDiffOn`: the kernel is locally integrable, and its
  convolution with a family that is smooth in time and space is smooth in both.

## How it works

The smoothness, the Poisson equation and the decay of `G3 * F` come from `PotentialTheoryR3`, and we
derive the properties of the velocity from them. For `A = vecPot ξ` we have `ΔA = -ξ` and
`div A = -G3 * div ξ = 0`, so the identity `curl curl A = ∇ div A - ΔA` gives
`curl (biotSavart3 ξ) = ξ`, and a curl has no divergence. Each component of `biotSavart3 ξ` is a
difference of first derivatives of Newtonian potentials of components of `ξ`. So the `decay` field
gives `biotSavart3_decay`, and together with the commutation of `G3 *` with derivatives also
`biotSavart3_cnorm`; the decay `(1 + |x|)⁻²` is square integrable in `R^3`. The Newtonian potential
commutes with rotations about the axis (`s_pot_5_aux_newton3_rot`), so axisymmetry passes from `ξ`
to `vecPot ξ` and to its curl. For `vecPot_azimuthal` we look at a point of the plane `x 1 = 0`.
There the axial component of the vector potential vanishes because the lift has none
(`s_pot_6_aux2`), and the first component vanishes because the reflection `y 1 ↦ -y 1` fixes the
point and reverses the sign of the first component of the lift (`s_pot_6_aux3`). Axisymmetry carries
this to every point off the axis. Book chapter 16, "The velocity law from space", describes the law.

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

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring3D

open PDE

/-- The Newtonian kernel of `R^3`, `G(z) = -1 / (4π |z|)`. -/
@[expose] def G3 (z : R3) : ℝ := -(4 * π * ‖z‖)⁻¹

/-- The gradient of the Newtonian kernel, `z / (4π |z|³)`. -/
@[expose] def gradG3 (z : R3) : R3 := ((4 * π)⁻¹ * (‖z‖ ^ 3)⁻¹) • z

/-- The Newtonian potential `G3 * F`. -/
@[expose] def newton3 (F : R3 → ℝ) (x : R3) : ℝ := ∫ y, G3 (x - y) * F y

/-- The vector potential `-G3 * ξ`, taken componentwise. -/
@[expose]
def vecPot (ξ : R3 → R3) (x : R3) : R3 := ∑ i : Fin 3, (-(newton3 (fun y ↦ ξ y i) x)) • e3 i

/-- The Biot–Savart velocity of a vorticity `ξ`, the curl of its vector potential. -/
@[expose] def biotSavart3 (ξ : R3 → R3) : R3 → R3 := curl3 (vecPot ξ)

/-- The meridional velocity law: the Biot–Savart velocity of the azimuthal lift of `f`, read at
`embed0 x` in the plane `φ = 0`, with its axial component in slot 0 and its radial component in slot
1. -/
@[expose] def Kaxi (r₀ z₀ : ℝ) (f : R2 → ℝ) (x : R2) : R2 :=
  (biotSavart3 (liftAzim r₀ z₀ f) (embed0 r₀ z₀ x) 2) • e 0
    + (biotSavart3 (liftAzim r₀ z₀ f) (embed0 r₀ z₀ x) 0) • e 1

/-- The Stokes stream function `r A_φ` of the azimuthal lift of `f`, with `A` its vector
potential. -/
@[expose] def stokesStream (r₀ z₀ : ℝ) (f : R2 → ℝ) (x : R2) : ℝ :=
  rr r₀ x * vecPot (liftAzim r₀ z₀ f) (embed0 r₀ z₀ x) 1

/-- The velocity in space of a swirl `Γ` and a meridional vorticity `ω`: the Biot–Savart velocity of
`ω e_φ` plus the swirl lift `(Γ / r) e_φ`. -/
@[expose] def uDes (r₀ z₀ : ℝ) (Γ Om : R2 → ℝ) (x : R3) : R3 :=
  biotSavart3 (liftAzim r₀ z₀ Om) x + liftSwirl r₀ z₀ Γ x

/-- The three facts of potential theory in `R^3` that the construction uses: the smoothness and the
Poisson equation of the Newtonian potential of a smooth compactly supported function, its decay, and
the vanishing of square integrable weakly harmonic functions. `Lit3.potential_theory_R3` proves
them. -/
structure PotentialTheoryR3 : Prop where
  /-- For smooth compactly supported `F`, `G3 * F` is smooth, solves `Δ (G3 * F) = F`, commutes with
  partial derivatives and has gradient `gradG3 * F`. -/
  newtonian : ∀ F : R3 → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
    ContDiff ℝ ∞ (newton3 F) ∧ (∀ x, Δ (newton3 F) x = F x) ∧
    (∀ (w : List (Fin 3)) (x : R3), iteratedPartialDeriv w (newton3 F) x =
      newton3 (iteratedPartialDeriv w F) x) ∧
    (∀ (i : Fin 3) (x : R3), pd3 i (newton3 F) x = ∫ y, gradG3 (x - y) i * F y)
  /-- For `F` supported in a ball and bounded by `M`, `|G3 * F| ≤ C M / (1 + |x|)`, its first
  derivatives are at most `C M / (1 + |x|)²`, and, if the first derivatives of `F` are bounded by
  `M`, its second derivatives are at most `C M / (1 + |x|)³`. -/
  decay : ∀ ρ : ℝ, 0 < ρ → ∃ C : ℝ, 0 ≤ C ∧ ∀ F : R3 → ℝ, ContDiff ℝ ∞ F →
    tsupport F ⊆ closedBall (0 : R3) ρ → ∀ M : ℝ, (∀ y, |F y| ≤ M) → ∀ x : R3,
      |newton3 F x| ≤ C * M / (1 + ‖x‖) ∧
          (∀ i : Fin 3, |pd3 i (newton3 F) x| ≤ C * M / (1 + ‖x‖) ^ 2) ∧
      ((∀ k y, |pd3 k F y| ≤ M) → ∀ i j : Fin 3, |pd3 i (pd3 j (newton3 F)) x| ≤
          C * M / (1 + ‖x‖) ^ 3)

  /-- A square integrable function that is weakly harmonic is zero almost everywhere. -/
  weylLiouville_L2 : ∀ v : R3 → ℝ, MemLp v 2 volume →
    (∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x, v x * Δ φ x = 0) →
    v =ᵐ[volume] 0

/-- `|G3 z| ≤ (4π)⁻¹ |z|⁻¹`. -/
private theorem s_pot_0_auxG1 (z : R3) : ‖G3 z‖ ≤ (4 * π)⁻¹ * ‖z‖ ^ (-(1 : ℝ)) := by
  by_cases hz : z = 0
  · subst hz
    simp [G3, Real.zero_rpow (by norm_num : (-(1 : ℝ)) ≠ 0)]
  · have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
    rw [Real.rpow_neg hn.le, Real.rpow_one, G3, norm_neg, norm_inv, Real.norm_eq_abs,
      abs_of_pos (by positivity), mul_inv]

/-- `|gradG3 z| ≤ (4π)⁻¹ |z|⁻²`. -/
private theorem s_pot_0_auxG2 (z : R3) : ‖gradG3 z‖ ≤ (4 * π)⁻¹ * ‖z‖ ^ (-(2 : ℝ)) := by
  by_cases hz : z = 0
  · subst hz
    simp [gradG3, Real.zero_rpow (by norm_num : (-(2 : ℝ)) ≠ 0)]
  · have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
    rw [Real.rpow_neg hn.le, Real.rpow_two, gradG3, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    rw [show (4 * π)⁻¹ * (‖z‖ ^ 3)⁻¹ * ‖z‖ = (4 * π)⁻¹ * (‖z‖ ^ 2)⁻¹ by field_simp]

/-- The Newtonian kernel is measurable. -/
private theorem s_pot_0_auxG3 : Measurable G3 := by
  unfold G3; fun_prop

/-- Its gradient is measurable. -/
private theorem s_pot_0_auxG4 : Measurable gradG3 := by
  unfold gradG3; fun_prop

/-- The kernel and its gradient are locally integrable. -/
private theorem s_pot_0_auxG5 : LocallyIntegrable G3 volume ∧ LocallyIntegrable gradG3 volume := by
  have hdim : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
  refine ⟨locallyIntegrable_of_norm_le_rpow (by omega) (C := (4 * π)⁻¹)
      (α := 1) (by rw [hdim]; norm_num)
      (Eventually.of_forall s_pot_0_auxG1) s_pot_0_auxG3.aestronglyMeasurable,
    locallyIntegrable_of_norm_le_rpow (by omega) (C := (4 * π)⁻¹) (α := 2) (by rw [hdim]; norm_num)
      (Eventually.of_forall s_pot_0_auxG2) s_pot_0_auxG4.aestronglyMeasurable⟩

/-- The derivative of the kernel away from the origin. -/
private theorem s_pot_0_auxG6 (y : R3) (hy : y ≠ 0) :
    HasFDerivAt G3 ((4 * π * ‖y‖ ^ 2)⁻¹ •
      ((1 / (2 * √(‖y‖ ^ 2))) • ((2 : ℕ) • innerSL ℝ y))) y := by
  have hsq : HasFDerivAt (fun z : R3 ↦ √(‖z‖ ^ 2))
      ((1 / (2 * √(‖y‖ ^ 2))) • ((2 : ℕ) • innerSL ℝ y)) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt.sqrt (by positivity)
  have hnorm : HasFDerivAt (fun z : R3 ↦ ‖z‖)
      ((1 / (2 * √(‖y‖ ^ 2))) • ((2 : ℕ) • innerSL ℝ y)) y := by
    have hfun : (fun z : R3 ↦ √(‖z‖ ^ 2)) = fun z ↦ ‖z‖ := by norm_num
    rw [← hfun]; exact hsq
  have hφ : HasDerivAt (fun s : ℝ ↦ -(4 * π * s)⁻¹) ((4 * π * ‖y‖ ^ 2)⁻¹) ‖y‖ := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 4 * π * s) (4 * π) ‖y‖ := by cas
    have h2 := (h1.inv (by positivity)).neg
    refine h2.congr_deriv ?_
    rw [neg_div, neg_neg, inv_eq_one_div, div_eq_div_iff (by positivity) (by positivity)]
    ring
  exact hφ.comp_hasFDerivAt y hnorm

/-- The kernel and its gradient are locally integrable, the kernel is smooth away from 0 with
partial derivatives given by `gradG3`, and both convolve with continuous compactly supported
functions into integrable integrands. -/
theorem G3_locallyIntegrable : LocallyIntegrable G3 volume ∧ LocallyIntegrable gradG3 volume ∧
    ContDiffOn ℝ ∞ G3 {y | y ≠ 0} ∧ (∀ y ≠ 0, ∀ i : Fin 3, pd3 i G3 y = gradG3 y i) ∧
    (∀ F : R3 → ℝ, Continuous F → HasCompactSupport F → ∀ x : R3,
      Integrable (fun y ↦ G3 (x - y) * F y) ∧
      ∀ i : Fin 3, Integrable (fun y ↦ gradG3 (x - y) i * F y)) := by
  refine ⟨s_pot_0_auxG5.1, s_pot_0_auxG5.2, ?_, ?_, ?_⟩
  · intro y hy
    have hy' : y ≠ 0 := hy
    have h : ContDiffAt ℝ ∞ (fun z : R3 ↦ -(4 * π * ‖z‖)⁻¹) y :=
      ((contDiffAt_const.mul (contDiffAt_norm ℝ hy')).inv
        (mul_ne_zero (by positivity) (norm_ne_zero_iff.2 hy'))).neg
    exact h.contDiffWithinAt
  · intro y hy i
    have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
    rw [pd3, (s_pot_0_auxG6 y hy).fderiv]
    simp only [smul_apply, innerSL_apply_apply, e3,
      EuclideanSpace.inner_single_right, smul_eq_mul, Real.sqrt_sq hn.le, gradG3, PiLp.smul_apply,
      one_mul, RCLike.conj_to_real, nsmul_eq_mul]
    field_simp
    ring
  · intro F hF hc x
    refine ⟨?_, fun i ↦ ?_⟩
    · have h := (hc.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ)
          hF s_pot_0_auxG5.1 x).integrable
      simpa [mul_comm] using h
    · have h := (hc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] R3 →L[ℝ] R3) hF
        s_pot_0_auxG5.2 x).integrable
      have h2 := (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).integrable_comp h
      simpa [mul_comm] using h2

/-- Convolution with a locally integrable kernel of a family smooth on `[0, T) × R^3` with supports
in a fixed compact set is smooth in `(t, x)` and commutes with the time derivative. -/
theorem paramKernel3_contDiffOn (K : R3 → ℝ) (hK : LocallyIntegrable K volume) (T : ℝ) (S : Set R3)
    (hS : IsCompact S)
    (ζ : ℝ → R3 → ℝ) (hζ : ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ ζ z.1 z.2) (Ico 0 T ×ˢ univ))
    (hsupp : ∀ t ∈ Ico 0 T, tsupport (ζ t) ⊆ S) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ ∫ y, K y * ζ z.1 (z.2 - y)) (Ico 0 T ×ˢ univ) ∧
    ∀ t ∈ Ico 0 T, ∀ x, pdt3 (fun τ x' ↦ ∫ y, K y * ζ τ (x' - y)) t x = ∫ y,
      K y * pdt3 ζ t (x - y) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, S ⊆ closedBall (0 : R3) ρ := hS.isBounded.subset_closedBall 0
  have hs : ∀ t ∈ Ico 0 T, ∀ x, x ∉ closedBall (0 : R3) ρ → ζ t x = 0 := fun t ht x hx ↦
    image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hρ (hsupp t ht h)))
  have hsub : ∀ τ, τ < T → Icc 0 τ ×ˢ (univ : Set R3) ⊆ Ico 0 T ×ˢ univ := fun τ hτT ↦
    prod_mono (fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hτT⟩) le_rfl
  have hζτ : ∀ τ, τ < T → ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ ζ z.1 z.2) (Icc 0 τ ×ˢ univ) :=
    fun τ hτT ↦ hζ.mono (hsub τ hτT)
  have hsτ : ∀ τ, τ < T → ∀ t ∈ Icc 0 τ, ∀ x, x ∉ closedBall (0 : R3) ρ → ζ t x = 0 :=
    fun τ hτT t ht ↦ hs t ⟨ht.1, lt_of_le_of_lt ht.2 hτT⟩
  have hmul : ∀ (t : ℝ) (x : R3), (∫ y, K y • ζ t (x - y)) = ∫ y, K y * ζ t (x - y) := fun t x ↦ by
    rfl
  have hloc : ∀ τ, 0 < τ → τ < T →
      ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ ∫ y, K y * ζ z.1 (z.2 - y)) (Icc 0 τ ×ˢ univ) := by
    intro τ hτ hτT
    have h : ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ ∫ y, K y • ζ z.1 (z.2 - y)) (Icc 0 τ ×ˢ univ) :=
      contDiffOn_infty.2 fun n ↦
        Kit.paramKernel_contDiffOn_aux2 (Icc 0 τ) (convex_Icc 0 τ) isClosed_Icc
        (uniqueDiffOn_Icc hτ) K hK ρ n ζ (hζτ τ hτT) (hsτ τ hτT)
    exact h.congr (fun z _ ↦ (hmul z.1 z.2).symm)
  refine ⟨?_, ?_⟩
  · apply contDiffOn_of_locally_contDiffOn
    rintro ⟨t, x⟩ ⟨ht, -⟩
    refine ⟨Iio ((t + T) / 2) ×ˢ univ, isOpen_Iio.prod isOpen_univ,
      ⟨by simp only [mem_Iio]; linarith [ht.2], trivial⟩, ?_⟩
    refine (hloc ((t + T) / 2) (by linarith [ht.1, ht.2]) (by linarith [ht.2])).mono ?_
    rintro ⟨s, y⟩ ⟨⟨hs, -⟩, hs2, -⟩
    exact ⟨⟨hs.1, le_of_lt hs2⟩, trivial⟩
  · intro t ht x
    obtain ⟨τ, hτ, htτ, hτT⟩ : ∃ τ, 0 < τ ∧ t < τ ∧ τ < T :=
      ⟨(t + T) / 2, by linarith [ht.1, ht.2], by linarith [ht.2], by linarith [ht.2]⟩
    have htI : t ∈ Icc 0 τ := ⟨ht.1, htτ.le⟩
    have hnhds : Icc 0 τ ∈ 𝓝[Ici 0] t := by
      rw [← Ici_inter_Iic]
      exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds htτ))
    have hUt : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) t := uniqueDiffOn_Ici 0 t ht.1
    obtain ⟨G, hG⟩ : ∃ G : ℝ → R3 → (ℝ × R3 →L[ℝ] ℝ),
        ∀ p x', G p x' = fderivWithin ℝ (fun z : ℝ × R3 ↦ ζ z.1 z.2) (Icc 0 τ ×ˢ univ) (p, x') :=
      ⟨_, fun _ _ ↦ rfl⟩
    obtain ⟨hGc, hsG, hder⟩ :=
      Kit.hasFDerivWithinAt_integral_smul_sub (P := ℝ) (Icc 0 τ) (convex_Icc 0 τ) isClosed_Icc
      (uniqueDiffOn_Icc hτ) K hK ρ ζ (hζτ τ hτT) (hsτ τ hτT)
    simp only [← hG] at hGc hsG hder
    have hcurve : ∀ x' : R3, HasDerivWithinAt (fun s : ℝ ↦ ((s, x') : ℝ × R3))
        ((1 : ℝ), (0 : R3)) (Icc 0 τ) t :=
      fun x' ↦ (hasDerivWithinAt_id t (Icc 0 τ)).prodMk (hasDerivWithinAt_const t (Icc 0 τ) x')
    have hmaps : ∀ x' : R3, MapsTo (fun s : ℝ ↦ ((s, x') : ℝ × R3)) (Icc 0 τ) (Icc 0 τ ×ˢ univ) :=
      fun x' s hs ↦ ⟨hs, mem_univ _⟩
    have hpt : ∀ y : R3, pdt3 ζ t (x - y) = G t (x - y) ((1 : ℝ), (0 : R3)) := by
      intro y
      have hd : HasFDerivWithinAt (fun z : ℝ × R3 ↦ ζ z.1 z.2) (G t (x - y)) (Icc 0 τ ×ˢ univ)
          (t, x - y) := by
        rw [hG]
        exact ((hζτ τ hτT).differentiableOn (by simp)
            (t, x - y) ⟨htI, mem_univ _⟩).hasFDerivWithinAt
      have h1 : HasDerivWithinAt (fun s : ℝ ↦ ζ s (x - y))
          (G t (x - y) ((1 : ℝ), (0 : R3))) (Icc 0 τ) t :=
        hd.comp_hasDerivWithinAt t (hcurve (x - y)) (hmaps (x - y))
      exact (h1.mono_of_mem_nhdsWithin hnhds).derivWithin hUt
    have hGsl : Continuous (G t) :=
      hGc.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) fun x' ↦
        ⟨htI, mem_univ _⟩
    have hIG : Integrable (fun y ↦ K y • G t (x - y)) volume :=
      Kit.paramKernel_contDiffOn_auxInt K hK (G t) hGsl ρ (hsG t htI) x
    have h2 : HasDerivWithinAt (fun s : ℝ ↦ ∫ y, K y * ζ s (x - y))
        ((∫ y, K y • G t (x - y)) ((1 : ℝ), (0 : R3))) (Icc 0 τ) t := by
      have h := (hder (t, x) ⟨htI, mem_univ _⟩).comp_hasDerivWithinAt t (hcurve x) (hmaps x)
      refine h.congr (fun s _ ↦ ?_) ?_
      · simp only [Function.comp_apply, smul_eq_mul]
      · simp only [Function.comp_apply, smul_eq_mul]
    have h3 : pdt3 (fun τ' x' ↦ ∫ y, K y * ζ τ' (x' - y)) t x =
        (∫ y, K y • G t (x - y)) ((1 : ℝ), (0 : R3)) :=
      (h2.mono_of_mem_nhdsWithin hnhds).derivWithin hUt
    rw [h3, ContinuousLinearMap.integral_apply hIG]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [smul_apply, smul_eq_mul, hpt]

/-- The vector potential and the Biot–Savart velocity of a smooth compactly supported vorticity are
smooth. -/
theorem biotSavart3_contDiff (hP : PotentialTheoryR3) (ξ : R3 → R3) (hξ : ContDiff ℝ ∞ ξ)
    (hc : HasCompactSupport ξ) : ContDiff ℝ ∞ (vecPot ξ) ∧ ContDiff ℝ ∞ (biotSavart3 ξ) := by
  have hcomp : ∀ i : Fin 3, ContDiff ℝ ∞ (fun y ↦ ξ y i) := fun i ↦ contDiff_euclidean.1 hξ i
  have hcs : ∀ i : Fin 3, HasCompactSupport (fun y ↦ ξ y i) := fun i ↦
    hc.comp_left (g := fun v : R3 ↦ v i) (by simp)
  have hN : ∀ i : Fin 3, ContDiff ℝ ∞ (newton3 (fun y ↦ ξ y i)) := fun i ↦
    (hP.newtonian _ (hcomp i) (hcs i)).1
  have hA : ContDiff ℝ ∞ (vecPot ξ) := by
    unfold vecPot
    exact ContDiff.sum fun i _ ↦ ((hN i).neg).smul contDiff_const
  refine ⟨hA, ?_⟩
  have hpd : ∀ (i j : Fin 3), ContDiff ℝ ∞ (pd3 i (fun y ↦ vecPot ξ y j)) := by
    intro i j
    have hj : ContDiff ℝ ∞ (fun y ↦ vecPot ξ y j) := contDiff_euclidean.1 hA j
    have h := (contDiff_infty_iff_fderiv.mp hj).2
    exact h.clm_apply contDiff_const
  unfold biotSavart3 curl3
  exact ((((hpd 1 2).sub (hpd 2 1)).smul contDiff_const).add
    (((hpd 2 0).sub (hpd 0 2)).smul contDiff_const)).add
    (((hpd 0 1).sub (hpd 1 0)).smul contDiff_const)

/-- The coordinates of `a e3 0 + b e3 1 + c e3 2`. -/
private theorem s_pot_2_aux_e3 (a b c : ℝ) :
    (a • e3 0 + b • e3 1 + c • e3 2) 0 = a ∧ (a • e3 0 + b • e3 1 + c • e3 2) 1 = b ∧
    (a • e3 0 + b • e3 1 + c • e3 2) 2 = c := by
  simp [e3]

/-- The first component of the curl. -/
private theorem s_pot_2_aux_curl0 (u : R3 → R3) :
    (fun x ↦ curl3 u x 0) = fun x ↦ pd3 1 (fun y ↦ u y 2) x - pd3 2 (fun y ↦ u y 1) x := by
  funext x; exact (s_pot_2_aux_e3 _ _ _).1

/-- The second component of the curl. -/
private theorem s_pot_2_aux_curl1 (u : R3 → R3) :
    (fun x ↦ curl3 u x 1) = fun x ↦ pd3 2 (fun y ↦ u y 0) x - pd3 0 (fun y ↦ u y 2) x := by
  funext x; exact (s_pot_2_aux_e3 _ _ _).2.1

/-- The third component of the curl. -/
private theorem s_pot_2_aux_curl2 (u : R3 → R3) :
    (fun x ↦ curl3 u x 2) = fun x ↦ pd3 0 (fun y ↦ u y 1) x - pd3 1 (fun y ↦ u y 0) x := by
  funext x; exact (s_pot_2_aux_e3 _ _ _).2.2

/-- The components of the vector potential are minus Newtonian potentials of the components of
`ξ`. -/
theorem s_pot_2_aux_vecPot (ξ : R3 → R3) (i : Fin 3) :
    (fun x ↦ vecPot ξ x i) = fun x ↦ -(newton3 (fun y ↦ ξ y i) x) := by
  funext x
  simp only [vecPot, Fin.sum_univ_three]
  fin_cases i <;> simp [e3]

/-- `pd3` commutes with negation. -/
private theorem s_pot_2_aux_pd3_neg (f : R3 → ℝ) (i : Fin 3) (x : R3) :
    pd3 i (fun y ↦ -f y) x = -pd3 i f x := partialDeriv_neg

/-- For a smooth, compactly supported, divergence-free vorticity `ξ`, the Biot–Savart velocity is
divergence-free with curl `ξ`, from `curl curl A = ∇ div A - ΔA`. -/
theorem biotSavart3_div_curl (hP : PotentialTheoryR3) (ξ : R3 → R3) (hξ : ContDiff ℝ ∞ ξ)
    (hc : HasCompactSupport ξ) (hdiv : ∀ x, div3 ξ x = 0) :
    (∀ x, div3 (biotSavart3 ξ) x = 0) ∧ (∀ x, curl3 (biotSavart3 ξ) x = ξ x) := by
  have hξi : ∀ i : Fin 3, ContDiff ℝ ∞ (fun y ↦ ξ y i) := fun i ↦ contDiff_euclidean.1 hξ i
  have hci : ∀ i : Fin 3, HasCompactSupport (fun y ↦ ξ y i) := fun i ↦
    hc.comp_left (g := fun v : R3 ↦ v i) rfl
  have hN := fun i : Fin 3 ↦ hP.newtonian _ (hξi i) (hci i)
  have hAi : ∀ i : Fin 3, (fun x ↦ vecPot ξ x i) = fun x ↦ -(newton3 (fun y ↦ ξ y i) x) :=
    s_pot_2_aux_vecPot ξ
  have hAi_s : ∀ i : Fin 3, ContDiff ℝ ∞ (fun x ↦ vecPot ξ x i) := fun i ↦ by
    rw [hAi i]; exact (hN i).1.neg
  have hA : ContDiff ℝ ∞ (vecPot ξ) := contDiff_euclidean.2 hAi_s
  have hA2 : ContDiff ℝ 2 (vecPot ξ) := hA.of_le (by norm_cast)
  have hAi2 : ∀ i : Fin 3, ContDiff ℝ 2 (fun x ↦ vecPot ξ x i) := fun i ↦
    (hAi_s i).of_le (by norm_cast)
  have hd : ∀ j k : Fin 3, Differentiable ℝ (pd3 j (fun y ↦ vecPot ξ y k)) := fun j k ↦
    (contDiff_top_partialDeriv (i := j) (hAi_s k)).differentiable (by simp)
  have hsym : ∀ (k i j : Fin 3) (x : R3),
      pd3 i (pd3 j (fun y ↦ vecPot ξ y k)) x = pd3 j (pd3 i (fun y ↦ vecPot ξ y k)) x :=
    fun k i j x ↦ calc3_kit.2.1 _ (hAi2 k) i j x
  have hdivA : ∀ x, div3 (vecPot ξ) x = 0 := by
    intro x
    have h1 : ∀ i : Fin 3, pd3 i (fun y ↦ vecPot ξ y i) x =
        -(∫ y, G3 (x - y) * pd3 i (fun z ↦ ξ z i) y) := by
      intro i
      have hcomm := (hN i).2.2.1 [i] x
      simp only [iteratedPartialDeriv_word_pd3] at hcomm
      rw [hAi i, s_pot_2_aux_pd3_neg, hcomm]
      rfl
    have hint : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        Integrable (fun y ↦ G3 (x - y) * pd3 i (fun z ↦ ξ z i) y) := fun i _ ↦
      (G3_locallyIntegrable.2.2.2.2 _ (contDiff_top_partialDeriv (i := i) (hξi i)).continuous
        ((hci i).fderiv_apply (𝕜 := ℝ) (e3 i)) x).1
    simp only [div3, h1]
    rw [Finset.sum_neg_distrib, ← integral_finsetSum _ hint]
    have hz : (fun y ↦ ∑ i : Fin 3, G3 (x - y) * pd3 i (fun z ↦ ξ z i) y) = fun _ ↦ 0 := by
      funext y
      rw [← Finset.mul_sum]
      have := hdiv y
      simp only [div3] at this
      rw [this, mul_zero]
    rw [hz, integral_zero, neg_zero]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · simp only [biotSavart3, div3, Fin.sum_univ_three]
    rw [s_pot_2_aux_curl0, s_pot_2_aux_curl1, s_pot_2_aux_curl2,
      s_cyl_0_aux_pd_sub _ _ (hd 1 2) (hd 2 1), s_cyl_0_aux_pd_sub _ _ (hd 2 0) (hd 0 2),
      s_cyl_0_aux_pd_sub _ _ (hd 0 1) (hd 1 0)]
    have e1 := hsym 2 0 1 x
    have e2 := hsym 1 0 2 x
    have e3' := hsym 0 1 2 x
    linarith
  · have h3 := calc3_kit.2.2.1 (vecPot ξ) hA2 x
    have hd0 : div3 (vecPot ξ) = fun _ ↦ (0 : ℝ) := funext hdivA
    ext i
    change curl3 (curl3 (vecPot ξ)) x i = ξ x i
    rw [h3 i, hd0, hAi i]
    rw [show (fun y ↦ -newton3 (fun z ↦ ξ z i) y) = -(newton3 fun z ↦ ξ z i) from rfl,
      InnerProductSpace.laplacian_neg]
    simp [pd3, (hN i).2.1 x]

/-- A linear map of `R^3` whose matrix entries are at most `B` has norm at most `9 B`. -/
private theorem s_pot_3_aux4 (L : R3 →L[ℝ] R3) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ i j : Fin 3, |(L (e3 j)) i| ≤ B) : ‖L‖ ≤ 9 * B := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hv : L v = ∑ j : Fin 3, v j • L (e3 j) := by
    conv_lhs => rw [s_cyl_0_aux_repr v]
    simp [map_sum, map_smul]
  calc ‖L v‖ = ‖∑ j : Fin 3, v j • L (e3 j)‖ := by rw [hv]
    _ ≤ ∑ j : Fin 3, ‖v j • L (e3 j)‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin 3, ‖v‖ * (3 * B) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
        refine mul_le_mul (s_cyl_0_aux_coord_le v j) ?_ (norm_nonneg _) (norm_nonneg _)
        calc ‖L (e3 j)‖ ≤ ∑ i : Fin 3, |(L (e3 j)) i| := PiLp.norm_le_sum_norm _
          _ ≤ ∑ _ : Fin 3, B := Finset.sum_le_sum fun i _ ↦ h i j
          _ = 3 * B := by simp
    _ = 9 * B * ‖v‖ := by simp; ring

/-- The entries of the derivative of a field are the partial derivatives of its components. -/
private theorem s_pot_3_aux5 (f : R3 → R3) (x : R3) (hf : DifferentiableAt ℝ f x) (i j : Fin 3) :
    (fderiv ℝ f x (e3 j)) i = pd3 j (fun y ↦ f y i) x := partialDeriv_apply j i hf

/-- The components of the vector potential as functions. -/
private theorem s_pot_3_aux6 (ξ : R3 → R3) (k : Fin 3) :
    (fun y ↦ vecPot ξ y k) = -(newton3 (fun y ↦ ξ y k)) := by
  funext y
  fin_cases k <;> simp [vecPot, e3, Fin.sum_univ_three]

/-- `pd3` of `-g` is `-pd3 g`. -/
private theorem s_pot_3_aux7 (g : R3 → ℝ) (j : Fin 3) : pd3 j (-g) = -(pd3 j g) := by
  funext x
  simp [pd3, fderiv_neg]

/-- `|-a + b| ≤ 2c` when `|a|, |b| ≤ c`. -/
private theorem s_pot_3_aux9 (a b c : ℝ) (ha : |a| ≤ c) (hb : |b| ≤ c) : |-a + b| ≤ 2 * c := by
  grind

/-- The `i`-th component of the curl with cyclic indices. -/
private theorem s_pot_3_aux8 (u : R3 → R3) (x : R3) (i : Fin 3) :
    curl3 u x i = pd3 (i + 1) (fun y ↦ u y (i + 2)) x - pd3 (i + 2) (fun y ↦ u y (i + 1)) x := by
  fin_cases i <;> simp [curl3, e3]

/-- Decay of the Biot–Savart velocity: for vorticities supported in a fixed ball and bounded by `M`,
`|BS ξ (x)| ≤ C M / (1 + |x|)²`, and its derivative is at most `C M / (1 + |x|)³` when `Dξ` is
bounded by `M`. -/
theorem biotSavart3_decay (hP : PotentialTheoryR3) (ρ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ξ : R3 → R3, ContDiff ℝ ∞ ξ → tsupport ξ ⊆ closedBall (0 : R3) ρ →
    ∀ M : ℝ, (∀ y, ‖ξ y‖ ≤ M) →
      (∀ x, ‖biotSavart3 ξ x‖ ≤ C * M / (1 + ‖x‖) ^ 2) ∧
      ((∀ y, ‖fderiv ℝ ξ y‖ ≤ M) → ∀ x, ‖fderiv ℝ (biotSavart3 ξ) x‖ ≤ C * M / (1 + ‖x‖) ^ 3) := by
  -- The decay constant of the larger ball `closedBall 0 (max ρ 1)` serves for `closedBall 0 ρ`.
  obtain ⟨C₀, hC₀, hD⟩ := hP.decay (max ρ 1) (lt_max_of_lt_right one_pos)
  have hball : closedBall (0 : R3) ρ ⊆ closedBall 0 (max ρ 1) :=
    closedBall_subset_closedBall (le_max_left ρ 1)
  refine ⟨18 * C₀, by positivity, ?_⟩
  intro ξ hξ hs M hM
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hc : HasCompactSupport ξ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) ρ) (isClosed_tsupport ξ) hs
  have hFs : ∀ k : Fin 3, ContDiff ℝ ∞ (fun y ↦ ξ y k) := fun k ↦ contDiff_euclidean.mp hξ k
  have hFsupp : ∀ k : Fin 3, tsupport (fun y ↦ ξ y k) ⊆ closedBall (0 : R3) ρ := fun k ↦
    (tsupport_comp_subset (g := fun v : R3 ↦ v k) rfl ξ).trans hs
  have hFc : ∀ k : Fin 3, HasCompactSupport (fun y ↦ ξ y k) := fun k ↦
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) ρ) (isClosed_tsupport _) (hFsupp k)
  have hFM : ∀ (k : Fin 3) y, |ξ y k| ≤ M := fun k y ↦ (s_cyl_0_aux_coord_le (ξ y) k).trans (hM y)
  have hAs : ∀ k : Fin 3, ContDiff ℝ ∞ (newton3 (fun y ↦ ξ y k)) := fun k ↦
    (hP.newtonian _ (hFs k) (hFc k)).1
  have hdec := fun (k : Fin 3) (x : R3) ↦
    hD (fun y ↦ ξ y k) (hFs k) ((hFsupp k).trans hball) M (hFM k) x
  have hBS : ∀ (x : R3) (i : Fin 3), biotSavart3 ξ x i =
      -(pd3 (i + 1) (newton3 (fun y ↦ ξ y (i + 2))) x) +
        pd3 (i + 2) (newton3 (fun y ↦ ξ y (i + 1))) x := by
    intro x i
    change curl3 (vecPot ξ) x i = _
    rw [s_pot_3_aux8, s_pot_3_aux6, s_pot_3_aux6, s_pot_3_aux7, s_pot_3_aux7]
    simp only [Pi.neg_apply]
    ring
  refine ⟨fun x ↦ ?_, fun hM' x ↦ ?_⟩
  · have hcomp : ∀ i : Fin 3, |biotSavart3 ξ x i| ≤ 2 * (C₀ * M / (1 + ‖x‖) ^ 2) := by
      intro i
      rw [hBS]
      exact s_pot_3_aux9 _ _ _ ((hdec (i + 2) x).2.1 (i + 1)) ((hdec (i + 1) x).2.1 (i + 2))
    calc ‖biotSavart3 ξ x‖ ≤ ∑ i : Fin 3, |biotSavart3 ξ x i| := PiLp.norm_le_sum_norm _
      _ ≤ ∑ i : Fin 3, 2 * (C₀ * M / (1 + ‖x‖) ^ 2) := Finset.sum_le_sum fun i _ ↦ hcomp i
      _ = 6 * C₀ * M / (1 + ‖x‖) ^ 2 := by simp; ring
      _ ≤ 18 * C₀ * M / (1 + ‖x‖) ^ 2 := by
          gcongr
          nlinarith
  · have hpdM : ∀ (k j : Fin 3) (y : R3), |pd3 j (fun y ↦ ξ y k) y| ≤ M := by
      intro k j y
      rw [← s_pot_3_aux5 ξ y (hξ.differentiable (by simp) y) k j]
      calc |(fderiv ℝ ξ y (e3 j)) k| ≤ ‖fderiv ℝ ξ y (e3 j)‖ := s_cyl_0_aux_coord_le _ _
        _ ≤ ‖fderiv ℝ ξ y‖ * ‖e3 j‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M := by simp [e3, hM' y]
    have hdec2 := fun (k : Fin 3) ↦ (hdec k x).2.2 (fun j y ↦ hpdM k j y)
    have hBSfun : ∀ i : Fin 3, (fun y ↦ biotSavart3 ξ y i) =
        -(pd3 (i + 1) (newton3 (fun y ↦ ξ y (i + 2)))) +
          pd3 (i + 2) (newton3 (fun y ↦ ξ y (i + 1))) := by
      intro i; funext y; rw [hBS]; rfl
    have hpdA : ∀ (a k : Fin 3), Differentiable ℝ (pd3 a (newton3 (fun y ↦ ξ y k))) := by
      intro a k
      have : ContDiff ℝ ∞ (pd3 a (newton3 (fun y ↦ ξ y k))) :=
        (ContinuousLinearMap.apply ℝ ℝ (e3 a)).contDiff.comp
          (contDiff_infty_iff_fderiv.mp (hAs k)).2
      exact this.differentiable (by simp)
    have hBSd : Differentiable ℝ (biotSavart3 ξ) :=
      (biotSavart3_contDiff hP ξ hξ hc).2.differentiable (by simp)
    have hcomp : ∀ i j : Fin 3, |(fderiv ℝ (biotSavart3 ξ) x (e3 j)) i| ≤
        2 * (C₀ * M / (1 + ‖x‖) ^ 3) := by
      intro i j
      rw [s_pot_3_aux5 _ x (hBSd x), hBSfun i]
      rw [show ∀ g : R3 → ℝ, pd3 j g x = fderiv ℝ g x (e3 j) from fun g ↦ rfl]
      rw [fderiv_add (hpdA _ _ x).neg (hpdA _ _ x), fderiv_neg]
      simp only [add_apply, neg_apply]
      have h1 := hdec2 (i + 2) j (i + 1)
      have h2 := hdec2 (i + 1) j (i + 2)
      rw [show ∀ g : R3 → ℝ, pd3 j g x = fderiv ℝ g x (e3 j) from fun g ↦ rfl] at h1 h2
      exact s_pot_3_aux9 _ _ _ h1 h2
    calc ‖fderiv ℝ (biotSavart3 ξ) x‖ ≤ 9 * (2 * (C₀ * M / (1 + ‖x‖) ^ 3)) :=
          s_pot_3_aux4 _ _ (by positivity) hcomp
      _ = 18 * C₀ * M / (1 + ‖x‖) ^ 3 := by ring

/-- The weight `A / (1 + |x|)²` is square integrable on `R^3`. -/
private theorem s_pot_1_aux_memLp_weight (A : ℝ) :
    MemLp (fun x : R3 ↦ A / (1 + ‖x‖) ^ 2) 2 volume := by
  have hcont : Continuous (fun x : R3 ↦ A / (1 + ‖x‖) ^ 2) := by
    apply Continuous.div continuous_const (by fun_prop)
    intro x; positivity
  rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
  have h := (integrable_one_add_norm (E := R3) (μ := volume) (r := 4)
    (by rw [finrank_euclideanSpace, Fintype.card_fin]; norm_num)).const_mul (A ^ 2)
  refine h.congr (Eventually.of_forall fun x ↦ ?_)
  have hpos : 0 < 1 + ‖x‖ := by positivity
  simp only
  rw [Real.rpow_neg hpos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp

/-- The Biot–Savart velocity of a smooth compactly supported vorticity is square integrable. -/
theorem biotSavart3_memLp (hP : PotentialTheoryR3) (ξ : R3 → R3) (hξ : ContDiff ℝ ∞ ξ)
    (hc : HasCompactSupport ξ) : MemLp (biotSavart3 ξ) 2 volume := by
  obtain ⟨ρ, -, hsub⟩ := hc.isBounded.subset_closedBall_lt 0 (0 : R3)
  obtain ⟨M, hM⟩ := hξ.continuous.bounded_above_of_compact_support hc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨C, hC0, hC⟩ := biotSavart3_decay hP ρ
  have hpt : ∀ x, ‖biotSavart3 ξ x‖ ≤ C * M / (1 + ‖x‖) ^ 2 := (hC ξ hξ hsub M hM).1
  have hcont : Continuous (biotSavart3 ξ) := (biotSavart3_contDiff hP ξ hξ hc).2.continuous
  refine (s_pot_1_aux_memLp_weight (C * M)).of_le hcont.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact hpt x

/-- Iterated partials of a difference of smooth functions are the differences. -/
private theorem s_pot_4_aux_iter_sub {f g : R3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ∀ w : List (Fin 3), iteratedPartialDeriv w (fun x ↦ f x - g x) = fun x ↦
      iteratedPartialDeriv w f x - iteratedPartialDeriv w g x :=
  fun w ↦ by
    exact iteratedPartialDeriv_sub_of_contDiff w (contDiff_infty.1 hf _) (contDiff_infty.1 hg _)

/-- Each component of the Biot–Savart velocity is a difference of first partials of Newtonian
potentials of two components of `ξ`. -/
private theorem s_pot_4_aux_bs_comp (ξ : R3 → R3) (i : Fin 3) : ∃ a b : Fin 3,
    (fun x ↦ biotSavart3 ξ x i) =
      fun x ↦ pd3 b (newton3 (fun y ↦ ξ y a)) x - pd3 a (newton3 (fun y ↦ ξ y b)) x := by
  have hneg : ∀ (k m : Fin 3) (x : R3), pd3 m (fun y ↦ vecPot ξ y k) x =
      -pd3 m (newton3 (fun y ↦ ξ y k)) x := by
    intro k m x
    rw [s_pot_2_aux_vecPot]
    simp only [pd3, fderiv_fun_neg, neg_apply]
  fin_cases i
  · refine ⟨1, 2, ?_⟩
    funext x
    simp [biotSavart3, curl3, e3, hneg]
    ring
  · refine ⟨2, 0, ?_⟩
    funext x
    simp [biotSavart3, curl3, e3, hneg]
    ring
  · refine ⟨0, 1, ?_⟩
    funext x
    simp [biotSavart3, curl3, e3, hneg]
    ring

/-- Bound step of `biotSavart3_cnorm`: iterated partials up to order `j` of a first partial of
`G3 * F` are at most `C M` when those of `F` are at most `M`. -/
private theorem s_pot_4_aux_core (hP : PotentialTheoryR3) {ρ C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ F : R3 → ℝ, ContDiff ℝ ∞ F → tsupport F ⊆ closedBall (0 : R3) ρ →
      ∀ M : ℝ, (∀ y, |F y| ≤ M) →
      ∀ x : R3, |newton3 F x| ≤ C * M / (1 + ‖x‖) ∧
        (∀ i : Fin 3, |pd3 i (newton3 F) x| ≤ C * M / (1 + ‖x‖) ^ 2) ∧
        ((∀ k y, |pd3 k F y| ≤ M) → ∀ i j : Fin 3, |pd3 i (pd3 j (newton3 F)) x| ≤
          C * M / (1 + ‖x‖) ^ 3))
    {F : R3 → ℝ} (hF : ContDiff ℝ ∞ F) (hsupp : tsupport F ⊆ closedBall (0 : R3) ρ) {j : ℕ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ v : List (Fin 3), v.length ≤ j → ∀ y, |iteratedPartialDeriv v F y| ≤ M)
    (w : List (Fin 3)) (hw : w.length ≤ j) (a : Fin 3) (x : R3) :
    |iteratedPartialDeriv w (pd3 a (newton3 F)) x| ≤ C * M := by
  have hle : ∀ (G : R3 → ℝ), ContDiff ℝ ∞ G → tsupport G ⊆ closedBall (0 : R3) ρ →
      (∀ y, |G y| ≤ M) →
      ∀ (b : Fin 3) (x : R3), |pd3 b (newton3 G) x| ≤ C * M := by
    intro G hG hGs hGM b x
    have h1 := ((hC G hG hGs M hGM x).2.1) b
    have h2 : C * M / (1 + ‖x‖) ^ 2 ≤ C * M := by
      apply div_le_self (mul_nonneg hC0 hM0)
      nlinarith [norm_nonneg x]
    exact h1.trans h2
  cases w with
  | nil => exact hle F hF hsupp (fun y ↦ hM [] (by simp) y) a x
  | cons b w' =>
      have hcF : HasCompactSupport F :=
        (isCompact_closedBall (0 : R3) ρ).of_isClosed_subset isClosed_closure hsupp
      have hcomm := (hP.newtonian F hF hcF).2.2.1
      have hlen : (w' ++ [a]).length ≤ j := by simp at hw ⊢; omega
      have hfun : iteratedPartialDeriv w' (pd3 a (newton3 F)) =
          newton3 (iteratedPartialDeriv (w' ++ [a]) F) := by
        have : pd3 a (newton3 F) = iteratedPartialDeriv [a] (newton3 F) := rfl
        rw [this, ← norm_iteratedFDerivWithin_le_of_mixed3_aux_append]
        funext y
        exact hcomm _ y
      change |pd3 b (iteratedPartialDeriv w' (pd3 a (newton3 F))) x| ≤ C * M
      rw [hfun]
      refine hle _ (contDiff_top_iteratedPartialDeriv hF _) ((cnorm3_kit.2.2.1 _ F).trans hsupp)
        (fun y ↦ hM _ hlen y) b x

/-- For vorticities supported in a fixed ball, each `C^j` norm of each component of the Biot–Savart
velocity is bounded by a constant times the largest `C^j` norm of the components of `ξ`. -/
theorem biotSavart3_cnorm (hP : PotentialTheoryR3) (ρ : ℝ) (hρ : 0 < ρ) (j : ℕ) : ∃ C : ℝ≥0,
    ∀ ξ : R3 → R3, ContDiff ℝ ∞ ξ → tsupport ξ ⊆ closedBall (0 : R3) ρ → ∀ i : Fin 3,
      cnorm3 j (fun x ↦ biotSavart3 ξ x i) ≤ C * ⨆ k : Fin 3, cnorm3 j (fun x ↦ ξ x k) := by
  obtain ⟨C, hC0, hC⟩ := hP.decay ρ hρ
  refine ⟨(6 * C).toNNReal, fun ξ hξ hsupp i ↦ ?_⟩
  have hξk : ∀ k : Fin 3, ContDiff ℝ ∞ (fun x ↦ ξ x k) := fun k ↦ contDiff_euclidean.1 hξ k
  have hsk : ∀ k : Fin 3, tsupport (fun x ↦ ξ x k) ⊆ closedBall (0 : R3) ρ := by
    intro k
    refine (closure_mono ?_).trans hsupp
    intro x hx
    simp only [Function.mem_support, ne_eq] at hx ⊢
    intro h0
    exact hx (by simp [h0])
  have hck : ∀ k : Fin 3, HasCompactSupport (fun x ↦ ξ x k) := fun k ↦
    (isCompact_closedBall (0 : R3) ρ).of_isClosed_subset isClosed_closure (hsk k)
  set S : ℝ≥0∞ := ⨆ k : Fin 3, cnorm3 j (fun x ↦ ξ x k)
  have hfin : ∀ k : Fin 3, cnorm3 j (fun x ↦ ξ x k) < ⊤ :=
    fun k ↦ (calc3_kit.2.2.2.2.2 _ (hξk k) (hck k) j).1
  have hbd : ∀ (k : Fin 3) (v : List (Fin 3)), v.length ≤ j → ∀ y,
      |iteratedPartialDeriv v (fun x ↦ ξ x k) y| ≤ (cnorm3 j (fun x ↦ ξ x k)).toReal :=
    fun k ↦ (calc3_kit.2.2.2.2.2 _ (hξk k) (hck k) j).2
  set T : ℝ := (cnorm3 j (fun x ↦ ξ x 0)).toReal + (cnorm3 j (fun x ↦ ξ x 1)).toReal +
    (cnorm3 j (fun x ↦ ξ x 2)).toReal with hT
  have hT0 : 0 ≤ T := by positivity
  have hMT : ∀ k : Fin 3, (cnorm3 j (fun x ↦ ξ x k)).toReal ≤ T := by
    intro k
    have h0 := ENNReal.toReal_nonneg (a := cnorm3 j (fun x ↦ ξ x 0))
    have h1 := ENNReal.toReal_nonneg (a := cnorm3 j (fun x ↦ ξ x 1))
    have h2 := ENNReal.toReal_nonneg (a := cnorm3 j (fun x ↦ ξ x 2))
    fin_cases k <;> simp [hT] <;> linarith
  have hbdT : ∀ (k : Fin 3) (v : List (Fin 3)), v.length ≤ j →
      ∀ y, |iteratedPartialDeriv v (fun x ↦ ξ x k) y| ≤ T :=
    fun k v hv y ↦ (hbd k v hv y).trans (hMT k)
  have hTS : ENNReal.ofReal T ≤ 3 * S := by
    have hk : ∀ k : Fin 3, ENNReal.ofReal ((cnorm3 j (fun x ↦ ξ x k)).toReal) ≤ S := by
      intro k
      rw [ENNReal.ofReal_toReal (hfin k).ne]
      exact le_iSup (fun k : Fin 3 ↦ cnorm3 j (fun x ↦ ξ x k)) k
    have h0 := hk 0
    have h1 := hk 1
    have h2 := hk 2
    rw [hT, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity)]
    calc _ ≤ S + S + S := by gcongr
      _ = 3 * S := by ring
  obtain ⟨a, b, hab⟩ := s_pot_4_aux_bs_comp ξ i
  have hNa : ContDiff ℝ ∞ (newton3 (fun y ↦ ξ y a)) := (hP.newtonian _ (hξk a) (hck a)).1
  have hNb : ContDiff ℝ ∞ (newton3 (fun y ↦ ξ y b)) := (hP.newtonian _ (hξk b) (hck b)).1
  have hpt : ∀ w : List (Fin 3), w.length ≤ j → ∀ x,
      |iteratedPartialDeriv w (fun x ↦ biotSavart3 ξ x i) x| ≤ 2 * C * T := by
    intro w hw x
    rw [hab, s_pot_4_aux_iter_sub (f := pd3 b _) (g := pd3 a _) (contDiff_top_partialDeriv hNa)
      (contDiff_top_partialDeriv hNb) w]
    have h1 := s_pot_4_aux_core hP hC0 hC (hξk a) (hsk a) hT0 (hbdT a) w hw b x
    have h2 := s_pot_4_aux_core hP hC0 hC (hξk b) (hsk b) hT0 (hbdT b) w hw a x
    calc |iteratedPartialDeriv w (pd3 b (newton3 fun y ↦ ξ y a)) x -
          iteratedPartialDeriv w (pd3 a (newton3 fun y ↦ ξ y b)) x|
        ≤ |iteratedPartialDeriv w (pd3 b (newton3 fun y ↦ ξ y a)) x| +
          |iteratedPartialDeriv w (pd3 a (newton3 fun y ↦ ξ y b)) x| :=
          abs_sub _ _
      _ ≤ C * T + C * T := add_le_add h1 h2
      _ = 2 * C * T := by ring
  unfold cnorm3 Analysis.cnormOn
  refine iSup_le fun w ↦ iSup_le fun hw ↦ iSup_le fun x ↦ iSup_le fun _ ↦ ?_
  have hx := hpt w hw x
  calc (‖iteratedPartialDeriv w (fun x ↦ biotSavart3 ξ x i) x‖₊ : ℝ≥0∞)
      = ENNReal.ofReal |iteratedPartialDeriv w (fun x ↦ biotSavart3 ξ x i) x| := by
        rw [← Real.eNorm_eq_ofReal_abs]; rfl
    _ ≤ ENNReal.ofReal (2 * C * T) := ENNReal.ofReal_le_ofReal hx
    _ = ENNReal.ofReal (2 * C) * ENNReal.ofReal T := by rw [ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (2 * C) * (3 * S) := by gcongr
    _ = ((6 * C).toNNReal : ℝ≥0∞) * S := by
        have h6 : ((6 * C).toNNReal : ℝ≥0∞) = 3 * ENNReal.ofReal (2 * C) := by
          rw [show ((6 * C).toNNReal : ℝ≥0∞) = ENNReal.ofReal (6 * C) from rfl,
            show (6 : ℝ) * C = 3 * (2 * C) by ring, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
            ENNReal.ofReal_ofNat]
        rw [h6]; ring

/-- Rotation about the axis is an isometry. -/
private theorem s_pot_5_aux_rotZ_norm (φ : ℝ) (x : R3) : ‖rotZ φ x‖ = ‖x‖ := by
  obtain ⟨h0, h1, h2⟩ := s_cyl_1_aux_rz_comp φ x
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, h0, h1, h2]
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq φ

/-- Rotation by `-φ` undoes rotation by `φ`. -/
private theorem s_pot_5_aux_rotZ_inv (φ : ℝ) (x : R3) : rotZ (-φ) (rotZ φ x) = x := by
  obtain ⟨h0, h1, h2⟩ := s_cyl_1_aux_rz_comp φ x
  obtain ⟨g0, g1, g2⟩ := s_cyl_1_aux_rz_comp (-φ) (rotZ φ x)
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, g0, h0, h1, Real.cos_neg, Real.sin_neg]
    linear_combination x 0 * Real.sin_sq_add_cos_sq φ
  · simp only [Fin.mk_one, Fin.isValue, g1, h0, h1, Real.cos_neg, Real.sin_neg]
    linear_combination x 1 * Real.sin_sq_add_cos_sq φ
  · simp only [Fin.reduceFinMk, Fin.isValue, g2, h2]

/-- Rotation about the axis is additive. -/
private theorem s_pot_5_aux_rotZ_add (φ : ℝ) (x y : R3) : rotZ φ (x + y) = rotZ φ x + rotZ φ y := by
  obtain ⟨h0, h1, h2⟩ := s_cyl_1_aux_rz_comp φ x
  obtain ⟨g0, g1, g2⟩ := s_cyl_1_aux_rz_comp φ y
  obtain ⟨k0, k1, k2⟩ := s_cyl_1_aux_rz_comp φ (x + y)
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, k0, h0, g0]; ring
  · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, k1, h1, g1]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, PiLp.add_apply, k2, h2, g2]

/-- Rotation about the axis commutes with scalars. -/
private theorem s_pot_5_aux_rotZ_smul (φ : ℝ) (a : ℝ) (x : R3) : rotZ φ (a • x) = a • rotZ φ x := by
  obtain ⟨h0, h1, h2⟩ := s_cyl_1_aux_rz_comp φ x
  obtain ⟨k0, k1, k2⟩ := s_cyl_1_aux_rz_comp φ (a • x)
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul, k0, h0]; ring
  · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul, k1, h1]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, PiLp.smul_apply, smul_eq_mul, k2, h2]

/-- Rotation about the axis is a linear isometry equivalence. -/
private theorem s_pot_5_aux_rotZ_lie (φ : ℝ) : ∃ L : R3 ≃ₗᵢ[ℝ] R3, ∀ x, L x = rotZ φ x := by
  refine ⟨LinearIsometryEquiv.mk
    (LinearEquiv.mk (LinearMap.mk (AddHom.mk (rotZ φ) (s_pot_5_aux_rotZ_add φ))
      (s_pot_5_aux_rotZ_smul φ))
      (rotZ (-φ)) (fun x ↦ s_pot_5_aux_rotZ_inv φ x)
      (fun x ↦ by simpa using s_pot_5_aux_rotZ_inv (-φ) x))
    (s_pot_5_aux_rotZ_norm φ), fun x ↦ rfl⟩

/-- The Newtonian potential commutes with rotations about the axis. -/
private theorem s_pot_5_aux_newton3_rot (φ : ℝ) (F : R3 → ℝ) (x : R3) :
    newton3 F (rotZ φ x) = newton3 (fun y ↦ F (rotZ φ y)) x := by
  obtain ⟨L, hL⟩ := s_pot_5_aux_rotZ_lie φ
  have hmp : MeasurePreserving L volume volume := L.measurePreserving
  have hme : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  unfold newton3
  rw [← hmp.integral_comp hme (fun y ↦ G3 (rotZ φ x - y) * F y)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  have hsub : rotZ φ x - rotZ φ y = rotZ φ (x - y) := by grind
  simp only [hL, hsub, G3, s_pot_5_aux_rotZ_norm]

/-- A component of the vector potential at a point. -/
private theorem s_pot_5_aux_vecPot_apply (ξ : R3 → R3) (x : R3) (k : Fin 3) :
    vecPot ξ x k = -newton3 (fun y ↦ ξ y k) x := by
  fin_cases k <;>
    simp [vecPot, e3, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply]

/-- The Newtonian potential is linear on combinations of components of a continuous compactly
supported field. -/
private theorem s_pot_5_aux_newton3_lin (ξ : R3 → R3) (hξ : Continuous ξ) (hc : HasCompactSupport ξ)
    (a b : ℝ) (i j : Fin 3) (x : R3) :
    newton3 (fun y ↦ a * ξ y i + b * ξ y j) x
      = a * newton3 (fun y ↦ ξ y i) x + b * newton3 (fun y ↦ ξ y j) x := by
  have hint := G3_locallyIntegrable.2.2.2.2
  have hci : ∀ k : Fin 3, Continuous (fun y ↦ ξ y k) := fun k ↦ by fun_prop
  have hck : ∀ k : Fin 3, HasCompactSupport (fun y ↦ ξ y k) := fun k ↦
    hc.comp_left (g := fun v : R3 ↦ v k) rfl
  have hi : Integrable (fun y ↦ G3 (x - y) * ξ y i) := (hint _ (hci i) (hck i) x).1
  have hj : Integrable (fun y ↦ G3 (x - y) * ξ y j) := (hint _ (hci j) (hck j) x).1
  unfold newton3
  have h : (fun y ↦ G3 (x - y) * (a * ξ y i + b * ξ y j))
      = fun y ↦ a * (G3 (x - y) * ξ y i) + b * (G3 (x - y) * ξ y j) := by grind
  rw [h, integral_add (hi.const_mul a) (hj.const_mul b), integral_const_mul, integral_const_mul]

/-- The images of the basis vectors under rotation about the axis. -/
private theorem s_pot_5_aux_rotZ_e3 (ψ : ℝ) :
    rotZ ψ (e3 0) = Real.cos ψ • e3 0 + Real.sin ψ • e3 1 ∧
    rotZ ψ (e3 1) = (-Real.sin ψ) • e3 0 + Real.cos ψ • e3 1 ∧ rotZ ψ (e3 2) = e3 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [s_cyl_1_aux_rz_comp, e3, PiLp.add_apply, PiLp.smul_apply]

/-- A partial derivative of a component is the component of the directional derivative. -/
private theorem s_pot_5_aux_pd3_eq (A : R3 → R3) (hA : Differentiable ℝ A) (j k : Fin 3) (y : R3) :
    pd3 j (fun z ↦ A z k) y = fderiv ℝ A y (e3 j) k := by
  have h : (fun z ↦ A z k) = (EuclideanSpace.proj k : R3 →L[ℝ] ℝ) ∘ A := by rfl
  rw [pd3, h, fderiv_comp y (ContinuousLinearMap.differentiableAt _) (hA y),
      ContinuousLinearMap.fderiv]
  simp

/-- The derivative of an axisymmetric field at a rotated point is the rotated derivative. -/
private theorem s_pot_5_aux_fderiv_rot (A : R3 → R3) (hA : Differentiable ℝ A)
    (hax : Axisymmetric A)
    (φ : ℝ) (x v : R3) :
    fderiv ℝ A (rotZ φ x) v = rotZ φ (fderiv ℝ A x (rotZ (-φ) v)) := by
  obtain ⟨L, hL⟩ := s_pot_5_aux_rotZ_lie φ
  set Lc : R3 →L[ℝ] R3 := (L.toContinuousLinearEquiv : R3 →L[ℝ] R3) with hLcdef
  have hLc : ∀ y, Lc y = rotZ φ y := fun y ↦ by simp [hLcdef, hL]
  have h1 : fderiv ℝ (A ∘ Lc) x = (fderiv ℝ A (Lc x)).comp Lc := by
    rw [fderiv_comp x (hA _) Lc.differentiableAt, ContinuousLinearMap.fderiv]
  have h2 : fderiv ℝ (Lc ∘ A) x = Lc.comp (fderiv ℝ A x) := by
    rw [fderiv_comp x Lc.differentiableAt (hA x), ContinuousLinearMap.fderiv]
  have h3 : (A ∘ Lc) = (Lc ∘ A) := by
    funext y; simp only [Function.comp_apply, hLc, hax φ y]
  have h4 : (fderiv ℝ A (Lc x)).comp Lc = Lc.comp (fderiv ℝ A x) := by rw [← h1, ← h2, h3]
  have h5 := congrArg (fun T : R3 →L[ℝ] R3 ↦ T (rotZ (-φ) v)) h4
  have h6 : rotZ φ (rotZ (-φ) v) = v := by simpa using s_pot_5_aux_rotZ_inv (-φ) v
  simp only [ContinuousLinearMap.comp_apply, hLc, h6] at h5
  exact h5

/-- The curl of a differentiable axisymmetric field is axisymmetric. -/
private theorem s_pot_5_aux_curl (A : R3 → R3) (hA : Differentiable ℝ A) (hax : Axisymmetric A) :
    Axisymmetric (curl3 A) := by
  intro φ x
  have hq : ∀ j k : Fin 3, pd3 j (fun z ↦ A z k) (rotZ φ x)
      = rotZ φ (fderiv ℝ A x (rotZ (-φ) (e3 j))) k := by
    intro j k; rw [s_pot_5_aux_pd3_eq A hA, s_pot_5_aux_fderiv_rot A hA hax]
  have hp : ∀ j k : Fin 3, pd3 j (fun z ↦ A z k) x = fderiv ℝ A x (e3 j) k :=
    fun j k ↦ s_pot_5_aux_pd3_eq A hA j k x
  obtain ⟨l0, l1, l2⟩ := s_cyl_0_aux_curl_apply A (rotZ φ x)
  obtain ⟨m0, m1, m2⟩ := s_cyl_0_aux_curl_apply A x
  obtain ⟨c0, c1, c2⟩ := s_cyl_1_aux_rz_comp φ (curl3 A x)
  obtain ⟨r0, r1, r2⟩ := s_pot_5_aux_rotZ_e3 (-φ)
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, l0, c0, m0, m1, hq, hp, r1, r2, map_add, map_smul,
      s_cyl_1_aux_rz_comp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.cos_neg, Real.sin_neg]
    ring
  · simp only [Fin.mk_one, Fin.isValue, l1, c1, m0, m1, hq, hp, r0, r2, map_add, map_smul,
      s_cyl_1_aux_rz_comp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.cos_neg, Real.sin_neg]
    ring
  · simp only [Fin.reduceFinMk, Fin.isValue, l2, c2, m2, hq, hp, r0, r1, map_add, map_smul,
      s_cyl_1_aux_rz_comp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.cos_neg, Real.sin_neg]
    linear_combination (fderiv ℝ A x (e3 0) 1 - fderiv ℝ A x (e3 1) 0) * Real.sin_sq_add_cos_sq φ

/-- The vector potential and the Biot–Savart velocity of an axisymmetric vorticity are
axisymmetric. -/
theorem biotSavart3_axisymmetric (hP : PotentialTheoryR3) (ξ : R3 → R3) (hξ : ContDiff ℝ ∞ ξ)
    (hc : HasCompactSupport ξ) (hax : Axisymmetric ξ) :
    Axisymmetric (vecPot ξ) ∧ Axisymmetric (biotSavart3 ξ) := by
  have hξc : Continuous ξ := hξ.continuous
  have hA : Axisymmetric (vecPot ξ) := by
    intro φ x
    obtain ⟨r0, r1, r2⟩ := s_cyl_1_aux_rz_comp φ (vecPot ξ x)
    have hrot : ∀ k, vecPot ξ (rotZ φ x) k = -newton3 (fun y ↦ rotZ φ (ξ y) k) x := by
      intro k
      rw [s_pot_5_aux_vecPot_apply, s_pot_5_aux_newton3_rot]
      simp only [hax φ]
    ext k
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue]
      rw [hrot, r0, s_pot_5_aux_vecPot_apply, s_pot_5_aux_vecPot_apply]
      simp only [s_cyl_1_aux_rz_comp]
      have h : (fun y ↦ Real.cos φ * ξ y 0 - Real.sin φ * ξ y 1)
          = (fun y ↦ Real.cos φ * ξ y 0 + (-Real.sin φ) * ξ y 1) := by grind
      rw [h, s_pot_5_aux_newton3_lin ξ hξc hc]
      ring
    · simp only [Fin.mk_one, Fin.isValue]
      rw [hrot, r1, s_pot_5_aux_vecPot_apply, s_pot_5_aux_vecPot_apply]
      simp only [s_cyl_1_aux_rz_comp]
      rw [s_pot_5_aux_newton3_lin ξ hξc hc]
      ring
    · simp only [Fin.reduceFinMk, Fin.isValue]
      rw [hrot, r2, s_pot_5_aux_vecPot_apply]
      simp only [s_cyl_1_aux_rz_comp]
  refine ⟨hA, ?_⟩
  have hcd := (biotSavart3_contDiff hP ξ hξ hc).1
  have hdiff : Differentiable ℝ (vecPot ξ) := hcd.differentiable (by simp)
  exact s_pot_5_aux_curl (vecPot ξ) hdiff hA

/-- An azimuthal lift has no axial component. -/
private theorem s_pot_6_aux2 (r₀ z₀ : ℝ) (f : R2 → ℝ) (y : R3) :
    liftAzim r₀ z₀ f y 2 = 0 := by
  simp [liftAzim, ePhi, e3, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply]

/-- In the plane `x 1 = 0`, the Newtonian potential of the first component of an azimuthal lift
vanishes, by the reflection symmetry of the lift. -/
private theorem s_pot_6_aux3 (r₀ z₀ : ℝ) (f : R2 → ℝ) (p : R3) (hp : p 1 = 0) :
    newton3 (fun y ↦ liftAzim r₀ z₀ f y 0) p = 0 := by
  set σ : R3 ≃ₗᵢ[ℝ] R3 := LinearIsometryEquiv.piLpCongrRight 2
    (fun i : Fin 3 ↦ if i = 1 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)
  have hσ0 : ∀ y : R3, σ y 0 = y 0 := fun y ↦ by simp [σ]
  have hσ1 : ∀ y : R3, σ y 1 = -y 1 := fun y ↦ by simp [σ]
  have hσ2 : ∀ y : R3, σ y 2 = y 2 := fun y ↦ by simp [σ]
  have hσp : σ p = p := by
    ext i; fin_cases i <;> simp [hσ0, hσ1, hσ2, hp]
  have hcyl : ∀ y, cylR (σ y) = cylR y := fun y ↦ by
    simp only [cylR, hσ0, hσ1, neg_sq]
  have hmer : ∀ y, merid r₀ z₀ (σ y) = merid r₀ z₀ y := fun y ↦ by
    simp only [merid, hcyl, hσ2]
  have hξ : ∀ y, liftAzim r₀ z₀ f (σ y) 0 = -(liftAzim r₀ z₀ f y 0) := fun y ↦ by
    simp only [liftAzim, hmer, ePhi, hcyl, hσ0, hσ1, PiLp.add_apply, PiLp.smul_apply, e3,
      PiLp.single_apply, smul_eq_mul]
    simp; ring
  have hG : ∀ y, G3 (p - σ y) = G3 (p - y) := fun y ↦ by
    have : p - σ y = σ (p - y) := by rw [map_sub, hσp]
    simp only [G3, this, LinearIsometryEquiv.norm_map]
  have hI : ∫ y, G3 (p - σ y) * liftAzim r₀ z₀ f (σ y) 0 = ∫ y, G3 (p - y) * liftAzim r₀ z₀ f y 0 :=
    σ.measurePreserving.integral_comp σ.toHomeomorph.measurableEmbedding
      (fun y ↦ G3 (p - y) * liftAzim r₀ z₀ f y 0)
  have hI' : ∫ y, G3 (p - σ y) * liftAzim r₀ z₀ f (σ y) 0 = -∫ y,
      G3 (p - y) * liftAzim r₀ z₀ f y 0 := by
    simp only [hG, hξ, mul_neg, integral_neg]
  unfold newton3
  linarith

/-- Off the axis there is an angle `φ` with `cos φ = x 0 / r` and `sin φ = x 1 / r`. -/
private theorem s_pot_6_aux4 (x : R3) (hx : x ∈ offAxis) :
    ∃ φ : ℝ, Real.cos φ = x 0 / cylR x ∧ Real.sin φ = x 1 / cylR x := by
  have hr : 0 < cylR x := hx
  have hz : ‖(⟨x 0, x 1⟩ : ℂ)‖ = cylR x := by
    simp only [Complex.norm_def, Complex.normSq_mk, cylR, sq]
  have hz0 : (⟨x 0, x 1⟩ : ℂ) ≠ 0 := by
    intro h; rw [h, norm_zero] at hz; linarith
  exact ⟨Complex.arg ⟨x 0, x 1⟩, by rw [Complex.cos_arg hz0, hz], by rw [Complex.sin_arg, hz]⟩

/-- Off the axis the vector potential of an azimuthal lift is azimuthal: it is the swirl lift of the
Stokes stream function. -/
theorem vecPot_azimuthal (hP : PotentialTheoryR3) (r₀ z₀ : ℝ) (hr₀ : 0 < r₀) (f : R2 → ℝ)
    (hf : AdmSrc r₀ f) :
    ∀ x ∈ offAxis, vecPot (liftAzim r₀ z₀ f) x = liftSwirl r₀ z₀ (stokesStream r₀ z₀ f) x := by
  intro x hx
  have hL := lift_contDiff_adm r₀ z₀ hr₀ f hf
  have hax : Axisymmetric (vecPot (liftAzim r₀ z₀ f)) :=
    (biotSavart3_axisymmetric hP _ hL.2.2.1 hL.2.2.2.1
      (axisymmetric_lifts r₀ z₀ f f (fun _ ↦ 0)).1).1
  have hr : 0 < cylR x := hx
  have hne : cylR x ≠ 0 := ne_of_gt hr
  set p : R3 := embed0 r₀ z₀ (merid r₀ z₀ x) with hpdef
  have hp0 : p 0 = cylR x := by
    simp [hpdef, embed0, merid, e3, e, PiLp.add_apply, PiLp.smul_apply]
  have hp1 : p 1 = 0 := by
    simp [hpdef, embed0, merid, e3, e, PiLp.add_apply, PiLp.smul_apply]
  have hp2 : p 2 = x 2 := by
    simp [hpdef, embed0, merid, e3, e, PiLp.add_apply, PiLp.smul_apply]
  have hA0 : vecPot (liftAzim r₀ z₀ f) p 0 = 0 := by
    rw [s_pot_5_aux_vecPot_apply, s_pot_6_aux3 r₀ z₀ f p hp1, neg_zero]
  have hA2 : vecPot (liftAzim r₀ z₀ f) p 2 = 0 := by
    rw [s_pot_5_aux_vecPot_apply]; simp [s_pot_6_aux2, newton3]
  obtain ⟨φ, hc, hs⟩ := s_pot_6_aux4 x hx
  have hxp : rotZ φ p = x := by
    ext i
    fin_cases i <;> simp [rotZ, hp0, hp1, hp2, hc, hs, e3, PiLp.add_apply, PiLp.smul_apply] <;>
        field_simp
  have hAx : vecPot (liftAzim r₀ z₀ f) x = rotZ φ (vecPot (liftAzim r₀ z₀ f) p) := by
    rw [← hxp]; exact hax φ p
  have hm1 : merid r₀ z₀ x 1 = cylR x - r₀ := by
    simp [merid, e, PiLp.add_apply, PiLp.smul_apply]
  have hΓ : stokesStream r₀ z₀ f (merid r₀ z₀ x) = cylR x * vecPot (liftAzim r₀ z₀ f) p 1 := by
    simp only [stokesStream, rr, hm1, ← hpdef]; ring
  rw [hAx]
  unfold liftSwirl
  rw [hΓ, mul_div_cancel_left₀ _ hne]
  ext i
  fin_cases i <;> simp [rotZ, ePhi, hA0, hA2, hc, hs, e3, PiLp.add_apply,
      PiLp.smul_apply, PiLp.neg_apply] <;> ring

end Ring3D
end EulerBlowup
