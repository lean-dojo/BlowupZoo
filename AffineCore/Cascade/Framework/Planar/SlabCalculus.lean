/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import PDE.FDeriv.PartialDeriv.Support

import BoussinesqBlowup.Main
import BoussinesqBlowup.Hypotheses
import BoussinesqBlowup.CurlInversion.Basic
public import AffineCore.Design.Statement.Planar
import AffineCore.Cascade.Proofs.Planar.SubstPressure
import AffineCore.Cascade.Proofs.Planar.SubstNormBounds
import PDE.DistributionTheory.TestFunction.IntegrationByParts
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.TotallySplit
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
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.Sheaves.Presheaf
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Calculus on time slabs

Calculus for fields `g(t, x)` that are smooth on `S × R2` for a time slab `S` (`[0, ∞)` or `[0, T)`,
`IsTimeSlab`). Spatial sections are smooth, partial derivatives, the rotated gradient and the
Laplacian of smooth fields stay smooth on the slab, partial derivatives commute, the rotated
gradient is divergence free, parities pass to derivatives, compact support gives vanishing integrals
of derivatives, and the time derivative `pdt` is additive, keeps parity and commutes with the
Laplacian.

`taylor_extension` extends a field smooth on `[0, T) × R2` with bounded derivatives of every order
to a Taylor series on the closed slab `[0, T] × R2`, by continuous extension of each derivative.
This gives the forces on the closed slab in part (c) of Theorem 7.2.
-/

public section

noncomputable section

open Real Set MeasureTheory Filter Topology InnerProductSpace Laplacian
open scoped ContDiff ENNReal NNReal

namespace AffineCore.Planar.Slab

open BoussinesqBlowup PDE

/-- `m + 1 ≤ n` forces `n ≠ 0`. -/
private theorem ne_zero_of_add_one_le {m n : WithTop ℕ∞} (h : m + 1 ≤ n) : n ≠ 0 :=
  (lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one le_add_self) h).ne'

/-- Spatial sections of a field `C^n` on `S × R2` are `C^n`. -/
theorem slice_contDiff {S : Set ℝ} {n : WithTop ℕ∞} {g : ℝ → R2 → ℝ}
    (hg : ContDiffOn ℝ n (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ)) {t : ℝ} (ht : t ∈ S) :
    ContDiff ℝ n (g t) := by
  rw [← contDiffOn_univ]
  exact hg.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y _ ↦ ⟨ht, mem_univ y⟩)

/-- Spatial partial derivatives of a `C^n` field are `C^m` on the slab for `m + 1 ≤ n`. -/
private theorem pd_slice_contDiffOn_of_le {S : Set ℝ} (hS : IsTimeSlab S) {n m : WithTop ℕ∞}
    {g : ℝ → R2 → ℝ} (hg : ContDiffOn ℝ n (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ))
    (hmn : m + 1 ≤ n) (j : Fin 2) :
    ContDiffOn ℝ m (fun z : ℝ × R2 ↦ pd j (g z.1) z.2) (S ×ˢ univ) := by
  have hD : ContDiffOn ℝ m
      (fun z : ℝ × R2 ↦ fderivWithin ℝ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ) z ((0 : ℝ), e j))
      (S ×ˢ univ) :=
    (hg.fderivWithin (Planar.SubstPressureStatement.uniqueDiffOn_slab_prod hS) hmn).clm_apply
      contDiffOn_const
  refine hD.congr ?_
  rintro ⟨t, x⟩ ⟨ht, -⟩
  exact Planar.SubstNormBoundsStatement.bnd_pd_slice_eq hg (ne_zero_of_add_one_le hmn) ht x j

/-- Partial derivatives of a `C^n` function are `C^m` for `m + 1 ≤ n`. -/
theorem pd_contDiff_of_le {n m : WithTop ℕ∞} {f : R2 → ℝ} (hf : ContDiff ℝ n f)
    (hmn : m + 1 ≤ n) (i : Fin 2) : ContDiff ℝ m (pd i f) := ContDiff.partialDeriv hf i hmn

/-- Partial derivatives of a `C^n` function with `n ≠ 0` are continuous. -/
theorem pd_continuous {n : WithTop ℕ∞} {f : R2 → ℝ} (hf : ContDiff ℝ n f) (hn : n ≠ 0)
    (i : Fin 2) : Continuous (pd i f) :=
  (hf.continuous_fderiv hn).clm_apply continuous_const

/-- Partial derivatives of a `C^2` function commute. -/
private theorem pd_comm {n : WithTop ℕ∞} {f : R2 → ℝ} (hf : ContDiff ℝ n f) (hn : 2 ≤ n)
    (i j : Fin 2) (x : R2) : pd i (pd j f) x = pd j (pd i f) x := by
  apply partialDeriv_partialDeriv_comm; fun_prop

/-- `Δ f = ∂_0 ∂_0 f + ∂_1 ∂_1 f` for `C^2` functions. -/
theorem laplacian_eq_pd_pd {n : WithTop ℕ∞} {f : R2 → ℝ} (hf : ContDiff ℝ n f) (hn : 2 ≤ n)
    (x : R2) : Δ f x = pd 0 (pd 0 f) x + pd 1 (pd 1 f) x :=
  ((hf.of_le hn).contDiffAt.coordinate_laplacian_eq_laplacian).symm.trans (Fin.sum_univ_two _)

/-- The rotated gradient of a `C^n` function is `C^m` for `m + 1 ≤ n`. -/
theorem perpGrad_contDiff_of_le {n m : WithTop ℕ∞} {ψ : R2 → ℝ} (hψ : ContDiff ℝ n ψ)
    (hmn : m + 1 ≤ n) : ContDiff ℝ m (perpGrad ψ) := by
  change ContDiff ℝ m (fun x ↦ -(pd 1 ψ x) • e 0 + (pd 0 ψ x) • e 1)
  exact ((pd_contDiff_of_le hψ hmn 1).neg.smul contDiff_const).add
    ((pd_contDiff_of_le hψ hmn 0).smul contDiff_const)

/-- The rotated gradient of a `C^n` field is `C^m` on the slab for `m + 1 ≤ n`. -/
private theorem perpGrad_slice_contDiffOn_of_le {S : Set ℝ} (hS : IsTimeSlab S) {n m : WithTop ℕ∞}
    {g : ℝ → R2 → ℝ} (hg : ContDiffOn ℝ n (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ))
    (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (fun z : ℝ × R2 ↦ perpGrad (g z.1) z.2) (S ×ˢ univ) := by
  change ContDiffOn ℝ m
    (fun z : ℝ × R2 ↦ -(pd 1 (g z.1) z.2) • e 0 + (pd 0 (g z.1) z.2) • e 1) (S ×ˢ univ)
  exact ((pd_slice_contDiffOn_of_le hS hg hmn 1).neg.smul contDiffOn_const).add
    ((pd_slice_contDiffOn_of_le hS hg hmn 0).smul contDiffOn_const)

/-- Each component of the rotated gradient of a `C^n` field is `C^m` on the slab. -/
theorem perpGrad_slice_contDiffOn_apply_of_le {S : Set ℝ} (hS : IsTimeSlab S)
    {n m : WithTop ℕ∞} {g : ℝ → R2 → ℝ}
    (hg : ContDiffOn ℝ n (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ)) (hmn : m + 1 ≤ n)
    (i : Fin 2) :
    ContDiffOn ℝ m (fun z : ℝ × R2 ↦ (perpGrad (g z.1) z.2) i) (S ×ˢ univ) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
    (perpGrad_slice_contDiffOn_of_le hS hg hmn)

/-- The Laplacian of a `C^n` field is `C^m` on the slab for `m + 2 ≤ n`. -/
theorem laplacian_slice_contDiffOn_of_le {S : Set ℝ} (hS : IsTimeSlab S) {n m : WithTop ℕ∞}
    {g : ℝ → R2 → ℝ} (hg : ContDiffOn ℝ n (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ))
    (hmn : m + 2 ≤ n) :
    ContDiffOn ℝ m (fun z : ℝ × R2 ↦ Δ (g z.1) z.2) (S ×ˢ univ) := by
  have h2 : 2 ≤ n := le_trans le_add_self hmn
  have hm1 : m + 1 + 1 ≤ n := by rwa [add_assoc, one_add_one_eq_two]
  have h := (pd_slice_contDiffOn_of_le hS (g := fun t y ↦ pd 0 (g t) y)
      (pd_slice_contDiffOn_of_le hS hg hm1 0) le_rfl 0).add
    (pd_slice_contDiffOn_of_le hS (g := fun t y ↦ pd 1 (g t) y)
      (pd_slice_contDiffOn_of_le hS hg hm1 1) le_rfl 1)
  refine h.congr ?_
  rintro ⟨t, x⟩ ⟨ht, -⟩
  exact laplacian_eq_pd_pd (slice_contDiff hg ht) h2 x

/-- The Laplacian of a smooth field is smooth on the slab. -/
theorem laplacian_slice_contDiffOn {S : Set ℝ} (hS : IsTimeSlab S) {g : ℝ → R2 → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Δ (g z.1) z.2) (S ×ˢ univ) :=
  laplacian_slice_contDiffOn_of_le hS hg (m := ∞) le_rfl

/-- The rotated gradient of a `C^2` function is divergence free. -/
theorem div2_perpGrad {n : WithTop ℕ∞} {ψ : R2 → ℝ} (hψ : ContDiff ℝ n ψ) (hn : 2 ≤ n)
    (x : R2) : div2 (perpGrad ψ) x = 0 := by
  have h0 : (fun y ↦ perpGrad ψ y 0) = fun y ↦ -pd 1 ψ y := funext (perpGrad_apply_zero ψ)
  have h1 : (fun y ↦ perpGrad ψ y 1) = pd 0 ψ := funext (perpGrad_apply_one ψ)
  rw [div2, h0, h1, BoussinesqBlowup.pd_neg, pd_comm hψ hn 0 1 x]
  ring

/-- The trace of the derivative is the divergence. -/
theorem tr_fderiv_eq_div2 {u : R2 → R2} {x : R2} (hu : DifferentiableAt ℝ u x) :
    Mat2.tr (fderiv ℝ u x) = div2 u x := by
  rw [Mat2.tr, Mat2.entry, Mat2.entry, div2, pd, pd, fderiv_coord_apply hu, fderiv_coord_apply hu]

/-- An odd function vanishes at the origin. -/
theorem zero_of_odd {g : R2 → ℝ} (hodd : ∀ y, g (-y) = -g y) : g 0 = 0 := by
  have h := hodd 0
  rw [neg_zero] at h
  linarith

/-- The Laplacian of an even `C^2` function is even. -/
theorem laplacian_even {n : WithTop ℕ∞} {ψ : R2 → ℝ} (hψ : ContDiff ℝ n ψ) (hn : 2 ≤ n)
    (hev : ∀ y, ψ (-y) = ψ y) (x : R2) : Δ ψ (-x) = Δ ψ x := by
  rw [laplacian_eq_pd_pd hψ hn, laplacian_eq_pd_pd hψ hn,
    CurlInversion.pd_neg_of_odd (CurlInversion.pd_neg_of_even hev 0) 0 x,
      CurlInversion.pd_neg_of_odd (CurlInversion.pd_neg_of_even hev 1) 1 x]

/-- A function vanishing outside a ball has compact support. -/
theorem hasCompactSupport_of_vanish {g : R2 → ℝ} {R : ℝ} (h : ∀ y, R ≤ ‖y‖ → g y = 0) :
    HasCompactSupport g := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : R2) R) (fun y hy ↦ h y ?_)
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
  exact hy.le

/-- A continuous function vanishing for `‖y‖ > R` vanishes for `‖y‖ ≥ R`. -/
private theorem vanish_of_vanish_gt {g : R2 → ℝ} (hg : Continuous g) {R : ℝ} (hR : 0 < R)
    (h : ∀ y, R < ‖y‖ → g y = 0) (x : R2) (hx : R ≤ ‖x‖) : g x = 0 := by
  have hcl : IsClosed {y : R2 | g y = 0} := isClosed_eq hg continuous_const
  have hsub : (Metric.closedBall (0 : R2) R)ᶜ ⊆ {y : R2 | g y = 0} := by
    intro y hy
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hy
    exact h y hy
  have hcs := closure_minimal hsub hcl
  rw [closure_compl, interior_closedBall _ hR.ne'] at hcs
  exact hcs (by rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]; exact hx)

/-- Partial derivatives vanish outside the ball where the function does. -/
theorem pd_vanish {n : WithTop ℕ∞} {g : R2 → ℝ} (hg : ContDiff ℝ n g) (hn : n ≠ 0) {R : ℝ}
    (hR : 0 < R) (h : ∀ y, R ≤ ‖y‖ → g y = 0) (j : Fin 2) (x : R2) (hx : R ≤ ‖x‖) :
    pd j g x = 0 :=
  vanish_of_vanish_gt (pd_continuous hg hn j) hR
    (fun y hy ↦ BoussinesqBlowup.Evolution.pd_eq_zero_of_vanish
      (fun y' hy' ↦ h y' hy'.le) j y hy) x hx

/-- Iterated partial derivatives vanish where `‖x‖ > R` when the function does. -/
theorem iterPartial_vanish_gt {g : R2 → ℝ} {R : ℝ} (h : ∀ y, R < ‖y‖ → g y = 0) :
    ∀ (w : List (Fin 2)) (x : R2), R < ‖x‖ → iteratedPartialDeriv w g x = 0
  | [], x, hx => h x hx
  | i :: w, x, hx =>
      BoussinesqBlowup.Evolution.pd_eq_zero_of_vanish (iterPartial_vanish_gt h w) i x hx

/-- The Laplacian vanishes where `‖x‖ > R` when the function does. -/
theorem laplacian_vanish_gt {n : WithTop ℕ∞} {g : R2 → ℝ} (hg : ContDiff ℝ n g) (hn : 2 ≤ n)
    {R : ℝ} (h : ∀ y, R < ‖y‖ → g y = 0) (x : R2) (hx : R < ‖x‖) : Δ g x = 0 := by
  rw [laplacian_eq_pd_pd hg hn,
      BoussinesqBlowup.Evolution.pd_eq_zero_of_vanish
        (BoussinesqBlowup.Evolution.pd_eq_zero_of_vanish h 0) 0 x hx,
    BoussinesqBlowup.Evolution.pd_eq_zero_of_vanish
      (BoussinesqBlowup.Evolution.pd_eq_zero_of_vanish h 1) 1 x hx, add_zero]

/-- Partial derivatives of compactly supported functions integrate to zero. -/
theorem integral_pd_eq_zero {n : WithTop ℕ∞} {g : R2 → ℝ} (hg : ContDiff ℝ n g) (hn : n ≠ 0)
    (hc : HasCompactSupport g) (j : Fin 2) : ∫ x, pd j g x = 0 :=
  PDE.DistributionTheory.integral_partialDeriv_eq_zero_of_hasCompactSupport j
    (hg.of_le (ENat.one_le_iff_ne_zero_withTop.mpr hn)) hc

/-- The divergence of a compactly supported field integrates to zero. -/
theorem integral_div2_eq_zero {n : WithTop ℕ∞} {V : R2 → R2} (hV : ContDiff ℝ n V)
    (hn : n ≠ 0) (hc : HasCompactSupport V) : ∫ x, div2 V x = 0 := by
  have hVi : ∀ i : Fin 2, ContDiff ℝ n (fun y ↦ V y i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hV
  have hci : ∀ i : Fin 2, HasCompactSupport (fun y ↦ V y i) := fun i ↦
    hc.comp_left (g := fun v : R2 ↦ v i) rfl
  have hint : ∀ i : Fin 2, Integrable (fun x ↦ pd i (fun y ↦ V y i) x) := fun i ↦
    (pd_continuous (hVi i) hn i).integrable_of_hasCompactSupport
      (HasCompactSupport.partialDeriv (hci i) i)
  unfold div2
  rw [integral_add (hint 0) (hint 1), integral_pd_eq_zero (hVi 0) hn (hci 0) 0,
    integral_pd_eq_zero (hVi 1) hn (hci 1) 1, add_zero]

/-- The Laplacian of a compactly supported `C^2` function integrates to zero. -/
theorem integral_laplacian_eq_zero {n : WithTop ℕ∞} {ψ : R2 → ℝ} (hψ : ContDiff ℝ n ψ)
    (hn : 2 ≤ n) (hc : HasCompactSupport ψ) : ∫ x, Δ ψ x = 0 := by
  have hfun : (fun x ↦ Δ ψ x) = fun x ↦ pd 0 (pd 0 ψ) x + pd 1 (pd 1 ψ) x :=
    funext fun x ↦ laplacian_eq_pd_pd hψ hn x
  have h11 : (1 : WithTop ℕ∞) + 1 ≤ n := by rwa [one_add_one_eq_two]
  have hs : ∀ j, ContDiff ℝ 1 (pd j ψ) := fun j ↦ pd_contDiff_of_le hψ h11 j
  have hcs : ∀ j, HasCompactSupport (pd j ψ) := fun j ↦ HasCompactSupport.partialDeriv hc j
  have hint : ∀ j, Integrable (fun x ↦ pd j (pd j ψ) x) :=
    fun j ↦ (pd_continuous (hs j) one_ne_zero j).integrable_of_hasCompactSupport
      (HasCompactSupport.partialDeriv (hcs j) j)
  rw [hfun, integral_add (hint 0) (hint 1), integral_pd_eq_zero (hs 0) one_ne_zero (hcs 0) 0,
    integral_pd_eq_zero (hs 1) one_ne_zero (hcs 1) 1, add_zero]

/-- The time derivative vanishes where the field vanishes for all times of the slab. -/
theorem pdt_vanish_gt {S : Set ℝ} (hS : IsTimeSlab S) {g : ℝ → R2 → ℝ} {R : ℝ}
    (h : ∀ τ ∈ S, ∀ y : R2, R < ‖y‖ → g τ y = 0) {t : ℝ} (ht : t ∈ S) (x : R2) (hx : R < ‖x‖) :
    pdt g t x = 0 :=
  Planar.SubstPressureStatement.pdt_eq_zero hS (fun τ hτ ↦ h τ hτ x hx) ht

/-- The time derivative of an odd field is odd. -/
theorem pdt_of_oddOn {S : Set ℝ} (hS : IsTimeSlab S) {g : ℝ → R2 → ℝ} (hodd : OddOn S g)
    {t : ℝ} (ht : t ∈ S) (x : R2) : pdt g t (-x) = -pdt g t x := by
  have h1 : pdt g t (-x) = pdt (fun τ y ↦ g τ (-y)) t x := rfl
  rw [h1, Planar.SubstPressureStatement.pdt_congr hS (h := fun τ y ↦ -g τ y)
      (fun τ hτ ↦ hodd τ hτ x) ht]
  exact derivWithin.neg

/-- The time derivative of an even field is even. -/
theorem pdt_of_evenOn {S : Set ℝ} (hS : IsTimeSlab S) {g : ℝ → R2 → ℝ} (hev : EvenOn S g)
    {t : ℝ} (ht : t ∈ S) (x : R2) : pdt g t (-x) = pdt g t x := by
  have h1 : pdt g t (-x) = pdt (fun τ y ↦ g τ (-y)) t x := rfl
  rw [h1, Planar.SubstPressureStatement.pdt_congr hS (h := g) (fun τ hτ ↦ hev τ hτ x) ht]

/-- The time derivative is additive for fields differentiable in time. -/
private theorem pdt_add_of_differentiable {g₁ g₂ : ℝ → R2 → ℝ} {t : ℝ} (ht : 0 ≤ t) {x : R2}
    (h₁ : DifferentiableWithinAt ℝ (fun τ ↦ g₁ τ x) (Ici 0) t)
    (h₂ : DifferentiableWithinAt ℝ (fun τ ↦ g₂ τ x) (Ici 0) t) :
    pdt (fun τ y ↦ g₁ τ y + g₂ τ y) t x = pdt g₁ t x + pdt g₂ t x :=
  (h₁.hasDerivWithinAt.add h₂.hasDerivWithinAt).derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- The time derivative is the derivative within `[0, ∞)` for fields `C^n` on the slab, `n ≠ 0`. -/
private theorem pdt_hasDerivWithinAt {S : Set ℝ} (hS : IsTimeSlab S) {n : WithTop ℕ∞}
    {g : ℝ → R2 → ℝ}
    (hg : ContDiffOn ℝ n (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ)) (hn : n ≠ 0) {t : ℝ}
    (ht : t ∈ S) (x : R2) :
    HasDerivWithinAt (fun τ ↦ g τ x) (pdt g t x) (Ici 0) t := by
  rw [Planar.SubstNormBoundsStatement.bnd_pdt_slice_eq hS hg hn ht x]
  exact (Planar.SubstNormBoundsStatement.bnd_hasDerivWithinAt_slab hg hn ht
      x).mono_of_mem_nhdsWithin
      (Planar.SubstPressureStatement.slab_mem_nhdsWithin_Ici hS ht)

/-- Fields `C^n` on the slab are differentiable in time within `[0, ∞)`. -/
theorem differentiableWithinAt_time {S : Set ℝ} (hS : IsTimeSlab S) {n : WithTop ℕ∞}
    {g : ℝ → R2 → ℝ} (hg : ContDiffOn ℝ n (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ))
    (hn : n ≠ 0) {t : ℝ} (ht : t ∈ S) (x : R2) :
    DifferentiableWithinAt ℝ (fun τ ↦ g τ x) (Ici 0) t :=
  (pdt_hasDerivWithinAt hS hg hn ht x).differentiableWithinAt

/-- The time derivative of a `C^n` field is `C^m` on the slab for `m + 1 ≤ n`. -/
private theorem pdt_slice_contDiffOn_of_le {S : Set ℝ} (hS : IsTimeSlab S) {n m : WithTop ℕ∞}
    {g : ℝ → R2 → ℝ} (hg : ContDiffOn ℝ n (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ))
    (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (fun z : ℝ × R2 ↦ pdt g z.1 z.2) (S ×ˢ univ) := by
  have hD : ContDiffOn ℝ m
      (fun z : ℝ × R2 ↦ fderivWithin ℝ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ) z
        ((1 : ℝ), (0 : R2))) (S ×ˢ univ) :=
    (hg.fderivWithin (Planar.SubstPressureStatement.uniqueDiffOn_slab_prod hS) hmn).clm_apply
      contDiffOn_const
  refine hD.congr ?_
  rintro ⟨t, x⟩ ⟨ht, -⟩
  exact Planar.SubstNormBoundsStatement.bnd_pdt_slice_eq hS hg (ne_zero_of_add_one_le hmn) ht x

/-- The time derivative is additive for fields `C^n` on the slab. -/
private theorem pdt_add {S : Set ℝ} (hS : IsTimeSlab S) {n : WithTop ℕ∞} {g₁ g₂ : ℝ → R2 → ℝ}
    (h₁ : ContDiffOn ℝ n (fun z : ℝ × R2 ↦ g₁ z.1 z.2) (S ×ˢ univ))
    (h₂ : ContDiffOn ℝ n (fun z : ℝ × R2 ↦ g₂ z.1 z.2) (S ×ˢ univ)) (hn : n ≠ 0) {t : ℝ}
    (ht : t ∈ S) (x : R2) :
    pdt (fun τ y ↦ g₁ τ y + g₂ τ y) t x = pdt g₁ t x + pdt g₂ t x :=
  pdt_add_of_differentiable (Planar.SubstNormBoundsStatement.e33_slab_subset hS ht)
    (differentiableWithinAt_time hS h₁ hn ht x)
    (differentiableWithinAt_time hS h₂ hn ht x)

/-- The time derivative commutes with the Laplacian for `C^3` fields. -/
theorem pdt_laplacian_comm {S : Set ℝ} (hS : IsTimeSlab S) {n : WithTop ℕ∞} {g : ℝ → R2 → ℝ}
    (hg : ContDiffOn ℝ n (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ)) (hn : 3 ≤ n) {t : ℝ}
    (ht : t ∈ S) (x : R2) :
    pdt (fun τ y ↦ Δ (g τ) y) t x = Δ (pdt g t) x := by
  have h21 : (2 : WithTop ℕ∞) + 1 ≤ n := by
    have h : (2 : WithTop ℕ∞) + 1 = 3 := by norm_num
    rwa [h]
  have h2 : (2 : WithTop ℕ∞) ≤ n := le_trans le_self_add h21
  have hgi : ∀ i : Fin 2, ContDiffOn ℝ 2 (fun z : ℝ × R2 ↦ pd i (g z.1) z.2) (S ×ˢ univ) :=
    fun i ↦ pd_slice_contDiffOn_of_le hS hg h21 i
  have hgii : ∀ i : Fin 2,
      ContDiffOn ℝ 1 (fun z : ℝ × R2 ↦ pd i (pd i (g z.1)) z.2) (S ×ˢ univ) :=
    fun i ↦ pd_slice_contDiffOn_of_le hS (g := fun t y ↦ pd i (g t) y) (hgi i)
      (by rw [one_add_one_eq_two]) i
  have hpt : ContDiffOn ℝ 2 (fun z : ℝ × R2 ↦ pdt g z.1 z.2) (S ×ˢ univ) :=
    pdt_slice_contDiffOn_of_le hS hg h21
  have hΔ : ∀ τ ∈ S, ∀ y, Δ (g τ) y = pd 0 (pd 0 (g τ)) y + pd 1 (pd 1 (g τ)) y :=
    fun τ hτ y ↦ laplacian_eq_pd_pd (slice_contDiff hg hτ) h2 y
  rw [Planar.SubstPressureStatement.pdt_congr hS (h := fun τ y ↦
      pd 0 (pd 0 (g τ)) y + pd 1 (pd 1 (g τ)) y)
    (fun τ hτ ↦ hΔ τ hτ x) ht,
    pdt_add hS (g₁ := fun τ y ↦ pd 0 (pd 0 (g τ)) y) (g₂ := fun τ y ↦ pd 1 (pd 1 (g τ)) y)
      (hgii 0) (hgii 1) one_ne_zero ht x,
    laplacian_eq_pd_pd (slice_contDiff hpt ht) le_rfl x]
  have step : ∀ i : Fin 2,
      pdt (fun τ y ↦ pd i (pd i (g τ)) y) t x = pd i (pd i (pdt g t)) x := by
    intro i
    rw [pdt_pd_comm hS (g := fun τ y ↦ pd i (g τ) y) (hgi i) le_rfl ht x i]
    have hfun : pdt (fun τ y ↦ pd i (g τ) y) t = pd i (pdt g t) :=
      funext fun y ↦ pdt_pd_comm hS hg h2 ht y i
    rw [hfun]
  rw [step 0, step 1]

/-- A Lipschitz function on `A` has a limit at every point of the closure of `A`, in a complete
space. -/
private theorem exists_tendsto_of_lipschitzOnWith {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] [CompleteSpace Y] {K : ℝ≥0} {f : X → Y} {A : Set X}
    (hf : LipschitzOnWith K f A) {x : X} (hx : x ∈ closure A) :
    ∃ y, Tendsto f (𝓝[A] x) (𝓝 y) := by
  have : (𝓝[A] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hc : Cauchy (𝓝[A] x) := cauchy_nhds.mono nhdsWithin_le_nhds
  exact cauchy_map_iff_exists_tendsto.mp
    (hc.map_of_le hf.uniformContinuousOn (le_principal_iff.mpr self_mem_nhdsWithin))

/-- Derivatives extend to the closure: if `f` has derivatives on a convex open set and `q`, `q'` are
continuous extensions of `f`, `f'` to its closure, then `q` has derivative `q'` there. -/
theorem hasFDerivWithinAt_of_closure {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s₀ s s' : Set E} {f q : E → F}
    {f' q' : E → E →L[ℝ] F} (hopen : IsOpen s₀) (hconv : Convex ℝ s₀) (h₀ : s₀ ⊆ s)
    (hcl : closure s₀ = s') (hf : ∀ z ∈ s, HasFDerivWithinAt f (f' z) s z)
    (hq : ∀ z ∈ s, q z = f z) (hq' : ∀ z ∈ s, q' z = f' z) (hqc : ContinuousOn q s')
    (hq'c : ContinuousOn q' s') {z : E} (hz : z ∈ s') : HasFDerivWithinAt q (q' z) s' z := by
  have hsub : s₀ ⊆ s' := hcl ▸ subset_closure
  have hat : ∀ y ∈ s₀, HasFDerivAt q (f' y) y := fun y hy ↦
    ((hf y (h₀ hy)).hasFDerivAt (mem_of_superset (hopen.mem_nhds hy) h₀)).congr_of_eventuallyEq
      (eventuallyEq_of_mem (hopen.mem_nhds hy) fun w hw ↦ hq w (h₀ hw))
  have hdiff : DifferentiableOn ℝ q s₀ := fun y hy ↦
    (hat y hy).differentiableAt.differentiableWithinAt
  have hcont : ∀ y ∈ closure s₀, ContinuousWithinAt q s₀ y := fun y hy ↦
    (hqc y (hcl ▸ hy)).mono hsub
  have htend : Tendsto (fun y ↦ fderiv ℝ q y) (𝓝[s₀] z) (𝓝 (q' z)) := by
    refine ((hq'c z hz).mono hsub).tendsto.congr' ?_
    exact eventually_nhdsWithin_of_forall fun y hy ↦
      show q' y = fderiv ℝ q y by rw [hq' y (h₀ hy), (hat y hy).fderiv]
  exact hcl ▸ hasFDerivWithinAt_closure_of_tendsto_fderiv hdiff hconv hopen hcont htend

/-- A continuous function zero on a dense subset vanishes. -/
theorem eqOn_zero_of_closure {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [Zero Y] {h : X → Y} {S t : Set X} (hc : ContinuousOn h t) (hSt : S ⊆ t)
    (htS : t ⊆ closure S) (h0 : ∀ z ∈ S, h z = 0) : ∀ z ∈ t, h z = 0 :=
  Set.EqOn.of_subset_closure (f := h) (g := fun _ ↦ 0) h0 hc continuousOn_const hSt htS

/- Shortcut instance: from Mathlib v4.34 on, instance search for it times out. -/
/-- Continuous multilinear maps on `ℝ × R2` form a complete space. -/
instance (m : ℕ) : CompleteSpace (ℝ × R2 [×m]→L[ℝ] ℝ) :=
  ContinuousMultilinearMap.instCompleteSpace

/-- Taylor extension to the closed slab: a field smooth on `[0, T) × R2` with bounded derivatives of
every order has a Taylor series on `[0, T] × R2` that agrees with its derivatives on `[0, T) × R2`
and is their limit at the endpoint. -/
theorem taylor_extension {T : ℝ} (hT : 0 < T) {g : ℝ × R2 → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Ico 0 T ×ˢ univ))
    (hb : ∀ k : ℕ, ∃ M : ℝ, ∀ z ∈ Ico 0 T ×ˢ (univ : Set R2),
      ‖iteratedFDerivWithin ℝ k g (Ico 0 T ×ˢ univ) z‖ ≤ M) :
    ∃ Q : ℝ × R2 → (m : ℕ) → ((ℝ × R2) [×m]→L[ℝ] ℝ),
      HasFTaylorSeriesUpToOn ∞ (fun z ↦ (Q z 0).curry0) Q (Icc 0 T ×ˢ univ) ∧
      (∀ z ∈ Ico 0 T ×ˢ (univ : Set R2), ∀ m : ℕ,
        Q z m = iteratedFDerivWithin ℝ m g (Ico 0 T ×ˢ univ) z) ∧
      (∀ z ∈ Icc 0 T ×ˢ (univ : Set R2), ∀ m : ℕ,
        Tendsto (fun y ↦ iteratedFDerivWithin ℝ m g (Ico 0 T ×ˢ univ) y)
          (𝓝[Ico 0 T ×ˢ univ] z) (𝓝 (Q z m))) := by
  set S : Set (ℝ × R2) := Ico 0 T ×ˢ univ with hS
  set P : ℝ × R2 → FormalMultilinearSeries ℝ (ℝ × R2) ℝ := ftaylorSeriesWithin ℝ g S
  have hcl : closure S = Icc 0 T ×ˢ univ := by
    rw [hS, closure_prod_eq, closure_Ico hT.ne, closure_univ]
  have hcl₀ : closure (Ioo 0 T ×ˢ (univ : Set R2)) = Icc 0 T ×ˢ univ := by
    rw [closure_prod_eq, closure_Ioo hT.ne, closure_univ]
  have hconvS : Convex ℝ S := (convex_Ico 0 T).prod convex_univ
  have hP : HasFTaylorSeriesUpToOn ∞ g P S :=
    hg.ftaylorSeriesWithin ((uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ)
  have hlt : ∀ m : ℕ, (m : ℕ∞ω) < (∞ : ℕ∞ω) := fun m ↦ by exact_mod_cast ENat.natCast_lt_top m
  have hlip : ∀ m : ℕ, ∃ K : ℝ≥0, LipschitzOnWith K (fun y ↦ P y m) S := by
    intro m
    obtain ⟨M, hM⟩ := hb m.succ
    refine ⟨M.toNNReal, hconvS.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun z hz ↦ hP.fderivWithin m (hlt m) z hz) fun z hz ↦ ?_⟩
    rw [← NNReal.coe_le_coe, coe_nnNorm, ContinuousMultilinearMap.curryLeft_norm,
      Real.coe_toNNReal']
    exact (hM z hz).trans (le_max_left _ _)
  refine ⟨fun z m ↦ extendFrom S (fun y ↦ P y m) z, ?_, ?_, ?_⟩
  rotate_left
  · intro z hz m
    exact extendFrom_extends (hP.cont m (hlt m).le) z hz
  · intro z hz m
    obtain ⟨K, hK⟩ := hlip m
    exact tendsto_extendFrom (exists_tendsto_of_lipschitzOnWith hK (hcl.symm ▸ hz))
  have hQc : ∀ m : ℕ, ContinuousOn (fun z ↦ extendFrom S (fun y ↦ P y m) z) (Icc 0 T ×ˢ univ) :=
    fun m ↦ continuousOn_extendFrom hcl.symm.subset fun z hz ↦ by
      obtain ⟨K, hK⟩ := hlip m
      exact exists_tendsto_of_lipschitzOnWith hK (hcl.symm ▸ hz)
  have hQS : ∀ m : ℕ, ∀ z ∈ S, extendFrom S (fun y ↦ P y m) z = P z m := fun m z hz ↦
    extendFrom_extends (hP.cont m (hlt m).le) z hz
  refine (hasFTaylorSeriesUpToOn_top_iff' le_rfl).mpr ⟨fun _ _ ↦ rfl, fun m z hz ↦ ?_⟩
  have hcurry : ContinuousOn (fun z ↦ (extendFrom S (fun y ↦ P y m.succ) z).curryLeft)
      (Icc 0 T ×ˢ univ) :=
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin m.succ ↦ ℝ × R2) ℝ).continuous
      |>.comp_continuousOn (hQc m.succ)
  exact hasFDerivWithinAt_of_closure (s := S) (f := fun y ↦ P y m)
    (f' := fun y ↦ (P y m.succ).curryLeft) ((isOpen_Ioo).prod isOpen_univ)
    ((convex_Ioo 0 T).prod convex_univ) (prod_mono Ioo_subset_Ico_self subset_rfl) hcl₀
    (fun y hy ↦ hP.fderivWithin m (hlt m) y hy) (hQS m)
    (fun y hy ↦ by rw [hQS m.succ y hy]) (hQc m) hcurry hz

end AffineCore.Planar.Slab
