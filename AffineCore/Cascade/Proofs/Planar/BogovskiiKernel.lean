/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import PDE.FDeriv.PartialDeriv.Support

import BoussinesqBlowup.Lit.BogovskiiPiece
public import AffineCore.Design.Statement.Planar
import AffineCore.Cascade.Proofs.Planar.BogovskiiOperator
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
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
import Mathlib.Tactic.Echelon.Zsqrtd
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
import Mathlib.Topology.Sheaves.Init

/-!
# Lemma 3.1 (a): the Bogovskii kernel

The kernel `kerK φ₀ x z = (∫_{s > 1} s φ₀ (x + (s - 1) z) ds) z` of the Bogovskii operator `bogB`,
for a smooth radial unit bump `φ₀` supported in the ball of radius `1/2`. For `z ≠ 0` it is smooth
in `x`, every derivative in `x` falls on `φ₀` inside the integral, and a bound `C` on a derivative
of `φ₀` gives `|∂^γ kerScalar| |z| ≤ C (1 + (|x| + 1/2) / |z|)` (`BogovskiiKernelStatement.proof`).
The proof writes the kernel through the ray moments `BoussinesqBlowup.Lit.CalderonZygmund.rayMoment`
of the Boussinesq library.

## References

* M. E. Bogovskii, *Solution of the first boundary value problem for the equation of continuity of
  an incompressible medium*, Dokl. Akad. Nauk SSSR 248 (1979), no. 5, 1037–1040 (Russian),
  [Math-Net.Ru](https://www.mathnet.ru/eng/dan43056).
  The origin of the operator.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace AffineCore.Planar

open BoussinesqBlowup BoussinesqBlowup.Lit PDE

namespace BogovskiiKernelStatement

/-- After the substitution `s = 1 + τ`, the scalar kernel is the integral over `τ > 0` of
`ψ (x + τ z) (1 + τ)`. -/
private theorem kerScalar_eq_Ioi_zero (ψ : R2 → ℝ) (x z : R2) :
    kerScalar ψ x z = ∫ t in Ioi (0 : ℝ), (ψ (x + t • z) * t ^ 0 + ψ (x + t • z) * t ^ 1) := by
  unfold kerScalar
  have h := (measurePreserving_add_right volume (1 : ℝ)).setIntegral_preimage_emb
    (measurableEmbedding_addRight (1 : ℝ)) (fun s ↦ s * ψ (x + (s - 1) • z)) (Ioi (1 : ℝ))
  have hpre : (fun t : ℝ ↦ t + 1) ⁻¹' Ioi (1 : ℝ) = Ioi 0 := by norm_num
  rw [hpre] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ ?_)
  simp only [add_sub_cancel_right, pow_zero, pow_one, mul_one]
  ring

/-- For continuous compactly supported `ψ` and `z ≠ 0`, the scalar kernel is the sum of the ray
moments of order `0` and `1`. -/
private theorem kerScalar_eq_rayMoment (ψ : R2 → ℝ) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (x z : R2) (hz : z ≠ 0) :
    kerScalar ψ x z = BoussinesqBlowup.Lit.CalderonZygmund.rayMoment ψ 0 x z +
      BoussinesqBlowup.Lit.CalderonZygmund.rayMoment ψ 1 x z := by
  rw [kerScalar_eq_Ioi_zero]
  unfold BoussinesqBlowup.Lit.CalderonZygmund.rayMoment
  exact integral_add (bogWeight_smul_aux_int ψ hψ hψc x z hz 0)
    (bogWeight_smul_aux_int ψ hψ hψc x z hz 1)

/-- The identity `kerScalar_eq_rayMoment` as an equality of functions of `x`. -/
private theorem kerScalar_eq_rayMoment_fun (ψ : R2 → ℝ) (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (z : R2) (hz : z ≠ 0) :
    (fun y ↦ kerScalar ψ y z) = fun y ↦ BoussinesqBlowup.Lit.CalderonZygmund.rayMoment ψ 0 y z +
      BoussinesqBlowup.Lit.CalderonZygmund.rayMoment ψ 1 y z :=
  funext fun y ↦ kerScalar_eq_rayMoment ψ hψ hψc y z hz

/-- For smooth compactly supported `ψ` and `z ≠ 0`, the scalar kernel is smooth in `x`. -/
private theorem contDiff_kerScalar (ψ : R2 → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (z : R2) (hz : z ≠ 0) : ContDiff ℝ ∞ (fun y ↦ kerScalar ψ y z) := by
  rw [kerScalar_eq_rayMoment_fun ψ hψ.continuous hψc z hz]
  have hk : ∀ k : ℕ, ContDiff ℝ ∞ (fun y : R2 ↦
      BoussinesqBlowup.Lit.CalderonZygmund.rayMoment ψ k y z) := by
    intro k
    have h1 := rayMoment_contDiffOn k ψ hψ hψc
    have h2 : ContDiff ℝ ∞ (fun y : R2 ↦ (y, z)) := contDiff_id.prodMk contDiff_const
    exact h1.comp_contDiff h2 (fun _ ↦ hz)
  exact (hk 0).add (hk 1)

/-- Every iterated partial derivative of a smooth compactly supported `ψ` is smooth, compactly
supported and supported inside any set that holds the support of `ψ`. -/
private theorem iterPartial_smooth_supp (ψ : R2 → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (S : Set R2) (hS : tsupport ψ ⊆ S) (w : List (Fin 2)) :
    ContDiff ℝ ∞ (iteratedPartialDeriv w ψ) ∧ HasCompactSupport (iteratedPartialDeriv w ψ) ∧
      tsupport (iteratedPartialDeriv w ψ) ⊆ S := by
  induction w with
  | nil => exact ⟨hψ, hψc, hS⟩
  | cons i w ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    exact ⟨(contDiff_top_partialDeriv (i := i) h1), HasCompactSupport.partialDeriv h2 i,
      (PDE.tsupport_partialDeriv_subset i).trans h3⟩

/-- Iterated partial derivatives in `x` pass under the integral:
`∂^w kerScalar ψ = kerScalar (∂^w ψ)`. -/
private theorem iterPartial_kerScalar (ψ : R2 → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (z : R2) (hz : z ≠ 0) (w : List (Fin 2)) :
    iteratedPartialDeriv w (fun y ↦ kerScalar ψ y z) = fun y ↦
      kerScalar (iteratedPartialDeriv w ψ) y z := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    obtain ⟨h1, h2, -⟩ := iterPartial_smooth_supp ψ hψ hψc (tsupport ψ) subset_rfl w
    change pd i (iteratedPartialDeriv w fun y ↦ kerScalar ψ y z)
      = fun y ↦ kerScalar (pd i (iteratedPartialDeriv w ψ)) y z
    rw [ih]
    funext x
    exact Planar.BogovskiiOperatorStatement.pd_kerScalar (ψ := iteratedPartialDeriv w ψ) h1 h2
        (z := z) hz i x

end BogovskiiKernelStatement

open Planar.BogovskiiKernelStatement in
/-- Lemma 3.1 (a). For a unit bump `φ₀` and `z ≠ 0`, the kernel `x ↦ kerK φ₀ x z` is smooth, each
derivative `∂^γ` of the scalar kernel is the integral of `s ∂^γ φ₀ (x + (s - 1) z)`, and a uniform
bound `C` on `∂^γ φ₀` gives `|∂^γ kerScalar φ₀ x z| |z| ≤ C (1 + (|x| + 1/2) / |z|)`. -/
theorem BogovskiiKernelStatement.proof : BogovskiiKernelStatement := by
  intro φ₀ hφ₀ z hz
  obtain ⟨hsm, -, hsupp, -⟩ := hφ₀
  have hcs : HasCompactSupport φ₀ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) (1 / 2)) (isClosed_tsupport φ₀)
      (hsupp.trans ball_subset_closedBall)
  refine ⟨?_, fun γ x ↦ ?_⟩
  · change ContDiff ℝ ∞ (fun x ↦ kerScalar φ₀ x z • z)
    exact (contDiff_kerScalar φ₀ hsm hcs z hz).smul contDiff_const
  obtain ⟨-, -, hγS⟩ := iterPartial_smooth_supp φ₀ hsm hcs _ hsupp γ
  have hfun := iterPartial_kerScalar φ₀ hsm hcs z hz γ
  refine ⟨?_, fun C hC ↦ ?_⟩
  · rw [hfun]
    rfl
  · rw [hfun]
    exact Planar.BogovskiiOperatorStatement.kerScalar_bound (iteratedPartialDeriv γ φ₀)
        hγS C hC x z hz

end AffineCore.Planar
