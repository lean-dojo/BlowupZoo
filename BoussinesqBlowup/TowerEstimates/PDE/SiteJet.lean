/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic

import BoussinesqBlowup.Layer.Objects
public import BoussinesqBlowup.TowerData.Base
import CAS.CEGA
import BoussinesqBlowup.Lit.PotentialTheory
import BoussinesqBlowup.Layer.Iteration.ExactEquation
import Mathlib.Algebra.Order.Archimedean.Real.Hom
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
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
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

/-!
# The site jet row

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `R1primeRow_above_auxCLM`: The shear map of `ξ` is `x ↦ (ξ̂ · x) ξ̂^⊥` with `ξ̂ = ξ / |ξ|`.
* `backgroundRows_above_aux_pd_trig`: A partial derivative of `c sin(ξ · x) + d cos(ξ · x)` is a
  function of the same form, with coefficients `-d ξᵢ` and `c ξᵢ`.
-/

public section

noncomputable section
open Real Set MeasureTheory Finset

namespace BoussinesqBlowup
namespace TowerEstimates

open Layer Tower

/-- The shear map of `ξ` is `x ↦ (ξ̂ · x) ξ̂^⊥` with `ξ̂ = ξ / |ξ|`. -/
theorem R1primeRow_above_auxCLM (ξ : R2) :
    ContinuousLinearMap.smulRight (innerSL ℝ (‖ξ‖⁻¹ • ξ)) (perp (‖ξ‖⁻¹ • ξ)) = shearCLM ξ := by
  ext v k
  simp only [shearCLM, perp, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      real_inner_smul_left,
    smul_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, e,
    PiLp.single_apply]
  fin_cases k <;> simp <;> ring

/-- A partial derivative of `c sin(ξ · x) + d cos(ξ · x)` is a function of the same form, with
coefficients `-d ξᵢ` and `c ξᵢ`. -/
theorem backgroundRows_above_aux_pd_trig (ξ : R2) (c d : ℝ) (i : Fin 2) :
    ∂[i] (fun x : R2 ↦ c * Real.sin (inner ℝ ξ x) + d * Real.cos (inner ℝ ξ x)) =
      fun x ↦ (-(d * ξ i)) * Real.sin (inner ℝ ξ x) + (c * ξ i) * Real.cos (inner ℝ ξ x) := by
  funext x
  unfold PDE.partialDeriv
  have hI : HasFDerivAt (fun x : R2 ↦ inner ℝ ξ x) (innerSL ℝ ξ) x := (innerSL ℝ ξ).hasFDerivAt
  have hs : HasFDerivAt (fun x : R2 ↦ Real.sin (inner ℝ ξ x))
      (Real.cos (inner ℝ ξ x) • innerSL ℝ ξ) x := (Real.hasDerivAt_sin _).comp_hasFDerivAt x hI
  have hc : HasFDerivAt (fun x : R2 ↦ Real.cos (inner ℝ ξ x))
      (-(Real.sin (inner ℝ ξ x)) • innerSL ℝ ξ) x := (Real.hasDerivAt_cos _).comp_hasFDerivAt x hI
  have h : HasFDerivAt (fun x : R2 ↦ c * Real.sin (inner ℝ ξ x) + d * Real.cos (inner ℝ ξ x))
      (c • (Real.cos (inner ℝ ξ x) • innerSL ℝ ξ) +
        d • (-(Real.sin (inner ℝ ξ x)) • innerSL ℝ ξ)) x :=
    (hs.const_mul c).add (hc.const_mul d)
  rw [h.fderiv]
  have he : inner ℝ ξ (EuclideanSpace.single i (1 : ℝ)) = ξ i := by
    simp [EuclideanSpace.inner_single_right]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
    innerSL_apply_apply, smul_eq_mul, he]
  ring

end TowerEstimates
end BoussinesqBlowup
