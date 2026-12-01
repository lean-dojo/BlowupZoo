/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import BoussinesqBlowup.Evolution.StageLaws.LocalStepCore.Repack
import BoussinesqBlowup.Kit.Bootstrap
import BoussinesqBlowup.Layer.Propagator
import BoussinesqBlowup.ReducedSystem.Dressed.PreCrossingDressed.Existence
import BoussinesqBlowup.StageStep.NextStage.ChildLayer.Hypotheses
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.CovectorRates

public import BoussinesqBlowup.Tower.Gluing
import BoussinesqBlowup.TowerData.Base
import BoussinesqBlowup.TowerData.Threshold
import CAS.CEGA
public import BoussinesqBlowup.Evolution.StageLaws.Laws.Regularity
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Extend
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
import Mathlib.Topology.Sheaves.Init
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The base tower and its reduced equation

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `BaseDrive`: The drive records of a base run up to `t₁`: the stage drive, the stirrer angle and
  speed bounds, the base vorticity at most `3.3 sqrt (κ A0)`, the child's wave vector length in
  `[1/sqrt 2, 8/psi0 1]`, and an end within slow time `4` of the manoeuvre start.
* `hypRot`: The hyperbolic rotation `cosh a · id + sinh a · ampGen 1 1`, the amplitude propagator of
  a layer growing freely at a constant rate.
* `baseKin_phase_aux_truncField_zero`: Truncated transport by the zero velocity is zero.
* `baseKin_prop_aux_hypRot`: The derivative of `hypRot (σ (t - s))` in `t`.
* `base_drive_Strue_zero_aux_Dlt`: The background gradient of the base layer is the stirrer rotation
  `ψ' J`.
* `base_drive_level_aux_frameE2_hasDerivAt`: The derivative of `frameE2 (ψ t)` is `ψ' frameE2 (ψ
  t)^⊥`.
* `base_drive_aux_psi0_small`: The base tilt `0.45 / sqrt 2 · 1e5^(-1/3)` is at most `1/100`.
-/

public section

noncomputable section
open Real Set MeasureTheory Metric
open scoped ContDiff Topology

namespace BoussinesqBlowup
namespace Tower

open Layer

/-- The drive records of a base run up to `t₁`: the stage drive, the stirrer angle and speed bounds,
the base vorticity at most `3.3 sqrt (κ A0)`, the child's wave vector length in
`[1/sqrt 2, 8/psi0 1]`, and an end within slow time `4` of the manoeuvre start. -/
@[expose] def BaseDrive {κ : ℝ} {Pr : Profiles} (T₀ T' : TowerData κ Pr) (t₁ : ℝ) : Prop :=
  (∀ s ∈ Icc 0 t₁, StageDrive T₀ T' 0 s ∧ |T'.ψ s| ≤ 1 / 4 + 2 * T'.psi0Sched 1 ∧
    (DifferentiableAt ℝ T'.ψ s ∧ |deriv T'.ψ s| ≤ 1) ∧
    |T'.Om0 s| ≤ 33 / 10 * Real.sqrt (κ * T'.base.A0) ∧
    ((2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.xiN 1 s‖ ∧ ‖T'.xiN 1 s‖ ≤ 8 / T'.psi0 1)) ∧
  t₁ ≤ T'.manStart 1 + 4 / T'.varpiS 0

/-- The hyperbolic rotation `cosh a · id + sinh a · ampGen 1 1`, the amplitude propagator of a layer
growing freely at a constant rate. -/
@[expose] def hypRot (a : ℝ) : R2 →L[ℝ] R2 :=
  Real.cosh a • ContinuousLinearMap.id ℝ R2 + Real.sinh a • ampGen 1 1

/-- Truncated transport by the zero velocity is zero. -/
theorem baseKin_phase_aux_truncField_zero (k l : ℕ) (t : ℝ) (G : Analysis.Poly l) :
    Analysis.truncField k l (fun (_ : ℝ) (_ : R2) ↦ (0 : R2)) t G = 0 := by
  have hv : ∀ (m : Fin 2) (p q : ℕ), Analysis.vjet (fun _ : R2 ↦ (0 : R2)) m p q = 0 := by
    intro m p q
    unfold Analysis.vjet Analysis.mixedPartial
    have : (fun _ : R2 ↦ (0 : R2) m) = fun _ ↦ (0 : ℝ) := by funext _; rfl
    rw [this, Analysis.iterPartial_zero]
  have ht : ∀ (m : Fin 2) (p q : ℕ), Analysis.truncJet k (fun _ : R2 ↦ (0 : R2)) m p q = 0 := by
    intro m p q; unfold Analysis.truncJet; rw [hv]; simp
  funext ij
  unfold Analysis.truncField Analysis.Poly.ofFn
  simp [ht]

/-- The derivative of `hypRot (σ (t - s))` in `t`. -/
theorem baseKin_prop_aux_hypRot (σ s t : ℝ) :
    HasDerivAt (fun τ' ↦ hypRot (σ * (τ' - s)))
      ((σ • ampGen 1 1).comp (hypRot (σ * (t - s)))) t := by
  have hlin : HasDerivAt (fun τ' : ℝ ↦ σ * (τ' - s)) σ t := by cas
  have hc := (Real.hasDerivAt_cosh _).comp t hlin
  have hs := (Real.hasDerivAt_sinh _).comp t hlin
  have h := (hc.smul_const (ContinuousLinearMap.id ℝ R2)).add (hs.smul_const (ampGen 1 1))
  refine h.congr_deriv ?_
  ext v i
  fin_cases i <;> simp [hypRot, ampGen, e] <;> ring

/-- The background gradient of the base layer is the stirrer rotation `ψ' J`. -/
theorem base_drive_Strue_zero_aux_Dlt {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr) (t' : ℝ) :
    T'.Dlt 0 t' = (deriv T'.ψ t') • Jop := by
  have hU : (T'.bg 0 t').U t' = T'.uSt t' := by
    funext x; simp [TowerData.bg, TowerData.Ult]
  unfold TowerData.Dlt Background.D
  rw [hU]
  exact TowerEstimates.TowerData.steering_site_gradient T' t'

/-- The derivative of `frameE2 (ψ t)` is `ψ' frameE2 (ψ t)^⊥`. -/
theorem base_drive_level_aux_frameE2_hasDerivAt {ψ : ℝ → ℝ} {d t : ℝ} (h : HasDerivAt ψ d t) :
    HasDerivAt (fun s ↦ frameE2 (ψ s)) (d • perp (frameE2 (ψ t))) t := by
  unfold frameE2
  have hs := (Real.hasDerivAt_sin _).comp t h
  have hc := (Real.hasDerivAt_cos _).comp t h
  have h' := (hs.neg.smul_const (e 0 : R2)).add (hc.smul_const (e 1 : R2))
  refine h'.congr_deriv ?_
  ext i
  fin_cases i <;> simp [perp, e] <;> ring

/-- The base tilt `0.45 / sqrt 2 · 1e5^(-1/3)` is at most `1/100`. -/
theorem base_drive_aux_psi0_small : 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 / 100 := by
  have ha : 0.45 / Real.sqrt 2 ≤ 0.33 := by cega
  have hb : (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 / 40 := by cega
  have h0 : 0 ≤ (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg (by norm_num) _
  calc 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 0.33 * (1 / 40) :=
        mul_le_mul ha hb h0 (by norm_num)
    _ ≤ 1 / 100 := by norm_num

end Tower
end BoussinesqBlowup
