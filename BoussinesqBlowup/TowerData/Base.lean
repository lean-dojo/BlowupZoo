/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Layer.Objects
import BoussinesqBlowup.TowerData.State
import BoussinesqBlowup.Hypotheses
public import BoussinesqBlowup.TowerData.RunClass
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
import Mathlib.Topology.Sheaves.Init

/-!
# The base of the tower and the analytic rows

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `rot`: The rotation of the plane by the angle `a`.
* `basePsi`: The stream function of the base layer at time `t`: the cosine wave of frequency `N0`
  along the base wave vector, scaled by `-Om0 / N0^2` and cut off by `χ0` in the frame turned by
  `ψ`.
* `BaseOK`: The base conditions of a tower: time starts at `0`, the stirrer starts at rest and stays
  at `0` during the free growth of layer 1, `κ A0 = 1e5`, the base layer is the cut off plane wave
  turned by `ψ`, layer 1 has `β = 1/80` and the base steering, and grows freely as `cosh` and `sinh`
  until its manoeuvre starts.
-/

public section

noncomputable section
open Real Set MeasureTheory
open scoped ContDiff

namespace BoussinesqBlowup
namespace Tower

open Layer

/-- The rotation of the plane by the angle `a`. -/
@[expose] def rot (a : ℝ) (x : R2) : R2 :=
  (Real.cos a * x 0 - Real.sin a * x 1) • e 0 + (Real.sin a * x 0 + Real.cos a * x 1) • e 1

namespace TowerData

variable {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr)

/-- The stream function of the base layer at time `t`: the cosine wave of frequency `N0` along the
base wave vector, scaled by `-Om0 / N0^2` and cut off by `χ0` in the frame turned by `ψ`. -/
@[expose] def basePsi (t' : ℝ) (x : R2) : ℝ :=
  -(T.Om0 t' / T.base.N0 ^ 2) * Real.cos (inner ℝ (T.xi 0 t') x) * Pr.χ0 (rot (-(T.ψ t')) x)

/-- The base conditions of a tower: time starts at `0`, the stirrer starts at rest and stays at `0`
during the free growth of layer 1, `κ A0 = 1e5`, the base layer is the cut off plane wave turned by
`ψ`, layer 1 has `β = 1/80` and the base steering, and grows freely as `cosh` and `sinh` until its
manoeuvre starts. -/
structure BaseOK : Prop where
  /-- The first stage starts at time `0`. -/
  t_zero : T.t 0 = 0
  /-- The stirrer starts at rest. -/
  rest : T.ψ 0 = 0 ∧ derivWithin T.ψ (Icc 0 (T.t 1)) 0 = 0
  /-- The stirrer does not move during the free window. -/
  free_window : ∀ t' ∈ Icc 0 (T.base.firstFreeLength / Real.sqrt (κ * T.base.A0)), T.ψ t' = 0
  /-- The normalisation `κ A₀ = 1e5`. -/
  normalisation : κ * T.base.A0 = 1e5
  /-- The base frequency is at least `sqrt(κ A₀) / 2`. -/
  N0_ge : Real.sqrt (κ * T.base.A0) / 2 ≤ T.base.N0
  /-- The base temperature is the cut off plane wave turned by `ψ`. -/
  theta0 : ∀ t', 0 ≤ t' → ∀ x,
    T.θL 0 t' x = T.base.Theta0 * Real.sin (inner ℝ (T.xi 0 t') x) * Pr.χ0 (rot (-(T.ψ t')) x)
  /-- The base velocity is `∇^⊥` of the base stream function. -/
  u0 : ∀ t', 0 ≤ t' → ∀ x, T.uL 0 t' x = perpGrad (T.basePsi t') x
  /-- The base vorticity is the curl of the base velocity. -/
  om0 : ∀ t', 0 ≤ t' → ∀ x, T.omL 0 t' x = curl2 (T.uL 0 t') x
  /-- The first layer has `β = 1/80`. -/
  beta1 : (T.P 1).β = 1 / 80
  /-- The first layer has steering constant `0.45 / sqrt 2`. -/
  steer1 : (T.P 1).steer = 0.45 / Real.sqrt 2
  /-- The first layer's amplitude unit is `κ A₀`. -/
  units1 : (T.P 1).aPrev = κ * T.base.A0
  /-- The first manoeuvre starts at the end of the free window. -/
  manStart1 : T.manStart 1 = T.base.firstFreeLength / Real.sqrt (κ * T.base.A0)
  /-- During the free window the first layer grows like `cosh` and `sinh` of `sqrt(κ A₀) t`. -/
  free_growth : ∀ t' ∈ Icc 0 (T.manStart 1),
    T.growth 1 t' = Real.cosh (Real.sqrt (κ * T.base.A0) * t') ∧
    T.whatD 1 t' = Real.sinh (Real.sqrt (κ * T.base.A0) * t')

end TowerData

end Tower
end BoussinesqBlowup
