/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Protocol.Readings
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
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
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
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
# The stage field and its controls

The vector field of a stage on the affine core. `StageField.fieldWith` takes a control `u` for the
rate of the stirring angle and moves each layer by the laws `M_i' = D M_i`, `Θ_i' = a_i Ω_i`,
`Ω_i' = b_i Θ_i`, with `D` the strain below layer `i` and `a_i`, `b_i` read off the state. The
growth control freezes the horizontal part of the covector of the layer below the newest one, the
hold control that of the newest one, and the steering `control` blends from the first to the
second and then makes the horizontal part of the newest covector follow the prescribed curve
`Zsteer`, with its kick of strength `λ`. `StageField.Uopen` is the set of allowed states, in which
the flow maps stay invertible, the covectors stay away from zero and the two newest stay upright.

## How it works

On the core the background of a new layer is affine, with temperature `⟨G, x⟩` and velocity `D x`,
`tr D = 0`. The layer is a wave with temperature `Θ F(N ⟨ζ, x⟩)` and vorticity
`Ω F'(N ⟨ζ, x⟩)`, and its velocity is perpendicular to `ζ`, so the wave does not advect itself. Its
residuals on the background vanish when `ζ' = -Dᵀ ζ`, `Θ' = a Ω` and `Ω' = b Θ`, with
`a = -⟨ζ^⊥, G⟩ / (N ‖ζ‖²)` and `b = N ζ₀`. The idea is classical: Craik and Criminale, with a
method that goes back to Kelvin, found exact Navier–Stokes solutions in which a spatially periodic
disturbance with time-dependent wavenumber lives in a basic flow of spatially uniform strain rate,
and Fabijonas and Holm show how the transversality of the wave removes its self-interaction and
derive the law `d_t k + Lᵀ k = 0` of the wave vector. The wave of the Boussinesq temperature on a
linear temperature background and the controls that steer it are as in Alpöge and Buckmaster's
construction. We take the laws as the definition of a vector field on the stage state: the flow
maps move by `M_i' = D M_i`, so that the covectors `ζ_i = M_i⁻ᵀ p_i` obey `ζ_i' = -Dᵀ ζ_i` along
every solution (`Along.hasDerivAt_zeta`). The cascade shows that on the core the layer is exactly
this wave times its ramp, in the linear form that `F(s) = s` gives there (`Cascade.CascadeLemmaIi`),
and Proposition 2.7 (`Planar.OwnedThetaNaturalStatement`, `Planar.OwnedOmegaNaturalStatement`)
computes the residual that the layer adds, in the variables of the cascade.

## References

* A. D. D. Craik and W. O. Criminale, *Evolution of wavelike disturbances in shear flows: a class of
  exact solutions of the Navier–Stokes equations*, Proc. R. Soc. Lond. A 406 (1986), no. 1830,
  13–26, [doi:10.1098/rspa.1986.0061](https://doi.org/10.1098/rspa.1986.0061).
  Exact solutions with spatially periodic disturbances of time-dependent wavenumber in basic flows
  of spatially uniform strain rate, by a method that goes back to Kelvin (abstract).
* B. R. Fabijonas and D. D. Holm, *Multi-frequency Craik–Criminale solutions of the Navier–Stokes
  equations*, [arXiv:nlin/0304049v2](https://arxiv.org/abs/nlin/0304049v2).
  Section 2: the transversality condition (2.6), which makes the quadratic term of the disturbance
  vanish, and the law (2.9) of the wave vector; in the setting of Craik and Criminale the admissible
  base flows are `U = L(t) x + C(t)`.
-/

public section

noncomputable section

open Set Finset


namespace AffineCore

/-- The two time profiles of the protocol, the smooth step `η` and the kick bump `η₂`. -/
structure SteerProfiles where
  /-- The smooth step `η`, used for the time ramps, the blend and the steer. -/
  eta : ℝ → ℝ
  /-- The kick bump `η₂`, of mass one for an admissible design. -/
  eta2 : ℝ → ℝ

/-- The two rates of a stage: the growth rate `Γ` and the steering rate `Λ`. -/
structure StageClock where
  /-- The growth rate `Γ`, the unit of the stage clock `Γ (t - t_in)`. -/
  Gam : ℝ
  /-- The steering rate `Λ`. The kick acts in the last `1 / Λ` of the steer clock. -/
  Lam : ℝ

/-- The numbers that pin down the steering control of a stage: its times, the newest covector at
the end of the blend, and the kick strength. -/
structure StageFrozen where
  /-- The planting time `t_in`. -/
  tin : ℝ
  /-- The time `t_a` at which the growing amplitude reaches its target. -/
  ta : ℝ
  /-- The end `t_1` of the blend. -/
  t1 : ℝ
  /-- The end `t_b` of the steer, the landing time. -/
  tb : ℝ
  /-- The horizontal component `ζ₀(t_1)` of the newest covector at the end of the blend. -/
  z1 : ℝ
  /-- The length `‖ζ(t_1)‖` of the newest covector at the end of the blend. -/
  chi1 : ℝ
  /-- The kick strength `λ`. -/
  lam : ℝ

namespace StageField

/-- The blend weight `1 - η(Γ (t - t_a))`, which with `η` the smooth step passes from `1` at `t_a`
to `0` at `t_a + 1 / Γ`. -/
@[expose] def omega1 (pr : SteerProfiles) (c : StageClock) (F : StageFrozen) (t : ℝ) : ℝ :=
  1 - pr.eta (c.Gam * (t - F.ta))

/-- The prescribed horizontal component of the newest covector during the steer,
`ζ₀(t_1) (1 - η(Γ (t - t_1))) - λ ‖ζ(t_1)‖ η₂(Λ (Γ (t - t_1) - 1))`. The first term turns the
covector back towards vertical and the second is the kick. -/
@[expose] def Zsteer (pr : SteerProfiles) (c : StageClock) (F : StageFrozen) (t : ℝ) : ℝ :=
  F.z1 * (1 - pr.eta (c.Gam * (t - F.t1))) -
    F.lam * F.chi1 * pr.eta2 (c.Lam * (c.Gam * (t - F.t1) - 1))

/-- The time derivative of the prescribed curve `Zsteer`. -/
@[expose] def Zdot (pr : SteerProfiles) (c : StageClock) (F : StageFrozen) (t : ℝ) : ℝ :=
  deriv (Zsteer pr c F) t

/-- The vertical component of the covector of the newest layer, or `1` when there is no layer. -/
@[expose] def topZeta2 {m : ℕ} (P : Planting m) (x : StageState m) : ℝ :=
  if h : 0 < m then (Readings.zeta P x ⟨m - 1, by omega⟩) 1 else 1

/-- The steering control of a stage with `m` layers. It blends the freezing rate of the layer
numbered `m - 1`, just below the newest, into that of the newest layer with the weight `omega1`,
and subtracts `Zdot / (ζ_top)₁`, so that the horizontal component of the newest covector follows
`Zsteer`. -/
@[expose]
def control {m : ℕ} (pr : SteerProfiles) (P : Planting m) (c : StageClock) (F : StageFrozen) (t : ℝ)
    (x : StageState m) : ℝ :=
  Readings.feedback pr.eta P t x m +
    omega1 pr c F t * (Readings.feedback pr.eta P t x (m - 1) - Readings.feedback pr.eta P t x m) -
    Zdot pr c F t / topZeta2 P x

/-- The growth control, the stirring rate that freezes the horizontal component of the covector
of the layer just below the newest one. -/
@[expose]
def growthControl {m : ℕ} (pr : SteerProfiles) (P : Planting m) (t : ℝ) (x : StageState m) : ℝ :=
  Readings.feedback pr.eta P t x (m - 1)

/-- The hold control, the stirring rate that freezes the horizontal component of the covector of
the newest layer. -/
@[expose]
def holdControl {m : ℕ} (pr : SteerProfiles) (P : Planting m) (t : ℝ) (x : StageState m) : ℝ :=
  Readings.feedback pr.eta P t x m

/-- The stage field with control `u`: the angle moves at rate `u`, and layer `i` follows
`M_i' = D M_i`, `Θ_i' = a_i Ω_i`, `Ω_i' = b_i Θ_i`, with `D = Dbelow (i + 1)` at rotation rate `u`
and `a_i`, `b_i` the coefficients `acoef` and `bcoef`. These are the plane wave laws on the
affine background of the base and the older layers. -/
@[expose] def fieldWith {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (u : ℝ → StageState m → ℝ) (t : ℝ)
    (x : StageState m) :
    StageState m :=
  StageState.mk (u t x) (fun i ↦
    Layer.mk ((Readings.Dbelow eta P t x (u t x) (i.val + 1)).comp (x.M i))
      (Readings.acoef eta P t x i * x.Omega i) (Readings.bcoef P x i * x.Theta i))

/-- The stage field under the steering control with the frozen numbers `F`. -/
@[expose]
def field {m : ℕ} (pr : SteerProfiles) (P : Planting m) (c : StageClock) (F : StageFrozen) :
    ℝ → StageState m → StageState m :=
  fieldWith pr.eta P (control pr P c F)

/-- The stage field under the growth control. -/
@[expose]
def growthField {m : ℕ} (pr : SteerProfiles) (P : Planting m) : ℝ → StageState m → StageState m :=
  fieldWith pr.eta P (growthControl pr P)

/-- The stage field under the hold control. -/
@[expose]
def holdField {m : ℕ} (pr : SteerProfiles) (P : Planting m) : ℝ → StageState m → StageState m :=
  fieldWith pr.eta P (holdControl pr P)

/-- The angle component of the stage field is the control. -/
@[simp] theorem fieldWith_psi {m : ℕ} (eta : ℝ → ℝ) (P : Planting m)
    (u : ℝ → StageState m → ℝ) (t : ℝ)
    (x : StageState m) : (fieldWith eta P u t x).psi = u t x := by rfl

/-- The flow map component of layer `i` is `Dbelow (i + 1) ∘ M_i`. -/
@[simp] theorem fieldWith_M {m : ℕ} (eta : ℝ → ℝ) (P : Planting m)
    (u : ℝ → StageState m → ℝ) (t : ℝ)
    (x : StageState m) (i : Fin m) :
    (fieldWith eta P u t x).M i =
      (Readings.Dbelow eta P t x (u t x) (i.val + 1)).comp (x.M i) := by rfl

/-- The temperature amplitude component of layer `i` is `a_i Ω_i`. -/
@[simp] theorem fieldWith_Theta {m : ℕ} (eta : ℝ → ℝ) (P : Planting m)
    (u : ℝ → StageState m → ℝ) (t : ℝ)
    (x : StageState m) (i : Fin m) :
    (fieldWith eta P u t x).Theta i = Readings.acoef eta P t x i * x.Omega i := by rfl

/-- The vorticity amplitude component of layer `i` is `b_i Θ_i`. -/
@[simp] theorem fieldWith_Omega {m : ℕ} (eta : ℝ → ℝ) (P : Planting m)
    (u : ℝ → StageState m → ℝ) (t : ℝ)
    (x : StageState m) (i : Fin m) :
    (fieldWith eta P u t x).Omega i = Readings.bcoef P x i * x.Theta i := by rfl

/-- The three lower thresholds that define the open set of allowed stage states. -/
structure Thresholds where
  /-- Lower threshold for the determinant of every flow map. -/
  detLo : ℝ
  /-- Lower threshold for the length of every covector. -/
  lenLo : ℝ
  /-- Lower threshold for the vertical component of the covectors of the two newest layers. -/
  z2Lo : ℝ

/-- The allowed stage states: every flow map has determinant above `detLo`, every covector has
length above `lenLo`, and the two newest covectors have vertical component above `z2Lo`. -/
@[expose] def Uopen {m : ℕ} (th : Thresholds) (P : Planting m) : Set (StageState m) :=
  {x | ∀ i : Fin m, th.detLo < Mat2.det (x.M i) ∧ th.lenLo < ‖Readings.zeta P x i‖ ∧
    (m ≤ i.val + 2 → th.z2Lo < (Readings.zeta P x i) 1)}

end StageField

end AffineCore
