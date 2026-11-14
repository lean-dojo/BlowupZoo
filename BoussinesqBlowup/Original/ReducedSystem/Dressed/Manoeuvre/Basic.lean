/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Reduced
import BoussinesqBlowup.Original.ReducedSystem.Prufer
public import CAS.CEGA
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Real.Pi.Bounds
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
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Dressings and the flat manoeuvre

Defines the dressing of the reduced system (`Dressing`) and the boxes it lives in (`InAdditiveBox`,
`InRealizedBigBox`), the dressed stage field `dressedRsField`, the flat over-tilt control and field
(`flatOverTiltControl`, `flatOverTiltField`), and the pre-crossing runs, hold trajectories and flat
manoeuvres built from them (`DressedPreCrossingRun`, `IsHoldTrajectory`, `FlatManoeuvre`). Under
the over-tilt control the dressed field is the window field (`flat_bridge`). The clock
comparison and smooth window-field lemmas also support the dressed control estimates.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff

namespace BoussinesqBlowup
namespace ReducedSystem

/-- A dressing of the reduced system: five functions of slow time `ε₁, ε₂, ε₃, Λ, ηadd` through
which the errors of the tower enter the stage equations (5.8). The factors `1 + εᵢ` multiply the
three nonlinear right sides and `η = Λ * C + ηadd` is added to `C'`. -/
structure Dressing where
  /-- Relative error of the rate `Φ' = sin (ψ₀ p) / ψ₀`, the drift of the parent's gradient
  amplitude. -/
  ε₁ : ℝ → ℝ
  /-- Relative error of the Biot-Savart feed `Θ' = V / (ψ₀ ^ 2 + C ^ 2)`. -/
  ε₂ : ℝ → ℝ
  /-- Relative error of the torque term `V' = τ Θ`. -/
  ε₃ : ℝ → ℝ
  /-- Coefficient of the part of the error in `C'` that is proportional to `C`. -/
  Λ : ℝ → ℝ
  /-- Additive part of the error in `C'`. -/
  ηadd : ℝ → ℝ

namespace Dressing

/-- The total error `Λ s * C + ηadd s` added to the equation `C' = Φ` at slow time `s` and turn
`C`. -/
@[expose] def η (d : Dressing) (s C : ℝ) : ℝ := d.Λ s * C + d.ηadd s

/-- The trivial dressing, all five functions zero, under which the dressed equations are the reduced
system (5.1). -/
@[expose] def trivial : Dressing := ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩

/-- All five functions of the dressing are `C^1` on the whole line, as the windows require. -/
@[expose] def IsC1 (d : Dressing) : Prop :=
  ContDiff ℝ 1 d.ε₁ ∧ ContDiff ℝ 1 d.ε₂ ∧ ContDiff ℝ 1 d.ε₃ ∧ ContDiff ℝ 1 d.Λ ∧ ContDiff ℝ 1 d.ηadd

/-- The additive box of sizes `εbar` and `ηbar`: every `|εᵢ|` is at most `εbar`, the proportional
part `Λ` vanishes and `|ηadd| ≤ ηbar` at all times. The certificates work in the boxes Dressed Big
`(0.0015, 0.002)` and Dressed Small `(0.0008, 0.0002)`. -/
structure InAdditiveBox (εbar ηbar : ℝ) (d : Dressing) : Prop where
  /-- `|ε₁| ≤ εbar` at all times. -/
  eps1 : ∀ s, |d.ε₁ s| ≤ εbar
  /-- `|ε₂| ≤ εbar` at all times. -/
  eps2 : ∀ s, |d.ε₂ s| ≤ εbar
  /-- `|ε₃| ≤ εbar` at all times. -/
  eps3 : ∀ s, |d.ε₃ s| ≤ εbar
  /-- The proportional part `Λ` is identically zero. -/
  lam : ∀ s, d.Λ s = 0
  /-- `|ηadd| ≤ ηbar` at all times. -/
  eta : ∀ s, |d.ηadd s| ≤ ηbar

/-- The realized Big box, the shape of dressing the tower delivers at stage `k = 1`:
`|εᵢ| ≤ 0.0015`, `|Λ| ≤ 0.00032` and `|ηadd| ≤ 1e-10` at all times. -/
structure InRealizedBigBox (d : Dressing) : Prop where
  /-- `|ε₁| ≤ 0.0015` at all times. -/
  eps1 : ∀ s, |d.ε₁ s| ≤ 0.0015
  /-- `|ε₂| ≤ 0.0015` at all times. -/
  eps2 : ∀ s, |d.ε₂ s| ≤ 0.0015
  /-- `|ε₃| ≤ 0.0015` at all times. -/
  eps3 : ∀ s, |d.ε₃ s| ≤ 0.0015
  /-- `|Λ| ≤ 0.00032` at all times. -/
  lam : ∀ s, |d.Λ s| ≤ 0.00032
  /-- `|ηadd| ≤ 1e-10` at all times. -/
  eta : ∀ s, |d.ηadd s| ≤ 1e-10

end Dressing

/-- The dressed stage field (5.8) at slow time `s` under the control value `p`: `C' = Φ + η`,
`Φ' = (1 + ε₁) sin (ψ₀ p) / ψ₀`, `Θ' = (1 + ε₂) V / (ψ₀ ^ 2 + C ^ 2)` and `V' = (1 + ε₃) τ Θ`. -/
@[expose] def dressedRsField (ψ₀ : ℝ) (d : Dressing) (s p : ℝ) (x : St) : St :=
  ![x.Φ + d.η s x.C, (1 + d.ε₁ s) * (sin (ψ₀ * p) / ψ₀), (1 + d.ε₂ s) * (x.V / feedDen ψ₀ x.C),
    (1 + d.ε₃ s) * (torque ψ₀ p x.C * x.Θ)]

/-- The curve `x` solves the dressed stage equations on `[a, b]` under the control `p`: it is
continuous on the closed interval and has the dressed field as derivative at every interior
point. -/
@[expose] def SolvesDressedRs (ψ₀ : ℝ) (d : Dressing) (p : ℝ → ℝ) (x : ℝ → St) (a b : ℝ) : Prop :=
  ContinuousOn x (Icc a b) ∧ ∀ s ∈ Ioo a b, HasDerivAt x (dressedRsField ψ₀ d s (p s) (x s)) s

/-- The blending length `1 / 5` of the over-tilt window. The target switches from the coast to the
hump over `[0, u0]` and the hump is cut off over the last `u0` of the window. -/
@[expose] def u0 : ℝ := 1 / 5

/-- The hump `bProfile σv D u = σv * u * (1 - u / D) ^ 2`, cut off smoothly by `1 - flatStep` over
the last `u0` before `u = D`. -/
@[expose] def flatHump (σv D u : ℝ) : ℝ := bProfile σv D u * (1 - flatStep ((u - D + u0) / u0))

/-- The over-tilt target at time `u = s - sv` in the window. It blends the over-tilt
`C * tan ψ₀ / ψ₀` that the coast would produce into `1 + flatHump` by the smooth step
`flatStep (u / u0)`. -/
@[expose] def flatBeta (ψ₀ σv D u C : ℝ) : ℝ :=
  (C * tan ψ₀ / ψ₀) * (1 - flatStep (u / u0)) + (1 + flatHump σv D u) * flatStep (u / u0)

/-- The control `arctan (ψ₀ * β / C) / ψ₀` that makes the over-tilt `C * tan (ψ₀ p) / ψ₀` equal to
the target `β = flatBeta` at each instant of the window. -/
@[expose]
def flatOverTiltControl (ψ₀ σv D u C : ℝ) : ℝ := arctan (ψ₀ * flatBeta ψ₀ σv D u C / C) / ψ₀

/-- The dressed window field (5.5). With `ρ = √(C ^ 2 + ψ₀ ^ 2 β ^ 2)` and `β = flatBeta` it reads
`C' = Φ + η`, `Φ' = (1 + ε₁) β / ρ`, `Θ' = (1 + ε₂) V / (ψ₀ ^ 2 + C ^ 2)` and
`V' = (1 + ε₃) C (1 - β) Θ / ρ`. For `C > 0` it is the stage field under the over-tilt control
(`flat_bridge`). -/
@[expose] def flatOverTiltField (ψ₀ σv D sv : ℝ) (d : Dressing) (s : ℝ) (x : St) : St :=
  let β := flatBeta ψ₀ σv D (s - sv) x.C
  let den := otDen ψ₀ (β - 1) x.C
  ![x.Φ + d.η s x.C, (1 + d.ε₁ s) * (β / den), (1 + d.ε₂ s) * (x.V / feedDen ψ₀ x.C),
    (1 + d.ε₃ s) * ((x.C * (1 - β) / den) * x.Θ)]

/-- A trajectory of the window field with hump length `D`: it starts at `xv` at the crossing time
`sv`, is continuous on `[sv, sv + D]` and solves `flatOverTiltField` inside. -/
@[expose]
def IsFlatOverTiltTrajectory (ψ₀ σv D sv : ℝ) (d : Dressing) (xv : St) (y : ℝ → St) : Prop :=
  y sv = xv ∧ ContinuousOn y (Icc sv (sv + D)) ∧
    ∀ s ∈ Ioo sv (sv + D), HasDerivAt y (flatOverTiltField ψ₀ σv D sv d s (y s)) s

/-- The coefficient `γ = C * (β - 1) / ρ` of the Prüfer system in the window, the negative of the
window torque `C (1 - β) / ρ`. -/
@[expose] def flatPruferGamma (ψ₀ β C : ℝ) : ℝ := C * (β - 1) / otDen ψ₀ (β - 1) C

/-- The Prüfer angle `ϑ` of a window trajectory `y`. It starts at `arctan (V / Θ)` at `sv`, is
continuous on the window and solves the dressed Prüfer equation
`ϑ' = -((1 + ε₃) γ cos² ϑ + (1 + ε₂) α sin² ϑ)` inside it, with `α = 1 / (ψ₀ ^ 2 + C ^ 2)`. -/
@[expose] def IsFlatPruferAngle (ψ₀ σv D sv : ℝ) (d : Dressing) (y : ℝ → St) (ϑ : ℝ → ℝ) : Prop :=
  ϑ sv = arctan ((y sv).V / (y sv).Θ) ∧ ContinuousOn ϑ (Icc sv (sv + D)) ∧
    ∀ s ∈ Ioo sv (sv + D),
      HasDerivAt ϑ
        (-((1 + d.ε₃ s) * flatPruferGamma ψ₀ (flatBeta ψ₀ σv D (s - sv) (y s).C)
          (y s).C * cos (ϑ s) ^ 2
            + (1 + d.ε₂ s) * pruferAlpha ψ₀ (y s).C * sin (ϑ s) ^ 2)) s

/-- `g` is a shooting value at hump length `D`: for some window trajectory from `xv` and some Prüfer
angle of it, `g` is the angle at the end `sv + D`. -/
@[expose] def FlatShootingValue (ψ₀ σv sv : ℝ) (d : Dressing) (xv : St) (D g : ℝ) : Prop :=
  ∃ y ϑ, IsFlatOverTiltTrajectory ψ₀ σv D sv d xv y ∧ IsFlatPruferAngle ψ₀ σv D sv d y ϑ ∧
    g = ϑ (sv + D)

/-- `r` is a landing slope at hump length `D`: the ratio `V / Θ` at the end `sv + D` of some window
trajectory from `xv`. -/
@[expose] def FlatLandingSlope (ψ₀ σv sv : ℝ) (d : Dressing) (xv : St) (D r : ℝ) : Prop :=
  ∃ y, IsFlatOverTiltTrajectory ψ₀ σv D sv d xv y ∧ r = (y (sv + D)).V / (y (sv + D)).Θ

/-- `Dstar` is the landing root, the first positive zero of the shooting angle. It is positive, `0`
is a shooting value at `Dstar`, and every shooting value at a hump length in `(0, Dstar)` is
positive. -/
@[expose] def IsFlatFirstRoot (ψ₀ σv sv : ℝ) (d : Dressing) (xv : St) (Dstar : ℝ) : Prop :=
  0 < Dstar ∧ FlatShootingValue ψ₀ σv sv d xv Dstar 0 ∧
    ∀ D, 0 < D → D < Dstar → ∀ g, FlatShootingValue ψ₀ σv sv d xv D g → 0 < g

/-- A pre-crossing run of the dressed stage from the box point `(ψ₀, c₀, Θ₀, w)` under the control
`p`. It is a solution on `[0, sv]` started at `rsInit ψ₀ c₀ Θ₀ (w * Θ₀)`, with over-tilt below `1`
before `sv` and equal to `1` at the crossing time `sv`. -/
structure DressedPreCrossingRun (ψ₀ c₀ Θ₀ w : ℝ) (p : ℝ → ℝ) (d : Dressing) where
  /-- The state of the run as a function of slow time. -/
  x : ℝ → St
  /-- The crossing time. -/
  sv : ℝ
  /-- The starting temperature amplitude is positive. -/
  Θ₀_pos : 0 < Θ₀
  /-- The crossing time is positive. -/
  sv_pos : 0 < sv
  /-- The run solves the dressed stage equations on `[0, sv]` under the control `p`. -/
  solves : SolvesDressedRs ψ₀ d p x 0 sv
  /-- The run starts at `rsInit ψ₀ c₀ Θ₀ (w * Θ₀)`, the state (5.2). -/
  init : x 0 = rsInit ψ₀ c₀ Θ₀ (w * Θ₀)
  /-- The over-tilt stays below `1` on `[0, sv)`. -/
  before : ∀ s ∈ Ico 0 sv, overTilt ψ₀ (p s) (x s).C < 1
  /-- The over-tilt equals `1` at the crossing time. -/
  crossing : overTilt ψ₀ (p sv) (x sv).C = 1

/-- The dressed coast rate `(Φ + η) * tan ψ₀ / ψ₀` at the crossing state, the rate (5.4) with the
dressed `C'`. It sets the initial slope of the hump. -/
@[expose] def dressedCoastSigma (ψ₀ : ℝ) (d : Dressing) (sv : ℝ) (xv : St) : ℝ :=
  (xv.Φ + d.η sv xv.C) * tan ψ₀ / ψ₀

/-- A hold trajectory from the state `xS` at time `S`: continuous on `[S, ∞)`, equal to `xS` at `S`,
and a solution of the dressed stage field under the hold control `arctan (ψ₀ / C) / ψ₀` for all
later times. -/
@[expose] def IsHoldTrajectory (ψ₀ : ℝ) (d : Dressing) (S : ℝ) (xS : St) (h : ℝ → St) : Prop :=
  h S = xS ∧ ContinuousOn h (Ici S) ∧
    ∀ s ∈ Ioi S, HasDerivAt h (dressedRsField ψ₀ d s (holdControl ψ₀ (h s).C) (h s)) s

/-- The control of a whole stage: the smooth step `flatControl` up to the crossing `sv`, the
over-tilt control on the window `(sv, sv + D]` and the hold control afterwards, each evaluated at
the current turn `Cfun s`. -/
@[expose] def flatRealizedControl (ψ₀ σv D sv : ℝ) (Cfun : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s ≤ sv then flatControl s
  else if s ≤ sv + D then flatOverTiltControl ψ₀ σv D (s - sv) (Cfun s)
  else holdControl ψ₀ (Cfun s)

/-- A full stage from a box point under the dressing `d`. It bundles a pre-crossing run under the
smooth step, a hump length `D > 0`, a window trajectory from the crossing state with the dressed
coast rate, and a hold trajectory from the end of the window. -/
structure FlatManoeuvre (ψ₀ c₀ Θ₀ w : ℝ) (d : Dressing) where
  /-- The pre-crossing run under the smooth step control. -/
  R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d
  /-- The hump length of the over-tilt window. -/
  D : ℝ
  /-- The hump length is positive. -/
  D_pos : 0 < D
  /-- The trajectory in the over-tilt window. -/
  y : ℝ → St
  /-- `y` is a window trajectory of length `D` from the crossing state, with the dressed coast rate
  as hump slope. -/
  overTilt : IsFlatOverTiltTrajectory ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D
    R.sv d (R.x R.sv) y
  /-- The trajectory in the hold. -/
  h : ℝ → St
  /-- `h` is a hold trajectory from the state `y (sv + D)` at the end of the window. -/
  holdTraj : IsHoldTrajectory ψ₀ d (R.sv + D) (y (R.sv + D)) h

namespace FlatManoeuvre
variable {ψ₀ c₀ Θ₀ w : ℝ} {d : Dressing}

/-- The crossing time of the manoeuvre. -/
@[expose] def sv (M : FlatManoeuvre ψ₀ c₀ Θ₀ w d) : ℝ := M.R.sv

/-- The dressed coast rate of the manoeuvre at its crossing state. -/
@[expose]
def σv (M : FlatManoeuvre ψ₀ c₀ Θ₀ w d) : ℝ := dressedCoastSigma ψ₀ d M.R.sv (M.R.x M.R.sv)

/-- The end `sv + D` of the over-tilt window, the landing time when `D` is the landing root. -/
@[expose] def SD (M : FlatManoeuvre ψ₀ c₀ Θ₀ w d) : ℝ := M.R.sv + M.D

/-- The state of the whole stage, glued from the pre-crossing run up to `sv`, the window trajectory
up to `sv + D` and the hold trajectory afterwards. -/
@[expose] def traj (M : FlatManoeuvre ψ₀ c₀ Θ₀ w d) (s : ℝ) : St :=
  if s ≤ M.R.sv then M.R.x s else if s ≤ M.R.sv + M.D then M.y s else M.h s

/-- The realized control of the manoeuvre, `flatRealizedControl` evaluated along its own turn
`C`. -/
@[expose] def control (M : FlatManoeuvre ψ₀ c₀ Θ₀ w d) (s : ℝ) : ℝ :=
  flatRealizedControl ψ₀ M.σv M.D M.R.sv (fun τ ↦ (M.traj τ).C) s

end FlatManoeuvre

/-- The sensitivity `J` that window W11 bounds. It is the value at `sv + D` of a function `δ` with
`δ 0 = 0` that solves a linear equation driven by the curve `x` on `(0, sv)` and by `y` on
`(sv, sv + D)`. Before the crossing it reads
`δ' = -(2 r / m) δ + C sin (ψ₀ p) / ψ₀ - r ^ 2 (C ^ 2 - ψ₀ ^ 2) / m ^ 2` with `p` the smooth step
and `m = ψ₀ ^ 2 + C ^ 2`, and in the window the middle term is `C β / ρ`. -/
def IsFlatT3Sensitivity (ψ₀ σv D sv : ℝ) (x y : ℝ → St) (J : ℝ) : Prop :=
  ∃ δ : ℝ → ℝ, δ 0 = 0 ∧ ContinuousOn δ (Icc 0 (sv + D)) ∧
    (∀ s ∈ Ioo 0 sv,
      let C := (x s).C; let r := (x s).V / (x s).Θ; let m := feedDen ψ₀ C
      HasDerivAt δ (-(2 * r / m) * δ s + C * sin (ψ₀ * flatControl s) / ψ₀
        - r ^ 2 * (C ^ 2 - ψ₀ ^ 2) / m ^ 2) s) ∧
    (∀ s ∈ Ioo sv (sv + D),
      let C := (y s).C; let r := (y s).V / (y s).Θ; let m := feedDen ψ₀ C
      let β := flatBeta ψ₀ σv D (s - sv) C
      HasDerivAt δ (-(2 * r / m) * δ s + C * β / otDen ψ₀ (β - 1) C
        - r ^ 2 * (C ^ 2 - ψ₀ ^ 2) / m ^ 2) s) ∧
    J = δ (sv + D)

/-- Under the trivial dressing the dressed stage field is the reduced field `rsField`. -/
theorem dressedRsField_trivial (ψ₀ s p : ℝ) (x : St) :
    dressedRsField ψ₀ Dressing.trivial s p x = rsField ψ₀ p x := by
  ext i
  fin_cases i <;> simp [dressedRsField, rsField, Dressing.η, Dressing.trivial]

/-- Under the trivial dressing the dressed coast rate is `coastSigma`. -/
theorem dressedCoastSigma_trivial (ψ₀ sv : ℝ) (xv : St) :
    dressedCoastSigma ψ₀ Dressing.trivial sv xv = coastSigma ψ₀ xv := by
  simp [dressedCoastSigma, coastSigma, Dressing.η, Dressing.trivial]

/-- For `C > 0` and any `β`, the angle `arctan (ψ₀ β / C)` has sine `ψ₀ β / ρ` and cosine `C / ρ`
with `ρ = √(C ^ 2 + ψ₀ ^ 2 β ^ 2) > 0`. -/
private theorem flat_bridge_aux {ψ₀ C : ℝ} (hC : 0 < C) (β : ℝ) :
    sin (arctan (ψ₀ * β / C)) = ψ₀ * β / otDen ψ₀ (β - 1) C ∧
      cos (arctan (ψ₀ * β / C)) = C / otDen ψ₀ (β - 1) C ∧ 0 < otDen ψ₀ (β - 1) C := by
  have hrad : 0 ≤ C ^ 2 + ψ₀ ^ 2 * (1 + (β - 1)) ^ 2 := by positivity
  have hden_pos : 0 < otDen ψ₀ (β - 1) C := by
    unfold otDen
    apply Real.sqrt_pos.mpr
    positivity
  have hsq : Real.sqrt (1 + (ψ₀ * β / C) ^ 2) = otDen ψ₀ (β - 1) C / C := by
    have h1 : 1 + (ψ₀ * β / C) ^ 2 = (otDen ψ₀ (β - 1) C / C) ^ 2 := by
      unfold otDen
      rw [div_pow, div_pow, Real.sq_sqrt hrad]
      field_simp
      ring
    rw [h1, Real.sqrt_sq (div_pos hden_pos hC).le]
  rw [sin_arctan, cos_arctan, hsq]
  have hden_ne : otDen ψ₀ (β - 1) C ≠ 0 := hden_pos.ne'
  refine ⟨?_, ?_, hden_pos⟩
  · field_simp
  · field_simp

/-- For `C > 0` the dressed stage field under the over-tilt control is exactly the window field
`flatOverTiltField`. This removes the arctangent from the window equations. -/
theorem flat_bridge (ψ₀ σv D sv s : ℝ) (d : Dressing) (x : St) (hψ : 0 < ψ₀) (hC : 0 < x.C) :
    dressedRsField ψ₀ d s (flatOverTiltControl ψ₀ σv D (s - sv) x.C) x
      = flatOverTiltField ψ₀ σv D sv d s x := by
  obtain ⟨hs, hc, hden⟩ := flat_bridge_aux (ψ₀ := ψ₀) hC (flatBeta ψ₀ σv D (s - sv) x.C)
  have e : ψ₀ * flatOverTiltControl ψ₀ σv D (s - sv) x.C =
      arctan (ψ₀ * flatBeta ψ₀ σv D (s - sv) x.C / x.C) := by cas
  have hψne := hψ.ne'
  have hdne := hden.ne'
  unfold dressedRsField flatOverTiltField torque
  simp only
  rw [e, hs, hc]
  funext i
  fin_cases i
  · rfl
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    congr 1
    field_simp
  · rfl
  · simp only
    congr 1
    field_simp

/-- A continuity argument for the clock. Let `C' = Φ` on `(a, b)`, with `Φ'` nonnegative wherever
`C > 0`, `C a > 0` and `Φ a ≥ 0`. Then `C` and `Φ` stay at or above their values at `a` on all of
`[a, b]`. -/
theorem flatRealizedControl_smooth_engine_aux {C Φ Φ' : ℝ → ℝ} {a b : ℝ}
    (hCc : ContinuousOn C (Icc a b)) (hΦc : ContinuousOn Φ (Icc a b))
    (hCd : ∀ t ∈ Ioo a b, HasDerivAt C (Φ t) t) (hΦd : ∀ t ∈ Ioo a b, HasDerivAt Φ (Φ' t) t)
    (hsign : ∀ t ∈ Ioo a b, 0 < C t → 0 ≤ Φ' t) (hCa : 0 < C a) (hΦa : 0 ≤ Φ a) :
    ∀ s ∈ Icc a b, C a ≤ C s ∧ Φ a ≤ Φ s := by
  set S : Set ℝ := {t | C a ≤ C t ∧ Φ a ≤ Φ t} with hS_def
  have hclosed : IsClosed (S ∩ Icc a b) := by
    have h1 := hCc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := C a))
    have h2 := hΦc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := Φ a))
    have : S ∩ Icc a b = (Icc a b ∩ C ⁻¹' Ici (C a)) ∩ (Icc a b ∩ Φ ⁻¹' Ici (Φ a)) := by grind
    rw [this]; exact h1.inter h2
  have ha : a ∈ S := ⟨le_rfl, le_rfl⟩
  have key : Icc a b ⊆ S := by
    refine hclosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset ha ?_
    intro t ht hhist
    obtain ⟨hCt, hΦt⟩ := hhist (right_mem_Icc.mpr ht.1)
    have htI : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
    obtain ⟨δ, hδ, hδC⟩ := Metric.continuousWithinAt_iff.mp (hCc t htI) (C a / 2) (by linarith)
    set δ' := min (δ / 2) ((b - t) / 2)
    have hδ'pos : 0 < δ' := lt_min (by linarith) (by linarith [ht.2])
    have hδ'1 : δ' ≤ δ / 2 := min_le_left _ _
    have hδ'2 : δ' ≤ (b - t) / 2 := min_le_right _ _
    have hsubI : Icc t (t + δ') ⊆ Icc a b := fun u hu ↦ ⟨ht.1.trans hu.1, by linarith [hu.2]⟩
    have hsubO : Ioo t (t + δ') ⊆ Ioo a b :=
      fun u hu ↦ ⟨lt_of_le_of_lt ht.1 hu.1, by linarith [hu.2]⟩
    have hCpos : ∀ u ∈ Icc t (t + δ'), 0 < C u := by
      intro u hu
      have hdist : dist (C u) (C t) < C a / 2 := by
        refine hδC (hsubI hu) ?_
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2]
      rw [Real.dist_eq] at hdist
      have := (abs_lt.mp hdist).1
      linarith
    have hΦmono : MonotoneOn Φ (Icc t (t + δ')) :=
      monotoneOn_of_hasDerivAt_nonneg (hΦc.mono hsubI) (fun u hu ↦ hΦd u (hsubO hu))
        (fun u hu ↦ hsign u (hsubO hu) (hCpos u ⟨hu.1.le, hu.2.le⟩))
    have hΦge : ∀ u ∈ Icc t (t + δ'), Φ a ≤ Φ u := fun u hu ↦
      hΦt.trans (hΦmono (left_mem_Icc.mpr (by linarith)) hu hu.1)
    have hCmono : MonotoneOn C (Icc t (t + δ')) :=
      monotoneOn_of_hasDerivAt_nonneg (hCc.mono hsubI) (fun u hu ↦ hCd u (hsubO hu))
        (fun u hu ↦ hΦa.trans (hΦge u ⟨hu.1.le, hu.2.le⟩))
    have hCge : ∀ u ∈ Icc t (t + δ'), C a ≤ C u := fun u hu ↦
      hCt.trans (hCmono (left_mem_Icc.mpr (by linarith)) hu hu.1)
    rw [mem_nhdsGT_iff_exists_Ioc_subset]
    exact ⟨t + δ', by simp only [mem_Ioi]; linarith,
      fun u hu ↦ ⟨hCge u ⟨hu.1.le, hu.2⟩, hΦge u ⟨hu.1.le, hu.2⟩⟩⟩
  exact fun s hs ↦ key hs

/-- The smooth step takes values in `[0, 1]`. -/
theorem flatRealizedControl_smooth_step_aux (x : ℝ) : 0 ≤ flatStep x ∧ flatStep x ≤ 1 := by
  have hmono := flatStep_monotone.1
  refine ⟨?_, ?_⟩
  · have := hmono (min_le_left x 0); rwa [flatStep_of_nonpos (min x 0) (min_le_right x 0)] at this
  · have := hmono (le_max_left x 1)
    rwa [flatStep_of_one_le (max x 1) (le_max_right x 1)] at this

/-- For `0 < ψ₀ ≤ 1 / 2`, `σv ≥ 0`, `u ≥ 0` and `C ≥ 0` the over-tilt target `flatBeta` is
nonnegative. -/
theorem flatRealizedControl_smooth_beta_aux {ψ₀ σv D u C : ℝ} (hψ : 0 < ψ₀) (hψ' : ψ₀ ≤ 1 / 2)
    (hσ : 0 ≤ σv) (hu : 0 ≤ u) (hC : 0 ≤ C) : 0 ≤ flatBeta ψ₀ σv D u C := by
  unfold flatBeta flatHump bProfile
  have hpi : ψ₀ ≤ π / 2 := by linarith [Real.pi_gt_three]
  have htan : 0 ≤ tan ψ₀ := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hψ.le hpi
  obtain ⟨h0, h1⟩ := flatRealizedControl_smooth_step_aux (u / u0)
  obtain ⟨_, h1'⟩ := flatRealizedControl_smooth_step_aux ((u - D + u0) / u0)
  have hb : 0 ≤ σv * u * (1 - u / D) ^ 2 := mul_nonneg (mul_nonneg hσ hu) (sq_nonneg _)
  have hhump : 0 ≤ σv * u * (1 - u / D) ^ 2 * (1 - flatStep ((u - D + u0) / u0)) :=
    mul_nonneg hb (by linarith)
  have hcoast : 0 ≤ C * tan ψ₀ / ψ₀ := div_nonneg (mul_nonneg hC htan) hψ.le
  have := mul_nonneg hcoast (by linarith : (0 : ℝ) ≤ 1 - flatStep (u / u0))
  nlinarith

/-- The over-tilt target `flatBeta ψ₀ σv D (s - sv) C` is a `C^∞` function of the slow time `s` and
the state. -/
private theorem flatRealizedControl_smooth_flatBeta_aux (ψ₀ σv D sv : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × St ↦ flatBeta ψ₀ σv D (p.1 - sv) (p.2 0)) := by
  have hC : ContDiff ℝ ∞ (fun p : ℝ × St ↦ p.2 0) :=
    (contDiff_apply ℝ (fun _ ↦ ℝ) (0 : Fin 4)).comp contDiff_snd
  have hu : ContDiff ℝ ∞ (fun p : ℝ × St ↦ p.1 - sv) := contDiff_fst.sub contDiff_const
  have hH1 : ContDiff ℝ ∞ (fun p : ℝ × St ↦ flatStep ((p.1 - sv) / u0)) :=
    flatStep_contDiff.comp (hu.div_const u0)
  have hH2 : ContDiff ℝ ∞ (fun p : ℝ × St ↦ flatStep (((p.1 - sv) - D + u0) / u0)) :=
    flatStep_contDiff.comp (((hu.sub contDiff_const).add contDiff_const).div_const u0)
  have hb : ContDiff ℝ ∞ (fun p : ℝ × St ↦ σv * (p.1 - sv) * (1 - (p.1 - sv) / D) ^ 2) :=
    (contDiff_const.mul hu).mul ((contDiff_const.sub (hu.div_const D)).pow 2)
  unfold flatBeta flatHump bProfile
  exact (((hC.mul contDiff_const).div_const ψ₀).mul (contDiff_const.sub hH1)).add
    ((contDiff_const.add (hb.mul (contDiff_const.sub hH2))).mul hH1)

/-- The undressed window field is jointly `C^∞` in time and state on the half space `C > 0`. -/
theorem flatRealizedControl_smooth_field_aux (ψ₀ σv D sv : ℝ) (hψ : 0 < ψ₀) :
    ContDiffOn ℝ ∞ (fun p : ℝ × St ↦ flatOverTiltField ψ₀ σv D sv Dressing.trivial p.1 p.2)
      {p : ℝ × St | 0 < p.2 0} := by
  set U : Set (ℝ × St) := {p : ℝ × St | 0 < p.2 0}
  have hβ := flatRealizedControl_smooth_flatBeta_aux ψ₀ σv D sv
  have hcoord : ∀ i : Fin 4, ContDiff ℝ ∞ (fun p : ℝ × St ↦ p.2 i) :=
    fun i ↦ (contDiff_apply ℝ (fun _ ↦ ℝ) i).comp contDiff_snd
  have hC := hcoord 0
  have harg : ContDiff ℝ ∞ (fun p : ℝ × St ↦ (p.2 0) ^ 2 + ψ₀ ^ 2 *
      (1 + (flatBeta ψ₀ σv D (p.1 - sv) (p.2 0) - 1)) ^ 2) :=
    (hC.pow 2).add (contDiff_const.mul ((contDiff_const.add (hβ.sub contDiff_const)).pow 2))
  have hargpos : ∀ p ∈ U, (p.2 0) ^ 2 +
      ψ₀ ^ 2 * (1 + (flatBeta ψ₀ σv D (p.1 - sv) (p.2 0) - 1)) ^ 2 ≠ 0 := by
    intro p hp
    have hp' : 0 < p.2 0 := hp
    positivity
  have hden : ContDiffOn ℝ ∞ (fun p : ℝ × St ↦
      otDen ψ₀ (flatBeta ψ₀ σv D (p.1 - sv) (p.2 0) - 1) (p.2 0)) U := by
    unfold otDen
    exact harg.contDiffOn.sqrt hargpos
  have hdenpos : ∀ p ∈ U, otDen ψ₀ (flatBeta ψ₀ σv D (p.1 - sv) (p.2 0) - 1) (p.2 0) ≠ 0 := by
    intro p hp
    unfold otDen
    exact (Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) (hargpos p hp).symm)).ne'
  have hfeed : ∀ p ∈ U, feedDen ψ₀ (p.2 0) ≠ 0 := by
    intro p hp
    have hp' : 0 < p.2 0 := hp
    unfold feedDen; positivity
  rw [contDiffOn_pi]
  intro i
  fin_cases i
  · have : (fun p : ℝ × St ↦ flatOverTiltField ψ₀ σv D sv Dressing.trivial p.1 p.2 0) =
        fun p ↦ p.2 1 := by
      funext p; simp [flatOverTiltField, Dressing.η, Dressing.trivial, St.Φ, St.C]
    simp only [Fin.zero_eta]
    rw [this]; exact (hcoord 1).contDiffOn
  · have : (fun p : ℝ × St ↦ flatOverTiltField ψ₀ σv D sv Dressing.trivial p.1 p.2 1) =
        fun p ↦ flatBeta ψ₀ σv D (p.1 - sv) (p.2 0) /
          otDen ψ₀ (flatBeta ψ₀ σv D (p.1 - sv) (p.2 0) - 1) (p.2 0) := by
      funext p; simp [flatOverTiltField, Dressing.trivial, St.C]
    simp only [Fin.mk_one]
    rw [this]; exact hβ.contDiffOn.div hden hdenpos
  · have : (fun p : ℝ × St ↦ flatOverTiltField ψ₀ σv D sv Dressing.trivial p.1 p.2 2) =
        fun p ↦ p.2 3 / feedDen ψ₀ (p.2 0) := by cas
    simp only [Fin.reduceFinMk]
    rw [this]
    refine (hcoord 3).contDiffOn.div ?_ hfeed
    unfold feedDen; exact (contDiff_const.add (hC.pow 2)).contDiffOn
  · have : (fun p : ℝ × St ↦ flatOverTiltField ψ₀ σv D sv Dressing.trivial p.1 p.2 3) =
        fun p ↦ (p.2 0) * (1 - flatBeta ψ₀ σv D (p.1 - sv) (p.2 0)) /
          otDen ψ₀ (flatBeta ψ₀ σv D (p.1 - sv) (p.2 0) - 1) (p.2 0) * p.2 2 := by
      funext p; simp [flatOverTiltField, Dressing.trivial, St.C, St.Θ]
    simp only [Fin.reduceFinMk]
    rw [this]
    exact ((hC.mul (contDiff_const.sub hβ)).contDiffOn.div hden hdenpos).mul (hcoord 2).contDiffOn

/-- Along a dressed window trajectory, `C` and `Φ` never drop below their values at the crossing.
The hypotheses are `|εᵢ| ≤ 0.0015`, `|Λ| ≤ 0.00032` and `|ηadd| ≤ 0.002`, a crossing state with
`0 < C ≤ 1` and `Φ ≥ 1`, and `0 < ψ₀ ≤ 1 / 2`, `σv ≥ 0`. -/
theorem flatOverTilt_C_Phi_monotone (ψ₀ σv D sv : ℝ) (hψ : 0 < ψ₀) (hψ' : ψ₀ ≤ 1 / 2) (hσ : 0 ≤ σv)
    (d : Dressing)
    (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002)
    (xv : St) (hC : 0 < xv.C) (hC' : xv.C ≤ 1) (hΦ : 1 ≤ xv.Φ) (y : ℝ → St)
    (hy : IsFlatOverTiltTrajectory ψ₀ σv D sv d xv y) :
    ∀ s ∈ Icc sv (sv + D), xv.C ≤ (y s).C ∧ xv.Φ ≤ (y s).Φ := by
  obtain ⟨hy0, hyc, hyd⟩ := hy
  have hCc : ContinuousOn (fun s ↦ (y s).C) (Icc sv (sv + D)) :=
    (continuous_apply 0).comp_continuousOn hyc
  have hΦc : ContinuousOn (fun s ↦ (y s).Φ) (Icc sv (sv + D)) :=
    (continuous_apply 1).comp_continuousOn hyc
  have hCd : ∀ t ∈ Ioo sv (sv + D),
      HasDerivAt (fun s ↦ (y s).C) ((y t).Φ + d.η t (y t).C) t :=
    fun t ht ↦ (hasDerivAt_pi.mp (hyd t ht)) 0
  have hΦd : ∀ t ∈ Ioo sv (sv + D), HasDerivAt (fun s ↦ (y s).Φ)
      ((1 + d.ε₁ t) * (flatBeta ψ₀ σv D (t - sv) (y t).C /
        otDen ψ₀ (flatBeta ψ₀ σv D (t - sv) (y t).C - 1) (y t).C)) t :=
    fun t ht ↦ (hasDerivAt_pi.mp (hyd t ht)) 1
  set S : Set ℝ := {t | xv.C ≤ (y t).C ∧ xv.Φ ≤ (y t).Φ} with hS_def
  have hclosed : IsClosed (S ∩ Icc sv (sv + D)) := by
    have h1 := hCc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := xv.C))
    have h2 := hΦc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := xv.Φ))
    have : S ∩ Icc sv (sv + D) = (Icc sv (sv + D) ∩ (fun s ↦ (y s).C) ⁻¹' Ici xv.C)
        ∩ (Icc sv (sv + D) ∩ (fun s ↦ (y s).Φ) ⁻¹' Ici xv.Φ) := by grind
    rw [this]; exact h1.inter h2
  have hsv : sv ∈ S := by simp only [hS_def, mem_ofPred_eq, hy0]; exact ⟨le_rfl, le_rfl⟩
  have key : Icc sv (sv + D) ⊆ S := by
    refine hclosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset hsv ?_
    intro t ht hhist
    have htS : t ∈ S := hhist (right_mem_Icc.mpr ht.1)
    have htI : t ∈ Icc sv (sv + D) := ⟨ht.1, ht.2.le⟩
    obtain ⟨hCt, hΦt⟩ := htS
    obtain ⟨δ, hδ, hδy⟩ := Metric.continuousWithinAt_iff.mp (hyc t htI) (1 / 2) (by norm_num)
    set δ' := min (δ / 2) ((sv + D - t) / 2)
    have hδ'pos : 0 < δ' := lt_min (by linarith) (by linarith [ht.2])
    have hδ'1 : δ' ≤ δ / 2 := min_le_left _ _
    have hδ'2 : δ' ≤ (sv + D - t) / 2 := min_le_right _ _
    have hsubI : Icc t (t + δ') ⊆ Icc sv (sv + D) :=
      fun u hu ↦ ⟨ht.1.trans hu.1, by linarith [hu.2]⟩
    have hsubO : Ioo t (t + δ') ⊆ Ioo sv (sv + D) :=
      fun u hu ↦ ⟨lt_of_le_of_lt ht.1 hu.1, by linarith [hu.2]⟩
    have hnear : ∀ u ∈ Icc t (t + δ'), |(y u).C - (y t).C| < 1 / 2 ∧
        |(y u).Φ - (y t).Φ| < 1 / 2 := by
      intro u hu
      have hdist : dist (y u) (y t) < 1 / 2 := by
        refine hδy (hsubI hu) ?_
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2]
      exact ⟨lt_of_le_of_lt (by rw [← Real.dist_eq]; exact dist_le_pi_dist (y u) (y t) 0) hdist,
        lt_of_le_of_lt (by rw [← Real.dist_eq]; exact dist_le_pi_dist (y u) (y t) 1) hdist⟩
    have hCge : ∀ u ∈ Icc t (t + δ'), xv.C ≤ (y u).C := by
      rcases le_or_gt ((y t).C) 2 with hsmall | hbig
      · have hmono : MonotoneOn (fun s ↦ (y s).C) (Icc t (t + δ')) := by
          refine monotoneOn_of_hasDerivAt_nonneg (hCc.mono hsubI) (fun u hu ↦ hCd u (hsubO hu)) ?_
          intro u hu
          obtain ⟨h1, h2⟩ := hnear u ⟨hu.1.le, hu.2.le⟩
          have hΦu : 1 / 2 ≤ (y u).Φ := by
            have := (abs_lt.mp h2).1; linarith
          have hCu : |(y u).C| ≤ 5 / 2 := by
            have := abs_lt.mp h1; rw [abs_le]; constructor <;> linarith
          have hΛu := hΛ u
          have hηu := hη u
          have hprod : |d.Λ u * (y u).C| ≤ 0.00032 * (5 / 2) := by cega
          have := neg_abs_le (d.Λ u * (y u).C)
          have := neg_abs_le (d.ηadd u)
          change 0 ≤ (y u).Φ + d.η u (y u).C
          unfold Dressing.η
          linarith
        intro u hu
        exact hCt.trans (hmono (left_mem_Icc.mpr (by linarith)) hu hu.1)
      · intro u hu
        have := (abs_lt.mp (hnear u hu).1).1
        linarith
    have hΦmono : MonotoneOn (fun s ↦ (y s).Φ) (Icc t (t + δ')) := by
      refine monotoneOn_of_hasDerivAt_nonneg (hΦc.mono hsubI) (fun u hu ↦ hΦd u (hsubO hu)) ?_
      intro u hu
      have hCu : 0 ≤ (y u).C := hC.le.trans (hCge u ⟨hu.1.le, hu.2.le⟩)
      have hβ := flatRealizedControl_smooth_beta_aux (D := D) hψ hψ' hσ
        (by linarith [(hsubO hu).1] : (0 : ℝ) ≤ u - sv) hCu
      have hε : 0 ≤ 1 + d.ε₁ u := by have := (abs_le.mp (heps u).1).1; linarith
      exact mul_nonneg hε (div_nonneg hβ (Real.sqrt_nonneg _))
    have hΦge : ∀ u ∈ Icc t (t + δ'), xv.Φ ≤ (y u).Φ := fun u hu ↦
      hΦt.trans (hΦmono (left_mem_Icc.mpr (by linarith)) hu hu.1)
    rw [mem_nhdsGT_iff_exists_Ioc_subset]
    exact ⟨t + δ', by simp only [mem_Ioi]; linarith,
      fun u hu ↦ ⟨hCge u ⟨hu.1.le, hu.2⟩, hΦge u ⟨hu.1.le, hu.2⟩⟩⟩
  intro s hs
  exact key hs

/-- A Lipschitz bound for the Biot-Savart feed `V / (ψ₀ ^ 2 + C ^ 2)`. For `|C₁|, |C₂|, |V₁| ≤ M`
the feeds at `(C₁, V₁)` and `(C₂, V₂)` differ by at most `1 / ψ₀ ^ 2 + 2 M ^ 2 / ψ₀ ^ 4` times the
larger of `|C₁ - C₂|` and `|V₁ - V₂|`. The feed at `(C₁, V₁)` is at most `|V₁| / ψ₀ ^ 2` in absolute
value. -/
theorem flatOverTiltField_lipschitz_comp2_aux {ψ₀ M C₁ C₂ V₁ V₂ : ℝ} (hψ : 0 < ψ₀) (hC₁ : |C₁| ≤ M)
    (hC₂ : |C₂| ≤ M) (hV₁ : |V₁| ≤ M) :
    |V₁ / feedDen ψ₀ C₁ - V₂ / feedDen ψ₀ C₂| ≤
      (1 / ψ₀ ^ 2 + 2 * M ^ 2 / ψ₀ ^ 4) * max |C₁ - C₂| |V₁ - V₂| ∧
      |V₁ / feedDen ψ₀ C₁| ≤ |V₁| / ψ₀ ^ 2 := by
  have hM : 0 ≤ M := (abs_nonneg _).trans hC₁
  have m1 : ψ₀ ^ 2 ≤ feedDen ψ₀ C₁ := by unfold feedDen; nlinarith
  have m2 : ψ₀ ^ 2 ≤ feedDen ψ₀ C₂ := by unfold feedDen; nlinarith
  have hψ2 : 0 < ψ₀ ^ 2 := by positivity
  have m1pos : 0 < feedDen ψ₀ C₁ := hψ2.trans_le m1
  have m2pos : 0 < feedDen ψ₀ C₂ := hψ2.trans_le m2
  set δ := max |C₁ - C₂| |V₁ - V₂|
  constructor
  · have e : V₁ / feedDen ψ₀ C₁ - V₂ / feedDen ψ₀ C₂ =
        V₁ * ((C₂ - C₁) * (C₂ + C₁)) / (feedDen ψ₀ C₁ * feedDen ψ₀ C₂) +
          (V₁ - V₂) / feedDen ψ₀ C₂ := by
      unfold feedDen at *; field_simp; ring
    rw [e]
    have t1 : |V₁ * ((C₂ - C₁) * (C₂ + C₁)) / (feedDen ψ₀ C₁ * feedDen ψ₀ C₂)| ≤
        2 * M ^ 2 / ψ₀ ^ 4 * δ := by
      rw [abs_div, abs_of_pos (mul_pos m1pos m2pos), abs_mul, abs_mul]
      have hCC : |C₂ + C₁| ≤ 2 * M := (abs_add_le _ _).trans (by linarith)
      have hdC : |C₂ - C₁| ≤ δ := by rw [abs_sub_comm]; exact le_max_left _ _
      calc |V₁| * (|C₂ - C₁| * |C₂ + C₁|) / (feedDen ψ₀ C₁ * feedDen ψ₀ C₂)
          ≤ M * (δ * (2 * M)) / (ψ₀ ^ 2 * ψ₀ ^ 2) := by gcongr
        _ = 2 * M ^ 2 / ψ₀ ^ 4 * δ := by ring
    have t2 : |(V₁ - V₂) / feedDen ψ₀ C₂| ≤ 1 / ψ₀ ^ 2 * δ := by
      rw [abs_div, abs_of_pos m2pos]
      calc |V₁ - V₂| / feedDen ψ₀ C₂ ≤ δ / ψ₀ ^ 2 := by gcongr; exact le_max_right _ _
        _ = 1 / ψ₀ ^ 2 * δ := by ring
    calc _ ≤ |V₁ * ((C₂ - C₁) * (C₂ + C₁)) / (feedDen ψ₀ C₁ * feedDen ψ₀ C₂)| +
          |(V₁ - V₂) / feedDen ψ₀ C₂| := abs_add_le _ _
      _ ≤ 2 * M ^ 2 / ψ₀ ^ 4 * δ + 1 / ψ₀ ^ 2 * δ := add_le_add t1 t2
      _ = (1 / ψ₀ ^ 2 + 2 * M ^ 2 / ψ₀ ^ 4) * δ := by ring
  · rw [abs_div, abs_of_pos m1pos]
    gcongr

/-- Along an undressed pre-crossing run with crossing time at least `1 / 2`, the turn at `s = 1 / 2`
is at most `ψ₀ c₀ + 1 / 16`. During the first half of the ramp `Φ ≤ s / 2`, which integrates to
`C ≤ C 0 + s ^ 2 / 4`. -/
theorem flat_E1c_C_half (ψ₀ c₀ Θ₀ w : ℝ) (hψ : 0 < ψ₀)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl Dressing.trivial) (hsv : (1 / 2 : ℝ) ≤ R.sv) :
    (R.x (1 / 2)).C ≤ ψ₀ * c₀ + 1 / 16 := by
  obtain ⟨hxc, hxd⟩ := R.solves
  have hsub : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 R.sv := Icc_subset_Icc le_rfl hsv
  have hsub' : Ioo (0 : ℝ) (1 / 2) ⊆ Ioo 0 R.sv := Ioo_subset_Ioo le_rfl hsv
  have hCc : ContinuousOn (fun s ↦ (R.x s).C) (Icc 0 (1 / 2)) :=
    ((continuous_apply 0).comp_continuousOn hxc).mono hsub
  have hΦc : ContinuousOn (fun s ↦ (R.x s).Φ) (Icc 0 (1 / 2)) :=
    ((continuous_apply 1).comp_continuousOn hxc).mono hsub
  have hCd : ∀ s ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt (fun s ↦ (R.x s).C) ((R.x s).Φ) s := by
    intro s hs
    have h := (hasDerivAt_pi.mp (hxd s (hsub' hs))) 0
    refine h.congr_deriv ?_
    change (R.x s).Φ + Dressing.trivial.η s (R.x s).C = (R.x s).Φ
    simp [Dressing.η, Dressing.trivial]
  have hΦd : ∀ s ∈ Ioo (0 : ℝ) (1 / 2),
      HasDerivAt (fun s ↦ (R.x s).Φ) (sin (ψ₀ * flatStep s) / ψ₀) s := by
    intro s hs
    have h := (hasDerivAt_pi.mp (hxd s (hsub' hs))) 1
    refine h.congr_deriv ?_
    change (1 + Dressing.trivial.ε₁ s) * (sin (ψ₀ * flatControl s) / ψ₀) =
        sin (ψ₀ * flatStep s) / ψ₀
    simp [Dressing.trivial, flatControl]
  have hΦ0 : (R.x 0).Φ = 0 := by rw [R.init]; simp [rsInit, St.Φ]
  have hC0 : (R.x 0).C = ψ₀ * c₀ := by rw [R.init]; simp [rsInit, St.C]
  have hH : ∀ s ∈ Ioo (0 : ℝ) (1 / 2), sin (ψ₀ * flatStep s) / ψ₀ ≤ 1 / 2 := by
    intro s hs
    have hHs : flatStep s ≤ 1 / 2 := by
      have h1 := flatStep_monotone.1 hs.2.le
      have h2 := flatStep_symm (1 / 2)
      norm_num at h2; linarith
    have hH0 : 0 ≤ flatStep s := by
      have := flatStep_monotone.1 hs.1.le; rwa [flatStep_of_nonpos 0 le_rfl] at this
    have hsin : sin (ψ₀ * flatStep s) ≤ ψ₀ * flatStep s := Real.sin_le (by positivity)
    rw [div_le_iff₀ hψ]
    nlinarith
  have hg₁ : MonotoneOn (fun s ↦ s / 2 - (R.x s).Φ) (Icc 0 (1 / 2)) :=
    monotoneOn_of_hasDerivAt_nonneg ((continuousOn_id.div_const 2).sub hΦc)
      (fun s hs ↦ ((hasDerivAt_id s).div_const 2).sub (hΦd s hs))
      (fun s hs ↦ by linarith [hH s hs])
  have hΦle : ∀ s ∈ Icc (0 : ℝ) (1 / 2), (R.x s).Φ ≤ s / 2 := by
    intro s hs
    have h := hg₁ (left_mem_Icc.mpr (by norm_num)) hs hs.1
    simp only [zero_div, hΦ0, sub_zero] at h
    linarith
  have hg₂ : MonotoneOn (fun s ↦ s ^ 2 / 4 - (R.x s).C) (Icc 0 (1 / 2)) :=
    monotoneOn_of_hasDerivAt_nonneg (((continuousOn_id.pow 2).div_const 4).sub hCc)
      (fun s hs ↦ (((hasDerivAt_id s).pow 2).div_const 4).sub (hCd s hs))
      (fun s hs ↦ by grind)
  have h := hg₂ (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num)) (by norm_num)
  simp only [hC0] at h
  norm_num at h
  linarith

end ReducedSystem
end BoussinesqBlowup
