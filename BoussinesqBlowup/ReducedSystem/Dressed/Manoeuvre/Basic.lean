/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Reduced
import BoussinesqBlowup.ReducedSystem.Prufer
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

/-- `r` is a landing slope at hump length `D`: the ratio `V / Θ` at the end `sv + D` of some window
trajectory from `xv`. -/
@[expose] def FlatLandingSlope (ψ₀ σv sv : ℝ) (d : Dressing) (xv : St) (D r : ℝ) : Prop :=
  ∃ y, IsFlatOverTiltTrajectory ψ₀ σv D sv d xv y ∧ r = (y (sv + D)).V / (y (sv + D)).Θ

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

end FlatManoeuvre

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

end ReducedSystem
end BoussinesqBlowup
