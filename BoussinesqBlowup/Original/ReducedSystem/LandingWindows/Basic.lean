/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Elementary
import BoussinesqBlowup.Original.Kit.ODE

import BoussinesqBlowup.Original.Reduced
import BoussinesqBlowup.Original.Lit.FlatConstants
public import BoussinesqBlowup.Original.ReducedSystem.Dressed.OverTiltFlow
import CAS.CEGA
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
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
import Mathlib.Topology.Sheaves.Init
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The landing windows and the fold of a dressing

The window bounds on one stage that the rest of the construction reads, stated as propositions over
every box point (`IsBoxPoint`) and every run. `FlatWindowsUndressedODE` holds them for the
unperturbed stage at `c₀ = 0`, and `FlatWindowsUndressed` adds the enclosure of the normalizing
constant `flatZ` of the smooth step. `FlatWindowsDressedBig`, `FlatCostRealizedBig` and
`FlatWindowsDressedSmall` hold them for stages perturbed by a dressing in a big or a small box, with
the landing root bracketed by `rbZlo`, `rbZhi` and `rsZlo`, `rsZhi`; `LandingWindowsW` collects the
perturbed families. `LandingWindowsODE` collects all the windows of the stage equation, and
`flatWindowsUndressed_of_ODE`, `landingWindowsW_of_dressed` and `landingWindowsW_of_ODE` add the
certified enclosure `Lit.flatZ_mem` of the normalizing constant of the smooth step. `fold` absorbs
the term `Λ C` of a dressing into its additive part along a curve, keeping runs and trajectories
(`fold_trajectories`, `fold_mem_box`). `dressedRun_pos_unique` gives positivity of perturbed runs
and uniqueness of perturbed over-tilt trajectories while `C > 0`.

## The step: the reduced system

The first step of the construction. The motion of one stage at the origin is the stage equation
of `BoussinesqBlowup.Reduced` for the four numbers `(C, Φ, Θ, V)`, driven by a control `p`. This
step studies its solutions, the run up to the crossing and the hump after it, both for the stage
equation itself and for its perturbations by a dressing, and it states the window bounds on these
solutions that the rest of the construction reads.

### Main results of the step

* `BoussinesqBlowup.ReducedSystem.clock_nonneg_monotoneOn` and
  `BoussinesqBlowup.ReducedSystem.amplitudes_pos`: along a run to the crossing
  (`BoussinesqBlowup.ReducedSystem.IsRunToCrossing`), `Φ` and `C` are nonnegative and
  nondecreasing, and the amplitudes `Θ` and `V` are positive after the start.
* `BoussinesqBlowup.WindowEstimates.lemmaE1_c_bracket`: along such a run,
  `V / Θ ≤ max (V(0) / Θ(0)) (sqrt (ψ₀^2 + C^2))`.
* `BoussinesqBlowup.ReducedSystem.flat_parking_exists`: after an undressed crossing there is a
  first hump length at which the over-tilt trajectory parks, with `V = 0`, `Θ > 0`, `Θ`
  nondecreasing on the hump and `V > 0` before the end.
* `BoussinesqBlowup.LandingWindowsODE`: the window bounds on the real solutions of the stage
  equation, at every point of the box of stage parameters, undressed and dressed.
  `BoussinesqBlowup.flatWindowsUndressed_of_ODE` and `BoussinesqBlowup.landingWindowsW_of_ODE`
  add the certified enclosure of the normalizing constant `flatZ` of the smooth step and return
  the forms `BoussinesqBlowup.FlatWindowsUndressed` and `BoussinesqBlowup.LandingWindowsW` that
  the construction reads.
* `BoussinesqBlowup.dressedRun_pos_unique`: along dressed pre-crossing runs `Θ` and `V` are
  positive, and dressed over-tilt trajectories are unique while `C > 0`.
* `BoussinesqBlowup.stretch_bound`: along a run perturbed by a small dressing and along its hump,
  `|C| ≤ 5.44`.
* `BoussinesqBlowup.realized_overTilt_windows` and `BoussinesqBlowup.realized_firstRoot_exists`:
  for a dressing in the realized big box, the landing windows hold at every hump length of the
  bracket, and the landing root exists strictly inside the bracket.

### How the step works

The runs are compared with explicit solutions of a Riccati equation
(`BoussinesqBlowup.ReducedSystem.Canonical`), and the equation for `(Θ, V)` is a linear system
`x' = α y`, `y' = -γ x` (`BoussinesqBlowup.ReducedSystem.PruferSystem`) whose Prüfer angle controls
the signs of the amplitudes. A dressing (`BoussinesqBlowup.ReducedSystem.Dressing`) perturbs the
coefficients of the stage equation by small functions of time (`ε₁`, `ε₂`, `ε₃`, `Λ`, `ηadd`).
The flat manoeuvre is the dressed run with the smooth-step control `flatControl`; the
over-tilt flow depends continuously on the hump length, so the landing root comes from the
intermediate value theorem. The window bounds are propositions about solutions of differential
equations and mention no certificate. `BoussinesqBlowup.ReducedSystem.Dressing.fold` absorbs the
term `Λ C` of a dressing into its additive part, which carries the windows of the additive box
over to the realized box.

### Place in the proof

The step uses only background modules: `BoussinesqBlowup.Reduced`, `BoussinesqBlowup.Elementary`,
`BoussinesqBlowup.OverTiltProfile`, `BoussinesqBlowup.Main`, `BoussinesqBlowup.Kit`,
`BoussinesqBlowup.Frame` and `BoussinesqBlowup.Lit.FlatConstants`. The certificates
(`BoussinesqBlowup/Num/`) prove `LandingWindowsODE`. The tower data, the evolution, the stage step
and the solution read the runs, the dressings and the windows, and the base stage of the tower
uses `flat_parking_exists`.
-/

public section

noncomputable section
open Real Set Filter Topology

namespace BoussinesqBlowup
open ReducedSystem

/-- A box point: stage parameters in the box `InBox` and a positive starting amplitude `Θ₀`. -/
@[expose] def IsBoxPoint (ψ₀ c₀ Θ₀ w : ℝ) : Prop := InBox ψ₀ c₀ w ∧ 0 < Θ₀

/-- A manoeuvre lands when its hump length is the first root of the landing value. -/
@[expose] def ReducedSystem.FlatManoeuvre.IsLanding {ψ₀ c₀ Θ₀ w : ℝ} {d : Dressing}
    (M : FlatManoeuvre ψ₀ c₀ Θ₀ w d) :
    Prop :=
  IsFlatFirstRoot ψ₀ M.σv M.R.sv d (M.R.x M.R.sv) M.D

/-- The windows of the unperturbed stage at `c₀ = 0`, for every box point and every run: the
crossing clause, the bound W6 before the crossing, and the windows W7, W4, W1, the narrow hull of
W3, and W2 at landing. -/
structure FlatWindowsUndressedODE : Prop where
  /-- The crossing time lies in `[1.90026, 1.90748]`, the coast slope `σ` in `[1.40024, 1.40752]`
  and the ratio `V / Θ` in `[0.29240, 0.29652]` at the crossing. -/
  crossing : ∀ ψ₀ Θ₀ w, IsBoxPoint ψ₀ 0 Θ₀ w →
    ∀ R : DressedPreCrossingRun ψ₀ 0 Θ₀ w flatControl Dressing.trivial,
      R.sv ∈ Icc (1.90026 : ℝ) 1.90748 ∧ coastSigma ψ₀ (R.x R.sv) ∈ Icc (1.40024 : ℝ) 1.40752 ∧
      (R.x R.sv).V / (R.x R.sv).Θ ∈ Icc (0.29240 : ℝ) 0.29652
  /-- W6: `V / Θ ≤ 0.32` before the crossing. -/
  W6 : ∀ ψ₀ Θ₀ w, IsBoxPoint ψ₀ 0 Θ₀ w →
    ∀ R : DressedPreCrossingRun ψ₀ 0 Θ₀ w flatControl Dressing.trivial,
      ∀ s ∈ Icc 0 R.sv, (R.x s).V / (R.x s).Θ ≤ 0.32
  /-- W7: the landing root lies in `[1.47, 1.60]`. -/
  W7 : ∀ ψ₀ Θ₀ w, IsBoxPoint ψ₀ 0 Θ₀ w →
    ∀ M : FlatManoeuvre ψ₀ 0 Θ₀ w Dressing.trivial, M.IsLanding → M.D ∈ Icc (1.47 : ℝ) 1.60
  /-- W4: the stage ends by slow time `3.8`. -/
  W4 : ∀ ψ₀ Θ₀ w, IsBoxPoint ψ₀ 0 Θ₀ w →
    ∀ M : FlatManoeuvre ψ₀ 0 Θ₀ w Dressing.trivial, M.IsLanding → M.R.sv + M.D ≤ 3.8
  /-- W1: `Φ` at landing lies in `[2.12, 2.42]`. -/
  W1 : ∀ ψ₀ Θ₀ w, IsBoxPoint ψ₀ 0 Θ₀ w →
    ∀ M : FlatManoeuvre ψ₀ 0 Θ₀ w Dressing.trivial, M.IsLanding →
      (M.y (M.R.sv + M.D)).Φ ∈ Icc (2.12 : ℝ) 2.42
  /-- The narrow hull of W3: `C` at landing lies in `[3.94, 4.06]`. -/
  W3_hull : ∀ ψ₀ Θ₀ w, IsBoxPoint ψ₀ 0 Θ₀ w →
    ∀ M : FlatManoeuvre ψ₀ 0 Θ₀ w Dressing.trivial, M.IsLanding →
      (M.y (M.R.sv + M.D)).C ∈ Icc (3.94 : ℝ) 4.06
  /-- W2: the hold control `arctan(ψ₀ / C) / ψ₀` at landing lies in `[0.175, 0.311]`. -/
  W2 : ∀ ψ₀ Θ₀ w, IsBoxPoint ψ₀ 0 Θ₀ w →
    ∀ M : FlatManoeuvre ψ₀ 0 Θ₀ w Dressing.trivial, M.IsLanding →
      arctan (ψ₀ / (M.y (M.R.sv + M.D)).C) / ψ₀ ∈ Icc (0.175 : ℝ) 0.311

/-- The windows `FlatWindowsUndressedODE` of the unperturbed stage, together with the enclosure of
the normalizing constant `flatZ` of the smooth step. -/
structure FlatWindowsUndressed : Prop extends FlatWindowsUndressedODE where
  /-- The normalizing constant of the smooth step lies in `[0.0070298584058, 0.0070298584238]`. -/
  Z_mem : flatZ ∈ Icc (0.0070298584058 : ℝ) 0.0070298584238

/-- The lower end of the bracket of the landing root in the realized big box, by the cell of
`C0`. -/
@[expose] def rbZlo (C0 : ℝ) : ℝ :=
  if C0 ≤ 5 / 800 then (6468109919 : ℝ) / 2 ^ 32 else (6485289788 : ℝ) / 2 ^ 32

/-- The upper end of the bracket of the landing root in the realized big box, by the cell of
`C0`. -/
@[expose] def rbZhi (C0 : ℝ) : ℝ :=
  if C0 ≤ 5 / 800 then (6674268347 : ℝ) / 2 ^ 32 else (6691448216 : ℝ) / 2 ^ 32

/-- The largest hump length considered in the realized big box. -/
@[expose] def rbD2 : ℝ := (6691448220 : ℝ) / 2 ^ 32

/-- The windows of stages perturbed by a `C^1` dressing in the additive box with bounds `0.0015`
and `0.002`, for hump lengths in the bracket `[rbZlo, rbZhi]`. -/
structure FlatWindowsDressedBig : Prop where
  /-- W6: `V / Θ ≤ 0.32` before the crossing. -/
  W6 : ∀ ψ₀ c₀ Θ₀ w, IsBoxPoint ψ₀ c₀ Θ₀ w → ∀ d : Dressing, d.IsC1 → d.InAdditiveBox 0.0015 0.002 →
    ∀ R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d, ∀ s ∈ Icc 0 R.sv,
      (R.x s).V / (R.x s).Θ ≤ 0.32

  /-- The landing value is positive below the bracket and negative at its upper end. -/
  signs : ∀ ψ₀ c₀ Θ₀ w, IsBoxPoint ψ₀ c₀ Θ₀ w → ∀ d : Dressing, d.IsC1 →
    d.InAdditiveBox 0.0015 0.002 →
    ∀ R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d,
      (∀ D ∈ Ioc 0 (rbZlo (ψ₀ * c₀)), ∀ r,
        FlatLandingSlope ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) R.sv d (R.x R.sv)
          D r → 0 < r) ∧
      (∀ r, FlatLandingSlope ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) R.sv d (R.x R.sv)
          (rbZhi (ψ₀ * c₀)) r → r < 0)
  /-- `Θ` stays positive during the hump for every hump length up to `rbD2`. -/
  thetaPos : ∀ ψ₀ c₀ Θ₀ w, IsBoxPoint ψ₀ c₀ Θ₀ w → ∀ d : Dressing, d.IsC1 →
    d.InAdditiveBox 0.0015 0.002 →
    ∀ R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d,
      ∀ D ∈ Ioc 0 rbD2, ∀ y : ℝ → St,
        IsFlatOverTiltTrajectory ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D R.sv d (R.x R.sv) y →
          ∀ s ∈ Icc R.sv (R.sv + D), 0 < (y s).Θ
  /-- The hump height `4 σ D / 27` lies in `[0.305, 0.3275]` on the bracket. -/
  bhat : ∀ ψ₀ c₀ Θ₀ w, IsBoxPoint ψ₀ c₀ Θ₀ w → ∀ d : Dressing, d.IsC1 →
    d.InAdditiveBox 0.0015 0.002 →
    ∀ R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d,
      ∀ D ∈ Icc (rbZlo (ψ₀ * c₀)) (rbZhi (ψ₀ * c₀)), 4 * (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) *
        D / 27 ∈ Icc (0.305 : ℝ) 0.3275
  /-- W4: the stage ends by slow time `3.8`. -/
  W4 : ∀ ψ₀ c₀ Θ₀ w, IsBoxPoint ψ₀ c₀ Θ₀ w → ∀ d : Dressing, d.IsC1 → d.InAdditiveBox 0.0015 0.002 →
    ∀ R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d,
      ∀ D ∈ Icc (rbZlo (ψ₀ * c₀)) (rbZhi (ψ₀ * c₀)), R.sv + D ≤ 3.8
  /-- The narrow hull of W4: the stage ends by slow time `3.5`. -/
  W4_hull : ∀ ψ₀ c₀ Θ₀ w, IsBoxPoint ψ₀ c₀ Θ₀ w → ∀ d : Dressing, d.IsC1 →
    d.InAdditiveBox 0.0015 0.002 →
    ∀ R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d,
      ∀ D ∈ Icc (rbZlo (ψ₀ * c₀)) (rbZhi (ψ₀ * c₀)), R.sv + D ≤ 3.5
  /-- W1: `Φ` at the end of the hump lies in `[2.12, 2.42]`. -/
  W1 : ∀ ψ₀ c₀ Θ₀ w, IsBoxPoint ψ₀ c₀ Θ₀ w → ∀ d : Dressing, d.IsC1 → d.InAdditiveBox 0.0015 0.002 →
    ∀ R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d,
      ∀ D ∈ Icc (rbZlo (ψ₀ * c₀)) (rbZhi (ψ₀ * c₀)), ∀ y : ℝ → St,
        IsFlatOverTiltTrajectory ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D R.sv d (R.x R.sv) y →
          (y (R.sv + D)).Φ ∈ Icc (2.12 : ℝ) 2.42
  /-- The narrow hull of W1: `Φ` at the end of the hump lies in `[2.13, 2.41]`. -/
  W1_hull : ∀ ψ₀ c₀ Θ₀ w, IsBoxPoint ψ₀ c₀ Θ₀ w → ∀ d : Dressing, d.IsC1 →
    d.InAdditiveBox 0.0015 0.002 →
    ∀ R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d,
      ∀ D ∈ Icc (rbZlo (ψ₀ * c₀)) (rbZhi (ψ₀ * c₀)), ∀ y : ℝ → St,
        IsFlatOverTiltTrajectory ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D R.sv d (R.x R.sv) y →
          (y (R.sv + D)).Φ ∈ Icc (2.13 : ℝ) 2.41
  /-- W3: `C` at the end of the hump lies in `[3.2, 5.7]`. -/
  W3 : ∀ ψ₀ c₀ Θ₀ w, IsBoxPoint ψ₀ c₀ Θ₀ w → ∀ d : Dressing, d.IsC1 → d.InAdditiveBox 0.0015 0.002 →
    ∀ R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d,
      ∀ D ∈ Icc (rbZlo (ψ₀ * c₀)) (rbZhi (ψ₀ * c₀)), ∀ y : ℝ → St,
        IsFlatOverTiltTrajectory ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D R.sv d (R.x R.sv) y →
          (y (R.sv + D)).C ∈ Icc (3.2 : ℝ) 5.7
  /-- The narrow hull of W3: `C` at the end of the hump lies in `[3.90, 4.10]`. -/
  GT_hull : ∀ ψ₀ c₀ Θ₀ w, IsBoxPoint ψ₀ c₀ Θ₀ w → ∀ d : Dressing, d.IsC1 →
    d.InAdditiveBox 0.0015 0.002 →
    ∀ R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d,
      ∀ D ∈ Icc (rbZlo (ψ₀ * c₀)) (rbZhi (ψ₀ * c₀)), ∀ y : ℝ → St,
        IsFlatOverTiltTrajectory ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D R.sv d (R.x R.sv) y →
          (y (R.sv + D)).C ∈ Icc (3.90 : ℝ) 4.10
  /-- W2: the hold control at the end of the hump lies in `[0.175, 0.311]`. -/
  W2 : ∀ ψ₀ c₀ Θ₀ w, IsBoxPoint ψ₀ c₀ Θ₀ w → ∀ d : Dressing, d.IsC1 → d.InAdditiveBox 0.0015 0.002 →
    ∀ R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d,
      ∀ D ∈ Icc (rbZlo (ψ₀ * c₀)) (rbZhi (ψ₀ * c₀)), ∀ y : ℝ → St,
        IsFlatOverTiltTrajectory ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D R.sv d (R.x R.sv) y →
          arctan (ψ₀ / (y (R.sv + D)).C) / ψ₀ ∈ Icc (0.175 : ℝ) 0.311
  /-- W9: the over-tilt exceeds one by at most `0.35` during the hump. -/
  W9 : ∀ ψ₀ c₀ Θ₀ w, IsBoxPoint ψ₀ c₀ Θ₀ w → ∀ d : Dressing, d.IsC1 → d.InAdditiveBox 0.0015 0.002 →
    ∀ R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d,
      ∀ D ∈ Icc (rbZlo (ψ₀ * c₀)) (rbZhi (ψ₀ * c₀)), ∀ y : ℝ → St,
        IsFlatOverTiltTrajectory ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D R.sv d (R.x R.sv) y →
          ∀ s ∈ Icc R.sv (R.sv + D),
            flatBeta ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D (s - R.sv) (y s).C
            - 1 ≤ 0.35

/-- The crossing windows and the cost bound W5 for the realized big box. -/
structure FlatCostRealizedBig : Prop where
  /-- The crossing time lies in `[1.8990, 1.9087]`, the dressed coast slope in `[1.3965, 1.4112]`,
  `V / Θ` in `[0.2908, 0.2981]` at the crossing and below `0.3015` before it. -/
  crossing : ∀ ψ₀ c₀ Θ₀ w, IsBoxPoint ψ₀ c₀ Θ₀ w → ∀ d : Dressing, d.IsC1 → d.InRealizedBigBox →
    ∀ R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d,
      R.sv ∈ Icc (1.8990 : ℝ) 1.9087 ∧ dressedCoastSigma ψ₀ d R.sv (R.x R.sv) ∈
        Icc (1.3965 : ℝ) 1.4112 ∧
      (R.x R.sv).V / (R.x R.sv).Θ ∈ Icc (0.2908 : ℝ) 0.2981 ∧
      ∀ s ∈ Icc 0 R.sv, (R.x s).V / (R.x s).Θ ≤ 0.3015
  /-- W5: the second derivative of the control is at most `15.5` up to landing, when the dressing
  term `η` changes slowly along the trajectory. -/
  W5 : ∀ ψ₀ c₀ Θ₀ w, IsBoxPoint ψ₀ c₀ Θ₀ w → ∀ d : Dressing, d.IsC1 → d.InRealizedBigBox →
    ∀ M : FlatManoeuvre ψ₀ c₀ Θ₀ w d, M.IsLanding →
      (∀ s ∈ Icc 0 (M.R.sv + M.D), |derivWithin (fun τ ↦ d.η τ (M.traj τ).C) (Ici 0) s| ≤ 0.0015) →
      ∀ s ∈ Icc 0 (M.R.sv + M.D), |iteratedDerivWithin 2 M.control (Ici 0) s| ≤ 15.5

/-- The lower end of the bracket of the landing root in the small box, by the cell of `C0`. -/
@[expose] def rsZlo (C0 : ℝ) : ℝ :=
  if C0 ≤ 4 / 800 then (6528239461 : ℝ) / 2 ^ 32 else (6545419330 : ℝ) / 2 ^ 32

/-- The upper end of the bracket of the landing root in the small box, by the cell of `C0`. -/
@[expose] def rsZhi (C0 : ℝ) : ℝ :=
  if C0 ≤ 1 / 800 then (6596958937 : ℝ) / 2 ^ 32
  else if C0 ≤ 6 / 800 then (6614138806 : ℝ) / 2 ^ 32 else (6631318675 : ℝ) / 2 ^ 32

/-- The largest hump length considered in the small box. -/
@[expose] def rsD2 : ℝ := (6648498547 : ℝ) / 2 ^ 32

/-- The windows of stages perturbed by a `C^1` dressing in the additive box with bounds `0.0008`
and `0.0002`, for hump lengths in the bracket `[rsZlo, rsZhi]`. -/
structure FlatWindowsDressedSmall : Prop where
  /-- The crossing time lies in `[1.8994, 1.9084]`, the dressed coast slope in `[1.3965, 1.4112]`,
  `V / Θ` in `[0.2912, 0.2977]` at the crossing and below `0.3012` before it. -/
  crossing : ∀ ψ₀ c₀ Θ₀ w, IsBoxPoint ψ₀ c₀ Θ₀ w → ∀ d : Dressing, d.IsC1 →
    d.InAdditiveBox 0.0008 0.0002 →
    ∀ R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d,
      R.sv ∈ Icc (1.8994 : ℝ) 1.9084 ∧ dressedCoastSigma ψ₀ d R.sv (R.x R.sv) ∈
        Icc (1.3965 : ℝ) 1.4112 ∧
      (R.x R.sv).V / (R.x R.sv).Θ ∈ Icc (0.2912 : ℝ) 0.2977 ∧
      ∀ s ∈ Icc 0 R.sv, (R.x s).V / (R.x s).Θ ≤ 0.3012
  /-- W6: `V / Θ ≤ 0.32` before the crossing. -/
  W6 : ∀ ψ₀ c₀ Θ₀ w, IsBoxPoint ψ₀ c₀ Θ₀ w → ∀ d : Dressing, d.IsC1 →
    d.InAdditiveBox 0.0008 0.0002 →
    ∀ R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d, ∀ s ∈ Icc 0 R.sv,
      (R.x s).V / (R.x s).Θ ≤ 0.32
  /-- The landing value is positive for hump lengths in `[0.0005, 1.48]` and negative for those in
  `[1.59, 1.75]`. -/
  signs : ∀ ψ₀ c₀ Θ₀ w, IsBoxPoint ψ₀ c₀ Θ₀ w → ∀ d : Dressing, d.IsC1 →
    d.InAdditiveBox 0.0008 0.0002 →
    ∀ R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d,
      (∀ D ∈ Icc (0.0005 : ℝ) 1.48, ∀ r,
        FlatLandingSlope ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) R.sv d (R.x R.sv)
          D r → 0 < r) ∧
      (∀ D ∈ Icc (1.59 : ℝ) 1.75, ∀ r, FlatLandingSlope ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv))
        R.sv d (R.x R.sv)
          D r → r < 0)
  /-- The landing value is positive below the bracket and negative at its upper end. -/
  signs2 : ∀ ψ₀ c₀ Θ₀ w, IsBoxPoint ψ₀ c₀ Θ₀ w → ∀ d : Dressing, d.IsC1 →
    d.InAdditiveBox 0.0008 0.0002 →
    ∀ R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d,
      (∀ D ∈ Ioc 0 (rsZlo (ψ₀ * c₀)), ∀ r,
        FlatLandingSlope ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) R.sv d (R.x R.sv)
          D r → 0 < r) ∧
      (∀ r, FlatLandingSlope ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) R.sv d (R.x R.sv)
          (rsZhi (ψ₀ * c₀)) r → r < 0)
  /-- `Θ` stays positive during the hump for every hump length up to `rsD2`. -/
  thetaPos : ∀ ψ₀ c₀ Θ₀ w, IsBoxPoint ψ₀ c₀ Θ₀ w → ∀ d : Dressing, d.IsC1 →
    d.InAdditiveBox 0.0008 0.0002 →
    ∀ R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d,
      ∀ D ∈ Ioc 0 rsD2, ∀ y : ℝ → St,
        IsFlatOverTiltTrajectory ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D R.sv d (R.x R.sv) y →
          ∀ s ∈ Icc R.sv (R.sv + D), 0 < (y s).Θ
  /-- W4: the stage ends by slow time `3.8`. -/
  W4 : ∀ ψ₀ c₀ Θ₀ w, IsBoxPoint ψ₀ c₀ Θ₀ w → ∀ d : Dressing, d.IsC1 →
    d.InAdditiveBox 0.0008 0.0002 →
    ∀ R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d,
      ∀ D ∈ Icc (rsZlo (ψ₀ * c₀)) (rsZhi (ψ₀ * c₀)), R.sv + D ≤ 3.8
  /-- The narrow hull of W4: the stage ends by slow time `3.5`. -/
  W4_hull : ∀ ψ₀ c₀ Θ₀ w, IsBoxPoint ψ₀ c₀ Θ₀ w → ∀ d : Dressing, d.IsC1 →
    d.InAdditiveBox 0.0008 0.0002 →
    ∀ R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d,
      ∀ D ∈ Icc (rsZlo (ψ₀ * c₀)) (rsZhi (ψ₀ * c₀)), R.sv + D ≤ 3.5
  /-- W1: `Φ` at the end of the hump lies in `[2.12, 2.42]`. -/
  W1 : ∀ ψ₀ c₀ Θ₀ w, IsBoxPoint ψ₀ c₀ Θ₀ w → ∀ d : Dressing, d.IsC1 →
    d.InAdditiveBox 0.0008 0.0002 →
    ∀ R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d,
      ∀ D ∈ Icc (rsZlo (ψ₀ * c₀)) (rsZhi (ψ₀ * c₀)), ∀ y : ℝ → St,
        IsFlatOverTiltTrajectory ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D R.sv d (R.x R.sv) y →
          (y (R.sv + D)).Φ ∈ Icc (2.12 : ℝ) 2.42
  /-- The narrow hull of W1: `Φ` at the end of the hump lies in `[2.13, 2.41]`. -/
  W1_hull : ∀ ψ₀ c₀ Θ₀ w, IsBoxPoint ψ₀ c₀ Θ₀ w → ∀ d : Dressing, d.IsC1 →
    d.InAdditiveBox 0.0008 0.0002 →
    ∀ R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d,
      ∀ D ∈ Icc (rsZlo (ψ₀ * c₀)) (rsZhi (ψ₀ * c₀)), ∀ y : ℝ → St,
        IsFlatOverTiltTrajectory ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D R.sv d (R.x R.sv) y →
          (y (R.sv + D)).Φ ∈ Icc (2.13 : ℝ) 2.41
  /-- W3: `C` at the end of the hump lies in `[3.2, 5.7]`. -/
  W3 : ∀ ψ₀ c₀ Θ₀ w, IsBoxPoint ψ₀ c₀ Θ₀ w → ∀ d : Dressing, d.IsC1 →
    d.InAdditiveBox 0.0008 0.0002 →
    ∀ R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d,
      ∀ D ∈ Icc (rsZlo (ψ₀ * c₀)) (rsZhi (ψ₀ * c₀)), ∀ y : ℝ → St,
        IsFlatOverTiltTrajectory ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D R.sv d (R.x R.sv) y →
          (y (R.sv + D)).C ∈ Icc (3.2 : ℝ) 5.7
  /-- The narrow hull of W3: `C` at the end of the hump lies in `[3.90, 4.10]`. -/
  W3_hull : ∀ ψ₀ c₀ Θ₀ w, IsBoxPoint ψ₀ c₀ Θ₀ w → ∀ d : Dressing, d.IsC1 →
    d.InAdditiveBox 0.0008 0.0002 →
    ∀ R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d,
      ∀ D ∈ Icc (rsZlo (ψ₀ * c₀)) (rsZhi (ψ₀ * c₀)), ∀ y : ℝ → St,
        IsFlatOverTiltTrajectory ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D R.sv d (R.x R.sv) y →
          (y (R.sv + D)).C ∈ Icc (3.90 : ℝ) 4.10
  /-- W2: the hold control at the end of the hump lies in `[0.175, 0.311]`. -/
  W2 : ∀ ψ₀ c₀ Θ₀ w, IsBoxPoint ψ₀ c₀ Θ₀ w → ∀ d : Dressing, d.IsC1 →
    d.InAdditiveBox 0.0008 0.0002 →
    ∀ R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d,
      ∀ D ∈ Icc (rsZlo (ψ₀ * c₀)) (rsZhi (ψ₀ * c₀)), ∀ y : ℝ → St,
        IsFlatOverTiltTrajectory ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D R.sv d (R.x R.sv) y →
          arctan (ψ₀ / (y (R.sv + D)).C) / ψ₀ ∈ Icc (0.175 : ℝ) 0.311
  /-- W9: the over-tilt exceeds one by at most `0.35` during the hump. -/
  W9 : ∀ ψ₀ c₀ Θ₀ w, IsBoxPoint ψ₀ c₀ Θ₀ w → ∀ d : Dressing, d.IsC1 →
    d.InAdditiveBox 0.0008 0.0002 →
    ∀ R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d,
      ∀ D ∈ Icc (rsZlo (ψ₀ * c₀)) (rsZhi (ψ₀ * c₀)), ∀ y : ℝ → St,
        IsFlatOverTiltTrajectory ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D R.sv d (R.x R.sv) y →
          ∀ s ∈ Icc R.sv (R.sv + D),
            flatBeta ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D (s - R.sv) (y s).C
            - 1 ≤ 0.35
  /-- W5: the second derivative of the control is at most `15.5` up to landing, when the additive
  dressing term changes slowly. -/
  W5 : ∀ ψ₀ c₀ Θ₀ w, IsBoxPoint ψ₀ c₀ Θ₀ w → ∀ d : Dressing, d.IsC1 →
    d.InAdditiveBox 0.0008 0.0002 →
    (∀ s, |deriv d.ηadd s| ≤ 0.0002) →
    ∀ M : FlatManoeuvre ψ₀ c₀ Θ₀ w d, M.IsLanding →
      ∀ s ∈ Icc 0 (M.R.sv + M.D), |iteratedDerivWithin 2 M.control (Ici 0) s| ≤ 15.5

/-- The certified normalizing constant of the smooth step, the part of the unperturbed windows that
the perturbed stages read. -/
structure FlatWindowsUndressedZ : Prop where
  /-- The normalizing constant of the smooth step lies in `[0.0070298584058, 0.0070298584238]`. -/
  Z_mem : flatZ ∈ Icc (0.0070298584058 : ℝ) 0.0070298584238

/-- The landing windows of the perturbed stages, with the certified constant of the smooth step. -/
structure LandingWindowsW : Prop where
  /-- The certified constant of the smooth step. -/
  undressed : FlatWindowsUndressedZ
  /-- The windows in the big additive box. -/
  dressedBig : FlatWindowsDressedBig
  /-- The crossing and cost windows in the realized big box. -/
  realizedBig : FlatCostRealizedBig
  /-- The windows in the small additive box. -/
  dressedSmall : FlatWindowsDressedSmall

/-- All the windows of the stage equation: the unperturbed ones and the three families for the
perturbed stages. -/
structure LandingWindowsODE : Prop where
  /-- The windows of the unperturbed stage. -/
  undressed : FlatWindowsUndressedODE
  /-- The windows of the perturbed stages in the big box. -/
  dressedBig : FlatWindowsDressedBig
  /-- The cost bounds of the realized controls in the big box. -/
  realizedBig : FlatCostRealizedBig
  /-- The windows of the perturbed stages in the small box. -/
  dressedSmall : FlatWindowsDressedSmall

/-- The ODE windows and the certified enclosure `Lit.flatZ_mem` of the normalizing constant of the
smooth step give `FlatWindowsUndressed`. -/
theorem flatWindowsUndressed_of_ODE (h : FlatWindowsUndressedODE) : FlatWindowsUndressed := by
  exact ⟨h, Lit.flatZ_mem⟩

/-- The three perturbed families and the certified constant `flatZ_mem` give `LandingWindowsW`. -/
theorem landingWindowsW_of_dressed (hB : FlatWindowsDressedBig) (hR : FlatCostRealizedBig)
    (hS : FlatWindowsDressedSmall) : LandingWindowsW := by
  exact ⟨⟨Lit.flatZ_mem⟩, hB, hR, hS⟩

/-- The ODE windows give `LandingWindowsW`. -/
theorem landingWindowsW_of_ODE (h : LandingWindowsODE) : LandingWindowsW := by
  exact landingWindowsW_of_dressed h.dressedBig h.realizedBig h.dressedSmall

/-- The fold of a dressing along a curve `Cfun`: the part `Λ C` of the error in `C'` moves into the
additive part as `Λ Cfun + ηadd`, and `Λ` is set to zero. -/
def ReducedSystem.Dressing.fold (d : Dressing) (Cfun : ℝ → ℝ) : Dressing :=
  ⟨d.ε₁, d.ε₂, d.ε₃, fun _ ↦ 0, fun s ↦ d.Λ s * Cfun s + d.ηadd s⟩

/-- The realized small box: the relative perturbations are at most `0.0008`, `Λ` at most `4e-12` and
the additive term at most `1e-10`. -/
structure ReducedSystem.Dressing.InRealizedSmallBox (d : Dressing) : Prop where
  /-- `|ε₁| ≤ 0.0008`. -/
  eps1 : ∀ s, |d.ε₁ s| ≤ 0.0008
  /-- `|ε₂| ≤ 0.0008`. -/
  eps2 : ∀ s, |d.ε₂ s| ≤ 0.0008
  /-- `|ε₃| ≤ 0.0008`. -/
  eps3 : ∀ s, |d.ε₃ s| ≤ 0.0008
  /-- `|Λ| ≤ 4e-12`. -/
  lam : ∀ s, |d.Λ s| ≤ 4e-12
  /-- `|ηadd| ≤ 1e-10`. -/
  eta : ∀ s, |d.ηadd s| ≤ 1e-10

/-- Folding along a curve that agrees with `C` at the state does not change the dressed fields or
the dressed coast slope there. -/
theorem fold_fields (ψ₀ σv D sv s p : ℝ) (d : Dressing) (Cfun : ℝ → ℝ) (x : St)
    (hC : Cfun s = x.C) :
    dressedRsField ψ₀ d s p x = dressedRsField ψ₀ (d.fold Cfun) s p x ∧
    flatOverTiltField ψ₀ σv D sv d s x = flatOverTiltField ψ₀ σv D sv (d.fold Cfun) s x ∧
    dressedCoastSigma ψ₀ d s x = dressedCoastSigma ψ₀ (d.fold Cfun) s x := by
  have hη : (d.fold Cfun).η s x.C = d.η s x.C := by
    simp only [Dressing.fold, Dressing.η]; rw [hC]; ring
  have h1 : (d.fold Cfun).ε₁ = d.ε₁ := rfl
  have h2 : (d.fold Cfun).ε₂ = d.ε₂ := rfl
  have h3 : (d.fold Cfun).ε₃ = d.ε₃ := rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold dressedRsField; rw [hη, h1, h2, h3]
  · unfold flatOverTiltField; simp only []; rw [hη, h1, h2, h3]
  · unfold dressedCoastSigma; rw [hη]

/-- Folding along a curve that follows `C` on the run keeps pre-crossing runs, over-tilt
trajectories and hold trajectories solutions of the folded equations. -/
theorem fold_trajectories (ψ₀ c₀ Θ₀ w : ℝ) (d : Dressing) (Cfun : ℝ → ℝ) :
    (∀ R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d, (∀ s ∈ Icc 0 R.sv, Cfun s = (R.x s).C) →
      ∃ R' : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl (d.fold Cfun), R'.x = R.x ∧
      R'.sv = R.sv) ∧
    (∀ (σv D sv : ℝ) (xv : St) (y : ℝ → St), IsFlatOverTiltTrajectory ψ₀ σv D sv d xv y →
      (∀ s ∈ Icc sv (sv + D), Cfun s = (y s).C) →
      IsFlatOverTiltTrajectory ψ₀ σv D sv (d.fold Cfun) xv y) ∧
    ∀ (S : ℝ) (xS : St) (h : ℝ → St), IsHoldTrajectory ψ₀ d S xS h →
    (∀ s ∈ Ici S, Cfun s = (h s).C) →
      IsHoldTrajectory ψ₀ (d.fold Cfun) S xS h := by
  refine ⟨?_, ?_, ?_⟩
  · intro R hC
    refine ⟨⟨R.x, R.sv, R.Θ₀_pos, R.sv_pos, ⟨R.solves.1, fun s hs ↦ ?_⟩, R.init,
        R.before, R.crossing⟩, rfl, rfl⟩
    have h := R.solves.2 s hs
    rwa [(fold_fields ψ₀ 0 0 0 s (flatControl s) d Cfun (R.x s) (hC s ⟨hs.1.le, hs.2.le⟩)).1] at h
  · intro σv D sv xv y hy hC
    refine ⟨hy.1, hy.2.1, fun s hs ↦ ?_⟩
    have h := hy.2.2 s hs
    rwa [(fold_fields ψ₀ σv D sv s 0 d Cfun (y s) (hC s ⟨hs.1.le, hs.2.le⟩)).2.1] at h
  · intro S xS h hh hC
    refine ⟨hh.1, hh.2.1, fun s hs ↦ ?_⟩
    have h1 := hh.2.2 s hs
    rwa [(fold_fields ψ₀ 0 0 0 s (holdControl ψ₀ (h s).C) d Cfun (h s)
        (hC s (Set.mem_Ici.2 (le_of_lt hs)))).1] at h1

/-- The folded dressing is `C^1` and lies in the additive box with bound `ηbar` when
`lbar cb + abar ≤ ηbar`, and the derivative of its additive part is bounded accordingly. -/
theorem fold_mem_box (d : Dressing) (hd : d.IsC1) (εbar lbar abar cb ηbar : ℝ)
    (heps : ∀ s, |d.ε₁ s| ≤ εbar ∧ |d.ε₂ s| ≤ εbar ∧ |d.ε₃ s| ≤ εbar) (hΛ : ∀ s, |d.Λ s| ≤ lbar)
    (hη : ∀ s, |d.ηadd s| ≤ abar) (Cfun : ℝ → ℝ) (hC1 : ContDiff ℝ 1 Cfun)
    (hCb : ∀ s, |Cfun s| ≤ cb)
    (hsum : lbar * cb + abar ≤ ηbar) :
    (d.fold Cfun).IsC1 ∧ (d.fold Cfun).InAdditiveBox εbar ηbar ∧
    ∀ lbar' cb' abar' : ℝ, (∀ s, |deriv d.Λ s| ≤ lbar') → (∀ s, |deriv Cfun s| ≤ cb') →
      (∀ s, |deriv d.ηadd s| ≤ abar') →
      ∀ s, |deriv (d.fold Cfun).ηadd s| ≤ lbar' * cb + lbar * cb' + abar' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hd
  have hcb : 0 ≤ cb := (abs_nonneg _).trans (hCb 0)
  have hlb : 0 ≤ lbar := (abs_nonneg _).trans (hΛ 0)
  refine ⟨⟨h1, h2, h3, contDiff_const, (h4.mul hC1).add h5⟩,
      ⟨fun s ↦ (heps s).1, fun s ↦ (heps s).2.1,
    fun s ↦ (heps s).2.2, fun s ↦ rfl, fun s ↦ ?_⟩, ?_⟩
  · change |d.Λ s * Cfun s + d.ηadd s| ≤ ηbar
    calc |d.Λ s * Cfun s + d.ηadd s| ≤ |d.Λ s * Cfun s| + |d.ηadd s| := abs_add_le _ _
      _ = |d.Λ s| * |Cfun s| + |d.ηadd s| := by rw [abs_mul]
      _ ≤ lbar * cb + abar := add_le_add (mul_le_mul (hΛ s) (hCb s) (abs_nonneg _) hlb) (hη s)
      _ ≤ ηbar := hsum
  · intro lbar' cb' abar' hΛ' hC' hη' s
    have hΛd : DifferentiableAt ℝ d.Λ s := (h4.differentiable one_ne_zero).differentiableAt
    have hCd : DifferentiableAt ℝ Cfun s := (hC1.differentiable one_ne_zero).differentiableAt
    have hηd : DifferentiableAt ℝ d.ηadd s := (h5.differentiable one_ne_zero).differentiableAt
    have e : deriv (d.fold Cfun).ηadd s = deriv d.Λ s * Cfun s + d.Λ s * deriv Cfun s +
        deriv d.ηadd s := by
      change deriv (fun s ↦ d.Λ s * Cfun s + d.ηadd s) s = _
      have hmul : HasDerivAt (fun s ↦ d.Λ s * Cfun s) (deriv d.Λ s * Cfun s +
          d.Λ s * deriv Cfun s) s :=
        hΛd.hasDerivAt.mul hCd.hasDerivAt
      exact (hmul.add hηd.hasDerivAt).deriv
    rw [e]
    have hcb' : 0 ≤ cb' := (abs_nonneg _).trans (hC' s)
    calc |deriv d.Λ s * Cfun s + d.Λ s * deriv Cfun s + deriv d.ηadd s|
        ≤ |deriv d.Λ s * Cfun s| + |d.Λ s * deriv Cfun s| + |deriv d.ηadd s| := abs_add_three _ _ _
      _ = |deriv d.Λ s| * |Cfun s| + |d.Λ s| * |deriv Cfun s| + |deriv d.ηadd s| := by
        rw [abs_mul, abs_mul]
      _ ≤ lbar' * cb + lbar * cb' + abar' := by
          have hlb' : 0 ≤ lbar' := (abs_nonneg _).trans (hΛ' s)
          exact add_le_add (add_le_add (mul_le_mul (hΛ' s) (hCb s) (abs_nonneg _) hlb')
            (mul_le_mul (hΛ s) (hC' s) (abs_nonneg _) hlb)) (hη' s)

/-- The `Θ` and `V` components of the dressed field. -/
private theorem dressedRun_pos_unique_field_aux (ψ₀ s p : ℝ) (d : Dressing) (x : St) :
    dressedRsField ψ₀ d s p x 2 = (1 + d.ε₂ s) * (x.V / feedDen ψ₀ x.C) ∧
    dressedRsField ψ₀ d s p x 3 = (1 + d.ε₃ s) * (torque ψ₀ p x.C * x.Θ) := by
  simp [dressedRsField]

/-- `Θ` and `V` stay positive along a perturbed pre-crossing run. -/
theorem dressedRun_pos_unique_a_aux (ψ₀ c₀ Θ₀ w : ℝ) (hbox : InBox ψ₀ c₀ w ∧ 0 < Θ₀) (d : Dressing)
    (hd : d.IsC1) (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d) :
    ∀ s ∈ Ioc 0 R.sv, 0 < (R.x s).Θ ∧ 0 < (R.x s).V := by
  obtain ⟨hB, hΘ₀⟩ := hbox
  have hψ := hB.ψ₀_pos
  have hψ1 := hB.ψ₀_le
  obtain ⟨hw0, -⟩ := hB.w_mem
  obtain ⟨hxc, hxd⟩ := R.solves
  obtain ⟨-, hε₂c, hε₃c, -, -⟩ := hd
  set Θ : ℝ → ℝ := fun s ↦ (R.x s).Θ with hΘ
  set V : ℝ → ℝ := fun s ↦ (R.x s).V with hV
  set Cf : ℝ → ℝ := fun s ↦ (R.x s).C with hCf
  have hΘc : ContinuousOn Θ (Icc 0 R.sv) := (continuous_apply 2).comp_continuousOn hxc
  have hVc : ContinuousOn V (Icc 0 R.sv) := (continuous_apply 3).comp_continuousOn hxc
  have hCc : ContinuousOn Cf (Icc 0 R.sv) := (continuous_apply 0).comp_continuousOn hxc
  set a : ℝ → ℝ := fun s ↦ (1 + d.ε₂ s) / feedDen ψ₀ (Cf s) with ha
  set b : ℝ → ℝ := fun s ↦ (1 + d.ε₃ s) * torque ψ₀ (flatControl s) (Cf s) with hb
  have hΘd : ∀ s ∈ Ioo 0 R.sv, HasDerivAt Θ (a s * V s) s := by
    intro s hs
    have := (hasDerivAt_pi.1 (hxd s hs)) 2
    rw [(dressedRun_pos_unique_field_aux ψ₀ s (flatControl s) d (R.x s)).1] at this
    refine this.congr_deriv ?_
    simp only [ha, hV, hCf]; ring
  have hVd : ∀ s ∈ Ioo 0 R.sv, HasDerivAt V (b s * Θ s) s := by
    intro s hs
    have := (hasDerivAt_pi.1 (hxd s hs)) 3
    rw [(dressedRun_pos_unique_field_aux ψ₀ s (flatControl s) d (R.x s)).2] at this
    refine this.congr_deriv ?_
    simp only [hb, hΘ, hCf]; ring
  have hε₂ : ∀ s, 0 < 1 + d.ε₂ s := fun s ↦ by linarith [(abs_le.1 (heps s).2.1).1]
  have hε₃ : ∀ s, 0 < 1 + d.ε₃ s := fun s ↦ by linarith [(abs_le.1 (heps s).2.2).1]
  have hfd : ∀ s, 0 < feedDen ψ₀ (Cf s) := fun s ↦ by unfold feedDen; positivity
  have ha0 : ∀ s, 0 < a s := fun s ↦ div_pos (hε₂ s) (hfd s)
  have hp01 : ∀ s, 0 ≤ flatControl s ∧ flatControl s ≤ 1 :=
    fun s ↦ flatRealizedControl_smooth_step_aux s
  have hcos : ∀ s, 0 < cos (ψ₀ * flatControl s) := by
    intro s
    obtain ⟨p0, p1⟩ := hp01 s
    apply Real.cos_pos_of_mem_Ioo; constructor
    · have : 0 ≤ ψ₀ * flatControl s := by positivity
      linarith [Real.pi_pos]
    · calc ψ₀ * flatControl s ≤ 1 / 100 * 1 := by gcongr
        _ < π / 2 := by linarith [Real.pi_gt_three]
  have htorque : ∀ s, torque ψ₀ (flatControl s) (Cf s) =
      cos (ψ₀ * flatControl s) * (1 - overTilt ψ₀ (flatControl s) (Cf s)) := by
    intro s
    unfold torque overTilt
    rw [Real.tan_eq_sin_div_cos]
    field_simp [(hcos s).ne']
  have hb0 : ∀ s ∈ Ico 0 R.sv, 0 < b s := by
    intro s hs
    simp only [hb]
    rw [htorque s]
    exact mul_pos (hε₃ s) (mul_pos (hcos s) (by linarith [R.before s hs]))
  have hbsv : 0 ≤ b R.sv := by
    simp only [hb]; rw [htorque R.sv]
    have := R.crossing
    exact mul_nonneg (hε₃ _).le (mul_nonneg (hcos _).le (by simp only [hCf]; linarith))
  have hb0' : ∀ s ∈ Icc 0 R.sv, 0 ≤ b s := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with h | h
    · rw [h]; exact hbsv
    · exact (hb0 s ⟨hs.1, h⟩).le
  have hac : ContinuousOn a (Icc 0 R.sv) := by
    apply (continuousOn_const.add hε₂c.continuous.continuousOn).div
    · have : ContinuousOn (fun s ↦ ψ₀ ^ 2 + Cf s ^ 2) (Icc 0 R.sv) :=
        continuousOn_const.add (hCc.pow 2)
      exact this.congr (fun s _ ↦ by simp [feedDen])
    · exact fun s _ ↦ (hfd s).ne'
  have hbc : ContinuousOn b (Icc 0 R.sv) := by
    apply (continuousOn_const.add hε₃c.continuous.continuousOn).mul
    have hpc : Continuous flatControl := flatStep_contDiff.continuous
    unfold torque
    apply ContinuousOn.sub
    · exact (Real.continuous_cos.comp (continuous_const.mul hpc)).continuousOn
    · exact (hCc.mul (Real.continuous_sin.comp (continuous_const.mul hpc)).continuousOn).div_const _
  obtain ⟨Ma, hMa⟩ := isCompact_Icc.exists_bound_of_continuousOn hac
  obtain ⟨Mb, hMb⟩ := isCompact_Icc.exists_bound_of_continuousOn hbc
  set K := |Ma| + |Mb| with hK
  have hK0 : 0 ≤ K := by positivity
  set n : ℝ → ℝ := fun s ↦ (min (Θ s) 0) ^ 2 + (min (V s) 0) ^ 2 with hn
  have hn0 : ∀ s, 0 ≤ n s := fun s ↦ by simp only [hn]; positivity
  have hnd : ∀ s ∈ Ioo 0 R.sv, HasDerivAt n
      (2 * min (Θ s) 0 * (a s * V s) + 2 * min (V s) 0 * (b s * Θ s)) s := fun s hs ↦
    ((hasDerivAt_min_zero_sq (Θ s)).comp s (hΘd s hs)).add
      ((hasDerivAt_min_zero_sq (V s)).comp s (hVd s hs))
  have hnle : ∀ s ∈ Ioo 0 R.sv,
      2 * min (Θ s) 0 * (a s * V s) + 2 * min (V s) 0 * (b s * Θ s) ≤ K * n s := by
    intro s hs
    have a0 := (ha0 s).le
    have b0 := hb0' s ⟨hs.1.le, hs.2.le⟩
    have aM : a s ≤ |Ma| :=
      (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hMa s ⟨hs.1.le, hs.2.le⟩).trans (le_abs_self _))
    have bM : b s ≤ |Mb| :=
      (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hMb s ⟨hs.1.le, hs.2.le⟩).trans (le_abs_self _))
    have h1 := two_mul_min_zero_mul_le_add_sq (Θ s) (V s)
    have h2 := two_mul_min_zero_mul_le_add_sq (V s) (Θ s)
    have e1 : 2 * min (Θ s) 0 * (a s * V s) + 2 * min (V s) 0 * (b s * Θ s)
        = a s * (2 * min (Θ s) 0 * V s) + b s * (2 * min (V s) 0 * Θ s) := by ring
    rw [e1]
    have hn' : n s = (min (Θ s) 0) ^ 2 + (min (V s) 0) ^ 2 := rfl
    calc _ ≤ a s * ((min (Θ s) 0) ^ 2 + (min (V s) 0) ^ 2) +
          b s * ((min (V s) 0) ^ 2 + (min (Θ s) 0) ^ 2) := by
          gcongr
      _ = (a s + b s) * n s := by rw [hn']; ring
      _ ≤ K * n s := by rw [hK]; exact mul_le_mul_of_nonneg_right (by linarith) (hn0 s)
  set G : ℝ → ℝ := fun s ↦ Real.exp (-K * s) * n s with hG
  have hGd : ∀ s ∈ Ioo 0 R.sv, HasDerivAt G
      (Real.exp (-K * s) * (-K) * n s + Real.exp (-K * s) *
        (2 * min (Θ s) 0 * (a s * V s) + 2 * min (V s) 0 * (b s * Θ s))) s := by
    intro s hs
    have he : HasDerivAt (fun s ↦ Real.exp (-K * s)) (Real.exp (-K * s) * (-K)) s := by cas
    exact he.mul (hnd s hs)
  have hnc : ContinuousOn n (Icc 0 R.sv) := by
    simp only [hn]
    have h1 : ContinuousOn (fun s ↦ min (Θ s) 0) (Icc 0 R.sv) :=
      (continuous_min.comp_continuousOn (hΘc.prodMk continuousOn_const) : _)
    have h2 : ContinuousOn (fun s ↦ min (V s) 0) (Icc 0 R.sv) :=
      (continuous_min.comp_continuousOn (hVc.prodMk continuousOn_const) : _)
    exact (h1.pow 2).add (h2.pow 2)
  have hGc : ContinuousOn G (Icc 0 R.sv) :=
    (by fun_prop : Continuous fun s ↦ Real.exp (-K * s)).continuousOn.mul hnc
  have hanti : AntitoneOn G (Icc 0 R.sv) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hGc
    · rw [interior_Icc]; exact fun s hs ↦ (hGd s hs).hasDerivWithinAt
    · rw [interior_Icc]; intro s hs
      have hex := Real.exp_pos (-K * s)
      nlinarith [mul_le_mul_of_nonneg_left (hnle s hs) hex.le, hn0 s]
  have hinit := R.init
  have hΘ0 : Θ 0 = Θ₀ := by simp only [hΘ, hinit, rsInit, St.Θ]; simp
  have hV0 : V 0 = ψ₀ * (w * Θ₀) := by simp only [hV, hinit, rsInit, St.V]; simp
  have hV0' : 0 ≤ V 0 := by rw [hV0]; positivity
  have hns : n 0 = 0 := by grind
  have hnz : ∀ s ∈ Icc 0 R.sv, n s = 0 := by
    intro s hs
    have h1 := hanti ⟨le_rfl, hs.1.trans hs.2⟩ hs hs.1
    simp only [hG, mul_zero, Real.exp_zero, hns] at h1
    have hex := Real.exp_pos (-K * s)
    have : n s ≤ 0 := by nlinarith
    exact le_antisymm this (hn0 s)
  have hΘnn : ∀ s ∈ Icc 0 R.sv, 0 ≤ Θ s := by
    intro s hs
    have h0 : (min (Θ s) 0) ^ 2 = 0 := by
      have := hnz s hs
      simp only [hn] at this
      nlinarith [sq_nonneg (min (V s) 0), sq_nonneg (min (Θ s) 0)]
    have h1 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
    rcases le_total (Θ s) 0 with h | h
    · rw [min_eq_left h] at h1; linarith
    · exact h
  have hVnn : ∀ s ∈ Icc 0 R.sv, 0 ≤ V s := by
    intro s hs
    have h0 : (min (V s) 0) ^ 2 = 0 := by
      have := hnz s hs
      simp only [hn] at this
      nlinarith [sq_nonneg (min (V s) 0), sq_nonneg (min (Θ s) 0)]
    have h1 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
    rcases le_total (V s) 0 with h | h
    · rw [min_eq_left h] at h1; linarith
    · exact h
  have hΘm : MonotoneOn Θ (Icc 0 R.sv) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hΘc
    · rw [interior_Icc]; exact fun s hs ↦ (hΘd s hs).hasDerivWithinAt
    · rw [interior_Icc]; intro s hs
      exact mul_nonneg (ha0 s).le (hVnn s ⟨hs.1.le, hs.2.le⟩)
  have hΘpos : ∀ s ∈ Icc 0 R.sv, 0 < Θ s := fun s hs ↦ by
    have := hΘm ⟨le_rfl, hs.1.trans hs.2⟩ hs hs.1; rw [hΘ0] at this; linarith
  have hVm : StrictMonoOn V (Icc 0 R.sv) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hVc
    rw [interior_Icc]; intro s hs
    rw [(hVd s hs).deriv]
    exact mul_pos (hb0 s ⟨hs.1.le, hs.2⟩) (hΘpos s ⟨hs.1.le, hs.2.le⟩)
  intro s hs
  have hsI : s ∈ Icc 0 R.sv := ⟨hs.1.le, hs.2⟩
  refine ⟨hΘpos s hsI, ?_⟩
  have := hVm ⟨le_rfl, hs.1.le.trans hs.2⟩ hsI hs.1
  linarith

/-- Uniqueness of perturbed over-tilt trajectories from the same crossing state while `C > 0`. -/
private theorem dressedRun_pos_unique_b_aux {ψ₀ σv D sv : ℝ} {d : Dressing}
    (hd : d.IsC1) (hψ : 0 < ψ₀)
    (hψ1 : ψ₀ ≤ 1 / 100)
    (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002) (hσ : 0 ≤ σv) (hD : 0 < D)
    {xv : St} {y₁ y₂ : ℝ → St} (h₁ : IsFlatOverTiltTrajectory ψ₀ σv D sv d xv y₁)
    (h₂ : IsFlatOverTiltTrajectory ψ₀ σv D sv d xv y₂) (hC : ∀ s ∈ Icc sv (sv + D), 0 < (y₁ s).C) :
    ∀ s ∈ Icc sv (sv + D), y₁ s = y₂ s := by
  have hψ' : ψ₀ < π / 2 := by linarith [Real.pi_gt_three]
  obtain ⟨hden, -, hlip⟩ := flatOverTiltField_lipschitz ψ₀ σv D sv d hd hψ hψ' hσ hD
  obtain ⟨h10, h1c, h1d⟩ := h₁
  obtain ⟨h20, h2c, h2d⟩ := h₂
  have hsvD : sv ≤ sv + D := by linarith
  have hCc : ContinuousOn (fun s ↦ (y₁ s).C) (Icc sv (sv + D)) :=
    (continuous_apply 0).comp_continuousOn h1c
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hsvD) hCc
  set Cmin := (y₁ s₀).C with hCmin
  have hCmin0 : 0 < Cmin := hC s₀ hs₀
  have hCge : ∀ s ∈ Icc sv (sv + D), Cmin ≤ (y₁ s).C := fun s hs ↦ hmin hs
  set ρ := Cmin / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn h1c
  set M := |B| + ρ with hM
  have hM0 : 0 ≤ M := by positivity
  set S : Set St := {x | ‖x‖ ≤ M ∧ ρ ≤ x.C} with hS
  have hmemS : ∀ t ∈ Icc sv (sv + D), ∀ x : St, dist x (y₁ t) ≤ ρ → x ∈ S := by
    intro t ht x hx
    have hy : ‖y₁ t‖ ≤ |B| := (hB t ht).trans (le_abs_self B)
    constructor
    · calc ‖x‖ = ‖(x - y₁ t) + y₁ t‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - y₁ t‖ + ‖y₁ t‖ := norm_add_le _ _
        _ ≤ ρ + |B| := add_le_add (by rwa [← dist_eq_norm]) hy
        _ = M := by rw [hM]; ring
    · have h1 : |x 0 - y₁ t 0| ≤ dist x (y₁ t) := by
        have := dist_le_pi_dist x (y₁ t) 0; rwa [Real.dist_eq] at this
      have h2 := hCge t ht
      change ρ ≤ x 0
      have : (y₁ t).C = y₁ t 0 := rfl
      rw [this] at h2
      linarith [(abs_le.1 (h1.trans hx)).1]
  have hSden : ∀ s, ∀ x ∈ S, ‖x‖ ≤ M ∧ ρ ≤ otDen ψ₀ (flatBeta ψ₀ σv D (s - sv) x.C - 1) x.C := by
    grind
  have hE : ∀ s, |1 + d.ε₁ s| ≤ 2 ∧ |1 + d.ε₂ s| ≤ 2 ∧ |1 + d.ε₃ s| ≤ 2 := by
    intro s
    obtain ⟨a, b, c⟩ := heps s
    refine ⟨?_, ?_, ?_⟩ <;>
    · calc _ ≤ |(1 : ℝ)| + _ := abs_add_le _ _
        _ ≤ 2 := by rw [abs_one]; linarith
  have hLip : ∀ t ∈ Ioo sv (sv + D), LipschitzOnWith _ (flatOverTiltField ψ₀ σv D sv d t) S :=
    fun t ht ↦ (hlip t ⟨ht.1.le, ht.2.le⟩ M ρ 2 0.00032 0.002 hM0 hρ0 (hE t).1 (hE t).2.1 (hE t).2.2
      (hΛ t) (hη t) S (hSden t)).1
  set φ : ℝ → ℝ := fun t ↦ dist (y₁ t) (y₂ t) with hφ
  have hφc : ContinuousOn φ (Icc sv (sv + D)) :=
    (continuous_dist.comp_continuousOn (h1c.prodMk h2c) : _)
  have hφ0 : φ sv = 0 := by simp [hφ, h10, h20]
  have hmem1 : ∀ t ∈ Icc sv (sv + D), y₁ t ∈ S :=
    fun t ht ↦ hmemS t ht _ (by rw [dist_self]; exact hρ0.le)
  have hU : ∀ τ ∈ Icc sv (sv + D), (∀ t ∈ Ioo sv τ, φ t ≤ ρ) → EqOn y₁ y₂ (Icc sv τ) := by
    intro τ hτ hclose
    have hsubI : Icc sv τ ⊆ Icc sv (sv + D) := Icc_subset_Icc le_rfl hτ.2
    have hsubO : Ioo sv τ ⊆ Ioo sv (sv + D) := fun t ht ↦ ⟨ht.1, ht.2.trans_le hτ.2⟩
    exact BoussinesqBlowup.Kit.ode_unique_of_eq_left (v := fun t x ↦
        flatOverTiltField ψ₀ σv D sv d t x)
      (s := fun _ ↦ S) (fun t ht ↦ hLip t (hsubO ht)) (h1c.mono hsubI) (h2c.mono hsubI)
      (fun t ht ↦ h1d t (hsubO ht)) (fun t ht ↦ h2d t (hsubO ht))
      (fun t ht ↦ hmem1 t ⟨ht.1.le, ht.2.le.trans hτ.2⟩)
      (fun t ht ↦ hmemS t ⟨ht.1.le, ht.2.le.trans hτ.2⟩ _ (by rw [dist_comm]; exact hclose t ht))
      (by rw [h10, h20])
  set T := {t ∈ Icc sv (sv + D) | ρ ≤ φ t} with hT
  by_cases hTe : T = ∅
  · have hclose : ∀ t ∈ Ioo sv (sv + D), φ t ≤ ρ := by
      intro t ht
      by_contra h; push Not at h
      have : t ∈ T := ⟨⟨ht.1.le, ht.2.le⟩, h.le⟩
      rw [hTe] at this; exact this
    exact fun s hs ↦ hU (sv + D) ⟨hsvD, le_rfl⟩ hclose hs
  · exfalso
    have hTne : T.Nonempty := Set.nonempty_iff_ne_empty.2 hTe
    have hTbdd : BddBelow T := ⟨sv, fun t ht ↦ ht.1.1⟩
    have hTcl : IsClosed T := by
      have : T = Icc sv (sv + D) ∩ φ ⁻¹' (Ici ρ) := by ext t; simp [hT, Set.mem_Ici]
      rw [this]; exact hφc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    set t₁ := sInf T with ht₁
    have ht₁mem : t₁ ∈ T := hTcl.csInf_mem hTne hTbdd
    have ht₁le : ∀ t ∈ T, t₁ ≤ t := fun t ht ↦ csInf_le hTbdd ht
    have hclose : ∀ t ∈ Ioo sv t₁, φ t ≤ ρ := by
      intro t ht
      by_contra h; push Not at h
      have : t ∈ T := ⟨⟨ht.1.le, ht.2.le.trans ht₁mem.1.2⟩, h.le⟩
      linarith [ht₁le t this, ht.2]
    have heq := hU t₁ ht₁mem.1 hclose ⟨ht₁mem.1.1, le_rfl⟩
    have : φ t₁ = 0 := by simp [hφ, heq]
    linarith [ht₁mem.2]

/-- Positivity of `Θ` and `V` along perturbed pre-crossing runs, and uniqueness of perturbed
over-tilt trajectories while `C > 0`. -/
theorem dressedRun_pos_unique (ψ₀ c₀ Θ₀ w : ℝ) (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w)
    (d : Dressing) (hd : d.IsC1)
    (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002) :
    (∀ R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d, ∀ s ∈ Ioc 0 R.sv, 0 <
      (R.x s).Θ ∧ 0 < (R.x s).V) ∧
    ∀ (σv D sv : ℝ) (xv : St) (y₁ y₂ : ℝ → St), IsFlatOverTiltTrajectory ψ₀ σv D sv d xv y₁ →
      IsFlatOverTiltTrajectory ψ₀ σv D sv d xv y₂ → 0 ≤ σv → 0 < D →
      (∀ s ∈ Icc sv (sv + D), 0 < (y₁ s).C) →
      ∀ s ∈ Icc sv (sv + D), y₁ s = y₂ s := by
  obtain ⟨hB, hΘ₀⟩ := hbox
  refine ⟨fun R ↦ dressedRun_pos_unique_a_aux ψ₀ c₀ Θ₀ w ⟨hB, hΘ₀⟩ d hd heps R, ?_⟩
  intro σv D sv xv y₁ y₂ h₁ h₂ hσ hD hC
  exact dressedRun_pos_unique_b_aux hd hB.ψ₀_pos hB.ψ₀_le heps hΛ hη hσ hD h₁ h₂ hC

end BoussinesqBlowup
