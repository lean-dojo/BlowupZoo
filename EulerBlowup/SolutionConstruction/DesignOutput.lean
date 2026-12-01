/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import EulerBlowup.Ring
public import EulerBlowup.Geometry.Merid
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
# The ring design output

`RingDesignOutput r₀ K` is what the ring tower delivers for one ring radius `r₀` and one velocity
law `K`: a staircase of heights over stage times increasing to `T`, a swirl `Gam` and a vorticity
`om` on the meridional half-plane supported in the core disc of radius `R₀`, the two residuals of
the ring equations as smooth forces, the swirl and vorticity readouts, and minorants of the
vorticity readout `A / (2 r₀)` with arbitrarily large time integrals before `T` (`bkm`). The ring
radius of an output is positive (`RingDesignOutput.r₀_pos`).
`RingDesignExists` asks for one for every `r₀ ≥ 4` and every law with `KaxiFacts`. The rest of
`Ring3D` lifts such an output to a flow in space without looking inside the tower again.

## The step: the designed ring fields

The ninth step turns the ring tower into the designed swirl and vorticity on the half-plane with
their forces, bounds and readouts, and proves that a ring design exists.

### Main definitions of the step

* `EulerBlowup.Ring3D.RingDesignOutput`: the output of the ring tower at radius `r₀` for the
  velocity law `K`: the designed swirl and vorticity on the half-plane with their supports, residual
  forces, bounds and readouts.
* `EulerBlowup.Ring3D.RingDesignExists`: a ring design exists for every radius `r₀ ≥ 4` and every
  velocity law `K` with `KaxiFacts r₀ K`.

### Main results of the step

* `EulerBlowup.Ring.SolutionConstruction.ringDesignExists`: a ring design exists, given the landing
  windows `LandingWindowsW`.
* `EulerBlowup.Ring.SolutionConstruction.ringDesignOutput_of_tower`: the ring tower yields a
  `RingDesignOutput` whose time, swirl and vorticity are `Tstar` and the designed fields.
* `EulerBlowup.Ring.SolutionConstruction.thresholdsR_of_tower`: the tower satisfies the thresholds
  `ThresholdsR`.
* `EulerBlowup.Ring.SolutionConstruction.designed_residual_smooth_force`: the designed forces are
  jointly smooth and supported in the disc of radius `R₀ + 10⁻⁷ r₀`.
* `EulerBlowup.Ring.SolutionConstruction.bkm_ring`: the integral of a minorant of the staircase
  amplitude `A / (2 r₀)` over `[0, T']`, `T' < Tstar`, exceeds any bound.

### How the step works

The designed swirl is the background swirl plus every layer, and the designed vorticity is the
steering vorticity plus every layer. `ringDesignExists` takes the core radius `R₀ = 1`, the
profiles, a corrector bump, the steering cutoff and the background swirl `Gbar0 = 10⁵ r₀³ / 2`, so
that the effective buoyancy `kapC = 2 Gbar0 / r₀³` is `10⁵` at every radius.
`EulerBlowup.Ring.Tower.base_exists_ring` builds the first stage; the gauges and the threshold
`NStar` are chosen for the row bounds, the node bounds and the threshold hypotheses;
`EulerBlowup.Ring.Tower.hStep_of_theoremH_ring` gives the step and
`EulerBlowup.Ring.Tower.towerExists_ring` the tower, and `ringDesignOutput_of_tower` reads the
design off it.

`EulerBlowup/SolutionConstruction/LayerRows/` and `EulerBlowup/SolutionConstruction/FanRing/` bound
the time rows of the layers and the fan of the centre velocity,
`EulerBlowup.SolutionConstruction.ForceSum` and `EulerBlowup.SolutionConstruction.RowConstants` the
force of the tower in `C^k`, and `EulerBlowup/SolutionConstruction/TimeRegularity/` the time
regularity of the designed fields by induction on the order, the readouts and the divergent readout
integral. `EulerBlowup.SolutionConstruction.DesignOutput` holds `RingDesignOutput` and
`RingDesignExists`.

### Earlier and later steps

SolutionConstruction takes the time rows of the steering flow and of the layers from
`EulerBlowup/Steering/` and `EulerBlowup/Layer/`, the interface rows from `EulerBlowup/Evolution/`,
the next state and the kinematic records from `EulerBlowup/StageStep/`, and the base stage and the
tower from `EulerBlowup/Tower/`. `EulerBlowup/Ring3D/` lifts `RingDesignOutput` to space.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring3D

/-- The output of the ring tower at radius `r₀` for the velocity law `K`: the designed swirl and
vorticity on the half-plane with their supports, residual forces, bounds and readouts. -/
structure RingDesignOutput (r₀ : ℝ) (K : (R2 → ℝ) → (R2 → R2)) where
  /-- The blowup time. -/
  T : ℝ
  /-- The blowup time is positive. -/
  T_pos : 0 < T
  /-- The radius of the core disc that carries the swirl and the vorticity. -/
  R₀ : ℝ
  /-- The core radius is positive. -/
  R₀_pos : 0 < R₀
  /-- The core radius is below half the ring radius. -/
  R₀_lt : R₀ < r₀ / 2
  /-- The core radius is at most `r₀ / 4 + r₀ / 10^7`, the torus radius of the ring statement. -/
  R₀_le : R₀ ≤ r₀ / 4 + r₀ / 10 ^ 7
  /-- The staircase of heights `A_k` over the stage times. -/
  S : Staircase T
  /-- The designed swirl on the half-plane. -/
  Gam : ℝ → R2 → ℝ
  /-- The designed meridional vorticity on the half-plane. -/
  om : ℝ → R2 → ℝ
  /-- The swirl is smooth jointly in `(t, x)` on `[0, T) × R2`. -/
  smooth_Gam : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Gam z.1 z.2) (Ico 0 T ×ˢ univ)
  /-- The vorticity is smooth jointly in `(t, x)` on `[0, T) × R2`. -/
  smooth_om : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ om z.1 z.2) (Ico 0 T ×ˢ univ)
  /-- At each time the swirl is supported in the core disc. -/
  supp_Gam : ∀ t ∈ Ico 0 T, tsupport (Gam t) ⊆ closedBall (0 : R2) R₀
  /-- At each time the vorticity is supported in the core disc. -/
  supp_om : ∀ t ∈ Ico 0 T, tsupport (om t) ⊆ closedBall (0 : R2) R₀
  /-- The vorticity has integral zero at every time. -/
  moment : ∀ t ∈ Ico 0 T, ∫ x, om t x = 0
  /-- The vorticity vanishes at time 0, so the initial flow is a pure rotation about the axis. -/
  rest : ∀ x, om 0 x = 0
  /-- The initial swirl is nonzero somewhere in the half-plane. -/
  swirl : ∃ x ∈ halfPlane r₀, Gam 0 x ≠ 0
  /-- The swirl residual `resGam` is a smooth force. -/
  force_Gam : SmoothForce T (fun z : ℝ × R2 ↦ resGam K Gam om z.1 z.2)
  /-- The vorticity residual `resOm` is a smooth force. -/
  force_om : SmoothForce T (fun z : ℝ × R2 ↦ resOm r₀ K Gam om z.1 z.2)
  /-- The swirl stays within a fixed distance of its initial value. -/
  Gam_bdd : ∃ M : ℝ, ∀ t ∈ Ico 0 T, ∀ x, |Gam t x - Gam 0 x| ≤ M
  /-- The meridional velocity `K ω` is bounded on the half-plane, uniformly in time. -/
  vel_bdd : ∃ M : ℝ, ∀ t ∈ Ico 0 T, ∀ x ∈ halfPlane r₀, ‖K (om t) x‖ ≤ M
  /-- Swirl readout: at each time there is a point of the core with `|∇Γ| ≥ A / 2`, where `A` is the
  height of the current stage. -/
  readout_grad : ∀ τ ∈ Ico 0 T, ∃ x, ‖x‖ ≤ R₀ ∧ S.A (S.stage τ) / 2 ≤ ‖fderiv ℝ (Gam τ) x‖
  /-- The node of the layer being built at each time. -/
  xc : ℝ → R2
  /-- The offset from the node to the second readout point, half a wavelength away. -/
  xt : ℝ → R2
  /-- Both readout points lie in the core disc. -/
  xc_mem : ∀ τ ∈ Ico 0 T, ‖xc τ‖ ≤ R₀ ∧ ‖xc τ + xt τ‖ ≤ R₀
  /-- Vorticity readout: `A / (2 r₀)` is at most the larger of `|∇Γ| / r` at the two readout
  points. -/
  readout_vort : ∀ τ ∈ Ico 0 T, S.A (S.stage τ) / (2 * r₀) ≤
    max (Real.sqrt ((pd 0 (Gam τ) (xc τ)) ^ 2 + (pd 1 (Gam τ) (xc τ)) ^ 2) / rr r₀ (xc τ))
      (Real.sqrt ((pd 0 (Gam τ) (xc τ + xt τ)) ^ 2 +
        (pd 1 (Gam τ) (xc τ + xt τ)) ^ 2) / rr r₀ (xc τ + xt τ))
  /-- For every `M` some nonnegative integrable `g ≤ A / (2 r₀)` on an interval `[0, T']` with
  `T' < T` has integral at least `M`. -/
  bkm : ∀ M : ℝ, ∃ T' ∈ Ico 0 T, ∃ g : ℝ → ℝ,
    (∀ τ ∈ Icc 0 T', 0 ≤ g τ ∧ g τ ≤ S.A (S.stage τ) / (2 * r₀)) ∧
    IntervalIntegrable g volume 0 T' ∧ M ≤ ∫ τ in (0 : ℝ)..T', g τ

/-- The ring radius of a ring design is positive, since the core radius `R₀` is positive and
below `r₀ / 2`. -/
theorem RingDesignOutput.r₀_pos {r₀ : ℝ} {K : (R2 → ℝ) → (R2 → R2)}
    (D : RingDesignOutput r₀ K) : 0 < r₀ := by
  linarith [D.R₀_pos, D.R₀_lt]

/-- A ring design exists for every radius `r₀ ≥ 4` and every velocity law `K` with
`KaxiFacts r₀ K`. -/
@[expose]
def RingDesignExists : Prop := ∀ r₀ : ℝ, 4 ≤ r₀ → ∀ K : (R2 → ℝ) → (R2 → R2), KaxiFacts r₀ K →
    Nonempty (RingDesignOutput r₀ K)

end Ring3D
end EulerBlowup
