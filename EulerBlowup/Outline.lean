/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import EulerBlowup.Ring3D.Lit3.PotentialTheory3

public import EulerBlowup.Geometry.Ledger
public import EulerBlowup.Geometry.Statement
public import EulerBlowup.SolutionConstruction.TimeRegularity.Design
import EulerBlowup.Ring3D.Readout
import EulerBlowup.Ring3D.Rescale
import EulerBlowup.Ring3D.Uniqueness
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

-- The copyright header ends with the notice that the file is modified from fluid_lean, which
-- Mathlib's header linter does not accept after the authors line.
set_option linter.style.header false

/-!
# Outline of the proof of the ring theorem

The ring theorem `EulerBlowup.Ring.Theorem01primeStatement'` is the forced Euler blowup in
axisymmetric flows with swirl at every ring radius `r₀ > 0`, with the support clauses of the
construction. `EulerBlowup.Ring3D.theorem01prime` below proves it from the dressed landing windows
`LandingWindowsW` of the planar reduced ODE, the only numerical input of the proof.
`EulerBlowup.Num.Cert.theorem01prime` supplies the windows from the kernel-checked certificates, and
`EulerBlowup.Solution` reads the Comparator statement off it at `r₀ = 1`. This is the forced Euler
blowup of Alpöge and Buckmaster; OpenAI's unforced Euler blowup is the library `Euler`.

## How it works

The flow is an axisymmetric ring with swirl. On the meridional half-plane its swirl `Γ = r u_φ` is
transported by the flow and drives the vorticity through the torque `∂_z(Γ²) / r³`, so over a strong
background swirl it plays the temperature of the planar Boussinesq system, with the effective
buoyancy `EulerBlowup.Ring.kappaEff`. The ring tower is therefore the planar tower of
`BoussinesqBlowup` built in the half-plane around a moving centre near the ring, turned by a
steering flow, and every ring effect, from the stretching to the drift of the nodes, enters the
dressing of the planar reduced ODE.

`EulerBlowup.Ring.SolutionConstruction.ringDesignExists` builds a ring design at every radius
`r₀ ≥ 4`, with core radius `R₀ = 1` and background swirl `Gbar0 = 10⁵ r₀³ / 2`, so that the
effective buoyancy of the base is `10⁵` at every radius. `EulerBlowup.Ring.Tower.base_exists_ring`
builds the first stage from the landing windows. At a later stage,
`EulerBlowup.Ring.Tower.hfam_of_Lr` gives the stage runs over the controls, extended in time by
`EulerBlowup.Ring.Evolution.local_step` and read through the rows
`EulerBlowup.Ring.Tower.PDEIface.ofPDE`, and `EulerBlowup.Ring.Tower.theoremH_ring` selects the
landed member, with the older layers bounded by `EulerBlowup.Ring.Tower.theoremR_ring`.
`EulerBlowup.Ring.Tower.hStep_of_theoremH_ring` turns this into the step `HStepRing`,
`EulerBlowup.Ring.Tower.towerExists_ring` builds the whole tower from the first stage and the step,
and `EulerBlowup.Ring.SolutionConstruction.ringDesignOutput_of_tower` reads the design off the
tower.

`EulerBlowup.Ring3D.theorem01prime_of_design'` lifts the design to space: the velocity is the
Biot–Savart velocity of the lifted vorticity plus the swirl, the force exists because the vorticity
residual has zero moment, and the pressure comes from a Poincaré lemma. The vorticity readout makes
`∫ ‖ω‖_∞ dt` diverge (`EulerBlowup.Ring.SolutionConstruction.bkm_ring`,
`EulerBlowup.Ring3D.readout_bkm3`), and uniqueness in the Lipschitz class is an energy estimate
(`EulerBlowup.Ring3D.uniqueness_lipschitz3`). The flow is built for `r₀ ≥ 4`, and the smaller radii
follow by scaling (`EulerBlowup.Ring3D.statementAt_rescale`). The ring design is the only
hypothesis of `theorem01prime_of_design'`, and `theorem01prime` supplies it.

## The steps

The proof of `EulerBlowup.Ring3D.theorem01prime` is the ring design at every radius `r₀ ≥ 4`,
`EulerBlowup.Ring.SolutionConstruction.ringDesignExists`, followed by its lift to space,
`theorem01prime_of_design'`. It uses these step results, in this order.

`ringDesignExists` (`EulerBlowup.SolutionConstruction.TimeRegularity.Design`) builds the design at
a radius `r₀ ≥ 4` for a velocity law with the interface `EulerBlowup.Ring3D.KaxiFacts`:

1. The ingredients of the layers: `BoussinesqBlowup.Layer.profiles_exist`
   (`BoussinesqBlowup.Layer.ProfilesExist`), `EulerBlowup.Ring.Layer.correctorBumpN_exists`
   (`EulerBlowup.Layer.Stage.Layer.Fields`) and
   `EulerBlowup.Ring.SolutionConstruction.steerCutoff_exists`
   (`EulerBlowup.SolutionConstruction.TimeRegularity.Design`), on the ring with core radius
   `R₀ = 1` and background swirl `Gbar0 = 10⁵ r₀³ / 2`.
2. The first stage, from the landing windows: `EulerBlowup.Ring.Tower.base_exists_ring`
   (`EulerBlowup.Tower.BaseRun.Existence`).
3. The gauge exponents `Cr ≤ Cv ≤ Cb ≤ Cd ≤ En ≤ Cn ≤ Cε` and their analytic rows:
   `EulerBlowup.Ring.Tower.backgroundRowsRing_above` (`EulerBlowup.Evolution.PDE.BackgroundRows`)
   and `EulerBlowup.Ring.Tower.R1primeRowRing_above`
   (`EulerBlowup.Evolution.PDE.Rows.RowHypotheses`).
4. One threshold `NStar` above every threshold of the construction, and the threshold facts of
   the stages: `EulerBlowup.Ring.SolutionConstruction.ringDesignExists_raws_aux`
   (`EulerBlowup.SolutionConstruction.TimeRegularity.Thresholds`).
5. The step `EulerBlowup.Ring.Tower.HStepRing`: `EulerBlowup.Ring.Tower.hfam_of_Lr`
   (`EulerBlowup.StageStep.StageFamily.Family`) gives the stage runs over the controls, and
   `EulerBlowup.Ring.Tower.hStep_of_theoremH_ring` (`EulerBlowup.StageStep.TheoremH.Statement`)
   selects the landed member by `EulerBlowup.Ring.Tower.theoremH_ring`, with the older layers
   bounded by `EulerBlowup.Ring.Tower.theoremR_ring` (`EulerBlowup.TowerEstimates.Conclusion`).
6. The whole tower: `EulerBlowup.Ring.Tower.towerExists_ring` (`EulerBlowup.Tower.TheoremK`), from
   the first stage, the step and the rows `EulerBlowup.Ring.Tower.PDEIface.ofPDE`
   (`EulerBlowup.Evolution.PDE.Interface.StageFacts`), which are local by
   `EulerBlowup.Ring.Tower.PDEIface.ofPDE_isLocal` (`EulerBlowup.Evolution.PDE.Interface`).
7. The design read off the tower: `EulerBlowup.Ring.SolutionConstruction.thresholdsR_of_tower`
   (`EulerBlowup.SolutionConstruction.TimeRegularity.Readout.Amplitudes`) and
   `EulerBlowup.Ring.SolutionConstruction.ringDesignOutput_of_tower`
   (`EulerBlowup.SolutionConstruction.TimeRegularity.VelocityForce`).

`theorem01prime_of_design'` (this module) assembles the lift at each radius `r₀ ≥ 4`:

8. The velocity law: `EulerBlowup.Ring3D.kaxiFacts` (`EulerBlowup.Ring3D.Potential`), with the
   potential theory in space `EulerBlowup.Ring3D.Lit3.potential_theory_R3`, makes `Kaxi r₀ 0` a
   velocity law with the interface `KaxiFacts`, so the design applies to it.
9. The solution: the meridional force pair `EulerBlowup.Ring3D.polPair_exists`, from the curl
   inverse `EulerBlowup.Ring3D.force_recovery_param` (`EulerBlowup.Ring3D.Force`) of the planar
   potential theory `BoussinesqBlowup.Lit.potential_theory_R2` and the Bogovskii operator
   `BoussinesqBlowup.Lit.bogovskii_annulus_R2`, and the pressure and classical solution
   `EulerBlowup.Ring3D.designed_classical3` (`EulerBlowup.Ring3D.Assembly`).
10. The velocity and the force: `EulerBlowup.Ring3D.uR3_facts`, `EulerBlowup.Ring3D.uR3_data` and
    `EulerBlowup.Ring3D.designed_force3` (`EulerBlowup.Ring3D.Assembly`), with the supports
    `EulerBlowup.Ring3D.lift_support` (`EulerBlowup.Ring3D.Cyl.Identities`),
    `EulerBlowup.Ring3D.designed_support3` and `EulerBlowup.Ring3D.designed_force_support3`
    (`EulerBlowup.Ring3D.Readout`).
11. The readouts: `EulerBlowup.Ring3D.readout_grad3`, `EulerBlowup.Ring3D.readout_vort3` and
    `EulerBlowup.Ring3D.readout_bkm3` (`EulerBlowup.Ring3D.Readout`).
12. The Lipschitz class and uniqueness: `EulerBlowup.Ring3D.designed_bounded3` and
    `EulerBlowup.Ring3D.designed_lipschitz3` (`EulerBlowup.Ring3D.Assembly`), and
    `EulerBlowup.Ring3D.uniqueness_lipschitz3` (`EulerBlowup.Ring3D.Uniqueness`).
13. The smaller radii: `EulerBlowup.Ring3D.statementAt_iff` splits the theorem by radius, and
    `EulerBlowup.Ring3D.statementAt_rescale` (`EulerBlowup.Ring3D.Rescale`) scales the flow at
    `r₀ = 4` to every radius below 4.

## Main results

* `EulerBlowup.Ring3D.theorem01prime`: `Theorem01primeStatement'` from the dressed landing windows
  `LandingWindowsW`.
* `EulerBlowup.Ring3D.theorem01prime_of_design'`: `Theorem01primeStatement'` from a ring design
  at every radius `r₀ ≥ 4` (`RingDesignExists`).
* `EulerBlowup.Num.Cert.theorem01prime` (in `EulerBlowup.Num.Cert.FinalPrime`): the same with the
  windows proved by the kernel-checked certificates, which `EulerBlowup.Solution` reads at `r₀ = 1`.

## Layout

The directories follow the steps of the construction, in import order. The module that proves the
closing result of a step also describes the whole step in its module doc: the step's main results,
and what it takes from the earlier steps and what the later steps use. That module is named in
brackets below.

* `Outline`: the proof told step by step, and the ring theorem assembled from the steps; it also
  describes the step `Ring3D`.
* `Geometry` (`EulerBlowup.Geometry.Statement`): the ring, the meridional half-plane, the velocity
  law interface, the force ledger and the statement.
* `Steering` (`EulerBlowup.Steering.TimeRows`): the steering flow on the ring and its time rows.
* `Layer` (`EulerBlowup.Layer.Stage.Output`): one stage of the ring tower and the time rates of the
  layer.
* `TowerData` (`EulerBlowup.TowerData.Specification`): the ring tower, its state, the step and the
  specification.
* `TowerEstimates` (`EulerBlowup.TowerEstimates.Conclusion`): the older layers during a stage.
* `Evolution` (`EulerBlowup.Evolution.LocalStep`): the local step and the rows of the tower.
* `StageStep` (`EulerBlowup.StageStep.TheoremH.Statement.SelectedMember`): from one stage of the
  ring tower to the next.
* `Tower` (`EulerBlowup.Tower.TheoremK`): the base stage and the whole ring tower.
* `SolutionConstruction` (`EulerBlowup.SolutionConstruction.DesignOutput`): the designed ring
  fields and the existence of a ring design.
* `Ring3D`: the lift to space and the ring theorem at every radius.
* `Ring`: the definitions in which the theorem is stated; `Num`: the certificates; `Solution`: the
  Comparator statement.

## Implementation notes

The construction is the ring version of the planar construction of `BoussinesqBlowup`, and where the
steps correspond both libraries use the same step names: `Layer`, `TowerData`, `TowerEstimates`,
`Evolution`, `StageStep`, `Tower` and `SolutionConstruction`. Where a name was open, the name of
`BoussinesqBlowup` was taken. `Geometry`, `Steering` and `Ring3D` have no planar counterpart. The
planar steps `ReducedSystem` and `Num` have no ring step: the ring uses the planar reduced system
and its windows `LandingWindowsW` directly, and the certificates enter through
`EulerBlowup.Num.Cert.FinalPrime`. The planar step `Uniqueness` corresponds to
`EulerBlowup.Ring3D.uniqueness_lipschitz3` inside `Ring3D`.

The facts from the literature are theorems of the library, and the modules that import their
proofs use them where they are needed: `EulerBlowup.Ring3D.Force` uses
`BoussinesqBlowup.Lit.potential_theory_R2` and `BoussinesqBlowup.Lit.bogovskii_annulus_R2`, and
`EulerBlowup.Ring3D.Assembly`, `EulerBlowup.Ring3D.Readout`, `EulerBlowup.Ring3D.Uniqueness.Leray`
and this module use `EulerBlowup.Ring3D.Lit3.potential_theory_R3`. So the lift to space
has the ring design as its only hypothesis. `EulerBlowup.Ring3D.Potential` and
`EulerBlowup.Ring3D.Potential.BiotSavart` keep the hypothesis `PotentialTheoryR3` in their
statements, because its proof `EulerBlowup.Ring3D.Lit3.PotentialTheory3` is built on them.

Each step is a directory, described in the module named in the layout above; imports go from
earlier to later steps only. The declarations keep the namespaces
`EulerBlowup.Ring`, `EulerBlowup.Ring.ReducedSystem`, `EulerBlowup.Ring.Layer`,
`EulerBlowup.Ring.Tower`, `EulerBlowup.Ring.Evolution`, `EulerBlowup.Ring.SolutionConstruction` and
`EulerBlowup.Ring3D`, which do not follow the step directories. `EulerBlowup.Ring` holds the
definitions in which the theorem is stated, and `EulerBlowup.Num.Cert.FinalPrime` describes the
certificates and the libraries the proof uses.

## The step: the ring theorem in space

The last step of the ring construction lifts a ring design on the meridional half-plane to a flow in
space. This module assembles these results into the ring theorem
`EulerBlowup.Ring.Theorem01primeStatement'` at every radius.

### Main results of the step

* `EulerBlowup.Ring3D.kaxiFacts`: the meridional velocity law `EulerBlowup.Ring3D.Kaxi`, the
  Biot–Savart velocity of the azimuthal lift read back in the half-plane, satisfies the interface
  `KaxiFacts`.
* `EulerBlowup.Ring3D.uniqueness_lipschitz3`: two flows in `InLipschitzClass3` on `[0, T']` with the
  same continuous force and the same initial value agree on `[0, T']`.
* `EulerBlowup.Ring3D.statementAt_rescale`: the ring theorem at one positive radius gives it at any
  other positive radius, by scaling.
* `EulerBlowup.Ring3D.Lit3.potential_theory_R3`: the three facts of potential theory in `R^3` that
  the lift uses.

### How the step works

The tower needs a core of radius at least 1, the scale of the planar construction, and at most a
quarter of the ring radius, so this works only for `r₀ ≥ 4`
(`EulerBlowup.Ring.RingGeom.four_le_r₀`). `statementAt_iff` splits the theorem by radius, and every
smaller radius takes the flow at `r₀ = 4` rescaled by `statementAt_rescale`.

### Earlier and later steps

The modules of `EulerBlowup/Ring3D/` take the statement and the interface `KaxiFacts` from
`EulerBlowup/Geometry/`, `RingDesignOutput` and `RingDesignExists` from
`EulerBlowup/SolutionConstruction/`, the definitions of the statement from `EulerBlowup.Ring`, and
the planar potential theory and the Bogovskii operator on an annulus from `BoussinesqBlowup.Lit`,
which `force_recovery` uses. This module holds the final proof `theorem01prime_of_design'` and
applies it to the ring design of `EulerBlowup/SolutionConstruction/`.

## References

* D. Córdoba and L. Martínez-Zoroa, *Blow-up for the incompressible 3D-Euler equations with uniform
  C^{1,1/2-ε} ∩ L² force*, [arXiv:2309.08495v1](https://arxiv.org/abs/2309.08495v1).
  Theorem 1.1, forced Euler blowup in `R^3` with `∫₀ᵗ ‖∇u‖_∞ ds → ∞`, and Section 1.2, the ideas
  of the proof: a big scale layer makes the flow hyperbolic at the origin, a small scale layer
  grows on it, and the gluing is repeated infinitely often.
* D. Córdoba and L. Martínez-Zoroa, *Finite time singularities of smooth solutions for the 2D
  incompressible porous media (IPM) equation with a smooth source*,
  [arXiv:2410.22920v3](https://arxiv.org/abs/2410.22920v3). Section 1.2, the ideas of the proof:
  layers of very different scales, each growing on the background of the one before (1.2.1), and
  local approximations of the velocity of an oscillating layer (1.2.2).
* D. Córdoba, A. Laín-Sanclemente and L. Martínez-Zoroa, *Finite-time singularity via multi-layer
  degenerate pendula for the 2D Boussinesq equation with uniform C^{1,√(4/3)-1-ε} ∩ L² force*,
  Adv. Math. 480 (2025), Part A, article 110480,
  [doi:10.1016/j.aim.2025.110480](https://doi.org/10.1016/j.aim.2025.110480). The Boussinesq
  construction of the same program, with a force of finite smoothness.
* L. Alpöge, T. Buckmaster and M. P. Coiculescu, *Extending the Córdoba–Martínez-Zoroa IPM blow-up
  to uniformly space-time smooth forcing*, [arXiv:2609.16470v1](https://arxiv.org/abs/2609.16470v1).
  Section 1.1, where Alpöge and Buckmaster announce the forced Euler blowup within axisymmetric
  flows with swirl, with a force that stays smooth up to the singular time, and its Lean proof.
* J. T. Beale, T. Kato and A. Majda, *Remarks on the breakdown of smooth solutions for the 3-D Euler
  equations*, Comm. Math. Phys. 94 (1984), no. 1, 61–66,
  [doi:10.1007/BF01212349](https://doi.org/10.1007/BF01212349). The criterion that the maximum
  norm of the vorticity controls the breakdown of smooth solutions; the proof here does not use it.
-/

public section

noncomputable section

open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring3D

/-- The ring theorem `Theorem01primeStatement'` from a ring design for every radius `r₀ ≥ 4`. The
flow at a radius below 4 is the rescaled flow at radius 4. -/
theorem theorem01prime_of_design' (hRD : RingDesignExists) :
    EulerBlowup.Ring.Theorem01primeStatement' := by
  have hAt : ∀ r₀ : ℝ, 4 ≤ r₀ → StatementAt r₀ := by
    intro r₀ h4
    have hr₀ : 0 < r₀ := lt_of_lt_of_le (by norm_num) h4
    unfold StatementAt
    -- The Biot–Savart law satisfies the velocity interface, so the design applies.
    have hK : KaxiFacts r₀ (Kaxi r₀ 0) := kaxiFacts Lit3.potential_theory_R3 r₀ 0 hr₀
    obtain ⟨D⟩ := hRD r₀ h4 (Kaxi r₀ 0) hK
    -- Recover the meridional force, then the pressure and the classical Euler solution.
    obtain ⟨F₁, F₂, hF⟩ := polPair_exists D
    obtain ⟨p, hsol⟩ := designed_classical3 D hF
    -- Transfer the velocity and initial-data clauses of the ring design to space.
    have hu := uR3_facts D
    obtain ⟨hu0eq, -, hu0cpt, hu0vanish, hu0swirl⟩ := uR3_data D
    -- The lifted support gives the initial torus support in physical coordinates.
    have hu0torus : ∀ x, D.R₀ ^ 2 < (cylR x - r₀) ^ 2 + (x 2) ^ 2 → uR3 D 0 x = 0 := by
      intro x hx
      rw [hu0eq]
      have hR₀lt : D.R₀ < r₀ := by linarith [D.R₀_lt, D.R₀_pos]
      have hS := (lift_support r₀ 0 D.R₀ hR₀lt (D.Gam 0) (D.supp_Gam 0 ⟨le_rfl, D.T_pos⟩)).2.2.2.1
      refine image_eq_zero_of_notMem_tsupport fun hm ↦ ?_
      have hm' := hS hm
      simp only [solidTorus, mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right] at hm'
      have h0 : merid r₀ 0 x 0 = x 2 - 0 := by simp [merid, e]
      have h1 : merid r₀ 0 x 1 = cylR x - r₀ := by simp [merid, e]
      have hsq : ‖merid r₀ 0 x‖ ^ 2 = (merid r₀ 0 x 0) ^ 2 + (merid r₀ 0 x 1) ^ 2 :=
        BoussinesqBlowup.normSq_coord _
      rw [h0, h1, sub_zero] at hsq
      have h2 : ‖merid r₀ 0 x‖ ^ 2 ≤ D.R₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hm' 2
      linarith
    -- The force is smooth, axisymmetric and zero near the axis.
    obtain ⟨hSF, hfaxi, δ, hδ, hfzero⟩ := designed_force3 D hF
    -- The gradient and vorticity readouts follow the growing staircase.
    have hgrad := readout_grad3 D
    obtain ⟨-, hvort⟩ := readout_vort3 D
    have htend := Staircase.tendsto_A_stage D.S
    -- The vorticity integral diverges, while the velocity remains bounded and Lipschitz.
    have hbkm := readout_bkm3 D
    obtain ⟨M, hM⟩ := designed_bounded3 D
    have hlip := designed_lipschitz3 D p hsol
    -- Enlarge the design supports to the fixed radii in the theorem statement.
    have hRc : D.R₀ ^ 2 ≤ (r₀ / 4 + r₀ / 10 ^ 7) ^ 2 := pow_le_pow_left₀ D.R₀_pos.le D.R₀_le 2
    have hRf : (2 * ((D.R₀ + r₀ / 2) / 2)) ^ 2 ≤ (3 * r₀ / 4 + r₀ / 10 ^ 7) ^ 2 :=
      pow_le_pow_left₀ (by linarith [D.R₀_pos]) (by linarith [D.R₀_le]) 2
    have hu0torus' : ∀ x, (r₀ / 4 + r₀ / 10 ^ 7) ^ 2 < (cylR x - r₀) ^ 2 + (x 2) ^ 2 →
        uR3 D 0 x = 0 :=
      fun x hx ↦ hu0torus x (lt_of_le_of_lt hRc hx)
    -- The later-time velocity and forcing retain the prescribed torus supports.
    have hsup : ∀ t ∈ Ico 0 D.T, ∀ x, (r₀ / 4 + r₀ / 10 ^ 7) ^ 2 < (cylR x - r₀) ^ 2 + (x 2) ^ 2 →
        angMom (uR3 D t) x = 0 ∧ curl3 (uR3 D t) x = 0 :=
      fun t ht x hx ↦ designed_support3 D t ht x (lt_of_le_of_lt hRc hx)
    have hfsup : ∀ t ∈ Ico 0 D.T, ∀ x, (3 * r₀ / 4 + r₀ / 10 ^ 7) ^ 2 <
        (cylR x - r₀) ^ 2 + (x 2) ^ 2 →
        fR3 D F₁ F₂ t x = 0 :=
      fun t ht x hx ↦ designed_force_support3 D hF t ht x (lt_of_le_of_lt hRf hx)
    have hgrad' : ∀ τ ∈ Ico 0 D.T, ∃ x : R3, (cylR x - r₀) ^ 2 + (x 2) ^ 2 ≤
        (r₀ / 4 + r₀ / 10 ^ 7) ^ 2 ∧
        D.S.A (D.S.stage τ) / 2 ≤ ‖fderiv ℝ (angMom (uR3 D τ)) x‖ := fun τ hτ ↦ by
      obtain ⟨x, hx, h⟩ := hgrad τ hτ
      exact ⟨x, hx.trans hRc, h⟩
    have hvort' : ∀ τ ∈ Ico 0 D.T, ∃ x : R3, (cylR x - r₀) ^ 2 + (x 2) ^ 2 ≤
        (r₀ / 4 + r₀ / 10 ^ 7) ^ 2 ∧
        D.S.A (D.S.stage τ) / (2 * r₀) ≤ ‖curl3 (uR3 D τ) x‖ := fun τ hτ ↦ by
      obtain ⟨x, hx, h⟩ := hvort τ hτ
      exact ⟨x, hx.trans hRc, h⟩
    set u : ℝ → R3 → R3 := uR3 D with hu_def
    set f : ℝ → R3 → R3 := fR3 D F₁ F₂ with hf_def
    clear_value u f
    -- Smooth forcing on the open horizon is continuous on every shorter closed slab.
    have hfsm : ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ f z.1 z.2) (Ico 0 D.T ×ˢ univ) :=
      contDiffOn_euclidean.2 fun i ↦ (hSF i).smooth
    have hsubT : ∀ T' < D.T, Icc 0 T' ×ˢ (univ : Set R3) ⊆ Ico 0 D.T ×ˢ univ :=
      fun T' hT' ↦ prod_mono (Icc_subset_Ico_right hT') subset_rfl
    have hfc : ∀ T' < D.T, ContinuousOn (fun z : ℝ × R3 ↦ f z.1 z.2) (Icc 0 T' ×ˢ univ) :=
      fun T' hT' ↦ hfsm.continuousOn.mono (hsubT T' hT')
    refine ⟨D.T, D.T_pos, D.S, u, f, p, hsol, fun t ht ↦ (hu.2 t ht).2.2.2, hu0cpt, hu0vanish,
        hu0torus', hsup,
      hu0swirl, hSF, ⟨δ, hδ, hfzero⟩, hfaxi, hfsup, fun τ hτ ↦ hgrad' τ hτ, fun τ hτ ↦
        hvort' τ hτ, htend, hbkm,
      ⟨M, hM⟩, hlip, ?_⟩
    -- Uniqueness compares each shorter slab with the constructed Lipschitz flow.
    · intro T' hT' hT'0 u' h' h0
      exact uniqueness_lipschitz3 T' hT'0 (u) u' (f) (hfc T' hT')
        (hlip T' hT' hT'0) h' h0
  -- Rescale the radius-four flow to every smaller positive ring radius.
  rw [statementAt_iff]
  intro r₀ hr₀
  by_cases h4 : 4 ≤ r₀
  · exact hAt r₀ h4
  · exact statementAt_rescale (by norm_num : (0 : ℝ) < 4) hr₀ (hAt 4 le_rfl)

/-- The ring theorem from the dressed landing windows `LandingWindowsW` of the planar reduced ODE,
the only numerical input of the Euler proof. -/
theorem theorem01prime (hW : LandingWindowsW) : EulerBlowup.Ring.Theorem01primeStatement' :=
  theorem01prime_of_design' (EulerBlowup.Ring.SolutionConstruction.ringDesignExists hW)

end Ring3D
end EulerBlowup
