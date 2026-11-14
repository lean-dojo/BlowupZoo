/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.DesignedResidual

public import BoussinesqBlowup.Original.Num.Final
public import BoussinesqBlowup.Original.Num.FlatStepTableData
public import BoussinesqBlowup.Original.Layer.ProfilesExist
public import BoussinesqBlowup.Original.Layer.RecipeKinExists
public import BoussinesqBlowup.Original.Layer.Regularity.RawCongr
public import BoussinesqBlowup.Original.Layer.Regularity.RecipeTimeSmooth
public import BoussinesqBlowup.Original.Layer.TimeRates.Force.Total
public import BoussinesqBlowup.Original.SolutionConstruction.DesignedSolution
import BoussinesqBlowup.Original.Lit.PotentialTheory
import BoussinesqBlowup.Original.Lit.BogovskiiAnnulus
public import BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.DesignedResidual.UniformRows
import BoussinesqBlowup.Original.Tower.BaseRun.Exists
import BoussinesqBlowup.Original.TowerEstimates.PDE
import BoussinesqBlowup.Original.Uniqueness.LipschitzSolutions
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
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
import Mathlib.Tactic.Basify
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
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

-- The copyright header ends with the notice that the file is modified from fluid_lean, which
-- Mathlib's header linter does not accept after the authors line.
set_option linter.style.header false

/-!
# Outline of the proof of the planar Boussinesq blowup

The blowup theorem `GradientBlowup` (`BoussinesqBlowup.Main`) gives, for every buoyancy constant
`κ > 0`, a classical solution of the forced Boussinesq system in the plane with odd, compactly
supported data and smooth forces whose temperature gradient becomes unbounded at a finite time
`T` while the temperature stays bounded and the vorticity becomes unbounded, and which is unique in
the Lipschitz class `InLipschitzClass` before `T`. This module proves it from the steps of the
construction, in order: `BoussinesqBlowup.Num.gradientBlowup_of_certs` proves it from the interval
certificates, and `BoussinesqBlowup.Num.Cert.gradientBlowup` applies that theorem to the
certificate data.

## How it works

The construction is Alpöge and Buckmaster's, and it follows the multiscale program of Córdoba and
Martínez-Zoroa. The temperature is a sum of layers of rapidly increasing frequency, and each new
layer, planted at the origin, grows on the nearly linear background that the earlier layers leave
there. In a stage a stirring motion tilts the parent layer, the parent's shear turns the child until
its stripes are horizontal, and the child is parked and becomes the background of the next stage.
The parked gradients form a staircase that climbs so fast that infinitely many stages fit before a
finite time. The motion of one stage at the origin is a system of ordinary differential equations,
the stage equation, and the construction reads only a few window bounds on its solutions
(`LandingWindowsODE`); these are proved by kernel-checked interval certificates. Each layer is built
by a recipe from its profiles and its kinematics, with explicit bounds above frequency thresholds.
The tower records all layers and the schedule of the stages, the analytic rows bound its
backgrounds, and the tower equation, a Volterra equation for the state of all layers, gives local
solutions of a stage. Theorem H runs one stage: among the runs of the stage, one for every hump
length, it selects the one at which the child parks. Starting from the base stage, Theorem K applies
Theorem H once per stage and glues the stages into an infinite tower. The designed temperature and
velocity are the sums of its layers plus the stirrer; their residual is a smooth force, and the
readouts at the parking times give the blowup. Uniqueness in the Lipschitz class is an energy
estimate for the difference of two solutions. Finally `boussinesq_rescale` passes from `κ = 10^5` to
every `κ > 0`.

## The steps

The proof of `BoussinesqBlowup.Num.gradientBlowup_of_certs` uses these step results, in this
order.

1. The windows from the certificates: `BoussinesqBlowup.Num.landingWindowsODE_of_certs`
   (`BoussinesqBlowup.Num.Final`) proves `BoussinesqBlowup.LandingWindowsODE` from a sound table
   of the smooth step and checked tube certificates, through the tube invariance
   `BoussinesqBlowup.Num.tube_invariant_piece`.
2. The two forms of the windows that the construction reads:
   `BoussinesqBlowup.landingWindowsW_of_ODE` and `BoussinesqBlowup.flatWindowsUndressed_of_ODE`
   (`BoussinesqBlowup.ReducedSystem.LandingWindows.Basic`), in `BoussinesqBlowup.theorem01''`.
3. The literature propositions: `BoussinesqBlowup.Lit.bogovskii_annulus_R2`
   (`BoussinesqBlowup.Lit.BogovskiiAnnulus`) and `BoussinesqBlowup.Lit.potential_theory_R2`
   (`BoussinesqBlowup.Lit.PotentialTheory`), in `BoussinesqBlowup.theorem01'`.
4. The profiles of the layers: `BoussinesqBlowup.Layer.profiles_exist`
   (`BoussinesqBlowup.Layer.ProfilesExist`).
5. The base stage, for all gauges above a constant: `BoussinesqBlowup.Tower.base_exists`
   (`BoussinesqBlowup.Tower.BaseRun.Exists`).
6. The analytic rows for suitable gauges `Cg`, `Cε` and a row threshold `Nrow`:
   `BoussinesqBlowup.TowerEstimates.pde_rows_discharge` (`BoussinesqBlowup.TowerEstimates.PDE`).
7. One threshold `NStar` above the eleven frequency thresholds, with the cross shear row:
   `BoussinesqBlowup.exists_threshold` (this module), from
   `BoussinesqBlowup.Layer.structuredShearTimeRows` and `BoussinesqBlowup.Layer.nthrCross_spec`.
8. Theorem K, the infinite tower at `κ = 10^5` (`BoussinesqBlowup.abs_log_1e5_le`, this module):
   `BoussinesqBlowup.Tower.towerExists` (`BoussinesqBlowup.Tower.TheoremK`). It applies Theorem H,
   `BoussinesqBlowup.Tower.theoremH` (`BoussinesqBlowup.StageStep.TheoremH.Statement`), once per
   stage; Theorem H runs a stage by the tower equation of `BoussinesqBlowup/Evolution/`.
9. The velocity force: `BoussinesqBlowup.SolutionConstruction.exists_velocity_force`
   (`BoussinesqBlowup.SolutionConstruction.TimeRegularity.DesignedResidual`).
10. The designed solution: `BoussinesqBlowup.designed_pair_solves`
    (`BoussinesqBlowup.SolutionConstruction.DesignedSolution`).
11. The readouts: `BoussinesqBlowup.SolutionConstruction.staircase_facts`,
    `BoussinesqBlowup.SolutionConstruction.StaircaseFacts.Tstar_pos` and
    `BoussinesqBlowup.SolutionConstruction.readout_grad`
    (`BoussinesqBlowup.SolutionConstruction.Readout.Gradient`),
    `BoussinesqBlowup.SolutionConstruction.theta_bounded`
    (`BoussinesqBlowup.SolutionConstruction.ForceSum`) and
    `BoussinesqBlowup.SolutionConstruction.readout_vorticity`
    (`BoussinesqBlowup.SolutionConstruction.Readout`).
12. Uniqueness in the Lipschitz class:
    `BoussinesqBlowup.SolutionConstruction.uniqueness_lipschitz_of_smoothForce`
    (`BoussinesqBlowup.Uniqueness.LipschitzSolutions`).
13. Every buoyancy constant: `BoussinesqBlowup.boussinesq_rescale`
    (`BoussinesqBlowup.SolutionConstruction.DesignedSolution`), in
    `BoussinesqBlowup.gradientBlowup_of_windows`.

The steps 4 to 12 are the proof of `BoussinesqBlowup.gradientBlowupAt_of_windows`. The reduced
system (`BoussinesqBlowup/ReducedSystem/`) and the tower data (`BoussinesqBlowup/TowerData/`) are
the objects that these steps state their results about.

## Main results

* `BoussinesqBlowup.gradientBlowupAt_of_windows`: the body `GradientBlowupAt` of the statement at
  `κ = 10^5`, from the literature propositions `BogovskiiAnnulusR2` and `PotentialTheoryR2` and the
  windows, combining the steps in order.
* `BoussinesqBlowup.gradientBlowup_of_windows`, `BoussinesqBlowup.theorem01'` and
  `BoussinesqBlowup.theorem01''`: `GradientBlowup` from the literature propositions and the
  windows, from the windows alone, and from `LandingWindowsODE`.
* `BoussinesqBlowup.Num.gradientBlowup_of_certs`: `GradientBlowup` from the certificates.
* `BoussinesqBlowup.exists_threshold` and `BoussinesqBlowup.abs_log_1e5_le`: the steps 7 and 8
  that this module proves, the threshold of the construction and the range of the buoyancy
  constant.
* `BoussinesqBlowup.Num.Cert.gradientBlowup`: `GradientBlowup`, from the certificate data, by
  `BoussinesqBlowup.Num.gradientBlowup_of_certs` (in `BoussinesqBlowup.Num.Cert.Final01`).
* `boussinesq_smooth_force_blowup`: the statement of the Comparator challenge
  `ComparatorChallenges/BoussinesqBlowup.lean`, read off `BoussinesqBlowup.Num.Cert.gradientBlowup`
  in `BoussinesqBlowup.Solution`.

## Layout

The directories follow the steps of the proof, in order. The module that proves the closing result
of a step also describes the whole step in its module doc: the step's main results, how they are
proved and its place in the proof. That module is named in brackets below.

* `Main`: the statement `GradientBlowup` and the objects it is stated with.
* `Outline`: the proof told step by step, and the theorem assembled from the steps.
* `ReducedSystem` (`BoussinesqBlowup.ReducedSystem.LandingWindows.Basic`): the stage equation, its
  runs and comparison bounds, the flat interface, and the window bounds `LandingWindows` with their
  estimates `WindowEstimates`.
* `Num` (`BoussinesqBlowup.Num.Final`): the interval certificates of the window bounds; the
  generated certificate data are in `Num/Cert`.
* `Layer` (`BoussinesqBlowup.Layer.Stage.StageProposition`): one layer, its profiles, recipe and
  kinematics, its estimates above the frequency thresholds, and the time regularity of the recipe
  (`Layer/Regularity`).
* `TowerData` (`BoussinesqBlowup.TowerData.State`): the record of a tower, its state at a stage,
  the schedule, the thresholds, the analytic rows, the stage runs, the ledger and the escalation
  rule.
* `TowerEstimates` (`BoussinesqBlowup.TowerEstimates.PDE`): the analytic rows and Theorem R.
* `Evolution` (`BoussinesqBlowup.Evolution.LocalStep`): the tower equation as a Volterra equation
  and the local step.
* `StageStep` (`BoussinesqBlowup.StageStep.TheoremH.Statement`): Theorem H, one stage of the
  construction.
* `Tower` (`BoussinesqBlowup.Tower.TheoremK`): the base stage and Theorem K, the infinite tower.
* `Uniqueness` (`BoussinesqBlowup.Uniqueness.LipschitzSolutions`): uniqueness in the Lipschitz
  class.
* `SolutionConstruction` (`BoussinesqBlowup.SolutionConstruction.DesignedSolution`): the designed
  solution, its force, the readouts and the rescaling of the buoyancy constant.

Background:

* `Analysis`: `C^k` norms, Taylor expansions, parity, polynomial transport, presentations, and the
  calculus of families of fields along a path.
* `Kit`: ordinary differential and Volterra equations, continuity arguments and gluing, linear
  propagators, derivative bounds from mixed bounds or with a weight, parameter integrals, and a
  global `C^k` bound for the Biot-Savart law.
* `Hypotheses`: the literature propositions `BoussinesqBlowup.PotentialTheoryR2` and
  `BoussinesqBlowup.BogovskiiAnnulusR2`, the planar Biot-Savart law and the kernel of the Leray
  projection.
* `Lit`: the proofs of the literature propositions, `BoussinesqBlowup.Lit.potential_theory_R2`
  and `BoussinesqBlowup.Lit.bogovskii_annulus_R2`, with the Calderón-Zygmund and Schauder theory
  they use.
* `CurlInversion`: inverting the curl with compact support.
* `Fan` and `Frame`: the gap equation of a fan of plane-wave layers, and the quarter turn and the
  turning frame of a child layer.
* `Basic`, `Elementary`, `Reduced` and `OverTiltProfile`: elementary facts about the objects of the
  statement, elementary real bounds, the reduced stage equation and the hump profile.
* `Solution`: the solution of the Comparator challenge.

## Implementation notes

The literature propositions are proved in `BoussinesqBlowup.Lit` (`Lit.bogovskii_annulus_R2`,
`Lit.potential_theory_R2`). The modules of the steps import these proofs and use them, so their
results do not take the propositions as hypotheses. The propositions are hypotheses only in the
modules that the proofs import (the Biot-Savart law and the kernel of the Leray projection in
`BoussinesqBlowup.Hypotheses`, and `BoussinesqBlowup.CurlInversion`), in the global Biot-Savart
bound `Kit.biotSavart_cnorm_global`, in the premise `PotentialTheoryR2 →` inside the threshold
statements of the layer estimates and the rows of the tower data, and in the statements through
which this module passes them: `gradientBlowup_of_windows`, `gradientBlowupAt_of_windows`,
`Tower.towerExists`, `Tower.theoremH` and the fields `pot` and `bog` of the stage hypotheses
`Tower.HStageHyps`. The certificate data are in `BoussinesqBlowup.Num.Cert`, checked with
`decide +kernel`, and `BoussinesqBlowup.Num.Cert.Final01` applies
`BoussinesqBlowup.Num.gradientBlowup_of_certs` to them. Background toolkits are in
`BoussinesqBlowup.Analysis`, `BoussinesqBlowup.Kit`, `BoussinesqBlowup.Hypotheses` and
`BoussinesqBlowup.CurlInversion`. Mathlib is used throughout. LeanPDE supplies the partial
derivative calculus and the planar potential theory behind `PotentialTheoryR2`. From SymLean come
the `cas` tactic, which closes many routine goals, and the `cega` tactic, which proves many of the
numerical inequalities between explicit constants.

## References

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
  Section 1.1, where Alpöge and Buckmaster announce the forced Boussinesq blowup and its Lean proof.
-/

public section

noncomputable section

section Windows
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace BoussinesqBlowup
open Layer Tower SolutionConstruction

/-- `|log 10^5| ≤ 30`: the buoyancy constant `10^5` is in the range of Theorem K. -/
theorem abs_log_1e5_le : |Real.log (1e5 : ℝ)| ≤ 30 := by
  have h0 : 0 ≤ Real.log (1e5 : ℝ) := Real.log_nonneg (by norm_num)
  rw [abs_of_nonneg h0]
  have h1 : Real.log (1e5 : ℝ) < Real.log ((2 : ℝ) ^ 17) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1
  have h2 := Real.log_two_lt_d9
  push_cast at h1
  nlinarith

/-- The threshold of the construction. For gauges `Cg`, `Cε` and a row threshold `Nrow` there is
one threshold `NStar` above the thresholds that Theorem K reads (`Tower.NStar`, `NthrUniform`,
`Nrow`, `NthrAbs`), the thresholds of the force (`NthrRates`, `NthrForce`, `NthrReg`, `NthrTail`,
`NthrSS`) and of the vorticity readout (`NthrShear`), and above which the cross shear row
`Tower.CrossRow` holds. -/
theorem exists_threshold (Pr : Profiles) (Cg Cε Nrow : ℝ → ℝ) :
    ∃ NStar : ℝ → ℝ,
      (∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg 1) Cg β ≤ NStar β) ∧
      (∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β) ∧
      (∀ β : ℝ, 0 < β → Nrow β ≤ NStar β) ∧
      (∀ β : ℝ, 0 < β → Tower.NthrAbs β (Cε β) ≤ NStar β) ∧
      (∀ β : ℝ, 0 < β → Layer.NthrRates Pr β (Cg β) ≤ NStar β) ∧
      (∀ β : ℝ, 0 < β → Layer.NthrForce Pr β (Cg β) ≤ NStar β) ∧
      (∀ β : ℝ, 0 < β → SolutionConstruction.NthrShear Pr β (Cg β) ≤ NStar β) ∧
      (∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β) ∧
      (∀ β : ℝ, 0 < β → SolutionConstruction.NthrTail Pr Cg β ≤ NStar β) ∧
      (∀ β : ℝ, 0 < β →
        Layer.NthrSS Pr (Layer.structuredShearTimeRows Pr) β (Cg β) ≤ NStar β) ∧
      Tower.CrossRow (Pr := Pr) Cg NStar := by
  refine ⟨fun β ↦ max (max (max (max (max (Tower.NStar (Tower.thr4Of Pr Cg 1) Cg β)
    (Layer.NthrUniform Pr β (Cg β))) (max (Nrow β) (Tower.NthrAbs β (Cε β)))) (max
    (max (Layer.NthrRates Pr β (Cg β)) (Layer.NthrForce Pr β (Cg β)))
    (max (SolutionConstruction.NthrShear Pr β (Cg β)) (SolutionConstruction.NthrReg Pr Cg β))))
    (max (SolutionConstruction.NthrTail Pr Cg β)
      (Layer.NthrSS Pr (Layer.structuredShearTimeRows Pr) β (Cg β))))
    (Layer.NthrCross Pr β (Cg β)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  rotate_left 10
  · intro p hβ hN κ' B R K Nprev hG hS hA t ht
    exact Layer.nthrCross_spec Pr p.β (Cg p.β) p rfl
      ((le_max_right _ _).trans hN) R K Nprev hG hS hA t ht
  all_goals
    intro β _
    simp only [le_max_iff, le_refl, true_or, or_true]

/-- The body of the blowup statement at `κ = 10^5`, from the two literature propositions and the
landing windows: the steps 4 to 12 of the module documentation, in order. -/
theorem gradientBlowupAt_of_windows (hB : BogovskiiAnnulusR2) (hP : PotentialTheoryR2)
    (hW : LandingWindowsW)
    (hU : FlatWindowsUndressed) :
    GradientBlowupAt 1e5 := by
  have hκ5 : (0 : ℝ) < 1e5 := by norm_num
  -- The profiles, and the base stage for all gauges above `C₁`.
  obtain ⟨Pr, hBump⟩ := Layer.profiles_exist
  obtain ⟨C₁, hbase⟩ := Tower.base_exists (1e5 : ℝ) hκ5 le_rfl Pr hU
  -- The analytic rows, for gauges above `C₁` and `8 / β + 4`.
  obtain ⟨Cg, hE, Cε, hCε, Nrow, hbg, hR1, Ct, hCt, hTay⟩ :=
    TowerEstimates.pde_rows_discharge (κ := (1e5 : ℝ))
      (Pr := Pr) hκ5 (fun β ↦ max C₁ (8 / β + 4))
  have hCg : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 8 / β + 4 ≤ Cg β :=
    fun β _ _ ↦ (le_max_right _ _).trans (hE β)
  have hC1 : C₁ ≤ Cg (1 / 80) := (le_max_left _ _).trans (hE _)
  -- The threshold.
  obtain ⟨NStar, hNdom, hNuni, hNrow, hNabs, hNrate, hNforce, hNshear, hNreg, hNtail, hNss,
      hCross⟩ := exists_threshold Pr Cg Cε Nrow
  -- The base stage at these gauges, and Theorem K.
  obtain ⟨T₁, hB1, hS1, hCB1, hSR1, hAbs1, hSJ1, hN1, -, -, hL1, hlogs1, -, hEsc1, hrun0,
      hdrive0, hslot0, hdress0⟩ :=
    hbase Cg Cε hC1 hCε Nrow ⟨hbg, hR1⟩ ⟨Ct, hCt, hTay⟩ NStar hNrow
  obtain ⟨T, hT⟩ := Tower.towerExists NStar Cg Cε Nrow 1 hNdom hNuni hNrow hNabs hCross hCg hCε
      ⟨hbg, hR1⟩ ⟨Ct, hCt, hTay⟩ hP hB hBump hκ5 abs_log_1e5_le
      ⟨T₁, hB1, hS1, hN1, hCB1, hL1, hlogs1, hSR1, hAbs1, hSJ1, hEsc1, hrun0, hdrive0, hslot0,
        hdress0⟩ hW
  -- The velocity force and the designed solution.
  obtain ⟨fu, -, hcurl, hodd, -, hSFθ, hSFu⟩ :=
    SolutionConstruction.exists_velocity_force NStar Cg 1 hNdom hNuni hNrate hNforce hNreg hNtail
      (Layer.structuredShearTimeRows Pr) hNss T hT
  obtain ⟨p, hsol, hclass, hclassF, hlip, hθ0, hu0⟩ :=
    designed_pair_solves NStar Cg hNuni T hT fu hcurl hodd (fun i ↦ (hSFu i).smooth)
  -- The readouts.
  have hsf := SolutionConstruction.staircase_facts NStar Cg T hT
  obtain ⟨hgrad, htend⟩ := SolutionConstruction.readout_grad NStar Cg 1 hNdom hNuni T hT hsf
  obtain ⟨Mθ, hMθ⟩ := SolutionConstruction.theta_bounded NStar Cg hNuni T hT
  have hvort := SolutionConstruction.readout_vorticity NStar Cg 1 hNdom hNuni hNshear T hT
  -- Uniqueness in the Lipschitz class closes the statement.
  exact ⟨T.Tstar, hsf.Tstar_pos, SolutionConstruction.staircaseOf T hsf,
    SolutionConstruction.Designed.theta T, p, SolutionConstruction.Designed.fTheta T,
    SolutionConstruction.Designed.vel T, fu, hsol, hclass, hclassF, hlip, hθ0, hu0, hSFθ, hSFu,
    hgrad, htend, ⟨Mθ, hMθ⟩, hvort,
    SolutionConstruction.uniqueness_lipschitz_of_smoothForce hSFu hlip⟩

/-- The blowup theorem for every buoyancy constant, from the two literature propositions and the
landing windows. -/
theorem gradientBlowup_of_windows (hB : BogovskiiAnnulusR2) (hP : PotentialTheoryR2)
    (hW : LandingWindowsW)
    (hU : FlatWindowsUndressed) :
    GradientBlowup := by
  rw [gradientBlowup_iff]
  intro κ hκ
  exact boussinesq_rescale κ 1e5 hκ (by norm_num) (gradientBlowupAt_of_windows hB hP hW hU)

end BoussinesqBlowup
end Windows

namespace BoussinesqBlowup

/-- The blowup theorem from the landing windows, with the literature propositions supplied by
`Lit.bogovskii_annulus_R2` and `Lit.potential_theory_R2`. -/
theorem theorem01' (hW : LandingWindowsW) (hU : FlatWindowsUndressed) : GradientBlowup := by
  exact gradientBlowup_of_windows Lit.bogovskii_annulus_R2 Lit.potential_theory_R2 hW hU

/-- The blowup theorem from the windows of the stage equation alone. -/
theorem theorem01'' (hW : LandingWindowsODE) : GradientBlowup := by
  exact theorem01' (landingWindowsW_of_ODE hW) (flatWindowsUndressed_of_ODE hW.undressed)

end BoussinesqBlowup

namespace BoussinesqBlowup.Num
open ReducedSystem

/-- The blowup theorem `GradientBlowup` from a sound table, checked sub-boxes one of which contains
`ψ₀ c₀ = 0`, and checked dressed cells that cover the axis. -/
theorem gradientBlowup_of_certs (tab : List HCell) (hs : TableSound tab)
    (lU : List SubBoxCert) (hlU : ∀ S ∈ lU, S.Valid tab) (hcovU : subBoxesCover lU = true)
    (lD : List DSubBoxCert) (hlD : ∀ S ∈ lD, S.Valid tab) (hcovD : dCellsCover lD = true) :
    GradientBlowup := by
  exact theorem01'' (landingWindowsODE_of_certs tab hs lU hlU hcovU lD hlD hcovD)

end BoussinesqBlowup.Num
