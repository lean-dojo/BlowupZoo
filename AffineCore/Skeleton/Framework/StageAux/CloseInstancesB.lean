/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Leaves.R05
import AffineCore.Skeleton.Leaves.R05Export
import AffineCore.Skeleton.Statement.StageAnalysis.Closure
public import AffineCore.Skeleton.Framework.StageAux.CloseInstances
import AffineCore.Skeleton.Framework.StageAux.CloseInstancesHCS
import AffineCore.Skeleton.Framework.PlantBridge
import AffineCore.Skeleton.Framework.PlantFacts
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.Bridge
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
# Closing a stage: the upper instances

The second layer of the closing argument at a stage `m`. `LiveAt d m` collects the facts about the
run up to stage `m` (no defaults, `hypH` at `m` and below, the stage index on the window), and
`UpperAt d m` the instances of the root, landing, mass, witness and clock statements and of the hold
steps `HoldOlderLayers` to `HoldStrainMass`, obtained from `CloseStatements` (`upperAt_of`). Further
lemmas give `HoldFrames` from the frame facts and `HoldAfterLanding` at stage `m` and at the
previous one.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace CloseInstancesB

open Protocol Protocol.StageSetup Leaves StageAnalysis

/-- The facts about the run at readout stage `m`: `NoDefault` at and below `m - 1`, `hypH` at `m`
and below, and the stage index `m - 1` on `[tIn m, tB m)` and `m` at `tB m`. -/
structure LiveAt (d : LeafData) (m : ℕ) : Prop where
  /-- Protocol stage m-1 uses the constructed trajectory rather than a default. -/
  noDefault : Protocol.StageSetup.NoDefault d.pd.pr d.pd.th
    (Protocol.Readout.stageSetup d.pd (m - 1))
  /-- Every protocol stage n < m-1 uses the constructed trajectory rather than a default. -/
  noDefaultBelow : ∀ n : ℕ, n < m - 1 →
    Protocol.StageSetup.NoDefault d.pd.pr d.pd.th (Protocol.Readout.stageSetup d.pd n)
  /-- The induction hypothesis hypH holds at readout stage m. -/
  hyp : hypH d.W d.L d.P d.eps d.epsS d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) m
  /-- The induction hypothesis hypH holds at every earlier generic readout stage 2 ≤ n ≤ m-1. -/
  hypBelow : ∀ n : ℕ, 2 ≤ n → n ≤ m - 1 →
    hypH d.W d.L d.P d.eps d.epsS d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) n
  /-- On the half-open readout window [tIn m, tB m), the protocol stage index is m-1. -/
  hidx0 :
    ∀ t ∈ Set.Ico ((Protocol.readout d.W d.P d.N1 d.k).tIn m)
    ((Protocol.readout d.W d.P d.N1 d.k).tB m),
    Protocol.Readout.stageIndex d.pd t = m - 1
  /-- At readout time tB m, the protocol stage index has advanced to m. -/
  hidx1 : Protocol.Readout.stageIndex d.pd ((Protocol.readout d.W d.P d.N1 d.k).tB m) = m

/-- The instances at stage `m` of the root and landing statements, the steer masses, the `psidot`
ceiling, the witness, the clock step and the hold steps `HoldOlderLayers` to `HoldStrainMass`. -/
structure UpperAt (d : LeafData) (m : ℕ) : Prop where
  /-- The landing function has opposite endpoint signs, a least zero with the kick bounds, and
  its family member agrees with the protocol readout. -/
  root : Root d.W d.L d.P d.epsS d.N1 d.k m
  /-- For every kick in [0, lamMax], the blend/steer coefficient masses and the previous-layer
  steer vorticity mass satisfy the stated letter bounds. -/
  steerMasses : SteerMasses d.W d.L d.P d.epsS d.N1 d.k m
  /-- At stage-m landing, the newest layer is flat with Ω_m = 0, and previous vorticity, log
  length, angles and temperature gain lie in their landing bands. -/
  landingValues : LandingValues d.W d.L d.P d.epsS d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) m
  /-- The absolute stirring rate is at most Cψ on the half-open window [tIn m, tB m). -/
  psidotCeiling : PsidotCeiling d.P (Protocol.readout d.W d.P d.N1 d.k) m
  /-- At tB m, the core vorticity witness has feedback -Σ_m, a lower bound (1/3-kWitness
  εs)σ_{m-1} and controlled older vorticity sum. -/
  witness : Witness d.W d.L d.P d.eps d.epsS d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) m
  /-- At tB m, the new gradient scale matches the norm of Gbelow, its gradient band and the εs,
  ε and cubic separation from σ_{m-1}. -/
  clockStep : ClockStep d.W d.L d.P d.eps d.epsS d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) m
  /-- Stage times are strictly ordered, tB m is the next entry, the ramp finishes by tA m and
  the full duration is at most CS/σ_{m-2}. -/
  holdTimeline : HoldTimeline d.W d.L d.P d.epsS d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) m
  /-- On stage m, older polar angles, vorticities, log lengths, amplitudes and relative tilts
  obey the hold drift and monotonicity estimates. -/
  holdOlderLayers : HoldOlderLayers d.W d.L d.P d.eps d.epsS d.N1 d.k
      (Protocol.readout d.W d.P d.N1 d.k) m
  /-- Layer m-1 stays flat during growth, has the previous-vorticity landing band, is monotone
  during the kick and stays bounded on the stage. -/
  holdLayerBelow : HoldLayerBelow d.W d.L d.P d.epsS d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) m
  /-- On stage m, pairwise tilts, base tilts, ψ and ψ̇ satisfy the hold angle bands, including ψ
  = s_* before steer when m = 2. -/
  holdAngles : HoldAngles d.L d.P d.eps d.epsS d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) m
  /-- On stage m, covector lengths and vertical components have their hold bands, temperatures
  remain negative with N_j^(-7/8) size bounds, and calG has its positive upper bound. -/
  holdLengths : HoldLengths d.W d.L d.P d.eps d.epsS d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) m
  /-- For 1 ≤ j < m, the old coefficient masses from tA(j+1) to tB m have tilt-weighted tail
  bounds, including the sum of intervening inverse scales. -/
  holdTails : HoldTails d.L d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) m
  /-- The symmetric strain norm is at most half the ramped old vorticity sum; previous-layer
  vorticity mass times sin s_m is at most 1/2+kDsym εs in steer and kDsym εs before steer. -/
  holdStrainMass : HoldStrainMass d.L d.P d.epsS d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) m

/-- `UpperAt d m` from the closed statements, `LiveAt` and `LowerAt`. -/
theorem upperAt_of (d : LeafData) (hst : GenStanding d) (hCS : CloseStatements) {m : ℕ} (hm : 2 ≤ m)
    (lv : LiveAt d m) (lo : CloseInstances.LowerAt d m) : UpperAt d m := by
  have h_root : Root d.W d.L d.P d.epsS d.N1 d.k m :=
    hCS.root d.W d.L d.P d.eps d.epsS d.N1 d.k hst.hW hst.hL hst.hDom hst.hP hst.hPW hst.hε hst.hεle
      hst.hεs hst.hsmall hst.hML hst.hk hst.hschedF m hm lv.noDefault lv.hypBelow lv.noDefaultBelow
      lv.hyp lv.hidx0 lv.hidx1 lo.stepGEB lo.stepGhitbox lo.stepBbox lo.stepS lo.oldStrain
        lo.steerReduction
      lo.model lo.signs lo.clos
  have h_steerMasses : SteerMasses d.W d.L d.P d.epsS d.N1 d.k m :=
    hCS.steerMasses d.W d.L d.P d.eps d.epsS d.N1 d.k hst.hW hst.hL hst.hDom hst.hP hst.hPW hst.hε
      hst.hεle hst.hεs hst.hsmall hst.hML hst.hk hst.hschedF m hm lv.noDefault lv.hypBelow
      lv.noDefaultBelow lv.hyp lv.hidx0 lv.hidx1 lo.stepGEB lo.stepGhitbox lo.stepBbox lo.stepS
      lo.oldStrain lo.steerReduction lo.model lo.signs lo.clos h_root
  have h_landingValues : LandingValues d.W d.L d.P d.epsS d.N1 d.k
      (Protocol.readout d.W d.P d.N1 d.k) m :=
    hCS.landingValues d.W d.L d.P d.eps d.epsS d.N1 d.k hst.hW hst.hL hst.hDom hst.hP hst.hPW hst.hε
      hst.hεle hst.hεs hst.hsmall hst.hML hst.hk hst.hschedF m hm lv.noDefault lv.hypBelow
      lv.noDefaultBelow lv.hyp lv.hidx0 lv.hidx1 lo.stepGEB lo.stepGhitbox lo.stepBbox lo.stepS
      lo.oldStrain lo.steerReduction lo.model lo.signs lo.stepBgain lo.clos h_root h_steerMasses
  have h_psidotCeiling : PsidotCeiling d.P (Protocol.readout d.W d.P d.N1 d.k) m :=
    hCS.psidotCeiling d.W d.L d.P d.eps d.epsS d.N1 d.k hst.hW hst.hL hst.hDom hst.hP hst.hPW hst.hε
      hst.hεle hst.hεs hst.hsmall hst.hML hst.hk hst.hschedF m hm lv.noDefault lv.hypBelow
      lv.noDefaultBelow lv.hyp lv.hidx0 lv.hidx1 lo.stepGEB lo.stepGhitbox lo.stepBbox lo.stepS
      lo.oldStrain lo.steerReduction lo.model lo.signs lo.clos h_root h_steerMasses h_landingValues
  have h_witness : Witness d.W d.L d.P d.eps d.epsS d.N1 d.k
      (Protocol.readout d.W d.P d.N1 d.k) m :=
    hCS.witness d.W d.L d.P d.eps d.epsS d.N1 d.k hst.hW hst.hL hst.hDom hst.hP hst.hPW hst.hε
      hst.hεle hst.hεs hst.hsmall hst.hML hst.hk hst.hschedF m hm lv.noDefault lv.hypBelow
      lv.noDefaultBelow lv.hyp lv.hidx0 lv.hidx1 lo.stepGEB lo.stepGhitbox lo.stepBbox lo.stepS
      lo.oldStrain lo.steerReduction lo.model lo.signs lo.clos h_root h_steerMasses h_landingValues
  have h_clockStep : ClockStep d.W d.L d.P d.eps d.epsS d.N1 d.k
      (Protocol.readout d.W d.P d.N1 d.k) m :=
    hCS.clockStep d.W d.L d.P d.eps d.epsS d.N1 d.k hst.hW hst.hL hst.hDom hst.hP hst.hPW hst.hε
      hst.hεle hst.hεs hst.hsmall hst.hML hst.hk hst.hschedF m hm lv.noDefault lv.hypBelow
      lv.noDefaultBelow lv.hyp lv.hidx0 lv.hidx1 lo.stepGEB lo.stepGhitbox lo.stepBbox lo.stepS
      lo.oldStrain lo.steerReduction lo.model lo.signs lo.stepBgain lo.clos h_root h_steerMasses
      h_landingValues h_witness
  have h_stepH_iv : HoldTimeline d.W d.L d.P d.epsS d.N1 d.k
      (Protocol.readout d.W d.P d.N1 d.k) m :=
    hCS.holdTimeline d.W d.L d.P d.eps d.epsS d.N1 d.k hst.hW hst.hL hst.hDom hst.hP hst.hPW hst.hε
      hst.hεle hst.hεs hst.hsmall hst.hk hst.hschedF m hm lv.noDefault lv.hypBelow lv.noDefaultBelow
      lv.hyp lv.hidx0 lo.stepGEB lo.stepGhitbox lo.stepBbox lo.stepS lo.oldStrain
        lo.steerReduction lo.model
      lo.signs lo.clos h_root h_steerMasses h_landingValues h_witness h_clockStep
  have h_stepH_ii : HoldOlderLayers d.W d.L d.P d.eps d.epsS d.N1 d.k
      (Protocol.readout d.W d.P d.N1 d.k) m :=
    hCS.holdOlderLayers d.W d.L d.P d.eps d.epsS d.N1 d.k hst.hW hst.hL hst.hDom
      hst.hP hst.hPW hst.hε
      hst.hεle hst.hεs hst.hsmall hst.hk hst.hschedF m hm lv.noDefault lv.hypBelow lv.noDefaultBelow
      lv.hyp lv.hidx0 lv.hidx1 lo.stepGEB lo.stepGhitbox lo.stepBbox lo.stepS lo.oldStrain
        lo.steerReduction
      lo.model lo.signs lo.clos h_root h_steerMasses h_landingValues h_witness
      h_clockStep h_stepH_iv
  have h_stepH_iii : HoldLayerBelow d.W d.L d.P d.epsS d.N1 d.k
      (Protocol.readout d.W d.P d.N1 d.k) m :=
    hCS.holdLayerBelow d.W d.L d.P d.eps d.epsS d.N1 d.k hst.hW hst.hL hst.hDom
      hst.hP hst.hPW hst.hε
      hst.hεle hst.hεs hst.hsmall hst.hML hst.hk hst.hschedF m hm lv.noDefault lv.hypBelow
      lv.noDefaultBelow lv.hyp lv.hidx0 lv.hidx1 lo.stepGEB lo.stepGhitbox lo.stepBbox lo.stepS
      lo.oldStrain lo.steerReduction lo.model lo.signs lo.clos h_root h_steerMasses h_landingValues
      h_witness h_clockStep
  have h_stepH_v : HoldAngles d.L d.P d.eps d.epsS d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) m :=
    hCS.holdAngles d.W d.L d.P d.eps d.epsS d.N1 d.k hst.hW hst.hL hst.hDom hst.hP hst.hPW hst.hε
      hst.hεle hst.hεs hst.hsmall hst.hk hst.hschedF m hm lv.noDefault lv.hypBelow lv.noDefaultBelow
      lv.hyp lv.hidx0 lv.hidx1 lo.stepGEB lo.stepGhitbox lo.stepBbox lo.stepS lo.oldStrain
        lo.steerReduction
      lo.model lo.signs lo.clos h_root h_steerMasses h_landingValues h_witness h_clockStep
      h_stepH_ii h_psidotCeiling
  have h_stepH_vi : HoldLengths d.W d.L d.P d.eps d.epsS d.N1 d.k
      (Protocol.readout d.W d.P d.N1 d.k) m :=
    hCS.holdLengths d.W d.L d.P d.eps d.epsS d.N1 d.k hst.hW hst.hL hst.hDom hst.hP hst.hPW hst.hε
      hst.hεle hst.hεs hst.hsmall hst.hML hst.hk hst.hschedF m hm lv.noDefault lv.hypBelow
      lv.noDefaultBelow lv.hyp lv.hidx0 lv.hidx1 lo.stepGEB lo.stepGhitbox lo.stepBbox lo.stepS
      lo.oldStrain lo.steerReduction lo.model lo.signs lo.stepBgain lo.clos h_root h_steerMasses
      h_landingValues h_witness h_clockStep h_stepH_ii h_stepH_v
  have h_stepH_vii : HoldTails d.L d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) m :=
    hCS.holdTails d.W d.L d.P d.eps d.epsS d.N1 d.k hst.hW hst.hL hst.hDom hst.hP hst.hPW hst.hε
      hst.hεle hst.hεs hst.hsmall hst.hk hst.hschedF m hm lv.noDefault lv.hypBelow lv.noDefaultBelow
      lv.hyp lv.hidx0 lv.hidx1 lo.stepGEB lo.stepGhitbox lo.stepBbox lo.stepS lo.oldStrain
        lo.steerReduction
      lo.model lo.signs lo.clos h_root h_steerMasses h_landingValues h_witness h_clockStep
      h_stepH_ii h_stepH_iv h_stepH_vi
  have h_stepH_viii_mass : HoldStrainMass d.L d.P d.epsS d.N1 d.k
      (Protocol.readout d.W d.P d.N1 d.k) m :=
    hCS.holdStrainMass d.W d.L d.P d.eps d.epsS d.N1 d.k hst.hW hst.hL hst.hDom hst.hP hst.hPW
      hst.hε hst.hεle hst.hεs hst.hsmall hst.hk hst.hschedF m hm lv.noDefault lv.hypBelow
      lv.noDefaultBelow lv.hyp lv.hidx0 lv.hidx1 lo.stepGEB lo.stepGhitbox lo.stepBbox lo.stepS
      lo.oldStrain lo.steerReduction lo.model lo.signs lo.clos h_root h_steerMasses
        h_landingValues h_witness
      h_clockStep h_stepH_iii h_stepH_iv
  exact ⟨h_root, h_steerMasses, h_landingValues, h_psidotCeiling, h_witness, h_clockStep,
      h_stepH_iv, h_stepH_ii, h_stepH_iii, h_stepH_v, h_stepH_vi, h_stepH_vii, h_stepH_viii_mass⟩

/-- The frame bounds of Lemma 4.4 (`IsStrainFlow`) for every layer `j < m` from its planting to
`tB m`. -/
@[expose] def FrameBelow (d : LeafData) (m : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j < m → IsStrainFlow ((Protocol.readout d.W d.P d.N1 d.k).tIn j)
    ((Protocol.readout d.W d.P d.N1 d.k).tB m)
    ((Protocol.readout d.W d.P d.N1 d.k).Dbelow d.P d.N1 d.k j)
    ((Protocol.readout d.W d.P d.N1 d.k).M j)

/-- A property of all layers below `m` and of `m` holds for all `1 ≤ j ≤ m`. -/
private theorem frame_all_of {F : ℕ → Prop} {m : ℕ} (hbelow : ∀ j : ℕ, 1 ≤ j → j < m → F j)
    (htop : F m) :
    ∀ j : ℕ, 1 ≤ j → j ≤ m → F j :=
  fun j h1 h2 ↦ (Nat.lt_or_ge j m).elim (hbelow j h1) (fun h ↦ by rw [le_antisymm h2 h]; exact htop)

/-- The hold step `HoldFrames` at stage `m` from the instances, the frame bounds below and at the
top, the stage index on the windows and the floor on the covector lengths. -/
theorem holdFrames_of_instances (d : LeafData) (hst : GenStanding d) (hCS : CloseStatements)
    {m : ℕ} (hm : 2 ≤ m)
    (lv : LiveAt d m) (lo : CloseInstances.LowerAt d m) (up : UpperAt d m)
    (hx1 : ∀ n : ℕ, 1 ≤ n → n ≤ m →
      Protocol.StageSetup.NoDefault d.pd.pr d.pd.th (Protocol.Readout.stageSetup d.pd (n - 1)))
    (hx2 : ∀ n : ℕ, 1 ≤ n → n ≤ m →
      ∀ t ∈ Set.Ico ((Protocol.readout d.W d.P d.N1 d.k).tIn n)
      ((Protocol.readout d.W d.P d.N1 d.k).tB n), Protocol.Readout.stageIndex d.pd t = n - 1)
    (hframeBelow : FrameBelow d m)
    (hframeTop : IsStrainFlow ((Protocol.readout d.W d.P d.N1 d.k).tIn m)
      ((Protocol.readout d.W d.P d.N1 d.k).tB m)
      ((Protocol.readout d.W d.P d.N1 d.k).Dbelow d.P d.N1 d.k m)
      ((Protocol.readout d.W d.P d.N1 d.k).M m))
    (hx4 : ∀ j : ℕ, 1 ≤ j → j ≤ m →
      ∀ t ∈ Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn j) ((Protocol.readout d.W d.P d.N1 d.k).tB
        m), 1 - d.L.kZetaLen * d.epsS ≤ ‖(Protocol.readout d.W d.P d.N1 d.k).zeta j t‖ ∧
      ‖(Protocol.readout d.W d.P d.N1 d.k).zeta j t‖ ≤ 3 / 2 + d.L.kZetaLen * d.epsS) :
    HoldFrames d.W d.L d.P d.eps d.epsS d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) m :=
  hCS.holdFrames d.W d.L d.P d.eps d.epsS d.N1 d.k hst.hW hst.hL hst.hDom hst.hP hst.hPW hst.hε
    hst.hεle hst.hεs hst.hsmall hst.hk hst.hschedF m hm lv.noDefault lv.hypBelow lv.noDefaultBelow
    lv.hyp lv.hidx0 lv.hidx1 lo.stepGEB lo.stepGhitbox lo.stepBbox lo.stepS lo.oldStrain
      lo.steerReduction
    lo.model lo.signs lo.clos up.root up.steerMasses up.landingValues up.witness up.clockStep
    up.holdLayerBelow up.holdTimeline hx1 hx2
    (frame_all_of hframeBelow hframeTop) hx4 up.holdStrainMass

/-- `LiveAt` at the top stage `j + 1`, given the stage conclusions and the stage index at
`tIn (j + 1)`. -/
theorem liveAt_top (d : LeafData) (hst : GenStanding d) {R : LeafData → StageBoxLists}
    (hC : Protocol.StageSetup.StageConclusions d.pd.pr d.pd.th
      (Protocol.Readout.stageSetup d.pd d.j)
      ((R d).runData d.pd d.j))
    (hidxB : Protocol.Readout.stageIndex d.pd (Protocol.Readout.tIn d.pd (d.j + 1)) = d.j + 1) :
    LiveAt d (d.j + 1) :=
  ⟨CloseInstances.noDefault_top d hC, fun n hn ↦ hst.noDefaultBelow n (by omega),
    CloseInstances.hypH_top d hst,
    fun n h2 hn ↦ hst.hHbelow n h2 (by omega),
    CloseInstances.idx0_at d hst (by omega) le_rfl, CloseInstances.idxB_top d hidxB⟩

/-- `LiveAt` at every stage `2 ≤ m ≤ j`, for leaf data in standing. -/
theorem liveAt_below (d : LeafData) (hst : GenStanding d) {m : ℕ} (hm : 2 ≤ m) (hmj : m ≤ d.j) :
    LiveAt d m :=
  ⟨hst.noDefaultBelow (m - 1) (by omega), fun n hn ↦ hst.noDefaultBelow n (by omega),
    hst.hHbelow m hm hmj,
    fun n h2 hn ↦ hst.hHbelow n h2 (by omega),
    CloseInstances.idx0_at d hst (by omega) (by omega),
      CloseInstances.idxB_below d hst (by omega) hmj⟩

/-- `UpperAt` at the top stage `j + 1`. -/
theorem upperAt_top (d : LeafData) (hst : GenStanding d) {R : LeafData → StageBoxLists}
    (hC : Protocol.StageSetup.StageConclusions d.pd.pr d.pd.th
      (Protocol.Readout.stageSetup d.pd d.j)
      ((R d).runData d.pd d.j))
    (hidxB : Protocol.Readout.stageIndex d.pd (Protocol.Readout.tIn d.pd (d.j + 1)) = d.j + 1)
    (hCS : CloseStatements) :
    UpperAt d (d.j + 1) :=
  upperAt_of d hst hCS (by have := hst.one_le; omega) (liveAt_top d hst hC hidxB)
    (CloseInstances.lowerAt_top' d hst hC hCS)

/-- `UpperAt` at every stage `2 ≤ m ≤ j`. -/
theorem upperAt_below (d : LeafData) (hst : GenStanding d) (hCS : CloseStatements)
    {m : ℕ} (hm : 2 ≤ m) (hmj : m ≤ d.j) :
    UpperAt d m :=
  upperAt_of d hst hCS hm (liveAt_below d hst hm hmj)
    (CloseInstances.lowerAt_below' d hst hCS hm hmj)

/-- The hold step `HoldAfterLanding` at stage `m` from `NoDefault`, Proposition 4.12, Lemma 4.11,
the landing values and the clock step. -/
theorem holdAfterLanding_of_landing (d : LeafData) (hst : GenStanding d) (hCS : CloseStatements)
    {m : ℕ} (hm : 1 ≤ m)
    (h1 : Protocol.StageSetup.NoDefault d.pd.pr d.pd.th (Protocol.Readout.stageSetup d.pd m))
    (h2 : hypH d.W d.L d.P d.eps d.epsS d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) (m + 1))
    (h3 : ∀ t ∈ Set.Icc ((Protocol.readout d.W d.P d.N1 d.k).tB m)
      ((Protocol.readout d.W d.P d.N1 d.k).tA (m + 1)), Protocol.Readout.stageIndex d.pd t = m)
    (h4 : ∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout d.W d.P d.N1 d.k).lamMax d.P d.N1 d.k (m + 1)) →
      ∀ t' : ℝ, GrowthExact d.W d.L d.P d.eps d.epsS d.N1 d.k
      (Protocol.familyReadout d.W d.P d.N1 d.k (m + 1) lam) (m + 1) t' ∧
      GrowthBox d.W d.L d.P d.eps d.epsS d.N1 d.k
      (Protocol.familyReadout d.W d.P d.N1 d.k (m + 1) lam) (m + 1) t')
    (h5 : ∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout d.W d.P d.N1 d.k).lamMax d.P d.N1 d.k (m + 1)) →
      GrowthHitBox d.W d.L d.P d.eps d.epsS d.N1 d.k
      (Protocol.familyReadout d.W d.P d.N1 d.k (m + 1) lam) (m + 1))
    (h6 : ∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout d.W d.P d.N1 d.k).lamMax d.P d.N1 d.k (m + 1)) →
      ∀ t' : ℝ, OldStrain d.W d.L d.P d.eps d.epsS d.N1 d.k
      (Protocol.familyReadout d.W d.P d.N1 d.k (m + 1) lam) (m + 1) t')
    (h7 : Closure d.W d.L d.P d.eps d.epsS d.N1 d.k (m + 1))
    (h8 : HoldLengths d.W d.L d.P d.eps d.epsS d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) (m + 1))
    (h9 : FirstLanding d.W d.L d.P d.eps d.epsS d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k))
    (h10 : FirstKickChoice d.W d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k))
    (h11 : 2 ≤ m → LandingValues d.W d.L d.P d.epsS d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) m)
    (h12 : 2 ≤ m → ClockStep d.W d.L d.P d.eps d.epsS d.N1 d.k
      (Protocol.readout d.W d.P d.N1 d.k) m) :
    HoldAfterLanding d.L d.P d.epsS d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) m :=
  hCS.holdAfterLanding d.W d.L d.P d.eps d.epsS d.N1 d.k hst.hW hst.hL hst.hDom
    hst.hP hst.hPW hst.hε
    hst.hεle hst.hεs hst.hsmall hst.hk hst.hschedF m hm h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12

/-- `HoldAfterLanding` at the previous stage `j` from the instances at the top stage. -/
theorem holdAfterLanding_prev_of_instances (d : LeafData) (hst : GenStanding d)
    {R : LeafData → StageBoxLists}
    (hC : Protocol.StageSetup.StageConclusions d.pd.pr d.pd.th
      (Protocol.Readout.stageSetup d.pd d.j)
      ((R d).runData d.pd d.j))
    (hCS : CloseStatements)
    (lo : CloseInstances.LowerAt d (d.j + 1)) (up : UpperAt d (d.j + 1))
    (hAB : (Protocol.readout d.W d.P d.N1 d.k).tA (d.j + 1) <
      (Protocol.readout d.W d.P d.N1 d.k).tB (d.j + 1))
    (hp : FirstLanding d.W d.L d.P d.eps d.epsS d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k))
    (hl : FirstKickChoice d.W d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k)) :
    HoldAfterLanding d.L d.P d.epsS d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) d.j :=
  holdAfterLanding_of_landing d hst hCS hst.one_le hC.noDefault
    (CloseInstances.hypH_top d hst)
    (CloseInstances.idx_hold d hst (m := d.j + 1) (by have := hst.one_le; omega) le_rfl hAB)
    lo.stepGEB
    lo.stepGhitbox
    lo.oldStrain
    lo.clos
    up.holdLengths
    hp
    hl
    (fun h2 ↦ (upperAt_below d hst hCS h2 le_rfl).landingValues)
    (fun h2 ↦ (upperAt_below d hst hCS h2 le_rfl).clockStep)

/-- `holdAfterLanding_prev_of_instances` with the instances built from the closed statements. -/
theorem holdAfterLanding_prev (d : LeafData) (hst : GenStanding d) {R : LeafData → StageBoxLists}
    (hC : Protocol.StageSetup.StageConclusions d.pd.pr d.pd.th
      (Protocol.Readout.stageSetup d.pd d.j)
      ((R d).runData d.pd d.j))
    (hidxB : Protocol.Readout.stageIndex d.pd (Protocol.Readout.tIn d.pd (d.j + 1)) = d.j + 1)
    (hCS : CloseStatements)
    (hAB : (Protocol.readout d.W d.P d.N1 d.k).tA (d.j + 1) <
      (Protocol.readout d.W d.P d.N1 d.k).tB (d.j + 1))
    (hp : FirstLanding d.W d.L d.P d.eps d.epsS d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k))
    (hl : FirstKickChoice d.W d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k)) :
    HoldAfterLanding d.L d.P d.epsS d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) d.j :=
  holdAfterLanding_prev_of_instances d hst hC hCS (CloseInstances.lowerAt_top' d hst hC hCS)
    (upperAt_top d hst hC hidxB hCS)
    hAB hp hl

/-- At the hand-over time `tIn (j + 1)` the readout agrees with the end state of stage `j`: the old
layers' `M`, `Θ`, `Ω`, the new layer's planted data and `ψ`, and `psidot` is the feedback rate of
the landed layer `j + 1` there. -/
theorem readout_tb_agrees (d : LeafData)
    (hidxB : Protocol.Readout.stageIndex d.pd (Protocol.Readout.tIn d.pd (d.j + 1)) = d.j + 1)
    (ht : d.pd.H0.tin ≤ Protocol.Readout.tIn d.pd (d.j + 1))
    (hpr : Regularity.ProfileFacts d.pd.pr)
    (hΓ : 0 ≤ (Protocol.Readout.inputs d.pd (d.j + 1)).Gam)
    (hΛ : 0 ≤ (Protocol.Readout.inputs d.pd (d.j + 1)).Lam)
    (hh : 0 ≤ (Protocol.Readout.inputs d.pd (d.j + 1)).horizon) :
    (∀ i : Fin (d.j + 1),
      (Protocol.readout d.W d.P d.N1 d.k).M (i.val + 1) (Protocol.Readout.tIn d.pd (d.j + 1)) =
        ((Protocol.Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th
          ((Protocol.Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)).M i ∧
      (Protocol.readout d.W d.P d.N1 d.k).Theta (i.val + 1) (Protocol.Readout.tIn d.pd (d.j + 1)) =
        ((Protocol.Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th
          ((Protocol.Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)).Theta i ∧
      (Protocol.readout d.W d.P d.N1 d.k).Omega (i.val + 1) (Protocol.Readout.tIn d.pd (d.j + 1)) =
        ((Protocol.Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th
          ((Protocol.Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)).Omega i) ∧
    (Protocol.readout d.W d.P d.N1 d.k).M (d.j + 1 + 1) (Protocol.Readout.tIn d.pd (d.j + 1)) =
      ContinuousLinearMap.id ℝ _ ∧
    (Protocol.readout d.W d.P d.N1 d.k).Theta (d.j + 1 + 1) (Protocol.Readout.tIn d.pd (d.j + 1)) =
      (Protocol.Readout.stageSetup d.pd (d.j + 1)).inp.seed ∧
    (Protocol.readout d.W d.P d.N1 d.k).psi (Protocol.Readout.tIn d.pd (d.j + 1)) =
      ((Protocol.Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th
        ((Protocol.Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)).psi ∧
    (Protocol.readout d.W d.P d.N1 d.k).psidot (Protocol.Readout.tIn d.pd (d.j + 1)) =
      Readings.feedback d.P.eta (Protocol.Readout.stageSetup d.pd d.j).P
        ((Protocol.Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)
        ((Protocol.Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th
          ((Protocol.Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)) (d.j + 1) := by
  have hx : (Protocol.Readout.stageOut (Protocol.protocolData d.W.CS d.P d.N1 d.k) (d.j + 1)).traj
        (Protocol.Readout.tIn d.pd (d.j + 1)) =
      Protocol.plantState d.pd.pr (Protocol.Readout.stageSetup d.pd (d.j + 1)).inp
        (Protocol.Readout.stageSetup d.pd (d.j + 1)).P (Protocol.Readout.tIn d.pd (d.j + 1))
        ((Protocol.Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th
          ((Protocol.Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)) :=
    Protocol.traj_tin d.pd.pr d.pd.th (Protocol.Readout.stageSetup d.pd (d.j + 1))
  refine ⟨fun i ↦ ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have h := Bridge.readout_M_eq d.W d.P d.N1 d.k hidxB i.castSucc
    rw [Fin.val_castSucc] at h
    rw [h, hx, Protocol.M_plantState_castSucc]
  · have h := Bridge.readout_Theta_eq d.W d.P d.N1 d.k hidxB i.castSucc
    rw [Fin.val_castSucc] at h
    rw [h, hx, Protocol.Theta_plantState_castSucc]
  · have h := Bridge.readout_Omega_eq d.W d.P d.N1 d.k hidxB i.castSucc
    rw [Fin.val_castSucc] at h
    rw [h, hx, Protocol.Omega_plantState_castSucc]
  · have h := Bridge.readout_M_eq d.W d.P d.N1 d.k hidxB (Fin.last (d.j + 1))
    rw [Fin.val_last] at h
    rw [h, hx, Protocol.M_plantState_last]
  · have h := Bridge.readout_Theta_eq d.W d.P d.N1 d.k hidxB (Fin.last (d.j + 1))
    rw [Fin.val_last] at h
    rw [h, hx, Protocol.Theta_plantState_last]
  · rw [Bridge.readout_psi_eq d.W d.P d.N1 d.k ht hidxB, hx, Protocol.psi_plantState]
  · rw [ReadoutDict.readout_psidot_eq_control d.W d.P d.N1 d.k ht hidxB, hx]
    exact ReadoutDict.control_at_tin_succ d.W d.P d.N1 d.k d.j hpr hΓ hΛ hh _

end CloseInstancesB
end StageAux
end Skeleton
end AffineCore
