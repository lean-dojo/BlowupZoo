/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.PlantBridge

public import AffineCore.Skeleton.Framework.StageSchema
import AffineCore.Skeleton.Framework.ReadoutAt
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.StageAux.Conclusions
public import AffineCore.Skeleton.Framework.StageAux.CloseLanding
public import CAS.CEGA
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# The base case of the induction: hypothesis `HypH` at stage two

After the first stage of the protocol has run, the induction hypothesis `StageAnalysis.HypH` of
Lemma S holds at stage `2` (`hypH_two_of_firstStage`). The input is the conclusions of the stage
schema for protocol stage `0` together with `FirstStageTerminal`, the facts about the end of the
first stage (rigid covector `unitAt (s* - ψ)`, `ψ(tb) = s*`, the landed amplitude and the clock size
`σ`), and the sign conditions `BaseConsts` on the hypothesis constants. The lemmas in between
translate between protocol stage `0` and readout layer `1` (`readout_window`, `zeta_window`,
`at_tb`).
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace BaseCase

/-- What the first stage delivers at its end, stated on protocol stage `0`: the hit time is at least
`1/(σ0 sin s*)` after planting, the covector stays the rigid unit vector `unitAt (s* - ψ)` with
`|s* - ψ| < π/2`, and at `tb` the angle is `ψ = s*`, the flow map has determinant one and norm at
most one (with its inverse), `Θ < 0`, the amplitude lies in the gain window around `N1^{-7/8}`, `σ`
is positive and in the clock window, and the gradient ratio `N1 Pamp / σ²` is in `[1 - aTol, 1]`. -/
structure FirstStageTerminal (P : DesignParams) (N1 : ℝ) (C : StageAnalysis.HypConsts)
    (pd : Protocol.ProtocolData) : Prop where
  /-- The first growth interval lasts at least one initial growth time. -/
  ta_ge : (Protocol.Readout.stageSetup pd 0).tin + (P.sigma0 * Real.sin P.sStar)⁻¹ ≤
    (Protocol.Readout.stageSetup pd 0).ta pd.pr pd.th
  /-- The first covector is `unitAt (sStar - psi)`, with `|sStar - psi| < π/2`. -/
  rigid : ∀ t ∈ Icc (Protocol.Readout.stageSetup pd 0).tin
      ((Protocol.Readout.stageSetup pd 0).tb pd.pr pd.th),
    Readings.zeta (Protocol.Readout.stageSetup pd 0).P
        ((Protocol.Readout.stageSetup pd 0).traj pd.pr pd.th t) 0 =
      Mat2.unitAt (P.sStar - ((Protocol.Readout.stageSetup pd 0).traj pd.pr pd.th t).psi) ∧
    |P.sStar - ((Protocol.Readout.stageSetup pd 0).traj pd.pr pd.th t).psi| < Real.pi / 2
  /-- The steering angle reaches `sStar` at the first landing. -/
  psi_tb : ((Protocol.Readout.stageSetup pd 0).traj pd.pr pd.th
      ((Protocol.Readout.stageSetup pd 0).tb pd.pr pd.th)).psi = P.sStar
  /-- The first flow matrix has determinant one at landing. -/
  det_tb : Mat2.det (((Protocol.Readout.stageSetup pd 0).traj pd.pr pd.th
      ((Protocol.Readout.stageSetup pd 0).tb pd.pr pd.th)).M 0) = 1
  /-- The first flow matrix has norm at most one at landing. -/
  normM_tb : ‖((Protocol.Readout.stageSetup pd 0).traj pd.pr pd.th
      ((Protocol.Readout.stageSetup pd 0).tb pd.pr pd.th)).M 0‖ ≤ 1
  /-- The cofactor formula for the inverse has norm at most one at landing. -/
  normMinv_tb : ‖Mat2.transpose (Mat2.cotrans (((Protocol.Readout.stageSetup pd 0).traj pd.pr pd.th
      ((Protocol.Readout.stageSetup pd 0).tb pd.pr pd.th)).M 0))‖ ≤ 1
  /-- The first layer has strictly negative `Theta` at landing. -/
  Theta_tb : ((Protocol.Readout.stageSetup pd 0).traj pd.pr pd.th
      ((Protocol.Readout.stageSetup pd 0).tb pd.pr pd.th)).Theta 0 < 0
  /-- The first landed amplitude lies between the two prescribed gain multiples. -/
  gain_tb : C.gainLo * N1 ^ (-(7 : ℝ) / 8) ≤
      Readings.Pamp ((Protocol.Readout.stageSetup pd 0).traj pd.pr pd.th
        ((Protocol.Readout.stageSetup pd 0).tb pd.pr pd.th)) 0 ∧
    Readings.Pamp ((Protocol.Readout.stageSetup pd 0).traj pd.pr pd.th
        ((Protocol.Readout.stageSetup pd 0).tb pd.pr pd.th)) 0 ≤ C.gainHi * N1 ^ (-(7 : ℝ) / 8)
  /-- The clock scale of the first stage is positive. -/
  sigma_pos : 0 < (Protocol.Readout.stageSetup pd 0).sigma pd.pr pd.th
  /-- The squared clock scale lies in the prescribed `N1 ^ beta` band. -/
  clock : C.clockLo * N1 ^ beta ≤ ((Protocol.Readout.stageSetup pd 0).sigma pd.pr pd.th) ^ 2 ∧
    ((Protocol.Readout.stageSetup pd 0).sigma pd.pr pd.th) ^ 2 ≤ C.clockHi * N1 ^ beta
  /-- The initial scale obeys `sigma0 ≤ sigmaSep * sigma` and `sigma0³ ≤ sigma`. -/
  sep : P.sigma0 ≤ C.sigmaSep * (Protocol.Readout.stageSetup pd 0).sigma pd.pr pd.th ∧
    P.sigma0 ^ 3 ≤ (Protocol.Readout.stageSetup pd 0).sigma pd.pr pd.th
  /-- The landed gradient-to-clock ratio lies between `1 - aTolLand` and one. -/
  Aratio : 1 - C.aTolLand ≤ N1 * Readings.Pamp ((Protocol.Readout.stageSetup pd 0).traj pd.pr pd.th
        ((Protocol.Readout.stageSetup pd 0).tb pd.pr pd.th)) 0 /
      ((Protocol.Readout.stageSetup pd 0).sigma pd.pr pd.th) ^ 2 ∧
    N1 * Readings.Pamp ((Protocol.Readout.stageSetup pd 0).traj pd.pr pd.th
        ((Protocol.Readout.stageSetup pd 0).tb pd.pr pd.th)) 0 /
      ((Protocol.Readout.stageSetup pd 0).sigma pd.pr pd.th) ^ 2 ≤ 1

/-- Sign conditions on the constants `HypConsts` that the base case needs: the floors `zeta2Floor`
and `lenLo` are at most one, `lenHi ≥ 1`, `|s*| ≤ psiMax`, `psiTol ≥ 0`, and the landing window for
`ρ` contains `0`. -/
structure BaseConsts (C : StageAnalysis.HypConsts) (P : DesignParams) : Prop where
  /-- The vertical-component floor permits the initial unit covector. -/
  zeta2Floor_le : C.zeta2Floor ≤ 1
  /-- The covector-length lower edge does not exceed one. -/
  lenLo_le : C.lenLo ≤ 1
  /-- The covector-length upper edge is at least one. -/
  one_le_lenHi : 1 ≤ C.lenHi
  /-- The initial tilt lies inside the allowed absolute-angle cap. -/
  sStar_le_psiMax : |P.sStar| ≤ C.psiMax
  /-- The landing-angle tolerance is nonnegative. -/
  psiTol_nonneg : 0 ≤ C.psiTol
  /-- The lower landing band includes zero logarithmic length. -/
  rhoLandLo_le : C.rhoLandLo ≤ 0
  /-- The upper landing band includes zero logarithmic length. -/
  rhoLandHi_ge : 0 ≤ C.rhoLandHi

/-- On the first stage window `[tIn 0, tB 0]` of the protocol, the readout of layer `1` (angle
`psi`, covector `zeta 1`, flow map `M 1` and the other fields listed) equals the corresponding field
of the trajectory of protocol stage `0`, given that the stage index is `0` before `tB 0` and `1` at
it. -/
theorem readout_window (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (hidx0 : ∀ t, Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 0 ≤ t →
      t < Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0 →
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = 0)
    (hidx1 : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0) = 1)
    {t : ℝ} (ht : t ∈ Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 0)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0)) :
    (Protocol.readout W P N1 k).psi t =
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t).psi ∧
      (Protocol.readout W P N1 k).zeta 1 t =
        Readings.zeta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).P
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t) 0 ∧
      (Protocol.readout W P N1 k).M 1 t =
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t).M 0 ∧
      (Protocol.readout W P N1 k).Theta 1 t =
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t).Theta 0 ∧
      (Protocol.readout W P N1 k).Omega 1 t =
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
            t).Omega 0 := by
  obtain ⟨_, -, -, -, -, etraj, eP⟩ := Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) 0
  have hH0 : (Protocol.protocolData W.CS P N1 k).H0.tin ≤ t := by
    rw [← Protocol.tIn_zero]; exact ht.1
  rw [← etraj, ← eP]
  rcases lt_or_eq_of_le ht.2 with hlt | heq
  · have hidx := hidx0 t ht.1 hlt
    exact ⟨Bridge.readout_psi_eq W P N1 k hH0 hidx,
        Bridge.readout_zeta_eq W P N1 k hidx (0 : Fin 1),
      Bridge.readout_M_eq W P N1 k hidx (0 : Fin 1),
        Bridge.readout_Theta_eq W P N1 k hidx (0 : Fin 1),
      Bridge.readout_Omega_eq W P N1 k hidx (0 : Fin 1)⟩
  · subst heq
    exact ⟨Bridge.readout_psi_at_tB W P N1 k hH0 hidx1,
        Bridge.readout_zeta_at_tB W P N1 k hidx1 (0 : Fin 1),
      Bridge.readout_M_at_tB W P N1 k hidx1 (0 : Fin 1),
        Bridge.readout_Theta_at_tB W P N1 k hidx1 (0 : Fin 1),
      Bridge.readout_Omega_at_tB W P N1 k hidx1 (0 : Fin 1)⟩

/-- From the stage conclusions of protocol stage `0`: the times are ordered `tIn < tA < tOne < tB`,
and the growth rate of the first stage is `Γ = σ0 sin s*`. -/
theorem firstStage_times (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {D : Protocol.StageSetup.StageRunData 0} (hP : P.Admissible)
    (h : Protocol.StageSetup.StageConclusions (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0) D) :
    Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 0 <
      Protocol.Readout.tA (Protocol.protocolData W.CS P N1 k) 0 ∧
      Protocol.Readout.tA (Protocol.protocolData W.CS P N1 k) 0 <
        Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) 0 ∧
      Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) 0 <
        Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0 ∧
      (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) 0).Gam =
        P.sigma0 * Real.sin P.sStar := by
  obtain ⟨etIn, etA, etOne, etB, -, -, -⟩ :=
    Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) 0
  have hσ0pos : 0 < P.sigma0 := by
    unfold DesignParams.sigma0
    exact Real.sqrt_pos.2 (lt_of_lt_of_le one_pos hP.one_le_A0)
  have hsinpos : 0 < Real.sin P.sStar :=
    Real.sin_pos_of_pos_of_lt_pi hP.sStar_pos (hP.sStar_lt_one.trans (by cega))
  have hΓ : (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) 0).Gam =
      P.sigma0 * Real.sin P.sStar := by
    rfl
  have hΓpos : 0 < (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) 0).Gam := by
    nlinarith
  have hΛ : (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) 0).Lam = P.Lambda1 := by
    rfl
  have hbl : (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) 0).blendLen = 1 :=
    ReadoutDict.inputs_blendLen W P N1 k 0
  have hsl : (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) 0).steerLen =
      1 + 1 / P.Lambda1 := by
    rfl
  refine ⟨?_, ?_, ?_, hΓ⟩
  · rw [etIn, etA]; exact tin_lt_ta h
  · rw [etA, etOne]
    unfold Protocol.StageSetup.t1
    have : 0 < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).inp.blendLen /
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).inp.Gam := by
      change 0 < (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) 0).blendLen /
          (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) 0).Gam
      rw [hbl]; exact div_pos one_pos hΓpos
    linarith
  · rw [etOne, etB]
    unfold Protocol.StageSetup.tb
    have : 0 < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).inp.steerLen /
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).inp.Gam := by
      change 0 < (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) 0).steerLen /
          (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) 0).Gam
      rw [hsl]
      exact div_pos (by have := hP.Lambda1_pos; positivity) hΓpos
    linarith

/-- On the first stage window the readout covector of layer `1` is the unit vector
`unitAt (s* - ψ(t))`, its length is one, `|s* - ψ| < π/2`, and its polar angle `phi 1 t` is
`s* - ψ(t)`. -/
private theorem zeta_window (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (C : StageAnalysis.HypConsts)
    (hidx0 : ∀ t, Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 0 ≤ t →
      t < Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0 →
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = 0)
    (hidx1 : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0) = 1)
    (hL : FirstStageTerminal P N1 C (Protocol.protocolData W.CS P N1 k)) {t : ℝ}
    (ht : t ∈ Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 0)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0)) :
    (Protocol.readout W P N1 k).zeta 1 t =
      Mat2.unitAt (P.sStar - (Protocol.readout W P N1 k).psi t) ∧
      |P.sStar - (Protocol.readout W P N1 k).psi t| < Real.pi / 2 ∧
          ‖(Protocol.readout W P N1 k).zeta 1 t‖ = 1 ∧
      (Protocol.readout W P N1 k).phi 1 t = P.sStar - (Protocol.readout W P N1 k).psi t := by
  obtain ⟨etIn, -, -, etB, -, -, -⟩ := Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) 0
  obtain ⟨rpsi, rzeta, -, -, -⟩ := readout_window W P N1 k hidx0 hidx1 ht
  have ht' := ht
  rw [etIn, etB] at ht'
  obtain ⟨h1, h2⟩ := hL.rigid t ht'
  rw [← rzeta, ← rpsi] at h1
  rw [← rpsi] at h2
  have hn : ‖(Protocol.readout W P N1 k).zeta 1 t‖ = 1 := by
    rw [h1]
    have hq := normSq_coord (Mat2.unitAt (P.sStar - (Protocol.readout W P N1 k).psi t))
    rw [(Mat2.unitAt_coord _).1, (Mat2.unitAt_coord _).2, Real.sin_sq_add_cos_sq] at hq
    have hnn := norm_nonneg (Mat2.unitAt (P.sStar - (Protocol.readout W P N1 k).psi t))
    nlinarith
  refine ⟨h1, h2, hn, ?_⟩
  change Real.arcsin ((Mat2.unitVec ((Protocol.readout W P N1 k).zeta 1 t)) 0) = _
  have hu : Mat2.unitVec ((Protocol.readout W P N1 k).zeta 1 t) =
      (Protocol.readout W P N1 k).zeta 1 t := by
    unfold Mat2.unitVec; rw [hn, div_one, one_smul]
  rw [hu, h1, (Mat2.unitAt_coord _).1]
  rw [abs_lt] at h2
  exact Real.arcsin_sin h2.1.le h2.2.le

/-- Values of the readout at the end `tB 0` of the first stage: `ψ = s*`, the covector of layer `1`
is `e 1` (length one, `ρ = 0`), and the flow map, the amplitudes and `Aamp = N1 Pamp` are those of
the stage trajectory at `tb`. -/
private theorem at_tb (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (C : StageAnalysis.HypConsts)
    (hidx0 : ∀ t, Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 0 ≤ t →
      t < Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0 →
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = 0)
    (hidx1 : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0) = 1)
    (hL : FirstStageTerminal P N1 C (Protocol.protocolData W.CS P N1 k))
    (htin_tb : (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 0) ≤
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0)) :
    (Protocol.readout W P N1 k).psi (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0) =
      P.sStar ∧
      (Protocol.readout W P N1 k).zeta 1
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0) = e 1 ∧
      ‖(Protocol.readout W P N1 k).zeta 1
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0)‖ = 1 ∧
      (Protocol.readout W P N1 k).rho 1
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0) = 0 ∧
      (Protocol.readout W P N1 k).M 1 (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0) =
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
            (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0)).M 0 ∧
      (Protocol.readout W P N1 k).Pamp 1
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0) =
        Readings.Pamp ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
            (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0)) 0 ∧
      (Protocol.readout W P N1 k).Aamp P N1 1
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0) =
        N1 * Readings.Pamp ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
            (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0)) 0 ∧
      (Protocol.readout W P N1 k).Omega 1
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0) =
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
            (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0)).Omega 0 := by
  obtain ⟨-, -, -, etB, -, -, -⟩ := Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) 0
  have htb_mem : (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0) ∈
      Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 0)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0) := ⟨htin_tb, le_rfl⟩
  obtain ⟨rpsi, -, rM, rTheta, rOmega⟩ := readout_window W P N1 k hidx0 hidx1 htb_mem
  obtain ⟨z1, -, zn, -⟩ := zeta_window W P N1 k C hidx0 hidx1 hL htb_mem
  have hpsi : (Protocol.readout W P N1 k).psi
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0) = P.sStar := by
    rw [rpsi, etB]; exact hL.psi_tb
  have hz : (Protocol.readout W P N1 k).zeta 1
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0) = e 1 := by
    rw [z1, hpsi, sub_self]
    apply Mat2.ext_coord
    · rw [(Mat2.unitAt_coord 0).1, Real.sin_zero, Mat2.e_apply]; simp
    · rw [(Mat2.unitAt_coord 0).2, Real.cos_zero, Mat2.e_apply]; simp
  have hPamp : (Protocol.readout W P N1 k).Pamp 1
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0) =
      Readings.Pamp ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
            (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0)) 0 := by
    unfold SkeletonReadout.Pamp Readings.Pamp
    rw [rTheta]
  refine ⟨hpsi, hz, zn, ?_, rM, hPamp, ?_, rOmega⟩
  · unfold SkeletonReadout.rho
    rw [zn, Real.log_one]
  · unfold SkeletonReadout.Aamp
    rw [ite_eq_right one_ne_zero, zn, mul_one, ← hPamp]
    rfl

/-- Base case of Lemma S: the stage conclusions of protocol stage `0`, the terminal facts
`FirstStageTerminal` and the constant signs `BaseConsts` give the induction hypothesis
`StageAnalysis.HypH C P N1 k S 2` for the readout `S` of the protocol. -/
theorem hypH_two_of_firstStage (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (C : StageAnalysis.HypConsts) {D : Protocol.StageSetup.StageRunData 0} (hP : P.Admissible)
    (hidx0 : ∀ t, Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 0 ≤ t →
      t < Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0 →
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = 0)
    (hidx1 : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0) = 1)
    (h : Protocol.StageSetup.StageConclusions (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0) D)
    (hL : FirstStageTerminal P N1 C (Protocol.protocolData W.CS P N1 k)) (hC : BaseConsts C P) :
    StageAnalysis.HypH C P N1 k (Protocol.readout W P N1 k) 2 := by
  obtain ⟨etIn, etA, -, etB, -, -, -⟩ := Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) 0
  obtain ⟨htin_ta, hta_t1, ht1_tb, hΓ⟩ := firstStage_times W P N1 k hP h
  have htin_tb : (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 0) ≤
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0) :=
    (htin_ta.trans (hta_t1.trans ht1_tb)).le
  obtain ⟨hpsi_tb, hzeta_tb, hnorm_tb, hrho_tb, hM_tb, hPamp_tb, hAamp_tb, hOmega_tb⟩ :=
    at_tb W P N1 k C hidx0 hidx1 hL htin_tb
  have hT1 : (Protocol.readout W P N1 k).tIn 1 =
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 0) :=
    Bridge.readout_tIn_succ W P N1 k 0
  have hT2 : (Protocol.readout W P N1 k).tIn 2 =
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0) := by
    rw [Bridge.readout_tIn_succ, Protocol.tIn_succ]
  have hTB1 : (Protocol.readout W P N1 k).tB 1 =
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0) :=
    Bridge.readout_tB_succ W P N1 k 0
  have hTA1 : (Protocol.readout W P N1 k).tA 1 =
      Protocol.Readout.tA (Protocol.protocolData W.CS P N1 k) 0 := Bridge.readout_tA_succ W P N1 k 0
  have hTO1 : (Protocol.readout W P N1 k).tOne 1 =
      Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) 0 :=
    Bridge.readout_tOne_succ W P N1 k 0
  have hsig1 : (Protocol.readout W P N1 k).sigma 1 =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).sigma
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th :=
    Bridge.readout_sigma_succ W P N1 k 0
  have hsig0 : (Protocol.readout W P N1 k).sigma 0 = P.sigma0 := rfl
  have hσ0pos : 0 < P.sigma0 := by
    unfold DesignParams.sigma0
    exact Real.sqrt_pos.2 (lt_of_lt_of_le one_pos hP.one_le_A0)
  have hGam1 : (Protocol.readout W P N1 k).Gam P N1 k 1 = P.sigma0 * Real.sin P.sStar := by rfl
  have hGam1pos : 0 < (Protocol.readout W P N1 k).Gam P N1 k 1 := by
    rw [hGam1]
    exact mul_pos hσ0pos (Real.sin_pos_of_pos_of_lt_pi hP.sStar_pos (hP.sStar_lt_one.trans (by
      cega)))
  have hMinv_def : ∀ t, (Protocol.readout W P N1 k).Minv 1 t =
      Mat2.transpose (Mat2.cotrans ((Protocol.readout W P N1 k).M 1 t)) := fun t ↦ rfl
  have he1_0 : (e 1 : R2) 0 = 0 := by rw [Mat2.e_apply]; simp
  have he1_1 : (e 1 : R2) 1 = 1 := by rw [Mat2.e_apply]; simp
  have hN1eq : N P N1 1 = N1 := rfl
  have vac1 : ∀ j : ℕ, 2 ≤ j → j ≤ 2 - 1 → False := by intro j hj hj2; omega
  have vac0 : ∀ j : ℕ, 1 ≤ j → j ≤ 2 - 2 → False := by intro j hj hj2; omega
  exact {
    two_le := le_rfl
    times := by grind
    tIn_one := Bridge.readout_tIn_one W P N1 k
    sigma_pos := by
      intro n hn
      rcases Nat.lt_or_ge n 1 with h0 | h1
      · have : n = 0 := by omega
        subst this
        rw [hsig0]
        exact hσ0pos
      · have : n = 1 := by omega
        subst this
        rw [hsig1]
        exact hL.sigma_pos
    sigma_zero := hsig0
    det_one := by
      intro j hj hj2
      have : j = 1 := by omega
      subst this
      rw [hT2, hM_tb, etB]
      exact hL.det_tb
    inv_frame := by
      intro j hj hj2
      have : j = 1 := by omega
      subst this
      rw [hMinv_def, hT2, hM_tb, etB]
      exact CloseLanding.comp_transpose_cotrans_of_det (by rw [hL.det_tb]; exact one_ne_zero)
    norm_frame := by
      intro j hj hj2
      have : j = 1 := by omega
      subst this
      rw [hMinv_def, hT2, hM_tb, etB]
      exact ⟨hL.normM_tb, hL.normMinv_tb⟩
    zeta2_floor := by
      intro j hj hj2
      have : j = 1 := by omega
      subst this
      rw [hT2, hzeta_tb, he1_1]
      exact hC.zeta2Floor_le
    zeta_len := by
      intro j hj hj2
      have : j = 1 := by omega
      subst this
      rw [hT2, hnorm_tb]
      exact ⟨hC.lenLo_le, hC.one_le_lenHi⟩
    P_pos := by
      intro j hj hj2
      have : j = 1 := by omega
      subst this
      rw [hT2, hPamp_tb, etB]
      unfold Readings.Pamp
      linarith [hL.Theta_tb]
    psi_abs := by
      rw [hT2, hpsi_tb]
      exact hC.sStar_le_psiMax
    psi_window := by
      rw [hT2, hpsi_tb]
      have hs := hP.sStar_pos
      have hτ := hC.psiTol_nonneg
      constructor <;> nlinarith
    ramp_done := by
      intro n hn hn2
      have : n = 1 := by omega
      subst this
      refine ⟨hGam1pos, ?_⟩
      rw [hGam1, hT1, hTA1, etIn, etA]
      exact hL.ta_ge
    stage_len := by omega
    land_zeta1 := by grind
    land_phi := by
      rw [show (2 : ℕ) - 1 = 1 from rfl, hT2,
        (zeta_window W P N1 k C hidx0 hidx1 hL ⟨htin_tb, le_rfl⟩).2.2.2, hpsi_tb, sub_self]
    land_Omega := by
      rw [show (2 : ℕ) - 1 = 1 from rfl, hT2, hOmega_tb, etB]
      exact traj_landing h
    land_rho := by
      rw [show (2 : ℕ) - 1 = 1 from rfl, hT2, hrho_tb]
      exact ⟨hC.rhoLandLo_le, hC.rhoLandHi_ge⟩
    land_gain := by
      rw [show (2 : ℕ) - 1 = 1 from rfl, hT2, hPamp_tb, hN1eq, etB]
      exact hL.gain_tb
    clock_all := by
      intro j hj hj2
      have : j = 1 := by omega
      subst this
      rw [hsig1, hN1eq]
      exact hL.clock
    clock_sep := by
      intro j hj hj2
      have : j = 1 := by omega
      subst this
      rw [show (1 : ℕ) - 1 = 0 from rfl, hsig0, hsig1]
      exact hL.sep
    land_Aratio := by
      rw [show (2 : ℕ) - 1 = 1 from rfl, hT2, hAamp_tb, hsig1, etB]
      exact hL.Aratio
    rho_anchor := by
      intro j hj hj2
      have : j = 1 := by omega
      subst this
      rw [hTB1, hrho_tb]
      exact ⟨hC.rhoLandLo_le, hC.rhoLandHi_ge⟩
    gain_anchor := by
      intro j hj hj2
      have : j = 1 := by omega
      subst this
      rw [hTB1, hPamp_tb, hN1eq, etB]
      exact hL.gain_tb
    A_anchor := by
      intro j hj hj2
      have : j = 1 := by omega
      subst this
      rw [hTB1, hAamp_tb, hsig1, etB]
      exact hL.Aratio
    vartheta_anchor := fun j hj hj2 ↦ (vac1 j hj hj2).elim
    vartheta_upper := fun j hj hj2 ↦ (vac1 j hj hj2).elim
    vartheta_antitone := fun j hj hj2 ↦ (vac1 j hj hj2).elim
    vartheta_lograte := fun j hj hj2 ↦ (vac1 j hj hj2).elim
    vartheta_one := by
      intro t ht
      rw [hT1, hT2] at ht
      rw [Bridge.vartheta_one, (zeta_window W P N1 k C hidx0 hidx1 hL ht).2.2.2]
      ring
    Omega_anchor := fun j hj hj2 ↦ (vac0 j hj hj2).elim
    Omega_monotone := fun j hj hj2 ↦ (vac0 j hj hj2).elim
    Omega_incr := fun j hj hj2 ↦ (vac0 j hj hj2).elim
    rho_monotone := fun j hj hj2 ↦ (vac0 j hj hj2).elim
    rho_incr := fun j hj hj2 ↦ (vac0 j hj hj2).elim
    P_pos_after := fun j hj hj2 ↦ (vac0 j hj hj2).elim
    logP := fun j hj hj2 ↦ (vac0 j hj hj2).elim
    Aratio_old := fun j hj hj2 ↦ (vac0 j hj hj2).elim
    past_phi := fun j hj hj2 ↦ (vac0 j hj hj2).elim
    past_Omega := fun j hj hj2 ↦ (vac0 j hj hj2).elim
    rigid_base := by
      intro t ht
      rw [hT1, hT2] at ht
      exact (zeta_window W P N1 k C hidx0 hidx1 hL ht).2.2.1
    shear_mass := fun j hj hj2 ↦ (vac1 j hj hj2).elim }

end BaseCase
end StageAux
end Skeleton
end AffineCore
