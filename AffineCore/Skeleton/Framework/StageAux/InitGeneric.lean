/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.PlantBridge

public import AffineCore.Skeleton.Statement.StageAnalysis.HypShape
import AffineCore.Skeleton.Framework.PlantFacts
public import AffineCore.Skeleton.Framework.StageAux.Bridge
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
# The planted state of a generic stage

`PlantingFacts` lists what is known about the planted state of protocol stage `n + 1`: the old
layers as they landed (frames, covectors, amplitudes, the landed layer `n` with zero tilt and
vorticity, `ρ`, amplitude and gradient ratio in their windows), the window for `ψ`, and the new
layer with identity flow map, unit covector, the seed and the growing-mode vorticity.
`planting_facts_of_hypH` derives them from `HypH` at stage `n + 2`.
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace InitGeneric

/-- Facts about the planted state of protocol stage `n + 1`: old frames and covectors, positive
amplitudes, `ψ` window, the landed layer `n`, and the new layer planted on its growing mode. -/
structure PlantingFacts (C : StageAnalysis.HypConsts) (W : StageWindows) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (n : ℕ) : Prop where

  /-- At the planting of stage `n+1`, every inherited flow map has determinant one. -/
  det_one : ∀ i : Fin (n + 2), i.val ≤ n →
    Mat2.det ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0.M i) = 1

  /-- At planting, every inherited flow map and its transposed cotransform are two-sided
  inverses. -/
  inv_frame : ∀ i : Fin (n + 2), i.val ≤ n →
    ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0.M i).comp
      (Mat2.transpose (Mat2.cotrans
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0.M i))) =
      ContinuousLinearMap.id ℝ R2 ∧
    (Mat2.transpose (Mat2.cotrans
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0.M i))).comp
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0.M i) =
      ContinuousLinearMap.id ℝ R2

  /-- Inherited maps and their inverse formulas satisfy the base norm-one bound or the later
  `CK/sTilt` bound. -/
  norm_frame : ∀ i : Fin (n + 2), i.val ≤ n →
    ‖(Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0.M i‖ ≤
      (if i.val + 1 ≤ 1 then 1 else C.CK / (Protocol.readout W P N1 k).sTilt P N1 k (i.val + 1)) ∧
    ‖Mat2.transpose (Mat2.cotrans
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0.M i))‖ ≤
      (if i.val + 1 ≤ 1 then 1 else C.CK / (Protocol.readout W P N1 k).sTilt P N1 k (i.val + 1))

  /-- Every inherited covector at planting has vertical component at least `zeta2Floor`. -/
  zeta2_floor : ∀ i : Fin (n + 2), i.val ≤ n →
    C.zeta2Floor ≤
    (Readings.zeta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0 i) 1

  /-- Every inherited covector length at planting lies in `[lenLo,lenHi]`. -/
  zeta_len : ∀ i : Fin (n + 2), i.val ≤ n →
    C.lenLo ≤
      ‖Readings.zeta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0 i‖ ∧
      ‖Readings.zeta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0 i‖ ≤ C.lenHi

  /-- Every inherited layer has positive amplitude at planting. -/
  P_pos : ∀ i : Fin (n + 2), i.val ≤ n →
    0 < Readings.Pamp (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0 i

  /-- The planted base angle has absolute value at most `psiMax`. -/
  psi_abs : |(Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0.psi| ≤
    C.psiMax

  /-- The planted base angle lies within relative tolerance `psiTol` of `sStar`. -/
  psi_window : (1 - C.psiTol) * P.sStar ≤
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0.psi ∧
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0.psi ≤
    (1 + C.psiTol) * P.sStar

  /-- The lowest inherited covector retains unit length at planting. -/
  rigid_base :
    ‖Readings.zeta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0 ⟨0, by omega⟩‖ = 1

  /-- The previously landed layer, indexed by `n`, has zero horizontal covector component at
  planting. -/
  land_zeta1 :
    (Readings.zeta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0 ⟨n,
        by omega⟩) 0 = 0

  /-- The previously landed layer has zero arcsine polar angle at planting. -/
  land_phi :
    Real.arcsin
    ((Readings.ehat (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0 ⟨n,
        by omega⟩) 0) = 0

  /-- The previously landed layer has zero vorticity at planting. -/
  land_Omega : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0.Omega
    ⟨n, by omega⟩ = 0

  /-- The previously landed layer's log covector length lies in its landing band at planting. -/
  land_rho : C.rhoLandLo ≤ Readings.rho
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0 ⟨n, by omega⟩ ∧
    Readings.rho (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0 ⟨n, by omega⟩ ≤
      C.rhoLandHi

  /-- The previously landed amplitude lies in the gain band scaled by `N_(n+1)^(-7/8)`. -/
  land_gain : C.gainLo * N P N1 (n + 1) ^ (-(7 : ℝ) / 8) ≤
    Readings.Pamp (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0
    ⟨n, by omega⟩ ∧
    Readings.Pamp (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0
      ⟨n, by omega⟩ ≤ C.gainHi * N P N1 (n + 1) ^ (-(7 : ℝ) / 8)

  /-- The previously landed gradient ratio, normalized by `sigma_(n+1)²`, lies in
  `[1-aTolLand,1]`. -/
  land_Aratio : 1 - C.aTolLand ≤
    Readings.Aamp (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0 ⟨n, by omega⟩ /
    (Protocol.readout W P N1 k).sigma (n + 1) ^ 2 ∧
    Readings.Aamp (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0 ⟨n, by omega⟩ /
      (Protocol.readout W P N1 k).sigma (n + 1) ^ 2 ≤ 1

  /-- The new top layer is planted with identity flow map. -/
  top_M : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0.M
    (Fin.last (n + 1)) = ContinuousLinearMap.id ℝ R2

  /-- The new top flow map has determinant one. -/
  top_det :
    Mat2.det ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0.M
      (Fin.last (n + 1))) = 1

  /-- The new top covector is the unit vector at the stage input angle. -/
  top_zeta :
    Readings.zeta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0
    (Fin.last (n + 1)) = Mat2.unitAt
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.sAngle

  /-- The new top covector has unit length. -/
  top_zeta_norm :
    ‖Readings.zeta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0
    (Fin.last (n + 1))‖ = 1

  /-- The new top amplitude `Theta` is exactly the input seed. -/
  top_Theta : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0.Theta
    (Fin.last (n + 1)) =
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.seed

  /-- The new top vorticity is the planted growing-mode slope times the input seed. -/
  top_Omega : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0.Omega
    (Fin.last (n + 1)) =
    Readings.ustar (Protocol.protocolData W.CS P N1 k).pr.eta
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1))
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0
      (Fin.last (n + 1)) *
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.seed

/-- Every stage trajectory starts at the planted state. -/
theorem traj_tIn_eq_x0 (pd : Protocol.ProtocolData) (n : ℕ) :
    (Protocol.Readout.stageOut pd n).traj (Protocol.Readout.tIn pd n) =
      (Protocol.Readout.stageSetup pd n).x0 := by
  obtain ⟨htin, -, -, -, -, htraj, -⟩ := Bridge.stage_times_eq pd n
  rw [htraj, htin, Protocol.traj_tin]

/-- The planting of a stage output is that of its setup. -/
theorem stageOut_P_eq (pd : Protocol.ProtocolData) (n : ℕ) :
    (Protocol.Readout.stageOut pd n).P = (Protocol.Readout.stageSetup pd n).P :=
  (Bridge.stage_times_eq pd n).2.2.2.2.2.2

/-- Under `HypH` at stage `m`, every planting time `tIn j` with `1 ≤ j ≤ m` is at least `tIn 1`. -/
theorem tIn_one_le {C : StageAnalysis.HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} (hH : StageAnalysis.HypH C P N1 k S m) :
    ∀ j : ℕ, 1 ≤ j → j ≤ m → S.tIn 1 ≤ S.tIn j := by
  intro j hj hjm
  induction j with
  | zero => exact absurd hj (by omega)
  | succ j ih =>
    rcases Nat.lt_or_ge j 1 with hlt | hge
    · have : j = 0 := by omega
      subst this; exact le_rfl
    · obtain ⟨h1, h2, h3, h4⟩ := hH.times j hge (by omega)
      have := ih hge (by omega)
      linarith

/-- `HypH` at stage `n + 2` and the stage index at the planting time give `PlantingFacts`. -/
theorem planting_facts_of_hypH {C : StageAnalysis.HypConsts} {W : StageWindows} {P : DesignParams}
    {N1 : ℝ} {k : ℕ → ℕ} {n : ℕ}
    (hH : StageAnalysis.HypH C P N1 k (Protocol.readout W P N1 k) (n + 2))
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1)) = n + 1) :
    PlantingFacts C W P N1 k n := by
  have htIn : (Protocol.readout W P N1 k).tIn (n + 2) =
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1) :=
    Bridge.readout_tIn_succ W P N1 k (n + 1)
  have hx0 := traj_tIn_eq_x0 (Protocol.protocolData W.CS P N1 k) (n + 1)
  have hP := stageOut_P_eq (Protocol.protocolData W.CS P N1 k) (n + 1)
  have hM : ∀ i : Fin (n + 2),
      (Protocol.readout W P N1 k).M (i.val + 1) ((Protocol.readout W P N1 k).tIn (n + 2)) =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0.M i := by
    intro i; rw [htIn, Bridge.readout_M_eq W P N1 k hidx i, hx0]
  have hMinv : ∀ i : Fin (n + 2),
      (Protocol.readout W P N1 k).Minv (i.val + 1) ((Protocol.readout W P N1 k).tIn (n + 2)) =
        Mat2.transpose (Mat2.cotrans
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0.M i)) := by
    intro i; rw [htIn, Bridge.readout_Minv_eq W P N1 k hidx i, hx0]
  have hzeta : ∀ i : Fin (n + 2),
      (Protocol.readout W P N1 k).zeta (i.val + 1) ((Protocol.readout W P N1 k).tIn (n + 2)) =
        Readings.zeta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0 i := by
    intro i; rw [htIn, Bridge.readout_zeta_eq W P N1 k hidx i, hx0, hP]
  have hphi : ∀ i : Fin (n + 2),
      (Protocol.readout W P N1 k).phi (i.val + 1) ((Protocol.readout W P N1 k).tIn (n + 2)) =
        Real.arcsin
        ((Readings.ehat (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0 i) 0) := by
    intro i; rw [htIn, Bridge.readout_phi_eq W P N1 k hidx i, hx0, hP]
  have hOmega : ∀ i : Fin (n + 2),
      (Protocol.readout W P N1 k).Omega (i.val + 1) ((Protocol.readout W P N1 k).tIn (n + 2)) =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0.Omega i := by
    intro i; rw [htIn, Bridge.readout_Omega_eq W P N1 k hidx i, hx0]
  have hPamp : ∀ i : Fin (n + 2),
      (Protocol.readout W P N1 k).Pamp (i.val + 1) ((Protocol.readout W P N1 k).tIn (n + 2)) =
        Readings.Pamp (Protocol.Readout.stageSetup
          (Protocol.protocolData W.CS P N1 k) (n + 1)).x0 i := by
    intro i; rw [htIn, Bridge.readout_Pamp_eq W P N1 k hidx i, hx0]
  have hrho : ∀ i : Fin (n + 2),
      (Protocol.readout W P N1 k).rho (i.val + 1) ((Protocol.readout W P N1 k).tIn (n + 2)) =
        Readings.rho (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0 i := by
    intro i; rw [htIn, Bridge.readout_rho_eq W P N1 k hidx i, hx0, hP]
  have hAamp : ∀ i : Fin (n + 2),
      (Protocol.readout W P N1 k).Aamp P N1 (i.val + 1) ((Protocol.readout W P N1 k).tIn (n + 2)) =
        Readings.Aamp (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0 i := by
    intro i; rw [htIn, Bridge.readout_Aamp_eq_Aamp W P N1 k hidx i, hx0, hP]
  have hpsi : (Protocol.readout W P N1 k).psi ((Protocol.readout W P N1 k).tIn (n + 2)) =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0.psi := by
    have hle : (Protocol.protocolData W.CS P N1 k).H0.tin ≤
        Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1) := by
      rw [Bridge.protocolData_tin, ← htIn, ← hH.tIn_one]
      exact tIn_one_le hH (n + 2) (by omega) le_rfl
    rw [htIn, Bridge.readout_psi_eq W P N1 k hle hidx, hx0]
  have htop := Protocol.setupFrom_x0_top (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).schedule
    (Protocol.advance (Protocol.Readout.hist (Protocol.protocolData W.CS P N1 k) n)
      (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) n))
  rw [← Protocol.stageSetup_succ (Protocol.protocolData W.CS P N1 k) n] at htop
  have htin' : (Protocol.advance (Protocol.Readout.hist (Protocol.protocolData W.CS P N1 k) n)
      (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) n)).tin =
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1) := by rfl
  rw [htin'] at htop
  obtain ⟨tM, tdet, tzeta, tnorm, tTheta, tOmega⟩ := htop
  refine
    { det_one := ?_, inv_frame := ?_, norm_frame := ?_, zeta2_floor := ?_, zeta_len := ?_,
      P_pos := ?_, psi_abs := ?_, psi_window := ?_, rigid_base := ?_, land_zeta1 := ?_,
      land_phi := ?_, land_Omega := ?_, land_rho := ?_, land_gain := ?_, land_Aratio := ?_,
      top_M := tM, top_det := tdet, top_zeta := tzeta, top_zeta_norm := tnorm, top_Theta := tTheta,
      top_Omega := tOmega }
  · intro i hi
    rw [← hM i]; exact hH.det_one (i.val + 1) (by omega) (by omega)
  · intro i hi
    rw [← hMinv i, ← hM i]; exact hH.inv_frame (i.val + 1) (by omega) (by omega)
  · intro i hi
    rw [← hMinv i, ← hM i]; exact hH.norm_frame (i.val + 1) (by omega) (by omega)
  · intro i hi
    rw [← hzeta i]; exact hH.zeta2_floor (i.val + 1) (by omega) (by omega)
  · intro i hi
    rw [← hzeta i]; exact hH.zeta_len (i.val + 1) (by omega) (by omega)
  · intro i hi
    rw [← hPamp i]; exact hH.P_pos (i.val + 1) (by omega) (by omega)
  · rw [← hpsi]; exact hH.psi_abs
  · rw [← hpsi]; exact hH.psi_window
  · rw [← hzeta ⟨0, by omega⟩]
    have h := hH.rigid_base ((Protocol.readout W P N1 k).tIn (n + 2))
        ⟨tIn_one_le hH (n + 2) (by omega) le_rfl, le_rfl⟩
    exact h
  · have h := hH.land_zeta1
    rw [show n + 2 - 1 = (⟨n, by omega⟩ : Fin (n + 2)).val + 1 from rfl, hzeta] at h
    exact h
  · have h := hH.land_phi
    rw [show n + 2 - 1 = (⟨n, by omega⟩ : Fin (n + 2)).val + 1 from rfl, hphi] at h
    exact h
  · have h := hH.land_Omega
    rw [show n + 2 - 1 = (⟨n, by omega⟩ : Fin (n + 2)).val + 1 from rfl, hOmega] at h
    exact h
  · have h := hH.land_rho
    rw [show n + 2 - 1 = (⟨n, by omega⟩ : Fin (n + 2)).val + 1 from rfl, hrho] at h
    exact h
  · have h := hH.land_gain
    rw [show n + 2 - 1 = (⟨n, by omega⟩ : Fin (n + 2)).val + 1 from rfl, hPamp] at h
    exact h
  · have h := hH.land_Aratio
    rw [show n + 2 - 1 = (⟨n, by omega⟩ : Fin (n + 2)).val + 1 from rfl, hAamp] at h
    exact h

end InitGeneric
end StageAux
end Skeleton
end AffineCore
