/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.HypShape
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.PlantBridge
public import AffineCore.Skeleton.Framework.ReadoutAt
import AffineCore.Skeleton.Framework.PlantFacts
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
# The landing state carries `HypH` to the next stage

`LandingFacts` lists what is known about the state `xb` of protocol stage `n` at its end `tb`: unit
determinants and bounded frames, covector floors and lengths, positive amplitudes, the window for
`ψ`, the landed top layer (`ζ 0 = 0`, zero tilt and vorticity, `ρ` and amplitude in their windows,
gradient ratio near one) and the new clock size. `LandingConclusions` is the part of `HypH` at the
next stage that is read at its planting time. `close_h2` turns the first into the second through the
hand-over of the readout at `tIn (n + 2)` (`readout_*_tIn_succ`).
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace CloseLanding

/-- Facts about the end state `xb` of stage `n` with planting `Q`: frame bounds, covector floors and
lengths, `Pamp > 0`, the window for `ψ`, the landed top layer and its anchors, and the new clock
window and separation. -/
structure LandingFacts (C : StageAnalysis.HypConsts) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) {n : ℕ} (Q : Planting (n + 1)) (xb : StageState (n + 1)) : Prop where

  /-- Every flow map of the terminal state `xb` has determinant one. -/
  det_one : ∀ i : Fin (n + 1), Mat2.det (xb.M i) = 1

  /-- The terminal flow maps and cotransforms satisfy the base norm-one cap or the later
  `CK/sTilt` cap. -/
  norm_frame : ∀ i : Fin (n + 1),
    ‖xb.M i‖ ≤ (if i.val + 1 ≤ 1 then 1 else C.CK / S.sTilt P N1 k (i.val + 1)) ∧
    ‖Mat2.cotrans (xb.M i)‖ ≤ (if i.val + 1 ≤ 1 then 1 else C.CK / S.sTilt P N1 k (i.val + 1))

  /-- Every terminal covector has vertical component at least `zeta2Floor`. -/
  zeta2_floor : ∀ i : Fin (n + 1), C.zeta2Floor ≤ (Readings.zeta Q xb i) 1

  /-- Every terminal covector length lies in `[lenLo,lenHi]`. -/
  zeta_len : ∀ i : Fin (n + 1), C.lenLo ≤ ‖Readings.zeta Q xb i‖ ∧ ‖Readings.zeta Q xb i‖ ≤ C.lenHi

  /-- Every layer of the terminal state has positive amplitude `Pamp`. -/
  P_pos : ∀ i : Fin (n + 1), 0 < Readings.Pamp xb i

  /-- The terminal base angle has absolute value at most `psiMax`. -/
  psi_abs : |xb.psi| ≤ C.psiMax

  /-- The terminal base angle lies within relative tolerance `psiTol` of `sStar`. -/
  psi_window : (1 - C.psiTol) * P.sStar ≤ xb.psi ∧ xb.psi ≤ (1 + C.psiTol) * P.sStar

  /-- The newest terminal covector has zero horizontal component. -/
  land_zeta1 : (Readings.zeta Q xb (Fin.last n)) 0 = 0

  /-- The arcsine of the newest terminal unit covector's horizontal component is zero. -/
  land_phi : Real.arcsin ((Readings.ehat Q xb (Fin.last n)) 0) = 0

  /-- The newest layer has zero terminal vorticity. -/
  land_Omega : xb.Omega (Fin.last n) = 0

  /-- The logarithm of the newest terminal covector length lies in its landing band. -/
  land_rho : C.rhoLandLo ≤ Real.log ‖Readings.zeta Q xb (Fin.last n)‖ ∧
    Real.log ‖Readings.zeta Q xb (Fin.last n)‖ ≤ C.rhoLandHi

  /-- The newest terminal amplitude lies in the gain band scaled by `N_(n+1)^(-7/8)`. -/
  land_gain : C.gainLo * (N P N1 (n + 1)) ^ (-(7 : ℝ) / 8) ≤ Readings.Pamp xb (Fin.last n) ∧
    Readings.Pamp xb (Fin.last n) ≤ C.gainHi * (N P N1 (n + 1)) ^ (-(7 : ℝ) / 8)

  /-- The newest terminal product `N*‖ζ‖*Pamp`, divided by `sigma_(n+1)²`, lies in
  `[1-aTolLand,1]`. -/
  land_Aratio :
    1 - C.aTolLand ≤ N P N1 (n + 1) * ‖Readings.zeta Q xb (Fin.last n)‖ *
      Readings.Pamp xb (Fin.last n) /
        S.sigma (n + 1) ^ 2 ∧
      N P N1 (n + 1) * ‖Readings.zeta Q xb (Fin.last n)‖ * Readings.Pamp xb (Fin.last n) /
        S.sigma (n + 1) ^ 2 ≤ 1

  /-- The new clock square lies in the clock band scaled by `N_(n+1)^beta`. -/
  clock_new : C.clockLo * (N P N1 (n + 1)) ^ beta ≤ S.sigma (n + 1) ^ 2 ∧
    S.sigma (n + 1) ^ 2 ≤ C.clockHi * (N P N1 (n + 1)) ^ beta

  /-- The new clock satisfies both linear separation from `sigma_n` and `sigma_n^3 ≤
  sigma_(n+1)`. -/
  clock_sep_new : S.sigma n ≤ C.sigmaSep * S.sigma (n + 1) ∧ S.sigma n ^ 3 ≤ S.sigma (n + 1)

  /-- The terminal angle between the newest and previous unit covectors exceeds
  `varthetaLandLo*sTilt_(n+1)`. -/
  vartheta_anchor_new : C.varthetaLandLo * S.sTilt P N1 k (n + 1) ≤
    Real.arcsin ((Readings.ehat Q xb (Fin.last n)) 0) -
      Real.arcsin ((Readings.ehat Q xb ⟨n - 1, by omega⟩) 0)

  /-- The previous layer's terminal vorticity lies in the landing band scaled by `sigma_n`. -/
  Omega_anchor_new : C.OmegaLandLo * S.sigma n ≤ xb.Omega ⟨n - 1, by omega⟩ ∧
    xb.Omega ⟨n - 1, by omega⟩ ≤ C.OmegaLandHi * S.sigma n

/-- The clauses of `HypH` at stage `m` read at `tIn m`: frames, covectors, amplitudes, `ψ`, the
landed layer `m - 1`, the clock windows and separations, and the anchors of the earlier layers. -/
structure LandingConclusions (C : StageAnalysis.HypConsts) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) : Prop where
  /-- At `tIn m`, every layer `1 ≤ j < m` has flow-map determinant one. -/
  det_one : ∀ j, 1 ≤ j → j < m → Mat2.det (S.M j (S.tIn m)) = 1
  /-- At `tIn m`, the recorded flow map and inverse are two-sided inverses for every earlier
  layer. -/
  inv_frame : ∀ j, 1 ≤ j → j < m →
    (S.M j (S.tIn m)).comp (S.Minv j (S.tIn m)) = ContinuousLinearMap.id ℝ _ ∧
    (S.Minv j (S.tIn m)).comp (S.M j (S.tIn m)) = ContinuousLinearMap.id ℝ _
  /-- At `tIn m`, earlier flow maps and inverses have norm at most one for the base layer and
  `CK/sTilt` thereafter. -/
  norm_frame : ∀ j, 1 ≤ j → j < m →
    ‖S.M j (S.tIn m)‖ ≤ (if j ≤ 1 then 1 else C.CK / S.sTilt P N1 k j) ∧
    ‖S.Minv j (S.tIn m)‖ ≤ (if j ≤ 1 then 1 else C.CK / S.sTilt P N1 k j)
  /-- At `tIn m`, every earlier covector has vertical component at least `zeta2Floor`. -/
  zeta2_floor : ∀ j, 1 ≤ j → j < m → C.zeta2Floor ≤ (S.zeta j (S.tIn m)) 1
  /-- At `tIn m`, every earlier covector length lies in `[lenLo,lenHi]`. -/
  zeta_len : ∀ j, 1 ≤ j → j < m → C.lenLo ≤ ‖S.zeta j (S.tIn m)‖ ∧ ‖S.zeta j (S.tIn m)‖ ≤ C.lenHi
  /-- At `tIn m`, every earlier layer has positive amplitude `Pamp`. -/
  P_pos : ∀ j, 1 ≤ j → j < m → 0 < S.Pamp j (S.tIn m)
  /-- At `tIn m`, the absolute base angle is at most `psiMax`. -/
  psi_abs : |S.psi (S.tIn m)| ≤ C.psiMax
  /-- At `tIn m`, the base angle lies within relative tolerance `psiTol` of `sStar`. -/
  psi_window : (1 - C.psiTol) * P.sStar ≤ S.psi (S.tIn m) ∧
    S.psi (S.tIn m) ≤ (1 + C.psiTol) * P.sStar
  /-- At `tIn m`, the just-landed layer `m-1` has zero horizontal covector component. -/
  land_zeta1 : (S.zeta (m - 1) (S.tIn m)) 0 = 0
  /-- At `tIn m`, the just-landed layer `m-1` has zero polar angle. -/
  land_phi : S.phi (m - 1) (S.tIn m) = 0
  /-- At `tIn m`, the just-landed layer `m-1` has zero vorticity. -/
  land_Omega : S.Omega (m - 1) (S.tIn m) = 0
  /-- At `tIn m`, the just-landed log covector length lies in its landing band. -/
  land_rho : C.rhoLandLo ≤ S.rho (m - 1) (S.tIn m) ∧ S.rho (m - 1) (S.tIn m) ≤ C.rhoLandHi
  /-- At `tIn m`, the just-landed amplitude lies between `gainLo` and `gainHi` times
  `N_(m-1)^(-7/8)`. -/
  land_gain : C.gainLo * (N P N1 (m - 1)) ^ (-(7 : ℝ) / 8) ≤ S.Pamp (m - 1) (S.tIn m) ∧
    S.Pamp (m - 1) (S.tIn m) ≤ C.gainHi * (N P N1 (m - 1)) ^ (-(7 : ℝ) / 8)
  /-- Every clock through layer `m-1` satisfies the two-sided law `clockLo*N^beta ≤ sigma² ≤
  clockHi*N^beta`. -/
  clock_all : ∀ j, 1 ≤ j → j ≤ m - 1 → C.clockLo * (N P N1 j) ^ beta ≤ S.sigma j ^ 2 ∧
    S.sigma j ^ 2 ≤ C.clockHi * (N P N1 j) ^ beta
  /-- Through layer `m-1`, consecutive clocks satisfy both linear separation and `sigma_(j-1)^3
  ≤ sigma_j`. -/
  clock_sep : ∀ j, 1 ≤ j → j ≤ m - 1 → S.sigma (j - 1) ≤ C.sigmaSep * S.sigma j ∧
    S.sigma (j - 1) ^ 3 ≤ S.sigma j
  /-- At `tIn m`, the just-landed gradient ratio `Aamp/sigma²` lies in `[1-aTolLand,1]`. -/
  land_Aratio : 1 - C.aTolLand ≤ S.Aamp P N1 (m - 1) (S.tIn m) / S.sigma (m - 1) ^ 2 ∧
    S.Aamp P N1 (m - 1) (S.tIn m) / S.sigma (m - 1) ^ 2 ≤ 1
  /-- At each landing `tB j` through `m-1`, the gradient ratio lies in `[1-aTolLand,1]`. -/
  A_anchor : ∀ j, 1 ≤ j → j ≤ m - 1 → 1 - C.aTolLand ≤ S.Aamp P N1 j (S.tB j) / S.sigma j ^ 2 ∧
    S.Aamp P N1 j (S.tB j) / S.sigma j ^ 2 ≤ 1
  /-- At its landing, each layer `2 ≤ j ≤ m-1` has relative tilt at least
  `varthetaLandLo*sTilt_j`. -/
  vartheta_anchor : ∀ j, 2 ≤ j → j ≤ m - 1 → C.varthetaLandLo * S.sTilt P N1 k j ≤
    S.vartheta j (S.tB j)
  /-- For `1 ≤ j ≤ m-2`, the vorticity at the next landing `tB(j+1)` lies in the landing band
  scaled by `sigma_j`. -/
  Omega_anchor : ∀ j, 1 ≤ j → j ≤ m - 2 → C.OmegaLandLo * S.sigma j ≤ S.Omega j (S.tB (j + 1)) ∧
    S.Omega j (S.tB (j + 1)) ≤ C.OmegaLandHi * S.sigma j
  /-- Each layer through `m-1` has log covector length in the landing band at its own landing. -/
  rho_anchor : ∀ j, 1 ≤ j → j ≤ m - 1 → C.rhoLandLo ≤ S.rho j (S.tB j) ∧
    S.rho j (S.tB j) ≤ C.rhoLandHi
  /-- Each layer through `m-1` has landing amplitude in the gain band scaled by `N_j^(-7/8)`. -/
  gain_anchor : ∀ j, 1 ≤ j → j ≤ m - 1 → C.gainLo * (N P N1 j) ^ (-(7 : ℝ) / 8) ≤
    S.Pamp j (S.tB j) ∧
    S.Pamp j (S.tB j) ≤ C.gainHi * (N P N1 j) ^ (-(7 : ℝ) / 8)

/-- The next stage starts from `plantState` applied to the end state of the previous stage. -/
theorem traj_tIn_succ (pd : Protocol.ProtocolData) (n : ℕ) :
    (Protocol.Readout.stageOut pd (n + 1)).traj (Protocol.Readout.tIn pd (n + 1)) =
      Protocol.plantState pd.pr (Protocol.Readout.stageSetup pd (n + 1)).inp
        (Protocol.Readout.stageSetup pd (n + 1)).P (Protocol.Readout.tIn pd (n + 1))
        ((Protocol.Readout.stageSetup pd n).traj pd.pr pd.th
          ((Protocol.Readout.stageSetup pd n).tb pd.pr pd.th)) := by
  change (Protocol.Readout.stageSetup pd (n + 1)).traj pd.pr pd.th
      (Protocol.Readout.stageSetup pd (n + 1)).tin = _
  rw [Protocol.traj_tin, Protocol.stageSetup_succ_x0]

/-- At the planting time of the next stage the readout flow maps are those of the previous stage at
its end. -/
theorem readout_M_tIn_succ (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {n : ℕ} (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1)) = n + 1)
      (i : Fin (n + 1)) :
    (Protocol.readout W P N1 k).M (i.val + 1) ((Protocol.readout W P N1 k).tIn (n + 1 + 1)) =
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)).M i := by
  have h := Bridge.readout_M_eq W P N1 k hidx i.castSucc
  rw [Fin.val_castSucc] at h
  rw [Bridge.readout_tIn_succ, h, traj_tIn_succ, Protocol.plantState_eq,
      StageState.M_plant_castSucc]

/-- At the planting time of the next stage the readout covectors are those of the previous stage at
its end. -/
theorem readout_zeta_tIn_succ (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {n : ℕ} (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1)) = n + 1)
      (i : Fin (n + 1)) :
    (Protocol.readout W P N1 k).zeta (i.val + 1) ((Protocol.readout W P N1 k).tIn (n + 1 + 1)) =
      Readings.zeta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) i := by
  have h := Bridge.readout_zeta_eq W P N1 k hidx i.castSucc
  rw [Fin.val_castSucc] at h
  rw [Bridge.readout_tIn_succ, h, traj_tIn_succ, Protocol.plantState_eq]
  change Readings.zeta (Protocol.Readout.stageSetup
      (Protocol.protocolData W.CS P N1 k) (n + 1)).P _ _ = _
  rw [Protocol.stageSetup_succ_P, Readings.zeta_plant_castSucc]

/-- At the planting time of the next stage the readout tilts are those of the previous stage at its
end. -/
theorem readout_phi_tIn_succ (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {n : ℕ} (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1)) = n + 1)
      (i : Fin (n + 1)) :
    (Protocol.readout W P N1 k).phi (i.val + 1) ((Protocol.readout W P N1 k).tIn (n + 1 + 1)) =
      Real.arcsin
        ((Readings.ehat (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
            (Protocol.protocolData W.CS P N1 k).pr
              (Protocol.protocolData W.CS P N1 k).th)) i) 0) := by
  have h := Bridge.readout_phi_eq W P N1 k hidx i.castSucc
  rw [Fin.val_castSucc] at h
  rw [Bridge.readout_tIn_succ, h, traj_tIn_succ, Protocol.plantState_eq]
  change Real.arcsin ((Readings.ehat
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P _ _) 0) = _
  rw [Protocol.stageSetup_succ_P, Readings.ehat_plant_castSucc]

/-- At the planting time of the next stage the readout `Θ` are those of the previous stage at its
end. -/
theorem readout_Theta_tIn_succ (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {n : ℕ} (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1)) = n + 1)
      (i : Fin (n + 1)) :
    (Protocol.readout W P N1 k).Theta (i.val + 1) ((Protocol.readout W P N1 k).tIn (n + 1 + 1)) =
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
          (Protocol.protocolData W.CS P N1 k).pr
            (Protocol.protocolData W.CS P N1 k).th)).Theta i := by
  have h := Bridge.readout_Theta_eq W P N1 k hidx i.castSucc
  rw [Fin.val_castSucc] at h
  rw [Bridge.readout_tIn_succ, h, traj_tIn_succ, Protocol.plantState_eq,
    StageState.Theta_plant_castSucc]

/-- At the planting time of the next stage the readout `Ω` are those of the previous stage at its
end. -/
theorem readout_Omega_tIn_succ (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {n : ℕ} (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1)) = n + 1)
      (i : Fin (n + 1)) :
    (Protocol.readout W P N1 k).Omega (i.val + 1) ((Protocol.readout W P N1 k).tIn (n + 1 + 1)) =
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
          (Protocol.protocolData W.CS P N1 k).pr
            (Protocol.protocolData W.CS P N1 k).th)).Omega i := by
  have h := Bridge.readout_Omega_eq W P N1 k hidx i.castSucc
  rw [Fin.val_castSucc] at h
  rw [Bridge.readout_tIn_succ, h, traj_tIn_succ, Protocol.plantState_eq,
    StageState.Omega_plant_castSucc]

/-- A positive stage index at `t` means that stage `0` has started by `t`. -/
private theorem tin_le_of_stageIndex {pd : Protocol.ProtocolData} {t : ℝ} {m : ℕ}
    (h : Protocol.Readout.stageIndex pd t = m + 1) : pd.H0.tin ≤ t := by
  unfold Protocol.Readout.stageIndex Protocol.stageIndex at h
  have hne : {m : ℕ | ∀ i ≤ m, Protocol.tIn pd.pr pd.th pd.schedule pd.H0 i ≤ t}.Nonempty := by
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty.1 h0, csSup_empty, Nat.bot_eq_zero] at h
    omega
  have hbdd : BddAbove {m : ℕ | ∀ i ≤ m, Protocol.tIn pd.pr pd.th pd.schedule pd.H0 i ≤ t} := by
    by_contra h0
    rw [Nat.sSup_of_not_bddAbove h0] at h
    omega
  have hmem := Nat.sSup_mem hne hbdd
  rw [Set.mem_ofPred_eq] at hmem
  exact hmem 0 (Nat.zero_le _)

/-- At the planting time of the next stage the readout `ψ` is that of the previous stage at its
end. -/
theorem readout_psi_tIn_succ (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {n : ℕ} (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1)) = n + 1) :
    (Protocol.readout W P N1 k).psi ((Protocol.readout W P N1 k).tIn (n + 1 + 1)) =
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)).psi := by
  rw [Bridge.readout_tIn_succ, Bridge.readout_psi_eq W P N1 k (tin_le_of_stageIndex hidx) hidx,
    traj_tIn_succ, Protocol.plantState_eq, StageState.psi_plant]

/-- The readout `Minv` is the transposed cotransform of the readout `M`. -/
theorem readout_Minv_eq (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (j : ℕ)
    (t : ℝ) : (Protocol.readout W P N1 k).Minv j t =
      Mat2.transpose (Mat2.cotrans ((Protocol.readout W P N1 k).M j t)) := by rfl

/-- For an invertible matrix, the transpose of its cotransform is a two-sided inverse. -/
theorem comp_transpose_cotrans_of_det {M : Mat2} (h : Mat2.det M ≠ 0) :
    M.comp (Mat2.transpose (Mat2.cotrans M)) = ContinuousLinearMap.id ℝ R2 ∧
      (Mat2.transpose (Mat2.cotrans M)).comp M = ContinuousLinearMap.id ℝ R2 := by
  have h1 := congrArg ContinuousLinearMap.adjoint (Mat2.cotrans_comp_transpose M h)
  have h2 := congrArg ContinuousLinearMap.adjoint (Mat2.transpose_comp_cotrans M h)
  unfold Mat2.transpose at h1 h2 ⊢
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.adjoint_id] at h1
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.adjoint_id] at h2
  exact ⟨h1, h2⟩

/-- From `LandingFacts` at the end of stage `n` and the stage index at the hand-over, the landing
part `LandingConclusions` of `HypH` holds at readout stage `n + 2`. -/
theorem close_h2 (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (C : StageAnalysis.HypConsts) {n : ℕ}
    (hH : StageAnalysis.HypH C P N1 k (Protocol.readout W P N1 k) (n + 1))
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1)) = n + 1)
    (hL : LandingFacts C P N1 k (Protocol.readout W P N1 k)
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th))) :
    LandingConclusions C P N1 k (Protocol.readout W P N1 k) (n + 1 + 1) := by
  have hn : 1 ≤ n := by
    have h := hH.two_le
    omega
  have e1 : n + 1 + 1 - 1 = n + 1 := Nat.add_sub_cancel (n + 1) 1
  have htB : (Protocol.readout W P N1 k).tB (n + 1) =
      (Protocol.readout W P N1 k).tIn (n + 1 + 1) := by
    rfl
  have hnum : ∀ j, 1 ≤ j → j < n + 1 + 1 → ∃ i : Fin (n + 1), j = i.val + 1 := fun j hj hjm ↦
    ⟨⟨j - 1, by omega⟩, by grind⟩
  have hzT := readout_zeta_tIn_succ W P N1 k hidx (Fin.last n)
  have hphT := readout_phi_tIn_succ W P N1 k hidx (Fin.last n)
  have hThT := readout_Theta_tIn_succ W P N1 k hidx (Fin.last n)
  have hOmT := readout_Omega_tIn_succ W P N1 k hidx (Fin.last n)
  rw [Fin.val_last] at hzT hphT hThT hOmT
  have hphP := readout_phi_tIn_succ W P N1 k hidx (⟨n - 1, by omega⟩ : Fin (n + 1))
  have hOmP := readout_Omega_tIn_succ W P N1 k hidx (⟨n - 1, by omega⟩ : Fin (n + 1))
  simp only at hphP hOmP
  rw [Nat.sub_add_cancel hn] at hphP hOmP
  have hAr : 1 - C.aTolLand ≤ (Protocol.readout W P N1 k).Aamp P N1 (n + 1)
        ((Protocol.readout W P N1 k).tIn (n + 1 + 1)) /
          (Protocol.readout W P N1 k).sigma (n + 1) ^ 2 ∧
      (Protocol.readout W P N1 k).Aamp P N1 (n + 1) ((Protocol.readout W P N1 k).tIn (n + 1 + 1)) /
        (Protocol.readout W P N1 k).sigma (n + 1) ^ 2 ≤ 1 := by
    unfold SkeletonReadout.Aamp SkeletonReadout.Pamp
    rw [ite_eq_right (by omega), hzT, hThT]
    exact hL.land_Aratio
  refine
    { det_one := ?_, inv_frame := ?_, norm_frame := ?_, zeta2_floor := ?_, zeta_len := ?_,
      P_pos := ?_, psi_abs := ?_, psi_window := ?_, land_zeta1 := ?_, land_phi := ?_,
      land_Omega := ?_, land_rho := ?_, land_gain := ?_, clock_all := ?_, clock_sep := ?_,
      land_Aratio := ?_, A_anchor := ?_, vartheta_anchor := ?_, Omega_anchor := ?_,
      rho_anchor := ?_, gain_anchor := ?_ }
  · intro j hj hjm
    obtain ⟨i, rfl⟩ := hnum j hj hjm
    rw [readout_M_tIn_succ W P N1 k hidx i]
    exact hL.det_one i
  · intro j hj hjm
    obtain ⟨i, rfl⟩ := hnum j hj hjm
    rw [readout_Minv_eq, readout_M_tIn_succ W P N1 k hidx i]
    refine comp_transpose_cotrans_of_det ?_
    rw [hL.det_one i]
    exact one_ne_zero
  · intro j hj hjm
    obtain ⟨i, rfl⟩ := hnum j hj hjm
    rw [readout_Minv_eq, readout_M_tIn_succ W P N1 k hidx i]
    refine ⟨(hL.norm_frame i).1, ?_⟩
    unfold Mat2.transpose
    rw [LinearIsometryEquiv.norm_map]
    exact (hL.norm_frame i).2
  · intro j hj hjm
    obtain ⟨i, rfl⟩ := hnum j hj hjm
    rw [readout_zeta_tIn_succ W P N1 k hidx i]
    exact hL.zeta2_floor i
  · intro j hj hjm
    obtain ⟨i, rfl⟩ := hnum j hj hjm
    rw [readout_zeta_tIn_succ W P N1 k hidx i]
    exact hL.zeta_len i
  · intro j hj hjm
    obtain ⟨i, rfl⟩ := hnum j hj hjm
    unfold SkeletonReadout.Pamp
    rw [readout_Theta_tIn_succ W P N1 k hidx i]
    exact hL.P_pos i
  · rw [readout_psi_tIn_succ W P N1 k hidx]
    exact hL.psi_abs
  · rw [readout_psi_tIn_succ W P N1 k hidx]
    exact hL.psi_window
  · rw [e1, hzT]
    exact hL.land_zeta1
  · rw [e1, hphT]
    exact hL.land_phi
  · rw [e1, hOmT]
    exact hL.land_Omega
  · unfold SkeletonReadout.rho
    rw [e1, hzT]
    exact hL.land_rho
  · unfold SkeletonReadout.Pamp
    rw [e1, hThT]
    exact hL.land_gain
  · intro j hj hjm
    rcases Nat.lt_or_ge j (n + 1) with h | h
    · exact hH.clock_all j hj (by omega)
    · obtain rfl : j = n + 1 := by omega
      exact hL.clock_new
  · intro j hj hjm
    rcases Nat.lt_or_ge j (n + 1) with h | h
    · exact hH.clock_sep j hj (by omega)
    · obtain rfl : j = n + 1 := by omega
      rw [Nat.add_sub_cancel]
      exact hL.clock_sep_new
  · rw [e1]
    exact hAr
  · intro j hj hjm
    rcases Nat.lt_or_ge j (n + 1) with h | h
    · exact hH.A_anchor j hj (by omega)
    · obtain rfl : j = n + 1 := by omega
      rw [htB]
      exact hAr
  · intro j hj hjm
    rcases Nat.lt_or_ge j (n + 1) with h | h
    · exact hH.vartheta_anchor j hj (by omega)
    · obtain rfl : j = n + 1 := by omega
      rw [htB]
      unfold SkeletonReadout.vartheta SkeletonReadout.tilt
      rw [ite_eq_right (by omega), Nat.add_sub_cancel, ite_eq_right (by omega), hphT, hphP]
      exact hL.vartheta_anchor_new
  · intro j hj hjm
    rcases Nat.lt_or_ge j n with h | h
    · exact hH.Omega_anchor j hj (by omega)
    · obtain rfl : j = n := by omega
      rw [htB, hOmP]
      exact hL.Omega_anchor_new
  · intro j hj hjm
    rcases Nat.lt_or_ge j (n + 1) with h | h
    · exact hH.rho_anchor j hj (by omega)
    · obtain rfl : j = n + 1 := by omega
      unfold SkeletonReadout.rho
      rw [htB, hzT]
      exact hL.land_rho
  · intro j hj hjm
    rcases Nat.lt_or_ge j (n + 1) with h | h
    · exact hH.gain_anchor j hj (by omega)
    · obtain rfl : j = n + 1 := by omega
      unfold SkeletonReadout.Pamp
      rw [htB, hThT]
      exact hL.land_gain

end CloseLanding
end StageAux
end Skeleton
end AffineCore
