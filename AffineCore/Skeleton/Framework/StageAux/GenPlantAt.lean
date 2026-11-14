/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.PlantFacts

public import AffineCore.Skeleton.Leaves.R05
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.StageAux.CloseTimes

/-!
# The planted growing mode in the readout

`plant_at`: for leaf data in standing, at the planting time of stage `j + 1` the readout vorticity
of the new layer is `sqrt (b / a)` times its temperature amplitude, the growing mode of the clause
`plant` of (H4).
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GenPlantAt

open Leaves

/-- For leaf data in standing, at `tIn (j + 1)` the new layer has `Ω = sqrt (b / a) Θ` in the
readout. -/
theorem plant_at (d : LeafData) (hst : GenStanding d) :
    (Protocol.readout d.W d.P d.N1 d.k).Omega (d.j + 1)
      ((Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1)) =
      Real.sqrt ((Protocol.readout d.W d.P d.N1 d.k).bcoef d.P d.N1 (d.j + 1)
          ((Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1)) /
        (Protocol.readout d.W d.P d.N1 d.k).acoef d.P d.N1 d.k (d.j + 1)
          ((Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1))) *
      (Protocol.readout d.W d.P d.N1 d.k).Theta (d.j + 1)
        ((Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1)) := by
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j⟩ := d
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by have h : 1 ≤ j := hst.one_le; omega⟩
  dsimp only [LeafData.S, LeafData.pd]
  have et : (Protocol.readout W P N1 k).tIn (n + 1 + 1) =
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1) :=
        Bridge.readout_tIn_succ W P N1 k (n + 1)
  have hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1)) = n + 1 := by
    have h := (hst.idx (n + 1) (Nat.lt_succ_self (n + 1))).2
    dsimp only [LeafData.pd] at h
    exact h
  have h0 : (Protocol.protocolData W.CS P N1 k).H0.tin ≤
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1) := by
    rw [← Bridge.readout_tIn_succ W P N1 k (n + 1)]
    change Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 0 ≤ _
    rw [← Bridge.readout_tIn_succ W P N1 k 0]
    have h := CloseTimes.tIn_lt_tIn_of_lt hst.hH 1 (n + 1 + 1) le_rfl (by omega) le_rfl
    dsimp only [LeafData.S] at h
    exact h.le
  have hsign : ∀ i : Fin (n + 1 + 1), i < Fin.last (n + 1) →
      0 < (Readings.zeta (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) (n + 1)).P
        ((Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) (n + 1)).traj
          (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1))) i) 1 := by
    intro i hi
    have hi' : i.val + 1 < n + 1 + 1 := by have := Fin.lt_def.1 hi; rw [Fin.val_last] at this; omega
    have hz := hst.hH.zeta2_floor (i.val + 1) (by omega) hi'
    dsimp only [LeafData.S, LeafData.C] at hz
    rw [et, Bridge.readout_zeta_eq W P N1 k hidx i] at hz
    have hpos : 0 < C.zeta2Floor := hst.cpos.zeta2Floor_pos
    exact hpos.trans_le hz
  have hΩ := Bridge.readout_Omega_eq W P N1 k hidx (Fin.last (n + 1))
  have hΘ := Bridge.readout_Theta_eq W P N1 k hidx (Fin.last (n + 1))
  have hb := ReadoutDict.readout_bcoef_succ W P N1 k hidx (Fin.last (n + 1))
  have ha := ReadoutDict.readout_acoef_succ W P N1 k h0 hidx (Fin.last (n + 1)) hsign
  rw [Fin.val_last] at hΩ hΘ hb ha
  rw [et, hΩ, hΘ, hb, ha]
  obtain ⟨etIn, -, -, -, -, etraj, eP⟩ :=
    Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) (n + 1)
  rw [etraj, eP, etIn, Protocol.traj_tin, Protocol.stageSetup_succ_x0,
      Protocol.Omega_plantState_last,
    Protocol.Theta_plantState_last]
  rfl

end GenPlantAt
end StageAux
end Skeleton
end AffineCore
