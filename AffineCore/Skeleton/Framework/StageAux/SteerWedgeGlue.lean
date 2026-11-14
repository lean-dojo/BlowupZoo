/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.WedgePlanting
public import AffineCore.Skeleton.Framework.StageAux.SteerBoxesState
import AffineCore.Skeleton.Framework.ReadoutDict

/-!
# The wedge of the top two covectors during the steer

The wedge `κ ‖ζ_prev‖ = ‖ζ_top‖ sin(gap) ‖ζ_prev‖` of the covectors of the newest layer and the one
below is conserved by the flow. `wedge_along_steer` follows it from planting, where the previous
covector is vertical and the new one is `unitAt sAngle`, through the pre-steer and the steer, so
that it equals `sin(sAngle) ‖ζ_prev(x0)‖` along the whole steer. This is the wedge identity used by
`SteerBoxesState`.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace SteerWedgeGlue

open BoxesGeneric Protocol Protocol.StageSetup

/-- A state in the open set `Uopen th` with nonnegative thresholds has invertible flow maps, and the
covectors of the top two layers have positive vertical components. -/
theorem det_ne_and_chart_of_mem_U {th : StageField.Thresholds} {m : ℕ} {P : Planting (m + 1)}
    {y : StageState (m + 1)} (hy : y ∈ StageField.Uopen th P) (hdet : 0 ≤ th.detLo)
    (hz2 : 0 ≤ th.z2Lo) (i : Fin (m + 1)) :
    Mat2.det (y.M i) ≠ 0 ∧ (m + 1 ≤ i.val + 2 → 0 < Readings.zeta P y i 1) :=
  ⟨(hdet.trans_lt (hy i).1).ne', fun h ↦ hz2.trans_lt ((hy i).2.2 h)⟩

/-- For a stage `j ≥ 1` whose pre-steer runs in `U th` from the planted state, where the previous
covector is vertical and the new one is `unitAt sAngle`, every steer solution started at the
pre-steer state satisfies `κ ‖ζ_prev‖ = sin(sAngle) ‖ζ_prev(x0)‖` on `[t1, c]`. -/
theorem wedge_along_steer {pr : SteerProfiles} {th : StageField.Thresholds} {j : ℕ} (hj : 1 ≤ j)
    (S : StageSetup j) (hdet : 0 ≤ th.detLo) (hz2 : 0 ≤ th.z2Lo)
    (hpre : ODE.SolvesOn (S.preField pr th) (S.U th) S.tin (S.t1 pr th) (S.preSteer pr th))
    (htin : S.tin ≤ S.t1 pr th) {l c : ℝ} {x : ℝ → StageState (j + 1)}
    (hx : ODE.SolvesOn (S.fieldAt pr th l) (S.U th) (S.t1 pr th) c x)
    (h0 : x (S.t1 pr th) = S.preSteer pr th (S.t1 pr th))
    (hz1 : Readings.zeta S.P S.x0 (prevIdx j) 0 = 0)
    (hζtop : Readings.zeta S.P S.x0 (Fin.last j) = Mat2.unitAt S.inp.sAngle)
    (hpre0 : S.preSteer pr th S.tin = S.x0) :
    ∀ t ∈ Icc (S.t1 pr th) c,
      SteerBoxesState.kapSt hj S.P (x t) * ‖Readings.zeta S.P (x t) (prevIdx j)‖ =
        Real.sin S.inp.sAngle * ‖Readings.zeta S.P S.x0 (prevIdx j)‖ := by
  intro t ht
  have hij : (Fin.last j).val = (prevIdx j).val + 1 := by
    simp [Fin.val_last, prevIdx]; omega
  have hU1 : ∀ s ∈ Icc S.tin (S.t1 pr th), ∀ i : Fin (j + 1),
      Mat2.det ((S.preSteer pr th s).M i) ≠ 0 ∧
        (j + 1 ≤ i.val + 2 → 0 < Readings.zeta S.P (S.preSteer pr th s) i 1) :=
    fun s hs i ↦ det_ne_and_chart_of_mem_U (hpre.mem s hs) hdet hz2 i
  have h1 := WedgePlanting.wedge_eq_planting_of_solvesOn hpre (prevIdx j) (Fin.last j) hij
    (fun s hs ↦ (hU1 s hs _).1) (fun s hs ↦ (hU1 s hs _).1)
    (fun s hs ↦ (hU1 s hs _).2 (by simp [prevIdx]; omega))
    (fun s hs ↦ (hU1 s hs _).2 (by simp [Fin.val_last]))
    (by rw [hpre0]; exact hz1) (by rw [hpre0]; exact hζtop)
  have hU2 : ∀ s ∈ Icc (S.t1 pr th) c, ∀ i : Fin (j + 1),
      Mat2.det ((x s).M i) ≠ 0 ∧ (j + 1 ≤ i.val + 2 → 0 < Readings.zeta S.P (x s) i 1) :=
    fun s hs i ↦ det_ne_and_chart_of_mem_U (hx.mem s hs) hdet hz2 i
  have h2 := WedgePlanting.kappa_mul_norm_const hx (prevIdx j) (Fin.last j) hij
    (fun s hs ↦ (hU2 s hs _).1) (fun s hs ↦ (hU2 s hs _).1)
    (fun s hs ↦ (hU2 s hs _).2 (by simp [prevIdx]; omega))
    (fun s hs ↦ (hU2 s hs _).2 (by simp [Fin.val_last])) t ht
  have h1' := h1 (S.t1 pr th) ⟨htin, le_rfl⟩
  rw [hpre0] at h1'
  change ‖Readings.zeta S.P (x t) (Fin.last j)‖ *
      Real.sin (Real.arcsin (Readings.ehat S.P (x t) (Fin.last j) 0) -
        Real.arcsin (Readings.ehat S.P (x t) ⟨j - 1, _⟩ 0)) *
      ‖Readings.zeta S.P (x t) (prevIdx j)‖ = _
  rw [show (⟨j - 1, by omega⟩ : Fin (j + 1)) = prevIdx j from rfl, h2, h0, h1']

/-- For `n ≥ 1` the growth rate of stage `n` is `σ_{n-1} sin(sAngle)`. -/
theorem inp_Gam_eq_sigma_mul_sin (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {n : ℕ} (hn : 1 ≤ n) :
    (Readout.stageSetup (protocolData W.CS P N1 k) n).inp.Gam =
      sigAt (protocolData W.CS P N1 k) (n - 1) *
        Real.sin (Readout.stageSetup (protocolData W.CS P N1 k) n).inp.sAngle := by
  change (Readout.inputs (protocolData W.CS P N1 k) n).Gam =
    sigAt (protocolData W.CS P N1 k) (n - 1) *
      Real.sin (Readout.inputs (protocolData W.CS P N1 k) n).sAngle
  rw [ReadoutDict.inputs_eq_scheduleOf]
  change stageRate P (n + 1) (logGain P N1 k (n + 1)) _ ((Protocol.readout W P N1 k).sigma n) =
    sigAt (protocolData W.CS P N1 k) (n - 1) *
      Real.sin (stageTilt P (n + 1) (logGain P N1 k (n + 1)) _ ((Protocol.readout W P N1 k).sigma
          n))
  unfold stageRate sigAt
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [Bridge.readout_sigma_succ]
  rfl

end SteerWedgeGlue
end StageAux
end Skeleton
end AffineCore
