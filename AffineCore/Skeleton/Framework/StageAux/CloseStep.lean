/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Statement.StageAnalysis.HypShape
import AffineCore.Skeleton.Framework.StageAux.CloseTimes
public import AffineCore.Skeleton.Framework.StageAux.CloseLanding
import AffineCore.Skeleton.Framework.StageAux.CloseCarry
import AffineCore.Skeleton.Framework.StageAux.CarryAnchor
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
# One induction step for `HypH`

`hypH_succ` is the induction step of Lemma S at the level of `HypH`: from `HypH` at readout stage
`n + 1`, the landing facts of protocol stage `n` at its end, the time facts `TimesFacts` of the new
stage and the carried facts `CarryFacts` on its window, `HypH` holds at stage `n + 2`. The two
bundles collect what must be proved about the new stage for that step.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace CloseStep

/-- Time facts about the new stage `m`: its times are ordered and it ends when the next begins, its
length is at most `lenStage / σ_{m-2}`, its ramp is done by `tA`, and its clock size is positive. -/
structure TimesFacts (C : StageAnalysis.HypConsts) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) : Prop where
  /-- The new stage has tIn < tA < tOne < tB, and its end is the next entry time. -/
  times_new : S.tIn m < S.tA m ∧ S.tA m < S.tOne m ∧ S.tOne m < S.tB m ∧ S.tB m = S.tIn (m + 1)
  /-- Stage m lasts at most lenStage/σ_{m-2}, with natural-number subtraction in the index. -/
  stage_len_new : S.tB m - S.tIn m ≤ C.lenStage / S.sigma (m - 2)
  /-- The growth rate Γ_m is positive and its reciprocal ramp time has elapsed by tA. -/
  ramp_done_new : 0 < S.Gam P N1 k m ∧ S.tIn m + (S.Gam P N1 k m)⁻¹ ≤ S.tA m
  /-- The new gradient scale σ_m is positive. -/
  sigma_pos_new : 0 < S.sigma m

/-- Facts about the older layers on the window `[tIn m, tIn (m + 1)]` of stage `m`: bounds,
monotonicity and logarithmic rates of the relative tilts, monotonicity and rate bounds of `Ω` and
`ρ`, positive amplitudes and their drift, the gradient ratios, the past tilts and vorticities, the
rigid first layer and the shear mass of layer `m - 1`. -/
structure CarryFacts (C : StageAnalysis.HypConsts) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) : Prop where
  /-- On [tIn m, tIn (m+1)], tilts 2 ≤ j ≤ m are at most (1+varthetaUpTol) s_j. -/
  vartheta_upper : ∀ j, 2 ≤ j → j ≤ m → ∀ t ∈ Icc (S.tIn m) (S.tIn (m + 1)),
    S.vartheta j t ≤ (1 + C.varthetaUpTol) * S.sTilt P N1 k j
  /-- On the new closed window, each older relative tilt 2 ≤ j ≤ m-1 is nonincreasing. -/
  vartheta_antitone : ∀ j, 2 ≤ j → j ≤ m - 1 →
    AntitoneOn (S.vartheta j) (Icc (S.tIn m) (S.tIn (m + 1)))
  /-- For 2 ≤ j ≤ m-1, backward tilt growth is at most exponential with rate c1 σ_{j-1}s_j plus
  c2 s_{j-1}σ_{j-2} when j ≥ 3. -/
  vartheta_lograte : ∀ j, 2 ≤ j → j ≤ m - 1 → ∀ t t', S.tIn m ≤ t → t ≤ t' → t' ≤ S.tIn (m + 1) →
    S.vartheta j t ≤ S.vartheta j t' * Real.exp
      ((C.c1 * S.sigma (j - 1) * S.sTilt P N1 k j +
        (if 3 ≤ j then C.c2 * S.sTilt P N1 k (j - 1) * S.sigma (j - 2) else 0)) * (t' - t))
  /-- The first relative tilt equals the planting tilt s_* throughout the new closed window. -/
  vartheta_one : ∀ t ∈ Icc (S.tIn m) (S.tIn (m + 1)), S.vartheta 1 t = P.sStar
  /-- Vorticities of layers 1 ≤ j ≤ m-2 are nondecreasing on the new closed window. -/
  Omega_monotone : ∀ j, 1 ≤ j → j ≤ m - 2 → MonotoneOn (S.Omega j) (Icc (S.tIn m) (S.tIn (m + 1)))
  /-- For 1 ≤ j ≤ m-2, vorticity growth since tB(j+1) is at most omegaRate times elapsed time. -/
  Omega_incr : ∀ j, 1 ≤ j → j ≤ m - 2 → ∀ t ∈ Icc (S.tIn m) (S.tIn (m + 1)),
    S.Omega j t - S.Omega j (S.tB (j + 1)) ≤ C.omegaRate S.sigma (S.sTilt P N1 k) j *
      (t - S.tB (j + 1))
  /-- Log covector lengths of layers 1 ≤ j ≤ m-1 are nondecreasing on the new window. -/
  rho_monotone : ∀ j, 1 ≤ j → j ≤ m - 1 → MonotoneOn (S.rho j) (Icc (S.tIn m) (S.tIn (m + 1)))
  /-- For 1 ≤ j ≤ m-1, log-length growth since tB j is at most rhoRate times elapsed time. -/
  rho_incr : ∀ j, 1 ≤ j → j ≤ m - 1 → ∀ t ∈ Icc (S.tIn m) (S.tIn (m + 1)),
    S.rho j t - S.rho j (S.tB j) ≤ C.rhoRate S.sigma (S.sTilt P N1 k) j * (t - S.tB j)
  /-- The temperature magnitudes of layers 1 ≤ j ≤ m-1 are positive on the new window. -/
  P_pos_after : ∀ j, 1 ≤ j → j ≤ m - 1 → ∀ t ∈ Icc (S.tIn m) (S.tIn (m + 1)), 0 < S.Pamp j t
  /-- For 1 ≤ j ≤ m-1, absolute log amplitude drift from tB j is bounded by logPRate times
  elapsed time. -/
  logP : ∀ j, 1 ≤ j → j ≤ m - 1 → ∀ t ∈ Icc (S.tIn m) (S.tIn (m + 1)),
    |Real.log (S.Pamp j t / S.Pamp j (S.tB j))| ≤
        C.logPRate S.sigma (S.sTilt P N1 k) j * (t - S.tB j)
  /-- For 1 ≤ j ≤ m-1, the normalized gradient A_j/σ_j² drifts from its tB j value by at most
  aRate times elapsed time. -/
  Aratio_old : ∀ j, 1 ≤ j → j ≤ m - 1 → ∀ t ∈ Icc (S.tIn m) (S.tIn (m + 1)),
    |S.Aamp P N1 j t / S.sigma j ^ 2 - S.Aamp P N1 j (S.tB j) / S.sigma j ^ 2| ≤
      C.aRate S.sigma (S.sTilt P N1 k) j * (t - S.tB j)
  /-- For 1 ≤ j ≤ m-2, the absolute polar angle is at most phiPast times the next planting tilt. -/
  past_phi : ∀ j, 1 ≤ j → j ≤ m - 2 → ∀ t ∈ Icc (S.tIn m) (S.tIn (m + 1)),
    |S.phi j t| ≤ C.phiPast * S.sTilt P N1 k (j + 1)
  /-- At the next entry time, the polar angle of layer m-1 is at most phiPast times s_m in
  absolute value. -/
  past_phi_land : |S.phi (m - 1) (S.tIn (m + 1))| ≤ C.phiPast * S.sTilt P N1 k m
  /-- The absolute vorticity of layer m-1 is at most OmegaPast*σ_{m-1} on the new window. -/
  past_Omega : ∀ t ∈ Icc (S.tIn m) (S.tIn (m + 1)), |S.Omega (m - 1) t| ≤
        C.OmegaPast * S.sigma (m - 1)
  /-- The first covector keeps norm one throughout the new closed window. -/
  rigid_base : ∀ t ∈ Icc (S.tIn m) (S.tIn (m + 1)), ‖S.zeta 1 t‖ = 1
  /-- The absolute vorticity of layer m-1 is integrable over the stage; its mass times sin s_m
  is at most 1/2+shearMassTol in steer and shearMassTol before steer. -/
  shear_mass : IntervalIntegrable (fun u ↦ |S.Omega (m - 1) u|) MeasureTheory.volume
        (S.tIn m) (S.tB m) ∧
    (∫ u in (S.tOne m)..(S.tB m), |S.Omega (m - 1) u|) * Real.sin (S.sTilt P N1 k m) ≤
      1 / 2 + C.shearMassTol ∧
    (∫ u in (S.tIn m)..(S.tOne m), |S.Omega (m - 1) u|) * Real.sin (S.sTilt P N1 k m) ≤
      C.shearMassTol

/-- The induction step: `HypH` at stage `n + 1`, the landing facts at the end of stage `n`,
`TimesFacts` and `CarryFacts` give `HypH` at stage `n + 2`. -/
theorem hypH_succ (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (C : StageAnalysis.HypConsts) {n : ℕ}
    (hH : StageAnalysis.HypH C P N1 k (Protocol.readout W P N1 k) (n + 1))
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1)) = n + 1)
    (hT : TimesFacts C P N1 k (Protocol.readout W P N1 k) (n + 1))
    (hL : CloseLanding.LandingFacts C P N1 k (Protocol.readout W P N1 k)
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)))
    (hF : CarryFacts C P N1 k (Protocol.readout W P N1 k) (n + 1)) :
    StageAnalysis.HypH C P N1 k (Protocol.readout W P N1 k) (n + 1 + 1) := by
  have hB : (Protocol.readout W P N1 k).tB (n + 1) = (Protocol.readout W P N1 k).tIn (n + 1 + 1) :=
    hT.times_new.2.2.2
  have hc := CloseLanding.close_h2 W P N1 k C hH hidx hL
  exact
    { two_le := by omega
      times := CloseTimes.times_succ hH hT.times_new
      tIn_one := hH.tIn_one
      sigma_pos := CloseTimes.sigma_pos_succ hH hT.sigma_pos_new
      sigma_zero := hH.sigma_zero
      det_one := hc.det_one
      inv_frame := hc.inv_frame
      norm_frame := hc.norm_frame
      zeta2_floor := hc.zeta2_floor
      zeta_len := hc.zeta_len
      P_pos := hc.P_pos
      psi_abs := hc.psi_abs
      psi_window := hc.psi_window
      ramp_done := CloseTimes.ramp_done_succ hH hT.ramp_done_new
      stage_len := CloseTimes.stage_len_succ hH hT.stage_len_new
      land_zeta1 := hc.land_zeta1
      land_phi := hc.land_phi
      land_Omega := hc.land_Omega
      land_rho := hc.land_rho
      land_gain := hc.land_gain
      clock_all := hc.clock_all
      clock_sep := hc.clock_sep
      land_Aratio := hc.land_Aratio
      A_anchor := hc.A_anchor
      vartheta_anchor := hc.vartheta_anchor
      vartheta_upper := CloseCarry.vartheta_upper_succ hH hF.vartheta_upper
      vartheta_antitone := CloseCarry.vartheta_antitone_succ hH hB hF.vartheta_antitone
      vartheta_lograte := CloseCarry.vartheta_lograte_succ hH hB hF.vartheta_lograte
      vartheta_one := CloseCarry.vartheta_one_succ hH hF.vartheta_one
      Omega_anchor := hc.Omega_anchor
      Omega_monotone := CloseCarry.Omega_monotone_succ hH hB hF.Omega_monotone
      Omega_incr := CarryAnchor.Omega_incr_succ hH hB hF.Omega_incr
      rho_monotone := CloseCarry.rho_monotone_succ hH hF.rho_monotone
      rho_incr := CarryAnchor.rho_incr_succ hH hF.rho_incr
      P_pos_after := CloseCarry.P_pos_after_succ hH hF.P_pos_after
      logP := CarryAnchor.logP_succ hH hF.logP
      Aratio_old := CarryAnchor.Aratio_old_succ hH hF.Aratio_old
      past_phi := CloseCarry.past_phi_succ hH hB hF.past_phi hF.past_phi_land
      past_Omega := CloseCarry.past_Omega_succ hH hB hF.past_Omega
      rigid_base := CloseCarry.rigid_base_succ hH hF.rigid_base
      shear_mass := CloseCarry.shear_mass_succ hH hF.shear_mass
      rho_anchor := hc.rho_anchor
      gain_anchor := hc.gain_anchor }

end CloseStep
end StageAux
end Skeleton
end AffineCore
