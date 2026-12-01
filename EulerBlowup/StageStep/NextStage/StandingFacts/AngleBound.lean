/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.ScheduleSizes
import EulerBlowup.Evolution.PDE.BackgroundRows
import EulerBlowup.Layer.Stage.LayerForce

public import EulerBlowup.StageStep.NextStage.Schedule
import CAS.CEGA

/-!
# The steering angle floor and the node transport

`psi0_ge_rpow_of_state` bounds each steering angle of a tower from below by `N m ^ (-β / 2)` once
`β log (N m) ≥ 32 log (1/β) + 80`. The derivative field of a well-formed node background is the
Jacobian of the layer velocity at the node (`chainAt_binders_of_hyps_aux_nbgD`), and along a
regular partial run the wave vector of the new layer solves the transport law `xi' = -(D)^T xi`
(`chainAt_binders_of_hyps_aux_xiT`). Every kinematic node recipe of layer `k + 1` has bounded next
stretching rate (`chainAt_binders_of_hyps_aux_sigmaNext`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

open BoussinesqBlowup.Layer

/-- Numerical step of `psi0_ge_rpow_of_state`: for `0 < β ≤ 1/80` and `t ≥ 32 log (1/β) + 80`, the
number `exp (-t/2)` is at most `1/441`, at most `0.3046 exp (-(31/30)(t/8 - 2.22))` and at most
`268 β² / t`. -/
private theorem psi0_ge_rpow_of_state_aux_num (t β : ℝ) (hβ : 0 < β) (hβ' : β ≤ 1 / 80)
    (h14 : 32 * Real.log (1 / β) + 80 ≤ t) :
    Real.exp (-(t / 2)) ≤ 1 / 441 ∧
    Real.exp (-(t / 2)) ≤ 0.3046 * Real.exp (-((31 / 30) * (t / 8 - 2.22))) ∧
    Real.exp (-(t / 2)) ≤ 268 * β ^ 2 / t := by
  have hlog1β : 0 ≤ Real.log (1 / β) := Real.log_nonneg (by rw [le_div_iff₀ hβ]; linarith)
  have htpos : 0 < t := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (21 : ℝ) ≤ Real.exp (t / 4) := by have := Real.add_one_le_exp (t / 4); linarith
    have h2 : Real.exp (-(t / 2)) = (Real.exp (t / 4) * Real.exp (t / 4))⁻¹ := by cas
    rw [h2, one_div]
    exact inv_anti₀ (by norm_num) (by nlinarith)
  · rw [show (0.3046 : ℝ) * Real.exp (-((31 / 30) * (t / 8 - 2.22))) =
      Real.exp (-((31 / 30) * (t / 8 - 2.22))) * 0.3046 by ring, ← div_le_iff₀' (Real.exp_pos _),
        ← Real.exp_sub]
    have hexp : -(t / 2) - -((31 / 30) * (t / 8 - 2.22)) ≤ -3 := by nlinarith
    calc Real.exp (-(t / 2) - -((31 / 30) * (t / 8 - 2.22))) ≤
          Real.exp (-3) := Real.exp_le_exp.mpr hexp
      _ ≤ 0.3046 := by cega
  · have hβ2 : Real.exp (-((t - 80) / 16)) ≤ β ^ 2 := by
      have h1 : Real.log (1 / β) ≤ (t - 80) / 32 := by linarith
      have h2 : 1 / β ≤ Real.exp ((t - 80) / 32) := by
        calc 1 / β = Real.exp (Real.log (1 / β)) := (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp ((t - 80) / 32) := Real.exp_le_exp.mpr h1
      have h3 : Real.exp (-((t - 80) / 32)) ≤ β := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hβ, ← one_div]; exact h2
      have h4 : Real.exp (-((t - 80) / 16)) = Real.exp (-((t - 80) / 32)) ^ 2 := by cas
      rw [h4]; exact pow_le_pow_left₀ (Real.exp_pos _).le h3 2
    rw [le_div_iff₀ htpos]
    have h5 : Real.exp (-(t / 2)) * t ≤ 268 * Real.exp (-((t - 80) / 16)) := by
      have h6 : t ≤ 268 * Real.exp (7 * t / 16 + 5) := by
        have := Real.add_one_le_exp (7 * t / 16 + 5); nlinarith
      have h7 : Real.exp (-(t / 2)) * (268 * Real.exp (7 * t / 16 + 5)) =
          268 * Real.exp (-((t - 80) / 16)) := by
        cas
      calc Real.exp (-(t / 2)) * t ≤ Real.exp (-(t / 2)) * (268 * Real.exp (7 * t / 16 + 5)) :=
            mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le
        _ = 268 * Real.exp (-((t - 80) / 16)) := h7
    calc Real.exp (-(t / 2)) * t ≤ 268 * Real.exp (-((t - 80) / 16)) := h5
      _ ≤ 268 * β ^ 2 := by nlinarith

/-- Lower bound for the steering angles of a tower: if every layer `1 ≤ m ≤ k` has
`β log (N m) ≥ 32 log (1/β) + 80`, then `psi0 m ≥ N m ^ (-β / 2)`. -/
theorem psi0_ge_rpow_of_state {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T : TowerData g κc Pr)
    (pde : PDEIface g κc Pr) (Cn : ℝ → ℝ) (k : ℕ)
    (hS : T.State pde Cn k) (b : RingBaseParams g) (hB : T.BaseOKRing Cn b) (hκ : 0 < κc)
    (h14 : ∀ m, 1 ≤ m → m ≤ k → 32 * Real.log (1 / (T.pl.P m).β) + 80 ≤
      (T.pl.P m).β * Real.log (T.pl.N m)) :
    ∀ m, 1 ≤ m → m ≤ k → T.pl.N m ^ (-((T.pl.P m).β / 2)) ≤ T.pl.psi0 m := by
  intro m hm hmk
  have hR := hS.1
  obtain ⟨h1, -, -, -⟩ := schedule_sizes_ring pde T Cn k hS
  have hlow := (h1 m hm hmk).2.2.1
  obtain ⟨hβpos, hβle, -⟩ := hR.beta_dyadic m m hm le_rfl hmk
  have hN1 : T.pl.N m = (T.pl.P m).N := by simp [Tower.TowerData.N]; omega
  have hNpos : 0 < T.pl.N m := by rw [hN1]; exact Real.exp_pos _
  have h14' := h14 m hm hmk
  obtain ⟨n1, n2, n3⟩ := psi0_ge_rpow_of_state_aux_num ((T.pl.P m).β * Real.log (T.pl.N m))
      (T.pl.P m).β hβpos hβle h14'
  have hlog1β : 0 ≤ Real.log (1 / (T.pl.P m).β) :=
    Real.log_nonneg (by rw [le_div_iff₀ hβpos]; linarith)
  have ht80 : 80 ≤ (T.pl.P m).β * Real.log (T.pl.N m) := by linarith
  have hlogN : 0 < Real.log (T.pl.N m) := by nlinarith
  have hrpow : T.pl.N m ^ (-((T.pl.P m).β / 2)) =
      Real.exp (-((T.pl.P m).β * Real.log (T.pl.N m) / 2)) := by
    rw [Real.rpow_def_of_pos hNpos]; congr 1; ring
  rw [hrpow]
  have he : (0.958 : ℝ) ≤ Real.exp (-0.042) := by have := Real.add_one_le_exp (-0.042 : ℝ); linarith
  have hA : ∀ i, i ≤ k → 0 < T.pl.frakA i := fun i hi ↦ by
    unfold Tower.TowerData.frakA; exact mul_pos hκ (hR.Aflat_pos i hi)
  rcases le_or_gt m 2 with hm2 | hm3
  · have hst : T.pl.steerSched m = 0.45 / Real.sqrt 2 := by
      unfold Tower.TowerData.steerSched Tower.Schedule.steerR; rw [ite_eq_left hm2]
    have hs2u : Real.sqrt 2 ≤ 1.41422 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hs2 : (0.318 : ℝ) ≤ 0.45 / Real.sqrt 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
    have hψS : T.pl.psi0Sched m = 0.45 / Real.sqrt 2 * T.pl.frakA (m - 1) ^ (-(1 / 3 : ℝ)) := by
      unfold Tower.TowerData.psi0Sched; rw [hst]
    rcases (show m = 2 ∨ m = 1 by omega) with h2 | h1
    · subst h2
      have hk2 : 2 ≤ k := hmk
      obtain ⟨-, -, hc, -⟩ := hR.S7_gauge 1 le_rfl hk2
      have hc' : T.pl.frakA 1 ≤ (Real.log (T.pl.N 2) / (5 * (T.pl.P 2).β)) ^ (3.1 : ℝ) := hc
      have hA1 := hA 1 (by omega)
      have hupos : 0 < Real.log (T.pl.N 2) / (5 * (T.pl.P 2).β) := by positivity
      set t := (T.pl.P 2).β * Real.log (T.pl.N 2) with ht
      have htpos : 0 < t := by linarith
      have hlogNt : Real.log (T.pl.N 2) = t / (T.pl.P 2).β := by rw [ht]; field_simp
      have hlogt : Real.log t ≤ t / 16 + 2.78 := by
        have h1 := Real.log_le_sub_one_of_pos (show 0 < t / 16 by positivity)
        have h2 : Real.log (t / 16) = Real.log t - Real.log 16 :=
          Real.log_div htpos.ne' (by norm_num)
        have h3 : Real.log 16 ≤ 2.78 := by cega
        linarith
      have hu : Real.log (Real.log (T.pl.N 2) / (5 * (T.pl.P 2).β)) ≤ t / 8 - 2.22 := by
        rw [hlogNt, Real.log_div (by positivity) (by positivity), Real.log_div htpos.ne' hβpos.ne',
          Real.log_mul (by norm_num) hβpos.ne', ]
        have : Real.log (1 / (T.pl.P 2).β) = -Real.log (T.pl.P 2).β := by norm_num
        have hlog5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
        linarith
      have hinv : Real.exp (-((31 / 30) * (t / 8 - 2.22))) ≤ T.pl.frakA 1 ^ (-(1 / 3 : ℝ)) := by
        have h1 : T.pl.frakA 1 ^ (1 / 3 : ℝ) ≤ (Real.log (T.pl.N 2) / (5 * (T.pl.P 2).β)) ^
            (31 / 30 : ℝ) := by
          calc T.pl.frakA 1 ^ (1 / 3 : ℝ) ≤
                ((Real.log (T.pl.N 2) / (5 * (T.pl.P 2).β)) ^ (3.1 : ℝ)) ^ (1 / 3 : ℝ) :=
                Real.rpow_le_rpow hA1.le hc' (by norm_num)
            _ = _ := by rw [← Real.rpow_mul hupos.le]; norm_num
        have h2 : (Real.log (T.pl.N 2) / (5 * (T.pl.P 2).β)) ^ (31 / 30 : ℝ) ≤
            Real.exp ((31 / 30) * (t / 8 - 2.22)) := by
          rw [Real.rpow_def_of_pos hupos]; exact Real.exp_le_exp.mpr (by nlinarith)
        rw [Real.rpow_neg hA1.le, Real.exp_neg]
        exact inv_anti₀ (Real.rpow_pos_of_pos hA1 _) (h1.trans h2)
      have : (0.3046 : ℝ) * Real.exp (-((31 / 30) * (t / 8 - 2.22))) ≤ T.pl.psi0 2 := by
        calc (0.3046 : ℝ) * Real.exp (-((31 / 30) * (t / 8 - 2.22)))
            ≤ (0.958 * (0.45 / Real.sqrt 2)) * T.pl.frakA 1 ^ (-(1 / 3 : ℝ)) :=
              mul_le_mul (by nlinarith) hinv (Real.exp_pos _).le (by positivity)
          _ ≤ Real.exp (-0.042) * T.pl.psi0Sched 2 := by
              rw [hψS, show (2 : ℕ) - 1 = 1 from rfl, ← mul_assoc]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (by positivity))
                (Real.rpow_nonneg hA1.le _)
          _ ≤ T.pl.psi0 2 := hlow
      have ht2 : -((T.pl.P 2).β * Real.log (T.pl.N 2) / 2) = -(t / 2) := by rw [ht]
      rw [ht2]; exact n2.trans this
    · subst h1
      have hA0 : T.pl.frakA 0 = 1e5 := by
        unfold Tower.TowerData.frakA;
            rw [TowerEstimates.TowerData.schedule_prefix_aux_aflat0, hB.normalisation]
      have hcube : (1e5 : ℝ) ^ (1 / 3 : ℝ) ≤ 46.42 := by cega
      have hinv : (1 / 46.42 : ℝ) ≤ T.pl.frakA 0 ^ (-(1 / 3 : ℝ)) := by
        rw [hA0, Real.rpow_neg (by norm_num), one_div]
        exact inv_anti₀ (by positivity) hcube
      have : (1 / 441 : ℝ) ≤ T.pl.psi0 1 := by
        calc (1 / 441 : ℝ) ≤ (0.958 * 0.318) * (1 / 46.42) := by norm_num
          _ ≤ (Real.exp (-0.042) * (0.45 / Real.sqrt 2)) * T.pl.frakA 0 ^ (-(1 / 3 : ℝ)) :=
              mul_le_mul (mul_le_mul he hs2 (by norm_num) (Real.exp_pos _).le) hinv (by norm_num)
                (by positivity)
          _ = Real.exp (-0.042) * T.pl.psi0Sched 1 := by
            rw [hψS, show (1 : ℕ) - 1 = 0 from rfl]; ring
          _ ≤ T.pl.psi0 1 := hlow
      exact n1.trans this
  · have hst : T.pl.steerSched m = 55.2 * T.pl.frakA (m - 1) ^ (1 / 3 : ℝ) * T.pl.rho (m - 1) ^
        (-(1 / 2 : ℝ)) := by
      unfold Tower.TowerData.steerSched Tower.Schedule.steerR; rw [ite_eq_right (by omega)]
    have hAm := hA (m - 1) (by omega)
    have hρ : (1e10 : ℝ) ≤ T.pl.rho (m - 1) := hR.S7_rho (m - 1) (by omega) (by omega)
    have hρpos : 0 < T.pl.rho (m - 1) := by linarith
    have hψS : T.pl.psi0Sched m = 55.2 * T.pl.rho (m - 1) ^ (-(1 / 2 : ℝ)) := by
      unfold Tower.TowerData.psi0Sched; rw [hst]
      have : T.pl.frakA (m - 1) ^ (1 / 3 : ℝ) * T.pl.frakA (m - 1) ^ (-(1 / 3 : ℝ)) = 1 := by cas
      calc 55.2 * T.pl.frakA (m - 1) ^ (1 / 3 : ℝ) * T.pl.rho (m - 1) ^ (-(1 / 2 : ℝ)) *
            T.pl.frakA (m - 1) ^ (-(1 / 3 : ℝ))
          = 55.2 * T.pl.rho (m - 1) ^ (-(1 / 2 : ℝ)) *
            (T.pl.frakA (m - 1) ^ (1 / 3 : ℝ) * T.pl.frakA (m - 1) ^ (-(1 / 3 : ℝ))) := by ring
        _ = _ := by rw [this, mul_one]
    have hmm : m - 1 + 1 = m := by omega
    obtain ⟨ha, -, -, -⟩ := hR.S7_gauge (m - 1) (by omega) (by omega)
    rw [hmm] at ha
    set t := (T.pl.P m).β * Real.log (T.pl.N m) with ht
    have hsqrt : T.pl.rho (m - 1) ^ (1 / 2 : ℝ) ≤ t / (5.07 * (T.pl.P m).β ^ 2) := by
      rw [le_div_iff₀ (by positivity), ht]; nlinarith
    have hinv : 5.07 * (T.pl.P m).β ^ 2 / t ≤ T.pl.rho (m - 1) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hρpos.le]
      have hp : 0 < T.pl.rho (m - 1) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hρpos _
      have := inv_anti₀ hp hsqrt
      rwa [inv_div] at this
    have : 268 * (T.pl.P m).β ^ 2 / t ≤ T.pl.psi0 m := by
      calc 268 * (T.pl.P m).β ^ 2 / t ≤ (0.958 * 55.2) * (5.07 * (T.pl.P m).β ^ 2 / t) := by
            rw [div_eq_mul_one_div, div_eq_mul_one_div (5.07 * _)]
            have : 0 ≤ (T.pl.P m).β ^ 2 * (1 / t) := by positivity
            nlinarith
        _ ≤ (Real.exp (-0.042) * 55.2) * T.pl.rho (m - 1) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right he (by norm_num)) hinv (by positivity)
              (by positivity)
        _ = Real.exp (-0.042) * T.pl.psi0Sched m := by rw [hψS]; ring
        _ ≤ T.pl.psi0 m := hlow
    have ht2 : -((T.pl.P m).β * Real.log (T.pl.N m) / 2) = -(t / 2) := by rw [ht]
    rw [ht2]; exact n3.trans this

section Chain
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)

/-- A well-formed node background makes the layer velocity `Vlt m u` differentiable at the node
offset `nodeRel m u` for every time `u` of the layer window. -/
private theorem chainAt_binders_of_hyps_aux_VltDiff {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T' : TowerData g κc Pr) (m : ℕ) (w u : ℝ)
    (hwf : (T'.nbg m w).WellFormed) (hu : u ∈ Icc (T'.pl.tIn m) w) :
    DifferentiableAt ℝ (T'.Vlt m u) (T'.nodeRel m u) := by
  have hcl : max (min u w) (T'.pl.tIn m) = u := by rw [min_eq_left hu.2, max_eq_left hu.1]
  set v : R2 := derivWithin (T'.node m) (Icc (T'.pl.tIn m) w) u
  have hU : (T'.nbg m w).U u = fun x ↦ T'.Vlt m u (T'.nodeRel m u + x) - v := by
    funext x
    change T'.Vlt m (min u w) (T'.nodeRel m (max (min u w) (T'.pl.tIn m)) + x) -
      derivWithin (T'.node m) (Icc (T'.pl.tIn m) w) (max (min u w) (T'.pl.tIn m)) = _
    rw [hcl, min_eq_left hu.2]
  obtain ⟨hopen, hball, -, -⟩ :=
    Layer.isOpen_halfPlaneN_radN_ne_zero g ((T'.nbg m w).xc u) (hwf.node_ok u hu)
  have h0 : (0 : R2) ∈ Layer.halfPlaneN g ((T'.nbg m w).xc u) :=
    hball (Metric.mem_closedBall_self (by linarith [g.R₀_pos]))
  have hslice : ContDiffOn ℝ ∞ (fun x : R2 ↦ (T'.nbg m w).U u x)
      (Layer.halfPlaneN g ((T'.nbg m w).xc u)) := by
    have hcomp : ContDiffOn ℝ ∞ (fun x : R2 ↦ ((u, x) : ℝ × R2))
        (Layer.halfPlaneN g ((T'.nbg m w).xc u)) :=
      (contDiffOn_const.prodMk contDiffOn_id)
    exact hwf.smoothU.comp hcomp (fun x hx ↦ ⟨hu, hx⟩)
  have hdU : DifferentiableAt ℝ (fun x : R2 ↦ (T'.nbg m w).U u x) 0 :=
    (hslice.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds h0)
  rw [hU] at hdU
  have hd1 : DifferentiableAt ℝ (fun x : R2 ↦ T'.Vlt m u (T'.nodeRel m u + x)) 0 := by
    have := hdU.add_const v; simpa using this
  have hd2 : DifferentiableAt ℝ (fun y : R2 ↦ y - T'.nodeRel m u) (T'.nodeRel m u) :=
    differentiableAt_id.sub_const _
  have hcomp := DifferentiableAt.comp (T'.nodeRel m u) (by rw [sub_self]; exact hd1) hd2
  have hfun : ((fun x : R2 ↦ T'.Vlt m u (T'.nodeRel m u + x)) ∘ fun y : R2 ↦ y - T'.nodeRel m u) =
      T'.Vlt m u := by
    funext y; simp
  rwa [hfun] at hcomp

/-- The derivative field `D u` of the node background equals the Jacobian of the layer velocity at
the node, `fderiv (Vlt m u) (nodeRel m u)`, whenever that velocity is differentiable there. -/
private theorem chainAt_binders_of_hyps_aux_nbgD {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T : TowerData g κc Pr) (m : ℕ)
    (τ' u : ℝ) (hu : u ∈ Icc (T.pl.tIn m) τ')
    (hdiff : DifferentiableAt ℝ (T.Vlt m u) (T.nodeRel m u)) :
    (T.nbg m τ').D u = fderiv ℝ (T.Vlt m u) (T.nodeRel m u) := by
  have hmin : min u τ' = u := min_eq_left hu.2
  have hcl : max u (T.pl.tIn m) = u := max_eq_left hu.1
  change fderiv ℝ ((T.nbg m τ').U u) 0 = _
  have hU : (T.nbg m τ').U u = fun x ↦ T.Vlt m u (T.nodeRel m u + x) -
      derivWithin (T.node m) (Icc (T.pl.tIn m) τ') u := by
    funext x; simp only [TowerData.nbg, hmin, hcl]
  rw [hU, fderiv_sub_const]
  have h1 : HasFDerivAt (fun x : R2 ↦ T.nodeRel m u + x) (ContinuousLinearMap.id ℝ R2) 0 :=
    (hasFDerivAt_id (0 : R2)).const_add _
  have h2 : HasFDerivAt (T.Vlt m u) (fderiv ℝ (T.Vlt m u) (T.nodeRel m u)) (T.nodeRel m u + 0) := by
    rw [add_zero]; exact hdiff.hasFDerivAt
  have h3 := h2.comp (0 : R2) h1
  rw [ContinuousLinearMap.comp_id] at h3
  exact h3.fderiv

/-- Along a regular partial run the wave vector of the new layer solves the transport law
`xi' = -(D)^T xi` on each subwindow, with `D` the Jacobian of `Vlt (k + 1) u` at the node. -/
theorem chainAt_binders_of_hyps_aux_xiT {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (b : RingBaseParams g)
    (T T' : TowerData g κc Pr) (k : ℕ) (c : Tower.ControlMember Tower.flatScheme)
    (βnext Λnext aPrevNext w : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext w)
    (hreg : T'.RunRegular k w) :
    ∀ ts' ∈ Icc (T.pl.t k) w, ∀ u ∈ Icc (T.pl.t k) ts', HasDerivWithinAt (T'.pl.xi (k + 1))
      (-(ContinuousLinearMap.adjoint (fderiv ℝ (T'.Vlt (k + 1) u) (T'.nodeRel (k + 1) u)))
        (T'.pl.xi (k + 1) u)) (Icc (T.pl.t k) ts') u := by
  intro ts' hts' u hu
  have htk' : T'.pl.t k = T.pl.t k := (hrun.1.pl.times k le_rfl).1
  have htIn : T'.pl.tIn (k + 1) = T.pl.t k := by
    change T'.pl.t (k + 1 - 1) = _; rw [Nat.add_sub_cancel, htk']
  rcases eq_or_lt_of_le (hts'.1.trans hts'.2 : T.pl.t k ≤ w) with heq | hlt
  · have hsub : (Icc (T.pl.t k) ts').Subsingleton := Set.subsingleton_Icc_of_ge (heq.symm ▸ hts'.2)
    exact hasDerivWithinAt_iff_hasFDerivWithinAt.2 (HasFDerivWithinAt.of_subsingleton hsub)
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreal, -, -⟩ := id hrun
    obtain ⟨R, hKR, -⟩ := hreal (k + 1) (by omega) le_rfl
    have hwf : (T'.nbg (k + 1) w).WellFormed :=
      (nbg_regular_along_run g κc Pr K hK χ₀ hχ η b T T' k c βnext Λnext aPrevNext w
      hrun hreg (k + 1) (by omega) le_rfl (by rw [htIn]; exact hlt)).1
    have huI : u ∈ Icc (T'.pl.tIn (k + 1)) w := ⟨by rw [htIn]; exact hu.1, hu.2.trans hts'.2⟩
    have h := (K1_xiN_transport_ring T' (k + 1) w R hKR hwf).2.1 u huI
    have hdiff : DifferentiableAt ℝ (T'.Vlt (k + 1) u) (T'.nodeRel (k + 1) u) :=
      chainAt_binders_of_hyps_aux_VltDiff T' (k + 1) w u hwf huI
    have hD : (T'.nbg (k + 1) u).D u = fderiv ℝ (T'.Vlt (k + 1) u) (T'.nodeRel (k + 1) u) :=
      chainAt_binders_of_hyps_aux_nbgD T' (k + 1) u u ⟨huI.1, le_rfl⟩ hdiff
    refine (h.mono ?_).congr_deriv (by simp only [hD])
    rw [htIn]; exact Icc_subset_Icc le_rfl hts'.2

/-- On a ring stage PDE window, every kinematic node recipe of layer `k + 1` has next stretching
rate `sigmaNext` at most `N (k + 1) ^ (β / 2) · gaugeL Cr (k + 1)`. -/
theorem chainAt_binders_of_hyps_aux_sigmaNext {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (b : RingBaseParams g) (Cr : ℝ → ℝ)
    (T T' : TowerData g κc Pr) (k : ℕ) (c : Tower.ControlMember Tower.flatScheme)
    (βnext Λnext aPrevNext w : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext w)
    (hthr : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 8 / β + 5 ≤ Cr β) (hN : Real.exp 6 ≤ T'.pl.N (k + 1))
    (hψ : 10 / (T'.pl.P (k + 1)).psi0 ≤ T'.gaugeL (fun β ↦ Cr β - 1) (k + 1))
    (hκ : κc ≤ Real.log (T'.pl.N (k + 1)) ^ 2)
    (hpde : T'.StagePDEAtRing Cr (k + 1) w) :
    ∀ (R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) w)),
      T'.IsKinOnRing (k + 1) w R →
      Layer.sigmaNext κc Pr (T'.pl.P (k + 1)) R (T'.pl.N k) w ≤
        T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1) := by
  intro R hKR
  have htkw : T.pl.t k ≤ w := hrun.2.2.2.1
  have htk' : T'.pl.t k = T.pl.t k := (hrun.1.pl.times k le_rfl).1
  have htIn : T'.pl.tIn (k + 1) = T.pl.t k := by
    change T'.pl.t (k + 1 - 1) = _; rw [Nat.add_sub_cancel, htk']
  have hβ0 : 0 < (T'.pl.P (k + 1)).β := (T'.pl.P (k + 1)).β_pos
  have hβ1 : (T'.pl.P (k + 1)).β ≤ 1 / 80 := (T'.pl.P (k + 1)).β_le
  obtain ⟨R₀, hK₀, hA₀, Kc, hRH, -, -⟩ := hpde
  have hA : Layer.AmpBound (T'.pl.P (k + 1)) R := by
    intro t ht
    have h1 := (K0h_growth_eq T' (k + 1) w R hKR t ht).1
    have h0 := (K0h_growth_eq T' (k + 1) w R₀ hK₀ t ht).1
    have := hA₀ t ht
    rw [← h0, h1] at this
    exact this
  have hstretch : ∀ u ∈ Icc (T'.pl.tIn (k + 1)) w, ‖T'.pl.xiN (k + 1) u‖ ≤
      6.5 / (T'.pl.P (k + 1)).psi0 := by
    intro u hu
    rw [hK₀.xiN_eq u hu]
    exact (hRH.stretch u hu).2
  have hN2 : Real.exp 2 ≤ T'.pl.N (k + 1) := (Real.exp_le_exp.2 (by norm_num)).trans hN
  have h6 := sigmaNext_le_of_ampBound_ring T' (fun β ↦ Cr β - 1) (k + 1) w (by omega) hβ0 hβ1
    (fun β h0 h1 ↦ by have := hthr β h0 h1; linarith) hN2 hψ hκ R hKR hA hstretch w
      ⟨by rw [htIn]; exact htkw, le_rfl⟩
  have hk0 : k + 1 ≠ 0 := by omega
  have hNm : T'.pl.N (k + 1) = (T'.pl.P (k + 1)).N := by rfl
  have hL6 : 6 ≤ Real.log (T'.pl.N (k + 1)) := by
    rw [← Real.log_exp 6]; exact Real.log_le_log (Real.exp_pos 6) hN
  have hL0 : 0 < Real.log (T'.pl.N (k + 1)) := by linarith
  have hG : ∀ C : ℝ → ℝ, T'.gaugeL C (k + 1) = Real.log (T'.pl.N (k + 1)) ^ C (T'.pl.P (k + 1)).β :=
    fun C ↦ by
    rfl
  have habs : 6 * T'.gaugeL (fun β ↦ Cr β - 1) (k + 1) ≤ T'.gaugeL Cr (k + 1) := by
    rw [hG, hG]
    show 6 * Real.log (T'.pl.N (k + 1)) ^ (Cr (T'.pl.P (k + 1)).β - 1) ≤ _
    rw [Real.rpow_sub_one hL0.ne', mul_div_assoc', div_le_iff₀ hL0]
    calc 6 * Real.log (T'.pl.N (k + 1)) ^ Cr (T'.pl.P (k + 1)).β
        ≤ Real.log (T'.pl.N (k + 1)) * Real.log (T'.pl.N (k + 1)) ^ Cr (T'.pl.P (k + 1)).β :=
          mul_le_mul_of_nonneg_right hL6 (Real.rpow_nonneg hL0.le _)
      _ = Real.log (T'.pl.N (k + 1)) ^ Cr (T'.pl.P (k + 1)).β * Real.log (T'.pl.N (k + 1)) :=
        mul_comm _ _
  have hNβ : 0 ≤ T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) :=
    Real.rpow_nonneg (by linarith [Real.exp_pos 6]) _
  calc Layer.sigmaNext κc Pr (T'.pl.P (k + 1)) R (T'.pl.N k) w
      ≤ 6 * (T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) *
        T'.gaugeL (fun β ↦ Cr β - 1) (k + 1)) := by
        grind
    _ = T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) *
        (6 * T'.gaugeL (fun β ↦ Cr β - 1) (k + 1)) := by ring
    _ ≤ T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1) :=
      mul_le_mul_of_nonneg_left habs hNβ

end Chain
end Tower
end EulerBlowup.Ring
