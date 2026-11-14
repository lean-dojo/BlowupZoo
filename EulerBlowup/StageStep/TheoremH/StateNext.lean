/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.StageStep.TheoremH.NextState
import BoussinesqBlowup.TowerEstimates.TheoremR.OrrStrain.TorqueFeed
import EulerBlowup.TowerEstimates.Conclusion
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.StageStep.TheoremH.StateNext.StateRows

/-!
# The state and the escalation at the next stage

The tower is in its state at stage `k + 1` (`theoremHR_state_next`) with the escalation condition
there (`theoremHR_esc_next`). The rows proved here are the steering row, the base shear row, the
parking of the child and the escalation row with its amplitude ladder
(`theoremHR_state_next_aux_S7`, `theoremHR_state_next_aux_ladder`), and `frakA_le_logN_pow`
bounds the amplitude by a power of `log N`. The row context and the child are in
`EulerBlowup.StageStep.TheoremH.StateNext.Child`, and the clock, gradient, amplitude, strain and
tilt rows in `EulerBlowup.StageStep.TheoremH.StateNext.StateRows`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower
open BoussinesqBlowup.Layer
section Main
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles}

/-- Steering row of the next state: `|ψ t'| ≤ 1/4 + ∑_j 2 steerSched j · frakA (j - 1) ^ (-1/3)` up
to `t (k + 1)`. -/
private theorem theoremHR_state_next_aux_S9_sup (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ)
    (Kc : ThrConsts) (b : RingBaseParams g)
    (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr)
    (hrun : T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext)
    (Cring : ℕ → ℝ) (εring : ℝ)
    (HR : RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T T' b Kc k c βnext Λnext aPrevNext
      (T'.pl.t (k + 1)) Cn Cε Cring εring)
    (hSR : T'.StateRed Cn k) :
    ∀ t' ∈ Icc 0 (T'.pl.t (k + 1)),
      |T'.pl.ψ t'| ≤ 1 / 4 + ∑ j ∈ Finset.Icc 1 (k + 1),
          2 * (T'.pl.steerSched j * T'.pl.frakA (j - 1) ^ (-(1 / 3 : ℝ))) := by
  have hk : 1 ≤ k := hD.hk
  have hκ : 0 < κc := hD.kpos
  have htimes : ∀ i, i ≤ k → T'.pl.t i = T.pl.t i := fun i hi ↦ (hrun.agrees.pl.times i hi).1
  have htk : T'.pl.t k = T.pl.t k := htimes k le_rfl
  have hlt : T'.pl.t k < T'.pl.t (k + 1) := by rw [htk]; exact hrun.tD_gt.1.trans hrun.tD_gt.2
  intro t' ht'
  have hSsum : ∑ j ∈ Finset.Icc 1 (k + 1),
      2 * (T'.pl.steerSched j * T'.pl.frakA (j - 1) ^ (-(1 / 3 : ℝ))) =
      ∑ j ∈ Finset.Icc 1 (k + 1), 2 * T'.pl.psi0Sched j := by rfl
  rcases le_or_gt t' (T'.pl.t k) with h1 | h1
  · refine (hSR.S9_sup t' ⟨ht'.1, h1⟩).trans ?_
    have hx : 0 ≤ 2 * (T'.pl.steerSched (k + 1) * T'.pl.frakA (k + 1 - 1) ^ (-(1 / 3 : ℝ))) := by
      obtain ⟨fA, ρ', hG, -, -, hst⟩ :=
        TowerEstimates.TowerData.schedule_prefix T'.pl k hSR.toStateCore
      have h1 : 0 < T'.pl.steerSched (k + 1) := by
        rw [← hst (k + 1) le_rfl]; exact (Tower.Schedule.Lm_le_pos_aux fA ρ' hG).1 _
      have h2 : 0 ≤ T'.pl.frakA (k + 1 - 1) ^ (-(1 / 3 : ℝ)) :=
        Real.rpow_nonneg (mul_pos hκ (hSR.Aflat_pos (k + 1 - 1) (by omega))).le _
      positivity
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    linarith
  · obtain ⟨-, -, -, -, -, hsup⟩ := HR.closed (T'.pl.t (k + 1)) ⟨hlt.le, le_rfl⟩
    rw [hSsum]
    exact hsup t' ⟨by rw [← htk]; exact h1.le, ht'.2⟩

/-- Base shear row of the next state: `|Om0 t'| ≤ 3.3 √(κc A0)` up to `t (k + 1)`. -/
private theorem theoremHR_state_next_aux_L0_shear (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ)
    (Kc : ThrConsts) (b : RingBaseParams g)
    (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr)
    (Cring : ℕ → ℝ) (εring : ℝ)
    (HR : RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T T' b Kc k c βnext Λnext aPrevNext
      (T'.pl.t (k + 1)) Cn Cε Cring εring)
    (hSR : T'.StateRed Cn k) :
    ∀ t' ∈ Icc 0 (T'.pl.t (k + 1)), |T'.pl.Om0 t'| ≤ 3.3 * Real.sqrt (κc * T'.pl.base.A0) := by
  have hk : 1 ≤ k := hD.hk
  have hκ : 0 < κc := hD.kpos
  intro t' ht'
  rcases le_or_gt t' (T'.pl.t k) with h1 | h1
  · exact hSR.abs_Om0_le t' ⟨ht'.1, h1⟩
  · obtain ⟨-, -, -, hcu, hpos⟩ := HR.torque 0 (by omega) t' ⟨h1.le, ht'.2⟩
    have hΩ : T'.pl.Om0 t' = T'.pl.Omega 0 t' := by unfold Tower.TowerData.Omega; simp
    rw [hΩ, abs_of_pos hpos]
    have hA0 : T'.pl.Agrad 0 (T'.pl.t (0 + 1)) = T'.pl.base.A0 :=
      (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T'.pl _).2.2.1
    have hσ : T'.pl.sigmaS2 0 = Real.sqrt (κc * T'.pl.base.A0) := by
      unfold Tower.TowerData.sigmaS2; rw [hA0]
    have hσpos : 0 < T'.pl.sigmaS2 0 := by
      rw [hσ]; exact Real.sqrt_pos.2 (mul_pos hκ (by linarith [T'.pl.base.A0_ge]))
    have hc : T'.pl.Omega 0 t' = T'.pl.clock 0 t' * T'.pl.sigmaS2 0 := by
      unfold Tower.TowerData.clock; field_simp
    rw [hc, ← hσ]
    nlinarith

/-- Parking facts of the child at `t (k + 1)` from a positive growth and `Λ ≥ 0.634 √(rho k)`:
`N ^ β ‖xiN‖ ≤ Aflat (k + 1)`, `Aflat (k + 1) > 0`, `N (k + 1) > 1` and `Λ > 0`. -/
private theorem theoremHR_state_next_aux_S7_parked (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ)
    (Kc : ThrConsts) (b : RingBaseParams g)
    (T : TowerData g κc Pr) (k : ℕ) (βnext : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (T' : TowerData g κc Pr)
    (hAf1 : 0 < T'.pl.Aflat (k + 1))
    (hramp1 : T'.pl.tIn (k + 1) + (T'.pl.N k)⁻¹ ≤ T'.pl.t (k + 1))
    (hexpΛ : Real.exp ((T'.pl.P (k + 1)).Λ) ≤ T'.pl.growth (k + 1) (T'.pl.t (k + 1)))
    (hgain : 0 < T'.pl.growth (k + 1) (T'.pl.t (k + 1)) ∧
      0.634 * T.pl.rho k ^ (1 / 2 : ℝ) ≤ (T'.pl.P (k + 1)).Λ) :
    T'.pl.N (k + 1) ^ (T'.pl.P (k + 1)).β * ‖T'.pl.xiN (k + 1) (T'.pl.t (k + 1))‖ ≤
      T'.pl.Aflat (k + 1) ∧
    0 < T'.pl.Aflat (k + 1) ∧ 1 < T'.pl.N (k + 1) ∧ 0 < (T'.pl.P (k + 1)).Λ := by
  have hk : 1 ≤ k := hD.hk
  have hρk0 : 0 < T.pl.rho k := lt_of_lt_of_le (by norm_num) (hD.state.1.S7_rho k hk le_rfl)
  have hΛ : 0 < (T'.pl.P (k + 1)).Λ := by
    have := Real.rpow_pos_of_pos hρk0 (1 / 2 : ℝ)
    linarith [hgain.2]
  set p := T'.pl.P (k + 1) with hp
  have hden : 0 < (p.m0 : ℝ) + p.β := by have := p.β_pos; positivity
  have hN1 : 1 < p.N := by
    unfold LayerParams.N; exact Real.one_lt_exp_iff.2 (div_pos hΛ hden)
  have hNpos : 0 < p.N := by linarith
  have hNpow : p.N ^ ((p.m0 : ℝ) + p.β) = Real.exp p.Λ := by
    unfold LayerParams.N
    rw [← Real.exp_mul, div_mul_cancel₀ _ hden.ne']
  have hseedG : p.N ^ (p.β - 1) ≤ p.thetaSeed * T'.pl.growth (k + 1) (T'.pl.t (k + 1)) := by
    have hθ : 0 < p.thetaSeed := p.thetaSeed_pos
    have h1 : p.thetaSeed * Real.exp p.Λ = p.N ^ (p.β - 1) := by
      rw [← hNpow]; unfold LayerParams.thetaSeed; rw [← Real.rpow_add hNpos]; congr 1; ring
    rw [← h1]; exact mul_le_mul_of_nonneg_left hexpΛ hθ.le
  have hNk : 0 < T'.pl.N k := by
    unfold Tower.TowerData.N; split_ifs
    · exact T'.pl.base.N0_pos
    · exact Real.exp_pos _
  have hramp' : T'.pl.ramp (k + 1) (T'.pl.t (k + 1)) = 1 := by
    unfold Tower.TowerData.ramp
    apply Pr.hw.one
    rw [Nat.add_sub_cancel]
    have h2 : (T'.pl.N k)⁻¹ ≤ T'.pl.t (k + 1) - T'.pl.tIn (k + 1) := by linarith
    have := mul_le_mul_of_nonneg_left h2 hNk.le
    rwa [mul_inv_cancel₀ hNk.ne'] at this
  have hNeq : T'.pl.N (k + 1) = p.N := by unfold Tower.TowerData.N; simp [hp]
  refine ⟨?_, hAf1, by rw [hNeq]; exact hN1, hΛ⟩
  change _ ≤ T'.pl.Agrad (k + 1) (T'.pl.t (k + 1))
  unfold Tower.TowerData.Agrad Tower.TowerData.Theta Tower.TowerData.xi Tower.TowerData.sgnAmp
  rw [ite_eq_right (by omega), hramp', one_mul, norm_smul, Real.norm_eq_abs, hNeq, abs_of_pos hNpos]
  have habs : p.N ^ (p.β - 1) ≤
      |(-1 : ℝ) * (p.thetaSeed * T'.pl.growth (k + 1) (T'.pl.t (k + 1)))| := by
    grind
  rw [← hp]
  calc p.N ^ p.β * ‖T'.pl.xiN (k + 1) (T'.pl.t (k + 1))‖
      = p.N ^ (p.β - 1) * (p.N * ‖T'.pl.xiN (k + 1) (T'.pl.t (k + 1))‖) := by
        rw [← mul_assoc, ← Real.rpow_add_one hNpos.ne', sub_add_cancel]
    _ ≤ |(-1 : ℝ) * (p.thetaSeed * T'.pl.growth (k + 1) (T'.pl.t (k + 1)))| *
        (p.N * ‖T'.pl.xiN (k + 1) (T'.pl.t (k + 1))‖) :=
        mul_le_mul_of_nonneg_right habs (by positivity)

/-- The move-out condition of the escalation (`SolutionConstruction.Escalation.MoveOut`) holds at
stage `k` for the amplitude schedule, frequencies and steering data of the next state. -/
private theorem theoremHR_state_next_aux_S7_moveout (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ)
    (Kc : ThrConsts) (b : RingBaseParams g)
    (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr)
    (hrun : T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext)
    (hAf1 : 0 < T'.pl.Aflat (k + 1))
    (hramp1 : T'.pl.tIn (k + 1) + (T'.pl.N k)⁻¹ ≤ T'.pl.t (k + 1))
    (hexpΛ : Real.exp ((T'.pl.P (k + 1)).Λ) ≤ T'.pl.growth (k + 1) (T'.pl.t (k + 1)))
    (hgain : 0 < T'.pl.growth (k + 1) (T'.pl.t (k + 1)) ∧
      0.634 * T.pl.rho k ^ (1 / 2 : ℝ) ≤ (T'.pl.P (k + 1)).Λ)
    (hW : T'.pl.clock k (T'.pl.t (k + 1)) ∈ Icc (2.12 : ℝ) 2.42 ∧
      T'.pl.delta k (T'.pl.t (k + 1)) ∈
        Icc (0.175 * T'.pl.psi0 (k + 1)) (0.311 * T'.pl.psi0 (k + 1)) ∧
      T'.pl.psi0 (k + 1) * ‖T'.pl.xiN (k + 1) (T'.pl.t (k + 1))‖ ∈ Icc (3.2 : ℝ) 5.7 ∧
      T'.pl.slow k (T'.pl.t (k + 1)) ≤ 3.8)
    (Cring : ℕ → ℝ) (εring : ℝ)
    (HR : RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T T' b Kc k c βnext Λnext aPrevNext
      (T'.pl.t (k + 1)) Cn Cε Cring εring)
    (hSR : T'.StateRed Cn k) :
    SolutionConstruction.Escalation.MoveOut κc T'.pl.frakA T'.pl.rho (fun i ↦ T'.pl.N i)
      (fun i ↦ (T'.pl.P i).Λ)
      (fun i ↦ (T'.pl.P i).β)
      (fun i ↦ T'.pl.steerSched i) (fun i ↦ T'.pl.psi0 i * ‖T'.pl.xiN i (T'.pl.t i)‖) k := by
  have hk : 1 ≤ k := hD.hk
  have hκ : 0 < κc := hD.kpos
  have htimes : ∀ i, i ≤ k → T'.pl.t i = T.pl.t i := fun i hi ↦ (hrun.agrees.pl.times i hi).1
  have htk : T'.pl.t k = T.pl.t k := htimes k le_rfl
  obtain ⟨hpark, -, hN1, hΛ⟩ :=
    theoremHR_state_next_aux_S7_parked K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext
    hD T' hAf1 hramp1 hexpΛ hgain
  obtain ⟨_, _, hW3, -⟩ := hW
  obtain ⟨hsc, hss', -, -⟩ :=
    TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hrun.agrees.pl hD.state.1.t_mono
  have hρk : T.pl.rho k = T'.pl.rho k := ((hsc k le_rfl).2.2.2.2.2.2.1).symm
  obtain ⟨fA, ρ', hG, _, _, hst⟩ :=
    TowerEstimates.TowerData.schedule_prefix T'.pl k hSR.toStateCore
  have hAfk := hSR.Aflat_pos k le_rfl
  have hfk : 0 < T'.pl.frakA k := mul_pos hκ hAfk
  set p := T'.pl.P (k + 1) with hp
  have hNeq : T'.pl.N (k + 1) = p.N := by unfold Tower.TowerData.N; simp [hp]
  have hsteer : p.steer = T'.pl.steerSched (k + 1) := by
    rw [hp, hrun.sched.1, ← (hss' (k + 1) le_rfl).1]
  have hsteer_pos : 0 < T'.pl.steerSched (k + 1) := by
    rw [← hst (k + 1) le_rfl]; exact (Tower.Schedule.Lm_le_pos_aux fA ρ' hG).1 _
  have haPrev : p.aPrev = T'.pl.frakAman k := by rw [hp, hrun.sched.2, hrun.aman]
  have hms : T'.pl.manStart (k + 1) ∈ Icc (T'.pl.t k) (T'.pl.t (k + 1)) := by
    obtain ⟨h1, h2⟩ := hrun.tD_gt
    exact ⟨by rw [htk]; exact h1.le, h2.le⟩
  have hman : Real.exp (-(0.9725e-6 : ℝ)) * T'.pl.frakA k ≤ T'.pl.frakAman k := by
    obtain ⟨hlo, -, -⟩ := (HR.orr k le_rfl).1 _ hms
    unfold Tower.TowerData.frakAman Tower.TowerData.frakA
    rw [le_div_iff₀ hAfk] at hlo
    have he : Real.exp (-(0.9725e-6 : ℝ)) ≤ Real.exp (-(6.7e-7 + 5e-8)) :=
      Real.exp_le_exp.2 (by norm_num)
    nlinarith [Real.exp_pos (-(0.9725e-6 : ℝ)), mul_le_mul_of_nonneg_right he (mul_pos hκ hAfk).le]
  have hψ : T'.pl.psi0 (k + 1) ≤
      2.19 * (T'.pl.steerSched (k + 1) * T'.pl.frakA k ^ (-(1 / 3 : ℝ))) := by
    change p.psi0 ≤ _
    unfold LayerParams.psi0
    rw [hsteer, haPrev]
    have h1 : T'.pl.frakAman k ^ (-(1 / 3 : ℝ)) ≤ (Real.exp (-(0.9725e-6 : ℝ)) * T'.pl.frakA k) ^
        (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos (Real.exp_pos _) hfk) hman (by norm_num)
    rw [Real.mul_rpow (Real.exp_pos _).le hfk.le, ← Real.exp_mul] at h1
    have h2 : Real.exp (-(0.9725e-6 : ℝ) * -(1 / 3)) ≤ 2.19 := by cega
    have h3 : 0 ≤ T'.pl.frakA k ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hfk.le _
    calc T'.pl.steerSched (k + 1) * T'.pl.frakAman k ^ (-(1 / 3 : ℝ))
        ≤ T'.pl.steerSched (k + 1) *
          (Real.exp (-(0.9725e-6 : ℝ) * -(1 / 3)) * T'.pl.frakA k ^ (-(1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 hsteer_pos.le
      _ ≤ T'.pl.steerSched (k + 1) * (2.19 * T'.pl.frakA k ^ (-(1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 h3) hsteer_pos.le
      _ = _ := by ring
  refine ⟨hκ, hfk, by simpa [hNeq] using hN1, ⟨p.β_pos, by linarith [p.β_le]⟩, hW3.1, ?_,
      hsteer_pos, ?_, ?_, ?_, ?_⟩
  · show T'.pl.steerSched (k + 1) ≤ 0.45
    rw [← hst (k + 1) le_rfl]
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · unfold Tower.Schedule.steerR; rw [ite_eq_left (by omega)]
      rw [div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
      nlinarith
    · obtain ⟨-, -, -, -, hsmall, -⟩ := Tower.Schedule.steer_small_facts_aux fA ρ' hG
      exact (hsmall k hk2).trans (by norm_num)
  · change p.β * Real.log (T'.pl.N (k + 1)) = SolutionConstruction.Escalation.qβ p.β * p.Λ
    rw [hNeq]; unfold LayerParams.N SolutionConstruction.Escalation.qβ
        SolutionConstruction.Escalation.m0 LayerParams.m0
    rw [Real.log_exp]
    field_simp
  · change 0.634 * T'.pl.rho k ^ (1 / 2 : ℝ) ≤ p.Λ
    rw [← hρk]; exact hgain.2
  · change T'.pl.psi0 (k + 1) * ‖T'.pl.xiN (k + 1) (T'.pl.t (k + 1))‖ *
        (T'.pl.steerSched (k + 1) * T'.pl.frakA k ^ (-(1 / 3 : ℝ)))⁻¹ *
        T'.pl.N (k + 1) ^ p.β / (2.19 * (T'.pl.frakA k / κc)) ≤ T'.pl.rho (k + 1)
    have hAk : T'.pl.frakA k / κc = T'.pl.Aflat k := by unfold Tower.TowerData.frakA; field_simp
    rw [hAk]
    unfold Tower.TowerData.rho
    rw [Nat.add_sub_cancel]
    have hNβ : 0 < T'.pl.N (k + 1) ^ p.β := Real.rpow_pos_of_pos (by rw [hNeq]; linarith) _
    have hθA : 0 < T'.pl.steerSched (k + 1) * T'.pl.frakA k ^ (-(1 / 3 : ℝ)) :=
      mul_pos hsteer_pos (Real.rpow_pos_of_pos hfk _)
    rw [div_le_div_iff₀ (by positivity) hAfk]
    have h1 : T'.pl.psi0 (k + 1) * (T'.pl.steerSched (k + 1) * T'.pl.frakA k ^ (-(1 / 3 : ℝ)))⁻¹ ≤
        2.19 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hθA]; exact hψ
    have h2 : 0 ≤ ‖T'.pl.xiN (k + 1) (T'.pl.t (k + 1))‖ * T'.pl.N (k + 1) ^ p.β *
        T'.pl.Aflat k := by positivity
    calc T'.pl.psi0 (k + 1) * ‖T'.pl.xiN (k + 1) (T'.pl.t (k + 1))‖ *
          (T'.pl.steerSched (k + 1) * T'.pl.frakA k ^ (-(1 / 3 : ℝ)))⁻¹ *
          T'.pl.N (k + 1) ^ p.β * T'.pl.Aflat k
        = (T'.pl.psi0 (k + 1) * (T'.pl.steerSched (k + 1) * T'.pl.frakA k ^ (-(1 / 3 : ℝ)))⁻¹) *
          (‖T'.pl.xiN (k + 1) (T'.pl.t (k + 1))‖ * T'.pl.N (k + 1) ^ p.β * T'.pl.Aflat k) := by ring
      _ ≤ 2.19 * (‖T'.pl.xiN (k + 1) (T'.pl.t (k + 1))‖ * T'.pl.N (k + 1) ^ p.β * T'.pl.Aflat k) :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = T'.pl.N (k + 1) ^ p.β * ‖T'.pl.xiN (k + 1) (T'.pl.t (k + 1))‖ *
          (2.19 * T'.pl.Aflat k) := by ring
      _ ≤ T'.pl.Aflat (k + 1) * (2.19 * T'.pl.Aflat k) :=
        mul_le_mul_of_nonneg_right hpark (by positivity)
  · show T'.pl.frakA (k + 1) = T'.pl.frakA k * T'.pl.rho (k + 1)
    unfold Tower.TowerData.frakA Tower.TowerData.rho
    rw [Nat.add_sub_cancel]; field_simp

/-- Escalation row of the next state: all ratios `rho i ≥ 10¹⁰`, the ratios grow like
`exp 67 · frakA (i - 1) ^ (2.5 + 3.17 (i - 2))`, the sweep separation and the clock at the end are
small, and consecutive frequencies satisfy the size conditions `5.07 β √(rho n) ≤ log N (n + 1)` and
its companions. -/
private theorem theoremHR_state_next_aux_S7 (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ)
    (Kc : ThrConsts) (b : RingBaseParams g)
    (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr)
    (hrun : T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext)
    (hAf1 : 0 < T'.pl.Aflat (k + 1))
    (hramp1 : T'.pl.tIn (k + 1) + (T'.pl.N k)⁻¹ ≤ T'.pl.t (k + 1))
    (hexpΛ : Real.exp ((T'.pl.P (k + 1)).Λ) ≤ T'.pl.growth (k + 1) (T'.pl.t (k + 1)))
    (hgain : 0 < T'.pl.growth (k + 1) (T'.pl.t (k + 1)) ∧
      0.634 * T.pl.rho k ^ (1 / 2 : ℝ) ≤ (T'.pl.P (k + 1)).Λ)
    (hW : T'.pl.clock k (T'.pl.t (k + 1)) ∈ Icc (2.12 : ℝ) 2.42 ∧
      T'.pl.delta k (T'.pl.t (k + 1)) ∈
        Icc (0.175 * T'.pl.psi0 (k + 1)) (0.311 * T'.pl.psi0 (k + 1)) ∧
      T'.pl.psi0 (k + 1) * ‖T'.pl.xiN (k + 1) (T'.pl.t (k + 1))‖ ∈ Icc (3.2 : ℝ) 5.7 ∧
      T'.pl.slow k (T'.pl.t (k + 1)) ≤ 3.8)
    (g2 : T'.pl.N k ≤
      (Real.log (T'.pl.N (k + 1)) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T'.pl.P k).β))
    (g3 : T'.pl.frakA k ≤ (Real.log (T'.pl.N (k + 1)) / (5 * (T'.pl.P (k + 1)).β)) ^ (3.1 : ℝ))
    (g4 : 2 * Real.log (T'.pl.N k) ≤ Real.log (T'.pl.N (k + 1)))
    (Cring : ℕ → ℝ) (εring : ℝ)
    (HR : RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T T' b Kc k c βnext Λnext aPrevNext
      (T'.pl.t (k + 1)) Cn Cε Cring εring)
    (hSR : T'.StateRed Cn k) :
    (∀ i, 1 ≤ i → i ≤ k + 1 → (1e10 : ℝ) ≤ T'.pl.rho i) ∧
    (∀ i, 2 ≤ i → i ≤ k + 1 →
      Real.exp 67 * T'.pl.frakA (i - 1) ^ (2.5 + 3.17 * ((i : ℝ) - 2)) ≤ T'.pl.rho i) ∧
    (T'.pl.sweepSep (k + 1) ≤ 0.05 ∧ T'.pl.clock (k + 1 - 1) (T'.pl.t (k + 1)) ≤ 2.76) ∧
    (∀ n, 1 ≤ n → n + 1 ≤ k + 1 →
      5.07 * (T'.pl.P (n + 1)).β * T'.pl.rho n ^ (1 / 2 : ℝ) ≤ Real.log (T'.pl.N (n + 1)) ∧
      T'.pl.N n ≤ (Real.log (T'.pl.N (n + 1)) / (2 * (T'.pl.P (n + 1)).β)) ^ (4 / (T'.pl.P n).β) ∧
      T'.pl.frakA n ≤ (Real.log (T'.pl.N (n + 1)) / (5 * (T'.pl.P (n + 1)).β)) ^ (3.1 : ℝ) ∧
      2 * Real.log (T'.pl.N n) ≤ Real.log (T'.pl.N (n + 1))) := by
  have hk : 1 ≤ k := hD.hk
  have hκ : 0 < κc := hD.kpos
  have htimes : ∀ i, i ≤ k → T'.pl.t i = T.pl.t i := fun i hi ↦ (hrun.agrees.pl.times i hi).1
  have htk : T'.pl.t k = T.pl.t k := htimes k le_rfl
  have hlt : T'.pl.t k < T'.pl.t (k + 1) := by rw [htk]; exact hrun.tD_gt.1.trans hrun.tD_gt.2
  have hle : ∀ i j, i ≤ j → j ≤ k → T'.pl.t i ≤ T'.pl.t j := fun i j hij hjk ↦
    hSR.t_mono.monotoneOn (by simpa using hij.trans hjk) (by simpa using hjk) hij
  obtain ⟨hpark, -, hN1, hΛ⟩ :=
    theoremHR_state_next_aux_S7_parked K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext
    hD T' hAf1 hramp1 hexpΛ hgain
  have hM := theoremHR_state_next_aux_S7_moveout K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k
      βnext Λnext aPrevNext
    hD c T' hrun hAf1 hramp1 hexpΛ hgain hW Cring εring HR hSR
  obtain ⟨hW0, hW1, -, -⟩ := hW
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hrun.agrees.pl
      hD.state.1.t_mono
  have hρk : T'.pl.rho k = T.pl.rho k := (hsc k le_rfl).2.2.2.2.2.2.1
  have hfAk : T'.pl.frakA k = T.pl.frakA k := (hsc k le_rfl).2.2.2.2.2.1
  obtain ⟨fA, ρ', hG, hfA, hρ', hst⟩ :=
    TowerEstimates.TowerData.schedule_prefix T'.pl k hSR.toStateCore
  obtain ⟨h5, -, -, -, -, -⟩ := Tower.Schedule.steer_small_facts_aux fA ρ' hG
  set p := T'.pl.P (k + 1) with hp
  have hE : SolutionConstruction.Escalation.Esc NStar κc T'.pl.frakA T'.pl.rho k
      ((fun i ↦ (T'.pl.P i).β) (k + 1)) := by
    have h := hD.esc
    change SolutionConstruction.Escalation.Esc NStar κc T'.pl.frakA T'.pl.rho k (T'.pl.P (k + 1)).β
    rw [hrun.beta]
    exact ⟨by rw [hfAk, hρk]; exact h.a, by rw [hρk]; exact h.b⟩
  have hA1 : 1 ≤ T'.pl.frakA k := by rw [← hfA k le_rfl]; linarith [h5 k]
  obtain ⟨hlog, hgap, h1e10, -⟩ :=
    SolutionConstruction.Escalation.esc_gap NStar κc T'.pl.frakA T'.pl.rho (fun i ↦ T'.pl.N i)
      (fun i ↦ (T'.pl.P i).Λ)
    (fun i ↦ (T'.pl.P i).β) (fun i ↦ T'.pl.steerSched i) (fun i ↦
      T'.pl.psi0 i * ‖T'.pl.xiN i (T'.pl.t i)‖) k hk hA1 hM hE
  have hρpos : 0 < T'.pl.rho k := by
    have := hG.rho_floor k hk; rw [hρ' k hk le_rfl] at this; linarith
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro i hi hik
    rcases Nat.lt_or_ge i (k + 1) with h | h
    · exact hSR.S7_rho i hi (by omega)
    · have : i = k + 1 := by omega
      subst this; exact h1e10
  · intro i hi hik
    rcases Nat.lt_or_ge i (k + 1) with h | h
    · exact hSR.S7_gap i hi (by omega)
    · have hi1 : i = k + 1 := by omega
      subst hi1
      rw [Nat.add_sub_cancel]
      have : ((k + 1 : ℕ) : ℝ) - 2 = (k : ℝ) - 1 := by push_cast; ring
      rw [this]; exact hgap
  · obtain ⟨fA2, ρ2, hG2, hfA2, hρ2⟩ := Tower.Schedule.GapLaw.extend (k + 1) T'.pl.frakA T'.pl.rho
      (fun n hn ↦ mul_pos hκ (by
        rcases Nat.lt_or_ge n (k + 1) with h | h
        · exact hSR.Aflat_pos n (by omega)
        · have : n = k + 1 := by omega
          subst this; exact hAf1))
      (by rw [← hfA 0 (by omega)]; exact hG.frakA0)
      (fun n hn hnk ↦ by
        unfold Tower.TowerData.frakA Tower.TowerData.rho
        have := hSR.Aflat_pos (n - 1) (by omega)
        field_simp)
      (fun n hn hnk ↦ by
        rcases Nat.lt_or_ge n (k + 1) with h | h
        · exact hSR.S7_rho n hn (by omega)
        · have : n = k + 1 := by omega
          subst this; exact h1e10)
      (fun _ ↦ by
        unfold Tower.TowerData.frakA; rw [TowerEstimates.TowerData.schedule_prefix_aux_aflat0];
            exact hSR.S7_rho1)
      (fun n hn hnk ↦ by
        rcases Nat.lt_or_ge (n + 1) (k + 1) with h | h
        · have := hSR.S7_gap (n + 1) (by omega) (by omega)
          rw [Nat.add_sub_cancel] at this
          have e : ((n + 1 : ℕ) : ℝ) - 2 = (n : ℝ) - 1 := by push_cast; ring
          rwa [e] at this
        · have : n = k := by omega
          subst this; exact hgap)
    have hsteer2 : T'.pl.steerSched (k + 2) = Tower.Schedule.steerR fA2 ρ2 (k + 2) := by
      unfold Tower.TowerData.steerSched
      exact (Tower.Schedule.steerR_congr fA2 T'.pl.frakA ρ2 T'.pl.rho (k + 1)
          (fun n hn ↦ (hfA2 n hn).symm)
        (fun n hn ↦ (hρ2 n hn).symm) (k + 2) (by omega)).1
    have heq := Tower.Schedule.sweepSep_eq fA2 ρ2 hG2 (T'.pl.clock k (T'.pl.t (k + 1)))
        (k + 1) (by omega)
    rw [Nat.add_sub_cancel, hfA2 k (by omega), hρ2 (k + 1) le_rfl] at heq
    unfold Tower.TowerData.sweepSep
    rw [Nat.add_sub_cancel, show k + 1 + 1 = k + 2 by ring, hsteer2, heq]
    have h55 : T'.pl.clock k (T'.pl.t (k + 1)) / 55.2 ≤ 2.42 / 55.2 :=
      div_le_div_of_nonneg_right hW0.2 (by norm_num)
    have : (2.42 : ℝ) / 55.2 ≤ 0.05 := by norm_num
    linarith
  · rw [Nat.add_sub_cancel]; linarith [hW0.2]
  · intro n hn hnk
    rcases Nat.lt_or_ge (n + 1) (k + 1) with h | h
    · exact hSR.S7_gauge n hn (by omega)
    · have hn1 : n = k := by omega
      subst hn1
      refine ⟨?_, g2, g3, g4⟩
      have hNeq : T'.pl.N (n + 1) = p.N := by unfold Tower.TowerData.N; simp [hp]
      rw [hNeq]; unfold LayerParams.N; rw [Real.log_exp]
      have hβpos := p.β_pos
      have hden : 0 < (p.m0 : ℝ) + p.β := by positivity
      have hm0 : (p.m0 : ℝ) + p.β ≤ 1 / (8 * p.β) := by
        have h1 : (p.m0 : ℝ) ≤ 1 / (8 * p.β) - 10 := by
          unfold LayerParams.m0
          have hfl : ((Nat.floor (1 / (8 * p.β)) : ℕ) : ℝ) ≤ 1 / (8 * p.β) :=
            Nat.floor_le (by positivity)
          have : ((Nat.floor (1 / (8 * p.β)) - 10 : ℕ) : ℝ) ≤ (Nat.floor (1 / (8 * p.β)) : ℝ) - 10 ∨
              (Nat.floor (1 / (8 * p.β)) : ℕ) < 10 := by
            by_cases h10 : 10 ≤ Nat.floor (1 / (8 * p.β))
            · left; rw [Nat.cast_sub h10]; norm_num
            · right; omega
          rcases this with h2 | h2
          · linarith
          · have : (Nat.floor (1 / (8 * p.β)) - 10 : ℕ) = 0 := by omega
            rw [this]; push_cast
            have : (10 : ℝ) ≤ 1 / (8 * p.β) := by
              rw [le_div_iff₀ (by positivity)]; nlinarith [p.β_le]
            linarith
        linarith [p.β_le]
      have hΛge : 0.634 * T'.pl.rho n ^ (1 / 2 : ℝ) ≤ p.Λ := by rw [hρk]; exact hgain.2
      rw [le_div_iff₀ hden]
      have h1 : 5.07 * p.β * T'.pl.rho n ^ (1 / 2 : ℝ) * ((p.m0 : ℝ) + p.β) ≤
          5.07 * p.β * T'.pl.rho n ^ (1 / 2 : ℝ) * (1 / (8 * p.β)) :=
            mul_le_mul_of_nonneg_left hm0 (by positivity)
      have h2 : 5.07 * p.β * T'.pl.rho n ^ (1 / 2 : ℝ) * (1 / (8 * p.β)) =
          (5.07 / 8) * T'.pl.rho n ^ (1 / 2 : ℝ) * (p.β / p.β) := by
        ring
      rw [div_self hβpos.ne', mul_one] at h2
      linarith

/-- The amplitude ladder at stage `k ≥ 1`: `frakA k = frakA (k - 1) · rho k` with `rho k ≥ 10¹⁰`,
`1 ≤ frakA (k - 1) ≤ rho k ^ 0.4`, `frakA k ≤ rho k ^ 1.4` and `Aflat k ≤ rho k ²`. -/
private theorem theoremHR_state_next_aux_ladder (Cn : ℝ → ℝ) (b : RingBaseParams g)
    (T' : TowerData g κc Pr)
    (k : ℕ) (hk : 1 ≤ k)
    (hSR : T'.StateRed Cn k) (hB' : T'.BaseOKRing Cn b) (hκ : 0 < κc) (hklog : |Real.log κc| ≤ 30) :
    T'.pl.frakA k = T'.pl.frakA (k - 1) * T'.pl.rho k ∧ (1e10 : ℝ) ≤ T'.pl.rho k ∧
    1 ≤ T'.pl.frakA (k - 1) ∧
    T'.pl.frakA (k - 1) ≤ T'.pl.rho k ^ (0.4 : ℝ) ∧ T'.pl.frakA k ≤ T'.pl.rho k ^ (1.4 : ℝ) ∧
    T'.pl.Aflat k ≤ T'.pl.rho k ^ 2 := by
  have hApos := hSR.Aflat_pos
  obtain ⟨fA, ρ', hG, hfA, hρ', -⟩ :=
    TowerEstimates.TowerData.schedule_prefix T'.pl k hSR.toStateCore
  obtain ⟨h5, -, -, -, -, -⟩ := Tower.Schedule.steer_small_facts_aux fA ρ' hG
  have hA0 : T'.pl.Aflat 0 = T'.pl.base.A0 :=
    TowerEstimates.TowerData.schedule_prefix_aux_aflat0 T'.pl
  have hfr : ∀ i, T'.pl.frakA i = κc * T'.pl.Aflat i := fun i ↦ rfl
  have hf0 : T'.pl.frakA 0 = 1e5 := by rw [hfr, hA0, hB'.normalisation]
  have hAk1 := hApos (k - 1) (by omega)
  have hAk := hApos k le_rfl
  have hrho : T'.pl.rho k = T'.pl.Aflat k / T'.pl.Aflat (k - 1) := rfl
  have hAeq : T'.pl.Aflat k = T'.pl.Aflat (k - 1) * T'.pl.rho k := by rw [hrho]; field_simp
  have hfeq : T'.pl.frakA k = T'.pl.frakA (k - 1) * T'.pl.rho k := by rw [hfr, hfr, hAeq]; ring
  have hρ10 : (1e10 : ℝ) ≤ T'.pl.rho k := hSR.S7_rho k hk le_rfl
  have hρpos : 0 < T'.pl.rho k := by linarith
  obtain ⟨_, hκie⟩ := Tower.child_gauge_scalars_aux_kappa hκ hklog
  have he30 := Tower.child_gauge_scalars_aux_e30
  have hf1 : 1 ≤ T'.pl.frakA (k - 1) := by rw [← hfA (k - 1) (by omega)]; linarith [h5 (k - 1)]
  have hstep : T'.pl.frakA (k - 1) ≤ T'.pl.rho k ^ (0.4 : ℝ) ∧ T'.pl.Aflat (k - 1) ≤
      T'.pl.rho k := by
    rcases Nat.lt_or_ge k 2 with hk1 | hk2
    · have hk1' : k = 1 := by omega
      subst hk1'
      have hρ1' : (2.8e23 : ℝ) ≤ T'.pl.rho 1 := by
        have := hSR.S7_rho1; rw [hB'.normalisation] at this; norm_num at this ⊢; exact this
      simp only [Nat.sub_self]
      refine ⟨?_, ?_⟩
      · rw [hf0]
        have h5' : ((1e5 : ℝ)) ^ (5 : ℕ) ≤ (T'.pl.rho 1 ^ (0.4 : ℝ)) ^ (5 : ℕ) := by
          rw [← Real.rpow_natCast (T'.pl.rho 1 ^ (0.4 : ℝ)), ← Real.rpow_mul hρpos.le]
          norm_num; nlinarith
        exact (pow_le_pow_iff_left₀ (by norm_num) (Real.rpow_nonneg hρpos.le _) (by norm_num)).1 h5'
      · rw [hA0]
        have : T'.pl.base.A0 = 1e5 * κc⁻¹ := by field_simp; rw [mul_comm]; exact hB'.normalisation
        rw [this]
        nlinarith [mul_le_mul_of_nonneg_left hκie (by norm_num : (0 : ℝ) ≤ 1e5)]
    · have hgap := hSR.S7_gap k hk2 le_rfl
      have hexp : (2.5 : ℝ) ≤ 2.5 + 3.17 * ((k : ℝ) - 2) := by
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        nlinarith
      have h67 : (1 : ℝ) ≤ Real.exp 67 := Real.one_le_exp (by norm_num)
      have hpow : T'.pl.frakA (k - 1) ^ (2.5 : ℝ) ≤ T'.pl.rho k := by
        have h1 : T'.pl.frakA (k - 1) ^ (2.5 : ℝ) ≤
            T'.pl.frakA (k - 1) ^ (2.5 + 3.17 * ((k : ℝ) - 2)) :=
          Real.rpow_le_rpow_of_exponent_le hf1 hexp
        have h2 : T'.pl.frakA (k - 1) ^ (2.5 + 3.17 * ((k : ℝ) - 2)) ≤
            Real.exp 67 * T'.pl.frakA (k - 1) ^ (2.5 + 3.17 * ((k : ℝ) - 2)) :=
          le_mul_of_one_le_left (Real.rpow_nonneg (by linarith) _) h67
        linarith
      refine ⟨?_, ?_⟩
      · calc T'.pl.frakA (k - 1) = (T'.pl.frakA (k - 1) ^ (2.5 : ℝ)) ^ (0.4 : ℝ) := by
              rw [← Real.rpow_mul (by linarith)]; norm_num
          _ ≤ T'.pl.rho k ^ (0.4 : ℝ) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hpow (by norm_num)
      · have hA : T'.pl.Aflat (k - 1) = T'.pl.frakA (k - 1) * κc⁻¹ := by rw [hfr]; field_simp
        have h1 : T'.pl.frakA (k - 1) ≤ T'.pl.frakA (k - 1) ^ (2.5 : ℝ) := by
          conv_lhs => rw [← Real.rpow_one (T'.pl.frakA (k - 1))]
          exact Real.rpow_le_rpow_of_exponent_le hf1 (by norm_num)
        have h2 : Real.exp 30 ≤ Real.exp 67 := Real.exp_le_exp.2 (by norm_num)
        have h3 : T'.pl.frakA (k - 1) ^ (2.5 : ℝ) ≤
            T'.pl.frakA (k - 1) ^ (2.5 + 3.17 * ((k : ℝ) - 2)) :=
          Real.rpow_le_rpow_of_exponent_le hf1 hexp
        rw [hA]
        calc T'.pl.frakA (k - 1) * κc⁻¹ ≤
              T'.pl.frakA (k - 1) ^ (2.5 + 3.17 * ((k : ℝ) - 2)) * Real.exp 67 :=
              mul_le_mul (h1.trans h3) (hκie.trans h2) (inv_pos.2 hκ).le
                (Real.rpow_nonneg (by linarith) _)
          _ ≤ T'.pl.rho k := by rw [mul_comm]; exact hgap
  obtain ⟨hst1, hst2⟩ := hstep
  have hf14 : T'.pl.frakA k ≤ T'.pl.rho k ^ (1.4 : ℝ) := by
    rw [hfeq, show (1.4 : ℝ) = 0.4 + 1 by norm_num, Real.rpow_add hρpos, Real.rpow_one]
    exact mul_le_mul_of_nonneg_right hst1 hρpos.le
  have hA2 : T'.pl.Aflat k ≤ T'.pl.rho k ^ 2 := by nlinarith
  exact ⟨hfeq, hρ10, hf1, hst1, hf14, hA2⟩

/-- The size conditions between stage `k` and the next frequency: `N k` and `frakA k` are bounded by
powers of `log N (k + 1) / β`. -/
private theorem theoremHR_state_next_aux_S7_gauge_next (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ)
    (Kc : ThrConsts) (b : RingBaseParams g)
    (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr)
    (hrun : T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext)
    (hB' : T'.BaseOKRing Cn b)
    (hgain : 0 < T'.pl.growth (k + 1) (T'.pl.t (k + 1)) ∧
      0.634 * T.pl.rho k ^ (1 / 2 : ℝ) ≤ (T'.pl.P (k + 1)).Λ)
    (hthr : NStar βnext ≤ T'.pl.N (k + 1))
    (hNkpos : 0 < T'.pl.N k) (hNβA : T'.pl.N k ^ (T'.pl.P k).β ≤ T'.pl.Aflat k)
    (hSR : T'.StateRed Cn k) :
    T'.pl.N k ≤ (Real.log (T'.pl.N (k + 1)) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T'.pl.P k).β) ∧
    T'.pl.frakA k ≤ (Real.log (T'.pl.N (k + 1)) / (5 * (T'.pl.P (k + 1)).β)) ^ (3.1 : ℝ) := by
  have hk : 1 ≤ k := hD.hk
  have hκ : 0 < κc := hD.kpos
  obtain ⟨_, hρ10, _, _, hf14, hA2⟩ :=
    theoremHR_state_next_aux_ladder Cn b T' k hk hSR hB' hκ hD.klog
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hrun.agrees.pl
      hD.state.1.t_mono
  have hρk : T'.pl.rho k = T.pl.rho k := (hsc k le_rfl).2.2.2.2.2.2.1
  have hβ : (T'.pl.P (k + 1)).β = βnext := hrun.beta
  set p := T'.pl.P (k + 1) with hp
  have hβpos : 0 < βnext := hβ ▸ p.β_pos
  have hβle : βnext ≤ 1 / 80 := hβ ▸ p.β_le
  have hNk1 : T'.pl.N (k + 1) = p.N := by rw [hp]; simp [Tower.TowerData.N]
  have hρpos : 0 < T'.pl.rho k := by linarith
  have hρhnn : 0 ≤ T'.pl.rho k ^ (1 / 2 : ℝ) := Real.rpow_nonneg hρpos.le _
  have hβk : 0 < (T'.pl.P k).β := (T'.pl.P k).β_pos
  have hΛ : 0 ≤ p.Λ :=
    le_trans (mul_nonneg (by norm_num)
        (Real.rpow_nonneg (le_of_lt (by rw [← hρk]; exact hρpos)) _)) hgain.2
  obtain ⟨_, h8, _⟩ := Tower.child_gauge_scalars_aux_logN p hΛ
  set L := Real.log (T'.pl.N (k + 1)) with hL
  have hLp : Real.log p.N = L := by rw [hL, hNk1]
  rw [hLp, hβ] at h8
  have hgain' : 0.634 * T'.pl.rho k ^ (1 / 2 : ℝ) ≤ p.Λ := by rw [hρk]; exact hgain.2
  have hL507 : 5.07 * βnext * T'.pl.rho k ^ (1 / 2 : ℝ) ≤ L := by
    have hg8 : 8 * βnext * (0.634 * T'.pl.rho k ^ (1 / 2 : ℝ)) ≤ 8 * βnext * p.Λ :=
      mul_le_mul_of_nonneg_left hgain' (by positivity)
    have : 0 ≤ βnext * T'.pl.rho k ^ (1 / 2 : ℝ) := mul_nonneg hβpos.le hρhnn
    linarith
  have hCr : 8 / βnext + 4 ≤ Cr βnext := hD.cg βnext hβpos hβle
  have hCn0 : 0 < Cn βnext := lt_of_lt_of_le (lt_of_lt_of_le (by positivity) hCr) (hD.cn βnext)
  obtain ⟨-, habsE⟩ := nstarRing_spec (thr4RingOf g K hK Pr Cr χ₀ hχ) Cn Kc βnext (T'.pl.N (k + 1))
      hβpos hβle hCn0
    ((hD.ndom βnext hβpos hβle).2.trans hthr)
  obtain ⟨h6400, _, _, -, -, _⟩ :=
    Tower.child_gauge_scalars_aux_abs14 βnext L hβpos hβle habsE.abs14
  have hLpos : 0 < L := by linarith
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = L * (1 / βnext) / 5.07 := ⟨_, rfl⟩
  have hW1 : T'.pl.rho k ^ (1 / 2 : ℝ) ≤ W := by
    have h1 : T'.pl.rho k ^ (1 / 2 : ℝ) * (5.07 * βnext) ≤ L := by linarith
    rw [hW, le_div_iff₀ (by norm_num), show L * (1 / βnext) = L / βnext by ring, le_div_iff₀ hβpos]
    linarith
  have hWnn : 0 ≤ W := hρhnn.trans hW1
  have hρh2 : (T'.pl.rho k ^ (1 / 2 : ℝ)) ^ 2 = T'.pl.rho k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρpos.le]; norm_num
  have hρW : T'.pl.rho k ≤ W ^ 2 := by rw [← hρh2]; exact pow_le_pow_left₀ hρhnn hW1 2
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = L / (2 * βnext) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = L / (5 * βnext) := ⟨_, rfl⟩
  have hWV : W ≤ V := by
    rw [hW, hV, show L * (1 / βnext) / 5.07 = L / (5.07 * βnext) by field_simp]
    exact div_le_div_of_nonneg_left hLpos.le (by positivity) (by linarith)
  have hVY : V ≤ Y := by
    rw [hV, hY]; exact div_le_div_of_nonneg_left hLpos.le (by positivity) (by linarith)
  have hWY : W ≤ Y := hWV.trans hVY
  have hW80 : 1 ≤ W := by
    rw [hW, le_div_iff₀ (by norm_num)]
    have h80 : (80 : ℝ) ≤ 1 / βnext := by rw [le_div_iff₀ hβpos]; linarith
    have := mul_le_mul h6400 h80 (by norm_num) hLpos.le
    linarith
  have hV1 : 1 ≤ V := hW80.trans hWV
  have hNβY : T'.pl.N k ^ (T'.pl.P k).β ≤ Y ^ 4 := by
    calc T'.pl.N k ^ (T'.pl.P k).β ≤ T'.pl.Aflat k := hNβA
      _ ≤ T'.pl.rho k ^ 2 := hA2
      _ ≤ (W ^ 2) ^ 2 := pow_le_pow_left₀ hρpos.le hρW 2
      _ = W ^ 4 := by ring
      _ ≤ Y ^ 4 := pow_le_pow_left₀ hWnn hWY 4
  have h11ii : T'.pl.N k ≤ Y ^ (4 / (T'.pl.P k).β) := by
    have h1 : (T'.pl.N k ^ (T'.pl.P k).β) ^ (1 / (T'.pl.P k).β) ≤ (Y ^ 4) ^ (1 / (T'.pl.P k).β) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hNkpos.le _) hNβY (by positivity)
    rw [← Real.rpow_mul hNkpos.le, mul_one_div_cancel hβk.ne', Real.rpow_one] at h1
    rw [show (Y ^ 4 : ℝ) = Y ^ (4 : ℝ) by norm_cast, ← Real.rpow_mul (by linarith)] at h1
    rwa [show (4 : ℝ) * (1 / (T'.pl.P k).β) = 4 / (T'.pl.P k).β by ring] at h1
  have hiii : T'.pl.frakA k ≤ V ^ (3.1 : ℝ) := by
    have hρV : T'.pl.rho k ≤ V ^ 2 := hρW.trans (pow_le_pow_left₀ hWnn hWV 2)
    have hVnn : 0 ≤ V := by linarith
    calc T'.pl.frakA k ≤ T'.pl.rho k ^ (1.4 : ℝ) := hf14
      _ ≤ (V ^ 2) ^ (1.4 : ℝ) := Real.rpow_le_rpow hρpos.le hρV (by norm_num)
      _ = V ^ (2.8 : ℝ) := by
          rw [show (V ^ 2 : ℝ) = V ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hVnn]; norm_num
      _ ≤ V ^ (3.1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [hβ, ← hY]; exact h11ii
  · rw [hβ, ← hV]; exact hiii

set_option maxHeartbeats 1600000 in
-- 806712 heartbeats: 66 `omega`, 26 `simp`, 7 `nlinarith`; 535-line proof, 71-line statement

/-- The tower is in its state at stage `k + 1`. Given the stage hypotheses at `k`, a stage run whose
records hold to its end, the ring inputs `RInputsRing` and room for the ring constants below the
gauge, the run `T'` satisfies `State` at `k + 1`. -/
theorem theoremHR_state_next (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (NStar Cr Cd Cn Cε En NEn NCd Nrow : ℝ → ℝ)
    (Kc : ThrConsts) (b : RingBaseParams g)
    (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr)
    (hrun : T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext)
    (hΛnext : Real.exp Λnext ≤ T'.pl.growth (k + 1) (T'.pl.t (k + 1)) ∧
      T'.pl.growth (k + 1) (T'.pl.t (k + 1)) * (T'.pl.P (k + 1)).thetaSeed ≤
        31 * (T'.pl.P (k + 1)).thetaPark)
    (hB' : T'.BaseOKRing Cn b) (hreg : T'.RunRegular k (T'.pl.t (k + 1)))
    (hlam : NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
      Real.log ((T'.pl.P (k + 1)).N) ∧
      T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N))
    (hlen : T'.pl.t (k + 1) - T.pl.t k ≤ 2)
    (hgrow : ∀ s ∈ Ioc (T.pl.t k) (T'.pl.t (k + 1)),
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k s)
      (hhalf : ∀ j, 1 ≤ j → j ≤ k + 1 → T'.gaugeL En j ≤ T'.gaugeL Cn j / 2)
    (hthrEn : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤
      T'.pl.N j → NEn (T'.pl.P j).β ≤ T'.pl.N j)
    (hthrCd : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤
      T'.pl.N j → NCd (T'.pl.P j).β ≤ T'.pl.N j)
    (hrec : ∀ s ∈ Icc (T.pl.t k) (T'.pl.t (k + 1)),
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s)
    (hcar : ∀ s ∈ Icc (T.pl.t k) (T'.pl.t (k + 1)), StageCarried Cn T T' k s)
    (hclass : TowerEstimates.TowerData.ClassFacts T'.pl k (T'.pl.t (k + 1)))
    (hxc : ContDiffOn ℝ ∞ T'.xc (Icc 0 (T'.pl.t (k + 1))))
    (hland : Tower.TowerData.landingFn Tower.flatScheme k (fun _ ↦ T'.pl) c.D = 0 ∧
      c.D ∈ Icc (1.47 : ℝ) 1.60)
    (hslowPark : (37 / 20 : ℝ) ≤ T'.pl.slow k (T'.pl.t (k + 1)))
    (hW : T'.pl.clock k (T'.pl.t (k + 1)) ∈ Icc (2.12 : ℝ) 2.42 ∧
      T'.pl.delta k (T'.pl.t (k + 1)) ∈
        Icc (0.175 * T'.pl.psi0 (k + 1)) (0.311 * T'.pl.psi0 (k + 1)) ∧
      T'.pl.psi0 (k + 1) * ‖T'.pl.xiN (k + 1) (T'.pl.t (k + 1))‖ ∈ Icc (3.2 : ℝ) 5.7 ∧
      T'.pl.slow k (T'.pl.t (k + 1)) ≤ 3.8)
    (hthr : NStar βnext ≤ T'.pl.N (k + 1))
    (hchild : ∀ m, 1 ≤ m → m ≤ k + 1 → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).childBuilt T' Cr m)
    (hrecCn : ∀ m, 1 ≤ m → m ≤ k + 1 →
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cn m (T'.pl.t (k + 1)) ∧
        (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cn m (T'.pl.t (k + 1)) ∧
        (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).forceOK T' m (T'.pl.t (k + 1)))
    (hH1own : ∃ C : ℝ, 0 < C ∧ 2 * C ≤ (T'.pl.P (k + 1)).gauge (Cn (T'.pl.P (k + 1)).β) ∧
      T'.pl.H1m (k + 1) C (T'.pl.t (k + 1)))
    (hWalign : T'.pl.whatD (k + 1) (T'.pl.t (k + 1)) = 0 ∧ T'.pl.t (k + 1) - T.pl.t k ≤
      T.pl.varsigma k ∧
      T'.pl.xiN (k + 1) (T'.pl.t (k + 1)) = (T'.pl.xiN (k + 1) (T'.pl.t (k + 1)) 1) • e 1 ∧
      0 < T'.pl.xiN (k + 1) (T'.pl.t (k + 1)) 1)
    (hstrain : T'.pl.strain (k + 1) (T.pl.t k) (T'.pl.t (k + 1)) ≤ 2.2 + 5.7 / T'.pl.psi0 (k + 1))
    (hbirth : ∃ tv : ℝ, T'.pl.tIn (k + 1) < tv ∧ tv < T'.pl.t (k + 1) ∧
      (∀ t' ∈ Icc (T'.pl.tIn (k + 1)) (T'.pl.tIn (k + 1) + (T'.pl.N ((k + 1) - 1))⁻¹),
        ‖T'.pl.Rhat (k + 1) t' (T'.pl.tIn (k + 1))‖ ≤ Real.exp 3) ∧
      MonotoneOn (T'.pl.growth (k + 1)) (Icc tv (T'.pl.t (k + 1))) ∧
      (∀ t' ∈ Ico tv (T'.pl.t (k + 1)), 0 < T'.pl.whatD (k + 1) t') ∧
      T'.pl.whatD (k + 1) (T'.pl.t (k + 1)) = 0 ∧ Real.exp ((T'.pl.P (k + 1)).Λ) ≤
        T'.pl.growth (k + 1) (T'.pl.t (k + 1)) ∧
      T'.pl.growth (k + 1) (T'.pl.t (k + 1)) * (T'.pl.P (k + 1)).thetaSeed ≤
        31 * (T'.pl.P (k + 1)).thetaPark)
    (hgain : 0 < T'.pl.growth (k + 1) (T'.pl.t (k + 1)) ∧
      0.634 * T.pl.rho k ^ (1 / 2 : ℝ) ≤ (T'.pl.P (k + 1)).Λ)
    (hnodeNext : T'.node (k + 2) (T'.pl.t (k + 1)) = T'.xc (T'.pl.t (k + 1)))
    (hgrowCd : T'.LnodeGrow Cd (k + 1) (T'.pl.tIn (k + 1)) (T'.pl.t (k + 1)))
    (Cring : ℕ → ℝ) (εring : ℝ)
    (HR : RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T T' b Kc k c βnext Λnext aPrevNext
      (T'.pl.t (k + 1)) Cn Cε Cring εring)
    (hCring : ∀ m, 1 ≤ m → m ≤ k → 0 < Cring m ∧
      2 * Cring m ≤ (T'.pl.P m).gauge (Cn (T'.pl.P m).β)) :
    T'.State (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cn (k + 1) := by
  have hloc := PDEIface.ofPDE_isLocal g κc Pr K hK χ₀ hχ η b
  obtain ⟨hSR, hSP⟩ := stateR_transport _ hloc Cn T T' k hrun.agrees hD.state
  have hk : 1 ≤ k := hD.hk
  have htimes : ∀ i, i ≤ k → T'.pl.t i = T.pl.t i := fun i hi ↦ (hrun.agrees.pl.times i hi).1
  have htk : T'.pl.t k = T.pl.t k := htimes k le_rfl
  obtain ⟨hms1, hms2⟩ := hrun.tD_gt
  have hlt : T'.pl.t k < T'.pl.t (k + 1) := by rw [htk]; exact hms1.trans hms2
  have hle : ∀ i j, i ≤ j → j ≤ k → T'.pl.t i ≤ T'.pl.t j := fun i j hij hjk ↦
    hSR.t_mono.monotoneOn (by simpa using hij.trans hjk) (by simpa using hjk) hij
  have f_t_mono : StrictMonoOn T'.pl.t {i | i ≤ k + 1} := by
    intro i hi j hj hij
    simp only [Set.mem_ofPred_eq] at hi hj
    rcases Nat.lt_or_ge j (k + 1) with hjk | hjk
    · exact hSR.t_mono (by simpa using (show i ≤ k by omega))
          (by simpa using (show j ≤ k by omega)) hij
    · have hj' : j = k + 1 := by omega
      subst hj'
      exact (hle i k (by omega) le_rfl).trans_lt hlt
  have f_man_mem : ∀ m, 1 ≤ m → m ≤ k + 1 →
      T'.pl.manStart m ∈ Ioo (T'.pl.t (m - 1)) (T'.pl.t m) := by
    intro m hm1 hm
    rcases Nat.lt_or_ge m (k + 1) with hmk | hmk
    · exact hSR.man_mem m hm1 (by omega)
    · have hm' : m = k + 1 := by omega
      subst hm'
      rw [Nat.add_sub_cancel, htk]
      exact ⟨hms1, hms2⟩
  have f_S2_land : ∀ m, m < k + 1 → T'.pl.clock m (T'.pl.t (m + 1)) ∈ Icc (2.12 : ℝ) 2.42 := by
    intro m hm
    rcases Nat.lt_or_ge m k with hmk | hmk
    · exact hSR.S2_land m hmk
    · have hm' : m = k := by omega
      subst hm'; exact hW.1
  have f_S3_land : ∀ m, m < k + 1 →
      T'.pl.delta m (T'.pl.t (m + 1)) ∈
        Icc (0.175 * T'.pl.psi0 (m + 1)) (0.311 * T'.pl.psi0 (m + 1)) := by
    intro m hm
    rcases Nat.lt_or_ge m k with hmk | hmk
    · exact hSR.S3_land m hmk
    · have hm' : m = k := by omega
      subst hm'; exact hW.2.1
  have f_W3 : ∀ m, 1 ≤ m → m ≤ k + 1 → T'.pl.psi0 m * ‖T'.pl.xiN m (T'.pl.t m)‖ ∈
      Icc (3.2 : ℝ) 5.7 := by
    intro m hm1 hm
    rcases Nat.lt_or_ge m (k + 1) with hmk | hmk
    · exact hSR.W3_stretch m hm1 (by omega)
    · have hm' : m = k + 1 := by omega
      subst hm'; exact hW.2.2.1
  have f_node_ins : ∀ j, 1 ≤ j → j ≤ k + 1 + 1 → T'.node j (T'.pl.tIn j) = T'.xc (T'.pl.tIn j) := by
    intro j hj1 hj
    rcases Nat.lt_or_ge j (k + 2) with hjk | hjk
    · exact hSR.node_ins j hj1 (by omega)
    · have hj' : j = k + 2 := by omega
      subst hj'
      exact hnodeNext
  have hsc := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hrun.agrees.pl hD.state.1.t_mono
  have f_sched : ∀ m, 1 ≤ m → m ≤ k + 1 →
      (T'.pl.P m).steer = T'.pl.steerSched m ∧ (T'.pl.P m).aPrev =
        κc * T'.pl.Agrad (m - 1) (T'.pl.manStart m) := by
    intro m hm1 hm
    rcases Nat.lt_or_ge m (k + 1) with hmk | hmk
    · exact hSR.sched m hm1 (by omega)
    · have hm' : m = k + 1 := by omega
      subst hm'
      refine ⟨?_, ?_⟩
      · rw [hrun.sched.1, (hsc.2.1 (k + 1) le_rfl).1]
      · rw [hrun.sched.2, hrun.aman, Nat.add_sub_cancel]; rfl
  have hκ : 0 < κc := hD.kpos
  have hramp_end := theoremHR_state_next_aux_ramp K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k
      βnext Λnext aPrevNext hD c T' hrun hrec hSR
  have hW' := hW
  obtain ⟨hW1, hW2, hW3, hW4⟩ := hW'
  have hWalign' := hWalign
  obtain ⟨hW0, hW5, hW6, hW6'⟩ := hWalign'
  have hramp1 : T'.pl.ramp (k + 1) (T'.pl.t (k + 1)) = 1 := by
    unfold Tower.TowerData.ramp
    apply Pr.hw.one
    have hN : 0 < T'.pl.N (k + 1 - 1) := TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl _
    rw [Nat.add_sub_cancel] at hN ⊢
    have h1 : (T'.pl.N k)⁻¹ ≤ T'.pl.t (k + 1) - T'.pl.tIn (k + 1) := by linarith
    have := mul_le_mul_of_nonneg_left h1 hN.le
    rw [mul_inv_cancel₀ hN.ne'] at this
    exact this
  have hseed : 0 < (T'.pl.P (k + 1)).thetaSeed := (T'.pl.P (k + 1)).thetaSeed_pos
  have hΘ1 : T'.pl.Theta (k + 1) (T'.pl.t (k + 1)) ≠ 0 := by
    unfold Tower.TowerData.Theta Tower.TowerData.sgnAmp
    rw [ite_eq_right (by omega), hramp1, one_mul]
    have := mul_pos hseed hgain.1
    intro h0; linarith
  have hxi1 : T'.pl.xi (k + 1) (T'.pl.t (k + 1)) ≠ 0 := by
    have hN : 0 < T'.pl.N (k + 1) := TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl _
    have hx : T'.pl.xiN (k + 1) (T'.pl.t (k + 1)) ≠ 0 := by
      intro h0; rw [h0, norm_zero, mul_zero] at hW3; linarith [hW3.1]
    unfold Tower.TowerData.xi; exact smul_ne_zero hN.ne' hx
  have hAf1 : 0 < T'.pl.Aflat (k + 1) := by
    change 0 < T'.pl.Agrad (k + 1) (T'.pl.t (k + 1))
    unfold Tower.TowerData.Agrad
    exact mul_pos (abs_pos.2 hΘ1) (norm_pos_iff.2 hxi1)
  obtain ⟨-, hsteerS', hvarsig', -⟩ :=
    TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hrun.agrees.pl hD.state.1.t_mono
  have hsteerS : ∀ i, i ≤ k + 1 → T'.pl.steerSched i = T.pl.steerSched i :=
    fun i hi ↦ (hsteerS' i hi).1
  have hvarsig : T'.pl.varsigma k = T.pl.varsigma k := hvarsig' k le_rfl
  have hsteer1 : 0 < T'.pl.steerSched (k + 1) := by
    unfold Tower.TowerData.steerSched Tower.Schedule.steerR
    split_ifs with h2
    · positivity
    · rw [Nat.add_sub_cancel]
      have hA : 0 < T'.pl.frakA k := mul_pos hκ (hSR.Aflat_pos k le_rfl)
      have hρ : 0 < T'.pl.rho k := lt_of_lt_of_le (by norm_num) (hSR.S7_rho k hk le_rfl)
      exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hA _)) (Real.rpow_pos_of_pos hρ _)
  have hψ1 : 0 < T'.pl.psi0 (k + 1) := by
    change 0 < (T'.pl.P (k + 1)).psi0
    unfold LayerParams.psi0
    rw [hrun.sched.1, ← hsteerS (k + 1) le_rfl]
    exact mul_pos hsteer1 (Real.rpow_pos_of_pos (T'.pl.P (k + 1)).aPrev_pos _)
  have f_Aflat_pos : ∀ m, m ≤ k + 1 → 0 < T'.pl.Aflat m := by
    intro m hm
    rcases Nat.lt_or_ge m (k + 1) with hmk' | hmk'
    · exact hSR.Aflat_pos m (by omega)
    · have hm1 : m = k + 1 := by omega
      subst hm1; exact hAf1
  have f_Theta_ne : ∀ m, m ≤ k + 1 → T'.pl.Theta m (T'.pl.t m) ≠ 0 := by
    intro m hm
    rcases Nat.lt_or_ge m (k + 1) with hmk' | hmk'
    · exact hSR.Theta_ne m (by omega)
    · have hm1 : m = k + 1 := by omega
      subst hm1; exact hΘ1
  have f_ramp_end : ∀ m, 1 ≤ m → m ≤ k + 1 → T'.pl.tIn m + (T'.pl.N (m - 1))⁻¹ ≤ T'.pl.t m := by
    intro m hm hmk
    rcases Nat.lt_or_ge m (k + 1) with hmk' | hmk'
    · exact hSR.ramp_end m hm (by omega)
    · have hm1 : m = k + 1 := by omega
      subst hm1
      simpa using hramp_end
  have f_lengths : ∀ j, 1 ≤ j → j + 1 ≤ k + 1 → T'.pl.t (j + 1) - T'.pl.t j ≤
      Real.exp 0.0022 * T'.pl.varsigma j := by
    intro j hj hjk
    rcases Nat.lt_or_ge (j + 1) (k + 1) with hjk' | hjk'
    · exact hSR.lengths j hj (by omega)
    · have hj1 : j = k := by omega
      subst hj1
      have h5 := hW5
      rw [← hvarsig, ← htk] at h5
      have hc : (1 : ℝ) ≤ Real.exp 0.0022 := Real.one_le_exp (by norm_num)
      nlinarith
  have f_man_dur : ∀ m, 1 ≤ m → m + 1 ≤ k + 1 → T'.pl.t (m + 1) - T'.pl.manStart (m + 1) ≤
      3.8 / (T'.pl.psi0 (m + 1) * T'.pl.sigmaFlat m) := by
    intro m hm hmk
    rcases Nat.lt_or_ge (m + 1) (k + 1) with hmk' | hmk'
    · exact hSR.man_dur m hm (by omega)
    · have hm1 : m = k := by omega
      subst hm1
      have h := hclass.elapsed.2 hms2.le
      have hσ : 0 < T'.pl.sigmaFlat m := Real.sqrt_pos.2 (mul_pos hκ (hSR.Aflat_pos m le_rfl))
      rw [le_div_iff₀ (mul_pos hψ1 hσ)]
      linarith
  have f_beta_dyadic : ∀ i j, 1 ≤ i → i ≤ j → j ≤ k + 1 →
      0 < (T'.pl.P i).β ∧ (T'.pl.P i).β ≤ 1 / 80 ∧ ∃ h : ℕ, (T'.pl.P i).β =
        2 ^ h * (T'.pl.P j).β := by
    intro i j hi hij hjk
    rcases Nat.lt_or_ge j (k + 1) with hjk' | hjk'
    · exact hSR.beta_dyadic i j hi hij (by omega)
    · have hj1 : j = k + 1 := by omega
      subst hj1
      have hβ1 : (T'.pl.P (k + 1)).β = βnext := hrun.beta
      rcases Nat.lt_or_ge i (k + 1) with hik | hik
      · obtain ⟨hpos, hle80, h, hh⟩ := hSR.beta_dyadic i k hi (by omega) le_rfl
        refine ⟨hpos, hle80, ?_⟩
        have hPk : T'.pl.P k = T.pl.P k := (hrun.agrees.pl.params k le_rfl).1
        rcases hD.beta with hb | hb
        · exact ⟨h, by rw [hh, hβ1, hb, hPk]⟩
        · refine ⟨h + 1, ?_⟩
          rw [hh, hβ1, hb, hPk, pow_succ]; ring
      · have hi1 : i = k + 1 := by omega
        subst hi1
        exact ⟨(T'.pl.P (k + 1)).β_pos, (T'.pl.P (k + 1)).β_le, 0, by simp⟩
  have f_S9_rest : T'.pl.ψ 0 = 0 ∧ derivWithin T'.pl.ψ (Icc 0 (T'.pl.t (k + 1))) 0 = 0 := by
    refine ⟨hSR.S9_rest.1, ?_⟩
    have h0 := hSR.S9_rest.2
    have hpos : 0 < T'.pl.t k := by
      have := hSR.t_mono (show (0 : ℕ) ∈ {i | i ≤ k} by simp)
          (show k ∈ {i | i ≤ k} by simp) (by omega)
      rwa [hSR.t_zero] at this
    have hset : (Icc 0 (T'.pl.t (k + 1)) : Set ℝ) =ᶠ[nhds (0 : ℝ)] (Icc 0 (T'.pl.t k) : Set ℝ) := by
      have hm : Iio (T'.pl.t k) ∈ nhds (0 : ℝ) := Iio_mem_nhds hpos
      filter_upwards [hm] with x hx
      simp only [Set.mem_Iio] at hx
      apply propext
      constructor
      · intro h; exact ⟨h.1, hx.le⟩
      · intro h; exact ⟨h.1, h.2.trans hlt.le⟩
    rw [derivWithin_congr_set hset]; exact h0
  have ht1 : T'.pl.t (k + 1) ∈ Icc (T.pl.t k) (T'.pl.t (k + 1)) := ⟨(hms1.trans hms2).le, le_rfl⟩
  have hcar1 := hcar _ ht1
  have htInle1 : ∀ m, 1 ≤ m → m ≤ k + 1 → T'.pl.tIn m ≤ T'.pl.t (k + 1) := by
    intro m hm1 hm
    change T'.pl.t (m - 1) ≤ T'.pl.t (k + 1)
    exact f_t_mono.monotoneOn (by simp; omega) (by simp) (by omega)
  have f_recipes := hrecCn
  have f_carried : ∀ m, 1 ≤ m → m ≤ k + 1 → ∀ r ∈ Layer.carriedRows,
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).carriedPiece T' Cn m r (T'.pl.t (k + 1)) :=
    fun m hm1 hm r _ ↦ (hrecCn m hm1 hm).2.1
  have f_Ljets : ∀ m, 1 ≤ m → m ≤ k + 1 → T'.Ljets Cn m (T'.pl.tIn m) (T'.pl.t (k + 1)) := by
    intro m hm1 hm
    refine hcar1.2.2.2.1 m hm1 hm ?_
    rcases Nat.lt_or_ge m (k + 1) with h | h
    · exact Or.inl (by omega)
    · right
      rw [show m = k + 1 by omega]
      change T'.pl.t (k + 1 - 1) < T'.pl.t (k + 1)
      rw [Nat.add_sub_cancel]; exact hlt
  have f_Lnode0 : T'.Lnode0 Cn 0 (T'.pl.t (k + 1)) := hcar1.2.2.2.2.1
  have f_dtot : T'.dTot 0 (T'.pl.t (k + 1)) ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 :=
    hcar1.2.2.2.2.2.2.1
  have f_birth : ∀ m, 1 ≤ m → m ≤ k + 1 → ∃ tv : ℝ, T'.pl.tIn m < tv ∧ tv < T'.pl.t m ∧
      (∀ t' ∈ Icc (T'.pl.tIn m) (T'.pl.tIn m + (T'.pl.N (m - 1))⁻¹),
        ‖T'.pl.Rhat m t' (T'.pl.tIn m)‖ ≤ Real.exp 3) ∧
      MonotoneOn (T'.pl.growth m) (Icc tv (T'.pl.t m)) ∧
      (∀ t' ∈ Ico tv (T'.pl.t m), 0 < T'.pl.whatD m t') ∧
      T'.pl.whatD m (T'.pl.t m) = 0 ∧ Real.exp (T'.pl.P m).Λ ≤ T'.pl.growth m (T'.pl.t m) ∧
      T'.pl.growth m (T'.pl.t m) * (T'.pl.P m).thetaSeed ≤ 31 * (T'.pl.P m).thetaPark := by
    intro m hm1 hm
    rcases Nat.lt_or_ge m (k + 1) with hmk | hmk
    · exact hSP.birth m hm1 (by omega)
    · have hm' : m = k + 1 := by omega
      subst hm'
      exact hbirth
  have f_S1 : ((∀ i, i < k + 1 → 0 < T'.pl.Omega i (T'.pl.t (k + 1))) ∧
      T'.pl.Omega (k + 1) (T'.pl.t (k + 1)) = 0) ∧
      (T'.pl.phiAng (k + 1) (T'.pl.t (k + 1)) = Real.pi / 2) ∧
      (∀ i, i < k + 1 → 0 < T'.pl.delta i (T'.pl.t (k + 1)) ∧
        Complex.arg (T'.pl.zc 0 (T'.pl.t (k + 1)) *
          (starRingEnd ℂ) (T'.pl.zc (k + 1) (T'.pl.t (k + 1)))) < Real.pi / 2) := by
    have ht1' : T'.pl.t (k + 1) ∈ Icc (T'.pl.t k) (T'.pl.t (k + 1)) := ⟨hlt.le, le_rfl⟩
    set a := T'.pl.xiN (k + 1) (T'.pl.t (k + 1)) 1 with ha
    have hz1 : T'.pl.zc (k + 1) (T'.pl.t (k + 1)) = ⟨0, a⟩ := by
      unfold Tower.TowerData.zc
      have h0 : T'.pl.xiN (k + 1) (T'.pl.t (k + 1)) 0 = 0 := by
        rw [hW6]; simp [e]
      rw [h0]
    refine ⟨⟨fun i hi ↦ ?_, ?_⟩, ?_, fun i hi ↦ ⟨?_, ?_⟩⟩
    · rcases Nat.lt_or_ge i k with hik | hik
      · exact (HR.torque i (by omega) (T'.pl.t (k + 1)) ht1').2.2.2.2
      · have hi1 : i = k := by omega
        subst hi1
        obtain ⟨hlo, -, -⟩ := (HR.orr i le_rfl).1 (T'.pl.t (i + 1)) ht1'
        have hA : 0 < T'.pl.Agrad i (T'.pl.t (i + 1)) := by
          have := lt_of_lt_of_le (Real.exp_pos _) hlo
          have hAf := hSR.Aflat_pos i le_rfl
          exact (div_pos_iff.1 this).elim (fun h ↦ h.1) (fun h ↦ absurd h.2 (not_lt.2 hAf.le))
        have hσ : 0 < T'.pl.sigmaS2 i := by
          unfold Tower.TowerData.sigmaS2; exact Real.sqrt_pos.2 (mul_pos hκ hA)
        have hc : T'.pl.Omega i (T'.pl.t (i + 1)) =
            T'.pl.clock i (T'.pl.t (i + 1)) * T'.pl.sigmaS2 i := by
          unfold Tower.TowerData.clock; field_simp
        rw [hc]; exact mul_pos (by linarith [hW1.1]) hσ
    · unfold Tower.TowerData.Omega
      rw [ite_eq_right (by omega), hW0]; simp
    · unfold Tower.TowerData.phiAng
      rw [hz1, Complex.arg_eq_pi_div_two_iff]
      exact ⟨rfl, hW6'⟩
    · rcases Nat.lt_or_ge i k with hik | hik
      · exact (HR.angles.1 i (by omega) (T'.pl.t (k + 1)) ht1').2.2.1
      · have hi1 : i = k := by omega
        subst hi1
        nlinarith [hW2.1]
    · have hz0 : T'.pl.zc 0 (T'.pl.t (k + 1)) =
          ⟨-Real.sin (T'.pl.ψ (T'.pl.t (k + 1))), Real.cos (T'.pl.ψ (T'.pl.t (k + 1)))⟩ := by
        unfold Tower.TowerData.zc Tower.TowerData.xiN
        simp [frameE2, e]
      obtain ⟨-, -, -, -, -, hsup⟩ := HR.closed (T'.pl.t (k + 1)) ht1'
      have hψb := hsup (T'.pl.t (k + 1)) ⟨by rw [← htk]; exact hlt.le, le_rfl⟩
      obtain ⟨-, hψS, hrat, -⟩ := schedule_sizes_ring _ T' Cn k ⟨hSR, hSP⟩
      have hsum : ∑ j ∈ Finset.Icc 1 (k + 1), 2 * T'.pl.psi0Sched j ≤ 0.014 := by
        set S := ∑ j ∈ Finset.Icc 1 (k + 1), T'.pl.psi0Sched j
        have hpos : ∀ j ∈ Finset.Icc 1 (k + 1), 0 ≤ T'.pl.psi0Sched j := fun j hj ↦
          (hψS j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2).1.le
        have h1 : S = T'.pl.psi0Sched 1 + ∑ j ∈ Finset.Icc 2 (k + 1), T'.pl.psi0Sched j := by rfl
        have h2 : ∑ j ∈ Finset.Icc 2 (k + 1), T'.pl.psi0Sched j ≤ 4.65e-4 * ∑ j ∈ Finset.Icc 1 k,
            T'.pl.psi0Sched j := by
          rw [Finset.mul_sum]
          have : Finset.Icc 2 (k + 1) = (Finset.Icc 1 k).image (· + 1) := by norm_num
          rw [this, Finset.sum_image (fun x _ y _ h ↦ by simpa using h)]
          exact Finset.sum_le_sum fun j hj ↦ hrat j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2
        have h3 : ∑ j ∈ Finset.Icc 1 k, T'.pl.psi0Sched j ≤ S :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl (by omega))
            (fun j hj _ ↦ hpos j hj)
        have h4 := (hψS 1 le_rfl (by omega)).2
        rw [← Finset.mul_sum]
        have : (0.0069 : ℝ) / (1 - 4.65e-4) ≤ 0.007 := by norm_num
        linarith
      have hψabs : |T'.pl.ψ (T'.pl.t (k + 1))| < Real.pi / 2 := by
        have := Real.pi_gt_three; linarith
      have hcos : 0 < Real.cos (T'.pl.ψ (T'.pl.t (k + 1))) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.1 hψabs).1], (abs_lt.1 hψabs).2⟩
      have hre :
          0 <
          (T'.pl.zc 0 (T'.pl.t (k + 1)) *
            (starRingEnd ℂ) (T'.pl.zc (k + 1) (T'.pl.t (k + 1)))).re := by
        rw [hz0, hz1]
        simp only [Complex.mul_re, Complex.conj_re, mul_zero, Complex.conj_im, mul_neg,
            sub_neg_eq_add, zero_add]
        exact mul_pos hcos hW6'
      have := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
      exact (abs_lt.1 this).2
  have htk0 : 0 < T'.pl.t k := by
    have := hSR.t_mono (show (0 : ℕ) ∈ {i | i ≤ k} by simp)
        (show k ∈ {i | i ≤ k} by simp) (by omega)
    rwa [hSR.t_zero] at this
  have hdiffAt : ∀ x, 0 < x → x ≤ T'.pl.t (k + 1) → DifferentiableAt ℝ T'.pl.ψ x := by
    intro x hx0 hx1
    rcases lt_or_eq_of_le hx1 with hlt1 | heq1
    · exact (hrun.smooth.differentiableOn (by simp)).differentiableAt (Icc_mem_nhds hx0 hlt1)
    · rw [heq1]; exact hrun.smooth_ends.2.1
  have hU1 : UniqueDiffOn ℝ (Icc (0 : ℝ) (T'.pl.t (k + 1))) := uniqueDiffOn_Icc (by linarith)
  have hUk : UniqueDiffOn ℝ (Icc (0 : ℝ) (T'.pl.t k)) := uniqueDiffOn_Icc htk0
  have hset0 : (Icc 0 (T'.pl.t (k + 1)) : Set ℝ) =ᶠ[nhds (0 : ℝ)] (Icc 0 (T'.pl.t k) : Set ℝ) := by
    filter_upwards [Iio_mem_nhds htk0] with x hx
    simp only [Set.mem_Iio] at hx
    apply propext
    exact ⟨fun h ↦ ⟨h.1, hx.le⟩, fun h ↦ ⟨h.1, h.2.trans hlt.le⟩⟩
  have f_S9_vel : ∀ t' ∈ Icc 0 (T'.pl.t (k + 1)),
      |derivWithin T'.pl.ψ (Icc 0 (T'.pl.t (k + 1))) t'| ≤ 1 := by
    intro t' ht'
    rcases le_or_gt t' (T'.pl.t k) with h1 | h1
    · have hv := hSR.S9_vel t' ⟨ht'.1, h1⟩
      rcases eq_or_lt_of_le ht'.1 with h0 | h0
      · subst h0; rw [derivWithin_congr_set hset0]; exact hv
      · rw [(hdiffAt t' h0 ht'.2).derivWithin (hU1 t' ht')]
        rw [(hdiffAt t' h0 ht'.2).derivWithin (hUk t' ⟨ht'.1, h1⟩)] at hv
        exact hv
    · have h0 : 0 < t' := htk0.trans h1
      rw [(hdiffAt t' h0 ht'.2).derivWithin (hU1 t' ht')]
      exact hclass.steerRate t' ⟨h1.le, ht'.2⟩
  have f_S9_half : |derivWithin T'.pl.ψ (Icc 0 (T'.pl.t (k + 1))) (T'.pl.t (k + 1))| ≤ 1 / 2 := by
    have hmem : T'.pl.t (k + 1) ∈ Icc (T.pl.t k) (T'.pl.t (k + 1)) := by omega
    have hd := (hrec (T'.pl.t (k + 1)) hmem).2.1
    have h := hd.2.2.2.2.2.2.2.2 (T'.pl.t (k + 1)) hmem
    rw [(hdiffAt _ (htk0.trans hlt) le_rfl).derivWithin (hU1 _ ⟨(htk0.trans hlt).le, le_rfl⟩)]
    exact h
  have hcond1 : Tower.StageCond T.pl T'.pl k (T'.pl.t (k + 1)) :=
    HR.closed (T'.pl.t (k + 1)) ⟨hlt.le, le_rfl⟩
  have f_L : ∀ m, 1 ≤ m → m ≤ k + 1 → T'.pl.IntervalL m (T'.pl.tIn m) (T'.pl.t (k + 1)) := by
    intro m hm1 hm
    rcases Nat.lt_or_ge m (k + 1) with hmk | hmk
    · exact (hcond1.2.2.1 m hm1 (by omega)).1
    · have hm' : m = k + 1 := by omega
      subst hm'
      obtain ⟨R, hK1, -, Kc1, hRH, -, -⟩ := (hrecCn (k + 1) (by omega) le_rfl).1
      refine ⟨fun u hu hle ↦ ?_, fun u hu hle ↦ ?_, fun u hu ↦ ?_, fun u hu v hv ↦ ?_⟩
      · have hu1 : u = T'.pl.t (k + 1) := le_antisymm hu.2 hle
        subst hu1
        change T'.pl.Aflat (k + 1) / 2 ≤ T'.pl.Aflat (k + 1) ∧ T'.pl.Aflat (k + 1) ≤
            8 * T'.pl.Aflat (k + 1)
        constructor <;> linarith
      · have hu1 : u = T'.pl.t (k + 1) := le_antisymm hu.2 hle
        subst hu1
        rw [f_S1.1.2, abs_zero]
        exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
      · have hx := (hRH.stretch u hu).2
        have hN : 0 < T'.pl.N (k + 1) := TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl _
        have heq : T'.pl.xiN (k + 1) u = R.xiN u := hK1.xiN_eq u hu
        unfold Tower.TowerData.xi
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hN, heq]
        unfold LayerParams.gammaStar
        have hψ : 0 < (T'.pl.P (k + 1)).psi0 := hψ1
        rw [div_mul_eq_mul_div, le_div_iff₀ hψ]
        rw [le_div_iff₀ hψ] at hx
        nlinarith [hx, norm_nonneg (R.xiN u), hN]
      · rw [← hK1.Phi_eq u hu v hv]
        exact hRH.deform u hu v hv
  have f_abandoned : ∀ m, m + 1 ≤ k + 1 →
      T'.pl.Abandoned m (T'.pl.t (m + 1)) (T'.pl.t (k + 1)) := by
    intro m hmk
    constructor
    intro u hu
    rcases Nat.lt_or_ge (m + 1) (k + 1) with hmk' | hmk'
    · rcases le_or_gt u (T'.pl.t k) with h1 | h1
      · exact (hSP.abandoned m (by omega)).tilt u ⟨hu.1, h1⟩
      · obtain ⟨-, -, -, -, hτpos, hτle, -⟩ := HR.angles.1 m (by omega) u ⟨h1.le, hu.2⟩
        exact ⟨hτpos.le, by nlinarith⟩
    · have hm1 : m = k := by omega
      subst hm1
      have hu1 : u = T'.pl.t (m + 1) := le_antisymm hu.2 hu.1
      subst hu1
      have hz1 : T'.pl.zc (m + 1) (T'.pl.t (m + 1)) =
          ((T'.pl.xiN (m + 1) (T'.pl.t (m + 1)) 1 : ℝ) : ℂ) * Complex.I := by
        unfold Tower.TowerData.zc
        have h0 : T'.pl.xiN (m + 1) (T'.pl.t (m + 1)) 0 = 0 := by rw [hW6]; simp [e]
        apply Complex.ext <;> simp [h0]
      have hτδ : T'.pl.tauTilt m (T'.pl.t (m + 1)) = T'.pl.delta m (T'.pl.t (m + 1)) := by
        unfold Tower.TowerData.tauTilt Tower.TowerData.delta
        rw [hz1, map_mul, Complex.conj_ofReal,
          show T'.pl.zc m (T'.pl.t (m + 1)) *
            ((((T'.pl.xiN (m + 1) (T'.pl.t (m + 1)) 1 : ℝ) : ℂ)) * (starRingEnd ℂ) Complex.I) =
            (((T'.pl.xiN (m + 1) (T'.pl.t (m + 1)) 1 : ℝ) : ℂ)) *
              (T'.pl.zc m (T'.pl.t (m + 1)) * (starRingEnd ℂ) Complex.I) by ring,
          Complex.arg_real_mul _ hW6']
      rw [hτδ]
      exact ⟨by nlinarith [hW2.1], by nlinarith [hW2.2]⟩
  have f_H1own : ∀ m, 1 ≤ m → m ≤ k + 1 → ∃ C : ℝ, 0 < C ∧
      2 * C ≤ (T'.pl.P m).gauge (Cn (T'.pl.P m).β) ∧
      T'.pl.H1m m C (T'.pl.t m) ∧ T'.pl.H1m m (1.05 * C) (T'.pl.t (k + 1)) := by
    intro m hm1 hm
    rcases Nat.lt_or_ge m (k + 1) with hmk | hmk
    · obtain ⟨hpos, hg⟩ := hCring m hm1 (by omega)
      exact ⟨Cring m, hpos, hg, HR.H1own m hm1 (by omega), (HR.h1m_of_landed m hm1 (by omega)).2⟩
    · have hm' : m = k + 1 := by omega
      subst hm'
      obtain ⟨C1, hpos, hg, hH⟩ := hH1own
      refine ⟨C1, hpos, hg, hH, fun s hs u hu ↦ ?_⟩
      obtain ⟨R, hK1, hamp, -⟩ := (hrecCn (k + 1) (by omega) le_rfl).1
      have huI : u ∈ Icc (T'.pl.tIn (k + 1)) (T'.pl.t (k + 1)) := ⟨hs.1.trans hu.1, hu.2⟩
      have hgu : 0 ≤ T'.pl.growth (k + 1) u :=
        ((hamp u huI).1).trans_eq ((K0h_growth_eq T' (k + 1) _ R hK1 u huI).1).symm
      calc ‖T'.pl.Rhat (k + 1) u s‖ * T'.pl.growth (k + 1) s ≤
            C1 * T'.pl.growth (k + 1) u := hH s hs u hu
        _ ≤ 1.05 * C1 * T'.pl.growth (k + 1) u := by nlinarith
  have hN1 : Real.exp 1 ≤ (T'.pl.P (k + 1)).N := hlam.2.2.2.1
  have f_S2_incr := theoremHR_state_next_aux_S2_incr K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k
      βnext Λnext aPrevNext hD c T' hrun Cring εring HR hSR hSP
  obtain ⟨f_S3_lower, f_S3_mono⟩ :=
    theoremHR_state_next_aux_S3_lower_mono K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext
        Λnext aPrevNext hD c T' hrun hW Cring εring HR hSR hSP
  have f_S4_grad := theoremHR_state_next_aux_S4_grad K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k
      βnext Λnext aPrevNext hD c T' hAf1 Cring εring HR hSR hSP
  have f_S5_amp := theoremHR_state_next_aux_S5_amp K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k
      βnext Λnext aPrevNext hD c T' hΘ1 hN1 Cring εring HR
  have f_S6_strain := theoremHR_state_next_aux_S6_strain K hK χ₀ hχ η Cn Cε Kc b T k βnext Λnext
      aPrevNext c T' hrun hstrain (fun m hm hmk ↦ (HR.strainH2_aux_strain m hm hmk).1)
      Cring εring HR hSR
  have f_stretch_mono := theoremHR_state_next_aux_stretch_mono K hK χ₀ hχ η Cn Cε Kc b T k βnext
      Λnext aPrevNext c T' Cring εring HR
  have f_lever_tilt := theoremHR_state_next_aux_lever_tilt K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc
      b T k βnext Λnext aPrevNext hD c T' hrun hclass Cring εring HR hSR hSP
  have f_S9_sup := theoremHR_state_next_aux_S9_sup K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k
      βnext Λnext aPrevNext hD c T' hrun Cring εring HR hSR
  have f_L0_shear := theoremHR_state_next_aux_L0_shear K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T
      k βnext Λnext aPrevNext hD c T' Cring εring HR hSR
  have f_Lnode : ∀ m, 1 ≤ m → m ≤ k + 1 → T'.Lnode Cn m (T'.pl.tIn m) (T'.pl.t (k + 1)) := by
    intro m hm1 hm
    rcases Nat.lt_or_ge m (k + 1) with hmk | hmk
    · exact hcar1.2.1 m hm1 (by omega)
    · have hm' : m = k + 1 := by omega
      subst hm'
      have hGE : T'.LnodeGrow En (k + 1) (T'.pl.tIn (k + 1)) (T'.pl.t (k + 1)) :=
        ((hrec _ ht1).2.2.2.2.2.1 (hrun.tD_gt.1.trans hrun.tD_gt.2)).2.1
      have hdistC := hcar1.2.2.1
      have htin2 : T'.pl.tIn (k + 1 + 1) = T'.pl.t (k + 1) := by
        change T'.pl.t (k + 1 + 1 - 1) = _; simp
      have htinK : T'.pl.tIn (k + 1) = T'.pl.t k := by
        change T'.pl.t (k + 1 - 1) = _; rw [Nat.add_sub_cancel]
      have hmem1 : T'.pl.t (k + 1) ∈ Icc (T'.pl.tIn (k + 1)) (T'.pl.t (k + 1)) :=
        ⟨by rw [htinK]; exact hlt.le, le_rfl⟩
      have hsv : T'.sepVec (k + 1) (T'.pl.t (k + 1)) = -T'.nodeRel (k + 1) (T'.pl.t (k + 1)) := by
        unfold TowerData.sepVec TowerData.nodeRel
        rw [show T'.node (k + 1 + 1) (T'.pl.t (k + 1)) = T'.xc (T'.pl.t (k + 1)) from hnodeNext]
        abel
      have hNpos : 0 < T'.pl.N (k + 1) := TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl _
      have hN1' : 1 ≤ (T'.pl.P (k + 1)).N :=
        le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hN1
      have hNk : T'.pl.N (k + 1) = (T'.pl.P (k + 1)).N := by
        unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
      have hGpos : 0 ≤ T'.gaugeL Cn (k + 1) := by
        unfold TowerData.gaugeL LayerParams.gauge
        exact Real.rpow_nonneg (Real.log_nonneg hN1') _
      have hGC : T'.gaugeL En (k + 1) ≤ T'.gaugeL Cn (k + 1) := by
        have := hhalf (k + 1) (by omega) le_rfl; linarith [hGpos]
      have hconv : ∀ {a x : ℝ}, 0 ≤ a → x ≤ a * T'.gaugeL En (k + 1) →
          x ≤ a * T'.gaugeL Cn (k + 1) :=
        fun ha hx ↦ hx.trans (mul_le_mul_of_nonneg_left hGC ha)
      have hσ0 : 0 ≤ T'.pl.sigmaFlat (k + 1) := Real.sqrt_nonneg _
      have hLand : T'.LandedR (k + 1) :=
        ⟨f_ramp_end (k + 1) (by omega) le_rfl, f_birth (k + 1) (by omega) le_rfl⟩
      refine ⟨fun hp u hu ↦ hconv (mul_nonneg hσ0 (Real.rpow_nonneg hNpos.le _))
          (hGE.vel hLand hp u hu),
        fun hp u hu ↦ hconv (mul_nonneg hσ0 (Real.rpow_nonneg hNpos.le _))
          (hGE.vel_normal hLand hp u hu),
        fun hp u hu ↦ hconv (mul_nonneg hσ0 (Real.rpow_nonneg hNpos.le _))
          (hGE.vel_normal_fine hLand hp u hu),
        fun u hu hle ↦ ?_, fun u hu hle ↦ ?_, hdistC⟩
      · rw [htin2] at hle
        have hu1 : u = T'.pl.t (k + 1) := le_antisymm hu.2 hle
        subst hu1
        have hph := hconv (Real.rpow_nonneg hNpos.le _) (hGE.phase le_rfl (T'.pl.t (k + 1)) hmem1)
        have heq : T'.Nprime (k + 1) (T'.pl.t (k + 1)) * |T'.sepPerp (k + 1) (T'.pl.t (k + 1))| =
            |inner ℝ (T'.pl.xi (k + 1) (T'.pl.t (k + 1)))
                (T'.nodeRel (k + 1) (T'.pl.t (k + 1)))| := by
          unfold TowerData.sepPerp TowerData.xiHat TowerData.Nprime
          rw [hsv, inner_neg_right, abs_neg, inner_smul_left, RCLike.conj_to_real, abs_mul, abs_inv,
              abs_norm, ← mul_assoc]
          by_cases h0 : ‖T'.pl.xi (k + 1) (T'.pl.t (k + 1))‖ = 0
          · have hx : T'.pl.xi (k + 1) (T'.pl.t (k + 1)) = 0 := norm_eq_zero.1 h0
            simp [hx]
          · rw [mul_inv_cancel₀ h0, one_mul]
        rw [heq]
        refine hph.trans ?_
        rw [hNk]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN1'
          (by have hb := (T'.pl.P (k + 1)).β_pos; unfold TowerData.betaL; linarith)) hGpos
      · rw [htin2] at hle
        have hu1 : u = T'.pl.t (k + 1) := le_antisymm hu.2 hle
        subst hu1
        rw [hsv, norm_neg]
        exact hdistC (T'.pl.t (k + 1)) hmem1
  obtain ⟨tv₁, -, -, -, -, -, -, hexpΛ, -⟩ := hbirth
  have hNk' : T'.pl.N k = T.pl.N k := (hsc.1 k le_rfl).2.2.2.1
  have hNk1 : T'.pl.N (k + 1) = (T'.pl.P (k + 1)).N := by
    unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
  have g4 : 2 * Real.log (T'.pl.N k) ≤ Real.log (T'.pl.N (k + 1)) := by
    rw [hNk', hNk1]; exact hlam.2.1
  obtain ⟨hNkpos, -, -, -, hNβA, -, -, -⟩ :=
    theoremHR_state_next_aux_parkedK T' Cn k hk (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) hSR hSP
  obtain ⟨g2, g3⟩ := theoremHR_state_next_aux_S7_gauge_next K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow
      Kc b T k βnext Λnext aPrevNext hD c T' hrun hB' hgain hthr hNkpos hNβA hSR
  obtain ⟨f_S7_rho, f_S7_gap, f_S7_sweep, f_S7_gauge⟩ :=
    theoremHR_state_next_aux_S7 K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
        aPrevNext hD c T' hrun hAf1 hramp_end hexpΛ hgain hW g2 g3 g4 Cring εring HR hSR
  have f_slowPark : ∀ m, 1 ≤ m → m ≤ k + 1 → (37 / 20 : ℝ) ≤ T'.pl.slow (m - 1) (T'.pl.t m) := by
    intro m hm1 hm
    rcases Nat.lt_or_ge m (k + 1) with h | h
    · exact hSR.S9_slowPark m hm1 (by omega)
    · have hm' : m = k + 1 := by omega
      subst hm'
      simpa using hslowPark
  refine ⟨⟨⟨by omega, hSR.t_zero, f_t_mono, f_man_mem, f_S1.1, f_S1.2.1, f_S1.2.2, f_S2_land,
      f_S3_land, f_S3_mono, f_Aflat_pos, f_Theta_ne, f_W3, f_stretch_mono, f_sched, f_ramp_end,
      f_lever_tilt, f_S9_sup, f_S7_rho,
      hSR.S7_rho1, f_S7_gap, hSR.S7_base, f_S7_sweep, f_S7_gauge, hrun.smooth, f_S9_vel, f_S9_rest,
        f_L0_shear, f_lengths, hSR.dur1, f_man_dur, f_beta_dyadic⟩,
      f_S2_incr, f_S3_lower, f_S4_grad, f_S5_amp, f_S6_strain, f_S9_half, f_dtot, hSR.xc_zero, hxc,
        hSR.node_base, f_node_ins, f_slowPark⟩,
    ⟨f_recipes, f_carried, f_L, f_Lnode, f_Ljets, f_Lnode0, f_H1own, f_birth, f_abandoned⟩⟩

/-- The amplitude `frakA k` is at most `(log N (k + 1) / (5 β)) ^ 3.1` once
`5.07 β √(rho k) ≤ log N (k + 1)`. -/
theorem frakA_le_logN_pow (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ)
    (Kc : ThrConsts) (b : RingBaseParams g)
    (T : TowerData g κc Pr) (k : ℕ) (βnext : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (T' : TowerData g κc Pr) (hSR : T'.StateRed Cn k) (hB' : T'.BaseOKRing Cn b)
    (hthr : NStar (T'.pl.P (k + 1)).β ≤ T'.pl.N (k + 1))
    (hL507 : 5.07 * (T'.pl.P (k + 1)).β * T'.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log (T'.pl.N (k + 1))) :
    T'.pl.frakA k ≤ (Real.log (T'.pl.N (k + 1)) / (5 * (T'.pl.P (k + 1)).β)) ^ (3.1 : ℝ) := by
  have hk : 1 ≤ k := hD.hk
  have hκ : 0 < κc := hD.kpos
  obtain ⟨_, hρ10, _, _, hf14, _⟩ := theoremHR_state_next_aux_ladder Cn b T' k hk hSR hB' hκ hD.klog
  set p := T'.pl.P (k + 1)
  set βn := p.β
  have hβpos : 0 < βn := p.β_pos
  have hβle : βn ≤ 1 / 80 := p.β_le
  have hρpos : 0 < T'.pl.rho k := by linarith
  have hρhnn : 0 ≤ T'.pl.rho k ^ (1 / 2 : ℝ) := Real.rpow_nonneg hρpos.le _
  set L := Real.log (T'.pl.N (k + 1))
  have hCr : 8 / βn + 4 ≤ Cr βn := hD.cg βn hβpos hβle
  have hCn0 : 0 < Cn βn := lt_of_lt_of_le (lt_of_lt_of_le (by positivity) hCr) (hD.cn βn)
  obtain ⟨-, habsE⟩ := nstarRing_spec (thr4RingOf g K hK Pr Cr χ₀ hχ) Cn Kc βn (T'.pl.N (k + 1))
      hβpos hβle hCn0
    ((hD.ndom βn hβpos hβle).2.trans hthr)
  obtain ⟨h6400, _, _, -, -, _⟩ := Tower.child_gauge_scalars_aux_abs14 βn L hβpos hβle habsE.abs14
  have hLpos : 0 < L := by linarith
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = L * (1 / βn) / 5.07 := ⟨_, rfl⟩
  have hW1 : T'.pl.rho k ^ (1 / 2 : ℝ) ≤ W := by
    rw [hW, le_div_iff₀ (by norm_num), show L * (1 / βn) = L / βn by ring, le_div_iff₀ hβpos]
    linarith
  have hWnn : 0 ≤ W := hρhnn.trans hW1
  have hρh2 : (T'.pl.rho k ^ (1 / 2 : ℝ)) ^ 2 = T'.pl.rho k := by cas
  have hρW : T'.pl.rho k ≤ W ^ 2 := by rw [← hρh2]; exact pow_le_pow_left₀ hρhnn hW1 2
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = L / (5 * βn) := ⟨_, rfl⟩
  have hWV : W ≤ V := by
    rw [hW, hV, show L * (1 / βn) / 5.07 = L / (5.07 * βn) by field_simp]
    exact div_le_div_of_nonneg_left hLpos.le (by positivity) (by linarith)
  have hW80 : 1 ≤ W := by
    rw [hW, le_div_iff₀ (by norm_num)]
    have h80 : (80 : ℝ) ≤ 1 / βn := by rw [le_div_iff₀ hβpos]; linarith
    have := mul_le_mul h6400 h80 (by norm_num) hLpos.le
    linarith
  have hV1 : 1 ≤ V := hW80.trans hWV
  have hρV : T'.pl.rho k ≤ V ^ 2 := hρW.trans (pow_le_pow_left₀ hWnn hWV 2)
  have hVnn : 0 ≤ V := by linarith
  rw [← hV]
  calc T'.pl.frakA k ≤ T'.pl.rho k ^ (1.4 : ℝ) := hf14
    _ ≤ (V ^ 2) ^ (1.4 : ℝ) := Real.rpow_le_rpow hρpos.le hρV (by norm_num)
    _ = V ^ (2.8 : ℝ) := by
        rw [show (V ^ 2 : ℝ) = V ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hVnn]; norm_num
    _ ≤ V ^ (3.1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)

/-- The escalation condition `SolutionConstruction.Escalation.Esc` holds at stage `k + 1` for the
amplitude schedule of the next state. -/
theorem theoremHR_esc_next (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ)
    (Kc : ThrConsts) (b : RingBaseParams g)
    (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr)
    (hrun : T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext)
    (hAf1 : 0 < T'.pl.Aflat (k + 1))
    (hramp1 : T'.pl.tIn (k + 1) + (T'.pl.N k)⁻¹ ≤ T'.pl.t (k + 1))
    (hexpΛ : Real.exp ((T'.pl.P (k + 1)).Λ) ≤ T'.pl.growth (k + 1) (T'.pl.t (k + 1)) ∧
      T'.pl.growth (k + 1) (T'.pl.t (k + 1)) * (T'.pl.P (k + 1)).thetaSeed ≤
        31 * (T'.pl.P (k + 1)).thetaPark)
    (hgain : 0 < T'.pl.growth (k + 1) (T'.pl.t (k + 1)) ∧
      0.634 * T.pl.rho k ^ (1 / 2 : ℝ) ≤ (T'.pl.P (k + 1)).Λ)
    (hW : T'.pl.clock k (T'.pl.t (k + 1)) ∈ Icc (2.12 : ℝ) 2.42 ∧
      T'.pl.delta k (T'.pl.t (k + 1)) ∈
        Icc (0.175 * T'.pl.psi0 (k + 1)) (0.311 * T'.pl.psi0 (k + 1)) ∧
      T'.pl.psi0 (k + 1) * ‖T'.pl.xiN (k + 1) (T'.pl.t (k + 1))‖ ∈ Icc (3.2 : ℝ) 5.7 ∧
      T'.pl.slow k (T'.pl.t (k + 1)) ≤ 3.8)
    (Cring : ℕ → ℝ) (εring : ℝ)
    (HR : RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T T' b Kc k c βnext Λnext aPrevNext
      (T'.pl.t (k + 1)) Cn Cε Cring εring)
    (hSR : T'.StateRed Cn k) :
    SolutionConstruction.Escalation.Esc NStar κc T'.pl.frakA T'.pl.rho (k + 1) βnext := by
  have hk : 1 ≤ k := hD.hk
  have hκ : 0 < κc := hD.kpos
  have hM := theoremHR_state_next_aux_S7_moveout K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k
      βnext Λnext aPrevNext
    hD c T' hrun hAf1 hramp1 hexpΛ.1 hgain hW Cring εring HR hSR
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hrun.agrees.pl
      hD.state.1.t_mono
  have hρk : T'.pl.rho k = T.pl.rho k := (hsc k le_rfl).2.2.2.2.2.2.1
  have hfAk : T'.pl.frakA k = T.pl.frakA k := (hsc k le_rfl).2.2.2.2.2.1
  obtain ⟨fA, ρ', hG, hfA, hρ', _⟩ :=
    TowerEstimates.TowerData.schedule_prefix T'.pl k hSR.toStateCore
  obtain ⟨h5, -, -, -, -, -⟩ := Tower.Schedule.steer_small_facts_aux fA ρ' hG
  set p := T'.pl.P (k + 1)
  have hE : SolutionConstruction.Escalation.Esc NStar κc T'.pl.frakA T'.pl.rho k
      ((fun i ↦ (T'.pl.P i).β) (k + 1)) := by
    have h := hD.esc
    change SolutionConstruction.Escalation.Esc NStar κc T'.pl.frakA T'.pl.rho k (T'.pl.P (k + 1)).β
    rw [hrun.beta]
    exact ⟨by rw [hfAk, hρk]; exact h.a, by rw [hρk]; exact h.b⟩
  have hA1 : 1 ≤ T'.pl.frakA k := by rw [← hfA k le_rfl]; linarith [h5 k]
  obtain ⟨hlog, hgap, _, -⟩ :=
    SolutionConstruction.Escalation.esc_gap NStar κc T'.pl.frakA T'.pl.rho (fun i ↦ T'.pl.N i)
      (fun i ↦ (T'.pl.P i).Λ)
    (fun i ↦ (T'.pl.P i).β) (fun i ↦ T'.pl.steerSched i) (fun i ↦
      T'.pl.psi0 i * ‖T'.pl.xiN i (T'.pl.t i)‖) k hk hA1 hM hE
  have hAlog : 67 * (k : ℝ) - 32.5 ≤ Real.log (T'.pl.frakA k) := by
    rw [← hfA k le_rfl]; exact Tower.StateNextInputs.red_S7_aux_logA fA ρ' hG k hk
  have hρpos : 0 < T'.pl.rho k := by
    have := hG.rho_floor k hk; rw [hρ' k hk le_rfl] at this; linarith
  have hρmono : T'.pl.rho k ≤ T'.pl.rho (k + 1) := by
    have hfk1 : 1 ≤ T'.pl.frakA (k - 1) := by rw [← hfA (k - 1) (by omega)]; linarith [h5 (k - 1)]
    have hmult : T'.pl.frakA k = T'.pl.frakA (k - 1) * T'.pl.rho k := by
      have := hG.mult k hk
      rw [hfA k le_rfl, hfA (k - 1) (by omega), hρ' k hk le_rfl] at this
      exact this
    have h1 : T'.pl.rho k ≤ T'.pl.frakA k := by rw [hmult]; nlinarith
    have hexp1 : (1 : ℝ) ≤ 2.5 + 3.17 * ((k : ℝ) - 1) := by
      have h1k : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    have h2 : T'.pl.frakA k ≤ T'.pl.frakA k ^ (2.5 + 3.17 * ((k : ℝ) - 1)) := by
      calc T'.pl.frakA k = T'.pl.frakA k ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hA1 hexp1
    have h3 : (1 : ℝ) ≤ Real.exp 67 := Real.one_le_exp (by norm_num)
    nlinarith
  have hEsc := SolutionConstruction.Escalation.esc_available NStar κc T'.pl.frakA T'.pl.rho
      (fun i ↦ T'.pl.N i)
      (fun i ↦ (T'.pl.P i).Λ)
    (fun i ↦ (T'.pl.P i).β) (fun i ↦ T'.pl.steerSched i) (fun i ↦
      T'.pl.psi0 i * ‖T'.pl.xiN i (T'.pl.t i)‖) k hk hD.klog hAlog
    ⟨by show (2 : ℝ) ^ (-((k : ℝ) - 1)) / 80 ≤
         (T'.pl.P (k + 1)).β; rw [hrun.beta]; exact hD.betafloor, p.β_le⟩ hM hE hlog hρmono
  rw [← hrun.beta]; exact hEsc

end Main
end Tower
end EulerBlowup.Ring
