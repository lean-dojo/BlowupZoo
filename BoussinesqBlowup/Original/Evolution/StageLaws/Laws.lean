/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Kit.Bootstrap

public import BoussinesqBlowup.Original.Evolution.StageLaws.Laws.Regularity

/-!
# The crossing dichotomy and the facts of a local step

Proves the crossing dichotomy `cross_dichotomy`: up to any time after the manoeuvre start, either
the over-tilt stays below `1` on the whole slow interval or a crossing has happened. It then
collects the constants `StepConsts` and the facts `StepFactsCore` and `StepFacts` that a local
step needs. The steering laws and their regularity are in
`BoussinesqBlowup.Evolution.StageLaws.Laws.Regularity`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace Evolution
namespace Tower
open Layer ReducedSystem
variable (F : Frame)

/-- The over-tilt along the slow clock is continuous on `[0, slow t]` under the hypotheses of
`cross_dichotomy`. -/
theorem cross_dichotomy_aux_cont {κ : ℝ} {Pr : Profiles} (T T' : Tower.TowerData κ Pr) (k : ℕ)
    (hk : 1 ≤ k) (βnext : ℝ)
    (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (hrun : Tower.IsPartialRun T T' k c βnext t₁)
    (hmono : T.t (k - 1) ≤ T.t k)
    (hψ : 0 < T'.psi0 (k + 1)) (hψ' : T'.psi0 (k + 1) < Real.pi / 2) (hϖ : 0 < T'.varpiS k)
    (t : ℝ) (ht : t ∈ Icc (T'.manStart (k + 1)) t₁)
    (hlev : ∀ t' ∈ Icc (T.t k) t, inner ℝ (perp (T'.xiN (k + 1) t')) (T'.xiN k t') ≠ 0) :
    ContinuousOn (fun s' ↦ overTilt (T'.psi0 (k + 1)) (flatControl s')
      (T'.childC k (T'.ofSlow k s')))
      (Icc 0 (T'.slow k t)) := by
  have hman : T.t k < T'.manStart (k + 1) := hrun.2.2.2.2.1
  have hC : ContinuousOn (T'.childC k) (Icc (T.t k) t) :=
    childC_continuousOn T T' k hk βnext c t₁ hrun hmono t ⟨hman.le.trans ht.1, ht.2⟩ hlev
  have hof : Continuous (T'.ofSlow k) := by
    unfold Tower.TowerData.ofSlow; exact continuous_const.add (continuous_id.div_const _)
  have hmaps : MapsTo (T'.ofSlow k) (Icc 0 (T'.slow k t)) (Icc (T.t k) t) := by
    intro s hs
    unfold Tower.TowerData.ofSlow
    have hslow : T'.slow k t / T'.varpiS k = t - T'.manStart (k + 1) := by
      have hne : T'.varpiS k ≠ 0 := hϖ.ne'
      rw [div_eq_iff hne]; unfold Tower.TowerData.slow Tower.TowerData.varpiS; ring
    constructor
    · have : 0 ≤ s / T'.varpiS k := div_nonneg hs.1 hϖ.le
      linarith
    · have : s / T'.varpiS k ≤ T'.slow k t / T'.varpiS k := div_le_div_of_nonneg_right hs.2 hϖ.le
      linarith
  have h1 : ContinuousOn (fun s' ↦ T'.childC k (T'.ofSlow k s')) (Icc 0 (T'.slow k t)) :=
    hC.comp hof.continuousOn hmaps
  have h2 : Continuous (fun s' ↦ Real.tan (T'.psi0 (k + 1) * flatControl s')) := by
    have hc : Continuous (fun s' ↦ T'.psi0 (k + 1) * flatControl s') :=
      continuous_const.mul (by unfold flatControl; exact flatStep_contDiff.continuous)
    refine (Real.continuousOn_tan.comp_continuous hc fun s' ↦ ?_)
    have hp := ReducedSystem.flatRealizedControl_smooth_step_aux s'
    change Real.cos (T'.psi0 (k + 1) * flatControl s') ≠ 0
    refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'
    · have : 0 ≤ T'.psi0 (k + 1) * flatStep s' := mul_nonneg hψ.le hp.1
      unfold flatControl; linarith [Real.pi_pos]
    · have : T'.psi0 (k + 1) * flatStep s' ≤ T'.psi0 (k + 1) := mul_le_of_le_one_right hψ.le hp.2
      unfold flatControl; linarith
  unfold overTilt
  exact (h1.mul h2.continuousOn).div_const _

/-- The crossing dichotomy. Up to any time `t` after the manoeuvre start, either the over-tilt stays
below `1` on the whole slow interval, or a crossing `sv` has happened by time `t`. -/
theorem cross_dichotomy {κ : ℝ} {Pr : Profiles} (T T' : Tower.TowerData κ Pr) (k : ℕ)
    (hk : 1 ≤ k) (βnext : ℝ)
    (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (hrun : Tower.IsPartialRun T T' k c βnext t₁)
    (hmono : T.t (k - 1) ≤ T.t k)
    (hψ : 0 < T'.psi0 (k + 1)) (hψ' : T'.psi0 (k + 1) < Real.pi / 2) (hϖ : 0 < T'.varpiS k)
    (t : ℝ) (ht : t ∈ Icc (T'.manStart (k + 1)) t₁)
    (hlev : ∀ t' ∈ Icc (T.t k) t, inner ℝ (perp (T'.xiN (k + 1) t')) (T'.xiN k t') ≠ 0) :
    (∀ s' ∈ Icc 0 (T'.slow k t),
      overTilt (T'.psi0 (k + 1)) (flatControl s') (T'.childC k (T'.ofSlow k s')) < 1) ∨
    (∃ sv : ℝ, Crossed T' k sv ∧ T'.ofSlow k sv ≤ t) := by
  set g : ℝ → ℝ := fun s' ↦
      overTilt (T'.psi0 (k + 1)) (flatControl s') (T'.childC k (T'.ofSlow k s')) with hg
  have hcont := cross_dichotomy_aux_cont T T' k hk βnext c t₁ hrun hmono hψ hψ' hϖ t ht hlev
  by_cases hall : ∀ s' ∈ Icc 0 (T'.slow k t), g s' < 1
  · exact Or.inl hall
  right
  push Not at hall
  obtain ⟨s₁, hs₁, hge⟩ := hall
  have hS0 : 0 ≤ T'.slow k t := by grind
  have hg0 : g 0 = 0 := by
    simp only [hg, overTilt, flatControl, flatStep_of_nonpos 0 le_rfl, mul_zero,
        Real.tan_zero, zero_div]
  have h0mem : (0 : ℝ) ∈ Icc 0 (T'.slow k t) := ⟨le_rfl, hS0⟩
  have hcw := hcont 0 h0mem
  rw [Metric.continuousWithinAt_iff] at hcw
  obtain ⟨δ, hδ, hδ'⟩ := hcw (1 / 2) (by norm_num)
  have hsmall : ∀ s' ∈ Icc 0 (T'.slow k t), s' < δ → g s' < 1 := by
    intro s' hs' hlt
    have h := hδ' hs' (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hs'.1]; exact hlt)
    change dist (g s') (g 0) < 1 / 2 at h
    rw [Real.dist_eq, hg0, sub_zero] at h
    linarith [le_abs_self (g s')]
  have hs₁δ : δ ≤ s₁ := by grind
  obtain ⟨sv, hsv, hroot, hbefore⟩ :=
    Kit.first_root_of_sign_change (fun s' ↦ 1 - g s') (δ / 2) (T'.slow k t)
    (by positivity) ((continuousOn_const.sub hcont).mono (Icc_subset_Icc_left (by positivity)))
    (fun D hD hDle ↦ by
      have hD' : D ∈ Icc 0 (T'.slow k t) := ⟨hD.le, by linarith [hs₁.2]⟩
      linarith [hsmall D hD' (by linarith)])
    ⟨s₁, ⟨by linarith, hs₁.2⟩, by linarith⟩
  refine ⟨sv, ⟨by linarith [hsv.1], fun s' hs' ↦ ?_, by linarith⟩, ?_⟩
  · rcases eq_or_lt_of_le hs'.1 with h | h
    · rw [← h]; change g 0 < 1; rw [hg0]; norm_num
    · have := hbefore s' h hs'.2; change g s' < 1; linarith
  · unfold Tower.TowerData.ofSlow
    have hslow : T'.slow k t / T'.varpiS k = t - T'.manStart (k + 1) := by
      have hne : T'.varpiS k ≠ 0 := hϖ.ne'
      rw [div_eq_iff hne]; unfold Tower.TowerData.slow Tower.TowerData.varpiS; ring
    have : sv / T'.varpiS k ≤ T'.slow k t / T'.varpiS k := div_le_div_of_nonneg_right hsv.2 hϖ.le
    linarith

/-- The constants of a local step at stage `k`: the region radii `R`, `γ`, `c`, `r₀`, a margin `r`
and a phase box. -/
structure StepConsts (k : ℕ) where
  /-- The bound `R` of the region. -/
  R : ℝ
  /-- The flow bound `γ` of the region. -/
  γ : ℝ
  /-- The nondegeneracy constant `c` of the region. -/
  c : ℝ
  /-- The ball radii `r₀` of the region. -/
  r₀ : Fin (k + 1) → ℝ
  /-- The margin of the history inside the region. -/
  r : ℝ
  /-- The phase box. -/
  box : PhaseBox

/-- The facts about a partial run up to `t₀` that a local step uses. The history stays a margin `r`
inside the region with `HistOK`, the frame is `FrameOK`, the phase data are in the box once the
manoeuvre has started, the level and growth stay positive near the history, and the phases are odd.
The crossing, if any, comes at slow time at least `1`, the coefficient is read inside the box after
it, and its slope is in the box. -/
structure StepFactsCore {κ : ℝ} {Pr : Profiles} (T T' : Tower.TowerData κ Pr) (k : ℕ) (βnext : ℝ)
    (c : Tower.ControlMember Tower.flatScheme) (t₀ : ℝ) (Γ : StepConsts k) : Prop where
  /-- The phase box is admissible. -/
  boxOK : Γ.box.Valid
  /-- The margin is positive. -/
  r_pos : 0 < Γ.r
  /-- The frame of the stage satisfies `FrameOK`. -/
  frameOK : FrameOK (frameOf T k βnext Γ.box.Tera) κ Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀
  /-- The stage starts at a nonnegative time. -/
  tk_nonneg : 0 ≤ T.t k
  /-- There is room `r` before the horizon. -/
  room : t₀ + Γ.r ≤ Γ.box.Tera
  /-- The history is continuous on `[0, t₀]`. -/
  cont : ContinuousOn (historyOf T T' k βnext Γ.box.Tera) (Icc 0 t₀)
  /-- The ball of radius `r` around the history stays in the region. -/
  mem : ∀ s ∈ Icc 0 t₀,
    closedBall (historyOf T T' k βnext Γ.box.Tera s) Γ.r ⊆
      Region (frameOf T k βnext Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀
  /-- The history satisfies `HistOK`. -/
  histOK : HistOK (frameOf T k βnext Γ.box.Tera) κ Pr (historyOf T T' k βnext Γ.box.Tera) t₀ Γ.R
  /-- After the manoeuvre starts, the tilt size is in the box. -/
  psi0 : T'.manStart (k + 1) ≤ t₀ → Γ.box.psiLo ≤ T'.psi0 (k + 1) ∧ T'.psi0 (k + 1) ≤ Γ.box.psiHi
  /-- After the manoeuvre starts, the slow rate is in the box. -/
  varpi : T'.manStart (k + 1) ≤ t₀ → Γ.box.varpiLo ≤ T'.varpiS k ∧ T'.varpiS k ≤ Γ.box.varpiHi
  /-- After the manoeuvre starts, its start time is nonnegative. -/
  manStart : T'.manStart (k + 1) ≤ t₀ → 0 ≤ T'.manStart (k + 1)
  /-- The hump length is in the box. -/
  D : Γ.box.Dlo ≤ c.D ∧ c.D ≤ Γ.box.Dhi
  /-- Near the history the level stays above its floor. -/
  level : ∀ s ∈ Icc (T.t k) t₀, ∀ z ∈ closedBall (historyOf T T' k βnext Γ.box.Tera s) Γ.r,
    Γ.box.levFloor < level (frameOf T k βnext Γ.box.Tera) z
  /-- Near the history the growth of the parent is positive. -/
  growth : ∀ s ∈ Icc (T.t k) t₀, ∀ z ∈ closedBall (historyOf T T' k βnext Γ.box.Tera s) Γ.r,
    0 < growthOf (frameOf T k βnext Γ.box.Tera) z
  /-- Every recorded phase is odd. -/
  histOdd : ∀ s ∈ Icc 0 t₀, ∀ i : Fin (k + 1),
    Analysis.IsOdd (Analysis.Poly.eval ((historyOf T T' k βnext Γ.box.Tera s).2.2 i).1)
  /-- The steering constant of the child is positive. -/
  steer_pos : 0 < (T'.P (k + 1)).steer
  /-- The stage start times are ordered. -/
  tmono : T.t (k - 1) ≤ T.t k
  /-- A crossing before `t₀` comes at slow time at least `1`. -/
  svCoast : ∀ sv : ℝ, Crossed T' k sv → T'.ofSlow k sv ≤ t₀ → 1 ≤ sv
  /-- Near the history the tilt size at the switch lies in the box. -/
  psiAtSwitch : ∀ s ∈ Icc (T.t k) t₀, ∀ z ∈ closedBall (historyOf T T' k βnext Γ.box.Tera s) Γ.r,
    Γ.box.psiLo ≤ (T'.P (k + 1)).steer * (κ * AgradOf (frameOf T k βnext Γ.box.Tera) z) ^
      (-(1 / 3 : ℝ)) ∧
    (T'.P (k + 1)).steer * (κ * AgradOf (frameOf T k βnext Γ.box.Tera) z) ^
      (-(1 / 3 : ℝ)) ≤ Γ.box.psiHi
  /-- After a crossing, the coefficient read near the history stays strictly inside `(Cfloor, Chi)`.
  -/
  reads : ∀ sv : ℝ, Crossed T' k sv → T'.ofSlow k sv ≤ t₀ → ∀ s ∈ Icc (T'.ofSlow k sv) t₀,
    ∀ z ∈ closedBall (historyOf T T' k βnext Γ.box.Tera s) Γ.r,
      Γ.box.Cfloor < Cof (frameOf T k βnext Γ.box.Tera) (T'.psi0 (k + 1)) z ∧
      Cof (frameOf T k βnext Γ.box.Tera) (T'.psi0 (k + 1)) z < Γ.box.Chi
  /-- The slope of the over-tilt at a crossing is in the box. -/
  slope : ∀ sv σv : ℝ, Crossed T' k sv → T'.ofSlow k sv ≤ t₀ →
    HasDerivWithinAt (fun s ↦
      overTilt (T'.psi0 (k + 1)) (flatControl s) (T'.childC k (T'.ofSlow k s))) σv (Iic sv) sv →
    Γ.box.sigLo ≤ σv ∧ σv ≤ Γ.box.sigHi

/-- `StepFactsCore` together with three facts about the stage itself: the ramp of the previous layer
has ended by `T.t k`, the first manoeuvre has started, and `k ≥ 1`. -/
structure StepFacts {κ : ℝ} {Pr : Profiles} (T T' : Tower.TowerData κ Pr) (k : ℕ) (βnext : ℝ)
    (c : Tower.ControlMember Tower.flatScheme) (t₀ : ℝ) (Γ : StepConsts k) : Prop
    extends StepFactsCore T T' k βnext c t₀ Γ where
  /-- The ramp of the previous layer has ended by `T.t k`. -/
  rampEnded : 1 ≤ T.N (k - 1) * (T.t k - T.t (k - 1))
  /-- The first manoeuvre starts by `T.t k`. -/
  manStart1 : T.manStart 1 ≤ T.t k
  /-- The stage index is at least `1`. -/
  hk : 1 ≤ k

end Tower
end Evolution
end BoussinesqBlowup
