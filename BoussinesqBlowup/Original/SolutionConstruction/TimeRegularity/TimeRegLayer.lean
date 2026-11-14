/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Analysis.DiffToolkit
import BoussinesqBlowup.Original.Evolution.StageLaws.LocalStepCore.Repack
import BoussinesqBlowup.Original.ReducedSystem.Dressed.PreCrossingDressed
import BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.FanOrderZero
import BoussinesqBlowup.Original.TowerEstimates.TheoremR.Rates.ScheduleSizes
import Mathlib.Analysis.Calculus.Deriv.Prod

public import BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.TimeRegLayer.PlainRows

/-!
# Time regularity of the layers

Induction on `j` gives `TimeReg` at every order (`timeReg_all`). The start `timeReg_zero` bounds
the base fields uniformly in `C^k` before `Tstar` (`timeReg_zero_base`) and gives the reduced
structure at order `1` (`timeReg_zero_reduced`). The step `timeReg_succ` bounds the stirrer's
derivatives up to `j + 2` (`timeReg_succ_control`) and then the base rows and the reduced structure
one order up (`timeReg_succ_base`, `timeReg_succ_reduced`). The definition of `TimeReg` and the
layer rows `timeReg_layer` are in
`BoussinesqBlowup.SolutionConstruction.TimeRegularity.TimeRegLayer.LayerRows`, and the plain bounds
of the layer fields and the stirrer in
`BoussinesqBlowup.SolutionConstruction.TimeRegularity.TimeRegLayer.PlainRows`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace SolutionConstruction
open Layer Tower
variable {κ : ℝ} {Pr : Profiles}
open Reg PDE

/-- A linear combination of the coordinates with continuous coefficients is a smooth family. -/
private theorem timeReg_zero_base_aux_lin {p q : (ℝ × ℝ) × ℝ → ℝ} (hp : Continuous p)
    (hq : Continuous q) :
    Evolution.SmoothFam univ univ (fun (a : (ℝ × ℝ) × ℝ) (x : R2) ↦ p a * x 0 + q a * x 1) :=
  Evolution.smoothFam_add isOpen_univ
    (Evolution.smoothFam_mul isOpen_univ (Evolution.smoothFam_const univ hp.continuousOn)
      (Evolution.smoothFam_coord _ _ 0))
    (Evolution.smoothFam_mul isOpen_univ (Evolution.smoothFam_const univ hq.continuousOn)
      (Evolution.smoothFam_coord _ _ 1))

/-- The cutoff composed with a rotation is a smooth family in the rotation. -/
private theorem timeReg_zero_base_aux_chi (χ : R2 → ℝ) (hχ : ContDiff ℝ ∞ χ) :
    Evolution.SmoothFam univ univ (fun (a : (ℝ × ℝ) × ℝ) (x : R2) ↦
      χ ((a.1.1 * x 0 + a.1.2 * x 1) • e 0 + (-a.1.2 * x 0 + a.1.1 * x 1) • e 1)) := by
  have h1 : Evolution.SmoothFam univ univ (fun (a : (ℝ × ℝ) × ℝ) (x : R2) ↦
      a.1.1 * x 0 + a.1.2 * x 1) :=
    timeReg_zero_base_aux_lin (by fun_prop) (by fun_prop)
  have h2 : Evolution.SmoothFam univ univ (fun (a : (ℝ × ℝ) × ℝ) (x : R2) ↦
      -a.1.2 * x 0 + a.1.1 * x 1) :=
    timeReg_zero_base_aux_lin (by fun_prop) (by fun_prop)
  have hu : ∀ i : Fin 2, Evolution.SmoothFam univ univ
      ((![fun (a : (ℝ × ℝ) × ℝ) (x : R2) ↦ a.1.1 * x 0 + a.1.2 * x 1,
         fun (a : (ℝ × ℝ) × ℝ) (x : R2) ↦ -a.1.2 * x 0 + a.1.1 * x 1] :
          Fin 2 → ((ℝ × ℝ) × ℝ) → R2 → ℝ) i) :=
    Fin.forall_fin_two.2 ⟨by simpa using h1, by simpa using h2⟩
  have hF : ContDiffOn ℝ ∞ (fun y : Fin 2 → ℝ ↦ χ ((y 0) • e 0 + (y 1) • e 1)) univ :=
    (hχ.comp (((contDiff_apply ℝ (fun _ ↦ ℝ) (0 : Fin 2)).smul contDiff_const).add
      ((contDiff_apply ℝ (fun _ ↦ ℝ) (1 : Fin 2)).smul contDiff_const))).contDiffOn
  have key := Evolution.smoothFam_localOp (fun y : Fin 2 → ℝ ↦
      χ ((y 0) • e 0 + (y 1) • e 1)) isOpen_univ hF
    isOpen_univ _ hu (fun _ _ _ _ ↦ mem_univ _)
  simpa using key

/-- The base stream function is a smooth family in the rotation and amplitude. -/
private theorem timeReg_zero_base_aux_psi (χ : R2 → ℝ) (hχ : ContDiff ℝ ∞ χ) (N₀ : ℝ) :
    Evolution.SmoothFam univ univ (fun (a : (ℝ × ℝ) × ℝ) (x : R2) ↦
      -(a.2 / N₀ ^ 2) * Real.cos (N₀ * (-a.1.2 * x 0 + a.1.1 * x 1)) *
        χ ((a.1.1 * x 0 + a.1.2 * x 1) • e 0 + (-a.1.2 * x 0 + a.1.1 * x 1) • e 1)) := by
  have hph : Evolution.SmoothFam univ univ (fun (a : (ℝ × ℝ) × ℝ) (x : R2) ↦
      N₀ * (-a.1.2 * x 0 + a.1.1 * x 1)) :=
    Evolution.smoothFam_mul isOpen_univ (Evolution.smoothFam_const univ continuousOn_const)
      (timeReg_zero_base_aux_lin (by fun_prop) (by fun_prop))
  have hcos := Evolution.smoothFam_comp_smooth isOpen_univ hph Real.contDiff_cos
  have hc : Evolution.SmoothFam univ univ (fun (a : (ℝ × ℝ) × ℝ) (_ : R2) ↦ -(a.2 / N₀ ^ 2)) :=
    Evolution.smoothFam_const univ
      (by fun_prop : Continuous fun a : (ℝ × ℝ) × ℝ ↦ -(a.2 / N₀ ^ 2)).continuousOn
  exact Evolution.smoothFam_mul isOpen_univ (Evolution.smoothFam_mul isOpen_univ hc hcos)
      (timeReg_zero_base_aux_chi χ hχ)

/-- The base temperature is a smooth family in the rotation. -/
private theorem timeReg_zero_base_aux_theta (χ : R2 → ℝ) (hχ : ContDiff ℝ ∞ χ) (N₀ Θ₀ : ℝ) :
    Evolution.SmoothFam univ univ (fun (a : (ℝ × ℝ) × ℝ) (x : R2) ↦
      Θ₀ * Real.sin (N₀ * (-a.1.2 * x 0 + a.1.1 * x 1)) *
        χ ((a.1.1 * x 0 + a.1.2 * x 1) • e 0 + (-a.1.2 * x 0 + a.1.1 * x 1) • e 1)) := by
  have hph : Evolution.SmoothFam univ univ (fun (a : (ℝ × ℝ) × ℝ) (x : R2) ↦
      N₀ * (-a.1.2 * x 0 + a.1.1 * x 1)) :=
    Evolution.smoothFam_mul isOpen_univ (Evolution.smoothFam_const univ continuousOn_const)
      (timeReg_zero_base_aux_lin (by fun_prop) (by fun_prop))
  have hsin := Evolution.smoothFam_comp_smooth isOpen_univ hph Real.contDiff_sin
  exact Evolution.smoothFam_mul isOpen_univ
    (Evolution.smoothFam_mul isOpen_univ (Evolution.smoothFam_const univ continuousOn_const) hsin)
    (timeReg_zero_base_aux_chi χ hχ)

/-- Partials of a smooth family form a smooth family. -/
private theorem timeReg_zero_base_aux_pd {f : (ℝ × ℝ) × ℝ → R2 → ℝ}
    (h : Evolution.SmoothFam univ univ f) (i : Fin 2) :
    Evolution.SmoothFam univ univ (fun a x ↦ pd i (f a) x) :=
  BoussinesqBlowup.Evolution.smoothFam_localOp_aux_pd isOpen_univ h i

/-- The perpendicular gradient of a smooth family is a smooth family. -/
private theorem timeReg_zero_base_aux_u {G : (ℝ × ℝ) × ℝ → R2 → ℝ}
    (h : Evolution.SmoothFam univ univ G) (i : Fin 2) :
    Evolution.SmoothFam univ univ (fun a x ↦ (perpGrad (G a) x) i) := by
  have e1 : (fun (a : (ℝ × ℝ) × ℝ) (x : R2) ↦ (perpGrad (G a) x) i) =
      fun a x ↦ ((e 0 : R2) i) * ((-1) * pd 1 (G a) x) + ((e 1 : R2) i) * pd 0 (G a) x := by
    funext a x
    simp only [perpGrad, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [e1]
  exact Evolution.smoothFam_add isOpen_univ
    (Evolution.smoothFam_mul isOpen_univ (Evolution.smoothFam_const univ continuousOn_const)
      (Evolution.smoothFam_mul isOpen_univ (Evolution.smoothFam_const univ continuousOn_const)
        (timeReg_zero_base_aux_pd h 1)))
    (Evolution.smoothFam_mul isOpen_univ (Evolution.smoothFam_const univ continuousOn_const)
      (timeReg_zero_base_aux_pd h 0))

/-- The curl of the perpendicular gradient of a smooth family is a smooth family. -/
private theorem timeReg_zero_base_aux_om {G : (ℝ × ℝ) × ℝ → R2 → ℝ}
    (h : Evolution.SmoothFam univ univ G) :
    Evolution.SmoothFam univ univ (fun a x ↦ curl2 (fun y ↦ perpGrad (G a) y) x) := by
  have e1 : (fun (a : (ℝ × ℝ) × ℝ) (x : R2) ↦ curl2 (fun y ↦ perpGrad (G a) y) x) =
      fun a x ↦ pd 0 (fun y ↦ pd 0 (G a) y) x - pd 1 (fun y ↦ (-1) * pd 1 (G a) y) x := by
    funext a x; simp [curl2, perpGrad, e]
  rw [e1]
  exact Evolution.smoothFam_sub isOpen_univ
      (timeReg_zero_base_aux_pd (timeReg_zero_base_aux_pd h 0) 0)
    (timeReg_zero_base_aux_pd (f := fun a y ↦ (-1) * pd 1 (G a) y)
      (Evolution.smoothFam_mul isOpen_univ (Evolution.smoothFam_const univ continuousOn_const)
        (timeReg_zero_base_aux_pd h 1)) 1)

/-- A smooth family vanishing outside a fixed ball has uniform `C^k` bounds over a compact parameter
set. -/
private theorem timeReg_zero_base_aux_bound {f : (ℝ × ℝ) × ℝ → R2 → ℝ}
    (hf : Evolution.SmoothFam univ univ f)
    {Ps : Set ((ℝ × ℝ) × ℝ)} (hP : IsCompact Ps) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hvan : ∀ a ∈ Ps, ∀ x : R2, ρ < ‖x‖ → f a x = 0) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Ps, Analysis.cnorm k (f a) ≤ ENNReal.ofReal C := by
  have hcl : IsCompact (closure (Metric.ball (0 : R2) (ρ + 1))) := by
    rw [closure_ball (0 : R2) (by linarith : ρ + 1 ≠ 0)]
    exact isCompact_closedBall _ _
  obtain ⟨b, hb0, hb⟩ := (hf.mono (subset_univ Ps) subset_rfl).exists_cnormOn_le hP hcl
      (subset_univ _) k
  refine ⟨b, hb0, fun a ha ↦ ?_⟩
  rw [Evolution.cnorm_eq_cnormOn_ball_of_vanish (by linarith : ρ < ρ + 1) (hvan a ha) k]
  exact hb a ha

/-- The circle times an interval is compact. -/
private theorem timeReg_zero_base_aux_compact (B : ℝ) :
    IsCompact ({a : ℝ × ℝ | a.1 ^ 2 + a.2 ^ 2 = 1} ×ˢ Icc (-B) B) := by
  refine IsCompact.prod ?_ isCompact_Icc
  have hsub : {a : ℝ × ℝ | a.1 ^ 2 + a.2 ^ 2 = 1} ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    intro a ha
    have ha' : a.1 ^ 2 + a.2 ^ 2 = 1 := ha
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · nlinarith [sq_nonneg (a.1 + 1), sq_nonneg a.2]
    · nlinarith [sq_nonneg (a.1 - 1), sq_nonneg a.2]
    · nlinarith [sq_nonneg (a.2 + 1), sq_nonneg a.1]
    · nlinarith [sq_nonneg (a.2 - 1), sq_nonneg a.1]
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      (isClosed_eq (by fun_prop) continuous_const) hsub

/-- The base vorticity is at most `3.3 sqrt (κ A0)` before `Tstar`. -/
private theorem timeReg_zero_base_aux_Om0 (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T) :
    ∀ t ∈ Ico 0 T.Tstar, |T.Om0 t| ≤ 3.3 * Real.sqrt (κ * T.base.A0) := by
  intro t ht
  obtain ⟨hbdd, -, -, -⟩ := Tstar_le NStar Cg T hT
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, t < T.t k₀ := by
    have := ht.2; unfold TowerData.Tstar at this; exact (lt_ciSup_iff hbdd).1 this
  rcases Nat.eq_zero_or_pos k₀ with h0 | hpos
  · subst h0
    rw [(hT.state 1 le_rfl).1.t_zero] at hk₀
    exact absurd hk₀ (not_lt.2 ht.1)
  · exact (hT.state k₀ hpos).1.abs_Om0_le t ⟨ht.1, hk₀.le⟩

/-- The base fields have uniform `C^k` bounds before `Tstar`. -/
private theorem timeReg_zero_base (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T) :
    ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.Tstar,
      Analysis.cnorm k (T.θL 0 t) ≤ ENNReal.ofReal C ∧ Analysis.cnorm k (T.omL 0 t) ≤
        ENNReal.ofReal C ∧
      ∀ i : Fin 2, Analysis.cnorm k (fun y ↦ T.uL 0 t y i) ≤ ENNReal.ofReal C := by
  intro k
  obtain ⟨r, hr⟩ := Pr.hχ.compact.isCompact.isBounded.subset_closedBall (0 : R2)
  set ρ : ℝ := max r 0
  have hρ0 : 0 ≤ ρ := le_max_right _ _
  have hχρ : tsupport Pr.χ0 ⊆ Metric.closedBall (0 : R2) ρ :=
    hr.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  set B : ℝ := 3.3 * Real.sqrt (κ * T.base.A0)
  set Ps : Set ((ℝ × ℝ) × ℝ) := {a : ℝ × ℝ | a.1 ^ 2 + a.2 ^ 2 = 1} ×ˢ Icc (-B) B
  have hPs : IsCompact Ps := timeReg_zero_base_aux_compact B
  have hcirc : ∀ a ∈ Ps, a.1.1 ^ 2 + a.1.2 ^ 2 = 1 := fun a ha ↦ ha.1
  set Gθ : (ℝ × ℝ) × ℝ → R2 → ℝ := fun a x ↦
    T.base.Theta0 * Real.sin (T.base.N0 * (-a.1.2 * x 0 + a.1.1 * x 1)) *
      Pr.χ0 ((a.1.1 * x 0 + a.1.2 * x 1) • e 0 + (-a.1.2 * x 0 + a.1.1 * x 1) • e 1)
  set GΨ : (ℝ × ℝ) × ℝ → R2 → ℝ := fun a x ↦
    -(a.2 / T.base.N0 ^ 2) * Real.cos (T.base.N0 * (-a.1.2 * x 0 + a.1.1 * x 1)) *
      Pr.χ0 ((a.1.1 * x 0 + a.1.2 * x 1) • e 0 + (-a.1.2 * x 0 + a.1.1 * x 1) • e 1)
  have hGθ : Evolution.SmoothFam univ univ Gθ :=
    timeReg_zero_base_aux_theta Pr.χ0 Pr.hχ.smooth T.base.N0 T.base.Theta0
  have hGΨ : Evolution.SmoothFam univ univ GΨ :=
    timeReg_zero_base_aux_psi Pr.χ0 Pr.hχ.smooth T.base.N0
  have hvanθ : ∀ a ∈ Ps, ∀ x : R2, ρ < ‖x‖ → Gθ a x = 0 := by
    intro a ha x hx
    change T.base.Theta0 * Real.sin (T.base.N0 * (-a.1.2 * x 0 + a.1.1 * x 1)) *
      Pr.χ0 ((a.1.1 * x 0 + a.1.2 * x 1) • e 0 + (-a.1.2 * x 0 + a.1.1 * x 1) • e 1) = 0
    rw [base_time_rows_aux_chi_van Pr.χ0 hχρ a.1.1 a.1.2 (hcirc a ha) x hx, mul_zero]
  have hvanΨ : ∀ a ∈ Ps, ∀ x : R2, ρ < ‖x‖ → GΨ a x = 0 := by
    intro a ha x hx
    change -(a.2 / T.base.N0 ^ 2) * Real.cos (T.base.N0 * (-a.1.2 * x 0 + a.1.1 * x 1)) *
      Pr.χ0 ((a.1.1 * x 0 + a.1.2 * x 1) • e 0 + (-a.1.2 * x 0 + a.1.1 * x 1) • e 1) = 0
    rw [base_time_rows_aux_chi_van Pr.χ0 hχρ a.1.1 a.1.2 (hcirc a ha) x hx, mul_zero]
  have hvanu : ∀ (i : Fin 2), ∀ a ∈ Ps, ∀ x : R2, ρ < ‖x‖ → (perpGrad (GΨ a) x) i = 0 := by
    intro i a ha x hx
    have h0 := Evolution.pd_eq_zero_of_vanish (hvanΨ a ha)
    simp [perpGrad, h0 0 x hx, h0 1 x hx]
  have hvanω : ∀ a ∈ Ps, ∀ x : R2, ρ < ‖x‖ → curl2 (fun y ↦ perpGrad (GΨ a) y) x = 0 := by
    intro a ha x hx
    have hu0 : ∀ y : R2, ρ < ‖y‖ → (fun y ↦ (perpGrad (GΨ a) y) 1) y = 0 :=
      fun y hy ↦ hvanu 1 a ha y hy
    have hu1 : ∀ y : R2, ρ < ‖y‖ → (fun y ↦ (perpGrad (GΨ a) y) 0) y = 0 :=
      fun y hy ↦ hvanu 0 a ha y hy
    simp only [curl2]
    rw [Evolution.pd_eq_zero_of_vanish hu0 0 x hx,
        Evolution.pd_eq_zero_of_vanish hu1 1 x hx, sub_zero]
  obtain ⟨C1, hC10, hC1⟩ := timeReg_zero_base_aux_bound hGθ hPs hρ0 hvanθ k
  obtain ⟨C2, hC20, hC2⟩ :=
    timeReg_zero_base_aux_bound (timeReg_zero_base_aux_om hGΨ) hPs hρ0 hvanω k
  have hCu' := fun i : Fin 2 ↦
    timeReg_zero_base_aux_bound (timeReg_zero_base_aux_u hGΨ i) hPs hρ0 (hvanu i) k
  choose Cu hCu0 hCu using hCu'
  have hle : ∀ i : Fin 2, Cu i ≤ Cu 0 + Cu 1 :=
    Fin.forall_fin_two.2 ⟨by linarith [hCu0 1], by linarith [hCu0 0]⟩
  refine ⟨C1 + C2 + (Cu 0 + Cu 1), by linarith [hCu0 0, hCu0 1], fun t ht ↦ ?_⟩
  set a : (ℝ × ℝ) × ℝ := ((Real.cos (T.ψ t), Real.sin (T.ψ t)), T.Om0 t)
  have ha : a ∈ Ps := by
    refine ⟨?_, abs_le.1 (timeReg_zero_base_aux_Om0 NStar Cg T hT t ht)⟩
    change Real.cos (T.ψ t) ^ 2 + Real.sin (T.ψ t) ^ 2 = 1
    exact Real.cos_sq_add_sin_sq _
  have hθeq : T.θL 0 t = Gθ a := by
    funext x
    rw [hT.base.theta0 t ht.1 x, base_time_rows_aux_inner, base_time_rows_aux_rot]
  have hΨeq : T.basePsi t = GΨ a := by
    funext x
    change -(T.Om0 t / T.base.N0 ^ 2) * Real.cos (inner ℝ (T.xi 0 t) x) *
        Pr.χ0 (rot (-(T.ψ t)) x) = GΨ a x
    rw [base_time_rows_aux_inner, base_time_rows_aux_rot]
  have hueq : ∀ i : Fin 2, (fun y ↦ T.uL 0 t y i) = fun y ↦ (perpGrad (GΨ a) y) i := by
    intro i; funext y; rw [hT.base.u0 t ht.1 y, hΨeq]
  have hωeq : T.omL 0 t = fun x ↦ curl2 (fun y ↦ perpGrad (GΨ a) y) x := by
    have hu : T.uL 0 t = fun y ↦ perpGrad (GΨ a) y := by funext y; rw [hT.base.u0 t ht.1 y, hΨeq]
    funext x
    rw [hT.base.om0 t ht.1 x, hu]
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · rw [hθeq]
    exact (hC1 a ha).trans (ENNReal.ofReal_le_ofReal (by linarith [hCu0 0, hCu0 1]))
  · rw [hωeq]
    exact (hC2 a ha).trans (ENNReal.ofReal_le_ofReal (by linarith [hCu0 0, hCu0 1]))
  · rw [hueq i]
    exact (hCu i a ha).trans (ENNReal.ofReal_le_ofReal (by linarith [hle i]))

/-- The reduced structure at order `1`. -/
private theorem timeReg_zero_reduced (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (hNreg : ∀ β : ℝ, 0 < β → NthrReg Pr Cg β ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T)
    (hsites : LayersStructGauge Cg T 0) :
    ReducedStruct T 1 := by
  exact reduced_of_fan T 1 (fan_induction NStar Cg hNuni hNreg T hT 0 hsites)

/-- Assembling the structured rate gauge from rates `U m` and `S m`, with the finitely many
exceptional layers absorbed into the constant. -/
private theorem layersStructGauge_of_step (Cg : ℝ → ℝ) (T : TowerData κ Pr) (n : ℕ) (U S J : ℕ → ℝ)
    (K' K'' : ℝ) (hK'' : 1 ≤ K'')
    (hU0 : ∀ m, 1 ≤ m → 0 ≤ U m) (hS0 : ∀ m, 1 ≤ m → 0 ≤ S m) (hJ0 : ∀ m, 0 ≤ J m)
    (hJev : ∃ m₂ : ℕ, ∀ m, m₂ ≤ m → J m ≤ 1)
    (hstep : ∀ m, 1 ≤ m → ∀ K : ℝ, 1 ≤ K →
      (∀ l, 1 ≤ l → l < m → ∃ L Ls : ℝ, rate T Cg l ≤ L ∧ L ≤ K * U l ∧
        LayerTimeRows Cg T n l L Ls) →
      ∃ L Ls : ℝ, rate T Cg m ≤ L ∧ L ≤ (1 / 2) * max K K' * ((1 + J m) * U m) ∧
        Ls ≤ K'' * (max K K' * ((1 + J m) * U m) + S m) ∧ LayerTimeRows Cg T n m L Ls) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ m, 1 ≤ m → ∃ L Ls : ℝ, rate T Cg m ≤ L ∧ L ≤ K * U m ∧ Ls ≤ K * (U m + S m) ∧
      LayerTimeRows Cg T n m L Ls := by
  let Good : ℝ → ℕ → Prop := fun K m ↦ ∃ L Ls : ℝ, rate T Cg m ≤ L ∧ L ≤ K * U m ∧
      Ls ≤ 2 * K'' * K * (U m + S m) ∧
    LayerTimeRows Cg T n m L Ls
  have hK''0 : 0 ≤ K'' := by linarith
  have good_mono : ∀ K₁ K₂ m, 1 ≤ m → 0 ≤ K₁ → K₁ ≤ K₂ → Good K₁ m → Good K₂ m := by
    intro K₁ K₂ m hm _ hK ⟨L, Ls, h1, h2, h3, h4⟩
    refine ⟨L, Ls, h1, h2.trans ?_, h3.trans ?_, h4⟩
    · exact mul_le_mul_of_nonneg_right hK (hU0 m hm)
    · exact mul_le_mul_of_nonneg_right (by nlinarith) (add_nonneg (hU0 m hm) (hS0 m hm))
  have hstep1 : ∀ m, 1 ≤ m → ∀ K : ℝ, 1 ≤ K → K' ≤ K → (∀ l, 1 ≤ l → l < m → Good K l) →
      Good (K * (1 + J m)) m := by
    intro m hm K hK1 hKK holder
    have hmax : max K K' = K := max_eq_left hKK
    obtain ⟨L, Ls, h1, h2, h3, h4⟩ := hstep m hm K hK1 fun l hl hlm ↦ by grind
    rw [hmax] at h2 h3
    have hK0 : 0 ≤ K := by linarith
    have hJ := hJ0 m
    have hUm := hU0 m hm
    have hSm := hS0 m hm
    refine ⟨L, Ls, h1, h2.trans ?_, h3.trans ?_, h4⟩
    · nlinarith [mul_nonneg hK0 hUm, mul_nonneg (mul_nonneg hK0 hUm) hJ]
    · have e1 : K'' * (K * ((1 + J m) * U m) + S m) ≤ K'' * (K * (1 + J m) * (U m + S m)) := by
        apply mul_le_mul_of_nonneg_left _ hK''0
        nlinarith [mul_nonneg hK0 hSm, mul_nonneg (mul_nonneg hK0 hSm) hJ]
      have e2 : K'' * (K * (1 + J m) * (U m + S m)) ≤ 2 * K'' * (K * (1 + J m)) * (U m + S m) := by
        have : 0 ≤ K'' * (K * (1 + J m) * (U m + S m)) := by positivity
        nlinarith
      exact e1.trans e2
  have hprefix : ∀ m : ℕ, ∃ Km : ℝ, max 1 K' ≤ Km ∧ ∀ l, 1 ≤ l → l ≤ m → Good Km l := by
    intro m
    induction m with
    | zero => exact ⟨max 1 K', le_rfl, fun l hl hl0 ↦ by omega⟩
    | succ m ih =>
      obtain ⟨Km, hKm, hgood⟩ := ih
      have hKm1 : 1 ≤ Km := (le_max_left _ _).trans hKm
      have hKmK : K' ≤ Km := (le_max_right _ _).trans hKm
      have hnew := hstep1 (m + 1) (by omega) Km hKm1 hKmK fun l hl hlm ↦ hgood l hl (by omega)
      have hle : Km ≤ Km * (1 + J (m + 1)) := by
        have := hJ0 (m + 1); nlinarith
      refine ⟨Km * (1 + J (m + 1)), hKm.trans hle, fun l hl hlm ↦ ?_⟩
      rcases Nat.lt_or_ge l (m + 1) with h | h
      · exact good_mono _ _ l hl (by linarith) hle (hgood l hl (by omega))
      · obtain rfl : l = m + 1 := by omega
        exact hnew
  obtain ⟨m₂, hm₂⟩ := hJev
  obtain ⟨K, hKge, hpre⟩ := hprefix m₂
  have hK1 : 1 ≤ K := (le_max_left _ _).trans hKge
  have hKK : K' ≤ K := (le_max_right _ _).trans hKge
  have hK0 : 0 ≤ K := by linarith
  have hall : ∀ m, 1 ≤ m → Good K m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      rcases Nat.lt_or_ge m (m₂ + 1) with h | h
      · exact hpre m hm (by omega)
      · have hJ1 := hm₂ m (by omega)
        obtain ⟨L, Ls, h1, h2, h3, h4⟩ := hstep m hm K hK1 fun l hl hlm ↦ by grind
        rw [max_eq_left hKK] at h2 h3
        have hUm := hU0 m hm
        have hSm := hS0 m hm
        refine ⟨L, Ls, h1, h2.trans ?_, h3.trans ?_, h4⟩
        · nlinarith [mul_nonneg hK0 hUm]
        · have : K * ((1 + J m) * U m) + S m ≤ 2 * K * (U m + S m) := by
            nlinarith [mul_nonneg hK0 hUm, mul_nonneg hK0 hSm]
          nlinarith [mul_le_mul_of_nonneg_left this hK''0]
  refine ⟨2 * K'' * K, by nlinarith, fun m hm ↦ ?_⟩
  obtain ⟨L, Ls, h1, h2, h3, h4⟩ := hall m hm
  refine ⟨L, Ls, h1, h2.trans ?_, h3, h4⟩
  have hUm := hU0 m hm
  nlinarith [mul_nonneg hK0 hUm]

/-- The zeroth time derivative of a switched field is the field. -/
private theorem timeReg_zero_aux_dtj0 (F : ℝ → R2 → ℝ) (a t : ℝ) :
    Designed.dtj 0 (fun τ y ↦ if a ≤ τ then F τ y else 0) t = if a ≤ t then F t else fun _ ↦ 0 := by
  funext x
  simp only [Designed.dtj, iteratedDerivWithin_zero]
  split <;> rfl

/-- The base rows of `TimeReg` at order `0`. -/
private theorem timeReg_zero_aux_base (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T) :
    ∀ j' ≤ 0, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.Tstar,
      Analysis.cnorm k (Designed.dtj j' (fun τ y ↦ if T.tIn 0 ≤ τ then T.θL 0 τ y else 0) t) ≤
        ENNReal.ofReal C ∧
      Analysis.cnorm k (Designed.dtj j' (fun τ y ↦ if T.tIn 0 ≤ τ then T.omL 0 τ y else 0) t) ≤
        ENNReal.ofReal C ∧
      ∀ i : Fin 2,
        Analysis.cnorm k (Designed.dtj j' (fun τ y ↦ if T.tIn 0 ≤ τ then T.uL 0 τ y i else 0) t) ≤
          ENNReal.ofReal C := by
  have ht0 : T.tIn 0 = 0 := by unfold TowerData.tIn; simpa using hT.base.t_zero
  intro j' hj' k
  obtain rfl : j' = 0 := by omega
  obtain ⟨C, hC0, hC⟩ := timeReg_zero_base NStar Cg T hT k
  refine ⟨C, hC0, fun t ht ↦ ?_⟩
  have hle : T.tIn 0 ≤ t := by rw [ht0]; exact ht.1
  obtain ⟨h1, h2, h3⟩ := hC t ht
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · rw [timeReg_zero_aux_dtj0, ite_eq_left hle]; exact h1
  · rw [timeReg_zero_aux_dtj0, ite_eq_left hle]; exact h2
  · rw [timeReg_zero_aux_dtj0 (fun τ y ↦ T.uL 0 τ y i), ite_eq_left hle]; exact h3 i

/-- The structured rate gauge at order `n`, from a control bound `Ψ ≥ 1` on the derivatives of the
stirrer angle up to order `n + 1` and the generator rows at order `n`. -/
private theorem layersStructGauge_of_genRows (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (hNrate : ∀ β : ℝ, 0 < β → Layer.NthrRates Pr β (Cg β) ≤ NStar β)
    (hNreg : ∀ β : ℝ, 0 < β → NthrReg Pr Cg β ≤ NStar β)
    (hSS : Layer.StructuredShearTimeRows Pr)
    (hNss : ∀ β : ℝ, 0 < β → Layer.NthrSS Pr hSS β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (n : ℕ) (Ψ : ℝ) (hΨ1 : 1 ≤ Ψ)
    (hctrlΨ : ∀ j' ≤ n + 1, ∀ t ∈ Ico 0 T.Tstar, |iteratedDerivWithin j' T.ψ (Ici 0) t| ≤ Ψ)
    (hgen : T.GenRows n) :
    LayersStructGauge Cg T n := by
  obtain ⟨K', K'', hK'', hK'⟩ :=
    timeReg_layer NStar Cg hNuni hNrate hNreg hSS hNss T hT n Ψ hΨ1 hctrlΨ hgen
  have hJ0 : ∀ m, 0 ≤ JunkRatio Cg T n m := fun m ↦ junkRatio_nonneg NStar Cg T hT n m
  have hJev : ∃ m₂ : ℕ, ∀ m, m₂ ≤ m → JunkRatio Cg T n m ≤ 1 :=
    junkRatio_eventually NStar Cg hNreg T hT n
  have hmonoT : Monotone T.t := theta_bounded_mono_aux NStar Cg T hT
  have hU0 : ∀ m, 1 ≤ m → 0 ≤ Layer.Kreg n (T.P m).β * Real.log (T.N m) ^ EregS7 Pr Cg n (T.P m).β *
      T.N (m - 1) ^ 3 := by
    intro m hm
    have hI : T.t m ∈ T.I m := ⟨le_rfl, hmonoT (by omega)⟩
    obtain ⟨-, -, ⟨R, -, -, K₄, -, hG, -⟩, -⟩ := hT.older m hm (T.t m) hI m hm le_rfl
    have hNm : T.N m = (T.P m).N := by unfold TowerData.N; rw [ite_eq_right (by omega)]
    have hlog : 0 ≤ Real.log (T.N m) := by
      rw [hNm]
      refine Real.log_nonneg (le_trans ?_ hG.N_ge)
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have hKreg : 0 ≤ Layer.Kreg n (T.P m).β := by unfold Layer.Kreg; positivity
    exact mul_nonneg (mul_nonneg hKreg (Real.rpow_nonneg hlog _))
      (pow_nonneg (TowerEstimates.TowerData.amp_ode_aux_N_pos T (m - 1)).le 3)
  have hS0 : ∀ m, 1 ≤ m → 0 ≤ T.psi0 (m + 1) * T.sigmaFlat m := fun m _ ↦
    mul_nonneg ((fan_currency NStar T hT.toCore).2.2.1 m).1.le
      ((fan_currency NStar T hT.toCore).2.2.1 m).2.2.le
  obtain ⟨K, hK1, hstruct⟩ := layersStructGauge_of_step Cg T n
    (fun m ↦ Layer.Kreg n (T.P m).β * Real.log (T.N m) ^ EregS7 Pr Cg n (T.P m).β * T.N (m - 1) ^ 3)
    (fun m ↦ T.psi0 (m + 1) * T.sigmaFlat m) (fun m ↦ JunkRatio Cg T n m) K' K'' hK''
      hU0 hS0 hJ0 hJev
    (fun m hm K hK1 holder ↦ hK' m hm K hK1 holder)
  exact ⟨K, hK1, hstruct⟩

/-- The start of the time induction, `TimeReg` at order `0`. -/
theorem timeReg_zero (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (hNrate : ∀ β : ℝ, 0 < β → Layer.NthrRates Pr β (Cg β) ≤ NStar β)
    (hNreg : ∀ β : ℝ, 0 < β → NthrReg Pr Cg β ≤ NStar β)
    (hSS : Layer.StructuredShearTimeRows Pr)
    (hNss : ∀ β : ℝ, 0 < β → Layer.NthrSS Pr hSS β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) :
    TimeReg Cg T 0 := by
  have hctrl : ∀ j' ≤ 0 + 1, ∃ ψbar : ℝ, ∀ t ∈ Ico 0 T.Tstar,
      |iteratedDerivWithin j' T.ψ (Ici 0) t| ≤ ψbar :=
    fun j' hj' ↦ timeReg_zero_control NStar Cg T hT j' (by omega)
  have hbase := timeReg_zero_aux_base NStar Cg T hT
  obtain ⟨ψ0, hψ0⟩ := hctrl 0 (by omega)
  obtain ⟨ψ1, hψ1⟩ := hctrl 1 (by omega)
  set Ψ := max 1 (max ψ0 ψ1)
  have hΨ1 : 1 ≤ Ψ := le_max_left _ _
  have hctrlΨ : ∀ j' ≤ 0 + 1, ∀ t ∈ Ico 0 T.Tstar, |iteratedDerivWithin j' T.ψ (Ici 0) t| ≤ Ψ := by
    grind
  have hgen : T.GenRows 0 := genRows_of_fan NStar Cg T hT 0 (fan_order0 NStar Cg T hT)
  have hLSG : LayersStructGauge Cg T 0 := layersStructGauge_of_genRows NStar Cg hNuni hNrate hNreg
    hSS hNss T hT 0 Ψ hΨ1 hctrlΨ hgen
  refine ⟨hctrl, hbase, ?_, hLSG, timeReg_zero_reduced NStar Cg hNuni hNreg T hT hLSG⟩
  intro m hm
  obtain ⟨_, -, hstruct⟩ := hLSG
  obtain ⟨L, Ls, -, -, -, hrows⟩ := hstruct m hm
  exact timeReg_plain_of_struct NStar Cg hNuni T hT 0 m hm L Ls hrows

/-- A bound on `(t, b')` passes to `t` by right continuity. -/
theorem timeReg_succ_control_aux_rlim (G : ℝ → ℝ) (a b t b' M : ℝ) (hG : ContinuousOn G (Icc a b))
    (ht : t ∈ Ico a b) (htb' : t < b')
    (hM : ∀ x ∈ Ioo t b', |G x| ≤ M) : |G t| ≤ M := by
  -- Work on `(t, min b' b)`, inside both `(t, b')` and `[a, b]`.
  have htb'' : t < min b' b := lt_min htb' ht.2
  have hc : ContinuousWithinAt G (Icc a b) t := hG t ⟨ht.1, ht.2.le⟩
  have hc' : ContinuousWithinAt G (Ioo t (min b' b)) t :=
    hc.mono fun x hx ↦ ⟨ht.1.trans hx.1.le, hx.2.le.trans (min_le_right _ _)⟩
  have hlim : Filter.Tendsto (fun x ↦ |G x|) (𝓝[Ioo t (min b' b)] t) (𝓝 |G t|) :=
    (continuous_abs.tendsto _).comp hc'.tendsto
  have : (𝓝[Ioo t (min b' b)] t).NeBot := left_nhdsWithin_Ioo_neBot htb''
  exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun x hx ↦
    hM x ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩)

/-- Iterated derivatives within an interval agree with ordinary ones at interior points. -/
theorem timeReg_succ_control_aux_ioo {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) (a b t : ℝ) (ht : t ∈ Ioo a b) (j : ℕ) :
    iteratedDerivWithin j f (Icc a b) t = iteratedDeriv j f t := by
  rw [← iteratedDerivWithin_univ]
  unfold iteratedDerivWithin
  rw [iteratedFDerivWithin_congr_set]
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  apply propext
  show s ∈ Icc a b ↔ s ∈ univ
  exact ⟨fun _ ↦ mem_univ _, fun _ ↦ ⟨hs.1.le, hs.2.le⟩⟩

/-- A function whose derivative is smooth on an open interval is smooth there. -/
private theorem timeReg_succ_control_aux_prim (f g : ℝ → ℝ) (a c : ℝ)
    (hlaw : ∀ x ∈ Ioo a c, HasDerivAt f (g x) x) (hg : ContDiffOn ℝ ∞ g (Ioo a c)) :
    ContDiffOn ℝ ∞ f (Ioo a c) := by
  apply (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).2
  refine ⟨fun x hx ↦ (hlaw x hx).differentiableAt.differentiableWithinAt, ?_⟩
  exact hg.congr fun x hx ↦ (hlaw x hx).deriv

/-- Under the window law `ψ' = -S`, `ψ^(n + 1) = -S^(n)`. -/
theorem timeReg_succ_control_aux_window (ψ S : ℝ → ℝ) (a c t : ℝ) (ht : t ∈ Ioo a c)
    (hlaw : ∀ t' ∈ Icc a c, HasDerivWithinAt ψ (-(S t')) (Icc a c) t') (n : ℕ) :
    iteratedDeriv (n + 1) ψ t = -(iteratedDeriv n S t) := by
  rw [iteratedDeriv_succ']
  have hev : deriv ψ =ᶠ[𝓝 t] fun x ↦ -S x := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    exact ((hlaw x ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv
  rw [hev.iteratedDeriv_eq, iteratedDeriv_fun_neg]

/-- On the manoeuvre `ψ = ψref + q` with `ψref' = -S`, so `ψ^(n + 1) = -S^(n) + q^(n + 1)`. -/
theorem timeReg_succ_control_aux_man (ψ ψref q S : ℝ → ℝ) (a c t : ℝ) (ht : t ∈ Ioo a c)
    (hsplit : ∀ t' ∈ Icc a c, ψ t' = ψref t' + q t')
    (hlaw : ∀ t' ∈ Icc a c, HasDerivWithinAt ψref (-(S t')) (Icc a c) t')
    (hS : ContDiffOn ℝ ∞ S (Icc a c)) (hq : ContDiffOn ℝ ∞ q (Icc a c)) (n : ℕ) :
    iteratedDeriv (n + 1) ψ t = -(iteratedDeriv n S t) + iteratedDeriv (n + 1) q t := by
  have hI : Ioo a c ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
  have hev : ψ =ᶠ[𝓝 t] fun x ↦ ψref x + q x := by
    filter_upwards [hI] with x hx; exact hsplit x ⟨hx.1.le, hx.2.le⟩
  rw [hev.iteratedDeriv_eq]
  have hrefd : ∀ x ∈ Ioo a c, HasDerivAt ψref (-(S x)) x := fun x hx ↦
    (hlaw x ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hrefC : ContDiffAt ℝ ∞ ψref t :=
    (timeReg_succ_control_aux_prim ψref (fun x ↦ -S x) a c hrefd
      ((hS.mono Ioo_subset_Icc_self).neg)).contDiffAt hI
  have hqC : ContDiffAt ℝ ∞ q t := (hq.mono Ioo_subset_Icc_self).contDiffAt hI
  rw [iteratedDeriv_fun_add (hrefC.of_le (by exact_mod_cast le_top))
      (hqC.of_le (by exact_mod_cast le_top))]
  congr 1
  rw [iteratedDeriv_succ']
  have hev2 : deriv ψref =ᶠ[𝓝 t] fun x ↦ -S x := by
    filter_upwards [hI] with x hx; exact (hrefd x hx).deriv
  rw [hev2.iteratedDeriv_eq, iteratedDeriv_fun_neg]

/-- On stage `k` the derivative of order `N` of the stirrer is at most
`CS + CP (1 + CC)^N psi0 varpi^N`. -/
private theorem timeReg_succ_control_aux_stage (T : TowerData κ Pr) (k : ℕ)
    (c : ControlMember flatScheme) (βn : ℝ)
    (hrun : T.IsStageRun flatScheme T k c βn) (htk0 : 0 ≤ T.t k)
    (N : ℕ) (hN : 1 ≤ N) (hψ0 : 0 < T.psi0 (k + 1)) (hψ1 : T.psi0 (k + 1) ≤ 1 / 100)
    (hϖ : 0 < T.varpiS k)
    (CS : ℝ) (hSrow : ∀ t' ∈ Ioo (T.t k) (T.t (k + 1)), |iteratedDeriv (N - 1) (T.Strue k) t'| ≤ CS)
    (hSsm : ContDiffOn ℝ ∞ (T.Strue k) (Icc (T.t k) (T.t (k + 1))))
    (CC : ℝ) (hCC : 1 ≤ CC)
    (hCrow : ∀ i, 1 ≤ i → i ≤ N → ∀ s ∈ Icc 0 (T.slow k (T.t (k + 1))),
      |iteratedDerivWithin i (fun s' ↦ T.childC k (T.ofSlow k s'))
          (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ CC)
    (hCsm : ContDiffOn ℝ ∞ (fun s' ↦ T.childC k (T.ofSlow k s')) (Icc 0 (T.slow k (T.t (k + 1)))))
    (hdrive : ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), StageDrive T T k t')
    (CP : ℝ) (hCP0 : 0 ≤ CP)
    (hP : ∀ (σv D sv smax : ℝ) (Cfun : ℝ → ℝ),
      σv ∈ Icc (-(2 * CC + 28 * (Real.exp (-4) / flatZ))) (2 * CC + 28 * (Real.exp (-4) / flatZ)) →
      D ∈ Icc (1 / 5 : ℝ) (8 / 5) → 0 < sv → sv + D ≤ smax →
      ContDiffOn ℝ ∞ Cfun (Icc 0 smax) →
      (∀ s ∈ Icc sv smax, Cfun s ∈ Icc (99 / 100 : ℝ) 7) →
      (∀ i, 1 ≤ i → i ≤ N → ∀ s ∈ Icc 0 smax,
          |iteratedDerivWithin i Cfun (Icc 0 smax) s| ≤ CC ^ i) →
      ContDiffOn ℝ ∞ (ReducedSystem.flatRealizedControl (T.psi0 (k + 1)) σv D sv Cfun)
              (Icc 0 smax) →
      ∀ i ≤ N, ∀ s ∈ Icc 0 smax,
        |iteratedDerivWithin i (ReducedSystem.flatRealizedControl (T.psi0 (k + 1)) σv D sv Cfun)
            (Icc 0 smax)
            s| ≤ CP * (1 + CC) ^ i) :
    ∀ t ∈ Ico (T.t k) (T.t (k + 1)),
      |iteratedDerivWithin N T.ψ (Ici 0) t| ≤ CS + CP * (1 + CC) ^ N * T.psi0 (k + 1) *
          T.varpiS k ^ N := by
  intro t ht
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hSrow
  obtain ⟨htkms, hmsb⟩ := hrun.tD_gt
  set tk := T.t k
  set b := T.t (k + 1)
  set ms := T.manStart (k + 1)
  have hb0 : 0 < b := lt_of_le_of_lt htk0 (htkms.trans hmsb)
  have hψsm : ContDiffOn ℝ ∞ T.ψ (Icc 0 b) := hrun.smooth
  have hwin := hrun.window_law
  obtain ⟨ψref, -, hrefl, hexc⟩ := hrun.manoeuvre
  obtain ⟨hqsm, hqb⟩ := lever_excursion_rows T k c (T.Strue k) ψref htkms hmsb htk0 hψsm hrefl hexc
      (n + 1) hN hψ0 hψ1
    hϖ hSsm CC hCC hCrow hCsm hdrive CP hCP0 hP
  set F : ℝ := CP * (1 + CC) ^ (n + 1) * T.psi0 (k + 1) * T.varpiS k ^ (n + 1)
  have hF0 : 0 ≤ F := by positivity
  have hIsub : Icc ms b ⊆ Icc tk b := fun u hu ↦ ⟨htkms.le.trans hu.1, hu.2⟩
  have hSsm' : ContDiffOn ℝ ∞ (T.Strue k) (Icc ms b) := hSsm.mono hIsub
  have hsplit : ∀ u ∈ Icc ms b, T.ψ u = ψref u + (T.ψ u - ψref u) := fun u _ ↦ by ring
  have hman : ∀ u ∈ Ioo ms b, |iteratedDeriv (n + 1) T.ψ u| ≤ CS + F := by
    intro u hu
    rw [timeReg_succ_control_aux_man T.ψ ψref (fun x ↦ T.ψ x - ψref x) (T.Strue k) ms b u hu
        hsplit hrefl hSsm' hqsm n]
    have h1 := hSrow u ⟨htkms.trans hu.1, hu.2⟩
    have h2 := hqb (n + 1) le_rfl u ⟨hu.1.le, hu.2.le⟩
    rw [timeReg_succ_control_aux_ioo (fun x ↦ T.ψ x - ψref x) ms b u hu] at h2
    calc |-(iteratedDeriv n (T.Strue k) u) + iteratedDeriv (n + 1) (fun x ↦ T.ψ x - ψref x) u|
        ≤ |-(iteratedDeriv n (T.Strue k) u)| + |iteratedDeriv (n + 1) (fun x ↦ T.ψ x - ψref x) u| :=
          abs_add_le _ _
      _ ≤ CS + F := by rw [abs_neg]; exact add_le_add h1 h2
  have hwnd : ∀ u ∈ Ioo tk ms, |iteratedDeriv (n + 1) T.ψ u| ≤ CS + F := by
    intro u hu
    rw [timeReg_succ_control_aux_window T.ψ (T.Strue k) tk ms u hu hwin n, abs_neg]
    linarith [hSrow u ⟨hu.1, hu.2.trans hmsb⟩]
  set G : ℝ → ℝ := fun u ↦ iteratedDerivWithin (n + 1) T.ψ (Icc 0 b) u
  have hGc : ContinuousOn G (Icc 0 b) :=
    hψsm.continuousOn_iteratedDerivWithin (by exact_mod_cast le_top) (uniqueDiffOn_Icc hb0)
  have hGeq : ∀ u ∈ Ioo 0 b, G u = iteratedDeriv (n + 1) T.ψ u := fun u hu ↦ by
    change iteratedDerivWithin (n + 1) T.ψ (Icc 0 b) u = _
    rw [Analysis.iteratedDerivWithin_Icc_eq_Ici T.ψ b u hu.2,
        timeReg_plain_of_struct_aux_interior T.ψ u hu.1]
  set b' : ℝ := if t < ms then ms else b with hb'
  have htb' : t < b' := by rw [hb']; split_ifs with h; exacts [h, ht.2]
  have hb'b : b' ≤ b := by rw [hb']; split_ifs; exacts [hmsb.le, le_rfl]
  have hbound : ∀ x ∈ Ioo t b', |G x| ≤ CS + F := by grind
  have hfin := timeReg_succ_control_aux_rlim G 0 b t b' _ hGc ⟨htk0.trans ht.1, ht.2⟩
      htb' hbound
  have e : G t = iteratedDerivWithin (n + 1) T.ψ (Ici 0) t := by
    change iteratedDerivWithin (n + 1) T.ψ (Icc 0 b) t = _
    exact Analysis.iteratedDerivWithin_Icc_eq_Ici T.ψ b t ht.2 (n + 1)
  rw [e] at hfin
  exact hfin

/-- The stirrer's derivatives up to `j + 2` are bounded before `Tstar`, from `TimeReg` at `j`. -/
private theorem timeReg_succ_control (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T) (j : ℕ)
    (hj : TimeReg Cg T j) :
    ∀ j' ≤ j + 2, ∃ ψbar : ℝ, ∀ t ∈ Ico 0 T.Tstar,
      |iteratedDerivWithin j' T.ψ (Ici 0) t| ≤ ψbar := by
  intro j' hj'
  by_cases hle : j' ≤ j + 1
  · exact hj.control j' hle
  obtain rfl : j' = j + 2 := by omega
  have hmono := theta_bounded_mono_aux NStar Cg T hT
  have htlt := bg_coeff_smooth_aux_tlt NStar Cg T hT
  have ht00 : T.t 0 = 0 := (hT.state 1 le_rfl).1.t_zero
  obtain ⟨hbdd, -, -, -⟩ := Tstar_le NStar Cg T hT
  obtain ⟨CS, hCS⟩ := hj.reduced.strue
  obtain ⟨CC0, hCC0⟩ := hj.reduced.childC
  have hfs := fan_sched NStar T hT.toCore
  obtain ⟨ΞN, hΞN⟩ := Xi_bound NStar T hT.toCore (j + 2)
  have hCC1 : (1 : ℝ) ≤ max CC0 1 := le_max_right _ _
  obtain ⟨CP, hCP0, hP⟩ := ReducedSystem.flatRealizedControl_derivs_bounded (j + 2)
    (-(2 * max CC0 1 + 28 * (Real.exp (-4) / flatZ))) (2 * max CC0 1 + 28 * (Real.exp (-4) / flatZ))
    (1 / 5) (8 / 5) (99 / 100) 7 (by norm_num) (by norm_num)
  refine ⟨|CS| + CP * (1 + max CC0 1) ^ (j + 2) * ΞN, fun t ht ↦ ?_⟩
  obtain ⟨k, htk⟩ := readout_grad_aux_stage_exists NStar Cg T hT t ht
  have htk0 : 0 ≤ T.t k := by rw [← ht00]; exact hmono (Nat.zero_le k)
  have htk1T : T.t (k + 1) < T.Tstar :=
    lt_of_lt_of_le (htlt (k + 1)) (le_ciSup (f := T.t) hbdd (k + 2))
  have hψ : 0 < T.psi0 (k + 1) ∧ T.psi0 (k + 1) ≤ 1 / 100 := by
    have hI : T.t (k + 1) ∈ T.I (k + 1) := ⟨le_rfl, hmono (Nat.le_succ _)⟩
    obtain ⟨-, -, ⟨R, -, -, K, -, hG, -⟩, -⟩ :=
      hT.older (k + 1) (by omega) (T.t (k + 1)) hI (k + 1) (by omega) le_rfl
    refine ⟨hG.psi0_pos, ?_⟩
    have h := hG.psi0_le
    change (T.P (k + 1)).psi0 ≤ 1 / 100
    norm_num at h ⊢; exact h
  have hϖ : 0 < T.varpiS k := (hfs.pos k).2
  have hCrow : ∀ i, 1 ≤ i → i ≤ j + 2 → ∀ s ∈ Icc 0 (T.slow k (T.t (k + 1))),
      |iteratedDerivWithin i (fun s' ↦ T.childC k (T.ofSlow k s')) (Icc 0 (T.slow k (T.t (k + 1))))
          s| ≤ max CC0 1 :=
    fun i _ hin s hs ↦ (hCC0 i (by omega) k s hs).trans (le_max_left _ _)
  have hCsm := hj.reduced.childC_smooth k
  have hPk : ∀ (σv D sv smax : ℝ) (Cfun : ℝ → ℝ),
      σv ∈ Icc (-(2 * max CC0 1 + 28 * (Real.exp (-4) / flatZ)))
        (2 * max CC0 1 + 28 * (Real.exp (-4) / flatZ)) →
      D ∈ Icc (1 / 5 : ℝ) (8 / 5) → 0 < sv → sv + D ≤ smax →
      ContDiffOn ℝ ∞ Cfun (Icc 0 smax) →
      (∀ s ∈ Icc sv smax, Cfun s ∈ Icc (99 / 100 : ℝ) 7) →
      (∀ i, 1 ≤ i → i ≤ j + 2 →
        ∀ s ∈ Icc 0 smax, |iteratedDerivWithin i Cfun (Icc 0 smax) s| ≤ max CC0 1 ^ i) →
      ContDiffOn ℝ ∞ (ReducedSystem.flatRealizedControl (T.psi0 (k + 1)) σv D sv Cfun)
        (Icc 0 smax) →
      ∀ i ≤ j + 2, ∀ s ∈ Icc 0 smax,
        |iteratedDerivWithin i (ReducedSystem.flatRealizedControl (T.psi0 (k + 1)) σv D sv Cfun)
            (Icc 0 smax) s| ≤
          CP * (1 + max CC0 1) ^ i :=
    fun σv D sv smax Cfun hσ hD hsv hsm hCf hrg hCd hp ↦
      hP (T.psi0 (k + 1)) σv D sv smax (max CC0 1) Cfun hψ.1 hψ.2 hσ hD hsv hsm
            (by positivity) hCf hrg hCd hp
  have key : ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), |iteratedDerivWithin (j + 2) T.ψ (Ici 0) t'| ≤
      |CS| + CP * (1 + max CC0 1) ^ (j + 2) * T.psi0 (k + 1) * T.varpiS k ^ (j + 2) := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · subst hk0
      obtain ⟨c, hrun⟩ := hT.run0
      have hSfun : T.Strue 0 = fun _ ↦ 0 := funext (Tower.base_drive_Strue_zero T)
      refine timeReg_succ_control_aux_stage T 0 c _ hrun htk0 (j + 2) (by omega) hψ.1
          hψ.2 hϖ |CS| ?_ ?_
        (max CC0 1) hCC1 hCrow hCsm (fun t' ht' ↦ hT.drive 0 t' ⟨ht'.1, ht'.2.le⟩) CP hCP0 hPk
      · intro t' _
        rw [hSfun, iteratedDeriv_const]
        split_ifs <;> simp [abs_nonneg]
      · rw [hSfun]; exact contDiffOn_const
    · obtain ⟨h, hrun⟩ := hT.run k hkpos
      refine timeReg_succ_control_aux_stage T k _ _ hrun htk0 (j + 2) (by omega) hψ.1
          hψ.2 hϖ |CS| ?_
        (hj.reduced.strue_smooth k hkpos) (max CC0 1) hCC1 hCrow hCsm (fun t' ht' ↦
          hT.drive k t' ⟨ht'.1, ht'.2.le⟩) CP hCP0 hPk
      intro t' ht'
      have h := hCS (j + 1) le_rfl k hkpos t' ⟨ht'.1.le, ht'.2⟩ (ht'.2.trans htk1T)
      rw [timeReg_plain_of_struct_aux_interior (T.Strue k) t' (htk0.trans_lt ht'.1)] at h
      exact h.trans (le_abs_self _)
  refine (key t htk).trans ?_
  have h1 := hΞN k
  have hF0 : 0 ≤ CP * (1 + max CC0 1) ^ (j + 2) := by positivity
  have h2 := mul_le_mul_of_nonneg_left h1 hF0
  nlinarith [h2]

/-- Directional derivatives of a smooth `2π` periodic function vanishing outside a ball keep those
properties. -/
private theorem timeReg_succ_base_aux_dir (Q : ℝ × R2 → ℝ) (hQ : ContDiff ℝ ∞ Q) (v : ℝ × R2)
    (hper : ∀ (n : ℤ) (b : ℝ) (x : R2), Q (b + n * (2 * π), x) = Q (b, x))
    (ρ : ℝ) (hvan : ∀ (b : ℝ) (x : R2), ρ < ‖x‖ → Q (b, x) = 0) :
    ContDiff ℝ ∞ (fun q ↦ fderiv ℝ Q q v) ∧
    (∀ (n : ℤ) (b : ℝ) (x : R2), fderiv ℝ Q (b + n * (2 * π), x) v = fderiv ℝ Q (b, x) v) ∧
    (∀ (b : ℝ) (x : R2), ρ < ‖x‖ → fderiv ℝ Q (b, x) v = 0) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ Q) := (contDiff_infty_iff_fderiv.mp hQ).2
  refine ⟨(ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp h1, fun n b x ↦ ?_, fun b x hx ↦ ?_⟩
  · have hfun : Q = fun q ↦ Q (q + ((n * (2 * π) : ℝ), (0 : R2))) := by
      funext q
      obtain ⟨b', x'⟩ := q
      change Q (b', x') = Q (b' + n * (2 * π), x' + 0)
      rw [add_zero, hper]
    conv_rhs => rw [hfun]
    rw [fderiv_comp_add_right]
    simp
  · apply congrFun (congrArg DFunLike.coe
        ((hasFDerivAt_zero_of_eventually_const (0 : ℝ) ?_).fderiv)) v |>.trans ?_
    · have hopen : IsOpen {q : ℝ × R2 | ρ < ‖q.2‖} := isOpen_lt continuous_const
          (continuous_norm.comp continuous_snd)
      filter_upwards [hopen.mem_nhds (show ((b, x) : ℝ × R2) ∈
          {q : ℝ × R2 | ρ < ‖q.2‖} from hx)] with q hq
      obtain ⟨b', x'⟩ := q
      exact hvan b' x' hq
    · rfl

/-- Iterated spatial partials keep smoothness, periodicity and vanishing. -/
private theorem timeReg_succ_base_aux_xiter (ρ : ℝ) : ∀ (w : List (Fin 2)) (Q : ℝ × R2 → ℝ),
    ContDiff ℝ ∞ Q →
    (∀ (n : ℤ) (b : ℝ) (x : R2), Q (b + n * (2 * π), x) = Q (b, x)) →
    (∀ (b : ℝ) (x : R2), ρ < ‖x‖ → Q (b, x) = 0) →
    ∃ R : ℝ × R2 → ℝ, ContDiff ℝ ∞ R ∧
    (∀ (n : ℤ) (b : ℝ) (x : R2), R (b + n * (2 * π), x) = R (b, x)) ∧
      (∀ (b : ℝ) (x : R2), ρ < ‖x‖ → R (b, x) = 0) ∧
      ∀ (b : ℝ) (x : R2), iteratedPartialDeriv w (fun y ↦ Q (b, y)) x = R (b, x)
  | [], Q, hQ, hper, hvan => ⟨Q, hQ, hper, hvan, fun _ _ ↦ rfl⟩
  | j :: w, Q, hQ, hper, hvan => by
    obtain ⟨R', hR', hper', hvan', hid'⟩ := timeReg_succ_base_aux_xiter ρ w Q hQ hper hvan
    obtain ⟨hR, hperR, hvanR⟩ :=
      timeReg_succ_base_aux_dir R' hR' ((0 : ℝ), EuclideanSpace.single j (1 : ℝ)) hper' ρ hvan'
    refine ⟨fun q ↦ fderiv ℝ R' q ((0 : ℝ), EuclideanSpace.single j (1 : ℝ)), hR,
        hperR, hvanR, fun b x ↦ ?_⟩
    change ∂[j] (iteratedPartialDeriv w (fun y ↦ Q (b, y))) x = _
    have hfun : iteratedPartialDeriv w (fun y ↦ Q (b, y)) = fun y ↦ R' (b, y) :=
      funext fun y ↦ hid' b y
    rw [hfun]
    unfold PDE.partialDeriv
    have hd : HasFDerivAt R' (fderiv ℝ R' (b, x)) (b, x) :=
      (hR'.differentiable (by simp) (b, x)).hasFDerivAt
    have hι : HasFDerivAt (fun y : R2 ↦ ((b, y) : ℝ × R2)) (ContinuousLinearMap.inr ℝ ℝ R2) x :=
      hasFDerivAt_prodMk_right b x
    have hc : HasFDerivAt (fun y : R2 ↦ R' (b, y))
        ((fderiv ℝ R' (b, x)).comp (ContinuousLinearMap.inr ℝ ℝ R2)) x :=
      hd.comp x hι
    rw [hc.fderiv]
    simp

/-- Iterated angle derivatives keep smoothness, periodicity and vanishing. -/
private theorem timeReg_succ_base_aux_biter (ρ : ℝ) : ∀ (i : ℕ) (Q : ℝ × R2 → ℝ), ContDiff ℝ ∞ Q →
    (∀ (n : ℤ) (b : ℝ) (x : R2), Q (b + n * (2 * π), x) = Q (b, x)) →
    (∀ (b : ℝ) (x : R2), ρ < ‖x‖ → Q (b, x) = 0) →
    ∃ R : ℝ × R2 → ℝ, ContDiff ℝ ∞ R ∧
    (∀ (n : ℤ) (b : ℝ) (x : R2), R (b + n * (2 * π), x) = R (b, x)) ∧
      (∀ (b : ℝ) (x : R2), ρ < ‖x‖ → R (b, x) = 0) ∧
      ∀ (b : ℝ) (x : R2), iteratedDeriv i (fun b' ↦ Q (b', x)) b = R (b, x)
  | 0, Q, hQ, hper, hvan => ⟨Q, hQ, hper, hvan, fun b x ↦ by simp [iteratedDeriv_zero]⟩
  | i + 1, Q, hQ, hper, hvan => by
    obtain ⟨R', hR', hper', hvan', hid'⟩ := timeReg_succ_base_aux_biter ρ i Q hQ hper hvan
    obtain ⟨hR, hperR, hvanR⟩ := timeReg_succ_base_aux_dir R' hR' ((1 : ℝ), (0 : R2)) hper' ρ hvan'
    refine ⟨fun q ↦ fderiv ℝ R' q ((1 : ℝ), (0 : R2)), hR, hperR, hvanR, fun b x ↦ ?_⟩
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv i (fun b' ↦ Q (b', x)) = fun b' ↦ R' (b', x) :=
      funext fun b' ↦ hid' b' x
    rw [hfun]
    have hd : HasFDerivAt R' (fderiv ℝ R' (b, x)) (b, x) :=
      (hR'.differentiable (by simp) (b, x)).hasFDerivAt
    have hι : HasDerivAt (fun b' : ℝ ↦ ((b', x) : ℝ × R2)) ((1 : ℝ), (0 : R2)) b :=
      (hasDerivAt_id b).prodMk (hasDerivAt_const b x)
    exact (hd.comp_hasDerivAt b hι).deriv

/-- A continuous periodic function vanishing outside a ball is bounded. -/
private theorem timeReg_succ_base_aux_bdd (ρ : ℝ) (R : ℝ × R2 → ℝ) (hR : Continuous R)
    (hper : ∀ (n : ℤ) (b : ℝ) (x : R2), R (b + n * (2 * π), x) = R (b, x))
    (hvan : ∀ (b : ℝ) (x : R2), ρ < ‖x‖ → R (b, x) = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (b : ℝ) (x : R2), |R (b, x)| ≤ M := by
  have hK : IsCompact (Icc (0 : ℝ) (2 * π) ×ˢ Metric.closedBall (0 : R2) ρ) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hR.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun b x ↦ ?_⟩
  by_cases hx : ρ < ‖x‖
  · rw [hvan b x hx, abs_zero]; exact le_max_right _ _
  · have h2π : (0 : ℝ) < 2 * π := by positivity
    set b' : ℝ := toIcoMod h2π 0 b
    have hmem : b' ∈ Ico (0 : ℝ) (0 + 2 * π) := toIcoMod_mem_Ico h2π 0 b
    have hdecomp : b' + (toIcoDiv h2π 0 b : ℝ) * (2 * π) = b := by
      have := toIcoMod_add_toIcoDiv_zsmul h2π 0 b
      rw [zsmul_eq_mul] at this
      exact this
    have heq : R (b, x) = R (b', x) := by grind
    rw [heq]
    have hx' : x ∈ Metric.closedBall (0 : R2) ρ := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact not_lt.1 hx
    have := hM (b', x) ⟨⟨hmem.1, by linarith [hmem.2]⟩, hx'⟩
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)

/-- Mixed derivatives of such a function are bounded and smooth in the angle. -/
private theorem timeReg_succ_base_aux_Qbound (Q : ℝ × R2 → ℝ) (hQ : ContDiff ℝ ∞ Q)
    (hper : ∀ (n : ℤ) (b : ℝ) (x : R2), Q (b + n * (2 * π), x) = Q (b, x))
    (ρ : ℝ) (hvan : ∀ (b : ℝ) (x : R2), ρ < ‖x‖ → Q (b, x) = 0) (i : ℕ) (w : List (Fin 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ (b : ℝ) (x : R2),
      |iteratedDeriv i (fun b' ↦ iteratedPartialDeriv w (fun y ↦ Q (b', y)) x) b| ≤ C) ∧
      ∀ x : R2, ContDiff ℝ ∞ (fun b' ↦ iteratedPartialDeriv w (fun y ↦ Q (b', y)) x) := by
  obtain ⟨R₁, hR₁, hper₁, hvan₁, hid₁⟩ := timeReg_succ_base_aux_xiter ρ w Q hQ hper hvan
  obtain ⟨R₂, hR₂, hper₂, hvan₂, hid₂⟩ := timeReg_succ_base_aux_biter ρ i R₁ hR₁ hper₁ hvan₁
  obtain ⟨M, hM0, hM⟩ := timeReg_succ_base_aux_bdd ρ R₂ hR₂.continuous hper₂ hvan₂
  have hfun : ∀ x : R2, (fun b' ↦ iteratedPartialDeriv w (fun y ↦ Q (b', y)) x) =
      fun b' ↦ R₁ (b', x) :=
    fun x ↦ funext fun b' ↦ hid₁ b' x
  refine ⟨M, hM0, fun b x ↦ ?_, fun x ↦ ?_⟩
  · rw [hfun x, hid₂ b x]; exact hM b x
  · rw [hfun x]; exact hR₁.comp (contDiff_id.prodMk contDiff_const)

/-- Linear combinations keep smoothness, periodicity and vanishing. -/
private theorem timeReg_succ_base_aux_comb (ρ : ℝ) (R₁ R₂ : ℝ × R2 → ℝ) (α β : ℝ)
    (h₁ : ContDiff ℝ ∞ R₁ ∧ (∀ (n : ℤ) (b : ℝ) (x : R2), R₁ (b + n * (2 * π), x) = R₁ (b, x)) ∧
      ∀ (b : ℝ) (x : R2), ρ < ‖x‖ → R₁ (b, x) = 0)
    (h₂ : ContDiff ℝ ∞ R₂ ∧ (∀ (n : ℤ) (b : ℝ) (x : R2), R₂ (b + n * (2 * π), x) = R₂ (b, x)) ∧
      ∀ (b : ℝ) (x : R2), ρ < ‖x‖ → R₂ (b, x) = 0) :
    ContDiff ℝ ∞ (fun q ↦ α * R₁ q + β * R₂ q) ∧
    (∀ (n : ℤ) (b : ℝ) (x : R2), (fun q ↦ α * R₁ q + β * R₂ q) (b + n * (2 * π), x) =
      (fun q ↦ α * R₁ q + β * R₂ q) (b, x)) ∧
    (∀ (b : ℝ) (x : R2), ρ < ‖x‖ → (fun q ↦ α * R₁ q + β * R₂ q) (b, x) = 0) := by
  refine ⟨(contDiff_const.mul h₁.1).add (contDiff_const.mul h₂.1), fun n b x ↦ ?_, fun b x hx ↦ ?_⟩
  · change α * R₁ _ + β * R₂ _ = α * R₁ _ + β * R₂ _; rw [h₁.2.1, h₂.2.1]
  · change α * R₁ _ + β * R₂ _ = 0; rw [h₁.2.2 b x hx, h₂.2.2 b x hx]; ring

/-- The time derivatives of the base stream amplitude `-Om0 / N0^2`. -/
private theorem timeReg_succ_base_aux_Fu (T : TowerData κ Pr) (τ t : ℝ) (hτ : 0 < τ)
    (ht : t ∈ Icc 0 τ)
    (hψ : ContDiffOn ℝ ∞ T.ψ (Icc 0 τ)) (hOm : ContDiffOn ℝ ∞ T.Om0 (Icc 0 τ)) (n : ℕ)
    (D : ℝ) (hD1 : 1 ≤ D)
    (hDt : ∀ i, 1 ≤ i → i ≤ n → |iteratedDerivWithin i T.ψ (Icc 0 τ) t| ≤ D ^ i) (B : ℝ)
    (hBt : |T.Om0 t| ≤ B)
    (hκA : 0 ≤ κ * T.base.A0) :
    ∀ i ≤ n, |iteratedDerivWithin i (fun s ↦ -(1 / T.base.N0 ^ 2) * T.Om0 s) (Icc 0 τ) t| ≤
      |(-(1 / T.base.N0 ^ 2))| * (B + κ * T.base.A0 * ((n.factorial : ℝ) * 1 * D ^ n)) := by
  have hU : UniqueDiffOn ℝ (Icc 0 τ) := uniqueDiffOn_Icc hτ
  intro i hin
  rw [iteratedDerivWithin_const_mul ht hU _ ((hOm t ht).of_le (by exact_mod_cast le_top)), abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rcases i with _ | i
  · rw [iteratedDerivWithin_zero]
    have : 0 ≤ κ * T.base.A0 * ((n.factorial : ℝ) * 1 * D ^ n) := by positivity
    linarith
  · rw [base_time_rows_aux_Om0 T τ hτ hψ i t ht, abs_mul, abs_of_nonneg hκA]
    have hch := base_time_rows_aux_chain Real.sin Real.contDiff_sin i 1
      (fun l _ b ↦ (base_time_rows_aux_trig_bdd l b).1) T.ψ τ hτ hψ D t ht
      (fun l hl hli ↦ hDt l hl (by omega))
    have hfac : ((i).factorial : ℝ) ≤ (n.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hpow : D ^ i ≤ D ^ n := pow_le_pow_right₀ hD1 (by omega)
    have hDi : 0 ≤ D ^ i := by positivity
    have hmono : (i.factorial : ℝ) * 1 * D ^ i ≤ (n.factorial : ℝ) * 1 * D ^ n :=
      calc (i.factorial : ℝ) * 1 * D ^ i ≤ (n.factorial : ℝ) * 1 * D ^ i :=
            mul_le_mul_of_nonneg_right (by linarith) hDi
        _ ≤ (n.factorial : ℝ) * 1 * D ^ n := mul_le_mul_of_nonneg_left hpow (by positivity)
    have h2 : κ * T.base.A0 * |iteratedDerivWithin i (fun s ↦ Real.sin (T.ψ s)) (Icc 0 τ) t| ≤
        κ * T.base.A0 * ((n.factorial : ℝ) * 1 * D ^ n) :=
      mul_le_mul_of_nonneg_left (hch.trans hmono) hκA
    have hB0 : 0 ≤ B := (abs_nonneg _).trans hBt
    linarith

/-- The base rows of `TimeReg` one order up, from the stirrer bounds. -/
private theorem timeReg_succ_base (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T) (j : ℕ)
    (hctrl : ∀ j' ≤ j + 2, ∃ ψbar : ℝ, ∀ t ∈ Ico 0 T.Tstar,
      |iteratedDerivWithin j' T.ψ (Ici 0) t| ≤ ψbar) :
    ∀ j' ≤ j + 1, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.Tstar,
      Analysis.cnorm k (Designed.dtj j' (fun τ y ↦ if T.tIn 0 ≤ τ then T.θL 0 τ y else 0) t) ≤
        ENNReal.ofReal C ∧
      Analysis.cnorm k (Designed.dtj j' (fun τ y ↦ if T.tIn 0 ≤ τ then T.omL 0 τ y else 0) t) ≤
        ENNReal.ofReal C ∧
      ∀ i : Fin 2,
        Analysis.cnorm k (Designed.dtj j' (fun τ y ↦ if T.tIn 0 ≤ τ then T.uL 0 τ y i else 0) t) ≤
          ENNReal.ofReal C := by
  intro n hn k
  obtain ⟨hbdd, -, -, -⟩ := Tstar_le NStar Cg T hT
  have htlt := bg_coeff_smooth_aux_tlt NStar Cg T hT
  have ht00 : T.tIn 0 = 0 := (hT.state 1 le_rfl).1.t_zero
  obtain ⟨Ψ, _, hΨ⟩ : ∃ Ψ : ℝ, 0 ≤ Ψ ∧ ∀ l ≤ j + 2, ∀ t ∈ Ico 0 T.Tstar,
      |iteratedDerivWithin l T.ψ (Ici 0) t| ≤ Ψ := by
    refine timeReg_bgTimeData_aux_unif (j + 2)
      (fun l C ↦ ∀ t ∈ Ico 0 T.Tstar, |iteratedDerivWithin l T.ψ (Ici 0) t| ≤ C)
      (fun l C C' hCC' h t ht ↦ (h t ht).trans hCC') (fun l hl ↦ ?_)
    obtain ⟨ψbar, hψbar⟩ := hctrl l hl
    exact ⟨max ψbar 0, le_max_right _ _, fun t ht ↦ (hψbar t ht).trans (le_max_left _ _)⟩
  set D : ℝ := max Ψ 1
  have hD1 : 1 ≤ D := le_max_right _ _
  have hΨD : Ψ ≤ D := le_max_left _ _
  set B : ℝ := 3.3 * Real.sqrt (κ * T.base.A0)
  have hB := timeReg_zero_base_aux_Om0 NStar Cg T hT
  have hκA : 0 ≤ κ * T.base.A0 := by rw [hT.base.normalisation]; norm_num
  obtain ⟨r, hr⟩ := Pr.hχ.compact.isCompact.isBounded.subset_closedBall (0 : R2)
  obtain ⟨hQθ, hperθ, hvanθ⟩ :=
    base_time_rows_aux_shapes2 Pr.χ0 Pr.hχ.smooth r hr T.base.N0 Real.sin (Or.inl rfl)
  obtain ⟨hQΨ, hperΨ, hvanΨ⟩ :=
    base_time_rows_aux_shapes2 Pr.χ0 Pr.hχ.smooth r hr T.base.N0 Real.cos (Or.inr rfl)
  set Qθ : ℝ × R2 → ℝ := fun q : ℝ × R2 ↦
    Real.sin (T.base.N0 * (-Real.sin q.1 * q.2 0 + Real.cos q.1 * q.2 1)) *
      Pr.χ0 ((Real.cos q.1 * q.2 0 + Real.sin q.1 * q.2 1) • e 0 +
        (-Real.sin q.1 * q.2 0 + Real.cos q.1 * q.2 1) • e 1)
  set QΨ : ℝ × R2 → ℝ := fun q : ℝ × R2 ↦
    Real.cos (T.base.N0 * (-Real.sin q.1 * q.2 0 + Real.cos q.1 * q.2 1)) *
      Pr.χ0 ((Real.cos q.1 * q.2 0 + Real.sin q.1 * q.2 1) • e 0 +
        (-Real.sin q.1 * q.2 0 + Real.cos q.1 * q.2 1) • e 1)
  obtain ⟨R₀, hR₀s, hR₀p, hR₀v, hR₀id⟩ := timeReg_succ_base_aux_xiter r [0] QΨ hQΨ hperΨ hvanΨ
  obtain ⟨R₁, hR₁s, hR₁p, hR₁v, hR₁id⟩ := timeReg_succ_base_aux_xiter r [1] QΨ hQΨ hperΨ hvanΨ
  have hQu : ∀ i : Fin 2, ContDiff ℝ ∞ (fun q ↦ (-(e 0 : R2) i) * R₁ q + ((e 1 : R2) i) * R₀ q) ∧
      (∀ (n : ℤ) (b : ℝ) (x : R2),
        (fun q ↦ (-(e 0 : R2) i) * R₁ q + ((e 1 : R2) i) * R₀ q) (b + n * (2 * π), x) =
        (fun q ↦ (-(e 0 : R2) i) * R₁ q + ((e 1 : R2) i) * R₀ q) (b, x)) ∧
      (∀ (b : ℝ) (x : R2), r < ‖x‖ →
        (fun q ↦ (-(e 0 : R2) i) * R₁ q + ((e 1 : R2) i) * R₀ q) (b, x) = 0) :=
    fun i ↦ timeReg_succ_base_aux_comb r R₁ R₀ _ _ ⟨hR₁s, hR₁p, hR₁v⟩ ⟨hR₀s, hR₀p, hR₀v⟩
  set Qu : Fin 2 → ℝ × R2 → ℝ := fun i q ↦ (-(e 0 : R2) i) * R₁ q + ((e 1 : R2) i) * R₀ q
  obtain ⟨hSas, hSap, hSav⟩ :=
    timeReg_succ_base_aux_dir (Qu 1) (hQu 1).1 ((0 : ℝ), e 0) (hQu 1).2.1 r (hQu 1).2.2
  obtain ⟨hSbs, hSbp, hSbv⟩ :=
    timeReg_succ_base_aux_dir (Qu 0) (hQu 0).1 ((0 : ℝ), e 1) (hQu 0).2.1 r (hQu 0).2.2
  obtain ⟨hQωs, hQωp, hQωv⟩ :=
    timeReg_succ_base_aux_comb r (fun q ↦ fderiv ℝ (Qu 1) q ((0 : ℝ), e 0))
    (fun q ↦ fderiv ℝ (Qu 0) q ((0 : ℝ), e 1)) 1 (-1) ⟨hSas, hSap, hSav⟩ ⟨hSbs, hSbp, hSbv⟩
  set Qω : ℝ × R2 → ℝ := fun q ↦
      1 * fderiv ℝ (Qu 1) q ((0 : ℝ), e 0) + (-1) * fderiv ℝ (Qu 0) q ((0 : ℝ), e 1)
  have hθid : ∀ s, 0 ≤ s → ∀ y, T.θL 0 s y = T.base.Theta0 * Qθ (T.ψ s, y) := by
    intro s hs y
    rw [hT.base.theta0 s hs y, base_time_rows_aux_inner, base_time_rows_aux_rot]
    change _ = T.base.Theta0 * (Real.sin _ * Pr.χ0 _)
    ring
  have hΨid : ∀ s, 0 ≤ s → T.basePsi s = fun y ↦
      (-(1 / T.base.N0 ^ 2) * T.Om0 s) * QΨ (T.ψ s, y) := by
    intro s _; funext y
    change -(T.Om0 s / T.base.N0 ^ 2) * Real.cos (inner ℝ (T.xi 0 s) y) *
        Pr.χ0 (rot (-(T.ψ s)) y) = _
    rw [base_time_rows_aux_inner, base_time_rows_aux_rot]
    change _ = (-(1 / T.base.N0 ^ 2) * T.Om0 s) * (Real.cos _ * Pr.χ0 _)
    ring
  have hpdc : ∀ (c : ℝ) (G : R2 → ℝ), Differentiable ℝ G → ∀ (jj : Fin 2) (y : R2),
      pd jj (fun y' ↦ c * G y') y = c * pd jj G y := by
    intro c G hG jj y
    unfold pd
    rw [fderiv_const_mul (hG y)]
    rfl
  have hpdQ : ∀ (b : ℝ) (y : R2) (jj : Fin 2), pd jj (fun y' ↦ QΨ (b, y')) y =
      iteratedPartialDeriv [jj] (fun y' ↦ QΨ (b, y')) y :=
    fun b y jj ↦ rfl
  have huid : ∀ s, 0 ≤ s → ∀ y (i : Fin 2), T.uL 0 s y i =
      (-(1 / T.base.N0 ^ 2) * T.Om0 s) * Qu i (T.ψ s, y) := by
    intro s hs y i
    rw [hT.base.u0 s hs y, hΨid s hs]
    have hG : Differentiable ℝ (fun y' ↦ QΨ (T.ψ s, y')) :=
      (hQΨ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    simp only [perpGrad, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hpdc _ _ hG, hpdc _ _ hG, hpdQ, hpdQ, hR₀id, hR₁id]
    change _ = (-(1 / T.base.N0 ^ 2) * T.Om0 s) *
        ((-(e 0 : R2) i) * R₁ (T.ψ s, y) + ((e 1 : R2) i) * R₀ (T.ψ s, y))
    ring
  have hωid : ∀ s, 0 ≤ s → ∀ y, T.omL 0 s y = (-(1 / T.base.N0 ^ 2) * T.Om0 s) * Qω (T.ψ s, y) := by
    intro s hs y
    rw [hT.base.om0 s hs y]
    have hu : ∀ i : Fin 2, (fun y' ↦ T.uL 0 s y' i) = fun y' ↦
        (-(1 / T.base.N0 ^ 2) * T.Om0 s) * Qu i (T.ψ s, y') :=
      fun i ↦ funext fun y' ↦ huid s hs y' i
    have hG : ∀ i : Fin 2, Differentiable ℝ (fun y' ↦ Qu i (T.ψ s, y')) :=
      fun i ↦ ((hQu i).1.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    unfold curl2
    rw [hu 1, hu 0, hpdc _ _ (hG 1), hpdc _ _ (hG 0),
      base_time_rows_aux_pd (Qu 1) (hQu 1).1, base_time_rows_aux_pd (Qu 0) (hQu 0).1]
    change _ = (-(1 / T.base.N0 ^ 2) * T.Om0 s) * (1 * fderiv ℝ (Qu 1) (T.ψ s, y) ((0 : ℝ), e 0) +
      (-1) * fderiv ℝ (Qu 0) (T.ψ s, y) ((0 : ℝ), e 1))
    ring
  choose Cθq hCθq0 hCθq hCθs using fun (i : ℕ) (w : List (Fin 2)) ↦
      timeReg_succ_base_aux_Qbound Qθ hQθ hperθ r hvanθ i w
  choose Cuq hCuq0 hCuq hCus using fun (ii : Fin 2) (i : ℕ) (w : List (Fin 2)) ↦
    timeReg_succ_base_aux_Qbound (Qu ii) (hQu ii).1 (hQu ii).2.1 r (hQu ii).2.2 i w
  choose Cωq hCωq0 hCωq hCωs using fun (i : ℕ) (w : List (Fin 2)) ↦
      timeReg_succ_base_aux_Qbound Qω hQωs hQωp r hQωv i w
  set Wk : Finset (List (Fin 2)) := (Finset.range (k + 1)).biUnion
    (fun l ↦ (Finset.univ : Finset (Fin l → Fin 2)).image (fun v ↦ List.ofFn v)) with hWk
  have hWmem : ∀ w : List (Fin 2), w.length ≤ k → w ∈ Wk := by
    intro w hw
    simp only [hWk, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
        Finset.mem_univ, true_and]
    exact ⟨w.length, by omega, w.get, List.ofFn_get w⟩
  set Cθ : ℝ := ∑ w ∈ Wk, ∑ i ∈ Finset.range (n + 1), Cθq i w
  set Cu : Fin 2 → ℝ := fun ii ↦ ∑ w ∈ Wk, ∑ i ∈ Finset.range (n + 1), Cuq ii i w
  set Cω : ℝ := ∑ w ∈ Wk, ∑ i ∈ Finset.range (n + 1), Cωq i w
  have hsingle : ∀ (c : ℕ → List (Fin 2) → ℝ), (∀ i w, 0 ≤ c i w) → ∀ w, w.length ≤ k → ∀ i ≤ n,
      c i w ≤ ∑ w' ∈ Wk, ∑ i' ∈ Finset.range (n + 1), c i' w' := by
    intro c hc w hw i hi
    have h1 : c i w ≤ ∑ i' ∈ Finset.range (n + 1), c i' w :=
      Finset.single_le_sum (f := fun i' ↦ c i' w) (fun i' _ ↦ hc i' w)
        (Finset.mem_range.2 (by omega))
    exact h1.trans (Finset.single_le_sum (f := fun w' ↦ ∑ i' ∈ Finset.range (n + 1), c i' w')
      (fun w' _ ↦ Finset.sum_nonneg (fun i' _ ↦ hc i' w')) (hWmem w hw))
  have hCθ0 : 0 ≤ Cθ := Finset.sum_nonneg (fun w _ ↦ Finset.sum_nonneg (fun i _ ↦ hCθq0 i w))
  have hCu0 : ∀ ii, 0 ≤ Cu ii :=
    fun ii ↦ Finset.sum_nonneg (fun w _ ↦ Finset.sum_nonneg (fun i _ ↦ hCuq0 ii i w))
  have hCω0 : 0 ≤ Cω := Finset.sum_nonneg (fun w _ ↦ Finset.sum_nonneg (fun i _ ↦ hCωq0 i w))
  set Fθ : ℝ := |T.base.Theta0| with hFθ
  set Fu : ℝ := |(-(1 / T.base.N0 ^ 2))| * (B + κ * T.base.A0 * ((n.factorial : ℝ) * 1 * D ^ n))
  have hFθ0 : 0 ≤ Fθ := abs_nonneg _
  have hFu0 : 0 ≤ Fu := by positivity
  set Tθ : ℝ := 2 ^ n * Fθ * ((n.factorial : ℝ) * Cθ * D ^ n)
  set Tu : Fin 2 → ℝ := fun ii ↦ 2 ^ n * Fu * ((n.factorial : ℝ) * Cu ii * D ^ n)
  set Tω : ℝ := 2 ^ n * Fu * ((n.factorial : ℝ) * Cω * D ^ n)
  have hTθ0 : 0 ≤ Tθ := by positivity
  have hTu0 : ∀ ii, 0 ≤ Tu ii := fun ii ↦ by have := hCu0 ii; positivity
  have hTω0 : 0 ≤ Tω := by positivity
  have h0 := hTu0 0; have h1 := hTu0 1
  have hsumθ : Tθ ≤ Tθ + Tu 0 + Tu 1 + Tω := by linarith
  have hsumω : Tω ≤ Tθ + Tu 0 + Tu 1 + Tω := by linarith
  have hsumu : ∀ ii : Fin 2, Tu ii ≤ Tθ + Tu 0 + Tu 1 + Tω := by
    intro ii
    rcases Fin.eq_zero_or_eq_succ ii with h | ⟨j', h⟩
    · rw [h]; linarith
    · have hj' : j' = 0 := Fin.eq_zero j'
      have h1' : ii = 1 := by rw [h, hj']; rfl
      rw [h1']; linarith
  refine ⟨Tθ + Tu 0 + Tu 1 + Tω, by positivity, fun t ht ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, t < T.t k₀ := by
    have := ht.2; unfold TowerData.Tstar at this; exact (lt_ciSup_iff hbdd).1 this
  set τ₁ : ℝ := T.t k₀
  have hτ₁T : τ₁ < T.Tstar := lt_of_lt_of_le (htlt k₀) (le_ciSup hbdd (k₀ + 1))
  have hτ0 : 0 < τ₁ := lt_of_le_of_lt ht.1 hk₀
  have htI : t ∈ Icc 0 τ₁ := ⟨ht.1, hk₀.le⟩
  have hψ := bg_coeff_smooth_aux_psi_smooth NStar Cg T hT τ₁ hτ₁T
  have hOm := base_time_rows_aux_Om0_smooth T τ₁ hτ0 hψ
  have hDt : ∀ i, 1 ≤ i → i ≤ n → |iteratedDerivWithin i T.ψ (Icc 0 τ₁) t| ≤ D ^ i := by
    intro i hi hin
    rw [Analysis.iteratedDerivWithin_Icc_eq_Ici T.ψ τ₁ t hk₀ i]
    exact ((hΨ i (by omega) t ht).trans hΨD).trans (le_self_pow₀ hD1 (by omega))
  have hfθ : ContDiffOn ℝ ∞ (fun _ : ℝ ↦ T.base.Theta0) (Icc 0 τ₁) := contDiffOn_const
  have hFθb : ∀ i ≤ n, |iteratedDerivWithin i (fun _ : ℝ ↦ T.base.Theta0) (Icc 0 τ₁) t| ≤ Fθ := by
    intro i _
    rcases i with _ | i
    · simp [iteratedDerivWithin_zero, hFθ]
    · rw [iteratedDerivWithin_succ']
      have h0 : derivWithin (fun _ : ℝ ↦ T.base.Theta0) (Icc 0 τ₁) = fun _ ↦ (0 : ℝ) :=
        derivWithin_const (Icc 0 τ₁) T.base.Theta0
      rw [h0]
      unfold iteratedDerivWithin
      rw [iteratedFDerivWithin_fun_zero]
      simp [hFθ]
  have hfu : ContDiffOn ℝ ∞ (fun s ↦ -(1 / T.base.N0 ^ 2) * T.Om0 s) (Icc 0 τ₁) :=
    contDiffOn_const.mul hOm
  have hFub := timeReg_succ_base_aux_Fu T τ₁ t hτ0 htI hψ hOm n D hD1 hDt B (hB t ht) hκA
  have hrow := base_time_rows_aux_rowG T ht00 τ₁ t ht.1 hk₀ hψ n k D hD1 hDt
  have hlift : ∀ {g : ℝ → ℝ} {b : ℝ}, 0 ≤ b →
      (∀ i ≤ n, |iteratedDerivWithin i g (Icc 0 τ₁) t| ≤ b) →
      ∀ i ≤ n, |iteratedDerivWithin i g (Icc 0 τ₁) t| ≤ b * D ^ i :=
    fun hb h i hi ↦ (h i hi).trans (le_mul_of_one_le_right hb (one_le_pow₀ hD1))
  refine ⟨?_, ?_, fun ii ↦ ?_⟩
  · exact (hrow (fun s y ↦ T.θL 0 s y) (fun _ ↦ T.base.Theta0) Qθ hQθ Cθq Cθ Fθ hCθ0 hFθ0
      (hsingle Cθq hCθq0) hCθq (hCθs 0) hfθ (hlift hFθ0 hFθb) hθid).trans
      (ENNReal.ofReal_le_ofReal hsumθ)
  · exact (hrow (fun s y ↦ T.omL 0 s y) (fun s ↦ -(1 / T.base.N0 ^ 2) * T.Om0 s) Qω hQωs Cωq
        Cω Fu hCω0 hFu0
      (hsingle Cωq hCωq0) hCωq (hCωs 0) hfu (hlift hFu0 hFub) hωid).trans
      (ENNReal.ofReal_le_ofReal hsumω)
  · exact (hrow (fun s y ↦ T.uL 0 s y ii) (fun s ↦ -(1 / T.base.N0 ^ 2) * T.Om0 s) (Qu ii)
        (hQu ii).1 (Cuq ii) (Cu ii) Fu
      (hCu0 ii) hFu0 (hsingle (Cuq ii) (hCuq0 ii)) (hCuq ii) (hCus ii 0) hfu (hlift hFu0 hFub)
      (fun s hs y ↦ huid s hs y ii)).trans (ENNReal.ofReal_le_ofReal (hsumu ii))

/-- The reduced structure one order up. -/
private theorem timeReg_succ_reduced (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (hNreg : ∀ β : ℝ, 0 < β → NthrReg Pr Cg β ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (j : ℕ)
    (hsites : LayersStructGauge Cg T (j + 1)) :
    ReducedStruct T (j + 2) := by
  exact reduced_of_fan T (j + 2) (fan_induction NStar Cg hNuni hNreg T hT (j + 1) hsites)

/-- The step of the time induction: `TimeReg` at `j` gives `TimeReg` at `j + 1`. -/
theorem timeReg_succ (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (hNrate : ∀ β : ℝ, 0 < β → Layer.NthrRates Pr β (Cg β) ≤ NStar β)
    (hNreg : ∀ β : ℝ, 0 < β → NthrReg Pr Cg β ≤ NStar β)
    (hSS : Layer.StructuredShearTimeRows Pr)
    (hNss : ∀ β : ℝ, 0 < β → Layer.NthrSS Pr hSS β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (j : ℕ) (hj : TimeReg Cg T j) :
    TimeReg Cg T (j + 1) := by
  have hctrl := timeReg_succ_control NStar Cg T hT j hj
  have hbase := timeReg_succ_base NStar Cg T hT j hctrl
  have hΨex : ∃ Ψ : ℝ, 1 ≤ Ψ ∧ ∀ j' ≤ (j + 1) + 1, ∀ t ∈ Ico 0 T.Tstar,
      |iteratedDerivWithin j' T.ψ (Ici 0) t| ≤ Ψ := by
    classical
    choose! ψb hψb using hctrl
    refine ⟨max 1 ((Finset.range (j + 3)).sup' ⟨0, by simp⟩ ψb), le_max_left _ _,
        fun j' hj' t ht ↦ ?_⟩
    have h1 := hψb j' (by omega) t ht
    have h2 : ψb j' ≤ (Finset.range (j + 3)).sup' ⟨0, by simp⟩ ψb :=
      Finset.le_sup' ψb (Finset.mem_range.2 (by omega))
    exact h1.trans (h2.trans (le_max_right _ _))
  obtain ⟨Ψ, hΨ1, hctrlΨ⟩ := hΨex
  have hfan : FanBounds T (j + 1) := fan_induction NStar Cg hNuni hNreg T hT j hj.layers_struct
  have hgen : T.GenRows (j + 1) := genRows_of_fan NStar Cg T hT (j + 1) hfan
  have hLSG : LayersStructGauge Cg T (j + 1) := layersStructGauge_of_genRows NStar Cg hNuni hNrate
    hNreg hSS hNss T hT (j + 1) Ψ hΨ1 hctrlΨ hgen
  refine ⟨hctrl, hbase, ?_, hLSG, timeReg_succ_reduced NStar Cg hNuni hNreg T hT j hLSG⟩
  intro m hm
  obtain ⟨_, -, hstruct⟩ := hLSG
  obtain ⟨L, Ls, -, -, -, hrows⟩ := hstruct m hm
  exact timeReg_plain_of_struct NStar Cg hNuni T hT (j + 1) m hm L Ls hrows

/-- The time induction: `TimeReg` holds at every order. -/
theorem timeReg_all (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (hNrate : ∀ β : ℝ, 0 < β → Layer.NthrRates Pr β (Cg β) ≤ NStar β)
    (hNreg : ∀ β : ℝ, 0 < β → NthrReg Pr Cg β ≤ NStar β)
    (hSS : Layer.StructuredShearTimeRows Pr)
    (hNss : ∀ β : ℝ, 0 < β → Layer.NthrSS Pr hSS β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) :
    ∀ j : ℕ, TimeReg Cg T j := by
  intro j
  induction j with
  | zero => exact timeReg_zero NStar Cg hNuni hNrate hNreg hSS hNss T hT
  | succ j ih => exact timeReg_succ NStar Cg hNuni hNrate hNreg hSS hNss T hT j ih

end SolutionConstruction
end BoussinesqBlowup
