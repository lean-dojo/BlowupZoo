/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.StageStep.NextStage.Statement.Landing

public import EulerBlowup.StageStep.NextStage.FreeWindow.Bands

/-!
# The child in the free window

From the linear system for `growth` and `whatD` with the coefficient band and the sweep of `childZ`
from `-1` to `1`, `childR_window_gain_box` bounds the gain at the manoeuvre start. This gives the
window rows (`childR_window_rows`): the child rate stays within `[0.9967, 1.0032] sigmaFlat k` and
every kinematic recipe has bounded positive coefficients. The box in which the manoeuvre starts
follows (`childR_window_box`). The sweep and coefficient bands are in
`EulerBlowup.StageStep.NextStage.FreeWindow.Bands`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower
open BoussinesqBlowup.Layer
section Chain
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)

/-- The gain box at the manoeuvre start: from the linear system for `growth` and `whatD` with the
coefficient band and the sweep of `childZ` from `-1` to `1`, `log growth ≥ 0.634 √(rho k)`, the
ratio `whatD / growth` lies in `[0.9, 1.5]`, and it is within `1/50` of `√2`. -/
theorem childR_window_gain_box {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T T' : TowerData g κc Pr) (k : ℕ)
    (hκ : 0 < κc)
    (hρ10 : (1e10 : ℝ) ≤ T.pl.rho k) (hAk1 : 0 < T.pl.Aflat (k - 1))
    (hlay : T'.pl.Aflat k = T.pl.Aflat k ∧ T'.pl.sigmaFlat k = T.pl.sigmaFlat k ∧
      T'.pl.Aflat (k - 1) = T.pl.Aflat (k - 1) ∧ T'.pl.sigmaFlat (k - 1) = T.pl.sigmaFlat (k - 1))
    (hσk : 0 < T'.pl.sigmaFlat k) (ht0D : T.pl.t k < T'.pl.manStart (k + 1))
    (σ : ℝ) (ac bc : ℝ → ℝ)
    (hkin : ContinuousOn (T'.pl.growth (k + 1)) (Icc (T.pl.t k) (T'.pl.manStart (k + 1))) ∧
      ContinuousOn (T'.pl.whatD (k + 1)) (Icc (T.pl.t k) (T'.pl.manStart (k + 1))) ∧
      (∀ t' ∈ Ioo (T.pl.t k) (T'.pl.manStart (k + 1)),
        HasDerivAt (T'.pl.growth (k + 1)) (σ * ac t' * T'.pl.whatD (k + 1) t') t' ∧
        HasDerivAt (T'.pl.whatD (k + 1)) (σ * bc t' * T'.pl.growth (k + 1) t') t') ∧
      T'.pl.growth (k + 1) (T.pl.t k) = 1 ∧ T'.pl.whatD (k + 1) (T.pl.t k) = 0)
    (hZc : ContinuousOn (T'.pl.childZ k) (Icc (T.pl.t k) (T'.pl.manStart (k + 1))))
    (hζ : ∃ ζ : ℝ → ℝ, (∀ t ∈ Ioo (T.pl.t k) (T'.pl.manStart (k + 1)),
      HasDerivAt (T'.pl.childZ k) (ζ t) t) ∧
      (∀ t ∈ Ioo (T.pl.t k) (T'.pl.manStart (k + 1)), 2.0987 * T.pl.sigmaFlat (k - 1) ≤ ζ t ∧
        ζ t ≤ 2.6664 * T.pl.sigmaFlat (k - 1)))
    (hZ0 : T'.pl.childZ k (T.pl.t k) = -1) (hZ1 : T'.pl.childZ k (T'.pl.manStart (k + 1)) = 1)
    (hcoef : ∀ t ∈ Ioo (T.pl.t k) (T'.pl.manStart (k + 1)),
      (1 - 1 / 1000) * T'.pl.sigmaFlat k ≤ σ * ac t * (1 + T'.pl.childZ k t ^ 2) ∧
      σ * ac t * (1 + T'.pl.childZ k t ^ 2) ≤ (1 + 3 / 200) * T'.pl.sigmaFlat k ∧
      (1 - 1 / 125) * T'.pl.sigmaFlat k ≤ σ * bc t ∧
      σ * bc t ≤ (1 + 1 / 1000) * T'.pl.sigmaFlat k) :
    (0.634 * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log (T'.pl.growth (k + 1) (T'.pl.manStart (k + 1))) ∧
      0 < T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ∧
      0.9 ≤ T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
        (T'.pl.manStart (k + 1)) ∧
      T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
        (T'.pl.manStart (k + 1)) ≤ 1.5) ∧
    (0 ≤ T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) ∧
      |T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1) (T'.pl.manStart (k + 1))
          - Real.sqrt 2| ≤ 1 / 50) := by
  obtain ⟨hGc, hWc, hODE, hG0, hW0⟩ := hkin
  obtain ⟨ζ, hζd, hband⟩ := hζ
  have hρpos : 0 < T.pl.rho k := lt_of_lt_of_le (by norm_num) hρ10
  have hsρ : 0 < Real.sqrt (T.pl.rho k) := Real.sqrt_pos.2 hρpos
  have hsqσ : ∀ i, T'.pl.sigmaFlat i = Real.sqrt κc * Real.sqrt (T'.pl.Aflat i) :=
    fun i ↦ Real.sqrt_mul hκ.le _
  have hσk_eq : T'.pl.sigmaFlat k = T'.pl.sigmaFlat (k - 1) * Real.sqrt (T.pl.rho k) := by
    have hA' : 0 ≤ T'.pl.Aflat (k - 1) := by rw [hlay.2.2.1]; exact hAk1.le
    rw [hsqσ, hsqσ, mul_assoc, ← Real.sqrt_mul hA']
    congr 2
    rw [hlay.1, hlay.2.2.1]
    unfold Tower.TowerData.rho
    field_simp
  have hband' : ∀ t ∈ Ioo (T.pl.t k) (T'.pl.manStart (k + 1)),
      2.0987 / Real.sqrt (T.pl.rho k) * T'.pl.sigmaFlat k ≤ ζ t ∧
      ζ t ≤ 2.6664 / Real.sqrt (T.pl.rho k) * T'.pl.sigmaFlat k := by
    intro t ht
    obtain ⟨h1, h2⟩ := hband t ht
    rw [hσk_eq, hlay.2.2.2]
    constructor
    · rw [show 2.0987 / Real.sqrt (T.pl.rho k) * (T.pl.sigmaFlat (k - 1) * Real.sqrt (T.pl.rho k)) =
        2.0987 * T.pl.sigmaFlat (k - 1) by field_simp]
      exact h1
    · rw [show 2.6664 / Real.sqrt (T.pl.rho k) * (T.pl.sigmaFlat (k - 1) * Real.sqrt (T.pl.rho k)) =
        2.6664 * T.pl.sigmaFlat (k - 1) by field_simp]
      exact h2
  have hωm : 0 < 2.0987 / Real.sqrt (T.pl.rho k) := div_pos (by norm_num) hsρ
  have hωp : 2.6664 / Real.sqrt (T.pl.rho k) * Real.sqrt (T.pl.rho k) ≤ 2.68 := by
    rw [div_mul_cancel₀ _ hsρ.ne']; norm_num
  have hfeed : ∀ t ∈ Ioo (T.pl.t k) (T'.pl.manStart (k + 1)),
      (1 - 1 / 1000) * T'.pl.sigmaFlat k ≤ σ * ac t * (1 + T'.pl.childZ k t ^ 2) ∧
      σ * ac t * (1 + T'.pl.childZ k t ^ 2) ≤ (1 + 3 / 200) * T'.pl.sigmaFlat k :=
    fun t ht ↦ ⟨(hcoef t ht).1, (hcoef t ht).2.1⟩
  have htorque : ∀ t ∈ Ioo (T.pl.t k) (T'.pl.manStart (k + 1)),
      (1 - 1 / 125) * T'.pl.sigmaFlat k ≤ σ * bc t ∧
      σ * bc t ≤ (1 + 1 / 1000) * T'.pl.sigmaFlat k :=
    fun t ht ↦ ⟨(hcoef t ht).2.2.1, (hcoef t ht).2.2.2⟩
  have hdG : ∀ t ∈ Ioo (T.pl.t k) (T'.pl.manStart (k + 1)),
      HasDerivAt (T'.pl.growth (k + 1)) ((σ * ac t) * T'.pl.whatD (k + 1) t) t :=
        fun t ht ↦ (hODE t ht).1
  have hdW : ∀ t ∈ Ioo (T.pl.t k) (T'.pl.manStart (k + 1)),
      HasDerivAt (T'.pl.whatD (k + 1)) ((σ * bc t) * T'.pl.growth (k + 1) t) t :=
        fun t ht ↦ (hODE t ht).2
  refine ⟨?_, ?_⟩
  · exact Tower.window_gain_lower_of_bands (T'.pl.growth (k + 1)) (T'.pl.whatD (k + 1))
        (T'.pl.childZ k)
      (fun t ↦ σ * ac t) (fun t ↦ σ * bc t) ζ (T.pl.t k) (T'.pl.manStart (k + 1))
        (T'.pl.sigmaFlat k) (T.pl.rho k)
      (2.0987 / Real.sqrt (T.pl.rho k)) (2.6664 / Real.sqrt (T.pl.rho k)) (1 / 1000) (3 / 200)
        (1 / 125) (1 / 1000)
      hσk ht0D hρ10 hGc hWc hZc hζd hdG hdW hband' hfeed htorque hωm hωp
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩
      hZ0 hZ1 hG0 hW0
  · obtain ⟨-, hW, hrat⟩ :=
      Tower.chain_drive_window_aux_exit_abstract (T'.pl.growth (k + 1)) (T'.pl.whatD (k + 1))
          (T'.pl.childZ k)
      (fun t ↦ σ * ac t) (fun t ↦ σ * bc t) ζ (T.pl.t k) (T'.pl.manStart (k + 1))
        (T'.pl.sigmaFlat k) (T.pl.rho k)
      (2.0987 / Real.sqrt (T.pl.rho k)) (2.6664 / Real.sqrt (T.pl.rho k)) (1 / 1000) (3 / 200)
        (1 / 125) (1 / 1000)
      hσk ht0D hρ10 hGc hWc hZc hζd hdG hdW hband' hfeed htorque hωm hωp
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩
      hZ0 hZ1 hG0 hW0
    exact ⟨hW, hrat⟩

/-- Numerical facts: `exp 0.0064 ≤ 1 / 0.9936` and `exp (10⁻⁶) ≤ 1 / (1 - 10⁻⁶)`. -/
private theorem childR_window_rows_aux_exp : Real.exp 0.0064 ≤ 1 / 0.9936 ∧ Real.exp (1e-6 : ℝ) ≤
    1 / (1 - 1e-6) := by
  have key : ∀ x : ℝ, x < 1 → Real.exp x ≤ 1 / (1 - x) := by
    intro x hx
    have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    rw [le_div_iff₀ (by linarith)]
    nlinarith [Real.exp_pos x, mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le]
  refine ⟨?_, key _ (by norm_num)⟩
  have := key 0.0064 (by norm_num); norm_num at this ⊢; exact this

/-- Bounds on the child rate `σ` from the amplitude bands: `σ` is within `[0.9936, 1.006]` of
`S / ψ0` and within `[√0.9936, 1.0032]` of `√(κ Ak)`. -/
private theorem childR_window_rows_aux_sigma {κ A4 Ak Ams σ S ψ0 : ℝ} (hκ : 0 < κ)
    (hAk : 0 < Ak) (hψ : 0 < ψ0)
    (hσ : σ = Real.sqrt (κ * A4)) (hS : S = ψ0 * Real.sqrt (κ * Ams))
    (hAf4 : |A4 / Ak - 1| ≤ 6.4e-3) (hAlo : Real.exp (-(1e-6 : ℝ)) * Ak ≤ Ams)
    (hAhi : Ams ≤ Real.exp 0.0064 * Ak) :
    0.9936 * (S / ψ0) ≤ σ ∧ σ ≤ 1.006 * (S / ψ0) ∧
      Real.sqrt 0.9936 * Real.sqrt (κ * Ak) ≤ σ ∧ σ ≤ 1.0032 * Real.sqrt (κ * Ak) ∧ 0 < σ := by
  obtain ⟨he1, he2⟩ := childR_window_rows_aux_exp
  have hq := abs_le.1 hAf4
  have hlo : 0.9936 * Ak ≤ A4 := by
    have := hq.1; rw [le_sub_iff_add_le, le_div_iff₀ hAk] at this; linarith
  have hhi : A4 ≤ 1.0064 * Ak := by
    have := hq.2; rw [sub_le_iff_le_add, div_le_iff₀ hAk] at this; linarith
  have hSψ : S / ψ0 = Real.sqrt (κ * Ams) := by rw [hS]; field_simp
  have hAms_hi : Ams ≤ Ak / 0.9936 :=
    hAhi.trans (by rw [div_eq_mul_one_div, mul_comm]; exact mul_le_mul_of_nonneg_left he1 hAk.le)
  have e3 : 0.9936 * (κ * Ak) ≤ κ * A4 :=
    calc 0.9936 * (κ * Ak) = κ * (0.9936 * Ak) := by ring
      _ ≤ κ * A4 := mul_le_mul_of_nonneg_left hlo hκ.le
  have e4 : κ * A4 ≤ 1.0064 * (κ * Ak) :=
    calc κ * A4 ≤ κ * (1.0064 * Ak) := mul_le_mul_of_nonneg_left hhi hκ.le
      _ = 1.0064 * (κ * Ak) := by ring
  have hAk_hi : Ak ≤ Ams / (1 - 1e-6) := by
    have h1 : Ak = Real.exp (1e-6 : ℝ) * (Real.exp (-(1e-6 : ℝ)) * Ak) := by cas
    rw [h1, div_eq_mul_one_div, mul_comm Ams]
    exact mul_le_mul he2 hAlo (by positivity) (by positivity)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hSψ, hσ, show 0.9936 * Real.sqrt (κ * Ams) = Real.sqrt (0.9936 ^ 2 * (κ * Ams)) by
      rw [Real.sqrt_mul (show (0 : ℝ) ≤ 0.9936 ^ 2 by norm_num) (κ * Ams),
          Real.sqrt_sq (show (0 : ℝ) ≤ 0.9936 by norm_num)]]
    apply Real.sqrt_le_sqrt
    calc 0.9936 ^ 2 * (κ * Ams) ≤ 0.9936 ^ 2 * (κ * (Ak / 0.9936)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAms_hi hκ.le) (by norm_num)
      _ = 0.9936 * (κ * Ak) := by ring
      _ ≤ κ * A4 := e3
  · rw [hSψ, hσ, show 1.006 * Real.sqrt (κ * Ams) = Real.sqrt (1.006 ^ 2 * (κ * Ams)) by
      rw [Real.sqrt_mul (show (0 : ℝ) ≤ 1.006 ^ 2 by norm_num) (κ * Ams),
          Real.sqrt_sq (show (0 : ℝ) ≤ 1.006 by norm_num)]]
    apply Real.sqrt_le_sqrt
    have h3 : A4 ≤ 1.0064 * (Ams / (1 - 1e-6)) :=
      hhi.trans (mul_le_mul_of_nonneg_left hAk_hi (by norm_num))
    have h4 : 1.0064 * (Ams / (1 - 1e-6)) ≤ 1.006 ^ 2 * Ams := by
      have hAms0 : 0 ≤ Ams := (lt_of_lt_of_le (mul_pos (Real.exp_pos _) hAk) hAlo).le
      calc 1.0064 * (Ams / (1 - 1e-6)) = (1.0064 / (1 - 1e-6)) * Ams := by ring
        _ ≤ 1.006 ^ 2 * Ams := mul_le_mul_of_nonneg_right (by norm_num) hAms0
    calc κ * A4 ≤ κ * (1.006 ^ 2 * Ams) := mul_le_mul_of_nonneg_left (h3.trans h4) hκ.le
      _ = 1.006 ^ 2 * (κ * Ams) := by ring
  · rw [hσ, ← Real.sqrt_mul (show (0 : ℝ) ≤ 0.9936 by norm_num) (κ * Ak)]
    exact Real.sqrt_le_sqrt e3
  · rw [hσ, show 1.0032 * Real.sqrt (κ * Ak) = Real.sqrt (1.0032 ^ 2 * (κ * Ak)) by
      rw [Real.sqrt_mul (show (0 : ℝ) ≤ 1.0032 ^ 2 by norm_num) (κ * Ak),
          Real.sqrt_sq (show (0 : ℝ) ≤ 1.0032 by norm_num)]]
    exact Real.sqrt_le_sqrt (e4.trans
        (mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hκ.le hAk.le)))
  · rw [hσ]; exact Real.sqrt_pos.2 (mul_pos hκ (by linarith))

/-- A continuous nondecreasing `Z` from `-1` to `1` on `[a, b]` satisfies `Z² ≤ 1` there. -/
private theorem childR_window_rows_aux_z (Z ζ : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hc : ContinuousOn Z (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt Z (ζ t) t) (hpos : ∀ t ∈ Ioo a b, 0 ≤ ζ t) (h0 : Z a = -1)
    (h1 : Z b = 1) :
    ∀ t ∈ Icc a b, Z t ^ 2 ≤ 1 := by
  have hmono : MonotoneOn Z (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hc ?_ ?_
    · rw [interior_Icc]; exact fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro t ht; rw [(hd t ht).deriv]; exact hpos t ht
  intro t ht
  have hlo : -1 ≤ Z t := by rw [← h0]; exact hmono (left_mem_Icc.2 hab.le) ht ht.1
  have hhi : Z t ≤ 1 := by rw [← h1]; exact hmono ht (right_mem_Icc.2 hab.le) ht.2
  nlinarith

/-- A lower bound on an open interval extends to the closed interval for a continuous function. -/
private theorem childR_window_rows_aux_closure (f : ℝ → ℝ) (a b c : ℝ) (hab : a < b)
    (hf : ContinuousOn f (Icc a b))
    (h : ∀ t ∈ Ioo a b, c ≤ f t) : ∀ t ∈ Icc a b, c ≤ f t := by
  have hcl : IsClosed (Icc a b ∩ f ⁻¹' Ici c) :=
    hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hsub : Ioo a b ⊆ Icc a b ∩ f ⁻¹' Ici c := fun t ht ↦ ⟨Ioo_subset_Icc_self ht, h t ht⟩
  have hcs := closure_minimal hsub hcl
  rw [closure_Ioo hab.ne] at hcs
  exact fun t ht ↦ (hcs ht).2

/-- An upper bound on an open interval extends to the closed interval for a continuous function. -/
private theorem childR_window_rows_aux_closure' (f : ℝ → ℝ) (a b c : ℝ) (hab : a < b)
    (hf : ContinuousOn f (Icc a b))
    (h : ∀ t ∈ Ioo a b, f t ≤ c) : ∀ t ∈ Icc a b, f t ≤ c := by
  have h' := childR_window_rows_aux_closure (fun t ↦ -f t) a b (-c) hab hf.neg
      (fun t ht ↦ by simpa using h t ht)
  exact fun t ht ↦ by have := h' t ht; linarith

/-- The recipe coefficients `ac`, `bc` are continuous on the life of the background when `mu` is. -/
theorem childR_window_rows_aux_cont {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Tr : TowerData g κc Pr)
    (hκ : 0 < κc) (m : ℕ) (τ' : ℝ)
    (R : Layer.NodeRecipeKin κc (Tr.pl.P m).M (Tr.nbg m τ')) (hK : Tr.IsKinOnRing m τ' R)
    (hxiN : ContinuousOn (Tr.pl.xiN m) (Icc (Tr.pl.tIn m) τ'))
    (hxiN0 : ∀ t ∈ Icc (Tr.pl.tIn m) τ', Tr.pl.xiN m t ≠ 0)
    (hG : ContinuousOn (fun t ↦ (Tr.nbg m τ').G t) (Icc (Tr.pl.tIn m) τ'))
    (hκC : ContinuousOn (Tr.nbg m τ').kappaC (Icc (Tr.pl.tIn m) τ'))
    (hμ : ContinuousOn (Tr.nbg m τ').mu (Icc (Tr.pl.tIn m) τ')) :
    ContinuousOn R.ac (Icc (Tr.nbg m τ').tIn (Tr.nbg m τ').τ) ∧
    ContinuousOn R.bc (Icc (Tr.nbg m τ').tIn (Tr.nbg m τ').τ) := by
  change ContinuousOn R.ac (Icc (Tr.pl.tIn m) τ') ∧ ContinuousOn R.bc (Icc (Tr.pl.tIn m) τ')
  have hcoef := fun t (ht : t ∈ Icc (Tr.pl.tIn m) τ') ↦
      childR_coeff_band_aux_coef Tr hκ m τ' t R hK ht
  have himu : ContinuousOn (Tr.nbg m τ').imu (Icc (Tr.pl.tIn m) τ') := fun t _ ↦
    (Layer.Rtil_prop_aux_imu (Tr.nbg m τ') hμ t).continuousWithinAt
  have hexp : ContinuousOn (fun t ↦ Real.exp ((Tr.nbg m τ').imu t)) (Icc (Tr.pl.tIn m) τ') :=
    Real.continuous_exp.comp_continuousOn himu
  have hexpn : ContinuousOn (fun t ↦ Real.exp (-(Tr.nbg m τ').imu t)) (Icc (Tr.pl.tIn m) τ') :=
    Real.continuous_exp.comp_continuousOn himu.neg
  have hx0 : ContinuousOn (fun t ↦ Tr.pl.xiN m t 0) (Icc (Tr.pl.tIn m) τ') :=
    (continuous_apply 0).comp_continuousOn ((PiLp.continuous_ofLp 2 _).comp_continuousOn hxiN)
  have hperp : ContinuousOn (fun t ↦ perp (Tr.pl.xiN m t)) (Icc (Tr.pl.tIn m) τ') :=
    Tower.frame2D_facts_aux_perp_continuous.comp_continuousOn hxiN
  have hinner : ContinuousOn (fun t ↦ inner ℝ (perp (Tr.pl.xiN m t)) ((Tr.nbg m τ').G t))
      (Icc (Tr.pl.tIn m) τ') := hperp.inner hG
  refine ⟨?_, ?_⟩
  · by_cases hA : (Tr.nbg m τ').Aflat = 0
    · refine (continuousOn_const (c := (0 : ℝ))).congr (fun t ht ↦ ?_)
      rw [(hcoef t ht).2.2, hA, mul_zero, div_zero, zero_mul]
    · have hden : ContinuousOn (fun t ↦ ‖Tr.pl.xiN m t‖ ^ 2 * (Tr.nbg m τ').Aflat)
          (Icc (Tr.pl.tIn m) τ') :=
        (hxiN.norm.pow 2).mul continuousOn_const
      have hnz : ∀ t ∈ Icc (Tr.pl.tIn m) τ', ‖Tr.pl.xiN m t‖ ^ 2 * (Tr.nbg m τ').Aflat ≠
          0 := fun t ht ↦
        mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 (hxiN0 t ht))) hA
      exact ((hinner.neg.div hden hnz).mul hexp).congr (fun t ht ↦ (hcoef t ht).2.2)
  · exact (((hκC.mul hexpn).div_const κc).mul hx0).congr (fun t ht ↦ (hcoef t ht).2.1)

/-- For the linear system `G' = P W`, `W' = Q G` with positive coefficients and `G = 1`, `W = 0` at
the start, `G ≥ 1` and `W ≥ 0` on the whole interval. -/
theorem childR_growth_floor_pre (G W P Q : ℝ → ℝ) (t0 S : ℝ) (ht : t0 < S)
    (hcG : ContinuousOn G (Icc t0 S)) (hcW : ContinuousOn W (Icc t0 S))
    (hdG : ∀ t ∈ Ioo t0 S, HasDerivAt G (P t * W t) t)
    (hdW : ∀ t ∈ Ioo t0 S, HasDerivAt W (Q t * G t) t)
    (hP : ∀ t ∈ Ioo t0 S, 0 < P t) (hQ : ∀ t ∈ Ioo t0 S, 0 < Q t) (hG0 : G t0 = 1)
    (hW0 : W t0 = 0) :
    ∀ u ∈ Icc t0 S, 1 ≤ G u ∧ 0 ≤ W u := by
  set φ : ℝ → ℝ := fun τ ↦ t0 + τ with hφ
  have hφd : ∀ τ, HasDerivAt φ 1 τ := fun τ ↦ by simpa [hφ] using (hasDerivAt_id τ).const_add t0
  have hφc : Continuous φ := by simp only [hφ]; fun_prop
  have hmaps : MapsTo φ (Icc 0 (S - t0)) (Icc t0 S) :=
    fun τ hτ ↦ ⟨by simp only [hφ]; linarith [hτ.1], by simp only [hφ]; linarith [hτ.2]⟩
  have hIoo : ∀ τ ∈ Ioo 0 (S - t0), φ τ ∈ Ioo t0 S :=
    fun τ hτ ↦ ⟨by simp only [hφ]; linarith [hτ.1], by simp only [hφ]; linarith [hτ.2]⟩
  have hs : Fan.SolvesGapPert (fun _ ↦ 0) (fun τ ↦ P (φ τ)) (fun τ ↦ Q (φ τ)) (fun _ ↦ 0)
      (fun τ ↦ G (φ τ)) (fun τ ↦ W (φ τ)) (S - t0) :=
    { cont_z := continuousOn_const
      cont_Θ := hcG.comp hφc.continuousOn hmaps
      cont_W := hcW.comp hφc.continuousOn hmaps
      dz := fun τ _ ↦ hasDerivAt_const τ 0
      dΘ := fun τ hτ ↦ ((hdG (φ τ) (hIoo τ hτ)).comp τ (hφd τ)).congr_deriv (mul_one _)
      dW := fun τ hτ ↦ ((hdW (φ τ) (hIoo τ hτ)).comp τ (hφd τ)).congr_deriv (mul_one _) }
  have hΘ0 : 0 < G (φ 0) := by simp only [hφ, add_zero, hG0]; norm_num
  have hW0' : 0 ≤ W (φ 0) := by simp only [hφ, add_zero, hW0]; exact le_rfl
  obtain ⟨-, -, hWnn⟩ := Fan.pert_pos _ _ _ _ _ _ (S - t0) hs (fun τ hτ ↦ hP _ (hIoo τ hτ))
      (fun τ hτ ↦ hQ _ (hIoo τ hτ)) hΘ0 hW0'
  have hW : ∀ u ∈ Icc t0 S, 0 ≤ W u := by
    intro u hu
    have h := hWnn (u - t0) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    simpa [hφ] using h
  have hmono : MonotoneOn G (Icc t0 S) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcG (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht; exact (hdG t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      rw [(hdG t ht).deriv]
      exact mul_nonneg (hP t ht).le (hW t (Ioo_subset_Icc_self ht))
  intro u hu
  refine ⟨?_, hW u hu⟩
  rw [← hG0]
  exact hmono ⟨le_rfl, ht.le⟩ hu hu.1

/-- Rescales the coefficient bands to the time `τ = σk (t - t0)`: the rescaled coefficients lie in
their bands and `|Z| ≤ 1`. -/
private theorem childR_window_rows_pre_aux_bands (G W Z P Q ζ : ℝ → ℝ)
    (t0 tD σk ωm ωp μm μp νm νp : ℝ)
    (hσ : 0 < σk) (ht : t0 < tD)
    (hcG : ContinuousOn G (Icc t0 tD)) (hcW : ContinuousOn W (Icc t0 tD))
    (hcZ : ContinuousOn Z (Icc t0 tD))
    (hdZ : ∀ t ∈ Ioo t0 tD, HasDerivAt Z (ζ t) t)
    (hdG : ∀ t ∈ Ioo t0 tD, HasDerivAt G (P t * W t) t)
    (hdW : ∀ t ∈ Ioo t0 tD, HasDerivAt W (Q t * G t) t)
    (hband : ∀ t ∈ Ioo t0 tD, ωm * σk ≤ ζ t ∧ ζ t ≤ ωp * σk)
    (hfeed : ∀ t ∈ Ioo t0 tD, (1 - μm) * σk ≤ P t * (1 + Z t ^ 2) ∧
      P t * (1 + Z t ^ 2) ≤ (1 + μp) * σk)
    (htorque : ∀ t ∈ Ioo t0 tD, (1 - νm) * σk ≤ Q t ∧ Q t ≤ (1 + νp) * σk)
    (hωm : 0 < ωm)
    (hZ0 : Z t0 = -1) (hZle : ∀ t ∈ Icc t0 tD, Z t ≤ 1) :
    Fan.SolvesGapPert (fun τ ↦ ζ (t0 + τ / σk) / σk) (fun τ ↦ P (t0 + τ / σk) / σk) (fun τ ↦
      Q (t0 + τ / σk) / σk)
      (fun τ ↦ Z (t0 + τ / σk)) (fun τ ↦ G (t0 + τ / σk)) (fun τ ↦ W (t0 + τ / σk))
        (σk * (tD - t0)) ∧
    0 < σk * (tD - t0) ∧
    (∀ τ ∈ Ioo 0 (σk * (tD - t0)), ωm ≤ ζ (t0 + τ / σk) / σk ∧ ζ (t0 + τ / σk) / σk ≤ ωp) ∧
    (∀ τ ∈ Ioo 0 (σk * (tD - t0)), 1 - μm ≤ P (t0 + τ / σk) / σk * (1 + Z (t0 + τ / σk) ^ 2) ∧
      P (t0 + τ / σk) / σk * (1 + Z (t0 + τ / σk) ^ 2) ≤ 1 + μp) ∧
    (∀ τ ∈ Ioo 0 (σk * (tD - t0)), 1 - νm ≤ Q (t0 + τ / σk) / σk ∧ Q (t0 + τ / σk) / σk ≤ 1 + νp) ∧
    (∀ τ ∈ Icc 0 (σk * (tD - t0)), |Z (t0 + τ / σk)| ≤ 1) := by
  set φ : ℝ → ℝ := fun τ ↦ t0 + τ / σk with hφ
  have hφd : ∀ τ, HasDerivAt φ (1 / σk) τ := fun τ ↦ by cas
  have hφc : Continuous φ := by rw [hφ]; fun_prop
  have hφIcc : MapsTo φ (Icc 0 (σk * (tD - t0))) (Icc t0 tD) := by
    intro τ hτ
    simp only [hφ, mem_Icc] at hτ ⊢
    constructor
    · have : 0 ≤ τ / σk := div_nonneg hτ.1 hσ.le; linarith
    · have : τ / σk ≤ tD - t0 := by rw [div_le_iff₀ hσ]; linarith
      linarith
  have hφIoo : ∀ τ ∈ Ioo 0 (σk * (tD - t0)), φ τ ∈ Ioo t0 tD := by
    intro τ hτ
    simp only [hφ, mem_Ioo] at hτ ⊢
    constructor
    · have : 0 < τ / σk := div_pos hτ.1 hσ; linarith
    · have : τ / σk < tD - t0 := by rw [div_lt_iff₀ hσ]; linarith
      linarith
  have hZmono : MonotoneOn Z (Icc t0 tD) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc t0 tD) hcZ
    · rw [interior_Icc]
      intro t ht'
      exact (hdZ t ht').differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht'
      rw [(hdZ t ht').deriv]
      have := (hband t ht').1
      have : 0 < ωm * σk := mul_pos hωm hσ
      linarith
  refine ⟨?_, mul_pos hσ (by linarith), fun τ hτ ↦ ?_, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · exact
      { cont_z := hcZ.comp hφc.continuousOn hφIcc
        cont_Θ := hcG.comp hφc.continuousOn hφIcc
        cont_W := hcW.comp hφc.continuousOn hφIcc
        dz := fun τ hτ ↦ by
          have h := (hdZ (φ τ) (hφIoo τ hτ)).comp τ (hφd τ)
          exact h.congr_deriv (by rw [hφ]; field_simp)
        dΘ := fun τ hτ ↦ by
          have h := (hdG (φ τ) (hφIoo τ hτ)).comp τ (hφd τ)
          exact h.congr_deriv (by rw [hφ]; field_simp)
        dW := fun τ hτ ↦ by
          have h := (hdW (φ τ) (hφIoo τ hτ)).comp τ (hφd τ)
          exact h.congr_deriv (by rw [hφ]; field_simp) }
  · obtain ⟨h1, h2⟩ := hband (φ τ) (hφIoo τ hτ)
    exact ⟨by rw [le_div_iff₀ hσ]; exact h1, by rw [div_le_iff₀ hσ]; exact h2⟩
  · obtain ⟨h1, h2⟩ := hfeed (φ τ) (hφIoo τ hτ)
    refine ⟨?_, ?_⟩
    · rw [div_mul_eq_mul_div, le_div_iff₀ hσ]; exact h1
    · rw [div_mul_eq_mul_div, div_le_iff₀ hσ]; exact h2
  · obtain ⟨h1, h2⟩ := htorque (φ τ) (hφIoo τ hτ)
    exact ⟨by rw [le_div_iff₀ hσ]; exact h1, by rw [div_le_iff₀ hσ]; exact h2⟩
  · have hφτ : φ τ ∈ Icc t0 tD := hφIcc hτ
    have ht0m : t0 ∈ Icc t0 tD := left_mem_Icc.2 ht.le
    have hlo : Z t0 ≤ Z (φ τ) := hZmono ht0m hφτ hφτ.1
    change |Z (φ τ)| ≤ 1
    rw [abs_le]
    exact ⟨by rw [← hZ0]; exact hlo, hZle (φ τ) hφτ⟩

/-- Ratio bounds for the linear system: `G > 0`, `0 ≤ W ≤ (eigenSlope Z + 1/50) G`, and
`W ≥ 0.619 G` once `σk (u - t0) ≥ 1.15`. -/
private theorem childR_window_rows_pre_aux_ratio (G W Z P Q ζ : ℝ → ℝ)
    (t0 tD σk ρ : ℝ) (hσ : 0 < σk)
    (ht : t0 < tD) (hρ10 : (1e10 : ℝ) ≤ ρ)
    (hcG : ContinuousOn G (Icc t0 tD)) (hcW : ContinuousOn W (Icc t0 tD))
    (hcZ : ContinuousOn Z (Icc t0 tD))
    (hdZ : ∀ t ∈ Ioo t0 tD, HasDerivAt Z (ζ t) t)
    (hdG : ∀ t ∈ Ioo t0 tD, HasDerivAt G (P t * W t) t)
    (hdW : ∀ t ∈ Ioo t0 tD, HasDerivAt W (Q t * G t) t)
    (hband : ∀ t ∈ Ioo t0 tD, 2.0987 / Real.sqrt ρ * σk ≤ ζ t ∧ ζ t ≤ 2.6664 / Real.sqrt ρ * σk)
    (hfeed : ∀ t ∈ Ioo t0 tD, (1 - 1 / 1000) * σk ≤ P t * (1 + Z t ^ 2) ∧
      P t * (1 + Z t ^ 2) ≤ (1 + 3 / 200) * σk)
    (htorque : ∀ t ∈ Ioo t0 tD, (1 - 1 / 125) * σk ≤ Q t ∧ Q t ≤ (1 + 1 / 1000) * σk)
    (hZ0 : Z t0 = -1) (hZle : ∀ t ∈ Icc t0 tD, Z t ≤ 1) (hG0 : G t0 = 1) (hW0 : W t0 = 0) :
    ∀ u ∈ Icc t0 tD, 0 < G u ∧ 0 ≤ W u ∧ W u ≤ (Fan.eigenSlope (Z u) + 1 / 50) * G u ∧
      (1.15 ≤ σk * (u - t0) → 0.619 * G u ≤ W u) := by
  have hρpos : 0 < ρ := lt_of_lt_of_le (by norm_num) hρ10
  have hsρ : 0 < Real.sqrt ρ := Real.sqrt_pos.2 hρpos
  obtain ⟨hs, hTpos, hband', hfeed', htorque', hzX⟩ :=
    childR_window_rows_pre_aux_bands G W Z P Q ζ t0 tD σk
    (2.0987 / Real.sqrt ρ) (2.6664 / Real.sqrt ρ) (1 / 1000) (3 / 200) (1 / 125) (1 / 1000)
    hσ ht hcG hcW hcZ hdZ hdG hdW hband hfeed htorque
    (div_pos (by norm_num) hsρ) hZ0 hZle
  have hs5 : (1e5 : ℝ) ≤ Real.sqrt ρ := by
    rw [show (1e5 : ℝ) = Real.sqrt 1e10 by
      rw [show (1e10 : ℝ) = 1e5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hρ10
  have hωp1 : 2.6664 / Real.sqrt ρ ≤ 1 / 1000 := by rw [div_le_iff₀ hsρ]; linarith
  obtain ⟨htrap, hclimb⟩ :=
    Fan.pert_constants (2.6664 / Real.sqrt ρ) (1 / 1000) (3 / 200) (1 / 125) (1 / 1000)
    hωp1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hclimb0 : 0 < Fan.pertClimb 1 (3 / 200) (1 / 125) (1 / 50) :=
    lt_of_lt_of_le (by norm_num) hclimb
  have hΘ0 : 0 < G (t0 + 0 / σk) := by rw [zero_div, add_zero, hG0]; norm_num
  have hW0' : 0 ≤ W (t0 + 0 / σk) := by rw [zero_div, add_zero, hW0]
  have hbelow : W (t0 + 0 / σk) / G (t0 + 0 / σk) ≤ Fan.eigenSlope (Z (t0 + 0 / σk)) + 1 / 50 := by
    rw [zero_div, add_zero, hW0, zero_div]; unfold Fan.eigenSlope; positivity
  obtain ⟨hposτ, hupper, -⟩ := Fan.pert_capture_of _ _ _ _ _ _ 1 (2.0987 / Real.sqrt ρ)
    (2.6664 / Real.sqrt ρ) (1 / 1000) (3 / 200) (1 / 125) (1 / 1000) _ hs one_pos hTpos
      (div_pos (by norm_num) hsρ)
    hband' hfeed' htorque' (by norm_num) (by norm_num) (by norm_num) hzX (1 / 50)
      (by norm_num) (by norm_num)
    htrap hclimb0 hΘ0 hW0' hbelow
  have hfloor := Tower.theoremH_aux_win_aux_floor _ _ _ _ _ _ (1 / 1000) (3 / 200)
      (1 / 125) (1 / 1000)
      _ hs hfeed' htorque' (by norm_num) hposτ (by norm_num) (by norm_num)
  intro u hu
  have hσ0 : σk ≠ 0 := hσ.ne'
  have hτu : σk * (u - t0) ∈ Icc 0 (σk * (tD - t0)) :=
    ⟨mul_nonneg hσ.le (by linarith [hu.1]), mul_le_mul_of_nonneg_left (by linarith [hu.2]) hσ.le⟩
  have hu_eq : t0 + σk * (u - t0) / σk = u := by field_simp; ring
  obtain ⟨hGu, hWu⟩ := hposτ _ hτu
  have hup := hupper _ hτu
  have hfl := fun h115 ↦ hfloor _ hτu h115
  simp only [hu_eq] at hGu hWu hup hfl
  exact ⟨hGu, hWu, (div_le_iff₀ hGu).1 hup, fun h115 ↦ (le_div_iff₀ hGu).1 (hfl h115)⟩

/-- The window rows on `[t k, S]`: the child rate is within `[0.9967, 1.0032] sigmaFlat k`, every
kinematic recipe has bounded positive coefficients, `whatD ≤ 0.32 / psi0 · growth`, eventually
`whatD ≥ 0.619 growth`, and `1 ≤ growth`, `0 ≤ whatD ≤ 1.44 growth`. -/
theorem childR_window_rows_pre {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T T' : TowerData g κc Pr)
    (k : ℕ) (hκ : 0 < κc)
    (hρ10 : (1e10 : ℝ) ≤ T.pl.rho k) (hAk1 : 0 < T.pl.Aflat (k - 1)) (hAk : 0 < T.pl.Aflat k)
    (hlay : T'.pl.Aflat k = T.pl.Aflat k ∧ T'.pl.sigmaFlat k = T.pl.sigmaFlat k ∧
      T'.pl.Aflat (k - 1) = T.pl.Aflat (k - 1) ∧ T'.pl.sigmaFlat (k - 1) = T.pl.sigmaFlat (k - 1))
    (hσk : 0 < T'.pl.sigmaFlat k) (htIn : T'.pl.tIn (k + 1) = T.pl.t k)
    (hψ0 : 0 < T'.pl.psi0 (k + 1)) (hψ100 : T'.pl.psi0 (k + 1) ≤ 1 / 100)
    (S τ' : ℝ) (htS : T.pl.t k < S) (hSτ : S ≤ τ')
    (hσA : (T'.nbg (k + 1) τ').sigma κc = Real.sqrt (κc * T.pl.Aflat4 (k + 1)))
    (hAf4 : |T.pl.Aflat4 (k + 1) / T.pl.Aflat k - 1| ≤ 6.4e-3)
    (hZc : ContinuousOn (T'.pl.childZ k) (Icc (T.pl.t k) S))
    (hζ : ∃ ζ : ℝ → ℝ, (∀ t ∈ Ioo (T.pl.t k) S, HasDerivAt (T'.pl.childZ k) (ζ t) t) ∧
      (∀ t ∈ Ioo (T.pl.t k) S, 2.0987 * T.pl.sigmaFlat (k - 1) ≤ ζ t ∧
        ζ t ≤ 2.6664 * T.pl.sigmaFlat (k - 1)))
    (hZ0 : T'.pl.childZ k (T.pl.t k) = -1) (hZle : ∀ t ∈ Icc (T.pl.t k) S, T'.pl.childZ k t ≤ 1)
    (R₀ : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) τ'))
    (hR₀ : T'.IsKinOnRing (k + 1) τ' R₀)
    (hrows : ∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) τ'),
      T'.IsKinOnRing (k + 1) τ' R →
      (ContinuousOn (T'.pl.growth (k + 1)) (Icc (T.pl.t k) S) ∧
        ContinuousOn (T'.pl.whatD (k + 1)) (Icc (T.pl.t k) S) ∧
        (∀ t' ∈ Ioo (T.pl.t k) S,
          HasDerivAt (T'.pl.growth (k + 1)) ((T'.nbg (k + 1) τ').sigma κc * R.ac t' *
            T'.pl.whatD (k + 1) t') t' ∧
          HasDerivAt (T'.pl.whatD (k + 1)) ((T'.nbg (k + 1) τ').sigma κc * R.bc t' *
            T'.pl.growth (k + 1) t') t') ∧
        T'.pl.growth (k + 1) (T.pl.t k) = 1 ∧ T'.pl.whatD (k + 1) (T.pl.t k) = 0) ∧
      (∀ t ∈ Ioo (T.pl.t k) S,
        (1 - 1 / 1000) * T'.pl.sigmaFlat k ≤ (T'.nbg (k + 1) τ').sigma κc * R.ac t *
          (1 + T'.pl.childZ k t ^ 2) ∧
        (T'.nbg (k + 1) τ').sigma κc * R.ac t * (1 + T'.pl.childZ k t ^ 2) ≤
          (1 + 3 / 200) * T'.pl.sigmaFlat k ∧
        (1 - 1 / 125) * T'.pl.sigmaFlat k ≤ (T'.nbg (k + 1) τ').sigma κc * R.bc t ∧
        (T'.nbg (k + 1) τ').sigma κc * R.bc t ≤ (1 + 1 / 1000) * T'.pl.sigmaFlat k) ∧
      ContinuousOn R.ac (Icc (T'.nbg (k + 1) τ').tIn (T'.nbg (k + 1) τ').τ) ∧
      ContinuousOn R.bc (Icc (T'.nbg (k + 1) τ').tIn (T'.nbg (k + 1) τ').τ)) :
    (0.9967 * T'.pl.sigmaFlat k ≤ (T'.nbg (k + 1) τ').sigma κc ∧ (T'.nbg (k + 1) τ').sigma κc ≤
      1.0032 * T'.pl.sigmaFlat k) ∧
    (∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) τ'),
      T'.IsKinOnRing (k + 1) τ' R →
      (ContinuousOn R.ac (Icc (T'.nbg (k + 1) τ').tIn (T'.nbg (k + 1) τ').τ) ∧
        ContinuousOn R.bc (Icc (T'.nbg (k + 1) τ').tIn (T'.nbg (k + 1) τ').τ)) ∧
      ∀ u ∈ Icc (T.pl.t k) S, 0 < R.ac u ∧ R.ac u ≤ 1.32 ∧ 0 < R.bc u ∧
        (u ≤ T.pl.t k + 2 / (T'.nbg (k + 1) τ').sigma κc → R.ac u ≤ 3 / 2 ∧ |R.bc u| ≤ 3 / 2)) ∧
    (∀ u ∈ Icc (T.pl.t k) S,
      T'.pl.whatD (k + 1) u ≤ (0.32 / T'.pl.psi0 (k + 1)) * T'.pl.growth (k + 1) u ∧
      (T.pl.t k + 2 / (T'.nbg (k + 1) τ').sigma κc ≤ u → 0.619 * T'.pl.growth (k + 1) u ≤
        T'.pl.whatD (k + 1) u)) ∧
    (∀ u ∈ Icc (T.pl.t k) S,
      1 ≤ T'.pl.growth (k + 1) u ∧ 0 ≤ T'.pl.whatD (k + 1) u ∧ T'.pl.whatD (k + 1) u ≤
        1.44 * T'.pl.growth (k + 1) u) := by
  set σB := (T'.nbg (k + 1) τ').sigma κc
  have hσflat : T'.pl.sigmaFlat k = Real.sqrt (κc * T.pl.Aflat k) := by
    change Real.sqrt (κc * T'.pl.Aflat k) = _; rw [hlay.1]
  obtain ⟨-, -, hσlo', hσhi', hσpos⟩ :=
    childR_window_rows_aux_sigma (κ := κc) (A4 := T.pl.Aflat4 (k + 1)) (Ak := T.pl.Aflat k)
    (Ams := T.pl.Aflat k) (σ := σB) (S := T'.pl.psi0 (k + 1) * Real.sqrt (κc * T.pl.Aflat k))
      (ψ0 := T'.pl.psi0 (k + 1))
    hκ hAk hψ0 hσA rfl hAf4 (mul_le_of_le_one_left hAk.le (Real.exp_le_one_iff.2 (by norm_num)))
    (le_mul_of_one_le_left hAk.le (Real.one_le_exp_iff.2 (by norm_num)))
  rw [← hσflat] at hσlo' hσhi'
  have h9967 : (0.9967 : ℝ) ≤ Real.sqrt 0.9936 := by cega
  have hσσ : 0.9967 * T'.pl.sigmaFlat k ≤ σB ∧ σB ≤ 1.0032 * T'.pl.sigmaFlat k :=
    ⟨(mul_le_mul_of_nonneg_right h9967 hσk.le).trans hσlo', hσhi'⟩
  have hsqσ : ∀ i, T'.pl.sigmaFlat i = Real.sqrt κc * Real.sqrt (T'.pl.Aflat i) :=
    fun i ↦ Real.sqrt_mul hκ.le _
  have hσk_eq : T'.pl.sigmaFlat k = T'.pl.sigmaFlat (k - 1) * Real.sqrt (T.pl.rho k) := by
    have hA' : 0 ≤ T'.pl.Aflat (k - 1) := by rw [hlay.2.2.1]; exact hAk1.le
    rw [hsqσ, hsqσ, mul_assoc, ← Real.sqrt_mul hA']
    congr 2
    rw [hlay.1, hlay.2.2.1]
    unfold Tower.TowerData.rho
    field_simp
  have hσk1 : 0 < T'.pl.sigmaFlat (k - 1) := by
    rw [hsqσ]; exact mul_pos (Real.sqrt_pos.2 hκ) (Real.sqrt_pos.2 (by rw [hlay.2.2.1]; exact hAk1))
  obtain ⟨ζ, hζd, hζband⟩ := hζ
  have hζpos : ∀ t ∈ Ioo (T.pl.t k) S, 0 ≤ ζ t := by
    intro t ht
    have hσprev : 0 ≤ T.pl.sigmaFlat (k - 1) := by
      rw [← hlay.2.2.2]
      exact hσk1.le
    exact (mul_nonneg (by norm_num) hσprev).trans (hζband t ht).1
  have hZmono : MonotoneOn (T'.pl.childZ k) (Icc (T.pl.t k) S) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hZc (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht; exact (hζd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht; rw [(hζd t ht).deriv]; exact hζpos t ht
  have hz2 : ∀ t ∈ Icc (T.pl.t k) S, T'.pl.childZ k t ^ 2 ≤ 1 := by
    intro t ht
    have hlo : -1 ≤ T'.pl.childZ k t := by rw [← hZ0]; exact hZmono ⟨le_rfl, htS.le⟩ ht ht.1
    have hab : |T'.pl.childZ k t| ≤ 1 := abs_le.2 ⟨hlo, hZle t ht⟩
    have h := sq_abs (T'.pl.childZ k t); nlinarith [abs_nonneg (T'.pl.childZ k t)]
  have hrowsR : ∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) τ'),
      T'.IsKinOnRing (k + 1) τ' R →
      (ContinuousOn R.ac (Icc (T'.nbg (k + 1) τ').tIn (T'.nbg (k + 1) τ').τ) ∧
        ContinuousOn R.bc (Icc (T'.nbg (k + 1) τ').tIn (T'.nbg (k + 1) τ').τ)) ∧
      ∀ u ∈ Icc (T.pl.t k) (S), 0 < R.ac u ∧ R.ac u ≤ 1.32 ∧ 0 < R.bc u ∧
        (u ≤ T.pl.t k + 2 / σB → R.ac u ≤ 3 / 2 ∧ |R.bc u| ≤ 3 / 2) := by
    intro R hKin
    obtain ⟨-, hcoef, hcont⟩ := hrows R hKin
    have hopen : ∀ t ∈ Ioo (T.pl.t k) (S), 0.49 ≤ R.ac t ∧ R.ac t ≤ 1.02 ∧ 0.98 ≤ R.bc t ∧
        R.bc t ≤ 1.01 := by
      intro t ht
      obtain ⟨hf1, hf2, hq1, hq2⟩ := hcoef t ht
      have hz := hz2 t (Ioo_subset_Icc_self ht)
      have hXhi : σB * (R.ac t * (1 + T'.pl.childZ k t ^ 2)) ≤ σB * 1.0184 := by linarith
      have hXlo : σB * 0.9958 ≤ σB * (R.ac t * (1 + T'.pl.childZ k t ^ 2)) := by linarith
      have hX1 := le_of_mul_le_mul_left hXhi hσpos
      have hX2 := le_of_mul_le_mul_left hXlo hσpos
      have hbhi : σB * R.bc t ≤ σB * 1.0044 := by linarith [hq2, hσσ.1]
      have hblo : σB * 0.9888 ≤ σB * R.bc t := by linarith [hq1, hσσ.2]
      have hb1 := le_of_mul_le_mul_left hbhi hσpos
      have hb2 := le_of_mul_le_mul_left hblo hσpos
      have h1z : (1 : ℝ) ≤ 1 + T'.pl.childZ k t ^ 2 := by linarith [sq_nonneg (T'.pl.childZ k t)]
      have hac0 : 0 < R.ac t := by
        refine lt_of_not_ge (fun hneg ↦ ?_)
        have : R.ac t * (1 + T'.pl.childZ k t ^ 2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hneg (by linarith)
        linarith
      have hup : R.ac t * (1 + T'.pl.childZ k t ^ 2) ≤ R.ac t * 2 :=
        mul_le_mul_of_nonneg_left (by linarith [hz]) hac0.le
      have hdn : R.ac t * 1 ≤ R.ac t * (1 + T'.pl.childZ k t ^ 2) :=
        mul_le_mul_of_nonneg_left h1z hac0.le
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hIcc : Icc (T.pl.t k) (S) ⊆ Icc (T'.nbg (k + 1) τ').tIn (T'.nbg (k + 1) τ').τ := by
      change Icc (T.pl.t k) (S) ⊆ Icc (T'.pl.tIn (k + 1)) τ'
      rw [htIn]; exact Icc_subset_Icc_right hSτ
    have hacC : ContinuousOn R.ac (Icc (T.pl.t k) (S)) := hcont.1.mono hIcc
    have hbcC : ContinuousOn R.bc (Icc (T.pl.t k) (S)) := hcont.2.mono hIcc
    have ha1 := childR_window_rows_aux_closure R.ac _ _ 0.49 htS hacC (fun t ht ↦ (hopen t ht).1)
    have ha2 := childR_window_rows_aux_closure' R.ac _ _ 1.02 htS hacC (fun t ht ↦ (hopen t ht).2.1)
    have hb1 := childR_window_rows_aux_closure R.bc _ _ 0.98 htS hbcC
        (fun t ht ↦ (hopen t ht).2.2.1)
    have hb2 := childR_window_rows_aux_closure' R.bc _ _ 1.01 htS hbcC
        (fun t ht ↦ (hopen t ht).2.2.2)
    refine ⟨hcont, fun u hu ↦
        ⟨by linarith [ha1 u hu], by linarith [ha2 u hu], by linarith [hb1 u hu], fun _ ↦
          ⟨by linarith [ha2 u hu], ?_⟩⟩⟩
    rw [abs_le]; exact ⟨by linarith [hb1 u hu], by linarith [hb2 u hu]⟩
  obtain ⟨⟨hGc, hWc, hODE, hG0, hW0⟩, hcoef₀, -⟩ := hrows R₀ hR₀
  have hband' : ∀ t ∈ Ioo (T.pl.t k) (S),
      2.0987 / Real.sqrt (T.pl.rho k) * T'.pl.sigmaFlat k ≤ ζ t ∧
      ζ t ≤ 2.6664 / Real.sqrt (T.pl.rho k) * T'.pl.sigmaFlat k := by
    intro t ht
    obtain ⟨h1, h2⟩ := hζband t ht
    rw [hσk_eq, hlay.2.2.2]
    constructor
    · rw [show 2.0987 / Real.sqrt (T.pl.rho k) * (T.pl.sigmaFlat (k - 1) * Real.sqrt (T.pl.rho k)) =
        2.0987 * T.pl.sigmaFlat (k - 1) by field_simp]
      exact h1
    · rw [show 2.6664 / Real.sqrt (T.pl.rho k) * (T.pl.sigmaFlat (k - 1) * Real.sqrt (T.pl.rho k)) =
        2.6664 * T.pl.sigmaFlat (k - 1) by field_simp]
      exact h2
  have hrat := childR_window_rows_pre_aux_ratio (T'.pl.growth (k + 1)) (T'.pl.whatD (k + 1))
      (T'.pl.childZ k)
    (fun t ↦ σB * R₀.ac t) (fun t ↦ σB * R₀.bc t) ζ
    (T.pl.t k) (S) (T'.pl.sigmaFlat k) (T.pl.rho k) hσk htS hρ10 hGc hWc hZc hζd
    (fun t ht ↦ (hODE t ht).1) (fun t ht ↦ (hODE t ht).2) hband'
    (fun t ht ↦ ⟨(hcoef₀ t ht).1, (hcoef₀ t ht).2.1⟩) (fun t ht ↦
      ⟨(hcoef₀ t ht).2.2.1, (hcoef₀ t ht).2.2.2⟩) hZ0 hZle hG0 hW0
  have hWG : ∀ u ∈ Icc (T.pl.t k) (S),
      T'.pl.whatD (k + 1) u ≤ (0.32 / T'.pl.psi0 (k + 1)) * T'.pl.growth (k + 1) u ∧
      (T.pl.t k + 2 / σB ≤ u → 0.619 * T'.pl.growth (k + 1) u ≤ T'.pl.whatD (k + 1) u) := by
    intro u hu
    obtain ⟨hGu, -, hup, hfl⟩ := hrat u hu
    constructor
    · have hes : Fan.eigenSlope (T'.pl.childZ k u) ≤ 1.5 := by
        unfold Fan.eigenSlope
        rw [show (1.5 : ℝ) = Real.sqrt (1.5 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith [hz2 u hu])
      have hc : Fan.eigenSlope (T'.pl.childZ k u) + 1 / 50 ≤ 0.32 / T'.pl.psi0 (k + 1) := by
        rw [le_div_iff₀ hψ0]
        have := mul_le_mul_of_nonneg_right (show Fan.eigenSlope (T'.pl.childZ k u) +
            1 / 50 ≤ 1.52 by linarith) hψ0.le
        linarith
      exact hup.trans (mul_le_mul_of_nonneg_right hc hGu.le)
    · intro hb
      have h2 : 2 ≤ σB * (u - T.pl.t k) := by
        have := (div_le_iff₀ hσpos).1 (show 2 / σB ≤ u - T.pl.t k by linarith)
        linarith [mul_comm (u - T.pl.t k) (σB)]
      have h3 : σB * (u - T.pl.t k) ≤ 1.0032 * (T'.pl.sigmaFlat k * (u - T.pl.t k)) := by
        have := mul_le_mul_of_nonneg_right hσσ.2 (show 0 ≤ u - T.pl.t k by linarith [hu.1])
        linarith [mul_assoc 1.0032 (T'.pl.sigmaFlat k) (u - T.pl.t k)]
      exact hfl (by linarith)
  have hσnn : 0 ≤ σB := hσpos.le
  have hGmono : MonotoneOn (T'.pl.growth (k + 1)) (Icc (T.pl.t k) (S)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hGc (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht; exact (hODE t ht).1.differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      rw [(hODE t ht).1.deriv]
      have hI : t ∈ Icc (T.pl.t k) (S) := ⟨ht.1.le, ht.2.le⟩
      exact mul_nonneg (mul_nonneg hσnn ((hrowsR R₀ hR₀).2 t hI).1.le) (hrat t hI).2.1
  have hW144 : ∀ u ∈ Icc (T.pl.t k) (S),
      1 ≤ T'.pl.growth (k + 1) u ∧ 0 ≤ T'.pl.whatD (k + 1) u ∧ T'.pl.whatD (k + 1) u ≤
        1.44 * T'.pl.growth (k + 1) u := by
    intro u hu
    obtain ⟨hGu, hWu, hup, -⟩ := hrat u hu
    have hG1 : 1 ≤ T'.pl.growth (k + 1) u := by
      rw [← hG0]; exact hGmono ⟨le_rfl, hu.1.trans hu.2⟩ hu hu.1
    have hes : Fan.eigenSlope (T'.pl.childZ k u) ≤ 1.42 := by
      unfold Fan.eigenSlope
      rw [show (1.42 : ℝ) = Real.sqrt (1.42 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith [hz2 u hu])
    exact ⟨hG1, hWu, hup.trans (mul_le_mul_of_nonneg_right (by linarith) hGu.le)⟩
  exact ⟨hσσ, hrowsR, hWG, hW144⟩

/-- The window rows of the child up to the manoeuvre start, the form of `childR_window_rows_pre`
with `S = manStart (k + 1)`. -/
theorem childR_window_rows {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T T' : TowerData g κc Pr)
    (k : ℕ) (hκ : 0 < κc)
    (hρ10 : (1e10 : ℝ) ≤ T.pl.rho k) (hAk1 : 0 < T.pl.Aflat (k - 1)) (hAk : 0 < T.pl.Aflat k)
    (hlay : T'.pl.Aflat k = T.pl.Aflat k ∧ T'.pl.sigmaFlat k = T.pl.sigmaFlat k ∧
      T'.pl.Aflat (k - 1) = T.pl.Aflat (k - 1) ∧ T'.pl.sigmaFlat (k - 1) = T.pl.sigmaFlat (k - 1))
    (hσk : 0 < T'.pl.sigmaFlat k) (ht0D : T.pl.t k < T'.pl.manStart (k + 1))
    (htIn : T'.pl.tIn (k + 1) = T.pl.t k)
    (hψ0 : 0 < T'.pl.psi0 (k + 1)) (hψ100 : T'.pl.psi0 (k + 1) ≤ 1 / 100)
    (τ' : ℝ) (hms : T'.pl.manStart (k + 1) ≤ τ')
    (hσA : (T'.nbg (k + 1) τ').sigma κc = Real.sqrt (κc * T.pl.Aflat4 (k + 1)))
    (hAf4 : |T.pl.Aflat4 (k + 1) / T.pl.Aflat k - 1| ≤ 6.4e-3)
    (hAlo : Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k ≤ T'.pl.Agrad k (T'.pl.manStart (k + 1)))
    (hexitA : T'.pl.Agrad k (T'.pl.manStart (k + 1)) ≤ Real.exp 0.0064 * T.pl.Aflat k)
    (hwin07 : T.pl.t k + 0.7 / T.pl.sigmaFlat (k - 1) ≤ T'.pl.manStart (k + 1))
    (hZc : ContinuousOn (T'.pl.childZ k) (Icc (T.pl.t k) (T'.pl.manStart (k + 1))))
    (hζ : ∃ ζ : ℝ → ℝ, (∀ t ∈ Ioo (T.pl.t k) (T'.pl.manStart (k + 1)),
      HasDerivAt (T'.pl.childZ k) (ζ t) t) ∧
      (∀ t ∈ Ioo (T.pl.t k) (T'.pl.manStart (k + 1)), 2.0987 * T.pl.sigmaFlat (k - 1) ≤ ζ t ∧
        ζ t ≤ 2.6664 * T.pl.sigmaFlat (k - 1)))
    (hZ0 : T'.pl.childZ k (T.pl.t k) = -1) (hZ1 : T'.pl.childZ k (T'.pl.manStart (k + 1)) = 1)
    (R₀ : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) τ'))
    (hR₀ : T'.IsKinOnRing (k + 1) τ' R₀)
    (hrows : ∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) τ'),
      T'.IsKinOnRing (k + 1) τ' R →
      (ContinuousOn (T'.pl.growth (k + 1)) (Icc (T.pl.t k) (T'.pl.manStart (k + 1))) ∧
        ContinuousOn (T'.pl.whatD (k + 1)) (Icc (T.pl.t k) (T'.pl.manStart (k + 1))) ∧
        (∀ t' ∈ Ioo (T.pl.t k) (T'.pl.manStart (k + 1)),
          HasDerivAt (T'.pl.growth (k + 1)) ((T'.nbg (k + 1) τ').sigma κc * R.ac t' *
            T'.pl.whatD (k + 1) t') t' ∧
          HasDerivAt (T'.pl.whatD (k + 1)) ((T'.nbg (k + 1) τ').sigma κc * R.bc t' *
            T'.pl.growth (k + 1) t') t') ∧
        T'.pl.growth (k + 1) (T.pl.t k) = 1 ∧ T'.pl.whatD (k + 1) (T.pl.t k) = 0) ∧
      (∀ t ∈ Ioo (T.pl.t k) (T'.pl.manStart (k + 1)),
        (1 - 1 / 1000) * T'.pl.sigmaFlat k ≤ (T'.nbg (k + 1) τ').sigma κc * R.ac t *
          (1 + T'.pl.childZ k t ^ 2) ∧
        (T'.nbg (k + 1) τ').sigma κc * R.ac t * (1 + T'.pl.childZ k t ^ 2) ≤
          (1 + 3 / 200) * T'.pl.sigmaFlat k ∧
        (1 - 1 / 125) * T'.pl.sigmaFlat k ≤ (T'.nbg (k + 1) τ').sigma κc * R.bc t ∧
        (T'.nbg (k + 1) τ').sigma κc * R.bc t ≤ (1 + 1 / 1000) * T'.pl.sigmaFlat k) ∧
      ContinuousOn R.ac (Icc (T'.nbg (k + 1) τ').tIn (T'.nbg (k + 1) τ').τ) ∧
      ContinuousOn R.bc (Icc (T'.nbg (k + 1) τ').tIn (T'.nbg (k + 1) τ').τ)) :
    (0.9936 * (T'.pl.varpiS k / T'.pl.psi0 (k + 1)) ≤ (T'.nbg (k + 1) τ').sigma κc ∧
      (T'.nbg (k + 1) τ').sigma κc ≤ 1.006 * (T'.pl.varpiS k / T'.pl.psi0 (k + 1))) ∧
    T.pl.t k + 2 / (T'.nbg (k + 1) τ').sigma κc ≤ T'.pl.manStart (k + 1) ∧
    (∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) τ'),
      T'.IsKinOnRing (k + 1) τ' R →
      (ContinuousOn R.ac (Icc (T'.nbg (k + 1) τ').tIn (T'.nbg (k + 1) τ').τ) ∧
        ContinuousOn R.bc (Icc (T'.nbg (k + 1) τ').tIn (T'.nbg (k + 1) τ').τ)) ∧
      ∀ u ∈ Icc (T.pl.t k) (T'.pl.manStart (k + 1)), 0 < R.ac u ∧ R.ac u ≤ 1.32 ∧ 0 < R.bc u ∧
        (u ≤ T.pl.t k + 2 / (T'.nbg (k + 1) τ').sigma κc → R.ac u ≤ 3 / 2 ∧ |R.bc u| ≤ 3 / 2)) ∧
    (∀ u ∈ Icc (T.pl.t k) (T'.pl.manStart (k + 1)),
      T'.pl.whatD (k + 1) u ≤ (0.32 / T'.pl.psi0 (k + 1)) * T'.pl.growth (k + 1) u ∧
      (T.pl.t k + 2 / (T'.nbg (k + 1) τ').sigma κc ≤ u → 0.619 * T'.pl.growth (k + 1) u ≤
        T'.pl.whatD (k + 1) u)) ∧
    (∀ u ∈ Icc (T.pl.t k) (T'.pl.manStart (k + 1)),
      1 ≤ T'.pl.growth (k + 1) u ∧ 0 ≤ T'.pl.whatD (k + 1) u ∧ T'.pl.whatD (k + 1) u ≤
        1.44 * T'.pl.growth (k + 1) u) := by
  set σB := (T'.nbg (k + 1) τ').sigma κc
  obtain ⟨ζ, hζd, hζband⟩ := hζ
  have hsqσ : ∀ i, T'.pl.sigmaFlat i = Real.sqrt κc * Real.sqrt (T'.pl.Aflat i) :=
    fun i ↦ Real.sqrt_mul hκ.le _
  have hσk1 : 0 < T'.pl.sigmaFlat (k - 1) := by
    rw [hsqσ]; exact mul_pos (Real.sqrt_pos.2 hκ) (Real.sqrt_pos.2 (by rw [hlay.2.2.1]; exact hAk1))
  have hz2 : ∀ t ∈ Icc (T.pl.t k) (T'.pl.manStart (k + 1)), T'.pl.childZ k t ^ 2 ≤ 1 :=
    childR_window_rows_aux_z (T'.pl.childZ k) ζ _ _ ht0D hZc hζd
      (fun t ht ↦ by
        have := (hζband t ht).1
        rw [← hlay.2.2.2] at this
        linarith [mul_pos (show (0 : ℝ) < 2.0987 by norm_num) hσk1]) hZ0 hZ1
  obtain ⟨hσσ, hrest⟩ := childR_window_rows_pre T T' k hκ hρ10 hAk1 hAk hlay hσk htIn hψ0 hψ100
      (T'.pl.manStart (k + 1)) τ'
    ht0D hms hσA hAf4 hZc ⟨ζ, hζd, hζband⟩ hZ0 (fun t ht ↦ by nlinarith [hz2 t ht]) R₀ hR₀ hrows
  obtain ⟨hσlo, hσhi, -, -, hσpos⟩ :=
    childR_window_rows_aux_sigma (κ := κc) (A4 := T.pl.Aflat4 (k + 1)) (Ak := T.pl.Aflat k)
    (Ams := T'.pl.Agrad k (T'.pl.manStart (k + 1))) (σ := σB) (S := T'.pl.varpiS k)
      (ψ0 := T'.pl.psi0 (k + 1))
    hκ hAk hψ0 hσA rfl hAf4 hAlo hexitA
  have hs5 : (1e5 : ℝ) ≤ Real.sqrt (T.pl.rho k) := by
    rw [show (1e5 : ℝ) = Real.sqrt 1e10 by
      rw [show (1e10 : ℝ) = 1e5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hρ10
  have hσk_eq : T'.pl.sigmaFlat k = T'.pl.sigmaFlat (k - 1) * Real.sqrt (T.pl.rho k) := by
    have hA' : 0 ≤ T'.pl.Aflat (k - 1) := by rw [hlay.2.2.1]; exact hAk1.le
    rw [hsqσ, hsqσ, mul_assoc, ← Real.sqrt_mul hA']
    congr 2
    rw [hlay.1, hlay.2.2.1]
    unfold Tower.TowerData.rho
    field_simp
  have hburn : T.pl.t k + 2 / σB ≤ T'.pl.manStart (k + 1) := by
    have h1 : 0.9967 * (T'.pl.sigmaFlat (k - 1) * 1e5) ≤ σB := by
      refine le_trans ?_ hσσ.1
      rw [hσk_eq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs5 hσk1.le) (by norm_num)
    have h2 : 2 / σB ≤ 0.7 / T.pl.sigmaFlat (k - 1) := by
      rw [← hlay.2.2.2, div_le_div_iff₀ hσpos hσk1]
      linarith [h1]
    linarith [hwin07]
  exact ⟨⟨hσlo, hσhi⟩, hburn, hrest⟩

/-- The box in which the manoeuvre starts: from the gain box and the amplitude bands,
`psi0 (k + 1) ≤ 1/100`, `Agrad k ≤ exp 0.0064 Aflat k` at the start,
`levelScale k · whatD / growth ∈ [0, 3/2]` and `levelScale k ∈ [0.95, 1.014]`. -/
theorem childR_window_box (T' : TowerData g κc Pr)
    (hgb : 0 < T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ∧
      0 ≤ T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) ∧
      |T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1) (T'.pl.manStart (k + 1))
          - Real.sqrt 2| ≤ 1 / 50)
    (hκ : 0 < κc) (hAk : 0 < T.pl.Aflat k)
    (hAlo : Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k ≤ T'.pl.Agrad k (T'.pl.manStart (k + 1)))
    (hexitA : T'.pl.Agrad k (T'.pl.manStart (k + 1)) ≤ Real.exp 0.0064 * T.pl.Aflat k)
    (hAf4 : |T'.pl.Aflat4 (k + 1) / T.pl.Aflat k - 1| ≤ 6.4e-3)
    (hkhatms : 0.993 ≤ T'.pl.khat k (T'.pl.manStart (k + 1)))
          (hkhatms' : T'.pl.khat k (T'.pl.manStart (k + 1)) ≤ 1.0001)
    (hψ : T'.pl.psi0 (k + 1) ≤ 1 / 100) :
    0 < T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ∧
          0 ≤ T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) ∧
    |T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) -
        Real.sqrt 2| ≤ 1 / 50 ∧
    T'.pl.psi0 (k + 1) ≤ 1 / 100 ∧ T'.pl.Agrad k (T'.pl.manStart (k + 1)) ≤
        Real.exp 0.0064 * T.pl.Aflat k ∧
    T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
        (T'.pl.manStart (k + 1)) ∈
      Icc (0 : ℝ) (3 / 2) ∧
    (0.95 ≤ T'.pl.levelScale k ∧ T'.pl.levelScale k ≤ 1.014) := by
  obtain ⟨hG, hW, hrat⟩ := hgb
  have hs2 : Real.sqrt 2 ≤ 1.4143 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  obtain ⟨_, r2⟩ := abs_le.1 hrat
  have hratio_nn : 0 ≤ T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
      (T'.pl.manStart (k + 1)) :=
    div_nonneg hW hG.le
  have hk0 : 0 < T'.pl.khat k (T'.pl.manStart (k + 1)) := lt_of_lt_of_le (by norm_num) hkhatms
  obtain ⟨hf1, hf2⟩ := abs_le.1 hAf4
  have hAf4lo : 0.9936 * T.pl.Aflat k ≤ T'.pl.Aflat4 (k + 1) := by
    have h := (le_div_iff₀ hAk).1 (by linarith : (0.9936 : ℝ) ≤ T'.pl.Aflat4 (k + 1) / T.pl.Aflat k)
    linarith
  have hAf4hi : T'.pl.Aflat4 (k + 1) ≤ 1.0064 * T.pl.Aflat k := by
    have h := (div_le_iff₀ hAk).1 (by linarith : T'.pl.Aflat4 (k + 1) / T.pl.Aflat k ≤ 1.0064)
    linarith
  have hAf4pos : 0 < T'.pl.Aflat4 (k + 1) := lt_of_lt_of_le (by positivity) hAf4lo
  have hexp1 : Real.exp 0.0064 ≤ 1.00645 := by cega
  have hexp2 : 1 - 1e-6 ≤ Real.exp (-(1e-6 : ℝ)) := by
    have := Real.add_one_le_exp (-(1e-6 : ℝ)); linarith
  have hAhi : T'.pl.Agrad k (T'.pl.manStart (k + 1)) ≤ 1.013 * T'.pl.Aflat4 (k + 1) := by
    nlinarith [hexitA, hAf4lo, hexp1, hAk]
  have hAlo' : 0.9872 * T'.pl.Aflat4 (k + 1) ≤ T'.pl.Agrad k (T'.pl.manStart (k + 1)) := by
    nlinarith [hAlo, hAf4hi, hexp2, hAk]
  have hls : T'.pl.levelScale k = Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) /
      (Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) * T'.pl.khat k (T'.pl.manStart (k + 1))) := by rfl
  have hden : 0 < Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) := Real.sqrt_pos.2 (mul_pos hκ hAf4pos)
  have hsqhi : Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) ≤
      1.0065 * Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) := by
    have hle : κc * T'.pl.Agrad k (T'.pl.manStart (k + 1)) ≤
        1.013 * (κc * T'.pl.Aflat4 (k + 1)) := by nlinarith [hAhi, hκ]
    have h1 := Real.sqrt_le_sqrt hle
    rw [Real.sqrt_mul (show (0 : ℝ) ≤ 1.013 by norm_num)] at h1
    have h2 : Real.sqrt 1.013 ≤ 1.0065 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))
  have hsqlo : 0.9935 * Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) ≤
      Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) := by
    have hle : 0.9872 * (κc * T'.pl.Aflat4 (k + 1)) ≤
        κc * T'.pl.Agrad k (T'.pl.manStart (k + 1)) := by nlinarith [hAlo', hκ]
    have h1 := Real.sqrt_le_sqrt hle
    rw [Real.sqrt_mul (show (0 : ℝ) ≤ 0.9872 by norm_num)] at h1
    have h2 : 0.9935 ≤ Real.sqrt 0.9872 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    exact (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)).trans h1
  have hLS : 0.95 ≤ T'.pl.levelScale k ∧ T'.pl.levelScale k ≤ 1.014 := by
    rw [hls]
    constructor
    · rw [le_div_iff₀ (mul_pos hden hk0)]
      calc 0.95 * (Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) * T'.pl.khat k (T'.pl.manStart (k + 1)))
          ≤ 0.9935 * Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) := by
            nlinarith [hden.le, mul_le_mul_of_nonneg_left hkhatms' hden.le]
        _ ≤ _ := hsqlo
    · rw [div_le_iff₀ (mul_pos hden hk0)]
      calc Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) ≤
            1.0065 * Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) := hsqhi
        _ ≤ 1.014 * (Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) *
            T'.pl.khat k (T'.pl.manStart (k + 1))) := by
            nlinarith [hden.le, mul_le_mul_of_nonneg_left hkhatms hden.le]
  refine ⟨hG, hW, hrat, hψ, hexitA, ⟨?_, ?_⟩, hLS⟩
  · rw [mul_div_assoc]; exact mul_nonneg (by linarith [hLS.1]) hratio_nn
  · rw [mul_div_assoc]
    calc T'.pl.levelScale k * (T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
        (T'.pl.manStart (k + 1)))
        ≤ 1.014 * 1.4343 := mul_le_mul hLS.2 (by linarith) hratio_nn (by norm_num)
      _ ≤ 3 / 2 := by norm_num

end Chain
end Tower
end EulerBlowup.Ring
