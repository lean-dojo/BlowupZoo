/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.SmoothODE
import EulerBlowup.Evolution.MemberRuns.TopLayer
import EulerBlowup.Evolution.StageLaws.RecipeSmooth
import EulerBlowup.TowerData.CentreWeight
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.Evolution.LocalStep.Glue

/-!
# Smoothness across the stage time

The glued state is smooth across the stage time: ψ, the centre and the base phase offset are smooth
on `[0, t_k + ε]` for some `ε > 0` (`local_step_aux_join`). Before the manoeuvre the rate of `lawU`
is the rate of the base law `lawW`, and the weighted velocity of the first `k + 1` layers depends
only on their centre weights. The new solution is flat to every order at the stage time, so a
function that agrees with a smooth one before the junction and stays within `C (s - c)^(n + 1)` of
it after is `C^n` across.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Evolution
open BoussinesqBlowup.Layer
open BoussinesqBlowup.Evolution.Tower (PhaseData PhaseBox slowOf svOf)

/-- Before the manoeuvre starts, the rate of `lawU` is the rate of the base law `lawW`. -/
private theorem local_step_aux_join_aux_rateOf {g : RingGeom} (F : Frame g)
    (Kop : (R2 → ℝ) → R2 → R2)
    (Pr : Profiles) (κc : ℝ)
    (ops : RingRecipeOps g Pr κc) (pd : PhaseData) (RJ : ℝ) (hsv : 1 ≤ svOf pd) (hϖ : 0 ≤ pd.varpi)
    (t₀ : ℝ) (υh : ℝ → ℝ) (Z : ℝ → E F) (t : ℝ) (ht : t ≤ pd.manStart) :
    rateOf F Kop Pr κc ops (lawU F pd RJ) t₀ υh Z t =
      rateOf F Kop Pr κc ops (lawW F RJ) t₀ υh Z t := by
  unfold rateOf
  have hP : (fun υ : ℝ → ℝ ↦ ContinuousOn υ (Icc 0 t) ∧ (∀ s ∈ Icc 0 (min t₀ t), υ s = υh s) ∧
        ∀ s ∈ Icc t₀ t, υ s = rateMap F Kop Pr κc ops (lawU F pd RJ) Z υ s) =
      (fun υ : ℝ → ℝ ↦ ContinuousOn υ (Icc 0 t) ∧ (∀ s ∈ Icc 0 (min t₀ t), υ s = υh s) ∧
        ∀ s ∈ Icc t₀ t, υ s = rateMap F Kop Pr κc ops (lawW F RJ) Z υ s) := by
    funext υ
    have hs : ∀ s ∈ Icc t₀ t, rateMap F Kop Pr κc ops (lawU F pd RJ) Z υ s =
        rateMap F Kop Pr κc ops (lawW F RJ) Z υ s :=
      fun s hs ↦ local_step_repack_aux_lawU_le F pd RJ hsv hϖ s (hs.2.trans ht) _ _ _
    simp only [eq_iff_iff]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun s hs' ↦ (h3 s hs').trans (hs s hs')⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun s hs' ↦ (h3 s hs').trans (hs s hs').symm⟩⟩
  rw [hP]

/-- Runs that agree up to stage `k` have the same centre weights for the layers up to `k`. -/
private theorem local_step_aux_join_aux_cwEq {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T T' : Tower.TowerData g κc Pr) (k : ℕ)
    (hA : T.pl.AgreesUpTo T'.pl k) (htmono : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j)
    (hms : ∀ m, 1 ≤ m → m ≤ k → T.pl.manStart m ≤ T.pl.t k) :
    ∀ m, m ≤ k → ∀ t, Tower.TowerData.cwt T' m t = Tower.TowerData.cwt T m t := by
  intro m hm t
  apply Tower.TowerData.cwt_congr_of_slow
  intro hm0
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 hm0
  set s := T.pl.manStart m
  have hs : s ≤ T.pl.t k := hms m hm1 hm
  have hP : ∀ i, i ≤ k → T'.pl.P i = T.pl.P i := fun i hi ↦ (hA.params i hi).1
  have hbase : T'.pl.base = T.pl.base := hA.base
  have hman : T'.pl.manStart m = s := (hA.times m hm).2
  have hN : ∀ i, i ≤ k → T'.pl.N i = T.pl.N i := fun i hi ↦ by
    unfold Tower.TowerData.N; rw [hbase]; split_ifs <;> [rfl; rw [hP i hi]]
  have htIn : T'.pl.tIn (m - 1) = T.pl.tIn (m - 1) := by
    unfold Tower.TowerData.tIn
    rcases Nat.lt_or_ge (m - 1) 1 with h | _
    · have : m - 1 - 1 = 0 := by omega
      rw [this]; exact (hA.times 0 (by omega)).1
    · exact (hA.times (m - 1 - 1) (by omega)).1
  have htIn_le : T.pl.tIn (m - 1) ≤ T.pl.t k := by
    unfold Tower.TowerData.tIn; exact htmono _ _ (by omega) le_rfl
  have hxiN : T'.pl.xiN (m - 1) s = T.pl.xiN (m - 1) s := by
    unfold Tower.TowerData.xiN
    rw [hA.control s hs, ((hA.fields (m - 1) (by omega) s hs)).2.2.2]
  have hgrowth : T'.pl.growth (m - 1) s = T.pl.growth (m - 1) s := by
    unfold Tower.TowerData.growth; rw [htIn, (hA.kin (m - 1) (by omega) _ htIn_le s hs).2]
  have hramp : T'.pl.ramp (m - 1) s = T.pl.ramp (m - 1) s := by
    unfold Tower.TowerData.ramp; rw [htIn, hN (m - 1 - 1) (by omega)]
  have hTheta : T'.pl.Theta (m - 1) s = T.pl.Theta (m - 1) s := by
    unfold Tower.TowerData.Theta; rw [hbase, hramp, hgrowth]
    split_ifs with h0
    · rfl
    · rw [hP (m - 1) (by omega)]
  have hAg : T'.pl.Agrad (m - 1) s = T.pl.Agrad (m - 1) s := by
    unfold Tower.TowerData.Agrad Tower.TowerData.xi; rw [hTheta, hN (m - 1) (by omega), hxiN]
  unfold Tower.TowerData.slow Tower.TowerData.psi0
  rw [show m - 1 + 1 = m by omega, hP m hm, hman, hAg]

/-- Adding layer `k + 1` to the weighted velocity adds its weighted velocity at the centre. -/
private theorem local_step_aux_join_aux_U12 {g : RingGeom} (F : Frame g) (Kop : (R2 → ℝ) → R2 → R2)
    (Pr : Profiles) (κc : ℝ)
    (ops : RingRecipeOps g Pr κc) (cw : ℕ → ℝ → ℝ) (Z : ℝ → E F) (υ : ℝ → ℝ) (t : ℝ) (y : R2) :
    UltAtW F cw Z υ (F.k + 2) (fieldsUpTo F Kop Pr κc ops Z υ (F.k + 2)) t y =
      UltAtW F cw Z υ (F.k + 1) (fieldsUpTo F Kop Pr κc ops Z υ (F.k + 1)) t y +
        cw (F.k + 1) t • (fieldOf F Kop Pr κc ops Z υ (F.k + 1)).v t
          (y - nodeN F Z (F.k + 1) t) := by
  unfold UltAtW
  rw [Fin.sum_univ_castSucc]
  simp only [fieldsUpTo_apply, Fin.val_last, Fin.val_castSucc]
  rw [add_assoc]

/-- The weighted velocity of the first `k + 1` layers only depends on their centre weights. -/
private theorem local_step_aux_join_aux_UW {g : RingGeom} (F : Frame g) (cw cw' : ℕ → ℝ → ℝ)
    (Z : ℝ → E F) (υ : ℝ → ℝ)
    (fs : Fin (F.k + 1) → LFr) (t : ℝ) (y : R2) (hcw : ∀ m, m ≤ F.k → cw' m t = cw m t) :
    UltAtW F cw' Z υ (F.k + 1) fs t y = UltAtW F cw Z υ (F.k + 1) fs t y := by
  unfold UltAtW
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hcw i.val (Nat.lt_succ_iff.1 i.isLt)]

/-- The first component of the tower field is the rate of the steering law. -/
private theorem local_step_aux_join_aux_G0fst {g : RingGeom} (F : Frame g)
    (Kop : (R2 → ℝ) → R2 → R2)
    (Pr : Profiles) (κc : ℝ)
    (ops : RingRecipeOps g Pr κc) (φ : SteeringLaw F) (cw : ℕ → ℝ → ℝ) (t : ℝ)
    (Z : ℝ → E F) (υ : ℝ → ℝ) :
    (G0 F Kop Pr κc ops φ cw t Z υ).1 = rateMap F Kop Pr κc ops φ Z υ t := rfl

/-- The components of the tower field other than the centre do not depend on the centre weights. -/
private theorem local_step_aux_join_aux_G0cw {g : RingGeom} (F : Frame g) (Kop : (R2 → ℝ) → R2 → R2)
    (Pr : Profiles) (κc : ℝ)
    (ops : RingRecipeOps g Pr κc) (φ : SteeringLaw F) (cw cw' : ℕ → ℝ → ℝ) (t : ℝ)
    (Z : ℝ → E F) (υ : ℝ → ℝ) :
    (G0 F Kop Pr κc ops φ cw t Z υ).2.1 = (G0 F Kop Pr κc ops φ cw' t Z υ).2.1 ∧
    (G0 F Kop Pr κc ops φ cw t Z υ).2.2.2.2.1 = (G0 F Kop Pr κc ops φ cw' t Z υ).2.2.2.2.1 ∧
    (G0 F Kop Pr κc ops φ cw t Z υ).2.2.2.2.2 = (G0 F Kop Pr κc ops φ cw' t Z υ).2.2.2.2.2 :=
      ⟨rfl, rfl, rfl⟩

/-- Flatness at the junction: near the stage time `t_k`, the new solution and the merge of the lower
rows with the old run differ by at most `C (s - t_k)^(N + 1)` for every `N`. -/
private theorem local_step_aux_join_aux_flat {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ) (T T' : Tower.TowerData g κc Pr)
    (b : Tower.RingBaseParams g) (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀)) (k : ℕ)
    (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (Γ : StepConsts k)
    (η : ℝ) (hη : 0 < η)
    (htk0' : 0 < T.pl.t k)
    (hroom : (T.pl.t k) + η ≤ Γ.box.Tera)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c pn.β
      pn.Λ pn.aPrev (T.pl.t k))
    (hSF : StepFacts Kop χ₀ hχ T T' b k pn c (T.pl.t k) Γ)
    (hself : T.SelfRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop k)
    (hB : T.BaseOKRing Cg b) (pd : PhaseData)
    (hpd : pd.InBox Γ.box) (hsv : 1 ≤ svOf pd)
    (hcons : PhaseConsistent T' k c (T.pl.t k) η Γ.box pd)
    (f : ℝ → E (frameOf T b k pn Γ.box.Tera))
    (hadm : Kit.VolterraAdm 0 (T.pl.t k) ((T.pl.t k) + η) (historyOf T T' b k pn Γ.box.Tera)
      (Region (frameOf T b k pn Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) f)
    (hode : ∀ t ∈ Icc (T.pl.t k) ((T.pl.t k) + η),
      HasDerivWithinAt f (G (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) (Tower.TowerData.cwt T')
        (T.pl.t k) (rateHist T') t f) (Icc (T.pl.t k) ((T.pl.t k) + η)) t)
    (hcompat : rateHist T' (T.pl.t k) =
      rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
      (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ)
      (historyOf T T' b k pn Γ.box.Tera) (rateHist T') (T.pl.t k))
    (hmsle : ∀ m, 1 ≤ m → m ≤ k → T.pl.manStart m ≤ T.pl.t k) :
    ∃ ε > 0, ε < η ∧ ContDiffOn ℝ ∞ T.pl.ψ (Icc 0 (T.pl.t k + ε)) ∧
      ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t k + ε)) ∧
      ContDiffOn ℝ ∞ T.basePhaseOff (Icc 0 (T.pl.t k + ε)) ∧
      (∀ s ∈ Icc 0 (T.pl.t k), LowerEq (frameOf T b k pn Γ.box.Tera)
        (historyOf T T b k pn Γ.box.Tera s) (historyOf T T' b k pn Γ.box.Tera s)) ∧
      (∀ s ∈ Icc 0 (T.pl.t k), lowerMerge (frameOf T b k pn Γ.box.Tera)
        (historyOf T T b k pn Γ.box.Tera s) (f s) =
        historyOf T T' b k pn Γ.box.Tera s) ∧
      Kit.VolterraAdm 0 (T.pl.t k) (T.pl.t k + ε) (historyOf T T' b k pn Γ.box.Tera)
        (Region (frameOf T b k pn Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀)
        (fun s ↦ lowerMerge (frameOf T b k pn Γ.box.Tera)
          (historyOf T T b k pn Γ.box.Tera s) (f s)) ∧
      (∀ s ∈ Icc 0 (T.pl.t k + ε),
        rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (T.pl.t k) (rateHist T')
        (fun s ↦ lowerMerge (frameOf T b k pn Γ.box.Tera) (historyOf T T b k pn Γ.box.Tera s) (f s))
          s = rateHist T s) ∧
      (∀ s, (lowerMerge (frameOf T b k pn Γ.box.Tera) (historyOf T T b k pn Γ.box.Tera s) (f s)).1 =
        T.pl.ψ s) ∧
      ∀ N : ℕ, ∃ C : ℝ, ∀ s ∈ Icc (T.pl.t k) (T.pl.t k + ε),
        ‖f s - lowerMerge (frameOf T b k pn Γ.box.Tera) (historyOf T T b k pn Γ.box.Tera s) (f s)‖ ≤
          C * (s - T.pl.t k) ^ (N + 1) := by
  classical
  obtain ⟨c', hstage, -, -, -, ε₀, hε₀, hrun0, hreg0, hψT, hlawT⟩ := hself
  obtain ⟨hagr, -, -, -, hmsgt, -⟩ := id hrun
  have htk0 : 0 ≤ T.pl.t k := hSF.tk_nonneg
  have hk : 1 ≤ k := hSF.hk
  have hF := hSF.frameOK
  have hbox := hSF.boxOK
  have hA : T.pl.t k < T'.pl.manStart (k + 1) := hmsgt
  have hmanF : T.pl.t k + η ≤ pd.manStart := hcons.man_future hA
  have hϖ0 : 0 < pd.varpi := hbox.varpi.trans_le hpd.varpi.1
  have hRJ : 0 ≤ Γ.RJ := by
    have h := (norm_nonneg _).trans ((hSF.gradJ (T.pl.t k) ⟨le_rfl, le_rfl⟩ ⟨0, by omega⟩).1)
    linarith [hSF.ρ_pos]
  obtain ⟨Lw, Mw, -, -, hlawW⟩ :=
    lawW_reg (frameOf T b k pn Γ.box.Tera) Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hF.R_nonneg hF.c_pos hRJ
  have htIn : ∀ j, j ≤ k + 1 → (frameOf T b k pn Γ.box.Tera).tIn j = T.pl.tIn j := fun j hj ↦ by
    change T.pl.tIn (min j (k + 1)) = T.pl.tIn j; rw [min_eq_left hj]
  have htIn_le : ∀ j, j ≤ k + 1 → T.pl.tIn j ≤ T.pl.t k := fun j hj ↦ by
    have := hF.tIn_mono j (k + 1) hj; rw [htIn j hj, htIn (k + 1) le_rfl] at this
    simpa [Tower.TowerData.tIn] using this
  have htIn0 : ∀ j, j ≤ k + 1 → 0 ≤ T.pl.tIn j := fun j hj ↦ by
    have := (hF.tIn_mem j hj).1; rwa [htIn j hj] at this
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, _, -, hkin0, -, hsteer0, hreal0, hNK0, -⟩ := hrun0
  have hkk : k - 1 + 1 = k := by omega
  have hυeq : ∀ s ∈ Icc 0 (T.pl.t k), rateHist T s = rateHist T' s := by
    intro s hs
    rcases lt_or_eq_of_le hs.2 with hlt | heq
    · change deriv T.pl.ψ s = deriv T'.pl.ψ s
      refine Filter.EventuallyEq.deriv_eq
          (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun y hy ↦ ?_)
      exact (hagr.pl.control y (le_of_lt hy)).symm
    · rw [heq]; exact hagr.pl.control_deriv.symm
  have hWh : ∀ s ∈ Icc 0 (T.pl.t k),
      LowerEq (frameOf T b k pn Γ.box.Tera) ((historyOf T T b k pn Γ.box.Tera) s)
      ((historyOf T T' b k pn Γ.box.Tera) s) := by
    intro s hs
    refine ⟨(hagr.pl.control s hs.2).symm, ?_, ?_, (hagr.site s hs.2).symm,
        fun j hj ↦ ?_, fun i hi ↦ ?_⟩
    · change T.pl.Om0 s = T'.pl.Om0 s
      unfold Tower.TowerData.Om0
      rw [hagr.pl.base]
      congr 1
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hs.1] at hτ
      show Real.sin (T.pl.ψ τ) = Real.sin (T'.pl.ψ τ)
      rw [hagr.pl.control τ (hτ.2.trans hs.2)]
    · change T.basePhaseOff s = T'.basePhaseOff s
      unfold Tower.TowerData.basePhaseOff
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hs.1] at hτ
      have hτk : τ ≤ T.pl.t k := hτ.2.trans hs.2
      have hxi : T.pl.xiN 0 τ = T'.pl.xiN 0 τ := by
        simp only [Tower.TowerData.xiN, ite_true]; rw [hagr.pl.control τ hτk]
      have hxd : T.xcDot τ = T'.xcDot τ := by
        rcases lt_or_eq_of_le hτk with hlt | heq
        · change derivWithin T.xc (Ici 0) τ = derivWithin T'.xc (Ici 0) τ
          refine Filter.EventuallyEq.derivWithin_eq ?_ (hagr.site τ hτk).symm
          exact Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt))
            fun y hy ↦ (hagr.site y (le_of_lt hy)).symm
        · rw [heq]; exact hagr.site_deriv.symm
      change inner ℝ (T.pl.xiN 0 τ) (T.xcDot τ) = inner ℝ (T'.pl.xiN 0 τ) (T'.xcDot τ)
      rw [hxi, hxd]
    · have hjk : j.val ≤ k := hj
      have hle : max s (T.pl.tIn j.val) ≤ T.pl.t k := max_le hs.2 (htIn_le j.val (by omega))
      exact (hagr.nodes j.val hjk _ hle).symm
    · have hik : i.val + 1 ≤ k := hi
      have hle : max s (T.pl.tIn (i.val + 1)) ≤ T.pl.t k :=
        max_le hs.2 (htIn_le (i.val + 1) (by omega))
      have hX := (hagr.pl.fields (i.val + 1) hik _ hle).2.2.2
      have hK := hagr.pl.kin (i.val + 1) hik (T.pl.tIn (i.val + 1)) (htIn_le _ (by omega)) _ hle
      change (_, _, _) = (_, _, _)
      rw [hX, hK.1, hK.2]
  set H : ℝ → E (frameOf T b k pn Γ.box.Tera) :=
    fun s ↦ lowerMerge (frameOf T b k pn Γ.box.Tera) ((historyOf T T b k pn Γ.box.Tera) s) (f s)
  have hHh : ∀ s ∈ Icc 0 (T.pl.t k), H s = (historyOf T T' b k pn Γ.box.Tera) s := fun s hs ↦ by
    change lowerMerge (frameOf T b k pn Γ.box.Tera) ((historyOf T T b k pn Γ.box.Tera) s) (f s) = _
    rw [hadm.hist s hs, window_join_aux_congr (frameOf T b k pn Γ.box.Tera) (hWh s hs),
        window_join_aux_self]
  have hHW : ∀ s, LowerEq (frameOf T b k pn Γ.box.Tera) ((historyOf T T b k pn Γ.box.Tera) s)
      (H s) := fun s ↦ window_join_aux_lower (frameOf T b k pn Γ.box.Tera) _ _
  obtain ⟨ε₁, hε₁0, hε₁0', hε₁η⟩ : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ < ε₀ ∧ ε₁ < η :=
    ⟨min ε₀ η / 2, by positivity, by linarith [min_le_left ε₀ η, lt_min hε₀ hη],
      by linarith [min_le_right ε₀ η, lt_min hε₀ hη]⟩
  have hI₁ : Icc 0 (T.pl.t k + ε₁) ⊆ Icc 0 (T.pl.t k + ε₀) := Icc_subset_Icc_right (by linarith)
  have hfcont : ContinuousOn f (Icc 0 (T.pl.t k + ε₁)) :=
    hadm.cont.mono (Icc_subset_Icc_right (by linarith))
  have hf5 : ContinuousOn (fun s ↦ (f s).2.2.2.2.1) (Icc 0 (T.pl.t k + ε₁)) :=
    (continuous_fst.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp continuous_snd)))).comp_continuousOn hfcont
  have hf6 : ContinuousOn (fun s ↦ (f s).2.2.2.2.2) (Icc 0 (T.pl.t k + ε₁)) :=
    (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp continuous_snd)))).comp_continuousOn hfcont
  have cψ : ContinuousOn T.pl.ψ (Icc 0 (T.pl.t k + ε₁)) := hψT.continuousOn.mono hI₁
  have cOm : ContinuousOn T.pl.Om0 (Icc 0 (T.pl.t k + ε₁)) := by
    have hi : IntegrableOn (fun τ ↦ Real.sin (T.pl.ψ τ)) (uIcc 0 (T.pl.t k + ε₁)) := by
      rw [uIcc_of_le (by linarith)]
      exact (Real.continuous_sin.comp_continuousOn cψ).integrableOn_Icc
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) hi
    rw [uIcc_of_le (by linarith)] at h
    exact continuousOn_const.mul h
  have cxd : ContinuousOn T.xcDot (Icc 0 (T.pl.t k + ε₁)) := hNK0.centre_cont.mono hI₁
  have cc0 : ContinuousOn T.basePhaseOff (Icc 0 (T.pl.t k + ε₁)) := by
    have hxi : ContinuousOn (fun τ ↦ T.pl.xiN 0 τ) (Icc 0 (T.pl.t k + ε₁)) := by
      simp only [Tower.TowerData.xiN, ite_true]
      exact Evolution.Tower.lawU_smooth_aux_frameE2.continuous.comp_continuousOn cψ
    have hi : IntegrableOn (fun τ ↦ inner ℝ (T.pl.xiN 0 τ) (T.xcDot τ))
        (uIcc 0 (T.pl.t k + ε₁)) := by
      rw [uIcc_of_le (by linarith)]
      exact (hxi.inner cxd).integrableOn_Icc
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) hi
    rw [uIcc_of_le (by linarith)] at h
    exact h
  have cxc : ContinuousOn T.xc (Icc 0 (T.pl.t k + ε₁)) :=
    fun s hs ↦ ((hNK0.centre s (hI₁ hs)).continuousWithinAt).mono hI₁
  have cnode : ∀ j, j ≤ k →
      ContinuousOn (fun s ↦ T.node j (max s (T.pl.tIn j))) (Icc 0 (T.pl.t k + ε₁)) := by
    intro j hj
    refine ((hNK0.nodes_C1 j (by omega)).continuousOn).comp
        ((continuous_id.max continuous_const).continuousOn) fun s hs ↦ ?_
    exact ⟨le_max_right _ _, max_le (hI₁ hs).2 ((htIn_le j (by omega)).trans (by linarith))⟩
  have clay : ∀ i : Fin (k + 1), i.val + 1 ≤ k →
      ContinuousOn (fun s ↦ ((historyOf T T b k pn Γ.box.Tera) s).2.2.2.2.2 i)
        (Icc 0 (T.pl.t k + ε₁)) := by
    intro i hi
    have hm1 : 1 ≤ i.val + 1 := by omega
    have hmaps : MapsTo (fun s ↦ (max s (T.pl.tIn (i.val + 1)), T.pl.tIn (i.val + 1)))
        (Icc 0 (T.pl.t k + ε₁))
        (Icc (T.pl.tIn (i.val + 1)) (T.pl.t k + ε₀) ×ˢ Icc
          (T.pl.tIn (i.val + 1)) (T.pl.t k + ε₀)) := fun s hs ↦
      ⟨⟨le_max_right _ _, max_le (hI₁ hs).2 ((htIn_le _ (by omega)).trans (by linarith))⟩,
        ⟨le_rfl, (htIn_le _ (by omega)).trans (by linarith)⟩⟩
    have hpair : ContinuousOn (fun s ↦ (max s (T.pl.tIn (i.val + 1)), T.pl.tIn (i.val + 1)))
        (Icc 0 (T.pl.t k + ε₁)) :=
      ((continuous_id.max continuous_const).continuousOn).prodMk continuousOn_const
    obtain ⟨hΦc, hRc, -⟩ := hkin0 (i.val + 1) hm1 (by omega)
    obtain ⟨R, hKR, -⟩ := hreal0 (i.val + 1) hm1 (by omega)
    have key : ∀ (M' : ℕ) (_ : (T.pl.P (i.val + 1)).M = M'),
        ContinuousOn (fun s ↦ Analysis.jet M' (T.pl.X (i.val + 1) (max s (T.pl.tIn (i.val + 1)))))
          (Icc 0 (T.pl.t k + ε₁)) := by
      intro M' hM; subst hM
      have hXt : ContinuousOn R.Xt (Icc (T.pl.tIn (i.val + 1)) (T.pl.t k + ε₀)) :=
        fun t ht ↦ (R.phase.solves t ht).continuousWithinAt
      refine (hXt.comp ((continuous_id.max continuous_const).continuousOn) fun s hs ↦
          (hmaps hs).1).congr fun s hs ↦ ?_
      have hX : T.pl.X (i.val + 1) (max s (T.pl.tIn (i.val + 1))) =
          Analysis.Poly.eval (R.Xt (max s (T.pl.tIn (i.val + 1)))) :=
        funext fun x ↦ (hKR.X_eq _ (hmaps hs).1 x).symm
      change Analysis.jet _ (T.pl.X (i.val + 1) (max s (T.pl.tIn (i.val + 1)))) = R.Xt _
      rw [hX]; exact Analysis.D3_1_jet_eval _ _
    have hM : (T.pl.P (i.val + 1)).M = ((if i.val + 1 ≤ k then T.pl.P (i.val + 1) else pn)).M := by
      rw [ite_eq_left hi]
    have e : ∀ s, ((historyOf T T b k pn Γ.box.Tera) s).2.2.2.2.2 i =
        (Analysis.jet ((if i.val + 1 ≤ k then T.pl.P (i.val + 1) else pn)).M
          (T.pl.X (i.val + 1) (max s (T.pl.tIn (i.val + 1)))),
          T.pl.Phi (i.val + 1) (max s (T.pl.tIn (i.val + 1))) (T.pl.tIn (i.val + 1)),
          T.pl.Rhat (i.val + 1) (max s (T.pl.tIn (i.val + 1)))
            (T.pl.tIn (i.val + 1))) := fun s ↦ rfl
    refine ContinuousOn.congr
        ((key _ hM).prodMk ((hΦc.comp hpair hmaps).prodMk (hRc.comp hpair hmaps))) fun s _ ↦ ?_
    rw [e]; rfl
  have hHcont : ContinuousOn H (Icc 0 (T.pl.t k + ε₁)) := by
    refine ContinuousOn.congr (f := fun s ↦ (T.pl.ψ s, T.pl.Om0 s, T.basePhaseOff s, T.xc s,
      (fun j : Fin (k + 2) ↦
        if j.val ≤ k then T.node j.val (max s (T.pl.tIn j.val)) else (f s).2.2.2.2.1 j),
      (fun i : Fin (k + 1) ↦
        if i.val + 1 ≤
        k then ((historyOf T T b k pn Γ.box.Tera) s).2.2.2.2.2 i else (f s).2.2.2.2.2 i))) ?_
        (fun s _ ↦ rfl)
    refine cψ.prodMk (cOm.prodMk (cc0.prodMk (cxc.prodMk (ContinuousOn.prodMk ?_ ?_))))
    · refine continuousOn_pi.2 fun j ↦ ?_
      by_cases hj : j.val ≤ k
      · simp only [ite_eq_left hj]; exact cnode j.val hj
      · simp only [ite_eq_right hj]; exact (continuous_apply j).comp_continuousOn hf5
    · refine continuousOn_pi.2 fun i ↦ ?_
      by_cases hi : i.val + 1 ≤ k
      · simp only [ite_eq_left hi]; exact clay i hi
      · simp only [ite_eq_right hi]; exact (continuous_apply i).comp_continuousOn hf6
  have hυTc : ContinuousOn (rateHist T) (Icc 0 (T.pl.t k + ε₁)) := by
    have h1 : ContinuousOn (rateHist T) (Icc 0 (T.pl.t k)) :=
      hSF.histOK.rate_cont.congr fun s hs ↦ hυeq s hs
    have hd : ContinuousOn (derivWithin T.pl.ψ (Icc 0 (T.pl.t k + ε₀))) (Icc 0 (T.pl.t k + ε₀)) :=
      (hψT.derivWithin (uniqueDiffOn_Icc (by linarith)) (m := 0) (by simp)).continuousOn
    have h2 : ContinuousOn (rateHist T) (Icc (T.pl.t k) (T.pl.t k + ε₁)) := by
      refine (hd.mono (Icc_subset_Icc htk0 (by linarith))).congr fun s hs ↦ ?_
      change deriv T.pl.ψ s = derivWithin T.pl.ψ (Icc 0 (T.pl.t k + ε₀)) s
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds (htk0'.trans_le hs.1) (by linarith [hs.2]))]
    have h := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc htk0 (by linarith)] at h
  obtain ⟨εb, hεb, hεbε₁, hballb, hrateb⟩ : ∃ ε > 0, ε ≤ ε₁ / 2 ∧
      (∀ s ∈ Icc (T.pl.t k) (T.pl.t k + ε),
        ‖H s - (historyOf T T' b k pn Γ.box.Tera) (T.pl.t k)‖ ≤ Γ.r) ∧
      (∀ s ∈ Icc (T.pl.t k) (T.pl.t k + ε), |rateHist T s| ≤ Γ.Mυ) := by
    have htkI : T.pl.t k ∈ Icc 0 (T.pl.t k + ε₁) := ⟨htk0, by linarith⟩
    obtain ⟨δ₁, hδ₁, hH⟩ := Metric.continuousWithinAt_iff.1 (hHcont _ htkI) Γ.r hSF.r_pos
    obtain ⟨δ₂, hδ₂, hυ⟩ := Metric.continuousWithinAt_iff.1 (hυTc _ htkI) 1 one_pos
    refine ⟨min (ε₁ / 2) (min δ₁ δ₂ / 2), by positivity, min_le_left _ _,
        fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · have hsI : s ∈ Icc 0 (T.pl.t k + ε₁) :=
        ⟨htk0.trans hs.1, by linarith [hs.2, min_le_left (ε₁ / 2) (min δ₁ δ₂ / 2)]⟩
      have hds : dist s (T.pl.t k) < δ₁ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
        linarith [hs.2, min_le_right (ε₁ / 2) (min δ₁ δ₂ / 2), min_le_left δ₁ δ₂]
      have h := hH hsI hds
      rw [dist_eq_norm, hHh _ ⟨htk0, le_rfl⟩] at h
      exact h.le
    · have hsI : s ∈ Icc 0 (T.pl.t k + ε₁) :=
        ⟨htk0.trans hs.1, by linarith [hs.2, min_le_left (ε₁ / 2) (min δ₁ δ₂ / 2)]⟩
      have hds : dist s (T.pl.t k) < δ₂ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
        linarith [hs.2, min_le_right (ε₁ / 2) (min δ₁ δ₂ / 2), min_le_right δ₁ δ₂]
      have h := hυ hsI hds
      rw [Real.dist_eq] at h
      have h0 : |rateHist T (T.pl.t k)| ≤ Γ.Mυ - 2 := by
        rw [hυeq _ ⟨htk0, le_rfl⟩]; exact hSF.hist_rate _ ⟨htk0, le_rfl⟩
      have := abs_sub_abs_le_abs_sub (rateHist T s) (rateHist T (T.pl.t k))
      linarith
  set ε : ℝ := εb / 2 with hεdef
  have hε : 0 < ε := by positivity
  have hball : ∀ s ∈ Icc (T.pl.t k) (T.pl.t k + ε),
      ‖H s - (historyOf T T' b k pn Γ.box.Tera) (T.pl.t k)‖ ≤ Γ.r :=
    fun s hs ↦ hballb s ⟨hs.1, hs.2.trans (by linarith)⟩
  have hrate : ∀ s ∈ Icc (T.pl.t k) (T.pl.t k + ε), |rateHist T s| ≤ Γ.Mυ :=
    fun s hs ↦ hrateb s ⟨hs.1, hs.2.trans (by linarith)⟩
  have hεη : ε < η := by linarith
  have hεb0le : T.pl.t k + εb ≤ T.pl.t k + ε₀ := by linarith
  have hεbT : T.pl.t k + εb ≤ Γ.box.Tera := by linarith
  have hHmemb : ∀ u ∈ Icc (T.pl.t k) (T.pl.t k + εb), H u ∈
      Region (frameOf T b k pn Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀ := fun u hu ↦
    hSF.mem (T.pl.t k) ⟨htk0, le_rfl⟩ (mem_closedBall.2 (by rw [dist_eq_norm]; exact hballb u hu))
  have hT' : T.pl.t k ≤ T.pl.t k + ε := by linarith
  have hTT : T.pl.t k + ε ≤ Γ.box.Tera := by linarith
  have hh : ContinuousOn (historyOf T T' b k pn Γ.box.Tera) (Icc 0 (T.pl.t k)) := hSF.cont
  have hhR : ∀ s ∈ Icc 0 (T.pl.t k), (historyOf T T' b k pn Γ.box.Tera) s ∈
      Region (frameOf T b k pn Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀ :=
    fun s hs ↦ hSF.mem s hs (mem_closedBall_self hSF.r_pos.le)
  have hfadm : Kit.VolterraAdm 0 (T.pl.t k) (T.pl.t k + ε) (historyOf T T' b k pn Γ.box.Tera)
      (Region (frameOf T b k pn Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) f :=
    ⟨hadm.hist, hadm.cont.mono (Icc_subset_Icc_right (by linarith)),
      fun s hs ↦ hadm.mem s ⟨hs.1, hs.2.trans (by linarith)⟩⟩
  have hHadm : Kit.VolterraAdm 0 (T.pl.t k) (T.pl.t k + ε) (historyOf T T' b k pn Γ.box.Tera)
      (Region (frameOf T b k pn Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) H :=
    ⟨hHh, hHcont.mono (Icc_subset_Icc_right (by linarith)),
      fun s hs ↦ hSF.mem (T.pl.t k) ⟨htk0, le_rfl⟩
        (mem_closedBall.2 (by rw [dist_eq_norm]; exact hball s hs))⟩
  have hcompatW : rateHist T' (T.pl.t k) =
      rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
      (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (historyOf T T' b k pn Γ.box.Tera) (rateHist T')
      (T.pl.t k) := by
    rw [hcompat]
    exact local_step_repack_aux_lawU_le (frameOf T b k pn Γ.box.Tera) pd Γ.RJ hsv hϖ0.le _
        (by linarith) _ _ _
  have hυTc' : ContinuousOn (rateHist T) (Icc 0 (T.pl.t k + ε)) :=
    hυTc.mono (Icc_subset_Icc_right (by linarith))
  have hυeq' : ∀ s ∈ Icc 0 (T.pl.t k), rateHist T s = rateHist T' s := hυeq
  have hrate' : ∀ s ∈ Icc 0 (T.pl.t k + ε), |rateHist T s| ≤ Γ.Mυ := by
    intro s hs
    rcases le_or_gt s (T.pl.t k) with hle | hlt
    · rw [hυeq s ⟨hs.1, hle⟩]; linarith [hSF.hist_rate s ⟨hs.1, hle⟩]
    · exact hrate s ⟨hlt.le, hs.2⟩
  have hJH : ∀ i : Fin (k + 1), ∀ t ∈ Icc (T.pl.t k) (T.pl.t k + ε),
      ‖siteGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) H
        (rateHist T) t i‖ < Γ.RJ ∧
      ‖nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) H
        (rateHist T) t i‖ < Γ.RJ :=
    hSF.gradBound (T.pl.t k) (T.pl.t k + ε) (historyOf T T' b k pn Γ.box.Tera) H (rateHist T')
      (rateHist T) htk0 hT' hTT hh hhR hSF.histOK
      hHadm hυTc' hυeq' hrate'
  have hWH' : ∀ s, LowerEq (frameOf T b k pn Γ.box.Tera) (H s)
      ((historyOf T T b k pn Γ.box.Tera) s) := fun s ↦ by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hHW s
    exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, fun j hj ↦ (h5 j hj).symm, fun i hi ↦ (h6 i hi).symm⟩
  have hokn : ∀ j, j ≤ k → ∀ u ∈ Icc 0 (T.pl.t k + εb),
      g.NodeOK (T.node j (max u (T.pl.tIn j))) := by
    intro j hj u hu
    rcases le_or_gt u (T.pl.t k) with hle | hlt
    · have hm := (hhR u ⟨hu.1, hle⟩).2.2.2.2.1 ⟨j, by change j < k + 2; omega⟩
      have hn := (historyOf_reads_fields Pr T T' b k pn Γ.box.Tera u).2.2.2.2.1 ⟨j,
          by show j < k + 2; omega⟩
      rw [show ((historyOf T T' b k pn Γ.box.Tera) u).2.2.2.2.1 ⟨j, _⟩ =
          T'.node j (max u (T.pl.tIn j)) from hn,
        hagr.nodes j hj _ (max_le hle (htIn_le j (by omega)))] at hm
      exact hm
    · have hm := (hHmemb u ⟨hlt.le, hu.2⟩).2.2.2.2.1 ⟨j, by change j < k + 2; omega⟩
      have : (H u).2.2.2.2.1 ⟨j, by change j < k + 2; omega⟩ = T.node j (max u (T.pl.tIn j)) := by
        change (if (⟨j, _⟩ : Fin (k + 2)).val ≤
            k then
            ((historyOf T T b k pn Γ.box.Tera) u).2.2.2.2.1 ⟨j, _⟩ else (f u).2.2.2.2.1 ⟨j, _⟩) = _
        rw [ite_eq_left (show j ≤ k from hj)]
        exact (historyOf_reads_fields Pr T T b k pn Γ.box.Tera u).2.2.2.2.1 ⟨j,
            by show j < k + 2; omega⟩
      rw [this] at hm; exact hm
  have ht00 : T.pl.tIn 0 = 0 := by change T.pl.t (0 - 1) = 0; exact hB.t_zero
  have hP : ∀ m, 1 ≤ m → m ≤ k → (frameOf T b k pn Γ.box.Tera).P m = T.pl.P m := fun m _ hm ↦ by
    change (if m ≤ k then T.pl.P m else pn) = T.pl.P m; rw [ite_eq_left hm]
  have hε0le : T.pl.t k + ε ≤ T.pl.t k + ε₀ := by linarith
  have hTb : T.pl.t k ≤ T.pl.t k + εb := by linarith
  have hsteerT : T.SteerAlongRun ηc (T.pl.t k + εb) := by
    have h : T.SteerAlongRun ηc (T.pl.t k + ε₀) := hsteer0
    exact ⟨h.1, fun t ht ↦ h.2 t ⟨ht.1, ht.2.trans hεb0le⟩⟩
  have hnodesT : ∀ m, m ≤ k → ∀ s ∈ Icc (T.pl.tIn m) (T.pl.t k + εb),
      HasDerivWithinAt (T.node m) (T.Vlt m s (T.nodeRel m s))
        (Icc (T.pl.tIn m) (T.pl.t k + εb)) s :=
    fun m hm s hs ↦
      (hNK0.nodes m (by omega) s ⟨hs.1, hs.2.trans hεb0le⟩ ((htIn0 m (by omega)).trans hs.1)).mono
      (Icc_subset_Icc_right hεb0le)
  have hrealT : ∀ m, 1 ≤ m → m ≤ k → T.RealisedAtRing Kop χ₀ m (T.pl.t k + εb) := fun m hm1 hm ↦
    Tower.realisedAtRing_restrict Kop χ₀ T m (T.pl.t k + ε₀) (T.pl.t k + εb)
      ⟨(htIn_le m (by omega)).trans hTb, hεb0le⟩ ((htIn_le m (by omega)).trans_lt (by linarith))
      (fun u hu ↦
        (hNK0.nodes m (by omega) u hu ((htIn0 m (by omega)).trans hu.1)).differentiableWithinAt)
      (hreal0 m hm1 (by omega))
  have hcocyT : ∀ m, 1 ≤ m → m ≤ k → ∀ s ∈ Icc (T.pl.tIn m) (T.pl.t k + εb),
      ∀ t' ∈ Icc (T.pl.tIn m) (T.pl.t k + εb),
      IsUnit (T.pl.Phi m s (T.pl.tIn m)) ∧
      T.pl.Phi m t' s = (T.pl.Phi m t' (T.pl.tIn m)).comp
        (Ring.inverse (T.pl.Phi m s (T.pl.tIn m))) ∧
      IsUnit (T.pl.Rhat m s (T.pl.tIn m)) ∧
      T.pl.Rhat m t' s = (T.pl.Rhat m t' (T.pl.tIn m)).comp
        (Ring.inverse (T.pl.Rhat m s (T.pl.tIn m))) :=
    fun m hm1 hm s hs t' ht' ↦
      (hkin0 m hm1 (by omega)).2.2 s ⟨hs.1, hs.2.trans hεb0le⟩ t' ⟨ht'.1, ht'.2.trans hεb0le⟩
  have hcentreT : ∀ t' ∈ Icc 0 (T.pl.t k + εb), HasDerivWithinAt T.xc
      (∑ m ∈ Finset.range (k + 1), (if T.pl.tIn m ≤ t' then T.cwt m t' • T.pl.uL m t' 0 else 0))
        (Icc 0 (T.pl.t k + εb)) t' := by
    intro t' ht'
    have h := hNK0.centre t' ⟨ht'.1, ht'.2.trans hεb0le⟩
    rw [show k - 1 + 2 = k + 1 by omega] at h
    exact h.mono (Icc_subset_Icc_right hεb0le)
  obtain ⟨_, _, _, -⟩ := run_solvesStagePre_aux_histL Cg Kop χ₀ hχ ηc T T b hηb k pn Γ
      (T.pl.t k + εb) (T.pl.t k)
    k (by omega) hF hεbT (by linarith) (fun m hm ↦ htIn_le m (by omega)) ht00 (fun _ _ ↦ rfl) rfl hP
      (fun _ _ _ ↦ rfl)
    hB hsteerT hrealT hcocyT hnodesT
    (fun m hm ↦ (hNK0.nodes_cont m (by omega)).mono (Icc_subset_Icc le_rfl hεb0le)) hokn
  have htlow : T.pl.t (k - 1) < T.pl.t k := by
    have h := hstage.tD_gt; rw [hkk] at h; exact h.1.trans h.2
  have hinsK : ∀ m, m ≤ k → T.pl.tIn m ≤ T.pl.t (k - 1) := fun m hm ↦ by
    have h := hF.tIn_mono m k hm; rw [htIn m (by omega), htIn k (by omega)] at h; exact h
  have hυlaw : ∀ t ∈ Icc (T.pl.t k) (T.pl.t k + ε),
      rateHist T t = rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) H (rateHist T) t := by
    intro t ht
    have ht0 : 0 ≤ t := htk0.trans ht.1
    have htb : t ∈ Ioo (T.pl.t (k - 1)) (T.pl.t k + εb) := ⟨htlow.trans_le ht.1, by linarith [ht.2]⟩
    have hdiff : DifferentiableAt ℝ T.pl.ψ t :=
      (hψT.differentiableOn (by simp)).differentiableAt
        (Icc_mem_nhds (htk0'.trans_le ht.1) (by linarith [ht.2]))
    have h1 := hlawT t ⟨ht.1, by linarith [ht.2]⟩
    have h2 : HasDerivWithinAt T.pl.ψ (deriv T.pl.ψ t) (Icc (T.pl.t k) (T.pl.t k + ε₀)) t :=
      hdiff.hasDerivAt.hasDerivWithinAt
    have hψS : deriv T.pl.ψ t = -(T.StrueR k t) :=
      (uniqueDiffOn_Icc (by linarith) t ⟨ht.1, by linarith [ht.2]⟩).eq_deriv _ h2 h1
    have hstr := run_solvesStagePre_aux_strainL Cg Kop χ₀ hχ ηc T T b hηb k pn Γ (T.pl.t k + εb)
        (T.pl.t (k - 1)) k
      (by omega) hF hεbT ((htIn0 k (by omega)).trans (le_of_eq rfl)) (by linarith) hinsK ht00
        (fun _ _ ↦ rfl) rfl hP
      (fun _ _ _ ↦ rfl) hB hsteerT hrealT hcocyT hnodesT
      (fun m hm ↦ (hNK0.nodes_cont m (by omega)).mono (Icc_subset_Icc_right hεb0le))
      hokn hk le_rfl t htb
    have hσ : 3 / 4 < sigW (frameOf T b k pn Γ.box.Tera) (H t) :=
      hSF.sigW_ok (T.pl.t k) ⟨le_rfl, le_rfl⟩ (H t)
        (mem_closedBall.2 (by rw [dist_eq_norm]; exact hball t ht))
    have hn : parentXi (frameOf T b k pn Γ.box.Tera) (H t) ≠ 0 := by
      intro h0; unfold sigW at hσ; rw [h0] at hσ; simp at hσ; linarith
    obtain ⟨hpx, hS0, -, hDh, -⟩ :=
      G_lower_congr_aux_lawArgs (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) t
          H (historyOf T T b k pn Γ.box.Tera) (rateHist T)
      (fun m hm ↦ by rw [htIn m hm]; exact htIn0 m hm) hF.tIn_mono
      (fun m hm ↦ by rw [htIn m hm]; exact (htIn_le m hm).trans ht.1) (fun s _ ↦ hWH' s)
    have hxiW : parentXi (frameOf T b k pn Γ.box.Tera) ((historyOf T T b k pn Γ.box.Tera) t) =
        T.pl.xiN k t :=
      (historyOf_reads T T b k pn Γ.box.Tera t (by simpa [Tower.TowerData.tIn] using ht.1)
        ((htIn_le k (by omega)).trans ht.1)).2.1
    have hnx : T.pl.xiN k t = parentXi (frameOf T b k pn Γ.box.Tera) (H t) := by rw [hpx, hxiW]
    rw [hnx, ← hDh, ← hS0] at hstr
    have hv : deriv T.pl.ψ t = inner ℝ (parentXi (frameOf T b k pn Γ.box.Tera) (H t))
        ((Dhat0 (frameOf T b k pn Γ.box.Tera)
          (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc
            (recipeOps g Pr κc χ₀ hχ) H (rateHist T) t) +
          deriv T.pl.ψ t • steerS0 (frameOf T b k pn Γ.box.Tera) (H t))
          (perp (parentXi (frameOf T b k pn Γ.box.Tera) (H t))) -
            deriv T.pl.ψ t • perp (perp (parentXi (frameOf T b k pn Γ.box.Tera) (H t)))) /
        ‖parentXi (frameOf T b k pn Γ.box.Tera) (H t)‖ ^ 2 + 0 + deriv T.pl.ψ t * 0 := by linarith
    have hsol := run_solvesStagePre_aux_solve _ hn _ _ _ 0 0 hv
    have hDlt : ‖Dhat0 (frameOf T b k pn Γ.box.Tera)
        (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc
          (recipeOps g Pr κc χ₀ hχ) H (rateHist T) t)‖ < Γ.RJ := by
      unfold Dhat0
      rw [dite_eq_right (show ¬ (frameOf T b k pn Γ.box.Tera).k = 0 from by change ¬ k = 0; omega)]
      exact (hJH ⟨k - 1, by omega⟩ t ht).2
    have hsne : sigW (frameOf T b k pn Γ.box.Tera) (H t) ≠ 0 := by linarith
    change deriv T.pl.ψ t = lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ t (H t) _ _
    unfold lawW aW denClamp
    rw [run_solvesStagePre_aux_clampOp _ hDlt,
        max_eq_left (by linarith : (1 : ℝ) / 2 ≤ sigW (frameOf T b k pn Γ.box.Tera) (H t)),
        eq_div_iff hsne]
    unfold sigW
    simpa using hsol
  obtain ⟨hυstar, -⟩ := members_agree_aux_rate_eq (frameOf T b k pn Γ.box.Tera) Kop Pr κc
      (recipeOps g Pr κc χ₀ hχ) hK Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hF Lw Mw
    (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) hlawW (Tower.TowerData.cwt T')
      (T.pl.t k) (T.pl.t k + ε)
      (historyOf T T' b k pn Γ.box.Tera) H (rateHist T') (rateHist T) htk0 hT' hTT hh hhR hSF.histOK
    hcompatW hHadm hυTc' hυeq' hυlaw
  have hrs := rate_spec (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) hK
      Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hF Lw Mw (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) hlawW
    (T.pl.t k) (T.pl.t k + ε) (historyOf T T' b k pn Γ.box.Tera) H (rateHist T') htk0 hT' hTT hh hhR
      hSF.histOK hcompatW hHadm
  have hfode : ∀ t ∈ Ioo (T.pl.t k) (T.pl.t k + ε),
      HasDerivAt f (G (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (Tower.TowerData.cwt T')
        (T.pl.t k) (rateHist T') t f) t := by
    intro t ht
    have h := (hode t ⟨ht.1.le, by linarith [ht.2]⟩).hasDerivAt
        (Icc_mem_nhds ht.1 (by linarith [ht.2]))
    have ht0 : 0 ≤ t := htk0.trans ht.1.le
    have hυU : ∀ s ∈ Icc 0 t,
        rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) (T.pl.t k) (rateHist T') f s =
        rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (T.pl.t k) (rateHist T') f s := fun s hs ↦
      local_step_aux_join_aux_rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc
        (recipeOps g Pr κc χ₀ hχ) pd Γ.RJ hsv hϖ0.le _ _ _ s (by linarith [hs.2, ht.2])
    have hG1 := members_agree_aux_G0_congr (frameOf T b k pn Γ.box.Tera) Kop Pr κc
        (recipeOps g Pr κc χ₀ hχ) Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hF
        (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) (Tower.TowerData.cwt T') f _ _ t ht0
      (fun m hm ↦ by rw [htIn m hm]; exact (htIn_le m hm).trans ht.1.le) hυU
    have hG2 : G0 (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) (Tower.TowerData.cwt T') t f
        (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (T.pl.t k) (rateHist T') f) =
        G0 (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (Tower.TowerData.cwt T') t f
        (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (T.pl.t k) (rateHist T') f) := by
      have hn := G0_sub_eq_of_laws (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ)
          (Tower.TowerData.cwt T') t f
        (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (T.pl.t k) (rateHist T') f)
      have hz : rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) f _ t =
          rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) f
          (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
            (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (T.pl.t k) (rateHist T') f) t :=
        local_step_repack_aux_lawU_le (frameOf T b k pn Γ.box.Tera) pd Γ.RJ hsv hϖ0.le t
          (by linarith [ht.2]) _ _ _
      rw [hz, sub_self, abs_zero, norm_eq_zero, sub_eq_zero] at hn
      exact hn
    have hGeq : G (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) (Tower.TowerData.cwt T') (T.pl.t k)
        (rateHist T') t f =
        G (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (Tower.TowerData.cwt T') (T.pl.t k)
          (rateHist T') t f := by
      unfold G; exact hG1.trans hG2
    rw [hGeq] at h; exact h
  have hυconv : ∀ t ∈ Ioo (T.pl.t k) (T.pl.t k + ε),
      G0 (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (Tower.TowerData.cwt T') t
        (historyOf T T b k pn Γ.box.Tera) (rateHist T) =
      G0 (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (Tower.TowerData.cwt T') t
        (historyOf T T b k pn Γ.box.Tera)
        (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (T.pl.t k) (rateHist T') H) :=
    fun t ht ↦ members_agree_aux_G0_congr (frameOf T b k pn Γ.box.Tera) Kop Pr κc
      (recipeOps g Pr κc χ₀ hχ) Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hF _ (Tower.TowerData.cwt T') _ _ _ t
      (htk0.trans ht.1.le)
      (fun m hm ↦ by rw [htIn m hm]; exact (htIn_le m hm).trans ht.1.le) (fun s hs ↦
        (hυstar s ⟨hs.1, hs.2.trans ht.2.le⟩).symm)
  have hrows := fun t (ht : t ∈ Ioo (T.pl.t k) (T.pl.t k + ε)) ↦
    run_solvesStagePre_aux_odeL Cg Kop χ₀ hχ ηc T T b hηb k pn Γ (T.pl.t k + εb) (T.pl.t k) k
      (by omega) hF hεbT htk0 (by linarith)
      (fun m hm ↦ htIn_le m (by omega)) ht00 (fun _ _ ↦ rfl) rfl hP (fun _ _ _ ↦ rfl) hB hsteerT
        hrealT hcocyT hnodesT
      (fun m hm ↦ (hNK0.nodes_cont m (by omega)).mono (Icc_subset_Icc_right hεb0le)) hcentreT
      (hNK0.centre_cont.mono (Icc_subset_Icc_right hεb0le))
        (hψT.continuousOn.mono (Icc_subset_Icc_right hεb0le))
      hokn (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) t ⟨ht.1, ht.2.trans_le (by linarith)⟩
  have hU12 := fun (υ : ℝ → ℝ) (t : ℝ) (y : R2) ↦
    local_step_aux_join_aux_U12 (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
      (Tower.TowerData.cwt T') (historyOf T T b k pn Γ.box.Tera) υ t y
  have htmono : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j := by
    intro i j hij hjk
    have h := hF.tIn_mono (i + 1) (j + 1) (by omega)
    simp only [frameOf, min_eq_left (show i + 1 ≤ k + 1 by omega),
        min_eq_left (show j + 1 ≤ k + 1 by omega),
      Tower.TowerData.tIn, Nat.add_sub_cancel] at h
    exact h
  have hcwEq := local_step_aux_join_aux_cwEq T T' k hagr.pl htmono hmsle
  have hUW := fun (υ : ℝ → ℝ) (t : ℝ) (y : R2) ↦
    local_step_aux_join_aux_UW (frameOf T b k pn Γ.box.Tera) (Tower.TowerData.cwt T)
      (Tower.TowerData.cwt T') (historyOf T T b k pn Γ.box.Tera) υ
      (fieldsUpTo (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T b k pn Γ.box.Tera) υ ((frameOf T b k pn Γ.box.Tera).k + 1)) t y
      (fun m hm ↦ hcwEq m hm t)
  have hWψ : ∀ t ∈ Ioo (T.pl.t k) (T.pl.t k + ε),
      HasDerivAt (fun s ↦ ((historyOf T T b k pn Γ.box.Tera) s).1)
      (G0 (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (Tower.TowerData.cwt T') t
        (historyOf T T b k pn Γ.box.Tera)
        (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (T.pl.t k) (rateHist T') H)).1 t := by
    intro t ht
    have ht' : t ∈ Icc (T.pl.t k) (T.pl.t k + ε) := ⟨ht.1.le, ht.2.le⟩
    have ht0 : 0 ≤ t := htk0.trans ht.1.le
    have hdiff : DifferentiableAt ℝ T.pl.ψ t :=
      (hψT.differentiableOn (by simp)).differentiableAt
        (Icc_mem_nhds (htk0'.trans ht.1) (by linarith [ht.2]))
    have h1 : HasDerivAt (fun s ↦ ((historyOf T T b k pn Γ.box.Tera) s).1) (rateHist T t) t :=
      hdiff.hasDerivAt
    rw [local_step_aux_join_aux_G0fst]
    have hr1 : rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (historyOf T T b k pn Γ.box.Tera)
        (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (T.pl.t k) (rateHist T') H) t =
        rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) H
          (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
            (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (T.pl.t k) (rateHist T') H) t :=
      (G_lower_congr_aux_rate (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Γ.RJ
        t (historyOf T T b k pn Γ.box.Tera) H _ (fun m hm ↦ by rw [htIn m hm]; exact htIn0 m hm)
        hF.tIn_mono (fun m hm ↦ by rw [htIn m hm]; exact (htIn_le m hm).trans ht.1.le)
          (fun s _ ↦ hHW s)).2
    have hr2 : rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) H
        (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (T.pl.t k) (rateHist T') H) t =
        rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) H (rateHist T) t := by
      have hg := members_agree_aux_G0_congr (frameOf T b k pn Γ.box.Tera) Kop Pr κc
          (recipeOps g Pr κc χ₀ hχ) Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hF
          (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (Tower.TowerData.cwt T') H _ _ t ht0
        (fun m hm ↦ by rw [htIn m hm]; exact (htIn_le m hm).trans ht.1.le) (fun s hs ↦
          hυstar s ⟨hs.1, hs.2.trans ht.2.le⟩)
      have h2 := congrArg Prod.fst hg
      rw [local_step_aux_join_aux_G0fst, local_step_aux_join_aux_G0fst] at h2
      exact h2
    rw [hr1, hr2, ← hυlaw t ht']; exact h1
  have hWΩ : ∀ t ∈ Ioo (T.pl.t k) (T.pl.t k + ε),
      HasDerivAt (fun s ↦ ((historyOf T T b k pn Γ.box.Tera) s).2.1)
      (G0 (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (Tower.TowerData.cwt T') t
        (historyOf T T b k pn Γ.box.Tera)
        (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (T.pl.t k) (rateHist T') H)).2.1 t :=
        fun t ht ↦ by
    rw [← hυconv t ht, (local_step_aux_join_aux_G0cw (frameOf T b k pn Γ.box.Tera) Kop Pr κc
        (recipeOps g Pr κc χ₀ hχ) (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (Tower.TowerData.cwt T')
        (Tower.TowerData.cwt T) t (historyOf T T b k pn Γ.box.Tera)
        (rateHist T)).1]; exact (hrows t ht).1
  have hWc : ∀ t ∈ Ioo (T.pl.t k) (T.pl.t k + ε),
      HasDerivAt (fun s ↦ ((historyOf T T b k pn Γ.box.Tera) s).2.2.1)
      ((G0 (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (Tower.TowerData.cwt T') t
        (historyOf T T b k pn Γ.box.Tera)
        (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (T.pl.t k) (rateHist T') H)).2.2.1 -
        (topVec (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (Tower.TowerData.cwt T') (historyOf T T b k pn Γ.box.Tera)
          (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
            (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (T.pl.t k) (rateHist T') H) t).2.2.1) t := by
    intro t ht
    have h := (hrows t ht).2.1
    have e :
        (G0 (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (Tower.TowerData.cwt T') t
          (historyOf T T b k pn Γ.box.Tera) (rateHist T)).2.2.1 -
        (topVec (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (Tower.TowerData.cwt T') (historyOf T T b k pn Γ.box.Tera) (rateHist T) t).2.2.1 =
        inner ℝ (frameE2 (ψOf (frameOf T b k pn Γ.box.Tera) (historyOf T T b k pn Γ.box.Tera) t))
          (UltAtW (frameOf T b k pn Γ.box.Tera) (Tower.TowerData.cwt T)
            (historyOf T T b k pn Γ.box.Tera) (rateHist T) (k + 1)
          (fieldsUpTo (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
            (historyOf T T b k pn Γ.box.Tera) (rateHist T) (k + 1)) t
            (xcOf (frameOf T b k pn Γ.box.Tera) (historyOf T T b k pn Γ.box.Tera) t)) := by
      change inner ℝ
          (frameE2 (ψOf (frameOf T b k pn Γ.box.Tera) (historyOf T T b k pn Γ.box.Tera) t))
          (UltAtW (frameOf T b k pn Γ.box.Tera) (Tower.TowerData.cwt T')
            (historyOf T T b k pn Γ.box.Tera) (rateHist T) ((frameOf T b k pn Γ.box.Tera).k + 2)
            (fieldsUpTo (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
              (historyOf T T b k pn Γ.box.Tera) (rateHist T) ((frameOf T b k pn Γ.box.Tera).k + 2))
              t (xcOf (frameOf T b k pn Γ.box.Tera) (historyOf T T b k pn Γ.box.Tera) t)) -
          inner ℝ (frameE2 (ψOf (frameOf T b k pn Γ.box.Tera) (historyOf T T b k pn Γ.box.Tera) t))
            ((Tower.TowerData.cwt T') ((frameOf T b k pn Γ.box.Tera).k + 1) t •
              (fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
                (historyOf T T b k pn Γ.box.Tera) (rateHist T)
                ((frameOf T b k pn Γ.box.Tera).k + 1)).v t
            (xcOf (frameOf T b k pn Γ.box.Tera) (historyOf T T b k pn Γ.box.Tera) t -
              nodeN (frameOf T b k pn Γ.box.Tera) (historyOf T T b k pn Γ.box.Tera)
              ((frameOf T b k pn Γ.box.Tera).k + 1) t)) = _
      rw [← inner_sub_right, hU12, add_sub_cancel_right, hUW]
      rfl
    have hυtop : topVec (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (Tower.TowerData.cwt T') (historyOf T T b k pn Γ.box.Tera) (rateHist T) t =
        topVec (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (Tower.TowerData.cwt T') (historyOf T T b k pn Γ.box.Tera)
        (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (T.pl.t k) (rateHist T') H) t := by
      have hc :=
        (tower_causal (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Γ.box.Tera
            Γ.R Γ.γ Γ.c Γ.r₀ hF (historyOf T T b k pn Γ.box.Tera) (historyOf T T b k pn Γ.box.Tera)
            (rateHist T) (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
              (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (T.pl.t k) (rateHist T') H) t
        (fun _ _ ↦ rfl) (fun s hs ↦ (hυstar s ⟨hs.1, hs.2.trans ht.2.le⟩).symm)).2.1 (k + 1) t
        ⟨htk0.trans ht.1.le, le_rfl⟩
          (by rw [htIn (k + 1) le_rfl]; exact (htIn_le (k + 1) le_rfl).trans ht.1.le)
      unfold topVec
      simp only [show (frameOf T b k pn Γ.box.Tera).k = k from rfl]
      rw [hc.2.2]
    rw [← hυconv t ht, ← hυtop, e]; exact h
  have hWx : ∀ t ∈ Ioo (T.pl.t k) (T.pl.t k + ε),
      HasDerivAt (fun s ↦ ((historyOf T T b k pn Γ.box.Tera) s).2.2.2.1)
      ((G0 (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (Tower.TowerData.cwt T') t
        (historyOf T T b k pn Γ.box.Tera)
        (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (T.pl.t k) (rateHist T') H)).2.2.2.1 -
        (topVec (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (Tower.TowerData.cwt T') (historyOf T T b k pn Γ.box.Tera)
          (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
            (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (T.pl.t k) (rateHist T') H)
          t).2.2.2.1) t := by
    intro t ht
    have h := (hrows t ht).2.2.1
    have e :
        (G0 (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (Tower.TowerData.cwt T') t
          (historyOf T T b k pn Γ.box.Tera) (rateHist T)).2.2.2.1 -
        (topVec (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (Tower.TowerData.cwt T') (historyOf T T b k pn Γ.box.Tera) (rateHist T) t).2.2.2.1 =
        UltAtW (frameOf T b k pn Γ.box.Tera) (Tower.TowerData.cwt T)
          (historyOf T T b k pn Γ.box.Tera)
          (rateHist T) (k + 1) (fieldsUpTo (frameOf T b k pn Γ.box.Tera) Kop Pr κc
            (recipeOps g Pr κc χ₀ hχ) (historyOf T T b k pn Γ.box.Tera) (rateHist T) (k + 1)) t
          (xcOf (frameOf T b k pn Γ.box.Tera) (historyOf T T b k pn Γ.box.Tera) t) := by
      change UltAtW (frameOf T b k pn Γ.box.Tera) (Tower.TowerData.cwt T')
          (historyOf T T b k pn Γ.box.Tera) (rateHist T) ((frameOf T b k pn Γ.box.Tera).k + 2)
          (fieldsUpTo (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
            (historyOf T T b k pn Γ.box.Tera) (rateHist T) ((frameOf T b k pn Γ.box.Tera).k + 2)) t
            (xcOf (frameOf T b k pn Γ.box.Tera) (historyOf T T b k pn Γ.box.Tera) t) -
          (Tower.TowerData.cwt T') ((frameOf T b k pn Γ.box.Tera).k + 1) t •
            (fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
              (historyOf T T b k pn Γ.box.Tera) (rateHist T)
              ((frameOf T b k pn Γ.box.Tera).k + 1)).v t
            (xcOf (frameOf T b k pn Γ.box.Tera) (historyOf T T b k pn Γ.box.Tera) t -
              nodeN (frameOf T b k pn Γ.box.Tera) (historyOf T T b k pn Γ.box.Tera)
              ((frameOf T b k pn Γ.box.Tera).k + 1) t) = _
      rw [hU12, add_sub_cancel_right, hUW]
      rfl
    have hυtop : topVec (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (Tower.TowerData.cwt T') (historyOf T T b k pn Γ.box.Tera) (rateHist T) t =
        topVec (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (Tower.TowerData.cwt T') (historyOf T T b k pn Γ.box.Tera)
        (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (T.pl.t k) (rateHist T') H) t := by
      have hc :=
        (tower_causal (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Γ.box.Tera
            Γ.R Γ.γ Γ.c Γ.r₀ hF (historyOf T T b k pn Γ.box.Tera) (historyOf T T b k pn Γ.box.Tera)
            (rateHist T) (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
              (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (T.pl.t k) (rateHist T') H) t
        (fun _ _ ↦ rfl) (fun s hs ↦ (hυstar s ⟨hs.1, hs.2.trans ht.2.le⟩).symm)).2.1 (k + 1) t
        ⟨htk0.trans ht.1.le, le_rfl⟩
          (by rw [htIn (k + 1) le_rfl]; exact (htIn_le (k + 1) le_rfl).trans ht.1.le)
      unfold topVec
      simp only [show (frameOf T b k pn Γ.box.Tera).k = k from rfl]
      rw [hc.2.2]
    rw [← hυconv t ht, ← hυtop, e]; exact h
  have hWn : ∀ j : Fin ((frameOf T b k pn Γ.box.Tera).k + 2), j.val ≤
      (frameOf T b k pn Γ.box.Tera).k → ∀ t ∈ Ioo (T.pl.t k) (T.pl.t k + ε),
      HasDerivAt (fun s ↦ ((historyOf T T b k pn Γ.box.Tera) s).2.2.2.2.1 j)
        ((G0 (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (Tower.TowerData.cwt T') t
          (historyOf T T b k pn Γ.box.Tera)
          (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
            (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (T.pl.t k) (rateHist T') H)).2.2.2.2.1 j) t :=
    fun j hj t ht ↦ by
      rw [← hυconv t ht, (local_step_aux_join_aux_G0cw (frameOf T b k pn Γ.box.Tera) Kop Pr κc
          (recipeOps g Pr κc χ₀ hχ) (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ)
            (Tower.TowerData.cwt T')
          (Tower.TowerData.cwt T) t (historyOf T T b k pn Γ.box.Tera)
            (rateHist T)).2.1]; exact (hrows
          t ht).2.2.2.1 j hj
  have hWL : ∀ i : Fin ((frameOf T b k pn Γ.box.Tera).k + 1), i.val + 1 ≤
      (frameOf T b k pn Γ.box.Tera).k → ∀ t ∈ Ioo (T.pl.t k) (T.pl.t k + ε),
      HasDerivAt (fun s ↦ ((historyOf T T b k pn Γ.box.Tera) s).2.2.2.2.2 i)
        ((G0 (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (Tower.TowerData.cwt T') t
          (historyOf T T b k pn Γ.box.Tera)
          (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
            (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (T.pl.t k) (rateHist T') H)).2.2.2.2.2 i) t :=
    fun i hi t ht ↦ by
      rw [← hυconv t ht, (local_step_aux_join_aux_G0cw (frameOf T b k pn Γ.box.Tera) Kop Pr κc
          (recipeOps g Pr κc χ₀ hχ) (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ)
            (Tower.TowerData.cwt T')
          (Tower.TowerData.cwt T) t (historyOf T T b k pn Γ.box.Tera)
            (rateHist T)).2.2]; exact (hrows
          t ht).2.2.2.2 i hi
  have htkF : T.pl.t k = (frameOf T b k pn Γ.box.Tera).tIn
      ((frameOf T b k pn Γ.box.Tera).k + 1) := by
    rw [show (frameOf T b k pn Γ.box.Tera).k + 1 = k + 1 from rfl, htIn (k + 1) le_rfl]; rfl
  have hflat : ∀ N : ℕ, ∃ C : ℝ, ∀ t ∈ Icc (T.pl.t k) (T.pl.t k + ε),
      ‖topVec (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (Tower.TowerData.cwt T') H (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc
          (recipeOps g Pr κc χ₀ hχ) (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ)
          (T.pl.t k) (rateHist T') H) t‖ ≤ C * (t - T.pl.t k) ^ N := by
    intro N
    obtain ⟨C, -, hC⟩ := top_layer_flat_ring (frameOf T b k pn Γ.box.Tera) Kop hK χ₀ hχ
        (Tower.TowerData.cwt T') (cwt_centreWeightOK T') Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hF Γ.Mυ N
    exact ⟨C, hC (T.pl.t k) (T.pl.t k + ε) (historyOf T T' b k pn Γ.box.Tera) H (rateHist T') _ htkF
        htk0 hT' hTT hh hhR hSF.histOK hHadm hrs.1 hrs.2.1
      (fun s hs ↦ by rw [hυstar s hs]; exact hrate' s hs)⟩
  have hflatW := window_join_flat (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
      hK Γ.RJ Γ.box.Tera Γ.R Γ.γ Γ.c hRJ (Tower.TowerData.cwt T') (cwt_centreWeightOK T') Γ.r₀ hF
      (T.pl.t k) (T.pl.t k + ε)
    (historyOf T T' b k pn Γ.box.Tera) f (historyOf T T b k pn Γ.box.Tera) (rateHist T') htk0 hTT hh
      hhR hSF.histOK hcompatW hfadm hHadm hfode hWψ hWΩ hWc hWx hWn hWL hflat
  have hxcS : ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t k + ε₀)) := hreg0.site
  have hc0S : ContDiffOn ℝ ∞ T.basePhaseOff (Icc 0 (T.pl.t k + ε)) := by
    have hI : Icc 0 (T.pl.t k + ε) ⊆ Icc 0 (T.pl.t k + ε₀) := Icc_subset_Icc_right hε0le
    have hxd : ContDiffOn ℝ ∞ T.xcDot (Icc 0 (T.pl.t k + ε)) := by
      have hd := hxcS.derivWithin (uniqueDiffOn_Icc (by linarith)) (m := ∞) (by simp)
      refine (hd.mono hI).congr fun s hs ↦ ?_
      change derivWithin T.xc (Ici 0) s = derivWithin T.xc (Icc 0 (T.pl.t k + ε₀)) s
      rw [← Set.Ici_inter_Iic, derivWithin_inter (Iic_mem_nhds (by linarith [hs.2]))]
    have hg : ContDiffOn ℝ ∞ (fun τ ↦ inner ℝ (T.pl.xiN 0 τ) (T.xcDot τ))
        (Icc 0 (T.pl.t k + ε)) := by
      have hxi : ContDiffOn ℝ ∞ (fun τ ↦ T.pl.xiN 0 τ) (Icc 0 (T.pl.t k + ε)) := by
        simp only [Tower.TowerData.xiN, ite_true]
        exact Evolution.Tower.lawU_smooth_aux_frameE2.comp_contDiffOn (hψT.mono hI)
      exact hxi.inner ℝ hxd
    refine Kit.linearODE_contDiffOn (fun _ ↦ (0 : ℝ →L[ℝ] ℝ)) (fun τ ↦
        inner ℝ (T.pl.xiN 0 τ) (T.xcDot τ)) _ _
      contDiffOn_const hg T.basePhaseOff (fun u hu ↦ ?_)
    have hgc : ContinuousOn (fun τ ↦ inner ℝ (T.pl.xiN 0 τ) (T.xcDot τ)) (Icc 0 (T.pl.t k + ε)) :=
      hg.continuousOn
    have : Fact (u ∈ Icc 0 (T.pl.t k + ε)) := ⟨hu⟩
    have h := intervalIntegral.integral_hasDerivWithinAt_right (a := 0) (b := u)
      ((hgc.mono (Icc_subset_Icc_right hu.2)).intervalIntegrable_of_Icc hu.1)
        (s := Icc 0 (T.pl.t k + ε))
      (t := Icc 0 (T.pl.t k + ε)) (hgc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc u)
        (hgc.continuousWithinAt hu)
    have e : T.basePhaseOff = fun u ↦ ∫ s in (0 : ℝ)..u, inner ℝ (T.pl.xiN 0 s) (T.xcDot s) := rfl
    rw [e]; simpa using h
  exact ⟨ε, hε, hεη, hψT.mono (Icc_subset_Icc_right hε0le), hxcS.mono (Icc_subset_Icc_right hε0le),
      hc0S, hWh, hHh,
    hHadm, hυstar, fun s ↦ rfl, hflatW⟩

/-- A `C^n` function on `[c, b]` that agrees with a smooth `v` on `[a, c]` and stays within
`C (s - c)^(n + 1)` of `v` after `c` is `C^n` on `[a, b]`. -/
private theorem local_step_aux_join_aux_jglue {u v : ℝ → ℝ} {a c b : ℝ} {n : ℕ}
    (hac : a < c) (hcb : c < b)
    (hv : ContDiffOn ℝ ∞ v (Icc a b)) (hu : ContDiffOn ℝ (n : ℕ∞) u (Icc c b))
    (huv : ∀ s ∈ Icc a c, u s = v s)
    (hflat : ∃ C : ℝ, ∀ s ∈ Icc c b, |u s - v s| ≤ C * (s - c) ^ (n + 1)) :
      ContDiffOn ℝ (n : ℕ∞) u (Icc a b) := by
  have hab : a < b := hac.trans hcb
  have hUab : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hUac : UniqueDiffOn ℝ (Icc a c) := uniqueDiffOn_Icc hac
  have hUcb : UniqueDiffOn ℝ (Icc c b) := uniqueDiffOn_Icc hcb
  have hvn : ContDiffOn ℝ (n : ℕ∞) v (Icc a b) := hv.of_le (by exact_mod_cast le_top)
  have hvcb : ContDiffOn ℝ (n : ℕ∞) v (Icc c b) := hvn.mono (Icc_subset_Icc_left hac.le)
  have hvac : ContDiffOn ℝ (n : ℕ∞) v (Icc a c) := hvn.mono (Icc_subset_Icc_right hcb.le)
  have huac : ContDiffOn ℝ (n : ℕ∞) u (Icc a c) := hvac.congr huv
  have hδ : 0 < b - c := by linarith
  have hIcb : Icc c (c + (b - c)) = Icc c b := by rw [add_sub_cancel]
  have hright : ∀ m, m ≤ n → iteratedDerivWithin m u (Icc c b) c =
      iteratedDerivWithin m v (Icc c b) c := by
    have h := iteratedDerivWithin_eq_of_flat_of_le (f := u) (g := v) (a := c)
        (n := n) hδ (by rw [hIcb]; exact hu) (by rw [hIcb]; exact hvcb)
      (by rw [hIcb]; exact hflat)
    rw [hIcb] at h
    exact h
  have hvjet : ∀ m, m ≤ n → iteratedDerivWithin m v (Icc a c) c =
      iteratedDerivWithin m v (Icc c b) c := by
    intro m hm
    have hvm : ContDiffOn ℝ m v (Icc a b) := hvn.of_le (by exact_mod_cast hm)
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_subset (Icc_subset_Icc_right hcb.le) hUac hUab hvm ⟨hac.le, le_rfl⟩,
      iteratedFDerivWithin_subset (Icc_subset_Icc_left hac.le) hUcb hUab hvm ⟨le_rfl, hcb.le⟩]
  have hleft : ∀ m, iteratedDerivWithin m u (Icc a c) c =
      iteratedDerivWithin m v (Icc a c) c := fun m ↦
    iteratedDerivWithin_congr (fun s hs ↦ huv s hs) ⟨hac.le, le_rfl⟩
  refine contDiffOn_Icc_of_jets_agree_of_le hac hcb huac hu fun m hm ↦ ?_
  rw [hleft m, hvjet m hm, hright m hm]

/-- The glued state is smooth across the stage time: ψ, the centre and the base phase offset are
smooth on `[0, t_k + ε]` for some `ε > 0`. -/
theorem local_step_aux_join {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ) (T T' : Tower.TowerData g κc Pr)
    (b : Tower.RingBaseParams g) (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀)) (k : ℕ)
    (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (Γ : StepConsts k) (t₀ η : ℝ)
    (hη : 0 < η) (ht₀ : t₀ = T.pl.t k)
    (hroom : t₀ + η ≤ Γ.box.Tera)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c
      pn.β pn.Λ pn.aPrev t₀) (hB' : T'.BaseOKRing Cg b)
    (hSF : StepFacts Kop χ₀ hχ T T' b k pn c t₀ Γ)
    (hpre : SolvesStagePre Kop χ₀ hχ T T' b k pn c t₀ Γ)
    (hpost : SolvesStagePost Kop χ₀ hχ T T' b k pn c t₀ Γ)
    (hself : T.SelfRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop k)
    (hB : T.BaseOKRing Cg b) (pd : PhaseData)
    (hpd : pd.InBox Γ.box) (hsv : 1 ≤ svOf pd) (hcons : PhaseConsistent T' k c t₀ η Γ.box pd)
    (f : ℝ → E (frameOf T b k pn Γ.box.Tera))
    (hadm : Kit.VolterraAdm 0 t₀ (t₀ + η) (historyOf T T' b k pn Γ.box.Tera)
      (Region (frameOf T b k pn Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) f)
    (hode : ∀ t ∈ Icc t₀ (t₀ + η),
      HasDerivWithinAt f (G (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) (Tower.TowerData.cwt T') t₀ (rateHist T') t f)
      (Icc t₀ (t₀ + η)) t)
    (hcompat : rateHist T' (T.pl.t k) =
      rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
      (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ)
      (historyOf T T' b k pn Γ.box.Tera) (rateHist T') (T.pl.t k))
    (hclamp : ClampsInactive (frameOf T b k pn Γ.box.Tera) Kop Pr κc
      (recipeOps g Pr κc χ₀ hχ) pd Γ.RJ f
      (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f) (T.pl.t k) (t₀ + η))
    (htraj : ∀ t ∈ Icc (T.pl.t k) (t₀ + η),
      (slowOf pd t < svOf pd ∧ parentXi (frameOf T b k pn Γ.box.Tera) (f t) ≠ 0) ∨
      (pd.levFloor < level (frameOf T b k pn Γ.box.Tera) (f t) ∧
        pd.Cfloor < Cof (frameOf T b k pn Γ.box.Tera) pd.psi0 (f t) ∧
        Cof (frameOf T b k pn Γ.box.Tera) pd.psi0 (f t) < pd.Chi)) :
    ∃ ε > 0, T.pl.t k + ε ≤ t₀ + η ∧ ContDiffOn ℝ ∞ (fun t ↦ (f t).1) (Icc 0 (T.pl.t k + ε)) ∧
      ContDiffOn ℝ ∞ (xcOf (frameOf T b k pn Γ.box.Tera) f) (Icc 0 (T.pl.t k + ε)) ∧
      ContDiffOn ℝ ∞ (cOf (frameOf T b k pn Γ.box.Tera) f) (Icc 0 (T.pl.t k + ε)) := by
  classical
  subst ht₀
  set ops := recipeOps g Pr κc χ₀ hχ
  set h := historyOf T T' b k pn Γ.box.Tera
  set tk := T.pl.t k
  have hFr := hSF.frameOK
  have hbox := hSF.boxOK
  have opsN : RingRecipeOpsN Pr κc ops := recipeOpsN Pr κc χ₀ hχ
  have hSFc : StepFactsCore Kop χ₀ hχ T T' b k pn c tk Γ := hSF.toStepFactsCore
  have htk0 : 0 ≤ tk := hSF.tk_nonneg
  have hFtIn : ∀ j, j ≤ k + 1 → (frameOf T b k pn Γ.box.Tera).tIn j = T.pl.tIn j := fun j hj ↦ by
    change T.pl.tIn (min j (k + 1)) = T.pl.tIn j; rw [min_eq_left hj]
  have htIn : ∀ m, m ≤ (frameOf T b k pn Γ.box.Tera).k + 1 → (frameOf T b k pn Γ.box.Tera).tIn m ≤
      tk := fun m hm ↦ by
    have hm' : m ≤ k + 1 := hm
    have h1 := hFr.tIn_mono m (k + 1) hm'
    rw [hFtIn (k + 1) le_rfl, show T.pl.tIn (k + 1) = T.pl.t k from by rfl] at h1
    exact h1
  have htIn0 : ∀ m, m ≤ (frameOf T b k pn Γ.box.Tera).k + 1 →
      0 ≤ (frameOf T b k pn Γ.box.Tera).tIn m := fun m hm ↦ (hFr.tIn_mem m hm).1
  have htkpos : 0 < tk := by
    by_contra hle
    have h0 : tk = 0 := le_antisymm (le_of_not_gt hle) htk0
    have h1 : 0 ≤ T.pl.t (k - 1) := by
      have := (hFr.tIn_mem k (by change k ≤ k + 1; omega)).1
      rw [hFtIn k (by omega)] at this
      exact this
    have h2 : T.pl.t (k - 1) = 0 := le_antisymm (by rw [← h0]; exact hSF.tmono) h1
    have h3 := hSF.rampEnded
    rw [show T.pl.t k = tk from rfl, h0, h2, sub_self, mul_zero] at h3
    linarith
  obtain ⟨ε, hε, hεη, hψT, hxcT, hc0T, _, hHh, hHadm, hHrate, _, hflat⟩ :=
    local_step_aux_join_aux_flat Cg Kop hK χ₀ hχ ηc T T' b hηb k pn c Γ η hη htkpos hroom hrun hSF
      hself hB pd hpd hsv hcons f
      hadm hode hcompat (fun m h1 hm ↦ by
        have hle := hSFc.manStart_le m h1 hm; rwa [(hrun.1.pl.times m hm).2] at hle)
  set Ts := tk + ε with hTs
  have hTsη : Ts ≤ tk + η := by rw [hTs]; linarith
  have htkTs : tk < Ts := by rw [hTs]; linarith
  have hTs0 : 0 < Ts := htk0.trans_lt htkTs
  have hTsT : Ts ≤ Γ.box.Tera := hTsη.trans hroom
  have htIn' : ∀ m, m ≤ (frameOf T b k pn Γ.box.Tera).k + 1 → (frameOf T b k pn Γ.box.Tera).tIn m <
      Ts := fun m hm ↦ (htIn m hm).trans_lt htkTs
  have hU0 : UniqueDiffOn ℝ (Icc 0 Ts) := uniqueDiffOn_Icc hTs0
  have hUs : UniqueDiffOn ℝ (Icc tk Ts) := uniqueDiffOn_Icc htkTs
  obtain ⟨gψ, gυh, gυc, glaw, gOm, gc0, gxc, gnode, gX, gY, gR⟩ :=
    local_step_aux_gluedRows Cg Kop hK χ₀ hχ ηc T T' b hηb k pn c Γ tk η hη le_rfl hroom hrun hB'
      hSFc htkpos hpre hpost pd hpd hsv hcons f hadm hode
      htraj
  set υf : ℝ → ℝ := rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc ops
      (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) tk (rateHist T') f
  have sub0 : Icc 0 Ts ⊆ Icc 0 (tk + η) := Icc_subset_Icc_right hTsη
  have subk : Icc tk Ts ⊆ Icc tk (tk + η) := Icc_subset_Icc_right hTsη
  have subm : ∀ a : ℝ, Icc a Ts ⊆ Icc a (tk + η) := fun a ↦ Icc_subset_Icc_right hTsη
  have hψdot : ∀ t ∈ Icc 0 Ts, HasDerivWithinAt (ψOf (frameOf T b k pn Γ.box.Tera) f) (υf t)
      (Icc 0 Ts) t := fun t ht ↦ (gψ t (sub0 ht)).mono sub0
  have hψdc : ContinuousOn υf (Icc 0 Ts) := gυc.mono sub0
  have hψlaw : ∀ t ∈ Icc tk Ts,
      HasDerivWithinAt (ψOf (frameOf T b k pn Γ.box.Tera) f)
      (rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc ops
        (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) f υf t) (Icc tk Ts) t :=
    fun t ht ↦ (glaw t (subk ht)).mono subk
  have hOm : ∀ t ∈ Icc 0 Ts,
      HasDerivWithinAt (Om0Of (frameOf T b k pn Γ.box.Tera) f)
      (κc * (frameOf T b k pn Γ.box.Tera).base.A0 *
        Real.sin (ψOf (frameOf T b k pn Γ.box.Tera) f t)) (Icc 0 Ts) t :=
    fun t ht ↦ (gOm t (sub0 ht)).mono sub0
  have hc0 := fun t (ht : t ∈ Icc tk Ts) ↦ (gc0 t (subk ht)).mono subk
  have hxc := fun t (ht : t ∈ Icc tk Ts) ↦ (gxc t (subk ht)).mono subk
  have hnode := fun (j : Fin ((frameOf T b k pn Γ.box.Tera).k + 2)) t (ht : t ∈
      Icc ((frameOf T b k pn Γ.box.Tera).tIn j.val) Ts) ↦ (gnode j t (subm _ ht)).mono (subm _)
  have hX := fun (i : Fin ((frameOf T b k pn Γ.box.Tera).k + 1)) t (ht : t ∈
      Icc ((frameOf T b k pn Γ.box.Tera).tIn (i.val + 1)) Ts) ↦ (gX i t (subm _ ht)).mono (subm _)
  have hY := fun (i : Fin ((frameOf T b k pn Γ.box.Tera).k + 1)) t (ht : t ∈
      Icc ((frameOf T b k pn Γ.box.Tera).tIn (i.val + 1)) Ts) ↦ (gY i t (subm _ ht)).mono (subm _)
  have hR := fun (i : Fin ((frameOf T b k pn Γ.box.Tera).k + 1)) t (ht : t ∈
      Icc ((frameOf T b k pn Γ.box.Tera).tIn (i.val + 1)) Ts) ↦ (gR i t (subm _ ht)).mono (subm _)
  have hZ : Kit.VolterraAdm 0 tk Ts h (Region (frameOf T b k pn Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) f :=
    ⟨hadm.hist, hadm.cont.mono sub0, fun s hs ↦ hadm.mem s (subk hs)⟩
  have hhR : ∀ s ∈ Icc 0 tk, h s ∈ Region (frameOf T b k pn Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀ :=
    fun s hs ↦ hSF.mem s hs (mem_closedBall_self hSF.r_pos.le)
  have hh : ContinuousOn h (Icc 0 tk) := hSF.cont
  have hH : HistOK (frameOf T b k pn Γ.box.Tera) Kop Pr κc ops h (rateHist T') tk Γ.R := hSF.histOK
  have hψh : ∀ s ∈ Icc 0 tk, υf s = rateHist T' s := gυh
  obtain ⟨hreg, hok⟩ := tower_layers_reg_aux_path (frameOf T b k pn Γ.box.Tera) hhR hZ
  have hH' : IsOpen g.halfPlane :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  have hptH : ∀ (x : R2), g.NodeOK x → x ∈ g.halfPlane := fun x hx ↦ smoothFam_Kop_aux_half g (by
    have h1 : ‖x‖ ≤ g.R₀ / 2 := hx
    have h2 : |x 1| ≤ ‖x‖ := abs_apply_le_norm _ 1
    change g.r₀ / 2 ≤ g.r₀ + x 1
    linarith [(abs_le.mp h2).1, g.R₀_le, g.r₀_pos])
  have hψpos : 0 < pd.psi0 := hbox.psi.trans_le hpd.psi.1
  have hψlt : pd.psi0 < Real.pi / 2 := by
    have := hpd.psi.2.trans hbox.psiHi; linarith [Real.pi_gt_three]
  have hDne : pd.D ≠ 0 := (hbox.D.trans_le hpd.D.1).ne'
  have hlevf : 0 < pd.levFloor := by rw [hpd.lev]; exact hbox.lev
  have hCf : 0 < pd.Cfloor := by rw [hpd.Cfloor]; exact hbox.C
  set U :
      Set (ℝ × E (frameOf T b k pn Γ.box.Tera) ×
        (Fin ((frameOf T b k pn Γ.box.Tera).k + 1) → (R2 →L[ℝ] R2)) ×
        (Fin ((frameOf T b k pn Γ.box.Tera).k + 1) → (R2 →L[ℝ] R2))) :=
    {w | parentXi (frameOf T b k pn Γ.box.Tera) w.2.1 ≠ 0 ∧
      (((∀ i, ‖w.2.2.1 i‖ < Γ.RJ) ∧ (∀ i, ‖w.2.2.2 i‖ < Γ.RJ) ∧
            1 / 2 < sigW (frameOf T b k pn Γ.box.Tera) w.2.1 -
              Evolution.Tower.dPsiC pd (slowOf pd w.1)
                (clampC (frameOf T b k pn Γ.box.Tera) pd w.2.1) *
              Cdot1 (frameOf T b k pn Γ.box.Tera) pd.psi0 pd.levFloor w.2.1 ∧
            (∀ j : Fin ((frameOf T b k pn Γ.box.Tera).k + 2), 0 < g.rad (w.2.1.2.2.2.2.1 j))) ∧
          ((slowOf pd w.1 < svOf pd ∧ parentXi (frameOf T b k pn Γ.box.Tera) w.2.1 ≠ 0) ∨
            (pd.levFloor < level (frameOf T b k pn Γ.box.Tera) w.2.1 ∧
              pd.Cfloor < Cof (frameOf T b k pn Γ.box.Tera) pd.psi0 w.2.1 ∧
              Cof (frameOf T b k pn Γ.box.Tera) pd.psi0 w.2.1 < pd.Chi)))}
  have hφ :
      ContDiffOn ℝ ∞
      (fun w : ℝ × E (frameOf T b k pn Γ.box.Tera) × (Fin ((frameOf T b k pn Γ.box.Tera).k + 1) →
        (R2 →L[ℝ] R2)) × (Fin ((frameOf T b k pn Γ.box.Tera).k + 1) → (R2 →L[ℝ] R2)) ↦
      lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ w.1 w.2.1 w.2.2.1 w.2.2.2) U :=
    (lawU_smooth (frameOf T b k pn Γ.box.Tera) pd Γ.RJ hψpos hψlt hsv hDne hlevf hCf).mono
      fun w hw ↦ hw.2
  have htrajU : ∀ t ∈ Icc tk Ts,
      (t, f t, siteGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc ops f υf t,
        nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc ops f υf t) ∈ U := by
    intro t ht
    have ht' : t ∈ Icc tk (tk + η) := subk ht
    obtain ⟨hgr, hden⟩ := hclamp t ht'
    have halt := htraj t ht'
    have hrad : ∀ j : Fin ((frameOf T b k pn Γ.box.Tera).k + 2), 0 < g.rad ((f t).2.2.2.2.1 j) :=
      fun j ↦ by
      have hz := (hreg t ⟨htk0.trans ht.1, ht.2⟩).2.2.2.2.1 j
      have := (tower_layers_reg_aux_rad_bounds (g := g) hz).1
      linarith [g.r₀_pos]
    have hn : parentXi (frameOf T b k pn Γ.box.Tera) (f t) ≠ 0 := by
      rcases halt with hA | hS
      · exact hA.2
      · intro h0
        have : level (frameOf T b k pn Γ.box.Tera) (f t) = 0 := by
          simp only [level, h0, inner_zero_right]
        linarith [hS.1]
    exact ⟨hn, ⟨fun i ↦ (hgr i).1, fun i ↦ (hgr i).2, hden, hrad⟩, halt⟩
  have hfW : ∀ s ∈ Icc 0 tk, (f s).1 = T.pl.ψ s ∧ (f s).2.2.1 = T.basePhaseOff s ∧
      (f s).2.2.2.1 = T.xc s := by
    intro s hs
    have e : h s = lowerMerge (frameOf T b k pn Γ.box.Tera) (historyOf T T b k pn Γ.box.Tera s)
        (f s) := (hHh s hs).symm
    rw [hadm.hist s hs, e]
    exact ⟨rfl, rfl, rfl⟩
  have hflatC : ∀ N : ℕ, ∃ C : ℝ, ∀ s ∈ Icc tk Ts,
      |(f s).1 - T.pl.ψ s| ≤ C * (s - tk) ^ (N + 1) ∧ |(f s).2.2.1 - T.basePhaseOff s| ≤
          C * (s - tk) ^ (N + 1) ∧
      ∀ q : Fin 2, |(f s).2.2.2.1 q - T.xc s q| ≤ C * (s - tk) ^ (N + 1) := by
    intro N
    obtain ⟨C, hC⟩ := hflat N
    refine ⟨C, fun s hs ↦ ?_⟩
    have hb := hC s hs
    set d := f s - lowerMerge (frameOf T b k pn Γ.box.Tera)
        (historyOf T T b k pn Γ.box.Tera s) (f s)
    have e1 : (f s).1 - T.pl.ψ s = d.1 := rfl
    have e2 : (f s).2.2.1 - T.basePhaseOff s = d.2.2.1 := rfl
    have e3 : ∀ q : Fin 2, (f s).2.2.2.1 q - T.xc s q = d.2.2.2.1 q := fun q ↦ rfl
    refine ⟨?_, ?_, fun q ↦ ?_⟩
    · rw [e1, ← Real.norm_eq_abs]; exact (norm_fst_le d).trans hb
    · rw [e2, ← Real.norm_eq_abs]
      exact ((norm_fst_le d.2.2).trans ((norm_snd_le d.2).trans (norm_snd_le d))).trans hb
    · rw [e3 q]
      exact ((abs_apply_le_norm _ q).trans
          ((norm_fst_le d.2.2.2).trans
            ((norm_snd_le d.2.2).trans ((norm_snd_le d.2).trans (norm_snd_le d))))).trans hb
  have claim : ∀ n : ℕ, PathClass (frameOf T b k pn Γ.box.Tera) (n : ℕ∞) f Ts ∧
      ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) (ψOf (frameOf T b k pn Γ.box.Tera) f) (Icc 0 Ts) := by
    intro n
    induction n with
    | zero =>
      have hc := hZ.cont
      have e0 : ((0 : ℕ) : ℕ∞) = 0 := Nat.cast_zero
      have hψ1 : ContDiffOn ℝ ((0 + 1 : ℕ) : ℕ∞) (ψOf (frameOf T b k pn Γ.box.Tera) f) (Icc 0 Ts) :=
        stage_path_smooth_aux_rowUp hTs0 hψdot (contDiffOn_zero.2 hψdc)
      refine ⟨?_, hψ1⟩
      rw [e0]
      have hL6 : ∀ i : Fin ((frameOf T b k pn Γ.box.Tera).k + 1),
          ContinuousOn (fun s ↦ (f s).2.2.2.2.2 i) (Icc 0 Ts) := fun i ↦
        ((continuous_apply i).comp
          (continuous_snd.comp (continuous_snd.comp
            (continuous_snd.comp (continuous_snd.comp continuous_snd))))).comp_continuousOn hc
      refine ⟨?_, ?_, ?_, ?_, fun j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · exact contDiffOn_zero.2 (continuous_fst.comp_continuousOn hc)
      · exact contDiffOn_zero.2 ((continuous_fst.comp continuous_snd).comp_continuousOn hc)
      · exact contDiffOn_zero.2
            ((continuous_fst.comp (continuous_snd.comp continuous_snd)).comp_continuousOn hc)
      · exact contDiffOn_zero.2
            ((continuous_fst.comp (continuous_snd.comp
              (continuous_snd.comp continuous_snd))).comp_continuousOn hc)
      · exact contDiffOn_zero.2
            ((((continuous_apply j).comp
              (continuous_fst.comp (continuous_snd.comp
                (continuous_snd.comp (continuous_snd.comp continuous_snd))))).comp_continuousOn
            hc).mono
          (Icc_subset_Icc_left (htIn0 j.val (by omega))))
      · exact contDiffOn_zero.2
            ((continuous_fst.comp_continuousOn (hL6 i)).mono
              (Icc_subset_Icc_left (htIn0 _ (by omega))))
      · exact contDiffOn_zero.2
            (((continuous_fst.comp continuous_snd).comp_continuousOn (hL6 i)).mono
              (Icc_subset_Icc_left (htIn0 _ (by omega))))
      · exact contDiffOn_zero.2
            (((continuous_snd.comp continuous_snd).comp_continuousOn (hL6 i)).mono
              (Icc_subset_Icc_left (htIn0 _ (by omega))))
    | succ n ih =>
      obtain ⟨hclN, hψN1⟩ := ih
      have hψdN : ContDiffOn ℝ (n : ℕ∞) υf (Icc 0 Ts) := by
        have hd : ContDiffOn ℝ (n : ℕ∞)
            (derivWithin (ψOf (frameOf T b k pn Γ.box.Tera) f) (Icc 0 Ts)) (Icc 0 Ts) :=
          hψN1.derivWithin hU0 (by exact_mod_cast le_rfl)
        exact hd.congr fun t ht ↦ ((hψdot t ht).derivWithin (hU0 t ht)).symm
      have hL := tower_timeSmooth_aux_layersN (frameOf T b k pn Γ.box.Tera) Kop Pr κc ops hK opsN
          Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hFr tk Ts h f (rateHist T') υf htk0 htkTs hTsT htIn' hh hhR hH
          hZ hclN hψdN hψh
      have hG := tower_timeSmooth (frameOf T b k pn Γ.box.Tera) Kop Pr κc ops hK opsN Γ.box.Tera Γ.R
          Γ.γ Γ.c Γ.r₀ hFr (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) tk Ts h f (rateHist T') υf
          htk0 htkTs hTsT htIn' hh hhR hH hZ hclN hψdN hψh U hφ htrajU
        (Tower.TowerData.cwt T') (cwt_centreWeightOK T')
      have hnodeNn : ∀ m, m ≤ (frameOf T b k pn Γ.box.Tera).k + 1 →
          ContDiffOn ℝ (n : ℕ∞) (nodeN (frameOf T b k pn Γ.box.Tera) f m)
          (Icc ((frameOf T b k pn Γ.box.Tera).tIn m) Ts) := by
        intro m hm
        have : nodeN (frameOf T b k pn Γ.box.Tera) f m =
            nodeOf (frameOf T b k pn Γ.box.Tera) f ⟨m, by omega⟩ := by
          funext t
          unfold nodeN
          rw [dite_eq_left (show m < (frameOf T b k pn Γ.box.Tera).k + 2 by omega)]
        rw [this]; exact hclN.node ⟨m, by omega⟩
      have hΩ1 : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞)
          (Om0Of (frameOf T b k pn Γ.box.Tera) f) (Icc 0 Ts) :=
        stage_path_smooth_aux_rowUp hTs0 hOm
          (contDiffOn_const.mul
            ((Real.contDiff_sin.of_le (by exact_mod_cast le_top)).comp_contDiffOn hclN.ψ))
      have hc0s : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞)
          (cOf (frameOf T b k pn Γ.box.Tera) f) (Icc tk Ts) :=
        stage_path_smooth_aux_rowUp htkTs hc0 (hG.snd.snd.fst.congr fun t _ ↦ rfl)
      obtain ⟨Cn, hCn⟩ := hflatC (n + 1)
      have hc01 : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞)
          (cOf (frameOf T b k pn Γ.box.Tera) f) (Icc 0 Ts) :=
        local_step_aux_join_aux_jglue htkpos htkTs hc0T hc0s (fun s hs ↦ (hfW s hs).2.1) ⟨Cn,
          fun s hs ↦ (hCn s hs).2.1⟩
      have hxcs : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞)
          (xcOf (frameOf T b k pn Γ.box.Tera) f) (Icc tk Ts) :=
        stage_path_smooth_aux_rowUp htkTs hxc (hG.snd.snd.snd.fst.congr fun t _ ↦ rfl)
      have hxc1 : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) (xcOf (frameOf T b k pn Γ.box.Tera) f)
          (Icc 0 Ts) := by
        refine contDiffOn_euclidean.2 fun q ↦ ?_
        exact local_step_aux_join_aux_jglue (u := fun s ↦ xcOf (frameOf T b k pn Γ.box.Tera) f s q)
            (v := fun s ↦ T.xc s q) htkpos htkTs
          (contDiffOn_euclidean.1 hxcT q) (contDiffOn_euclidean.1 hxcs q) (fun s hs ↦ by
            change (f s).2.2.2.1 q = T.xc s q; rw [(hfW s hs).2.2])
          ⟨Cn, fun s hs ↦ (hCn s hs).2.2 q⟩
      have hnode1 : ∀ j : Fin ((frameOf T b k pn Γ.box.Tera).k + 2),
          ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) (nodeOf (frameOf T b k pn Γ.box.Tera) f j)
          (Icc ((frameOf T b k pn Γ.box.Tera).tIn j.val) Ts) := fun j ↦
        stage_path_smooth_aux_rowUp (htIn' j.val (by omega)) (hnode j) (hL j.val (by omega)).2.2.1
      have hrows : ∀ i : Fin ((frameOf T b k pn Γ.box.Tera).k + 1),
          ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) (XtOf (frameOf T b k pn Γ.box.Tera) f i)
          (Icc ((frameOf T b k pn Γ.box.Tera).tIn (i.val + 1)) Ts) ∧
          ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) (YOf (frameOf T b k pn Γ.box.Tera) f i)
            (Icc ((frameOf T b k pn Γ.box.Tera).tIn (i.val + 1)) Ts) ∧
          ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) (YROf (frameOf T b k pn Γ.box.Tera) f i)
            (Icc ((frameOf T b k pn Γ.box.Tera).tIn (i.val + 1)) Ts) := by
        intro i
        obtain ⟨-, hUf, -, hamp⟩ := hL (i.val + 1) (by omega)
        obtain ⟨hadN, hbdN⟩ := hamp i rfl
        obtain ⟨rX, rY, rR⟩ := stage_path_smooth_aux_layerRows (frameOf T b k pn Γ.box.Tera) Kop Pr
            κc ops Ts f υf i (htIn' _ (by omega))
          (hclN.Xt i) (hclN.Y i) (hclN.YR i) (hnodeNn (i.val + 1) (by omega)) (fun u hu ↦
            (hok u ⟨(htIn0 _ (by omega)).trans hu.1, hu.2⟩).2 _) hUf hadN hbdN
        exact ⟨stage_path_smooth_aux_rowUp (htIn' _ (by omega)) (hX i) rX,
            stage_path_smooth_aux_rowUp (htIn' _ (by omega)) (hY i) rY,
          stage_path_smooth_aux_rowUp (htIn' _ (by omega)) (hR i) rR⟩
      have hψ1 : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) (ψOf (frameOf T b k pn Γ.box.Tera) f)
          (Icc 0 Ts) := hψN1
      have hcl1 : PathClass (frameOf T b k pn Γ.box.Tera) ((n + 1 : ℕ) : ℕ∞) f Ts :=
        ⟨hψ1, hΩ1, hc01, hxc1, hnode1, fun i ↦ (hrows i).1, fun i ↦
          (hrows i).2.1, fun i ↦ (hrows i).2.2⟩
      refine ⟨hcl1, ?_⟩
      have hWg := stage_path_smooth_aux_layersGain (frameOf T b k pn Γ.box.Tera) Kop Pr κc ops hK
          opsN Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hFr tk Ts h f (rateHist T') υf htk0 htkTs hTsT htIn' hh
          hhR hH hZ hcl1 hψdN hψh
      set I : Set ℝ := Icc tk Ts
      have hsub0 : I ⊆ Icc 0 Ts := Icc_subset_Icc_left htk0
      have hsubm : ∀ m, m ≤ (frameOf T b k pn Γ.box.Tera).k + 1 →
          I ⊆ Icc ((frameOf T b k pn Γ.box.Tera).tIn m) Ts :=
        fun m hm ↦ Icc_subset_Icc_left (htIn m hm)
      have hW1 : ∀ m, m ≤ (frameOf T b k pn Γ.box.Tera).k + 1 →
          ∀ q : Fin 2, Evolution.SmoothFamN ((n + 1 : ℕ) : ℕ∞) I g.halfPlane
          (fun t y ↦ (fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc ops f υf m).v t
            (y - nodeN (frameOf T b k pn Γ.box.Tera) f m t) q) :=
            fun m hm q ↦ ((hWg m hm).2.2 q).mono (hsubm m hm) subset_rfl
      have hnodeN1 : ∀ m, m ≤ (frameOf T b k pn Γ.box.Tera).k + 1 →
          ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) (nodeN (frameOf T b k pn Γ.box.Tera) f m) I := by
        intro m hm
        have : nodeN (frameOf T b k pn Γ.box.Tera) f m =
            nodeOf (frameOf T b k pn Γ.box.Tera) f ⟨m, by omega⟩ := by
          funext t
          unfold nodeN
          rw [dite_eq_left (show m < (frameOf T b k pn Γ.box.Tera).k + 2 by omega)]
        rw [this]; exact (hcl1.node ⟨m, by omega⟩).mono (hsubm m hm)
      have hxcI := hxc1.mono hsub0
      have hZ1 : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) f I := by
        have e : f = fun t ↦ (ψOf (frameOf T b k pn Γ.box.Tera) f t,
            Om0Of (frameOf T b k pn Γ.box.Tera) f t, cOf (frameOf T b k pn Γ.box.Tera) f t,
            xcOf (frameOf T b k pn Γ.box.Tera) f t, fun j ↦
            nodeOf (frameOf T b k pn Γ.box.Tera) f j t, fun i ↦
            (XtOf (frameOf T b k pn Γ.box.Tera) f i t, YOf (frameOf T b k pn Γ.box.Tera) f i t,
              YROf (frameOf T b k pn Γ.box.Tera) f i t)) := by
          rfl
        rw [e]
        exact (hψ1.mono hsub0).prodMk
            ((hΩ1.mono hsub0).prodMk ((hc01.mono hsub0).prodMk (hxcI.prodMk
          ((contDiffOn_pi.2 fun j ↦ (hnode1 j).mono (hsubm j.val (by omega))).prodMk
            (contDiffOn_pi.2 fun i ↦
            ((hrows i).1.mono (hsubm _ (by omega))).prodMk
              (((hrows i).2.1.mono (hsubm _ (by omega))).prodMk
                ((hrows i).2.2.mono (hsubm _ (by omega)))))))))
      have hgradW : ∀ m, m ≤ (frameOf T b k pn Γ.box.Tera).k + 1 →
          ∀ (γp : ℝ → R2), ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) γp I → (∀ t ∈ I, g.NodeOK (γp t)) →
          ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) (fun t ↦
            fderiv ℝ ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc ops f υf m).v t)
            (γp t - nodeN (frameOf T b k pn Γ.box.Tera) f m t)) I := by
        intro m hm γp hγ hγok
        have h := tower_timeSmooth_aux_gradN hH' (fun t y ↦
            (fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc ops f υf m).v t
            (y - nodeN (frameOf T b k pn Γ.box.Tera) f m t)) (hW1 m hm) hγ
            (fun t ht ↦ hptH _ (hγok t ht))
        refine h.congr fun t _ ↦ ?_
        show fderiv ℝ ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc ops f υf m).v t)
            (γp t - nodeN (frameOf T b k pn Γ.box.Tera) f m t) =
            fderiv ℝ (fun y ↦ (fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc ops f υf m).v t
              (y - nodeN (frameOf T b k pn Γ.box.Tera) f m t)) (γp t)
        rw [show (fun y ↦ (fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc ops f υf m).v t
            (y - nodeN (frameOf T b k pn Γ.box.Tera) f m t)) = fun y ↦
            (fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc ops f υf m).v t
            (y + -nodeN (frameOf T b k pn Γ.box.Tera) f m t)
          from by simp only [sub_eq_add_neg], fderiv_comp_add_right, ← sub_eq_add_neg]
      have hJ : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) (fun t ↦
          siteGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc ops f υf t) I :=
        contDiffOn_pi.2 fun i ↦ hgradW i.val (by omega) (xcOf (frameOf T b k pn Γ.box.Tera) f) hxcI
          (fun t ht ↦ (hok t (hsub0 ht)).1)
      have hD : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) (fun t ↦
          nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc ops f υf t) I := by
        refine contDiffOn_pi.2 fun i ↦ ?_
        change ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) (fun t ↦ ∑ m : Fin (i.val + 1),
            fderiv ℝ ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc ops f υf m.val).v t)
            (nodeN (frameOf T b k pn Γ.box.Tera) f (i.val + 1) t -
              nodeN (frameOf T b k pn Γ.box.Tera) f m.val t)) I
        exact ContDiffOn.sum fun m _ ↦
            hgradW m.val (by omega) (nodeN (frameOf T b k pn Γ.box.Tera) f (i.val + 1))
            (hnodeN1 (i.val + 1) (by omega)) (fun t ht ↦ (hok t (hsub0 ht)).2 _)
      have hc : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞)
          ((fun w : ℝ × E (frameOf T b k pn Γ.box.Tera) × (Fin
            ((frameOf T b k pn Γ.box.Tera).k + 1) → (R2 →L[ℝ] R2)) ×
          (Fin ((frameOf T b k pn Γ.box.Tera).k + 1) → (R2 →L[ℝ] R2)) ↦
          lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ w.1 w.2.1 w.2.2.1 w.2.2.2) ∘ (fun t ↦
            (t, f t, siteGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc ops f υf t,
          nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc ops f υf t))) I :=
        (hφ.of_le (by exact_mod_cast le_top)).comp
          (contDiffOn_id.prodMk (hZ1.prodMk (hJ.prodMk hD))) htrajU
      have hr1 : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) (fun t ↦
          rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc ops
          (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) f υf t) I :=
        hc.congr fun t _ ↦ rfl
      have hψs2 : ContDiffOn ℝ ((n + 1 + 1 : ℕ) : ℕ∞) (ψOf (frameOf T b k pn Γ.box.Tera) f) I :=
        stage_path_smooth_aux_rowUp htkTs hψlaw hr1
      obtain ⟨Cm, hCm⟩ := hflatC (n + 1 + 1)
      exact local_step_aux_join_aux_jglue htkpos htkTs hψT hψs2 (fun s hs ↦ (hfW s hs).1) ⟨Cm,
          fun s hs ↦ (hCm s hs).1⟩
  exact ⟨ε, hε, by show tk + ε ≤ tk + η; linarith, contDiffOn_infty.2 fun n ↦
      (claim n).1.ψ, contDiffOn_infty.2 fun n ↦ (claim n).1.xc,
    contDiffOn_infty.2 fun n ↦ (claim n).1.c0⟩

end Evolution
end Ring
end EulerBlowup
