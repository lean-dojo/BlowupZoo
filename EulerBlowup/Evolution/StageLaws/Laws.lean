/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.Bootstrap
import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.Velocities.FrozenWave
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.Evolution.StageLaws.Laws.PhaseLaws
public import EulerBlowup.Evolution.PDE.Interface.StageFacts
public import EulerBlowup.Evolution.RecipeRegR.RecipeOps

/-!
# The steering laws of a stage

We prove that the glued steering law `lawU` is smooth where the clamps are inactive (`lawU_smooth`)
and regular in the sense of `LawReg` (`lawU_reg`), and read the rows of the history `historyOf`
off the recorded tower (`historyOf_reads`). We also define the crossing `Crossed` and the
switching times `SwitchAt`, show that a partial run has either crossed or stayed below the
over-tilt threshold (`cross_dichotomy`), and define the step facts `StepFacts` that the local step
needs; `Cof_deriv_along` differentiates the child coefficient along a solution. The phase laws,
their regularity and the frame and history of a stage are in
`EulerBlowup.Evolution.StageLaws.Laws.PhaseLaws`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Evolution
open BoussinesqBlowup.Layer BoussinesqBlowup.ReducedSystem
open BoussinesqBlowup.Evolution.Tower
    (PhaseData PhaseBox pNorm dPu dPC dHold slowOf svOf PsiProf dPsiS dPsiC bound_lipschitz_mul)
variable {g : RingGeom} (F : Frame g)

/-- The steering gradients are smooth off the axis. -/
private theorem lawU_smooth_aux_steer :
    ContDiffOn ℝ ∞ (fun z : E F ↦ steerS1 F z) {z | 0 < g.rad (z.2.2.2.2.1 (Fin.last (F.k + 1)))} ∧
    ContDiffOn ℝ ∞ (fun z : E F ↦ steerS0 F z)
      {z | F.k ≠ 0 → 0 < g.rad (z.2.2.2.2.1 ⟨F.k, by omega⟩)} := by
  have hV := lawV_reg_aux_vStGrad_smooth F
  have hrd : ∀ j : Fin (F.k + 2),
      ContDiff ℝ ∞ (fun z : E F ↦ ((g.rad z.2.2.2.1, z.2.2.2.2.1 j - z.2.2.2.1) : ℝ × R2)) := by
    intro j
    have hxc : ContDiff ℝ ∞ (fun z : E F ↦ z.2.2.2.1) :=
      contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
    have hxj : ContDiff ℝ ∞ (fun z : E F ↦ z.2.2.2.2.1 j) :=
      (contDiff_pi.mp contDiff_id j).comp
        (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))
    have hrad : ContDiff ℝ ∞ (fun z : E F ↦ g.rad z.2.2.2.1) := by
      change ContDiff ℝ ∞ (fun z : E F ↦ g.r₀ + z.2.2.2.1 1)
      exact contDiff_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hxc)
    exact hrad.prodMk (hxj.sub hxc)
  have hmaps : ∀ j : Fin (F.k + 2),
      MapsTo (fun z : E F ↦ ((g.rad z.2.2.2.1, z.2.2.2.2.1 j - z.2.2.2.1) : ℝ × R2))
      {z | 0 < g.rad (z.2.2.2.2.1 j)} {p : ℝ × R2 | 0 < p.1 + p.2 1} := by
    intro j z hz
    have hz' : 0 < g.r₀ + z.2.2.2.2.1 j 1 := hz
    change 0 < g.r₀ + z.2.2.2.1 1 + (z.2.2.2.2.1 j - z.2.2.2.1) 1
    rw [PiLp.sub_apply]; linarith
  refine ⟨(hV.comp (hrd _).contDiffOn (hmaps _)), ?_⟩
  by_cases hk : F.k = 0
  · simp only [steerS0, hk, dite_true]; exact contDiffOn_const
  · simp only [steerS0, hk, dite_false]
    exact (hV.comp (hrd ⟨F.k, by omega⟩).contDiffOn (hmaps _)).mono fun z hz ↦ hz hk

/-- On the open set where the clamps are inactive, `lawU` is smooth. -/
theorem lawU_smooth (pd : PhaseData) (RJ : ℝ) (hψ : 0 < pd.psi0) (hψ' : pd.psi0 < Real.pi / 2)
    (hsv : 1 ≤ svOf pd)
    (hD : pd.D ≠ 0) (hlev : 0 < pd.levFloor) (hC : 0 < pd.Cfloor) :
    ContDiffOn ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) →
      (R2 →L[ℝ] R2)) ↦
        lawU F pd RJ w.1 w.2.1 w.2.2.1 w.2.2.2)
      {w | ((∀ i, ‖w.2.2.1 i‖ < RJ) ∧ (∀ i, ‖w.2.2.2 i‖ < RJ) ∧
            1 / 2 < sigW F w.2.1 - dPsiC pd (slowOf pd w.1) (clampC F pd w.2.1) *
              Cdot1 F pd.psi0 pd.levFloor w.2.1 ∧
            (∀ j : Fin (F.k + 2), 0 < g.rad (w.2.1.2.2.2.2.1 j))) ∧
          ((slowOf pd w.1 < svOf pd ∧ parentXi F w.2.1 ≠ 0) ∨
            (pd.levFloor < level F w.2.1 ∧ pd.Cfloor < Cof F pd.psi0 w.2.1 ∧
              Cof F pd.psi0 w.2.1 < pd.Chi))} := by
  set G : Set (ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) → (R2 →L[ℝ] R2))) :=
    {w | (∀ i, ‖w.2.2.1 i‖ < RJ) ∧ (∀ i, ‖w.2.2.2 i‖ < RJ) ∧
      1 / 2 < sigW F w.2.1 - dPsiC pd (slowOf pd w.1) (clampC F pd w.2.1) *
        Cdot1 F pd.psi0 pd.levFloor w.2.1 ∧
      (∀ j : Fin (F.k + 2), 0 < g.rad (w.2.1.2.2.2.2.1 j))}
  set A : Set (ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) → (R2 →L[ℝ] R2))) :=
    {w | slowOf pd w.1 < svOf pd ∧ parentXi F w.2.1 ≠ 0}
  set S : Set (ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) → (R2 →L[ℝ] R2))) :=
    {w | pd.levFloor < level F w.2.1 ∧ pd.Cfloor < Cof F pd.psi0 w.2.1 ∧
      Cof F pd.psi0 w.2.1 < pd.Chi} with hS
  have hz :
      ContDiff ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) →
        (R2 →L[ℝ] R2)) ↦ w.2.1) :=
    contDiff_fst.comp contDiff_snd
  have hDc :
      ContDiff ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) →
        (R2 →L[ℝ] R2)) ↦ w.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have hξ := (lawU_smooth_aux_childXi F).comp hz
  have hη := (lawU_smooth_aux_parentXi F).comp hz
  have hlv := (lawU_smooth_aux_level F).comp hz
  have hξp := Evolution.regN_Ft_aux_perp.comp hξ
  have hηp := Evolution.regN_Ft_aux_perp.comp hη
  have hD1 :
      ContDiff ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) →
        (R2 →L[ℝ] R2)) ↦
      Dhat1 F w.2.2.2) := by
    simp only [Dhat1]; exact (contDiff_apply ℝ _ (Fin.last F.k)).comp hDc
  have hD0 :
      ContDiff ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) →
        (R2 →L[ℝ] R2)) ↦
      Dhat0 F w.2.2.2) := by
    by_cases hk : F.k = 0
    · simp only [Dhat0, hk, dite_true]; exact contDiff_const
    · simp only [Dhat0, hk, dite_false]; exact (contDiff_apply ℝ _ _).comp hDc
  have hNm := ContDiff.inner ℝ hξ hη
  have hmem : ∀ w ∈ S, pd.levFloor < level F w.2.1 ∧ pd.Cfloor < Cof F pd.psi0 w.2.1 ∧
      Cof F pd.psi0 w.2.1 < pd.Chi :=
    fun w hw ↦ hw
  have hlv0 : ∀ w ∈ S, level F w.2.1 ≠ 0 := fun w hw ↦ (hlev.trans (hmem w hw).1).ne'
  have hCof :
      ContDiffOn ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) →
        (R2 →L[ℝ] R2)) ↦
      Cof F pd.psi0 w.2.1) S := by
    simp only [Cof]
    exact (contDiffOn_const.mul hNm.contDiffOn).div hlv.contDiffOn hlv0
  have hcl : ∀ w ∈ S, clampC F pd w.2.1 = Cof F pd.psi0 w.2.1 := by
    intro w hw
    obtain ⟨h1, h2, h3⟩ := hmem w hw
    simp only [clampC, Cof, max_eq_left h1.le] at h2 h3 ⊢
    rw [max_eq_left h2.le, min_eq_left h3.le]
  have hCpos : ∀ w ∈ S, 0 < Cof F pd.psi0 w.2.1 := fun w hw ↦ hC.trans (hmem w hw).2.1
  obtain ⟨hs1, hs0⟩ := lawU_smooth_aux_steer F
  set N : Set (ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) → (R2 →L[ℝ] R2))) :=
    {w | ∀ j : Fin (F.k + 2), 0 < g.rad (w.2.1.2.2.2.2.1 j)}
  have hS1 :
      ContDiffOn ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) →
        (R2 →L[ℝ] R2)) ↦
      steerS1 F w.2.1) N := hs1.comp hz.contDiffOn fun w hw ↦ hw _
  have hS0 :
      ContDiffOn ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) →
        (R2 →L[ℝ] R2)) ↦
      steerS0 F w.2.1) N := hs0.comp hz.contDiffOn fun w hw _ ↦ hw _
  have hCd0 :
      ContDiffOn ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) →
        (R2 →L[ℝ] R2)) ↦
      CdotBG F pd.psi0 pd.levFloor w.2.1 (Dhat0 F w.2.2.2) (Dhat1 F w.2.2.2)) S := by
    have hsm :
        ContDiffOn ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) →
          (R2 →L[ℝ] R2)) ↦
        pd.psi0 * (((-inner ℝ (childXi F w.2.1) ((Dhat1 F w.2.2.2) (parentXi F w.2.1)) -
          inner ℝ ((Dhat0 F w.2.2.2) (childXi F w.2.1)) (parentXi F w.2.1)) * level F w.2.1 -
          inner ℝ (childXi F w.2.1) (parentXi F w.2.1) *
            (inner ℝ (childXi F w.2.1) ((Dhat1 F w.2.2.2) (perp (parentXi F w.2.1))) -
              inner ℝ ((Dhat0 F w.2.2.2) (perp (childXi F w.2.1))) (parentXi F w.2.1))) /
          level F w.2.1 ^ 2)) S := by
      refine contDiffOn_const.mul (ContDiffOn.div ?_ (hlv.pow 2).contDiffOn fun w hw ↦
          pow_ne_zero 2 (hlv0 w hw))
      exact ((((ContDiff.inner ℝ hξ (hD1.clm_apply hη)).neg.sub
          (ContDiff.inner ℝ (hD0.clm_apply hξ) hη)).mul hlv).sub
        (hNm.mul ((ContDiff.inner ℝ hξ (hD1.clm_apply hηp)).sub
          (ContDiff.inner ℝ (hD0.clm_apply hξp) hη)))).contDiffOn
    refine hsm.congr fun w hw ↦ ?_
    simp only [CdotBG, max_eq_left (hmem w hw).1.le]
  have hCd1 :
      ContDiffOn ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) →
        (R2 →L[ℝ] R2)) ↦
      Cdot1 F pd.psi0 pd.levFloor w.2.1) (S ∩ N) := by
    have hsm :
        ContDiffOn ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) →
          (R2 →L[ℝ] R2)) ↦
        pd.psi0 * (((-inner ℝ (childXi F w.2.1) ((steerS1 F w.2.1) (parentXi F w.2.1)) -
          inner ℝ ((steerS0 F w.2.1) (childXi F w.2.1)) (parentXi F w.2.1)) * level F w.2.1 -
          inner ℝ (childXi F w.2.1) (parentXi F w.2.1) *
            (inner ℝ (childXi F w.2.1) ((steerS1 F w.2.1) (perp (parentXi F w.2.1))) -
              inner ℝ ((steerS0 F w.2.1) (perp (childXi F w.2.1))) (parentXi F w.2.1))) /
          level F w.2.1 ^ 2)) (S ∩ N) := by
      have hS1' := hS1.mono (inter_subset_right : S ∩ N ⊆ N)
      have hS0' := hS0.mono (inter_subset_right : S ∩ N ⊆ N)
      refine contDiffOn_const.mul (ContDiffOn.div ?_ (hlv.pow 2).contDiffOn fun w hw ↦
          pow_ne_zero 2 (hlv0 w hw.1))
      exact ((((hξ.contDiffOn.inner ℝ (hS1'.clm_apply hη.contDiffOn)).neg.sub
          ((hS0'.clm_apply hξ.contDiffOn).inner ℝ hη.contDiffOn)).mul hlv.contDiffOn).sub
        (hNm.contDiffOn.mul ((hξ.contDiffOn.inner ℝ (hS1'.clm_apply hηp.contDiffOn)).sub
          ((hS0'.clm_apply hξp.contDiffOn).inner ℝ hη.contDiffOn))))
    refine hsm.congr fun w hw ↦ ?_
    simp only [Cdot1, CdotBG, max_eq_left (hmem w hw.1).1.le]
  have hDhat : ∀ {D : Fin (F.k + 1) → (R2 →L[ℝ] R2)}, (∀ i, ‖D i‖ < RJ) → ‖Dhat0 F D‖ < RJ := by
    intro D hD'
    by_cases hk : F.k = 0
    · simp only [Dhat0, hk, dite_true, norm_zero]; exact (norm_nonneg _).trans_lt
          (hD' ⟨0, by omega⟩)
    · simp only [Dhat0, hk, dite_false]; exact hD' _
  have hclampOp : ∀ (A : R2 →L[ℝ] R2), ‖A‖ < RJ → clampOp RJ A = A := by
    intro A hA
    unfold clampOp
    rw [max_eq_right hA.le, div_self (ne_of_gt ((norm_nonneg _).trans_lt hA)), one_smul]
  have haWgen :
      ContDiffOn ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) →
        (R2 →L[ℝ] R2)) ↦
      inner ℝ (parentXi F w.2.1) ((Dhat0 F w.2.2.2) (perp (parentXi F w.2.1))) /
        ‖parentXi F w.2.1‖ ^ 2)
      {w | parentXi F w.2.1 ≠ 0} := by
    refine (ContDiff.inner ℝ hη (hD0.clm_apply hηp)).contDiffOn.div
        ((contDiff_norm_sq ℝ).comp hη).contDiffOn fun w hw ↦ ?_
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have haWeq : ∀ w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) → (R2 →L[ℝ] R2)),
      (∀ i, ‖w.2.2.2 i‖ < RJ) → aW F RJ w.2.1 w.2.2.2 =
        inner ℝ (parentXi F w.2.1) ((Dhat0 F w.2.2.2) (perp (parentXi F w.2.1))) /
          ‖parentXi F w.2.1‖ ^ 2 := by
    intro w hD'; simp only [aW, hclampOp _ (hDhat hD')]
  have hηne : ∀ w ∈ S, parentXi F w.2.1 ≠ 0 := by
    intro w hw h0; apply hlv0 w hw; simp only [level, h0, inner_zero_right]
  have hsigGen :
      ContDiffOn ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) →
        (R2 →L[ℝ] R2)) ↦ sigW F w.2.1) (N ∩ {w | parentXi F w.2.1 ≠ 0}) := by
    have hS0' :=
      hS0.mono (inter_subset_left : N ∩
          {w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) |
            parentXi F w.2.1 ≠ 0} ⊆ N)
    have h := ((hη.contDiffOn.inner ℝ (hS0'.clm_apply hηp.contDiffOn)).neg).div
        (((contDiff_norm_sq ℝ).comp hη).contDiffOn)
      (fun w hw ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr hw.2))
    exact h.congr fun w _ ↦ rfl
  have hΩ : IsOpen {p : ℝ × ℝ | p.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  have hΨ := Evolution.Tower.lawU_smooth_aux_Psi_smooth pd hD
  have hsl :
      ContDiff ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) →
        (R2 →L[ℝ] R2)) ↦
      slowOf pd w.1) := by
    change ContDiff ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) →
        (R2 →L[ℝ] R2)) ↦
      pd.varpi * (w.1 - pd.manStart))
    exact contDiff_const.mul (contDiff_fst.sub contDiff_const)
  have hg' :
      ContDiffOn ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) →
        (R2 →L[ℝ] R2)) ↦
      ((slowOf pd w.1, Cof F pd.psi0 w.2.1) : ℝ × ℝ)) S := hsl.contDiffOn.prodMk hCof
  have hmaps :
      MapsTo (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) ↦
      ((slowOf pd w.1, Cof F pd.psi0 w.2.1) : ℝ × ℝ)) S {p : ℝ × ℝ | p.2 ≠ 0} := fun w hw ↦
        (hCpos w hw).ne'
  have hdS :
      ContDiffOn ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) →
        (R2 →L[ℝ] R2)) ↦
      dPsiS pd (slowOf pd w.1) (clampC F pd w.2.1)) S := by
    have h :=
      ((hΨ.fderiv_of_isOpen hΩ (by simp)).clm_apply (contDiffOn_const (c := ((1, 0) : ℝ × ℝ)))).comp
          hg' hmaps
    refine h.congr fun w hw ↦ ?_
    rw [hcl w hw]
    exact (Evolution.Tower.lawU_smooth_aux_slices pd hψ hψ' hsv hD (hCpos w hw)).1
  have hdC :
      ContDiffOn ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) →
        (R2 →L[ℝ] R2)) ↦
      dPsiC pd (slowOf pd w.1) (clampC F pd w.2.1)) S := by
    have h :=
      ((hΨ.fderiv_of_isOpen hΩ (by simp)).clm_apply (contDiffOn_const (c := ((0, 1) : ℝ × ℝ)))).comp
          hg' hmaps
    refine h.congr fun w hw ↦ ?_
    rw [hcl w hw]
    exact (Evolution.Tower.lawU_smooth_aux_slices pd hψ hψ' hsv hD (hCpos w hw)).2
  have hSpart :
      ContDiffOn ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) →
        (R2 →L[ℝ] R2)) ↦
      lawU F pd RJ w.1 w.2.1 w.2.2.1 w.2.2.2) (G ∩ S) := by
    have hGS_S : G ∩ S ⊆ S := inter_subset_right
    have hGS_N : G ∩ S ⊆ S ∩ N := fun w hw ↦ ⟨hw.2, hw.1.2.2.2⟩
    have hGS_η : G ∩ S ⊆ {w | parentXi F w.2.1 ≠ 0} := fun w hw ↦ hηne w hw.2
    have hGS_σ : G ∩ S ⊆ N ∩ {w | parentXi F w.2.1 ≠ 0} := fun w hw ↦ ⟨hw.1.2.2.2, hηne w hw.2⟩
    have hmodel :
        ContDiffOn ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) →
          (R2 →L[ℝ] R2)) ↦
        (inner ℝ (parentXi F w.2.1) ((Dhat0 F w.2.2.2) (perp (parentXi F w.2.1))) /
          ‖parentXi F w.2.1‖ ^ 2 +
          pd.varpi * dPsiS pd (slowOf pd w.1) (clampC F pd w.2.1) +
          dPsiC pd (slowOf pd w.1) (clampC F pd w.2.1) *
            CdotBG F pd.psi0 pd.levFloor w.2.1 (Dhat0 F w.2.2.2) (Dhat1 F w.2.2.2)) /
        (sigW F w.2.1 - dPsiC pd (slowOf pd w.1) (clampC F pd w.2.1) *
          Cdot1 F pd.psi0 pd.levFloor w.2.1)) (G ∩ S) := by
      refine ContDiffOn.div ?_ ((hsigGen.mono hGS_σ).sub ((hdC.mono hGS_S).mul (hCd1.mono hGS_N)))
          fun w hw ↦ ?_
      · exact ((haWgen.mono hGS_η).add (contDiffOn_const.mul (hdS.mono hGS_S))).add
          ((hdC.mono hGS_S).mul (hCd0.mono hGS_S))
      · have h := hw.1.2.2.1; linarith
    refine hmodel.congr fun w hw ↦ ?_
    have hD' := hw.1.2.1; have hden := hw.1.2.2.1
    simp only [lawU, Cdot0, lawU_smooth_aux_clampGr_eq F hD', haWeq w hD',
        denClamp, max_eq_left hden.le]
  set GA : Set (ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) → (R2 →L[ℝ] R2))) :=
    {w | w ∈ G ∧ (slowOf pd w.1 < svOf pd ∧ parentXi F w.2.1 ≠ 0)}
  have hpre : ∀ w ∈ GA, lawU F pd RJ w.1 w.2.1 w.2.2.1 w.2.2.2 =
      (inner ℝ (parentXi F w.2.1) ((Dhat0 F w.2.2.2) (perp (parentXi F w.2.1))) /
        ‖parentXi F w.2.1‖ ^ 2 +
        pd.varpi * (pd.psi0 * deriv flatStep (slowOf pd w.1))) / sigW F w.2.1 := by
    intro w hw
    have hs : slowOf pd w.1 < svOf pd := hw.2.1
    obtain ⟨hS', hC'⟩ := BoussinesqBlowup.Evolution.Tower.lawU_eq_on_phases_aux_pre pd hs
        (clampC F pd w.2.1)
    have hden : 1 / 2 < sigW F w.2.1 := by have := hw.1.2.2.1; rwa [hC', zero_mul, sub_zero] at this
    simp only [lawU, hS', hC', haWeq w hw.1.2.1, denClamp, zero_mul, sub_zero,
        add_zero, max_eq_left hden.le]
  have hApart :
      ContDiffOn ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) →
        (R2 →L[ℝ] R2)) ↦
      lawU F pd RJ w.1 w.2.1 w.2.2.1 w.2.2.2) GA := by
    have hH' : ContDiff ℝ ∞ (deriv flatStep) := flatStep_contDiff.iterate_deriv 1
    have hGA_σ : GA ⊆ N ∩ {w | parentXi F w.2.1 ≠ 0} := fun w hw ↦ ⟨hw.1.2.2.2, hw.2.2⟩
    have h :
        ContDiffOn ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) →
          (R2 →L[ℝ] R2)) ↦
        (inner ℝ (parentXi F w.2.1) ((Dhat0 F w.2.2.2) (perp (parentXi F w.2.1))) /
          ‖parentXi F w.2.1‖ ^ 2 +
          pd.varpi * (pd.psi0 * deriv flatStep (slowOf pd w.1))) / sigW F w.2.1) GA := by
      refine ContDiffOn.div ?_ (hsigGen.mono hGA_σ) fun w hw ↦ ?_
      · exact (haWgen.mono (t := GA) fun w hw ↦ hw.2.2).add
            (contDiffOn_const.mul (contDiffOn_const.mul (hH'.comp hsl).contDiffOn))
      · obtain ⟨-, hC'⟩ := BoussinesqBlowup.Evolution.Tower.lawU_eq_on_phases_aux_pre pd hw.2.1
            (clampC F pd w.2.1)
        have := hw.1.2.2.1; rw [hC', zero_mul, sub_zero] at this; linarith
    exact h.congr hpre
  have hAopen : IsOpen A := by
    have h1 :
        IsOpen {w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) |
        slowOf pd w.1 < svOf pd} := isOpen_lt hsl.continuous continuous_const
    exact h1.inter (isOpen_ne_fun hη.continuous continuous_const)
  have hSopen : IsOpen S := by
    have h1 :
        IsOpen {w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) |
        pd.levFloor < level F w.2.1} := isOpen_lt continuous_const hlv.continuous
    have hCofc :
        ContinuousOn (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) →
          (R2 →L[ℝ] R2)) ↦
        Cof F pd.psi0 w.2.1) {w | pd.levFloor < level F w.2.1} := by
      simp only [Cof]
      exact (continuousOn_const.mul hNm.continuous.continuousOn).div hlv.continuous.continuousOn
        fun w hw ↦ (hlev.trans hw).ne'
    have h2 := hCofc.isOpen_inter_preimage h1 isOpen_Ioo (t := Ioo pd.Cfloor pd.Chi)
    convert h2 using 1
    ext w; simp only [hS, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioo]
  refine contDiffOn_of_locally_contDiffOn fun w hw ↦ ?_
  rcases hw.2 with hwA | hwS
  · exact ⟨A, hAopen, hwA, hApart.mono fun w' hw' ↦ ⟨hw'.1.1, hw'.2⟩⟩
  · exact ⟨S, hSopen, hwS, hSpart.mono fun w' hw' ↦ ⟨hw'.1.1, hw'.2⟩⟩

/-- The derivative of the flat step is Lipschitz. -/
private theorem lawU_reg_aux_H2 : ∃ M : ℝ, 0 ≤ M ∧
    ∀ s s' : ℝ, |deriv flatStep s - deriv flatStep s'| ≤
    M * |s - s'| := by
  have hH1 : ContDiff ℝ ∞ (deriv flatStep) := by
    have := flatStep_contDiff.iterate_deriv 1
    simpa using this
  have hd : Differentiable ℝ (deriv flatStep) := hH1.differentiable (by simp)
  have hc : Continuous (deriv (deriv flatStep)) := hH1.continuous_deriv (by simp)
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
      hc.continuousOn
  have hzero : ∀ s : ℝ, (s < 0 ∨ 1 < s) → deriv (deriv flatStep) s = 0 := by
    intro s hs
    rcases hs with hs | hs
    · have hev : deriv flatStep =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
        Filter.eventuallyEq_of_mem (Iio_mem_nhds hs) fun s' hs' ↦
          BoussinesqBlowup.Evolution.Tower.lawU_eq_on_phases_aux_H_deriv_zero (Or.inl hs')
      rw [hev.deriv_eq, deriv_const]
    · have hev : deriv flatStep =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs) fun s' hs' ↦
          BoussinesqBlowup.Evolution.Tower.lawU_eq_on_phases_aux_H_deriv_zero (Or.inr hs')
      rw [hev.deriv_eq, deriv_const]
  have hM : ∀ s : ℝ, ‖deriv (deriv flatStep) s‖ ≤ max M₀ 0 := by
    intro s
    by_cases hs : s ∈ Icc (-1 : ℝ) 2
    · exact (hM₀ s hs).trans (le_max_left _ _)
    · rw [hzero s
          (by simp only [mem_Icc, not_and_or, not_le] at hs; rcases hs with h | h <;>
               [left; right] <;> linarith),
        norm_zero]
      exact le_max_right _ _
  refine ⟨max M₀ 0, le_max_right _ _, fun s s' ↦ ?_⟩
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := deriv flatStep) (fun x _ ↦ hd x)
      (fun x _ ↦ hM x)
    (mem_univ s') (mem_univ s)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact h

/-- `lawU` is bounded and jointly Lipschitz on the box, uniformly in the phase data. -/
private theorem lawU_bound_lipschitz (B : PhaseBox) (hB : B.Valid) (R γ c : ℝ)
    (r₀ : Fin (F.k + 1) → ℝ) (hR : 0 ≤ R) (hc : 0 < c) {RJ : ℝ}
    (hRJ : 0 ≤ RJ) :
    ∃ L M : ℝ, 0 ≤ L ∧ 0 ≤ M ∧ ∀ pd : PhaseData, pd.InBox B → 1 ≤ svOf pd →
      (∀ w ∈ Icc 0 B.Tera ×ˢ Region F R γ c r₀ ×ˢ (univ : Set
        (Fin (F.k + 1) → (R2 →L[ℝ] R2))) ×ˢ (univ : Set (Fin (F.k + 1) → (R2 →L[ℝ] R2))),
        |lawU F pd RJ w.1 w.2.1 w.2.2.1 w.2.2.2| ≤ M) ∧
      ∀ w ∈ Icc 0 B.Tera ×ˢ Region F R γ c r₀ ×ˢ (univ : Set
            (Fin (F.k + 1) → (R2 →L[ℝ] R2))) ×ˢ (univ : Set (Fin (F.k + 1) → (R2 →L[ℝ] R2))),
      ∀ w' ∈ Icc 0 B.Tera ×ˢ Region F R γ c r₀ ×ˢ (univ : Set
            (Fin (F.k + 1) → (R2 →L[ℝ] R2))) ×ˢ (univ : Set (Fin (F.k + 1) → (R2 →L[ℝ] R2))),
        |lawU F pd RJ w.1 w.2.1 w.2.2.1 w.2.2.2 - lawU F pd RJ w'.1 w'.2.1 w'.2.2.1 w'.2.2.2| ≤
            L * ‖w - w'‖ := by
  obtain ⟨Bc, Lc, Lcl, BP, LP, Mw, Lw, hBc, hLc, _, hBP, hLP, _, _, hcore⟩ :=
    lawV_reg_aux_core F B hB R γ c r₀ hR hc hRJ
  obtain ⟨Ba, La, Bs, Ls, hBa, hLa, _, hLs, haS⟩ :=
    lawW_reg_aux_aW_sig F (R := R) (γ := γ) (c := c) (r₀ := r₀) (RJ := RJ) (T := B.Tera) hR hc hRJ
  obtain ⟨MH, hMH, hH2⟩ := lawU_reg_aux_H2
  obtain ⟨Hb, hHbdef⟩ : ∃ Hb : ℝ, Hb = |Real.exp (-4) / flatZ| := ⟨_, rfl⟩
  have hHb0 : 0 ≤ Hb := by rw [hHbdef]; exact abs_nonneg _
  have hH : ∀ x, |deriv flatStep x| ≤ Hb := fun x ↦ by
    rw [hHbdef, abs_of_nonneg (flatStep_monotone.2 x)]
    exact (flatStep_deriv_le x).trans (le_abs_self _)
  have hΨ0 : 0 ≤ |B.psiHi| := abs_nonneg _
  have hΦ0 : 0 ≤ |B.varpiHi| := abs_nonneg _
  refine ⟨?_, ?_, ?_, ?_, fun pd hpd hsv ↦ ?_⟩
  rotate_left 4
  · obtain ⟨c0B, c0L, c1B, c1L, clI, -, PuB, PuL, PCB, PCL, -, -⟩ := hcore pd hpd
    obtain ⟨aB, aL, sB, sL⟩ := haS
    have hψ : |pd.psi0| ≤ |B.psiHi| :=
      abs_le_abs hpd.psi.2 (by linarith [hB.psi, hpd.psi.1, hpd.psi.2])
    have hϖ : |pd.varpi| ≤ |B.varpiHi| :=
      abs_le_abs hpd.varpi.2 (by linarith [hB.varpi, hpd.varpi.1, hpd.varpi.2])
    have hψpos : 0 < pd.psi0 := hB.psi.trans_le hpd.psi.1
    have hψlt : pd.psi0 < Real.pi / 2 := by
      have := hpd.psi.2.trans hB.psiHi; linarith [Real.pi_gt_three]
    have hD : pd.D ≠ 0 := (hB.D.trans_le hpd.D.1).ne'
    set S : Set (ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) → (R2 →L[ℝ] R2))) :=
      Icc 0 B.Tera ×ˢ Region F R γ c r₀ ×ˢ univ ×ˢ univ
    have hClpos : ∀ w ∈ S, 0 < clampC F pd w.2.1 := fun w hw ↦ hB.C.trans_le (clI w hw).1
    have hs : ∀ t, slowOf pd t - svOf pd = pd.varpi * (t - pd.tCross) := by
      intro t; unfold Evolution.Tower.slowOf Evolution.Tower.svOf; ring
    have hE : ∀ w ∈ S, lawU F pd RJ w.1 w.2.1 w.2.2.1 w.2.2.2 =
        (aW F RJ w.2.1 w.2.2.2 +
          (fun _ ↦ pd.varpi * pd.psi0) w * deriv flatStep (slowOf pd w.1) +
          (fun _ ↦ pd.varpi * pd.psi0) w * dPu pd (pd.varpi * (w.1 - pd.tCross))
            (clampC F pd w.2.1) +
          (fun _ ↦ pd.psi0) w * dPC pd (pd.varpi * (w.1 - pd.tCross)) (clampC F pd w.2.1) *
            Cdot0 F pd.psi0 pd.levFloor w.2.1 (clampGr F RJ w.2.2.2)) *
        (max (sigW F w.2.1 - (fun _ ↦ pd.psi0) w * dPC pd (pd.varpi * (w.1 - pd.tCross))
          (clampC F pd w.2.1) *
          Cdot1 F pd.psi0 pd.levFloor w.2.1) (1 / 2))⁻¹ := by
      intro w hw
      obtain ⟨hSd, hCd⟩ := BoussinesqBlowup.Evolution.Tower.lawU_reg_aux_partials pd
          hψpos hψlt hsv hD
          (s := slowOf pd w.1) (hClpos w hw)
      simp only [lawU, denClamp, hSd, hCd, hs, div_eq_mul_inv]
      ring
    have kψB : ∀ w ∈ S, |(fun _ ↦ pd.psi0) w| ≤ |B.psiHi| := fun _ _ ↦ hψ
    have kψL : ∀ w ∈ S, ∀ w' ∈ S, |(fun _ ↦ pd.psi0) w - (fun _ ↦ pd.psi0) w'| ≤ 0 * ‖w - w'‖ :=
      fun _ _ _ _ ↦ by simp
    have kcB : ∀ w ∈ S, |(fun _ ↦ pd.varpi * pd.psi0) w| ≤ |B.varpiHi| * |B.psiHi| := fun _ _ ↦ by
      change |pd.varpi * pd.psi0| ≤ _; rw [abs_mul]; exact mul_le_mul hϖ hψ (abs_nonneg _) hΦ0
    have kcL : ∀ w ∈ S, ∀ w' ∈ S,
        |(fun _ ↦ pd.varpi * pd.psi0) w - (fun _ ↦ pd.varpi * pd.psi0) w'| ≤ 0 * ‖w - w'‖ :=
      fun _ _ _ _ ↦ by simp
    have HsB : ∀ w ∈ S, |deriv flatStep (slowOf pd w.1)| ≤ Hb := fun w _ ↦ hH _
    have HsL : ∀ w ∈ S, ∀ w' ∈ S, |deriv flatStep (slowOf pd w.1) -
        deriv flatStep (slowOf pd w'.1)| ≤
        (MH * |B.varpiHi|) * ‖w - w'‖ := by
      intro w _ w' _
      refine (hH2 _ _).trans ?_
      have h1 : |slowOf pd w.1 - slowOf pd w'.1| ≤ |B.varpiHi| * ‖w - w'‖ := by
        unfold Evolution.Tower.slowOf
        rw [← mul_sub, abs_mul, show w.1 - pd.manStart - (w'.1 - pd.manStart) = w.1 - w'.1 by ring]
        have ht : |w.1 - w'.1| ≤ ‖w - w'‖ := by
          have := norm_fst_le (w - w'); rwa [Real.norm_eq_abs] at this
        exact mul_le_mul hϖ ht (abs_nonneg _) hΦ0
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hMH
    have t1 := bound_lipschitz_mul (S := S) (mul_nonneg hΦ0 hΨ0) kcB kcL HsB HsL
    have t2 := bound_lipschitz_mul (S := S) (mul_nonneg hΦ0 hΨ0) kcB kcL PuB PuL
    have t3a := bound_lipschitz_mul (S := S) hΨ0 kψB kψL PCB PCL
    have t3 := bound_lipschitz_mul (S := S) (mul_nonneg hΨ0 hBP) t3a.1 t3a.2 c0B c0L
    have n0 := lawV_reg_aux_e_add (S := S) aB aL t1.1 t1.2
    have n1 := lawV_reg_aux_e_add (S := S) n0.1 n0.2 t2.1 t2.2
    have nn := lawV_reg_aux_e_add (S := S) n1.1 n1.2 t3.1 t3.2
    have d2 := bound_lipschitz_mul (S := S) (mul_nonneg hΨ0 hBP) t3a.1 t3a.2 c1B c1L
    have dd := lawV_reg_aux_e_sub (S := S) sB sL d2.1 d2.2
    have dm := lawV_reg_aux_e_max_const (S := S) (1 / 2 : ℝ) dd.1 dd.2
    have dlow : ∀ w ∈ S, (1 / 2 : ℝ) ≤
        max (sigW F w.2.1 - (fun _ ↦ pd.psi0) w * dPC pd (pd.varpi * (w.1 - pd.tCross))
          (clampC F pd w.2.1) *
          Cdot1 F pd.psi0 pd.levFloor w.2.1) (1 / 2) := fun _ _ ↦ le_max_right _ _
    have di := lawV_reg_aux_e_inv (S := S) (by norm_num : (0 : ℝ) < 1 / 2) dlow dm.2
    have fin := bound_lipschitz_mul (S := S) (by positivity) nn.1 nn.2 di.1 di.2
    refine ⟨fun w hw ↦ ?_, fun w hw w' hw' ↦ ?_⟩
    · rw [hE w hw]; exact fin.1 w hw
    · rw [hE w hw, hE w' hw']; exact fin.2 w hw w' hw'
  · positivity
  · positivity

/-- `lawU` is jointly Lipschitz in time, state and gradients, uniformly over the box. -/
theorem lawU_reg_aux_jointLip (B : PhaseBox) (hB : B.Valid) (R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ)
    (hR : 0 ≤ R) (hc : 0 < c) {RJ : ℝ}
    (hRJ : 0 ≤ RJ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ pd : PhaseData, pd.InBox B → 1 ≤ svOf pd →
      ∀ w ∈ Icc 0 B.Tera ×ˢ Region F R γ c r₀ ×ˢ (univ : Set
        (Fin (F.k + 1) → (R2 →L[ℝ] R2))) ×ˢ (univ : Set (Fin (F.k + 1) → (R2 →L[ℝ] R2))),
      ∀ w' ∈ Icc 0 B.Tera ×ˢ Region F R γ c r₀ ×ˢ (univ : Set
        (Fin (F.k + 1) → (R2 →L[ℝ] R2))) ×ˢ (univ : Set (Fin (F.k + 1) → (R2 →L[ℝ] R2))),
        |lawU F pd RJ w.1 w.2.1 w.2.2.1 w.2.2.2 - lawU F pd RJ w'.1 w'.2.1 w'.2.2.1 w'.2.2.2| ≤
            L * ‖w - w'‖ := by
  obtain ⟨L, _, hL0, -, h⟩ := lawU_bound_lipschitz F B hB R γ c r₀ hR hc hRJ
  exact ⟨L, hL0, fun pd hpd hsv ↦ (h pd hpd hsv).2⟩

/-- The steering law `lawU` is regular, uniformly over phase data in the box. -/
theorem lawU_reg (B : PhaseBox) (hB : B.Valid) (R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ) (hR : 0 ≤ R)
    (hc : 0 < c) {RJ : ℝ}
    (hRJ : 0 ≤ RJ) :
    ∃ Lφ Mφ : ℝ, 0 ≤ Lφ ∧ 0 ≤ Mφ ∧ ∀ pd : PhaseData, pd.InBox B → 1 ≤ svOf pd →
      LawReg F (lawU F pd RJ) B.Tera R γ c r₀ Lφ Mφ := by
  obtain ⟨L, M, hL0, hM0, h⟩ := lawU_bound_lipschitz F B hB R γ c r₀ hR hc hRJ
  exact ⟨L, M, hL0, hM0, fun pd hpd hsv ↦
    lawV_reg_aux_pack4 F (lawU F pd RJ) B.Tera R γ c r₀ M L hL0 (h pd hpd hsv).1 (h pd hpd hsv).2⟩

/-- Before the manoeuvre `lawU` is the window law. -/
theorem lawU_pre_value (pd : PhaseData) (RJ : ℝ) (hψ : 0 < pd.psi0) (hψ' : pd.psi0 < Real.pi / 2)
    (hsv : 1 ≤ svOf pd)
    (hD : pd.D ≠ 0) (hCf : 0 < pd.Cfloor) (hCC : pd.Cfloor ≤ pd.Chi) (t : ℝ)
    (ht : slowOf pd t ≤ svOf pd) (z : E F)
    (J D : Fin (F.k + 1) → (R2 →L[ℝ] R2)) :
    lawU F pd RJ t z J D = (aW F RJ z D + pd.varpi * (pd.psi0 * deriv flatStep (slowOf pd t))) /
      denClamp (sigW F z) := by
  rcases lt_or_eq_of_le ht with hlt | heq
  · obtain ⟨hS, hC⟩ := BoussinesqBlowup.Evolution.Tower.lawU_eq_on_phases_aux_pre pd hlt
        (clampC F pd z)
    unfold lawU
    rw [hS, hC]
    simp only [zero_mul, add_zero, sub_zero]
  · have hcl : 0 < clampC F pd z := hCf.trans_le (le_min (le_max_right _ _) hCC)
    obtain ⟨hS, hC⟩ := BoussinesqBlowup.Evolution.Tower.lawU_reg_aux_partials pd hψ hψ' hsv hD
        (s := slowOf pd t) hcl
    rw [heq, sub_self] at hS hC
    obtain ⟨hPu, hPC⟩ := Evolution.Tower.dPu_dPC_zero_of_pos pd hψ hψ' hD hcl
    unfold lawU
    rw [heq, hS, hC, hPu, hPC]
    simp only [mul_zero, zero_mul, add_zero, sub_zero]

/-- With the level and `Cof` inside the floors, `clampC` is `Cof`. -/
theorem clampC_eq (pd : PhaseData) (z : E F) (hlev : pd.levFloor ≤ level F z)
    (hC : pd.Cfloor ≤ Cof F pd.psi0 z)
    (hC' : Cof F pd.psi0 z ≤ pd.Chi) : clampC F pd z = Cof F pd.psi0 z := by
  unfold clampC
  rw [max_eq_left hlev]
  unfold Cof at hC hC' ⊢
  rw [max_eq_left hC, min_eq_left hC']

/-- The layer rows of `historyOf`. -/
private theorem historyOf_reads_aux_layer {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T T' : Tower.TowerData g κc Pr)
    (b : Tower.RingBaseParams g) (k : ℕ) (pn : LayerParams) (horizon s : ℝ) (i : Fin (k + 1)) :
    Analysis.Poly.linVec ((historyOf T T' b k pn horizon s).2.2.2.2.2 i).1 =
      T'.pl.xiN (i.val + 1) (max s (T.pl.tIn (i.val + 1))) := by
  have hM : 1 ≤ (if i.val + 1 ≤ k then T.pl.P (i.val + 1) else pn).M :=
    Evolution.reg_solOp_size_aux_M _
  change Analysis.Poly.linVec (Analysis.jet ((if i.val + 1 ≤ k then T.pl.P (i.val + 1) else pn).M)
    (T'.pl.X (i.val + 1) (max s (T.pl.tIn (i.val + 1))))) = _
  rw [Evolution.Tower.historyOf_reads_aux_linVec_jet hM]
  simp [Tower.TowerData.xiN]

/-- The rows of `historyOf` read off the recorded tower: ψ, base data, centre, nodes and the layer
data. -/
theorem historyOf_reads {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T T' : Tower.TowerData g κc Pr)
    (b : Tower.RingBaseParams g) (k : ℕ) (pn : LayerParams) (horizon s : ℝ)
    (hs : T.pl.tIn (k + 1) ≤ s) (hs' : T.pl.tIn k ≤ s) :
    childXi (frameOf T b k pn horizon) (historyOf T T' b k pn horizon s) = T'.pl.xiN (k + 1) s ∧
    parentXi (frameOf T b k pn horizon) (historyOf T T' b k pn horizon s) = T'.pl.xiN k s ∧
    level (frameOf T b k pn horizon) (historyOf T T' b k pn horizon s) =
      inner ℝ (perp (T'.pl.xiN (k + 1) s)) (T'.pl.xiN k s) ∧
    Cof (frameOf T b k pn horizon) (T'.pl.psi0 (k + 1)) (historyOf T T' b k pn horizon s) =
      T'.pl.childC k s := by
  have h1 : childXi (frameOf T b k pn horizon) (historyOf T T' b k pn horizon s) =
      T'.pl.xiN (k + 1) s := by
    change Analysis.Poly.linVec ((historyOf T T' b k pn horizon s).2.2.2.2.2 (Fin.last k)).1 = _
    rw [historyOf_reads_aux_layer, Fin.val_last, max_eq_left hs]
  have h2 : parentXi (frameOf T b k pn horizon) (historyOf T T' b k pn horizon s) =
      T'.pl.xiN k s := by
    by_cases hk : k = 0
    · subst hk
      change frameE2 (T'.pl.ψ s) = _
      simp [Tower.TowerData.xiN]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hdif : parentXi (frameOf T b k pn horizon) (historyOf T T' b k pn horizon s) =
          Analysis.Poly.linVec ((historyOf T T' b k pn horizon s).2.2.2.2.2 ⟨k - 1,
            by change k - 1 < k + 1; omega⟩).1 := by
        unfold parentXi
        rw [dite_eq_right (show ¬ (frameOf T b k pn horizon).k = 0 from hk)]
        rfl
      rw [hdif]
      have hl := historyOf_reads_aux_layer T T' b k pn horizon s ⟨k - 1, by omega⟩
      simp only [Nat.sub_add_cancel hk1, max_eq_left hs'] at hl
      exact hl
  refine ⟨h1, h2, by rw [level, h1, h2], ?_⟩
  rw [Cof, level, h1, h2]
  unfold Tower.TowerData.childC
  by_cases hη : T'.pl.xiN k s = 0
  · simp [hη]
  · have hc : (‖T'.pl.xiN k s‖)⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hη)
    rw [inner_smul_right, inner_smul_right, mul_div_assoc, mul_div_assoc, mul_div_mul_left _ _ hc]

/-- The run crosses at slow time `sv > 0`: the over-tilt control of the child coefficient stays
below 1 before `sv` and reaches 1 at `sv`. -/
@[expose]
def Crossed {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T'' : Tower.TowerData g κc Pr) (k : ℕ)
    (sv : ℝ) : Prop :=
  0 < sv ∧
    (∀ s ∈ Ico 0 sv, overTilt (T''.pl.psi0 (k + 1)) (flatControl s)
      (T''.pl.childC k (T''.pl.ofSlow k s)) < 1) ∧
    overTilt (T''.pl.psi0 (k + 1)) (flatControl sv) (T''.pl.childC k (T''.pl.ofSlow k sv)) = 1

/-- `u` is a phase switch of stage `k`: the manoeuvre start, the crossing, or the end of the
over-tilt. -/
@[expose]
def SwitchAt {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T'' : Tower.TowerData g κc Pr) (k : ℕ)
    (c : Tower.ControlMember Tower.flatScheme) (u : ℝ) :
    Prop :=
  u = T''.pl.manStart (k + 1) ∨ (∃ sv : ℝ, Crossed T'' k sv ∧ u = T''.pl.ofSlow k sv) ∨
    (∃ sv : ℝ, Crossed T'' k sv ∧ u = T''.pl.ofSlow k (sv + c.D))

/-- The wave vectors along a partial run are continuous. -/
private theorem childC_continuousOn_aux_xiN {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ)
    (T T' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g) (k : ℕ) (βnext Λnext aPn : ℝ)
    (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k
      c βnext Λnext aPn t₁) (m : ℕ) (hm1 : 1 ≤ m)
    (hm : m ≤ k + 1) : ContinuousOn (T'.pl.xiN m) (Icc (T'.pl.tIn m) t₁) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreal, -, -⟩ := hrun
  obtain ⟨R, hR, -⟩ := hreal m hm1 hm
  have hXt : ContinuousOn R.Xt (Icc (T'.pl.tIn m) t₁) :=
    fun t ht ↦ (R.phase.solves t ht).continuousWithinAt
  have hM : 1 ≤ (T'.pl.P m).M := Evolution.reg_solOp_size_aux_M _
  have heq : ∀ t ∈ Icc (T'.pl.tIn m) t₁, T'.pl.xiN m t = Analysis.Poly.linVec (R.Xt t) := by
    intro t ht
    have hX : T'.pl.X m t = Analysis.Poly.eval (R.Xt t) := by
      funext x; exact (hR.X_eq t ht x).symm
    have hm0 : m ≠ 0 := by omega
    conv_rhs => rw [← Analysis.D3_1_jet_eval (T'.pl.P m).M (R.Xt t)]
    rw [Evolution.Tower.historyOf_reads_aux_linVec_jet hM]
    simp [Tower.TowerData.xiN, hm0, hX]
  exact ((Evolution.reg_uFrPres_pkg_aux_linVec_cont _).comp_continuousOn hXt).congr heq

/-- The child coefficient is continuous along a partial run. -/
theorem childC_continuousOn {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ)
    (T T' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g) (k : ℕ) (hk : 1 ≤ k)
    (pn : LayerParams)
    (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c
      pn.β pn.Λ pn.aPrev t₁) (hmono : T.pl.t (k - 1) ≤ T.pl.t k)
    (t : ℝ) (ht : t ∈ Icc (T.pl.t k) t₁)
    (hlev : ∀ t' ∈ Icc (T.pl.t k) t, inner ℝ (perp (T'.pl.xiN (k + 1) t')) (T'.pl.xiN k t') ≠ 0) :
    ContinuousOn (T'.pl.childC k) (Icc (T.pl.t k) t) := by
  have hA := hrun.1
  have ht1 : T'.pl.tIn (k + 1) = T.pl.t k := by
    change T'.pl.t (k + 1 - 1) = T.pl.t k; rw [Nat.add_sub_cancel]; exact (hA.pl.times k le_rfl).1
  have ht0 : T'.pl.tIn k ≤ T.pl.t k := by
    change T'.pl.t (k - 1) ≤ T.pl.t k; rw [(hA.pl.times (k - 1) (Nat.sub_le k 1)).1]; exact hmono
  have hsub1 : Icc (T.pl.t k) t ⊆ Icc (T'.pl.tIn (k + 1)) t₁ := by
    rw [ht1]; exact Icc_subset_Icc_right ht.2
  have hsub0 : Icc (T.pl.t k) t ⊆ Icc (T'.pl.tIn k) t₁ := Icc_subset_Icc ht0 ht.2
  have h1 : ContinuousOn (T'.pl.xiN (k + 1)) (Icc (T.pl.t k) t) :=
    (childC_continuousOn_aux_xiN Kop hK χ₀ hχ ηc T T' b k pn.β pn.Λ pn.aPrev c t₁ hrun
      (k + 1) (by omega) le_rfl).mono hsub1
  have h0 : ContinuousOn (T'.pl.xiN k) (Icc (T.pl.t k) t) :=
    (childC_continuousOn_aux_xiN Kop hK χ₀ hχ ηc T T' b k pn.β pn.Λ pn.aPrev c t₁
      hrun k hk (by omega)).mono hsub0
  have hne : ∀ t' ∈ Icc (T.pl.t k) t, T'.pl.xiN k t' ≠ 0 :=
    fun t' ht' h ↦ hlev t' ht' (by rw [h, inner_zero_right])
  have hn : ContinuousOn (fun t' ↦ (‖T'.pl.xiN k t'‖)⁻¹ • T'.pl.xiN k t') (Icc (T.pl.t k) t) :=
    ((h0.norm.inv₀ fun t' ht' ↦ (norm_ne_zero_iff.mpr (hne t' ht')))).smul h0
  have hden : ∀ t' ∈ Icc (T.pl.t k) t,
      inner ℝ (perp (T'.pl.xiN (k + 1) t')) ((‖T'.pl.xiN k t'‖)⁻¹ • T'.pl.xiN k t') ≠ 0 := by
    intro t' ht'
    rw [inner_smul_right]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (hne t' ht'))) (hlev t' ht')
  unfold Tower.TowerData.childC
  exact ((continuousOn_const.mul (h1.inner hn)).div
    ((Tower.frame2D_facts_aux_perp_continuous.comp_continuousOn h1).inner hn) hden)

/-- The over-tilt control of the child coefficient is continuous in the slow time. -/
private theorem cross_dichotomy_aux_cont {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ)
    (T T' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g) (k : ℕ) (hk : 1 ≤ k)
    (pn : LayerParams)
    (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c
      pn.β pn.Λ pn.aPrev t₁) (hmono : T.pl.t (k - 1) ≤ T.pl.t k)
    (hψ : 0 < T'.pl.psi0 (k + 1)) (hψ' : T'.pl.psi0 (k + 1) < Real.pi / 2) (hϖ : 0 < T'.pl.varpiS k)
    (t : ℝ) (ht : t ∈ Icc (T'.pl.manStart (k + 1)) t₁)
    (hlev : ∀ t' ∈ Icc (T.pl.t k) t, inner ℝ (perp (T'.pl.xiN (k + 1) t')) (T'.pl.xiN k t') ≠ 0) :
    ContinuousOn (fun s' ↦ overTilt (T'.pl.psi0 (k + 1)) (flatControl s')
      (T'.pl.childC k (T'.pl.ofSlow k s')))
      (Icc 0 (T'.pl.slow k t)) := by
  have hman : T.pl.t k < T'.pl.manStart (k + 1) := hrun.2.2.2.2.1
  have hC : ContinuousOn (T'.pl.childC k) (Icc (T.pl.t k) t) :=
    childC_continuousOn Kop hK χ₀ hχ ηc T T' b k hk pn c t₁ hrun hmono t
      ⟨hman.le.trans ht.1, ht.2⟩ hlev
  have hof : Continuous (T'.pl.ofSlow k) := by
    unfold Tower.TowerData.ofSlow; exact continuous_const.add (continuous_id.div_const _)
  have hmaps : MapsTo (T'.pl.ofSlow k) (Icc 0 (T'.pl.slow k t)) (Icc (T.pl.t k) t) := by
    intro s hs
    unfold Tower.TowerData.ofSlow
    have hslow : T'.pl.slow k t / T'.pl.varpiS k = t - T'.pl.manStart (k + 1) := by
      have hne : T'.pl.varpiS k ≠ 0 := hϖ.ne'
      rw [div_eq_iff hne]; unfold Tower.TowerData.slow Tower.TowerData.varpiS; ring
    constructor
    · have : 0 ≤ s / T'.pl.varpiS k := div_nonneg hs.1 hϖ.le
      linarith
    · have : s / T'.pl.varpiS k ≤ T'.pl.slow k t / T'.pl.varpiS k :=
        div_le_div_of_nonneg_right hs.2 hϖ.le
      linarith
  have h1 : ContinuousOn (fun s' ↦ T'.pl.childC k (T'.pl.ofSlow k s')) (Icc 0 (T'.pl.slow k t)) :=
    hC.comp hof.continuousOn hmaps
  have h2 : Continuous (fun s' ↦ Real.tan (T'.pl.psi0 (k + 1) * flatControl s')) := by
    have hc : Continuous (fun s' ↦ T'.pl.psi0 (k + 1) * flatControl s') :=
      continuous_const.mul (by unfold flatControl; exact flatStep_contDiff.continuous)
    refine (Real.continuousOn_tan.comp_continuous hc fun s' ↦ ?_)
    have hp := ReducedSystem.flatRealizedControl_smooth_step_aux s'
    change Real.cos (T'.pl.psi0 (k + 1) * flatControl s') ≠ 0
    refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'
    · have : 0 ≤ T'.pl.psi0 (k + 1) * flatStep s' := mul_nonneg hψ.le hp.1
      unfold flatControl; linarith [Real.pi_pos]
    · have : T'.pl.psi0 (k + 1) * flatStep s' ≤ T'.pl.psi0 (k + 1) :=
        mul_le_of_le_one_right hψ.le hp.2
      unfold flatControl; linarith
  unfold overTilt
  exact (h1.mul h2.continuousOn).div_const _

/-- Up to a time, a partial run has either crossed at some slow time or stayed below the over-tilt
threshold. -/
theorem cross_dichotomy {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ)
    (T T' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g) (k : ℕ) (hk : 1 ≤ k)
    (pn : LayerParams)
    (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c
      pn.β pn.Λ pn.aPrev t₁) (hmono : T.pl.t (k - 1) ≤ T.pl.t k)
    (hψ : 0 < T'.pl.psi0 (k + 1)) (hψ' : T'.pl.psi0 (k + 1) < Real.pi / 2) (hϖ : 0 < T'.pl.varpiS k)
    (t : ℝ) (ht : t ∈ Icc (T'.pl.manStart (k + 1)) t₁)
    (hlev : ∀ t' ∈ Icc (T.pl.t k) t, inner ℝ (perp (T'.pl.xiN (k + 1) t')) (T'.pl.xiN k t') ≠ 0) :
    (∀ s' ∈ Icc 0 (T'.pl.slow k t),
      overTilt (T'.pl.psi0 (k + 1)) (flatControl s') (T'.pl.childC k (T'.pl.ofSlow k s')) < 1) ∨
    (∃ sv : ℝ, Crossed T' k sv ∧ T'.pl.ofSlow k sv ≤ t) := by
  set g : ℝ → ℝ := fun s' ↦
      overTilt (T'.pl.psi0 (k + 1)) (flatControl s') (T'.pl.childC k (T'.pl.ofSlow k s')) with hg
  have hcont := cross_dichotomy_aux_cont Kop hK χ₀ hχ ηc T T' b k hk pn c t₁ hrun hmono hψ
      hψ' hϖ t ht hlev
  by_cases hall : ∀ s' ∈ Icc 0 (T'.pl.slow k t), g s' < 1
  · exact Or.inl hall
  right
  push Not at hall
  obtain ⟨s₁, hs₁, hge⟩ := hall
  have hS0 : 0 ≤ T'.pl.slow k t := by grind
  have hg0 : g 0 = 0 := by
    simp only [hg, overTilt, flatControl, flatStep_of_nonpos 0 le_rfl, mul_zero,
        Real.tan_zero, zero_div]
  have h0mem : (0 : ℝ) ∈ Icc 0 (T'.pl.slow k t) := ⟨le_rfl, hS0⟩
  have hcw := hcont 0 h0mem
  rw [Metric.continuousWithinAt_iff] at hcw
  obtain ⟨δ, hδ, hδ'⟩ := hcw (1 / 2) (by norm_num)
  have hsmall : ∀ s' ∈ Icc 0 (T'.pl.slow k t), s' < δ → g s' < 1 := by
    intro s' hs' hlt
    have h := hδ' hs' (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hs'.1]; exact hlt)
    change dist (g s') (g 0) < 1 / 2 at h
    rw [Real.dist_eq, hg0, sub_zero] at h
    linarith [le_abs_self (g s')]
  have hs₁δ : δ ≤ s₁ := by grind
  obtain ⟨sv, hsv, hroot, hbefore⟩ :=
    Kit.first_root_of_sign_change (fun s' ↦ 1 - g s') (δ / 2) (T'.pl.slow k t)
    (by positivity) ((continuousOn_const.sub hcont).mono (Icc_subset_Icc_left (by positivity)))
    (fun D hD hDle ↦ by
      have hD' : D ∈ Icc 0 (T'.pl.slow k t) := ⟨hD.le, by linarith [hs₁.2]⟩
      linarith [hsmall D hD' (by linarith)])
    ⟨s₁, ⟨by linarith, hs₁.2⟩, by linarith⟩
  refine ⟨sv, ⟨by linarith [hsv.1], fun s' hs' ↦ ?_, by linarith⟩, ?_⟩
  · rcases eq_or_lt_of_le hs'.1 with h | h
    · rw [← h]; change g 0 < 1; rw [hg0]; norm_num
    · have := hbefore s' h hs'.2; change g s' < 1; linarith
  · unfold Tower.TowerData.ofSlow
    have hslow : T'.pl.slow k t / T'.pl.varpiS k = t - T'.pl.manStart (k + 1) := by
      have hne : T'.pl.varpiS k ≠ 0 := hϖ.ne'
      rw [div_eq_iff hne]; unfold Tower.TowerData.slow Tower.TowerData.varpiS; ring
    have : sv / T'.pl.varpiS k ≤ T'.pl.slow k t / T'.pl.varpiS k :=
      div_le_div_of_nonneg_right hsv.2 hϖ.le
    linarith

/-- The constants of a local step at stage `k`. -/
structure StepConsts (k : ℕ) where
  /-- The size bound of the region. -/
  R : ℝ
  /-- The Jacobian bound of the region. -/
  γ : ℝ
  /-- The wave vector floor of the region. -/
  c : ℝ
  /-- The radii of the region, one per layer. -/
  r₀ : Fin (k + 1) → ℝ
  /-- The radius of the step ball around the history. -/
  r : ℝ
  /-- The phase box of the stage. -/
  box : PhaseBox
  /-- The gradient radius. -/
  RJ : ℝ
  /-- The margin of the history gradients below `RJ`. -/
  ρ : ℝ
  /-- The bound on the steering rate. -/
  Mυ : ℝ
  /-- The margin used in the Lipschitz smallness condition. -/
  ρJ : ℝ

/-- The facts about a partial run up to `t₀` that the local step needs: the history stays well
inside the region with gradient, denominator and level margins, the steering law is Lipschitz with a
small constant, and the phase quantities lie in the box. -/
structure StepFactsCore {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (Kop : (R2 → ℝ) → R2 → R2) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀)
    (T T' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g) (k : ℕ) (pn : LayerParams)
    (c : Tower.ControlMember Tower.flatScheme) (t₀ : ℝ) (Γ : StepConsts k) : Prop where
  /-- The phase box satisfies its admissibility conditions. -/
  boxOK : Γ.box.Valid
  /-- The radius `r` of the step ball is positive. -/
  r_pos : 0 < Γ.r
  /-- The frame of the stage passes the checks `FrameOK` with the step constants. -/
  frameOK : FrameOK (frameOf T b k pn Γ.box.Tera) κc Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀
  /-- The stage time `t_k` is nonnegative. -/
  tk_nonneg : 0 ≤ T.pl.t k
  /-- The step fits before the horizon: `t₀ + r ≤ Tera`. -/
  room : t₀ + Γ.r ≤ Γ.box.Tera
  /-- The history is continuous on `[0, t₀]`. -/
  cont : ContinuousOn (historyOf T T' b k pn Γ.box.Tera) (Icc 0 t₀)
  /-- The ball of radius `r` around the history stays in the region of the frame. -/
  mem : ∀ s ∈ Icc 0 t₀,
    closedBall (historyOf T T' b k pn Γ.box.Tera s) Γ.r ⊆
      Region (frameOf T b k pn Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀
  /-- The history satisfies `HistOK` up to `t₀`. -/
  histOK : HistOK (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
    (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t₀ Γ.R
  /-- Once the manoeuvre has begun, `psi0` lies in the box. -/
  psi0 : T'.pl.manStart (k + 1) ≤ t₀ → Γ.box.psiLo ≤ T'.pl.psi0 (k + 1) ∧
    T'.pl.psi0 (k + 1) ≤ Γ.box.psiHi
  /-- `psi0` of the new layer lies in the box. -/
  psi_box : Γ.box.psiLo ≤ T'.pl.psi0 (k + 1) ∧ T'.pl.psi0 (k + 1) ≤ Γ.box.psiHi
  /-- The parameters of layer `k + 1` are `pn`. -/
  pn_eq : T'.pl.P (k + 1) = pn
  /-- The gradient margin `ρ` is positive. -/
  ρ_pos : 0 < Γ.ρ
  /-- Along the stage, the site and node gradients of the history stay below `RJ - ρ`. -/
  gradJ : ∀ s ∈ Icc (T.pl.t k) t₀, ∀ i : Fin (k + 1),
    ‖siteGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
      (historyOf T T' b k pn Γ.box.Tera) (rateHist T') s i‖ ≤ Γ.RJ - Γ.ρ ∧
    ‖nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
      (historyOf T T' b k pn Γ.box.Tera) (rateHist T') s i‖ ≤ Γ.RJ - Γ.ρ
  /-- On the step ball the over-tilt correction to the denominator is at most `1/4`. -/
  den : ∀ s ∈ Icc (T.pl.t k) t₀, ∀ z ∈ closedBall ((historyOf T T' b k pn Γ.box.Tera) s) Γ.r,
    ∀ pd : PhaseData, pd.InBox Γ.box → ∀ u : ℝ,
    |dPsiC pd u (clampC (frameOf T b k pn Γ.box.Tera) pd z) * Cdot1 (frameOf T b k pn Γ.box.Tera)
        pd.psi0 pd.levFloor z| ≤ 1 / 4
  /-- On the step ball `sigW > 3/4`. -/
  sigW_ok : ∀ s ∈ Icc (T.pl.t k) t₀, ∀ z ∈ closedBall ((historyOf T T' b k pn Γ.box.Tera) s) Γ.r,
        3 / 4 < sigW (frameOf T b k pn Γ.box.Tera) z
  /-- The rate of ψ along the history is at most `Mυ - 2` in absolute value. -/
  hist_rate : ∀ s ∈ Icc 0 t₀, |rateHist T' s| ≤ Γ.Mυ - 2
  /-- The steering law `lawU` is `L`-Lipschitz on the region for every phase data in the box, with
  `L (r + 3 ρJ) ≤ 1`. -/
  lipSmall : ∃ L : ℝ, 0 ≤ L ∧
    (∀ pd : PhaseData, pd.InBox Γ.box → 1 ≤ svOf pd →
      ∀ w ∈ (Icc 0 Γ.box.Tera ×ˢ Region (frameOf T b k pn Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀ ×ˢ
        (univ : Set (Fin (k + 1) → (R2 →L[ℝ] R2))) ×ˢ (univ : Set (Fin (k + 1) → (R2 →L[ℝ] R2)))),
        ∀ w' ∈ (Icc 0 Γ.box.Tera ×ˢ Region (frameOf T b k pn Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀ ×ˢ
          (univ : Set (Fin (k + 1) → (R2 →L[ℝ] R2))) ×ˢ (univ : Set (Fin (k + 1) → (R2 →L[ℝ] R2)))),
        |lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ w.1 w.2.1 w.2.2.1 w.2.2.2 -
            lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ w'.1 w'.2.1 w'.2.2.1 w'.2.2.2| ≤
            L * ‖w - w'‖) ∧
    L * (Γ.r + 3 * Γ.ρJ) ≤ 1
  /-- The margin `ρJ` is positive. -/
  ρJ_pos : 0 < Γ.ρJ
  /-- Along every admissible path from a history in the region with rate bounded by `Mυ`, the site
  and node gradients stay below `RJ`. -/
  gradBound : ∀ (s₀ T₁ : ℝ) (h Z : ℝ → E (frameOf T b k pn Γ.box.Tera)) (υh υ : ℝ → ℝ), 0 ≤ s₀ →
            s₀ ≤ T₁ → T₁ ≤ Γ.box.Tera →
    ContinuousOn h (Icc 0 s₀) →
            (∀ s ∈ Icc 0 s₀, h s ∈ Region (frameOf T b k pn Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) →
    HistOK (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) h υh s₀ Γ.R →
    Kit.VolterraAdm 0 s₀ T₁ h (Region (frameOf T b k pn Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) Z →
    ContinuousOn υ (Icc 0 T₁) → (∀ s ∈ Icc 0 s₀, υ s = υh s) → (∀ s ∈ Icc 0 T₁, |υ s| ≤ Γ.Mυ) →
    ∀ i : Fin (k + 1), ∀ t ∈ Icc s₀ T₁,
      ‖siteGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Z υ t i‖ < Γ.RJ ∧
            ‖nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
            Z υ t i‖ < Γ.RJ
  /-- Once the manoeuvre has begun, `varpiS` lies in the box. -/
  varpi : T'.pl.manStart (k + 1) ≤ t₀ → Γ.box.varpiLo ≤ T'.pl.varpiS k ∧
            T'.pl.varpiS k ≤ Γ.box.varpiHi
  /-- Once the manoeuvre has begun, its start time is nonnegative. -/
  manStart : T'.pl.manStart (k + 1) ≤ t₀ → 0 ≤ T'.pl.manStart (k + 1)
  /-- The over-tilt length of the member lies in the box. -/
  D : Γ.box.Dlo ≤ c.D ∧ c.D ≤ Γ.box.Dhi
  /-- On the step ball the level stays above the floor `levFloor`. -/
  level : ∀ s ∈ Icc (T.pl.t k) t₀, ∀ z ∈ closedBall (historyOf T T' b k pn Γ.box.Tera s) Γ.r,
    Γ.box.levFloor < level (frameOf T b k pn Γ.box.Tera) z
  /-- On the step ball the growth factor is positive. -/
  growth : ∀ s ∈ Icc (T.pl.t k) t₀, ∀ z ∈ closedBall (historyOf T T' b k pn Γ.box.Tera s) Γ.r,
    0 < growthOf (frameOf T b k pn Γ.box.Tera) z
  /-- The steering parameter of layer `k + 1` is positive. -/
  steer_pos : 0 < (T'.pl.P (k + 1)).steer
  /-- The stage times are monotone: `t_(k-1) ≤ t_k`. -/
  tmono : T.pl.t (k - 1) ≤ T.pl.t k
  /-- A crossing that has happened by `t₀` has slow time at least 1. -/
  svCoast : ∀ sv : ℝ, Crossed T' k sv → T'.pl.ofSlow k sv ≤ t₀ → 1 ≤ sv
  /-- On the step ball the switch angle `steer (κc A_grad)^(-1/3)` lies in the box. -/
  psiAtSwitch : ∀ s ∈ Icc (T.pl.t k) t₀, ∀ z ∈ closedBall (historyOf T T' b k pn Γ.box.Tera s) Γ.r,
    Γ.box.psiLo ≤ (T'.pl.P (k + 1)).steer * (κc * AgradOf (frameOf T b k pn Γ.box.Tera) z) ^
            (-(1 / 3 : ℝ)) ∧
    (T'.pl.P (k + 1)).steer * (κc * AgradOf (frameOf T b k pn Γ.box.Tera) z) ^
            (-(1 / 3 : ℝ)) ≤ Γ.box.psiHi
  /-- After the crossing the coefficient `Cof` stays between the clamp floors `Cfloor` and `Chi` on
  the step ball. -/
  reads : ∀ sv : ℝ, Crossed T' k sv → T'.pl.ofSlow k sv ≤ t₀ → ∀ s ∈ Icc (T'.pl.ofSlow k sv) t₀,
    ∀ z ∈ closedBall (historyOf T T' b k pn Γ.box.Tera s) Γ.r,
      Γ.box.Cfloor < Cof (frameOf T b k pn Γ.box.Tera) (T'.pl.psi0 (k + 1)) z ∧
      Cof (frameOf T b k pn Γ.box.Tera) (T'.pl.psi0 (k + 1)) z < Γ.box.Chi
  /-- The crossing slope lies in the box. -/
  slope : ∀ sv σv : ℝ, Crossed T' k sv → T'.pl.ofSlow k sv ≤ t₀ →
    HasDerivWithinAt (fun s ↦
            overTilt (T'.pl.psi0 (k + 1)) (flatControl s) (T'.pl.childC k (T'.pl.ofSlow k s)))
            σv (Iic sv) sv →
    Γ.box.sigLo ≤ σv ∧ σv ≤ Γ.box.sigHi
  /-- The manoeuvres of all lower layers have started by `t₀`. -/
  manStart_le : ∀ m, 1 ≤ m → m ≤ k → T'.pl.manStart m ≤ t₀

/-- The facts of `StepFactsCore` without the identification of the layer parameters, stated in a
frame. -/
structure StepFactsFrame {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (Kop : (R2 → ℝ) → R2 → R2) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀)
    (T T' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g) (k : ℕ) (pn : LayerParams)
    (c : Tower.ControlMember Tower.flatScheme) (t₀ : ℝ) (Γ : StepConsts k) : Prop where
  /-- The phase box satisfies its admissibility conditions. -/
  boxOK : Γ.box.Valid
  /-- The radius `r` of the step ball is positive. -/
  r_pos : 0 < Γ.r
  /-- The frame of the stage passes the checks `FrameOK` with the step constants. -/
  frameOK : FrameOK (frameOf T b k pn Γ.box.Tera) κc Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀
  /-- The stage time `t_k` is nonnegative. -/
  tk_nonneg : 0 ≤ T.pl.t k
  /-- The step fits before the horizon: `t₀ + r ≤ Tera`. -/
  room : t₀ + Γ.r ≤ Γ.box.Tera
  /-- The history is continuous on `[0, t₀]`. -/
  cont : ContinuousOn (historyOf T T' b k pn Γ.box.Tera) (Icc 0 t₀)
  /-- The ball of radius `r` around the history stays in the region of the frame. -/
  mem : ∀ s ∈ Icc 0 t₀,
    closedBall (historyOf T T' b k pn Γ.box.Tera s) Γ.r ⊆
      Region (frameOf T b k pn Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀
  /-- The history satisfies `HistOK` up to `t₀`. -/
  histOK : HistOK (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
    (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t₀ Γ.R
  /-- Once the manoeuvre has begun, `psi0` lies in the box. -/
  psi0 : T'.pl.manStart (k + 1) ≤ t₀ → Γ.box.psiLo ≤ T'.pl.psi0 (k + 1) ∧
    T'.pl.psi0 (k + 1) ≤ Γ.box.psiHi
  /-- `psi0` of the new layer lies in the box. -/
  psi_box : Γ.box.psiLo ≤ T'.pl.psi0 (k + 1) ∧ T'.pl.psi0 (k + 1) ≤ Γ.box.psiHi
  /-- The gradient margin `ρ` is positive. -/
  ρ_pos : 0 < Γ.ρ
  /-- Along the stage, the site and node gradients of the history stay below `RJ - ρ`. -/
  gradJ : ∀ s ∈ Icc (T.pl.t k) t₀, ∀ i : Fin (k + 1),
    ‖siteGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
      (historyOf T T' b k pn Γ.box.Tera) (rateHist T') s i‖ ≤ Γ.RJ - Γ.ρ ∧
    ‖nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
      (historyOf T T' b k pn Γ.box.Tera) (rateHist T') s i‖ ≤ Γ.RJ - Γ.ρ
  /-- On the step ball the over-tilt correction to the denominator is at most `1/4`. -/
  den : ∀ s ∈ Icc (T.pl.t k) t₀, ∀ z ∈ closedBall ((historyOf T T' b k pn Γ.box.Tera) s) Γ.r,
    ∀ pd : PhaseData, pd.InBox Γ.box → ∀ u : ℝ,
    |dPsiC pd u (clampC (frameOf T b k pn Γ.box.Tera) pd z) * Cdot1 (frameOf T b k pn Γ.box.Tera)
        pd.psi0 pd.levFloor z| ≤ 1 / 4
  /-- On the step ball `sigW > 3/4`. -/
  sigW_ok : ∀ s ∈ Icc (T.pl.t k) t₀, ∀ z ∈ closedBall ((historyOf T T' b k pn Γ.box.Tera) s) Γ.r,
        3 / 4 < sigW (frameOf T b k pn Γ.box.Tera) z
  /-- The rate of ψ along the history is at most `Mυ - 2` in absolute value. -/
  hist_rate : ∀ s ∈ Icc 0 t₀, |rateHist T' s| ≤ Γ.Mυ - 2
  /-- The steering law `lawU` is `L`-Lipschitz on the region for every phase data in the box, with
  `L (r + 3 ρJ) ≤ 1`. -/
  lipSmall : ∃ L : ℝ, 0 ≤ L ∧
    (∀ pd : PhaseData, pd.InBox Γ.box → 1 ≤ svOf pd →
      ∀ w ∈ (Icc 0 Γ.box.Tera ×ˢ Region (frameOf T b k pn Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀ ×ˢ
        (univ : Set (Fin (k + 1) → (R2 →L[ℝ] R2))) ×ˢ (univ : Set (Fin (k + 1) → (R2 →L[ℝ] R2)))),
        ∀ w' ∈ (Icc 0 Γ.box.Tera ×ˢ Region (frameOf T b k pn Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀ ×ˢ
          (univ : Set (Fin (k + 1) → (R2 →L[ℝ] R2))) ×ˢ (univ : Set (Fin (k + 1) → (R2 →L[ℝ] R2)))),
        |lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ w.1 w.2.1 w.2.2.1 w.2.2.2 -
            lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ w'.1 w'.2.1 w'.2.2.1 w'.2.2.2| ≤
            L * ‖w - w'‖) ∧
    L * (Γ.r + 3 * Γ.ρJ) ≤ 1
  /-- The margin `ρJ` is positive. -/
  ρJ_pos : 0 < Γ.ρJ
  /-- Along every admissible path from a history in the region with rate bounded by `Mυ`, the site
  and node gradients stay below `RJ`. -/
  gradBound : ∀ (s₀ T₁ : ℝ) (h Z : ℝ → E (frameOf T b k pn Γ.box.Tera)) (υh υ : ℝ → ℝ), 0 ≤ s₀ →
            s₀ ≤ T₁ → T₁ ≤ Γ.box.Tera →
    ContinuousOn h (Icc 0 s₀) →
            (∀ s ∈ Icc 0 s₀, h s ∈ Region (frameOf T b k pn Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) →
    HistOK (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) h υh s₀ Γ.R →
    Kit.VolterraAdm 0 s₀ T₁ h (Region (frameOf T b k pn Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) Z →
    ContinuousOn υ (Icc 0 T₁) → (∀ s ∈ Icc 0 s₀, υ s = υh s) → (∀ s ∈ Icc 0 T₁, |υ s| ≤ Γ.Mυ) →
    ∀ i : Fin (k + 1), ∀ t ∈ Icc s₀ T₁,
      ‖siteGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Z υ t i‖ < Γ.RJ ∧
            ‖nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
            Z υ t i‖ < Γ.RJ
  /-- Once the manoeuvre has begun, `varpiS` lies in the box. -/
  varpi : T'.pl.manStart (k + 1) ≤ t₀ → Γ.box.varpiLo ≤ T'.pl.varpiS k ∧
            T'.pl.varpiS k ≤ Γ.box.varpiHi
  /-- Once the manoeuvre has begun, its start time is nonnegative. -/
  manStart : T'.pl.manStart (k + 1) ≤ t₀ → 0 ≤ T'.pl.manStart (k + 1)
  /-- The over-tilt length of the member lies in the box. -/
  D : Γ.box.Dlo ≤ c.D ∧ c.D ≤ Γ.box.Dhi
  /-- On the step ball the level stays above the floor `levFloor`. -/
  level : ∀ s ∈ Icc (T.pl.t k) t₀, ∀ z ∈ closedBall (historyOf T T' b k pn Γ.box.Tera s) Γ.r,
    Γ.box.levFloor < level (frameOf T b k pn Γ.box.Tera) z
  /-- On the step ball the growth factor is positive. -/
  growth : ∀ s ∈ Icc (T.pl.t k) t₀, ∀ z ∈ closedBall (historyOf T T' b k pn Γ.box.Tera s) Γ.r,
    0 < growthOf (frameOf T b k pn Γ.box.Tera) z
  /-- The steering parameter of layer `k + 1` is positive. -/
  steer_pos : 0 < (T'.pl.P (k + 1)).steer
  /-- The stage times are monotone: `t_(k-1) ≤ t_k`. -/
  tmono : T.pl.t (k - 1) ≤ T.pl.t k
  /-- A crossing that has happened by `t₀` has slow time at least 1. -/
  svCoast : ∀ sv : ℝ, Crossed T' k sv → T'.pl.ofSlow k sv ≤ t₀ → 1 ≤ sv
  /-- On the step ball the switch angle `steer (κc A_grad)^(-1/3)` lies in the box. -/
  psiAtSwitch : ∀ s ∈ Icc (T.pl.t k) t₀, ∀ z ∈ closedBall (historyOf T T' b k pn Γ.box.Tera s) Γ.r,
    Γ.box.psiLo ≤ (T'.pl.P (k + 1)).steer * (κc * AgradOf (frameOf T b k pn Γ.box.Tera) z) ^
            (-(1 / 3 : ℝ)) ∧
    (T'.pl.P (k + 1)).steer * (κc * AgradOf (frameOf T b k pn Γ.box.Tera) z) ^
            (-(1 / 3 : ℝ)) ≤ Γ.box.psiHi
  /-- After the crossing the coefficient `Cof` stays between the clamp floors `Cfloor` and `Chi` on
  the step ball. -/
  reads : ∀ sv : ℝ, Crossed T' k sv → T'.pl.ofSlow k sv ≤ t₀ → ∀ s ∈ Icc (T'.pl.ofSlow k sv) t₀,
    ∀ z ∈ closedBall (historyOf T T' b k pn Γ.box.Tera s) Γ.r,
      Γ.box.Cfloor < Cof (frameOf T b k pn Γ.box.Tera) (T'.pl.psi0 (k + 1)) z ∧
      Cof (frameOf T b k pn Γ.box.Tera) (T'.pl.psi0 (k + 1)) z < Γ.box.Chi
  /-- The crossing slope lies in the box. -/
  slope : ∀ sv σv : ℝ, Crossed T' k sv → T'.pl.ofSlow k sv ≤ t₀ →
    HasDerivWithinAt (fun s ↦
            overTilt (T'.pl.psi0 (k + 1)) (flatControl s) (T'.pl.childC k (T'.pl.ofSlow k s)))
            σv (Iic sv) sv →
    Γ.box.sigLo ≤ σv ∧ σv ≤ Γ.box.sigHi
  /-- The manoeuvres of all lower layers have started by `t₀`. -/
  manStart_le : ∀ m, 1 ≤ m → m ≤ k → T'.pl.manStart m ≤ t₀

/-- `StepFactsCore` gives `StepFactsFrame`. -/
theorem StepFactsCore.toFrame {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    {Kop : (R2 → ℝ) → R2 → R2} {χ₀ : R2 → ℝ}
    {hχ : Layer.IsCorrectorBumpN g χ₀} {T T' : Tower.TowerData g κc Pr} {b : Tower.RingBaseParams g}
    {k : ℕ} {pn : LayerParams}
    {c : Tower.ControlMember Tower.flatScheme} {t₀ : ℝ} {Γ : StepConsts k}
    (h : StepFactsCore Kop χ₀ hχ T T' b k pn c t₀ Γ) :
    StepFactsFrame Kop χ₀ hχ T T' b k pn c t₀ Γ :=
  ⟨h.boxOK, h.r_pos, h.frameOK, h.tk_nonneg, h.room, h.cont, h.mem, h.histOK, h.psi0, h.psi_box,
    h.ρ_pos, h.gradJ, h.den, h.sigW_ok, h.hist_rate, h.lipSmall, h.ρJ_pos, h.gradBound, h.varpi,
    h.manStart, h.D, h.level, h.growth, h.steer_pos, h.tmono, h.svCoast, h.psiAtSwitch, h.reads,
    h.slope, h.manStart_le⟩

/-- The step facts for stages `k ≥ 1`: `StepFactsCore` plus the end of the ramp and the first
manoeuvre start. -/
structure StepFacts {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Kop : (R2 → ℝ) → R2 → R2) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀)
    (T T' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g) (k : ℕ) (pn : LayerParams)
    (c : Tower.ControlMember Tower.flatScheme) (t₀ : ℝ) (Γ : StepConsts k) : Prop
    extends StepFactsCore Kop χ₀ hχ T T' b k pn c t₀ Γ where
  /-- The ramp of the parent has ended: `N_(k-1) (t_k - t_(k-1)) ≥ 1`. -/
  rampEnded : 1 ≤ T.pl.N (k - 1) * (T.pl.t k - T.pl.t (k - 1))
  /-- The first manoeuvre starts before `t_k`. -/
  manStart1 : T.pl.manStart 1 ≤ T.pl.t k
  /-- The stage index is at least 1. -/
  hk : 1 ≤ k

/-- A crossing of a partial run has slow time at least 1. -/
theorem sv_ge_one {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ)
    (T T' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g) (k : ℕ) (hk : 1 ≤ k)
    (c : Tower.ControlMember Tower.flatScheme) (pn : LayerParams) (t₁ sv : ℝ)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c
      pn.β pn.Λ pn.aPrev t₁)
    (hmono : T.pl.t (k - 1) ≤ T.pl.t k) (htk : 0 ≤ T.pl.t k) (hψ : 0 < T'.pl.psi0 (k + 1))
    (hψ' : T'.pl.psi0 (k + 1) < Real.pi / 2)
    (hϖ : 0 < T'.pl.varpiS k) (hcr : Crossed T' k sv) (hsv' : T'.pl.ofSlow k sv < t₁)
    (hlev : ∀ t' ∈ Icc (T.pl.t k) t₁, inner ℝ (perp (T'.pl.xiN (k + 1) t')) (T'.pl.xiN k t') ≠ 0) :
    1 ≤ sv := by
  have hCc := childC_continuousOn Kop hK χ₀ hχ ηc T T' b k hk pn c t₁ hrun hmono t₁
      ⟨hrun.2.2.2.1, le_rfl⟩ hlev
  obtain ⟨-, -, -, -, hlt0, -, -, -, -, -, -, -, hψcd, -, -, hexcl, -, -, -, -⟩ := hrun
  refine Evolution.Tower.sv_ge_one_of_excursion T'.pl k c (T.pl.t k) t₁ sv hψ hψ' hϖ
      hcr hsv' hlt0 htk
    hψcd.continuousOn hCc fun hms ↦ ?_
  obtain ⟨ψref, pe, C, SD, -, hder, hexc, hC⟩ := hexcl hms
  exact ⟨ψref, pe, C, SD, fun t ht ↦ (hder t ht).continuousWithinAt, hexc, hC⟩

/-- The clamps are inactive along `f` on `[t₀, τ]`: gradients below `RJ` and the over-tilt
denominator above `1/2`. -/
@[expose]
def ClampsInactive {g : RingGeom} (F : Frame g) (Kop : (R2 → ℝ) → R2 → R2) (Pr : Profiles) (κc : ℝ)
    (ops : RingRecipeOps g Pr κc)
    (pd : PhaseData) (RJ : ℝ) (f : ℝ → E F) (υ : ℝ → ℝ) (t₀ τ : ℝ) : Prop :=
  ∀ t ∈ Icc t₀ τ,
    (∀ i : Fin (F.k + 1), ‖siteGrads F Kop Pr κc ops f υ t i‖ < RJ ∧
      ‖nodeGrads F Kop Pr κc ops f υ t i‖ < RJ) ∧
    1 / 2 < sigW F (f t) - dPsiC pd (slowOf pd t) (clampC F pd (f t)) *
      Cdot1 F pd.psi0 pd.levFloor (f t)

/-- The background velocity of a layer seen from the state. -/
theorem Cof_deriv_along_aux_U (Kop : (R2 → ℝ) → R2 → R2) (Pr : Profiles) (κc : ℝ)
    (ops : RingRecipeOps g Pr κc)
    (Z : ℝ → E F) (υ : ℝ → ℝ) (n : ℕ) (t : ℝ) (x : R2) :
    (bg F Kop Pr κc ops Z υ n).U t x = vStAt F Z υ t (nodeN F Z n t + x) +
      ∑ i : Fin n, (fieldOf F Kop Pr κc ops Z υ i.val).v t (nodeN F Z n t + x - nodeN F Z i.val t) -
      nodeVelOf F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) t := by
  change vStAt F Z υ t (nodeN F Z n t + x) +
      ∑ i : Fin n, (fieldsUpTo F Kop Pr κc ops Z υ n i).v t
        (nodeN F Z n t + x - nodeN F Z i.val t) - _ = _
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by rw [fieldsUpTo_apply]

/-- The steering velocity is linear in the rate. -/
theorem Cof_deriv_along_aux_vSt_smul (υ rc : ℝ) (x : R2) : vSt F υ rc x = υ • vSt F 1 rc x := by
  have hφ : ContDiff ℝ ∞ (fun y : R2 ↦ -(1 * rc * F.rbase.η ‖y‖ * ‖y‖ ^ 2 / 2)) :=
    (((contDiff_const.mul (lawW_reg_aux_eta_smooth F)).mul (contDiff_norm_sq ℝ)).div_const _).neg
  have heq : (fun y : R2 ↦ -(υ * rc * F.rbase.η ‖y‖ * ‖y‖ ^ 2 / 2)) =
      fun y ↦ υ * -(1 * rc * F.rbase.η ‖y‖ * ‖y‖ ^ 2 / 2) := by funext y; ring
  have hpd : ∀ i : Fin 2, pd i (fun y : R2 ↦ -(υ * rc * F.rbase.η ‖y‖ * ‖y‖ ^ 2 / 2)) x =
      υ * pd i (fun y : R2 ↦ -(1 * rc * F.rbase.η ‖y‖ * ‖y‖ ^ 2 / 2)) x := by
    intro i
    unfold pd
    rw [heq, fderiv_const_mul ((hφ.differentiable (by simp)).differentiableAt)]
    rfl
  unfold vSt perpGrad
  rw [hpd 0, hpd 1]
  simp only [smul_add, smul_neg, smul_smul, neg_smul]
  congr 1
  module

/-- The derivative of the steering velocity of the tower system is the rate times the unit-rate
steering gradient. -/
theorem Cof_deriv_along_aux_vStAt (Z : ℝ → E F) (υ : ℝ → ℝ) (s : ℝ) (y : R2)
    (hd : DifferentiableAt ℝ (vStAt F Z υ s) y) :
    fderiv ℝ (vStAt F Z υ s) y = υ s • vStGrad F (g.rad (xcOf F Z s)) (y - xcOf F Z s) := by
  have heq : vStAt F Z υ s = fun y ↦ υ s • vSt F 1 (g.rad (xcOf F Z s)) (y - xcOf F Z s) := by
    funext y; exact Cof_deriv_along_aux_vSt_smul F _ _ _
  have htr : fderiv ℝ (fun y ↦ vSt F 1 (g.rad (xcOf F Z s)) (y - xcOf F Z s)) y =
      vStGrad F (g.rad (xcOf F Z s)) (y - xcOf F Z s) := by
    unfold vStGrad
    simp only [sub_eq_add_neg]
    exact fderiv_comp_add_right (-xcOf F Z s)
  by_cases hυ : υ s = 0
  · have h0 : (fun y ↦ υ s • vSt F 1 (g.rad (xcOf F Z s)) (y - xcOf F Z s)) = fun _ ↦ (0 : R2) := by
      cas
    rw [heq, h0, fderiv_const_apply, hυ]
    exact (zero_smul ℝ (vStGrad F (g.rad (xcOf F Z s)) (y - xcOf F Z s))).symm
  · have hg : DifferentiableAt ℝ (fun y ↦ vSt F 1 (g.rad (xcOf F Z s)) (y - xcOf F Z s)) y := by
      have h2 : (fun y ↦ vSt F 1 (g.rad (xcOf F Z s)) (y - xcOf F Z s)) =
          (υ s)⁻¹ • vStAt F Z υ s := by
        funext y; rw [heq]; simp [smul_smul, inv_mul_cancel₀ hυ]
      rw [h2]; exact hd.const_smul _
    rw [heq]
    change fderiv ℝ (υ s • fun y ↦ vSt F 1 (g.rad (xcOf F Z s)) (y - xcOf F Z s)) y = _
    rw [fderiv_const_smul hg, htr]

/-- `Jop v = v^⊥`. -/
theorem Cof_deriv_along_aux_Jop_apply (v : R2) : Jop v = perp v := by
  ext i
  fin_cases i <;> simp [Jop, perp, e, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The adjoint of the quarter turn is minus the quarter turn. -/
theorem Cof_deriv_along_aux_Jop_adjoint : ContinuousLinearMap.adjoint Jop = -Jop := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [neg_apply, Cof_deriv_along_aux_Jop_apply, Cof_deriv_along_aux_Jop_apply, inner_neg_left,
    BoussinesqBlowup.Layer.inner_perp_left, neg_neg]

/-- The derivative of the phase jet of a layer along a solution. -/
private theorem Cof_deriv_along_aux_Xt (Kop : (R2 → ℝ) → R2 → R2) (Pr : Profiles) (κc : ℝ)
    (ops : RingRecipeOps g Pr κc)
    (φ : SteeringLaw F) (cw : ℕ → ℝ → ℝ) (υh : ℝ → ℝ) (f : ℝ → E F) (t₀ T₁ : ℝ)
    (hode : ∀ t ∈ Icc t₀ T₁, HasDerivWithinAt f (G F Kop Pr κc ops φ cw t₀ υh t f) (Icc t₀ T₁) t)
    (i : Fin (F.k + 1)) :
    ∀ t ∈ Icc t₀ T₁, HasDerivWithinAt (XtOf F f i)
      (Analysis.truncField (F.P (i.val + 1)).M (F.P (i.val + 1)).M
        (bg F Kop Pr κc ops f (rateOf F Kop Pr κc ops φ t₀ υh f) (i.val + 1)).U t (XtOf F f i t))
          (Icc t₀ T₁) t := by
  intro t ht
  set P : E F →L[ℝ] Analysis.Poly (F.P (i.val + 1)).M :=
    (ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.proj
      (φ := fun j : Fin (F.k + 1) ↦
        Analysis.Poly (F.P (j.val + 1)).M × (R2 →L[ℝ] R2) × (R2 →L[ℝ] R2)) i).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ ℝ _))))))
  exact P.hasFDerivAt.comp_hasDerivWithinAt t (hode t ht)

/-- Along a solution of the tower system with the level above `lam`, `Cof` has derivative `CdotAt`
with the node gradients and the steering rate. -/
theorem Cof_deriv_along (Kop : (R2 → ℝ) → R2 → R2) (Pr : Profiles) (κc : ℝ)
    (ops : RingRecipeOps g Pr κc)
    (φ : SteeringLaw F) (cw : ℕ → ℝ → ℝ) (υh : ℝ → ℝ) (f : ℝ → E F) (t₀ T₁ ψ₀ lam : ℝ)
    (hlam : 0 < lam) (hode : ∀ t ∈ Icc t₀ T₁,
      HasDerivWithinAt f (G F Kop Pr κc ops φ cw t₀ υh t f) (Icc t₀ T₁) t)
    (hfix : ∀ t ∈ Icc t₀ T₁, rateOf F Kop Pr κc ops φ t₀ υh f t =
      rateMap F Kop Pr κc ops φ f (rateOf F Kop Pr κc ops φ t₀ υh f) t)
    (hlev : ∀ t ∈ Icc t₀ T₁, lam ≤ level F (f t))
    (hslice : ∀ n, n ≤ F.k + 1 → ∀ t ∈ Icc t₀ T₁, ∀ q : Fin 2,
      ContDiffOn ℝ ∞ (fun x ↦ (bg F Kop Pr κc ops f (rateOf F Kop Pr κc ops φ t₀ υh f) n).U t x q)
        (Metric.ball 0 (g.r₀ / 2)))
    (hN : ∀ t ∈ Icc t₀ T₁, g.NodeOK (xcOf F f t) ∧ ∀ j : Fin (F.k + 2), g.NodeOK (nodeOf F f j t)) :
    ∀ t ∈ Icc t₀ T₁,
      HasDerivWithinAt (fun s ↦ Cof F ψ₀ (f s))
        (CdotAt F ψ₀ lam (f t) (nodeGrads F Kop Pr κc ops f (rateOf F Kop Pr κc ops φ t₀ υh f) t)
          (rateOf F Kop Pr κc ops φ t₀ υh f t)) (Icc t₀ T₁) t := by
  intro t ht
  set υ := rateOf F Kop Pr κc ops φ t₀ υh f with hυdef
  set Lp : R2 →L[ℝ] R2 := -((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0 : R2)) +
    (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 1 : R2) with hLpdef
  have hLp : ∀ v, Lp v = perp v := fun v ↦ by
    simp only [hLpdef, perp, add_apply, neg_apply,
      ContinuousLinearMap.smulRight_apply, neg_smul]
    rfl
  set N : ℕ → R2 := fun n ↦ nodeN F f n t with hN'
  set cst : ℕ → R2 := fun n ↦ nodeVelOf F f υ n (fieldsUpTo F Kop Pr κc ops f υ n) t
  have hNok : ∀ n, g.NodeOK (N n) := by
    intro n
    change g.NodeOK (nodeN F f n t)
    unfold nodeN
    split_ifs with h
    · exact (hN t ht).2 ⟨n, h⟩
    · exact (hN t ht).2 ⟨0, by omega⟩
  have hNin : ∀ a c : ℕ, N a - N c ∈ Metric.ball (0 : R2) (g.r₀ / 2) := by
    intro a c
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖N a‖ ≤ g.R₀ / 2 := hNok a
    have h2 : ‖N c‖ ≤ g.R₀ / 2 := hNok c
    have h3 := g.R₀_le; have h4 := g.r₀_pos
    linarith [norm_sub_le (N a) (N c)]
  have hU : ∀ n, n ≤ F.k + 1 → ∀ x ∈ Metric.ball (0 : R2) (g.r₀ / 2),
      DifferentiableAt ℝ (fun x ↦ (bg F Kop Pr κc ops f υ n).U t x) x := by
    intro n hn x hx
    have hcd : ContDiffOn ℝ ∞ (fun x ↦ (bg F Kop Pr κc ops f υ n).U t x)
        (Metric.ball (0 : R2) (g.r₀ / 2)) := by
      rw [contDiffOn_euclidean]
      intro q
      exact hslice n hn t ht q
    exact (hcd.differentiableOn (by simp) x hx).differentiableAt (Metric.isOpen_ball.mem_nhds hx)
  have hUeq : ∀ n x, (bg F Kop Pr κc ops f υ n).U t x = vStAt F f υ t (N n + x) +
      ∑ i : Fin n, (fieldOf F Kop Pr κc ops f υ i.val).v t (N n + x - N i.val) - cst n :=
    fun n x ↦ Cof_deriv_along_aux_U F Kop Pr κc ops f υ n t x
  have hvSt : ∀ a : ℕ, DifferentiableAt ℝ (vStAt F f υ t) (N a) := by
    intro a
    have heq : vStAt F f υ t = fun y ↦ (bg F Kop Pr κc ops f υ 0).U t (y - N 0) + cst 0 := by
      funext y; rw [hUeq]; simp
    rw [heq]
    have h0 := hU 0 (by omega) (N a - N 0) (hNin a 0)
    exact (h0.comp (N a) (differentiableAt_id.sub_const _)).add_const _
  have hv : ∀ a m : ℕ, m < F.k + 1 →
      DifferentiableAt ℝ ((fieldOf F Kop Pr κc ops f υ m).v t) (N a - N m) := by
    intro a m hm
    have heq : (fieldOf F Kop Pr κc ops f υ m).v t = fun y ↦
        (bg F Kop Pr κc ops f υ (m + 1)).U t (y - (N (m + 1) - N m)) -
          (bg F Kop Pr κc ops f υ m).U t y +
          (cst (m + 1) - cst m) := by
      funext y
      rw [hUeq, hUeq, Fin.sum_univ_castSucc]
      have hP : N (m + 1) + (y - (N (m + 1) - N m)) = N m + y := by abel
      simp only [Fin.val_castSucc, Fin.val_last, hP, add_sub_cancel_left]
      abel
    rw [heq]
    have hp : N a - N m - (N (m + 1) - N m) = N a - N (m + 1) := by abel
    have h1 : DifferentiableAt ℝ (fun y ↦
        (bg F Kop Pr κc ops f υ (m + 1)).U t (y - (N (m + 1) - N m))) (N a - N m) := by
      have := hU (m + 1) (by omega) (N a - N m - (N (m + 1) - N m))
          (by rw [hp]; exact hNin a (m + 1))
      exact this.comp (N a - N m) (differentiableAt_id.sub_const (N (m + 1) - N m))
    exact (h1.sub (hU m (by omega) _ (hNin a m))).add_const _
  have hD : ∀ i : Fin (F.k + 1), Dfull F Kop Pr κc ops f υ t i =
      nodeGrads F Kop Pr κc ops f υ t i +
        υ t • vStGrad F (g.rad (xcOf F f t)) (N (i.val + 1) - xcOf F f t) := by
    intro i
    have hsum : HasFDerivAt (fun x ↦ vStAt F f υ t (N (i.val + 1) + x) +
        ∑ m : Fin (i.val + 1), (fieldOf F Kop Pr κc ops f υ m.val).v t (N (i.val + 1) + x - N m.val)
          - cst (i.val + 1))
        (fderiv ℝ (vStAt F f υ t) (N (i.val + 1)) +
          ∑ m : Fin (i.val + 1), fderiv ℝ ((fieldOf F Kop Pr κc ops f υ m.val).v t)
            (N (i.val + 1) - N m.val)) 0 := by
      refine (HasFDerivAt.add ?_ (HasFDerivAt.fun_sum fun m _ ↦ ?_)).sub_const _
      · have h : HasFDerivAt (vStAt F f υ t) (fderiv ℝ (vStAt F f υ t) (N (i.val + 1) + 0))
            (N (i.val + 1) + 0) := by
          rw [add_zero]; exact (hvSt _).hasFDerivAt
        have h2 := h.comp (0 : R2) ((hasFDerivAt_id (0 : R2)).const_add (N (i.val + 1)))
        simp only [add_zero, ContinuousLinearMap.comp_id] at h2
        exact h2
      · have h : HasFDerivAt ((fieldOf F Kop Pr κc ops f υ m.val).v t)
            (fderiv ℝ ((fieldOf F Kop Pr κc ops f υ m.val).v t) (N (i.val + 1) + 0 - N m.val))
              (N (i.val + 1) + 0 - N m.val) := by
          rw [add_zero]; exact (hv _ m.val (by omega)).hasFDerivAt
        have h2 :=
          h.comp (0 : R2)
              (((hasFDerivAt_id (0 : R2)).const_add (N (i.val + 1))).sub_const (N m.val))
        simp only [add_zero, ContinuousLinearMap.comp_id] at h2
        exact h2
    have hfun : (bg F Kop Pr κc ops f υ (i.val + 1)).U t = fun x ↦
        vStAt F f υ t (N (i.val + 1) + x) +
        ∑ m : Fin (i.val + 1), (fieldOf F Kop Pr κc ops f υ m.val).v t (N (i.val + 1) + x - N m.val)
          - cst (i.val + 1) :=
      funext fun x ↦ hUeq _ x
    unfold Dfull
    rw [hfun, hsum.fderiv, Cof_deriv_along_aux_vStAt F f υ t (N (i.val + 1)) (hvSt _), add_comm]
    rfl
  set i1 : Fin (F.k + 1) := Fin.last F.k with hi1
  have hξeq : ∀ s, childXi F (f s) = xiOf F f i1 s := fun s ↦ rfl
  have hdU : ∀ i : Fin (F.k + 1),
      DifferentiableAt ℝ ((bg F Kop Pr κc ops f υ (i.val + 1)).U t) 0 := fun i ↦
    hU (i.val + 1) (by omega) 0 (Metric.mem_ball_self (by have := g.r₀_pos; positivity))
  have hξ : HasDerivWithinAt (fun s ↦ childXi F (f s))
      (-(ContinuousLinearMap.adjoint (Dfull F Kop Pr κc ops f υ t i1) (childXi F (f t))))
        (Icc t₀ T₁) t := by
    have h := xi_transport F Kop Pr κc ops f υ i1 t₀ T₁ t
      (Cof_deriv_along_aux_Xt F Kop Pr κc ops φ cw υh f t₀ T₁ hode i1 t ht) (hdU i1)
    simp only [hξeq]; exact h
  obtain ⟨D0, hη, hE0⟩ : ∃ D0 : R2 →L[ℝ] R2,
      HasDerivWithinAt (fun s ↦ parentXi F (f s))
        (-(ContinuousLinearMap.adjoint D0 (parentXi F (f t)))) (Icc t₀ T₁) t ∧
      Dhat0 F (nodeGrads F Kop Pr κc ops f υ t) + υ t • steerS0 F (f t) = D0 := by
    by_cases hk0 : F.k = 0
    · refine ⟨υ t • Jop, ?_, by simp only [Dhat0, steerS0, hk0, dite_true, zero_add]⟩
      have hpar : (fun s ↦ parentXi F (f s)) = fun s ↦ frameE2 ((f s).1) := by
        funext s; simp only [parentXi, hk0, dite_true]
      have hψrow : HasDerivWithinAt (fun s ↦ (f s).1) (υ t) (Icc t₀ T₁) t := by
        have h := (ContinuousLinearMap.fst ℝ ℝ _).hasFDerivAt.comp_hasDerivWithinAt t (hode t ht)
        have e : (ContinuousLinearMap.fst ℝ ℝ _) (G F Kop Pr κc ops φ cw t₀ υh t f) = υ t := by
          change rateMap F Kop Pr κc ops φ f (rateOf F Kop Pr κc ops φ t₀ υh f) t = υ t
          rw [hυdef]; exact (hfix t ht).symm
        rw [e] at h; exact h
      have hfr :=
        (Evolution.Tower.Cof_deriv_along_aux_frameE2 ((f t).1)).scomp_hasDerivWithinAt t hψrow
      rw [hpar]
      refine hfr.congr_deriv ?_
      have hadj : ContinuousLinearMap.adjoint (υ t • Jop) =
          υ t • ContinuousLinearMap.adjoint Jop := by
        norm_num
      have hJ : ContinuousLinearMap.adjoint Jop = -Jop := Cof_deriv_along_aux_Jop_adjoint
      have hp : parentXi F (f t) = frameE2 ((f t).1) := by simp only [parentXi, hk0, dite_true]
      rw [hadj, hJ, hp, smul_apply, neg_apply, smul_neg, neg_neg, Cof_deriv_along_aux_Jop_apply]
    · set i0 : Fin (F.k + 1) := ⟨F.k - 1, by omega⟩ with hi0
      have hηeq : ∀ s, parentXi F (f s) = xiOf F f i0 s := fun s ↦ by
        simp only [parentXi, hk0, dite_false]; rfl
      refine ⟨Dfull F Kop Pr κc ops f υ t i0, ?_, ?_⟩
      · have h := xi_transport F Kop Pr κc ops f υ i0 t₀ T₁ t
          (Cof_deriv_along_aux_Xt F Kop Pr κc ops φ cw υh f t₀ T₁ hode i0 t ht) (hdU i0)
        have e : (fun s ↦ parentXi F (f s)) = xiOf F f i0 := funext hηeq
        rw [e, hηeq]; exact h
      · have hN0 : N (i0.val + 1) = (f t).2.2.2.2.1 ⟨F.k, by omega⟩ := by
          have e : (⟨F.k - 1, by omega⟩ : Fin (F.k + 1)).val + 1 = F.k := by simp; omega
          simp only [hN', hi0, nodeN, nodeOf, e, dite_eq_left (show F.k < F.k + 2 by omega)]
        rw [hD i0, hN0]
        simp only [Dhat0, steerS0, hk0, dite_false, hi0]
        rfl
  set ξ := childXi F (f t) with hξdef
  set η := parentXi F (f t) with hηdef
  set D1 := Dfull F Kop Pr κc ops f υ t i1 with hD1
  have hNm : HasDerivWithinAt (fun s ↦ inner ℝ (childXi F (f s)) (parentXi F (f s)))
      (-inner ℝ ξ (D1 η) - inner ℝ (D0 ξ) η) (Icc t₀ T₁) t := by
    have h := hξ.inner ℝ hη
    refine h.congr_deriv ?_
    rw [inner_neg_right, inner_neg_left, ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.adjoint_inner_left]
    ring
  have hLv : HasDerivWithinAt (fun s ↦ level F (f s))
      (inner ℝ ξ (D1 (perp η)) - inner ℝ (D0 (perp ξ)) η) (Icc t₀ T₁) t := by
    have hpξ : HasDerivWithinAt (fun s ↦ perp (childXi F (f s)))
        (Lp (-(ContinuousLinearMap.adjoint D1 ξ))) (Icc t₀ T₁) t := by
      have h := Lp.hasFDerivAt.comp_hasDerivWithinAt t hξ
      have heq : (fun s ↦ perp (childXi F (f s))) = Lp ∘ fun s ↦ childXi F (f s) := by
        funext s; simp [hLp]
      rw [heq]; exact h
    have h := hpξ.inner ℝ hη
    unfold level
    refine h.congr_deriv ?_
    rw [map_neg, hLp]
    simp only [inner_neg_right, inner_neg_left, ContinuousLinearMap.adjoint_inner_right]
    rw [BoussinesqBlowup.Layer.inner_perp_left, ContinuousLinearMap.adjoint_inner_left]
    ring
  have hne : level F (f t) ≠ 0 := (hlam.trans_le (hlev t ht)).ne'
  have h := (hNm.const_mul ψ₀).div hLv hne
  have hfun : (fun s ↦ Cof F ψ₀ (f s)) = fun s ↦
      ψ₀ * inner ℝ (childXi F (f s)) (parentXi F (f s)) / level F (f s) := rfl
  rw [hfun]
  refine h.congr_deriv ?_
  have hN1 : N (i1.val + 1) = (f t).2.2.2.2.1 (Fin.last (F.k + 1)) := by
    simp only [hN', hi1, Fin.val_last, nodeN, nodeOf, dite_eq_left (Nat.lt_succ_self (F.k + 1))]
    rfl
  have hE1 : Dhat1 F (nodeGrads F Kop Pr κc ops f υ t) + υ t • steerS1 F (f t) = D1 := by
    rw [hD1, hD i1, hN1]; rfl
  simp only [CdotAt, hE1, hE0, CdotBG, max_eq_left (hlev t ht), ← hξdef, ← hηdef]
  unfold level
  rw [← hξdef, ← hηdef]
  ring

/-- `lawU` is bounded by its regularity constant. -/
theorem local_step_repack_aux_lawU_le (pd : PhaseData) (RJ : ℝ) (hsv : 1 ≤ svOf pd)
    (hϖ : 0 ≤ pd.varpi) (t : ℝ)
    (ht : t ≤ pd.manStart) (z : E F) (J D : Fin (F.k + 1) → (R2 →L[ℝ] R2)) : lawU F pd RJ t z J D =
      lawW F RJ t z J D := by
  have hs : slowOf pd t ≤ 0 := by unfold Evolution.Tower.slowOf; nlinarith
  have hlt : slowOf pd t < svOf pd := by linarith
  have h1 : ∀ C, dPsiS pd (slowOf pd t) C = 0 := by
    intro C
    unfold dPsiS
    rw [Filter.EventuallyEq.deriv_eq
        (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s' (hs' : s' < svOf pd) ↦
      show PsiProf pd s' C = pd.psi0 *
        flatStep s' by unfold Evolution.Tower.PsiProf; rw [ite_eq_left hs'.le])]
    rw [deriv_const_mul _ ((flatStep_contDiff.differentiable (by simp)).differentiableAt),
      Evolution.Tower.local_step_repack_aux_flatStep_deriv _ hs, mul_zero]
  have h2 : ∀ C, dPsiC pd (slowOf pd t) C = 0 := by
    intro C
    unfold dPsiC Evolution.Tower.PsiProf
    simp only [ite_eq_left hlt.le, deriv_const]
  unfold lawU lawW
  rw [h1, h2]
  simp only [mul_zero, zero_mul, add_zero, sub_zero]

/-- The run has not finished its over-tilt by `t₀`. -/
@[expose]
def NotLandedBefore {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T' : Tower.TowerData g κc Pr) (k : ℕ)
    (c : Tower.ControlMember Tower.flatScheme)
    (t₀ : ℝ) : Prop :=
  ∀ sv : ℝ, Crossed T' k sv → t₀ ≤ T'.pl.ofSlow k (sv + c.D)

end Evolution
end Ring
end EulerBlowup
