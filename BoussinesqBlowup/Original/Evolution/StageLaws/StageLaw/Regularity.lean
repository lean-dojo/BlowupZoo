/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Elementary
import BoussinesqBlowup.Original.Layer.Regularity.RecipeTimeSmooth
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Original.Evolution.StageLaws.StageLaw.Phases

/-!
# Smoothness and regularity of the stage law

Writes the tilt profile as a single formula on both sides of the crossing and proves that the
stage law is smooth in time, state and site gradients (`lawU_smooth`) and regular with constants
uniform over an admissible box of phase data (`lawU_reg`). Defines the phase switches `SwitchAt`
and the consistency `PhaseConsistent` of phase data with a partial run, and proves the first steps
of the local step: choosing phase data (`local_step_aux_phase`), solving the tower equation
(`local_step_aux_solve`, `local_step_aux_cut`) and the step before the manoeuvre
(`local_step_repack_window`).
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

/-- For a nonzero coefficient the tilt profile has the single formula
`ψ₀ (H(s) - 1) + ψ₀ P(s - sv, C)`, valid on both sides of the crossing. -/
theorem lawU_smooth_aux_Psi_eq (pd : PhaseData) (hψ : 0 < pd.psi0)
    (hψ' : pd.psi0 < Real.pi / 2)
    (hsv : 1 ≤ svOf pd)
    {s C : ℝ} (hC : C ≠ 0) :
    PsiProf pd s C = pd.psi0 * (flatStep s - 1) + pd.psi0 * ReducedSystem.flatOverTiltControl
      pd.psi0 pd.sigv
      pd.D (s - svOf pd) C := by
  unfold PsiProf
  split_ifs with h
  · rw [lawU_smooth_aux_PD_nonpos _ _ _ _ _ hψ hψ' hC (sub_nonpos.2 h)]; ring
  · rw [not_le] at h
    rw [flatStep_of_one_le s (hsv.trans h.le)]; ring

/-- The single formula for the tilt profile is smooth where the coefficient is nonzero. -/
theorem lawU_smooth_aux_Psi_smooth (pd : PhaseData) (hD : pd.D ≠ 0) :
    ContDiffOn ℝ ∞ (fun w : ℝ × ℝ ↦ pd.psi0 * (flatStep w.1 - 1) +
      pd.psi0 * ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv pd.D (w.1 - svOf pd) w.2)
      {w : ℝ × ℝ | w.2 ≠ 0} := by
  have h1 : ContDiff ℝ ∞ (fun w : ℝ × ℝ ↦ pd.psi0 * (flatStep w.1 - 1)) :=
    contDiff_const.mul ((flatStep_contDiff.comp contDiff_fst).sub contDiff_const)
  have hg : ContDiff ℝ ∞ (fun w : ℝ × ℝ ↦ ((pd.D, w.1 - svOf pd, w.2) : ℝ × ℝ × ℝ)) :=
    contDiff_const.prodMk ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
  have h2 := (flatOverTiltControl_contDiffOn pd.psi0 pd.sigv).comp hg.contDiffOn
    (fun w (hw : w ∈ {w : ℝ × ℝ | w.2 ≠ 0}) ↦ show ((pd.D, w.1 - svOf pd, w.2) : ℝ × ℝ × ℝ) ∈
      {w : ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ w.2.2 ≠ 0} from ⟨hD, hw⟩)
  exact h1.contDiffOn.add (contDiffOn_const.mul h2)

/-- The partial derivatives `dPsiS` and `dPsiC` are slices of the derivative of the single formula
for the tilt profile. -/
theorem lawU_smooth_aux_slices (pd : PhaseData) (hψ : 0 < pd.psi0) (hψ' : pd.psi0 < Real.pi / 2)
    (hsv : 1 ≤ svOf pd)
    (hD : pd.D ≠ 0) {s C : ℝ} (hC : 0 < C) :
    dPsiS pd s C = fderiv ℝ (fun w : ℝ × ℝ ↦ pd.psi0 * (flatStep w.1 - 1) +
      pd.psi0 * ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv pd.D (w.1 - svOf pd) w.2) (s,
        C) (1, 0) ∧
    dPsiC pd s C = fderiv ℝ (fun w : ℝ × ℝ ↦ pd.psi0 * (flatStep w.1 - 1) +
      pd.psi0 * ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv pd.D (w.1 - svOf pd) w.2) (s,
        C) (0, 1) := by
  have hΩ : IsOpen {w : ℝ × ℝ | w.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  have hw : ((s, C) : ℝ × ℝ) ∈ {w : ℝ × ℝ | w.2 ≠ 0} := hC.ne'
  have hfd :=
    (((lawU_smooth_aux_Psi_smooth pd hD).differentiableOn (by simp)) _ hw).differentiableAt
    (hΩ.mem_nhds hw) |>.hasFDerivAt
  constructor
  · have ha : HasDerivAt (fun s' : ℝ ↦ ((s', C) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s C)
    have h := (hfd.comp_hasDerivAt s ha).deriv
    unfold dPsiS
    rw [show (fun s' ↦ PsiProf pd s' C) = (fun w : ℝ × ℝ ↦ pd.psi0 * (flatStep w.1 - 1) +
        pd.psi0 * ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv pd.D (w.1 - svOf pd)
          w.2) ∘ fun s' : ℝ ↦
          ((s', C) : ℝ × ℝ) from
      funext fun s' ↦ lawU_smooth_aux_Psi_eq pd hψ hψ' hsv hC.ne']
    exact h
  · have ha : HasDerivAt (fun C' : ℝ ↦ ((s, C') : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) C :=
      (hasDerivAt_const C s).prodMk (hasDerivAt_id C)
    have h := (hfd.comp_hasDerivAt C ha).deriv
    unfold dPsiC
    have hev : (fun C' ↦ PsiProf pd s C') =ᶠ[𝓝 C] ((fun w : ℝ × ℝ ↦ pd.psi0 * (flatStep w.1 - 1) +
        pd.psi0 * ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv pd.D (w.1 - svOf pd)
          w.2) ∘ fun C' : ℝ ↦
          ((s, C') : ℝ × ℝ)) :=
      Filter.eventuallyEq_of_mem ((isOpen_ne_fun continuous_id continuous_const).mem_nhds hC.ne')
        fun C' hC' ↦ lawU_smooth_aux_Psi_eq pd hψ hψ' hsv hC'
    rw [hev.deriv_eq]
    exact h

/-- The frame vector `e₂(ψ)` is smooth in `ψ`. -/
theorem lawU_smooth_aux_frameE2 : ContDiff ℝ ∞ (fun ψ : ℝ ↦ frameE2 ψ) := by
  unfold frameE2
  exact (Real.contDiff_sin.neg.smul contDiff_const).add (Real.contDiff_cos.smul contDiff_const)

/-- The child wave vector is a smooth function of the state. -/
theorem lawU_smooth_aux_childXi : ContDiff ℝ ∞ (fun z : E F ↦ childXi F z) := by
  have h : ContDiff ℝ ∞ (fun z : E F ↦ (z.2.2 (Fin.last F.k)).1) :=
    contDiff_fst.comp ((contDiff_pi.mp contDiff_id (Fin.last F.k)).comp
      (contDiff_snd.comp contDiff_snd))
  unfold childXi
  exact (Evolution.regN_Ft_aux_linVec _).comp h

/-- The parent wave vector is a smooth function of the state. -/
theorem lawU_smooth_aux_parentXi : ContDiff ℝ ∞ (fun z : E F ↦ parentXi F z) := by
  by_cases hk : F.k = 0
  · simp only [parentXi, hk, dite_true]
    exact lawU_smooth_aux_frameE2.comp contDiff_fst
  · simp only [parentXi, hk, dite_false]
    have h : ContDiff ℝ ∞ (fun z : E F ↦ (z.2.2 (⟨F.k - 1, by omega⟩ : Fin (F.k + 1))).1) :=
      contDiff_fst.comp ((contDiff_pi.mp contDiff_id (⟨F.k - 1, by omega⟩ : Fin (F.k + 1))).comp
        (contDiff_snd.comp contDiff_snd))
    exact (Evolution.regN_Ft_aux_linVec _).comp h

/-- The level is a smooth function of the state. -/
theorem lawU_smooth_aux_level : ContDiff ℝ ∞ (fun z : E F ↦ level F z) := by
  unfold level
  exact ContDiff.inner ℝ (regN_Ft_aux_perp.comp (lawU_smooth_aux_childXi F))
      (lawU_smooth_aux_parentXi F)

/-- A partial sum of site gradients is a smooth function of the site gradients. -/
private theorem lawU_smooth_aux_sumJ (s : Finset (Fin (F.k + 1))) :
    ContDiff ℝ ∞ (fun J : Fin (F.k + 1) → (R2 →L[ℝ] R2) ↦ ∑ i ∈ s, J i) :=
  ContDiff.sum fun i _ ↦ contDiff_apply ℝ _ i

/-- The stage law is smooth in time, state and site gradients, before the crossing where the parent
wave vector is nonzero and everywhere the level and the coefficient are strictly inside their
clamps. -/
theorem lawU_smooth (pd : PhaseData) (hψ : 0 < pd.psi0) (hψ' : pd.psi0 < Real.pi / 2)
    (hsv : 1 ≤ svOf pd)
    (hD : pd.D ≠ 0) (hC : 0 < pd.Cfloor) :
    ContDiffOn ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) ↦ lawU F pd w.1 w.2.1 w.2.2)
      {w | (slowOf pd w.1 < svOf pd ∧ parentXi F w.2.1 ≠ 0) ∨
        (pd.levFloor < level F w.2.1 ∧ pd.Cfloor < Cof F pd.psi0 w.2.1 ∧
          Cof F pd.psi0 w.2.1 < pd.Chi)} := by
  set S : Set (ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2))) :=
    {w | pd.levFloor < level F w.2.1 ∧ pd.Cfloor < Cof F pd.psi0 w.2.1 ∧
      Cof F pd.psi0 w.2.1 < pd.Chi} with hS
  set A : Set (ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2))) :=
    {w | slowOf pd w.1 < svOf pd ∧ parentXi F w.2.1 ≠ 0}
  have hmem : ∀ w ∈ S, pd.levFloor < level F w.2.1 ∧ pd.Cfloor < Cof F pd.psi0 w.2.1 ∧
      Cof F pd.psi0 w.2.1 < pd.Chi :=
    fun w hw ↦ hw
  have hz : ContDiff ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) ↦ w.2.1) :=
    contDiff_fst.comp contDiff_snd
  have hJ : ContDiff ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) ↦ w.2.2) :=
    contDiff_snd.comp contDiff_snd
  have hξ := (lawU_smooth_aux_childXi F).comp hz
  have hη := (lawU_smooth_aux_parentXi F).comp hz
  have hlv := (lawU_smooth_aux_level F).comp hz
  have hξp := regN_Ft_aux_perp.comp hξ
  have hηp := regN_Ft_aux_perp.comp hη
  have hA : ContDiff ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) ↦ sumAll F w.2.2) := by
    simp only [sumAll]; exact (lawU_smooth_aux_sumJ F Finset.univ).comp hJ
  have hO :
      ContDiff ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) ↦ sumOlder F w.2.2) := by
    simp only [sumOlder]; exact (lawU_smooth_aux_sumJ F _).comp hJ
  have hNm := ContDiff.inner ℝ hξ hη
  -- On `S` the coefficient `Cof = ψ₀ ⟪ξ, η⟫ / level` exceeds `Cfloor > 0`, so the level is nonzero.
  have hlv0 : ∀ w ∈ S, level F w.2.1 ≠ 0 := fun w hw h0 ↦ by
    have h := hC.trans (hmem w hw).2.1
    simp [Cof, h0] at h
  have hCof :
      ContDiffOn ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) ↦
        Cof F pd.psi0 w.2.1) S := by
    simp only [Cof]
    exact (contDiffOn_const.mul hNm.contDiffOn).div hlv.contDiffOn hlv0
  have hcl : ∀ w ∈ S, clampC F pd w.2.1 = Cof F pd.psi0 w.2.1 := by
    intro w hw
    obtain ⟨h1, h2, h3⟩ := hmem w hw
    simp only [clampC, Cof, max_eq_left h1.le] at h2 h3 ⊢
    rw [max_eq_left h2.le, min_eq_left h3.le]
  have hCpos : ∀ w ∈ S, 0 < Cof F pd.psi0 w.2.1 := fun w hw ↦ hC.trans (hmem w hw).2.1
  have hCd : ContDiffOn ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) ↦
      Cdot F pd.psi0 pd.levFloor w.2.1 w.2.2) S := by
    have hsm : ContDiffOn ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) ↦
        pd.psi0 * (((-inner ℝ (childXi F w.2.1) ((sumAll F w.2.2) (parentXi F w.2.1)) -
          inner ℝ ((sumOlder F w.2.2) (childXi F w.2.1)) (parentXi F w.2.1)) * level F w.2.1 -
          inner ℝ (childXi F w.2.1) (parentXi F w.2.1) *
            (inner ℝ (childXi F w.2.1) ((sumAll F w.2.2) (perp (parentXi F w.2.1))) -
              inner ℝ ((sumOlder F w.2.2) (perp (childXi F w.2.1))) (parentXi F w.2.1))) /
          level F w.2.1 ^ 2)) S := by
      refine contDiffOn_const.mul (ContDiffOn.div ?_ (hlv.pow 2).contDiffOn fun w hw ↦
          pow_ne_zero 2 (hlv0 w hw))
      exact ((((ContDiff.inner ℝ hξ (hA.clm_apply hη)).neg.sub
          (ContDiff.inner ℝ (hO.clm_apply hξ) hη)).mul hlv).sub
        (hNm.mul ((ContDiff.inner ℝ hξ (hA.clm_apply hηp)).sub
          (ContDiff.inner ℝ (hO.clm_apply hξp) hη)))).contDiffOn
    refine hsm.congr fun w hw ↦ ?_
    simp only [Cdot, max_eq_left (hmem w hw).1.le]
  have hWgen : ContDiffOn ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) ↦
      lawW F w.1 w.2.1 w.2.2)
      {w | parentXi F w.2.1 ≠ 0} := by
    simp only [lawW, lawWdir]
    refine (ContDiff.inner ℝ hη (hO.clm_apply hηp)).contDiffOn.div
        ((contDiff_norm_sq ℝ).comp hη).contDiffOn fun w hw ↦ ?_
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have hηne : ∀ w ∈ S, parentXi F w.2.1 ≠ 0 := by
    intro w hw h0; apply hlv0 w hw; simp only [level, h0, inner_zero_right]
  have hW : ContDiffOn ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) ↦
      lawW F w.1 w.2.1 w.2.2) S :=
    hWgen.mono hηne
  have hΩ : IsOpen {p : ℝ × ℝ | p.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  have hΨ := lawU_smooth_aux_Psi_smooth pd hD
  have hg : ContDiffOn ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) ↦
      ((slowOf pd w.1, Cof F pd.psi0 w.2.1) : ℝ × ℝ)) S := by
    refine ContDiffOn.prodMk ?_ hCof
    simp only [slowOf]
    exact (contDiff_const.mul (contDiff_fst.sub contDiff_const)).contDiffOn
  have hmaps : MapsTo (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) ↦
      ((slowOf pd w.1, Cof F pd.psi0 w.2.1) : ℝ × ℝ)) S {p : ℝ × ℝ | p.2 ≠ 0} := fun w hw ↦
        (hCpos w hw).ne'
  have hdS : ContDiffOn ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) ↦
      dPsiS pd (slowOf pd w.1) (clampC F pd w.2.1)) S := by
    have h :=
      ((hΨ.fderiv_of_isOpen hΩ (by simp)).clm_apply (contDiffOn_const (c := ((1, 0) : ℝ × ℝ)))).comp
          hg hmaps
    refine h.congr fun w hw ↦ ?_
    rw [hcl w hw]
    exact (lawU_smooth_aux_slices pd hψ hψ' hsv hD (hCpos w hw)).1
  have hdC : ContDiffOn ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) ↦
      dPsiC pd (slowOf pd w.1) (clampC F pd w.2.1)) S := by
    have h :=
      ((hΨ.fderiv_of_isOpen hΩ (by simp)).clm_apply (contDiffOn_const (c := ((0, 1) : ℝ × ℝ)))).comp
          hg hmaps
    refine h.congr fun w hw ↦ ?_
    rw [hcl w hw]
    exact (lawU_smooth_aux_slices pd hψ hψ' hsv hD (hCpos w hw)).2
  have hSpart : ContDiffOn ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) ↦
      lawU F pd w.1 w.2.1 w.2.2) S := by
    change ContDiffOn ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) ↦
        lawW F w.1 w.2.1 w.2.2 + pd.varpi *
      (dPsiS pd (slowOf pd w.1) (clampC F pd w.2.1) +
        dPsiC pd (slowOf pd w.1) (clampC F pd w.2.1) * Cdot F pd.psi0 pd.levFloor w.2.1
          w.2.2 / pd.varpi)) S
    exact hW.add (contDiffOn_const.mul (hdS.add ((hdC.mul hCd).div_const _)))
  have hpre : ∀ w ∈ A, lawU F pd w.1 w.2.1 w.2.2 =
      lawW F w.1 w.2.1 w.2.2 + pd.varpi * (pd.psi0 * deriv flatStep (slowOf pd w.1)) := by
    intro w hw
    have hs : slowOf pd w.1 < svOf pd := hw.1
    have hS' : dPsiS pd (slowOf pd w.1) (clampC F pd w.2.1) =
        pd.psi0 * deriv flatStep (slowOf pd w.1) := by
      unfold dPsiS
      have hev : (fun s' ↦ PsiProf pd s' (clampC F pd w.2.1)) =ᶠ[𝓝 (slowOf pd w.1)] fun s' ↦
          pd.psi0 * flatStep s' :=
        Filter.eventuallyEq_of_mem (Iio_mem_nhds hs) fun s' hs' ↦ by
          simp only [PsiProf, ite_eq_left (le_of_lt (show s' < svOf pd from hs'))]
      rw [hev.deriv_eq, deriv_const_mul _ (flatStep_contDiff.differentiable (by simp) _)]
    have hC' : dPsiC pd (slowOf pd w.1) (clampC F pd w.2.1) = 0 := by
      unfold dPsiC
      rw [show (fun C' ↦ PsiProf pd (slowOf pd w.1) C') = fun _ ↦
          pd.psi0 * flatStep (slowOf pd w.1) from
        funext fun C' ↦ by simp only [PsiProf, ite_eq_left hs.le]]
      exact deriv_const _ _
    unfold lawU
    rw [hS', hC', zero_mul, zero_div, add_zero]
  have hApart : ContDiffOn ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) ↦
      lawU F pd w.1 w.2.1 w.2.2) A := by
    have hH' : ContDiff ℝ ∞ (deriv flatStep) := flatStep_contDiff.iterate_deriv 1
    have hsl :
        ContDiff ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) ↦ slowOf pd w.1) := by
      simp only [slowOf]; exact contDiff_const.mul (contDiff_fst.sub contDiff_const)
    have h : ContDiffOn ℝ ∞ (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) ↦
        lawW F w.1 w.2.1 w.2.2 + pd.varpi * (pd.psi0 * deriv flatStep (slowOf pd w.1))) A :=
      (hWgen.mono fun _ ↦ And.right).add
        (contDiffOn_const.mul (contDiffOn_const.mul (hH'.comp hsl).contDiffOn))
    exact h.congr hpre
  have hAopen : IsOpen A := by
    have h1 : IsOpen {w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) | slowOf pd w.1 < svOf pd} :=
      isOpen_lt
        (by simp only [slowOf]; exact continuous_const.mul (continuous_fst.sub continuous_const))
        continuous_const
    exact h1.inter (isOpen_ne_fun hη.continuous continuous_const)
  have hSopen : IsOpen S := by
    have h1 : IsOpen {w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) |
        pd.levFloor < level F w.2.1 ∧ level F w.2.1 ≠ 0} :=
      (isOpen_lt continuous_const hlv.continuous).inter
        (isOpen_ne_fun hlv.continuous continuous_const)
    have hCofc :
        ContinuousOn (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) ↦ Cof F pd.psi0 w.2.1)
        {w | pd.levFloor < level F w.2.1 ∧ level F w.2.1 ≠ 0} := by
      simp only [Cof]
      exact (continuousOn_const.mul hNm.continuous.continuousOn).div hlv.continuous.continuousOn
        fun w hw ↦ hw.2
    have h2 := hCofc.isOpen_inter_preimage h1 isOpen_Ioo (t := Ioo pd.Cfloor pd.Chi)
    convert h2 using 1
    ext w
    refine ⟨fun hw ↦ ⟨⟨hw.1, hlv0 w hw⟩, hw.2.1, hw.2.2⟩, fun hw ↦ ⟨hw.1.1, hw.2.1, hw.2.2⟩⟩
  refine contDiffOn_of_locally_contDiffOn fun w hw ↦ ?_
  rcases hw with hwA | hwS
  · exact ⟨A, hAopen, hwA, hApart.mono inter_subset_right⟩
  · exact ⟨S, hSopen, hwS, hSpart.mono inter_subset_right⟩

/-- For a positive coefficient the partial derivatives of the tilt profile are `ψ₀ H'(s) + ψ₀ dPu`
in slow time and `ψ₀ dPC` in the coefficient. -/
theorem lawU_reg_aux_partials (pd : PhaseData) (hψ : 0 < pd.psi0) (hψ' : pd.psi0 < Real.pi / 2)
    (hsv : 1 ≤ svOf pd)
    (hD : pd.D ≠ 0) {s C : ℝ} (hC : 0 < C) :
    dPsiS pd s C = pd.psi0 * deriv flatStep s + pd.psi0 * dPu pd (s - svOf pd) C ∧
    dPsiC pd s C = pd.psi0 * dPC pd (s - svOf pd) C := by
  have hΩ : IsOpen {w : ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ w.2.2 ≠ 0} :=
    (isOpen_ne_fun continuous_fst continuous_const).inter
      (isOpen_ne_fun (continuous_snd.comp continuous_snd) continuous_const)
  have hG := (flatOverTiltControl_contDiffOn pd.psi0 pd.sigv).differentiableOn (by simp)
  have hdiff : ∀ u C', C' ≠ 0 → DifferentiableAt ℝ (fun w : ℝ × ℝ × ℝ ↦
      ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv w.1 w.2.1 w.2.2) (pd.D, u,
        C') := fun u C' hC' ↦
    (hG _ ⟨hD, hC'⟩).differentiableAt (hΩ.mem_nhds ⟨hD, hC'⟩)
  have hPu : ∀ u, DifferentiableAt ℝ (fun u' ↦
      ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv pd.D u' C) u := by
    intro u
    have ha : HasDerivAt (fun u' : ℝ ↦ ((pd.D, u', C) : ℝ × ℝ × ℝ)) ((0, 1, 0) : ℝ × ℝ × ℝ) u :=
      (hasDerivAt_const u pd.D).prodMk ((hasDerivAt_id u).prodMk (hasDerivAt_const u C))
    exact ((hdiff u C hC.ne').hasFDerivAt.comp_hasDerivAt u ha).differentiableAt
  have hPC : DifferentiableAt ℝ (fun C' ↦
      ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv pd.D (s - svOf pd) C') C := by
    have ha : HasDerivAt (fun C' : ℝ ↦ ((pd.D, s - svOf pd, C') : ℝ × ℝ × ℝ))
        ((0, 0, 1) : ℝ × ℝ × ℝ) C :=
      (hasDerivAt_const C pd.D).prodMk ((hasDerivAt_const C _).prodMk (hasDerivAt_id C))
    exact ((hdiff _ C hC.ne').hasFDerivAt.comp_hasDerivAt C ha).differentiableAt
  constructor
  · unfold dPsiS dPu
    rw [show (fun s' ↦ PsiProf pd s' C) = fun s' ↦ pd.psi0 * (flatStep s' - 1) +
        pd.psi0 * ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv pd.D (s' - svOf pd) C from
      funext fun s' ↦ lawU_smooth_aux_Psi_eq pd hψ hψ' hsv hC.ne']
    have hH : HasDerivAt (fun s' ↦ pd.psi0 * (flatStep s' - 1)) (pd.psi0 * deriv flatStep s) s :=
      (((flatStep_contDiff.differentiable (by simp) s).hasDerivAt.sub_const 1).const_mul _)
    have hP : HasDerivAt (fun s' ↦
        pd.psi0 * ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv pd.D (s' - svOf pd) C)
        (pd.psi0 * deriv (fun u' ↦
          ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv pd.D u' C) (s - svOf pd)) s :=
      ((hPu (s - svOf pd)).hasDerivAt.comp_sub_const s (svOf pd)).const_mul _
    exact (hH.add hP).deriv
  · unfold dPsiC dPC
    have hev : (fun C' ↦ PsiProf pd s C') =ᶠ[𝓝 C] fun C' ↦ pd.psi0 * (flatStep s - 1) +
        pd.psi0 * ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv pd.D (s - svOf pd) C' :=
      Filter.eventuallyEq_of_mem ((isOpen_ne_fun continuous_id continuous_const).mem_nhds hC.ne')
        fun C' hC' ↦ lawU_smooth_aux_Psi_eq pd hψ hψ' hsv hC'
    rw [hev.deriv_eq, deriv_const_add, deriv_const_mul _ hPC]

/-- For phase data with `0 < ψ₀ < π/2`, crossing at slow time at least `1`, nonzero hump length and
clamps `0 < Cfloor ≤ Chi`, the stage law is `lawO + lawV - lawW`. -/
private theorem lawU_reg_aux_eq (pd : PhaseData) (hψ : 0 < pd.psi0) (hψ' : pd.psi0 < Real.pi / 2)
    (hsv : 1 ≤ svOf pd)
    (hD : pd.D ≠ 0) (hCf : 0 < pd.Cfloor) (hCC : pd.Cfloor ≤ pd.Chi) (t : ℝ) (z : E F)
    (J : Fin (F.k + 1) → (R2 →L[ℝ] R2)) :
    lawU F pd t z J = lawO F pd t z J + lawV F pd t z J - lawW F t z J := by
  have hcl : 0 < clampC F pd z := hCf.trans_le (le_min (le_max_right _ _) hCC)
  obtain ⟨hS, hC⟩ := lawU_reg_aux_partials pd hψ hψ' hsv hD (s := slowOf pd t) hcl
  have hu : slowOf pd t - svOf pd = pd.varpi * (t - pd.tCross) := by unfold slowOf svOf; ring
  rw [hu] at hS hC
  unfold lawU lawO lawV
  rw [hS, hC]
  unfold slowOf
  ring

/-- The stage law is regular, with constants that are uniform over all phase data in an admissible
box with crossing at slow time at least `1`. -/
theorem lawU_reg (B : PhaseBox) (hB : B.Valid) (R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ) (hR : 0 ≤ R)
    (hc : 0 < c) {RJ : ℝ}
    (hRJ : 0 ≤ RJ) :
    ∃ Lφ Mφ : ℝ, 0 ≤ Lφ ∧ 0 ≤ Mφ ∧ ∀ pd : PhaseData, pd.InBox B → 1 ≤ svOf pd →
      LawReg F (lawU F pd) B.Tera R γ c r₀ RJ Lφ Mφ := by
  obtain ⟨Lw, Mw, hLw, hMw, hW⟩ := lawW_reg F B.Tera R γ c r₀ hR hc hRJ
  obtain ⟨Lo, Mo, hLo, hMo, hO⟩ := lawO_reg F B hB R γ c r₀ hR hc hRJ
  obtain ⟨Lv, Mv, hLv, hMv, hV⟩ := lawV_reg F B hB R γ c r₀ hR hc hRJ
  refine ⟨Lo + Lv + Lw, Mo + Mv + Mw, by positivity, by positivity, fun pd hpd hsv ↦ ?_⟩
  have hψ : 0 < pd.psi0 := hB.psi.trans_le hpd.psi.1
  have hψ' : pd.psi0 < Real.pi / 2 := by linarith [hpd.psi.2, hB.psiHi, Real.pi_gt_three]
  have hD : pd.D ≠ 0 := (hB.D.trans_le hpd.D.1).ne'
  have hCf : 0 < pd.Cfloor := by rw [hpd.Cfloor]; exact hB.C
  have hCC : pd.Cfloor ≤ pd.Chi := by rw [hpd.Cfloor, hpd.Chi]; exact hB.CC
  have heq := lawU_reg_aux_eq F pd hψ hψ' hsv hD hCf hCC
  have hO' := hO pd hpd; have hV' := hV pd hpd
  refine ⟨?_, fun t ht z hz J hJ ↦ ?_, fun t ht z hz z' hz' J hJ J' hJ' ↦ ?_⟩
  · have h := (hO'.cont.add hV'.cont).sub hW.cont
    exact h.congr fun w _ ↦ heq w.1 w.2.1 w.2.2
  · rw [heq]
    have h1 := hO'.bound t ht z hz J hJ; have h2 := hV'.bound t ht z hz J hJ; have h3 :=
      hW.bound t ht z hz J hJ
    calc _ ≤ |lawO F pd t z J + lawV F pd t z J| + |lawW F t z J| := abs_sub _ _
      _ ≤ (|lawO F pd t z J| + |lawV F pd t z J|) + |lawW F t z J| := by
        gcongr; exact abs_add_le _ _
      _ ≤ _ := by linarith
  · rw [heq, heq]
    have h1 := hO'.lip t ht z hz z' hz' J hJ J' hJ'; have h2 := hV'.lip t ht z hz z' hz' J hJ J' hJ'
    have h3 := hW.lip t ht z hz z' hz' J hJ J' hJ'
    rw [show ∀ a b d a' b' d' : ℝ, (a + b - d) - (a' + b' - d') =
        ((a - a') + (b - b')) - (d - d') from
      fun _ _ _ _ _ _ ↦ by ring]
    calc _ ≤ |(lawO F pd t z J - lawO F pd t z' J') + (lawV F pd t z J - lawV F pd t z' J')| +
          |lawW F t z J - lawW F t z' J'| := abs_sub _ _
      _ ≤ (|lawO F pd t z J - lawO F pd t z' J'| + |lawV F pd t z J - lawV F pd t z' J'|) +
          |lawW F t z J - lawW F t z' J'| := by gcongr; exact abs_add_le _ _
      _ ≤ _ := by nlinarith [h1, h2, h3, norm_nonneg (z - z'), norm_nonneg (J - J')]

/-- Both partials of the flat overtilt control vanish at `u = 0` for a positive child coefficient.
-/
theorem dPu_dPC_zero_of_pos (pd : PhaseData) (hψ : 0 < pd.psi0) (hψ' : pd.psi0 < Real.pi / 2)
    (hD : pd.D ≠ 0) {C : ℝ} (hC : 0 < C) : dPu pd 0 C = 0 ∧ dPC pd 0 C = 0 := by
  constructor
  · unfold dPu
    have hΩ : IsOpen {w : ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ w.2.2 ≠ 0} :=
      (isOpen_ne_fun continuous_fst continuous_const).inter
        (isOpen_ne_fun (continuous_snd.comp continuous_snd) continuous_const)
    have hdiff : DifferentiableAt ℝ (fun u' ↦
        ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv pd.D u' C) 0 := by
      have hG := ((flatOverTiltControl_contDiffOn pd.psi0 pd.sigv).differentiableOn (by simp))
        ((pd.D, (0 : ℝ), C) : ℝ × ℝ × ℝ) ⟨hD, hC.ne'⟩
      have ha : HasDerivAt (fun u' : ℝ ↦ ((pd.D, u', C) : ℝ × ℝ × ℝ)) ((0, 1, 0) : ℝ × ℝ × ℝ) 0 :=
        (hasDerivAt_const 0 pd.D).prodMk ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 _))
      exact ((hG.differentiableAt (hΩ.mem_nhds ⟨hD, hC.ne'⟩)).hasFDerivAt.comp_hasDerivAt 0
          ha).differentiableAt
    have hleft : HasDerivWithinAt (fun u' ↦
        ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv pd.D u' C) 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (1 : ℝ)).congr
        (fun u' hu' ↦ lawU_smooth_aux_PD_nonpos _ _ _ _ _ hψ hψ' hC.ne' hu')
        (lawU_smooth_aux_PD_nonpos _ _ _ _ _ hψ hψ' hC.ne' le_rfl)
    exact (uniqueDiffWithinAt_Iic 0).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt hleft
  · unfold dPC
    have hev :
        (fun C' ↦ ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv pd.D 0 C') =ᶠ[𝓝 C] fun _ ↦
        (1 : ℝ) :=
      Filter.eventuallyEq_of_mem ((isOpen_ne_fun continuous_id continuous_const).mem_nhds hC.ne')
        fun C' hC' ↦ lawU_smooth_aux_PD_nonpos _ _ _ _ _ hψ hψ' hC' le_rfl
    rw [hev.deriv_eq, deriv_const]

/-- Up to the crossing the stage law is the window law plus `ϖ ψ₀ H'(slow t)`. -/
theorem lawU_pre_value (pd : PhaseData) (hψ : 0 < pd.psi0) (hψ' : pd.psi0 < Real.pi / 2)
    (hsv : 1 ≤ svOf pd)
    (hD : pd.D ≠ 0) (hCf : 0 < pd.Cfloor) (hCC : pd.Cfloor ≤ pd.Chi) (t : ℝ)
    (ht : slowOf pd t ≤ svOf pd) (z : E F)
    (J : Fin (F.k + 1) → (R2 →L[ℝ] R2)) :
    lawU F pd t z J = lawW F t z J + pd.varpi * (pd.psi0 * deriv flatStep (slowOf pd t)) := by
  rcases lt_or_eq_of_le ht with hlt | heq
  · obtain ⟨hS, hC⟩ := lawU_eq_on_phases_aux_pre pd hlt (clampC F pd z)
    unfold lawU
    rw [hS, hC]
    ring
  · have hcl : 0 < clampC F pd z := hCf.trans_le (le_min (le_max_right _ _) hCC)
    obtain ⟨hS, hC⟩ := lawU_reg_aux_partials pd hψ hψ' hsv hD (s := slowOf pd t) hcl
    rw [heq, sub_self] at hS hC
    obtain ⟨hPu, hPC⟩ := dPu_dPC_zero_of_pos pd hψ hψ' hD hcl
    unfold lawU
    rw [heq, hS, hC, hPu, hPC]
    ring

/-- The times where the stage law changes phase: the manoeuvre start, the crossing, and the end of
the hump. -/
@[expose] def SwitchAt {κ : ℝ} {Pr : Profiles} (T'' : Tower.TowerData κ Pr) (k : ℕ)
    (c : Tower.ControlMember Tower.flatScheme) (u : ℝ) :
    Prop :=
  u = T''.manStart (k + 1) ∨ (∃ sv : ℝ, Crossed T'' k sv ∧ u = T''.ofSlow k sv) ∨
    (∃ sv : ℝ, Crossed T'' k sv ∧ u = T''.ofSlow k (sv + c.D))

/-- A crossing slow time of a flat excursion is at least one, given its excursion witnesses. -/
theorem sv_ge_one_of_excursion {κ : ℝ} {Pr : Profiles} (T' : Tower.TowerData κ Pr) (k : ℕ)
    (c : Tower.ControlMember Tower.flatScheme) (t₀ t₁ sv : ℝ) (hψ : 0 < T'.psi0 (k + 1))
    (hψ' : T'.psi0 (k + 1) < Real.pi / 2) (hϖ : 0 < T'.varpiS k) (hcr : Crossed T' k sv)
    (hsv' : T'.ofSlow k sv < t₁) (hlt : t₀ < T'.manStart (k + 1)) (htk : 0 ≤ t₀)
    (hψc : ContinuousOn T'.ψ (Icc 0 t₁)) (hCc : ContinuousOn (T'.childC k) (Icc t₀ t₁))
    (hexcl : T'.manStart (k + 1) ≤ t₁ → ∃ ψref pe C : ℝ → ℝ, ∃ SD : ℝ,
      ContinuousOn ψref (Icc (T'.manStart (k + 1)) t₁) ∧
      Tower.flatScheme.IsExcursion (T'.psi0 (k + 1)) c.D pe C SD ∧
      ∀ t' ∈ Icc (T'.manStart (k + 1)) t₁, C (T'.slow k t') = T'.childC k t' ∧
        T'.ψ t' = ψref t' + pe (T'.slow k t')) :
    1 ≤ sv := by
  by_contra hlt1
  push Not at hlt1
  have hD : 0 < c.D := c.pos
  set ψ₀ := T'.psi0 (k + 1)
  set ms := T'.manStart (k + 1) with hms_def
  set tx := T'.ofSlow k sv with htx
  obtain ⟨hsv0, hsvb, hsv1⟩ := hcr
  have hslow_eq : ∀ u, T'.slow k u = T'.varpiS k * (u - ms) := by
    intro u; unfold Tower.TowerData.slow Tower.TowerData.varpiS; ring
  have hso : ∀ s, T'.slow k (T'.ofSlow k s) = s := by
    intro s; rw [hslow_eq]; unfold Tower.TowerData.ofSlow
    rw [show T'.manStart (k + 1) + s / T'.varpiS k - ms = s / T'.varpiS k by rw [hms_def]; ring,
      mul_div_cancel₀ _ hϖ.ne']
  have hofSlow_ge : ∀ s, 0 ≤ s → ms ≤ T'.ofSlow k s := by
    intro s hs; unfold Tower.TowerData.ofSlow; have := div_nonneg hs hϖ.le; rw [hms_def]; linarith
  have hofSlow_mono : ∀ s s', s ≤ s' → T'.ofSlow k s ≤ T'.ofSlow k s' := by
    intro s s' h; unfold Tower.TowerData.ofSlow; have :=
      div_le_div_of_nonneg_right h hϖ.le; linarith
  have hofSlow_smono : ∀ s s', s < s' → T'.ofSlow k s < T'.ofSlow k s' := by
    intro s s' h; unfold Tower.TowerData.ofSlow; have := div_lt_div_of_pos_right h hϖ; linarith
  have hmstx : ms < tx := by grind
  have hms : ms ≤ t₁ := by linarith
  obtain ⟨ψref, pe, C, SD, hrefc, hexc, hC⟩ := hexcl hms
  have hexc' : ∃ sv' σv : ℝ, 0 < sv' ∧ (∀ s ∈ Ico 0 sv', overTilt ψ₀ (flatControl s) (C s) < 1) ∧
      overTilt ψ₀ (flatControl sv') (C sv') = 1 ∧
      HasDerivWithinAt (fun s ↦ overTilt ψ₀ (flatControl s) (C s)) σv (Iic sv') sv' ∧
      (∀ s, 0 ≤ s → pe s = ψ₀ * flatRealizedControl ψ₀ σv c.D sv' C s) ∧ SD = sv' + c.D := hexc
  obtain ⟨sv', σv, hsv'0, hb', h1', -, hpe, -⟩ := hexc'
  have hCC : ∀ s, 0 ≤ s → T'.ofSlow k s ≤ t₁ → C s = T'.childC k (T'.ofSlow k s) := by grind
  have hsv_eq : sv' = sv := by
    rcases lt_trichotomy sv' sv with h | h | h
    · have a := hsvb sv' ⟨hsv'0.le, h⟩
      rw [← hCC sv' hsv'0.le ((hofSlow_mono _ _ h.le).trans hsv'.le)] at a
      linarith [h1']
    · exact h
    · have a := hb' sv ⟨hsv0.le, h⟩
      rw [hCC sv hsv0.le hsv'.le] at a
      linarith [hsv1]
  subst hsv_eq
  set Cx := T'.childC k tx
  have hCx0 : Cx ≠ 0 := by
    intro h0'
    have := hsv1
    rw [h0'] at this
    simp [overTilt] at this
  let g : ℝ → ℝ := fun t ↦ T'.ψ t - ψref t
  have hgc : ContinuousWithinAt g (Icc ms t₁) tx :=
    ((hψc.mono (Icc_subset_Icc_left (by linarith))).sub hrefc) tx ⟨hmstx.le, hsv'.le⟩
  let hfun : ℝ → ℝ := fun t ↦ ψ₀ * flatOverTiltControl ψ₀ σv c.D (T'.slow k t - sv') (T'.childC k t)
  set T2 := min t₁ (T'.ofSlow k (sv' + c.D))
  have htxT2 : tx < T2 := lt_min hsv' (hofSlow_smono _ _ (by linarith))
  have heq : ∀ t ∈ Ioo tx T2, g t = hfun t := by
    intro t ht
    have ht1 : t ≤ t₁ := ht.2.le.trans (min_le_left _ _)
    have hmst : ms ≤ t := hmstx.le.trans ht.1.le
    have hslow_smono : ∀ a b, a < b → T'.slow k a < T'.slow k b := by
      intro a b hab; rw [hslow_eq, hslow_eq]; exact mul_lt_mul_of_pos_left (by linarith) hϖ
    have hslow_mono : ∀ a b, a ≤ b → T'.slow k a ≤ T'.slow k b := by
      intro a b hab; rw [hslow_eq, hslow_eq]; exact mul_le_mul_of_nonneg_left (by linarith) hϖ.le
    have hs1 : sv' < T'.slow k t := by grind
    have hs2 : T'.slow k t ≤ sv' + c.D := by grind
    have hs0 : 0 ≤ T'.slow k t := by linarith
    have e1 := (hC t ⟨hmst, ht1⟩).2
    have e2 := hpe (T'.slow k t) hs0
    have e3 : C (T'.slow k t) = T'.childC k t := (hC t ⟨hmst, ht1⟩).1
    change T'.ψ t - ψref t = ψ₀ * flatOverTiltControl ψ₀ σv c.D (T'.slow k t - sv') (T'.childC k t)
    rw [e1, e2]
    unfold flatRealizedControl
    rw [ite_eq_right (not_le.mpr hs1), ite_eq_left hs2, e3]; ring
  have hgval : g tx = ψ₀ * flatStep sv' := by
    have e1 := (hC tx ⟨hmstx.le, hsv'.le⟩).2
    have e2 := hpe sv' hsv'0.le
    change T'.ψ tx - ψref tx = ψ₀ * flatStep sv'
    rw [e1, htx, hso, e2]
    unfold flatRealizedControl flatControl
    rw [ite_eq_left le_rfl]; ring
  have hsub : Ioo tx T2 ⊆ Icc ms t₁ :=
    fun t ht ↦ ⟨hmstx.le.trans ht.1.le, ht.2.le.trans (min_le_left _ _)⟩
  have hg_lim : Tendsto g (𝓝[Ioo tx T2] tx) (𝓝 (ψ₀ * flatStep sv')) := by
    rw [← hgval]; exact (hgc.mono hsub).tendsto
  have hCcont : ContinuousWithinAt (T'.childC k) (Icc t₀ t₁) tx := hCc tx ⟨by linarith, hsv'.le⟩
  have hslowc : Continuous (T'.slow k) := by
    have : T'.slow k = fun u ↦ T'.varpiS k * (u - ms) := funext hslow_eq
    rw [this]; fun_prop
  have hbeta : Continuous (fun p : ℝ × ℝ ↦ flatBeta ψ₀ σv c.D p.1 p.2) := by
    unfold flatBeta flatHump bProfile
    have hH := flatStep_contDiff.continuous
    fun_prop
  have harc : ContinuousAt (fun p : ℝ × ℝ ↦
      ψ₀ * flatOverTiltControl ψ₀ σv c.D p.1 p.2) (0, Cx) := by
    unfold flatOverTiltControl
    have h2 : ContinuousAt (fun p : ℝ × ℝ ↦ p.2) (0, Cx) := continuousAt_snd
    have h1 : ContinuousAt (fun p : ℝ × ℝ ↦ ψ₀ * flatBeta ψ₀ σv c.D p.1 p.2) (0, Cx) :=
      (continuous_const.mul hbeta).continuousAt
    have h3 : ContinuousAt (fun p : ℝ × ℝ ↦ ψ₀ * flatBeta ψ₀ σv c.D p.1 p.2 / p.2) (0, Cx) :=
      h1.div h2 hCx0
    have h4 : ContinuousAt (fun p : ℝ × ℝ ↦
        Real.arctan (ψ₀ * flatBeta ψ₀ σv c.D p.1 p.2 / p.2)) (0, Cx) :=
      Real.continuous_arctan.continuousAt.comp h3
    exact continuousAt_const.mul (h4.div_const _)
  have hinner : Tendsto (fun t ↦ (T'.slow k t - sv', T'.childC k t)) (𝓝[Ioo tx T2] tx)
      (𝓝 (0, Cx)) := by
    refine Tendsto.prodMk_nhds ?_ ?_
    · have : T'.slow k tx - sv' = 0 := by rw [htx, hso]; ring
      rw [← this]
      exact ((hslowc.sub continuous_const).tendsto tx).mono_left nhdsWithin_le_nhds
    · exact (hCcont.mono (fun t ht ↦ ⟨by linarith [hsub ht |>.1], (hsub ht).2⟩)).tendsto
  have hPD := lawU_smooth_aux_PD_nonpos ψ₀ σv c.D 0 Cx hψ hψ' hCx0 le_rfl
  have hh_lim : Tendsto hfun (𝓝[Ioo tx T2] tx) (𝓝 (ψ₀ * 1)) := by
    have := harc.tendsto.comp hinner
    rw [hPD] at this
    exact this
  have : (𝓝[Ioo tx T2] tx).NeBot := left_nhdsWithin_Ioo_neBot htxT2
  have hcongr : g =ᶠ[𝓝[Ioo tx T2] tx] hfun :=
    eventually_nhdsWithin_of_forall fun t ht ↦ heq t ht
  have hlim := tendsto_nhds_unique (hg_lim.congr' hcongr) hh_lim
  have hstep : flatStep sv' = 1 := by grind
  have hlt : flatStep sv' < 1 := by
    have hsym := flatStep_symm sv'
    have hpos : 0 < flatStep (1 - sv') := flatOverTiltField_lipschitz_step_pos_aux (by linarith)
    linarith
  linarith

/-- In a partial run whose level stays nonzero, a crossing before `t₁` happens at slow time at least
`1`. -/
theorem sv_ge_one {κ : ℝ} {Pr : Profiles} (T T' : Tower.TowerData κ Pr) (k : ℕ) (hk : 1 ≤ k)
    (c : Tower.ControlMember Tower.flatScheme) (βnext t₁ sv : ℝ)
    (hrun : Tower.IsPartialRun T T' k c βnext t₁)
    (hmono : T.t (k - 1) ≤ T.t k) (htk : 0 ≤ T.t k) (hψ : 0 < T'.psi0 (k + 1))
    (hψ' : T'.psi0 (k + 1) < Real.pi / 2)
    (hϖ : 0 < T'.varpiS k) (hcr : Crossed T' k sv) (hsv' : T'.ofSlow k sv < t₁)
    (hlev : ∀ t' ∈ Icc (T.t k) t₁, inner ℝ (perp (T'.xiN (k + 1) t')) (T'.xiN k t') ≠ 0) :
    1 ≤ sv := by
  have hCc := childC_continuousOn T T' k hk βnext c t₁ hrun hmono t₁ ⟨hrun.2.2.2.1, le_rfl⟩ hlev
  refine sv_ge_one_of_excursion T' k c (T.t k) t₁ sv hψ hψ' hϖ hcr hsv' hrun.2.2.2.2.1 htk
    (hrun.2.2.2.2.2.2.2.2.2.1).continuousOn hCc fun hms ↦ ?_
  obtain ⟨-, ψref, pe, C, SD, _, hder, hexc, hC⟩ := hrun.2.2.2.2.2.2.2.2.2.2.2.2.1 hms
  exact ⟨ψref, pe, C, SD, fun t ht ↦ (hder t ht).continuousWithinAt, hexc, hC⟩

/-- Phase data that matches a partial run up to `t₀`. It has the run's tilt size, slow rate,
manoeuvre start and crossing once these have happened, the run's hump length and the box's clamps,
and it places a future manoeuvre or crossing at least `η` after `t₀`. -/
structure PhaseConsistent {κ : ℝ} {Pr : Profiles} (T' : Tower.TowerData κ Pr) (k : ℕ)
    (c : Tower.ControlMember Tower.flatScheme)
    (t₀ η : ℝ) (B : PhaseBox) (pd : PhaseData) : Prop where
  /-- After the manoeuvre starts, the tilt size is the run's. -/
  psi0 : T'.manStart (k + 1) ≤ t₀ → pd.psi0 = T'.psi0 (k + 1)
  /-- After the manoeuvre starts, the slow rate is the run's. -/
  varpi : T'.manStart (k + 1) ≤ t₀ → pd.varpi = T'.varpiS k
  /-- The hump length is the member's. -/
  D : pd.D = c.D
  /-- The clamps are the box's. -/
  clamps : pd.Cfloor = B.Cfloor ∧ pd.Chi = B.Chi ∧ pd.levFloor = B.levFloor
  /-- A manoeuvre that has started is at the run's start time. -/
  man_begun : T'.manStart (k + 1) ≤ t₀ → pd.manStart = T'.manStart (k + 1)
  /-- A manoeuvre that has not started is at least `η` ahead. -/
  man_future : t₀ < T'.manStart (k + 1) → t₀ + η ≤ pd.manStart
  /-- A crossing that has happened has the run's time and slope. -/
  crossed : ∀ sv σv : ℝ, Crossed T' k sv → T'.ofSlow k sv ≤ t₀ →
    HasDerivWithinAt (fun s ↦
      overTilt (T'.psi0 (k + 1)) (flatControl s) (T'.childC k (T'.ofSlow k s))) σv (Iic sv) sv →
    pd.tCross = T'.ofSlow k sv ∧ pd.sigv = σv
  /-- A crossing that has not happened is at least `η` ahead. -/
  uncrossed : (∀ sv : ℝ, Crossed T' k sv → t₀ < T'.ofSlow k sv) → t₀ + η ≤ pd.tCross

/-- Choosing the phase data for a local step. There are phase data in the box, consistent with the
run up to `t₀`, with crossing at slow time at least `1`, for which the step `[t₀, t₀ + η]` lies in
one phase: before the manoeuvre, before the crossing, in the hump, or in the hold. -/
theorem local_step_aux_phase {κ : ℝ} {Pr : Profiles} (T T' : Tower.TowerData κ Pr)
    (k : ℕ) (βnext : ℝ)
    (c : Tower.ControlMember Tower.flatScheme) (Γ : StepConsts k) (t₀ η : ℝ) (hη : 0 < η)
    (ht₀ : T.t k ≤ t₀)
    (hroom : t₀ + η < Γ.box.Tera) (hrun : Tower.IsPartialRun T T' k c βnext t₀)
    (hSF : StepFacts T T' k βnext c t₀ Γ) :
    ∃ pd : PhaseData, pd.InBox Γ.box ∧ 1 ≤ svOf pd ∧
    PhaseConsistent T' k c t₀ η Γ.box pd ∧ 0 < pd.varpi ∧
      0 < pd.psi0 ∧ pd.psi0 < Real.pi / 2 ∧ pd.manStart ≤ pd.tCross ∧
      (pd.tCross ≤ t₀ → ∃ sv : ℝ, Crossed T' k sv ∧ pd.tCross = T'.ofSlow k sv ∧ svOf pd = sv) ∧
      ((t₀ + η < pd.manStart ∧ t₀ < T'.manStart (k + 1) ∧
          T'.childC k t₀ < Tower.TowerData.entryXOf (k + 1) * T'.psi0 (k + 1)) ∨
        (pd.manStart ≤ t₀ ∧ t₀ + η < pd.tCross ∧ T'.manStart (k + 1) ≤ t₀ ∧
          overTilt pd.psi0 (flatControl (slowOf pd t₀)) (T'.childC k t₀) < 1) ∨
        (pd.tCross ≤ t₀ ∧ t₀ < pd.tCross + pd.D / pd.varpi) ∨
        (pd.tCross + pd.D / pd.varpi ≤ t₀)) := by
  have hOK := hSF.boxOK
  have hk : 1 ≤ k := hSF.hk
  have hmono : T.t (k - 1) ≤ T.t k := hSF.tmono
  have hstpos : 0 < (T'.P (k + 1)).steer := hSF.steer_pos
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  set B := Γ.box
  set ms := T'.manStart (k + 1) with hms_def
  have hψrun : 0 < T'.psi0 (k + 1) := by
    unfold Tower.TowerData.psi0 LayerParams.psi0
    exact mul_pos hstpos (Real.rpow_pos_of_pos (T'.P (k + 1)).aPrev_pos _)
  have hϖnn : 0 ≤ T'.varpiS k := by
    unfold Tower.TowerData.varpiS; exact mul_nonneg hψrun.le (Real.sqrt_nonneg _)
  have hofSlow_ge : ∀ s, 0 ≤ s → ms ≤ T'.ofSlow k s := by
    intro s hs; unfold Tower.TowerData.ofSlow; have := div_nonneg hs hϖnn; rw [hms_def]; linarith
  obtain ⟨hψlo, hψhi⟩ := hSF.psiAtSwitch t₀ ⟨ht₀, le_rfl⟩ _ (mem_closedBall_self hSF.r_pos.le)
  set ψsw := (T'.P (k + 1)).steer *
    (κ * AgradOf (frameOf T k βnext B.Tera) (historyOf T T' k βnext B.Tera t₀)) ^ (-(1 / 3 : ℝ))
  have hvlo : 0 < B.varpiLo := hOK.varpi
  have hivlo : 0 < 1 / B.varpiLo := one_div_pos.mpr hvlo
  by_cases hW : t₀ < ms
  · refine ⟨⟨ψsw, B.varpiLo, B.Tera, B.Tera + 1 / B.varpiLo, B.sigLo, c.D,
        B.Cfloor, B.Chi, B.levFloor⟩,
      ?_, ?_, ?_, hvlo, lt_of_lt_of_le hOK.psi hψlo, by linarith [hOK.psiHi],
        by change B.Tera ≤ B.Tera + 1 / B.varpiLo; linarith,
      fun h ↦ absurd h (by change ¬ (B.Tera + 1 / B.varpiLo ≤ t₀); push Not; linarith),
        Or.inl ⟨hroom, hW, ?_⟩⟩
    · exact ⟨⟨hψlo, hψhi⟩, ⟨le_rfl, hOK.varpiLoHi⟩, ⟨hOK.T, le_rfl⟩, ⟨by linarith [hOK.T], hOK.Tx⟩,
          ⟨le_rfl, hOK.sig⟩,
        hSF.D, rfl, rfl, rfl⟩
    · change 1 ≤ B.varpiLo * (B.Tera + 1 / B.varpiLo - B.Tera)
      rw [show B.Tera + 1 / B.varpiLo - B.Tera = 1 / B.varpiLo by ring, mul_one_div_cancel hvlo.ne']
    · refine ⟨fun h ↦ absurd h (not_le.mpr hW), fun h ↦ absurd h (not_le.mpr hW), rfl,
          ⟨rfl, rfl, rfl⟩,
        fun h ↦ absurd h (not_le.mpr hW), fun _ ↦ hroom.le, fun sv σv hcr hle _ ↦ ?_, fun _ ↦ ?_⟩
      · exact absurd (hle.trans_lt hW) (not_lt.mpr (hofSlow_ge sv hcr.1.le))
      · change t₀ + η ≤ B.Tera + 1 / B.varpiLo; linarith
    · exact hrun.2.2.2.2.2.2.1 hk t₀ ⟨ht₀, le_rfl⟩ hW
  push Not at hW
  obtain ⟨hψb1, hψb2⟩ := hSF.psi0 hW
  obtain ⟨hϖb1, hϖb2⟩ := hSF.varpi hW
  have hms0 : 0 ≤ ms := hSF.manStart hW
  have hϖ : 0 < T'.varpiS k := lt_of_lt_of_le hvlo hϖb1
  have hψ' : T'.psi0 (k + 1) < Real.pi / 2 := by linarith [hOK.psiHi]
  have hslow_eq : ∀ u, T'.slow k u = T'.varpiS k * (u - ms) := by
    intro u; unfold Tower.TowerData.slow Tower.TowerData.varpiS; ring
  have hso : ∀ s, T'.slow k (T'.ofSlow k s) = s := by
    intro s; rw [hslow_eq]; unfold Tower.TowerData.ofSlow
    rw [show T'.manStart (k + 1) + s / T'.varpiS k - ms = s / T'.varpiS k by rw [hms_def]; ring,
      mul_div_cancel₀ _ hϖ.ne']
  have hos : ∀ u, T'.ofSlow k (T'.slow k u) = u := by grind
  have hofSlow_mono : ∀ s s', s ≤ s' → T'.ofSlow k s ≤ T'.ofSlow k s' := by
    intro s s' h; unfold Tower.TowerData.ofSlow; have :=
      div_le_div_of_nonneg_right h hϖ.le; linarith
  have hlev : ∀ t' ∈ Icc (T.t k) t₀, inner ℝ (perp (T'.xiN (k + 1) t')) (T'.xiN k t') ≠ 0 := by
    intro t' ht'
    have h := hSF.level t' ht' _ (mem_closedBall_self hSF.r_pos.le)
    have hr :=
      historyOf_reads T T' k βnext B.Tera t' (by unfold Tower.TowerData.tIn; simpa using ht'.1)
      (by unfold Tower.TowerData.tIn; exact hmono.trans ht'.1)
    rw [hr.2.2.1] at h
    exact (hOK.lev.trans h).ne'
  have hdich := cross_dichotomy T T' k hk βnext c t₀ hrun hmono hψrun hψ' hϖ t₀ ⟨hW, le_rfl⟩ hlev
  have hTxb : B.Tera + 1 / T'.varpiS k ≤ B.TcrossHi := by
    have : 1 / T'.varpiS k ≤ 1 / B.varpiLo := one_div_le_one_div_of_le hvlo hϖb1
    linarith [hOK.Tx]
  by_cases hX : ∃ sv, Crossed T' k sv ∧ T'.ofSlow k sv ≤ t₀
  · obtain ⟨sv, hcr, hsvle⟩ := hX
    have hcoast : 1 ≤ sv := hSF.svCoast sv hcr hsvle
    obtain ⟨-, ψref, pe, C, SD, _, _, hexc, hC⟩ := hrun.2.2.2.2.2.2.2.2.2.2.2.2.1 hW
    have hexc' : ∃ sv' σv : ℝ, 0 < sv' ∧
        (∀ s ∈ Ico 0 sv', overTilt (T'.psi0 (k + 1)) (flatControl s) (C s) < 1) ∧
        overTilt (T'.psi0 (k + 1)) (flatControl sv') (C sv') = 1 ∧
        HasDerivWithinAt (fun s ↦ overTilt (T'.psi0 (k + 1)) (flatControl s) (C s)) σv
          (Iic sv') sv' ∧
        (∀ s, 0 ≤ s → pe s = T'.psi0 (k + 1) * flatRealizedControl
          (T'.psi0 (k + 1)) σv c.D sv' C s) ∧
        SD = sv' + c.D := hexc
    obtain ⟨sv', σv, hsv'0, hb', h1', hd', -, -⟩ := hexc'
    have hCC : ∀ s, 0 ≤ s → T'.ofSlow k s ≤ t₀ → C s = T'.childC k (T'.ofSlow k s) := by grind
    have hsv_eq : sv' = sv := by
      rcases lt_trichotomy sv' sv with h | h | h
      · have a := hcr.2.1 sv' ⟨hsv'0.le, h⟩
        rw [← hCC sv' hsv'0.le ((hofSlow_mono _ _ h.le).trans hsvle)] at a
        linarith [h1']
      · exact h
      · have a := hb' sv ⟨hcr.1.le, h⟩
        rw [hCC sv hcr.1.le hsvle] at a
        linarith [hcr.2.2]
    subst hsv_eq
    have hslope : HasDerivWithinAt (fun s ↦
        overTilt (T'.psi0 (k + 1)) (flatControl s) (T'.childC k (T'.ofSlow k s)))
        σv (Iic sv') sv' := by
      refine hd'.congr_of_eventuallyEq ?_ (by rw [← hCC sv' hsv'0.le hsvle])
      have hmem : Ioc 0 sv' ∈ 𝓝[Iic sv'] sv' := Ioc_mem_nhdsLE hsv'0
      filter_upwards [hmem] with s hs
      rw [hCC s hs.1.le ((hofSlow_mono _ _ hs.2).trans hsvle)]
    obtain ⟨hσ1, hσ2⟩ := hSF.slope sv' σv hcr hsvle hslope
    have hsvOf : T'.varpiS k * (T'.ofSlow k sv' - ms) = sv' := by grind
    refine ⟨⟨T'.psi0 (k + 1), T'.varpiS k, ms, T'.ofSlow k sv', σv, c.D,
        B.Cfloor, B.Chi, B.levFloor⟩,
      ?_, ?_, ?_, hϖ, hψrun, hψ', hofSlow_ge sv' hsv'0.le, fun _ ↦ ⟨sv', hcr, rfl, hsvOf⟩, ?_⟩
    · exact ⟨⟨hψb1, hψb2⟩, ⟨hϖb1, hϖb2⟩, ⟨hms0, by linarith⟩,
        ⟨hms0.trans (hofSlow_ge sv' hsv'0.le), by linarith [hOK.Tx]⟩, ⟨hσ1, hσ2⟩,
          hSF.D, rfl, rfl, rfl⟩
    · change 1 ≤ T'.varpiS k * (T'.ofSlow k sv' - ms); rw [hsvOf]; exact hcoast
    · refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, rfl, ⟨rfl, rfl, rfl⟩, fun _ ↦ rfl, fun h ↦
          absurd h (not_lt.mpr hW),
        fun sv₂ σv₂ hcr₂ hle₂ hder₂ ↦ ?_, fun h ↦ absurd (h sv' hcr) (not_lt.mpr hsvle)⟩
      have hsv₂ : sv' = sv₂ := crossed_unique T' k hcr hcr₂
      subst hsv₂
      exact ⟨rfl, (uniqueDiffOn_Iic sv' sv' self_mem_Iic).eq_deriv _ hslope hder₂⟩
    · by_cases hV : t₀ < T'.ofSlow k sv' + c.D / T'.varpiS k
      · exact Or.inr (Or.inr (Or.inl ⟨hsvle, hV⟩))
      · exact Or.inr (Or.inr (Or.inr (not_lt.mp hV)))
  · push Not at hX
    have hivpos : 0 < 1 / T'.varpiS k := one_div_pos.mpr hϖ
    have hβ : overTilt (T'.psi0 (k + 1)) (flatControl (T'.varpiS k * (t₀ - ms)))
        (T'.childC k t₀) < 1 := by
      rcases hdich with hno | ⟨sv, hcr, hle⟩
      · have h := hno (T'.slow k t₀)
            ⟨by rw [hslow_eq]; exact mul_nonneg hϖ.le (by linarith), le_rfl⟩
        rw [hos, hslow_eq] at h
        exact h
      · exact absurd hle (not_le.mpr (hX sv hcr))
    refine ⟨⟨T'.psi0 (k + 1), T'.varpiS k, ms, B.Tera + 1 / T'.varpiS k, B.sigLo, c.D,
        B.Cfloor, B.Chi, B.levFloor⟩,
      ?_, ?_, ?_, hϖ, hψrun, hψ', by change ms ≤ B.Tera + 1 / T'.varpiS k; linarith,
      fun h ↦ absurd h (by change ¬ (B.Tera + 1 / T'.varpiS k ≤ t₀); push Not; linarith), ?_⟩
    · exact ⟨⟨hψb1, hψb2⟩, ⟨hϖb1, hϖb2⟩, ⟨hms0, by linarith⟩, ⟨by linarith [hOK.T], hTxb⟩,
          ⟨le_rfl, hOK.sig⟩,
        hSF.D, rfl, rfl, rfl⟩
    · change 1 ≤ T'.varpiS k * (B.Tera + 1 / T'.varpiS k - ms)
      have e : T'.varpiS k * (B.Tera + 1 / T'.varpiS k - ms) = T'.varpiS k * (B.Tera - ms) + 1 := by
        rw [mul_sub, mul_add, mul_one_div_cancel hϖ.ne']; ring
      rw [e]
      have : 0 ≤ T'.varpiS k * (B.Tera - ms) := mul_nonneg hϖ.le (by linarith)
      linarith
    · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl, rfl, ⟨rfl, rfl, rfl⟩, fun _ ↦ rfl, fun h ↦
          absurd h (not_lt.mpr hW),
        fun sv σv hcr hle _ ↦ absurd hle (not_le.mpr (hX sv hcr)),
        fun _ ↦ by change t₀ + η ≤ B.Tera + 1 / T'.varpiS k; linarith⟩
    · refine Or.inr (Or.inl ⟨hW, by change t₀ + η < B.Tera + 1 / T'.varpiS k; linarith, hW, ?_⟩)
      change overTilt (T'.psi0 (k + 1)) (flatControl (T'.varpiS k * (t₀ - ms))) (T'.childC k t₀) < 1
      exact hβ

/-- The tower field with the stage law is a Volterra field with constants `L` and `M` that are
uniform over all phase data in the box. -/
theorem local_step_aux_field {κ : ℝ} {Pr : Profiles}
    (T : Tower.TowerData κ Pr) (k : ℕ) (βnext : ℝ)
    (Γ : StepConsts k) (hF : FrameOK (frameOf T k βnext Γ.box.Tera) κ Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀)
    (hbox : Γ.box.Valid)
    (hR : 0 ≤ Γ.R) (hc : 0 < Γ.c) :
    ∃ L M : ℝ, 0 ≤ L ∧ 0 ≤ M ∧ ∀ pd : PhaseData, pd.InBox Γ.box → 1 ≤ svOf pd →
      ∀ (t₀ T₁ : ℝ) (h : ℝ → E (frameOf T k βnext Γ.box.Tera)), 0 ≤ t₀ → t₀ ≤ T₁ → T₁ ≤ Γ.box.Tera →
        ContinuousOn h (Icc 0 t₀) →
        (∀ s ∈ Icc 0 t₀, h s ∈ (Region (frameOf T k βnext Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀)) →
        HistOK (frameOf T k βnext Γ.box.Tera) κ Pr h t₀ Γ.R →
        Kit.IsVolterraField (G (frameOf T k βnext Γ.box.Tera) κ Pr
          (lawU (frameOf T k βnext Γ.box.Tera) pd)) 0 t₀ T₁ h
          (Region (frameOf T k βnext Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) L M := by
  obtain ⟨RJ, hRJ0, -, hLM⟩ :=
    tower_field (frameOf T k βnext Γ.box.Tera) κ Pr Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hF
  obtain ⟨Lφ, Mφ, -, -, hU⟩ :=
    lawU_reg (frameOf T k βnext Γ.box.Tera) Γ.box hbox Γ.R Γ.γ Γ.c Γ.r₀ hR hc hRJ0
  obtain ⟨L, M, hL, hM, hfield⟩ := hLM Lφ Mφ
  refine ⟨L, M, hL, hM, fun pd hpd hsv t₀ T₁ h h0 h1 h2 hcont hmem hhist ↦ ?_⟩
  exact hfield (lawU (frameOf T k βnext Γ.box.Tera) pd) (hU pd hpd hsv) t₀ T₁ h h0 h1 h2
      hcont hmem hhist

/-- Solving the tower equation for a short time. If `M η ≤ r` and `L η < 1`, there is an admissible
solution with the stage law on `[t₀, t₀ + η]` that stays in the ball of radius `r` around the
history at `t₀`. -/
theorem local_step_aux_solve {κ : ℝ} {Pr : Profiles} (T T' : Tower.TowerData κ Pr)
    (k : ℕ) (βnext : ℝ)
    (c : Tower.ControlMember Tower.flatScheme) (Γ : StepConsts k) (t₀ η L M : ℝ) (hL : 0 ≤ L)
    (hM : 0 ≤ M) (hη : 0 < η)
    (hηM : M * η ≤ Γ.r) (hηL : L * η < 1) (ht₀ : T.t k ≤ t₀)
    (hSF : StepFactsCore T T' k βnext c t₀ Γ) (pd : PhaseData)
    (hVF : Kit.IsVolterraField
      (G (frameOf T k βnext Γ.box.Tera) κ Pr (lawU (frameOf T k βnext Γ.box.Tera) pd)) 0 t₀ (t₀ + η)
      (historyOf T T' k βnext Γ.box.Tera)
      (Region (frameOf T k βnext Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) L M) :
    ∃ f : ℝ → E (frameOf T k βnext Γ.box.Tera),
      Kit.VolterraAdm 0 t₀ (t₀ + η) (historyOf T T' k βnext Γ.box.Tera)
        (Region (frameOf T k βnext Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) f ∧
      (∀ t ∈ Icc t₀ (t₀ + η), f t ∈ closedBall ((historyOf T T' k βnext Γ.box.Tera) t₀) Γ.r) ∧
      ∀ t ∈ Icc t₀ (t₀ + η), HasDerivWithinAt f
        (G (frameOf T k βnext Γ.box.Tera) κ Pr (lawU (frameOf T k βnext Γ.box.Tera) pd) t f)
        (Icc t₀ (t₀ + η)) t := by
  set F := frameOf T k βnext Γ.box.Tera
  set h := historyOf T T' k βnext Γ.box.Tera
  set S : Set (E F) := closedBall (h t₀) Γ.r
  have h0 : 0 ≤ t₀ := hSF.tk_nonneg.trans ht₀
  have hsub : S ⊆ Region F Γ.R Γ.γ Γ.c Γ.r₀ := hSF.mem t₀ ⟨h0, le_rfl⟩
  have hT : t₀ ≤ t₀ + η := by linarith
  have hCLM : CompleteSpace (R2 →L[ℝ] R2) := inferInstance
  have hLay : ∀ i : Fin (F.k + 1),
      CompleteSpace (Analysis.Poly (F.P (i.val + 1)).M × (R2 →L[ℝ] R2) × (R2 →L[ℝ] R2)) :=
        fun i ↦ inferInstance
  have hPi : CompleteSpace ((i : Fin (F.k + 1)) →
      Analysis.Poly (F.P (i.val + 1)).M × (R2 →L[ℝ] R2) × (R2 →L[ℝ] R2)) := inferInstance
  have : CompleteSpace (E F) :=
    show CompleteSpace (ℝ × ℝ × ((i : Fin (F.k + 1)) →
      Analysis.Poly (F.P (i.val + 1)).M × (R2 →L[ℝ] R2) × (R2 →L[ℝ] R2))) from inferInstance
  have hVFS : Kit.IsVolterraField (G F κ Pr (lawU F pd)) 0 t₀ (t₀ + η) h S L M :=
    hVF.mono hsub le_rfl le_rfl
  have hMT : M * (t₀ + η - t₀) ≤ Γ.r := by rw [add_sub_cancel_left]; exact hηM
  have hLT : L * (t₀ + η - t₀) < 1 := by rw [add_sub_cancel_left]; exact hηL
  obtain ⟨f, hadm, hode⟩ := Kit.volterra_exists_local h0 hT hSF.cont hSF.r_pos.le hL hM hVFS hMT hLT
  exact ⟨f, hadm.mono le_rfl hsub, hadm.mem, hode⟩

/-- Cutting at the first zero. A continuous `g` with `g(t₀) < 0` on `[t₀, t₀ + η]` stays negative on
`[t₀, t₀ + δ')` for some `δ' ∈ (0, η]`, with either `δ' = η` or `g(t₀ + δ') = 0`. -/
theorem local_step_aux_cut (t₀ η : ℝ) (hη : 0 < η) (g : ℝ → ℝ)
    (hg : ContinuousOn g (Icc t₀ (t₀ + η)))
    (hg0 : g t₀ < 0) :
    ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ η ∧ (∀ t ∈ Ico t₀ (t₀ + δ'), g t < 0) ∧
    (δ' = η ∧ g (t₀ + η) < 0 ∨ g (t₀ + δ') = 0) := by
  by_cases hZ : ∀ t ∈ Icc t₀ (t₀ + η), g t < 0
  · exact ⟨η, hη, le_rfl, fun t ht ↦ hZ t ⟨ht.1, ht.2.le⟩, Or.inl ⟨rfl, hZ _ ⟨by linarith, le_rfl⟩⟩⟩
  · push Not at hZ
    obtain ⟨t₁, ht₁, hgt₁⟩ := hZ
    obtain ⟨Z, hZdef⟩ : ∃ Z : Set ℝ, Z = {t | t ∈ Icc t₀ (t₀ + η) ∧ 0 ≤ g t} := ⟨_, rfl⟩
    have hZne : Z.Nonempty := ⟨t₁, by rw [hZdef]; exact ⟨ht₁, hgt₁⟩⟩
    have hZbdd : BddBelow Z := ⟨t₀, fun t ht ↦ by rw [hZdef] at ht; exact ht.1.1⟩
    have hZcl : IsClosed Z := by
      have : Z = Icc t₀ (t₀ + η) ∩ g ⁻¹' (Ici 0) := by grind
      rw [this]
      exact hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    obtain ⟨ts, hts⟩ : ∃ ts : ℝ, ts = sInf Z := ⟨_, rfl⟩
    have hts_mem : ts ∈ Z := hts ▸ hZcl.csInf_mem hZne hZbdd
    have hts_le : ∀ t ∈ Z, ts ≤ t := fun t ht ↦ hts ▸ csInf_le hZbdd ht
    have hts_mem' : ts ∈ Icc t₀ (t₀ + η) ∧ 0 ≤ g ts := by rw [hZdef] at hts_mem; exact hts_mem
    have hts_gt : t₀ < ts := by grind
    have hneg : ∀ t ∈ Ico t₀ ts, g t < 0 := by
      intro t ht
      by_contra hcon
      push Not at hcon
      have hmem : t ∈ Z := by rw [hZdef]; exact ⟨⟨ht.1, ht.2.le.trans hts_mem'.1.2⟩, hcon⟩
      exact absurd (hts_le t hmem) (not_le.mpr ht.2)
    have hle0 : g ts ≤ 0 := by
      have hsub : Ico t₀ ts ⊆ Icc t₀ (t₀ + η) := fun t ht ↦ ⟨ht.1, ht.2.le.trans hts_mem'.1.2⟩
      have hcts : ContinuousWithinAt g (Ico t₀ ts) ts := (hg ts hts_mem'.1).mono hsub
      have hmemcl : ts ∈ closure (Ico t₀ ts) := by
        rw [closure_Ico hts_gt.ne]; exact ⟨hts_gt.le, le_rfl⟩
      have : (𝓝[Ico t₀ ts] ts).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmemcl
      exact le_of_tendsto hcts.tendsto (eventually_nhdsWithin_of_forall fun y hy ↦ (hneg y hy).le)
    refine ⟨ts - t₀, by linarith, by linarith [hts_mem'.1.2], ?_, Or.inr ?_⟩
    · intro t ht
      exact hneg t ⟨ht.1, by linarith [ht.2]⟩
    · have : t₀ + (ts - t₀) = ts := by ring
      rw [this]
      exact le_antisymm hle0 hts_mem'.2

/-- For `0 < ψ₀ ≤ 1` and `X ≤ 1` there is an excursion of the flat scheme starting from coefficient
`X ψ₀` and phase `0`. -/
theorem local_step_repack_aux_fakeExc (ψ₀ X D : ℝ) (hψ : 0 < ψ₀) (hψ1 : ψ₀ ≤ 1) (hX1 : X ≤ 1) :
    ∃ pe C : ℝ → ℝ, ∃ SD : ℝ, Tower.flatScheme.IsExcursion ψ₀ D pe C SD ∧
    C 0 = X * ψ₀ ∧ pe 0 = 0 := by
  have htan : 0 < Real.tan ψ₀ :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hψ (by linarith [Real.pi_gt_three])
  set C : ℝ → ℝ := fun s ↦ X * ψ₀ * (1 - flatStep s) + max (s - 1) 0 * (ψ₀ / Real.tan ψ₀) with hC
  set pe : ℝ → ℝ := fun s ↦ ψ₀ * flatRealizedControl ψ₀ 1 D 2 C s with hpe
  have hcoast : ∀ s, 1 ≤ s → overTilt ψ₀ (flatControl s) (C s) = s - 1 := by
    intro s hs
    simp only [overTilt, flatControl, hC, flatStep_of_one_le s hs, max_eq_left (sub_nonneg.2 hs),
        sub_self, mul_zero,
      zero_add, mul_one]
    field_simp
  have hramp : ∀ s, s < 1 → overTilt ψ₀ (flatControl s) (C s) < 1 := by
    intro s hs
    have hH : flatStep s ∈ Icc (0 : ℝ) 1 := by
      have hm := flatStep_monotone.1
      refine ⟨?_, ?_⟩
      · have h := hm (min_le_left s 0); rwa [flatStep_of_nonpos _ (min_le_right s 0)] at h
      · have h := hm (le_max_left s 1); rwa [flatStep_of_one_le _ (le_max_right s 1)] at h
    simp only [overTilt, flatControl, hC, max_eq_right (sub_nonpos.2 hs.le), zero_mul, add_zero]
    have hy0 : 0 ≤ ψ₀ * flatStep s := mul_nonneg hψ.le hH.1
    have hy1 : ψ₀ * flatStep s ≤ 1 := by nlinarith [hH.2]
    have ht := tan_le_two_mul hy0 hy1
    have htn : 0 ≤ Real.tan (ψ₀ * flatStep s) :=
      Real.tan_nonneg_of_nonneg_of_le_pi_div_two hy0 (by linarith [Real.pi_gt_three])
    rw [show X * ψ₀ * (1 - flatStep s) * Real.tan (ψ₀ * flatStep s) / ψ₀ =
        X * (1 - flatStep s) * Real.tan (ψ₀ * flatStep s) by
      field_simp]
    have h1X : X * (1 - flatStep s) ≤ 1 * (1 - flatStep s) := by gcongr; linarith [hH.2]
    calc X * (1 - flatStep s) * Real.tan (ψ₀ * flatStep s)
        ≤ 1 * (1 - flatStep s) * (2 * (ψ₀ * flatStep s)) :=
          mul_le_mul h1X ht htn (mul_nonneg zero_le_one (by linarith [hH.2]))
      _ = 2 * ψ₀ * (flatStep s * (1 - flatStep s)) := by ring
      _ ≤ 2 * 1 * (1 / 4) := by
          gcongr
          · nlinarith [hH.1, hH.2]
          · nlinarith [hH.1, hH.2, sq_nonneg (flatStep s - 1 / 2)]
      _ < 1 := by norm_num
  refine ⟨pe, C, 2 + D, ⟨2, 1, by norm_num, fun s hs ↦ ?_, by rw [hcoast 2 (by norm_num)]; norm_num,
      ?_, fun s _ ↦ rfl, rfl⟩,
    ?_, ?_⟩
  · by_cases h1 : s < 1
    · exact hramp s h1
    · rw [hcoast s (not_lt.1 h1)]; linarith [hs.2]
  · have hev : (fun s ↦ overTilt ψ₀ (flatControl s) (C s)) =ᶠ[𝓝 2] fun s ↦ s - 1 :=
      Filter.eventually_of_mem (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)) fun s hs ↦
        hcoast s (le_of_lt hs)
    exact (((hasDerivAt_id (2 : ℝ)).sub_const 1).congr_of_eventuallyEq hev).hasDerivWithinAt
  · simp [hC, flatStep_of_nonpos 0 le_rfl]
  · simp [hpe, flatRealizedControl, flatControl, flatStep_of_nonpos 0 le_rfl]

/-- The flat step has zero derivative at nonpositive slow times. -/
theorem local_step_repack_aux_flatStep_deriv (s : ℝ) (hs : s ≤ 0) : deriv flatStep s = 0 := by
  rcases eq_or_lt_of_le hs with rfl | hlt
  · have := (flatStep_iteratedDeriv_endpoints 1 le_rfl).1
    rwa [iteratedDeriv_one] at this
  · rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun y hy ↦
      (flatStep_of_nonpos y (le_of_lt hy)).trans (flatStep_of_nonpos s hs).symm)]
    exact deriv_const s _

/-- Up to the manoeuvre start the stage law is the window law. -/
theorem local_step_repack_aux_lawU_le (pd : PhaseData) (hsv : 1 ≤ svOf pd)
    (hϖ : 0 ≤ pd.varpi) (t : ℝ)
    (ht : t ≤ pd.manStart) (z : E F) (J : Fin (F.k + 1) → (R2 →L[ℝ] R2)) :
      lawU F pd t z J = lawW F t z J := by
  have hs : slowOf pd t ≤ 0 := by unfold slowOf; nlinarith
  have hlt : slowOf pd t < svOf pd := by linarith
  have h1 : ∀ C, dPsiS pd (slowOf pd t) C = 0 := by
    intro C
    unfold dPsiS
    rw [Filter.EventuallyEq.deriv_eq
        (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s' (hs' : s' < svOf pd) ↦
      show PsiProf pd s' C = pd.psi0 * flatStep s' by unfold PsiProf; rw [ite_eq_left hs'.le])]
    rw [deriv_const_mul _ ((flatStep_contDiff.differentiable (by simp)).differentiableAt),
      local_step_repack_aux_flatStep_deriv _ hs, mul_zero]
  have h2 : ∀ C, dPsiC pd (slowOf pd t) C = 0 := by
    intro C
    unfold dPsiC PsiProf
    simp only [ite_eq_left hlt.le, deriv_const]
  unfold lawU
  rw [h1, h2]; ring

/-- The local step before the manoeuvre. A solution of the tower equation on `[t₀, t₀ + δ']` that
keeps the child coefficient below the entry threshold repacks as a partial run up to `t₀ + δ'` that
agrees with the old one up to `t₀`. The step either has full length `η` or ends at a phase switch.
-/
theorem local_step_repack_window {κ : ℝ} {Pr : Profiles}
    (T T' : Tower.TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (c : Tower.ControlMember Tower.flatScheme) (Γ : StepConsts k) (t₀ η δ' : ℝ)
    (hδ : 0 < δ') (hδη : δ' ≤ η)
    (ht₀ : T.t k ≤ t₀) (hroom : t₀ + η ≤ Γ.box.Tera) (hrun : Tower.IsPartialRun T T' k c βnext t₀)
    (hB' : T'.BaseOK)
    (hSF : StepFacts T T' k βnext c t₀ Γ) (pd : PhaseData) (hpd : pd.InBox Γ.box)
    (hsv : 1 ≤ svOf pd) (hcons : PhaseConsistent T' k c t₀ η Γ.box pd)
    (f : ℝ → E (frameOf T k βnext Γ.box.Tera))
    (hadm : Kit.VolterraAdm 0 t₀ (t₀ + δ') (historyOf T T' k βnext Γ.box.Tera)
      (Region (frameOf T k βnext Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) f)
    (hball : ∀ t ∈ Icc t₀ (t₀ + δ'), f t ∈ closedBall ((historyOf T T' k βnext Γ.box.Tera) t₀) Γ.r)
    (hode : ∀ t ∈ Icc t₀ (t₀ + δ'),
      HasDerivWithinAt f (G (frameOf T k βnext Γ.box.Tera) κ Pr
        (lawU (frameOf T k βnext Γ.box.Tera) pd) t f) (Icc t₀ (t₀ + δ')) t)
    (hψC : ContDiffOn ℝ ∞ (fun t ↦ (f t).1) (Icc 0 (t₀ + δ')))
    (hwin : t₀ < pd.manStart → ∀ t ∈ Ico t₀ (t₀ + δ'),
      T'.psi0 (k + 1) * Cof (frameOf T k βnext Γ.box.Tera) 1 (f t) <
        Tower.TowerData.entryXOf (k + 1) * T'.psi0 (k + 1))
    (hwinEnd : t₀ < pd.manStart →
      T'.psi0 (k + 1) * Cof (frameOf T k βnext Γ.box.Tera) 1 (f (t₀ + δ')) ≤
        Tower.TowerData.entryXOf (k + 1) * T'.psi0 (k + 1))
    (hend : δ' = η ∨
      (t₀ < pd.manStart ∧ T'.psi0 (k + 1) * Cof (frameOf T k βnext Γ.box.Tera) 1 (f (t₀ + δ')) =
        Tower.TowerData.entryXOf (k + 1) * T'.psi0 (k + 1)) ∨
      (pd.manStart ≤ t₀ ∧ t₀ < pd.tCross ∧
        overTilt pd.psi0 (flatControl (slowOf pd (t₀ + δ')))
          (pd.psi0 * Cof (frameOf T k βnext Γ.box.Tera) 1 (f (t₀ + δ'))) = 1) ∨
      (pd.tCross ≤ t₀ ∧ t₀ + δ' = pd.tCross + pd.D / pd.varpi))
    (hA : t₀ < T'.manStart (k + 1)) :
    ∃ T'' : Tower.TowerData κ Pr, Tower.IsPartialRun T T'' k c βnext (t₀ + δ') ∧ T''.BaseOK ∧
    Tower.RunsAgreeUpTo T'' T' k t₀ ∧
      (δ' = η ∨ SwitchAt T'' k c (t₀ + δ')) := by
  classical
  obtain ⟨hagr, hβ', hst', -, _, h6', h7', _, h9', -, -, -, -, -⟩ := id hrun
  have hk : 1 ≤ k := hSF.hk
  have hτ : t₀ < t₀ + δ' := by linarith
  have hδr : t₀ + δ' ≤ Γ.box.Tera := by linarith
  have hbox := hSF.boxOK
  have hX : Tower.TowerData.entryXOf (k + 1) = 1 := by
    unfold Tower.TowerData.entryXOf; rw [ite_eq_right (by omega)]
  have hmanF : t₀ + η ≤ pd.manStart := hcons.man_future hA
  have hpdA : t₀ < pd.manStart := by linarith
  have hϖ0 : 0 < pd.varpi := hbox.varpi.trans_le hpd.varpi.1
  have hFk : (frameOf T k βnext Γ.box.Tera).k = k := rfl
  have htk0 : 0 ≤ T.t k := hSF.tk_nonneg
  have hist : ∀ s ∈ Icc 0 t₀, f s = (historyOf T T' k βnext Γ.box.Tera) s := hadm.hist
  have hballz : ∀ t ∈ Icc t₀ (t₀ + δ'), f t ∈
      closedBall ((historyOf T T' k βnext Γ.box.Tera) t₀) Γ.r := hball
  have hAgpos : ∀ z ∈ closedBall ((historyOf T T' k βnext Γ.box.Tera) t₀) Γ.r, 0 <
      κ * AgradOf (frameOf T k βnext Γ.box.Tera) z := by
    intro z hz
    have hg : 0 < growthOf (frameOf T k βnext Γ.box.Tera) z := hSF.growth t₀ ⟨ht₀, le_rfl⟩ z hz
    have hlev : 0 < level (frameOf T k βnext Γ.box.Tera) z :=
      hbox.lev.trans (hSF.level t₀ ⟨ht₀, le_rfl⟩ z hz)
    have hη : parentXi (frameOf T k βnext Γ.box.Tera) z ≠ 0 := by
      intro h0; unfold level at hlev; rw [h0, inner_zero_right] at hlev; exact lt_irrefl _ hlev
    have hN : 0 < ((frameOf T k βnext Γ.box.Tera).P (frameOf T k βnext Γ.box.Tera).k).N :=
      Real.exp_pos _
    have hseed :
        0 < ((frameOf T k βnext Γ.box.Tera).P (frameOf T k βnext Γ.box.Tera).k).thetaSeed := by
      unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos hN _
    rw [AgradOf, ite_eq_right (show ¬ (frameOf T k βnext Γ.box.Tera).k =
        0 from by change ¬ k = 0; omega)]
    refine mul_pos hSF.frameOK.κ_pos (mul_pos (abs_pos.2 ?_) ?_)
    · exact mul_ne_zero (mul_ne_zero (by norm_num [Tower.TowerData.sgnAmp]) hseed.ne') hg.ne'
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hN]; exact mul_pos hN (norm_pos_iff.2 hη)
  have hψbox : ∀ z ∈ closedBall ((historyOf T T' k βnext Γ.box.Tera) t₀) Γ.r,
      0 < (T'.P (k + 1)).steer * (κ * AgradOf (frameOf T k βnext Γ.box.Tera) z) ^ (-(1 / 3 : ℝ)) ∧
      (T'.P (k + 1)).steer * (κ * AgradOf (frameOf T k βnext Γ.box.Tera) z) ^ (-(1 / 3 : ℝ)) ≤
        1 := fun z hz ↦
    ⟨hbox.psi.trans_le (hSF.psiAtSwitch t₀ ⟨ht₀, le_rfl⟩ z hz).1,
      (hSF.psiAtSwitch t₀ ⟨ht₀, le_rfl⟩ z hz).2.trans hbox.psiHi⟩
  have hsteer : 0 < (T'.P (k + 1)).steer := by
    have h1 := (hψbox (f t₀) (hballz t₀ ⟨le_rfl, hτ.le⟩)).1
    have h2 : 0 < (κ * AgradOf (frameOf T k βnext Γ.box.Tera) (f t₀)) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_pos_of_pos (hAgpos _ (hballz t₀ ⟨le_rfl, hτ.le⟩)) _
    by_contra hle; push Not at hle; nlinarith [mul_nonpos_of_nonpos_of_nonneg hle h2.le]
  have hψ₀' : 0 < T'.psi0 (k + 1) := by
    change 0 < (T'.P (k + 1)).steer * (T'.P (k + 1)).aPrev ^ (-(1 / 3 : ℝ))
    exact mul_pos hsteer (Real.rpow_pos_of_pos (T'.P (k + 1)).aPrev_pos _)
  have hCof1 : ∀ (ψ₀ : ℝ) (z : E (frameOf T k βnext Γ.box.Tera)),
      Cof (frameOf T k βnext Γ.box.Tera) ψ₀ z = ψ₀ * Cof (frameOf T k βnext Γ.box.Tera) 1 z :=
    fun ψ₀ z ↦ by unfold Cof; ring
  have htkk : T.tIn (k + 1) = T.t k := by change T.t (k + 1 - 1) = T.t k; rw [Nat.add_sub_cancel]
  have hTk : T.tIn k ≤ T.t k := by
    have := hSF.frameOK.tIn_mono k (k + 1) (by omega)
    simp only [frameOf, min_eq_left (le_refl (k + 1)), min_eq_left (Nat.le_succ k)] at this
    rwa [htkk] at this
  have hCrun : ∀ t ∈ Icc (T.t k) t₀, T'.childC k t =
      T'.psi0 (k + 1) * Cof (frameOf T k βnext Γ.box.Tera) 1 (f t) := by
    intro t ht
    have h :=
      (historyOf_reads T T' k βnext Γ.box.Tera t (by rw [htkk]; exact ht.1) (hTk.trans ht.1)).2.2.2
    rw [← hist t ⟨htk0.trans ht.1, ht.2⟩] at h
    rw [← h, hCof1]
  set Pin : Prop := T'.psi0 (k + 1) * Cof (frameOf T k βnext Γ.box.Tera) 1 (f (t₀ + δ')) =
    Tower.TowerData.entryXOf (k + 1) * T'.psi0 (k + 1)
  have hApin := hAgpos (f (t₀ + δ')) (hballz _ ⟨hτ.le, le_rfl⟩)
  let ppin : LayerParams := ⟨(T'.P (k + 1)).β, (T'.P (k + 1)).Λ, (T'.P (k + 1)).steer,
      κ * AgradOf (frameOf T k βnext Γ.box.Tera) (f (t₀ + δ')),
    (T'.P (k + 1)).β_pos, (T'.P (k + 1)).β_le, hApin⟩
  set ms : ℝ := if Pin then t₀ + δ' else t₀ + δ' + 1 with hmsdef
  set p' : LayerParams := if Pin then ppin else T'.P (k + 1) with hp'def
  have hp'β : p'.β = (T'.P (k + 1)).β := by rw [hp'def]; split_ifs <;> rfl
  have hp'st : p'.steer = (T'.P (k + 1)).steer := by rw [hp'def]; split_ifs <;> rfl
  have hms_ge : t₀ + δ' ≤ ms := by rw [hmsdef]; split_ifs <;> linarith
  have hmsA : ms ≤ t₀ ∨ T'.manStart (k + 1) ≤ t₀ → ms = T'.manStart (k + 1) := fun h ↦ by grind
  obtain ⟨T'', hP1, hPm, hbase'', ht'', hms'', -, -, hagr'', hB'', hruns, hhist, hψle, -, hψC'',
      hψrate, -, hends,
    hgeom, hSold, hSnew, hkc, hkin⟩ := local_step_repack_core T T' k βnext c Γ t₀ δ' ht₀ hδ hδr
      hrun hB' hSF.toStepFactsCore (by rw [(hagr.times 1 hk).2]; exact hSF.manStart1.trans ht₀)
        (lawU (frameOf T k βnext Γ.box.Tera) pd) f hadm hode hψC ms hmsA p' hp'β
      (fun h ↦ absurd h (by omega))
  have hψ₀'' : T''.psi0 (k + 1) = p'.psi0 := by change (T''.P (k + 1)).psi0 = _; rw [hP1]
  have hψ₀''pos : 0 < T''.psi0 (k + 1) := by
    rw [hψ₀'', hp'def]
    split_ifs with h
    · exact (hψbox _ (hballz _ ⟨hτ.le, le_rfl⟩)).1
    · exact hψ₀'
  have hlawU : ∀ t, t ≤ t₀ + δ' →
      ∀ (z : E (frameOf T k βnext Γ.box.Tera)) (J : Fin ((frameOf T k βnext Γ.box.Tera).k + 1) →
        (R2 →L[ℝ] R2)),
      lawU (frameOf T k βnext Γ.box.Tera) pd t z J = lawW (frameOf T k βnext Γ.box.Tera) t z J :=
        fun t ht z J ↦
    local_step_repack_aux_lawU_le (frameOf T k βnext Γ.box.Tera) pd hsv hϖ0.le t (by linarith) z J
  have hFψ : ∀ t ∈ Icc t₀ (t₀ + δ'),
      Fψ (frameOf T k βnext Γ.box.Tera) κ Pr (lawU (frameOf T k βnext Γ.box.Tera) pd) f t =
      -(T''.Strue k t) := by
    intro t ht
    unfold Fψ; rw [hlawU t ht.2, hSnew t ht]; ring
  have hC1lt : ∀ t ∈ Icc (T.t k) (t₀ + δ'), t < ms → Cof (frameOf T k βnext Γ.box.Tera) 1 (f t) <
      Tower.TowerData.entryXOf (k + 1) := by
    intro t ht hlt
    by_cases hle : t ≤ t₀
    · have h := h7' hk t ⟨ht.1, hle⟩ (hle.trans_lt hA)
      rw [hCrun t ⟨ht.1, hle⟩] at h
      nlinarith
    · push Not at hle
      rcases lt_or_eq_of_le ht.2 with hlt' | heq
      · have h := hwin hpdA t ⟨hle.le, hlt'⟩; nlinarith
      · subst heq
        have hnp : ¬ Pin := fun hp ↦ by rw [hmsdef, ite_eq_left hp] at hlt; exact lt_irrefl _ hlt
        have hle' := hwinEnd hpdA
        have hne : T'.psi0 (k + 1) * Cof (frameOf T k βnext Γ.box.Tera) 1 (f (t₀ + δ')) ≠
            Tower.TowerData.entryXOf (k + 1) * T'.psi0 (k + 1) := hnp
        have hlt2 := lt_of_le_of_ne hle' hne
        nlinarith
  have hPin_of : ms ≤ t₀ + δ' → Pin := fun h ↦ by
    by_contra hp; rw [hmsdef, ite_eq_right hp] at h; linarith
  have hC1eq : Pin → Cof (frameOf T k βnext Γ.box.Tera) 1 (f (t₀ + δ')) =
      Tower.TowerData.entryXOf (k + 1) := fun hp ↦ by
    grind
  have hAgrad : T''.Agrad k (t₀ + δ') = AgradOf (frameOf T k βnext Γ.box.Tera) (f (t₀ + δ')) := by
    obtain ⟨-, hxi, hgr, -⟩ := hgeom (t₀ + δ') ⟨ht₀.trans hτ.le, le_rfl⟩
    have hPk : T''.P k = (frameOf T k βnext Γ.box.Tera).P (frameOf T k βnext Γ.box.Tera).k := by
      rw [hPm k le_rfl, (hagr.params k le_rfl).1]
      change T.P k = Pnorm T k βnext k; unfold Pnorm; rw [ite_eq_left le_rfl]
    have hNk : T''.N k = ((frameOf T k βnext Γ.box.Tera).P (frameOf T k βnext Γ.box.Tera).k).N := by
      unfold Tower.TowerData.N; rw [ite_eq_right (by omega), hPk]
    have hNk1 : T''.N (k - 1) = T.N (k - 1) := by
      unfold Tower.TowerData.N
      by_cases h0 : k - 1 = 0
      · rw [ite_eq_left h0, ite_eq_left h0, hbase'', hagr.base]
      · rw [ite_eq_right h0, ite_eq_right h0, hPm (k - 1) (by omega),
            (hagr.params (k - 1) (by omega)).1]
    have hNk1nn : 0 ≤ T.N (k - 1) := by
      unfold Tower.TowerData.N; split_ifs
      · exact le_of_lt hSF.frameOK.N0_pos
      · exact (Real.exp_pos _).le
    have hramp : T''.ramp k (t₀ + δ') = 1 := by
      unfold Tower.TowerData.ramp
      refine Pr.hw.one _ ?_
      rw [hNk1, show T''.tIn k =
          T.t (k - 1) from (congrFun ht'' (k - 1)).trans (hagr.times (k - 1) (by omega)).1]
      calc (1 : ℝ) ≤ T.N (k - 1) * (T.t k - T.t (k - 1)) := hSF.rampEnded
        _ ≤ T.N (k - 1) * (t₀ + δ' - T.t (k - 1)) := by gcongr; linarith
    unfold Tower.TowerData.Agrad Tower.TowerData.Theta Tower.TowerData.xi AgradOf
    rw [ite_eq_right (show ¬ k = 0 by omega),
        ite_eq_right (show ¬ (frameOf T k βnext Γ.box.Tera).k =
          0 from by change ¬ k = 0; omega), hramp,
      hgr hk, hxi, hNk, hPk, one_mul, mul_assoc]
  have hmsτ : Pin → T''.manStart (k + 1) = t₀ + δ' := fun hp ↦ by rw [hms'', hmsdef, ite_eq_left hp]
  refine ⟨T'', ⟨hagr'', by rw [hP1, hp'β]; exact hβ', by rw [hP1, hp'st]; exact hst', by linarith,
      ?_, ?_, ?_, ?_, ?_, hψC'',
    ⟨hends.2.1, hends.1, hends.2.2⟩, hkc, ?_, hkin⟩, hB'', hruns, ?_⟩
  · rw [hms'']; exact lt_of_lt_of_le (ht₀.trans_lt hτ) hms_ge
  · rw [(hgeom (T.t k) ⟨le_rfl, ht₀.trans hτ.le⟩).2.2.2]
    have h := h6'; rw [hCrun _ ⟨le_rfl, ht₀⟩] at h
    have hC : Cof (frameOf T k βnext Γ.box.Tera) 1 (f (T.t k)) =
        -Tower.TowerData.entryXOf (k + 1) := by
      have :=
        mul_left_cancel₀ hψ₀'.ne'
            (h.trans (by ring : -(Tower.TowerData.entryXOf (k + 1) * T'.psi0 (k + 1)) =
        T'.psi0 (k + 1) * -Tower.TowerData.entryXOf (k + 1)))
      exact this
    rw [hC]; ring
  · intro _ t' ht' hlt
    rw [(hgeom t' ht').2.2.2, hms''] at *
    have := hC1lt t' ht' (by rwa [hms''] at hlt)
    nlinarith [hψ₀''pos]
  · intro hle
    rw [hms''] at hle
    have hp := hPin_of hle
    rw [hmsτ hp, (hgeom (t₀ + δ') ⟨ht₀.trans hτ.le, le_rfl⟩).2.2.2, hC1eq hp]; ring
  · intro t' ht'
    have hmin : min (t₀ + δ') (T''.manStart (k + 1)) = t₀ + δ' := by
      rw [hms'']; exact min_eq_left hms_ge
    rw [hmin] at ht' ⊢
    by_cases hlt : t' < t₀
    · have hmin' : min t₀ (T'.manStart (k + 1)) = t₀ := min_eq_left hA.le
      have h := h9' t' (by rw [hmin']; exact ⟨ht'.1, hlt.le⟩)
      rw [hmin'] at h
      have h1 : HasDerivWithinAt T'.ψ (-(T'.Strue k t')) (Icc (T.t k) (t₀ + δ')) t' :=
        h.mono_of_mem_nhdsWithin (mem_nhdsWithin_iff_exists_mem_nhds_inter.2
          ⟨Iio t₀, Iio_mem_nhds hlt, fun y hy ↦ ⟨hy.2.1, le_of_lt hy.1⟩⟩)
      have hev : T''.ψ =ᶠ[𝓝[Icc (T.t k) (t₀ + δ')] t'] T'.ψ :=
        Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)) fun y hy ↦
          hψle y (le_of_lt hy)
      rw [hSold t' ⟨ht'.1, hlt.le⟩]
      exact h1.congr_of_eventuallyEq hev (hψle t' hlt.le)
    · push Not at hlt
      rw [← hFψ t' ⟨hlt, ht'.2⟩]
      exact (hψrate t' ⟨hlt, ht'.2⟩).hasDerivWithinAt
  · intro hle
    rw [hms''] at hle
    have hp := hPin_of hle
    have hmτ := hmsτ hp
    have hle1 : T''.psi0 (k + 1) ≤ 1 := by
      rw [hψ₀'', hp'def, ite_eq_left hp]; exact (hψbox _ (hballz _ ⟨hτ.le, le_rfl⟩)).2
    refine ⟨?_, ?_⟩
    · change (T''.P (k + 1)).aPrev = κ * T''.Agrad k (T''.manStart (k + 1))
      rw [hP1, hp'def, ite_eq_left hp, hmτ, hAgrad]
    · obtain ⟨pe, C, SD, hE, hC0, hpe0⟩ := local_step_repack_aux_fakeExc (T''.psi0 (k + 1))
        (Tower.TowerData.entryXOf (k + 1)) c.D hψ₀''pos hle1 (by rw [hX])
      refine ⟨T''.ψ, pe, C, SD, rfl, fun t' _ ↦ initial_partialRun_aux_hasDerivWithinAt _ _
        (by rw [hmτ]; exact subsingleton_Icc_of_ge le_rfl) _, hE, fun t' ht' ↦ ?_⟩
      rw [hmτ] at ht'
      obtain rfl : t' = t₀ + δ' := le_antisymm ht'.2 ht'.1
      have hslow : T''.slow k (t₀ + δ') = 0 := by
        unfold Tower.TowerData.slow; rw [hmτ, sub_self, mul_zero]
      rw [hslow, hC0, hpe0, add_zero, (hgeom (t₀ + δ') ⟨ht₀.trans hτ.le, le_rfl⟩).2.2.2, hC1eq hp]
      exact ⟨by ring, rfl⟩
  · by_cases hp : Pin
    · exact Or.inr (Or.inl (hmsτ hp).symm)
    · rcases hend with h | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact Or.inl h
      · exact absurd h hp
      · exact absurd h (not_le.2 hpdA)
      · exfalso
        have h1 : 1 ≤ pd.varpi * (pd.tCross - pd.manStart) := hsv
        have h2 : pd.varpi * (pd.tCross - pd.manStart) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hϖ0.le (by linarith only [h, hpdA])
        exact absurd (h1.trans h2) (by norm_num)

/-- Two runs that agree up to `t₀` after the manoeuvre has started have the same tilt size, slow
clock, `Agrad`, `frakAman`, child coefficient and wave vectors there. -/
theorem local_step_repack_man_crossed_aux_agree {κ : ℝ} {Pr : Profiles}
    (T'' T' : Tower.TowerData κ Pr)
    (k : ℕ) (t₀ : ℝ)
    (hag : Tower.RunsAgreeUpTo T'' T' k t₀) (hPk1 : T''.P (k + 1) = T'.P (k + 1))
    (hP : ∀ m, m ≤ k → T''.P m = T'.P m)
    (hbase : T''.base = T'.base) (ht : ∀ m, m ≤ k → T''.t m = T'.t m)
    (hms : T''.manStart (k + 1) = T'.manStart (k + 1))
    (hera : T'.t (k - 1) ≤ T'.t k) (hwin : T'.t k ≤ T'.manStart (k + 1))
    (hB : T'.manStart (k + 1) ≤ t₀) :
    T''.psi0 (k + 1) = T'.psi0 (k + 1) ∧
    (∀ u ∈ Icc (T'.t (k - 1)) t₀, T''.Agrad k u = T'.Agrad k u) ∧
      T''.varpiS k = T'.varpiS k ∧ T''.slow k = T'.slow k ∧ T''.ofSlow k = T'.ofSlow k ∧
      T''.frakAman k = T'.frakAman k ∧ (∀ u ∈ Icc (T'.t k) t₀, T''.childC k u = T'.childC k u) ∧
      (∀ u ∈ Icc (T'.t k) t₀, T''.xiN (k + 1) u = T'.xiN (k + 1) u ∧ T''.xiN k u = T'.xiN k u) := by
  obtain ⟨hψ, -, hkin, -⟩ := hag
  have hpsi : T''.psi0 (k + 1) = T'.psi0 (k + 1) := by unfold Tower.TowerData.psi0; rw [hPk1]
  have hN : ∀ m, m ≤ k → T''.N m = T'.N m := by
    intro m hm; unfold Tower.TowerData.N; split_ifs with h0
    · rw [hbase]
    · rw [hP m hm]
  have htIn : ∀ m, m ≤ k + 1 → T''.tIn m = T'.tIn m := fun m hm ↦ by
    unfold Tower.TowerData.tIn; exact ht (m - 1) (by omega)
  have hX : ∀ m, 1 ≤ m → m ≤ k + 1 → ∀ u ∈ Icc (T'.tIn m) t₀, T''.X m u = T'.X m u :=
    fun m hm1 hm u hu ↦ funext ((hkin m hm1 hm u (by rwa [htIn m hm])).1)
  have hRhat : ∀ m, 1 ≤ m → m ≤ k + 1 → ∀ u ∈ Icc (T'.tIn m) t₀, ∀ s ∈ Icc (T'.tIn m) t₀,
      T''.Rhat m u s = T'.Rhat m u s := fun m hm1 hm u hu s hs ↦
    ((hkin m hm1 hm u (by rwa [htIn m hm])).2 s (by rwa [htIn m hm])).2
  have hxiN : ∀ m, m ≤ k + 1 → ∀ u ∈ Icc (T'.tIn m) t₀, T''.xiN m u = T'.xiN m u := by
    intro m hm u hu
    unfold Tower.TowerData.xiN
    split_ifs with h0
    · rw [hψ u hu.2]
    · rw [hX m (by omega) hm u hu]
  have hTheta : ∀ u ∈ Icc (T'.tIn k) t₀, T''.Theta k u = T'.Theta k u := by
    intro u hu
    unfold Tower.TowerData.Theta
    split_ifs with h0
    · rw [hbase]
    · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 h0
      have hgrowth : T''.growth k u = T'.growth k u := by
        unfold Tower.TowerData.growth
        rw [htIn k (by omega), hRhat k hk (by omega) u hu (T'.tIn k) ⟨le_rfl, hu.1.trans hu.2⟩]
      unfold Tower.TowerData.ramp
      rw [hgrowth, hN (k - 1) (by omega), htIn k (by omega), hP k le_rfl]
  have hAgrad : ∀ u ∈ Icc (T'.t (k - 1)) t₀, T''.Agrad k u = T'.Agrad k u := by
    intro u hu
    unfold Tower.TowerData.Agrad Tower.TowerData.xi
    rw [hTheta u hu, hN k le_rfl, hxiN k (by omega) u hu]
  have hmsI : T'.manStart (k + 1) ∈ Icc (T'.t (k - 1)) t₀ := ⟨hera.trans hwin, hB⟩
  have hfrak : T''.frakAman k = T'.frakAman k := by
    unfold Tower.TowerData.frakAman; rw [hms, hAgrad _ hmsI]
  have hvarpi : T''.varpiS k = T'.varpiS k := by
    unfold Tower.TowerData.varpiS; rw [hpsi, hms, hAgrad _ hmsI]
  have hslow : T''.slow k = T'.slow k := by
    funext u; unfold Tower.TowerData.slow; rw [hpsi, hms, hAgrad _ hmsI]
  have hofSlow : T''.ofSlow k = T'.ofSlow k := by
    funext s; unfold Tower.TowerData.ofSlow; rw [hms, hvarpi]
  refine ⟨hpsi, hAgrad, hvarpi, hslow, hofSlow, hfrak, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · unfold Tower.TowerData.childC
    rw [hpsi, hxiN k (by omega) u ⟨hera.trans hu.1, hu.2⟩,
        hxiN (k + 1) le_rfl u ⟨by exact hu.1, hu.2⟩]
  · exact ⟨hxiN (k + 1) le_rfl u ⟨by exact hu.1, hu.2⟩, hxiN k (by omega) u ⟨hera.trans hu.1, hu.2⟩⟩

/-- `Cof F ψ₀ z = ψ₀ Cof F 1 z`. -/
theorem local_step_repack_man_crossed_aux_Cof_one (F : Frame) (ψ₀ : ℝ) (z : E F) :
    Cof F ψ₀ z = ψ₀ * Cof F 1 z := by
  unfold Cof; ring

end Tower
end Evolution
end BoussinesqBlowup
