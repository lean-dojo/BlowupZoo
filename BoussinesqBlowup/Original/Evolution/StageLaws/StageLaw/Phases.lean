/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Prod

public import BoussinesqBlowup.Original.Evolution.StageLaws.LocalStepCore

/-!
# The law of a stage on its phases

Defines the open loop law `lawO`, the slow times `slowOf` and `svOf`, the tilt profile `PsiProf`
with its partial derivatives `dPsiS` and `dPsiC`, and the law `lawU` of a stage, which glues the
four phases together. Proves that the open loop law is regular (`lawO_reg`), that the flat
over-tilt control is smooth (`flatOverTiltControl_contDiffOn`), and that `lawU` agrees with the
phase laws on their open intervals (`lawU_eq_on_phases`).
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

/-- The open loop law: the window law plus `ϖ ψ₀` times the rate of the flat step at slow time
`ϖ (t - t_man)`. -/
@[expose] def lawO (pd : PhaseData) : SteeringLaw F := fun t z J ↦
  lawW F t z J + pd.varpi * pd.psi0 * deriv flatStep (pd.varpi * (t - pd.manStart))

/-- The slow time `ϖ (t - t_man)` of the manoeuvre. -/
@[expose] def slowOf (pd : PhaseData) (t : ℝ) : ℝ := pd.varpi * (t - pd.manStart)

/-- The slow time `ϖ (t_cross - t_man)` of the crossing. -/
@[expose] def svOf (pd : PhaseData) : ℝ := pd.varpi * (pd.tCross - pd.manStart)

/-- The tilt profile of the stage in slow time `s` and coefficient `C`: `ψ₀` times the flat step
before the crossing, and `ψ₀` times the flat over-tilt control after it. -/
@[expose] def PsiProf (pd : PhaseData) (s C : ℝ) : ℝ :=
  if s ≤
    svOf pd then
    pd.psi0 * flatStep s else
        pd.psi0 * ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv pd.D (s - svOf pd) C

/-- The derivative of the tilt profile in slow time. -/
@[expose] def dPsiS (pd : PhaseData) (s C : ℝ) : ℝ := deriv (fun s' ↦ PsiProf pd s' C) s

/-- The derivative of the tilt profile in the coefficient. -/
@[expose] def dPsiC (pd : PhaseData) (s C : ℝ) : ℝ := deriv (fun C' ↦ PsiProf pd s C') C

/-- The law of a stage, which glues the four phases. It is the window law plus `ϖ` times the rate of
the tilt profile along the slow clock and through the moving clamped coefficient. -/
@[expose] def lawU (pd : PhaseData) : SteeringLaw F := fun t z J ↦
  lawW F t z J + pd.varpi *
    (dPsiS pd (slowOf pd t) (clampC F pd z) + dPsiC pd (slowOf pd t) (clampC F pd z) *
      Cdot F pd.psi0 pd.levFloor z J / pd.varpi)

/-- The open loop law is regular, with constants that are uniform over all phase data in an
admissible box. -/
theorem lawO_reg (B : PhaseBox) (hB : B.Valid) (R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ) (hR : 0 ≤ R)
    (hc : 0 < c) {RJ : ℝ}
    (hRJ : 0 ≤ RJ) :
    ∃ Lφ Mφ : ℝ, 0 ≤ Lφ ∧ 0 ≤ Mφ ∧ ∀ pd : PhaseData, pd.InBox B →
    LawReg F (lawO F pd) B.Tera R γ c r₀ RJ Lφ Mφ := by
  obtain ⟨Hb, hHbdef⟩ : ∃ Hb : ℝ, Hb = |Real.exp (-4) / flatZ| := ⟨_, rfl⟩
  have hHb0 : 0 ≤ Hb := by rw [hHbdef]; exact abs_nonneg _
  have hH : ∀ x, |deriv flatStep x| ≤ Hb := fun x ↦ by
    rw [hHbdef, abs_of_nonneg (flatStep_monotone.2 x)]
    exact (flatStep_deriv_le x).trans (le_abs_self _)
  obtain ⟨Lw, Mw, hLw, hMw, hW⟩ := lawW_reg F B.Tera R γ c r₀ hR hc hRJ
  have hHc : Continuous (deriv flatStep) := flatStep_contDiff.continuous_deriv (by simp)
  refine ⟨Lw, Mw + |B.varpiHi| * |B.psiHi| * Hb, hLw, by positivity, fun pd hpd ↦ ?_⟩
  have hϖ : |pd.varpi| ≤ |B.varpiHi| :=
    abs_le_abs hpd.varpi.2 (by linarith [hB.varpi, hpd.varpi.1, hpd.varpi.2])
  have hψ : |pd.psi0| ≤ |B.psiHi| :=
    abs_le_abs hpd.psi.2 (by linarith [hB.psi, hpd.psi.1, hpd.psi.2])
  refine ⟨?_, ?_, ?_⟩
  · have h2 : Continuous (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) ↦
        pd.varpi * pd.psi0 * deriv flatStep (pd.varpi * (w.1 - pd.manStart))) :=
      continuous_const.mul (hHc.comp (continuous_const.mul (continuous_fst.sub continuous_const)))
    exact hW.cont.add h2.continuousOn
  · intro t ht z hz J hJ
    have h1 := hW.bound t ht z hz J hJ
    have h2 : |pd.varpi * pd.psi0 * deriv flatStep (pd.varpi * (t - pd.manStart))| ≤
        |B.varpiHi| * |B.psiHi| * Hb := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul hϖ hψ (abs_nonneg _) (abs_nonneg _)) (hH _) (abs_nonneg _)
          (by positivity)
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · intro t ht z hz z' hz' J hJ J' hJ'
    have h := hW.lip t ht z hz z' hz' J hJ J' hJ'
    have heq : lawO F pd t z J - lawO F pd t z' J' = lawW F t z J - lawW F t z' J' := by cas
    rw [heq]; exact h

/-- For fixed `ψ₀` and `σv` the flat over-tilt control is smooth in hump length, slow time and
coefficient where the hump length and the coefficient do not vanish. -/
theorem flatOverTiltControl_contDiffOn (ψ₀ σv : ℝ) :
    ContDiffOn ℝ ∞ (fun w : ℝ × ℝ × ℝ ↦ flatOverTiltControl ψ₀ σv w.1 w.2.1 w.2.2)
      {w : ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ w.2.2 ≠ 0} := by
  have hD : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ × ℝ ↦ w.1) {w : ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ w.2.2 ≠ 0} :=
    contDiff_fst.contDiffOn
  have hu : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ × ℝ ↦ w.2.1) {w : ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ w.2.2 ≠ 0} :=
    (contDiff_fst.comp contDiff_snd).contDiffOn
  have hC : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ × ℝ ↦ w.2.2) {w : ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ w.2.2 ≠ 0} :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  have hS : ∀ {g : ℝ × ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ g {w : ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ w.2.2 ≠ 0} →
      ContDiffOn ℝ ∞ (fun w ↦ flatStep (g w)) {w : ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ w.2.2 ≠ 0} :=
    fun hg ↦ flatStep_contDiff.comp_contDiffOn hg
  have hb : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ × ℝ ↦ bProfile σv w.1 w.2.1)
      {w : ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ w.2.2 ≠ 0} := by
    unfold bProfile
    exact (contDiffOn_const.mul hu).mul ((contDiffOn_const.sub (hu.div hD fun w hw ↦ hw.1)).pow 2)
  have hh : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ × ℝ ↦ flatHump σv w.1 w.2.1)
      {w : ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ w.2.2 ≠ 0} := by
    unfold flatHump
    exact hb.mul (contDiffOn_const.sub (hS (((hu.sub hD).add contDiffOn_const).div_const _)))
  have hβ : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ × ℝ ↦ flatBeta ψ₀ σv w.1 w.2.1 w.2.2)
      {w : ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ w.2.2 ≠ 0} := by
    unfold flatBeta
    exact (((hC.mul contDiffOn_const).div_const _).mul
        (contDiffOn_const.sub (hS (hu.div_const _)))).add
      ((contDiffOn_const.add hh).mul (hS (hu.div_const _)))
  unfold flatOverTiltControl
  exact (contDiff_arctan.comp_contDiffOn
      ((contDiffOn_const.mul hβ).div hC fun w hw ↦ hw.2)).div_const _

/-- The partial derivatives of the flat over-tilt control in slow time, coefficient and hump length
are slices of its three-variable derivative. -/
theorem flatOverTiltControl_deriv_slices (ψ₀ σv : ℝ) {D u C : ℝ} (hD : D ≠ 0) (hC : C ≠ 0) :
    deriv (fun u' ↦ flatOverTiltControl ψ₀ σv D u' C) u =
      fderiv ℝ (fun w : ℝ × ℝ × ℝ ↦ flatOverTiltControl ψ₀ σv w.1 w.2.1 w.2.2) (D, u, C) (0, 1, 0) ∧
    deriv (fun C' ↦ flatOverTiltControl ψ₀ σv D u C') C =
      fderiv ℝ (fun w : ℝ × ℝ × ℝ ↦ flatOverTiltControl ψ₀ σv w.1 w.2.1 w.2.2) (D, u, C) (0, 0, 1) ∧
    deriv (fun D' ↦ flatOverTiltControl ψ₀ σv D' u C) D =
      fderiv ℝ (fun w : ℝ × ℝ × ℝ ↦ flatOverTiltControl ψ₀ σv w.1 w.2.1 w.2.2) (D, u, C)
        (1, 0, 0) := by
  have hΩ : IsOpen {w : ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ w.2.2 ≠ 0} :=
    (isOpen_ne_fun continuous_fst continuous_const).inter
      (isOpen_ne_fun (continuous_snd.comp continuous_snd) continuous_const)
  have hG := (flatOverTiltControl_contDiffOn ψ₀ σv).differentiableOn (by simp)
  have hw : (D, u, C) ∈ {w : ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ w.2.2 ≠ 0} := ⟨hD, hC⟩
  have hfd := (hG _ hw).differentiableAt (hΩ.mem_nhds hw) |>.hasFDerivAt
  refine ⟨?_, ?_, ?_⟩
  · have ha : HasDerivAt (fun u' : ℝ ↦ ((D, u', C) : ℝ × ℝ × ℝ)) ((0, 1, 0) : ℝ × ℝ × ℝ) u :=
      (hasDerivAt_const u D).prodMk ((hasDerivAt_id u).prodMk (hasDerivAt_const u C))
    exact (hfd.comp_hasDerivAt u ha).deriv
  · have ha : HasDerivAt (fun C' : ℝ ↦ ((D, u, C') : ℝ × ℝ × ℝ)) ((0, 0, 1) : ℝ × ℝ × ℝ) C :=
      (hasDerivAt_const C D).prodMk ((hasDerivAt_const C u).prodMk (hasDerivAt_id C))
    exact (hfd.comp_hasDerivAt C ha).deriv
  · have ha : HasDerivAt (fun D' : ℝ ↦ ((D', u, C) : ℝ × ℝ × ℝ)) ((1, 0, 0) : ℝ × ℝ × ℝ) D :=
      (hasDerivAt_id D).prodMk ((hasDerivAt_const D u).prodMk (hasDerivAt_const D C))
    exact (hfd.comp_hasDerivAt D ha).deriv

/-- The flat step is flat outside `[0, 1]`: its derivative vanishes for `s < 0` and `s > 1`. -/
theorem lawU_eq_on_phases_aux_H_deriv_zero {s : ℝ} (hs : s < 0 ∨ 1 < s) : deriv flatStep s = 0 := by
  rcases hs with hs | hs
  · have hev : flatStep =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hs) fun s' hs' ↦ flatStep_of_nonpos s' (le_of_lt hs')
    rw [hev.deriv_eq, deriv_const]
  · have hev : flatStep =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs) fun s' hs' ↦ flatStep_of_one_le s' (le_of_lt hs')
    rw [hev.deriv_eq, deriv_const]

/-- Before the crossing the tilt profile has slow derivative `ψ₀ H'(s)` and no dependence on the
coefficient. -/
theorem lawU_eq_on_phases_aux_pre (pd : PhaseData) {s : ℝ} (hs : s < svOf pd) (C : ℝ) :
    dPsiS pd s C = pd.psi0 * deriv flatStep s ∧ dPsiC pd s C = 0 := by
  constructor
  · unfold dPsiS
    have hev : (fun s' ↦ PsiProf pd s' C) =ᶠ[𝓝 s] fun s' ↦ pd.psi0 * flatStep s' :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hs) fun s' hs' ↦ by
        simp only [PsiProf, ite_eq_left (le_of_lt (show s' < svOf pd from hs'))]
    rw [hev.deriv_eq, deriv_const_mul_field]
  · unfold dPsiC
    rw [show (fun C' ↦ PsiProf pd s C') = fun _ ↦ pd.psi0 * flatStep s from
      funext fun C' ↦ by simp only [PsiProf, ite_eq_left hs.le]]
    exact deriv_const _ _

/-- After the crossing the partial derivatives of the tilt profile are `ψ₀` times those of the flat
over-tilt control at `s - sv`. -/
theorem lawU_eq_on_phases_aux_post (pd : PhaseData) {s : ℝ} (hs : svOf pd < s) (C : ℝ) :
    dPsiS pd s C = pd.psi0 * dPu pd (s - svOf pd) C ∧
    dPsiC pd s C = pd.psi0 * dPC pd (s - svOf pd) C := by
  constructor
  · unfold dPsiS dPu
    have hev : (fun s' ↦ PsiProf pd s' C) =ᶠ[𝓝 s] fun s' ↦
        pd.psi0 * ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv pd.D (s' - svOf pd) C :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs) fun s' hs' ↦ by
        simp only [PsiProf, ite_eq_right (not_le.mpr (show svOf pd < s' from hs'))]
    rw [hev.deriv_eq, deriv_const_mul_field]
    congr 1
    exact deriv_comp_sub_const (f := fun u ↦
        ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv pd.D u C)
        (a := svOf pd) (x := s)
  · unfold dPsiC dPC
    rw [show (fun C' ↦ PsiProf pd s C') = fun C' ↦
        pd.psi0 * ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv pd.D (s - svOf pd) C' from
      funext fun C' ↦ by simp only [PsiProf, ite_eq_right (not_le.mpr hs)], deriv_const_mul_field]

/-- Past the hump, `u ≥ D ≥ ReducedSystem.u0`, the flat over-tilt control is the hold control. -/
theorem lawU_eq_on_phases_aux_hold (ψ₀ σv D u C : ℝ) (hD : ReducedSystem.u0 ≤ D) (hu : D ≤ u) :
    ReducedSystem.flatOverTiltControl ψ₀ σv D u C = holdControl ψ₀ C := by
  have hu0 : 0 < ReducedSystem.u0 := by norm_num [ReducedSystem.u0]
  have h1 : flatStep (u / ReducedSystem.u0) = 1 :=
    flatStep_of_one_le _ (by rw [le_div_iff₀ hu0]; linarith)
  have h2 : flatStep ((u - D + ReducedSystem.u0) / ReducedSystem.u0) = 1 :=
    flatStep_of_one_le _ (by rw [le_div_iff₀ hu0]; linarith)
  unfold ReducedSystem.flatOverTiltControl ReducedSystem.flatBeta ReducedSystem.flatHump holdControl
  rw [h1, h2]
  ring_nf

/-- The stage law agrees with the phase laws on their open intervals: `lawW` before the manoeuvre,
`lawO` from the manoeuvre to the crossing, `lawV` during the hump and `lawH` after it. -/
theorem lawU_eq_on_phases (pd : PhaseData) (hϖ : 0 < pd.varpi) (hsv : 1 ≤ svOf pd)
    (hD : ReducedSystem.u0 ≤ pd.D) (t : ℝ) (z : E F)
    (J : Fin (F.k + 1) → (R2 →L[ℝ] R2)) :
    (t < pd.manStart → lawU F pd t z J = lawW F t z J) ∧
    (pd.manStart < t → t < pd.tCross → lawU F pd t z J = lawO F pd t z J) ∧
    (pd.tCross < t → t < pd.tCross + pd.D / pd.varpi → lawU F pd t z J = lawV F pd t z J) ∧
    (pd.tCross + pd.D / pd.varpi < t → lawU F pd t z J = lawH F pd t z J) := by
  have hu0 : 0 < ReducedSystem.u0 := by norm_num [ReducedSystem.u0]
  have hD0 : 0 < pd.D := hu0.trans_le hD
  have hϖ0 : pd.varpi ≠ 0 := hϖ.ne'
  have hs : slowOf pd t - svOf pd = pd.varpi * (t - pd.tCross) := by unfold slowOf svOf; ring
  refine ⟨fun h1 ↦ ?_, fun _ h2 ↦ ?_, fun h1 _ ↦ ?_, fun h1 ↦ ?_⟩
  · have hslt : slowOf pd t < 0 := by unfold slowOf; nlinarith
    have hsv : slowOf pd t < svOf pd := by linarith
    obtain ⟨hS, hC⟩ := lawU_eq_on_phases_aux_pre pd hsv (clampC F pd z)
    unfold lawU
    rw [hS, hC, lawU_eq_on_phases_aux_H_deriv_zero (Or.inl hslt)]
    ring
  · have hsv : slowOf pd t < svOf pd := by unfold slowOf svOf; nlinarith
    obtain ⟨hS, hC⟩ := lawU_eq_on_phases_aux_pre pd hsv (clampC F pd z)
    unfold lawU lawO
    rw [hS, hC]
    unfold slowOf
    ring
  · have hsv : svOf pd < slowOf pd t := by unfold slowOf svOf; nlinarith
    obtain ⟨hS, hC⟩ := lawU_eq_on_phases_aux_post pd hsv (clampC F pd z)
    unfold lawU lawV
    rw [hS, hC, hs]
    ring
  · have hsv : svOf pd < slowOf pd t := by
      unfold slowOf svOf; have : 0 < pd.D / pd.varpi := div_pos hD0 hϖ; nlinarith
    have huD : pd.D < pd.varpi * (t - pd.tCross) := by
      have h := mul_lt_mul_of_pos_left h1 hϖ
      rw [mul_add, mul_div_cancel₀ _ hϖ0] at h
      linarith
    obtain ⟨hS, hC⟩ := lawU_eq_on_phases_aux_post pd hsv (clampC F pd z)
    rw [hs] at hS hC
    have hPu : dPu pd (pd.varpi * (t - pd.tCross)) (clampC F pd z) = 0 := by
      unfold dPu
      have hev :
          (fun x ↦ ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv pd.D x (clampC F pd z)) =ᶠ[𝓝
            (pd.varpi * (t - pd.tCross))]
          fun _ ↦ holdControl pd.psi0 (clampC F pd z) :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds huD) fun x hx ↦
          lawU_eq_on_phases_aux_hold _ _ _ _ _ hD (le_of_lt hx)
      rw [hev.deriv_eq, deriv_const]
    have hPC : dPC pd (pd.varpi * (t - pd.tCross)) (clampC F pd z) = dHold pd (clampC F pd z) := by
      unfold dPC dHold
      congr 1
      funext x
      exact lawU_eq_on_phases_aux_hold _ _ _ _ _ hD huD.le
    have key : pd.varpi * (pd.psi0 * 0 + pd.psi0 * dHold pd (clampC F pd z) *
        Cdot F pd.psi0 pd.levFloor z J / pd.varpi) =
        pd.psi0 * dHold pd (clampC F pd z) * Cdot F pd.psi0 pd.levFloor z J := by grind
    unfold lawU lawH
    rw [hS, hC, hPu, hPC, key]

/-- At nonpositive slow times the flat over-tilt control equals `1`. -/
theorem lawU_smooth_aux_PD_nonpos (ψ₀ σv D u C : ℝ) (hψ : 0 < ψ₀) (hψ' : ψ₀ < Real.pi / 2)
    (hC : C ≠ 0) (hu : u ≤ 0) :
    ReducedSystem.flatOverTiltControl ψ₀ σv D u C = 1 := by
  have h0 : flatStep (u / ReducedSystem.u0) = 0 :=
    flatStep_of_nonpos _ (div_nonpos_of_nonpos_of_nonneg hu (by norm_num [ReducedSystem.u0]))
  unfold ReducedSystem.flatOverTiltControl ReducedSystem.flatBeta
  rw [h0]
  have h1 : ψ₀ * (C * Real.tan ψ₀ / ψ₀ * (1 - 0) + (1 + ReducedSystem.flatHump σv D u) * 0) / C =
      Real.tan ψ₀ := by
    field_simp; ring
  rw [h1, Real.arctan_tan (by linarith) hψ', div_self hψ.ne']

end Tower
end Evolution
end BoussinesqBlowup
