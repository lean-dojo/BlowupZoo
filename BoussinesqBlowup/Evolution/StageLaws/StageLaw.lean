/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Evolution.HistoryDict
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Evolution.StageLaws.StageLaw.Regularity

/-!
# The local step around the crossing

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `local_step_repack_man_atCross_aux_dPsiC_pre`: Up to the crossing the tilt profile does not depend
  on the coefficient.
* `local_step_repack_man_atCross_aux_dPsiS_pre`: Up to and at the crossing the slow derivative of
  the tilt profile is `ψ₀ H'(s)`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace Evolution
namespace Tower
open Layer ReducedSystem

/-- Up to the crossing the tilt profile does not depend on the coefficient. -/
theorem local_step_repack_man_atCross_aux_dPsiC_pre (pd : PhaseData) {s : ℝ} (hs : s ≤ svOf pd)
    (C : ℝ) : dPsiC pd s C = 0 := by
  unfold dPsiC PsiProf
  simp only [ite_eq_left hs]
  exact deriv_const C _

/-- Up to and at the crossing the slow derivative of the tilt profile is `ψ₀ H'(s)`. -/
theorem local_step_repack_man_atCross_aux_dPsiS_pre (pd : PhaseData) (hψ : 0 < pd.psi0)
    (hψ' : pd.psi0 < Real.pi / 2) (hsv : 1 ≤ svOf pd)
    (hD : pd.D ≠ 0) {s C : ℝ} (hs : s ≤ svOf pd) (hC : C ≠ 0) :
    dPsiS pd s C = pd.psi0 * deriv flatStep s := by
  unfold dPsiS
  rcases hs.lt_or_eq with hlt | heq
  · have hev : (fun s' ↦ PsiProf pd s' C) =ᶠ[𝓝 s] fun s' ↦ pd.psi0 * flatStep s' := by
      filter_upwards [Iio_mem_nhds hlt] with s' hs'
      unfold PsiProf; rw [ite_eq_left (le_of_lt hs')]
    rw [hev.deriv_eq]
    have hd : HasDerivAt flatStep (deriv flatStep s) s :=
      (flatStep_contDiff.differentiable (by simp)).differentiableAt.hasDerivAt
    exact (hd.const_mul pd.psi0).deriv
  · subst heq
    have hform : (fun s' ↦ PsiProf pd s' C) = fun s' ↦ pd.psi0 * (flatStep s' - 1) +
        pd.psi0 * flatOverTiltControl pd.psi0 pd.sigv pd.D (s' - svOf pd) C :=
      funext fun s' ↦ lawU_smooth_aux_Psi_eq pd hψ hψ' hsv hC
    rw [hform]
    have hH0 : deriv flatStep (svOf pd) = 0 := by
      rcases hsv.eq_or_lt with h1 | h1
      · rw [← h1]; have := (flatStep_iteratedDeriv_endpoints 1 le_rfl).2;
            rwa [iteratedDeriv_one] at this
      · exact Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioi_mem_nhds h1) fun y hy ↦
          (flatStep_of_one_le y (le_of_lt hy)).trans (flatStep_of_one_le (svOf pd) hsv).symm) ▸
            deriv_const (svOf pd) _
    let P : ℝ → ℝ := fun u ↦ flatOverTiltControl pd.psi0 pd.sigv pd.D u C
    have hPdiff : DifferentiableAt ℝ P 0 := by
      have hg : ContDiff ℝ ∞ (fun u : ℝ ↦ ((pd.D, u, C) : ℝ × ℝ × ℝ)) :=
        contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
      have hmem : ((pd.D, (0 : ℝ), C) : ℝ × ℝ × ℝ) ∈ {w : ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ w.2.2 ≠ 0} :=
        ⟨hD, hC⟩
      have hΩ : IsOpen {w : ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ w.2.2 ≠ 0} :=
        (isOpen_ne_fun continuous_fst continuous_const).inter
          (isOpen_ne_fun (continuous_snd.comp continuous_snd) continuous_const)
      have h :=
        ((flatOverTiltControl_contDiffOn pd.psi0 pd.sigv).contDiffAt (hΩ.mem_nhds hmem)).comp
            (0 : ℝ)
        hg.contDiffAt
      exact h.differentiableAt (by simp)
    have hP0 : deriv P 0 = 0 := by
      have h1 : HasDerivWithinAt P (deriv P 0) (Iic 0) 0 := hPdiff.hasDerivAt.hasDerivWithinAt
      have h2 : HasDerivWithinAt P 0 (Iic 0) 0 := by
        refine (hasDerivWithinAt_const (0 : ℝ) (Iic (0 : ℝ)) (1 : ℝ)).congr (fun u hu ↦ ?_) ?_
        · exact lawU_smooth_aux_PD_nonpos _ _ _ _ _ hψ hψ' hC hu
        · exact lawU_smooth_aux_PD_nonpos _ _ _ _ _ hψ hψ' hC le_rfl
      exact (uniqueDiffOn_Iic (0 : ℝ) 0 self_mem_Iic).eq_deriv _ h1 h2
    have hdH : HasDerivAt (fun s' ↦ pd.psi0 * (flatStep s' - 1))
        (pd.psi0 * deriv flatStep (svOf pd)) (svOf pd) := by
      have :=
        ((flatStep_contDiff.differentiable (by simp)).differentiableAt.hasDerivAt
            (x := svOf pd)).sub_const 1
      exact this.const_mul pd.psi0
    have hdP : HasDerivAt (fun s' ↦
        pd.psi0 * flatOverTiltControl pd.psi0 pd.sigv pd.D (s' - svOf pd) C)
        (pd.psi0 * (deriv P 0 * 1)) (svOf pd) := by
      have hP' : HasDerivAt P (deriv P 0) (svOf pd - svOf pd) := by
        rw [sub_self]; exact hPdiff.hasDerivAt
      have h := HasDerivAt.comp_sub_const (svOf pd) (svOf pd) hP'
      have h' := h.const_mul pd.psi0
      simp only [mul_one]
      exact h'
    rw [show (fun s' ↦ pd.psi0 * (flatStep s' - 1) + pd.psi0 * flatOverTiltControl pd.psi0 pd.sigv
        pd.D (s' - svOf pd) C) =
        ((fun s' ↦ pd.psi0 * (flatStep s' - 1)) + fun s' ↦
          pd.psi0 * flatOverTiltControl pd.psi0 pd.sigv pd.D (s' - svOf pd) C) from rfl,
      (hdH.add hdP).deriv, hP0, hH0]; ring

end Tower
end Evolution
end BoussinesqBlowup
