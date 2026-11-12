/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Prod

public import BoussinesqBlowup.Evolution.StageLaws.LocalStepCore

/-!
# The law of a stage on its phases

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `slowOf`: The slow time `ϖ (t - t_man)` of the manoeuvre.
* `svOf`: The slow time `ϖ (t_cross - t_man)` of the crossing.
* `PsiProf`: The tilt profile of the stage in slow time `s` and coefficient `C`: `ψ₀` times the flat
  step before the crossing, and `ψ₀` times the flat over-tilt control after it.
* `dPsiS`: The derivative of the tilt profile in slow time.
* `dPsiC`: The derivative of the tilt profile in the coefficient.
* `flatOverTiltControl_contDiffOn`: For fixed `ψ₀` and `σv` the flat over-tilt control is smooth in
  hump length, slow time and coefficient where the hump length and the coefficient do not vanish.
* `flatOverTiltControl_deriv_slices`: The partial derivatives of the flat over-tilt control in slow
  time, coefficient and hump length are slices of its three-variable derivative.
* `lawU_eq_on_phases_aux_H_deriv_zero`: The flat step is flat outside `[0, 1]`: its derivative
  vanishes for `s < 0` and `s > 1`.
* `lawU_eq_on_phases_aux_pre`: Before the crossing the tilt profile has slow derivative `ψ₀ H'(s)`
  and no dependence on the coefficient.
* `lawU_eq_on_phases_aux_post`: After the crossing the partial derivatives of the tilt profile are
  `ψ₀` times those of the flat over-tilt control at `s - sv`.
* `lawU_eq_on_phases_aux_hold`: Past the hump, `u ≥ D ≥ ReducedSystem.u0`, the flat over-tilt
  control is the hold control.
* `lawU_smooth_aux_PD_nonpos`: At nonpositive slow times the flat over-tilt control equals `1`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Evolution
namespace Tower

open Layer ReducedSystem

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
