/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.SolutionConstruction.FanRing.ErrGBase.ControlRows

/-!
# The package of the slow fan step

The package of the slow step (`fan_step_slow_ring_s_unq_4_aux_p3c_package`): weighted rows of the
schedule derivatives `Ps` and `PC` of the stage law in terms of the rows of the child coefficient.
During the over-tilt the realized control is the flat over-tilt control, and its derivatives in `u`
and `c` along the child coefficient are smooth. The base rows of the swirl error are in
`EulerBlowup.SolutionConstruction.FanRing.ErrGBase.BaseRows`, and the rows of the derivatives
of the control in `EulerBlowup.SolutionConstruction.FanRing.ErrGBase.ControlRows`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace SolutionConstruction
open BoussinesqBlowup.Layer BoussinesqBlowup.Tower BoussinesqBlowup.SolutionConstruction
    EulerBlowup.Ring.Tower
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {pde : Tower.PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {b : Tower.RingBaseParams g}

/-- Iterated derivatives of `p (ϖ (t - ms))` are `ϖ^n` times those of `p`. -/
private theorem fan_step_slow_ring_s_unq_4_aux_p3c_pk_affine (ϖ ms a b α β : ℝ)
    (hϖ : 0 < ϖ) (hab : a < b)
    (hα : α = ϖ * (a - ms)) (hβ : β = ϖ * (b - ms)) :
    ∀ (n : ℕ) (p : ℝ → ℝ), ContDiffOn ℝ ∞ p (Icc α β) → ∀ t ∈ Icc a b,
      iteratedDerivWithin n (fun t' ↦ p (ϖ * (t' - ms))) (Icc a b) t =
        ϖ ^ n * iteratedDerivWithin n p (Icc α β) (ϖ * (t - ms)) := by
  have hαβ : α < β := by rw [hα, hβ]; exact mul_lt_mul_of_pos_left (by linarith) hϖ
  have hmap : MapsTo (fun t' ↦ ϖ * (t' - ms)) (Icc a b) (Icc α β) := fun u hu ↦
    ⟨by rw [hα]; exact mul_le_mul_of_nonneg_left (by linarith [hu.1]) hϖ.le,
     by rw [hβ]; exact mul_le_mul_of_nonneg_left (by linarith [hu.2]) hϖ.le⟩
  have hU := uniqueDiffOn_Icc hab
  have hUS := uniqueDiffOn_Icc hαβ
  have haffsm : ContDiff ℝ ∞ (fun t' : ℝ ↦ ϖ * (t' - ms)) :=
    contDiff_const.mul (contDiff_id.sub contDiff_const)
  intro n
  induction n with
  | zero => intro p _ t _; simp
  | succ n ih =>
    intro p hp t ht
    have hder : EqOn (derivWithin (fun t' ↦ p (ϖ * (t' - ms))) (Icc a b))
        (fun u ↦ ϖ * derivWithin p (Icc α β) (ϖ * (u - ms))) (Icc a b) := by
      intro u hu
      have hpd : DifferentiableWithinAt ℝ p (Icc α β) (ϖ * (u - ms)) :=
        (hp.differentiableOn (by simp)) _ (hmap hu)
      have haff : HasDerivWithinAt (fun t' : ℝ ↦ ϖ * (t' - ms)) ϖ (Icc a b) u := by cas
      have hcomp : HasDerivWithinAt (fun t' ↦ p (ϖ * (t' - ms)))
          (derivWithin p (Icc α β) (ϖ * (u - ms)) * ϖ)
          (Icc a b) u := hpd.hasDerivWithinAt.comp u haff hmap
      change derivWithin (fun t' ↦ p (ϖ * (t' - ms))) (Icc a b) u =
          ϖ * derivWithin p (Icc α β) (ϖ * (u - ms))
      rw [hcomp.derivWithin (hU u hu)]; ring
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hder ht]
    have hp' : ContDiffOn ℝ ∞ (derivWithin p (Icc α β)) (Icc α β) :=
      ((contDiffOn_infty_iff_derivWithin hUS).1 hp).2
    have hin : ContDiffOn ℝ ∞ (fun t' ↦ derivWithin p (Icc α β) (ϖ * (t' - ms))) (Icc a b) :=
      hp'.comp haffsm.contDiffOn hmap
    rw [iteratedDerivWithin_const_mul ht hU ϖ
        ((hin.of_le (by exact_mod_cast le_top)).contDiffWithinAt ht),
      ih _ hp' t ht, iteratedDerivWithin_succ', pow_succ]
    ring

/-- A bound on iterated derivatives within `[α, β]` on the open interval extends to the closed
one. -/
private theorem fan_step_slow_ring_s_unq_4_aux_p3c_pk_closure (g : ℝ → ℝ) {α β M : ℝ} (hαβ : α < β)
    (hg : ContDiffOn ℝ ∞ g (Icc α β))
    (i : ℕ) (h : ∀ x ∈ Ioo α β, |iteratedDerivWithin i g (Icc α β) x| ≤ M) :
    ∀ x ∈ Icc α β, |iteratedDerivWithin i g (Icc α β) x| ≤ M :=
  Tower.chain_drive_classfacts_aux_closure (iteratedDerivWithin i g (Icc α β)) α β M hαβ
    (hg.continuousOn_iteratedDerivWithin (by exact_mod_cast le_top) (uniqueDiffOn_Icc hαβ)) h

/-- During the over-tilt the realized control is the flat over-tilt control. -/
private theorem fan_step_slow_ring_s_unq_4_aux_p3c_pk_fRC_ot (ψ₀ σv D sv : ℝ)
    (C : ℝ → ℝ) (hψ : 0 < ψ₀)
    (hψ1 : ψ₀ ≤ 1 / 100)
    (hsv1 : 1 ≤ sv) {s : ℝ} (hs : s ∈ Icc sv (sv + D)) (hc : C s ≠ 0) :
    ReducedSystem.flatRealizedControl ψ₀ σv D sv C s =
      ReducedSystem.flatOverTiltControl ψ₀ σv D (s - sv) (C s) := by
  unfold ReducedSystem.flatRealizedControl
  by_cases hle : s ≤ sv
  · have hseq : s = sv := le_antisymm hle hs.1
    rw [ite_eq_left hle, hseq, sub_self]
    unfold flatControl ReducedSystem.flatOverTiltControl ReducedSystem.flatBeta
    rw [ReducedSystem.flatStep_of_one_le sv hsv1, zero_div,
        ReducedSystem.flatStep_of_nonpos 0 le_rfl]
    have hπ : ψ₀ < Real.pi / 2 := by linarith [Real.pi_gt_three]
    have e : ψ₀ * (C sv * Real.tan ψ₀ / ψ₀ * (1 - 0) +
        (1 + ReducedSystem.flatHump σv D 0) * 0) / C sv =
        Real.tan ψ₀ := by
      grind
    rw [e, Real.arctan_tan (by linarith) hπ, div_self hψ.ne']
  · rw [ite_eq_right hle, ite_eq_left hs.2]

/-- The time derivative of `ψ₀ flatOverTiltControl` along the child coefficient. -/
private theorem fan_step_slow_ring_s_unq_4_aux_p3c_pk_hasDeriv_ot (ψ₀ σv D sv ϖ ms : ℝ) (C : ℝ → ℝ)
    (S : Set ℝ) (t dC : ℝ)
    (hψ : 0 < ψ₀) (hc : C t ≠ 0) (hC : HasDerivWithinAt C dC S t) :
    HasDerivWithinAt (fun t' ↦
      ψ₀ * ReducedSystem.flatOverTiltControl ψ₀ σv D (ϖ * (t' - ms) - sv) (C t'))
      (ψ₀ * ϖ * deriv (fun u ↦ ReducedSystem.flatOverTiltControl ψ₀ σv D u (C t))
        (ϖ * (t - ms) - sv) +
        ψ₀ * deriv (fun c ↦ ReducedSystem.flatOverTiltControl ψ₀ σv D (ϖ * (t - ms) - sv) c)
          (C t) * dC) S t := by
  set A₁ : ℝ → ℝ := fun u ↦ Real.tan ψ₀ / ψ₀ * (1 - flatStep (u / ReducedSystem.u0)) with hA₁
  set B₁ : ℝ → ℝ := fun u ↦
      (1 + ReducedSystem.flatHump σv D u) * flatStep (u / ReducedSystem.u0) with hB₁
  have hβf : ∀ u c, ReducedSystem.flatBeta ψ₀ σv D u c = c * A₁ u + B₁ u := fun u c ↦ by
    simp only [hA₁, hB₁]; unfold ReducedSystem.flatBeta; ring
  have hHd : Differentiable ℝ flatStep := ReducedSystem.flatStep_contDiff.differentiable (by simp)
  have hA₁d : Differentiable ℝ A₁ := by fun_prop
  have hhump : Differentiable ℝ (fun u ↦ ReducedSystem.flatHump σv D u) := by
    have e : (fun u ↦ ReducedSystem.flatHump σv D u) = fun u ↦
        (σv * u * (1 - u / D) ^ 2) *
          (1 - flatStep ((u - D + ReducedSystem.u0) / ReducedSystem.u0)) := by
      rfl
    rw [e]
    exact (((differentiable_const _).mul differentiable_id).mul
        (((differentiable_const _).sub (differentiable_id.div_const _)).pow 2)).mul
      ((differentiable_const _).sub
        (hHd.comp (((differentiable_id.sub_const _).add_const _).div_const _)))
  have hB₁d : Differentiable ℝ B₁ := by fun_prop
  set U : ℝ → ℝ := fun t' ↦ ϖ * (t' - ms) - sv
  have hUd : HasDerivWithinAt U ϖ S t := by cas
  have hβu : deriv (fun u ↦ ReducedSystem.flatBeta ψ₀ σv D u (C t)) (U t) = C t * deriv A₁ (U t) +
      deriv B₁ (U t) := by
    have e : (fun u ↦ ReducedSystem.flatBeta ψ₀ σv D u (C t)) = fun u ↦ C t * A₁ u + B₁ u := by
      funext u; exact hβf u (C t)
    rw [e]
    exact ((((hA₁d _).hasDerivAt).const_mul (C t)).add (hB₁d _).hasDerivAt).deriv
  have hdu := fan_step_slow_ring_s_unq_4_aux_p3c_du_ot_eq ψ₀ σv D (U t) (C t) hψ hc
  have hdc := fan_step_slow_ring_s_unq_4_aux_p3c_dc_ot_eq ψ₀ σv D (U t) (C t) hψ hc
  have hβt : HasDerivWithinAt (fun t' ↦ ReducedSystem.flatBeta ψ₀ σv D (U t') (C t'))
      (dC * A₁ (U t) + C t * (deriv A₁ (U t) * ϖ) + deriv B₁ (U t) * ϖ) S t := by
    have e : (fun t' ↦ ReducedSystem.flatBeta ψ₀ σv D (U t') (C t')) = fun t' ↦
        C t' * A₁ (U t') + B₁ (U t') := by
      grind
    rw [e]
    exact (hC.mul (((hA₁d _).hasDerivAt).comp_hasDerivWithinAt t hUd)).add
        (((hB₁d _).hasDerivAt).comp_hasDerivWithinAt t hUd)
  have hq : HasDerivWithinAt (fun t' ↦ ψ₀ * ReducedSystem.flatBeta ψ₀ σv D (U t') (C t') / C t')
      (((ψ₀ * (dC * A₁ (U t) + C t * (deriv A₁ (U t) * ϖ) + deriv B₁ (U t) * ϖ)) * C t -
        ψ₀ * ReducedSystem.flatBeta ψ₀ σv D (U t) (C t) * dC) / C t ^
          2) S t := (hβt.const_mul ψ₀).div hC hc
  have hF : HasDerivWithinAt (fun t' ↦
      ψ₀ * ReducedSystem.flatOverTiltControl ψ₀ σv D (U t') (C t')) _ S t :=
    (hq.arctan.div_const ψ₀).const_mul ψ₀
  have eU : (fun t' ↦ ψ₀ * ReducedSystem.flatOverTiltControl ψ₀ σv D (ϖ * (t' - ms) - sv) (C t')) =
      fun t' ↦ ψ₀ * ReducedSystem.flatOverTiltControl ψ₀ σv D (U t') (C t') := rfl
  rw [eU, show ϖ * (t - ms) - sv = U t from rfl, hdu, hdc, hβu]
  refine hF.congr_deriv ?_
  rw [hβf (U t) (C t)]
  simp only [hB₁]
  field_simp
  ring

/-- The time derivative of `ψ₀ flatStep (ϖ (t - ms))`. -/
private theorem fan_step_slow_ring_s_unq_4_aux_p3c_pk_hasDeriv_ramp (ψ₀ ϖ ms : ℝ)
    (S : Set ℝ) (t : ℝ) :
    HasDerivWithinAt (fun t' ↦ ψ₀ * flatStep (ϖ * (t' - ms)))
      (ψ₀ * ϖ * deriv flatStep (ϖ * (t - ms))) S t := by
  have hHd : Differentiable ℝ flatStep := ReducedSystem.flatStep_contDiff.differentiable (by simp)
  have hU : HasDerivWithinAt (fun t' : ℝ ↦ ϖ * (t' - ms)) ϖ S t := by cas
  have h := (((hHd _).hasDerivAt).comp_hasDerivWithinAt t hU).const_mul ψ₀
  refine h.congr_deriv ?_
  ring

/-- The `u` derivative of the over-tilt control along the child coefficient is smooth. -/
private theorem fan_step_slow_ring_s_unq_4_aux_p3c_pk_gu_smooth (ψ₀ σv D sv : ℝ) (C : ℝ → ℝ)
    (S : Set ℝ) (hψ : 0 < ψ₀)
    (hC : ContDiffOn ℝ ∞ C S) (hpos : ∀ s ∈ S, C s ≠ 0) :
    ContDiffOn ℝ ∞ (fun s ↦ deriv (fun u ↦
      ReducedSystem.flatOverTiltControl ψ₀ σv D u (C s)) (s - sv)) S := by
  set A₁ : ℝ → ℝ := fun u ↦ Real.tan ψ₀ / ψ₀ * (1 - flatStep (u / ReducedSystem.u0)) with hA₁
  set B₁ : ℝ → ℝ := fun u ↦
      (1 + ReducedSystem.flatHump σv D u) * flatStep (u / ReducedSystem.u0) with hB₁
  have hβf : ∀ u c, ReducedSystem.flatBeta ψ₀ σv D u c = c * A₁ u + B₁ u := fun u c ↦ by
    simp only [hA₁, hB₁]; unfold ReducedSystem.flatBeta; ring
  have hH : ContDiff ℝ ∞ flatStep := ReducedSystem.flatStep_contDiff
  have hA₁s : ContDiff ℝ ∞ A₁ := by fun_prop
  have hhump : ContDiff ℝ ∞ (fun u ↦ ReducedSystem.flatHump σv D u) := by
    have e : (fun u ↦ ReducedSystem.flatHump σv D u) = fun u ↦
        (σv * u * (1 - u / D) ^ 2) *
          (1 - flatStep ((u - D + ReducedSystem.u0) / ReducedSystem.u0)) := by
      rfl
    rw [e]
    exact ((contDiff_const.mul contDiff_id).mul
        ((contDiff_const.sub (contDiff_id.div_const _)).pow 2)).mul
      (contDiff_const.sub (hH.comp
        (((contDiff_id.sub contDiff_const).add contDiff_const).div_const _)))
  have hB₁s : ContDiff ℝ ∞ B₁ := by fun_prop
  have hdA : ContDiff ℝ ∞ (deriv A₁) := by have h := hA₁s.iterate_deriv 1; simpa using h
  have hdB : ContDiff ℝ ∞ (deriv B₁) := by have h := hB₁s.iterate_deriv 1; simpa using h
  have hsub : ContDiff ℝ ∞ (fun s : ℝ ↦ s - sv) := contDiff_id.sub contDiff_const
  have hβu : ∀ s, deriv (fun u ↦ ReducedSystem.flatBeta ψ₀ σv D u (C s)) (s - sv) =
      C s * deriv A₁ (s - sv) +
      deriv B₁ (s - sv) := by
    intro s
    have e : (fun u ↦ ReducedSystem.flatBeta ψ₀ σv D u (C s)) = fun u ↦ C s * A₁ u + B₁ u := by
      funext u; exact hβf u (C s)
    rw [e]
    exact (((((hA₁s.differentiable (by simp)) _).hasDerivAt).const_mul (C s)).add
        ((hB₁s.differentiable (by simp)) _).hasDerivAt).deriv
  have hexpl : ContDiffOn ℝ ∞ (fun s ↦ (C s * deriv A₁ (s - sv) + deriv B₁ (s - sv)) /
      (C s * (1 + (ψ₀ * (C s * A₁ (s - sv) + B₁ (s - sv)) / C s) ^ 2))) S := by
    refine ((hC.mul (hdA.comp hsub).contDiffOn).add (hdB.comp hsub).contDiffOn).div
      (hC.mul (contDiffOn_const.add
        (((contDiffOn_const.mul ((hC.mul (hA₁s.comp hsub).contDiffOn).add
        (hB₁s.comp hsub).contDiffOn)).div hC hpos).pow 2))) ?_
    intro s hs
    exact mul_ne_zero (hpos s hs) (by positivity)
  refine hexpl.congr fun s hs ↦ ?_
  rw [fan_step_slow_ring_s_unq_4_aux_p3c_du_ot_eq ψ₀ σv D (s - sv) (C s) hψ (hpos s hs), hβu, hβf]

/-- The `c` derivative of the over-tilt control along the child coefficient is smooth. -/
private theorem fan_step_slow_ring_s_unq_4_aux_p3c_pk_gc_smooth (ψ₀ σv D sv : ℝ) (C : ℝ → ℝ)
    (S : Set ℝ) (hψ : 0 < ψ₀)
    (hC : ContDiffOn ℝ ∞ C S) (hpos : ∀ s ∈ S, C s ≠ 0) :
    ContDiffOn ℝ ∞ (fun s ↦ deriv (fun c ↦
      ReducedSystem.flatOverTiltControl ψ₀ σv D (s - sv) c) (C s)) S := by
  have hH : ContDiff ℝ ∞ flatStep := ReducedSystem.flatStep_contDiff
  have hhump : ContDiff ℝ ∞ (fun u ↦ ReducedSystem.flatHump σv D u) := by
    have e : (fun u ↦ ReducedSystem.flatHump σv D u) = fun u ↦
        (σv * u * (1 - u / D) ^ 2) *
          (1 - flatStep ((u - D + ReducedSystem.u0) / ReducedSystem.u0)) := by
      rfl
    rw [e]
    exact ((contDiff_const.mul contDiff_id).mul
        ((contDiff_const.sub (contDiff_id.div_const _)).pow 2)).mul
      (contDiff_const.sub (hH.comp
        (((contDiff_id.sub contDiff_const).add contDiff_const).div_const _)))
  have hβs : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ ReducedSystem.flatBeta ψ₀ σv D p.1 p.2) := by
    have e : (fun p : ℝ × ℝ ↦ ReducedSystem.flatBeta ψ₀ σv D p.1 p.2) =
        fun p : ℝ × ℝ ↦ (p.2 * Real.tan ψ₀ / ψ₀) * (1 - flatStep (p.1 / ReducedSystem.u0)) +
          (1 + ReducedSystem.flatHump σv D p.1) * flatStep (p.1 / ReducedSystem.u0) := by
      rfl
    rw [e]
    exact (((contDiff_snd.mul contDiff_const).div_const _).mul
        (contDiff_const.sub (hH.comp (contDiff_fst.div_const _)))).add
      ((contDiff_const.add (hhump.comp contDiff_fst)).mul (hH.comp (contDiff_fst.div_const _)))
  have hsub : ContDiff ℝ ∞ (fun s : ℝ ↦ s - sv) := contDiff_id.sub contDiff_const
  have hpair : ContDiffOn ℝ ∞ (fun s ↦ (s - sv, C s)) S := hsub.contDiffOn.prodMk hC
  have hβC : ContDiffOn ℝ ∞ (fun s ↦ ReducedSystem.flatBeta ψ₀ σv D (s - sv) (C s)) S :=
    hβs.comp_contDiffOn hpair
  have hexpl : ContDiffOn ℝ ∞ (fun s ↦
      -((1 + ReducedSystem.flatHump σv D (s - sv)) * flatStep ((s - sv) / ReducedSystem.u0)) /
      (C s ^ 2 * (1 + (ψ₀ * ReducedSystem.flatBeta ψ₀ σv D (s - sv) (C s) / C s) ^ 2))) S := by
    refine (((contDiffOn_const.add (hhump.comp hsub).contDiffOn).mul
        (hH.comp (hsub.div_const _)).contDiffOn).neg).div
      ((hC.pow 2).mul (contDiffOn_const.add (((contDiffOn_const.mul hβC).div hC hpos).pow 2))) ?_
    intro s hs
    exact mul_ne_zero (pow_ne_zero 2 (hpos s hs)) (by positivity)
  refine hexpl.congr fun s hs ↦ ?_
  exact fan_step_slow_ring_s_unq_4_aux_p3c_dc_ot_eq ψ₀ σv D (s - sv) (C s) hψ (hpos s hs)

/-- The package of the slow step: weighted rows of the schedule derivatives `Ps` and `PC` of the
stage law in terms of the rows of the child coefficient. -/
theorem fan_step_slow_ring_s_unq_4_aux_p3c_package (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (a : ℕ) (hfan : FanBoundsR T a) :
    ∃ KP KC : ℕ → ℝ → ℝ, ∀ k, 1 ≤ k → ∀ b', T.pl.manStart (k + 1) < b' → b' < T.pl.t (k + 1) →
      ∀ ψref : ℝ → ℝ, ψref (T.pl.manStart (k + 1)) = T.pl.ψ (T.pl.manStart (k + 1)) →
      (∀ t' ∈ Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1)),
        HasDerivWithinAt ψref (-(T.StrueR k t'))
          (Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1))) t') →
      Tower.flatScheme.IsExcursion (T.pl.psi0 (k + 1)) (T.pl.Dsel k)
        (fun s ↦ T.pl.ψ (T.pl.ofSlow k s) - ψref (T.pl.ofSlow k s))
        (fun s ↦ T.pl.childC k (T.pl.ofSlow k s)) (T.pl.slow k (T.pl.t (k + 1))) →
      ∃ c₁ c₂ : ℝ, T.pl.manStart (k + 1) < c₁ ∧ c₁ ≤ c₂ ∧
        ∀ a₁ b₁ : ℝ, T.pl.manStart (k + 1) ≤ a₁ → a₁ < b₁ → b₁ ≤ b' →
          (b₁ ≤ c₁ ∨ (c₁ ≤ a₁ ∧ b₁ ≤ c₂) ∨ c₂ ≤ a₁) →
          ∃ Ps PC : ℝ → ℝ, ContDiffOn ℝ ∞ Ps (Icc a₁ b₁) ∧ ContDiffOn ℝ ∞ PC (Icc a₁ b₁) ∧
            (∀ t ∈ Icc a₁ b₁, ∀ dC : ℝ, HasDerivWithinAt (T.pl.childC k) dC (Icc a₁ b₁) t →
              HasDerivWithinAt (fun t' ↦ T.pl.ψ t' - ψref t') (Ps t + PC t * dC) (Icc a₁ b₁) t) ∧
            (∀ t ∈ Icc a₁ b₁, |PC t| ≤ 100 * T.pl.psi0 (k + 1)) ∧
            (∀ m ≤ a + 1, ∀ F, 7 ≤ F →
              Kit.Weight.Bdd F (fun i ↦ T.pl.varpiS k ^ i) m (T.pl.childC k) (Icc a₁ b₁) →
              Kit.Weight.Bdd (KP m F * T.pl.psi0 (k + 1)) (fun i ↦ T.pl.varpiS k ^ (i + 1)) m
                Ps (Icc a₁ b₁)) ∧
            (∀ m ≤ a + 1, ∀ F, 7 ≤ F →
              Kit.Weight.Bdd F (fun i ↦ T.pl.varpiS k ^ i) m (T.pl.childC k) (Icc a₁ b₁) →
              Kit.Weight.Bdd (KC m F * T.pl.psi0 (k + 1)) (fun i ↦ T.pl.varpiS k ^ i) m PC
                (Icc a₁ b₁)) := by
  have hdu := fun m : ℕ ↦ fan_step_slow_ring_s_unq_4_aux_p3c_rows_du m (-3.31) 3.31 1.47 1.60
      (99 / 100) 7 (by norm_num) (by norm_num)
  choose Kdu hKdu0 hKdu using hdu
  have hdcr := fun m : ℕ ↦ fan_step_slow_ring_s_unq_4_aux_p3c_rows_dc m (-3.31) 3.31 1.47 1.60
      (99 / 100) 7 (by norm_num) (by norm_num)
  choose Kdc hKdc0 hKdc using hdcr
  have hdf := fun m : ℕ ↦ fan_step_slow_ring_s_unq_4_aux_p3c_du_dflat m
  choose Mf hMf0 hMf using hdf
  refine ⟨fun m F ↦ Mf m + Kdu m * (1 + F) ^ m, fun m F ↦ Kdc m * (1 + F) ^ m, ?_⟩
  intro k hk b' hmsb' hb't ψref hψref0 href hexc
  obtain ⟨-, -, hpos, -⟩ := SolutionConstruction.fan_currency NStar T.pl hT.toCore
  have hψ0 : 0 < T.pl.psi0 (k + 1) := (hpos k).1
  have hϖ : 0 < T.pl.varpiS k := (hpos k).2.1
  have hψ1 : T.pl.psi0 (k + 1) ≤ 1 / 100 := fanBridge_psi0_le_one NStar Cr Cg K hK χ₀ hχ η T hT k
  obtain ⟨hDselk, hrunk⟩ := hT.run k hk
  have htkms : T.pl.t k < T.pl.manStart (k + 1) := hrunk.tD_gt.1
  have hslow : ∀ u, T.pl.slow k u = T.pl.varpiS k * (u - T.pl.manStart (k + 1)) := fun u ↦ by rfl
  have hofslow : ∀ s, T.pl.ofSlow k s = T.pl.manStart (k + 1) + s / T.pl.varpiS k := fun s ↦ rfl
  have hinv1 : ∀ u, T.pl.ofSlow k (T.pl.slow k u) = u := fun u ↦ by grind
  have hinv2 : ∀ s, T.pl.slow k (T.pl.ofSlow k s) = s := fun s ↦ by grind
  have hexc' := hexc
  dsimp only [Tower.flatScheme] at hexc'
  obtain ⟨sv, σv, hsv0, -, hat, hσ, hpe, hSD⟩ := hexc'
  have hDbox : T.pl.Dsel k ∈ Icc (1.47 : ℝ) 1.60 := (hT.parks k hk).2
  have hsvS : sv < T.pl.slow k (T.pl.t (k + 1)) := by rw [hSD]; linarith [hDbox.1]
  obtain ⟨hsv1, hσv⟩ := fan_step_slow_ring_s_unq_4_aux_p3c_sigmav_tower NStar Cr Cg hT k hk hψ0 hψ1
      sv σv hsv0 hsvS hat hσ
  have hσbox : σv ∈ Icc (-3.31 : ℝ) 3.31 := abs_le.1 hσv
  have hsplit : ∀ u ∈ Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1)), T.pl.ψ u - ψref u =
      T.pl.psi0 (k + 1) * ReducedSystem.flatRealizedControl (T.pl.psi0 (k + 1)) σv (T.pl.Dsel k) sv
        (fun s ↦ T.pl.childC k (T.pl.ofSlow k s)) (T.pl.slow k u) := by
    intro u hu
    have hs0 : 0 ≤ T.pl.slow k u := by rw [hslow]; exact mul_nonneg hϖ.le (by linarith [hu.1])
    have h := hpe (T.pl.slow k u) hs0
    simp only [hinv1] at h
    exact h
  obtain ⟨-, -, -, htan99⟩ := lever_excursion_rows_aux_tan (T.pl.psi0 (k + 1)) hψ0.le hψ1
  have htanpos : 0 < Real.tan (T.pl.psi0 (k + 1)) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hψ0 (by linarith [Real.pi_gt_three])
  have hfloor : (99 / 100 : ℝ) ≤ T.pl.psi0 (k + 1) / Real.tan (T.pl.psi0 (k + 1)) := by
    rw [le_div_iff₀ htanpos]; exact htan99
  have hCrange : ∀ s, sv ≤ s → s < T.pl.slow k (T.pl.t (k + 1)) →
      T.pl.childC k (T.pl.ofSlow k s) ∈ Icc (99 / 100 : ℝ) 7 := by
    intro s hsv hs
    have hs0' : 0 ≤ s := hsv0.le.trans hsv
    have h2 : s / T.pl.varpiS k < T.pl.t (k + 1) - T.pl.manStart (k + 1) := by
      rw [div_lt_iff₀ hϖ]; rw [hslow] at hs; linarith
    have hs3 : 0 ≤ s / T.pl.varpiS k := div_nonneg hs0' hϖ.le
    have hu : T.pl.ofSlow k s ∈ T.pl.I k := ⟨by rw [hofslow]; linarith, by rw [hofslow]; linarith⟩
    have hmsu : T.pl.manStart (k + 1) ≤ T.pl.ofSlow k s := by rw [hofslow]; linarith
    have hd := hT.drive k (T.pl.ofSlow k s) hu
    have hfl := hd.2.2.1 hmsu ⟨sv, ⟨hsv0.le, by rw [hinv2]; exact hsv⟩, hat⟩
    exact ⟨hfloor.trans hfl, hd.2.2.2.2.1 hmsu⟩
  refine ⟨T.pl.ofSlow k sv, T.pl.t (k + 1), by rw [hofslow]; linarith [div_pos hsv0 hϖ], ?_, ?_⟩
  · have h := hinv1 (T.pl.t (k + 1))
    rw [hSD, hofslow] at h
    rw [hofslow, ← h]
    have : sv / T.pl.varpiS k ≤ (sv + T.pl.Dsel k) / T.pl.varpiS k :=
      div_le_div_of_nonneg_right (by linarith [hDbox.1]) hϖ.le
    linarith
  intro a₁ b₁ ha₁ hab hb₁ hcase
  set ψ₀ := T.pl.psi0 (k + 1)
  set ϖ := T.pl.varpiS k
  set ms := T.pl.manStart (k + 1)
  set D := T.pl.Dsel k
  set Cs : ℝ → ℝ := fun s ↦ T.pl.childC k (T.pl.ofSlow k s) with hCsdef
  set α := T.pl.slow k a₁
  set β := T.pl.slow k b₁
  have hα : α = ϖ * (a₁ - ms) := hslow a₁
  have hβ : β = ϖ * (b₁ - ms) := hslow b₁
  have hα0 : 0 ≤ α := by rw [hα]; exact mul_nonneg hϖ.le (by linarith)
  have hαβ : α < β := by rw [hα, hβ]; exact mul_lt_mul_of_pos_left (by linarith) hϖ
  have hβS : β < sv + D := by
    rw [← hSD, hβ, hslow]; exact mul_lt_mul_of_pos_left (by linarith) hϖ
  have hIsub : Icc α β ⊆ Icc 0 (T.pl.slow k (T.pl.t (k + 1))) :=
    fun s hs ↦ ⟨hα0.trans hs.1, by rw [hSD]; exact hs.2.trans hβS.le⟩
  have hCs_sm : ContDiffOn ℝ ∞ Cs (Icc α β) := (hfan.childC_smooth k).mono hIsub
  have hCeq : ∀ t, T.pl.childC k t = Cs (ϖ * (t - ms)) := fun t ↦ by
    simp only [hCsdef]; rw [← hslow, hinv1]
  have hab_sub : Icc a₁ b₁ ⊆ Icc ms (T.pl.t (k + 1)) := Icc_subset_Icc ha₁ (hb₁.trans hb't.le)
  have hslow_mem : ∀ t ∈ Icc a₁ b₁, ϖ * (t - ms) ∈ Icc α β := fun t ht ↦
    ⟨by rw [hα]; exact mul_le_mul_of_nonneg_left (by linarith [ht.1]) hϖ.le,
     by rw [hβ]; exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) hϖ.le⟩
  have hU := uniqueDiffOn_Icc hab
  have hdc : ContDiff ℝ ∞ (deriv flatStep) := by
    have h := ReducedSystem.flatStep_contDiff.iterate_deriv 1; simpa using h
  have haffsm : ContDiff ℝ ∞ (fun t' : ℝ ↦ ϖ * (t' - ms)) :=
    contDiff_const.mul (contDiff_id.sub contDiff_const)
  have hCrows : ∀ m F, 7 ≤ F → Kit.Weight.Bdd F (fun i ↦ ϖ ^ i) m (T.pl.childC k) (Icc a₁ b₁) →
      ∀ i, 1 ≤ i → i ≤ m → ∀ s ∈ Icc α β, |iteratedDerivWithin i Cs (Icc α β) s| ≤ F ^ i := by
    intro m F hF hC i hi1 him s hs
    have hu : T.pl.ofSlow k s ∈ Icc a₁ b₁ := by
      rw [hofslow]
      constructor
      · have : α / ϖ ≤ s / ϖ := div_le_div_of_nonneg_right hs.1 hϖ.le
        rw [hα, mul_div_cancel_left₀ _ hϖ.ne'] at this; linarith
      · have : s / ϖ ≤ β / ϖ := div_le_div_of_nonneg_right hs.2 hϖ.le
        rw [hβ, mul_div_cancel_left₀ _ hϖ.ne'] at this; linarith
    have h := hC i him _ hu
    have hfeq : T.pl.childC k = fun t ↦ Cs (ϖ * (t - ms)) := funext hCeq
    rw [hfeq, fan_step_slow_ring_s_unq_4_aux_p3c_pk_affine ϖ ms a₁ b₁ α β hϖ hab hα hβ i Cs hCs_sm _
        hu, ← hslow, hinv2,
      abs_mul, abs_of_pos (pow_pos hϖ i)] at h
    have h2 : |iteratedDerivWithin i Cs (Icc α β) s| ≤ F :=
      le_of_mul_le_mul_left (by linarith) (pow_pos hϖ i)
    exact h2.trans (le_self_pow₀ (by linarith) (by omega))
  rcases hcase with hc₁ | ⟨hc₁, -⟩ | hc₂
  · have hβsv : β ≤ sv := by
      have : b₁ - ms ≤ sv / ϖ := by rw [hofslow] at hc₁; linarith
      rw [hβ]; calc ϖ * (b₁ - ms) ≤ ϖ * (sv / ϖ) := mul_le_mul_of_nonneg_left this hϖ.le
        _ = sv := mul_div_cancel₀ _ hϖ.ne'
    have hEq : EqOn (fun t' ↦ T.pl.ψ t' - ψref t') (fun t' ↦ ψ₀ * flatStep (ϖ * (t' - ms)))
        (Icc a₁ b₁) := by
      intro t ht
      change T.pl.ψ t - ψref t = ψ₀ * flatStep (ϖ * (t - ms))
      rw [hsplit t (hab_sub ht), ← hslow]
      unfold ReducedSystem.flatRealizedControl flatControl
      rw [ite_eq_left (by rw [hslow]; exact (hslow_mem t ht).2.trans hβsv)]
    refine ⟨fun t ↦ ψ₀ * ϖ * deriv flatStep (ϖ * (t - ms)), fun _ ↦ 0,
      (contDiff_const.mul (hdc.comp haffsm)).contDiffOn, contDiffOn_const, ?_, ?_, ?_, ?_⟩
    · intro t ht dC _
      have h := fan_step_slow_ring_s_unq_4_aux_p3c_pk_hasDeriv_ramp ψ₀ ϖ ms (Icc a₁ b₁) t
      exact (h.congr hEq (hEq ht)).congr_deriv (by ring)
    · intro t _; rw [abs_zero]; positivity
    · intro m _ F hF _ i hi t ht
      have hin : ContDiffOn ℝ ∞ (fun t' ↦ deriv flatStep (ϖ * (t' - ms))) (Icc a₁ b₁) :=
        (hdc.comp haffsm).contDiffOn
      rw [show (fun t ↦ ψ₀ * ϖ * deriv flatStep (ϖ * (t - ms))) = fun t ↦
          (ψ₀ * ϖ) * deriv flatStep (ϖ * (t - ms)) from rfl,
        iteratedDerivWithin_const_mul ht hU (ψ₀ * ϖ)
          ((hin.of_le (by exact_mod_cast le_top)).contDiffWithinAt ht),
        fan_step_slow_ring_s_unq_4_aux_p3c_pk_affine ϖ ms a₁ b₁ α β hϖ hab hα hβ i (deriv flatStep)
          hdc.contDiffOn t ht,
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hαβ)
          (hdc.contDiffAt.of_le (by exact_mod_cast le_top)) (hslow_mem t ht),
        abs_mul, abs_mul, abs_mul, abs_of_pos hψ0, abs_of_pos hϖ, abs_of_pos (pow_pos hϖ i)]
      change ψ₀ * ϖ * (ϖ ^ i * |iteratedDeriv i (deriv flatStep) (ϖ * (t - ms))|) ≤
          (Mf m + Kdu m * (1 + F) ^ m) * ψ₀ * ϖ ^ (i + 1)
      have hb := hMf m i hi (ϖ * (t - ms))
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at hb
      have h1F : (0 : ℝ) ≤ Kdu m * (1 + F) ^ m := by have := hKdu0 m; positivity
      have hpow : 0 ≤ ϖ ^ i := (pow_pos hϖ i).le
      calc ψ₀ * ϖ * (ϖ ^ i * |iteratedDeriv i (deriv flatStep) (ϖ * (t - ms))|) ≤
            ψ₀ * ϖ * (ϖ ^ i * Mf m) := by gcongr
        _ ≤ (Mf m + Kdu m * (1 + F) ^ m) * ψ₀ * ϖ ^ (i + 1) := by
          rw [pow_succ]; nlinarith [mul_nonneg (mul_nonneg h1F hψ0.le) (mul_nonneg hpow hϖ.le)]
    · intro m _ F hF _ i _ t _
      change |iteratedDerivWithin i (fun _ : ℝ ↦ (0 : ℝ)) (Icc a₁ b₁) t| ≤
          Kdc m * (1 + F) ^ m * ψ₀ * ϖ ^ i
      have hK0 := hKdc0 m
      rw [iteratedDerivWithin_const]
      split_ifs <;> simp only [abs_zero] <;> positivity
  · have hαsv : sv ≤ α := by
      have : sv / ϖ ≤ a₁ - ms := by rw [hofslow] at hc₁; linarith
      rw [hα]; calc sv = ϖ * (sv / ϖ) := (mul_div_cancel₀ _ hϖ.ne').symm
        _ ≤ ϖ * (a₁ - ms) := mul_le_mul_of_nonneg_left this hϖ.le
    have hCr : ∀ s ∈ Icc α β, sv ≤ s → Cs s ∈ Icc (99 / 100 : ℝ) 7 := fun s hs _ ↦
      hCrange s (hαsv.trans hs.1) (by rw [hSD]; exact lt_of_le_of_lt hs.2 hβS)
    have hCpos : ∀ s ∈ Icc α β, Cs s ≠ 0 := fun s hs ↦ by
      have := (hCr s hs (hαsv.trans hs.1)).1; positivity
    set gu : ℝ → ℝ := fun s ↦
        deriv (fun u ↦ ReducedSystem.flatOverTiltControl ψ₀ σv D u (Cs s)) (s - sv) with hgudef
    set gc : ℝ → ℝ := fun s ↦
        deriv (fun c ↦ ReducedSystem.flatOverTiltControl ψ₀ σv D (s - sv) c) (Cs s) with hgcdef
    have hgu_sm : ContDiffOn ℝ ∞ gu (Icc α β) :=
      fan_step_slow_ring_s_unq_4_aux_p3c_pk_gu_smooth ψ₀ σv D sv Cs _ hψ0 hCs_sm hCpos
    have hgc_sm : ContDiffOn ℝ ∞ gc (Icc α β) :=
      fan_step_slow_ring_s_unq_4_aux_p3c_pk_gc_smooth ψ₀ σv D sv Cs _ hψ0 hCs_sm hCpos
    have hmaps : MapsTo (fun t' ↦ ϖ * (t' - ms)) (Icc a₁ b₁) (Icc α β) := hslow_mem
    have hPs_sm : ContDiffOn ℝ ∞ (fun t ↦ ψ₀ * ϖ * gu (ϖ * (t - ms))) (Icc a₁ b₁) :=
      contDiffOn_const.mul (hgu_sm.comp haffsm.contDiffOn hmaps)
    have hPC_sm : ContDiffOn ℝ ∞ (fun t ↦ ψ₀ * gc (ϖ * (t - ms))) (Icc a₁ b₁) :=
      contDiffOn_const.mul (hgc_sm.comp haffsm.contDiffOn hmaps)
    have hEq : EqOn (fun t' ↦ T.pl.ψ t' - ψref t')
        (fun t' ↦ ψ₀ * ReducedSystem.flatOverTiltControl ψ₀ σv D
          (ϖ * (t' - ms) - sv) (T.pl.childC k t'))
          (Icc a₁ b₁) := by
      intro t ht
      change T.pl.ψ t - ψref t = ψ₀ * ReducedSystem.flatOverTiltControl ψ₀ σv D (ϖ * (t - ms) - sv)
          (T.pl.childC k t)
      have hsI : ϖ * (t - ms) ∈ Icc sv (sv + D) :=
        ⟨hαsv.trans (hslow_mem t ht).1, ((hslow_mem t ht).2.trans hβS.le)⟩
      rw [hsplit t (hab_sub ht), ← hslow,
          fan_step_slow_ring_s_unq_4_aux_p3c_pk_fRC_ot ψ₀ σv D sv _ hψ0 hψ1 hsv1.le
        (by rw [hslow]; exact hsI)
          (by rw [hslow, ← hCeq]; rw [hCeq]; exact hCpos _ (hslow_mem t ht)), hslow, ← hCeq]
    refine ⟨fun t ↦ ψ₀ * ϖ * gu (ϖ * (t - ms)), fun t ↦ ψ₀ * gc (ϖ * (t - ms)), hPs_sm,
        hPC_sm, ?_, ?_, ?_, ?_⟩
    · intro t ht dC hCd
      have hCt : T.pl.childC k t ≠ 0 := by rw [hCeq]; exact hCpos _ (hslow_mem t ht)
      have h := fan_step_slow_ring_s_unq_4_aux_p3c_pk_hasDeriv_ot ψ₀ σv D sv ϖ ms (T.pl.childC k)
          (Icc a₁ b₁) t dC hψ0 hCt hCd
      refine (h.congr hEq (hEq ht)).congr_deriv ?_
      simp only [hgudef, hgcdef, hCsdef]
      rw [← hslow t, hinv1]
    · intro t ht
      have hs := hslow_mem t ht
      have hb := fan_step_slow_ring_s_unq_4_aux_p3c_dc_ot_bound ψ₀ σv D (ϖ * (t - ms) - sv)
          (Cs (ϖ * (t - ms))) 3.31 1.60 (99 / 100)
        hψ0 hσv (by linarith [hDbox.1]) hDbox.2 (by linarith [hαsv, hs.1])
          (by linarith [hs.2, hβS]) (by norm_num)
        (hCr _ hs (hαsv.trans hs.1)).1
      change |ψ₀ * gc (ϖ * (t - ms))| ≤ 100 * ψ₀
      rw [abs_mul, abs_of_pos hψ0]
      have : |gc (ϖ * (t - ms))| ≤ 100 := hb.trans (by norm_num)
      nlinarith
    · intro m _ F hF hC
      have hrow :=
        (hKdu m ψ₀ σv D sv α β F Cs hψ0 hψ1 hσbox hDbox hsv0 hαβ (by linarith) hCs_sm
            hCr (hCrows m F hF hC)).1
      have hgu_b : ∀ i ≤ m, ∀ s ∈ Icc α β, |iteratedDerivWithin i gu (Icc α β) s| ≤
          Kdu m * (1 + F) ^ i := by
        intro i hi
        exact fan_step_slow_ring_s_unq_4_aux_p3c_pk_closure gu hαβ hgu_sm i fun x hx ↦
          hrow x ⟨lt_of_le_of_lt hαsv hx.1, hx.2.trans hβS⟩ hx.1 hx.2 i hi
      intro i hi t ht
      have hin : ContDiffOn ℝ ∞ (fun t' ↦ gu (ϖ * (t' - ms))) (Icc a₁ b₁) :=
        hgu_sm.comp haffsm.contDiffOn hmaps
      rw [show (fun t ↦ ψ₀ * ϖ * gu (ϖ * (t - ms))) = fun t ↦ (ψ₀ * ϖ) * gu (ϖ * (t - ms)) from rfl,
        iteratedDerivWithin_const_mul ht hU (ψ₀ * ϖ)
          ((hin.of_le (by exact_mod_cast le_top)).contDiffWithinAt ht),
        fan_step_slow_ring_s_unq_4_aux_p3c_pk_affine ϖ ms a₁ b₁ α β hϖ hab hα hβ i gu hgu_sm t ht,
        abs_mul, abs_mul, abs_mul, abs_of_pos hψ0, abs_of_pos hϖ, abs_of_pos (pow_pos hϖ i)]
      change ψ₀ * ϖ * (ϖ ^ i * |iteratedDerivWithin i gu (Icc α β) (ϖ * (t - ms))|) ≤
          (Mf m + Kdu m * (1 + F) ^ m) * ψ₀ * ϖ ^ (i + 1)
      have hb := hgu_b i hi _ (hslow_mem t ht)
      have hF1 : (1 : ℝ) ≤ 1 + F := by linarith
      have hpm : Kdu m * (1 + F) ^ i ≤ Kdu m * (1 + F) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hF1 hi) (hKdu0 m)
      have hpow : 0 ≤ ϖ ^ i := (pow_pos hϖ i).le
      calc ψ₀ * ϖ * (ϖ ^ i * |iteratedDerivWithin i gu (Icc α β) (ϖ * (t - ms))|) ≤
            ψ₀ * ϖ * (ϖ ^ i * (Kdu m * (1 + F) ^ m)) := by
            gcongr; exact hb.trans hpm
        _ ≤ (Mf m + Kdu m * (1 + F) ^ m) * ψ₀ * ϖ ^ (i + 1) := by
            rw [pow_succ]; nlinarith [mul_nonneg (mul_nonneg (hMf0 m) hψ0.le)
                (mul_nonneg hpow hϖ.le)]
    · intro m _ F hF hC
      have hrow :=
        (hKdc m ψ₀ σv D sv α β F Cs hψ0 hψ1 hσbox hDbox hsv0 hαβ (by linarith) hCs_sm
            hCr (hCrows m F hF hC)).1
      have hgc_b : ∀ i ≤ m, ∀ s ∈ Icc α β, |iteratedDerivWithin i gc (Icc α β) s| ≤
          Kdc m * (1 + F) ^ i := by
        intro i hi
        exact fan_step_slow_ring_s_unq_4_aux_p3c_pk_closure gc hαβ hgc_sm i fun x hx ↦
          hrow x ⟨lt_of_le_of_lt hαsv hx.1, hx.2.trans hβS⟩ hx.1 hx.2 i hi
      intro i hi t ht
      have hin : ContDiffOn ℝ ∞ (fun t' ↦ gc (ϖ * (t' - ms))) (Icc a₁ b₁) :=
        hgc_sm.comp haffsm.contDiffOn hmaps
      rw [iteratedDerivWithin_const_mul ht hU ψ₀
          ((hin.of_le (by exact_mod_cast le_top)).contDiffWithinAt ht),
        fan_step_slow_ring_s_unq_4_aux_p3c_pk_affine ϖ ms a₁ b₁ α β hϖ hab hα hβ i gc hgc_sm t ht,
        abs_mul, abs_mul, abs_of_pos hψ0, abs_of_pos (pow_pos hϖ i)]
      change ψ₀ * (ϖ ^ i * |iteratedDerivWithin i gc (Icc α β) (ϖ * (t - ms))|) ≤
          Kdc m * (1 + F) ^ m * ψ₀ * ϖ ^ i
      have hb := hgc_b i hi _ (hslow_mem t ht)
      have hF1 : (1 : ℝ) ≤ 1 + F := by linarith
      have hpm : Kdc m * (1 + F) ^ i ≤ Kdc m * (1 + F) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hF1 hi) (hKdc0 m)
      calc ψ₀ * (ϖ ^ i * |iteratedDerivWithin i gc (Icc α β) (ϖ * (t - ms))|) ≤
            ψ₀ * (ϖ ^ i * (Kdc m * (1 + F) ^ m)) := by
            gcongr; exact hb.trans hpm
        _ = Kdc m * (1 + F) ^ m * ψ₀ * ϖ ^ i := by ring
  · exfalso; linarith

end SolutionConstruction
end Ring
end EulerBlowup
