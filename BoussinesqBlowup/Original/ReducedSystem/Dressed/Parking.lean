/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Kit.ODE
import BoussinesqBlowup.Original.OverTiltProfile
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Original.ReducedSystem.Dressed.OverTiltFlow
public import BoussinesqBlowup.Original.ReducedSystem.Prufer

/-!
# The parking time of the undressed run

For the crossing data of the undressed run the over-tilt trajectory reaches a first root `Dstar` of
the shooting function, where the component `V` of the state vanishes while `Θ` stays positive
(`flat_parking_exists`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff

namespace BoussinesqBlowup
namespace ReducedSystem

/-- Bounds on the over-tilt target in the window when `Cv * (tan ψ₀ / ψ₀) = 1` and `C ≥ Cv`. For
`u ∈ [0, D]` it lies between `1` and `C * (tan ψ₀ / ψ₀) * (1 + 4 * σv * D / 27)`, and on the middle
stretch `[u0, D - u0]`, where both blends are switched off, it equals the bare hump
`1 + σv * u * (1 - u / D) ^ 2`. -/
theorem flat_parking_exists_beta_aux {ψ₀ σv D u C Cv : ℝ} (hτ : Cv * (tan ψ₀ / ψ₀) = 1)
    (hτ0 : 0 ≤ tan ψ₀ / ψ₀) (hσ : 0 ≤ σv) (hD : 0 < D) (hu0 : 0 ≤ u) (huD : u ≤ D) (hC : Cv ≤ C) :
    1 ≤ flatBeta ψ₀ σv D u C ∧ flatBeta ψ₀ σv D u C ≤ C * (tan ψ₀ / ψ₀) * (1 + 4 * σv * D / 27) ∧
    (u0 ≤ u → u ≤ D - u0 → flatBeta ψ₀ σv D u C = 1 + σv * u * (1 - u / D) ^ 2) := by
  obtain ⟨h0, h1⟩ := flatRealizedControl_smooth_step_aux (u / u0)
  obtain ⟨h0', h1'⟩ := flatRealizedControl_smooth_step_aux ((u - D + u0) / u0)
  have hb0 : 0 ≤ bProfile σv D u := bProfile_nonneg hσ hu0
  have hb1 : bProfile σv D u ≤ 4 * σv * D / 27 := bProfile_le_bhat hσ hD hu0 huD
  have hh0 : 0 ≤ bProfile σv D u * (1 - flatStep ((u - D + u0) / u0)) :=
    mul_nonneg hb0 (by linarith)
  have hh1 : bProfile σv D u * (1 - flatStep ((u - D + u0) / u0)) ≤ 4 * σv * D / 27 :=
    (mul_le_of_le_one_right hb0 (by linarith)).trans hb1
  have hCτ : 1 ≤ C * (tan ψ₀ / ψ₀) := by nlinarith
  have hu0pos : (0 : ℝ) < u0 := by unfold u0; norm_num
  have e : flatBeta ψ₀ σv D u C = C * (tan ψ₀ / ψ₀) * (1 - flatStep (u / u0))
      + (1 + bProfile σv D u * (1 - flatStep ((u - D + u0) / u0))) * flatStep (u / u0) := by
    unfold flatBeta flatHump; ring
  refine ⟨by rw [e]; nlinarith, by rw [e]; nlinarith, ?_⟩
  intro hu1 hu2
  have hH₁ : flatStep (u / u0) = 1 := flatStep_of_one_le _ ((one_le_div hu0pos).mpr hu1)
  have hH₂ : flatStep ((u - D + u0) / u0) = 0 :=
    flatStep_of_nonpos _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hu0pos.le)
  rw [e, hH₁, hH₂]
  unfold bProfile; ring

/-- For `C ≥ Cv > 0` and `β ≥ 1` the Prüfer coefficient `γ = C * (β - 1) / otDen` is nonnegative and
at least `(β - 1) / (1 + ψ₀ * β / Cv)`. This lower bound drives the angle down in the long-hump
estimate. -/
private theorem flat_parking_exists_gamma_lb_aux {ψ₀ β C Cv : ℝ} (hψ : 0 < ψ₀)
    (hCv : 0 < Cv) (hC : Cv ≤ C)
    (hβ : 1 ≤ β) : (β - 1) / (1 + ψ₀ * β / Cv) ≤ flatPruferGamma ψ₀ β C ∧
    0 ≤ flatPruferGamma ψ₀ β C := by
  have hCpos : 0 < C := lt_of_lt_of_le hCv hC
  obtain ⟨e, hCden, _⟩ := flatOverTiltField_lipschitz_den_aux ψ₀ β C
  have hden_ub : otDen ψ₀ (β - 1) C ≤ C + ψ₀ * β := by
    rw [e, Real.sqrt_le_left (by positivity)]
    nlinarith [mul_pos hCpos (mul_pos hψ (by linarith : (0 : ℝ) < β))]
  have hdenpos : 0 < otDen ψ₀ (β - 1) C :=
    lt_of_lt_of_le (by rw [abs_of_pos hCpos]; exact hCpos) hCden
  unfold flatPruferGamma
  refine ⟨?_, div_nonneg (mul_nonneg hCpos.le (by linarith)) hdenpos.le⟩
  rw [div_le_div_iff₀ (by positivity) hdenpos]
  have h1 : C + ψ₀ * β ≤ C * (1 + ψ₀ * β / Cv) := by
    rw [mul_add, mul_div_assoc']
    have : ψ₀ * β ≤ C * (ψ₀ * β) / Cv := by
      rw [le_div_iff₀ hCv]; nlinarith [mul_pos hψ (by linarith : (0 : ℝ) < β)]
    linarith
  calc (β - 1) * otDen ψ₀ (β - 1) C ≤ (β - 1) * (C * (1 + ψ₀ * β / Cv)) :=
        mul_le_mul_of_nonneg_left (hden_ub.trans h1) (by linarith)
    _ = C * (β - 1) * (1 + ψ₀ * β / Cv) := by ring

/-- For `D ≥ 1` the integral of `u * (1 - u / D) ^ 2` over `[u0, D - u0]`, written through the
antiderivative `u ^ 2 / 2 - 2 u ^ 3 / (3 D) + u ^ 4 / (4 D ^ 2)`, is at least `D ^ 2 / 24`. -/
private theorem flat_parking_exists_poly_aux {D : ℝ} (hD : 1 ≤ D) :
    D ^ 2 / 24 ≤ ((D - u0) ^ 2 / 2 - 2 * (D - u0) ^ 3 / (3 * D) + (D - u0) ^ 4 / (4 * D ^ 2))
      - (u0 ^ 2 / 2 - 2 * u0 ^ 3 / (3 * D) + u0 ^ 4 / (4 * D ^ 2)) := by
  unfold u0
  have key : ((D - 1 / 5) ^ 2 / 2 - 2 * (D - 1 / 5) ^ 3 / (3 * D) + (D - 1 / 5) ^ 4 / (4 * D ^ 2))
      - ((1 / 5 : ℝ) ^ 2 / 2 - 2 * (1 / 5) ^ 3 / (3 * D) + (1 / 5) ^ 4 / (4 * D ^ 2)) - D ^ 2 / 24
      = D ^ 2 / 24 - 1 / 50 + 1 / (375 * D) := by grind
  have hpos : 0 ≤ 1 / (375 * D) := by positivity
  nlinarith [key, hpos]

/-- Along an undressed over-tilt trajectory that starts with `C = Cv > 0` and `Φ ≥ 0`, the values of
`C` and `Φ` never drop below their starting values. It also gives the derivative of each component,
which is the window equation (5.5) with the trivial dressing. -/
theorem flat_parking_exists_traj_aux {ψ₀ σv D sv Cv : ℝ} {xv : St} {y : ℝ → St} (hψ : 0 < ψ₀)
    (hψ' : ψ₀ ≤ 1 / 2) (hCv0 : 0 < Cv) (hσ : 0 ≤ σv) (hxC : xv.C = Cv) (hxΦ : 0 ≤ xv.Φ)
    (hy : IsFlatOverTiltTrajectory ψ₀ σv D sv Dressing.trivial xv y) :
    (∀ t ∈ Icc sv (sv + D), Cv ≤ (y t).C ∧ xv.Φ ≤ (y t).Φ) ∧
    (∀ t ∈ Ioo sv (sv + D), HasDerivAt (fun s ↦ (y s).C) ((y t).Φ) t) ∧
    (∀ t ∈ Ioo sv (sv + D), HasDerivAt (fun s ↦ (y s).Φ)
      (flatBeta ψ₀ σv D (t - sv) (y t).C /
        otDen ψ₀ (flatBeta ψ₀ σv D (t - sv) (y t).C - 1) (y t).C) t) ∧
    (∀ t ∈ Ioo sv (sv + D), HasDerivAt (fun s ↦ (y s).Θ) ((y t).V / feedDen ψ₀ (y t).C) t) ∧
    (∀ t ∈ Ioo sv (sv + D), HasDerivAt (fun s ↦ (y s).V)
      ((y t).C * (1 - flatBeta ψ₀ σv D (t - sv) (y t).C) /
        otDen ψ₀ (flatBeta ψ₀ σv D (t - sv) (y t).C - 1) (y t).C * (y t).Θ) t) := by
  obtain ⟨hy0, hyc, hyd⟩ := hy
  have hCc : ContinuousOn (fun s ↦ (y s).C) (Icc sv (sv + D)) :=
    (continuous_apply 0).comp_continuousOn hyc
  have hΦc : ContinuousOn (fun s ↦ (y s).Φ) (Icc sv (sv + D)) :=
    (continuous_apply 1).comp_continuousOn hyc
  have hCd : ∀ t ∈ Ioo sv (sv + D), HasDerivAt (fun s ↦ (y s).C) ((y t).Φ) t := by
    intro t ht
    have := (hasDerivAt_pi.1 (hyd t ht)) 0
    simpa [flatOverTiltField, St.C, Dressing.trivial, Dressing.η] using this
  have hΦd : ∀ t ∈ Ioo sv (sv + D), HasDerivAt (fun s ↦ (y s).Φ)
      (flatBeta ψ₀ σv D (t - sv) (y t).C /
        otDen ψ₀ (flatBeta ψ₀ σv D (t - sv) (y t).C - 1) (y t).C) t := by
    intro t ht
    have := (hasDerivAt_pi.1 (hyd t ht)) 1
    simpa [flatOverTiltField, St.Φ, Dressing.trivial] using this
  have hΘd : ∀ t ∈ Ioo sv (sv + D),
      HasDerivAt (fun s ↦ (y s).Θ) ((y t).V / feedDen ψ₀ (y t).C) t := by
    intro t ht
    have := (hasDerivAt_pi.1 (hyd t ht)) 2
    simpa [flatOverTiltField, St.Θ, Dressing.trivial] using this
  have hVd : ∀ t ∈ Ioo sv (sv + D), HasDerivAt (fun s ↦ (y s).V)
      ((y t).C * (1 - flatBeta ψ₀ σv D (t - sv) (y t).C) /
        otDen ψ₀ (flatBeta ψ₀ σv D (t - sv) (y t).C - 1) (y t).C * (y t).Θ) t := by
    intro t ht
    have := (hasDerivAt_pi.1 (hyd t ht)) 3
    simpa [flatOverTiltField, St.V, Dressing.trivial] using this
  have hysvC : (y sv).C = Cv := by rw [hy0]; exact hxC
  have hysvΦ : (y sv).Φ = xv.Φ := by rw [hy0]
  have hmono := flatRealizedControl_smooth_engine_aux hCc hΦc hCd hΦd
    (fun t ht hCt ↦ div_nonneg (flatRealizedControl_smooth_beta_aux hψ (by linarith) hσ
      (by linarith [ht.1]) hCt.le) (Real.sqrt_nonneg _))
    (by rw [hysvC]; exact hCv0) (by rw [hysvΦ]; exact hxΦ)
  simp only [hysvC, hysvΦ] at hmono
  exact ⟨hmono, hCd, hΦd, hΘd, hVd⟩

/-- The Prüfer angle of an undressed over-tilt trajectory that starts with `C = Cv > 0`, `Φ ≥ 0` and
`Θ > 0`. It exists, it is unique on `[sv, sv + D]`, and it gives the polar form `Θ = R cos ϑ`,
`V = R sin ϑ` with `R = √(Θ ^ 2 + V ^ 2) > 0`. -/
theorem flat_parking_exists_angle_aux {ψ₀ σv D sv Cv : ℝ} {xv : St} {y : ℝ → St} (hψ : 0 < ψ₀)
    (hψ' : ψ₀ ≤ 1 / 2) (hCv0 : 0 < Cv) (hσ : 0 ≤ σv) (hD : 0 < D) (hxC : xv.C = Cv) (hxΦ : 0 ≤ xv.Φ)
    (hxΘ : 0 < xv.Θ) (hy : IsFlatOverTiltTrajectory ψ₀ σv D sv Dressing.trivial xv y) :
    (∃ ϑ, IsFlatPruferAngle ψ₀ σv D sv Dressing.trivial y ϑ) ∧
    (∀ ϑ₁ ϑ₂, IsFlatPruferAngle ψ₀ σv D sv Dressing.trivial y ϑ₁ →
      IsFlatPruferAngle ψ₀ σv D sv Dressing.trivial y ϑ₂ → EqOn ϑ₁ ϑ₂ (Icc sv (sv + D))) ∧
    (∀ ϑ, IsFlatPruferAngle ψ₀ σv D sv Dressing.trivial y ϑ → ∀ s ∈ Icc sv (sv + D),
      (y s).Θ = Real.sqrt ((y s).Θ ^ 2 + (y s).V ^ 2) * cos (ϑ s) ∧
      (y s).V = Real.sqrt ((y s).Θ ^ 2 + (y s).V ^ 2) * sin (ϑ s) ∧
      0 < Real.sqrt ((y s).Θ ^ 2 + (y s).V ^ 2)) := by
  obtain ⟨hmono, _, _, hΘd, hVd⟩ := flat_parking_exists_traj_aux hψ hψ' hCv0 hσ hxC hxΦ hy
  obtain ⟨hy0, hyc, _⟩ := hy
  set αf : ℝ → ℝ := fun s ↦ (1 + Dressing.trivial.ε₂ s) * pruferAlpha ψ₀ (y s).C with hαf
  set γf : ℝ → ℝ := fun s ↦ (1 + Dressing.trivial.ε₃ s) *
    flatPruferGamma ψ₀ (flatBeta ψ₀ σv D (s - sv) (y s).C) (y s).C with hγf
  have hCc : ContinuousOn (fun s ↦ (y s).C) (Icc sv (sv + D)) :=
    (continuous_apply 0).comp_continuousOn hyc
  have hΘc : ContinuousOn (fun s ↦ (y s).Θ) (Icc sv (sv + D)) :=
    (continuous_apply 2).comp_continuousOn hyc
  have hVc : ContinuousOn (fun s ↦ (y s).V) (Icc sv (sv + D)) :=
    (continuous_apply 3).comp_continuousOn hyc
  have hH : Continuous flatStep := flatStep_contDiff.continuous
  have hβc : ContinuousOn (fun s ↦ flatBeta ψ₀ σv D (s - sv) (y s).C) (Icc sv (sv + D)) := by
    have e : (fun s ↦ flatBeta ψ₀ σv D (s - sv) (y s).C) = fun s ↦
        ((y s).C * tan ψ₀ / ψ₀) * (1 - flatStep ((s - sv) / u0))
        + (1 + flatHump σv D (s - sv)) * flatStep ((s - sv) / u0) := by rfl
    rw [e]
    have h2 : Continuous fun s : ℝ ↦ (1 + flatHump σv D (s - sv)) * flatStep ((s - sv) / u0) := by
      unfold flatHump bProfile; fun_prop
    exact (((hCc.mul continuousOn_const).div_const _).mul (by fun_prop)).add h2.continuousOn
  have hdenc : ContinuousOn (fun s ↦ otDen ψ₀ (flatBeta ψ₀ σv D (s - sv) (y s).C - 1) (y s).C)
      (Icc sv (sv + D)) := by
    unfold otDen
    exact ((hCc.pow 2).add (continuousOn_const.mul
        ((continuousOn_const.add (hβc.sub continuousOn_const)).pow 2))).sqrt
  have hden0 : ∀ s ∈ Icc sv (sv + D),
      otDen ψ₀ (flatBeta ψ₀ σv D (s - sv) (y s).C - 1) (y s).C ≠ 0 := by
    intro s hs
    have hC : 0 < (y s).C := lt_of_lt_of_le hCv0 (hmono s hs).1
    exact (lt_of_lt_of_le (by rw [abs_of_pos hC]; exact hC)
      (flatOverTiltField_lipschitz_absC_aux ψ₀ _ (y s).C)).ne'
  have hαc : ContinuousOn αf (Icc sv (sv + D)) := by
    simp only [hαf, Dressing.trivial, add_zero, one_mul]
    unfold pruferAlpha feedDen
    exact continuousOn_const.div (continuousOn_const.add (hCc.pow 2))
      (fun s _ ↦ (add_pos_of_pos_of_nonneg (pow_pos hψ 2) (sq_nonneg _)).ne')
  have hγc : ContinuousOn γf (Icc sv (sv + D)) := by
    simp only [hγf, Dressing.trivial, add_zero, one_mul]
    unfold flatPruferGamma
    exact (hCc.mul (hβc.sub continuousOn_const)).div hdenc hden0
  have hiff : ∀ ϑ, IsFlatPruferAngle ψ₀ σv D sv Dressing.trivial y ϑ ↔
      IsPruferAngleAbs sv (sv + D) αf γf (arctan ((y sv).V / (y sv).Θ)) ϑ := by
    intro ϑ
    simp only [IsFlatPruferAngle, IsPruferAngleAbs, hαf, hγf]
  have hP : PruferSystem sv (sv + D) αf γf (fun s ↦ (y s).Θ) (fun s ↦ (y s).V) :=
    { α_cont := hαc
      γ_cont := hγc
      x_cont := hΘc
      y_cont := hVc
      x_deriv := fun s hs ↦ (hΘd s hs).congr_deriv (by
        simp only [hαf, Dressing.trivial, add_zero, one_mul]; unfold pruferAlpha; ring)
      y_deriv := fun s hs ↦ (hVd s hs).congr_deriv (by
        simp only [hγf, Dressing.trivial, add_zero, one_mul]; unfold flatPruferGamma; ring) }
  have hΘsv : 0 < (y sv).Θ := by rw [hy0]; exact hxΘ
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨ϑ, hϑ⟩ := prufer_exists (by linarith) hαc hγc (arctan ((y sv).V / (y sv).Θ))
    exact ⟨ϑ, (hiff ϑ).mpr hϑ⟩
  · intro ϑ₁ ϑ₂ h₁ h₂
    exact prufer_unique hαc hγc ((hiff ϑ₁).mp h₁) ((hiff ϑ₂).mp h₂)
  · intro ϑ hϑ
    exact prufer_polar hP hΘsv ((hiff ϑ).mp hϑ)

/-- The trivial dressing is `C^1`, its factors `1 + εᵢ` have absolute value at most `1`, and its `Λ`
and `ηadd` vanish. This is the hypothesis format of the a priori and uniqueness lemmas of the
over-tilt flow. -/
theorem flat_parking_exists_triv_aux :
    Dressing.trivial.IsC1 ∧ ∀ s : ℝ, ∀ T : ℝ, s ∈ Icc s T ∨ True →
      |1 + Dressing.trivial.ε₁ s| ≤ 1 ∧ |1 + Dressing.trivial.ε₂ s| ≤ 1 ∧
          |1 + Dressing.trivial.ε₃ s| ≤ 1 ∧
      |Dressing.trivial.Λ s| ≤ 0 ∧ |Dressing.trivial.ηadd s| ≤ 0 := by
  refine ⟨⟨contDiff_const, contDiff_const, contDiff_const, contDiff_const, contDiff_const⟩, ?_⟩
  intro s _ _
  simp [Dressing.trivial]

/-- Every undressed over-tilt trajectory from a state with `C = Cv > 0` and `Φ ≥ 0` is bounded in
norm on `[sv, sv + D]` by an explicit constant built from `‖xv‖`, `ψ₀`, `σv` and `D`. Any two such
trajectories with the same start agree on the window. -/
theorem flat_parking_exists_uniqT_aux {ψ₀ σv D sv Cv : ℝ} {xv : St} (hψ : 0 < ψ₀) (hψ' : ψ₀ ≤ 1 / 2)
    (hCv0 : 0 < Cv) (hσ : 0 ≤ σv) (hD : 0 < D) (hxC : xv.C = Cv) (hxΦ : 0 ≤ xv.Φ) :
    (∀ y, IsFlatOverTiltTrajectory ψ₀ σv D sv Dressing.trivial xv y → ∀ t ∈ Icc sv (sv + D),
      ‖y t‖ ≤ (‖xv‖ + 1 / ψ₀ * D) + (‖xv‖ + (‖xv‖ + 1 / ψ₀ * D) + 0 + 0 + 1) *
        Real.exp ((0 + 1) * D)
        + Real.sqrt (2 * ‖xv‖ ^ 2 * Real.exp (1 * (1 / ψ₀ ^ 2 + (2 + tan ψ₀ / ψ₀ *
          ((‖xv‖ + (‖xv‖ + 1 / ψ₀ * D) + 0 + 0 + 1) * Real.exp ((0 + 1) * D)) +
            4 * σv * D / 27)) * D))) ∧
    (∀ y₁ y₂, IsFlatOverTiltTrajectory ψ₀ σv D sv Dressing.trivial xv y₁ →
      IsFlatOverTiltTrajectory ψ₀ σv D sv Dressing.trivial xv y₂ →
      EqOn y₁ y₂ (Icc sv (sv + D))) := by
  have hψpi : ψ₀ < π / 2 := by linarith [Real.pi_gt_three]
  have hτ0 : 0 ≤ tan ψ₀ / ψ₀ :=
    div_nonneg (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hψ.le hψpi.le) hψ.le
  obtain ⟨-, htriv⟩ := flat_parking_exists_triv_aux
  have hE : ∀ s ∈ Icc sv (sv + D), |1 + Dressing.trivial.ε₁ s| ≤ 1 ∧
      |1 + Dressing.trivial.ε₂ s| ≤ 1 ∧
      |1 + Dressing.trivial.ε₃ s| ≤ 1 ∧ |Dressing.trivial.Λ s| ≤ 0 ∧
          |Dressing.trivial.ηadd s| ≤ 0 :=
    fun s _ ↦ htriv s s (Or.inr trivial)
  set M := (‖xv‖ + 1 / ψ₀ * D) + (‖xv‖ + (‖xv‖ + 1 / ψ₀ * D) + 0 + 0 + 1) * Real.exp ((0 + 1) * D)
        + Real.sqrt (2 * ‖xv‖ ^ 2 * Real.exp (1 * (1 / ψ₀ ^ 2 + (2 + tan ψ₀ / ψ₀ *
          ((‖xv‖ + (‖xv‖ + 1 / ψ₀ * D) + 0 + 0 + 1) * Real.exp ((0 + 1) * D)) +
            4 * σv * D / 27)) * D)) with hM
  have hbound : ∀ y, IsFlatOverTiltTrajectory ψ₀ σv D sv Dressing.trivial xv y →
      ∀ t ∈ Icc sv (sv + D), ‖y t‖ ≤ M := by
    intro y hy t ht
    obtain ⟨hy0, hyc, hyd⟩ := hy
    obtain ⟨h1, h2, h3, -⟩ := flatOverTilt_endState_continuous_apriori_aux (N := ‖xv‖)
        (Dhi := D) (E := 1)
      (Λb := 0) (ηb := 0) hψ hτ0 hσ hD le_rfl le_rfl (right_mem_Icc.mpr (by linarith)) hE
        zero_le_one le_rfl
      le_rfl le_rfl hy0 hyc hyd t ht
    have hΘ : |(y t).Θ| ≤ Real.sqrt _ := Real.abs_le_sqrt (by nlinarith [sq_nonneg (y t).V] :
      (y t).Θ ^ 2 ≤ 2 * ‖xv‖ ^ 2 * Real.exp (1 * (1 / ψ₀ ^ 2 + (2 + tan ψ₀ / ψ₀ *
          ((‖xv‖ + (‖xv‖ + 1 / ψ₀ * D) + 0 + 0 + 1) * Real.exp ((0 + 1) * D)) +
            4 * σv * D / 27)) * D))
    have hV : |(y t).V| ≤ Real.sqrt _ := Real.abs_le_sqrt (by nlinarith [sq_nonneg (y t).Θ] :
      (y t).V ^ 2 ≤ 2 * ‖xv‖ ^ 2 * Real.exp (1 * (1 / ψ₀ ^ 2 + (2 + tan ψ₀ / ψ₀ *
          ((‖xv‖ + (‖xv‖ + 1 / ψ₀ * D) + 0 + 0 + 1) * Real.exp ((0 + 1) * D)) +
            4 * σv * D / 27)) * D))
    have hΦ' := (abs_nonneg _).trans h1
    have hC' := (abs_nonneg _).trans h2
    have hs' := Real.sqrt_nonneg (2 * ‖xv‖ ^ 2 * Real.exp (1 * (1 / ψ₀ ^ 2 + (2 + tan ψ₀ / ψ₀ *
          ((‖xv‖ + (‖xv‖ + 1 / ψ₀ * D) + 0 + 0 + 1) * Real.exp ((0 + 1) * D)) +
            4 * σv * D / 27)) * D))
    exact flatOverTilt_endState_continuous_norm4_aux (by rw [hM]; linarith) (by rw [hM]; linarith)
      (by rw [hM]; linarith) (by rw [hM]; linarith) (by rw [hM]; linarith)
  refine ⟨hbound, ?_⟩
  intro y₁ y₂ hy₁ hy₂
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hbound y₁ hy₁ sv (left_mem_Icc.mpr (by linarith)))
  have hm₁ := (flat_parking_exists_traj_aux hψ hψ' hCv0 hσ hxC hxΦ hy₁).1
  have hm₂ := (flat_parking_exists_traj_aux hψ hψ' hCv0 hσ hxC hxΦ hy₂).1
  obtain ⟨h10, h1c, h1d⟩ := hy₁
  obtain ⟨h20, h2c, h2d⟩ := hy₂
  exact flatOverTilt_endState_continuous_uniq_aux (M := M + M)
      (m := Cv) hψ hψpi hσ hD le_rfl le_rfl hCv0 hE h1c h2c h1d h2d
    (fun t ht ↦ ⟨(hbound y₁ ⟨h10, h1c, h1d⟩ t ⟨ht.1.le, ht.2.le⟩).trans (by linarith),
      ((hm₁ t ⟨ht.1.le, ht.2.le⟩).1.trans (le_abs_self _)).trans
        (flatOverTiltField_lipschitz_absC_aux ψ₀ _ _)⟩)
    (fun t ht ↦ ⟨(hbound y₂ ⟨h20, h2c, h2d⟩ t ⟨ht.1.le, ht.2.le⟩).trans (by linarith),
      ((hm₂ t ⟨ht.1.le, ht.2.le⟩).1.trans (le_abs_self _)).trans
        (flatOverTiltField_lipschitz_absC_aux ψ₀ _ _)⟩)
    (by rw [h10, h20])

/-- Two undressed over-tilt trajectories from the same start agree on the window, and so do their
Prüfer angles. -/
private theorem flat_parking_exists_sv_unique_aux {ψ₀ σv D sv Cv : ℝ} {xv : St} (hψ : 0 < ψ₀)
    (hψ' : ψ₀ ≤ 1 / 2)
    (hCv0 : 0 < Cv) (hσ : 0 ≤ σv) (hD : 0 < D) (hxC : xv.C = Cv) (hxΦ : 0 ≤ xv.Φ) (hxΘ : 0 < xv.Θ)
    {y₁ y₂ : ℝ → St} {ϑ₁ ϑ₂ : ℝ → ℝ}
    (hy₁ : IsFlatOverTiltTrajectory ψ₀ σv D sv Dressing.trivial xv y₁)
    (hy₂ : IsFlatOverTiltTrajectory ψ₀ σv D sv Dressing.trivial xv y₂)
    (hϑ₁ : IsFlatPruferAngle ψ₀ σv D sv Dressing.trivial y₁ ϑ₁)
    (hϑ₂ : IsFlatPruferAngle ψ₀ σv D sv Dressing.trivial y₂ ϑ₂) :
    EqOn y₁ y₂ (Icc sv (sv + D)) ∧ EqOn ϑ₁ ϑ₂ (Icc sv (sv + D)) := by
  have hyy := (flat_parking_exists_uniqT_aux hψ hψ' hCv0 hσ hD hxC hxΦ).2 y₁ y₂ hy₁ hy₂
  refine ⟨hyy, ?_⟩
  have hϑ₂' : IsFlatPruferAngle ψ₀ σv D sv Dressing.trivial y₁ ϑ₂ := by
    obtain ⟨h1, h2, h3⟩ := hϑ₂
    refine ⟨by rw [hyy (left_mem_Icc.mpr (by linarith))]; exact h1, h2, fun s hs ↦ ?_⟩
    rw [hyy ⟨hs.1.le, hs.2.le⟩]; exact h3 s hs
  exact (flat_parking_exists_angle_aux hψ hψ' hCv0 hσ hD hxC hxΦ hxΘ hy₁).2.1 ϑ₁ ϑ₂ hϑ₁ hϑ₂'

/-- The Prüfer angle of an undressed over-tilt trajectory, given a bound `K` on
`C * (tan ψ₀ / ψ₀) * (1 + 4 * σv * D / 27) - 1` along it. The angle is antitone on the window and
falls at rate at most `K + 1 / ψ₀ ^ 2`. Pointwise inside the window, `β ≥ 1`, `0 ≤ γ ≤ K` and
`0 < α ≤ 1 / ψ₀ ^ 2`. -/
theorem flat_parking_exists_angle_props_aux {ψ₀ σv D sv Cv K : ℝ} {xv : St} {y : ℝ → St} {ϑ : ℝ → ℝ}
    (hψ : 0 < ψ₀) (hψ' : ψ₀ ≤ 1 / 2) (hCv0 : 0 < Cv) (hτ : Cv * (tan ψ₀ / ψ₀) = 1) (hσ : 0 ≤ σv)
    (hD : 0 < D) (hxC : xv.C = Cv) (hxΦ : 0 ≤ xv.Φ)
    (hy : IsFlatOverTiltTrajectory ψ₀ σv D sv Dressing.trivial xv y)
    (hϑ : IsFlatPruferAngle ψ₀ σv D sv Dressing.trivial y ϑ)
    (hK : ∀ s ∈ Icc sv (sv + D), (y s).C * (tan ψ₀ / ψ₀) * (1 + 4 * σv * D / 27) - 1 ≤ K) :
    AntitoneOn ϑ (Icc sv (sv + D)) ∧
    (∀ a ∈ Icc sv (sv + D), ∀ b ∈ Icc sv (sv + D), a ≤ b → ϑ a - (K + 1 / ψ₀ ^ 2) * (b - a) ≤ ϑ b) ∧
    (∀ s ∈ Ioo sv (sv + D), 1 ≤ flatBeta ψ₀ σv D (s - sv) (y s).C ∧
      0 ≤ flatPruferGamma ψ₀ (flatBeta ψ₀ σv D (s - sv) (y s).C) (y s).C ∧
      flatPruferGamma ψ₀ (flatBeta ψ₀ σv D (s - sv) (y s).C) (y s).C ≤ K ∧
      0 < pruferAlpha ψ₀ (y s).C ∧ pruferAlpha ψ₀ (y s).C ≤ 1 / ψ₀ ^ 2) := by
  have hτ0 : 0 ≤ tan ψ₀ / ψ₀ := by nlinarith
  obtain ⟨hmono, -, -, -, -⟩ := flat_parking_exists_traj_aux hψ hψ' hCv0 hσ hxC hxΦ hy
  obtain ⟨_, hϑc, hϑd⟩ := hϑ
  have hpt : ∀ s ∈ Ioo sv (sv + D), 1 ≤ flatBeta ψ₀ σv D (s - sv) (y s).C ∧
      0 ≤ flatPruferGamma ψ₀ (flatBeta ψ₀ σv D (s - sv) (y s).C) (y s).C ∧
      flatPruferGamma ψ₀ (flatBeta ψ₀ σv D (s - sv) (y s).C) (y s).C ≤ K ∧
      0 < pruferAlpha ψ₀ (y s).C ∧ pruferAlpha ψ₀ (y s).C ≤ 1 / ψ₀ ^ 2 := by
    intro s hs
    have hsI : s ∈ Icc sv (sv + D) := ⟨hs.1.le, hs.2.le⟩
    have hC := (hmono s hsI).1
    have hCpos : 0 < (y s).C := lt_of_lt_of_le hCv0 hC
    obtain ⟨hβ1, hβub, -⟩ := flat_parking_exists_beta_aux (ψ₀ := ψ₀) (σv := σv)
        (u := s - sv) hτ hτ0 hσ hD
      (by linarith [hs.1]) (by linarith [hs.2]) hC
    obtain ⟨-, hγ0⟩ := flat_parking_exists_gamma_lb_aux hψ hCv0 hC hβ1
    set β := flatBeta ψ₀ σv D (s - sv) (y s).C
    have hγub : flatPruferGamma ψ₀ β (y s).C ≤ β - 1 := by
      unfold flatPruferGamma
      have hden := flatOverTiltField_lipschitz_absC_aux ψ₀ (β - 1) (y s).C
      rw [abs_of_pos hCpos] at hden
      have hdenpos : 0 < otDen ψ₀ (β - 1) (y s).C := lt_of_lt_of_le hCpos hden
      rw [div_le_iff₀ hdenpos]
      nlinarith
    have hm : ψ₀ ^ 2 ≤ feedDen ψ₀ (y s).C := by unfold feedDen; nlinarith
    refine ⟨hβ1, hγ0, hγub.trans (by linarith [hK s hsI]),
        by unfold pruferAlpha feedDen; positivity, ?_⟩
    unfold pruferAlpha
    exact one_div_le_one_div_of_le (pow_pos hψ 2) hm
  have hanti : AntitoneOn ϑ (Icc sv (sv + D)) := by
    have hm := monotoneOn_of_hasDerivAt_nonneg hϑc.neg (fun s hs ↦ (hϑd s hs).neg) (fun s hs ↦ by
      obtain ⟨-, hγ0, -, hα0, -⟩ := hpt s hs
      have e2 : Dressing.trivial.ε₂ s = 0 := rfl
      have e3 : Dressing.trivial.ε₃ s = 0 := rfl
      rw [e2, e3]
      nlinarith [mul_nonneg hγ0 (sq_nonneg (cos (ϑ s))), mul_nonneg hα0.le (sq_nonneg (sin (ϑ s)))])
    intro a ha b hb hab
    have h : -ϑ a ≤ -ϑ b := hm ha hb hab
    linarith
  refine ⟨hanti, ?_, hpt⟩
  have hm2 : MonotoneOn (fun s ↦ ϑ s - (ϑ sv - (K + 1 / ψ₀ ^ 2) * (s - sv))) (Icc sv (sv + D)) :=
    monotoneOn_of_hasDerivAt_nonneg (hϑc.sub (continuousOn_const.sub (continuousOn_const.mul
        (continuousOn_id.sub continuousOn_const))))
      (fun s hs ↦
        (hϑd s hs).sub ((((hasDerivAt_id s).sub_const sv).const_mul (K + 1 / ψ₀ ^ 2)).const_sub
        (ϑ sv)))
      (fun s hs ↦ by
        obtain ⟨-, hγ0, hγK, _, hα1⟩ := hpt s hs
        have hc : cos (ϑ s) ^ 2 ≤ 1 := Real.cos_sq_le_one _
        have hsn : sin (ϑ s) ^ 2 ≤ 1 := Real.sin_sq_le_one _
        have e2 : Dressing.trivial.ε₂ s = 0 := rfl
        have e3 : Dressing.trivial.ε₃ s = 0 := rfl
        rw [e2, e3]
        nlinarith [mul_le_mul hγK hc (sq_nonneg _) (hγ0.trans hγK),
          mul_le_mul hα1 hsn (sq_nonneg _) (by positivity : (0 : ℝ) ≤ 1 / ψ₀ ^ 2)])
  intro a ha b hb hab
  have h : ϑ a - (ϑ sv - (K + 1 / ψ₀ ^ 2) * (a - sv)) ≤
      ϑ b - (ϑ sv - (K + 1 / ψ₀ ^ 2) * (b - sv)) :=
    hm2 ha hb hab
  linarith

/-- Short humps leave the swirl positive. Starting from crossing data with `C = Cv`, `Θ > 0` and
`V > 0`, some `D₁ > 0` has the property that for every hump length `D ∈ (0, D₁]` the Prüfer angle is
still positive at the end of the window. -/
private theorem flat_parking_exists_small_aux {ψ₀ σv sv Cv : ℝ} {xv : St} (hψ : 0 < ψ₀)
    (hψ' : ψ₀ ≤ 1 / 2)
    (hCv0 : 0 < Cv) (hτ : Cv * (tan ψ₀ / ψ₀) = 1) (hσ : 0 ≤ σv) (hxC : xv.C = Cv) (hxΦ : 0 ≤ xv.Φ)
    (hxΘ : 0 < xv.Θ) (hxV : 0 < xv.V) :
    ∃ D₁ > 0, ∀ D ∈ Ioc 0 D₁, ∀ y ϑ, IsFlatOverTiltTrajectory ψ₀ σv D sv Dressing.trivial xv y →
      IsFlatPruferAngle ψ₀ σv D sv Dressing.trivial y ϑ → 0 < ϑ (sv + D) := by
  have hτ0 : 0 ≤ tan ψ₀ / ψ₀ := by nlinarith
  set ϑv := arctan (xv.V / xv.Θ)
  have hϑv0 : 0 < ϑv := Real.arctan_pos.mpr (div_pos hxV hxΘ)
  set M1 := (‖xv‖ + 1 / ψ₀ * 1) + (‖xv‖ + (‖xv‖ + 1 / ψ₀ * 1) + 0 + 0 + 1) * Real.exp ((0 + 1) * 1)
        + Real.sqrt (2 * ‖xv‖ ^ 2 * Real.exp (1 * (1 / ψ₀ ^ 2 + (2 + tan ψ₀ / ψ₀ *
          ((‖xv‖ + (‖xv‖ + 1 / ψ₀ * 1) + 0 + 0 + 1) * Real.exp ((0 + 1) * 1)) +
            4 * σv * 1 / 27)) * 1)) with hM1
  set K := M1 * (tan ψ₀ / ψ₀) * (1 + 4 * σv * 1 / 27) with hK
  have hK0 : 0 ≤ K := by positivity
  have hrate : 0 < K + 1 / ψ₀ ^ 2 := by positivity
  refine ⟨min 1 (ϑv / (2 * (K + 1 / ψ₀ ^ 2))), lt_min one_pos (by positivity), ?_⟩
  intro D hD y ϑ hy hϑ
  obtain ⟨hD0, hD1⟩ := hD
  have hD1' : D ≤ 1 := hD1.trans (min_le_left _ _)
  have hD2 : D ≤ ϑv / (2 * (K + 1 / ψ₀ ^ 2)) := hD1.trans (min_le_right _ _)
  obtain ⟨_, htriv⟩ := flat_parking_exists_triv_aux
  obtain ⟨hy0, hyc, hyd⟩ := hy
  have hCb : ∀ s ∈ Icc sv (sv + D), (y s).C ≤ M1 := by
    intro s hs
    obtain ⟨_, h2, _, -⟩ := flatOverTilt_endState_continuous_apriori_aux (N := ‖xv‖)
        (Dhi := 1) (E := 1)
      (Λb := 0) (ηb := 0) hψ hτ0 hσ hD0 hD1' le_rfl (right_mem_Icc.mpr (by linarith))
      (fun s _ ↦ htriv s s (Or.inr trivial)) zero_le_one le_rfl le_rfl le_rfl hy0 hyc hyd s hs
    have := le_abs_self (y s).C
    have hs' := Real.sqrt_nonneg (2 * ‖xv‖ ^ 2 * Real.exp (1 * (1 / ψ₀ ^ 2 + (2 + tan ψ₀ / ψ₀ *
          ((‖xv‖ + (‖xv‖ + 1 / ψ₀ * 1) + 0 + 0 + 1) * Real.exp ((0 + 1) * 1)) +
            4 * σv * 1 / 27)) * 1))
    have : 0 ≤ ‖xv‖ + 1 / ψ₀ * 1 := by positivity
    rw [hM1]; linarith
  have hKb : ∀ s ∈ Icc sv (sv + D), (y s).C * (tan ψ₀ / ψ₀) * (1 + 4 * σv * D / 27) - 1 ≤ K := by
    intro s hs
    have h1 : (y s).C * (tan ψ₀ / ψ₀) ≤ M1 * (tan ψ₀ / ψ₀) :=
      mul_le_mul_of_nonneg_right (hCb s hs) hτ0
    have h2 : (1 + 4 * σv * D / 27) ≤ (1 + 4 * σv * 1 / 27) := by nlinarith
    have := mul_le_mul h1 h2 (by positivity) (by positivity)
    rw [hK]; linarith
  obtain ⟨-, hlow, -⟩ := flat_parking_exists_angle_props_aux hψ hψ' hCv0 hτ hσ hD0 hxC hxΦ
      ⟨hy0, hyc, hyd⟩ hϑ hKb
  have h := hlow sv (left_mem_Icc.mpr (by linarith)) (sv + D)
      (right_mem_Icc.mpr (by linarith)) (by linarith)
  have hϑsv : ϑ sv = ϑv := by rw [hϑ.1, hy0]
  rw [hϑsv, add_sub_cancel_left] at h
  have h3 : (K + 1 / ψ₀ ^ 2) * D ≤ ϑv / 2 := by
    calc (K + 1 / ψ₀ ^ 2) * D ≤ (K + 1 / ψ₀ ^ 2) * (ϑv / (2 * (K + 1 / ψ₀ ^ 2))) :=
          mul_le_mul_of_nonneg_left hD2 hrate.le
      _ = ϑv / 2 := by field_simp
  linarith

/-- Integrates a lower bound on the fall of the angle over the middle of the window. If
`ϑ' ≤ -c * u * (1 - u / D) ^ 2` with `u = s - sv` on `(sv + u0, sv + D - u0)`, then `ϑ` drops across
that stretch by at least `c` times the integral of `u * (1 - u / D) ^ 2` from `u0` to `D - u0`. -/
private theorem flat_parking_exists_middle_aux {sv D c : ℝ} {ϑ ϑ' : ℝ → ℝ} (hD : 2 * u0 < D)
    (hϑc : ContinuousOn ϑ (Icc (sv + u0) (sv + D - u0)))
    (hϑd : ∀ s ∈ Ioo (sv + u0) (sv + D - u0), HasDerivAt ϑ (ϑ' s) s ∧
      ϑ' s ≤ -(c * ((s - sv) * (1 - (s - sv) / D) ^ 2))) :
    ϑ (sv + D - u0) ≤ ϑ (sv + u0) -
      c * (((D - u0) ^ 2 / 2 - 2 * (D - u0) ^ 3 / (3 * D) + (D - u0) ^ 4 / (4 * D ^ 2))
      - (u0 ^ 2 / 2 - 2 * u0 ^ 3 / (3 * D) + u0 ^ 4 / (4 * D ^ 2))) := by
  have hu0pos : (0 : ℝ) < u0 := by unfold u0; norm_num
  have hD0 : 0 < D := by linarith
  set P : ℝ → ℝ := fun u ↦ u ^ 2 / 2 - 2 * u ^ 3 / (3 * D) + u ^ 4 / (4 * D ^ 2) with hP
  have hPd : ∀ s, HasDerivAt (fun s ↦ P (s - sv)) ((s - sv) * (1 - (s - sv) / D) ^ 2) s := by
    intro s
    have h := ((((hasDerivAt_id s).sub_const sv).pow 2).div_const 2).sub
      ((((hasDerivAt_id s).sub_const sv).pow 3).const_mul 2 |>.div_const (3 * D))
      |>.add ((((hasDerivAt_id s).sub_const sv).pow 4).div_const (4 * D ^ 2))
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat, id]
    field_simp
    ring
  have hGm : MonotoneOn (fun s ↦ -(ϑ s + c * P (s - sv))) (Icc (sv + u0) (sv + D - u0)) := by
    refine monotoneOn_of_hasDerivAt_nonneg
        ((hϑc.add (continuousOn_const.mul (by simp only [hP]; fun_prop))).neg)
      (fun s hs ↦ ((hϑd s hs).1.add ((hPd s).const_mul c)).neg) ?_
    intro s hs
    have := (hϑd s hs).2
    linarith
  have h1I : sv + u0 ∈ Icc (sv + u0) (sv + D - u0) := left_mem_Icc.mpr (by linarith)
  have h2I : sv + D - u0 ∈ Icc (sv + u0) (sv + D - u0) := right_mem_Icc.mpr (by linarith)
  have hG : -(ϑ (sv + u0) + c * P (sv + u0 - sv)) ≤ -(ϑ (sv + D - u0) + c * P (sv + D - u0 - sv)) :=
    hGm h1I h2I (by linarith)
  rw [show sv + u0 - sv = u0 by ring, show sv + D - u0 - sv = D - u0 by ring] at hG
  simp only [hP] at hG ⊢
  linarith

/-- The arithmetic behind the long hump: if `D ≥ A / B`, `D ≥ 48 * B * (T + 1) / σ` and
`T = ϑv * (1 + r ^ 2)`, then `ϑv < σ / ((A + B * D) * (1 + r ^ 2)) * (D ^ 2 / 24)`. So the
guaranteed fall of the angle over the middle of the window exceeds the starting angle. -/
private theorem flat_parking_exists_choice_aux {A B σ T r ϑv D : ℝ} (hA : 0 < A)
    (hB : 0 < B) (hσ : 0 < σ)
    (hT : T = ϑv * (1 + r ^ 2)) (hϑv : 0 ≤ ϑv) (hDAB : A / B ≤ D) (hDT : 48 * B * (T + 1) / σ ≤ D)
    (hD0 : 0 < D) : ϑv < σ / ((A + B * D) * (1 + r ^ 2)) * (D ^ 2 / 24) := by
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have hABD : A + B * D ≤ 2 * B * D := by
    have : A ≤ B * D := by rw [div_le_iff₀ hB] at hDAB; linarith
    linarith
  have h2 : T + 1 ≤ σ * D / (48 * B) := by
    rw [le_div_iff₀ (by positivity)]
    rw [div_le_iff₀ hσ] at hDT
    linarith
  have h3 : ϑv < (T + 1) / (1 + r ^ 2) := by
    rw [lt_div_iff₀ (by positivity), hT]; linarith
  have h4 : (T + 1) / (1 + r ^ 2) ≤ (σ * D / (48 * B)) / (1 + r ^ 2) :=
    div_le_div_of_nonneg_right h2 (by positivity)
  have h5 : (σ * D / (48 * B)) / (1 + r ^ 2) ≤ σ / ((A + B * D) * (1 + r ^ 2)) * (D ^ 2 / 24) := by
    rw [div_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : σ * D * ((A + B * D) * (1 + r ^ 2) * 24) ≤ σ * D * ((2 * B * D) * (1 + r ^ 2) * 24) := by
      cas
    nlinarith
  linarith

/-- Long humps drive the swirl to zero or below. Starting from crossing data with `C = Cv`,
`σv > 0`, `Θ > 0` and `V > 0`, some hump length `D₂ ≥ 1` makes the Prüfer angle at the end of the
window at most `0`. -/
private theorem flat_parking_exists_large_aux {ψ₀ σv sv Cv : ℝ} {xv : St} (hψ : 0 < ψ₀)
    (hψ' : ψ₀ ≤ 1 / 2)
    (hCv0 : 0 < Cv) (hτ : Cv * (tan ψ₀ / ψ₀) = 1) (hσ : 0 < σv) (hxC : xv.C = Cv) (hxΦ : 0 ≤ xv.Φ)
    (hxΘ : 0 < xv.Θ) (hxV : 0 < xv.V) :
    ∃ D₂, 1 ≤ D₂ ∧ ∀ y ϑ, IsFlatOverTiltTrajectory ψ₀ σv D₂ sv Dressing.trivial xv y →
      IsFlatPruferAngle ψ₀ σv D₂ sv Dressing.trivial y ϑ → ϑ (sv + D₂) ≤ 0 := by
  have hτ0 : 0 ≤ tan ψ₀ / ψ₀ := by nlinarith
  set rv := xv.V / xv.Θ
  set ϑv := arctan rv with hϑv
  have hrv0 : 0 < rv := div_pos hxV hxΘ
  have hϑv0 : 0 < ϑv := Real.arctan_pos.mpr hrv0
  have hϑvpi : ϑv < π / 2 := Real.arctan_lt_pi_div_two _
  set T := ϑv * (1 + rv ^ 2) with hT
  set A := 1 + ψ₀ / Cv with hA
  set B := 4 * ψ₀ * σv / (27 * Cv) with hB
  have hA0 : 0 < A := by positivity
  have hB0 : 0 < B := by positivity
  set D := max (max 1 (A / B)) (48 * B * (T + 1) / σv)
  have hD1 : 1 ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have hD0 : 0 < D := by linarith
  have hDAB : A / B ≤ D := (le_max_right _ _).trans (le_max_left _ _)
  have hDT : 48 * B * (T + 1) / σv ≤ D := le_max_right _ _
  refine ⟨D, hD1, ?_⟩
  intro y ϑ hy hϑ
  by_contra hpos
  push Not at hpos
  obtain ⟨hbound, -⟩ := flat_parking_exists_uniqT_aux (sv := sv) hψ hψ' hCv0 hσ.le hD0 hxC hxΦ
  set M := (‖xv‖ + 1 / ψ₀ * D) + (‖xv‖ + (‖xv‖ + 1 / ψ₀ * D) + 0 + 0 + 1) * Real.exp ((0 + 1) * D)
        + Real.sqrt (2 * ‖xv‖ ^ 2 * Real.exp (1 * (1 / ψ₀ ^ 2 + (2 + tan ψ₀ / ψ₀ *
          ((‖xv‖ + (‖xv‖ + 1 / ψ₀ * D) + 0 + 0 + 1) * Real.exp ((0 + 1) * D)) +
            4 * σv * D / 27)) * D))
  have hKb : ∀ s ∈ Icc sv (sv + D), (y s).C * (tan ψ₀ / ψ₀) * (1 + 4 * σv * D / 27) - 1 ≤
      M * (tan ψ₀ / ψ₀) * (1 + 4 * σv * D / 27) := by
    intro s hs
    have hC : (y s).C ≤ M := ((Real.le_norm_self _).trans (norm_le_pi_norm (y s) 0)).trans
      (hbound y hy s hs)
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hτ0)
      (by positivity : (0 : ℝ) ≤ 1 + 4 * σv * D / 27)
    linarith
  obtain ⟨hanti, -, hpt⟩ :=
    flat_parking_exists_angle_props_aux hψ hψ' hCv0 hτ hσ.le hD0 hxC hxΦ hy hϑ hKb
  obtain ⟨hmono, -, -, -, -⟩ := flat_parking_exists_traj_aux hψ hψ' hCv0 hσ.le hxC hxΦ hy
  obtain ⟨hy0, _, _⟩ := hy
  obtain ⟨hϑ0, hϑc, hϑd⟩ := hϑ
  have hϑsv : ϑ sv = ϑv := by rw [hϑ0, hy0]
  have hsvI : sv ∈ Icc sv (sv + D) := left_mem_Icc.mpr (by linarith)
  have heI : sv + D ∈ Icc sv (sv + D) := right_mem_Icc.mpr (by linarith)
  have hrange : ∀ s ∈ Icc sv (sv + D), 0 < ϑ s ∧ ϑ s ≤ ϑv := fun s hs ↦
    ⟨lt_of_lt_of_le hpos (hanti hs heI hs.2), by rw [← hϑsv]; exact hanti hsvI hs hs.1⟩
  have hcos : ∀ s ∈ Icc sv (sv + D), 1 / (1 + rv ^ 2) ≤ cos (ϑ s) ^ 2 := by
    intro s hs
    obtain ⟨h1, h2⟩ := hrange s hs
    have hc : cos ϑv ≤ cos (ϑ s) :=
      Real.cos_le_cos_of_nonneg_of_le_pi h1.le (by linarith [Real.pi_pos]) h2
    have hcv : 0 < cos ϑv := Real.cos_pos_of_mem_Ioo ⟨by linarith, hϑvpi⟩
    rw [← Real.cos_sq_arctan, ← hϑv]
    exact pow_le_pow_left₀ hcv.le hc 2
  have hu0pos : (0 : ℝ) < u0 := by unfold u0; norm_num
  have hu0D : 2 * u0 < D := by unfold u0; linarith
  set c := σv / ((A + B * D) * (1 + rv ^ 2)) with hc
  have hc0 : 0 < c := by positivity
  have hsubI : Icc (sv + u0) (sv + D - u0) ⊆ Icc sv (sv + D) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hsubO : Ioo (sv + u0) (sv + D - u0) ⊆ Ioo sv (sv + D) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  have hder : ∀ s ∈ Ioo (sv + u0) (sv + D - u0), HasDerivAt ϑ
      (-((1 + Dressing.trivial.ε₃ s) *
        flatPruferGamma ψ₀ (flatBeta ψ₀ σv D (s - sv) (y s).C) (y s).C
          * cos (ϑ s) ^ 2 + (1 + Dressing.trivial.ε₂ s) * pruferAlpha ψ₀ (y s).C *
            sin (ϑ s) ^ 2)) s ∧
      -((1 + Dressing.trivial.ε₃ s) * flatPruferGamma ψ₀ (flatBeta ψ₀ σv D (s - sv) (y s).C) (y s).C
          * cos (ϑ s) ^ 2 + (1 + Dressing.trivial.ε₂ s) * pruferAlpha ψ₀ (y s).C * sin (ϑ s) ^ 2)
        ≤ -(c * ((s - sv) * (1 - (s - sv) / D) ^ 2)) := by
    intro s hs
    refine ⟨hϑd s (hsubO hs), ?_⟩
    obtain ⟨hβ1, hγ0, -, hα0, -⟩ := hpt s (hsubO hs)
    have hsI : s ∈ Icc sv (sv + D) := hsubI ⟨hs.1.le, hs.2.le⟩
    have hC := (hmono s hsI).1
    obtain ⟨-, -, hβeq⟩ := flat_parking_exists_beta_aux (ψ₀ := ψ₀) (σv := σv)
        (u := s - sv) hτ hτ0 hσ.le hD0
      (by linarith [hs.1]) (by linarith [hs.2]) hC
    have hβe := hβeq (by linarith [hs.1]) (by linarith [hs.2])
    set β := flatBeta ψ₀ σv D (s - sv) (y s).C
    obtain ⟨hγlb, -⟩ := flat_parking_exists_gamma_lb_aux hψ hCv0 hC hβ1
    have hβub : β ≤ 1 + 4 * σv * D / 27 := by
      rw [hβe]
      have := bProfile_le_bhat hσ.le hD0 (by linarith [hs.1] : (0 : ℝ) ≤ s - sv)
          (by linarith [hs.2])
      unfold bProfile at this; linarith
    have hden1 : 1 + ψ₀ * β / Cv ≤ A + B * D := by
      rw [hA, hB]
      have : ψ₀ * β / Cv ≤ ψ₀ * (1 + 4 * σv * D / 27) / Cv :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hβub hψ.le) hCv0.le
      have e : ψ₀ * (1 + 4 * σv * D / 27) / Cv = ψ₀ / Cv + 4 * ψ₀ * σv / (27 * Cv) * D := by ring
      linarith
    have hden0 : 0 < 1 + ψ₀ * β / Cv := by positivity
    have hnum : σv * (s - sv) * (1 - (s - sv) / D) ^ 2 = β - 1 := by rw [hβe]; ring
    have hγ : σv * (s - sv) * (1 - (s - sv) / D) ^ 2 / (A + B * D) ≤
        flatPruferGamma ψ₀ β (y s).C := by
      refine le_trans ?_ hγlb
      rw [hnum]
      exact div_le_div_of_nonneg_left (by linarith) hden0 hden1
    have hcs := hcos s hsI
    have e2 : Dressing.trivial.ε₂ s = 0 := rfl
    have e3 : Dressing.trivial.ε₃ s = 0 := rfl
    rw [e2, e3, add_zero, one_mul, one_mul]
    have hγc : σv * (s - sv) * (1 - (s - sv) / D) ^ 2 / (A + B * D) * (1 / (1 + rv ^ 2))
        ≤ flatPruferGamma ψ₀ β (y s).C * cos (ϑ s) ^ 2 :=
      mul_le_mul hγ hcs (by positivity) hγ0
    have hαs : 0 ≤ pruferAlpha ψ₀ (y s).C * sin (ϑ s) ^ 2 := mul_nonneg hα0.le (sq_nonneg _)
    have ec : c * ((s - sv) * (1 - (s - sv) / D) ^ 2)
        = σv * (s - sv) * (1 - (s - sv) / D) ^ 2 / (A + B * D) * (1 / (1 + rv ^ 2)) := by
      rw [hc]; field_simp
    linarith
  have hmid := flat_parking_exists_middle_aux hu0D (hϑc.mono hsubI) hder
  have hpoly := flat_parking_exists_poly_aux hD1
  have h1I : sv + u0 ∈ Icc sv (sv + D) := ⟨by linarith, by linarith⟩
  have h2I : sv + D - u0 ∈ Icc sv (sv + D) := ⟨by linarith, by linarith⟩
  have hϑ1 : ϑ (sv + u0) ≤ ϑv := (hrange _ h1I).2
  have hϑ2 : 0 < ϑ (sv + D - u0) := (hrange _ h2I).1
  have hkey : ϑv < c * (D ^ 2 / 24) := by
    rw [hc]; exact flat_parking_exists_choice_aux hA0 hB0 hσ hT hϑv0.le hDAB hDT hD0
  have := mul_le_mul_of_nonneg_left hpoly hc0.le
  linarith

/-- The Prüfer coefficients are Lipschitz in the state and the hump length. With hump lengths
`D, D' ∈ [Dlo, Dup]`, `|C₁|, |C₂| ≤ M` and both denominators at least `m > 0`, the difference of the
two `γ` values is at most an explicit constant times `|C₁ - C₂| + |D - D'|`, and
`|α₁ - α₂| ≤ 2 * M / ψ₀ ^ 4 * |C₁ - C₂|`. -/
private theorem flat_parking_exists_coefLip_aux {ψ₀ σv D D' u C₁ C₂ M m Dlo Dup : ℝ} (hψ : 0 < ψ₀)
    (hτ0 : 0 ≤ tan ψ₀ / ψ₀) (hσ : 0 ≤ σv) (hDlo : 0 < Dlo) (hD : Dlo ≤ D) (hD' : Dlo ≤ D')
    (hDu : D ≤ Dup)
    (hM : 0 ≤ M) (hm : 0 < m) (hu0 : 0 ≤ u) (huD : u ≤ D) (huD' : u ≤ D')
    (hC₁ : |C₁| ≤ M) (hC₂ : |C₂| ≤ M)
    (hm₁ : m ≤ otDen ψ₀ (flatBeta ψ₀ σv D u C₁ - 1) C₁)
    (hm₂ : m ≤ otDen ψ₀ (flatBeta ψ₀ σv D' u C₂ - 1) C₂) :
    |flatPruferGamma ψ₀ (flatBeta ψ₀ σv D u C₁) C₁ - flatPruferGamma ψ₀ (flatBeta ψ₀ σv D' u C₂) C₂|
      ≤ (2 / m *
        (1 + ψ₀ * (tan ψ₀ / ψ₀ + σv * Dup * (2 * Dup / Dlo ^ 2 + Real.exp (-4) / flatZ / u0)))
          * (2 + tan ψ₀ / ψ₀ * M + 4 * σv * Dup / 27)
          + (tan ψ₀ / ψ₀ + σv * Dup * (2 * Dup / Dlo ^ 2 + Real.exp (-4) / flatZ / u0)))
        * (|C₁ - C₂| + |D - D'|) ∧
    |pruferAlpha ψ₀ C₁ - pruferAlpha ψ₀ C₂| ≤ 2 * M / ψ₀ ^ 4 * |C₁ - C₂| := by
  set τ := tan ψ₀ / ψ₀
  set Lb := σv * Dup * (2 * Dup / Dlo ^ 2 + Real.exp (-4) / flatZ / u0) with hLb
  set B := 2 + τ * M + 4 * σv * Dup / 27 with hB
  have hDpos : 0 < D := by linarith
  have hDup : 0 < Dup := by linarith
  have hu0pos : (0 : ℝ) < u0 := by unfold u0; norm_num
  have hLb0 : 0 ≤ Lb := by have := flatZ_pos; rw [hLb]; positivity
  set β₁ := flatBeta ψ₀ σv D u C₁ with hβ₁
  set β₂ := flatBeta ψ₀ σv D' u C₂ with hβ₂
  have hΔβ : |β₁ - β₂| ≤ (τ + Lb) * (|C₁ - C₂| + |D - D'|) := by
    have h1 := (flatOverTiltField_lipschitz_beta_aux (u := u) hτ0 hσ hDpos hu0 huD C₁ C₂).1
    have h2 : |flatBeta ψ₀ σv D u C₂ - flatBeta ψ₀ σv D' u C₂| ≤ Lb * |D - D'| := by
      obtain ⟨hH0, hH1⟩ := flatRealizedControl_smooth_step_aux (u / u0)
      have e : flatBeta ψ₀ σv D u C₂ - flatBeta ψ₀ σv D' u C₂
          = (flatHump σv D u - flatHump σv D' u) * flatStep (u / u0) := by unfold flatBeta; ring
      rw [e, abs_mul, abs_of_nonneg hH0]
      calc _ ≤ (Lb * |D - D'|) *
            1 := mul_le_mul (flatOverTilt_endState_continuous_hump_aux hσ hDlo hD hD'
            hDu hu0 huD huD') hH1 hH0 (by positivity)
        _ = _ := mul_one _
    calc |β₁ - β₂| = |(flatBeta ψ₀ σv D u C₁ - flatBeta ψ₀ σv D u C₂)
          + (flatBeta ψ₀ σv D u C₂ - flatBeta ψ₀ σv D' u C₂)| := by rw [hβ₁, hβ₂]; ring_nf
      _ ≤ τ * |C₁ - C₂| + Lb * |D - D'| := (abs_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ _ := by nlinarith [abs_nonneg (C₁ - C₂), abs_nonneg (D - D'), hτ0, hLb0]
  have h1β₁ : |β₁ - 1| ≤ B := by
    have := (flatOverTiltField_lipschitz_beta_aux (u := u) hτ0 hσ hDpos hu0 huD C₁ C₁).2
    rw [← hβ₁] at this
    calc |β₁ - 1| ≤ |β₁| + |(1 : ℝ)| := abs_sub _ _
      _ ≤ (τ * |C₁| + (1 + 4 * σv * D / 27)) + 1 := by rw [abs_one]; linarith
      _ ≤ B := by
          rw [hB]
          have : τ * |C₁| ≤ τ * M := mul_le_mul_of_nonneg_left hC₁ hτ0
          have : 4 * σv * D / 27 ≤ 4 * σv * Dup / 27 := by nlinarith
          linarith
  obtain ⟨e₁, -, -⟩ := flatOverTiltField_lipschitz_den_aux ψ₀ β₁ C₁
  obtain ⟨e₂, -, -⟩ := flatOverTiltField_lipschitz_den_aux ψ₀ β₂ C₂
  rw [e₁] at hm₁; rw [e₂] at hm₂
  obtain ⟨u1, -, u3, -⟩ := flatOverTiltField_lipschitz_unit_aux hm hm₁ hm₂
  obtain ⟨-, -, u3', -⟩ := flatOverTiltField_lipschitz_unit_aux hm hm₂ hm₂
  have hψΔ : |ψ₀ * β₁ - ψ₀ * β₂| ≤ ψ₀ * ((τ + Lb) * (|C₁ - C₂| + |D - D'|)) := by
    rw [← mul_sub, abs_mul, abs_of_pos hψ]; exact mul_le_mul_of_nonneg_left hΔβ hψ.le
  constructor
  · unfold flatPruferGamma
    rw [e₁, e₂]
    set A₁ := C₁ / Real.sqrt (C₁ ^ 2 + (ψ₀ * β₁) ^ 2) with hA₁
    set A₂ := C₂ / Real.sqrt (C₂ ^ 2 + (ψ₀ * β₂) ^ 2) with hA₂
    have e : C₁ * (β₁ - 1) / Real.sqrt (C₁ ^ 2 + (ψ₀ * β₁) ^ 2) -
        C₂ * (β₂ - 1) / Real.sqrt (C₂ ^ 2 + (ψ₀ * β₂) ^ 2)
        = (A₁ - A₂) * (β₁ - 1) + A₂ * (β₁ - β₂) := by rw [hA₁, hA₂]; ring
    rw [e]
    set d := |C₁ - C₂| + |D - D'| with hd
    have hdC : |C₁ - C₂| ≤ d := by rw [hd]; linarith [abs_nonneg (D - D')]
    have t1 : |(A₁ - A₂) * (β₁ - 1)| ≤ (2 / m * (1 + ψ₀ * (τ + Lb)) * d) * B := by
      rw [abs_mul]
      refine mul_le_mul (u1.trans ?_) h1β₁ (abs_nonneg _) (by positivity)
      calc 2 / m * (|C₁ - C₂| + |ψ₀ * β₁ - ψ₀ * β₂|) ≤ 2 / m * (d + ψ₀ * ((τ + Lb) * d)) := by
            gcongr
        _ = 2 / m * (1 + ψ₀ * (τ + Lb)) * d := by ring
    have t2 : |A₂ * (β₁ - β₂)| ≤ 1 * ((τ + Lb) * d) := by
      rw [abs_mul]; exact mul_le_mul u3' hΔβ (abs_nonneg _) zero_le_one
    calc _ ≤ |(A₁ - A₂) * (β₁ - 1)| + |A₂ * (β₁ - β₂)| := abs_add_le _ _
      _ ≤ (2 / m * (1 + ψ₀ * (τ + Lb)) * d) * B + 1 * ((τ + Lb) * d) := add_le_add t1 t2
      _ = (2 / m * (1 + ψ₀ * (τ + Lb)) * B + (τ + Lb)) * d := by ring
  · unfold pruferAlpha feedDen
    have m1 : ψ₀ ^ 2 ≤ ψ₀ ^ 2 + C₁ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    have m2 : ψ₀ ^ 2 ≤ ψ₀ ^ 2 + C₂ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    have hψ2 : 0 < ψ₀ ^ 2 := by positivity
    have m1pos : 0 < ψ₀ ^ 2 + C₁ ^ 2 := hψ2.trans_le m1
    have m2pos : 0 < ψ₀ ^ 2 + C₂ ^ 2 := hψ2.trans_le m2
    have e : 1 / (ψ₀ ^ 2 + C₁ ^ 2) - 1 / (ψ₀ ^ 2 + C₂ ^ 2)
        = ((C₂ - C₁) * (C₂ + C₁)) / ((ψ₀ ^ 2 + C₁ ^ 2) * (ψ₀ ^ 2 + C₂ ^ 2)) := by grind
    rw [e, abs_div, abs_of_pos (mul_pos m1pos m2pos), abs_mul, abs_sub_comm C₂ C₁]
    have hCC : |C₂ + C₁| ≤ 2 * M := (abs_add_le _ _).trans (by linarith)
    rw [div_le_iff₀ (mul_pos m1pos m2pos)]
    calc |C₁ - C₂| * |C₂ + C₁| ≤ |C₁ - C₂| * (2 * M) := mul_le_mul_of_nonneg_left hCC (abs_nonneg _)
      _ = 2 * M / ψ₀ ^ 4 * |C₁ - C₂| * (ψ₀ ^ 2 * ψ₀ ^ 2) := by field_simp
      _ ≤ 2 * M / ψ₀ ^ 4 * |C₁ - C₂| * ((ψ₀ ^ 2 + C₁ ^ 2) * (ψ₀ ^ 2 + C₂ ^ 2)) := by
          apply mul_le_mul_of_nonneg_left (mul_le_mul m1 m2 hψ2.le m1pos.le) (by positivity)

/-- Undressed over-tilt trajectories from the same start are Lipschitz in the hump length. Some
`G ≥ 0` has the following property. For hump lengths `D₁, D₂ ∈ [Dlo, Dhi]` and trajectories bounded
in norm by `Mtot` with `C ≥ Cv`, the two states stay within `G * |D₁ - D₂|` on the common interval
`[sv, sv + min D₁ D₂]`. -/
private theorem flat_parking_exists_ygap_aux {ψ₀ σv sv Dlo Dhi Mtot Cv : ℝ} {xv : St} (hψ : 0 < ψ₀)
    (hψpi : ψ₀ < π / 2) (hτ0 : 0 ≤ tan ψ₀ / ψ₀) (hσ : 0 ≤ σv) (hCv0 : 0 < Cv) (hDlo : 0 < Dlo)
    (hDlohi : Dlo ≤ Dhi) (hMtot : 0 ≤ Mtot) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ D₁ D₂ : ℝ, ∀ y₁ y₂ : ℝ → St, Dlo ≤ D₁ → D₁ ≤ Dhi → Dlo ≤ D₂ → D₂ ≤ Dhi →
      IsFlatOverTiltTrajectory ψ₀ σv D₁ sv Dressing.trivial xv y₁ →
      IsFlatOverTiltTrajectory ψ₀ σv D₂ sv Dressing.trivial xv y₂ →
      (∀ s ∈ Icc sv (sv + D₁), ‖y₁ s‖ ≤ Mtot ∧ Cv ≤ (y₁ s).C) →
      (∀ s ∈ Icc sv (sv + D₂), ‖y₂ s‖ ≤ Mtot ∧ Cv ≤ (y₂ s).C) →
      ∀ t ∈ Icc sv (sv + min D₁ D₂), dist (y₁ t) (y₂ t) ≤ G * |D₁ - D₂| := by
  obtain ⟨hd, htriv⟩ := flat_parking_exists_triv_aux
  set τ := tan ψ₀ / ψ₀
  set Kf : ℝ → ℝ := fun D ↦ (1 + 0) + 1 * (2 / (Cv * ψ₀) * (1 + ψ₀ * τ))
    + 1 * (1 / ψ₀ ^ 2 + 2 * Mtot ^ 2 / ψ₀ ^ 4)
    + 1 * (2 / Cv * (1 + ψ₀ * τ) * (2 + τ * Mtot + 4 * σv * D / 27) * Mtot
      + τ * Mtot + (2 + τ * Mtot + 4 * σv * D / 27)) with hKf
  set LD := 1 * (2 / Cv + 2 / Cv * ψ₀ * (2 + τ * Mtot + 4 * σv * Dhi / 27) * Mtot + Mtot)
    * (σv * Dhi * (2 * Dhi / Dlo ^ 2 + Real.exp (-4) / flatZ / u0)) with hLD
  have hDhi0 : 0 < Dhi := by linarith
  have hKmono : ∀ D, 0 ≤ D → D ≤ Dhi → 0 ≤ Kf D ∧ Kf D ≤ Kf Dhi := by
    intro D hD0 hDD
    have hBm : 2 + τ * Mtot + 4 * σv * D / 27 ≤ 2 + τ * Mtot + 4 * σv * Dhi / 27 := by nlinarith
    constructor
    · simp only [hKf]; positivity
    · simp only [hKf]
      have h1 : 2 / Cv * (1 + ψ₀ * τ) * (2 + τ * Mtot + 4 * σv * D / 27) * Mtot
          ≤ 2 / Cv * (1 + ψ₀ * τ) * (2 + τ * Mtot + 4 * σv * Dhi / 27) * Mtot :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBm (by positivity)) hMtot
      linarith
  have hLD0 : 0 ≤ LD := by
    have := flatZ_pos; have hu0 : (0 : ℝ) < u0 := by unfold u0; norm_num
    simp only [hLD]; positivity
  refine ⟨LD * Dhi * Real.exp (Kf Dhi * Dhi), by positivity, ?_⟩
  intro D₁ D₂ y₁ y₂ hD₁ hD₁' hD₂ hD₂' hy₁ hy₂ hb₁ hb₂ t ht
  obtain ⟨hy₁0, hy₁c, hy₁d⟩ := hy₁
  obtain ⟨hy₂0, hy₂c, hy₂d⟩ := hy₂
  have hD₁pos : 0 < D₁ := by linarith
  obtain ⟨habsC, -, hlip₁⟩ :=
    flatOverTiltField_lipschitz ψ₀ σv D₁ sv Dressing.trivial hd hψ hψpi hσ hD₁pos
  have hE : ∀ s : ℝ, |1 + Dressing.trivial.ε₁ s| ≤ 1 ∧ |1 + Dressing.trivial.ε₂ s| ≤ 1 ∧
      |1 + Dressing.trivial.ε₃ s| ≤ 1 ∧ |Dressing.trivial.Λ s| ≤ 0 ∧
          |Dressing.trivial.ηadd s| ≤ 0 :=
    fun s ↦ htriv s s (Or.inr trivial)
  set Dm := min D₁ D₂
  have hDm₁ : Dm ≤ D₁ := min_le_left _ _
  have hDm₂ : Dm ≤ D₂ := min_le_right _ _
  obtain ⟨hK₁0, hK₁m⟩ := hKmono D₁ hD₁pos.le hD₁'
  have hdenC : ∀ (D' u : ℝ) (x : St), Cv ≤ x.C → Cv ≤ otDen ψ₀ (flatBeta ψ₀ σv D' u x.C - 1) x.C :=
    fun D' u x hx ↦ (hx.trans (le_abs_self _)).trans (habsC _ _)
  have h := BoussinesqBlowup.Kit.dist_le_of_fields
    (v := fun t x ↦ flatOverTiltField ψ₀ σv D₁ sv Dressing.trivial t x)
    (w := fun t x ↦ flatOverTiltField ψ₀ σv D₂ sv Dressing.trivial t x)
    (s := fun t ↦ {x : St | ‖x‖ ≤ Mtot ∧ Cv ≤ otDen ψ₀ (flatBeta ψ₀ σv D₁ (t - sv) x.C - 1) x.C})
    (K := Real.toNNReal (Kf D₁)) (δ := LD * |D₁ - D₂|) (f := y₁) (g := y₂) (a := sv) (b := sv + Dm)
    (fun t ht ↦ (hlip₁ t ⟨ht.1.le, by linarith [ht.2]⟩ Mtot Cv 1 0 0 hMtot hCv0 (hE t).1 (hE t).2.1
      (hE t).2.2.1 (hE t).2.2.2.1 (hE t).2.2.2.2 _ (fun x hx ↦ hx)).1)
    (hy₁c.mono (Icc_subset_Icc le_rfl (by linarith)))
      (hy₂c.mono (Icc_subset_Icc le_rfl (by linarith)))
    (fun t ht ↦ hy₁d t ⟨ht.1, by linarith [ht.2]⟩) (fun t ht ↦ hy₂d t ⟨ht.1, by linarith [ht.2]⟩)
    (fun t ht ↦ ⟨(hb₁ t ⟨ht.1.le, by linarith [ht.2]⟩).1,
      hdenC _ _ _ (hb₁ t ⟨ht.1.le, by linarith [ht.2]⟩).2⟩)
    (fun t ht ↦ ⟨(hb₂ t ⟨ht.1.le, by linarith [ht.2]⟩).1,
      hdenC _ _ _ (hb₂ t ⟨ht.1.le, by linarith [ht.2]⟩).2⟩)
    (fun t ht ↦ by
      have hb := hb₂ t ⟨ht.1.le, by linarith [ht.2]⟩
      exact flatOverTilt_endState_continuous_fieldD_aux (Dlo := Dlo)
          (Dup := Dhi) hψ hτ0 hσ hDlo hD₁ hD₂
        hD₁' hD₂' hMtot hCv0 ht.1.le (by linarith [ht.2]) (by linarith [ht.2]) (hE t).1
        (hE t).2.2.1 hb.1 (hdenC _ _ _ hb.2) (hdenC _ _ _ hb.2))
    t ht
  rw [hy₁0, hy₂0, dist_self, Real.coe_toNNReal _ hK₁0] at h
  refine h.trans ((PDE.Analysis.ODE.gronwallBound_le_add_mul_exp hK₁0 (by positivity)).trans ?_)
  rw [zero_add]
  have hexp : Real.exp (Kf D₁ * (t - sv)) ≤ Real.exp (Kf Dhi * Dhi) :=
    Real.exp_le_exp.mpr (mul_le_mul hK₁m (by linarith [ht.2])
      (by linarith [ht.1]) (hK₁0.trans hK₁m))
  calc LD * |D₁ - D₂| * (t - sv) * Real.exp (Kf D₁ * (t - sv))
      ≤ LD * |D₁ - D₂| * Dhi * Real.exp (Kf Dhi * Dhi) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by positivity)) hexp
          (Real.exp_pos _).le (by positivity)
    _ = LD * Dhi * Real.exp (Kf Dhi * Dhi) * |D₁ - D₂| := by ring

/-- One bound for all hump lengths up to `Dhi`. Some `Mtot ≥ 1` bounds the norm of every undressed
over-tilt trajectory with hump length in `(0, Dhi]`, and `C ≥ Cv` holds along each of them. -/
private theorem flat_parking_exists_bd_aux {ψ₀ σv sv Dhi Cv : ℝ} {xv : St} (hψ : 0 < ψ₀)
    (hψ' : ψ₀ ≤ 1 / 2)
    (hCv0 : 0 < Cv) (hσ : 0 ≤ σv) (hxC : xv.C = Cv) (hxΦ : 0 ≤ xv.Φ) (hDhi0 : 0 < Dhi) :
    ∃ Mtot : ℝ, 1 ≤ Mtot ∧ ∀ D, 0 < D → D ≤ Dhi →
    ∀ y, IsFlatOverTiltTrajectory ψ₀ σv D sv Dressing.trivial xv y →
      ∀ s ∈ Icc sv (sv + D), ‖y s‖ ≤ Mtot ∧ Cv ≤ (y s).C := by
  have hψpi : ψ₀ < π / 2 := by linarith [Real.pi_gt_three]
  have hτ0 : 0 ≤ tan ψ₀ / ψ₀ :=
    div_nonneg (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hψ.le hψpi.le) hψ.le
  obtain ⟨_, htriv⟩ := flat_parking_exists_triv_aux
  set ΦB := ‖xv‖ + 1 / ψ₀ * Dhi with hΦB
  set CB := (‖xv‖ + ΦB + 0 + 0 + 1) * Real.exp ((0 + 1) * Dhi) with hCB
  set EB :=
    2 * ‖xv‖ ^ 2 * Real.exp (1 *
        (1 / ψ₀ ^ 2 + (2 + tan ψ₀ / ψ₀ * CB + 4 * σv * Dhi / 27)) * Dhi) with hEB
  have hΦB0 : 0 ≤ ΦB := by positivity
  have hCB0 : 0 ≤ CB := by positivity
  have hs' := Real.sqrt_nonneg EB
  refine ⟨ΦB + CB + Real.sqrt EB + 1, by linarith, ?_⟩
  intro D hD0 hDD y hy s hs
  have hC := ((flat_parking_exists_traj_aux hψ hψ' hCv0 hσ hxC hxΦ hy).1 s hs).1
  obtain ⟨hy0, hyc, hyd⟩ := hy
  obtain ⟨h1, h2, h3, -⟩ := flatOverTilt_endState_continuous_apriori_aux (N := ‖xv‖)
      (Dhi := Dhi) (E := 1)
    (Λb := 0) (ηb := 0) hψ hτ0 hσ hD0 hDD le_rfl (right_mem_Icc.mpr (by linarith))
    (fun s _ ↦ htriv s s (Or.inr trivial)) zero_le_one le_rfl le_rfl le_rfl hy0 hyc hyd s hs
  rw [← hΦB] at h1 h2 h3
  rw [← hCB] at h2 h3
  rw [← hEB] at h3
  have hΘ : |(y s).Θ| ≤ Real.sqrt EB := Real.abs_le_sqrt (by nlinarith [sq_nonneg (y s).V])
  have hV : |(y s).V| ≤ Real.sqrt EB := Real.abs_le_sqrt (by nlinarith [sq_nonneg (y s).Θ])
  exact ⟨flatOverTilt_endState_continuous_norm4_aux (by positivity) (by linarith)
      (by linarith) (by linarith)
    (by linarith), hC⟩

/-- The Prüfer angles of two undressed over-tilt trajectories with hump lengths `D₁` and `D₂` differ
at time `sv + Dm`, `Dm ≤ min D₁ D₂`, by at most an explicit constant times `|D₁ - D₂|`. The proof
runs Grönwall on the angle equation, with the state gap from `flat_parking_exists_ygap_aux`. -/
private theorem flat_parking_exists_thgap_aux {ψ₀ σv sv D₁ D₂ Dm Dlo Dhi Mtot Cv G Kγ : ℝ} {xv : St}
    {y₁ y₂ : ℝ → St} {ϑ₁ ϑ₂ : ℝ → ℝ} (hψ : 0 < ψ₀) (hτ0 : 0 ≤ tan ψ₀ / ψ₀) (hσ : 0 ≤ σv)
    (hCv0 : 0 < Cv)
    (hDlo : 0 < Dlo) (hD₁ : Dlo ≤ D₁) (hD₂ : Dlo ≤ D₂) (hD₁' : D₁ ≤ Dhi)
    (hMtot0 : 0 ≤ Mtot) (hDm₁ : Dm ≤ D₁) (hDm₂ : Dm ≤ D₂) (hDmpos : 0 < Dm) (hG0 : 0 ≤ G)
    (hKγ0 : 0 ≤ Kγ)
    (hb₁ : ∀ s ∈ Icc sv (sv + D₁), ‖y₁ s‖ ≤ Mtot ∧ Cv ≤ (y₁ s).C)
    (hb₂ : ∀ s ∈ Icc sv (sv + D₂), ‖y₂ s‖ ≤ Mtot ∧ Cv ≤ (y₂ s).C)
    (hgap : ∀ t ∈ Icc sv (sv + Dm), dist (y₁ t) (y₂ t) ≤ G * |D₁ - D₂|)
    (hpt₁ : ∀ s ∈ Ioo sv (sv + D₁), 0 ≤
      flatPruferGamma ψ₀ (flatBeta ψ₀ σv D₁ (s - sv) (y₁ s).C) (y₁ s).C ∧
      flatPruferGamma ψ₀ (flatBeta ψ₀ σv D₁ (s - sv) (y₁ s).C) (y₁ s).C ≤ Kγ ∧
      0 < pruferAlpha ψ₀ (y₁ s).C ∧ pruferAlpha ψ₀ (y₁ s).C ≤ 1 / ψ₀ ^ 2)
    (hϑ₁ : IsFlatPruferAngle ψ₀ σv D₁ sv Dressing.trivial y₁ ϑ₁)
    (hϑ₂ : IsFlatPruferAngle ψ₀ σv D₂ sv Dressing.trivial y₂ ϑ₂) (hy₁0 : y₁ sv = xv)
    (hy₂0 : y₂ sv = xv) :
    |ϑ₁ (sv + Dm) - ϑ₂ (sv + Dm)| ≤
      ((2 / Cv *
        (1 + ψ₀ * (tan ψ₀ / ψ₀ + σv * Dhi * (2 * Dhi / Dlo ^ 2 + Real.exp (-4) / flatZ / u0)))
          * (2 + tan ψ₀ / ψ₀ * Mtot + 4 * σv * Dhi / 27)
          + (tan ψ₀ / ψ₀ + σv * Dhi * (2 * Dhi / Dlo ^ 2 + Real.exp (-4) / flatZ / u0))) * (G + 1)
        + 2 * Mtot / ψ₀ ^ 4 * G) * abs (D₁ - D₂) * Dhi * Real.exp ((Kγ + 1 / ψ₀ ^ 2) * Dhi) := by
  set Lγ :=
    (2 / Cv * (1 + ψ₀ * (tan ψ₀ / ψ₀ + σv * Dhi * (2 * Dhi / Dlo ^ 2 + Real.exp (-4) / flatZ / u0)))
          * (2 + tan ψ₀ / ψ₀ * Mtot + 4 * σv * Dhi / 27)
          + (tan ψ₀ / ψ₀ + σv * Dhi * (2 * Dhi / Dlo ^ 2 + Real.exp (-4) / flatZ / u0))) with hLγ
  set Lα := 2 * Mtot / ψ₀ ^ 4
  set Kθ' := Kγ + 1 / ψ₀ ^ 2 with hKθ'
  have hKθ'0 : 0 ≤ Kθ' := by positivity
  have hu0pos : (0 : ℝ) < u0 := by unfold u0; norm_num
  have hDhi0 : 0 < Dhi := by linarith
  have hLγ0 : 0 ≤ Lγ := by have := flatZ_pos; rw [hLγ]; positivity
  have hLα0 : 0 ≤ Lα := by positivity
  set Lθ := Lγ * (G + 1) + Lα * G with hLθ
  obtain ⟨hϑ₁0, hϑ₁c, hϑ₁d⟩ := hϑ₁
  obtain ⟨hϑ₂0, hϑ₂c, hϑ₂d⟩ := hϑ₂
  have hdenC : ∀ (D' u : ℝ) (x : St), Cv ≤ x.C → Cv ≤ otDen ψ₀ (flatBeta ψ₀ σv D' u x.C - 1) x.C :=
    fun D' u x hx ↦ (hx.trans (le_abs_self _)).trans (flatOverTiltField_lipschitz_absC_aux ψ₀ _ _)
  have h := BoussinesqBlowup.Kit.dist_le_of_fields (E := ℝ)
    (v := fun t θ ↦ -((1 + Dressing.trivial.ε₃ t) *
        flatPruferGamma ψ₀ (flatBeta ψ₀ σv D₁ (t - sv) (y₁ t).C) (y₁ t).C * cos θ ^ 2
      + (1 + Dressing.trivial.ε₂ t) * pruferAlpha ψ₀ (y₁ t).C * sin θ ^ 2))
    (w := fun t θ ↦ -((1 + Dressing.trivial.ε₃ t) *
        flatPruferGamma ψ₀ (flatBeta ψ₀ σv D₂ (t - sv) (y₂ t).C) (y₂ t).C * cos θ ^ 2
      + (1 + Dressing.trivial.ε₂ t) * pruferAlpha ψ₀ (y₂ t).C * sin θ ^ 2))
    (s := fun _ ↦ Set.univ) (K := Real.toNNReal Kθ') (δ := Lθ * |D₁ - D₂|) (f := ϑ₁) (g := ϑ₂)
    (a := sv) (b := sv + Dm)
    (fun t ht ↦ by
      apply LipschitzOnWith.of_dist_le_mul
      intro a _ b _
      rw [Real.coe_toNNReal _ hKθ'0, Real.dist_eq, Real.dist_eq]
      obtain ⟨hγ0, hγK, hα0, hα1⟩ := hpt₁ t ⟨ht.1, by linarith [ht.2]⟩
      have e2 : Dressing.trivial.ε₂ t = 0 := rfl
      have e3 : Dressing.trivial.ε₃ t = 0 := rfl
      rw [e2, e3, add_zero, one_mul, one_mul]
      refine (flat_E1f_angle_slope_lip_aux le_rfl le_rfl).trans
          (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
      rw [abs_of_nonneg hγ0, abs_of_pos hα0, hKθ']
      exact add_le_add hγK hα1)
    (hϑ₁c.mono (Icc_subset_Icc le_rfl (by linarith)))
          (hϑ₂c.mono (Icc_subset_Icc le_rfl (by linarith)))
    (fun t ht ↦ hϑ₁d t ⟨ht.1, by linarith [ht.2]⟩) (fun t ht ↦ hϑ₂d t ⟨ht.1, by linarith [ht.2]⟩)
    (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)
    (fun t ht ↦ by
      have htI₁ : t ∈ Icc sv (sv + D₁) := ⟨ht.1.le, by linarith [ht.2]⟩
      have htI₂ : t ∈ Icc sv (sv + D₂) := ⟨ht.1.le, by linarith [ht.2]⟩
      obtain ⟨hn₁, hc₁⟩ := hb₁ t htI₁
      obtain ⟨hn₂, hc₂⟩ := hb₂ t htI₂
      have hC₁ : |(y₁ t).C| ≤ Mtot := (norm_le_pi_norm (y₁ t) 0).trans hn₁
      have hC₂ : |(y₂ t).C| ≤ Mtot := (norm_le_pi_norm (y₂ t) 0).trans hn₂
      obtain ⟨hγL, hαL⟩ := flat_parking_exists_coefLip_aux (u := t - sv) (Dlo := Dlo)
          (Dup := Dhi) hψ hτ0 hσ
        hDlo hD₁ hD₂ hD₁' hMtot0 hCv0 (by linarith [ht.1]) (by linarith [ht.2]) (by linarith [ht.2])
        hC₁ hC₂ (hdenC _ _ _ hc₁) (hdenC _ _ _ hc₂)
      have hΔC : |(y₁ t).C - (y₂ t).C| ≤ G * |D₁ - D₂| :=
        (dist_le_pi_dist (y₁ t) (y₂ t) 0).trans (hgap t ⟨ht.1.le, ht.2.le⟩)
      have e2 : Dressing.trivial.ε₂ t = 0 := rfl
      have e3 : Dressing.trivial.ε₃ t = 0 := rfl
      rw [Real.norm_eq_abs, e2, e3, add_zero, one_mul, one_mul, one_mul, one_mul]
      set γ₁ := flatPruferGamma ψ₀ (flatBeta ψ₀ σv D₁ (t - sv) (y₁ t).C) (y₁ t).C
      set γ₂ := flatPruferGamma ψ₀ (flatBeta ψ₀ σv D₂ (t - sv) (y₂ t).C) (y₂ t).C
      set α₁ := pruferAlpha ψ₀ (y₁ t).C
      set α₂ := pruferAlpha ψ₀ (y₂ t).C
      have e : -(γ₁ * cos (ϑ₂ t) ^ 2 + α₁ * sin (ϑ₂ t) ^ 2) -
          -(γ₂ * cos (ϑ₂ t) ^ 2 + α₂ * sin (ϑ₂ t) ^ 2)
          = -((γ₁ - γ₂) * cos (ϑ₂ t) ^ 2 + (α₁ - α₂) * sin (ϑ₂ t) ^ 2) := by ring
      rw [e, abs_neg]
      have hc : cos (ϑ₂ t) ^ 2 ≤ 1 := Real.cos_sq_le_one _
      have hsn : sin (ϑ₂ t) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      calc |(γ₁ - γ₂) * cos (ϑ₂ t) ^ 2 + (α₁ - α₂) * sin (ϑ₂ t) ^ 2|
          ≤ |γ₁ - γ₂| * cos (ϑ₂ t) ^ 2 + |α₁ - α₂| * sin (ϑ₂ t) ^ 2 := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (cos (ϑ₂ t))),
                abs_of_nonneg (sq_nonneg (sin (ϑ₂ t)))]
        _ ≤ |γ₁ - γ₂| * 1 + |α₁ - α₂| * 1 := add_le_add
            (mul_le_mul_of_nonneg_left hc (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hsn (abs_nonneg _))
        _ ≤ Lγ * (G * |D₁ - D₂| + |D₁ - D₂|) + Lα * (G * |D₁ - D₂|) := by
            rw [mul_one, mul_one]
            exact add_le_add (hγL.trans (mul_le_mul_of_nonneg_left (by linarith) hLγ0))
              (hαL.trans (mul_le_mul_of_nonneg_left hΔC hLα0))
        _ = Lθ * |D₁ - D₂| := by rw [hLθ]; ring)
    (sv + Dm) (right_mem_Icc.mpr (by linarith))
  rw [hϑ₁0, hϑ₂0, hy₁0, hy₂0, dist_self, add_sub_cancel_left,
      Real.coe_toNNReal _ hKθ'0, Real.dist_eq] at h
  refine h.trans ((PDE.Analysis.ODE.gronwallBound_le_add_mul_exp hKθ'0 (by positivity)).trans ?_)
  rw [zero_add]
  have hexp : Real.exp (Kθ' * Dm) ≤ Real.exp (Kθ' * Dhi) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hKθ'0)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hexp
      (Real.exp_pos _).le
    (by positivity)

/-- The shooting angle is Lipschitz in the hump length. For hump lengths in `[Dlo, Dhi]` with
`Dlo > 0`, some constant `Kθ` bounds `|ϑ₁ (sv + D₁) - ϑ₂ (sv + D₂)|` by `Kθ * |D₁ - D₂|`. -/
private theorem flat_parking_exists_cont_aux {ψ₀ σv sv Dlo Dhi Cv : ℝ} {xv : St} (hψ : 0 < ψ₀)
    (hψ' : ψ₀ ≤ 1 / 2)
    (hCv0 : 0 < Cv) (hτ : Cv * (tan ψ₀ / ψ₀) = 1) (hσ : 0 ≤ σv) (hxC : xv.C = Cv) (hxΦ : 0 ≤ xv.Φ)
    (hDlo : 0 < Dlo) (hDlohi : Dlo ≤ Dhi) :
    ∃ Kθ : ℝ, ∀ D₁ D₂ : ℝ, ∀ y₁ y₂ : ℝ → St, ∀ ϑ₁ ϑ₂ : ℝ → ℝ, Dlo ≤ D₁ → D₁ ≤ Dhi →
    Dlo ≤ D₂ → D₂ ≤ Dhi →
      IsFlatOverTiltTrajectory ψ₀ σv D₁ sv Dressing.trivial xv y₁ →
      IsFlatOverTiltTrajectory ψ₀ σv D₂ sv Dressing.trivial xv y₂ →
      IsFlatPruferAngle ψ₀ σv D₁ sv Dressing.trivial y₁ ϑ₁ →
      IsFlatPruferAngle ψ₀ σv D₂ sv Dressing.trivial y₂ ϑ₂ →
      |ϑ₁ (sv + D₁) - ϑ₂ (sv + D₂)| ≤ Kθ * |D₁ - D₂| := by
  have hψpi : ψ₀ < π / 2 := by linarith [Real.pi_gt_three]
  have hτ0 : 0 ≤ tan ψ₀ / ψ₀ :=
    div_nonneg (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hψ.le hψpi.le) hψ.le
  have hDhi0 : 0 < Dhi := by linarith
  obtain ⟨Mtot, hMtot1, hbd⟩ := flat_parking_exists_bd_aux (sv := sv) hψ hψ' hCv0 hσ hxC hxΦ hDhi0
  have hMtot0 : 0 ≤ Mtot := by linarith
  obtain ⟨G, hG0, hG⟩ := flat_parking_exists_ygap_aux (sv := sv) (Mtot := Mtot)
      (xv := xv) hψ hψpi hτ0 hσ hCv0
    hDlo hDlohi hMtot0
  set Kγ := Mtot * (tan ψ₀ / ψ₀) * (1 + 4 * σv * Dhi / 27) with hKγ
  have hKγ0 : 0 ≤ Kγ := by positivity
  set Kθ' := Kγ + 1 / ψ₀ ^ 2 with hKθ'
  have hKθ'0 : 0 ≤ Kθ' := by positivity
  set Lθ :=
    ((2 / Cv *
        (1 + ψ₀ * (tan ψ₀ / ψ₀ + σv * Dhi * (2 * Dhi / Dlo ^ 2 + Real.exp (-4) / flatZ / u0)))
          * (2 + tan ψ₀ / ψ₀ * Mtot + 4 * σv * Dhi / 27)
          + (tan ψ₀ / ψ₀ + σv * Dhi * (2 * Dhi / Dlo ^ 2 + Real.exp (-4) / flatZ / u0))) * (G + 1)
        + 2 * Mtot / ψ₀ ^ 4 * G) with hLθ
  refine ⟨2 * Kθ' + Lθ * Dhi * Real.exp (Kθ' * Dhi), ?_⟩
  intro D₁ D₂ y₁ y₂ ϑ₁ ϑ₂ hD₁ hD₁' hD₂ hD₂' hy₁ hy₂ hϑ₁ hϑ₂
  have hD₁pos : 0 < D₁ := by linarith
  have hD₂pos : 0 < D₂ := by linarith
  have hb₁ := hbd D₁ hD₁pos hD₁' y₁ hy₁
  have hb₂ := hbd D₂ hD₂pos hD₂' y₂ hy₂
  have hKb : ∀ (D : ℝ) (y : ℝ → St), 0 < D → D ≤ Dhi →
      (∀ s ∈ Icc sv (sv + D), ‖y s‖ ≤ Mtot ∧ Cv ≤ (y s).C) →
      ∀ s ∈ Icc sv (sv + D), (y s).C * (tan ψ₀ / ψ₀) * (1 + 4 * σv * D / 27) - 1 ≤ Kγ := by
    intro D y hD0 hDD hb s hs
    have hC : (y s).C ≤ Mtot := ((Real.le_norm_self _).trans (norm_le_pi_norm (y s) 0)).trans
      (hb s hs).1
    have h1 : (y s).C * (tan ψ₀ / ψ₀) ≤ Mtot * (tan ψ₀ / ψ₀) := mul_le_mul_of_nonneg_right hC hτ0
    have h2 : (1 + 4 * σv * D / 27) ≤ (1 + 4 * σv * Dhi / 27) := by
      have := mul_le_mul_of_nonneg_left hDD (by positivity : (0 : ℝ) ≤ 4 * σv / 27)
      linarith
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    rw [hKγ]; linarith
  obtain ⟨hanti₁, hrate₁, hpt₁⟩ :=
    flat_parking_exists_angle_props_aux hψ hψ' hCv0 hτ hσ hD₁pos hxC hxΦ hy₁ hϑ₁
    (hKb D₁ y₁ hD₁pos hD₁' hb₁)
  obtain ⟨hanti₂, hrate₂, -⟩ :=
    flat_parking_exists_angle_props_aux hψ hψ' hCv0 hτ hσ hD₂pos hxC hxΦ hy₂ hϑ₂
    (hKb D₂ y₂ hD₂pos hD₂' hb₂)
  set Dm := min D₁ D₂ with hDm
  have hDm₁ : Dm ≤ D₁ := min_le_left _ _
  have hDm₂ : Dm ≤ D₂ := min_le_right _ _
  have hDmpos : 0 < Dm := lt_min hD₁pos hD₂pos
  have hgap := hG D₁ D₂ y₁ y₂ hD₁ hD₁' hD₂ hD₂' hy₁ hy₂ hb₁ hb₂
  have hθgap := flat_parking_exists_thgap_aux (Dlo := Dlo)
      (Dhi := Dhi) hψ hτ0 hσ hCv0 hDlo hD₁ hD₂ hD₁'
    hMtot0 hDm₁ hDm₂ hDmpos hG0 hKγ0 hb₁ hb₂ hgap (fun s hs ↦ (hpt₁ s hs).2) hϑ₁ hϑ₂ hy₁.1 hy₂.1
  rw [← hLθ, ← hKθ'] at hθgap
  have hDD₁ : D₁ - Dm ≤ |D₁ - D₂| := by
    rcases le_total D₁ D₂ with h12 | h12
    · rw [hDm, min_eq_left h12, sub_self]; exact abs_nonneg _
    · rw [hDm, min_eq_right h12]; exact le_abs_self _
  have hDD₂ : D₂ - Dm ≤ |D₁ - D₂| := by
    rcases le_total D₁ D₂ with h12 | h12
    · rw [hDm, min_eq_left h12, abs_sub_comm]; exact le_abs_self _
    · rw [hDm, min_eq_right h12, sub_self]; exact abs_nonneg _
  have hmI₁ : sv + Dm ∈ Icc sv (sv + D₁) := ⟨by linarith, by linarith⟩
  have hmI₂ : sv + Dm ∈ Icc sv (sv + D₂) := ⟨by linarith, by linarith⟩
  have heI₁ : sv + D₁ ∈ Icc sv (sv + D₁) := right_mem_Icc.mpr (by linarith)
  have heI₂ : sv + D₂ ∈ Icc sv (sv + D₂) := right_mem_Icc.mpr (by linarith)
  have t1a : ϑ₁ (sv + D₁) ≤ ϑ₁ (sv + Dm) := hanti₁ hmI₁ heI₁ (by linarith)
  have t1b := hrate₁ (sv + Dm) hmI₁ (sv + D₁) heI₁ (by linarith)
  have t2a : ϑ₂ (sv + D₂) ≤ ϑ₂ (sv + Dm) := hanti₂ hmI₂ heI₂ (by linarith)
  have t2b := hrate₂ (sv + Dm) hmI₂ (sv + D₂) heI₂ (by linarith)
  rw [show sv + D₁ - (sv + Dm) = D₁ - Dm by ring] at t1b
  rw [show sv + D₂ - (sv + Dm) = D₂ - Dm by ring] at t2b
  have hm1 := mul_le_mul_of_nonneg_left hDD₁ hKθ'0
  have hm2 := mul_le_mul_of_nonneg_left hDD₂ hKθ'0
  have ht1 : |ϑ₁ (sv + D₁) - ϑ₁ (sv + Dm)| ≤ Kθ' * |D₁ - D₂| := by
    rw [abs_le]; constructor <;> linarith
  have ht2 : |ϑ₂ (sv + Dm) - ϑ₂ (sv + D₂)| ≤ Kθ' * |D₁ - D₂| := by
    rw [abs_le]; constructor <;> linarith
  calc |ϑ₁ (sv + D₁) - ϑ₂ (sv + D₂)|
      = |(ϑ₁ (sv + D₁) - ϑ₁ (sv + Dm)) + (ϑ₁ (sv + Dm) - ϑ₂ (sv + Dm)) +
        (ϑ₂ (sv + Dm) - ϑ₂ (sv + D₂))| := by
        norm_num
    _ ≤ |ϑ₁ (sv + D₁) - ϑ₁ (sv + Dm)| + |ϑ₁ (sv + Dm) - ϑ₂ (sv + Dm)| + |ϑ₂ (sv + Dm) -
        ϑ₂ (sv + D₂)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ Kθ' * |D₁ - D₂| + Lθ * |D₁ - D₂| * Dhi * Real.exp (Kθ' * Dhi) + Kθ' * |D₁ - D₂| :=
        add_le_add (add_le_add ht1 hθgap) ht2
    _ = (2 * Kθ' + Lθ * Dhi * Real.exp (Kθ' * Dhi)) * |D₁ - D₂| := by ring

/-- With `σv > 0` the Prüfer angle of an undressed over-tilt trajectory strictly decreases on the
whole window `[sv, sv + D]`. -/
theorem flat_parking_exists_strict_aux {ψ₀ σv D sv Cv : ℝ} {xv : St} {y : ℝ → St} {ϑ : ℝ → ℝ}
    (hψ : 0 < ψ₀) (hψ' : ψ₀ ≤ 1 / 2) (hCv0 : 0 < Cv) (hτ : Cv * (tan ψ₀ / ψ₀) = 1) (hσ : 0 < σv)
    (hD : 0 < D) (hxC : xv.C = Cv) (hxΦ : 0 ≤ xv.Φ)
    (hy : IsFlatOverTiltTrajectory ψ₀ σv D sv Dressing.trivial xv y)
    (hϑ : IsFlatPruferAngle ψ₀ σv D sv Dressing.trivial y ϑ) :
      StrictAntiOn ϑ (Icc sv (sv + D)) := by
  obtain ⟨hmono, -, -, -, -⟩ := flat_parking_exists_traj_aux hψ hψ' hCv0 hσ.le hxC hxΦ hy
  obtain ⟨_, hϑc, hϑd⟩ := hϑ
  have hu0pos : (0 : ℝ) < u0 := by unfold u0; norm_num
  have hpos : ∀ s ∈ Ioo sv (sv + D), 0 < -(-((1 + Dressing.trivial.ε₃ s) *
      flatPruferGamma ψ₀ (flatBeta ψ₀ σv D (s - sv) (y s).C) (y s).C * cos (ϑ s) ^ 2
      + (1 + Dressing.trivial.ε₂ s) * pruferAlpha ψ₀ (y s).C * sin (ϑ s) ^ 2)) := by
    intro s hs
    rw [neg_neg]
    have e2 : Dressing.trivial.ε₂ s = 0 := rfl
    have e3 : Dressing.trivial.ε₃ s = 0 := rfl
    rw [e2, e3, add_zero, one_mul, one_mul]
    set u := s - sv with hu
    have hu1 : 0 < u := by rw [hu]; linarith [hs.1]
    have hu2 : u < D := by rw [hu]; linarith [hs.2]
    have hC := (hmono s ⟨hs.1.le, hs.2.le⟩).1
    have hCpos : 0 < (y s).C := lt_of_lt_of_le hCv0 hC
    obtain ⟨_, hH1⟩ := flatRealizedControl_smooth_step_aux (u / u0)
    have hH₁ : 0 < flatStep (u / u0) :=
      flatOverTiltField_lipschitz_step_pos_aux (div_pos hu1 hu0pos)
    have hH₂ : flatStep ((u - D + u0) / u0) < 1 := by
      have hsym := flatStep_symm ((u - D + u0) / u0)
      have hp : 0 < flatStep (1 - (u - D + u0) / u0) :=
        flatOverTiltField_lipschitz_step_pos_aux (by rw [sub_pos, div_lt_one hu0pos]; linarith)
      linarith
    have hb : 0 < bProfile σv D u := by
      unfold bProfile
      have : 0 < (1 - u / D) ^ 2 := by
        have : u / D < 1 := (div_lt_one hD).mpr hu2
        have : 0 < 1 - u / D := by linarith
        positivity
      positivity
    have hhump : 0 < flatHump σv D u := by unfold flatHump; exact mul_pos hb (by linarith)
    have hCτ : 1 ≤ (y s).C * (tan ψ₀ / ψ₀) := by nlinarith
    have hβ1 : 1 < flatBeta ψ₀ σv D u (y s).C := by
      have e : flatBeta ψ₀ σv D u (y s).C - 1 =
          ((y s).C * (tan ψ₀ / ψ₀) - 1) * (1 - flatStep (u / u0))
          + flatHump σv D u * flatStep (u / u0) := by unfold flatBeta; ring
      have : 0 < flatBeta ψ₀ σv D u (y s).C - 1 := by
        rw [e]; exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by linarith))
            (mul_pos hhump hH₁)
      linarith
    set β := flatBeta ψ₀ σv D u (y s).C
    have hγ : 0 < flatPruferGamma ψ₀ β (y s).C := by
      unfold flatPruferGamma
      have hden := flatOverTiltField_lipschitz_absC_aux ψ₀ (β - 1) (y s).C
      rw [abs_of_pos hCpos] at hden
      exact div_pos (mul_pos hCpos (by linarith)) (lt_of_lt_of_le hCpos hden)
    have hα : 0 < pruferAlpha ψ₀ (y s).C := by unfold pruferAlpha feedDen; positivity
    have hsc : sin (ϑ s) ^ 2 + cos (ϑ s) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    rcases eq_or_lt_of_le (sq_nonneg (sin (ϑ s))) with h0 | hpos'
    · have hc : cos (ϑ s) ^ 2 = 1 := by linarith
      rw [← h0, hc]; linarith
    · nlinarith [mul_pos hα hpos', mul_nonneg hγ.le (sq_nonneg (cos (ϑ s)))]
  have hsm := strictMonoOn_of_hasDerivAt_pos hϑc.neg (fun s hs ↦ (hϑd s hs).neg) hpos
  intro a ha b hb hab
  have h : -ϑ a < -ϑ b := hsm ha hb hab
  linarith

/-- The undressed stage lands. Take crossing data with `0 < ψ₀ ≤ 1 / 2` and `C = ψ₀ / tan ψ₀`, where
the over-tilt is `1` under the control `1`. Then the shooting angle has a first positive root
`Dstar`. The over-tilt trajectory of length `Dstar` ends with `V = 0` and `Θ > 0`, `Θ` is
nondecreasing on the window and `V > 0` inside it.

The root comes from the intermediate value theorem: the angle is positive for short humps
(`flat_parking_exists_small_aux`), at most `0` for one long hump (`flat_parking_exists_large_aux`)
and Lipschitz in between (`flat_parking_exists_cont_aux`). The base run of the staircase uses it to
build its manoeuvre. -/
theorem flat_parking_exists (ψ₀ : ℝ) (hψ : 0 < ψ₀) (hψ' : ψ₀ ≤ 1 / 2) (cd : CrossingData ψ₀)
    (hC : cd.xv.C = ψ₀ / tan ψ₀) :
    ∃ Dstar : ℝ, IsFlatFirstRoot ψ₀ cd.σv cd.sv Dressing.trivial cd.xv Dstar ∧
      ∃ y, IsFlatOverTiltTrajectory ψ₀ cd.σv Dstar cd.sv Dressing.trivial cd.xv y ∧
        (y (cd.sv + Dstar)).V = 0 ∧ 0 < (y (cd.sv + Dstar)).Θ ∧
        MonotoneOn (fun s ↦ (y s).Θ) (Icc cd.sv (cd.sv + Dstar)) ∧
        ∀ s ∈ Ioo cd.sv (cd.sv + Dstar), 0 < (y s).V := by
  set sv := cd.sv
  set σv := cd.σv
  set xv := cd.xv
  have hψpi : ψ₀ < π / 2 := by linarith [Real.pi_gt_three]
  have htan : 0 < tan ψ₀ := Real.tan_pos_of_pos_of_lt_pi_div_two hψ hψpi
  set Cv := ψ₀ / tan ψ₀ with hCv
  have hCv0 : 0 < Cv := div_pos hψ htan
  have hτ : Cv * (tan ψ₀ / ψ₀) = 1 := by rw [hCv]; field_simp
  have hσpos : 0 < σv := cd.σv_pos
  have hxC : xv.C = Cv := hC
  have hxΦ : 0 ≤ xv.Φ := cd.Φ_nonneg
  have hxΘ : 0 < xv.Θ := cd.Θ_pos
  have hxV : 0 < xv.V := cd.V_pos
  obtain ⟨hd, -⟩ := flat_parking_exists_triv_aux
  have hES := flatOverTilt_endState_continuous ψ₀ σv sv Dressing.trivial hd xv hψ hψ'
      (by rw [hxC]; exact hCv0)
    hσpos
  obtain ⟨Y, -, hexY⟩ := hES
  have hex : ∀ D : ℝ, 0 < D → ∃ y ϑ, IsFlatOverTiltTrajectory ψ₀ σv D sv Dressing.trivial xv y ∧
      IsFlatPruferAngle ψ₀ σv D sv Dressing.trivial y ϑ := by
    intro D hD
    obtain ⟨y, hy, -⟩ := hexY D hD
    obtain ⟨⟨ϑ, hϑ⟩, -, -⟩ := flat_parking_exists_angle_aux hψ hψ' hCv0 hσpos.le hD hxC hxΦ hxΘ hy
    exact ⟨y, ϑ, hy, hϑ⟩
  choose yf ϑf hyf hϑf using hex
  set g : ℝ → ℝ := fun D ↦ if h : 0 < D then ϑf D h (sv + D) else 0 with hg
  have hgval : ∀ D (h : 0 < D), g D = ϑf D h (sv + D) := fun D h ↦ by simp only [hg, dite_eq_left h]
  have hgFSV : ∀ D (_ : 0 < D), FlatShootingValue ψ₀ σv sv Dressing.trivial xv D (g D) := fun D h ↦
    ⟨yf D h, ϑf D h, hyf D h, hϑf D h, hgval D h⟩
  have hguniq : ∀ D (_ : 0 < D) (g' : ℝ), FlatShootingValue ψ₀ σv sv Dressing.trivial xv D g' →
      g' = g D := by
    intro D h g' ⟨y', ϑ', hy', hϑ', hg'⟩
    obtain ⟨-, hϑϑ⟩ := flat_parking_exists_sv_unique_aux hψ hψ' hCv0 hσpos.le h hxC hxΦ
        hxΘ hy' (hyf D h)
      hϑ' (hϑf D h)
    rw [hg', hgval D h, hϑϑ (right_mem_Icc.mpr (by linarith))]
  obtain ⟨D₁, hD₁, hsmall⟩ :=
    flat_parking_exists_small_aux (sv := sv) hψ hψ' hCv0 hτ hσpos.le hxC hxΦ hxΘ hxV
  obtain ⟨D₂, hD₂, hlarge⟩ :=
    flat_parking_exists_large_aux (sv := sv) hψ hψ' hCv0 hτ hσpos hxC hxΦ hxΘ hxV
  have hD₂pos : 0 < D₂ := by linarith
  have hg1 : ∀ D, 0 < D → D ≤ D₁ → 0 < g D := fun D h h1 ↦ by grind
  have hg2 : g D₂ ≤ 0 := by rw [hgval D₂ hD₂pos]; exact hlarge _ _ (hyf D₂ hD₂pos) (hϑf D₂ hD₂pos)
  have hD12 : D₁ < D₂ := by grind
  obtain ⟨Kθ, hK⟩ := flat_parking_exists_cont_aux (sv := sv) (Dlo := D₁)
      (Dhi := D₂) hψ hψ' hCv0 hτ hσpos.le hxC hxΦ
    hD₁ hD12.le
  have hcont : ContinuousOn g (Icc D₁ D₂) := by
    have hL : LipschitzOnWith (Real.toNNReal Kθ) g (Icc D₁ D₂) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro a ha b hb
      have ha0 : 0 < a := by linarith [ha.1]
      have hb0 : 0 < b := by linarith [hb.1]
      rw [Real.dist_eq, Real.dist_eq, hgval a ha0, hgval b hb0]
      have h := hK a b _ _ _ _ ha.1 ha.2 hb.1 hb.2 (hyf a ha0) (hyf b hb0) (hϑf a ha0) (hϑf b hb0)
      refine h.trans ?_
      exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal Kθ) (abs_nonneg _)
    exact hL.continuousOn
  set Z : Set ℝ := {D | D ∈ Icc D₁ D₂ ∧ g D = 0} with hZ
  have hZclosed : IsClosed Z := by
    have := hcont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0 : ℝ)))
    convert this using 1
    ext D; simp only [hZ, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff]
  have hZne : Z.Nonempty := by
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hD12.le hcont ⟨hg2, (hg1 D₁ hD₁ le_rfl).le⟩
    exact ⟨c, hc, hc0⟩
  have hZbdd : BddBelow Z := ⟨D₁, fun D hD ↦ hD.1.1⟩
  set Dstar := sInf Z
  obtain ⟨⟨hDs1, hDs2⟩, hgDs⟩ := hZclosed.csInf_mem hZne hZbdd
  have hDs0 : 0 < Dstar := by linarith
  have hgpos : ∀ D, 0 < D → D < Dstar → 0 < g D := by
    intro D hD0 hDlt
    rcases le_or_gt D D₁ with h1 | h1
    · exact hg1 D hD0 h1
    · by_contra hle; push Not at hle
      obtain ⟨c, hc, hc0⟩ :=
        intermediate_value_Icc' h1.le (hcont.mono (Icc_subset_Icc le_rfl (by linarith)))
        ⟨hle, (hg1 D₁ hD₁ le_rfl).le⟩
      have hcZ : c ∈ Z := ⟨⟨hc.1, by linarith [hc.2]⟩, hc0⟩
      have := csInf_le hZbdd hcZ
      linarith [hc.2]
  have hyT := hyf Dstar hDs0
  have hϑT := hϑf Dstar hDs0
  have hϑend : ϑf Dstar hDs0 (sv + Dstar) = 0 := by rw [← hgval Dstar hDs0]; exact hgDs
  obtain ⟨-, -, hpolar⟩ := flat_parking_exists_angle_aux hψ hψ' hCv0 hσpos.le hDs0 hxC hxΦ hxΘ hyT
  have hpol := hpolar _ hϑT
  have hstrict := flat_parking_exists_strict_aux hψ hψ' hCv0 hτ hσpos hDs0 hxC hxΦ hyT hϑT
  obtain ⟨_, -, -, hΘd, -⟩ := flat_parking_exists_traj_aux hψ hψ' hCv0 hσpos.le hxC hxΦ hyT
  have hsvI : sv ∈ Icc sv (sv + Dstar) := left_mem_Icc.mpr (by linarith)
  have heI : sv + Dstar ∈ Icc sv (sv + Dstar) := right_mem_Icc.mpr (by linarith)
  have hϑsv : ϑf Dstar hDs0 sv = arctan (xv.V / xv.Θ) := by rw [hϑT.1, hyT.1]
  have hϑv : 0 < arctan (xv.V / xv.Θ) ∧ arctan (xv.V / xv.Θ) < π / 2 :=
    ⟨Real.arctan_pos.mpr (div_pos hxV hxΘ), Real.arctan_lt_pi_div_two _⟩
  have hϑin : ∀ s ∈ Ioo sv (sv + Dstar), 0 < ϑf Dstar hDs0 s ∧ ϑf Dstar hDs0 s < π / 2 := by
    intro s hs
    have h1 : ϑf Dstar hDs0 (sv + Dstar) < ϑf Dstar hDs0 s := hstrict ⟨hs.1.le, hs.2.le⟩ heI hs.2
    have h2 : ϑf Dstar hDs0 s < ϑf Dstar hDs0 sv := hstrict hsvI ⟨hs.1.le, hs.2.le⟩ hs.1
    rw [hϑend] at h1; rw [hϑsv] at h2
    exact ⟨h1, h2.trans hϑv.2⟩
  have hVpos : ∀ s ∈ Ioo sv (sv + Dstar), 0 < (yf Dstar hDs0 s).V := by
    intro s hs
    obtain ⟨-, hV, hR⟩ := hpol s ⟨hs.1.le, hs.2.le⟩
    obtain ⟨h1, h2⟩ := hϑin s hs
    rw [hV]; exact mul_pos hR (Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [Real.pi_pos]))
  refine ⟨Dstar, ⟨hDs0, ?_, fun D hD0 hDlt g' hg' ↦ ?_⟩, yf Dstar hDs0, hyT, ?_, ?_, ?_, hVpos⟩
  · have := hgFSV Dstar hDs0
    rw [hgDs] at this; exact this
  · rw [hguniq D hD0 g' hg']; exact hgpos D hD0 hDlt
  · obtain ⟨-, hV, -⟩ := hpol (sv + Dstar) heI
    rw [hV, hϑend, Real.sin_zero, mul_zero]
  · obtain ⟨hΘ, -, hR⟩ := hpol (sv + Dstar) heI
    rw [hΘ, hϑend, Real.cos_zero, mul_one]; exact hR
  · have hΘc : ContinuousOn (fun s ↦ (yf Dstar hDs0 s).Θ) (Icc sv (sv + Dstar)) :=
      (continuous_apply 2).comp_continuousOn hyT.2.1
    exact monotoneOn_of_hasDerivAt_nonneg hΘc hΘd (fun s hs ↦ div_nonneg (hVpos s hs).le
      (by unfold feedDen; positivity))

end ReducedSystem
end BoussinesqBlowup
