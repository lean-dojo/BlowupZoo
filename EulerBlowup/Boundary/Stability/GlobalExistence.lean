/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.Conclusions
public import EulerBlowup.Boundary.Stability.GradientBound
public import EulerBlowup.Boundary.Stability.Improvement

/-!
# Global existence of the rescaled solution

## Motivation

The bootstrap gives bounds of the rescaled solution on its life span. Why do these bounds
exclude a finite life span? (step 5 of the Euler outline, global existence; question `bb-steps`)

## The idea

The continuation alternative of the normalized rescaling (`exists_isRescaledSolutionOn`) says:
if the life span `[0, T)` of the rescaled times is finite, the rates, the velocity gradient on
the half-disk `|x| < 1/(4 C_l)`, the temperature gradient and the supports cannot all stay
bounded. Under the bootstrap conclusions they do:

* the dilation rate is `c̄_l` and the vorticity rate stays within `100 E_*` of `c̄_ω`, so on the
  finite interval `C_ω` and `C_l` are bounded above and below (`scales_le`);
* the supports stay in the half-disk of radius `4⁻⁶ / C_l` (Assumption 1);
* the temperature gradient is within `200 E_*` of the bounded gradient of `θ̄₀`;
* the vorticity is within `200 E_*` of `ω̄₀`, and it is `1/2`-Hölder uniformly on the closed
  upper half-plane: on bounded parts of the quadrant `ω̄₀` is Lipschitz and the perturbation is
  `1/2`-Hölder (the energy and the finite-rank bounds), and the assembly
  `abs_sub_le_of_quadrant` extends this to the closed half-plane; so the Kato bound of the wall
  velocity (`exists_norm_fderiv_rescaledVelocity_le_kato`) bounds the velocity gradient.

## Main results

* `IsWallNormalizationSetting.eq_top_of_forall_near`: the life span is infinite, `T = ⊤`, when
  on the life span the dilation rate is `c̄_l`, the vorticity rate is within `100 E_*` of `c̄_ω`,
  the supports obey Assumption 1, the solution is within `200 E_*` of the truncated profile and
  the vorticity perturbation is `1/2`-Hölder on bounded parts of the quadrant (all normalized
  rescalings of a solution of the physical system near the wall, all profiles with `P.Spec` and
  all truncation cutoffs).

## Relations

The continuation alternative is a conclusion of `exists_isRescaledSolutionOn`
(`Normalization/Existence.lean`) and is a hypothesis here. The bounds of the scales are
`IsWallNormalizationSetting.scales_le` (`Normalization/Continuation.lean`); the Kato bound, the
passage from the quadrant to the half-plane and the bounds of the truncated profile are in
`GradientBound.lean`. `exists_isGlobalWallSolution` (`Closing.lean`) applies the theorem with
the conclusions of `Conclusions.lean` and the Hölder bound that it derives from the energy and
from `FiniteRankLipschitz`. No other module uses it.

## What stays open

The bounds on the life span are hypotheses of this module; `Closing.lean` proves them from the
bootstrap. Nothing else.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter Metric Boussinesq Boussinesq.BoundaryBlowup PDE PDE.Common
open HalfPlane (lifeSpan)
open scoped ENNReal NNReal Topology

set_option linter.missingDocs true

namespace IsWallNormalizationSetting

variable {Q : VorticityStreamFields} {v : ℝ → ℝ^2 → ℝ^2} {Tp : ℝ≥0∞} {J : Set ℝ}
  (h : IsWallNormalizationSetting Q v Tp J) {C₀ : ℝ} (hC₀ : 0 < C₀)
include h hC₀

/-- **The rescaled solution is global** when the bootstrap conclusions hold on its life span:
the dilation rate is `c̄_l`, the vorticity rate is within `100 E_*` of `c̄_ω`, the supports obey
Assumption 1, the solution is within `200 E_*` of the truncated profile, and the vorticity
perturbation is `1/2`-Hölder on bounded parts of the quadrant. This is the last step of the
closing of the bootstrap. Proof: if `T` were finite, the scales would be bounded above and below
on `[0, T)`, the vorticity would be bounded and `1/2`-Hölder on the closed upper half-plane, the
Kato bound would bound the velocity gradient, and the temperature gradient would be bounded;
this contradicts the continuation alternative. -/
theorem eq_top_of_forall_near {P : FrozenProfile} (hP : P.Spec) {χ : ℝ → ℝ}
    (hχ : IsTruncationCutoff χ) {ν : ℝ} (hν : 0 < ν) {T : ℝ≥0∞}
    (hlife : lifeSpan T = wallRescaledTimes Q J ∩ Ici 0)
    (hcont : T ≠ ⊤ → ∀ M ρ : ℝ, ρ < 1 / 16 → ¬ ∀ σ ∈ lifeSpan T,
      |(wallRescaling Q J C₀).spatialRate σ| ≤ M ∧ |(wallRescaling Q J C₀).vorticityRate σ| ≤ M ∧
      (∀ x ∈ upperHalfPlane ∩
          Metric.ball (0 : ℝ^2) (1 / (4 * (wallRescaling Q J C₀).spatialScale σ)),
        ‖fderiv ℝ (rescaledVelocity ((wallRescaling Q J C₀).spatialScale σ) (fun q ↦
          (wallRescaledSolution Q J C₀).streamFunction q σ)) x‖ ≤ M) ∧
      (∀ x ∈ upperHalfPlane,
        ‖fderiv ℝ (fun y ↦ (wallRescaledSolution Q J C₀).temperature y σ) x‖ ≤ M) ∧
      IsWallSupportedAt (wallRescaledSolution Q J C₀)
        (ρ / (wallRescaling Q J C₀).spatialScale σ) σ)
    (hcl : ∀ σ ∈ lifeSpan T, (wallRescaling Q J C₀).spatialRate σ = P.spatialRate)
    (hcω : ∀ σ ∈ lifeSpan T,
      |(wallRescaling Q J C₀).vorticityRate σ - P.vorticityRate| < 100 * (energyThreshold : ℝ))
    (hsmall : ∀ σ ∈ lifeSpan T, (wallRescaling Q J C₀).spatialScale σ *
      (1 + supportSize (wallRescaledSolution Q J C₀) 2 (wallRescaling Q J C₀).spatialScale σ) <
        1 / 4 ^ 6)
    (hslice : ∀ σ ∈ lifeSpan T,
      IsTangentiallyOdd (fun x ↦ (wallRescaledSolution Q J C₀).vorticity x σ) ∧
      ContDiff ℝ 2 (fun x ↦ (wallRescaledSolution Q J C₀).vorticity x σ))
    (hnear : ∀ σ ∈ lifeSpan T, ∀ x ∈ upperHalfPlane,
      |(wallRescaledSolution Q J C₀).vorticity x σ - (truncatedProfile P χ ν).1 x| ≤
          200 * energyThreshold ∧
        |(∂[(0 : Fin 2)] (fun y ↦ (wallRescaledSolution Q J C₀).temperature y σ)) x -
          (∂[(0 : Fin 2)] (truncatedProfile P χ ν).2) x| ≤ 200 * energyThreshold ∧
        |(∂[(1 : Fin 2)] (fun y ↦ (wallRescaledSolution Q J C₀).temperature y σ)) x -
          (∂[(1 : Fin 2)] (truncatedProfile P χ ν).2) x| ≤ 200 * energyThreshold)
    (hholder : ∀ R : ℝ, 0 < R → ∃ M : ℝ, 0 ≤ M ∧ ∀ σ ∈ lifeSpan T, ∀ x ∈ quadrant,
      ∀ z ∈ quadrant, ‖x‖ ≤ R → ‖z‖ ≤ R →
        |((wallRescaledSolution Q J C₀).vorticity x σ - (truncatedProfile P χ ν).1 x) -
          ((wallRescaledSolution Q J C₀).vorticity z σ - (truncatedProfile P χ ν).1 z)| ≤
            M * ‖x - z‖ ^ (1 / 2 : ℝ)) :
    T = ⊤ := by
  by_contra hT
  set D := wallRescaling Q J C₀ with hD
  set sol := wallRescaledSolution Q J C₀ with hsol_def
  set E : ℝ := (energyThreshold : ℝ) with hE
  have hE0 : 0 < E := by norm_num [hE, energyThreshold]
  set Tr := T.toReal with hTr
  have hmem {σ : ℝ} (hσ : σ ∈ lifeSpan T) : σ ∈ wallRescaledTimes Q J ∩ Ici 0 := hlife ▸ hσ
  have hσTr {σ : ℝ} (hσ : σ ∈ lifeSpan T) : σ ≤ Tr := by
    have h2 := hσ.2
    rw [← ENNReal.ofReal_toReal hT] at h2
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hσ.1).1 h2 |>.le
  have hsolr := h.isRescaledSolutionOn hC₀
  -- the scales on the finite interval
  set Mr : ℝ := |P.spatialRate| + |P.vorticityRate| + 100 * E with hMr
  have hMr0 : 0 ≤ Mr := by positivity
  have hrates {σ : ℝ} (hσ : σ ∈ lifeSpan T) :
      ∀ s ∈ Icc 0 σ, |D.spatialRate s| ≤ Mr ∧ |D.vorticityRate s| ≤ Mr := by
    intro s hs
    have hsT : s ∈ lifeSpan T :=
      ⟨hs.1, (ENNReal.ofReal_le_ofReal hs.2).trans_lt hσ.2⟩
    refine ⟨?_, ?_⟩
    · rw [hcl s hsT]
      linarith [abs_nonneg P.vorticityRate]
    · have := hcω s hsT
      have h1 : |D.vorticityRate s| ≤
          |D.vorticityRate s - P.vorticityRate| + |P.vorticityRate| := by
        have := abs_sub_abs_le_abs_sub (D.vorticityRate s) P.vorticityRate
        linarith
      linarith [abs_nonneg P.spatialRate]
  set e₀ := Real.exp (-(Mr * Tr)) with he₀
  set e₁ := Real.exp (Mr * Tr) with he₁
  have he₀pos : 0 < e₀ := Real.exp_pos _
  have hscales {σ : ℝ} (hσ : σ ∈ lifeSpan T) :
      e₀ ≤ D.vorticityScale σ ∧ D.vorticityScale σ ≤ e₁ ∧ C₀ * e₀ ≤ D.spatialScale σ := by
    obtain ⟨h1, h2, h3, -⟩ := h.scales_le hC₀ (hmem hσ) (hrates hσ)
    have hmono : Mr * σ ≤ Mr * Tr := mul_le_mul_of_nonneg_left (hσTr hσ) hMr0
    refine ⟨(Real.exp_le_exp.2 (by linarith)).trans h1, h2.trans (Real.exp_le_exp.2 hmono), ?_⟩
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hC₀.le).trans h3
  -- the support radius
  set R : ℝ := 1 / 4 ^ 6 / (C₀ * e₀) with hR
  have hRpos : 0 < R := by positivity
  have hsupp {σ : ℝ} (hσ : σ ∈ lifeSpan T) {x : ℝ^2} (hx : 0 ≤ x 1) (hxR : R ≤ ‖x‖) :
      sol.temperature x σ = 0 ∧ sol.vorticity x σ = 0 := by
    refine hsolr.eq_zero_of_scale_mul_lt (hmem hσ) (hsmall σ hσ) hx ?_
    have hL := hsolr.scale_pos σ (hmem hσ)
    refine le_trans ?_ hxR
    rw [hR]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (hscales hσ).2.2
  -- the bounds of the truncated profile
  obtain ⟨L₀, hL₀, hlip₀⟩ := exists_lipschitz_truncatedProfile_fst hP hχ hν
  obtain ⟨Lθ, hLθ, hθ₀⟩ := exists_abs_partialDeriv_truncatedProfile_snd_le hP hχ hν
  obtain ⟨Bω, hBω0, hBω⟩ : ∃ Bω : ℝ, 0 ≤ Bω ∧ ∀ x : ℝ^2, 0 ≤ x 1 →
      |(truncatedProfile P χ ν).1 x| ≤ Bω := by
    have hK : IsCompact (closedBall (0 : ℝ^2) (2 * ν) ∩ {x | 0 ≤ x 1}) :=
      (isCompact_closedBall _ _).inter_right
        (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous)
    obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn
      ((contDiffOn_truncatedProfile_fst hP hχ hν).continuousOn.mono inter_subset_right)
    refine ⟨max B₀ 0, le_max_right _ _, fun x hx ↦ ?_⟩
    by_cases hxν : ‖x‖ ≤ 2 * ν
    · have := hB₀ x ⟨mem_closedBall_zero_iff.2 hxν, hx⟩
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)
    · rw [(truncatedProfile_eq_zero hχ hν (le_of_lt (not_le.1 hxν))).1, abs_zero]
      exact le_max_right _ _
  set B : ℝ := Bω + 200 * E with hB
  have hB0 : 0 ≤ B := by positivity
  -- the vorticity on the closed upper half-plane
  have hbound {σ : ℝ} (hσ : σ ∈ lifeSpan T) : ∀ x : ℝ^2, 0 ≤ x 1 → |sol.vorticity x σ| ≤ B := by
    have hc : Continuous fun x ↦ sol.vorticity x σ := (hslice σ hσ).2.continuous
    have hopen : ∀ x ∈ upperHalfPlane, |sol.vorticity x σ| ≤ B := fun x hx ↦ by
      have h1 := (hnear σ hσ x hx).1
      have h2 := hBω x (le_of_lt (show 0 < x 1 from hx))
      have := abs_add_le ((truncatedProfile P χ ν).1 x)
        (sol.vorticity x σ - (truncatedProfile P χ ν).1 x)
      rw [add_sub_cancel] at this
      linarith
    intro x hx
    rcases eq_or_lt_of_le hx with hx0 | hxpos
    · set e : ℝ^2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
      have hpath : Tendsto (fun s : ℝ ↦ x + s • e) (𝓝[>] 0) (𝓝 x) := by
        have h0 : Tendsto (fun s : ℝ ↦ x + s • e) (𝓝 0) (𝓝 (x + (0 : ℝ) • e)) :=
          (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
        rw [zero_smul, add_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto ((continuous_abs.tendsto _).comp ((hc.tendsto x).comp hpath)) ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      refine hopen _ ?_
      change 0 < (x + s • e) 1
      simp [e, ← hx0, hs.out]
    · exact hopen x hxpos
  -- the Hölder bound on bounded parts of the quadrant
  obtain ⟨Mh, hMh0, hMh⟩ := hholder (3 * R) (by positivity)
  set Mq : ℝ := L₀ * √(6 * R) + Mh with hMq
  have hMq0 : 0 ≤ Mq := by positivity
  have hq {σ : ℝ} (hσ : σ ∈ lifeSpan T) : ∀ x ∈ quadrant, ∀ z ∈ quadrant, ‖x‖ ≤ 3 * R →
      ‖z‖ ≤ 3 * R → |sol.vorticity x σ - sol.vorticity z σ| ≤ Mq * ‖x - z‖ ^ (1 / 2 : ℝ) := by
    intro x hx z hz hxR hzR
    have hxz : ‖x - z‖ ≤ 6 * R := by
      have := norm_sub_le x z
      linarith
    have h1 : |(truncatedProfile P χ ν).1 x - (truncatedProfile P χ ν).1 z| ≤
        L₀ * √(6 * R) * ‖x - z‖ ^ (1 / 2 : ℝ) :=
      (hlip₀ x z (le_of_lt hx.2) (le_of_lt hz.2)).trans (mul_norm_le_mul_sqrt_mul_rpow hL₀ hxz)
    have h2 := hMh σ hσ x hx z hz hxR hzR
    have heq : sol.vorticity x σ - sol.vorticity z σ =
        ((truncatedProfile P χ ν).1 x - (truncatedProfile P χ ν).1 z) +
          ((sol.vorticity x σ - (truncatedProfile P χ ν).1 x) -
            (sol.vorticity z σ - (truncatedProfile P χ ν).1 z)) := by ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [hMq, add_mul]
    exact add_le_add h1 h2
  set MH : ℝ := 2 * Mq + 2 * B / √R with hMH
  have hMH0 : 0 ≤ MH := by positivity
  have hglob {σ : ℝ} (hσ : σ ∈ lifeSpan T) : ∀ x z : ℝ^2, 0 ≤ x 1 → 0 ≤ z 1 →
      |sol.vorticity x σ - sol.vorticity z σ| ≤ MH * ‖x - z‖ ^ (1 / 2 : ℝ) :=
    fun x z hx hz ↦ abs_sub_le_of_quadrant hRpos hMq0 hB0
      (hslice σ hσ).2.continuous.continuousOn (hslice σ hσ).1
      (fun y hy hyR ↦ (hsupp hσ hy hyR).2) (hbound hσ) (hq hσ) hx hz
  -- the Kato bound of the velocity gradient
  obtain ⟨K, hK0, hK⟩ := exists_norm_fderiv_rescaledVelocity_le_kato
  set Mv : ℝ := e₁ * (K * (1 + B / e₀ * Real.log (2 + MH / (e₀ * √(C₀ * e₀))) + B / e₀))
    with hMv
  have hvel {σ : ℝ} (hσ : σ ∈ lifeSpan T) : ∀ x ∈ upperHalfPlane ∩
      Metric.ball (0 : ℝ^2) (1 / (4 * D.spatialScale σ)),
      ‖fderiv ℝ (rescaledVelocity (D.spatialScale σ) (fun q ↦ sol.streamFunction q σ)) x‖ ≤
        Mv := by
    intro x hx
    obtain ⟨hω1, hω2, hl⟩ := hscales hσ
    have hL := hsolr.scale_pos σ (hmem hσ)
    have hω0 : 0 < D.vorticityScale σ := he₀pos.trans_le hω1
    have hk := hK h hC₀ (hmem hσ) hMH0
      (fun y hy hyr ↦ (hsolr.eq_zero_of_scale_mul_lt (hmem hσ) (hsmall σ hσ) hy hyr).2)
      (hbound hσ) (hglob hσ) x hx
    refine hk.trans ?_
    have hBd : B / D.vorticityScale σ ≤ B / e₀ := div_le_div_of_nonneg_left hB0 he₀pos hω1
    have hsq : √(C₀ * e₀) ≤ √(D.spatialScale σ) := Real.sqrt_le_sqrt hl
    have hden : e₀ * √(C₀ * e₀) ≤ D.vorticityScale σ * √(D.spatialScale σ) :=
      mul_le_mul hω1 hsq (Real.sqrt_nonneg _) hω0.le
    have hden0 : 0 < e₀ * √(C₀ * e₀) := mul_pos he₀pos (Real.sqrt_pos.2 (by positivity))
    have hMd : MH / (D.vorticityScale σ * √(D.spatialScale σ)) ≤ MH / (e₀ * √(C₀ * e₀)) :=
      div_le_div_of_nonneg_left hMH0 hden0 hden
    have hlog : Real.log (2 + MH / (D.vorticityScale σ * √(D.spatialScale σ))) ≤
        Real.log (2 + MH / (e₀ * √(C₀ * e₀))) :=
      Real.log_le_log (by positivity) (by linarith)
    have hMHq : 0 ≤ MH / (D.vorticityScale σ * √(D.spatialScale σ)) := by positivity
    have hlog0 : 0 ≤ Real.log (2 + MH / (D.vorticityScale σ * √(D.spatialScale σ))) :=
      Real.log_nonneg (by linarith)
    have hin : 1 + B / D.vorticityScale σ *
          Real.log (2 + MH / (D.vorticityScale σ * √(D.spatialScale σ))) +
        B / D.vorticityScale σ ≤
        1 + B / e₀ * Real.log (2 + MH / (e₀ * √(C₀ * e₀))) + B / e₀ := by
      have := mul_le_mul hBd hlog hlog0 (by positivity)
      linarith
    have hin0 : 0 ≤ 1 + B / D.vorticityScale σ *
        Real.log (2 + MH / (D.vorticityScale σ * √(D.spatialScale σ))) + B / D.vorticityScale σ :=
      by positivity
    calc D.vorticityScale σ * (K * (1 + B / D.vorticityScale σ *
            Real.log (2 + MH / (D.vorticityScale σ * √(D.spatialScale σ))) +
          B / D.vorticityScale σ))
        ≤ e₁ * (K * (1 + B / e₀ * Real.log (2 + MH / (e₀ * √(C₀ * e₀))) + B / e₀)) :=
          mul_le_mul hω2 (mul_le_mul_of_nonneg_left hin hK0) (mul_nonneg hK0 hin0)
            (Real.exp_pos _).le
      _ = Mv := rfl
  -- the temperature gradient
  have htemp {σ : ℝ} (hσ : σ ∈ lifeSpan T) : ∀ x ∈ upperHalfPlane,
      ‖fderiv ℝ (fun y ↦ sol.temperature y σ) x‖ ≤ 2 * (200 * E + Lθ) := by
    intro x hx
    refine norm_fderiv_le_of_abs_partialDeriv_sub_le (θ' := (truncatedProfile P χ ν).2)
      (fun i ↦ ?_) (fun i ↦ hθ₀ x hx i)
    fin_cases i
    · exact (hnear σ hσ x hx).2.1
    · exact (hnear σ hσ x hx).2.2
  -- the contradiction with the continuation alternative
  set M : ℝ := max (max |P.spatialRate| (|P.vorticityRate| + 100 * E))
    (max Mv (2 * (200 * E + Lθ))) with hM
  refine hcont hT M (1 / 4 ^ 6) (by norm_num) fun σ hσ ↦ ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hcl σ hσ]
    exact (le_max_left _ _).trans (le_max_left _ _)
  · have h1 := hcω σ hσ
    have h2 : |D.vorticityRate σ| ≤ |D.vorticityRate σ - P.vorticityRate| + |P.vorticityRate| := by
      have := abs_sub_abs_le_abs_sub (D.vorticityRate σ) P.vorticityRate
      linarith
    exact (show |D.vorticityRate σ| ≤ |P.vorticityRate| + 100 * E by linarith).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  · exact fun x hx ↦ (hvel hσ x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact fun x hx ↦ (htemp hσ x hx).trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact fun x hx hxr ↦ hsolr.eq_zero_of_scale_mul_lt (hmem hσ) (hsmall σ hσ) hx hxr

end IsWallNormalizationSetting

end Euler.BoundaryBlowup
