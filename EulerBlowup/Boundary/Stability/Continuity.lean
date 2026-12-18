/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.Improvement
public import EulerBlowup.Boundary.Normalization.ParticleField
public import EulerBlowup.Boundary.SupportPropagation

/-!
# Continuity of the bootstrap assumptions for the normalized rescaling

## Motivation

The closing of the Euler bootstrap is a continuity argument in time for Assumption 1' (the scale
times the support size is small) and Assumption 2 (the flow points outward on the circle
`|x| = ν/2`). Why can neither assumption fail suddenly? (step 4 of the Euler outline, the
persistence of the assumptions on the support and on the outflow; questions `bb-steps` and
`bb-euler`)

## The idea

For the normalized rescaling of a solution `P` of the physical system near the wall
(`IsWallNormalizationSetting`), with a constant dilation rate `c_l = c > 0`:

* the support over short times: from a time `σ₁` with `C_l (1 + S) ≤ m/2`, the support control of
  `SupportPropagation.lean` with the a priori support radius `ρ < 1/16` of the physical slices
  and a bound of the velocity on the half-disk of radius `1/(4 C_l)` over a compact interval of
  times keeps `C_l (1 + S) < m` on `[σ₁, σ₀ + h]`, with `h` uniform for `σ₁` near `σ₀`;
* the support control with the constants of the bootstrap: on `[0, t₀)`, Assumption 1' and the
  sublinear growth (6.115) of the velocity give
  `C_l (1 + S) ≤ ((1 + S(0))^δ_u + A / c)^(1/δ_u) C₀`, which is at most `m/2` by the choice of
  `C₀`;
* the flow on the circle `|x| = ν/2` is continuous in time, since there the rescaled velocity is
  `(C_ω/C_l) v(t(σ), C_l x)` for the particle field `v`. So an outward flow stays outward for a
  short time, and a lower bound of the flow before a time holds at that time.

## Main results

The theorems are in the namespace `IsWallNormalizationSetting`: they hold for every normalized
rescaling of a solution of the physical system near the wall.

* `IsWallNormalizationSetting.exists_scale_mul_lt_of_le_half`: the support over short times
  (all settings with a constant positive dilation rate, all `m > 0`).
* `IsWallNormalizationSetting.scale_mul_one_add_supportSize_le_half`: the support control with
  the constants of the bootstrap (all settings; Assumption 1' and the growth of the velocity on
  `[0, t₀)` are hypotheses).
* `wallOutflow` (definition) and `IsWallNormalizationSetting.outflow_eq_outflowField`: the flow
  `(c x + u) · x` through the circle written with the particle field, and its equality with the
  flow of the rescaled velocity on the circle.
* `IsWallNormalizationSetting.continuousOn_outflowField`: the flow is jointly continuous on
  `[0, σ₂] × ℝ²` (all settings).
* `IsWallNormalizationSetting.exists_forall_outflowField_pos`: Assumption 2 is open in time.
* `IsWallNormalizationSetting.le_outflowField_of_forall_lt`: a margin of the flow is closed in
  time.
* `IsWallNormalizationSetting.exists_eq_zero_of_hasWallSlicesOn`,
  `IsWallNormalizationSetting.exists_norm_rescaledVelocity_le`,
  `IsWallNormalizationSetting.antitoneOn_spatialScale`: the a priori support, a bound of the
  velocity on compact intervals of times, and the monotonicity of the scale.

## Relations

The setting `IsWallNormalizationSetting` and the rescaling `wallRescaling`,
`wallRescaledSolution` are in `Normalization/Rescaling.lean`. The support control is
`IsWallNormalizationSetting.isSupportControlled` and
`IsWallNormalizationSetting.scale_mul_one_add_supportSize_le_of_bootstrap`
(`Normalization/ParticleField.lean`) with `eq_zero_of_shift` (`SupportPropagation.lean`); the
identity of the rescaled velocity with the particle field is
`IsWallNormalizationSetting.smul_particle_eq_rescaledVelocity` (`Normalization/ParticleField.lean`).
The support lemmas `IsRescaledSolutionOn.eq_zero_of_supportSize_lt_norm` and
`IsRescaledSolutionOn.eq_zero_of_scale_mul_lt` are in `SupportTransport.lean`.

`exists_isGlobalWallSolution` (`Closing.lean`) uses the two support statements, the equality of
the flows and the openness and closedness of Assumption 2 as the hypotheses of the persistence
`forall_isSupportSmall_and_isOutgoing` (`Persistence.lean`). No other module uses them.

## What stays open

The sublinear growth of the velocity is a hypothesis of
`IsWallNormalizationSetting.scale_mul_one_add_supportSize_le_half`; `exists_velocityGrowth`
(`SublinearVelocity.lean`) proves it. The length `h` of the short interval is not computed: it
depends on a bound of the velocity on a compact set.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter Metric Boussinesq Boussinesq.BoundaryBlowup PDE.Analysis PDE.Analysis.ODE
open Boussinesq.HalfPlane (lifeSpan)
open scoped Topology NNReal ENNReal

set_option linter.missingDocs true

/-- The flow `(c x + u) · x` through the circle at a rescaled time, written with the particle
field: `(C_ω/C_l) v(t(σ), C_l x)` is the rescaled velocity on the half-disk of radius
`1/(4 C_l)`. -/
def wallOutflow (P : VorticityStreamFields) (v : ℝ → ℝ^2 → ℝ^2) (J : Set ℝ) (C₀ c σ : ℝ)
    (x : ℝ^2) : ℝ :=
  c * (x 0 * x 0 + x 1 * x 1) +
    ((((wallRescaling P J C₀).vorticityScale σ / (wallRescaling P J C₀).spatialScale σ) •
      v ((wallRescaling P J C₀).physicalTime σ) ((wallRescaling P J C₀).spatialScale σ • x)) 0 *
        x 0 +
      (((wallRescaling P J C₀).vorticityScale σ / (wallRescaling P J C₀).spatialScale σ) •
      v ((wallRescaling P J C₀).physicalTime σ) ((wallRescaling P J C₀).spatialScale σ • x)) 1 *
        x 1)

/-- The flow through the circle `(c x + u) · x = c |x|² + u · x`. -/
theorem outflow_eq (c : ℝ) (u x : ℝ^2) :
    (c * x 0 + u 0) * x 0 + (c * x 1 + u 1) * x 1 =
      c * (x 0 * x 0 + x 1 * x 1) + (u 0 * x 0 + u 1 * x 1) := by
  ring

/-- The half circle `{|x| = ν/2, y ≥ 0}` is compact. -/
theorem isCompact_halfCircle (ν : ℝ) : IsCompact {x : ℝ^2 | 0 ≤ x 1 ∧ ‖x‖ = ν / 2} := by
  refine (isCompact_sphere (0 : ℝ^2) (ν / 2)).of_isClosed_subset ?_ fun x hx ↦ ?_
  · exact (isClosed_le continuous_const
      (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous).inter
        (isClosed_eq continuous_norm continuous_const)
  · simpa [mem_sphere_zero_iff_norm] using hx.2

namespace IsWallNormalizationSetting

variable {P : VorticityStreamFields} {v : ℝ → ℝ^2 → ℝ^2} {Tp : ℝ≥0∞} {J : Set ℝ}
  (h : IsWallNormalizationSetting P v Tp J) {C₀ : ℝ} (hC₀ : 0 < C₀)
include h hC₀

/-- **The physical support bounds the rescaled support**: if the physical fields vanish outside
the disk of radius `ρ` at the clock time `t(σ)`, the rescaled fields vanish outside the disk of
radius `ρ / C_l(σ)`. -/
theorem eq_zero_of_isWallSupportedAt {σ ρ : ℝ} (hσ : σ ∈ wallRescaledTimes P J ∩ Ici 0)
    (hs : IsWallSupportedAt P ρ ((wallRescaling P J C₀).physicalTime σ)) {x : ℝ^2}
    (hx : 0 ≤ x 1) (hxr : ρ / (wallRescaling P J C₀).spatialScale σ ≤ ‖x‖) :
    (wallRescaledSolution P J C₀).temperature x σ = 0 ∧
      (wallRescaledSolution P J C₀).vorticity x σ = 0 := by
  set D := wallRescaling P J C₀
  have hL := (h.satisfiesDynamicRescalingLawsAt hC₀ hσ.1).spatialScale_pos
  have ht := h.physicalTime_mem_lifeSpan (C₀ := C₀) hσ.1 hσ.2
  have hy : 0 ≤ (D.spatialScale σ • x) 1 := by
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg hL.le hx
  have hn : ρ ≤ ‖D.spatialScale σ • x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL]
    rw [div_le_iff₀ hL] at hxr
    linarith
  obtain ⟨hθ, hω⟩ := hs _ hy hn
  rw [vorticity_wallRescaledSolution, temperature_wallRescaledSolution,
    P.reflectTimeZero_vorticity ht.1, P.reflectTimeZero_temperature ht.1, hω, hθ]
  simp

omit hC₀ in
/-- The times `[0, σ]` of a nonnegative rescaled time are rescaled times. -/
theorem Icc_subset_wallRescaledTimes {σ : ℝ} (hσ : σ ∈ wallRescaledTimes P J ∩ Ici 0) :
    Icc 0 σ ⊆ wallRescaledTimes P J :=
  h.ordConnected_wallRescaledTimes.out (h.zero_mem_wallRescaledTimes) hσ.1

/-- **The a priori support on compact intervals**: on `[0, σ₁]` the rescaled fields vanish outside
the disk of radius `ρ / C_l(σ)` for one radius `ρ ∈ (0, 1/16)`, by the slice classes of the
physical solution. -/
theorem exists_eq_zero_of_hasWallSlicesOn {k : ℕ} {α : ℝ≥0} (hslices : HasWallSlicesOn k α P Tp)
    {σ₁ : ℝ} (hσ₁ : σ₁ ∈ wallRescaledTimes P J ∩ Ici 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 16 ∧ ∀ σ ∈ Icc 0 σ₁, ∀ x : ℝ^2, 0 ≤ x 1 →
      ρ / (wallRescaling P J C₀).spatialScale σ ≤ ‖x‖ →
        (wallRescaledSolution P J C₀).temperature x σ = 0 ∧
          (wallRescaledSolution P J C₀).vorticity x σ = 0 := by
  set D := wallRescaling P J C₀
  have ht₁ := h.physicalTime_mem_lifeSpan (C₀ := C₀) hσ₁.1 hσ₁.2
  obtain ⟨ρ, hρ, hslice⟩ := hslices _ ht₁
  refine ⟨max ρ (1 / 32), lt_max_of_lt_right (by norm_num), max_lt hρ (by norm_num),
    fun σ hσ x hx hxr ↦ ?_⟩
  have hσmem : σ ∈ wallRescaledTimes P J ∩ Ici 0 :=
    ⟨h.Icc_subset_wallRescaledTimes hσ₁ hσ, hσ.1⟩
  have hmono := h.strictMonoOn_physicalTime hC₀
  have htσ : D.physicalTime σ ∈ Icc 0 (D.physicalTime σ₁) :=
    ⟨h.physicalTime_nonneg hσmem.1 hσ.1, hmono.monotoneOn hσmem.1 hσ₁.1 hσ.2⟩
  have hs : IsWallSupportedAt P (max ρ (1 / 32)) (D.physicalTime σ) := fun y hy hyr ↦ by
    have := (hslice _ htσ).support y hy ((le_max_left _ _).trans hyr)
    exact ⟨this.2, this.1⟩
  exact h.eq_zero_of_isWallSupportedAt hC₀ hσmem hs hx hxr

/-- **A crude bound of the velocity** on `[0, σ₁]`: the rescaled velocity is bounded on the
half-disk of radius `1/(4 C_l)`, where it is `(C_ω/C_l) v(t(σ), C_l x)` for the particle field `v`,
which is continuous on the compact set `[0, t(σ₁)] × B(0, 1/4)`. -/
theorem exists_norm_rescaledVelocity_le {σ₁ : ℝ} (hσ₁ : σ₁ ∈ wallRescaledTimes P J ∩ Ici 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ σ ∈ Icc 0 σ₁, ∀ x : ℝ^2, 0 ≤ x 1 →
      ‖x‖ < 1 / (4 * (wallRescaling P J C₀).spatialScale σ) →
        ‖rescaledVelocity ((wallRescaling P J C₀).spatialScale σ)
          (fun q ↦ (wallRescaledSolution P J C₀).streamFunction q σ) x‖ ≤ A := by
  set D := wallRescaling P J C₀
  have ht₁ := h.physicalTime_mem_lifeSpan (C₀ := C₀) hσ₁.1 hσ₁.2
  obtain ⟨K, hv⟩ := h.particle.lipschitz _ ht₁
  have hsub := h.Icc_subset_wallRescaledTimes hσ₁
  obtain ⟨Mv, hMv⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : ℝ^2) (1 / 4)))
    |>.exists_bound_of_continuousOn
      (hv.continuousOn.mono (prod_mono subset_rfl (subset_univ _)))
  have hratio : ContinuousOn (fun σ ↦ D.vorticityScale σ / D.spatialScale σ) (Icc 0 σ₁) :=
    ((h.continuousOn_vorticityScale hC₀).mono hsub).div
      ((h.continuousOn_spatialScale hC₀).mono hsub) fun σ hσ ↦
        ((h.satisfiesDynamicRescalingLawsAt hC₀ (hsub hσ)).spatialScale_pos).ne'
  obtain ⟨Ms, hMs⟩ := isCompact_Icc.exists_bound_of_continuousOn hratio
  refine ⟨max Ms 0 * max Mv 0, by positivity, fun σ hσ x hx hxr ↦ ?_⟩
  have hσmem : σ ∈ wallRescaledTimes P J ∩ Ici 0 := ⟨hsub hσ, hσ.1⟩
  have hL := (h.satisfiesDynamicRescalingLawsAt hC₀ hσmem.1).spatialScale_pos
  rw [← h.smul_particle_eq_rescaledVelocity hC₀ hσmem hx hxr, norm_smul]
  have hmono := h.strictMonoOn_physicalTime hC₀
  have htσ : D.physicalTime σ ∈ Icc 0 (D.physicalTime σ₁) :=
    ⟨h.physicalTime_nonneg hσmem.1 hσ.1, hmono.monotoneOn hσmem.1 hσ₁.1 hσ.2⟩
  have hy : D.spatialScale σ • x ∈ closedBall (0 : ℝ^2) (1 / 4) := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hL]
    rw [lt_div_iff₀ (by positivity)] at hxr
    linarith
  have h1 := hMv (D.physicalTime σ, D.spatialScale σ • x) ⟨htσ, hy⟩
  have h2 := hMs σ hσ
  exact mul_le_mul ((h2.trans (le_max_left _ _))) (h1.trans (le_max_left _ _)) (norm_nonneg _)
    (le_max_right _ _)

/-- On the nonnegative rescaled times the scale is antitone when the dilation rate is positive. -/
theorem antitoneOn_spatialScale {c : ℝ} (hc : 0 < c)
    (hcl : ∀ σ ∈ wallRescaledTimes P J ∩ Ici 0, (wallRescaling P J C₀).spatialRate σ = c)
    {σ₁ σ : ℝ} (hσ : σ ∈ wallRescaledTimes P J ∩ Ici 0) (hσ₁ : 0 ≤ σ₁) (hσ₁σ : σ₁ ≤ σ) :
    (wallRescaling P J C₀).spatialScale σ ≤ (wallRescaling P J C₀).spatialScale σ₁ := by
  set D := wallRescaling P J C₀
  have hsub : Icc σ₁ σ ⊆ wallRescaledTimes P J ∩ Ici 0 := fun r hr ↦
    ⟨h.ordConnected_wallRescaledTimes.out h.zero_mem_wallRescaledTimes hσ.1
      ⟨hσ₁.trans hr.1, hr.2⟩, hσ₁.trans hr.1⟩
  have hsol := h.isRescaledSolutionOn hC₀
  have hanti : AntitoneOn D.spatialScale (Icc σ₁ σ) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc σ₁ σ)
      (f' := fun r ↦ -D.spatialRate r * D.spatialScale r)
      (fun r hr ↦ (hsol.scale_hasDerivAt r (hsub hr)).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hsol.scale_hasDerivAt r (hsub (interior_subset hr))).hasDerivWithinAt)
      fun r hr ↦ ?_
    have hpos := hsol.scale_pos r (hsub (interior_subset hr))
    rw [hcl r (hsub (interior_subset hr))]
    nlinarith
  exact hanti ⟨le_rfl, hσ₁σ⟩ ⟨hσ₁σ, le_rfl⟩ hσ₁σ

/-- **The support over short times**: near a nonnegative rescaled time `σ₀` there is `h > 0` such
that from every `σ₁ ∈ (σ₀ - h, σ₀]` with `C_l (1 + S) ≤ m/2` the bound `C_l (1 + S) < m` holds on
`[σ₁, σ₀ + h]`. This is the step of the persistence of Assumption 1': the assumption with the
margin `m/2` survives a short time with the margin `m`. Proof: on a compact interval of times
beyond `σ₀` the velocity is bounded by some `A`, so in a time `s` the support radius grows at
most to `e^{cs} (1 + R + A s)`; for `s ≤ 2h` this is at most `45/32 (1 + R)`, and the scale does
not increase. -/
theorem exists_scale_mul_lt_of_le_half {k : ℕ} {α : ℝ≥0} (hslices : HasWallSlicesOn k α P Tp)
    {c : ℝ} (hc : 0 < c)
    (hcl : ∀ σ ∈ wallRescaledTimes P J ∩ Ici 0, (wallRescaling P J C₀).spatialRate σ = c)
    {σ₀ m : ℝ} (hσ₀ : σ₀ ∈ wallRescaledTimes P J ∩ Ici 0) (hm : 0 < m) :
    ∃ h > 0, ∀ σ₁ ∈ Icc 0 σ₀, σ₀ - h < σ₁ →
      (wallRescaling P J C₀).spatialScale σ₁ * (1 + supportSize (wallRescaledSolution P J C₀) 2
        (wallRescaling P J C₀).spatialScale σ₁) ≤ m / 2 →
      ∀ σ ∈ Icc σ₁ (σ₀ + h), σ ∈ wallRescaledTimes P J ∩ Ici 0 →
        (wallRescaling P J C₀).spatialScale σ * (1 + supportSize (wallRescaledSolution P J C₀) 2
          (wallRescaling P J C₀).spatialScale σ) < m := by
  set D := wallRescaling P J C₀
  set sol := wallRescaledSolution P J C₀
  -- a compact interval of rescaled times beyond `σ₀`
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 h.isOpen_wallRescaledTimes σ₀ hσ₀.1
  set σ₂ := σ₀ + ε / 2 with hσ₂
  have hσ₂ball : σ₂ ∈ ball σ₀ ε := by
    rw [mem_ball, Real.dist_eq, hσ₂, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    linarith
  have hσ₂0 : (0 : ℝ) ≤ σ₂ := by
    have := hσ₀.2
    simp only [mem_Ici] at this
    linarith
  have hσ₂mem : σ₂ ∈ wallRescaledTimes P J ∩ Ici 0 := ⟨hball hσ₂ball, hσ₂0⟩
  have hIcc := h.Icc_subset_wallRescaledTimes hσ₂mem
  have hIco : Ico 0 σ₂ ⊆ wallRescaledTimes P J := Ico_subset_Icc_self.trans hIcc
  have hsolT : IsRescaledSolutionOn sol D.spatialScale D.spatialRate D.vorticityRate
      D.temperatureRate (Ico 0 σ₂) :=
    (h.isRescaledSolutionOn hC₀).mono fun r hr ↦ ⟨hIco hr, hr.1⟩
  obtain ⟨ρ, hρ0, hρ, hsupp⟩ := h.exists_eq_zero_of_hasWallSlicesOn hC₀ hslices hσ₂mem
  obtain ⟨A, hA, hvel⟩ := h.exists_norm_rescaledVelocity_le hC₀ hσ₂mem
  obtain ⟨ζ, hζ, -⟩ := exists_isBallCutoff (E := ℝ^2) (ρ₂ := 1 / 8) (ρ₃ := 1 / 4) (by norm_num)
    (by norm_num)
  have hctl := h.isSupportControlled hC₀ hζ hρ0 (by linarith) (by norm_num) le_rfl hIco hc
    (fun σ hσ ↦ (hcl σ ⟨hIco hσ, hσ.1⟩).ge) (fun σ hσ ↦ hsupp σ (Ico_subset_Icc_self hσ)) hA
    (δ := 1) fun σ hσ x hx hxr ↦ by
      rw [sub_self, Real.rpow_zero, mul_one]
      refine hvel σ (Ico_subset_Icc_self hσ) x hx ?_
      rwa [div_div] at hxr
  -- the length of the short interval
  set h₀ := min (ε / 4) (min (1 / (16 * c)) (1 / (16 * (A + 1)))) with hh₀
  have hh₀pos : 0 < h₀ := lt_min (by linarith) (lt_min (by positivity) (by positivity))
  have hh₀ε : h₀ ≤ ε / 4 := min_le_left _ _
  have hh₀c : h₀ ≤ 1 / (16 * c) := (min_le_right _ _).trans (min_le_left _ _)
  have hh₀A : h₀ ≤ 1 / (16 * (A + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨h₀, hh₀pos, fun σ₁ hσ₁ hσ₁h hmargin σ hσ hσmem ↦ ?_⟩
  have hσσ₂ : σ < σ₂ := by linarith [hσ.2]
  set R := supportSize sol 2 D.spatialScale σ₁ with hRdef
  have hR1 : 1 ≤ R := one_le_supportSize _ _ _ _
  have hσ₁mem : σ₁ ∈ wallRescaledTimes P J ∩ Ici 0 :=
    ⟨hIcc ⟨hσ₁.1, hσ₁.2.trans (by linarith)⟩, hσ₁.1⟩
  have hR₀ : ∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ →
      sol.temperature y σ₁ = 0 ∧ sol.vorticity y σ₁ = 0 := fun y hy hyR ↦
    (h.isRescaledSolutionOn hC₀).eq_zero_of_supportSize_lt_norm hσ₁mem hy hyR
  set s := σ - σ₁ with hs
  have hs0 : 0 ≤ s := by linarith [hσ.1]
  have hs2 : s ≤ 2 * h₀ := by linarith [hσ.2]
  -- the bound of the region reached from the support at `σ₁`
  set Bd := Real.exp (c * s) * (1 + R + A * s) with hBd
  have hclc : ∀ r ∈ Icc 0 s, D.spatialRate (σ₁ + r) = c := by
    intro r hr
    have h1 : 0 ≤ σ₁ + r := by linarith [hr.1, hσ₁.1]
    have h2 : σ₁ + r ≤ σ₂ := by linarith [hr.2]
    exact hcl (σ₁ + r) ⟨hIcc ⟨h1, h2⟩, h1⟩
  have hbound : sublinearBound (fun r ↦ D.spatialRate (σ₁ + r)) A 1 R s ≤ Bd :=
    sublinearBound_one_le hA hs0 (by linarith)
      (continuousOn_const.congr fun r hr ↦ hclc r hr)
      (fun r hr ↦ by rw [hclc r hr]; exact hc.le) (fun r hr ↦ (hclc r hr).le)
  have hvanish : ∀ x : ℝ^2, 0 ≤ x 1 → Bd < 1 + ‖x‖ →
      sol.temperature x σ = 0 ∧ sol.vorticity x σ = 0 := fun x hx hlt ↦
    eq_zero_of_shift hsolT hc hA one_pos hctl hσ₁.1 (by linarith) hR₀ hσ.1 hσσ₂ hx
      (hbound.trans_lt hlt)
  -- the support radius at `σ`
  have hBd1 : 1 + R ≤ Bd := by
    have h1 : 1 ≤ Real.exp (c * s) := Real.one_le_exp_iff.2 (mul_nonneg hc.le hs0)
    have h2 : 1 + R ≤ 1 + R + A * s := by nlinarith
    nlinarith
  have hrad : supportRadius sol 2 (D.spatialScale σ) σ ≤ Bd - 1 := by
    refine le_of_forall_gt_imp_ge_of_dense fun ρ' hρ' ↦ csInf_le ⟨0, fun _ h ↦ h.1⟩
      ⟨by linarith, fun z hz hzρ ↦ hvanish z hz.2.1 (by linarith)⟩
  have hsize : 1 + supportSize sol 2 D.spatialScale σ ≤ Bd := by
    have hR0 : supportRadius sol 2 (D.spatialScale 0) 0 ≤ R :=
      ((le_max_right _ _).trans (le_max_left _ _) : supportRadius sol 2 (D.spatialScale 0) 0 ≤
        max (max (supportRadius sol 2 (D.spatialScale σ₁) σ₁)
          (supportRadius sol 2 (D.spatialScale 0) 0)) 1)
    change 1 + max (max (supportRadius sol 2 (D.spatialScale σ) σ)
      (supportRadius sol 2 (D.spatialScale 0) 0)) 1 ≤ Bd
    have : max (max (supportRadius sol 2 (D.spatialScale σ) σ)
        (supportRadius sol 2 (D.spatialScale 0) 0)) 1 ≤ Bd - 1 :=
      max_le (max_le hrad (by linarith)) (by linarith)
    linarith
  -- the factor of the short interval
  have hexp : Real.exp (c * s) ≤ 5 / 4 := by
    have hx : c * s ≤ 1 / 8 := by
      have : c * s ≤ c * (2 * h₀) := mul_le_mul_of_nonneg_left hs2 hc.le
      have : c * (2 * h₀) ≤ c * (2 * (1 / (16 * c))) :=
        mul_le_mul_of_nonneg_left (by linarith) hc.le
      have : c * (2 * (1 / (16 * c))) = 1 / 8 := by field_simp; ring
      linarith
    have h0 : 0 ≤ c * s := mul_nonneg hc.le hs0
    have := Real.abs_exp_sub_one_le (x := c * s) (by rw [abs_of_nonneg h0]; linarith)
    rw [abs_of_nonneg h0] at this
    have := (abs_le.1 this).2
    linarith
  have hAs : A * s ≤ 1 / 8 := by
    have h1 : A * s ≤ (A + 1) * (2 * h₀) := mul_le_mul (by linarith) hs2 hs0 (by linarith)
    have h2 : (A + 1) * (2 * h₀) ≤ (A + 1) * (2 * (1 / (16 * (A + 1)))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h3 : (A + 1) * (2 * (1 / (16 * (A + 1)))) = 1 / 8 := by field_simp; ring
    linarith
  have hBdR : Bd ≤ 45 / 32 * (1 + R) := by
    have h1 : 1 + R + A * s ≤ (1 + R) * (9 / 8) := by nlinarith
    have h2 : 0 ≤ 1 + R + A * s := by nlinarith
    calc Bd ≤ 5 / 4 * (1 + R + A * s) := mul_le_mul_of_nonneg_right hexp h2
      _ ≤ 5 / 4 * ((1 + R) * (9 / 8)) := by linarith
      _ = 45 / 32 * (1 + R) := by ring
  have hscale := h.antitoneOn_spatialScale hC₀ hc hcl hσmem hσ₁.1 hσ.1
  have hpos₁ := (h.isRescaledSolutionOn hC₀).scale_pos σ₁ hσ₁mem
  have hS1 := one_le_supportSize sol 2 D.spatialScale σ
  calc D.spatialScale σ * (1 + supportSize sol 2 D.spatialScale σ)
      ≤ D.spatialScale σ₁ * (45 / 32 * (1 + R)) :=
        mul_le_mul hscale (hsize.trans hBdR) (by linarith) hpos₁.le
    _ = 45 / 32 * (D.spatialScale σ₁ * (1 + R)) := by ring
    _ ≤ 45 / 32 * (m / 2) := by linarith
    _ < m := by linarith

/-- **The support control with the constants of the bootstrap** (Part I, Section 6.5): on
`[0, t₀)`, Assumption 1' (so the a priori support radius `4⁻⁶ / C_l`) and the growth (6.115)
give `C_l (1 + S) ≤ ((1 + S(0))^δ_u + A / c)^(1/δ_u) C₀`, which is at most `m/2` by the choice
of `C₀`. So Assumption 1' with the margin `m` improves to the margin `m/2` while the velocity
grows sublinearly. Proof: `scale_mul_one_add_supportSize_le_of_bootstrap` with a ball cutoff
between the radii `4⁻⁵` and `2 · 4⁻⁵`. -/
theorem scale_mul_one_add_supportSize_le_half {c A δu m : ℝ} (hc : 0 < c)
    (hcl : ∀ σ ∈ wallRescaledTimes P J ∩ Ici 0, (wallRescaling P J C₀).spatialRate σ = c)
    (hA : 0 ≤ A) (hδu : 0 < δu) (hm4 : m ≤ 1 / 4 ^ 6)
    (hC : ((1 + supportSize (wallRescaledSolution P J C₀) 2 (wallRescaling P J C₀).spatialScale 0)
      ^ δu + A / c) ^ (1 / δu) * C₀ ≤ m / 2)
    {t₀ : ℝ} (ht₀ : t₀ ∈ wallRescaledTimes P J ∩ Ici 0)
    (hsmall : ∀ t ∈ Ico 0 t₀, (wallRescaling P J C₀).spatialScale t *
      (1 + supportSize (wallRescaledSolution P J C₀) 2 (wallRescaling P J C₀).spatialScale t) < m)
    (hgrowth : ∀ t ∈ Ico 0 t₀, ∀ x : ℝ^2, 0 ≤ x 1 →
      ‖x‖ < 2 / 4 ^ 5 / (wallRescaling P J C₀).spatialScale t →
        ‖rescaledVelocity ((wallRescaling P J C₀).spatialScale t)
          (fun q ↦ (wallRescaledSolution P J C₀).streamFunction q t) x‖ ≤
            A * (1 + ‖x‖) ^ (1 - δu)) :
    ∀ t ∈ Ico 0 t₀, (wallRescaling P J C₀).spatialScale t *
      (1 + supportSize (wallRescaledSolution P J C₀) 2 (wallRescaling P J C₀).spatialScale t) ≤
        m / 2 := by
  have hIco : Ico 0 t₀ ⊆ wallRescaledTimes P J :=
    Ico_subset_Icc_self.trans (h.Icc_subset_wallRescaledTimes ht₀)
  obtain ⟨ζ, hζ, -⟩ := exists_isBallCutoff (E := ℝ^2) (ρ₂ := 1 / 4 ^ 5) (ρ₃ := 2 / 4 ^ 5)
    (by norm_num) (by norm_num)
  intro t ht
  refine (h.scale_mul_one_add_supportSize_le_of_bootstrap hC₀ hζ hIco hc
    (fun σ hσ ↦ (hcl σ ⟨hIco hσ, hσ.1⟩).ge) (fun σ hσ x hx hxr ↦ ?_) hA hδu hgrowth ht).trans hC
  exact (h.isRescaledSolutionOn hC₀).eq_zero_of_scale_mul_lt ⟨hIco hσ, hσ.1⟩
    ((hsmall σ hσ).trans_le hm4) hx hxr

/-- On the circle `|x| = ν/2` inside the half-disk of radius `1/(4 C_l)`, the flow through the
circle is `wallOutflow`. -/
theorem outflow_eq_outflowField {c ν σ : ℝ} (hσ : σ ∈ wallRescaledTimes P J ∩ Ici 0)
    (hν : 2 * (wallRescaling P J C₀).spatialScale σ * ν < 1) {x : ℝ^2} (hx : 0 ≤ x 1)
    (hxν : ‖x‖ = ν / 2) :
    (c * x 0 + rescaledVelocity ((wallRescaling P J C₀).spatialScale σ)
        (fun q ↦ (wallRescaledSolution P J C₀).streamFunction q σ) x 0) * x 0 +
      (c * x 1 + rescaledVelocity ((wallRescaling P J C₀).spatialScale σ)
        (fun q ↦ (wallRescaledSolution P J C₀).streamFunction q σ) x 1) * x 1 =
    wallOutflow P v J C₀ c σ x := by
  have hL := (h.satisfiesDynamicRescalingLawsAt hC₀ hσ.1).spatialScale_pos
  have hxr : ‖x‖ < 1 / (4 * (wallRescaling P J C₀).spatialScale σ) := by
    rw [hxν, lt_div_iff₀ (by positivity)]
    linarith
  rw [outflow_eq, ← h.smul_particle_eq_rescaledVelocity hC₀ hσ hx hxr]
  rfl

/-- The flow field through the circle is jointly continuous on `[0, σ₂] × ℝ²`. -/
theorem continuousOn_outflowField (c : ℝ) {σ₂ : ℝ} (hσ₂ : σ₂ ∈ wallRescaledTimes P J ∩ Ici 0) :
    ContinuousOn (fun p : ℝ × ℝ^2 ↦ wallOutflow P v J C₀ c p.1 p.2) (Icc 0 σ₂ ×ˢ univ) := by
  set D := wallRescaling P J C₀
  have hsub := h.Icc_subset_wallRescaledTimes hσ₂
  have ht₂ := h.physicalTime_mem_lifeSpan (C₀ := C₀) hσ₂.1 hσ₂.2
  obtain ⟨K, hv⟩ := h.particle.lipschitz _ ht₂
  have hmono := h.strictMonoOn_physicalTime hC₀
  have hsc : ContinuousOn (fun p : ℝ × ℝ^2 ↦ D.spatialScale p.1) (Icc 0 σ₂ ×ˢ univ) :=
    ((h.continuousOn_spatialScale hC₀).mono hsub).comp continuousOn_fst fun p hp ↦ hp.1
  have hvs : ContinuousOn (fun p : ℝ × ℝ^2 ↦ D.vorticityScale p.1) (Icc 0 σ₂ ×ˢ univ) :=
    ((h.continuousOn_vorticityScale hC₀).mono hsub).comp continuousOn_fst fun p hp ↦ hp.1
  have hpt : ContinuousOn (fun p : ℝ × ℝ^2 ↦ D.physicalTime p.1) (Icc 0 σ₂ ×ˢ univ) :=
    ((h.contDiffOn_physicalTime hC₀).continuousOn.mono hsub).comp continuousOn_fst
      fun p hp ↦ hp.1
  have hratio : ContinuousOn (fun p : ℝ × ℝ^2 ↦ D.vorticityScale p.1 / D.spatialScale p.1)
      (Icc 0 σ₂ ×ˢ univ) :=
    hvs.div hsc fun p hp ↦
      ((h.satisfiesDynamicRescalingLawsAt hC₀ (hsub hp.1)).spatialScale_pos).ne'
  have hvel : ContinuousOn (fun p : ℝ × ℝ^2 ↦ v (D.physicalTime p.1) (D.spatialScale p.1 • p.2))
      (Icc 0 σ₂ ×ˢ univ) := by
    refine hv.continuousOn.comp (hpt.prodMk (hsc.smul continuousOn_snd)) fun p hp ↦ ?_
    have hp1 : p.1 ∈ wallRescaledTimes P J ∩ Ici 0 := ⟨hsub hp.1, hp.1.1⟩
    exact ⟨⟨h.physicalTime_nonneg (C₀ := C₀) hp1.1 hp.1.1, hmono.monotoneOn hp1.1 hσ₂.1 hp.1.2⟩,
      mem_univ _⟩
  have hu := hratio.smul hvel
  have hcomp : ∀ i : Fin 2, ContinuousOn (fun p : ℝ × ℝ^2 ↦
      ((D.vorticityScale p.1 / D.spatialScale p.1) •
        v (D.physicalTime p.1) (D.spatialScale p.1 • p.2)) i) (Icc 0 σ₂ ×ˢ univ) := fun i ↦
    (EuclideanSpace.proj i : ℝ^2 →L[ℝ] ℝ).continuous.comp_continuousOn hu
  have hx : ∀ i : Fin 2, ContinuousOn (fun p : ℝ × ℝ^2 ↦ p.2 i) (Icc 0 σ₂ ×ˢ univ) := fun i ↦
    ((EuclideanSpace.proj i : ℝ^2 →L[ℝ] ℝ).continuous.comp continuous_snd).continuousOn
  exact (continuousOn_const.mul (((hx 0).mul (hx 0)).add ((hx 1).mul (hx 1)))).add
    (((hcomp 0).mul (hx 0)).add ((hcomp 1).mul (hx 1)))

/-- **The flow stays outward for a short time** (the openness of Assumption 2): if the flow is
positive on the half circle `|x| = ν/2` at the time `σ₀`, it is positive there on `[σ₀, σ₀ + h₀)`
for some `h₀ > 0`. Proof: the flow is jointly continuous and the half circle is compact. -/
theorem exists_forall_outflowField_pos {c ν σ₀ : ℝ}
    (hσ₀ : σ₀ ∈ wallRescaledTimes P J ∩ Ici 0)
    (hpos : ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ = ν / 2 → 0 < wallOutflow P v J C₀ c σ₀ x) :
    ∃ h₀ > 0, ∀ σ ∈ Ico σ₀ (σ₀ + h₀), ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ = ν / 2 →
      0 < wallOutflow P v J C₀ c σ x := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 h.isOpen_wallRescaledTimes σ₀ hσ₀.1
  set σ₂ := σ₀ + ε / 2 with hσ₂
  have hσ₂ball : σ₂ ∈ ball σ₀ ε := by
    rw [mem_ball, Real.dist_eq, hσ₂, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    linarith
  have hσ₀0 : (0 : ℝ) ≤ σ₀ := hσ₀.2
  have hσ₂mem : σ₂ ∈ wallRescaledTimes P J ∩ Ici 0 :=
    ⟨hball hσ₂ball, show (0 : ℝ) ≤ σ₂ by linarith⟩
  have hσ₀σ₂ : σ₀ ∈ Icc 0 σ₂ := ⟨hσ₀0, by linarith⟩
  have h0σ₂ : (0 : ℝ) ≤ σ₂ := hσ₂mem.2
  have hcont := h.continuousOn_outflowField hC₀ c hσ₂mem
  set G : ℝ → ℝ^2 → ℝ := fun σ x ↦ wallOutflow P v J C₀ c (projIcc 0 σ₂ h0σ₂ σ) x with hG
  have hGc : Continuous fun p : ℝ × ℝ^2 ↦ G p.1 p.2 := by
    have hpr : Continuous fun p : ℝ × ℝ^2 ↦ ((projIcc 0 σ₂ h0σ₂ p.1 : ℝ), p.2) :=
      (continuous_subtypeVal.comp (continuous_projIcc.comp continuous_fst)).prodMk
        continuous_snd
    exact hcont.comp_continuous hpr fun p ↦ ⟨(projIcc 0 σ₂ h0σ₂ p.1).property, mem_univ _⟩
  have hev : ∀ᶠ σ in 𝓝 σ₀, ∀ x ∈ {x : ℝ^2 | 0 ≤ x 1 ∧ ‖x‖ = ν / 2}, 0 < G σ x := by
    refine (isCompact_halfCircle ν).eventually_forall_of_forall_eventually fun x hx ↦ ?_
    have h0 : 0 < G σ₀ x := by
      simp only [hG, projIcc_of_mem _ hσ₀σ₂]
      exact hpos x hx.1 hx.2
    exact hGc.continuousAt.eventually (lt_mem_nhds h0)
  obtain ⟨δ, hδ, hδev⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), fun σ hσ x hx hxν ↦ ?_⟩
  have hσd : dist σ σ₀ < δ := by
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hσ.1])]
    linarith [hσ.2, min_le_left δ (ε / 2)]
  have hσI : σ ∈ Icc 0 σ₂ := ⟨by linarith [hσ.1], by linarith [hσ.2, min_le_right δ (ε / 2)]⟩
  have := hδev hσd x ⟨hx, hxν⟩
  simpa [hG, projIcc_of_mem _ hσI] using this

/-- **The outward margin passes to the limit** (the closedness of Assumption 2): if the flow is at
least `μ` on the half circle at all times of `[0, σ₀)`, it is at least `μ` at `σ₀`. Proof: the
flow at a fixed point is continuous in time on `[0, σ₀]`. -/
theorem le_outflowField_of_forall_lt {c ν μ σ₀ : ℝ} (hσ₀ : σ₀ ∈ wallRescaledTimes P J ∩ Ici 0)
    (hσ₀pos : 0 < σ₀)
    (hμ : ∀ σ ∈ Ico 0 σ₀, ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ = ν / 2 → μ ≤ wallOutflow P v J C₀ c σ x)
    {x : ℝ^2} (hx : 0 ≤ x 1) (hxν : ‖x‖ = ν / 2) : μ ≤ wallOutflow P v J C₀ c σ₀ x := by
  have hcont := h.continuousOn_outflowField hC₀ c hσ₀
  have hσ : ContinuousOn (fun σ ↦ wallOutflow P v J C₀ c σ x) (Icc 0 σ₀) :=
    hcont.comp (continuousOn_id.prodMk continuousOn_const) fun σ hσ ↦ ⟨hσ, mem_univ _⟩
  have hw : ContinuousWithinAt (fun σ ↦ wallOutflow P v J C₀ c σ x) (Ico 0 σ₀) σ₀ :=
    (hσ σ₀ ⟨hσ₀pos.le, le_rfl⟩).mono Ico_subset_Icc_self
  have hcl : σ₀ ∈ closure (Ico 0 σ₀) := by
    rw [closure_Ico hσ₀pos.ne]
    exact ⟨hσ₀pos.le, le_rfl⟩
  exact ContinuousWithinAt.closure_le hcl continuousWithinAt_const hw fun σ hσ ↦ hμ σ hσ x hx hxν

end IsWallNormalizationSetting

end Euler.BoundaryBlowup
