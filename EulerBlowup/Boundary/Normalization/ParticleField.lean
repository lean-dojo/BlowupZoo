/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Normalization.Rescaling
public import EulerBlowup.Boundary.SupportControl
public import PDE.Analysis.Calculus.BallCutoff
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The particle field of the normalized rescaled solution and the support control

## Motivation

The rescaled solution lives in a cell of size `1/C_l` that grows as the scale `C_l` tends to
zero, and the estimates of the cylinder hold only while the support stays well inside the cell.
Why does the product `C_l S` of the scale and the support size stay below a multiple of the
initial scale? The support is transported by a field, and this module builds that field for
the rescaled system and checks the hypotheses of the support control (step 1 of the Euler
outline, the normalized dynamic rescaling equations, used in step 4; question `bb-steps`).

## The idea

Let `v` be the particle field of a solution `P` of the physical system near the wall and
`wallRescaling P J C₀` its normalized rescaling, with scales `C_l`, `C_ω`, the clock `t` and the
dilation rate `c_l`. With a cutoff `ζ` equal to `1` on the ball of radius `ρ₂` and to `0`
outside the ball of radius `ρ₃` (`PDE.Analysis.IsBallCutoff`), the field

```text
ṽ(σ, x) = c_l(σ) x + (C_ω(σ) / C_l(σ)) ζ(C_l(σ) x) v(t(σ), C_l(σ) x)
```

is the transport field `c_l x + ũ` of the rescaled system where `|x| < ρ₂ / C_l` (`v` is the
velocity on the half-disk of radius `1/4` and `ρ₃ ≤ 1/4`), it is the dilation `c_l x` where
`|x| ≥ ρ₃ / C_l`, it is tangent to the wall, and it is jointly continuous and uniformly
Lipschitz on compact intervals of the rescaled times: the second term is `C_ω(σ)` times a
Lipschitz function of `C_l(σ) x` divided by `C_l(σ)`, so its Lipschitz constant is `C_ω(σ)`
times that of `ζ v(t)` and does not degenerate as `C_l → 0`.

On an interval `[0, T')` of rescaled times where the bootstrap gives `c_l ≥ c₀ > 0`, an a
priori support radius `ρ₁ / C_l` with `ρ₁ < ρ₂`, and the sublinear growth
`|ũ(x)| ≤ A (1 + |x|)^(1 - δ)` of the rescaled velocity on the half-disk of radius `ρ₃ / C_l`,
these are the hypotheses `IsSupportControlled` of the support control, and so
`C_l(t) (1 + S(t)) ≤ ((1 + S(0))^δ + A / c₀)^(1/δ) C_l(0)`. For Part I, Section 6.5, the radii
are `ρ₁ = 4⁻⁶`, `ρ₂ = 4⁻⁵`, `ρ₃ = 2 · 4⁻⁵ < 1/256`, inside the region `|x| < 1 / (256 C_l)` of
the velocity estimates.

## Main results

* `rescaledParticleField`: the particle field of the rescaled system (definition).
* `IsWallNormalizationSetting.smul_particle_eq_rescaledVelocity`: on the half-disk of radius
  `1/(4 C_l)` the scaled particle field is the rescaled velocity (**all** settings and
  nonnegative rescaled times).
* `IsWallNormalizationSetting.rescaledParticleField_tangent`,
  `IsWallNormalizationSetting.exists_isLipschitzFieldOn_rescaledParticleField`: the rescaled
  particle field is tangent to the wall and is a Lipschitz field on compact intervals, for
  **all** cutoffs between balls of radii `ρ₂ < ρ₃ ≤ 1/4`.
* `IsWallNormalizationSetting.isSupportControlled`: the hypotheses of the support control, for
  **all** settings, radii `0 < ρ₁ < ρ₂ < ρ₃ ≤ 1/4` and intervals with `c_l ≥ c₀ > 0`, the a
  priori support and the sublinear growth as hypotheses.
* `IsWallNormalizationSetting.scale_mul_one_add_supportSize_le`: the support control, for
  `δ > 0` (the same scope).
* `IsWallNormalizationSetting.scale_mul_one_add_supportSize_le_of_bootstrap`: its case with the
  radii of Part I, Section 6.5, a one-line corollary (**all** settings; one choice of the radii).
* `IsWallNormalizationSetting.strictMonoOn_physicalTime`: the clock is strictly increasing (**all**
  settings and `C₀ > 0`).

## Relations

The general support control is `scale_mul_one_add_supportSize_le` with `IsSupportControlled`
(`SupportControl.lean`, `SupportTransport.lean`), and the support size is `supportSize`
(`Support.lean`). The setting and the scale laws are from `Rescaling.lean`, the stagnation
point `IsWallParticleField.apply_zero` from `OriginJets.lean`, and the velocity of a dilated
stream `rescaledVelocity_const_mul_comp_smul` from `Scaling.lean`.

`Stability/Continuity.lean` uses the support control with the radii of the bootstrap and the
identification of the particle field with the rescaled velocity. `Stability/WallHistory.lean`
uses the rescaled particle field with its Lipschitz bound and tangency for the history of the
solution.

## What stays open

The lower bound `c_l ≥ c₀`, the a priori support radius and the sublinear growth of the
velocity are hypotheses here; the bootstrap proves them. The constants `A` and `c₀` are not
computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Definition 6.2 and Section 6.5.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter Metric Boussinesq Boussinesq.BoundaryBlowup PDE.Analysis PDE.Analysis.ODE
open Boussinesq.HalfPlane (lifeSpan)
open scoped Topology NNReal ENNReal

set_option linter.missingDocs true

/-! ### The rescaled particle field -/

/-- **The particle field of the rescaled system**:
`ṽ(σ, x) = c_l(σ) x + (C_ω(σ) / C_l(σ)) ζ(C_l(σ) x) v(t(σ), C_l(σ) x)`. -/
def rescaledParticleField (D : DynamicRescalingData) (v : ℝ → ℝ^2 → ℝ^2) (ζ : ℝ^2 → ℝ)
    (σ : ℝ) (x : ℝ^2) : ℝ^2 :=
  D.spatialRate σ • x + (D.vorticityScale σ / D.spatialScale σ) •
    (ζ (D.spatialScale σ • x) • v (D.physicalTime σ) (D.spatialScale σ • x))

namespace IsWallNormalizationSetting

variable {P : VorticityStreamFields} {v : ℝ → ℝ^2 → ℝ^2} {T : ℝ≥0∞} {J : Set ℝ}
  (h : IsWallNormalizationSetting P v T J) {C₀ : ℝ} (hC₀ : 0 < C₀)
include h hC₀

/-- The clock is strictly increasing on the rescaled times. -/
theorem strictMonoOn_physicalTime :
    StrictMonoOn (wallRescaling P J C₀).physicalTime (wallRescaledTimes P J) :=
  strictMonoOn_of_hasDerivWithinAt_pos h.ordConnected_wallRescaledTimes.convex
    (h.contDiffOn_physicalTime hC₀).continuousOn
    (fun _ hσ ↦ (h.satisfiesDynamicRescalingLawsAt hC₀ (interior_subset hσ))
      |>.physicalTime_hasDerivAt.hasDerivWithinAt)
    fun _ _ ↦ DynamicRescalingData.physicalVorticityScale_pos _ _

/-- **On the half-disk of radius `1/(4 C_l)` the scaled particle field is the rescaled
velocity**: `(C_ω / C_l) v(t, C_l x) = ũ(x)` on the closed upper half-plane, at the nonnegative
rescaled times. Proof: the particle field is the velocity of the cell on the half-disk of radius
`1/4`, and the velocity of the dilated stream function is the dilated velocity. -/
theorem smul_particle_eq_rescaledVelocity {σ : ℝ} (hσ : σ ∈ wallRescaledTimes P J ∩ Ici 0)
    {x : ℝ^2} (hx : 0 ≤ x 1) (hxr : ‖x‖ < 1 / (4 * (wallRescaling P J C₀).spatialScale σ)) :
    ((wallRescaling P J C₀).vorticityScale σ / (wallRescaling P J C₀).spatialScale σ) •
        v ((wallRescaling P J C₀).physicalTime σ) ((wallRescaling P J C₀).spatialScale σ • x) =
      rescaledVelocity ((wallRescaling P J C₀).spatialScale σ)
        (fun q ↦ (wallRescaledSolution P J C₀).streamFunction q σ) x := by
  set D := wallRescaling P J C₀
  have hL := (h.satisfiesDynamicRescalingLawsAt hC₀ hσ.1).spatialScale_pos
  have ht := h.physicalTime_mem_lifeSpan (C₀ := C₀) hσ.1 hσ.2
  have hy : 0 ≤ (D.spatialScale σ • x) 1 := by
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg hL.le hx
  have hn : ‖D.spatialScale σ • x‖ < 1 / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL]
    rw [lt_div_iff₀ (by positivity)] at hxr
    linarith
  have hφ := h.solution.regularity.streamFunction_spatial_contDiff ht
  have hfun : (fun q ↦ (wallRescaledSolution P J C₀).streamFunction q σ) =
      fun y ↦ D.vorticityScale σ / D.spatialScale σ ^ 2 *
        P.streamFunction (D.spatialScale σ • y) (D.physicalTime σ) :=
    rfl
  rw [h.particle.eq_velocity _ ht _ hy hn, hfun,
    rescaledVelocity_const_mul_comp_smul (hφ.differentiable (by norm_num)) _ hL.ne' (one_mul _)]

omit hC₀ in
/-- The rescaled particle field is tangent to the wall at the nonnegative rescaled times. -/
theorem rescaledParticleField_tangent (ζ : ℝ^2 → ℝ) {σ : ℝ}
    (hσ : σ ∈ wallRescaledTimes P J ∩ Ici 0) {x : ℝ^2} (hx : x 1 = 0) :
    rescaledParticleField (wallRescaling P J C₀) v ζ σ x 1 = 0 := by
  set D := wallRescaling P J C₀
  have ht := h.physicalTime_mem_lifeSpan (C₀ := C₀) hσ.1 hσ.2
  have hy : (D.spatialScale σ • x) 1 = 0 := by simp [hx]
  have hv := h.particle.tangent _ ht _ hy
  simp only [rescaledParticleField, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx, mul_zero,
    zero_add]
  exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ hv)

/-- **The rescaled particle field is a Lipschitz field** on every interval `[0, t₁]` of
nonnegative rescaled times, for a cutoff between two balls of radii `ρ₂ < ρ₃ ≤ 1/4`. Proof:
`ζ v(t)` is Lipschitz with a constant uniform in `t`, because `v(t, 0) = 0`; the factor
`C_ω / C_l` and the dilation by `C_l` leave the constant `C_ω` times that of `ζ v(t)`; the rate
`c_l` and the scale `C_ω` are bounded on the compact interval. -/
theorem exists_isLipschitzFieldOn_rescaledParticleField {ζ : ℝ^2 → ℝ} {ρ₂ ρ₃ : ℝ}
    (hζ : IsBallCutoff ζ ρ₂ ρ₃) (hρ₃ : 0 ≤ ρ₃) {t₁ : ℝ}
    (ht₁ : Icc 0 t₁ ⊆ wallRescaledTimes P J) (ht₁0 : 0 ≤ t₁) :
    ∃ K : ℝ≥0, IsLipschitzFieldOn (rescaledParticleField (wallRescaling P J C₀) v ζ) 0 t₁ K := by
  set D := wallRescaling P J C₀
  have hmem : ∀ σ ∈ Icc 0 t₁, σ ∈ wallRescaledTimes P J ∩ Ici 0 := fun σ hσ ↦ ⟨ht₁ hσ, hσ.1⟩
  have hb := h.physicalTime_mem_lifeSpan (C₀ := C₀) (ht₁ ⟨ht₁0, le_rfl⟩) ht₁0
  obtain ⟨Kv, hKv⟩ := h.particle.lipschitz _ hb
  have hmono := h.strictMonoOn_physicalTime hC₀
  have ht : ∀ σ ∈ Icc 0 t₁, D.physicalTime σ ∈ Icc 0 (D.physicalTime t₁) := fun σ hσ ↦
    ⟨h.physicalTime_nonneg (hmem σ hσ).1 hσ.1,
      hmono.monotoneOn (ht₁ hσ) (ht₁ ⟨ht₁0, le_rfl⟩) hσ.2⟩
  have hc : IsCompact (Icc (0 : ℝ) t₁) := isCompact_Icc
  have hcl : ContinuousOn D.spatialRate (Icc 0 t₁) := h.continuousOn_spatialRate.mono ht₁
  have hCω : ContinuousOn D.vorticityScale (Icc 0 t₁) :=
    (h.continuousOn_vorticityScale hC₀).mono ht₁
  have hCl : ContinuousOn D.spatialScale (Icc 0 t₁) := (h.continuousOn_spatialScale hC₀).mono ht₁
  have htc : ContinuousOn D.physicalTime (Icc 0 t₁) :=
    (h.contDiffOn_physicalTime hC₀).continuousOn.mono ht₁
  obtain ⟨Mcl, hMcl⟩ := hc.exists_bound_of_continuousOn hcl
  obtain ⟨Mω, hMω⟩ := hc.exists_bound_of_continuousOn hCω
  obtain ⟨Kζ, hKζ⟩ := hζ.lipschitz
  -- the Lipschitz constant of `ζ v(t)`
  set LF : ℝ := Kζ * (Kv * ρ₃) + Kv
  have hLF0 : 0 ≤ LF := by positivity
  have hF : ∀ σ ∈ Icc 0 t₁, LipschitzWith (Real.toNNReal LF)
      (fun y ↦ ζ y • v (D.physicalTime σ) y) := by
    intro σ hσ
    have hv := hKv.lipschitzWith _ (ht σ hσ)
    have hv0 : v (D.physicalTime σ) 0 = 0 :=
      h.particle.apply_zero h.solution (Boussinesq.HalfPlane.Icc_subset_lifeSpan hb (ht σ hσ))
        |> fun h0 ↦ by simpa using h0
    refine lipschitzWith_smul_of_eq_zero hKζ (fun y ↦ ?_) hζ.eq_zero hv (fun y hy ↦ ?_)
      (by positivity)
    · rw [abs_of_nonneg (hζ.nonneg y)]
      exact hζ.le_one y
    · have := hv.dist_le_mul y 0
      rw [dist_eq_norm, dist_eq_norm, hv0, sub_zero, sub_zero] at this
      calc ‖v (D.physicalTime σ) y‖ ≤ Kv * ‖y‖ := this
        _ ≤ Kv * ρ₃ := by gcongr
  refine ⟨Real.toNNReal (Mcl + Mω * LF), ⟨?_, fun σ hσ ↦ ?_⟩⟩
  · -- joint continuity
    have hσ1 : ContinuousOn (fun p : ℝ × ℝ^2 ↦ p.1) (Icc 0 t₁ ×ˢ univ) :=
      continuous_fst.continuousOn
    have hmaps : MapsTo (fun p : ℝ × ℝ^2 ↦ p.1) (Icc 0 t₁ ×ˢ univ) (Icc 0 t₁) :=
      fun p hp ↦ hp.1
    have hsx : ContinuousOn (fun p : ℝ × ℝ^2 ↦ D.spatialScale p.1 • p.2) (Icc 0 t₁ ×ˢ univ) :=
      (hCl.comp hσ1 hmaps).smul continuous_snd.continuousOn
    have hvc : ContinuousOn (fun p : ℝ × ℝ^2 ↦
        v (D.physicalTime p.1) (D.spatialScale p.1 • p.2)) (Icc 0 t₁ ×ˢ univ) := by
      refine hKv.continuousOn.comp ((htc.comp hσ1 hmaps).prodMk hsx) fun p hp ↦ ?_
      exact ⟨ht p.1 hp.1, mem_univ _⟩
    have hdiv : ContinuousOn (fun p : ℝ × ℝ^2 ↦ D.vorticityScale p.1 / D.spatialScale p.1)
        (Icc 0 t₁ ×ˢ univ) :=
      (hCω.comp hσ1 hmaps).div (hCl.comp hσ1 hmaps) fun p hp ↦
        ((h.satisfiesDynamicRescalingLawsAt hC₀ (ht₁ hp.1)).spatialScale_pos).ne'
    exact ((hcl.comp hσ1 hmaps).smul continuous_snd.continuousOn).add
      (hdiv.smul ((hζ.continuous.comp_continuousOn hsx).smul hvc))
  · -- the uniform Lipschitz bound
    have hL := (h.satisfiesDynamicRescalingLawsAt hC₀ (ht₁ hσ)).spatialScale_pos
    have hCωpos : 0 < D.vorticityScale σ := DynamicRescalingData.physicalVorticityScale_pos _ _
    have hL' : D.spatialScale σ ≠ 0 := hL.ne'
    have hFσ := hF σ hσ
    refine LipschitzWith.of_dist_le' fun x x' ↦ ?_
    have hFd := hFσ.dist_le_mul (D.spatialScale σ • x) (D.spatialScale σ • x')
    rw [Real.coe_toNNReal _ hLF0, dist_smul₀, Real.norm_eq_abs, abs_of_pos hL] at hFd
    have h1 : dist (D.spatialRate σ • x) (D.spatialRate σ • x') ≤ Mcl * dist x x' := by
      rw [dist_smul₀]
      gcongr
      exact hMcl σ hσ
    have h2 : dist ((D.vorticityScale σ / D.spatialScale σ) •
          (ζ (D.spatialScale σ • x) • v (D.physicalTime σ) (D.spatialScale σ • x)))
        ((D.vorticityScale σ / D.spatialScale σ) •
          (ζ (D.spatialScale σ • x') • v (D.physicalTime σ) (D.spatialScale σ • x'))) ≤
        Mω * LF * dist x x' := by
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (div_pos hCωpos hL)]
      have hMω' : D.vorticityScale σ ≤ Mω := (le_abs_self _).trans (hMω σ hσ)
      calc D.vorticityScale σ / D.spatialScale σ *
            dist (ζ (D.spatialScale σ • x) • v (D.physicalTime σ) (D.spatialScale σ • x))
              (ζ (D.spatialScale σ • x') • v (D.physicalTime σ) (D.spatialScale σ • x'))
          ≤ D.vorticityScale σ / D.spatialScale σ * (LF * (D.spatialScale σ * dist x x')) := by
            gcongr
        _ = D.vorticityScale σ * LF * dist x x' := by field_simp
        _ ≤ Mω * LF * dist x x' := by gcongr
    calc dist (rescaledParticleField D v ζ σ x) (rescaledParticleField D v ζ σ x')
        ≤ dist (D.spatialRate σ • x) (D.spatialRate σ • x') +
          dist ((D.vorticityScale σ / D.spatialScale σ) •
              (ζ (D.spatialScale σ • x) • v (D.physicalTime σ) (D.spatialScale σ • x)))
            ((D.vorticityScale σ / D.spatialScale σ) •
              (ζ (D.spatialScale σ • x') • v (D.physicalTime σ) (D.spatialScale σ • x'))) :=
          dist_add_add_le _ _ _ _
      _ ≤ Mcl * dist x x' + Mω * LF * dist x x' := add_le_add h1 h2
      _ = (Mcl + Mω * LF) * dist x x' := by ring

/-- **The hypotheses of the support control** for the rescaled particle field. Let `ζ` be a cutoff
between the balls of radii `ρ₂ < ρ₃ ≤ 1/4` and `[0, T')` an interval of rescaled times of `τ(J)` on
which `c_l ≥ c₀ > 0`, the rescaled fields vanish on the closed upper half-plane outside the disk
of radius `ρ₁ / C_l`, `0 < ρ₁ < ρ₂`, and the rescaled velocity grows at most like
`A (1 + |x|)^(1 - δ)` on the half-disk of radius `ρ₃ / C_l`. Then the rescaled solution, its
rates and the rescaled particle field satisfy `IsSupportControlled` on `[0, T')`.

This is the input of the general support control. Proof: the rescaled particle field is the
transport field `c_l x + ũ` inside the radius `ρ₂ / C_l`, where the cutoff is one, and the
dilation `c_l x` beyond `ρ₃ / C_l`; it is tangent to the wall and Lipschitz on compact
intervals, and the growth bound of the velocity bounds it by `c_l |x| + A (1 + |x|)^(1 - δ)`. -/
theorem isSupportControlled {ζ : ℝ^2 → ℝ} {ρ₁ ρ₂ ρ₃ c₀ A δ T' : ℝ}
    (hζ : IsBallCutoff ζ ρ₂ ρ₃) (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ < ρ₂) (hρ₂₃ : ρ₂ < ρ₃)
    (hρ₃ : ρ₃ ≤ 1 / 4)
    (hT' : Ico 0 T' ⊆ wallRescaledTimes P J) (hc₀ : 0 < c₀)
    (hcl : ∀ σ ∈ Ico 0 T', c₀ ≤ (wallRescaling P J C₀).spatialRate σ)
    (hsupp : ∀ σ ∈ Ico 0 T', ∀ x : ℝ^2, 0 ≤ x 1 →
      ρ₁ / (wallRescaling P J C₀).spatialScale σ ≤ ‖x‖ →
        (wallRescaledSolution P J C₀).temperature x σ = 0 ∧
          (wallRescaledSolution P J C₀).vorticity x σ = 0)
    (hA : 0 ≤ A)
    (hgrowth : ∀ σ ∈ Ico 0 T', ∀ x : ℝ^2, 0 ≤ x 1 →
      ‖x‖ < ρ₃ / (wallRescaling P J C₀).spatialScale σ →
        ‖rescaledVelocity ((wallRescaling P J C₀).spatialScale σ)
          (fun q ↦ (wallRescaledSolution P J C₀).streamFunction q σ) x‖ ≤
            A * (1 + ‖x‖) ^ (1 - δ)) :
    IsSupportControlled (wallRescaledSolution P J C₀) (wallRescaling P J C₀).spatialScale
      (wallRescaling P J C₀).spatialRate (wallRescaling P J C₀).vorticityRate
      (wallRescaling P J C₀).temperatureRate (rescaledParticleField (wallRescaling P J C₀) v ζ)
      T' c₀ A δ ρ₁ ρ₂ := by
  set D := wallRescaling P J C₀
  have hmem : ∀ σ ∈ Ico 0 T', σ ∈ wallRescaledTimes P J ∩ Ici 0 := fun σ hσ ↦ ⟨hT' hσ, hσ.1⟩
  have hsub (t₁ : ℝ) (ht₁ : t₁ ∈ Ico 0 T') : Icc 0 t₁ ⊆ Ico 0 T' :=
    Icc_subset_Ico_right ht₁.2
  have hcω : ContinuousOn D.vorticityRate (wallRescaledTimes P J) :=
    h.continuousOn_vorticityRate (C₀ := C₀)
  have hcθ : ContinuousOn D.temperatureRate (wallRescaledTimes P J) :=
    ((h.continuousOn_spatialRate (C₀ := C₀)).add (continuousOn_const.mul hcω)).congr
      fun σ _ ↦ temperatureRate_eq σ
  -- the cutoff part of the field is the rescaled velocity near the support
  have hnear {σ : ℝ} (hσ : σ ∈ Ico 0 T') {x : ℝ^2} (hx : 0 ≤ x 1)
      (hxr : ‖x‖ < ρ₃ / D.spatialScale σ) :
      (D.vorticityScale σ / D.spatialScale σ) •
          v (D.physicalTime σ) (D.spatialScale σ • x) =
        rescaledVelocity (D.spatialScale σ)
          (fun q ↦ (wallRescaledSolution P J C₀).streamFunction q σ) x := by
    have hL := (h.satisfiesDynamicRescalingLawsAt hC₀ (hT' hσ)).spatialScale_pos
    refine h.smul_particle_eq_rescaledVelocity hC₀ (hmem σ hσ) hx (hxr.trans_le ?_)
    rw [div_le_div_iff₀ hL (by positivity)]
    nlinarith
  have hscaled {σ : ℝ} (hσ : σ ∈ Ico 0 T') (x : ℝ^2) :
      ‖D.spatialScale σ • x‖ = D.spatialScale σ * ‖x‖ := by
    have hL := (h.satisfiesDynamicRescalingLawsAt hC₀ (hT' hσ)).spatialScale_pos
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL]
  refine
    { continuousOn_cl := (h.continuousOn_spatialRate (C₀ := C₀)).mono hT'
      le_cl := hcl
      rates_bounded := fun t₁ ht₁ ↦ ?_
      support := hsupp
      radius_lt := hρ₁₂
      radius_le_one := by linarith
      lipschitz := fun t₁ ht₁ ↦ h.exists_isLipschitzFieldOn_rescaledParticleField hC₀ hζ
        (by linarith) ((hsub t₁ ht₁).trans hT') ht₁.1
      eq_transportField := fun σ hσ x hx hxr ↦ ?_
      tangent := fun σ hσ x hx ↦ h.rescaledParticleField_tangent ζ (hmem σ hσ) hx
      norm_le := fun σ hσ x hx ↦ ?_ }
  · obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hcω.mono ((hsub t₁ ht₁).trans hT'))
    obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hcθ.mono ((hsub t₁ ht₁).trans hT'))
    exact ⟨max M₁ M₂, fun t ht ↦ ⟨(hM₁ t ht).trans (le_max_left _ _),
      (hM₂ t ht).trans (le_max_right _ _)⟩⟩
  · have hL := (h.satisfiesDynamicRescalingLawsAt hC₀ (hT' hσ)).spatialScale_pos
    have hζ1 : ζ (D.spatialScale σ • x) = 1 := by
      refine hζ.eq_one _ ?_
      rw [hscaled hσ]
      rw [lt_div_iff₀ hL] at hxr
      linarith
    have hxr' : ‖x‖ < ρ₃ / D.spatialScale σ :=
      hxr.trans_le (div_le_div_of_nonneg_right hρ₂₃.le hL.le)
    rw [rescaledParticleField, hζ1, one_smul, hnear hσ hx hxr']
    rfl
  · have hclpos : 0 < D.spatialRate σ := hc₀.trans_le (hcl σ hσ)
    have hcl_norm : ‖D.spatialRate σ • x‖ = D.spatialRate σ * ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hclpos]
    have hrhs : 0 ≤ A * (1 + ‖x‖) ^ (1 - δ) := by positivity
    refine (norm_add_le _ _).trans ?_
    rw [hcl_norm]
    gcongr
    by_cases hxr : ‖x‖ < ρ₃ / D.spatialScale σ
    · rw [smul_comm, hnear hσ hx hxr, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (hζ.nonneg _)]
      calc ζ (D.spatialScale σ • x) * ‖rescaledVelocity (D.spatialScale σ)
            (fun q ↦ (wallRescaledSolution P J C₀).streamFunction q σ) x‖
          ≤ 1 * (A * (1 + ‖x‖) ^ (1 - δ)) :=
            mul_le_mul (hζ.le_one _) (hgrowth σ hσ x hx hxr) (norm_nonneg _) zero_le_one
        _ = A * (1 + ‖x‖) ^ (1 - δ) := one_mul _
    · have hL := (h.satisfiesDynamicRescalingLawsAt hC₀ (hT' hσ)).spatialScale_pos
      have hζ0 : ζ (D.spatialScale σ • x) = 0 := by
        refine hζ.eq_zero _ ?_
        rw [hscaled hσ]
        rw [not_lt, div_le_iff₀ hL] at hxr
        linarith
      rw [hζ0, zero_smul, smul_zero, norm_zero]
      exact hrhs

/-- **The support control** (Part I, Section 6.5) for the normalized rescaled solution under the
hypotheses of `isSupportControlled` and `δ > 0`: for every `t ∈ [0, T')`,
`C_l(t) (1 + S(t)) ≤ ((1 + S(0))^δ + A / c₀)^(1/δ) C₀`, with `S` the support size of
Definition 6.2. It keeps the support, in physical variables, within a multiple of the initial
scale, so that the estimates of the cylinder stay valid as `C_l → 0`. Proof: the general
support control applied to the rescaled solution with the hypotheses of
`isSupportControlled`. -/
theorem scale_mul_one_add_supportSize_le {ζ : ℝ^2 → ℝ} {ρ₁ ρ₂ ρ₃ c₀ A δ T' : ℝ}
    (hζ : IsBallCutoff ζ ρ₂ ρ₃) (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ < ρ₂) (hρ₂₃ : ρ₂ < ρ₃)
    (hρ₃ : ρ₃ ≤ 1 / 4)
    (hT' : Ico 0 T' ⊆ wallRescaledTimes P J) (hc₀ : 0 < c₀)
    (hcl : ∀ σ ∈ Ico 0 T', c₀ ≤ (wallRescaling P J C₀).spatialRate σ)
    (hsupp : ∀ σ ∈ Ico 0 T', ∀ x : ℝ^2, 0 ≤ x 1 →
      ρ₁ / (wallRescaling P J C₀).spatialScale σ ≤ ‖x‖ →
        (wallRescaledSolution P J C₀).temperature x σ = 0 ∧
          (wallRescaledSolution P J C₀).vorticity x σ = 0)
    (hA : 0 ≤ A) (hδ : 0 < δ)
    (hgrowth : ∀ σ ∈ Ico 0 T', ∀ x : ℝ^2, 0 ≤ x 1 →
      ‖x‖ < ρ₃ / (wallRescaling P J C₀).spatialScale σ →
        ‖rescaledVelocity ((wallRescaling P J C₀).spatialScale σ)
          (fun q ↦ (wallRescaledSolution P J C₀).streamFunction q σ) x‖ ≤
            A * (1 + ‖x‖) ^ (1 - δ))
    {t : ℝ} (ht : t ∈ Ico 0 T') :
    (wallRescaling P J C₀).spatialScale t *
        (1 + supportSize (wallRescaledSolution P J C₀) 2 (wallRescaling P J C₀).spatialScale t) ≤
      ((1 + supportSize (wallRescaledSolution P J C₀) 2 (wallRescaling P J C₀).spatialScale 0) ^
          δ + A / c₀) ^ (1 / δ) * C₀ := by
  have hsol := (h.isRescaledSolutionOn hC₀).mono fun σ hσ ↦ ⟨hT' hσ, hσ.1⟩
  have hctl := h.isSupportControlled hC₀ hζ hρ₁ hρ₁₂ hρ₂₃ hρ₃ hT' hc₀ hcl hsupp hA hgrowth
  have := Euler.BoundaryBlowup.scale_mul_one_add_supportSize_le hsol hc₀ hA hδ hctl ht
  rwa [h.spatialScale_zero C₀] at this

/-- **The support control with the radii of Part I, Section 6.5**: `ρ₁ = 4⁻⁶` (Assumption 1),
`ρ₂ = 4⁻⁵` and `ρ₃ = 2 · 4⁻⁵`, so that the growth of the rescaled velocity is needed only on the
half-disk of radius `2 · 4⁻⁵ / C_l < 1 / (256 C_l)`, inside the region of the velocity estimates
of Section 6.3. -/
theorem scale_mul_one_add_supportSize_le_of_bootstrap {ζ : ℝ^2 → ℝ} {c₀ A δ T' : ℝ}
    (hζ : IsBallCutoff ζ (1 / 4 ^ 5) (2 / 4 ^ 5))
    (hT' : Ico 0 T' ⊆ wallRescaledTimes P J) (hc₀ : 0 < c₀)
    (hcl : ∀ σ ∈ Ico 0 T', c₀ ≤ (wallRescaling P J C₀).spatialRate σ)
    (hsupp : ∀ σ ∈ Ico 0 T', ∀ x : ℝ^2, 0 ≤ x 1 →
      1 / 4 ^ 6 / (wallRescaling P J C₀).spatialScale σ ≤ ‖x‖ →
        (wallRescaledSolution P J C₀).temperature x σ = 0 ∧
          (wallRescaledSolution P J C₀).vorticity x σ = 0)
    (hA : 0 ≤ A) (hδ : 0 < δ)
    (hgrowth : ∀ σ ∈ Ico 0 T', ∀ x : ℝ^2, 0 ≤ x 1 →
      ‖x‖ < 2 / 4 ^ 5 / (wallRescaling P J C₀).spatialScale σ →
        ‖rescaledVelocity ((wallRescaling P J C₀).spatialScale σ)
          (fun q ↦ (wallRescaledSolution P J C₀).streamFunction q σ) x‖ ≤
            A * (1 + ‖x‖) ^ (1 - δ))
    {t : ℝ} (ht : t ∈ Ico 0 T') :
    (wallRescaling P J C₀).spatialScale t *
        (1 + supportSize (wallRescaledSolution P J C₀) 2 (wallRescaling P J C₀).spatialScale t) ≤
      ((1 + supportSize (wallRescaledSolution P J C₀) 2 (wallRescaling P J C₀).spatialScale 0) ^
          δ + A / c₀) ^ (1 / δ) * C₀ :=
  h.scale_mul_one_add_supportSize_le hC₀ hζ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hT' hc₀
    hcl hsupp hA hδ hgrowth ht

end IsWallNormalizationSetting

end Euler.BoundaryBlowup
