/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.ProfileStream
public import EulerBlowup.Boundary.LocalTheory.NearWallVelocityKato
public import EulerBlowup.Boundary.Normalization.Continuation
import PDE.Analysis.Calculus.HolderInterpolation
import PDE.Analysis.Calculus.HalfSpaceGluing
import PDE.FDeriv.PartialDeriv.Energy
import BoussinesqBlowup.Boundary.Analysis.InitialData
import EulerBlowup.Boundary.Velocity.SourceBounds

/-!
# The velocity gradient of the bootstrap solution

## Motivation

The continuation criterion asks for a bound of the velocity gradient, while the bootstrap gives
a sup bound and a Hölder bound of the vorticity on the quadrant only. How does one get from the
latter to the former, uniformly on a finite interval of rescaled times? (step 5 of the Euler
outline, global existence; question `bb-steps`)

## The idea

The continuation criterion of the normalized rescaling asks for a bound of the rescaled velocity
gradient on the half-disk `|x| < 1/(4 C_l)` (`IsWallNormalizationSetting.not_forall_bounded`). On
a finite interval of rescaled times the scales `C_l` and `C_ω` are bounded above and below, so it
is enough to bound the physical velocity gradient by the Kato bound of the wall law, which asks
for a bound and a Hölder bound of the physical vorticity on the closed upper half-plane. The
module provides the three steps:

* a function odd in `x`, supported in a disk of radius `R`, bounded and `1/2`-Hölder on the
  bounded part of the open quadrant is `1/2`-Hölder on the closed upper half-plane (continuity
  up to the edges, odd reflection across the axis, and far pairs);
* the truncated profile vorticity `ω̄₀ = χ_ν ω̄` is Lipschitz on the closed upper half-plane;
* for the normalized rescaling, a support radius `4⁻⁶ / C_l`, a bound `B` and a `1/2`-Hölder
  bound `M` of the rescaled vorticity give `‖Dũ‖ ≤ C_ω K (1 + B' log (2 + M') + B')` on the
  half-disk, with `B' = B / C_ω`, `M' = M / (C_ω √C_l)` and a universal constant `K`;

and the bound of the temperature gradient from bounds of its partial derivatives.

## Main results

* `abs_sub_le_of_quadrant`: the `1/2`-Hölder bound on the closed upper half-plane with the
  constant `2M + 2B/√R`, from the bound `M` on the open quadrant inside the disk of radius `3R`
  (all functions continuous on the closed upper half-plane, odd in `x`, bounded by `B` and
  vanishing outside the disk of radius `R`); its two steps are `abs_sub_le_of_closedQuadrant`
  and `abs_sub_le_two_mul_of_quadrant`.
* `exists_lipschitz_truncatedProfile_fst`: `ω̄₀` is Lipschitz on the closed upper half-plane (all
  profiles with `P.Spec`, all truncation cutoffs, `ν > 0`); `exists_lipschitz_of_eq_zero` is the
  general form for a function that is `C¹` within the closed upper half-plane and vanishes
  outside a disk.
* `exists_norm_fderiv_rescaledVelocity_le_kato`: the Kato bound of the rescaled velocity
  gradient on the half-disk `|x| < 1/(4 C_l)`, with a universal constant `K` (all normalized
  rescalings of a solution of the physical system near the wall).
* `norm_fderiv_le_of_abs_partialDeriv_sub_le` and
  `exists_abs_partialDeriv_truncatedProfile_snd_le`: `‖Dθ‖ ≤ 2 (b + L)` from bounds of the
  partial derivatives near a reference, and the bounded gradient of the truncated temperature.
* `mul_norm_le_mul_sqrt_mul_rpow`: a Lipschitz bound is a `1/2`-Hölder bound on differences of
  bounded length.

## Relations

The Kato bound of the wall law is `exists_norm_fderivWithin_rescaledVelocity_le`
(`LocalTheory/NearWallVelocityKato.lean`); the scales and the setting are those of
`Normalization/Continuation.lean`; the regularity of the truncated profile is in
`ProfileStream.lean`. `IsWallNormalizationSetting.eq_top_of_forall_near`
(`GlobalExistence.lean`) uses the Hölder assembly, the two bounds of the truncated profile and
the Kato bound. `StrainScalars.lean` uses the two Lipschitz statements, and `Closing.lean` uses
`mul_norm_le_mul_sqrt_mul_rpow`.

## What stays open

Nothing in this module. The constant `K` of the Kato bound is not computed.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter Metric Boussinesq Boussinesq.BoundaryBlowup PDE PDE.Common
open Boussinesq.HalfPlane (lifeSpan)
open scoped Topology ENNReal NNReal

set_option linter.missingDocs true

/-! ### Hölder bounds on the closed upper half-plane -/

section Holder

variable {f : ℝ^2 → ℝ} {R M B : ℝ}

/-- The diagonal direction `(1, 1)`. -/
private def diagonal : ℝ^2 :=
  EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1

private theorem diagonal_apply (i : Fin 2) : diagonal i = 1 := by
  fin_cases i <;> simp [diagonal]

private theorem norm_diagonal_le : ‖diagonal‖ ≤ 2 :=
  (norm_add_le _ _).trans (by simp; norm_num)

/-- **The Hölder bound reaches the edges of the quadrant**: a bound on the open quadrant inside the
disk of radius `3R` holds on the closed quadrant inside the disk of radius `2R`, for a function
continuous on the closed upper half-plane. The two points are moved by the same small multiple of
`(1, 1)`, which keeps their difference. -/
theorem abs_sub_le_of_closedQuadrant (hR : 0 < R)
    (hcont : ContinuousOn f {x : ℝ^2 | 0 ≤ x 1})
    (hq : ∀ x ∈ quadrant, ∀ z ∈ quadrant, ‖x‖ ≤ 3 * R → ‖z‖ ≤ 3 * R →
      |f x - f z| ≤ M * ‖x - z‖ ^ (1 / 2 : ℝ))
    {x z : ℝ^2} (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1) (hz0 : 0 ≤ z 0) (hz1 : 0 ≤ z 1)
    (hxR : ‖x‖ ≤ 2 * R) (hzR : ‖z‖ ≤ 2 * R) :
    |f x - f z| ≤ M * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  have hpath : ∀ y : ℝ^2, 0 ≤ y 1 →
      Tendsto (fun ε : ℝ ↦ y + ε • diagonal) (𝓝[>] 0) (𝓝[{x : ℝ^2 | 0 ≤ x 1}] y) := by
    intro y hy
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Tendsto (fun ε : ℝ ↦ y + ε • diagonal) (𝓝 0) (𝓝 (y + (0 : ℝ) • diagonal)) :=
        (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
      rw [zero_smul, add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      change 0 ≤ (y + ε • diagonal) 1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, diagonal_apply, mul_one]
      linarith [hε.out]
  have hfx := (hcont x hx1).tendsto.comp (hpath x hx1)
  have hfz := (hcont z hz1).tendsto.comp (hpath z hz1)
  have hlim : Tendsto (fun ε : ℝ ↦ |f (x + ε • diagonal) - f (z + ε • diagonal)|) (𝓝[>] 0)
      (𝓝 |f x - f z|) := (hfx.sub hfz).abs
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < R / 2 by positivity)] with ε hε
  have hmem : ∀ y : ℝ^2, 0 ≤ y 0 → 0 ≤ y 1 → y + ε • diagonal ∈ quadrant := fun y h0 h1 ↦ by
    refine ⟨?_, ?_⟩ <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, diagonal_apply, mul_one] <;>
    linarith [hε.1]
  have hnorm : ∀ y : ℝ^2, ‖y‖ ≤ 2 * R → ‖y + ε • diagonal‖ ≤ 3 * R := fun y hy ↦ by
    have h1 : ‖ε • diagonal‖ ≤ 2 * ε := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε.1]
      nlinarith [norm_diagonal_le, hε.1]
    linarith [norm_add_le y (ε • diagonal), hε.2]
  have h := hq _ (hmem x hx0 hx1) _ (hmem z hz0 hz1) (hnorm x hxR) (hnorm z hzR)
  rwa [add_sub_add_right_eq_sub] at h

/-- **The Hölder bound on the closed upper half-plane inside the disk of radius `2R`**, for an odd
function: across the axis, the point of the segment on the axis splits the difference. -/
theorem abs_sub_le_two_mul_of_quadrant (hR : 0 < R) (hM : 0 ≤ M)
    (hcont : ContinuousOn f {x : ℝ^2 | 0 ≤ x 1}) (hodd : IsTangentiallyOdd f)
    (hq : ∀ x ∈ quadrant, ∀ z ∈ quadrant, ‖x‖ ≤ 3 * R → ‖z‖ ≤ 3 * R →
      |f x - f z| ≤ M * ‖x - z‖ ^ (1 / 2 : ℝ))
    {x z : ℝ^2} (hx1 : 0 ≤ x 1) (hz1 : 0 ≤ z 1) (hxR : ‖x‖ ≤ 2 * R) (hzR : ‖z‖ ≤ 2 * R) :
    |f x - f z| ≤ 2 * M * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  have hpow0 : 0 ≤ M * ‖x - z‖ ^ (1 / 2 : ℝ) := mul_nonneg hM (by positivity)
  have hA := @abs_sub_le_of_closedQuadrant f R M hR hcont hq
  set σ := coordinateReflection (0 : Fin 2)
  have hσnorm : ∀ y, ‖σ y‖ = ‖y‖ := norm_coordinateReflection 0
  have hσsub : ∀ y y', ‖σ y - σ y'‖ = ‖y - y'‖ := fun y y' ↦ by
    rw [← coordinateReflection_sub, hσnorm]
  have hσ0 : ∀ y : ℝ^2, σ y 0 = -y 0 := fun y ↦ coordinateReflection_apply_same 0 y
  have hσ1 : ∀ y : ℝ^2, σ y 1 = y 1 := coordinateReflection_zero_apply_one
  have hfσ : ∀ y : ℝ^2, 0 ≤ y 1 → f y = -f (σ y) := fun y hy ↦ by
    have := hodd y hy
    linarith
  -- the mixed case, with `x` on the right of the axis and `z` on the left
  have hmixed : ∀ x z : ℝ^2, 0 ≤ x 1 → 0 ≤ z 1 → ‖x‖ ≤ 2 * R → ‖z‖ ≤ 2 * R → 0 ≤ x 0 →
      z 0 < 0 → |f x - f z| ≤ 2 * M * ‖x - z‖ ^ (1 / 2 : ℝ) := by
    intro x z hx1 hz1 hxR hzR hx0 hz0
    set t := x 0 / (x 0 - z 0) with ht
    have hden : 0 < x 0 - z 0 := by linarith
    have ht0 : 0 ≤ t := div_nonneg hx0 hden.le
    have ht1 : t ≤ 1 := by rw [ht, div_le_one hden]; linarith
    set w := x + t • (z - x) with hw
    have hw0 : w 0 = 0 := by
      simp only [hw, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, ht]
      rw [show z 0 - x 0 = -(x 0 - z 0) by ring, mul_neg, div_mul_cancel₀ _ hden.ne']
      ring
    have hw1 : 0 ≤ w 1 := by
      simp only [hw, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      nlinarith
    have hwR : ‖w‖ ≤ 2 * R := by
      have : w = (1 - t) • x + t • z := by rw [hw]; module
      rw [this]
      calc ‖(1 - t) • x + t • z‖ ≤ (1 - t) * ‖x‖ + t * ‖z‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht0,
              abs_of_nonneg (by linarith)]
        _ ≤ (1 - t) * (2 * R) + t * (2 * R) := by
            have h1t : 0 ≤ 1 - t := by linarith
            nlinarith
        _ = 2 * R := by ring
    have hxw : ‖x - w‖ ≤ ‖x - z‖ := by
      have : x - w = t • (x - z) := by rw [hw]; module
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      exact mul_le_of_le_one_left (norm_nonneg _) ht1
    have hzw : ‖z - w‖ ≤ ‖x - z‖ := by
      have : z - w = (1 - t) • (z - x) := by rw [hw]; module
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), norm_sub_rev]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    have hfw : f w = 0 := IsTangentiallyOdd.apply_eq_zero hodd hw0 hw1
    have h1 : |f x - f w| ≤ M * ‖x - z‖ ^ (1 / 2 : ℝ) :=
      (hA hx0 hx1 hw0.ge hw1 hxR hwR).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hxw (by norm_num)) hM)
    have h2 : |f w - f z| ≤ M * ‖x - z‖ ^ (1 / 2 : ℝ) := by
      have hσz0 : 0 ≤ σ z 0 := by rw [hσ0]; linarith
      have hσz1 : 0 ≤ σ z 1 := by rw [hσ1]; exact hz1
      have h := hA hσz0 hσz1 hw0.ge hw1 (by rw [hσnorm]; exact hzR) hwR
      have hσw : σ w = w := by
        ext i
        fin_cases i
        · change σ w 0 = w 0
          rw [hσ0, hw0, neg_zero]
        · exact hσ1 w
      have heq : |f w - f z| = |f (σ z) - f w| := by
        rw [hfw, hfσ z hz1, zero_sub, abs_neg, sub_zero, abs_neg]
      have hnorm : ‖σ z - w‖ = ‖z - w‖ := by
        conv_lhs => rw [← hσw]
        exact hσsub z w
      rw [heq]
      refine h.trans (mul_le_mul_of_nonneg_left ?_ hM)
      rw [hnorm]
      exact Real.rpow_le_rpow (norm_nonneg _) hzw (by norm_num)
    calc |f x - f z| ≤ |f x - f w| + |f w - f z| := abs_sub_le _ _ _
      _ ≤ M * ‖x - z‖ ^ (1 / 2 : ℝ) + M * ‖x - z‖ ^ (1 / 2 : ℝ) := add_le_add h1 h2
      _ = 2 * M * ‖x - z‖ ^ (1 / 2 : ℝ) := by ring
  rcases le_or_gt 0 (x 0) with hx0 | hx0 <;> rcases le_or_gt 0 (z 0) with hz0 | hz0
  · exact (hA hx0 hx1 hz0 hz1 hxR hzR).trans (by linarith)
  · exact hmixed x z hx1 hz1 hxR hzR hx0 hz0
  · rw [abs_sub_comm, norm_sub_rev]
    exact hmixed z x hz1 hx1 hzR hxR hz0 hx0
  · -- both on the left of the axis: reflect
    have hσx0 : 0 ≤ σ x 0 := by rw [hσ0]; linarith
    have hσz0 : 0 ≤ σ z 0 := by rw [hσ0]; linarith
    have h := hA hσx0 (by rw [hσ1]; exact hx1) hσz0 (by rw [hσ1]; exact hz1)
      (by rw [hσnorm]; exact hxR) (by rw [hσnorm]; exact hzR)
    rw [hσsub] at h
    have heq : |f x - f z| = |f (σ x) - f (σ z)| := by
      rw [hfσ x hx1, hfσ z hz1, ← abs_neg]
      ring_nf
    rw [heq]
    exact h.trans (by linarith)

/-- **The Hölder bound on the closed upper half-plane** (`1/2`-Hölder assembly). Let `f` be
continuous on the closed upper half-plane, odd in `x`, vanishing there outside the disk of radius
`R > 0` and bounded by `B` there, and `1/2`-Hölder with constant `M` on the open quadrant inside the
disk of radius `3R`. Then `f` is `1/2`-Hölder on the closed upper half-plane with constant
`2M + 2B/√R`. -/
theorem abs_sub_le_of_quadrant (hR : 0 < R) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hcont : ContinuousOn f {x : ℝ^2 | 0 ≤ x 1}) (hodd : IsTangentiallyOdd f)
    (hsupp : ∀ x : ℝ^2, 0 ≤ x 1 → R ≤ ‖x‖ → f x = 0)
    (hbound : ∀ x : ℝ^2, 0 ≤ x 1 → |f x| ≤ B)
    (hq : ∀ x ∈ quadrant, ∀ z ∈ quadrant, ‖x‖ ≤ 3 * R → ‖z‖ ≤ 3 * R →
      |f x - f z| ≤ M * ‖x - z‖ ^ (1 / 2 : ℝ)) {x z : ℝ^2} (hx1 : 0 ≤ x 1) (hz1 : 0 ≤ z 1) :
    |f x - f z| ≤ (2 * M + 2 * B / √R) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  have hsR : 0 < √R := Real.sqrt_pos.2 hR
  have hpow0 : 0 ≤ ‖x - z‖ ^ (1 / 2 : ℝ) := by positivity
  have hBR : 0 ≤ 2 * B / √R * ‖x - z‖ ^ (1 / 2 : ℝ) := by positivity
  -- far pairs: one point in the support disk, the other outside the disk of radius `2R`
  have hfar : ∀ x z : ℝ^2, 0 ≤ x 1 → 0 ≤ z 1 → 2 * R < ‖z‖ →
      |f x - f z| ≤ 2 * B / √R * ‖x - z‖ ^ (1 / 2 : ℝ) := by
    intro x z hx1 hz1 hz
    have hfz : f z = 0 := hsupp z hz1 (by linarith)
    rw [hfz, sub_zero]
    rcases le_or_gt R ‖x‖ with hx | hx
    · rw [hsupp x hx1 hx, abs_zero]
      positivity
    · have hxz : R ≤ ‖x - z‖ := by
        have := norm_sub_norm_le z x
        rw [norm_sub_rev] at this
        linarith
      have hroot : √R ≤ ‖x - z‖ ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow hR.le hxz (by norm_num)
      calc |f x| ≤ B := hbound x hx1
        _ = B / √R * √R := by field_simp
        _ ≤ B / √R * ‖x - z‖ ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hroot (by positivity)
        _ ≤ 2 * B / √R * ‖x - z‖ ^ (1 / 2 : ℝ) := by
          have h2 : B / √R ≤ 2 * B / √R := by
            rw [mul_div_assoc]
            linarith [div_nonneg hB hsR.le]
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
  rcases le_or_gt ‖x‖ (2 * R) with hx | hx
  · rcases le_or_gt ‖z‖ (2 * R) with hz | hz
    · have h := abs_sub_le_two_mul_of_quadrant hR hM hcont hodd hq hx1 hz1 hx hz
      nlinarith
    · have h := hfar x z hx1 hz1 hz
      nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hM) hpow0]
  · have h := hfar z x hz1 hx1 hx
    rw [abs_sub_comm, norm_sub_rev] at h
    nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hM) hpow0]

/-- A Lipschitz bound gives a `1/2`-Hölder bound for differences of length at most `D`:
`L ‖w‖ ≤ L √D ‖w‖^(1/2)`. -/
theorem mul_norm_le_mul_sqrt_mul_rpow {L D : ℝ} (hL : 0 ≤ L) {w : ℝ^2} (hw : ‖w‖ ≤ D) :
    L * ‖w‖ ≤ L * √D * ‖w‖ ^ (1 / 2 : ℝ) := by
  have h0 : 0 ≤ ‖w‖ := norm_nonneg w
  have hsplit : ‖w‖ = ‖w‖ ^ (1 / 2 : ℝ) * ‖w‖ ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add' h0 (by norm_num)]
    norm_num
  have hroot : ‖w‖ ^ (1 / 2 : ℝ) ≤ √D := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow h0 hw (by norm_num)
  calc L * ‖w‖ = L * (‖w‖ ^ (1 / 2 : ℝ) * ‖w‖ ^ (1 / 2 : ℝ)) := by rw [← hsplit]
    _ ≤ L * (√D * ‖w‖ ^ (1 / 2 : ℝ)) := by
        gcongr
    _ = L * √D * ‖w‖ ^ (1 / 2 : ℝ) := by ring

end Holder

/-! ### The truncated profile -/

section Profile

variable {P : FrozenProfile} {χ : ℝ → ℝ} {ν : ℝ}

/-- A function `C¹` within the closed upper half-plane that vanishes there outside the disk of
radius `ρ` has a bounded derivative within the closed upper half-plane. -/
theorem exists_norm_fderivWithin_le_of_eq_zero {g : ℝ^2 → ℝ} {ρ : ℝ}
    (hg : ContDiffOn ℝ 1 g {x : ℝ^2 | 0 ≤ x 1}) (hgρ : ∀ x : ℝ^2, ρ < ‖x‖ → g x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ^2, 0 ≤ x 1 → ‖fderivWithin ℝ g {x : ℝ^2 | 0 ≤ x 1} x‖ ≤ C := by
  set H := {x : ℝ^2 | 0 ≤ x 1} with hH
  have hu : UniqueDiffOn ℝ H := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1
  have hHc : IsClosed H :=
    isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous
  have hcd : ContinuousOn (fderivWithin ℝ g H) H := hg.continuousOn_fderivWithin hu le_rfl
  have hK : IsCompact (H ∩ closedBall (0 : ℝ^2) ρ) := (isCompact_closedBall _ _).inter_left hHc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hcd.mono inter_subset_left)
  refine ⟨max C 0, le_max_right _ _, fun x hx ↦ ?_⟩
  rcases le_or_gt ‖x‖ ρ with hxρ | hxρ
  · exact (hC x ⟨hx, mem_closedBall_zero_iff.2 hxρ⟩).trans (le_max_left _ _)
  · have hev : g =ᶠ[𝓝[H] x] fun _ ↦ (0 : ℝ) := by
      refine eventually_nhdsWithin_of_eventually_nhds ?_
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hxρ] with y hy
      exact hgρ y hy
    rw [hev.fderivWithin_eq (hgρ x hxρ), fderivWithin_const_apply, norm_zero]
    exact le_max_right _ _

/-- A function `C¹` within the closed upper half-plane that vanishes there outside a disk is
Lipschitz on the closed upper half-plane. -/
theorem exists_lipschitz_of_eq_zero {g : ℝ^2 → ℝ} {ρ : ℝ}
    (hg : ContDiffOn ℝ 1 g {x : ℝ^2 | 0 ≤ x 1}) (hgρ : ∀ x : ℝ^2, ρ < ‖x‖ → g x = 0) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x z : ℝ^2, 0 ≤ x 1 → 0 ≤ z 1 → |g x - g z| ≤ L * ‖x - z‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_fderivWithin_le_of_eq_zero hg hgρ
  refine ⟨C, hC0, fun x z hx hz ↦ ?_⟩
  have h := PDE.Analysis.convex_closedUpperHalfPlane.norm_image_sub_le_of_norm_fderivWithin_le
    (hg.differentiableOn one_ne_zero) (fun y hy ↦ hC y hy) (show z ∈ {x : ℝ^2 | 0 ≤ x 1} from hz)
    (show x ∈ {x : ℝ^2 | 0 ≤ x 1} from hx)
  rwa [Real.norm_eq_abs] at h

/-- **The truncated profile vorticity is Lipschitz** on the closed upper half-plane: it is `C⁴` up
to the boundary and vanishes outside the disk of radius `2ν`. -/
theorem exists_lipschitz_truncatedProfile_fst (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (hν : 0 < ν) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x z : ℝ^2, 0 ≤ x 1 → 0 ≤ z 1 →
      |(truncatedProfile P χ ν).1 x - (truncatedProfile P χ ν).1 z| ≤ L * ‖x - z‖ :=
  exists_lipschitz_of_eq_zero ((contDiffOn_truncatedProfile_fst hP hχ hν).of_le (by norm_num))
    fun x hx ↦ (truncatedProfile_eq_zero hχ hν hx.le).1

end Profile

/-! ### The velocity gradient on the half-disk -/

/-- **The Kato bound of the rescaled velocity gradient on the half-disk `|x| < 1/(4 C_l)`.**
There is a universal constant `K ≥ 0` such that for the normalized rescaling of a solution `Q` of
the physical system near the wall, at a nonnegative rescaled time `σ`: if the rescaled vorticity
vanishes on the closed upper half-plane outside the disk of radius `4⁻⁶ / C_l(σ)`, is bounded by
`B` and is `1/2`-Hölder with constant `M` there, then on the open half-disk of radius
`1/(4 C_l(σ))` the rescaled velocity gradient is at most
`C_ω K (1 + B' log (2 + M') + B')` with `B' = B / C_ω` and `M' = M / (C_ω √C_l)`. The physical
vorticity `ω(y, t(σ)) = C_ω⁻¹ ω̃(y / C_l, σ)` is supported in the disk of radius `4⁻⁶ ≤ 1/8`,
bounded by `B'` and `1/2`-Hölder with constant `M'`, so the Kato bound of the wall law applies
on the disk of radius `3/8 > 1/4`, and `‖Dũ(y / C_l)‖ = C_ω ‖Du(y)‖`. -/
theorem exists_norm_fderiv_rescaledVelocity_le_kato :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Q : VorticityStreamFields} {v : ℝ → ℝ^2 → ℝ^2} {Tp : ℝ≥0∞}
      {J : Set ℝ}, IsWallNormalizationSetting Q v Tp J → ∀ {C₀ σ B M : ℝ}, 0 < C₀ →
      σ ∈ wallRescaledTimes Q J ∩ Ici 0 → 0 ≤ M →
      (∀ x : ℝ^2, 0 ≤ x 1 → 1 / 4 ^ 6 / (wallRescaling Q J C₀).spatialScale σ ≤ ‖x‖ →
        (wallRescaledSolution Q J C₀).vorticity x σ = 0) →
      (∀ x : ℝ^2, 0 ≤ x 1 → |(wallRescaledSolution Q J C₀).vorticity x σ| ≤ B) →
      (∀ x z : ℝ^2, 0 ≤ x 1 → 0 ≤ z 1 →
        |(wallRescaledSolution Q J C₀).vorticity x σ -
            (wallRescaledSolution Q J C₀).vorticity z σ| ≤ M * ‖x - z‖ ^ (1 / 2 : ℝ)) →
      ∀ x ∈ upperHalfPlane ∩ ball (0 : ℝ^2) (1 / (4 * (wallRescaling Q J C₀).spatialScale σ)),
        ‖fderiv ℝ (rescaledVelocity ((wallRescaling Q J C₀).spatialScale σ)
            (fun q ↦ (wallRescaledSolution Q J C₀).streamFunction q σ)) x‖ ≤
          (wallRescaling Q J C₀).vorticityScale σ *
            (K * (1 + B / (wallRescaling Q J C₀).vorticityScale σ *
              Real.log (2 + M / ((wallRescaling Q J C₀).vorticityScale σ *
                √((wallRescaling Q J C₀).spatialScale σ))) +
              B / (wallRescaling Q J C₀).vorticityScale σ)) := by
  obtain ⟨K, hK, hkato⟩ := exists_norm_fderivWithin_rescaledVelocity_le (α := 1 / 2)
    (by norm_num) (by norm_num)
  refine ⟨K, hK, ?_⟩
  intro Q v Tp J h C₀ σ B M hC₀ hσ hM hsupp hB hH x hx
  set D := wallRescaling Q J C₀ with hD
  set c := D.spatialScale σ with hcdef
  set A := D.vorticityScale σ with hAdef
  set Ws := wallRescaledSolution Q J C₀ with hWs
  have hc : 0 < c := (h.satisfiesDynamicRescalingLawsAt hC₀ hσ.1).spatialScale_pos
  have hA : 0 < A := DynamicRescalingData.physicalVorticityScale_pos _ _
  have ht := h.physicalTime_mem_lifeSpan (C₀ := C₀) hσ.1 hσ.2
  set t := D.physicalTime σ with htdef
  set f : ℝ^2 → ℝ := fun y ↦ Q.vorticity y t with hf
  -- the physical slice in terms of the rescaled one
  have hrel : ∀ y : ℝ^2, f y = A⁻¹ * Ws.vorticity (c⁻¹ • y) σ := by
    intro y
    have hcy : c • c⁻¹ • y = y := by rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    have h1 : Ws.vorticity (c⁻¹ • y) σ = A * Q.reflectTimeZero.vorticity (c • c⁻¹ • y) t := rfl
    rw [h1, hcy, Q.reflectTimeZero_vorticity ht.1 y, ← mul_assoc, inv_mul_cancel₀ hA.ne',
      one_mul]
  have hsmul1 : ∀ y : ℝ^2, (c⁻¹ • y) 1 = c⁻¹ * y 1 := fun y ↦ by simp
  have hnormc : ∀ y : ℝ^2, ‖c⁻¹ • y‖ = c⁻¹ * ‖y‖ := fun y ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hc]
  -- the hypotheses of the Kato bound for the physical slice
  have hcont : ContinuousOn f {y : ℝ^2 | 0 ≤ y 1} := by
    have h1 : ContinuousOn f univ :=
      h.solution.regularity.vorticity_contDiffOn.continuousOn.comp
        (s := univ) (continuous_id.prodMk continuous_const).continuousOn
        fun y _ ↦ (⟨mem_univ y, ht⟩ : (y, t) ∈ univ ×ˢ lifeSpan Tp)
    exact h1.mono (subset_univ _)
  have hfR : ∀ y : ℝ^2, 0 ≤ y 1 → 1 / 4 ^ 6 < ‖y‖ → f y = 0 := by
    intro y hy hyR
    rw [hrel y]
    have hy' : 0 ≤ (c⁻¹ • y) 1 := by rw [hsmul1]; exact mul_nonneg (inv_nonneg.2 hc.le) hy
    have hyr : 1 / 4 ^ 6 / c ≤ ‖c⁻¹ • y‖ := by
      rw [hnormc, div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_left hyR.le (inv_nonneg.2 hc.le)
    rw [hsupp _ hy' hyr, mul_zero]
  have hfB : ∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ B / A := by
    intro y hy
    rw [hrel y, abs_mul, abs_inv, abs_of_pos hA, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hB _ (by rw [hsmul1]; positivity)) hA.le
  have hfH : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
      |f y - f z| ≤ M / (A * √c) * ‖y - z‖ ^ (1 / 2 : ℝ) := by
    intro y z hy hz
    have hy' : 0 ≤ (c⁻¹ • y) 1 := by rw [hsmul1]; positivity
    have hz' : 0 ≤ (c⁻¹ • z) 1 := by rw [hsmul1]; positivity
    have h1 := hH _ _ hy' hz'
    rw [← smul_sub, hnormc, Real.mul_rpow (inv_nonneg.2 hc.le) (norm_nonneg _),
      Real.inv_rpow hc.le, ← Real.sqrt_eq_rpow] at h1
    rw [hrel y, hrel z, ← mul_sub, abs_mul, abs_inv, abs_of_pos hA]
    have hsc : 0 < √c := Real.sqrt_pos.2 hc
    calc A⁻¹ * |Ws.vorticity (c⁻¹ • y) σ - Ws.vorticity (c⁻¹ • z) σ|
        ≤ A⁻¹ * (M * ((√c)⁻¹ * ‖y - z‖ ^ (1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hA.le)
      _ = M / (A * √c) * ‖y - z‖ ^ (1 / 2 : ℝ) := by
          field_simp
  have hM' : 0 ≤ M / (A * √c) := by positivity
  have hstream := h.solution.stream t ht
  -- the point of the physical half-disk
  set y := c • x with hydef
  have hx1 : 0 < x 1 := hx.1
  have hxr : ‖x‖ < 1 / (4 * c) := mem_ball_zero_iff.1 hx.2
  have hy1 : 0 < y 1 := by
    simp only [hydef, PiLp.smul_apply, smul_eq_mul]
    exact mul_pos hc hx1
  have hyn : ‖y‖ < 1 / 4 := by
    rw [hydef, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    rw [lt_div_iff₀ (by positivity)] at hxr
    linarith
  have hy1' : y 1 < 1 := by
    have := (le_abs_self (y 1)).trans (by simpa using PiLp.norm_apply_le y 1 : |y 1| ≤ ‖y‖)
    linarith
  have hwr : radius 1 y ≠ 0 := by
    simp only [radius, one_mul]
    linarith
  have hkey := hkato (f := f) (φ := fun q ↦ Q.streamFunction q t) (R := 1 / 4 ^ 6)
    (by norm_num) hcont hfR hfH hM' hfB hstream y hy1.le (by linarith)
  rw [(hstream.differentiableAt_rescaledVelocity hwr).fderivWithin
    (PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1 y hy1.le)] at hkey
  have hscale := h.norm_fderiv_rescaledVelocity hC₀ hσ hwr
  have hcx : c⁻¹ • y = x := by rw [hydef, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  rw [hcx] at hscale
  rw [hscale]
  exact mul_le_mul_of_nonneg_left hkey hA.le

/-! ### The temperature gradient -/

/-- **The gradient from its partial derivatives near a reference**: if
`|∂ᵢθ(x) - ∂ᵢθ̄(x)| ≤ b` and `|∂ᵢθ̄(x)| ≤ L` for `i = 0, 1`, then `‖Dθ(x)‖ ≤ 2 (b + L)`. -/
theorem norm_fderiv_le_of_abs_partialDeriv_sub_le {θ θ' : ℝ^2 → ℝ} {x : ℝ^2} {b L : ℝ}
    (hb : ∀ i : Fin 2, |(∂[i] θ) x - (∂[i] θ') x| ≤ b) (hL : ∀ i : Fin 2, |(∂[i] θ') x| ≤ L) :
    ‖fderiv ℝ θ x‖ ≤ 2 * (b + L) := by
  have hi : ∀ i : Fin 2, ‖(∂[i] θ) x‖ ≤ b + L := fun i ↦ by
    rw [Real.norm_eq_abs]
    have := abs_sub_abs_le_abs_sub ((∂[i] θ) x) ((∂[i] θ') x)
    linarith [hb i, hL i]
  refine (norm_fderiv_le_sum_norm_partialDeriv θ x).trans ?_
  rw [Fin.sum_univ_two]
  linarith [hi 0, hi 1]

section Temperature

variable {P : FrozenProfile} {χ : ℝ → ℝ} {ν : ℝ}

/-- **The gradient of the truncated temperature is bounded** on the open upper half-plane: it is
`C⁴` up to the boundary and vanishes outside the disk of radius `2ν`. -/
theorem exists_abs_partialDeriv_truncatedProfile_snd_le (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (hν : 0 < ν) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ upperHalfPlane, ∀ i : Fin 2,
      |(∂[i] (truncatedProfile P χ ν).2) x| ≤ L := by
  set g := (truncatedProfile P χ ν).2 with hg
  obtain ⟨C, hC0, hC⟩ := exists_norm_fderivWithin_le_of_eq_zero (ρ := 2 * ν)
    ((contDiffOn_truncatedProfile_snd hP hχ hν).of_le (by norm_num))
    fun x hx ↦ (truncatedProfile_eq_zero hχ hν hx.le).2
  refine ⟨C, hC0, fun x hx i ↦ ?_⟩
  have hx1 : 0 < x 1 := hx
  have hnhds : {y : ℝ^2 | 0 ≤ y 1} ∈ 𝓝 x :=
    Filter.mem_of_superset ((isOpen_lt continuous_const
      (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous).mem_nhds hx1)
      fun y (hy : 0 < y 1) ↦ hy.le
  have hfd : fderivWithin ℝ g {y : ℝ^2 | 0 ≤ y 1} x = fderiv ℝ g x := fderivWithin_of_mem_nhds hnhds
  have hbound := hC x hx1.le
  rw [hfd] at hbound
  calc |(∂[i] g) x| = ‖fderiv ℝ g x (EuclideanSpace.single i 1)‖ := by
        rw [Real.norm_eq_abs]; rfl
    _ ≤ ‖fderiv ℝ g x‖ * ‖(EuclideanSpace.single i (1 : ℝ) : ℝ^2)‖ := (fderiv ℝ g x).le_opNorm _
    _ = ‖fderiv ℝ g x‖ := by
        rw [EuclideanSpace.single, PiLp.norm_single (p := 2), norm_one, mul_one]
    _ ≤ C := hbound

end Temperature

end Euler.BoundaryBlowup
