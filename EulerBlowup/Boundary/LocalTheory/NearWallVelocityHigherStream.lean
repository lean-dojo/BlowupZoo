/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.LocalTheory.NearWallVelocityHigherData

/-!
# Higher regularity of the localized stream near the wall

## Motivation

How many derivatives does the weighted stream `ψ = φ r^{1/2}` of the cell have near the wall
when the vorticity is of class `C^{k,α}`, and are their bounds linear in the norm of the
vorticity? (step 1 of the Euler outline, the local theory near the wall; question `bb-euler`)

## The idea

For data of class `C^{k,α}` within the closed upper half-plane `H̄` with norms at most `N`
(`IsWallDatum k α N f`, `k ≥ 1`), the velocity `∇^⊥ψ` of the weighted stream is of class
`C^{k+1}` on `H̄ ∩ B_ρ` for every `0 < ρ < 3/4`, with derivatives of orders `j ≤ k + 1` at most
`C N` and the derivative of order `k + 1` `α`-Hölder with constant `C N`.

The proof is a bootstrap through nested cutoffs. For `m = 1` the bounds are the size and the
derivative bound of `∇^⊥ψ` for `C¹` data. If the bounds of order `m ≤ k` hold on a larger
disc `B_{ρ''}`, then `ψ` is `C^{m+1}` there, so the potential source of a cutoff supported in
`B_{ρ''}` is of class `C^{m,α}` on `H̄` with norms `c N`, as is the localized vorticity. The
half-plane Biot-Savart law of order `m` and the interior estimates of the commutator
potential then give the bounds of order `m + 1` and the Hölder bound of the derivative of
order `m + 1` on `B_ρ` through `∇^⊥ψ = u[χ Ω†] - ∇^⊥G[Z] - u[p]`.

## Main results

* `IsWallDatum`: continuous data of class `C^{k,α}` within `H̄` with norms at most `N`
  (definition). `HasStreamBounds`: the velocity of the weighted stream is `C^m` on `H̄ ∩ B_ρ`
  with derivatives at most `C N` (definition).
* `exists_hasStreamBounds_one`: the bounds of order one, for **all** `k ≥ 1` and `0 < ρ < 3/4`.
* `exists_hasStreamBounds_succ`: the step from order `m` to order `m + 1`, with the Hölder bound
  of the derivative of order `m + 1`, for **all** `1 ≤ m ≤ k` and `α ∈ (0, 1)`.
* `exists_hasStreamBounds`: the bounds of every order `1 ≤ m ≤ k + 1`, for **all** data in
  `IsWallDatum k α N` and all cell streams of the data at the scale one.
* `exists_holder_stream`: the Hölder bound of the derivative of order `k + 1`, the same scope.

## Relations

The step uses the bounds of the three sources of `NearWallVelocityHigherData.lean`
(`exists_holderData_cutoffVorticity`, `exists_wallPotential_bounds`,
`exists_norm_iteratedFDeriv_planarStreamVelocity_le`) with `weightedStream_bounds`, the
representation `planarStreamVelocity_weightedStream_eq` (`NearWallVelocityStream.lean`), and the
fields of order `m` of the half-plane Biot-Savart law
`HalfPlaneSystem.isVelocityLaw_halfPlaneVelocity`. The order one is
`exists_norm_fderiv_planarStreamVelocity_weightedStream_le_of_contDiffOn`
(`NearWallVelocityLogLipschitz.lean`) and `norm_planarStreamVelocity_weightedStream_le`
(`NearWallVelocityStream.lean`).

`NearWallVelocityHigher.lean` passes from the weighted stream to the velocity of the cell
(`exists_rescaledVelocity_higher`) with `exists_hasStreamBounds` and `exists_holder_stream`.
`exists_holder_stream` is the second half of `exists_hasStreamBounds_succ` at `m = k`.

## What stays open

The constants `C` are not computed; they depend on `k`, `α` and `ρ`. The radius `3/4` is not
reached.
-/

@[expose] public noncomputable section

open Set Filter Metric GreenFunction SobolevSpace IncompressibleFlow
open scoped Topology

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

set_option quotPrecheck false in
local notation "H̄" => {y : ℝ^2 | 0 ≤ y 1}

/-- Continuous data of class `C^{k,α}` within the closed upper half-plane with norms at most
`N`: the derivatives of orders `j ≤ k` within it are at most `N` and the derivative of order
`k` is `α`-Hölder there with constant `N`. -/
structure IsWallDatum (k : ℕ) (α N : ℝ) (f : ℝ^2 → ℝ) : Prop where
  /-- Continuity on the plane. -/
  continuous : Continuous f
  /-- Regularity within the closed upper half-plane. -/
  contDiffOn : ContDiffOn ℝ k f H̄
  /-- The bounds of the derivatives. -/
  norm_le : ∀ j ≤ k, ∀ y : ℝ^2, 0 ≤ y 1 → ‖iteratedFDerivWithin ℝ j f H̄ y‖ ≤ N
  /-- The Hölder bound of the derivative of order `k`. -/
  holder : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
    ‖iteratedFDerivWithin ℝ k f H̄ y - iteratedFDerivWithin ℝ k f H̄ z‖ ≤ N * ‖y - z‖ ^ α

/-- The velocity of the weighted stream is of class `C^m` on `H̄ ∩ B_ρ` with derivatives of
orders `j ≤ m` at most `C N` there. -/
def HasStreamBounds (m : ℕ) (ρ C N : ℝ) (φ : ℝ^2 → ℝ) : Prop :=
  ContDiffOn ℝ m (planarStreamVelocity (weightedStream 1 φ)) (H̄ ∩ ball 0 ρ) ∧
    ∀ j ≤ m, ∀ x ∈ H̄ ∩ ball (0 : ℝ^2) ρ, ‖iteratedFDerivWithin ℝ j
      (planarStreamVelocity (weightedStream 1 φ)) (H̄ ∩ ball 0 ρ) x‖ ≤ C * N

variable {k : ℕ} {α N : ℝ} {f : ℝ^2 → ℝ}

namespace IsWallDatum

/-- The norm bound is nonnegative. -/
theorem nonneg (hd : IsWallDatum k α N f) : 0 ≤ N :=
  (norm_nonneg _).trans (hd.norm_le 0 (Nat.zero_le _) 0 (by simp))

/-- The datum is at most `N`. -/
theorem abs_le (hd : IsWallDatum k α N f) {y : ℝ^2} (hy : 0 ≤ y 1) : |f y| ≤ N := by
  have := hd.norm_le 0 (Nat.zero_le _) y hy
  rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this

/-- For `k ≥ 1`, the derivative of the datum is at most `N`. -/
theorem norm_fderivWithin_le (hd : IsWallDatum k α N f) (hk : 1 ≤ k) {y : ℝ^2} (hy : 0 ≤ y 1) :
    ‖fderivWithin ℝ f H̄ y‖ ≤ N := by
  have := hd.norm_le 1 hk y hy
  rwa [norm_iteratedFDerivWithin_one _ (uniqueDiffOn_closedUpper y hy)] at this

end IsWallDatum

/-- **The bounds of order one**: for `k ≥ 1` and `0 < ρ < 3/4`, `HasStreamBounds 1 ρ C N φ`. -/
theorem exists_hasStreamBounds_one (hk : 1 ≤ k) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 3 / 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f φ : ℝ^2 → ℝ} {N : ℝ}, IsWallDatum k α N f →
      IsRescaledStream 1 f φ → HasStreamBounds 1 ρ C N φ := by
  obtain ⟨χ, hχ⟩ := exists_isWallCutoff (a := (ρ + 3 / 4) / 2) (b := 3 / 4) (by linarith)
    (by linarith) (by norm_num)
  obtain ⟨χ₀, hχ₀⟩ := exists_isWallCutoff (a := 13 / 16) (b := 7 / 8) (by norm_num)
    (by norm_num) (by norm_num)
  have hρa : ρ < (ρ + 3 / 4) / 2 := by linarith
  obtain ⟨CD, hCD, hD⟩ := exists_norm_fderiv_planarStreamVelocity_weightedStream_le_of_contDiffOn
    hχ hχ₀ (by norm_num) hρa
  set K := wallSourceConst (3 / 4) + 4 * (wallSourceConst (3 / 4) + 1 / 4) / ((ρ + 3 / 4) / 2 - ρ)
  have hK : 0 ≤ K := by
    have := wallSourceConst_nonneg (3 / 4 : ℝ)
    have : 0 < (ρ + 3 / 4) / 2 - ρ := by linarith
    positivity
  refine ⟨CD + K, by positivity, fun {f φ N} hd hφ ↦ ?_⟩
  have hN := hd.nonneg
  have hS : ∀ x ∈ H̄ ∩ ball (0 : ℝ^2) ρ, ‖x‖ < 1 / 1 := fun x hx ↦ by
    have := hx.2
    rw [mem_ball_zero_iff] at this
    linarith
  have hPc : ∀ x ∈ H̄ ∩ ball (0 : ℝ^2) ρ,
      ContDiffAt ℝ 1 (planarStreamVelocity (weightedStream 1 φ)) x := fun x hx ↦
    contDiffAt_planarStreamVelocity
      ((contDiffAt_weightedStream one_pos hφ.contDiff (hS x hx)).of_le (by norm_num))
  have hu := uniqueDiffOn_closedUpper_inter_ball hρ0
  refine ⟨fun x hx ↦ (hPc x hx).contDiffWithinAt, fun j hj x hx ↦ ?_⟩
  have hxρ : ‖x‖ ≤ ρ := by have := hx.2; rw [mem_ball_zero_iff] at this; exact this.le
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
  · rw [norm_iteratedFDerivWithin_zero]
    refine (norm_planarStreamVelocity_weightedStream_le hχ hφ hd.continuous
      (fun y hy ↦ hd.abs_le hy) hρa hx.1 hxρ).trans ?_
    nlinarith
  · rw [norm_iteratedFDerivWithin_one _ (hu x hx),
      ((hPc x hx).differentiableAt one_ne_zero).fderivWithin (hu x hx)]
    refine (hD hd.continuous (hd.contDiffOn.of_le (by exact_mod_cast hk))
      (fun y hy ↦ hd.abs_le hy) (fun y hy ↦ hd.norm_fderivWithin_le hk hy) hφ x hx.1
      hxρ).trans ?_
    nlinarith

/-- **The bootstrap step**: if the bounds of order `m` (`1 ≤ m ≤ k`) hold on every disc of
radius `0 < ρ < 3/4`, then the bounds of order `m + 1` hold on every such disc, and the
derivative of order `m + 1` is `α`-Hölder there with constant `C N`. -/
theorem exists_hasStreamBounds_succ {m : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) (hα : 0 < α)
    (hα1 : α < 1)
    (ih : ∀ ρ : ℝ, 0 < ρ → ρ < 3 / 4 → ∃ C : ℝ, 0 ≤ C ∧ ∀ {f φ : ℝ^2 → ℝ} {N : ℝ},
      IsWallDatum k α N f → IsRescaledStream 1 f φ → HasStreamBounds m ρ C N φ)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 3 / 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f φ : ℝ^2 → ℝ} {N : ℝ}, IsWallDatum k α N f →
      IsRescaledStream 1 f φ → HasStreamBounds (m + 1) ρ C N φ ∧
        ∀ x ∈ H̄ ∩ ball (0 : ℝ^2) ρ, ∀ y ∈ H̄ ∩ ball (0 : ℝ^2) ρ,
          ‖iteratedFDerivWithin ℝ (m + 1) (planarStreamVelocity (weightedStream 1 φ))
              (H̄ ∩ ball 0 ρ) x -
            iteratedFDerivWithin ℝ (m + 1) (planarStreamVelocity (weightedStream 1 φ))
              (H̄ ∩ ball 0 ρ) y‖ ≤ C * N * ‖x - y‖ ^ α := by
  set ρ'' := (ρ + 3 / 4) / 2 with hρ''
  have hρρ'' : ρ < ρ'' := by linarith
  have hρ''1 : ρ'' < 3 / 4 := by linarith
  obtain ⟨χ, hχ⟩ := exists_isWallCutoff (a := (2 * ρ + ρ'') / 3) (b := (ρ + 2 * ρ'') / 3)
    (by linarith) (by linarith) (by linarith)
  have hρa : ρ < (2 * ρ + ρ'') / 3 := by linarith
  have hbρ'' : (ρ + 2 * ρ'') / 3 < ρ'' := by linarith
  have hb1 : (ρ + 2 * ρ'') / 3 ≤ 1 := by linarith
  obtain ⟨C'', hC'', hih⟩ := ih ρ'' (by linarith) hρ''1
  obtain ⟨cg, hcg, hg⟩ := exists_holderData_cutoffVorticity hχ k hα hα1.le
  obtain ⟨cp, hcp, hp⟩ := exists_wallPotential_bounds hχ m
  obtain ⟨cZ, hcZ, hZ⟩ := exists_norm_iteratedFDeriv_planarStreamVelocity_le hχ hρ0.le hρa
    (m + 2)
  have hL := HalfPlaneSystem.isVelocityLaw_halfPlaneVelocity 1
  set CL := HalfPlaneSystem.biotSavartConst 1 m α
  have hCL : 0 ≤ CL := hL.const_nonneg m α
  set Ng := 3 * cg with hNg
  set Np := 3 * (cp * (C'' + 1)) with hNp
  have hNg0 : 0 ≤ Ng := by rw [hNg]; positivity
  have hNp0 : 0 ≤ Np := by rw [hNp]; positivity
  refine ⟨CL * Ng + cZ + CL * Np + (CL * Ng + 3 * cZ + CL * Np), by positivity,
    fun {f φ N} hd hφ ↦ ?_⟩
  have hN := hd.nonneg
  have hfB : ∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ N := fun y hy ↦ hd.abs_le hy
  -- the stream on the larger disc
  obtain ⟨hP'', hPb''⟩ := hih hd hφ
  obtain ⟨hψ, hψb⟩ := weightedStream_bounds hφ.contDiff (m := m) (M := (C'' + 1) * N)
    (by linarith : (0 : ℝ) < ρ'') (by linarith) hP''
    (fun j hj x hx ↦ (hPb'' j hj x hx).trans (by nlinarith))
    (fun x hx ↦ (abs_weightedStream_le hφ hfB hx.1
      (by have := hx.2; rw [mem_ball_zero_iff] at this; linarith)).trans (by nlinarith))
  -- the potential source
  obtain ⟨hpC, hpb⟩ := hp hbρ'' (by positivity) hψ hψb
  have hconv : Convex ℝ H̄ :=
    convex_halfSpace_ge (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).isLinear 0
  have huH := uniqueDiffOn_closedUpper
  have hpm : ∀ j ≤ m, ∀ y : ℝ^2, 0 ≤ y 1 →
      ‖iteratedFDerivWithin ℝ j (wallPotential χ φ) H̄ y‖ ≤ Np * N := fun j hj y hy ↦
    (hpb j (by omega) y hy).trans (by
      rw [hNp]
      nlinarith [mul_nonneg (mul_nonneg hcp (by linarith : (0 : ℝ) ≤ C'' + 1)) hN])
  have hph : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
      ‖iteratedFDerivWithin ℝ m (wallPotential χ φ) H̄ y -
        iteratedFDerivWithin ℝ m (wallPotential χ φ) H̄ z‖ ≤ Np * N * ‖y - z‖ ^ α := by
    intro y z hy hz
    have := PDE.Analysis.norm_iteratedFDerivWithin_sub_le_rpow_of_convex hconv huH hpC (j := m)
      (by exact_mod_cast Nat.lt_succ_self m) hα hα1.le (fun x hx ↦ hpb m (by omega) x hx)
      (fun x hx ↦ hpb (m + 1) le_rfl x hx) hy hz
    calc _ ≤ _ := this
      _ = Np * N * ‖y - z‖ ^ α := by rw [hNp]; ring
  -- the localized vorticity
  obtain ⟨hgC, hgb, hgh⟩ := hg hd.contDiffOn hd.norm_le hd.holder
  have hgm : ∀ j ≤ m, ∀ y : ℝ^2, 0 ≤ y 1 → ‖iteratedFDerivWithin ℝ j
      (fun y ↦ χ y * weightedVorticity 1 f y) H̄ y‖ ≤ Ng * N := fun j hj y hy ↦
    (hgb j (by omega) y hy).trans (by nlinarith)
  have hgh' : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
      ‖iteratedFDerivWithin ℝ m (fun y ↦ χ y * weightedVorticity 1 f y) H̄ y -
        iteratedFDerivWithin ℝ m (fun y ↦ χ y * weightedVorticity 1 f y) H̄ z‖ ≤
          Ng * N * ‖y - z‖ ^ α := by
    intro y z hy hz
    have ht : 0 ≤ ‖y - z‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
    rcases hmk.lt_or_eq with hlt | heq
    · have := PDE.Analysis.norm_iteratedFDerivWithin_sub_le_rpow_of_convex hconv huH hgC (j := m)
        (by exact_mod_cast hlt) hα hα1.le (fun x hx ↦ hgb m hmk x hx)
        (fun x hx ↦ hgb (m + 1) hlt x hx) hy hz
      calc _ ≤ _ := this
        _ = Ng * N * ‖y - z‖ ^ α := by rw [hNg]; ring
    · subst heq
      refine (hgh y z hy hz).trans ?_
      rw [hNg]
      nlinarith [mul_nonneg (mul_nonneg hcg hN) ht]
  -- the half-plane law of order `m`
  have hgR : ∀ y : ℝ^2, 0 ≤ y 1 → (ρ + 2 * ρ'') / 3 < ‖y‖ →
      χ y * weightedVorticity 1 f y = 0 := fun _ _ hy ↦ cutoffVorticity_eq_zero hχ f hy.le
  have hpR : ∀ y : ℝ^2, 0 ≤ y 1 → (ρ + 2 * ρ'') / 3 < ‖y‖ → wallPotential χ φ y = 0 :=
    fun _ _ hy ↦ wallPotential_eq_zero hχ φ hy.le
  have hgCm : ContDiffOn ℝ m (fun y ↦ χ y * weightedVorticity 1 f y) H̄ :=
    hgC.of_le (by exact_mod_cast hmk)
  have hpCm : ContDiffOn ℝ m (wallPotential χ φ) H̄ := hpC.of_le (by exact_mod_cast Nat.le_succ m)
  have hgv := hL.contDiffOn_succ hm hα hα1 hb1 hgCm hgR hgm hgh'
  have hgvb := hL.norm_iteratedFDerivWithin_le hm hα hα1 hb1 hgCm hgR hgm hgh'
  have hgvh := hL.holder_iteratedFDerivWithin hm hα hα1 hb1 hgCm hgR hgm hgh'
  have hpv := hL.contDiffOn_succ hm hα hα1 hb1 hpCm hpR hpm hph
  have hpvb := hL.norm_iteratedFDerivWithin_le hm hα hα1 hb1 hpCm hpR hpm hph
  have hpvh := hL.holder_iteratedFDerivWithin hm hα hα1 hb1 hpCm hpR hpm hph
  -- the representation on the disc of radius `ρ`
  set S := H̄ ∩ ball (0 : ℝ^2) ρ
  have hu := uniqueDiffOn_closedUpper_inter_ball hρ0
  have hSa : ∀ x ∈ S, ‖x‖ < (2 * ρ + ρ'') / 3 := fun x hx ↦ by
    have := hx.2
    rw [mem_ball_zero_iff] at this
    linarith
  have hSρ : ∀ x ∈ S, ‖x‖ ≤ ρ := fun x hx ↦ by
    have := hx.2
    rw [mem_ball_zero_iff] at this
    exact this.le
  set P := planarStreamVelocity (weightedStream 1 φ)
  set PZ := planarStreamVelocity (halfSpaceGreenPotential (wallCommutator χ φ))
  set Ug := halfPlaneVelocity (fun y ↦ χ y * weightedVorticity 1 f y)
  set Up := halfPlaneVelocity (wallPotential χ φ)
  have heq : EqOn P (fun y ↦ Ug y - PZ y - Up y) S := fun x hx ↦
    planarStreamVelocity_weightedStream_eq hχ hφ hd.continuous hx.1 (hSa x hx)
  have hZc : ∀ x ∈ S, ContDiffAt ℝ (m + 2 : ℕ) PZ x := fun x hx ↦
    contDiffAt_planarStreamVelocity_greenPotential_wallCommutator hχ hφ.contDiff (hSa x hx)
      (m + 2)
  have hZS : ContDiffOn ℝ (m + 2 : ℕ) PZ S := fun x hx ↦ (hZc x hx).contDiffWithinAt
  have hgS : ContDiffOn ℝ (m + 1) Ug S := hgv.mono inter_subset_left
  have hpS : ContDiffOn ℝ (m + 1) Up S := hpv.mono inter_subset_left
  have hZS' : ContDiffOn ℝ (m + 1) PZ S := hZS.of_le (by exact_mod_cast (by omega : m + 1 ≤ m + 2))
  have hPC : ContDiffOn ℝ (m + 1) P S := ((hgS.sub hZS').sub hpS).congr heq
  have hD : ∀ j ≤ m + 1, ∀ x ∈ S, iteratedFDerivWithin ℝ j P S x =
      iteratedFDerivWithin ℝ j Ug H̄ x - iteratedFDeriv ℝ j PZ x -
        iteratedFDerivWithin ℝ j Up H̄ x := by
    intro j hj x hx
    have hjn : (j : WithTop ℕ∞) ≤ m + 1 := by exact_mod_cast hj
    rw [iteratedFDerivWithin_congr heq hx,
      fun_iteratedFDerivWithin_sub_apply (((hgS.sub hZS').of_le hjn) x hx) ((hpS.of_le hjn) x hx)
        hu hx,
      fun_iteratedFDerivWithin_sub_apply ((hgS.of_le hjn) x hx) ((hZS'.of_le hjn) x hx) hu hx,
      iteratedFDerivWithin_inter_open (f := Ug) isOpen_ball hx.2,
      iteratedFDerivWithin_inter_open (f := Up) isOpen_ball hx.2,
      iteratedFDerivWithin_eq_iteratedFDeriv (f := PZ) hu ((hZc x hx).of_le
        (by exact_mod_cast (by omega : j ≤ m + 2))) hx]
  refine ⟨⟨hPC, fun j hj x hx ↦ ?_⟩, fun x hx y hy ↦ ?_⟩
  · rw [hD j hj x hx]
    have h1 := hgvb j hj x hx.1
    have h2 := hZ hd.continuous hfB hφ j (by omega) x (hSρ x hx)
    have h3 := hpvb j hj x hx.1
    calc _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ CL * (Ng * N) + cZ * N + CL * (Np * N) := add_le_add (add_le_add h1 h2) h3
      _ ≤ (CL * Ng + cZ + CL * Np + (CL * Ng + 3 * cZ + CL * Np)) * N := by
        have : 0 ≤ (CL * Ng + 3 * cZ + CL * Np) * N := by positivity
        nlinarith
  · rw [hD (m + 1) le_rfl x hx, hD (m + 1) le_rfl y hy]
    have ht : 0 ≤ ‖x - y‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
    have h1 := hgvh x y hx.1 hy.1
    have h3 := hpvh x y hx.1 hy.1
    have h2 : ‖iteratedFDeriv ℝ (m + 1) PZ x - iteratedFDeriv ℝ (m + 1) PZ y‖ ≤
        3 * (cZ * N) * ‖x - y‖ ^ α := by
      have hw : ∀ z ∈ S, iteratedFDerivWithin ℝ (m + 1) PZ S z = iteratedFDeriv ℝ (m + 1) PZ z :=
        fun z hz ↦ iteratedFDerivWithin_eq_iteratedFDeriv hu ((hZc z hz).of_le
          (by exact_mod_cast (by omega : m + 1 ≤ m + 2))) hz
      have hw' : ∀ z ∈ S, iteratedFDerivWithin ℝ (m + 1 + 1) PZ S z =
          iteratedFDeriv ℝ (m + 1 + 1) PZ z :=
        fun z hz ↦ iteratedFDerivWithin_eq_iteratedFDeriv hu ((hZc z hz).of_le le_rfl) hz
      rw [← hw x hx, ← hw y hy]
      exact PDE.Analysis.norm_iteratedFDerivWithin_sub_le_rpow_of_convex
        (convex_closedUpper_inter_ball ρ) hu hZS (j := m + 1)
        (by exact_mod_cast (by omega : m + 1 < m + 2)) hα hα1.le
        (fun z hz ↦ (hw z hz).symm ▸ hZ hd.continuous hfB hφ (m + 1) (by omega) z (hSρ z hz))
        (fun z hz ↦ (hw' z hz).symm ▸ hZ hd.continuous hfB hφ (m + 1 + 1) (by omega) z
          (hSρ z hz)) hx hy
    have hsplit : ∀ (A B C A' B' C' : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) ↦ ℝ^2) (ℝ^2)),
        A - B - C - (A' - B' - C') = (A - A') - (B - B') - (C - C') := by
      intros; abel
    rw [hsplit]
    calc _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ CL * (Ng * N) * ‖x - y‖ ^ α + 3 * (cZ * N) * ‖x - y‖ ^ α +
          CL * (Np * N) * ‖x - y‖ ^ α := add_le_add (add_le_add h1 h2) h3
      _ ≤ (CL * Ng + cZ + CL * Np + (CL * Ng + 3 * cZ + CL * Np)) * N * ‖x - y‖ ^ α := by
        have : 0 ≤ (CL * Ng + cZ + CL * Np) * N * ‖x - y‖ ^ α := by positivity
        nlinarith

/-- **The bounds of every order up to `k + 1`** on the closed upper half-plane inside the disc
of radius `0 < ρ < 3/4`, for data of class `C^{k,α}`, `k ≥ 1`. They are the input of the higher
regularity of the velocity of the cell. Proof: induction on the order, from
`exists_hasStreamBounds_one` with the step `exists_hasStreamBounds_succ`; the step shrinks the
disc, so the induction hypothesis is taken for every radius. -/
theorem exists_hasStreamBounds (hk : 1 ≤ k) (hα : 0 < α) (hα1 : α < 1) :
    ∀ m : ℕ, 1 ≤ m → m ≤ k + 1 → ∀ ρ : ℝ, 0 < ρ → ρ < 3 / 4 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {f φ : ℝ^2 → ℝ} {N : ℝ}, IsWallDatum k α N f →
        IsRescaledStream 1 f φ → HasStreamBounds m ρ C N φ := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact fun _ ρ hρ0 hρ ↦ exists_hasStreamBounds_one hk hρ0 hρ
  | succ m hm ih =>
    intro hmk ρ hρ0 hρ
    obtain ⟨C, hC, h⟩ := exists_hasStreamBounds_succ hm (by omega) hα hα1
      (fun ρ' h0 h1 ↦ ih (by omega) ρ' h0 h1) hρ0 hρ
    exact ⟨C, hC, fun hd hφ ↦ (h hd hφ).1⟩

/-- **The Hölder bound of the derivative of order `k + 1`** of the velocity of the weighted
stream on the closed upper half-plane inside the disc of radius `0 < ρ < 3/4`, for data of
class `C^{k,α}`, `k ≥ 1`. It gives the Hölder bound of the top derivative of the velocity of the
cell. Proof: the second conclusion of `exists_hasStreamBounds_succ` at `m = k`. -/
theorem exists_holder_stream (hk : 1 ≤ k) (hα : 0 < α) (hα1 : α < 1) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ρ < 3 / 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f φ : ℝ^2 → ℝ} {N : ℝ}, IsWallDatum k α N f →
      IsRescaledStream 1 f φ → ∀ x ∈ H̄ ∩ ball (0 : ℝ^2) ρ, ∀ y ∈ H̄ ∩ ball (0 : ℝ^2) ρ,
        ‖iteratedFDerivWithin ℝ (k + 1) (planarStreamVelocity (weightedStream 1 φ))
            (H̄ ∩ ball 0 ρ) x -
          iteratedFDerivWithin ℝ (k + 1) (planarStreamVelocity (weightedStream 1 φ))
            (H̄ ∩ ball 0 ρ) y‖ ≤ C * N * ‖x - y‖ ^ α := by
  obtain ⟨C, hC, h⟩ := exists_hasStreamBounds_succ hk le_rfl hα hα1
    (fun ρ' h0 h1 ↦ exists_hasStreamBounds hk hα hα1 k hk (by omega) ρ' h0 h1) hρ0 hρ
  exact ⟨C, hC, fun hd hφ ↦ (h hd hφ).2⟩

end Euler.BoundaryBlowup
