/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.LocalTheory.NearWallVelocityHigherStream

/-!
# Higher regularity of the velocity near the wall

## Motivation

Does the velocity of the cell gain one derivative over a vorticity of class `C^{k,α}`, with
bounds that are linear in the norm of the vorticity? The local theory asks this of a velocity
law, and the regularity of its solutions rests on it (step 1 of the Euler outline, the local
theory near the wall; question `bb-euler`).

## The idea

For data `f` of class `C^{k,α}` within the closed upper half-plane, `k ≥ 1`, with derivatives
of orders `j ≤ k` at most `N` and `Dᵏf` `α`-Hölder with constant `N` there, the velocity of the
cell stream is of class `C^{k+1}` on the closed upper half-plane inside the disc of radius
`1/2`, its derivatives of orders `j ≤ k + 1` within the closed upper half-plane are at most
`C N` inside the disc of radius `3/8`, and its derivative of order `k + 1` is `α`-Hölder there
with constant `C N`, with `C` depending only on `k` and `α`.

On the unit disc `u = r^{-1/2} • ∇^⊥ψ + (2 r^{3/2})⁻¹ • (ψ e₀)` with smooth weights, where
`ψ = φ r^{1/2}` is the weighted stream. The weighted stream and its velocity have the bounds of
order `k + 2` and `k + 1` with the Hölder bound of the top order (`exists_hasStreamBounds`,
`exists_holder_stream`), so the bounds follow from the Leibniz bounds for bilinear products.

## Main results

* `exists_rescaledVelocity_higher`: for **all** `k ≥ 1` and `α ∈ (0, 1)` there is a constant `C`
  such that the regularity, the bounds `C N` and the Hölder bound `C N` hold for all data of
  class `C^{k,α}` with norms at most `N` and all cell streams of the data at the scale one.

## Relations

The bounds of the velocity of the weighted stream are `exists_hasStreamBounds` and
`exists_holder_stream` (`NearWallVelocityHigherStream.lean`). The bounds of the weighted stream
itself are `weightedStream_bounds`, and the half-disc is convex with unique differentiability by
`convex_closedUpper_inter_ball` and `uniqueDiffOn_closedUpper_inter_ball`
(`NearWallVelocityHigherData.lean`). The weights are `wallVelocityWeight` and `wallStreamWeight`
(`NearWallVelocityWeights.lean`), and the formula for `u` is `rescaledVelocity_eq_weightedStream`
(`NearWallVelocitySize.lean`).

`WallLawHigher.lean` multiplies by the cutoff of the velocity law and obtains the bounds of the
cut-off velocity (`exists_cutVelocity_higher`). `WallRegularity.lean` uses the theorem for the
regularity of the stream function at every scale (`IsRescaledStream.contDiffOn_higher`). The
orders zero and one are in `NearWallVelocitySize.lean`, `NearWallVelocityKato.lean`,
`NearWallVelocityHolder.lean` and `NearWallVelocityLogLipschitz.lean`.

## What stays open

The constant `C` is not computed. The bounds hold inside the disc of radius `3/8`, which is what
the cut-off velocity needs.
-/

@[expose] public noncomputable section

open Set Filter Metric GreenFunction SobolevSpace IncompressibleFlow
open scoped Topology
open PDE.Analysis (evenReflection evenReflection_of_nonneg continuous_evenReflection)

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

set_option quotPrecheck false in
local notation "H̄" => {y : ℝ^2 | 0 ≤ y 1}

private theorem bounds_on_half {w : ℝ^2 → ℝ}
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (ball (0 : ℝ^2) (1 / 1))) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ContDiffOn ℝ n w (H̄ ∩ ball (0 : ℝ^2) (1 / 2)) ∧
      ∀ j ≤ n, ∀ x ∈ H̄ ∩ ball (0 : ℝ^2) (1 / 2),
        ‖iteratedFDerivWithin ℝ j w (H̄ ∩ ball (0 : ℝ^2) (1 / 2)) x‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := exists_bound_iteratedFDeriv_on_ball hw (by norm_num : (1 / 2 : ℝ) < 1 / 1)
    n
  have hsub : H̄ ∩ ball (0 : ℝ^2) (1 / 2) ⊆ ball 0 (1 / 1) := fun x hx ↦ by
    have := hx.2
    rw [mem_ball_zero_iff] at this ⊢
    linarith
  have hu := uniqueDiffOn_closedUpper_inter_ball (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨C, hC, (hw.of_le (WithTop.coe_le_coe.mpr le_top)).mono hsub, fun j hj x hx ↦ ?_⟩
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hu
    ((hw.contDiffAt (isOpen_ball.mem_nhds (hsub hx))).of_le (WithTop.coe_le_coe.mpr le_top)) hx]
  exact hb j hj x (by have := hx.2; rw [mem_ball_zero_iff] at this; exact this.le)

/-- **Higher regularity of the velocity near the wall.** For `k ≥ 1` and `0 < α < 1` there is a
constant `C` such that for data `f` of class `C^k` within the closed upper half-plane with
derivatives of orders `j ≤ k` at most `N` and `Dᵏf` `α`-Hölder with constant `N` there, the
velocity `u` of the cell stream is `C^{k+1}` on the closed upper half-plane inside the disc of
radius `1/2`, and on the closed upper half-plane inside the disc of radius `3/8` its
derivatives within the closed upper half-plane of orders `j ≤ k + 1` are at most `C N` and
`D^{k+1}u` is `α`-Hölder with constant `C N`.

It matters because a velocity law has to gain one derivative with linear bounds for the
solutions of the local theory to be regular. Proof: `u` is a sum of two products of a smooth
weight with the velocity of the weighted stream and with the weighted stream, whose bounds of
orders up to `k + 1` and top Hölder bounds are known; the Leibniz bounds for bilinear maps give
the claim. -/
theorem exists_rescaledVelocity_higher {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : 0 < α)
    (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f φ : ℝ^2 → ℝ} {N : ℝ}, ContDiffOn ℝ k f H̄ →
      (∀ j ≤ k, ∀ y : ℝ^2, 0 ≤ y 1 → ‖iteratedFDerivWithin ℝ j f H̄ y‖ ≤ N) →
      (∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
        ‖iteratedFDerivWithin ℝ k f H̄ y - iteratedFDerivWithin ℝ k f H̄ z‖ ≤
          N * ‖y - z‖ ^ α) →
      IsRescaledStream 1 f φ →
      ContDiffOn ℝ (k + 1) (rescaledVelocity 1 φ) (H̄ ∩ ball 0 (1 / 2)) ∧
      (∀ j ≤ k + 1, ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 3 / 8 →
        ‖iteratedFDerivWithin ℝ j (rescaledVelocity 1 φ) H̄ x‖ ≤ C * N) ∧
      ∀ x x' : ℝ^2, 0 ≤ x 1 → 0 ≤ x' 1 → ‖x‖ ≤ 3 / 8 → ‖x'‖ ≤ 3 / 8 →
        ‖iteratedFDerivWithin ℝ (k + 1) (rescaledVelocity 1 φ) H̄ x -
          iteratedFDerivWithin ℝ (k + 1) (rescaledVelocity 1 φ) H̄ x'‖ ≤
            C * N * ‖x - x'‖ ^ α := by
  obtain ⟨C₁, hC₁, hS₁⟩ := exists_hasStreamBounds (α := α) hk hα hα1 (k + 1) (by omega) le_rfl
    (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂, hS₂⟩ := exists_holder_stream (α := α) hk hα hα1 (ρ := 1 / 2) (by norm_num)
    (by norm_num)
  obtain ⟨Cw, hCw, hwC, hwb⟩ := bounds_on_half contDiffOn_wallVelocityWeight (k + 2)
  obtain ⟨Cs, hCs, hsC, hsb⟩ := bounds_on_half contDiffOn_wallStreamWeight (k + 2)
  set B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ^2 →L[ℝ] ℝ^2)
  have hB : ‖B‖ ≤ 1 := ContinuousLinearMap.opNorm_lsmul_le
  set e : ℝ^2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  set L : ℝ →L[ℝ] ℝ^2 := (ContinuousLinearMap.id ℝ ℝ).smulRight e
  have hL : ‖L‖ ≤ 1 := by
    rw [ContinuousLinearMap.norm_smulRight_apply, PiLp.norm_single, norm_one, mul_one]
    exact ContinuousLinearMap.norm_id_le
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = C₁ + C₂ + 1 := ⟨_, rfl⟩
  have hM1 : C₁ ≤ M := by linarith
  have hM2 : C₂ ≤ M := by linarith
  have hM3 : 1 ≤ M := by linarith
  have hM : 0 ≤ M := by linarith
  refine ⟨2 * (2 ^ (k + 1) * (6 * (Cw + Cs) * (3 * M))), by positivity,
    fun {f φ N} hf hfb hfh hφ ↦ ?_⟩
  -- the even extension of the datum
  set F := evenReflection f
  have hFe : EqOn F f H̄ := fun _ hy ↦ evenReflection_of_nonneg hy
  have hd : IsWallDatum k α N F := by
    refine ⟨continuous_evenReflection hf.continuousOn,
      hf.congr hFe, fun j hj y hy ↦ ?_, fun y z hy hz ↦ ?_⟩
    · rw [iteratedFDerivWithin_congr hFe hy]
      exact hfb j hj y hy
    · rw [iteratedFDerivWithin_congr hFe hy, iteratedFDerivWithin_congr hFe hz]
      exact hfh y z hy hz
  have hφF := hφ.evenReflection
  have hN := hd.nonneg
  set S := H̄ ∩ ball (0 : ℝ^2) (1 / 2)
  have hu := uniqueDiffOn_closedUpper_inter_ball (by norm_num : (0 : ℝ) < 1 / 2)
  have hconv := convex_closedUpper_inter_ball (1 / 2)
  obtain ⟨hPC, hPb⟩ := hS₁ hd hφF
  have hPh := hS₂ hd hφF
  set P := planarStreamVelocity (weightedStream 1 φ)
  -- the weighted stream
  obtain ⟨hψC, hψb⟩ := weightedStream_bounds hφ.contDiff (m := k + 1) (M := M * N)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hPC
    (fun j hj x hx ↦ (hPb j hj x hx).trans (mul_le_mul_of_nonneg_right hM1 hN))
    (fun x hx ↦ (abs_weightedStream_le hφF (fun y hy ↦ hd.abs_le hy) hx.1
      (by have := hx.2; rw [mem_ball_zero_iff] at this; linarith)).trans (by nlinarith))
  set Ψ : ℝ^2 → ℝ^2 := fun y ↦ L (weightedStream 1 φ y)
  have hΨC : ContDiffOn ℝ (k + 1 + 1) Ψ S := L.contDiff.comp_contDiffOn hψC
  have hΨb : ∀ j ≤ k + 1 + 1, ∀ x ∈ S, ‖iteratedFDerivWithin ℝ j Ψ S x‖ ≤ M * N := by
    intro j hj x hx
    refine (L.norm_iteratedFDerivWithin_comp_left (hψC.contDiffWithinAt hx) hu hx
      (by exact_mod_cast hj)).trans ?_
    have := hψb j hj x hx
    calc ‖L‖ * _ ≤ 1 * (M * N) := mul_le_mul hL this (norm_nonneg _) zero_le_one
      _ = M * N := one_mul _
  have hΨh : ∀ x ∈ S, ∀ y ∈ S, ‖iteratedFDerivWithin ℝ (k + 1) Ψ S x -
      iteratedFDerivWithin ℝ (k + 1) Ψ S y‖ ≤ 3 * M * N * ‖x - y‖ ^ α := fun x hx y hy ↦ by
    have := PDE.Analysis.norm_iteratedFDerivWithin_sub_le_rpow_of_convex hconv hu hΨC (j := k + 1)
      (by exact_mod_cast Nat.lt_succ_self (k + 1)) hα hα1.le
      (fun z hz ↦ hΨb (k + 1) (by omega) z hz)
      (fun z hz ↦ hΨb (k + 1 + 1) le_rfl z hz) hx hy
    calc _ ≤ _ := this
      _ = 3 * M * N * ‖x - y‖ ^ α := by ring
  -- the representation of the velocity
  have heq : EqOn (rescaledVelocity 1 φ)
      (fun y ↦ B (wallVelocityWeight y) (P y) + B (wallStreamWeight y) (Ψ y)) S := by
    intro y hy
    have hy1 : ‖y‖ < 1 / 1 := by have := hy.2; rw [mem_ball_zero_iff] at this; linarith
    rw [rescaledVelocity_eq_weightedStream hφ.contDiff (radius_pos_of_norm_lt one_pos hy1)]
    simp only [B, Ψ, L, ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, mul_smul]
    rfl
  have hPC' : ContDiffOn ℝ (k + 1) P S := hPC
  have hk12 : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ ((k + 2 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast (by omega : k + 1 ≤ k + 2)
  have hwC' : ContDiffOn ℝ (k + 1) wallVelocityWeight S := hwC.of_le (by exact_mod_cast hk12)
  have hsC' : ContDiffOn ℝ (k + 1) wallStreamWeight S := hsC.of_le (by exact_mod_cast hk12)
  have hΨC' : ContDiffOn ℝ (k + 1) Ψ S := hΨC.of_le le_self_add
  have h1C : ContDiffOn ℝ (k + 1) (fun y ↦ B (wallVelocityWeight y) (P y)) S := hwC'.smul hPC'
  have h2C : ContDiffOn ℝ (k + 1) (fun y ↦ B (wallStreamWeight y) (Ψ y)) S := hsC'.smul hΨC'
  have huC : ContDiffOn ℝ (k + 1) (rescaledVelocity 1 φ) S := (h1C.add h2C).congr heq
  have hD : ∀ j ≤ k + 1, ∀ x ∈ S, iteratedFDerivWithin ℝ j (rescaledVelocity 1 φ) S x =
      iteratedFDerivWithin ℝ j (fun y ↦ B (wallVelocityWeight y) (P y)) S x +
        iteratedFDerivWithin ℝ j (fun y ↦ B (wallStreamWeight y) (Ψ y)) S x := by
    intro j hj x hx
    have hjn : (j : WithTop ℕ∞) ≤ k + 1 := by exact_mod_cast hj
    rw [iteratedFDerivWithin_congr heq hx]
    exact fun_iteratedFDerivWithin_add_apply ((h1C.of_le hjn) x hx) ((h2C.of_le hjn) x hx) hu hx
  have hS38 : ∀ {x : ℝ^2}, 0 ≤ x 1 → ‖x‖ ≤ 3 / 8 → x ∈ S := fun hx hxρ ↦
    ⟨hx, by rw [mem_ball_zero_iff]; linarith⟩
  have hMN1 := mul_le_mul_of_nonneg_right hM1 hN
  have hMN2 := mul_le_mul_of_nonneg_right hM2 hN
  have hMN := mul_nonneg hM hN
  have hPb' : ∀ j ≤ k + 1, ∀ x ∈ S, ‖iteratedFDerivWithin ℝ j P S x‖ ≤ 3 * M * N :=
    fun j hj x hx ↦ (hPb j hj x hx).trans (by nlinarith)
  have hPh' : ∀ x ∈ S, ∀ y ∈ S, ‖iteratedFDerivWithin ℝ (k + 1) P S x -
      iteratedFDerivWithin ℝ (k + 1) P S y‖ ≤ 3 * M * N * ‖x - y‖ ^ α := fun x hx y hy ↦
    (hPh x hx y hy).trans (by
      have : 0 ≤ ‖x - y‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
      have h1 : C₂ * N ≤ 3 * M * N := by nlinarith
      exact mul_le_mul_of_nonneg_right h1 this)
  have hΨb' : ∀ j ≤ k + 1, ∀ x ∈ S, ‖iteratedFDerivWithin ℝ j Ψ S x‖ ≤ 3 * M * N :=
    fun j hj x hx ↦ (hΨb j (by omega) x hx).trans (by nlinarith)
  refine ⟨huC, fun j hj x hx hxρ ↦ ?_, fun x x' hx hx' hxρ hx'ρ ↦ ?_⟩
  · have hxS := hS38 hx hxρ
    rw [← iteratedFDerivWithin_inter_open isOpen_ball hxS.2, hD j hj x hxS]
    have e1 := PDE.Analysis.norm_iteratedFDerivWithin_bilinear_le_mul B hu
      (hwC'.of_le (by exact_mod_cast hj)) (hPC'.of_le (by exact_mod_cast hj)) (Mw := Cw + Cs)
      (Mf := 3 * M * N) (fun i hi z hz ↦ (hwb i (by omega) z hz).trans (by linarith))
      (fun i hi z hz ↦ hPb' i (by omega) z hz) hxS
    have e2 := PDE.Analysis.norm_iteratedFDerivWithin_bilinear_le_mul B hu
      (hsC'.of_le (by exact_mod_cast hj)) (hΨC'.of_le (by exact_mod_cast hj)) (Mw := Cw + Cs)
      (Mf := 3 * M * N) (fun i hi z hz ↦ (hsb i (by omega) z hz).trans (by linarith))
      (fun i hi z hz ↦ hΨb' i (by omega) z hz) hxS
    have h2 : (2 : ℝ) ^ j ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) hj
    have hX : 0 ≤ (Cw + Cs) * (3 * M * N) := by positivity
    have e3 : ‖B‖ * (2 ^ j * ((Cw + Cs) * (3 * M * N))) ≤ 2 ^ (k + 1) * ((Cw + Cs) * (3 * M)) * N :=
      calc _ ≤ 1 * (2 ^ (k + 1) * ((Cw + Cs) * (3 * M * N))) :=
            mul_le_mul hB (mul_le_mul_of_nonneg_right h2 hX) (by positivity) zero_le_one
        _ = 2 ^ (k + 1) * ((Cw + Cs) * (3 * M)) * N := by ring
    have hY : 0 ≤ 2 ^ (k + 1) * (6 * (Cw + Cs) * (3 * M)) * N := by positivity
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ 2 ^ (k + 1) * ((Cw + Cs) * (3 * M)) * N + 2 ^ (k + 1) * ((Cw + Cs) * (3 * M)) * N :=
        add_le_add (e1.trans e3) (e2.trans e3)
      _ ≤ _ := by nlinarith
  · have hxS := hS38 hx hxρ
    have hx'S := hS38 hx' hx'ρ
    rw [← iteratedFDerivWithin_inter_open isOpen_ball hxS.2,
      ← iteratedFDerivWithin_inter_open isOpen_ball hx'S.2, hD (k + 1) le_rfl x hxS,
      hD (k + 1) le_rfl x' hx'S]
    have e1 := PDE.Analysis.norm_iteratedFDerivWithin_bilinear_sub_le_rpow B hconv hu
      (hwC.of_le (by exact_mod_cast le_rfl)) hPC' (Mw := Cw + Cs) (Mf := 3 * M * N) hα hα1.le
      (fun i hi z hz ↦ (hwb i (by omega) z hz).trans (by linarith)) hPb' hPh' hxS hx'S
    have e2 := PDE.Analysis.norm_iteratedFDerivWithin_bilinear_sub_le_rpow B hconv hu
      (hsC.of_le (by exact_mod_cast le_rfl)) hΨC' (Mw := Cw + Cs) (Mf := 3 * M * N) hα
      hα1.le (fun i hi z hz ↦ (hsb i (by omega) z hz).trans (by linarith)) hΨb' hΨh hxS hx'S
    have ht : 0 ≤ ‖x - x'‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
    have hX : 0 ≤ 2 ^ (k + 1) * (6 * ((Cw + Cs) * (3 * M * N))) := by positivity
    have e3 : ‖B‖ * (2 ^ (k + 1) * (6 * ((Cw + Cs) * (3 * M * N)))) * ‖x - x'‖ ^ α ≤
        2 ^ (k + 1) * (6 * (Cw + Cs) * (3 * M)) * N * ‖x - x'‖ ^ α :=
      calc _ ≤ 1 * (2 ^ (k + 1) * (6 * ((Cw + Cs) * (3 * M * N)))) * ‖x - x'‖ ^ α :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB hX) ht
        _ = _ := by ring
    have hsplit : ∀ A A' Z Z' : ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) ↦ ℝ^2) (ℝ^2),
        A + Z - (A' + Z') = (A - A') + (Z - Z') := by
      intros; abel
    rw [hsplit]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ 2 ^ (k + 1) * (6 * (Cw + Cs) * (3 * M)) * N * ‖x - x'‖ ^ α +
          2 ^ (k + 1) * (6 * (Cw + Cs) * (3 * M)) * N * ‖x - x'‖ ^ α :=
        add_le_add (e1.trans e3) (e2.trans e3)
      _ = _ := by ring

end Euler.BoundaryBlowup
