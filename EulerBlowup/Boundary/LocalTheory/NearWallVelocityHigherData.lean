/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.LocalTheory.NearWallVelocityLogLipschitz

/-!
# Higher derivatives near the wall: the sources and the stream

## Motivation

The higher regularity of the velocity near the wall is a bootstrap in the order of
differentiation. Which bounds of the sources of the localized equation and of the weighted
stream does one step of it need? (step 1 of the Euler outline, the local theory near the wall;
question `bb-euler`)

## The idea

The weighted stream `ψ = φ r^{1/2}` localized by a cutoff `χ` is the half-plane Green potential
of `χ Ω† - Z - p`, with `Ω†` the weighted vorticity, `Z` the commutator and `p` the potential
source. The ingredients below bound each of them at a given order, with derivatives taken
within the closed upper half-plane `H̄` or within its part `H̄ ∩ B_ρ` inside the disc of radius
`ρ`, a convex set with unique differentiability:

* smooth weights have bounded derivatives of every order, globally for compactly supported
  weights and on discs of radius `ρ < 1` for the velocity weights;
* the localized vorticity of data of class `C^{k,α}` with norms `N` is of class `C^{k,α}` with
  norms `c N`, by the Leibniz rule for the product of a smooth weight and the datum;
* the velocity of the commutator potential has derivatives of order `j ≤ n` at most `c B`
  inside the disc of radius `ρ < a`, by the interior estimates of a harmonic function;
* if the velocity `∇^⊥ψ` of the weighted stream is `C^m` on `H̄ ∩ B_ρ` with derivatives at
  most `M` and `|ψ| ≤ M` there, then `ψ` is `C^{m+1}` there with derivatives at most `M`, since
  `Dψ = R ∇^⊥ψ` with `R` the rotation;
* the potential source of a cutoff whose support lies in `B_ρ` is then `C^{m+1}` on `H̄` with
  derivatives at most `c M`.

## Main results

* `convex_closedUpper_inter_ball`, `uniqueDiffOn_closedUpper_inter_ball`: the set `H̄ ∩ B_ρ` is
  convex and, for `ρ > 0`, has unique differentiability (**all** `ρ`).
* `exists_bound_iteratedFDeriv_on_ball`: a bound of the derivatives of orders `j ≤ n` of a weight
  smooth on the unit disc, on a smaller closed disc (**all** weights and `n`).
* `exists_holderData_cutoffVorticity`: the `C^{k,α}` bounds `c N` of the localized vorticity, for
  **all** cutoffs, `k`, `α ∈ (0, 1]` and data with norms at most `N`.
* `exists_norm_iteratedFDeriv_planarStreamVelocity_le`: the bounds `c B` of the velocity of the
  commutator potential in the disc of radius `ρ < a`, for **all** cutoffs, `n` and cell streams
  of data bounded by `B`.
* `weightedStream_bounds`: the stream from its velocity (**all** `C²` streams, `m` and
  `0 < ρ ≤ 1`).
* `exists_wallPotential_bounds`: the bounds `c M` of the potential source (**all** cutoffs, `m`
  and `ρ > b`).

## Relations

The cutoffs and the commutator are `IsWallCutoff` and `wallCommutator`
(`NearWallVelocityRepresentation.lean`). The weights `wallVorticityWeight` and
`wallPotentialWeight` with the product formulas `cutoffVorticity_eq_mul` and
`wallPotential_eq_mul` are from `NearWallVelocityWeights.lean`. The interior estimate of the
commutator potential is `norm_iteratedFDeriv_greenPotential_wallCommutator_le`
(`NearWallVelocityStream.lean`).

`NearWallVelocityHigherStream.lean` uses the bounds of the three sources in the step of its
bootstrap. `NearWallVelocityHigher.lean` uses `weightedStream_bounds` and
`exists_bound_iteratedFDeriv_on_ball` for the velocity. `uniqueDiffOn_closedUpper_inter_ball` is
also used in `WallRegularity.lean` and in `Velocity/MainSourceRegularity.lean`.

## What stays open

The constants `c` are not computed. Nothing else in this module.
-/

@[expose] public noncomputable section

open Set Filter Metric GreenFunction SobolevSpace IncompressibleFlow
open scoped Topology

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

set_option quotPrecheck false in
local notation "H̄" => {y : ℝ^2 | 0 ≤ y 1}

variable {χ f φ : ℝ^2 → ℝ} {a b B : ℝ}

/-! ### The sets -/

/-- The closed upper half-plane inside a disc is convex. -/
theorem convex_closedUpper_inter_ball (ρ : ℝ) : Convex ℝ (H̄ ∩ ball (0 : ℝ^2) ρ) :=
  (convex_halfSpace_ge (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).isLinear 0).inter
    (convex_ball _ _)

/-- The closed upper half-plane inside a disc has unique differentiability. -/
theorem uniqueDiffOn_closedUpper_inter_ball {ρ : ℝ} (hρ : 0 < ρ) :
    UniqueDiffOn ℝ (H̄ ∩ ball (0 : ℝ^2) ρ) := by
  refine uniqueDiffOn_convex (convex_closedUpper_inter_ball ρ)
    ⟨EuclideanSpace.single (1 : Fin 2) (ρ / 2), ?_⟩
  rw [mem_interior]
  have hopen : IsOpen {y : ℝ^2 | 0 < y 1} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous
  refine ⟨{y : ℝ^2 | 0 < y 1} ∩ ball 0 ρ,
    fun y hy ↦ ⟨show (0 : ℝ) ≤ y 1 from le_of_lt hy.1, hy.2⟩,
    hopen.inter isOpen_ball, ?_, ?_⟩
  · change 0 < (EuclideanSpace.single (1 : Fin 2) (ρ / 2) : ℝ^2) 1
    simp only [PiLp.single_apply]
    simp
    linarith
  · rw [mem_ball_zero_iff, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith

/-! ### Smooth weights -/

/-- A weight smooth on the unit disc has bounded derivatives of the orders `j ≤ n` on the
closed disc of radius `ρ < 1`. -/
theorem exists_bound_iteratedFDeriv_on_ball {w : ℝ^2 → ℝ}
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (ball (0 : ℝ^2) (1 / 1))) {ρ : ℝ} (hρ : ρ < 1 / 1) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ n, ∀ x : ℝ^2, ‖x‖ ≤ ρ → ‖iteratedFDeriv ℝ j w x‖ ≤ C := by
  have hK : IsCompact (closedBall (0 : ℝ^2) ρ) := isCompact_closedBall _ _
  have hKU : closedBall (0 : ℝ^2) ρ ⊆ ball 0 (1 / 1) := closedBall_subset_ball hρ
  have hcont : ∀ j : ℕ, ContinuousOn (iteratedFDeriv ℝ j w) (closedBall (0 : ℝ^2) ρ) :=
    fun j ↦ ((hw.continuousOn_iteratedFDerivWithin (WithTop.coe_le_coe.mpr le_top)
      isOpen_ball.uniqueDiffOn).congr
      (iteratedFDerivWithin_of_isOpen j isOpen_ball).symm).mono hKU
  induction n with
  | zero =>
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hcont 0)
    refine ⟨max C 0, le_max_right _ _, fun j hj x hx ↦ ?_⟩
    obtain rfl : j = 0 := by omega
    exact (hC x (by simpa using hx)).trans (le_max_left _ _)
  | succ n ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    obtain ⟨C', hC'⟩ := hK.exists_bound_of_continuousOn (hcont (n + 1))
    refine ⟨max C C', le_max_of_le_left hC0, fun j hj x hx ↦ ?_⟩
    rcases Nat.lt_or_ge j (n + 1) with h | h
    · exact (hC j (by omega) x hx).trans (le_max_left _ _)
    · obtain rfl : j = n + 1 := by omega
      exact (hC' x (by simpa using hx)).trans (le_max_right _ _)

/-! ### The localized vorticity -/

/-- **The localized vorticity of `C^{k,α}` data**: for `f` of class `C^k` within the closed
upper half-plane with derivatives of orders `j ≤ k` at most `N` and `Dᵏf` `α`-Hölder with
constant `N` there, `χ Ω†` is of class `C^k` within it with derivatives at most `c N` and
`Dᵏ(χ Ω†)` `α`-Hölder with constant `c N`. Proof: `χ Ω†` is the product of the smooth compactly
supported weight `χ r^{3/2}` and the datum, and the Leibniz bounds for bilinear maps apply. -/
theorem exists_holderData_cutoffVorticity (hχ : IsWallCutoff χ a b) (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {f : ℝ^2 → ℝ} {N : ℝ}, ContDiffOn ℝ k f H̄ →
      (∀ j ≤ k, ∀ y : ℝ^2, 0 ≤ y 1 → ‖iteratedFDerivWithin ℝ j f H̄ y‖ ≤ N) →
      (∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
        ‖iteratedFDerivWithin ℝ k f H̄ y - iteratedFDerivWithin ℝ k f H̄ z‖ ≤
          N * ‖y - z‖ ^ α) →
      ContDiffOn ℝ k (fun y ↦ χ y * weightedVorticity 1 f y) H̄ ∧
      (∀ j ≤ k, ∀ y : ℝ^2, 0 ≤ y 1 →
        ‖iteratedFDerivWithin ℝ j (fun y ↦ χ y * weightedVorticity 1 f y) H̄ y‖ ≤ c * N) ∧
      ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
        ‖iteratedFDerivWithin ℝ k (fun y ↦ χ y * weightedVorticity 1 f y) H̄ y -
          iteratedFDerivWithin ℝ k (fun y ↦ χ y * weightedVorticity 1 f y) H̄ z‖ ≤
            c * N * ‖y - z‖ ^ α := by
  -- The weight `χ r^{3/2}` is smooth with compact support, so its derivatives are bounded.
  have hw := contDiff_wallVorticityWeight hχ
  obtain ⟨Cw, hCw0, hCw⟩ :=
    (hasCompactSupport_wallVorticityWeight hχ).exists_bound_iteratedFDeriv hw (k + 1)
  have hu := uniqueDiffOn_closedUpper
  have hwH : ∀ j ≤ k + 1, ∀ x ∈ H̄,
      ‖iteratedFDerivWithin ℝ j (wallVorticityWeight χ) H̄ x‖ ≤ Cw := fun j hj x hx ↦ by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hu
      (hw.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) hx]
    exact hCw j hj x
  set B := ContinuousLinearMap.mul ℝ ℝ
  have hB : ‖B‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
  have hconv : Convex ℝ H̄ :=
    convex_halfSpace_ge (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).isLinear 0
  have hwc : ContDiffOn ℝ (k + 1) (wallVorticityWeight χ) H̄ :=
    (hw.of_le (by exact_mod_cast le_top)).contDiffOn
  refine ⟨2 ^ k * (6 * Cw), by positivity, fun {f N} hf hfb hfh ↦ ?_⟩
  -- The localized vorticity is the product of the weight and the datum.
  have hfun : (fun y ↦ χ y * weightedVorticity 1 f y) =
      fun y ↦ B (wallVorticityWeight χ y) (f y) := by
    funext y
    rw [cutoffVorticity_eq_mul]
    rfl
  rw [hfun]
  have hN : 0 ≤ N := (norm_nonneg _).trans (hfb 0 (Nat.zero_le _) 0 (by simp))
  have hwk : ContDiffOn ℝ k (wallVorticityWeight χ) H̄ := hwc.of_le le_self_add
  -- Leibniz bounds of the product: the derivatives, then the Hölder bound of the top one.
  refine ⟨hwk.mul hf, fun j hj y hy ↦ ?_, fun y z hy hz ↦ ?_⟩
  · have h := PDE.Analysis.norm_iteratedFDerivWithin_bilinear_le_mul B hu
      (hwc.of_le (by exact_mod_cast (by omega : j ≤ k + 1)))
      (hf.of_le (by exact_mod_cast hj)) (Mw := Cw) (Mf := N)
      (fun i hi x hx ↦ hwH i (by omega) x hx) (fun i hi x hx ↦ hfb i (by omega) x hx) hy
    have h2 : (2 : ℝ) ^ j ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hj
    calc _ ≤ ‖B‖ * (2 ^ j * (Cw * N)) := h
      _ ≤ 1 * (2 ^ k * (Cw * N)) :=
        mul_le_mul hB (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)
          zero_le_one
      _ ≤ 2 ^ k * (6 * Cw) * N := by
        have : 0 ≤ 2 ^ k * (Cw * N) := by positivity
        nlinarith
  · have h := PDE.Analysis.norm_iteratedFDerivWithin_bilinear_sub_le_rpow B hconv hu hwc hf hα
      hα1 (fun i hi x hx ↦ hwH i hi x hx) (fun i hi x hx ↦ hfb i hi x hx)
      (fun x hx y hy ↦ hfh x y hx hy) hy hz
    have ht : 0 ≤ ‖y - z‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
    calc _ ≤ ‖B‖ * (2 ^ k * (6 * (Cw * N))) * ‖y - z‖ ^ α := h
      _ ≤ 1 * (2 ^ k * (6 * (Cw * N))) * ‖y - z‖ ^ α :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (by positivity)) ht
      _ = 2 ^ k * (6 * Cw) * N * ‖y - z‖ ^ α := by ring

/-! ### The commutator potential -/

/-- **Derivatives of the velocity of the commutator potential**: inside the disc of radius
`0 ≤ ρ < a`, the derivatives of orders `j ≤ n` are at most `c B`. Proof: the potential `G[Z]` is
harmonic in the disc of radius `a` and bounded by a multiple of `B` there, so the interior
estimates bound its derivatives of orders up to `n + 1` on the smaller disc. -/
theorem exists_norm_iteratedFDeriv_planarStreamVelocity_le (hχ : IsWallCutoff χ a b) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ < a) (n : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {f φ : ℝ^2 → ℝ} {B : ℝ}, Continuous f →
      (∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ B) → IsRescaledStream 1 f φ →
      ∀ j ≤ n, ∀ x : ℝ^2, ‖x‖ ≤ ρ →
        ‖iteratedFDeriv ℝ j
          (planarStreamVelocity (halfSpaceGreenPotential (wallCommutator χ φ))) x‖ ≤ c * B := by
  have haρ : 0 < a - ρ := by linarith
  -- A radius `r` with `(n + 1) r = (a - ρ)/2`: balls of radius `(j + 1) r` around points of
  -- `B_ρ` stay inside `B_a`, where the commutator vanishes.
  set r := (a - ρ) / (2 * (n + 1)) with hrdef
  have hr : 0 < r := by positivity
  have hr1 : r ≤ 1 := by
    rw [hrdef, div_le_one (by positivity)]
    have := hχ.lt
    have := hχ.lt_one
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  set K := wallSourceConst b + 1 / 4
  have hK : 0 ≤ K := by
    have := wallSourceConst_nonneg b
    positivity
  refine ⟨2 * (2 ^ (n + 1) * K / r ^ (n + 1)), by positivity, ?_⟩
  intro f φ B hf hB hφ j hj x hxρ
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by simp))
  have hball : closedBall x (((j + 1 : ℕ) : ℝ) * r) ⊆ ball 0 a := by
    intro z hz
    rw [mem_closedBall] at hz
    rw [mem_ball_zero_iff]
    have h1 : ((j + 1 : ℕ) : ℝ) * r ≤ (a - ρ) / 2 := by
      have : ((j + 1 : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast (by omega : j + 1 ≤ n + 1)
      calc ((j + 1 : ℕ) : ℝ) * r ≤ (n + 1) * r := mul_le_mul_of_nonneg_right this hr.le
        _ = (a - ρ) / 2 := by rw [hrdef]; field_simp
    have := norm_le_norm_add_norm_sub' z x
    rw [← dist_eq_norm] at this
    linarith
  -- Interior estimate of order `j + 1` for the harmonic potential of the commutator.
  have hZ := norm_iteratedFDeriv_greenPotential_wallCommutator_le hχ hφ hf hB (j + 1) hr hball
  have hG : ContDiffAt ℝ ((j : WithTop ℕ∞) + 1) (halfSpaceGreenPotential (wallCommutator χ φ))
      x :=
    ((contDiffOn_greenPotential_wallCommutator hχ hφ.contDiff).contDiffAt
      (isOpen_ball.mem_nhds (by simpa using hxρ.trans_lt hρ))).of_le
      (by exact_mod_cast le_top)
  -- A derivative of order `j` of the velocity is bounded by one of order `j + 1` of the potential.
  have h := norm_iteratedFDeriv_planarStreamVelocity_le hG
  have hmono : 2 ^ (j + 1) * (K * B) / r ^ (j + 1) ≤ 2 ^ (n + 1) * (K * B) / r ^ (n + 1) :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)) (by positivity)
      (pow_le_pow_of_le_one hr.le hr1 (by omega))
  calc _ ≤ 2 * ‖iteratedFDeriv ℝ (j + 1) (halfSpaceGreenPotential (wallCommutator χ φ)) x‖ := h
    _ ≤ 2 * (2 ^ (n + 1) * (K * B) / r ^ (n + 1)) :=
      mul_le_mul_of_nonneg_left (hZ.trans hmono) (by norm_num)
    _ = 2 * (2 ^ (n + 1) * K / r ^ (n + 1)) * B := by ring

/-! ### The stream and the potential source -/

private theorem norm_streamRotation_opNorm_le : ‖streamRotation‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simpa using norm_streamRotation_le v

/-- **The stream from its velocity**: if `∇^⊥ψ` is `C^m` on `H̄ ∩ B_ρ`, `0 < ρ ≤ 1`, with
derivatives of orders `j ≤ m` at most `M` and `|ψ| ≤ M` there, then `ψ` is `C^{m+1}` there
with derivatives of orders `j ≤ m + 1` at most `M`. Proof: `Dψ` is the rotation of `∇^⊥ψ`, a
linear map of norm at most one. -/
theorem weightedStream_bounds {φ : ℝ^2 → ℝ} (hφ : ContDiff ℝ 2 φ) {m : ℕ} {ρ M : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hP : ContDiffOn ℝ m (planarStreamVelocity (weightedStream 1 φ)) (H̄ ∩ ball 0 ρ))
    (hPb : ∀ j ≤ m, ∀ x ∈ H̄ ∩ ball (0 : ℝ^2) ρ, ‖iteratedFDerivWithin ℝ j
      (planarStreamVelocity (weightedStream 1 φ)) (H̄ ∩ ball 0 ρ) x‖ ≤ M)
    (hψ : ∀ x ∈ H̄ ∩ ball (0 : ℝ^2) ρ, |weightedStream 1 φ x| ≤ M) :
    ContDiffOn ℝ (m + 1) (weightedStream 1 φ) (H̄ ∩ ball 0 ρ) ∧
      ∀ j ≤ m + 1, ∀ x ∈ H̄ ∩ ball (0 : ℝ^2) ρ,
        ‖iteratedFDerivWithin ℝ j (weightedStream 1 φ) (H̄ ∩ ball 0 ρ) x‖ ≤ M := by
  set S := H̄ ∩ ball (0 : ℝ^2) ρ
  set P := planarStreamVelocity (weightedStream 1 φ)
  have hu := uniqueDiffOn_closedUpper_inter_ball hρ0
  have hd : ∀ y ∈ S, DifferentiableAt ℝ (weightedStream 1 φ) y := fun y hy ↦
    (contDiffAt_weightedStream one_pos hφ
      (by have := hy.2; rw [mem_ball_zero_iff] at this; linarith)).differentiableAt
      (by norm_num)
  have hfd : EqOn (fderivWithin ℝ (weightedStream 1 φ) S) (fun y ↦ streamRotation (P y)) S :=
    fun y hy ↦ by rw [(hd y hy).fderivWithin (hu y hy), fderiv_eq_streamRotation]
  refine ⟨(contDiffOn_succ_iff_fderivWithin hu).2 ⟨fun y hy ↦ (hd y hy).differentiableWithinAt,
    fun h ↦ absurd h (by simp), (streamRotation.contDiff.comp_contDiffOn hP).congr hfd⟩, ?_⟩
  intro j hj x hx
  rcases j with _ | i
  · rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs]
    exact hψ x hx
  · rw [← norm_iteratedFDerivWithin_fderivWithin hu hx, iteratedFDerivWithin_congr hfd hx]
    have h := streamRotation.norm_iteratedFDerivWithin_comp_left (hP.contDiffWithinAt hx) hu hx
      (n := i) (by exact_mod_cast (by omega : i ≤ m))
    refine h.trans ?_
    have hM := hPb i (by omega) x hx
    calc ‖streamRotation‖ * ‖iteratedFDerivWithin ℝ i P S x‖ ≤ 1 * M :=
          mul_le_mul norm_streamRotation_opNorm_le hM (norm_nonneg _) zero_le_one
      _ = M := one_mul M

/-- **The potential source**: if `ψ` is `C^{m+1}` on `H̄ ∩ B_ρ` with derivatives of orders
`j ≤ m + 1` at most `M`, and the support of `χ` lies inside the disc of radius `ρ` (`b < ρ`),
then `p` is `C^{m+1}` within the closed upper half-plane with derivatives at most `c M`. Proof:
`p` is a smooth compactly supported weight times `ψ`, so the Leibniz bounds hold inside the disc
of radius `ρ`; outside the disc of radius `b` the potential source vanishes. -/
theorem exists_wallPotential_bounds (hχ : IsWallCutoff χ a b) (m : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {φ : ℝ^2 → ℝ} {ρ M : ℝ}, b < ρ → 0 ≤ M →
      ContDiffOn ℝ (m + 1) (weightedStream 1 φ) (H̄ ∩ ball 0 ρ) →
      (∀ j ≤ m + 1, ∀ x ∈ H̄ ∩ ball (0 : ℝ^2) ρ,
        ‖iteratedFDerivWithin ℝ j (weightedStream 1 φ) (H̄ ∩ ball 0 ρ) x‖ ≤ M) →
      ContDiffOn ℝ (m + 1) (wallPotential χ φ) H̄ ∧
        ∀ j ≤ m + 1, ∀ y : ℝ^2, 0 ≤ y 1 →
          ‖iteratedFDerivWithin ℝ j (wallPotential χ φ) H̄ y‖ ≤ c * M := by
  -- The weight of the potential source is smooth with compact support.
  have hw := contDiff_wallPotentialWeight hχ
  obtain ⟨Cw, hCw0, hCw⟩ :=
    (hasCompactSupport_wallPotentialWeight hχ).exists_bound_iteratedFDeriv hw (m + 1)
  set B := ContinuousLinearMap.mul ℝ ℝ
  have hB : ‖B‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
  refine ⟨2 ^ (m + 1) * Cw, by positivity, fun {φ ρ M} hbρ hM hψ hψb ↦ ?_⟩
  have hρ0 : 0 < ρ := (hχ.pos.trans hχ.lt).trans hbρ
  set S := H̄ ∩ ball (0 : ℝ^2) ρ
  have hu := uniqueDiffOn_closedUpper_inter_ball hρ0
  have hwc : ContDiffOn ℝ (m + 1) (wallPotentialWeight χ) S :=
    (hw.of_le (by exact_mod_cast le_top)).contDiffOn
  have hwS : ∀ j ≤ m + 1, ∀ x ∈ S,
      ‖iteratedFDerivWithin ℝ j (wallPotentialWeight χ) S x‖ ≤ Cw := fun j hj x hx ↦ by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hu
      (hw.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) hx]
    exact hCw j hj x
  -- `p` is the product of the weight and the weighted stream: Leibniz bounds on `H̄ ∩ B_ρ`.
  have hfun : wallPotential χ φ = fun y ↦ B (wallPotentialWeight χ y) (weightedStream 1 φ y) := by
    funext y
    rw [wallPotential_eq_mul]
    rfl
  have hpS : ContDiffOn ℝ (m + 1) (wallPotential χ φ) S := by
    rw [hfun]
    exact hwc.mul hψ
  have hbS : ∀ j ≤ m + 1, ∀ x ∈ S,
      ‖iteratedFDerivWithin ℝ j (wallPotential χ φ) S x‖ ≤ 2 ^ (m + 1) * Cw * M := by
    intro j hj x hx
    rw [hfun]
    have h := PDE.Analysis.norm_iteratedFDerivWithin_bilinear_le_mul B hu
      (hwc.of_le (by exact_mod_cast hj)) (hψ.of_le (by exact_mod_cast hj)) (Mw := Cw) (Mf := M)
      (fun i hi x hx ↦ hwS i (by omega) x hx) (fun i hi x hx ↦ hψb i (by omega) x hx) hx
    have h2 : (2 : ℝ) ^ j ≤ 2 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) hj
    calc _ ≤ ‖B‖ * (2 ^ j * (Cw * M)) := h
      _ ≤ 1 * (2 ^ (m + 1) * (Cw * M)) :=
        mul_le_mul hB (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)
          zero_le_one
      _ = 2 ^ (m + 1) * Cw * M := by ring
  -- Outside the disc of radius `b` the potential source vanishes; the two regions cover `H̄`.
  have hout : ∀ y : ℝ^2, b < ‖y‖ → wallPotential χ φ =ᶠ[𝓝 y] fun _ ↦ 0 := fun y hy ↦ by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
    exact wallPotential_eq_zero hχ φ hz.le
  refine ⟨contDiffOn_of_locally_contDiffOn fun y hy ↦ ?_, fun j hj y hy ↦ ?_⟩
  · by_cases hyρ : ‖y‖ < ρ
    · exact ⟨ball 0 ρ, isOpen_ball, by simpa using hyρ, hpS⟩
    · refine ⟨{z | b < ‖z‖}, isOpen_lt continuous_const continuous_norm,
        show b < ‖y‖ by linarith [not_lt.mp hyρ], ?_⟩
      exact contDiffOn_const.congr fun z hz ↦ wallPotential_eq_zero hχ φ hz.2.le
  · by_cases hyρ : ‖y‖ < ρ
    · have hyb : y ∈ ball (0 : ℝ^2) ρ := by simpa using hyρ
      rw [← iteratedFDerivWithin_inter_open (s := H̄) isOpen_ball hyb]
      exact hbS j hj y ⟨hy, hyb⟩
    · have hz := hout y (by linarith [not_lt.mp hyρ])
      rw [(hz.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq hz.self_of_nhds j,
        iteratedFDerivWithin_fun_zero]
      simp only [Pi.zero_apply, norm_zero]
      positivity

end Euler.BoundaryBlowup
