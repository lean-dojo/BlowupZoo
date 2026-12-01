/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.FiniteRank.NearField
import BoussinesqBlowup.Boundary.Analysis.InitialData
import PDE.FDeriv.Reflection.Coordinate
import PDE.FDeriv.Calculus
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates
import PDE.Fluid.Incompressible.HalfPlane.VelocityBoundary

/-!
# The class of `W₁`: the bound `|W₁(t, x)| ≤ C min(x₁ |x|², 1)`

## Motivation

How small is the energy component `W₁(t)` of the split near the origin and near the vertical
axis, with a constant that does not depend on the time? This module proves the bound
`|W₁(t, x)| ≤ C min(x₁ |x|², 1)` of Part I, Lemma 4.7 on the quadrant, uniformly on `[0, t₀]`,
from the vanishing of the jets of `W₁` at the origin (step 2 of the outline, the finite-rank
split; the bound is used in step 3, where it makes the strain pairings of `W₁` converge; question
`bb-steps`).

## The idea

Part I, Lemma 4.7 places `W₁(t)` in the class of functions bounded by `C min(x₁ |x|², 1)` on the
quadrant. This module derives the bound for `W₁` itself from the regularity of the solution, a
separated representation of the modes with `C³` spatial states, the symmetry and the supports,
and the vanishing of the jets `∇ʲ W₁(t, 0)`, `j ≤ 2`, as limits from the open upper half-plane.
Unlike in the time differences of `W₁` (`FiniteRank/NearField.lean`), the profile does not cancel
here, so its regularity and its decay enter.

Near the origin `W₁(t) = A(t) - W̄ - Ŵ₂(t)`, where `A(t) = (ω_tot, ∂ₓθ_tot, ∂_yθ_tot)(t)` is the
state of the total solution. It is `C³` on the open upper half-plane with third derivatives
bounded on bounded sets uniformly in `t ∈ [0, t₀]`: the profile is `C⁴` up to the boundary, the
spatial derivatives of the solution are continuous in `(x, t)`, and the coefficients of `Ŵ₂(t)`
are continuous. Two mean value steps on the convex set `{x₁ ≥ 0, x₂ > 0, |x| ≤ r}`, starting from
the vanishing jets at the origin, give `|∇² W₁| ≤ B |x|` and `|∇ W₁| ≤ B |x|²`, and a horizontal
mean value step from the vertical axis, where `W₁` vanishes, gives `|W₁(x)| ≤ B x₁ |x|²`. Far
from the origin `W₁(t) = -W̄`, and the profile vanishes on the axis with bounded value and
gradient, so `|W₁(x)| ≤ K min(x₁, 1)`; there `|x| ≥ 1`, so `x₁ ≤ x₁ |x|²`.

## Main results

* `exists_abs_finiteRankRemainder_le`: `|W₁(t, x)| ≤ C min(x₁ |x|², 1)` on the quadrant,
  uniformly in `t ∈ [0, t₀]` (all profiles with `P.Spec`, and all solutions, separated
  representations and splits on `[0, t₀]` with the hypotheses of the statement, among them the
  vanishing jets of `W₁`).

## Relations

The far field `W₁ = -W̄` is `finiteRankRemainder_eq_neg` (`FiniteRank/Regularity.lean`). The
representation `W₁(t) = A(t) - W̄ - Ŵ₂(t)` and its regularity are
`finiteRankRemainder_component_eq` and `contDiffAt_finiteRankRemainder`, and the finite
combination of the spatial states is `FiniteRankData.SeparatedSolution.remainderField`, all of
`FiniteRank/NearField.lean`. The separated representation is `FiniteRankData.SeparatedSolution`
(`Interfaces/SeparatedModes.lean`) and the continuity in time of the spatial derivatives is
`HasContinuousSpatialJetsOn` (`Interfaces/WellPosedness.lean`). The decay and the regularity of
the profile are fields of `FrozenProfile.Spec` (`Interfaces/ProfileSpec.lean`).

One module uses the result: `FiniteRank/JetEvolution.lean` proves the vanishing of the jets for
normalized solutions and deduces `exists_abs_finiteRankRemainder_le_of_normalizedSolution`, the
same bound without the hypothesis on the jets. Along a split that is
`SplitHistory.IsSplit.exists_abs_remainder_le` (`Stability/StrainComponents.lean`), which gives
the convergence of the strain pairings.

## What stays open

The vanishing of the jets of `W₁` at the origin is a hypothesis of this module. So are the
regularity, the symmetry and the common support radius of the solution, the separated
representation with `C³` spatial states, the vanishing of the modes on the axis and outside a
box, and the split with continuous coefficients. The users take them from the solution of local
well-posedness (`WellPosedness`), from `FiniteRankData.Spec.separated` and from the space-time
certificates. The constant `C` exists; it is not computed and it depends on `t₀`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, Lemma 4.7.
-/

@[expose] public section

noncomputable section

open Set Filter PDE.Common IncompressibleFlow
open scoped Topology

open EuclideanSpace (abs_apply_le_norm)
open IncompressibleFlow (uniqueDiffOn_closedUpper)
namespace Boussinesq.BoundaryBlowup

open FrozenProfile (closedUpperHalfPlane_mem_nhds_of_mem)

/-- **A mean value bound from a vanishing limit.** On a convex set `s` accumulating at the
origin, if `g → 0` at the origin within `s` and `‖Dg(y)‖ ≤ C |y|^k` on `s`, then
`‖g(z)‖ ≤ C |z|^(k + 1)` on `s`. -/
private theorem norm_le_of_norm_fderiv_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set (ℝ^2)} (hs : Convex ℝ s) (h0 : (𝓝[s] (0 : ℝ^2)).NeBot) {g : ℝ^2 → F}
    (hd : ∀ y ∈ s, DifferentiableAt ℝ g y) {C : ℝ} (hC : 0 ≤ C) {k : ℕ}
    (hb : ∀ y ∈ s, ‖fderiv ℝ g y‖ ≤ C * ‖y‖ ^ k) (hlim : Tendsto g (𝓝[s] 0) (𝓝 0))
    {z : ℝ^2} (hz : z ∈ s) : ‖g z‖ ≤ C * ‖z‖ ^ (k + 1) := by
  have key : ∀ w ∈ s, ‖g z - g w‖ ≤ C * max ‖z‖ ‖w‖ ^ k * ‖z - w‖ := by
    intro w hw
    have ht : Convex ℝ (s ∩ Metric.closedBall 0 (max ‖z‖ ‖w‖)) :=
      hs.inter (convex_closedBall 0 _)
    refine ht.norm_image_sub_le_of_norm_fderiv_le (fun y hy ↦ hd y (And.left hy)) (fun y hy ↦ ?_)
      ⟨hw, mem_closedBall_zero_iff.2 (le_max_right _ _)⟩
      ⟨hz, mem_closedBall_zero_iff.2 (le_max_left _ _)⟩
    exact (hb y hy.1).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg y) (mem_closedBall_zero_iff.1 hy.2) k) hC)
  have h1 : Tendsto (fun w ↦ ‖g z - g w‖) (𝓝[s] 0) (𝓝 ‖g z - 0‖) :=
    (tendsto_const_nhds.sub hlim).norm
  have h2 : Tendsto (fun w : ℝ^2 ↦ C * max ‖z‖ ‖w‖ ^ k * ‖z - w‖) (𝓝[s] 0)
      (𝓝 (C * max ‖z‖ ‖(0 : ℝ^2)‖ ^ k * ‖z - 0‖)) := by
    refine (Continuous.tendsto ?_ 0).mono_left nhdsWithin_le_nhds
    exact (continuous_const.mul ((continuous_const.max continuous_norm).pow k)).mul
      (continuous_const.sub continuous_id).norm
  have h := le_of_tendsto_of_tendsto h1 h2 (eventually_nhdsWithin_of_forall key)
  rw [sub_zero, sub_zero, norm_zero, max_eq_left (norm_nonneg z)] at h
  calc ‖g z‖ ≤ C * ‖z‖ ^ k * ‖z‖ := h
    _ = C * ‖z‖ ^ (k + 1) := by ring

/-- The first coordinate is at most the norm. -/
private theorem apply_zero_le_norm (x : ℝ^2) : x 0 ≤ ‖x‖ :=
  (le_abs_self _).trans (abs_apply_le_norm x 0)

/-- The foot `(0, x₂)` of `x` on the vertical axis. -/
private def foot (x : ℝ^2) : ℝ^2 :=
  x - EuclideanSpace.single 0 (x 0)

private theorem foot_spec (x : ℝ^2) :
    foot x 0 = 0 ∧ foot x 1 = x 1 ∧ ‖x - foot x‖ = |x 0| ∧ ‖foot x‖ ≤ ‖x‖ := by
  have h0 : foot x 0 = 0 := by simp [foot]
  have h1 : foot x 1 = x 1 := by simp [foot]
  refine ⟨h0, h1, ?_, ?_⟩
  · rw [foot, sub_sub_cancel, PiLp.norm_single, Real.norm_eq_abs]
  · rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, h0, h1]
    nlinarith [sq_nonneg (x 0)]

/-- The open upper half-plane is convex. -/
theorem convex_upperHalfPlane : Convex ℝ upperHalfPlane := by
  have h := convex_halfSpace_gt (EuclideanSpace.proj (1 : Fin 2)).toLinearMap.isLinear (0 : ℝ)
  convert h using 1
  ext w
  simp [upperHalfPlane, coordinateUpperHalfSpace]

/-- **Near-field bound from vanishing jets.** If `f` is `C³` on the open upper half-plane with
`‖D³f‖ ≤ B` on its part inside the ball of radius `r`, the jets `Df`, `D²f` tend to zero at the
origin from the half-plane, and `f` vanishes on the vertical axis, then
`|f(x)| ≤ B x₁ |x|²` on the quadrant inside that ball. -/
private theorem abs_le_of_jets {f : ℝ^2 → ℝ} {r B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ y ∈ upperHalfPlane, ContDiffAt ℝ 3 f y)
    (h3 : ∀ y ∈ upperHalfPlane, ‖y‖ ≤ r → ‖iteratedFDeriv ℝ 3 f y‖ ≤ B)
    (hjet1 : Tendsto (iteratedFDeriv ℝ 1 f) (𝓝[upperHalfPlane] 0) (𝓝 0))
    (hjet2 : Tendsto (iteratedFDeriv ℝ 2 f) (𝓝[upperHalfPlane] 0) (𝓝 0))
    (haxis : ∀ y ∈ upperHalfPlane, y 0 = 0 → f y = 0) {x : ℝ^2} (hx : x ∈ quadrant)
    (hxr : ‖x‖ ≤ r) : |f x| ≤ B * (x 0 * ‖x‖ ^ 2) := by
  -- the set `U = {z₁ ≥ 0, z₂ > 0, |z| ≤ r}` is convex and accumulates at the origin
  set U : Set (ℝ^2) := {z | 0 ≤ z 0 ∧ 0 < z 1 ∧ ‖z‖ ≤ r} with hU
  have hUH : ∀ z ∈ U, z ∈ upperHalfPlane := fun z hz ↦ hz.2.1
  have hUc : Convex ℝ U := by
    have h₀ := convex_halfSpace_ge (EuclideanSpace.proj (0 : Fin 2)).toLinearMap.isLinear (0 : ℝ)
    have h₁ := convex_halfSpace_gt (EuclideanSpace.proj (1 : Fin 2)).toLinearMap.isLinear (0 : ℝ)
    have h₂ := convex_closedBall (0 : ℝ^2) r
    convert h₀.inter (h₁.inter h₂) using 1
    ext z
    simp [hU]
  have hr : 0 < r := (norm_pos_iff.2 (ne_zero_of_mem_quadrant hx)).trans_le hxr
  have hU0 : (𝓝[U] (0 : ℝ^2)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
    intro ε hε
    set a := min (ε / 2) r
    have ha : 0 < a := lt_min (half_pos hε) hr
    refine ⟨EuclideanSpace.single 1 a, ⟨by simp, by simpa using ha, ?_⟩, ?_⟩
    · rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos ha]
      exact min_le_right _ _
    · rw [dist_zero_left, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos ha]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have hmono : 𝓝[U] (0 : ℝ^2) ≤ 𝓝[upperHalfPlane] 0 := nhdsWithin_mono _ hUH
  -- the second derivative is `O(|z|)`
  have h2 : ∀ z ∈ U, ‖iteratedFDeriv ℝ 2 f z‖ ≤ B * ‖z‖ ^ (0 + 1) := fun z hz ↦
    norm_le_of_norm_fderiv_le hUc hU0 (g := iteratedFDeriv ℝ 2 f)
      (fun y hy ↦ (hf y (hUH y hy)).differentiableAt_iteratedFDeriv (by norm_num)) hB
      (fun y hy ↦ by
        rw [norm_fderiv_iteratedFDeriv, pow_zero, mul_one]
        exact h3 y (hUH y hy) hy.2.2) (hjet2.mono_left hmono) hz
  -- the first derivative is `O(|z|²)`
  have hlim1 : Tendsto (fderiv ℝ f) (𝓝[U] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero] at hjet1 ⊢
    simpa only [norm_iteratedFDeriv_one] using hjet1.mono_left hmono
  have h1 : ∀ z ∈ U, ‖fderiv ℝ f z‖ ≤ B * ‖z‖ ^ (1 + 1) := fun z hz ↦
    norm_le_of_norm_fderiv_le hUc hU0 (g := fderiv ℝ f)
      (fun y hy ↦ ((hf y (hUH y hy)).fderiv_right (m := 2) (by norm_num)).differentiableAt
        (by norm_num)) hB
      (fun y hy ↦ by
        have := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := f) (x := y) (n := 1)
        rw [norm_iteratedFDeriv_one] at this
        rw [this]
        exact h2 y hy) hlim1 hz
  -- the horizontal mean value step from the axis
  obtain ⟨hp0, hp1, hpx, hpn⟩ := foot_spec x
  set p := foot x
  have hx0 : 0 < x 0 := hx.1
  have hx1 : 0 < x 1 := hx.2
  have hpU : p ∈ U := ⟨by rw [hp0], by rw [hp1]; exact hx1, hpn.trans hxr⟩
  have hxU : x ∈ U := ⟨hx0.le, hx1, hxr⟩
  have hmvt := (hUc.inter (convex_closedBall (0 : ℝ^2) ‖x‖)).norm_image_sub_le_of_norm_fderiv_le
    (f := f) (C := B * ‖x‖ ^ 2)
    (fun y hy ↦ (hf y (hUH y (And.left hy))).differentiableAt (by norm_num))
    (fun y hy ↦ (h1 y (And.left hy)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 (And.right hy)) 2) hB))
    ⟨hpU, mem_closedBall_zero_iff.2 hpn⟩ ⟨hxU, mem_closedBall_zero_iff.2 le_rfl⟩
  have hfp : f p = 0 := haxis p (show (0 : ℝ) < p 1 by rw [hp1]; exact hx1) hp0
  rw [hfp, sub_zero, hpx, abs_of_pos hx0, Real.norm_eq_abs] at hmvt
  calc |f x| ≤ B * ‖x‖ ^ 2 * x 0 := hmvt
    _ = B * (x 0 * ‖x‖ ^ 2) := by ring

/-- The derivatives of order `n` of a function `Cⁿ` on the closed upper half-plane are bounded on
the open upper half-plane inside every ball. -/
private theorem exists_norm_iteratedFDeriv_le_of_contDiffOn {g : ℝ^2 → ℝ} {n : ℕ}
    (hg : ContDiffOn ℝ n g {x | 0 ≤ x 1}) (r : ℝ) :
    ∃ B, ∀ y ∈ upperHalfPlane, ‖y‖ ≤ r → ‖iteratedFDeriv ℝ n g y‖ ≤ B := by
  have hK : IsCompact (Metric.closedBall (0 : ℝ^2) r ∩ {x | 0 ≤ x 1}) :=
    (isCompact_closedBall 0 r).inter_right
      (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    ((hg.continuousOn_iteratedFDerivWithin le_rfl uniqueDiffOn_closedUpper).mono
      inter_subset_right)
  refine ⟨B, fun y hy hyr ↦ ?_⟩
  have hyS : y ∈ {x : ℝ^2 | 0 ≤ x 1} := le_of_lt (show (0 : ℝ) < y 1 from hy)
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv uniqueDiffOn_closedUpper
    (hg.contDiffAt (closedUpperHalfPlane_mem_nhds_of_mem hy)) hyS]
  exact hB y ⟨mem_closedBall_zero_iff.2 hyr, hyS⟩

/-- The third derivatives of the profile state are bounded on the open upper half-plane inside
every ball. -/
private theorem exists_norm_iteratedFDeriv_three_state_le {P : FrozenProfile} (hP : P.Spec)
    (r : ℝ) : ∃ B, ∀ j : Fin 3, ∀ y ∈ upperHalfPlane, ‖y‖ ≤ r →
      ‖iteratedFDeriv ℝ 3 (P.state.component j) y‖ ≤ B := by
  obtain ⟨Bω, hBω⟩ := exists_norm_iteratedFDeriv_le_of_contDiffOn (n := 3)
    (hP.vorticity_regular.contDiffOn.of_le (by norm_num)) r
  obtain ⟨Bθ, hBθ⟩ := exists_norm_iteratedFDeriv_le_of_contDiffOn (n := 4)
    hP.temperature_regular.contDiffOn r
  refine ⟨max Bω Bθ, fun j y hy hyr ↦ ?_⟩
  have hθ : ContDiffAt ℝ (3 + 1) P.temperature y :=
    (hP.temperature_regular.contDiffOn.contDiffAt (closedUpperHalfPlane_mem_nhds_of_mem hy)).of_le
      (by norm_num)
  have key : ∀ k : Fin 2, ∀ j : Fin 3,
      EqOn (P.state.component j) (∂[k] P.temperature) upperHalfPlane →
      ‖iteratedFDeriv ℝ 3 (P.state.component j) y‖ ≤ max Bω Bθ := fun k j hj ↦ by
    rw [((Filter.eventuallyEq_of_mem (isOpen_upperHalfPlane.mem_nhds hy) hj).iteratedFDeriv
      ℝ 3).eq_of_nhds]
    exact (norm_iteratedFDeriv_partialDeriv_le_of_contDiffAt hθ k).trans
      ((hBθ y hy hyr).trans (le_max_right _ _))
  fin_cases j
  · exact (hBω y hy hyr).trans (le_max_left _ _)
  · exact key 0 1 P.state_eta_eqOn
  · exact key 1 2 P.state_xi_eqOn

/-- The profile state is bounded on the open upper half-plane, with bounded gradient. -/
private theorem exists_state_le {P : FrozenProfile} (hP : P.Spec) :
    ∃ K, 0 ≤ K ∧ ∀ j : Fin 3, ∀ x ∈ upperHalfPlane,
      |P.state.component j x| ≤ K ∧ ‖fderiv ℝ (P.state.component j) x‖ ≤ K := by
  obtain ⟨Cω, hCω⟩ := hP.vorticity_decay
  obtain ⟨Cθ, hCθ⟩ := hP.temperature_decay
  have hα := hP.farFieldExponent_mem
  -- a decay bound `C (1 + |x|)^e` with `e ≤ 0` is at most `|C|`
  have hle : ∀ (C e : ℝ) (x : ℝ^2), e ≤ 0 → C * (1 + ‖x‖) ^ e ≤ |C| := fun C e x he ↦ by
    have h1 : (1 + ‖x‖) ^ e ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) he
    have h0 : 0 ≤ (1 + ‖x‖) ^ e := Real.rpow_nonneg (by linarith [norm_nonneg x]) e
    calc C * (1 + ‖x‖) ^ e ≤ |C| * (1 + ‖x‖) ^ e :=
          mul_le_mul_of_nonneg_right (le_abs_self C) h0
      _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg C)
      _ = |C| := mul_one _
  set K := |Cω| + |Cθ|
  -- the derivatives of order `i ≤ 1` of the three components are at most `K`: for `ω̄` by its
  -- decay, for `θ̄_x` and `θ̄_y` by the decay of `θ̄` at order `i + 1`
  have gen : ∀ j : Fin 3, ∀ x ∈ upperHalfPlane, ∀ i ≤ 1,
      ‖iteratedFDeriv ℝ i (P.state.component j) x‖ ≤ K := by
    intro j x hx i hi
    have key : ∀ k : Fin 2, ∀ j : Fin 3,
        EqOn (P.state.component j) (∂[k] P.temperature) upperHalfPlane →
        ‖iteratedFDeriv ℝ i (P.state.component j) x‖ ≤ K := fun k j hj ↦ by
      have hθ : ContDiffAt ℝ (i + 1) P.temperature x :=
        (hP.temperature_regular.contDiffOn.contDiffAt
          (closedUpperHalfPlane_mem_nhds_of_mem hx)).of_le
          (by exact_mod_cast (by omega : i + 1 ≤ 4))
      rw [((Filter.eventuallyEq_of_mem (isOpen_upperHalfPlane.mem_nhds hx) hj).iteratedFDeriv
        ℝ i).eq_of_nhds]
      refine (norm_iteratedFDeriv_partialDeriv_le_of_contDiffAt hθ k).trans
        ((hCθ (i + 1) (by omega) x hx).trans ((hle _ _ x ?_).trans
          (le_add_of_nonneg_left (abs_nonneg _))))
      have hi' : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      push_cast
      linarith [hα.2]
    fin_cases j
    · refine (hCω i (by omega) x hx).trans ((hle _ _ x ?_).trans
        (le_add_of_nonneg_right (abs_nonneg _)))
      have hi' : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith [hα.2]
    · exact key 0 1 P.state_eta_eqOn
    · exact key 1 2 P.state_xi_eqOn
  -- order zero is the value and order one the gradient
  refine ⟨K, by positivity, fun j x hx ↦ ⟨?_, ?_⟩⟩
  · have := gen j x hx 0 (by norm_num)
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  · have := gen j x hx 1 le_rfl
    rwa [norm_iteratedFDeriv_one] at this

/-- The profile state vanishes on the vertical axis of the open upper half-plane. -/
private theorem state_component_eq_zero_of_axis {P : FrozenProfile} (hP : P.Spec) (j : Fin 3)
    {q : ℝ^2} (hq : q ∈ upperHalfPlane) (hq0 : q 0 = 0) : P.state.component j q = 0 := by
  have hq1 : (0 : ℝ) < q 1 := hq
  have hθd : DifferentiableAt ℝ P.temperature q :=
    (hP.temperature_regular.contDiffOn.contDiffAt (closedUpperHalfPlane_mem_nhds_of_mem hq))
      |>.differentiableAt (by norm_num)
  -- the even derivative
  have h₀ : (∂[(0 : Fin 2)] P.temperature) q = 0 := by
    have hfix : coordinateReflection (0 : Fin 2) q = q :=
      (coordinateReflection_eq_self_iff 0 q).2 hq0
    have hev : (fun y ↦ P.temperature (coordinateReflection (0 : Fin 2) y)) =ᶠ[𝓝 q]
        P.temperature := by
      filter_upwards [isOpen_upperHalfPlane.mem_nhds hq] with y hy
      exact hP.symmetric.temperature_even y (le_of_lt hy)
    have hchain := partialDeriv_comp_coordinateReflection_same (0 : Fin 2) P.temperature q
      (by rw [hfix]; exact hθd)
    rw [(Filter.EventuallyEq.partialDeriv hev 0).eq_of_nhds, hfix] at hchain
    linarith
  -- the tangential derivative
  have h₁ : (∂[(1 : Fin 2)] P.temperature) q = 0 := by
    set e : ℝ^2 := EuclideanSpace.single 1 1
    have hline : HasDerivAt (fun s : ℝ ↦ q + s • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add q
    have hθd' : DifferentiableAt ℝ P.temperature (q + (0 : ℝ) • e) := by
      rw [zero_smul, add_zero]; exact hθd
    have hd : HasDerivAt (fun s : ℝ ↦ P.temperature (q + s • e))
        ((∂[(1 : Fin 2)] P.temperature) q) 0 := by
      have := hθd'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
      rw [zero_smul, add_zero] at this
      exact this
    have hzero : (fun s : ℝ ↦ P.temperature (q + s • e)) =ᶠ[𝓝 0] fun _ ↦ 0 := by
      filter_upwards [Ioi_mem_nhds (show -q 1 < (0 : ℝ) by linarith)] with s hs
      refine hP.symmetric.temperature_axis _ (by simp [e, hq0]) ?_
      simp only [mem_Ioi] at hs
      simp [e]; linarith
    exact hd.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero)
  fin_cases j
  · exact hP.symmetric.vorticity_odd.apply_eq_zero hq0 hq1.le
  · exact (P.state_eta_eqOn hq).trans h₀
  · exact (P.state_xi_eqOn hq).trans h₁

/-- If `|w| ≤ C₁ a` and `|w| ≤ C₂` with `a ≥ 0`, then `|w| ≤ C min(a, 1)` for `C ≥ C₁, C₂`. -/
private theorem abs_le_mul_min {w a C₁ C₂ C : ℝ} (ha : 0 ≤ a) (h₁ : |w| ≤ C₁ * a)
    (h₂ : |w| ≤ C₂) (hC₁ : C₁ ≤ C) (hC₂ : C₂ ≤ C) : |w| ≤ C * min a 1 := by
  rcases le_total a 1 with h | h
  · rw [min_eq_left h]
    exact h₁.trans (mul_le_mul_of_nonneg_right hC₁ ha)
  · rw [min_eq_right h, mul_one]
    exact h₂.trans hC₂

/-- The third derivatives of the total state are bounded on a ball uniformly on `[0, t₀]` when
the spatial derivatives are continuous in `(x, t)`. -/
private theorem exists_norm_iteratedFDeriv_three_totalState_le {sol : VorticityStreamFields}
    {t₀ : ℝ} (hθ : ∀ t ∈ Icc 0 t₀, ContDiff ℝ 4 fun y ↦ sol.temperature y t)
    (hjets : HasContinuousSpatialJetsOn sol (Icc 0 t₀)) (r : ℝ) :
    ∃ B, ∀ t ∈ Icc 0 t₀, ∀ i, ∀ y : ℝ^2, ‖y‖ ≤ r →
      ‖iteratedFDeriv ℝ 3 ((totalState sol t).component i) y‖ ≤ B := by
  have hK : IsCompact (Metric.closedBall (0 : ℝ^2) r ×ˢ Icc 0 t₀) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  have hsub : Metric.closedBall (0 : ℝ^2) r ×ˢ Icc 0 t₀ ⊆ univ ×ˢ Icc 0 t₀ :=
    prod_mono (subset_univ _) subset_rfl
  obtain ⟨Bω, hBω⟩ := hK.exists_bound_of_continuousOn ((hjets.vorticity 3 le_rfl).mono hsub)
  obtain ⟨Bθ, hBθ⟩ := hK.exists_bound_of_continuousOn
    ((hjets.temperature 4 le_rfl).mono hsub)
  refine ⟨max Bω Bθ, fun t ht i y hy ↦ ?_⟩
  have hp : ((y, t) : ℝ^2 × ℝ) ∈ Metric.closedBall (0 : ℝ^2) r ×ˢ Icc 0 t₀ :=
    ⟨mem_closedBall_zero_iff.2 hy, ht⟩
  have hω3 := hBω (y, t) hp
  have hθ4 := hBθ (y, t) hp
  have hθy : ContDiffAt ℝ (3 + 1 : ℕ) (fun y ↦ sol.temperature y t) y :=
    ((hθ t ht).contDiffAt).of_le (by norm_num)
  fin_cases i
  · exact hω3.trans (le_max_left _ _)
  · exact (norm_iteratedFDeriv_partialDeriv_le_of_contDiffAt hθy 0).trans
      (hθ4.trans (le_max_right _ _))
  · exact (norm_iteratedFDeriv_partialDeriv_le_of_contDiffAt hθy 1).trans
      (hθ4.trans (le_max_right _ _))

/-- The third derivatives of the Duhamel sum are bounded on a ball uniformly on `[0, t₀]`. -/
private theorem exists_norm_iteratedFDeriv_three_remainderField_le {D : FiniteRankData}
    (R : D.SeparatedSolution) (hfield : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    {a : D.Mode → ℝ → ℝ} {t₀ : ℝ} (ha : ∀ m, ContinuousOn (a m) (Icc 0 t₀)) (r : ℝ) :
    ∃ B, ∀ t ∈ Icc 0 t₀, ∀ i, ∀ y : ℝ^2, ‖y‖ ≤ r →
      ‖iteratedFDeriv ℝ 3 (R.remainderField a t i) y‖ ≤ B := by
  choose M hM using fun m k ↦
    isCompact_Icc.exists_bound_of_continuousOn (R.continuousOn_remainderCoeff ha m k)
  choose N hN using fun m k (i : Fin 3) ↦
    (isCompact_closedBall (0 : ℝ^2) r).exists_bound_of_continuousOn
      (((hfield m k i).continuous_iteratedFDeriv le_rfl).continuousOn)
  refine ⟨∑ i : Fin 3, ∑ m, ∑ k, |M m k| * |N m k i|, fun t ht i y hy ↦ ?_⟩
  have hyB : y ∈ Metric.closedBall (0 : ℝ^2) r := mem_closedBall_zero_iff.2 hy
  rw [R.iteratedFDeriv_remainderField hfield _ t i le_rfl y]
  calc ‖∑ m, ∑ k, R.remainderCoeff a m k t • iteratedFDeriv ℝ 3 ((R.field m k).component i) y‖
      ≤ ∑ m, ∑ k, |M m k| * |N m k i| := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
        rw [norm_smul, Real.norm_eq_abs]
        have h1 := hM m k t ht
        rw [Real.norm_eq_abs] at h1
        exact mul_le_mul (h1.trans (le_abs_self _)) ((hN m k i y hyB).trans (le_abs_self _))
          (norm_nonneg _) (abs_nonneg _)
    _ ≤ ∑ i' : Fin 3, ∑ m, ∑ k, |M m k| * |N m k i'| :=
        Finset.single_le_sum (f := fun i' ↦ ∑ m, ∑ k, |M m k| * |N m k i'|)
          (fun i' _ ↦ by positivity) (Finset.mem_univ i)

/-- **The class of `W₁`** (Part I, Lemma 4.7): for a solution with `C³` vorticity and `C⁴`
temperature slices whose spatial derivatives are continuous in `(x, t)`, the symmetry and a
common support radius on `[0, t₀]`; modes with a separated representation by `C³` spatial
states, vanishing on the axis and outside the box `[-L, L] × [0, L]`; the split `W₁ = W - Ŵ₂`
with continuous coefficients on `[0, t₀]`; and the vanishing jets `∇ʲ W₁(t, 0) = 0`, `j ≤ 2`, as
limits from the open upper half-plane: `|W₁(t, x)| ≤ C min(x₁ |x|², 1)` on the quadrant with one
constant `C` for all `t ∈ [0, t₀]`. This bound makes the strain pairings of `W₁` converge;
`FiniteRank/JetEvolution.lean` removes the hypothesis on the jets for normalized solutions.
Proof: inside a ball, `W₁(t) = A(t) - W̄ - Ŵ₂(t)` has third derivatives bounded uniformly in
time, and three mean value steps from the vanishing jets and from the axis give
`|W₁| ≤ B x₁ |x|²`; outside it `W₁ = -W̄`, and the profile is bounded with a bounded gradient and
vanishes on the axis. -/
theorem exists_abs_finiteRankRemainder_le {P : FrozenProfile} (hP : P.Spec)
    {D : FiniteRankData} (R : D.SeparatedSolution)
    (hfield : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    {sol : VorticityStreamFields} {W₁ : ℝ → PerturbationState} {t₀ ρ L : ℝ}
    (hω : ∀ t ∈ Icc 0 t₀, ContDiff ℝ 3 fun y ↦ sol.vorticity y t)
    (hθ : ∀ t ∈ Icc 0 t₀, ContDiff ℝ 4 fun y ↦ sol.temperature y t)
    (hjets : HasContinuousSpatialJetsOn sol (Icc 0 t₀))
    (hsym : ∀ t ∈ Icc 0 t₀,
      IsSymmetricData (fun y ↦ sol.vorticity y t) (fun y ↦ sol.temperature y t))
    (hsupp : ∀ t ∈ Icc 0 t₀, ∀ x : ℝ^2, 0 ≤ x 1 → ρ < ‖x‖ →
      sol.vorticity x t = 0 ∧ sol.temperature x t = 0)
    (hmode : ∀ m τ j (x : ℝ^2), 0 ≤ τ → 0 ≤ x 1 → (L < |x 0| ∨ L < x 1) →
      (D.solution m τ).component j x = 0)
    (haxis : ∀ m τ j (x : ℝ^2), 0 ≤ τ → x 0 = 0 → 0 ≤ x 1 → (D.solution m τ).component j x = 0)
    (hsplit : ∀ t ∈ Icc 0 t₀,
      W₁ t = perturbation P sol t - finiteRankPart P D W₁ (perturbation P sol) t)
    (hc : ∀ m, ContinuousOn (fun s ↦ D.coefficient P (W₁ s) (perturbation P sol s) m)
      (Icc 0 t₀))
    (hjet : ∀ t ∈ Icc 0 t₀, ∀ i, ∀ j < 3,
      Tendsto (iteratedFDeriv ℝ j ((W₁ t).component i)) (𝓝[upperHalfPlane] 0) (𝓝 0))
    :
    ∃ C, ∀ t ∈ Icc 0 t₀, ∀ i, ∀ x ∈ quadrant,
      |(W₁ t).component i x| ≤ C * min (x 0 * ‖x‖ ^ 2) 1 := by
  set W := perturbation P sol
  set a : D.Mode → ℝ → ℝ := fun m s ↦ D.coefficient P (W₁ s) (W s) m
  set r := max (max ρ (2 * L)) 1
  have hr1 : 1 ≤ r := le_max_right _ _
  have hθd : ∀ τ ∈ Icc 0 t₀, Differentiable ℝ fun y ↦ sol.temperature y τ :=
    fun τ hτ ↦ (hθ τ hτ).differentiable (by norm_num)
  -- the bounds of the third derivatives near the origin, uniform on `[0, t₀]`
  obtain ⟨BA, hBA⟩ := exists_norm_iteratedFDeriv_three_totalState_le hθ hjets r
  obtain ⟨BF, hBF⟩ := exists_norm_iteratedFDeriv_three_remainderField_le R hfield hc r
  obtain ⟨BS, hBS⟩ := exists_norm_iteratedFDeriv_three_state_le hP r
  set B := |BA| + |BS| + |BF|
  have hB : 0 ≤ B := by positivity
  -- the profile bounds
  obtain ⟨K, hK0, hK⟩ := exists_state_le hP
  refine ⟨max (max B (B * r ^ 3)) K, fun t ht i x hx ↦ ?_⟩
  set f := (W₁ t).component i
  have hA := contDiff_totalState_component (hω t ht) (hθ t ht) i
  have hF := R.contDiff_remainderField hfield a t i
  -- the representation on the open upper half-plane
  have hrep : ∀ y ∈ upperHalfPlane, f y = (totalState sol t).component i y -
      P.state.component i y - R.remainderField a t i y := fun y hy ↦
    finiteRankRemainder_component_eq hP R hθd hsplit hc ht i hy
  have hf3 : ∀ y ∈ upperHalfPlane, ContDiffAt ℝ 3 f y := fun y hy ↦
    contDiffAt_finiteRankRemainder hP R hfield hω hθ hsplit hc ht i hy
  -- the third derivative of `W₁(t)` is at most `B` inside the ball: the sum of the three bounds
  have h3 : ∀ y ∈ upperHalfPlane, ‖y‖ ≤ r → ‖iteratedFDeriv ℝ 3 f y‖ ≤ B := by
    intro y hy hyr
    have hev : f =ᶠ[𝓝 y] fun z ↦ (totalState sol t).component i z - P.state.component i z -
        R.remainderField a t i z := by
      filter_upwards [isOpen_upperHalfPlane.mem_nhds hy] with z hz using hrep z hz
    have hS := contDiffAt_state_component hP hy i
    rw [(hev.iteratedFDeriv ℝ 3).eq_of_nhds,
      fun_iteratedFDeriv_sub_apply (hA.contDiffAt.sub hS) hF.contDiffAt,
      fun_iteratedFDeriv_sub_apply hA.contDiffAt hS]
    calc _ ≤ ‖iteratedFDeriv ℝ 3 ((totalState sol t).component i) y -
          iteratedFDeriv ℝ 3 (P.state.component i) y‖ +
          ‖iteratedFDeriv ℝ 3 (R.remainderField a t i) y‖ := norm_sub_le _ _
      _ ≤ (‖iteratedFDeriv ℝ 3 ((totalState sol t).component i) y‖ +
          ‖iteratedFDeriv ℝ 3 (P.state.component i) y‖) +
          ‖iteratedFDeriv ℝ 3 (R.remainderField a t i) y‖ :=
            add_le_add_left (norm_sub_le _ _) _
      _ ≤ (|BA| + |BS|) + |BF| :=
            add_le_add (add_le_add ((hBA t ht i y hyr).trans (le_abs_self _))
              ((hBS i y hy hyr).trans (le_abs_self _))) ((hBF t ht i y hyr).trans (le_abs_self _))
  -- `W₁` vanishes on the axis of the open upper half-plane
  have hfaxis : ∀ y ∈ upperHalfPlane, y 0 = 0 → f y = 0 := by
    intro y hy hy0
    have hy1 : 0 ≤ y 1 := le_of_lt (show (0 : ℝ) < y 1 from hy)
    have hFy : R.remainderField a t i y = 0 := by
      rw [← R.duhamelSum_component_eq ht.1 (fun m ↦ (hc m).mono (Icc_subset_Icc_right ht.2))]
      exact FiniteRankData.duhamelSum_component_eq_zero_of_forall ht.1 i fun m τ' hτ' ↦
        haxis m τ' i y hτ' hy0 hy1
    rw [hrep y hy, hFy, state_component_eq_zero_of_axis hP i hy hy0,
      totalState_component_eq_zero_of_axis ((hθ t ht).of_le (by norm_num)) (hsym t ht) i hy0 hy1]
    ring
  have hx0 : 0 < x 0 := hx.1
  have hxH : x ∈ upperHalfPlane := hx.2
  have hx0n : x 0 ≤ ‖x‖ := apply_zero_le_norm x
  have ha : 0 ≤ x 0 * ‖x‖ ^ 2 := by positivity
  by_cases hxr : ‖x‖ ≤ r
  · -- the near field
    have hnear := abs_le_of_jets hB hf3 h3 (hjet t ht i 1 (by norm_num))
      (hjet t ht i 2 (by norm_num)) hfaxis hx hxr
    -- inside the ball `x₁ |x|² ≤ r³`, which gives the bound by a constant
    have hcube : x 0 * ‖x‖ ^ 2 ≤ r ^ 3 := by
      have hn : ‖x‖ ≤ r := hxr
      calc x 0 * ‖x‖ ^ 2 ≤ r * r ^ 2 :=
            mul_le_mul (hx0n.trans hn) (pow_le_pow_left₀ (norm_nonneg _) hn 2) (by positivity)
              (by positivity)
        _ = r ^ 3 := by ring
    exact abs_le_mul_min ha hnear (hnear.trans (mul_le_mul_of_nonneg_left hcube hB))
      ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
  · -- the far field: `W₁ = -W̄` there
    push Not at hxr
    have hfar : f x = -P.state.component i x :=
      finiteRankRemainder_eq_neg hsupp hmode hsplit ht i hxH
        ((le_max_left _ _).trans_lt hxr)
    obtain ⟨hp0, hp1, hpx, -⟩ := foot_spec x
    set p := foot x
    have hpH : p ∈ upperHalfPlane := show (0 : ℝ) < p 1 by rw [hp1]; exact hxH
    -- a horizontal mean value step from the axis for the profile: `|W̄(x)| ≤ K x₁`
    have hmvt := convex_upperHalfPlane.norm_image_sub_le_of_norm_fderiv_le
      (f := P.state.component i) (C := K)
      (fun y hy ↦ (contDiffAt_state_component hP hy i).differentiableAt (by norm_num))
      (fun y hy ↦ (hK i y hy).2) hpH hxH
    rw [state_component_eq_zero_of_axis hP i hpH hp0, sub_zero, hpx, abs_of_pos hx0,
      Real.norm_eq_abs] at hmvt
    have hx2 : x 0 ≤ x 0 * ‖x‖ ^ 2 := by
      have : 1 ≤ ‖x‖ ^ 2 := one_le_pow₀ (hr1.trans hxr.le)
      nlinarith
    have hfx : |f x| = |P.state.component i x| := by rw [hfar, abs_neg]
    rw [hfx]
    exact abs_le_mul_min ha (hmvt.trans (mul_le_mul_of_nonneg_left hx2 hK0)) (hK i x hxH).1
      (le_max_right _ _) (le_max_right _ _)

end Boussinesq.BoundaryBlowup
