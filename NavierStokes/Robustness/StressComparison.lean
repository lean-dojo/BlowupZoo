/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Base.Bounds.AngularGrowth
import Questions.NavierStokes

/-!
# The comparison (5.43), uniformly up to the edges of the active annulus

## Motivation

Question `force` (Hou's second question): where does the blowup need the force, and can the
force be removed? One answer of this folder is that the base flow alone, without the waves,
has an unbounded residual (`NavierStokes.BaseForce`; thought experiment `no-force`). Its proof
compares the stress of the base flow with the leading stress of the profile on the whole active
annulus, the two edges included. This module of estimates asks: is the comparison (5.43) of the
paper uniform up to the edges?

## The idea

The paper bounds the difference of the two stresses on the open annulus by a small power of the
similarity scale, times a weight that vanishes at the two edges, times a negative power of the
distance to the edges. The weight is flat at the edges: it vanishes there faster than every
power of the distance. So the product of the weight and any negative power of the distance is
bounded on the annulus, and the difference of the stresses is at most a constant times the
small power of the scale, on the open annulus. Both stresses are continuous in the radial
variable, so the bound passes to the two edges.

In the paper: Proposition 5.5 compares the normalized stress `T̂ (q, ·)` of the base flow with
the leading stress `T₀` of Theorem 4.6. For `0 < q ≤ 1` their jets on the active annulus
`X_a < X < X_b`, `|η| ≤ 1` differ by `O(q ^ h)` times the edge weight `ζ` and a power of the
inverse edge distance `δ` (the comparison (5.43), `NavierStokes.AnnularSlowBase.weighted_jets`).
This module states the comparison for the value and the derivative in the radial similarity
variable `X`, and makes it uniform: the difference is at most `K q ^ h` on the whole annulus,
and the two edges `X = X_a`, `X = X_b` follow by continuity.

## Main results

The two comparisons are for a cone certificate `H`, a finite modulation `v`, every `upper` and
every `B`, as in `NavierStokes.AnnularSlowBase`; the bound for the weight is for every nominal
witness `W` and every `N`. No full true cone is needed.

* **family** `NavierStokes.StressComparison.exists_weight_mul_le`: for every `N` the product
  `ζ δ ^ (-N)` of the edge weight and a power of the inverse edge distance is bounded on the
  active annulus.
* **family** `NavierStokes.StressComparison.exists_weighted_sub_le`: for `0 < q ≤ 1` and every
  point `w = (X, η)` of the active annulus, `T̂ (q, w)` differs from the order-zero coefficient
  stress `T₀ w` by at most `D₀ q ^ h ζ δ ^ (-N₀)`, and their derivatives in `X` differ by at
  most `D₁ q ^ h ζ δ ^ (-N₁)`.
* **family** `NavierStokes.StressComparison.exists_stress_sub_le`: there is `K ≥ 0` such that
  for `0 < q ≤ 1`, `X_a ≤ X ≤ X_b` and `|η| ≤ 1` the value and the derivative in `X` of
  `T̂ (q, ·)` at `(X, η)` differ from those of `T₀` by at most `K q ^ h`.

## Relations

* Uses the comparison (5.43) of the default library,
  `NavierStokes.AnnularSlowBase.weighted_jets`, at the orders zero and one.
* Inside the module: `exists_stress_sub_le` follows from `exists_weighted_sub_le` and
  `exists_weight_mul_le` on the open annulus, and from continuity at the edges.
* Used later: `NavierStokes.BaseForce.exists_leadingDivergenceAt_sub_le` uses
  `exists_stress_sub_le` for the weighted divergences on the closed annulus. The bounds of
  `NavierStokes.BaseForce.exists_planePoint_residual_bounds` for the residual of the base flow
  rest on it, and `NavierStokes.ForceClass` applies it on a region around a point `(X₀, 0)`.
  `NavierStokes.ForceThreshold.exists_stress_le` uses `exists_stress_sub_le` on the whole closed
  annulus.

## What stays open

The constants are not computed. Only the jets of order zero and one in `X` are compared; nothing
is said about derivatives in `η` or about higher orders, and nothing in the limit `q → 0` at the
edges beyond the stated bound.

## Implementation notes

The order-zero coefficient stress `BaseResidual.stressPair (coefficients H v) 0` is smooth on
the whole profile plane and equals the leading stress of Theorem 4.6 for `X ≥ 0`, `|η| ≤ 1`
(`NavierStokes.AnnularSlowBase.leading_stress_eq`).

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 5.5: the comparison (5.43); Theorem 4.6: the leading profile; Section 4: the edge
  weight of the active annulus.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes.StressComparison

open ProblemStatement SlowBorelBase AnnularSlowBase
open LeadingStressWeights (leftEdge rightEdge)

/-! ### The edge weight against powers of the edge distance -/

/-- The flat edge `e^{-c/x²}` divided by a power of `x` is bounded on `[0, 1]`. -/
private theorem exists_edge_div_pow_le {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc (0 : ℝ) 1, FlatCutoff.edge c x / x ^ N ≤ M := by
  have hcont : Continuous fun x : ℝ ↦ FlatCutoff.edge c x / x ^ N :=
    (FlatCutoff.edge_div_pow_contDiff hc N (n := 0)).continuous
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hcont.continuousOn
  exact ⟨|C|, abs_nonneg _, fun x hx ↦
    ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hC x hx))).trans (le_abs_self C)⟩

/-- **The edge weight beats every power of the edge distance.** For every `N` there is `M ≥ 0`
such that `ζ δ^(-N) ≤ M` at every point of the active annulus, where `ζ` is the edge weight
`AnnularSlowBase.weight` and `δ` the logarithmic distance `AnnularSlowBase.edgeDistance` to the
edges.

Why it matters: it removes the weights of (5.43) from the comparison.
Proof idea: the weight is a product of two flat edges `e^(-c/x²)` in the logarithmic distances
`x` to the two edges. Each factor is at most one, and `e^(-c/x²) / x^N` is bounded on `[0, 1]`. -/
theorem exists_weight_mul_le {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F)
    (N : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ annulus W, weight W w * (edgeDistance W w)⁻¹ ^ N ≤ M := by
  obtain ⟨M₁, hM₁, h₁⟩ := exists_edge_div_pow_le (edgeExponent_pos W) N
  obtain ⟨M₂, hM₂, h₂⟩ := exists_edge_div_pow_le (c := 4) (by norm_num) N
  refine ⟨max 1 (max M₁ M₂), zero_le_one.trans (le_max_left _ _), fun w hw ↦ ?_⟩
  have hXa := NominalConeAssembly.activeLeft_pos W
  have hw0 : 0 < w.1 := hXa.trans hw.1.1
  have hu : 0 < Real.log w.1 - leftEdge W := sub_pos.2 (Real.log_lt_log hXa hw.1.1)
  have hv : 0 < rightEdge W - Real.log w.1 := sub_pos.2 (Real.log_lt_log hw0 hw.1.2)
  -- the weight is the product of two flat edges in the logarithmic distances to the two edges
  have he : weight W w = FlatCutoff.edge (edgeExponent W) (Real.log w.1 - leftEdge W) *
      FlatCutoff.edge 4 (rightEdge W - Real.log w.1) := by
    change ActiveAnnulusWeight.radialWeight (edgeExponent W) (leftEdge W) (rightEdge W) w.1 = _
    rw [ActiveAnnulusWeight.radialWeight, ite_eq_left hw0]
    rfl
  have hd : edgeDistance W w =
      min 1 (min (Real.log w.1 - leftEdge W) (rightEdge W - Real.log w.1)) := rfl
  generalize Real.log w.1 - leftEdge W = u at hu he hd
  generalize rightEdge W - Real.log w.1 = y at hv he hd
  have hδpos : 0 < min 1 (min u y) := lt_min one_pos (lt_min hu hv)
  have he1 : FlatCutoff.edge (edgeExponent W) u ≤ 1 :=
    FlatCutoff.edge_le_one (edgeExponent_pos W).le u
  have he2 : FlatCutoff.edge 4 y ≤ 1 := FlatCutoff.edge_le_one (by norm_num) y
  have hn1 := FlatCutoff.edge_nonneg (edgeExponent W) u
  have hn2 := FlatCutoff.edge_nonneg 4 y
  have hprod : FlatCutoff.edge (edgeExponent W) u * FlatCutoff.edge 4 y ≤ 1 := by
    nlinarith
  rw [he, hd, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hδpos N)]
  -- the edge distance is one, or the distance to the left edge, or the distance to the right edge
  rcases min_choice 1 (min u y) with h | h
  · rw [h, one_pow, mul_one]
    exact hprod.trans (le_max_left _ _)
  · have hm1 : min u y ≤ 1 := by
      rw [← h]
      exact min_le_left _ _
    rw [h]
    rcases min_choice u y with h' | h'
    · have hu1 : u ≤ 1 := by
        rw [← h']
        exact hm1
      rw [h']
      have hb := h₁ u ⟨hu.le, hu1⟩
      rw [div_le_iff₀ (pow_pos hu N)] at hb
      calc FlatCutoff.edge (edgeExponent W) u * FlatCutoff.edge 4 y
          ≤ FlatCutoff.edge (edgeExponent W) u * 1 := mul_le_mul_of_nonneg_left he2 hn1
        _ = FlatCutoff.edge (edgeExponent W) u := mul_one _
        _ ≤ M₁ * u ^ N := hb
        _ ≤ max 1 (max M₁ M₂) * u ^ N :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
            (pow_nonneg hu.le N)
    · have hy1 : y ≤ 1 := by
        rw [← h']
        exact hm1
      rw [h']
      have hb := h₂ y ⟨hv.le, hy1⟩
      rw [div_le_iff₀ (pow_pos hv N)] at hb
      calc FlatCutoff.edge (edgeExponent W) u * FlatCutoff.edge 4 y
          ≤ 1 * FlatCutoff.edge 4 y := mul_le_mul_of_nonneg_right he1 hn2
        _ = FlatCutoff.edge 4 y := one_mul _
        _ ≤ M₂ * y ^ N := hb
        _ ≤ max 1 (max M₁ M₂) * y ^ N :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
            (pow_nonneg hv.le N)

section Base

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld)

/-! ### The comparison on the open annulus and up to its edges -/

/-- **The comparison (5.43) for the value and the radial derivative.** There are constants
`D₀, D₁ > 0` and `N₀, N₁` such that for `0 < q ≤ 1` and every point `w = (X, η)` of the active
annulus the normalized stress `T̂ (q, w)` differs from the order-zero coefficient stress `T₀ w`
by at most `D₀ q ^ h ζ δ ^ (-N₀)`, and their derivatives in `X` differ by at most
`D₁ q ^ h ζ δ ^ (-N₁)`, with the edge weight `ζ` and the edge distance `δ`. These are the
blown-up jets of orders zero and one of `AnnularSlowBase.weighted_jets`.

Why it matters: the value and the radial derivative of the stress are what the divergence of
the stress, and so the residual of the base flow, is made of. -/
theorem exists_weighted_sub_le (upper : ℝ) (B : ℕ) :
    ∃ D₀ D₁ : ℝ, 0 < D₀ ∧ 0 < D₁ ∧ ∃ N₀ N₁ : ℕ, ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ w ∈ annulus W,
      ‖normalizedStress H v upper B (q, w) -
          BaseResidual.stressPair (coefficients H v) 0 w‖ ≤
        D₀ * q ^ F.data.h * weight W w * (edgeDistance W w)⁻¹ ^ N₀ ∧
      ‖fderiv ℝ (normalizedStress H v upper B) (q, w) (0, (1, 0)) -
          fderiv ℝ (BaseResidual.stressPair (coefficients H v) 0) w (1, 0)‖ ≤
        D₁ * q ^ F.data.h * weight W w * (edgeDistance W w)⁻¹ ^ N₁ := by
  obtain ⟨D₀, hD₀, N₀, h₀⟩ := weighted_jets H v upper B 0
  obtain ⟨D₁, hD₁, N₁, h₁⟩ := weighted_jets H v upper B 1
  refine ⟨D₀, D₁, hD₀, hD₁, N₀, N₁, fun q hq hq1 w hw ↦ ⟨?_, ?_⟩⟩
  -- order zero: the blown-up jet is the difference of the values
  · simpa only [blownJet, norm_iteratedFDeriv_zero, Function.comp_apply, scaleMap_apply,
      mul_one] using h₀ q hq hq1 w hw
  -- order one: the derivative of the blown-up difference, applied to the direction of `X`
  · have hN : DifferentiableAt ℝ (normalizedStress H v upper B) (q, w) :=
      (normalizedStress_smoothAt H v upper B (y := (q, w)) hq).differentiableAt (by simp)
    have hT : DifferentiableAt ℝ (BaseResidual.stressPair (coefficients H v) 0) w :=
      (BaseResidual.stressPair_smooth (coefficients_smooth H v) 0).differentiable (by simp) w
    have hG : HasFDerivAt (fun y : Chart ↦ normalizedStress H v upper B y -
          BaseResidual.stressPair (coefficients H v) 0 y.2)
        (fderiv ℝ (normalizedStress H v upper B) (q, w) -
          (fderiv ℝ (BaseResidual.stressPair (coefficients H v) 0) w).comp
            (ContinuousLinearMap.snd ℝ ℝ Inner)) (scaleMap q (1, w)) := by
      have hpt : scaleMap q (1, w) = (q, w) := by simp
      rw [hpt]
      exact hN.hasFDerivAt.sub (hT.hasFDerivAt.comp (f := Prod.snd) (q, w) hasFDerivAt_snd)
    have hcomp := hG.comp (1, w) (scaleMap q).hasFDerivAt
    have hs : scaleMap q ((0, (1, 0)) : Chart) = (0, (1, 0)) := by simp
    have he : fderiv ℝ (normalizedStress H v upper B) (q, w) (0, (1, 0)) -
        fderiv ℝ (BaseResidual.stressPair (coefficients H v) 0) w (1, 0) =
        fderiv ℝ ((fun y : Chart ↦ normalizedStress H v upper B y -
          BaseResidual.stressPair (coefficients H v) 0 y.2) ∘ scaleMap q) (1, w)
          (0, (1, 0)) := by
      rw [hcomp.fderiv]
      simp only [ContinuousLinearMap.comp_apply, hs, _root_.sub_apply,
        ContinuousLinearMap.coe_snd']
    have hn : ‖((0, (1, 0)) : Chart)‖ = 1 := by simp [Prod.norm_def]
    have h : ‖fderiv ℝ ((fun y : Chart ↦ normalizedStress H v upper B y -
        BaseResidual.stressPair (coefficients H v) 0 y.2) ∘ scaleMap q) (1, w)‖ ≤
        D₁ * q ^ F.data.h * weight W w * (edgeDistance W w)⁻¹ ^ N₁ := by
      have h' := h₁ q hq hq1 w hw
      rw [blownJet, norm_iteratedFDeriv_one] at h'
      exact h'
    rw [he]
    calc ‖fderiv ℝ ((fun y : Chart ↦ normalizedStress H v upper B y -
          BaseResidual.stressPair (coefficients H v) 0 y.2) ∘ scaleMap q) (1, w)
          (0, (1, 0))‖
        ≤ ‖fderiv ℝ ((fun y : Chart ↦ normalizedStress H v upper B y -
          BaseResidual.stressPair (coefficients H v) 0 y.2) ∘ scaleMap q) (1, w)‖ *
          ‖((0, (1, 0)) : Chart)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ ((fun y : Chart ↦ normalizedStress H v upper B y -
          BaseResidual.stressPair (coefficients H v) 0 y.2) ∘ scaleMap q) (1, w)‖ := by
          rw [hn, mul_one]
      _ ≤ D₁ * q ^ F.data.h * weight W w * (edgeDistance W w)⁻¹ ^ N₁ := h

/-- **The comparison (5.43), uniformly up to the edges of the annulus.** There is `K ≥ 0` such
that for `0 < q ≤ 1`, `X_a ≤ X ≤ X_b` and `|η| ≤ 1` the normalized stress `T̂ (q, (X, η))` differs
from the order-zero coefficient stress `T₀ (X, η)` by at most `K q ^ h`, and their derivatives
in `X` differ by at most `K q ^ h`. In the open annulus this is `exists_weighted_sub_le`,
whose weights `ζ δ ^ (-N)` are bounded (`exists_weight_mul_le`); the two edges `X = X_a` and
`X = X_b` follow by continuity in `X`. The statement is for every cone certificate `H`, every
finite modulation `v`, every `upper` and every `B`; the constant `K` is not computed.

Why it matters: the bounds for the residual of the base flow without waves
(`NavierStokes.BaseForce.exists_leadingDivergenceAt_sub_le`) need the comparison on the closed
annulus with one constant. -/
@[answers force : family]
theorem exists_stress_sub_le (upper : ℝ) (B : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ w : Inner,
      w.1 ∈ Icc (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W) →
      w.2 ∈ Icc (-1 : ℝ) 1 →
      ‖normalizedStress H v upper B (q, w) -
          BaseResidual.stressPair (coefficients H v) 0 w‖ ≤ K * q ^ F.data.h ∧
      ‖fderiv ℝ (normalizedStress H v upper B) (q, w) (0, (1, 0)) -
          fderiv ℝ (BaseResidual.stressPair (coefficients H v) 0) w (1, 0)‖ ≤
        K * q ^ F.data.h := by
  obtain ⟨D₀, D₁, hD₀, hD₁, N₀, N₁, hcmp⟩ := exists_weighted_sub_le H v upper B
  obtain ⟨M₀, hM₀, m₀⟩ := exists_weight_mul_le W N₀
  obtain ⟨M₁, -, m₁⟩ := exists_weight_mul_le W N₁
  refine ⟨max (D₀ * M₀) (D₁ * M₁), (mul_nonneg hD₀.le hM₀).trans (le_max_left _ _),
    fun q hq hq1 w hw hη ↦ ?_⟩
  have hqh : 0 ≤ q ^ F.data.h := Real.rpow_nonneg hq.le _
  -- the open annulus: the weights of (5.43) are bounded
  have hopen : ∀ X ∈ Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W),
      ‖normalizedStress H v upper B (q, (X, w.2)) -
          BaseResidual.stressPair (coefficients H v) 0 (X, w.2)‖ ≤
        max (D₀ * M₀) (D₁ * M₁) * q ^ F.data.h ∧
      ‖fderiv ℝ (normalizedStress H v upper B) (q, (X, w.2)) (0, (1, 0)) -
          fderiv ℝ (BaseResidual.stressPair (coefficients H v) 0) (X, w.2) (1, 0)‖ ≤
        max (D₀ * M₀) (D₁ * M₁) * q ^ F.data.h := by
    intro X hX
    have hmem : ((X, w.2) : Inner) ∈ annulus W := ⟨hX, hη⟩
    obtain ⟨hv0, hv1⟩ := hcmp q hq hq1 (X, w.2) hmem
    have hstep : ∀ (D M : ℝ) (N : ℕ), 0 ≤ D →
        weight W (X, w.2) * (edgeDistance W (X, w.2))⁻¹ ^ N ≤ M →
        D * q ^ F.data.h * weight W (X, w.2) * (edgeDistance W (X, w.2))⁻¹ ^ N ≤
          D * M * q ^ F.data.h := by
      intro D M N hD hle
      calc D * q ^ F.data.h * weight W (X, w.2) * (edgeDistance W (X, w.2))⁻¹ ^ N
          = D * q ^ F.data.h * (weight W (X, w.2) * (edgeDistance W (X, w.2))⁻¹ ^ N) := by
            ring
        _ ≤ D * q ^ F.data.h * M := mul_le_mul_of_nonneg_left hle (mul_nonneg hD hqh)
        _ = D * M * q ^ F.data.h := by ring
    exact ⟨(hv0.trans (hstep D₀ M₀ N₀ hD₀.le (m₀ _ hmem))).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hqh),
      (hv1.trans (hstep D₁ M₁ N₁ hD₁.le (m₁ _ hmem))).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hqh)⟩
  -- the two edges, by continuity in `X`
  have hcl : w.1 ∈ closure (Ioo (NominalConeAssembly.activeLeft W)
      (NominalConeAssembly.activeRight W)) := by
    rw [closure_Ioo (LeadingStressWeights.activeLeft_lt_activeRight W).ne]
    exact hw
  have hT := BaseResidual.stressPair_smooth (coefficients_smooth H v) 0
  have hsm := fun X : ℝ ↦ normalizedStress_smoothAt H v upper B (y := (q, (X, w.2))) hq
  have hline : Continuous fun X : ℝ ↦ ((q, (X, w.2)) : Chart) := by fun_prop
  have hline' : Continuous fun X : ℝ ↦ ((X, w.2) : Inner) := by fun_prop
  have hc0 : Continuous fun X : ℝ ↦ ‖normalizedStress H v upper B (q, (X, w.2)) -
      BaseResidual.stressPair (coefficients H v) 0 (X, w.2)‖ :=
    ((continuous_iff_continuousAt.2 fun X ↦
      ContinuousAt.comp (g := normalizedStress H v upper B)
        (f := fun X : ℝ ↦ ((q, (X, w.2)) : Chart)) (x := X) (hsm X).continuousAt
        hline.continuousAt).sub (hT.continuous.comp hline')).norm
  have hc1 : Continuous fun X : ℝ ↦
      ‖fderiv ℝ (normalizedStress H v upper B) (q, (X, w.2)) (0, (1, 0)) -
        fderiv ℝ (BaseResidual.stressPair (coefficients H v) 0) (X, w.2) (1, 0)‖ :=
    ((continuous_iff_continuousAt.2 fun X ↦
      (ContinuousAt.comp (g := fderiv ℝ (normalizedStress H v upper B))
        (f := fun X : ℝ ↦ ((q, (X, w.2)) : Chart)) (x := X)
        ((hsm X).fderiv_right (m := 0) (by simp)).continuousAt
        hline.continuousAt).clm_apply continuousAt_const).sub
      (((hT.continuous_fderiv (by simp)).comp hline').clm_apply continuous_const)).norm
  have h0 := le_on_closure
    (f := fun X : ℝ ↦ ‖normalizedStress H v upper B (q, (X, w.2)) -
      BaseResidual.stressPair (coefficients H v) 0 (X, w.2)‖)
    (g := fun _ ↦ max (D₀ * M₀) (D₁ * M₁) * q ^ F.data.h) (fun X hX ↦ (hopen X hX).1)
    hc0.continuousOn continuousOn_const hcl
  have h1 := le_on_closure
    (f := fun X : ℝ ↦ ‖fderiv ℝ (normalizedStress H v upper B) (q, (X, w.2)) (0, (1, 0)) -
      fderiv ℝ (BaseResidual.stressPair (coefficients H v) 0) (X, w.2) (1, 0)‖)
    (g := fun _ ↦ max (D₀ * M₀) (D₁ * M₁) * q ^ F.data.h) (fun X hX ↦ (hopen X hX).2)
    hc1.continuousOn continuousOn_const hcl
  exact ⟨h0, h1⟩

end Base

end NavierStokes.StressComparison
