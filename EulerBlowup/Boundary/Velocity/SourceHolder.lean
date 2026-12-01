/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Velocity.SourceBounds

/-!
# Hölder bounds of an `X₁` source (Part I, (6.33), (6.59), (6.61a))

## Motivation

The kernel estimates of the half-plane velocity need a Hölder bound of the vorticity, and the
norm `X₁` contains only a Hölder seminorm with singular weights. Which Hölder bounds, local and
global, does an `X₁` source have? (step 2 of the Euler outline, the elliptic estimates; question
`bb-euler`)

## The idea

For an `X₁` source `Ω` (`IsSource Ω M`, Part I (6.33)) this module proves the local and global
Hölder bounds used by the weighted Hessian estimates of Lemmas 6.11 and 6.12 and by the decay
embeddings (6.59).

Locally, `Ω = (Ω ψ₁)/ψ₁`. The product `Ω ψ₁` is `1/2`-Hölder with the constant `2M` on the
quadrant, because the gap weight satisfies `g₁(h) ≥ |h|^{-1/2}/2`; the weight `ψ₁` is of size
`1/min(|x|², |x|^{1/6})` and its increment is controlled on a ball `B(x, |x|/2)`. The bound is
proved first on the open quadrant, then on the closed quadrant by approximation, then for pairs
on the two sides of the axis `x₀ = 0` through the axis point of the segment, where `Ω = 0`. For
pairs at distance comparable to `|x|` the pointwise bound of `Ω` is enough.

Globally, the local constant `min(|x|², |x|^{1/6})` grows like `|x|^{1/6}`, so `Ω` itself need
not be globally `1/2`-Hölder, but `(1 + |y|)^{-1/6} Ω` is. Part I applies (6.59) in (6.61a) with
`p = 0`; the `X₁` norm does not bound the global `C^{1/2}` norm of `Ω` (its local Hölder constant
grows like `|x|^{1/6}`), and `p = 1/6` is the exponent that holds.

## Main results

* `exists_abs_sub_le`: `|Ω(y) - Ω(z)| ≤ C M min(|x|², |x|^{1/6}) |y - z|^{1/2}` for `y, z` in the
  closed half-plane inside `B(x, |x|/2)`, from `g₁(h) ≥ |h|^{-1/2}/2` and `Ω = (Ω ψ₁)/ψ₁`
  (**all** `X₁` sources; the constant is `585000`).
* `exists_weighted`: `X₁` sources lie in the class of the decay embeddings (6.59) with decay
  exponent `1/16`, weight exponent `p = 1/6` and Hölder exponent `1/2`
  (`|Ω(y)| ≤ C M (1 + |y|)^{-1/16}`, `(1 + |y|)^{-1/6} Ω` globally `1/2`-Hölder), so
  `IsSource.isHolderVorticity` (all `X₁` sources).
* `exists_weighted_of_mul`: the same conclusion for `f` from the weaker norm
  `‖|x|²/⟨x⟩² f‖_{X₁}` of (6.61a), so `isHolderVorticity_of_mul` (**all** `f` continuous on the
  closed upper half-plane and odd in `x₀`).
* `IsSource.abs_mul_sub_mul_le`: `|Ωψ₁(u) - Ωψ₁(w)| ≤ 2M |u - w|^{1/2}` on the quadrant.

## Relations

The class `IsSource`, the pointwise bound `IsSource.abs_le_min`, the lower bound of the gap
weights and the bounds of `ψ₁` are in `SourceBounds.lean`. The class
`IncompressibleFlow.IsHolderVorticity` and the criterion
`IncompressibleFlow.isHolderVorticity_of_weighted` are in PDEAtlas.

`HessianExpansion.lean` uses these results for the Hessian expansion and the decay embeddings,
for `X₁` sources and for the weighted class. `HessianHolder.lean` and `IncrementBounds.lean` use
the local bound and `IsSource.isHolderVorticity`. `MainTermsNorm.lean` uses `exists_weighted`
for the weighted Hölder hypothesis of Proposition 6.9, and `MainTermsWeighted.lean` uses
`exists_weighted_of_mul`.

## What stays open

Nothing in this module. The constants of `exists_weighted` and `exists_weighted_of_mul` are not
computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.33), (6.59), (6.61a), (C.1)-(C.4).
-/

@[expose] public section

noncomputable section

open Boussinesq.BoundaryBlowup Set Filter
open scoped ENNReal Topology

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

local notation "𝐑" => PDE.Common.coordinateReflection

/-! ### The local Hölder bound -/

section Holder

variable {Ω : ℝ^2 → ℝ} {M : ℝ}

/-- The two-point bound of `Ω ψ₁` on the quadrant: `|Ωψ₁(u) - Ωψ₁(w)| ≤ 2M |u - w|^{1/2}`. -/
theorem IsSource.abs_mul_sub_mul_le (h : IsSource Ω M) {u w : ℝ^2} (hu : u ∈ quadrant)
    (hw : w ∈ quadrant) :
    |Ω u * holderWeight 0 u - Ω w * holderWeight 0 w| ≤ 2 * M * √‖u - w‖ := by
  by_cases huw : u = w
  · subst huw; simp only [sub_self, abs_zero, norm_zero, Real.sqrt_zero, mul_zero]; rfl
  rw [Real.sqrt_eq_rpow]
  exact abs_sub_le_of_mul_holderGap_le (abs_sub_mul_le_of_weightedHolder_le h.nonneg
    ((le_max_right _ _).trans h.norm_le) hu hw) huw

/-- `|Ω(w)| (|u|^{-3} + |u|^{-7/6}) |u|^{1/2} ≤ 128 M` for `|u|/4 ≤ |w| ≤ 2|u|`. -/
private theorem abs_mul_rpow_le (h : IsSource Ω M) {u w : ℝ^2} (hu : u ≠ 0) (hw1 : 0 ≤ w 1)
    (hw4 : ‖u‖ / 4 ≤ ‖w‖) (hw2 : ‖w‖ ≤ 2 * ‖u‖) :
    |Ω w| * (‖u‖ ^ (-3 : ℝ) + ‖u‖ ^ (-(7 / 6) : ℝ)) * √‖u‖ ≤ 128 * M := by
  have hr : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hM := h.nonneg
  have hΩ := h.abs_le_min hw1
  rw [Real.sqrt_eq_rpow]
  have hs : 0 ≤ ‖u‖ ^ (1 / 2 : ℝ) := by positivity
  rcases le_total ‖u‖ 1 with hr1 | hr1
  · have h1 : |Ω w| ≤ 8 * M * ‖u‖ ^ (29 / 10 : ℝ) := by
      refine hΩ.trans ((mul_le_mul_of_nonneg_left (min_le_left _ _) hM).trans ?_)
      have : ‖w‖ ^ (29 / 10 : ℝ) ≤ (2 * ‖u‖) ^ (29 / 10 : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg _) hw2 (by norm_num)
      rw [Real.mul_rpow (by norm_num) hr.le] at this
      have h2 : (2 : ℝ) ^ (29 / 10 : ℝ) ≤ 8 := by
        calc (2 : ℝ) ^ (29 / 10 : ℝ) ≤ 2 ^ (3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 8 := by norm_num
      have : 0 ≤ ‖u‖ ^ (29 / 10 : ℝ) := by positivity
      calc M * ‖w‖ ^ (29 / 10 : ℝ) ≤ M * (2 ^ (29 / 10 : ℝ) * ‖u‖ ^ (29 / 10 : ℝ)) := by gcongr
        _ ≤ M * (8 * ‖u‖ ^ (29 / 10 : ℝ)) := by gcongr
        _ = 8 * M * ‖u‖ ^ (29 / 10 : ℝ) := by ring
    have h3 : ‖u‖ ^ (-(7 / 6) : ℝ) ≤ ‖u‖ ^ (-3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hr hr1 (by norm_num)
    have e : ‖u‖ ^ (29 / 10 : ℝ) * ‖u‖ ^ (-3 : ℝ) * ‖u‖ ^ (1 / 2 : ℝ) = ‖u‖ ^ (2 / 5 : ℝ) := by
      rw [← Real.rpow_add hr, ← Real.rpow_add hr]; norm_num
    have h4 : ‖u‖ ^ (2 / 5 : ℝ) ≤ 1 := Real.rpow_le_one hr.le hr1 (by norm_num)
    have p1 : 0 ≤ ‖u‖ ^ (-3 : ℝ) := by positivity
    calc |Ω w| * (‖u‖ ^ (-3 : ℝ) + ‖u‖ ^ (-(7 / 6) : ℝ)) * ‖u‖ ^ (1 / 2 : ℝ)
        ≤ (8 * M * ‖u‖ ^ (29 / 10 : ℝ)) * (2 * ‖u‖ ^ (-3 : ℝ)) * ‖u‖ ^ (1 / 2 : ℝ) := by
          gcongr; linarith
      _ = 16 * M * (‖u‖ ^ (29 / 10 : ℝ) * ‖u‖ ^ (-3 : ℝ) * ‖u‖ ^ (1 / 2 : ℝ)) := by ring
      _ ≤ 16 * M * 1 := by rw [e]; gcongr
      _ ≤ 128 * M := by linarith
  · have h1 : |Ω w| ≤ 64 * M := by
      refine hΩ.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) hM).trans ?_)
      have : ‖w‖ ^ (-(1 / 16) : ℝ) ≤ (‖u‖ / 4) ^ (-(1 / 16) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hw4 (by norm_num)
      have h2 := rpow_div_four_le hr (p := -(1 / 16)) (by norm_num)
      have h3 : ‖u‖ ^ (-(1 / 16) : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hr1 (by norm_num)
      nlinarith
    have h3 : ‖u‖ ^ (-3 : ℝ) ≤ ‖u‖ ^ (-(7 / 6) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
    have e : ‖u‖ ^ (-(7 / 6) : ℝ) * ‖u‖ ^ (1 / 2 : ℝ) = ‖u‖ ^ (-(2 / 3) : ℝ) := by
      rw [← Real.rpow_add hr]; norm_num
    have h4 : ‖u‖ ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr1 (by norm_num)
    have p1 : 0 ≤ ‖u‖ ^ (-(7 / 6) : ℝ) := by positivity
    calc |Ω w| * (‖u‖ ^ (-3 : ℝ) + ‖u‖ ^ (-(7 / 6) : ℝ)) * ‖u‖ ^ (1 / 2 : ℝ)
        ≤ (64 * M) * (2 * ‖u‖ ^ (-(7 / 6) : ℝ)) * ‖u‖ ^ (1 / 2 : ℝ) := by gcongr; linarith
      _ = 128 * M * (‖u‖ ^ (-(7 / 6) : ℝ) * ‖u‖ ^ (1 / 2 : ℝ)) := by ring
      _ ≤ 128 * M * 1 := by rw [e]; gcongr
      _ = 128 * M := by ring

/-- The local bound on the open quadrant, for `4|u - w| ≤ 3|u|`. -/
private theorem abs_sub_le_quadrant (h : IsSource Ω M) {u w : ℝ^2} (hu : u ∈ quadrant)
    (hw : w ∈ quadrant) (huw : 4 * ‖u - w‖ ≤ 3 * ‖u‖) :
    |Ω u - Ω w| ≤ 130000 * M * min (‖u‖ ^ (2 : ℝ)) (‖u‖ ^ (1 / 6 : ℝ)) * √‖u - w‖ := by
  have hM := h.nonneg
  have hu0 : u ≠ 0 := fun h0 ↦ by simpa [h0] using hu.1
  have hr : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hψ := le_holderWeight_zero_mul_min hu0
  set m := min (‖u‖ ^ (2 : ℝ)) (‖u‖ ^ (1 / 6 : ℝ))
  have hm : 0 ≤ m := by positivity
  have hψpos : 0 < holderWeight 0 u := by
    by_contra hc
    have : holderWeight 0 u * m ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) hm
    linarith
  have hinv : 1 / holderWeight 0 u ≤ 5 * m := by
    rw [div_le_iff₀ hψpos]; linarith
  have hw4 : ‖u‖ / 4 ≤ ‖w‖ := by
    have := norm_sub_norm_le u w
    linarith
  have hw2 : ‖w‖ ≤ 2 * ‖u‖ := by
    have := norm_le_norm_add_norm_sub' w u
    rw [norm_sub_rev] at this
    linarith [norm_sub_rev u w]
  have hF := h.abs_mul_sub_mul_le hu hw
  have hψd := abs_holderWeight_zero_sub_le hu0 huw
  have hP := abs_mul_rpow_le h hu0 hw.2.le hw4 hw2
  have hd : ‖u - w‖ ≤ √‖u - w‖ * √‖u‖ := by
    rw [← Real.sqrt_mul (norm_nonneg _)]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [norm_nonneg (u - w)]
  have hid : Ω u - Ω w = (Ω u * holderWeight 0 u - Ω w * holderWeight 0 w +
      Ω w * (holderWeight 0 w - holderWeight 0 u)) / holderWeight 0 u := by
    field_simp; ring
  have hs : 0 ≤ √‖u - w‖ := Real.sqrt_nonneg _
  have hA : 0 ≤ ‖u‖ ^ (-3 : ℝ) + ‖u‖ ^ (-(7 / 6) : ℝ) := by positivity
  have hnum : |Ω u * holderWeight 0 u - Ω w * holderWeight 0 w +
      Ω w * (holderWeight 0 w - holderWeight 0 u)| ≤ 25602 * M * √‖u - w‖ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_sub_comm (holderWeight 0 w)]
    calc |Ω u * holderWeight 0 u - Ω w * holderWeight 0 w| +
          |Ω w| * |holderWeight 0 u - holderWeight 0 w|
        ≤ 2 * M * √‖u - w‖ + |Ω w| * (200 * ‖u - w‖ *
            (‖u‖ ^ (-3 : ℝ) + ‖u‖ ^ (-(7 / 6) : ℝ))) := by gcongr
      _ ≤ 2 * M * √‖u - w‖ + |Ω w| * (200 * (√‖u - w‖ * √‖u‖) *
            (‖u‖ ^ (-3 : ℝ) + ‖u‖ ^ (-(7 / 6) : ℝ))) := by gcongr
      _ = 2 * M * √‖u - w‖ + 200 * √‖u - w‖ *
            (|Ω w| * (‖u‖ ^ (-3 : ℝ) + ‖u‖ ^ (-(7 / 6) : ℝ)) * √‖u‖) := by ring
      _ ≤ 2 * M * √‖u - w‖ + 200 * √‖u - w‖ * (128 * M) := by gcongr
      _ = 25602 * M * √‖u - w‖ := by ring
  rw [hid, abs_div, abs_of_pos hψpos, div_eq_mul_one_div, mul_comm]
  calc 1 / holderWeight 0 u * |Ω u * holderWeight 0 u - Ω w * holderWeight 0 w +
        Ω w * (holderWeight 0 w - holderWeight 0 u)|
      ≤ 5 * m * (25602 * M * √‖u - w‖) := by gcongr
    _ ≤ 130000 * M * m * √‖u - w‖ := by nlinarith [mul_nonneg (mul_nonneg hM hm) hs]

/-- The local bound on the closed quadrant, for `2|u - w| ≤ |u|`, by approximation from the open
quadrant along `u + t (1, 1)`, `w + t (1, 1)`. -/
private theorem abs_sub_le_closedQuadrant (h : IsSource Ω M) {u w : ℝ^2} (hu0 : 0 ≤ u 0)
    (hu1 : 0 ≤ u 1) (hw0 : 0 ≤ w 0) (hw1 : 0 ≤ w 1) (huw : 2 * ‖u - w‖ ≤ ‖u‖) :
    |Ω u - Ω w| ≤ 130000 * M * min (‖u‖ ^ (2 : ℝ)) (‖u‖ ^ (1 / 6 : ℝ)) * √‖u - w‖ := by
  by_cases hEq : u = w
  · subst hEq; simp only [sub_self, abs_zero, norm_zero, Real.sqrt_zero, mul_zero]; rfl
  have hu : u ≠ 0 := by
    rintro rfl
    have hw : ‖w‖ = 0 := by
      simp only [zero_sub, norm_neg, norm_zero] at huw
      linarith [norm_nonneg w]
    exact hEq (norm_eq_zero.mp hw).symm
  have hr : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set v : ℝ^2 := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  have hv0 : v 0 = 1 := by simp [v]
  have hv1 : v 1 = 1 := by simp [v]
  have hcont (a : ℝ^2) : Continuous (fun t : ℝ ↦ a + t • v) := by fun_prop
  have hlim (a : ℝ^2) : Tendsto (fun t : ℝ ↦ a + t • v) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
    simpa using ((hcont a).tendsto 0).mono_left nhdsWithin_le_nhds
  have hQ (a : ℝ^2) (ha0 : 0 ≤ a 0) (ha1 : 0 ≤ a 1) {t : ℝ} (ht : 0 < t) :
      a + t • v ∈ quadrant :=
    ⟨by simp [hv0]; linarith, by simp [hv1]; linarith⟩
  have hdiff (t : ℝ) : (u + t • v) - (w + t • v) = u - w := by abel
  have hcw (a : ℝ^2) (ha0 : 0 ≤ a 0) (ha1 : 0 ≤ a 1) :
      Tendsto (fun t : ℝ ↦ Ω (a + t • v)) (𝓝[>] (0 : ℝ)) (𝓝 (Ω a)) := by
    refine (h.continuousOn a ha1).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim a, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with t ht using (hQ a ha0 ha1 ht).2.le
  have hL : Tendsto (fun t : ℝ ↦ |Ω (u + t • v) - Ω (w + t • v)|) (𝓝[>] (0 : ℝ))
      (𝓝 |Ω u - Ω w|) := ((hcw u hu0 hu1).sub (hcw w hw0 hw1)).abs
  have hm : ContinuousAt (fun a : ℝ^2 ↦ min (‖a‖ ^ (2 : ℝ)) (‖a‖ ^ (1 / 6 : ℝ))) u :=
    ((continuous_norm.continuousAt.rpow_const (Or.inr (by norm_num))).tendsto.min
      (continuous_norm.continuousAt.rpow_const (Or.inr (by norm_num))).tendsto)
  have hR : Tendsto (fun t : ℝ ↦ 130000 * M * min (‖u + t • v‖ ^ (2 : ℝ))
      (‖u + t • v‖ ^ (1 / 6 : ℝ)) * √‖u - w‖) (𝓝[>] (0 : ℝ))
      (𝓝 (130000 * M * min (‖u‖ ^ (2 : ℝ)) (‖u‖ ^ (1 / 6 : ℝ)) * √‖u - w‖)) :=
    ((tendsto_const_nhds.mul (hm.tendsto.comp (hlim u))).mul tendsto_const_nhds)
  have hnorm : ∀ᶠ t in 𝓝[>] (0 : ℝ), 4 * ‖u - w‖ ≤ 3 * ‖u + t • v‖ := by
    have hn : Tendsto (fun t : ℝ ↦ ‖u + t • v‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖u‖) :=
      (continuous_norm.tendsto u).comp (hlim u)
    have hlt : 4 / 3 * ‖u - w‖ < ‖u‖ := by linarith
    filter_upwards [hn.eventually (lt_mem_nhds hlt)] with t ht
    linarith
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards [self_mem_nhdsWithin, hnorm] with t ht hnt
  have := abs_sub_le_quadrant h (hQ u hu0 hu1 ht) (hQ w hw0 hw1 ht) (by rwa [hdiff])
  rwa [hdiff] at this

/-- `h(r) ≤ (9/4) h(ρ)` for `r ≤ 3ρ/2`, `h(t) = min(t², t^{1/6})`. -/
private theorem min_rpow_le_of_le {r ρ : ℝ} (hr : 0 ≤ r) (hρ : 0 < ρ) (h : r ≤ 3 / 2 * ρ) :
    min (r ^ (2 : ℝ)) (r ^ (1 / 6 : ℝ)) ≤ 9 / 4 * min (ρ ^ (2 : ℝ)) (ρ ^ (1 / 6 : ℝ)) := by
  refine (min_rpow_two_sixth_le hr h).trans ?_
  rw [Real.mul_rpow (by norm_num) hρ.le, Real.mul_rpow (by norm_num) hρ.le,
    mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 9 / 4)]
  have e : (3 / 2 : ℝ) ^ (2 : ℝ) = 9 / 4 := by norm_num
  have h6 : (3 / 2 : ℝ) ^ (1 / 6 : ℝ) ≤ 9 / 4 :=
    calc (3 / 2 : ℝ) ^ (1 / 6 : ℝ) ≤ (3 / 2) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ ≤ 9 / 4 := by norm_num
  rw [e]
  exact min_le_min le_rfl (mul_le_mul_of_nonneg_right h6 (by positivity))

/-- `min(r^{29/10}, r^{-1/16}) ≤ 4 h(ρ) ρ^{1/2}` for `ρ/2 ≤ r ≤ 3ρ/2`. -/
private theorem min_rpow_le_far {r ρ : ℝ} (hρ : 0 < ρ) (hr1 : ρ / 2 ≤ r) (hr2 : r ≤ 3 / 2 * ρ) :
    min (r ^ (29 / 10 : ℝ)) (r ^ (-(1 / 16) : ℝ)) ≤
      4 * min (ρ ^ (2 : ℝ)) (ρ ^ (1 / 6 : ℝ)) * √ρ := by
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hr1
  rw [Real.sqrt_eq_rpow]
  rcases le_total ρ 1 with hρ1 | hρ1
  · rw [min_rpow_eq_of_le_one hρ hρ1]
    refine (min_le_left _ _).trans ?_
    have h1 : r ^ (29 / 10 : ℝ) ≤ (3 / 2 * ρ) ^ (29 / 10 : ℝ) :=
      Real.rpow_le_rpow hr.le hr2 (by norm_num)
    rw [Real.mul_rpow (by norm_num) hρ.le] at h1
    have h2 : (3 / 2 : ℝ) ^ (29 / 10 : ℝ) ≤ 4 :=
      calc (3 / 2 : ℝ) ^ (29 / 10 : ℝ) ≤ (3 / 2) ^ (3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ ≤ 4 := by norm_num
    have e : ρ ^ (29 / 10 : ℝ) = ρ ^ (2 : ℝ) * ρ ^ (1 / 2 : ℝ) * ρ ^ (2 / 5 : ℝ) := by
      rw [← Real.rpow_add hρ, ← Real.rpow_add hρ]; norm_num
    have h3 : ρ ^ (2 / 5 : ℝ) ≤ 1 := Real.rpow_le_one hρ.le hρ1 (by norm_num)
    have p : 0 ≤ ρ ^ (2 : ℝ) * ρ ^ (1 / 2 : ℝ) := by positivity
    have p' : 0 ≤ ρ ^ (29 / 10 : ℝ) := by positivity
    have h4 : ρ ^ (29 / 10 : ℝ) ≤ ρ ^ (2 : ℝ) * ρ ^ (1 / 2 : ℝ) := by
      rw [e]; exact mul_le_of_le_one_right p h3
    calc r ^ (29 / 10 : ℝ) ≤ (3 / 2) ^ (29 / 10 : ℝ) * ρ ^ (29 / 10 : ℝ) := h1
      _ ≤ 4 * ρ ^ (29 / 10 : ℝ) := by gcongr
      _ ≤ 4 * (ρ ^ (2 : ℝ) * ρ ^ (1 / 2 : ℝ)) := by gcongr
      _ = 4 * ρ ^ (2 : ℝ) * ρ ^ (1 / 2 : ℝ) := by ring
  · rw [min_rpow_eq_of_one_le hρ1]
    refine (min_le_right _ _).trans ?_
    have h1 : r ^ (-(1 / 16) : ℝ) ≤ (1 / 2) ^ (-(1 / 16) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by norm_num)
    have e : (1 / 2 : ℝ) ^ (-(1 / 16) : ℝ) = 2 ^ (1 / 16 : ℝ) := by
      rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.inv_rpow (by norm_num),
        Real.rpow_neg (by norm_num), inv_inv]
    have h2 : (2 : ℝ) ^ (1 / 16 : ℝ) ≤ 2 :=
      calc (2 : ℝ) ^ (1 / 16 : ℝ) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := by norm_num
    have h4 : 1 ≤ ρ ^ (1 / 6 : ℝ) := Real.one_le_rpow hρ1 (by norm_num)
    have h5 : 1 ≤ ρ ^ (1 / 2 : ℝ) := Real.one_le_rpow hρ1 (by norm_num)
    rw [e] at h1
    nlinarith

/-- The local bound on the closed quadrant inside the ball, with `h(ρ)`. -/
private theorem abs_sub_le_step (h : IsSource Ω M) {ρ : ℝ} (hρ : 0 < ρ) {u w : ℝ^2}
    (hu0 : 0 ≤ u 0) (hu1 : 0 ≤ u 1) (hw0 : 0 ≤ w 0) (hw1 : 0 ≤ w 1) (hu : ρ / 2 ≤ ‖u‖)
    (hu' : ‖u‖ ≤ 3 / 2 * ρ) (huw : ‖u - w‖ ≤ ρ / 4) :
    |Ω u - Ω w| ≤ 292500 * M * min (ρ ^ (2 : ℝ)) (ρ ^ (1 / 6 : ℝ)) * √‖u - w‖ := by
  have hM := h.nonneg
  refine (abs_sub_le_closedQuadrant h hu0 hu1 hw0 hw1 (by linarith)).trans ?_
  have := min_rpow_le_of_le (norm_nonneg u) hρ hu'
  have hs : 0 ≤ √‖u - w‖ := Real.sqrt_nonneg _
  calc 130000 * M * min (‖u‖ ^ (2 : ℝ)) (‖u‖ ^ (1 / 6 : ℝ)) * √‖u - w‖
      ≤ 130000 * M * (9 / 4 * min (ρ ^ (2 : ℝ)) (ρ ^ (1 / 6 : ℝ))) * √‖u - w‖ := by gcongr
    _ = 292500 * M * min (ρ ^ (2 : ℝ)) (ρ ^ (1 / 6 : ℝ)) * √‖u - w‖ := by ring

/-- The mixed case: `y₀ > 0 > z₀`, through the axis point of the segment. -/
private theorem abs_sub_le_mixed (h : IsSource Ω M) {x y z : ℝ^2} (hx : x ≠ 0)
    (hy0 : 0 < y 0) (hz0 : z 0 < 0) (hy1 : 0 ≤ y 1) (hz1 : 0 ≤ z 1) (hxy : ‖x - y‖ ≤ ‖x‖ / 2)
    (hxz : ‖x - z‖ ≤ ‖x‖ / 2) (hyz : ‖y - z‖ ≤ ‖x‖ / 4) :
    |Ω y - Ω z| ≤ 585000 * M * min (‖x‖ ^ (2 : ℝ)) (‖x‖ ^ (1 / 6 : ℝ)) * √‖y - z‖ := by
  have hρ : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hM := h.nonneg
  set s := y 0 / (y 0 - z 0) with hs
  have hd : 0 < y 0 - z 0 := by linarith
  have hs0 : 0 ≤ s := div_nonneg hy0.le hd.le
  have hs1 : s ≤ 1 := by rw [div_le_one hd]; linarith
  set p := y + s • (z - y)
  have hp0 : p 0 = 0 := by
    simp only [p, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hs]
    field_simp
    ring
  have hp1 : 0 ≤ p 1 := by
    simp only [p, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    nlinarith
  have hyp : ‖y - p‖ ≤ ‖y - z‖ := by
    have : y - p = s • (y - z) := by simp only [p]; module
    rw [this, norm_smul, Real.norm_of_nonneg hs0]
    exact mul_le_of_le_one_left (norm_nonneg _) hs1
  have hpz : ‖p - z‖ ≤ ‖y - z‖ := by
    have : p - z = (1 - s) • (y - z) := by simp only [p]; module
    rw [this, norm_smul, Real.norm_of_nonneg (by linarith)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have hxp : ‖x - p‖ ≤ ‖x‖ / 2 := by
    have : x - p = (1 - s) • (x - y) + s • (x - z) := by simp only [p]; module
    rw [this]
    calc ‖(1 - s) • (x - y) + s • (x - z)‖ ≤ (1 - s) * ‖x - y‖ + s * ‖x - z‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hs0]
      _ ≤ (1 - s) * (‖x‖ / 2) + s * (‖x‖ / 2) := by
          have : 0 ≤ 1 - s := by linarith
          gcongr
      _ = ‖x‖ / 2 := by ring
  have hnorm {a : ℝ^2} (ha : ‖x - a‖ ≤ ‖x‖ / 2) : ‖x‖ / 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 3 / 2 * ‖x‖ := by
    have h1 := norm_sub_norm_le x a
    have h2 := norm_le_norm_add_norm_sub' a x
    rw [norm_sub_rev a x] at h2
    constructor <;> linarith
  have hΩp : Ω p = 0 := eq_zero_of_apply_zero_eq_zero h.odd hp1 hp0
  have hz' : Ω z = -Ω (𝐑 0 z) := by rw [h.odd z hz1, neg_neg]
  have hRp : 𝐑 0 p = p := coordinateReflection_zero_eq_self hp0
  have hpRz : ‖p - 𝐑 0 z‖ = ‖p - z‖ := by
    conv_lhs => rw [← hRp]
    rw [← PDE.Common.coordinateReflection_sub, PDE.Common.norm_coordinateReflection]
  have h1 := abs_sub_le_step h hρ hy0.le hy1 hp0.ge hp1 (hnorm hxy).1 (hnorm hxy).2
    (hyp.trans hyz)
  have h2 := abs_sub_le_step h hρ (u := p) (w := 𝐑 0 z) hp0.ge hp1 (by simp [hz0.le])
    (by rwa [coordinateReflection_zero_apply_one]) (hnorm hxp).1 (hnorm hxp).2
    (by rw [hpRz]; exact hpz.trans hyz)
  rw [hpRz] at h2
  have hsq1 : √‖y - p‖ ≤ √‖y - z‖ := Real.sqrt_le_sqrt hyp
  have hsq2 : √‖p - z‖ ≤ √‖y - z‖ := Real.sqrt_le_sqrt hpz
  have hm : 0 ≤ 292500 * M * min (‖x‖ ^ (2 : ℝ)) (‖x‖ ^ (1 / 6 : ℝ)) := by positivity
  have hid : Ω y - Ω z = (Ω y - Ω p) - (Ω p - Ω (𝐑 0 z)) := by rw [hz', hΩp]; ring
  rw [hid]
  calc |(Ω y - Ω p) - (Ω p - Ω (𝐑 0 z))| ≤ |Ω y - Ω p| + |Ω p - Ω (𝐑 0 z)| := abs_sub _ _
    _ ≤ 292500 * M * min (‖x‖ ^ (2 : ℝ)) (‖x‖ ^ (1 / 6 : ℝ)) * √‖y - p‖ +
        292500 * M * min (‖x‖ ^ (2 : ℝ)) (‖x‖ ^ (1 / 6 : ℝ)) * √‖p - z‖ := add_le_add h1 h2
    _ ≤ 292500 * M * min (‖x‖ ^ (2 : ℝ)) (‖x‖ ^ (1 / 6 : ℝ)) * √‖y - z‖ +
        292500 * M * min (‖x‖ ^ (2 : ℝ)) (‖x‖ ^ (1 / 6 : ℝ)) * √‖y - z‖ := by gcongr
    _ = 585000 * M * min (‖x‖ ^ (2 : ℝ)) (‖x‖ ^ (1 / 6 : ℝ)) * √‖y - z‖ := by ring

/-- **The local Hölder bound of an `X₁` source** (`|y - z|^{1/2}` with the scale
`h(|x|) = min(|x|², |x|^{1/6})`): for `x ≠ 0` and `y, z` in the closed upper half-plane inside
`B(x, |x|/2)`, `|Ω(y) - Ω(z)| ≤ C M h(|x|) |y - z|^{1/2}`.

This is the Hölder hypothesis of the weighted Hessian estimates of Lemmas 6.11 and 6.12, with
the scale `h` that the weight `ψ₁` allows. Proof: for `|y - z| ≤ |x|/4` the bound on the closed
quadrant, applied directly, after the reflection in `x₀`, or on both sides of the axis; for
`|y - z| > |x|/4` the pointwise bound of `Ω` at `y` and at `z`. -/
theorem exists_abs_sub_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃Ω : ℝ^2 → ℝ⦄ ⦃M : ℝ⦄, IsSource Ω M →
    ∀ x : ℝ^2, x ≠ 0 → ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → ‖x - y‖ ≤ ‖x‖ / 2 →
      ‖x - z‖ ≤ ‖x‖ / 2 →
        |Ω y - Ω z| ≤ C * M * min (‖x‖ ^ (2 : ℝ)) (‖x‖ ^ (1 / 6 : ℝ)) * ‖y - z‖ ^ (1 / 2 : ℝ) := by
  refine ⟨585000, by norm_num, fun Ω M h x hx y z hy1 hz1 hxy hxz ↦ ?_⟩
  have hρ : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hM := h.nonneg
  rw [← Real.sqrt_eq_rpow]
  set H := min (‖x‖ ^ (2 : ℝ)) (‖x‖ ^ (1 / 6 : ℝ))
  have hH : 0 ≤ H := by positivity
  have hnorm {a : ℝ^2} (ha : ‖x - a‖ ≤ ‖x‖ / 2) : ‖x‖ / 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 3 / 2 * ‖x‖ := by
    have h1 := norm_sub_norm_le x a
    have h2 := norm_le_norm_add_norm_sub' a x
    rw [norm_sub_rev a x] at h2
    constructor <;> linarith
  have hs : 0 ≤ √‖y - z‖ := Real.sqrt_nonneg _
  by_cases hclose : ‖y - z‖ ≤ ‖x‖ / 4
  -- close pairs, both in the closed quadrant: the local bound there
  · by_cases hpos : 0 ≤ y 0 ∧ 0 ≤ z 0
    · refine (abs_sub_le_step h hρ hpos.1 hy1 hpos.2 hz1 (hnorm hxy).1 (hnorm hxy).2
        hclose).trans ?_
      gcongr; norm_num
    -- both with `x₀ ≤ 0`: reflect in `x₀` and use that `Ω` is odd
    by_cases hneg : y 0 ≤ 0 ∧ z 0 ≤ 0
    · have hRyz : ‖𝐑 0 y - 𝐑 0 z‖ = ‖y - z‖ := by
        rw [← PDE.Common.coordinateReflection_sub, PDE.Common.norm_coordinateReflection]
      have := abs_sub_le_step h hρ (u := 𝐑 0 y) (w := 𝐑 0 z) (by simp [hneg.1])
        (by rwa [coordinateReflection_zero_apply_one]) (by simp [hneg.2])
        (by rwa [coordinateReflection_zero_apply_one])
        (by rw [PDE.Common.norm_coordinateReflection]; exact (hnorm hxy).1)
        (by rw [PDE.Common.norm_coordinateReflection]; exact (hnorm hxy).2)
        (by rw [hRyz]; exact hclose)
      rw [h.odd y hy1, h.odd z hz1, hRyz, show -Ω y - -Ω z = -(Ω y - Ω z) by ring,
        abs_neg] at this
      refine this.trans ?_
      gcongr; norm_num
    -- on the two sides of the axis `x₀ = 0`: through the axis point of the segment
    rcases lt_or_ge 0 (y 0) with hy0 | hy0
    · have hz0 : z 0 < 0 := by
        by_contra hc; exact hpos ⟨hy0.le, not_lt.mp hc⟩
      exact abs_sub_le_mixed h hx hy0 hz0 hy1 hz1 hxy hxz hclose
    · have hz0 : 0 < z 0 := by
        by_contra hc; exact hneg ⟨hy0, not_lt.mp hc⟩
      have hy0' : y 0 < 0 := lt_of_le_of_ne hy0 fun h0 ↦ hpos ⟨h0.ge, hz0.le⟩
      have := abs_sub_le_mixed h hx hz0 hy0' hz1 hy1 hxz hxy (by rwa [norm_sub_rev])
      rwa [abs_sub_comm, norm_sub_rev] at this
  -- pairs with `|y - z| > |x|/4`: the pointwise bounds of `Ω(y)` and `Ω(z)`, since
  -- `|x|^{1/2} ≤ 2 |y - z|^{1/2}`
  · have hfar : ‖x‖ < 4 * ‖y - z‖ := by linarith [not_le.mp hclose]
    have hy := h.abs_le_min hy1
    have hz := h.abs_le_min hz1
    have fy := min_rpow_le_far hρ (hnorm hxy).1 (hnorm hxy).2
    have fz := min_rpow_le_far hρ (hnorm hxz).1 (hnorm hxz).2
    have hsq : √‖x‖ ≤ 2 * √‖y - z‖ := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt hfar.le
    calc |Ω y - Ω z| ≤ |Ω y| + |Ω z| := abs_sub _ _
      _ ≤ M * (4 * H * √‖x‖) + M * (4 * H * √‖x‖) := by
          gcongr
          · exact hy.trans (by gcongr)
          · exact hz.trans (by gcongr)
      _ ≤ M * (4 * H * (2 * √‖y - z‖)) + M * (4 * H * (2 * √‖y - z‖)) := by gcongr
      _ = 16 * M * H * √‖y - z‖ := by ring
      _ ≤ 585000 * M * H * √‖y - z‖ := by gcongr; norm_num

end Holder



/-! ### The decay class of (6.59) -/

section Weighted

/-- `min(r^a, r^{-1/16}) ≤ min(r^{1/2}, 1)` for `a ≥ 1/2`. -/
private theorem min_rpow_le_min_sqrt {a r : ℝ} (ha : 1 / 2 ≤ a) (hr : 0 ≤ r) :
    min (r ^ a) (r ^ (-(1 / 16) : ℝ)) ≤ min (√r) 1 := by
  rw [Real.sqrt_eq_rpow]
  rcases le_total r 1 with hr1 | hr1
  · refine (min_le_left _ _).trans (le_min ?_ ?_)
    · exact Real.rpow_le_rpow_of_exponent_ge' hr hr1 (by norm_num) ha
    · exact Real.rpow_le_one hr hr1 (by linarith)
  · refine (min_le_right _ _).trans (le_min ?_ ?_)
    · exact (Real.rpow_le_one_of_one_le_of_nonpos hr1 (by norm_num)).trans
        (Real.one_le_rpow hr1 (by norm_num))
    · exact Real.rpow_le_one_of_one_le_of_nonpos hr1 (by norm_num)

/-- `min(r^a, r^{-1/16}) ≤ 2 (1 + r)^{-1/16}` for `a ≥ 0`. -/
private theorem min_rpow_le_two_mul {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    min (r ^ a) (r ^ (-(1 / 16) : ℝ)) ≤ 2 * (1 + r) ^ (-(1 / 16) : ℝ) := by
  have h2 : (1 / 2 : ℝ) ≤ 2 ^ (-(1 / 16) : ℝ) := by
    calc (1 / 2 : ℝ) = 2 ^ (-1 : ℝ) := by norm_num
      _ ≤ 2 ^ (-(1 / 16) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rcases le_total r 1 with hr1 | hr1
  · refine (min_le_left _ _).trans ?_
    have h1 : r ^ a ≤ 1 := Real.rpow_le_one hr hr1 ha
    have h3 : (2 : ℝ) ^ (-(1 / 16) : ℝ) ≤ (1 + r) ^ (-(1 / 16) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    linarith
  · refine (min_le_right _ _).trans ?_
    have hr0 : 0 < r := by linarith
    have h3 : (2 * r) ^ (-(1 / 16) : ℝ) ≤ (1 + r) ^ (-(1 / 16) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    rw [Real.mul_rpow (by norm_num) hr0.le] at h3
    have p : 0 ≤ r ^ (-(1 / 16) : ℝ) := by positivity
    nlinarith

/-- `|(1 + s)^{-1/6} - (1 + t)^{-1/6}| ≤ |s - t|` for `s, t ≥ 0`. -/
private theorem abs_one_add_rpow_neg_sub_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |(1 + s) ^ (-(1 / 6) : ℝ) - (1 + t) ^ (-(1 / 6) : ℝ)| ≤ |s - t| := by
  have hder : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt (fun u : ℝ ↦ (1 + u) ^ (-(1 / 6) : ℝ))
      (1 * (-(1 / 6)) * (1 + u) ^ (-(1 / 6) - 1 : ℝ)) (Ici 0) u := fun u hu ↦
    (((hasDerivAt_id u).const_add 1).rpow_const (Or.inl (by
      simp only [id]; linarith [mem_Ici.mp hu]))).hasDerivWithinAt
  have hbd : ∀ u ∈ Ici (0 : ℝ), ‖1 * (-(1 / 6)) * (1 + u) ^ (-(1 / 6) - 1 : ℝ)‖ ≤ 1 := by
    intro u hu
    have h1 : 1 ≤ 1 + u := by linarith [mem_Ici.mp hu]
    have h2 : (1 + u) ^ (-(1 / 6) - 1 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
    have h3 : 0 ≤ (1 + u) ^ (-(1 / 6) - 1 : ℝ) := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h3]
    norm_num
    linarith
  have := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd
    (mem_Ici.mpr ht) (mem_Ici.mpr hs)
  simpa [Real.norm_eq_abs] using this

/-- **Patching the local and pointwise bounds** into the global Hölder bound of
`(1 + |y|)^{-1/6} f`. -/
private theorem abs_weight_mul_sub_le {f : ℝ^2 → ℝ} {A K : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hsize : ∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ A * min (√‖y‖) 1)
    (hloc : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → y ≠ 0 → 2 * ‖y - z‖ ≤ ‖y‖ →
      (1 + ‖y‖) ^ (-(1 / 6) : ℝ) * |f y - f z| ≤ K * √‖y - z‖)
    {y z : ℝ^2} (hy : 0 ≤ y 1) (hz : 0 ≤ z 1) :
    |(1 + ‖y‖) ^ (-(1 / 6) : ℝ) * f y - (1 + ‖z‖) ^ (-(1 / 6) : ℝ) * f z| ≤
      (K + 4 * A) * √‖y - z‖ := by
  set a := (1 + ‖y‖) ^ (-(1 / 6) : ℝ)
  set b := (1 + ‖z‖) ^ (-(1 / 6) : ℝ)
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have ha1 : a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y])
    (by norm_num)
  have hb1 : b ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg z])
    (by norm_num)
  have hs : 0 ≤ √‖y - z‖ := Real.sqrt_nonneg _
  have hfz : |f z| ≤ A := (hsize z hz).trans (mul_le_of_le_one_right hA (min_le_right _ _))
  by_cases hc : y ≠ 0 ∧ 2 * ‖y - z‖ ≤ ‖y‖
  · have hab : |a - b| ≤ √‖y - z‖ := by
      have h1 : |a - b| ≤ ‖y - z‖ :=
        (abs_one_add_rpow_neg_sub_le (norm_nonneg y) (norm_nonneg z)).trans
          (abs_norm_sub_norm_le y z)
      have h2 : |a - b| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      rcases le_total ‖y - z‖ 1 with h3 | h3
      · exact h1.trans (Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg (y - z)]))
      · exact h2.trans (Real.one_le_sqrt.mpr h3)
    have hid : a * f y - b * f z = a * (f y - f z) + (a - b) * f z := by ring
    rw [hid]
    calc |a * (f y - f z) + (a - b) * f z| ≤ a * |f y - f z| + |a - b| * |f z| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg ha0]
      _ ≤ K * √‖y - z‖ + √‖y - z‖ * A :=
          add_le_add (hloc y z hy hz hc.1 hc.2) (mul_le_mul hab hfz (abs_nonneg _) hs)
      _ ≤ (K + 4 * A) * √‖y - z‖ := by nlinarith
  · have hyz : ‖y‖ ≤ 2 * ‖y - z‖ := by
      by_cases hy0 : y = 0
      · rw [hy0, norm_zero]; positivity
      · exact le_of_lt (not_le.mp fun h ↦ hc ⟨hy0, h⟩)
    have hz3 : ‖z‖ ≤ 3 * ‖y - z‖ := by
      have := norm_le_norm_add_norm_sub' z y
      rw [norm_sub_rev z y] at this
      linarith
    have h2 : √‖y‖ ≤ 2 * √‖y - z‖ := by
      calc √‖y‖ ≤ √(4 * ‖y - z‖) := Real.sqrt_le_sqrt (by linarith [norm_nonneg (y - z)])
        _ = 2 * √‖y - z‖ := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
    have h3 : √‖z‖ ≤ 2 * √‖y - z‖ := by
      calc √‖z‖ ≤ √(4 * ‖y - z‖) := Real.sqrt_le_sqrt (by linarith [norm_nonneg (y - z)])
        _ = 2 * √‖y - z‖ := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
    have hfy : |f y| ≤ A * √‖y‖ := (hsize y hy).trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hA)
    have hfz' : |f z| ≤ A * √‖z‖ := (hsize z hz).trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hA)
    calc |a * f y - b * f z| ≤ a * |f y| + b * |f z| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg hb0]
      _ ≤ 1 * (A * (2 * √‖y - z‖)) + 1 * (A * (2 * √‖y - z‖)) := by
          gcongr
          · exact hfy.trans (by gcongr)
          · exact hfz'.trans (by gcongr)
      _ ≤ (K + 4 * A) * √‖y - z‖ := by nlinarith

/-- `(1 + r)^{-1/6} h(r) ≤ 1`. -/
private theorem one_add_rpow_neg_mul_min_le {r : ℝ} (hr : 0 ≤ r) :
    (1 + r) ^ (-(1 / 6) : ℝ) * min (r ^ (2 : ℝ)) (r ^ (1 / 6 : ℝ)) ≤ 1 := by
  have h1 : (1 + r) ^ (-(1 / 6) : ℝ) * (1 + r) ^ (1 / 6 : ℝ) = 1 := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have h2 : r ^ (1 / 6 : ℝ) ≤ (1 + r) ^ (1 / 6 : ℝ) := Real.rpow_le_rpow hr (by linarith)
    (by norm_num)
  have p : 0 ≤ (1 + r) ^ (-(1 / 6) : ℝ) := by positivity
  calc (1 + r) ^ (-(1 / 6) : ℝ) * min (r ^ (2 : ℝ)) (r ^ (1 / 6 : ℝ))
      ≤ (1 + r) ^ (-(1 / 6) : ℝ) * (1 + r) ^ (1 / 6 : ℝ) := by
        gcongr; exact (min_le_right _ _).trans h2
    _ = 1 := h1

/-- **`X₁` sources are in the class of (6.59)**, with decay exponent `1/16`, weight exponent
`p = 1/6` and Hölder exponent `1/2`: `|Ω(y)| ≤ C M (1 + |y|)^{-1/16}` and
`(1 + |y|)^{-1/6} Ω` is globally `1/2`-Hölder with constant `C M` on the closed upper half-plane. -/
theorem exists_weighted : ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃Ω : ℝ^2 → ℝ⦄ ⦃M : ℝ⦄, IsSource Ω M →
    (∀ y : ℝ^2, 0 ≤ y 1 → |Ω y| ≤ C * M * (1 + ‖y‖) ^ (-(1 / 16) : ℝ)) ∧
    ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
      |(1 + ‖y‖) ^ (-(1 / 6) : ℝ) * Ω y - (1 + ‖z‖) ^ (-(1 / 6) : ℝ) * Ω z| ≤
        C * M * ‖y - z‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨C₀, hC₀, H⟩ := exists_abs_sub_le
  refine ⟨C₀ + 4, by linarith, fun Ω M h ↦ ⟨fun y hy ↦ ?_, fun y z hy hz ↦ ?_⟩⟩
  · have hM := h.nonneg
    refine (h.abs_le_min hy).trans ?_
    calc M * min (‖y‖ ^ (29 / 10 : ℝ)) (‖y‖ ^ (-(1 / 16) : ℝ))
        ≤ M * (2 * (1 + ‖y‖) ^ (-(1 / 16) : ℝ)) :=
          mul_le_mul_of_nonneg_left (min_rpow_le_two_mul (by norm_num) (norm_nonneg y)) hM
      _ ≤ (C₀ + 4) * M * (1 + ‖y‖) ^ (-(1 / 16) : ℝ) := by
          have : 0 ≤ (1 + ‖y‖) ^ (-(1 / 16) : ℝ) := by positivity
          nlinarith [mul_nonneg (mul_nonneg hC₀ hM) this, mul_nonneg hM this]
  · have hM := h.nonneg
    rw [← Real.sqrt_eq_rpow]
    have hsize : ∀ w : ℝ^2, 0 ≤ w 1 → |Ω w| ≤ M * min (√‖w‖) 1 := fun w hw ↦
      (h.abs_le_min hw).trans (mul_le_mul_of_nonneg_left
        (min_rpow_le_min_sqrt (by norm_num) (norm_nonneg w)) hM)
    have hloc : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → y ≠ 0 → 2 * ‖y - z‖ ≤ ‖y‖ →
        (1 + ‖y‖) ^ (-(1 / 6) : ℝ) * |Ω y - Ω z| ≤ C₀ * M * √‖y - z‖ := by
      intro y z hy hz hy0 hyz
      have h1 := H h y hy0 y z hy hz (by simp only [sub_self, norm_zero]; positivity)
        (by linarith)
      rw [← Real.sqrt_eq_rpow] at h1
      have h2 := one_add_rpow_neg_mul_min_le (norm_nonneg y)
      have p : 0 ≤ (1 + ‖y‖) ^ (-(1 / 6) : ℝ) := by positivity
      have q : 0 ≤ C₀ * M * √‖y - z‖ := by positivity
      calc (1 + ‖y‖) ^ (-(1 / 6) : ℝ) * |Ω y - Ω z|
          ≤ (1 + ‖y‖) ^ (-(1 / 6) : ℝ) *
              (C₀ * M * min (‖y‖ ^ (2 : ℝ)) (‖y‖ ^ (1 / 6 : ℝ)) * √‖y - z‖) := by gcongr
        _ = C₀ * M * √‖y - z‖ *
              ((1 + ‖y‖) ^ (-(1 / 6) : ℝ) * min (‖y‖ ^ (2 : ℝ)) (‖y‖ ^ (1 / 6 : ℝ))) := by ring
        _ ≤ C₀ * M * √‖y - z‖ * 1 := by gcongr
        _ = C₀ * M * √‖y - z‖ := by ring
    have := abs_weight_mul_sub_le hM (by positivity) hsize hloc hy hz
    calc _ ≤ (C₀ * M + 4 * M) * √‖y - z‖ := this
      _ = (C₀ + 4) * M * √‖y - z‖ := by ring

/-- **`X₁` sources are Hölder vorticities** of exponent `1/2`. -/
theorem IsSource.isHolderVorticity {Ω : ℝ^2 → ℝ} {M : ℝ} (h : IsSource Ω M) :
    IncompressibleFlow.IsHolderVorticity (1 / 2) Ω := by
  obtain ⟨C, -, H⟩ := exists_weighted
  obtain ⟨hS, hH⟩ := H h
  exact IncompressibleFlow.isHolderVorticity_of_weighted (M := C * M) (b := 1 / 16)
    (p := 1 / 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.odd hS hH

/-- `|1/a² - 1/b²| ≤ 10 |a - b| a^{-3}` for `a/2 ≤ b ≤ 3a/2`. -/
private theorem abs_inv_sq_sub_inv_sq_le {a b : ℝ} (ha : 0 < a) (hb1 : a / 2 ≤ b)
    (hb2 : b ≤ 3 / 2 * a) : |1 / a ^ 2 - 1 / b ^ 2| ≤ 10 * |a - b| * a ^ (-3 : ℝ) := by
  have hb : 0 < b := by linarith
  have e : 1 / a ^ 2 - 1 / b ^ 2 = (b ^ 2 - a ^ 2) / (a ^ 2 * b ^ 2) := by field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < a ^ 2 * b ^ 2), Real.rpow_neg ha.le,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    div_le_iff₀ (by positivity)]
  have hnum : |b ^ 2 - a ^ 2| ≤ |a - b| * (5 / 2 * a) := by
    rw [show b ^ 2 - a ^ 2 = (b - a) * (b + a) by ring, abs_mul, abs_sub_comm,
      abs_of_pos (by linarith : 0 < b + a)]
    gcongr; linarith
  have hb2' : a ^ 2 / 4 ≤ b ^ 2 := by nlinarith
  have e2 : 10 * |a - b| * (a ^ 3)⁻¹ * (a ^ 2 * (a ^ 2 / 4)) = |a - b| * (5 / 2 * a) := by
    field_simp; ring
  have p : 0 ≤ 10 * |a - b| * (a ^ 3)⁻¹ := by positivity
  calc |b ^ 2 - a ^ 2| ≤ |a - b| * (5 / 2 * a) := hnum
    _ = 10 * |a - b| * (a ^ 3)⁻¹ * (a ^ 2 * (a ^ 2 / 4)) := e2.symm
    _ ≤ 10 * |a - b| * (a ^ 3)⁻¹ * (a ^ 2 * b ^ 2) := by gcongr

/-- **The weaker norm of (6.61a)**: for `f` continuous on the closed upper half-plane and odd in
`x₀` with `‖|x|²/(1 + |x|²) f‖_{X₁} ≤ M`, `f` lies in the class of (6.59) with decay exponent
`1/16`, weight exponent `p = 1/6` and Hölder exponent `1/2`. The weight `ψ₁ |x|²/(1 + |x|²)` is
nonsingular at the origin; near it `f` is only bounded by `|x|^{9/10}`. -/
theorem exists_weighted_of_mul : ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃f : ℝ^2 → ℝ⦄ ⦃M : ℝ⦄, 0 ≤ M →
    ContinuousOn f {y | 0 ≤ y 1} → (∀ y, 0 ≤ y 1 → f (𝐑 0 y) = -f y) →
    sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * f x) ≤ ENNReal.ofReal M →
    (∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ C * M * (1 + ‖y‖) ^ (-(1 / 16) : ℝ)) ∧
    ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
      |(1 + ‖y‖) ^ (-(1 / 6) : ℝ) * f y - (1 + ‖z‖) ^ (-(1 / 6) : ℝ) * f z| ≤
        C * M * ‖y - z‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨C₀, hC₀, H⟩ := exists_abs_sub_le
  refine ⟨2 * C₀ + 1288, by linarith, fun f M hM hf hodd hnorm ↦ ?_⟩
  set g : ℝ^2 → ℝ := fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * f x
  have hw : Continuous fun x : ℝ^2 ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) :=
    (continuous_norm.pow 2).div (continuous_const.add (continuous_norm.pow 2))
      fun x ↦ by positivity
  have hg : IsSource g M :=
    { nonneg := hM
      continuousOn := hw.continuousOn.mul hf
      odd := fun y hy ↦ by
        simp only [g, PDE.Common.norm_coordinateReflection, hodd y hy, mul_neg]
      norm_le := hnorm }
  have hfg {y : ℝ^2} (hy : y ≠ 0) : f y = g y * ((1 + ‖y‖ ^ 2) / ‖y‖ ^ 2) := by
    have : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    simp only [g]
    field_simp
  -- the pointwise bound
  have hfy : ∀ y : ℝ^2, 0 ≤ y 1 →
      |f y| ≤ 2 * M * min (‖y‖ ^ (9 / 10 : ℝ)) (‖y‖ ^ (-(1 / 16) : ℝ)) := by
    intro y hy
    by_cases hy0 : y = 0
    · rw [hy0, eq_zero_of_apply_zero_eq_zero hodd le_rfl (by simp), abs_zero]
      positivity
    have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hgy := hg.abs_le_min hy
    rw [hfg hy0, abs_mul, abs_of_pos (by positivity : 0 < (1 + ‖y‖ ^ 2) / ‖y‖ ^ 2)]
    have hr2 : (‖y‖ ^ (2 : ℝ)) = ‖y‖ ^ 2 := Real.rpow_two _
    rcases le_total ‖y‖ 1 with hr1 | hr1
    · have hmin : min (‖y‖ ^ (9 / 10 : ℝ)) (‖y‖ ^ (-(1 / 16) : ℝ)) = ‖y‖ ^ (9 / 10 : ℝ) :=
        min_eq_left ((Real.rpow_le_one hr.le hr1 (by norm_num)).trans
          (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1 (by norm_num)))
      rw [hmin]
      have e : ‖y‖ ^ (29 / 10 : ℝ) = ‖y‖ ^ (9 / 10 : ℝ) * ‖y‖ ^ 2 := by
        rw [← hr2, ← Real.rpow_add hr]; norm_num
      have hgy' : |g y| ≤ M * (‖y‖ ^ (9 / 10 : ℝ) * ‖y‖ ^ 2) := by
        rw [← e]; exact hgy.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hM)
      have p : 0 ≤ (1 + ‖y‖ ^ 2) / ‖y‖ ^ 2 := by positivity
      calc |g y| * ((1 + ‖y‖ ^ 2) / ‖y‖ ^ 2)
          ≤ M * (‖y‖ ^ (9 / 10 : ℝ) * ‖y‖ ^ 2) * ((1 + ‖y‖ ^ 2) / ‖y‖ ^ 2) := by gcongr
        _ = M * ‖y‖ ^ (9 / 10 : ℝ) * (1 + ‖y‖ ^ 2) := by field_simp
        _ ≤ M * ‖y‖ ^ (9 / 10 : ℝ) * 2 := by
            have : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
            gcongr; linarith
        _ = 2 * M * ‖y‖ ^ (9 / 10 : ℝ) := by ring
    · have hmin : min (‖y‖ ^ (9 / 10 : ℝ)) (‖y‖ ^ (-(1 / 16) : ℝ)) = ‖y‖ ^ (-(1 / 16) : ℝ) :=
        min_eq_right ((Real.rpow_le_one_of_one_le_of_nonpos hr1 (by norm_num)).trans
          (Real.one_le_rpow hr1 (by norm_num)))
      rw [hmin]
      have hgy' : |g y| ≤ M * ‖y‖ ^ (-(1 / 16) : ℝ) :=
        hgy.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hM)
      have hq : (1 + ‖y‖ ^ 2) / ‖y‖ ^ 2 ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have p : 0 ≤ M * ‖y‖ ^ (-(1 / 16) : ℝ) := by positivity
      calc |g y| * ((1 + ‖y‖ ^ 2) / ‖y‖ ^ 2) ≤ M * ‖y‖ ^ (-(1 / 16) : ℝ) * 2 := by gcongr
        _ = 2 * M * ‖y‖ ^ (-(1 / 16) : ℝ) := by ring
  refine ⟨fun y hy ↦ ?_, fun y z hy hz ↦ ?_⟩
  · refine (hfy y hy).trans ?_
    have := min_rpow_le_two_mul (a := 9 / 10) (by norm_num) (norm_nonneg y)
    have p : 0 ≤ (1 + ‖y‖) ^ (-(1 / 16) : ℝ) := by positivity
    nlinarith [mul_nonneg (mul_nonneg hC₀ hM) p, mul_nonneg hM p]
  · rw [← Real.sqrt_eq_rpow]
    have hsize : ∀ w : ℝ^2, 0 ≤ w 1 → |f w| ≤ 2 * M * min (√‖w‖) 1 := fun w hw ↦
      (hfy w hw).trans (mul_le_mul_of_nonneg_left
        (min_rpow_le_min_sqrt (by norm_num) (norm_nonneg w)) (by positivity))
    have hloc : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → y ≠ 0 → 2 * ‖y - z‖ ≤ ‖y‖ →
        (1 + ‖y‖) ^ (-(1 / 6) : ℝ) * |f y - f z| ≤ (2 * C₀ * M + 1280 * M) * √‖y - z‖ := by
      intro y z hy hz hy0 hyz
      have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hz1 : ‖y‖ / 2 ≤ ‖z‖ := by
        have := norm_sub_norm_le y z
        linarith
      have hz2 : ‖z‖ ≤ 3 / 2 * ‖y‖ := by
        have := norm_le_norm_add_norm_sub' z y
        rw [norm_sub_rev z y] at this
        linarith
      have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hz1)
      set uy := (1 + ‖y‖ ^ 2) / ‖y‖ ^ 2
      set uz := (1 + ‖z‖ ^ 2) / ‖z‖ ^ 2
      have hid : f y - f z = (g y - g z) * uy + g z * (uy - uz) := by
        rw [hfg hy0, hfg hz0]; ring
      have hu : uy - uz = 1 / ‖y‖ ^ 2 - 1 / ‖z‖ ^ 2 := by
        have : ‖y‖ ≠ 0 := hr.ne'
        have : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
        simp only [uy, uz]
        field_simp
        ring
      have hdu := abs_inv_sq_sub_inv_sq_le hr hz1 hz2
      rw [← hu] at hdu
      have hab : |‖y‖ - ‖z‖| ≤ ‖y - z‖ := abs_norm_sub_norm_le y z
      have h1 := H hg y hy0 y z hy hz (by simp only [sub_self, norm_zero]; positivity)
        (by linarith)
      rw [← Real.sqrt_eq_rpow] at h1
      have hP := abs_mul_rpow_le hg hy0 hz (by linarith) (by linarith)
      set a := (1 + ‖y‖) ^ (-(1 / 6) : ℝ)
      have ha0 : 0 ≤ a := by positivity
      have ha1 : a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y])
        (by norm_num)
      have hs : 0 ≤ √‖y - z‖ := Real.sqrt_nonneg _
      have huy0 : 0 ≤ uy := by positivity
      -- the factor `a h(|y|) u(|y|) ≤ 2`
      have hfac : a * min (‖y‖ ^ (2 : ℝ)) (‖y‖ ^ (1 / 6 : ℝ)) * uy ≤ 2 := by
        rcases le_total ‖y‖ 1 with hr1 | hr1
        · rw [min_rpow_eq_of_le_one hr hr1, Real.rpow_two]
          have : ‖y‖ ^ 2 * uy = 1 + ‖y‖ ^ 2 := by simp only [uy]; field_simp
          have h2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
          calc a * ‖y‖ ^ 2 * uy = a * (1 + ‖y‖ ^ 2) := by rw [mul_assoc, this]
            _ ≤ 1 * 2 := by gcongr; linarith
            _ = 2 := by ring
        · have hq : uy ≤ 2 := by
            simp only [uy]; rw [div_le_iff₀ (by positivity)]; nlinarith
          have := one_add_rpow_neg_mul_min_le (norm_nonneg y)
          have p : 0 ≤ a * min (‖y‖ ^ (2 : ℝ)) (‖y‖ ^ (1 / 6 : ℝ)) := by positivity
          calc a * min (‖y‖ ^ (2 : ℝ)) (‖y‖ ^ (1 / 6 : ℝ)) * uy ≤ 1 * 2 := by gcongr
            _ = 2 := by ring
      have hd : ‖y - z‖ ≤ √‖y - z‖ * √‖y‖ := by
        rw [← Real.sqrt_mul (norm_nonneg _)]
        refine Real.le_sqrt_of_sq_le ?_
        nlinarith [norm_nonneg (y - z)]
      have hA : 0 ≤ ‖y‖ ^ (-3 : ℝ) := by positivity
      have hB : 0 ≤ ‖y‖ ^ (-(7 / 6) : ℝ) := by positivity
      rw [hid]
      calc a * |(g y - g z) * uy + g z * (uy - uz)|
          ≤ a * (|g y - g z| * uy) + |g z| * |uy - uz| := by
            have k1 := mul_le_mul_of_nonneg_left
              (abs_add_le ((g y - g z) * uy) (g z * (uy - uz))) ha0
            rw [abs_mul, abs_mul, abs_of_nonneg huy0] at k1
            have k2 : a * (|g z| * |uy - uz|) ≤ |g z| * |uy - uz| :=
              mul_le_of_le_one_left (by positivity) ha1
            linarith [mul_add a (|g y - g z| * uy) (|g z| * |uy - uz|)]
        _ ≤ a * (C₀ * M * min (‖y‖ ^ (2 : ℝ)) (‖y‖ ^ (1 / 6 : ℝ)) * √‖y - z‖ * uy) +
            |g z| * (10 * ‖y - z‖ * ‖y‖ ^ (-3 : ℝ)) := by
            gcongr
            exact hdu.trans (by gcongr)
        _ = C₀ * M * √‖y - z‖ * (a * min (‖y‖ ^ (2 : ℝ)) (‖y‖ ^ (1 / 6 : ℝ)) * uy) +
            10 * ‖y - z‖ * (|g z| * ‖y‖ ^ (-3 : ℝ)) := by ring
        _ ≤ C₀ * M * √‖y - z‖ * 2 +
            10 * (√‖y - z‖ * √‖y‖) * (|g z| * (‖y‖ ^ (-3 : ℝ) + ‖y‖ ^ (-(7 / 6) : ℝ))) := by
            gcongr; linarith
        _ = 2 * C₀ * M * √‖y - z‖ + 10 * √‖y - z‖ *
            (|g z| * (‖y‖ ^ (-3 : ℝ) + ‖y‖ ^ (-(7 / 6) : ℝ)) * √‖y‖) := by ring
        _ ≤ 2 * C₀ * M * √‖y - z‖ + 10 * √‖y - z‖ * (128 * M) := by gcongr
        _ = (2 * C₀ * M + 1280 * M) * √‖y - z‖ := by ring
    have := abs_weight_mul_sub_le (by positivity) (by positivity) hsize hloc hy hz
    calc _ ≤ (2 * C₀ * M + 1280 * M + 4 * (2 * M)) * √‖y - z‖ := this
      _ = (2 * C₀ + 1288) * M * √‖y - z‖ := by ring

/-- **Sources of the weighted class of (6.61a) are Hölder vorticities** of exponent `1/2`: for `f`
continuous on the closed upper half-plane, odd in `x₀`, with `‖|x|²/(1 + |x|²) f‖_{X₁} ≤ M`. -/
theorem isHolderVorticity_of_mul {f : ℝ^2 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ContinuousOn f {y | 0 ≤ y 1}) (hodd : ∀ y, 0 ≤ y 1 → f (𝐑 0 y) = -f y)
    (hn : sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * f x) ≤ ENNReal.ofReal M) :
    IncompressibleFlow.IsHolderVorticity (1 / 2) f := by
  obtain ⟨C, -, H⟩ := exists_weighted_of_mul
  obtain ⟨hS, hH⟩ := H hM hf hodd hn
  exact IncompressibleFlow.isHolderVorticity_of_weighted (M := C * M) (b := 1 / 16)
    (p := 1 / 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hodd hS hH

end Weighted

end Euler.BoundaryBlowup
