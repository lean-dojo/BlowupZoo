/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.InnerComparisons
public import EulerBlowup.Boundary.Stability.FiniteRankVorticity
public import PDE.Analysis.Calculus.AxisFoot

/-!
# Axis bounds from Hölder bounds at the foot of the axis

## Motivation

The energy has an axis term `√2 ‖ω₁ φ₄‖` whose weight `φ₄ = ψ₁ |x₀|^{-1/2}` is singular on the
axis `x₀ = 0`, while the comparisons of the Euler terms with the Boussinesq terms are stated in
the norms `Xᵢ`. Does a bound in `X₁` give the bound with the axis weight, although the norm
`X₁` does not contain it? (step 4 of the Euler outline; questions `bb-steps` and `bb-euler`)

## The idea

The axis term `√2 ‖ω₁ φ₄‖`, `φ₄ = ψ₁ |x₀|^{-1/2}`, of `E₁` (Part I (5.25)) and the axis forms of
the comparisons of Chen and Hou, Part I, Section 6.4 are sup bounds with a weight singular on the
axis `x₀ = 0`. For a point `x` of the quadrant let `(0, x₁)` be its foot on the axis and
`z_s = (s, x₁)`, `0 < s < x₀`, the points of the horizontal segment between them, which lie in
the quadrant. If a function tends to `0` at the foot from the quadrant, a Hölder bound against
the points `z_s` becomes, as `s → 0`, a bound at `x` with the factor `x₀^{1/2}`. With the gap
weight `g₁(h, 0) = |h|^{-1/2}` the weighted Hölder seminorm of `X₁` (Part I (6.76)) gives the
axis weight, and the decaying weight `φ₁ ≥ |x₀|^{-1/2} |x|^{-12/5}` of `X₁` gives the zero limit
at the foot. So a bound in `X₁` implies the bound with `φ₄`, with the same constant, without any
regularity or parity at the axis.

The same passage to the foot works away from the origin with the weighted two-point bound of
(6.62b) in the place of the seminorm of `X₁`, for a function that is continuous at the foot and
vanishes there (`abs_mul_axisWeight_le_of_far`).

## Main results

* `IsComponentBounded.abs_mul_axisWeight_le`: `|f(x)| φ₄(x) ≤ K` on the quadrant for `f` bounded
  by `K` in `X₁` (all functions, all `ν`).
* `tendsto_axis_of_abs_mul_decayWeight_le`: `|f| φ₁ ≤ K` on the quadrant forces `f → 0` at the
  axis from the quadrant (all functions; `PDE.Analysis.abs_le_of_tendsto_axis_foot` then passes
  the Hölder bound to the limit).
* `rpow_mul_rpow_le_decayWeight_zero`: `|x₀|^{-1/2} |x|^{-12/5} ≤ φ₁` (all points).
* `abs_mul_axisWeight_le_of_far`: `|x₀|^{-1/2} ψ₁ |d| ≤ max(2A, A')` at `|x| ≥ 2` from a one-point
  bound `A` and the weighted two-point bound `A'` of (6.62b) away from the origin, for `d`
  continuous at the foot and vanishing there (all functions).
* `residualAxis_of_residual`, `couplingAxis_of_coupling`, `finiteRankAxis_of_finiteRank`: the
  axis bounds of the active bound of `ω₁ φ₄` (`InnerComparisons.isActiveBound_axis`) from the
  fields `residual`, `coupling` and `finiteRank` of `InnerComparisons`, with the same `K`, `ν₁`
  and `γ` (all profiles, data, cutoffs and histories; each statement is an implication between
  two families of bounds).

## Relations

`IsComponentBounded`, the compared objects `jetCorrected`, `eulerCoupling`, `planarCoupling` and
the times `SplitHistory.IsComparisonTime`, `SplitHistory.IsBootstrapTime` are defined in
`InnerComparisons.lean`. The passage to the foot is `PDE.Analysis.abs_le_of_tendsto_axis_foot`
with `PDE.Analysis.axis_segment_mem`, of PDEAtlas. The value `g₁(h, 0) = h^{-1/2}` of the gap
weight is `holderGap_zero_smul_single_zero` (`FiniteRankVorticity.lean`), and `ψ₁ ≤ 2` outside
the unit disc is `holderWeight_zero_le_two` (`Velocity/RescaledVelocityHolder.lean`).

`InnerComparisons.isActiveBound_axis` (`OnePointBounds.lean`) uses the three axis forms for the
axis component of the energy. `ModeRangeBounds.lean` uses
`IsComponentBounded.abs_mul_axisWeight_le` for the initial mismatch of the modes,
`exists_farXiProfileComparison` (`FarXiProfileComparison.lean`) uses
`abs_mul_axisWeight_le_of_far`, and `exists_axisWeight_le_mul_decayWeight`
(`FiniteRankVelocityComparison.lean`) uses `rpow_mul_rpow_le_decayWeight_zero`. The three axis
forms are corollaries of `IsComponentBounded.abs_mul_axisWeight_le` at the vorticity component.
No other module uses `tendsto_axis_of_abs_mul_decayWeight_le`.

## What stays open

The bounds in the norms `Xᵢ` are hypotheses of the three axis forms. They are the fields
`residual`, `coupling` and `finiteRank` of `InnerComparisons`, which `exists_innerComparisons`
(`InnerInputs.lean`) proves from `P.Spec`, the bundle and the vorticity budgets of the modes.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (5.25), (6.76), Section 6.4.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup PDE.Analysis
open scoped Topology

set_option linter.missingDocs true

/-- **The singular part of `φ₁`**: `|x₀|^{-1/2} |x|^{-12/5} ≤ φ₁(x)`. -/
theorem rpow_mul_rpow_le_decayWeight_zero (x : ℝ^2) :
    |x 0| ^ (-(1 / 2) : ℝ) * ‖x‖ ^ (-(12 / 5) : ℝ) ≤ decayWeight 0 x := by
  simp only [decayWeight, Fin.sum_univ_three, Fin.sum_univ_two, decayCoeff, decayExponent]
  simp only [Fin.isValue, Matrix.cons_val_zero]
  norm_num
  have h1 : 0 ≤ ‖x‖ ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
  have h2 : 0 ≤ |x 0| ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
  have h3 : 0 ≤ ‖x‖ ^ (-(1 / 6) : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
  nlinarith [mul_nonneg h2 h1]

/-- **A function bounded in `X₁` has zero trace on the axis from the quadrant**: if `|f| φ₁ ≤ K`
on the quadrant, then `|f(y)| ≤ K |y₀|^{1/2} |y|^{12/5}` there, so `f` tends to `0` at every point
`(0, x₁)` from the quadrant. The values of `f` on the axis are not constrained. -/
theorem tendsto_axis_of_abs_mul_decayWeight_le {f : ℝ^2 → ℝ} {K : ℝ}
    (h : ∀ y ∈ quadrant, |f y| * decayWeight 0 y ≤ K) (p : ℝ^2) (hp0 : p 0 = 0) :
    Tendsto f (𝓝[quadrant] p) (𝓝 0) := by
  have hle : ∀ y ∈ quadrant, |f y| ≤ K * (|y 0| ^ (1 / 2 : ℝ) * ‖y‖ ^ (12 / 5 : ℝ)) := by
    intro y hy
    have hy0 : 0 < |y 0| := abs_pos.2 hy.1.ne'
    have hn : 0 < ‖y‖ := norm_pos_iff.2 (ne_zero_of_mem_quadrant hy)
    have hw : 0 < |y 0| ^ (-(1 / 2) : ℝ) * ‖y‖ ^ (-(12 / 5) : ℝ) := by positivity
    have h1 := (mul_le_mul_of_nonneg_left (rpow_mul_rpow_le_decayWeight_zero y)
      (abs_nonneg (f y))).trans (h y hy)
    have hinv : (|y 0| ^ (-(1 / 2) : ℝ) * ‖y‖ ^ (-(12 / 5) : ℝ))⁻¹ =
        |y 0| ^ (1 / 2 : ℝ) * ‖y‖ ^ (12 / 5 : ℝ) := by
      rw [mul_inv, Real.rpow_neg hy0.le, Real.rpow_neg hn.le, inv_inv, inv_inv]
    rw [← hinv, ← div_eq_mul_inv, le_div_iff₀ hw]
    exact h1
  have hc : Continuous fun y : ℝ^2 ↦ K * (|y 0| ^ (1 / 2 : ℝ) * ‖y‖ ^ (12 / 5 : ℝ)) :=
    continuous_const.mul
      ((((EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous.abs).rpow_const
        fun _ ↦ Or.inr (by norm_num)).mul
          (continuous_norm.rpow_const fun _ ↦ Or.inr (by norm_num)))
  have h0 : K * (|p 0| ^ (1 / 2 : ℝ) * ‖p‖ ^ (12 / 5 : ℝ)) = 0 := by
    rw [hp0, abs_zero, Real.zero_rpow (by norm_num), zero_mul, mul_zero]
  have ht := (hc.tendsto p).mono_left (nhdsWithin_le_nhds (s := quadrant))
  rw [h0] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [Real.norm_eq_abs]
  exact hle y hy

/-- **The axis weight from the norm `X₁`**: a function bounded by `K` in `X₁`
(`IsComponentBounded ν 0`) has `|f(x)| φ₄(x) ≤ K` on the quadrant, `φ₄ = ψ₁ |x₀|^{-1/2}`. The
decaying weight `φ₁ ≥ |x₀|^{-1/2} |x|^{-12/5}` forces `f → 0` at the foot `(0, x₁)`
(`tendsto_axis_of_abs_mul_decayWeight_le`), and the Hölder bound at the points `(s, x₁)`, where
`g₁(x₀ - s, 0) = (x₀ - s)^{-1/2}`, gives the bound as `s → 0`. So a comparison in the norm `X₁`
also bounds the axis component of the energy, with the same constant. -/
theorem IsComponentBounded.abs_mul_axisWeight_le {ν K : ℝ} {f : ℝ^2 → ℝ}
    (h : IsComponentBounded ν 0 f K) {x : ℝ^2} (hx : x ∈ quadrant) :
    |f x| * axisWeight x ≤ K := by
  have hx0 : 0 < x 0 := hx.1
  set e : ℝ^2 := EuclideanSpace.single 0 1 with he
  have hfoot : EuclideanSpace.single (1 : Fin 2) (x 1) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun y : ℝ^2 ↦ y 1) h0
    simp only [PiLp.single_apply, ite_true, PiLp.zero_apply] at h1
    exact hx.2.ne' h1
  -- the decaying weight forces `f → 0` at the foot `(0, x₁)` from the quadrant
  have hdec : ∀ y ∈ quadrant, |f y| * decayWeight 0 y ≤ K := fun y hy ↦ by
    simpa [componentDecayWeight] using h.decay y hy
  have hf : Tendsto f (𝓝[quadrant] (EuclideanSpace.single 1 (x 1))) (𝓝 0) :=
    tendsto_axis_of_abs_mul_decayWeight_le hdec _ (by simp)
  have hψ : ContinuousAt (holderWeight 0) (EuclideanSpace.single 1 (x 1)) :=
    (differentiableAt_holderWeight 0 hfoot).continuousAt
  have hg : Tendsto (fun y ↦ f y * holderWeight 0 y)
      (𝓝[quadrant] (EuclideanSpace.single 1 (x 1))) (𝓝 0) := by
    simpa using hf.mul (hψ.tendsto.mono_left nhdsWithin_le_nhds)
  -- the Hölder bound against the points `(s, x₁)` of the segment, in the limit `s → 0`
  have hb := abs_le_of_tendsto_axis_foot (A := K) hx.1 hx.2 hg fun s hs ↦ by
    have hs0 : 0 < x 0 - s := by linarith [hs.2]
    obtain ⟨hzq, -, -, hxz⟩ := axis_segment_mem hx.1 hx.2 hs
    have hne : x ≠ x - (x 0 - s) • e := by
      intro h0
      rw [← h0, sub_self, norm_zero] at hxz
      linarith
    have hH := h.holder x hx _ hzq hne
    rw [show x - (x - (x 0 - s) • e) = (x 0 - s) • e by abel,
      holderGap_zero_smul_single_zero hs0] at hH
    have hp : 0 < (x 0 - s) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hs0 _
    rw [Real.rpow_neg hs0.le, ← div_eq_mul_inv, div_le_iff₀ hp] at hH
    exact hH
  have hψx : 0 < holderWeight 0 x := holderWeight_pos 0 (ne_zero_of_mem_quadrant hx)
  have hp : 0 < x 0 ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx0 _
  rw [abs_mul, abs_of_pos hψx] at hb
  rw [axisWeight, abs_of_pos hx0, Real.rpow_neg hx0.le, ← mul_assoc, ← div_eq_mul_inv,
    div_le_iff₀ hp]
  exact hb

/-- **The axis weight from the weighted two-point bound away from the origin**: for `x` in the
quadrant with `|x| ≥ 2`, a function `d` continuous at the foot `(0, x₁)` and vanishing there, with
`|d(x)| ≤ A` and `|ψ₁ d (x) - ψ₁ d (z)| ≤ A' |x - z|^{1/2}` for the points `z` of the quadrant
with `1 ≤ |z| ≤ |x|` (the far form (6.62b)), satisfies `|x₀|^{-1/2} ψ₁(x) |d(x)| ≤ max(2A, A')`:
for `x₀ ≥ 1` from `ψ₁ ≤ 2`, and for `x₀ < 1` at the points `(s, x₁)`, whose norm is at least
`x₁ ≥ 1`. -/
theorem abs_mul_axisWeight_le_of_far {d : ℝ^2 → ℝ} {A A' : ℝ} {x : ℝ^2} (hx : x ∈ quadrant)
    (hx2 : 2 ≤ ‖x‖) (hc : ContinuousAt d (EuclideanSpace.single 1 (x 1)))
    (h0 : d (EuclideanSpace.single 1 (x 1)) = 0) (hpt : |d x| ≤ A)
    (hfar : ∀ z ∈ quadrant, 1 ≤ ‖z‖ → ‖z‖ ≤ ‖x‖ →
      |holderWeight 0 x * d x - holderWeight 0 z * d z| ≤ A' * ‖x - z‖ ^ (1 / 2 : ℝ)) :
    |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x * |d x| ≤ max (2 * A) A' := by
  have hx0 : 0 < x 0 := hx.1
  have hx1 : 0 < x 1 := hx.2
  have hψ0 : 0 ≤ holderWeight 0 x := (holderWeight_pos 0 (ne_zero_of_mem_quadrant hx)).le
  have hax0 : 0 ≤ |x 0| ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
  -- two cases: `x₀ < 1`, by the two-point bound along the segment to the foot, and `x₀ ≥ 1`
  rcases lt_or_ge (x 0) 1 with hx01 | hx01
  · have hx11 : 1 ≤ x 1 := by
      have hn : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
        simp [sq_abs]
      nlinarith
    -- `ψ₁ d` tends to `0` at the foot, since `d` is continuous and vanishes there
    have hfoot : EuclideanSpace.single (1 : Fin 2) (x 1) ≠ 0 := by
      intro h
      have h1 := congrArg (fun y : ℝ^2 ↦ y 1) h
      simp only [PiLp.single_apply, ite_true, PiLp.zero_apply] at h1
      exact hx1.ne' h1
    have hg : Tendsto (fun y ↦ holderWeight 0 y * d y)
        (𝓝[quadrant] (EuclideanSpace.single 1 (x 1))) (𝓝 0) := by
      have h : Tendsto (fun y ↦ holderWeight 0 y * d y) (𝓝 (EuclideanSpace.single 1 (x 1)))
          (𝓝 (holderWeight 0 (EuclideanSpace.single 1 (x 1)) *
            d (EuclideanSpace.single 1 (x 1)))) :=
        ((differentiableAt_holderWeight 0 hfoot).continuousAt.mul hc).tendsto
      rw [h0, mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    -- the two-point bound at the points `(s, x₁)`, of norm at least `1`: `ψ₁ |d| ≤ A' x₀^{1/2}`
    have hb := abs_le_of_tendsto_axis_foot (A := A') hx.1 hx.2 hg fun s hs ↦ by
      obtain ⟨hzq, hz1, hzx, hxz⟩ := axis_segment_mem hx.1 hx.2 hs
      have h := hfar _ hzq (hx11.trans hz1) hzx
      rwa [hxz] at h
    rw [abs_mul, abs_of_nonneg hψ0] at hb
    have hhalf : |x 0| ^ (-(1 / 2) : ℝ) * x 0 ^ (1 / 2 : ℝ) = 1 := by
      rw [abs_of_pos hx0, ← Real.rpow_add hx0]; norm_num
    calc |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x * |d x|
        = |x 0| ^ (-(1 / 2) : ℝ) * (holderWeight 0 x * |d x|) := by ring
      _ ≤ |x 0| ^ (-(1 / 2) : ℝ) * (A' * x 0 ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hb hax0
      _ = A' * (|x 0| ^ (-(1 / 2) : ℝ) * x 0 ^ (1 / 2 : ℝ)) := by ring
      _ = A' := by rw [hhalf, mul_one]
      _ ≤ max (2 * A) A' := le_max_right _ _
  · have ha1 : |x 0| ^ (-(1 / 2) : ℝ) ≤ 1 := by
      rw [abs_of_pos hx0]
      exact Real.rpow_le_one_of_one_le_of_nonpos hx01 (by norm_num)
    have hψ2 : holderWeight 0 x ≤ 2 := holderWeight_zero_le_two (by linarith)
    calc |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x * |d x| ≤ 1 * 2 * A := by
          gcongr
      _ = 2 * A := by ring
      _ ≤ max (2 * A) A' := le_max_left _ _

/-! ### The axis forms of the comparisons -/

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D} {χ : ℝ → ℝ}
  {ν₂ K ν₁ γ : ℝ}

/-- **The axis bound of the residual difference**: if the jet-corrected residual difference
`(F̄ - F̄_2D) - Σₖ D²ₖ(F̄ - F̄_2D)(0) F̄_{χ,k}` is `K σ`-bounded in every norm `Xᵢ` (the field
`residual` of `InnerComparisons`), its vorticity component is `K σ`-bounded with the axis weight
`φ₄`, with the same `K`, `ν₁`, `γ`. -/
theorem residualAxis_of_residual
    (h : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsComparisonTime P D χ ν ν₂ δ t → ∀ i,
        IsComponentBounded ν i
          ((jetCorrected (rescaledResidual P (truncatedProfile P χ ν) (S.scale t)
            (S.profileStream t) - P.residual)).component i)
          (K * (δ + ν ^ (-γ)))) :
    ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsComparisonTime P D χ ν ν₂ δ t → ∀ x ∈ quadrant,
        |(jetCorrected (rescaledResidual P (truncatedProfile P χ ν) (S.scale t)
            (S.profileStream t) - P.residual)).omega x| * axisWeight x ≤ K * (δ + ν ^ (-γ)) :=
  fun ν hν δ hδ S t ht _ hx ↦ (h ν hν δ hδ S t ht 0).abs_mul_axisWeight_le hx

/-- **The axis bound of the coupling difference**: if `eulerCoupling(W₁) - planarCoupling(W₁)` is
`K σ`-bounded in every norm `Xᵢ` for every half-plane stream `ψ₁` of `ω₁` (the field `coupling`
of `InnerComparisons`), its vorticity component is `K σ`-bounded with the axis weight `φ₄`, with
the same `K`, `ν₁`, `γ`. -/
theorem couplingAxis_of_coupling
    (h : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsComparisonTime P D χ ν ν₂ δ t → ∀ ψ₁, IsHalfPlaneStream (S.remainder t).omega ψ₁ →
        ∀ i, IsComponentBounded ν i
          ((eulerCoupling P (S.scale t) (truncatedProfile P χ ν) (S.profileStream t)
              (S.remainderStream t) (S.remainder t) -
            planarCoupling P (S.remainder t) ψ₁).component i)
          (K * (δ + ν ^ (-γ)))) :
    ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsComparisonTime P D χ ν ν₂ δ t → ∀ ψ₁, IsHalfPlaneStream (S.remainder t).omega ψ₁ →
        ∀ x ∈ quadrant,
          |(eulerCoupling P (S.scale t) (truncatedProfile P χ ν) (S.profileStream t)
              (S.remainderStream t) (S.remainder t) -
            planarCoupling P (S.remainder t) ψ₁).omega x| * axisWeight x ≤ K * (δ + ν ^ (-γ)) :=
  fun ν hν δ hδ S t ht ψ₁ hψ₁ _ hx ↦
    (h ν hν δ hδ S t ht ψ₁ hψ₁ 0).abs_mul_axisWeight_le hx

/-- **The axis bound of the operator difference on `Ŵ₂`**: if the jet-corrected difference
`(𝓛 - 𝓛_2D) Ŵ₂ - Σₖ D²ₖ((𝓛 - 𝓛_2D) Ŵ₂)(0) F̄_{χ,k}` is `K σ`-bounded in every norm `Xᵢ` (the
field `finiteRank` of `InnerComparisons`), its vorticity component is `K σ`-bounded with the axis
weight `φ₄`, with the same `K`, `ν₁`, `γ`. -/
theorem finiteRankAxis_of_finiteRank
    (h : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ i,
        IsComponentBounded ν i
          ((jetCorrected (rescaledLinearization P (truncatedProfile P χ ν) (S.scale t)
              (S.profileStream t) (fun y ↦ S.stream t y - S.remainderStream t y)
              (S.finiteRankPart P D χ ν t) -
            P.linearizedOperator (S.finiteRankPart P D χ ν t) (S.modeStream t))).component i)
          (K * (δ + ν ^ (-γ)))) :
    ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ x ∈ quadrant,
        |(jetCorrected (rescaledLinearization P (truncatedProfile P χ ν) (S.scale t)
              (S.profileStream t) (fun y ↦ S.stream t y - S.remainderStream t y)
              (S.finiteRankPart P D χ ν t) -
            P.linearizedOperator (S.finiteRankPart P D χ ν t) (S.modeStream t))).omega x| *
          axisWeight x ≤ K * (δ + ν ^ (-γ)) :=
  fun ν hν δ hδ S t ht _ hx ↦ (h ν hν δ hδ S t ht 0).abs_mul_axisWeight_le hx

end Euler.BoundaryBlowup
