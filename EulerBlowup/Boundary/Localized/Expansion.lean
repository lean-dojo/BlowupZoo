/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Localized.Gradient
public import PDE.Fluid.Incompressible.HalfPlane.WeightedStreamBounds
import PDE.FDeriv.Calculus
import PDE.Spaces.Sobolev.Boundary.Geometry.HalfSpace

/-!
# The second-order expansion of the weighted stream at the origin (Part I, Proposition 6.8)

## Motivation

The weights of the energy are singular at the origin, so the stream function of the cylinder
must be known there beyond its leading term. How close is the weighted stream `φ†` to its mixed
jet `∂ₓᵧφ†(0) x y` near the origin, in value and in gradient? (step 2 of the Euler outline, the
elliptic estimates; question `bb-euler`)

## The idea

Chen and Hou, Part I, Proposition 6.8, state that for `0 < α < 2`, `β > 0` and `C_l (1 + S)`
small, the weighted stream `φ† = φ r^{1/2}` of (6.16) satisfies on `|x| ≤ 2`

```text
|∇(φ† - ∂ₓᵧφ†(0) x₁ x₂)| ≲ |x|^{1+α} ‖Ω† (|x|^{-α} + |x|^β)‖_∞,
|φ† - ∂ₓᵧφ†(0) x₁ x₂| ≲ |x|^{2+α} ‖Ω† (|x|^{-α} + |x|^β)‖_∞.
```

The proof localizes with `χ₄`: on the closed upper half-plane `φ† χ₄ = G[F]` with
`F = χ₄ Ω† - Z₁,₄ - Z₂,₄` ((6.19)-(6.20), `localizedStream_eqOn_greenPotential`), and Lemma 6.5
(6.23b) applies to `F` once its weighted norm is controlled. The commutator source `Z₁,₄` lives on
the annulus `R₄ ≤ |y| ≤ 2R₄`, where the gradient bound of Proposition 6.6 gives
`|∇φ†| ≲ |y|^{1-β}` and `|φ†| ≲ |y|^{2-β}`; the potential source `Z₂,₄ = (3/4)(C_l²/r²) φ† χ₄`
only vanishes to second order at the origin, which is why `α < 2` is needed.

`exists_expansion_of_gradient_bound` is this argument with the gradient bound of Proposition 6.6
as a hypothesis (any constant `B`); Proposition 6.6 then supplies `B ≲ M`. The statements are
for `|x| ≤ 2`; the argument uses only `|x| < R₄`, where `χ₄ = 1`. For `α > 1` the weighted bound
forces `ω = O(|x|^α)` at the origin, and the expansion has no cubic term (the footnote to
Lemma 6.5 in the paper). The coefficient `∂ₓᵧφ†(0)` is identified with the coefficient `c_F` of
Lemma 6.5 through the mixed derivatives of `G[F]` at the origin
(`mixedDeriv_eq_of_eqOn_closure_upper`).

## Main results

* `exists_weightedStream_sub_mixed_le`: Part I, Proposition 6.8. For `0 < α < 2` and `β > 0`
  there are `ν < 1/32` and `C` such that for **all** supported rescaled streams with
  `C_l (1 + S) < ν` and `|Ω†(y)| (|y|^{-α} + |y|^β) ≤ M` on the open upper half-plane, for
  `|x| ≤ 2` in the closed upper half-plane, `|∇(φ† - x y ∂_xy φ†(0))| ≤ C M |x|^{1+α}` and
  `|φ† - x y ∂_xy φ†(0)| ≤ C M |x|^{2+α}`.
* `exists_expansion_of_gradient_bound`: the same bounds with `C (B + M)`, for `0 < β < 1`, when
  the gradient bound of Proposition 6.6 holds with a constant `B` (all such streams and
  constants). The proposition is its corollary.
* `abs_localizedSource_mul_le`: the weighted bound of the localized source
  `F = χ₄ Ω† - Z₁,₄ - Z₂,₄`, `|F(y)| (|y|^{-α} + |y|^β) ≤ M + K B`, under the gradient bound.
* `mixedDeriv_eq_of_eqOn_closure_upper`: two functions that agree on the closed upper
  half-plane have the same second partial derivatives at its points (all such functions).
* `weighted_le_two_mul_of_le`: a weighted bound with the decay exponent `β` gives one with a
  smaller exponent `β₀ ≥ 0` and the constant `2M`.

## Relations

The localized quantities and the Green representation `localizedStream_eqOn_greenPotential`
are in `Localized/Setting.lean`. Proposition 6.6 is `exists_norm_fderiv_weightedStream_le`
(`Localized/Gradient.lean`). Lemma 6.5 for the Green potential of an odd source with a weighted
bound (`exists_greenPotential_sub_mixed_le`, `mixedDeriv_greenPotential_zero`) is in PDEAtlas.

`Localized/Correction.lean` uses the proposition, with `α = 1` and `β = 1/16`, as one of the
three inputs of Proposition 6.9.

## What stays open

Nothing in this module. The threshold `ν` and the constant `C` are not computed. The case
`α ≥ 2` is not covered: the potential source vanishes only to second order at the origin.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Proposition 6.8 and Lemma 6.5.
-/

@[expose] public noncomputable section

open PDE (laplacian)
open Set Filter Metric GreenFunction SobolevSpace IncompressibleFlow
open scoped Topology

open PDE (norm_partialDeriv_le_norm_fderiv partialDeriv_congr_nhds)

open SobolevSpace.HalfSpace (closure_upper_two)
namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

local notation "𝐑" => PDE.Common.coordinateReflection

/-- Two functions that agree on the closed upper half-plane and are differentiable at its points
have the same second partial derivatives at a point `x` of the closed half-plane where their first
partials `∂ⱼ` are differentiable. -/
theorem mixedDeriv_eq_of_eqOn_closure_upper {f g : ℝ^2 → ℝ}
    (hfg : EqOn f g (closure (HalfSpace.upper 2)))
    (hf : ∀ y : ℝ^2, 0 ≤ y 1 → DifferentiableAt ℝ f y)
    (hg : ∀ y : ℝ^2, 0 ≤ y 1 → DifferentiableAt ℝ g y) (i j : Fin 2) {x : ℝ^2} (hx : 0 ≤ x 1)
    (hfx : DifferentiableAt ℝ (∂[j] f) x) (hgx : DifferentiableAt ℝ (∂[j] g) x) :
    (∂[i] (∂[j] f)) x = (∂[i] (∂[j] g)) x := by
  have h1 : EqOn (∂[j] f) (∂[j] g) (closure (HalfSpace.upper 2)) := by
    intro y hy
    have hy' : 0 ≤ y 1 := by rw [closure_upper_two] at hy; exact hy
    change fderiv ℝ f y (EuclideanSpace.single j 1) = fderiv ℝ g y (EuclideanSpace.single j 1)
    rw [fderiv_eq_of_eqOn_closure_upper hfg hy' (hf y hy') (hg y hy')]
  change fderiv ℝ (∂[j] f) x (EuclideanSpace.single i 1) =
    fderiv ℝ (∂[j] g) x (EuclideanSpace.single i 1)
  rw [fderiv_eq_of_eqOn_closure_upper h1 hx hfx hgx]

/-- **The weighted stream from its gradient.** If `|∇φ†(x)| ≤ B min(|x|, |x|^{1-β})` on the closed
upper half-disc of radius `ρ < 1/C_l`, then `|φ†(x)| ≤ B min(|x|, |x|^{1-β}) |x|` there, since
`φ†(0) = 0`. -/
private theorem abs_weightedStream_le_min_mul {c β B ρ : ℝ} (hc : 0 < c) {ω φ : ℝ^2 → ℝ}
    (hφ : IsRescaledStream c ω φ) (hβ1 : β ≤ 1) (hρ : ρ < 1 / c)
    (hgrad : ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ ρ →
      ‖fderiv ℝ (weightedStream c φ) x‖ ≤ B * min ‖x‖ (‖x‖ ^ (1 - β)))
    (hB : 0 ≤ B) {x : ℝ^2} (hx : 0 ≤ x 1) (hxρ : ‖x‖ ≤ ρ) :
    |weightedStream c φ x| ≤ B * min ‖x‖ (‖x‖ ^ (1 - β)) * ‖x‖ := by
  have h0 : weightedStream c φ 0 = 0 := by
    simp [weightedStream, hφ.boundary 0 (Or.inl (by simp))]
  refine abs_le_of_norm_fderiv_le_halfDisc (ρ := ‖x‖) ?_ h0 ?_ ⟨by simp, hx⟩
  · intro z hz
    have hz' : ‖z‖ < 1 / c := by
      have := hz.1
      simp only [mem_closedBall, dist_zero_right] at this
      linarith
    exact ((contDiffOn_weightedStream hc hφ.contDiff).contDiffAt
      (isOpen_ball.mem_nhds (by simpa using hz'))).differentiableAt (by norm_num)
  · intro z hz
    have hz' : ‖z‖ ≤ ‖x‖ := by
      have := hz.1
      simpa only [mem_closedBall, dist_zero_right] using this
    refine (hgrad z hz.2 (hz'.trans hxρ)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hB
    exact min_le_min hz' (Real.rpow_le_rpow (norm_nonneg _) hz' (by linarith))

/-- The weight bound of the potential term in `abs_localizedSource_mul_le`:
`min(t, t^{1-β}) t (t^{-α} + t^β) ≤ 1 + 2 t²` for `t > 0` and `0 < α < 2`. -/
private theorem localizedSource_weight_le {t α β : ℝ} (htpos : 0 < t) (hα : 0 < α)
    (hα2 : α < 2) : min t (t ^ (1 - β)) * t * (t ^ (-α) + t ^ β) ≤ 1 + 2 * t ^ 2 := by
  have h1 : min t (t ^ (1 - β)) * t * t ^ (-α) ≤ t ^ (2 - α) := by
    calc min t (t ^ (1 - β)) * t * t ^ (-α) ≤ t * t * t ^ (-α) := by
          gcongr; exact min_le_left _ _
      _ = t ^ (2 - α) := by
          rw [show (2 - α) = (2 : ℝ) + -α by ring, Real.rpow_add htpos,
            Real.rpow_two]; ring
  have h2 : min t (t ^ (1 - β)) * t * t ^ β ≤ t ^ 2 := by
    calc min t (t ^ (1 - β)) * t * t ^ β ≤ t ^ (1 - β) * t * t ^ β := by
          gcongr; exact min_le_right _ _
      _ = t * (t ^ β * t ^ (1 - β)) := by ring
      _ = t ^ 2 := by rw [← Real.rpow_add htpos]; simp; ring
  have h3 : t ^ (2 - α) ≤ 1 + t ^ 2 := by
    rcases le_total t 1 with h | h
    · have : t ^ (2 - α) ≤ 1 := Real.rpow_le_one htpos.le h (by linarith)
      nlinarith [sq_nonneg t]
    · have : t ^ (2 - α) ≤ t ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h (by linarith)
      rw [Real.rpow_two] at this; linarith
  rw [mul_add]; linarith

/-- The weighted norm of the localized source `F = χ₄ Ω† - Z₁,₄ - Z₂,₄` of (6.19), under the
gradient bound of Proposition 6.6 with constant `B`: `|F(y)| (|y|^{-α} + |y|^β) ≤ K (B + M)` on
the open upper half-plane, for `α < 2` and `C_l < 4^{-6}`. The constants `A₀`, `A₁`, `A₂` bound
the derivatives of the rescaled cutoff. -/
theorem abs_localizedSource_mul_le {c S M B α β A₀ A₁ A₂ : ℝ} {ω φ : ℝ^2 → ℝ}
    (hS : IsSupportedRescaledStream c S ω φ) (hc6 : c < (4 ^ 6)⁻¹) (hα : 0 < α) (hα2 : α < 2)
    (hβ : 0 < β) (hβ1 : β < 1)
    (hM : ∀ y : ℝ^2, 0 < y 1 → |weightedVorticity c ω y| * (‖y‖ ^ (-α) + ‖y‖ ^ β) ≤ M)
    (hB : 0 ≤ B)
    (hgrad : ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 2 * cutoffRadius c 2 →
      ‖fderiv ℝ (weightedStream c φ) x‖ ≤ B * min ‖x‖ (‖x‖ ^ (1 - β)))
    (hA₀ : ∀ y, |(∂[(0 : Fin 2)] (localCutoff c 4)) y| ≤ A₀ * (cutoffRadius c 4)⁻¹)
    (hA₁ : ∀ y, |(∂[(1 : Fin 2)] (localCutoff c 4)) y| ≤ A₁ * (cutoffRadius c 4)⁻¹)
    (hA₂ : ∀ y, |laplacian (localCutoff c 4) y| ≤ A₂ * (cutoffRadius c 4)⁻¹ ^ 2)
    {y : ℝ^2} (hy : 0 < y 1) :
    |localCutoff c 4 y * weightedVorticity c ω y - commutatorSource c 4 φ y -
        potentialSource c 4 φ y| * (‖y‖ ^ (-α) + ‖y‖ ^ β) ≤
      M + (8 * (A₀ + A₁) + 8 * A₂) * B + 9 * B := by
  have hc := hS.scale_pos
  set R := cutoffRadius c 4 with hRdef
  have hR : 0 < R := cutoffRadius_pos hc 4
  have hcR : c * R = (4 ^ 4)⁻¹ := mul_cutoffRadius hc.ne' 4
  have hR16 : 16 ≤ R := by
    by_contra h
    have : c * R < c * 16 := mul_lt_mul_of_pos_left (not_le.mp h) hc
    norm_num at hcR hc6
    linarith
  have hR2 : 2 * R ≤ 2 * cutoffRadius c 2 := by
    have := cutoffRadius_anti hc (show 2 ≤ 4 by norm_num); linarith
  have h2R2 : 2 * cutoffRadius c 2 ≤ 1 / (2 * c) := two_mul_cutoffRadius_le hc (by norm_num)
  have hhalf : 1 / (2 * c) < 1 / c := by
    rw [div_lt_div_iff₀ (by positivity) hc]; linarith
  have hval := fun z hz hzρ ↦ abs_weightedStream_le_min_mul hc hS.stream hβ1.le
    (lt_of_le_of_lt h2R2 hhalf) hgrad hB (x := z) hz hzρ
  set t := ‖y‖ with ht
  have hy1t : y 1 ≤ t := by
    have : |y 1| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y 1
    linarith [le_abs_self (y 1)]
  have htpos : 0 < t := lt_of_lt_of_le hy hy1t
  set w := t ^ (-α) + t ^ β with hw
  have hw0 : 0 ≤ w := by positivity
  have hM0 : 0 ≤ M := IncompressibleFlow.nonneg_of_weighted_le hM
  have hA0' : 0 ≤ A₀ :=
    (mul_nonneg_iff_of_pos_right (inv_pos.mpr hR)).mp ((abs_nonneg _).trans (hA₀ 0))
  have hA1' : 0 ≤ A₁ :=
    (mul_nonneg_iff_of_pos_right (inv_pos.mpr hR)).mp ((abs_nonneg _).trans (hA₁ 0))
  have hA2' : 0 ≤ A₂ :=
    (mul_nonneg_iff_of_pos_right (by positivity : (0 : ℝ) < R⁻¹ ^ 2)).mp
      ((abs_nonneg _).trans (hA₂ 0))
  -- the three pieces
  have hT1 : |localCutoff c 4 y * weightedVorticity c ω y| * w ≤ M := by
    rw [abs_mul, abs_of_nonneg (localCutoff_nonneg c 4 y)]
    calc localCutoff c 4 y * |weightedVorticity c ω y| * w ≤
        1 * |weightedVorticity c ω y| * w := by
          gcongr; exact localCutoff_le_one c 4 y
      _ ≤ M := by rw [one_mul]; exact hM y hy
  have hT2 : |commutatorSource c 4 φ y| * w ≤ (8 * (A₀ + A₁) + 8 * A₂) * B := by
    by_cases hann : t < R ∨ 2 * R < t
    · rw [commutatorSource_eq_zero hc φ hann, abs_zero, zero_mul]
      positivity
    obtain ⟨hRt, ht2R⟩ : R ≤ t ∧ t ≤ 2 * R := by
      rcases not_or.mp hann with ⟨h1, h2⟩
      exact ⟨not_lt.mp h1, not_lt.mp h2⟩
    have ht1 : 1 ≤ t := by linarith
    have htρ : t ≤ 2 * cutoffRadius c 2 := by linarith
    have hwle : w ≤ 2 * t ^ β := by
      have h1 : t ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)
      have h2 : 1 ≤ t ^ β := Real.one_le_rpow ht1 hβ.le
      rw [hw]; linarith
    have hpq : t ^ β * t ^ (1 - β) = t := by
      rw [← Real.rpow_add htpos]; simp
    have hgr : ‖fderiv ℝ (weightedStream c φ) y‖ ≤ B * t ^ (1 - β) :=
      (hgrad y hy.le htρ).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hB)
    have hpj : ∀ j : Fin 2, |(∂[j] (weightedStream c φ)) y| * w ≤ 2 * B * t := by
      intro j
      have h1 : |(∂[j] (weightedStream c φ)) y| ≤ B * t ^ (1 - β) := by
        rw [← Real.norm_eq_abs]; exact (norm_partialDeriv_le_norm_fderiv j _ y).trans hgr
      calc |(∂[j] (weightedStream c φ)) y| * w ≤ (B * t ^ (1 - β)) * (2 * t ^ β) :=
            mul_le_mul h1 hwle hw0 (by positivity)
        _ = 2 * B * (t ^ β * t ^ (1 - β)) := by ring
        _ = 2 * B * t := by rw [hpq]
    have hpe : |weightedStream c φ y| * w ≤ 2 * B * t ^ 2 := by
      have h1 : |weightedStream c φ y| ≤ B * t ^ (1 - β) * t := by
        refine (hval y hy.le htρ).trans ?_
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hB)
          htpos.le
      calc |weightedStream c φ y| * w ≤ (B * t ^ (1 - β) * t) * (2 * t ^ β) :=
            mul_le_mul h1 hwle hw0 (by positivity)
        _ = 2 * B * t * (t ^ β * t ^ (1 - β)) := by ring
        _ = 2 * B * t ^ 2 := by rw [hpq]; ring
    have htR : t * R⁻¹ ≤ 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hR]; linarith
    have htR0 : 0 ≤ t * R⁻¹ := by positivity
    have hb0 := hA₀ y
    have hb1 := hA₁ y
    have hd := hA₂ y
    have hZ : |commutatorSource c 4 φ y| ≤
        2 * (|(∂[(0 : Fin 2)] (weightedStream c φ)) y| * |(∂[(0 : Fin 2)] (localCutoff c 4)) y| +
          |(∂[(1 : Fin 2)] (weightedStream c φ)) y| *
            |(∂[(1 : Fin 2)] (localCutoff c 4)) y|) +
        |weightedStream c φ y| * |laplacian (localCutoff c 4) y| := by
      unfold commutatorSource
      simp only [Fin.sum_univ_two]
      calc _ ≤ |2 * ((∂[(0 : Fin 2)] (weightedStream c φ)) y *
              (∂[(0 : Fin 2)] (localCutoff c 4)) y +
            (∂[(1 : Fin 2)] (weightedStream c φ)) y * (∂[(1 : Fin 2)] (localCutoff c 4)) y)| +
            |weightedStream c φ y * laplacian (localCutoff c 4) y| := abs_add_le _ _
        _ ≤ _ := by
          rw [abs_mul, abs_mul, abs_two]
          gcongr
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
    have hA0 : 0 ≤ A₀ * R⁻¹ := (abs_nonneg _).trans hb0
    have hA1 : 0 ≤ A₁ * R⁻¹ := (abs_nonneg _).trans hb1
    have hA2 : 0 ≤ A₂ * R⁻¹ ^ 2 := (abs_nonneg _).trans hd
    calc |commutatorSource c 4 φ y| * w ≤
        (2 * (|(∂[(0 : Fin 2)] (weightedStream c φ)) y| *
            |(∂[(0 : Fin 2)] (localCutoff c 4)) y| +
          |(∂[(1 : Fin 2)] (weightedStream c φ)) y| *
            |(∂[(1 : Fin 2)] (localCutoff c 4)) y|) +
          |weightedStream c φ y| * |laplacian (localCutoff c 4) y|) * w :=
          mul_le_mul_of_nonneg_right hZ hw0
      _ = 2 * ((|(∂[(0 : Fin 2)] (weightedStream c φ)) y| * w) *
            |(∂[(0 : Fin 2)] (localCutoff c 4)) y| +
          (|(∂[(1 : Fin 2)] (weightedStream c φ)) y| * w) *
            |(∂[(1 : Fin 2)] (localCutoff c 4)) y|) +
          (|weightedStream c φ y| * w) * |laplacian (localCutoff c 4) y| := by ring
      _ ≤ 2 * ((2 * B * t) * (A₀ * R⁻¹) + (2 * B * t) * (A₁ * R⁻¹)) +
          (2 * B * t ^ 2) * (A₂ * R⁻¹ ^ 2) := by
          have e0 := mul_le_mul (hpj 0) hb0 (abs_nonneg _) (by positivity)
          have e1 := mul_le_mul (hpj 1) hb1 (abs_nonneg _) (by positivity)
          have e2 := mul_le_mul hpe hd (abs_nonneg _) (by positivity)
          linarith
      _ = 4 * B * (A₀ + A₁) * (t * R⁻¹) + 2 * B * A₂ * (t * R⁻¹) ^ 2 := by ring
      _ ≤ 4 * B * (A₀ + A₁) * 2 + 2 * B * A₂ * 2 ^ 2 := by gcongr
      _ = (8 * (A₀ + A₁) + 8 * A₂) * B := by ring
  have hT3 : |potentialSource c 4 φ y| * w ≤ 9 * B := by
    by_cases ht2R : 2 * R ≤ t
    · rw [potentialSource_eq_zero hc φ ht2R, abs_zero, zero_mul]; positivity
    replace ht2R : t < 2 * R := not_le.mp ht2R
    have htρ : t ≤ 2 * cutoffRadius c 2 := by linarith
    have hct : c * t ≤ 1 / 128 := by
      have : c * t ≤ c * (2 * R) := mul_le_mul_of_nonneg_left ht2R.le hc.le
      rw [show c * (2 * R) = 2 * (c * R) by ring, hcR] at this
      norm_num at this ⊢; linarith
    have hr : 1 / 2 ≤ radius c y := by
      unfold radius
      have : c * y 1 ≤ c * t := mul_le_mul_of_nonneg_left hy1t hc.le
      linarith
    have hr2 : c ^ 2 / radius c y ^ 2 ≤ 4 * c ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : 1 / 4 ≤ radius c y ^ 2 := by nlinarith
      nlinarith [sq_nonneg c]
    have he : |weightedStream c φ y| ≤ B * min t (t ^ (1 - β)) * t := hval y hy.le htρ
    have hZ : |potentialSource c 4 φ y| ≤ 3 * c ^ 2 * |weightedStream c φ y| := by
      unfold potentialSource
      rw [abs_mul, abs_mul, abs_of_nonneg (localCutoff_nonneg c 4 y)]
      have h1 : |3 / 4 * c ^ 2 / radius c y ^ 2| ≤ 3 * c ^ 2 := by
        rw [abs_of_nonneg (by positivity), mul_div_assoc]
        nlinarith
      calc |3 / 4 * c ^ 2 / radius c y ^ 2| * |weightedStream c φ y| * localCutoff c 4 y ≤
          (3 * c ^ 2) * |weightedStream c φ y| * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) (localCutoff_le_one c 4 y)
              (localCutoff_nonneg c 4 y) (by positivity)
        _ = _ := by ring
    have hmw : min t (t ^ (1 - β)) * t * w ≤ 1 + 2 * t ^ 2 :=
      localizedSource_weight_le htpos hα hα2
    calc |potentialSource c 4 φ y| * w ≤ 3 * c ^ 2 * (B * min t (t ^ (1 - β)) * t) * w :=
          mul_le_mul_of_nonneg_right (hZ.trans (mul_le_mul_of_nonneg_left he (by positivity))) hw0
      _ = 3 * B * c ^ 2 * (min t (t ^ (1 - β)) * t * w) := by ring
      _ ≤ 3 * B * c ^ 2 * (1 + 2 * t ^ 2) := mul_le_mul_of_nonneg_left hmw (by positivity)
      _ = 3 * B * (c ^ 2 + 2 * (c * t) ^ 2) := by ring
      _ ≤ 3 * B * (1 + 2 * 1) := by
          have hc1 : c ≤ 1 := by
            have : (4 ^ 6 : ℝ)⁻¹ ≤ 1 := by norm_num
            linarith
          have h1 : c ^ 2 ≤ 1 := pow_le_one₀ hc.le hc1
          have h2 : (c * t) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 9 * B := by ring
  calc |localCutoff c 4 y * weightedVorticity c ω y - commutatorSource c 4 φ y -
        potentialSource c 4 φ y| * w ≤
      (|localCutoff c 4 y * weightedVorticity c ω y| + |commutatorSource c 4 φ y| +
        |potentialSource c 4 φ y|) * w := by
        apply mul_le_mul_of_nonneg_right _ hw0
        refine (abs_sub _ _).trans ?_
        gcongr
        exact abs_sub _ _
    _ = |localCutoff c 4 y * weightedVorticity c ω y| * w + |commutatorSource c 4 φ y| * w +
        |potentialSource c 4 φ y| * w := by ring
    _ ≤ M + (8 * (A₀ + A₁) + 8 * A₂) * B + 9 * B := by linarith

/-- **Part I, Proposition 6.8, conditional on Proposition 6.6.** Let `0 < α < 2` and
`0 < β < 1`. There are `ν > 0` and `C` such that the following holds. Let `φ` be a rescaled
stream function of `ω` at the scale `C_l` with support size `S` (`IsSupportedRescaledStream`),
`C_l (1 + S) < ν`, `|Ω†(y)| (|y|^{-α} + |y|^β) ≤ M` on the open upper half-plane, and suppose the
gradient bound of Proposition 6.6, `|∇φ†(x)| ≤ B min(|x|, |x|^{1-β})` for `|x| ≤ 2R₂` in the
closed upper half-plane. Then for `|x| ≤ 2` in the closed upper half-plane, with
`a = ∂ₓ∂ᵧφ†(0)`,

`|∇(φ† - a x₀ x₁)(x)| ≤ C (B + M) |x|^{1+α}`,   `|φ†(x) - a x₀ x₁| ≤ C (B + M) |x|^{2+α}`.

This is the order of vanishing at the origin that the corrected source of Proposition 6.9 needs.
Proof: on the closed upper half-plane `φ† χ₄` is the Green potential of the localized source
`F = χ₄ Ω† - Z₁,₄ - Z₂,₄`; the gradient bound gives the weighted bound of `F`
(`abs_localizedSource_mul_le`); Lemma 6.5 gives the expansion of the potential, and `χ₄ = 1`
near `x`. -/
theorem exists_expansion_of_gradient_bound {α β : ℝ} (hα : 0 < α) (hα2 : α < 2) (hβ : 0 < β)
    (hβ1 : β < 1) :
    ∃ ν C : ℝ, 0 < ν ∧ 0 ≤ C ∧
      ∀ ⦃c S M B : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S ω φ → c * (1 + S) < ν →
        (∀ y : ℝ^2, 0 < y 1 → |weightedVorticity c ω y| * (‖y‖ ^ (-α) + ‖y‖ ^ β) ≤ M) → 0 ≤ B →
        (∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 2 * cutoffRadius c 2 →
          ‖fderiv ℝ (weightedStream c φ) x‖ ≤ B * min ‖x‖ (‖x‖ ^ (1 - β))) →
        ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 2 →
          ‖fderiv ℝ (fun y ↦ weightedStream c φ y -
              (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (weightedStream c φ))) 0 * (y 0 * y 1)) x‖ ≤
            C * (B + M) * ‖x‖ ^ (1 + α) ∧
          |weightedStream c φ x -
              (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (weightedStream c φ))) 0 * (x 0 * x 1)| ≤
            C * (B + M) * ‖x‖ ^ (2 + α) := by
  obtain ⟨C₅, hC₅0, hC₅⟩ := exists_greenPotential_sub_mixed_le (β := β) hα hα2
  obtain ⟨A₀, hA₀0, hA₀⟩ :=
    SobolevSpace.Approximation.exists_abs_partialDeriv_radialCutoff_le (n := 2) 0
  obtain ⟨A₁, hA₁0, hA₁⟩ :=
    SobolevSpace.Approximation.exists_abs_partialDeriv_radialCutoff_le (n := 2) 1
  obtain ⟨A₂, hA₂0, hA₂⟩ := SobolevSpace.Approximation.exists_abs_laplacian_radialCutoff_le (n := 2)
  set K : ℝ := 1 + 8 * (A₀ + A₁) + 8 * A₂ + 9 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨(4 ^ 6)⁻¹, C₅ * K, by positivity, by positivity, ?_⟩
  intro c S M B ω φ hS hcS hM hB hgrad x hx hx2
  have hc := hS.scale_pos
  have hS1 := hS.one_le
  have hc6 : c < (4 ^ 6)⁻¹ := by nlinarith
  have hM0 : 0 ≤ M := IncompressibleFlow.nonneg_of_weighted_le hM
  set R := cutoffRadius c 4 with hRdef
  have hR : 0 < R := cutoffRadius_pos hc 4
  have hcR : c * R = (4 ^ 4)⁻¹ := mul_cutoffRadius hc.ne' 4
  have hR16 : 16 ≤ R := by
    by_contra h
    have : c * R < c * 16 := mul_lt_mul_of_pos_left (not_le.mp h) hc
    norm_num at hcR hc6
    linarith
  -- the localized source and its properties
  set F : ℝ^2 → ℝ := fun y ↦ localCutoff c 4 y * weightedVorticity c ω y -
    commutatorSource c 4 φ y - potentialSource c 4 φ y with hFdef
  have h4 : (1 : ℕ) ≤ 4 := by norm_num
  have hFc : Continuous F :=
    ((continuous_localizedVorticity hS.continuous).sub
      (contDiff_commutatorSource hc h4 hS.stream.contDiff).continuous).sub
      (contDiff_potentialSource hc h4 hS.stream.contDiff).continuous
  have hFcs : HasCompactSupport F :=
    ((hasCompactSupport_localizedVorticity hc ω).sub
      (hasCompactSupport_commutatorSource hc φ)).sub (hasCompactSupport_potentialSource hc φ)
  have hFodd : ∀ y : ℝ^2, 0 < y 1 → F (𝐑 0 y) = -F y := by
    intro y hy
    simp only [hFdef]
    rw [localizedVorticity_coordinateReflection hS.odd hy.le,
      commutatorSource_coordinateReflection hc h4 hS.stream hy,
      potentialSource_coordinateReflection hS.stream hy.le]
    ring
  have hFM : ∀ y : ℝ^2, 0 < y 1 → |F y| * (‖y‖ ^ (-α) + ‖y‖ ^ β) ≤ K * (B + M) := by
    intro y hy
    refine (abs_localizedSource_mul_le hS hc6 hα hα2 hβ hβ1 hM hB hgrad
      (fun z ↦ hA₀ R hR z) (fun z ↦ hA₁ R hR z) (fun z ↦ hA₂ R hR z) hy).trans ?_
    rw [hK]
    nlinarith [mul_nonneg hA₀0 hB, mul_nonneg hA₁0 hB, mul_nonneg hA₂0 hB,
      mul_nonneg hA₀0 hM0, mul_nonneg hA₁0 hM0, mul_nonneg hA₂0 hM0]
  have hrep := localizedStream_eqOn_greenPotential hc h4 hS.stream (ω := ω)
  have hGd : Differentiable ℝ (halfSpaceGreenPotential F) :=
    differentiable_halfSpaceGreenPotential hFc hFcs
  have hloc2 : ContDiff ℝ 2 (fun y ↦ weightedStream c φ y * localCutoff c 4 y) :=
    contDiff_localizedStream hc h4 hS.stream.contDiff
  -- χ₄ = 1 on the disc of radius R₄
  have hlocal : ∀ z : ℝ^2, ‖z‖ < R →
      weightedStream c φ =ᶠ[𝓝 z] fun y ↦ weightedStream c φ y * localCutoff c 4 y := by
    intro z hz
    filter_upwards [isOpen_ball.mem_nhds (show z ∈ ball (0 : ℝ^2) R by simpa using hz)]
      with y hy
    rw [localCutoff_eq_one hc (le_of_lt (mem_ball_zero_iff.mp hy)), mul_one]
  -- the coefficient
  have hmix : (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (weightedStream c φ))) 0 = mixedCoefficient F := by
    have hl0 := hlocal 0 (by simpa using hR)
    have h1 : (∂[(1 : Fin 2)] (weightedStream c φ)) =ᶠ[𝓝 0]
        (∂[(1 : Fin 2)] (fun y ↦ weightedStream c φ y * localCutoff c 4 y)) := by
      filter_upwards [hl0.fderiv (𝕜 := ℝ)] with y hy
      change fderiv ℝ _ y _ = fderiv ℝ _ y _
      rw [hy]
    rw [partialDeriv_congr_nhds 0 h1]
    have hL := hasFDerivAt_fderiv_greenPotential_zero hFc hFcs hFodd hα hβ hFM
    have hGx : DifferentiableAt ℝ (∂[(1 : Fin 2)] (halfSpaceGreenPotential F)) 0 :=
      hL.differentiableAt.clm_apply (differentiableAt_const _)
    have hfx : DifferentiableAt ℝ (∂[(1 : Fin 2)]
        (fun y ↦ weightedStream c φ y * localCutoff c 4 y)) 0 :=
      ((hloc2.partialDeriv 1 (k := 1) (by norm_num)).differentiable one_ne_zero) 0
    rw [mixedDeriv_eq_of_eqOn_closure_upper hrep (fun y _ ↦ (hloc2.differentiable
      (by norm_num)) y) (fun y _ ↦ hGd y) 0 1 (by simp) hfx hGx]
    exact (mixedDeriv_greenPotential_zero hFc hFcs hFodd hα hβ hFM).1
  set a := (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (weightedStream c φ))) 0 with ha
  obtain ⟨hD, hV⟩ := hC₅ F (K * (B + M)) hFc hFcs hFodd hFM x
  have hxR : ‖x‖ < R := by linarith
  have hxcl : x ∈ closure (HalfSpace.upper 2) := by rw [closure_upper_two]; exact hx
  constructor
  · have hl := (hlocal x hxR).sub (Filter.EventuallyEq.rfl (f := fun y : ℝ^2 ↦ a * (y 0 * y 1)))
    rw [show (fun y : ℝ^2 ↦ weightedStream c φ y - a * (y 0 * y 1)) =
      (weightedStream c φ - fun y ↦ a * (y 0 * y 1)) from rfl, hl.fderiv_eq]
    have heq : EqOn ((fun y ↦ weightedStream c φ y * localCutoff c 4 y) -
        fun y ↦ a * (y 0 * y 1))
        (fun y ↦ halfSpaceGreenPotential F y - mixedCoefficient F * (y 0 * y 1))
        (closure (HalfSpace.upper 2)) := by
      intro y hy
      have h := hrep hy
      simp only at h
      simp only [Pi.sub_apply]
      rw [h, hmix]
    rw [fderiv_eq_of_eqOn_closure_upper heq hx
      (((hloc2.differentiable (by norm_num)) x).sub
        (hasFDerivAt_mixedMonomial a x).differentiableAt)
      ((hGd x).sub (hasFDerivAt_mixedMonomial _ x).differentiableAt)]
    calc _ ≤ C₅ * (K * (B + M)) * ‖x‖ ^ (1 + α) := hD
      _ = C₅ * K * (B + M) * ‖x‖ ^ (1 + α) := by ring
  · have hvx : weightedStream c φ x = halfSpaceGreenPotential F x := by
      have h := hrep hxcl
      simp only at h
      rw [← h, localCutoff_eq_one hc hxR.le, mul_one]
    rw [hvx, hmix]
    calc _ ≤ C₅ * (K * (B + M)) * ‖x‖ ^ (2 + α) := hV
      _ = C₅ * K * (B + M) * ‖x‖ ^ (2 + α) := by ring

/-- Lowering the decay exponent: for `0 ≤ β₀ ≤ β` the weight `r^{-α} + r^{β₀}` is
at most twice `r^{-α} + r^β`, so a weighted bound with `β` gives one with `β₀` and `2M`. -/
theorem weighted_le_two_mul_of_le {f : ℝ^2 → ℝ} {α β β₀ M : ℝ} (hα : 0 ≤ α) (hβ₀ : 0 ≤ β₀)
    (hβ₀β : β₀ ≤ β)
    (hM : ∀ y : ℝ^2, 0 < y 1 → |f y| * (‖y‖ ^ (-α) + ‖y‖ ^ β) ≤ M) :
    ∀ y : ℝ^2, 0 < y 1 → |f y| * (‖y‖ ^ (-α) + ‖y‖ ^ β₀) ≤ 2 * M := by
  intro y hy
  have hpos : 0 < ‖y‖ := by
    have : |y 1| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y 1
    rw [abs_of_pos hy] at this; linarith
  have hw : ‖y‖ ^ (-α) + ‖y‖ ^ β₀ ≤ 2 * (‖y‖ ^ (-α) + ‖y‖ ^ β) := by
    have ha : 0 ≤ ‖y‖ ^ (-α) := (Real.rpow_pos_of_pos hpos _).le
    have hb : 0 ≤ ‖y‖ ^ β := (Real.rpow_pos_of_pos hpos _).le
    rcases le_total ‖y‖ 1 with h1 | h1
    · have : ‖y‖ ^ β₀ ≤ 1 := Real.rpow_le_one hpos.le h1 hβ₀
      have : 1 ≤ ‖y‖ ^ (-α) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hpos h1 (by linarith)
      linarith
    · have : ‖y‖ ^ β₀ ≤ ‖y‖ ^ β := Real.rpow_le_rpow_of_exponent_le h1 hβ₀β
      linarith
  calc |f y| * (‖y‖ ^ (-α) + ‖y‖ ^ β₀) ≤ |f y| * (2 * (‖y‖ ^ (-α) + ‖y‖ ^ β)) :=
        mul_le_mul_of_nonneg_left hw (abs_nonneg _)
    _ = 2 * (|f y| * (‖y‖ ^ (-α) + ‖y‖ ^ β)) := by ring
    _ ≤ 2 * M := by linarith [hM y hy]

/-- **Part I, Proposition 6.8.** For `0 < α < 2` and `β > 0` there are `ν < 1/32` and `C` such
that, whenever `C_l (1 + S) < ν` and `|Ω†(y)| (|y|^{-α} + |y|^β) ≤ M` on the open upper
half-plane, for `|x| ≤ 2` in the closed upper half-plane

`|∇(φ† - x y ∂_xy φ†(0))(x)| ≤ C M |x|^{1+α}`,   `|φ† - x y ∂_xy φ†(0)| ≤ C M |x|^{2+α}`.

The gradient bound it uses is Proposition 6.6 (`exists_norm_fderiv_weightedStream_le`), applied
with the exponent `β₀ = min(β, 1/2)`, whose weighted norm is at most twice the given one. -/
theorem exists_weightedStream_sub_mixed_le {α β : ℝ} (hα : 0 < α) (hα2 : α < 2) (hβ : 0 < β) :
    ∃ ν C : ℝ, 0 < ν ∧ ν < 1 / 32 ∧ 0 ≤ C ∧
      ∀ ⦃c S M : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S ω φ → c * (1 + S) < ν →
        (∀ y : ℝ^2, 0 < y 1 → |weightedVorticity c ω y| * (‖y‖ ^ (-α) + ‖y‖ ^ β) ≤ M) →
        ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 2 →
          ‖fderiv ℝ (fun y ↦ weightedStream c φ y -
              (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (weightedStream c φ))) 0 * (y 0 * y 1)) x‖ ≤
            C * M * ‖x‖ ^ (1 + α) ∧
          |weightedStream c φ x -
              (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (weightedStream c φ))) 0 * (x 0 * x 1)| ≤
            C * M * ‖x‖ ^ (2 + α) := by
  set β₀ := min β (1 / 2) with hβ₀
  have hβ₀0 : 0 < β₀ := lt_min hβ (by norm_num)
  have hβ₀1 : β₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨ν₁, C₁, hν₁, hν₁32, hC₁, h66⟩ := exists_norm_fderiv_weightedStream_le hα hβ₀0 hβ₀1
  obtain ⟨ν₂, C₂, hν₂, hC₂, hcore⟩ := exists_expansion_of_gradient_bound hα hα2 hβ₀0 hβ₀1
  refine ⟨min ν₁ ν₂, 2 * C₂ * (C₁ + 1), lt_min hν₁ hν₂, (min_le_left _ _).trans_lt hν₁32,
    by positivity, ?_⟩
  intro c S M ω φ hS hν hM x hx hx2
  have hM₀ := weighted_le_two_mul_of_le hα.le hβ₀0.le (min_le_left _ _) hM
  have hM0 : 0 ≤ M := IncompressibleFlow.nonneg_of_weighted_le hM
  have hgrad := (h66 hS (hν.trans_le (min_le_left _ _)) hM₀).1
  have hB : 0 ≤ C₁ * (2 * M) := by positivity
  have h := hcore hS (hν.trans_le (min_le_right _ _)) hM₀ hB
    (fun x hx hxR ↦ by simpa only [mul_assoc] using hgrad x hx hxR) x hx hx2
  have hsum : C₂ * (C₁ * (2 * M) + 2 * M) = 2 * C₂ * (C₁ + 1) * M := by ring
  rw [hsum] at h
  exact h

end Euler.BoundaryBlowup
