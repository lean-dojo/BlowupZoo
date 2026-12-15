/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.StrainPairingBounds
public import EulerBlowup.Boundary.Stability.ComponentBounds
public import EulerBlowup.Boundary.Stability.ModeRangeBounds
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# The envelope of the functions bounded in the norms `Xᵢ`

## Motivation

How large can a function that is bounded in a norm `Xᵢ` be at a point, and can it be integrated
against the strain kernel? The comparison of the strain scalars of the Euler energy with the
Boussinesq ones needs both answers for the terms of the comparisons and for `W₁` (step 4 of the
Euler outline; questions `bb-steps` and `bb-euler`).

## The idea

The weights of the components of `E_{4,m}` are at least `|y|⁻²/250` on the unit disc and at least
`|y|^{1/16}/250` outside it, for every `ν ≥ 2` (the modified weights of `ξ` included). So a
function `K`-bounded in `Xᵢ` (Chen and Hou, Part I, (6.76)) is at most `250 K` times the envelope
`e(y) = min(|y|², |y|^{-1/16})`, and `W₁` is at most `16750 E` times it when `E_{4,m} ≤ E`: the
growing norms enter the energy with factors `μ_{g,j} ≥ 1/67`. The strain kernel is at most
`|y|⁻²`, and `|y|⁻² e(y)` is integrable on the quadrant, so the strain pairings of such
functions are bounded (`abs_strainPairing_le_of_abs_le`; compare Part I (4.65)). The Hölder part
of the norm makes the function continuous on the quadrant, so its pairings are measurable: the
gap weight satisfies `gᵢ(h) ≥ |h|^{-1/2}/2`, so `f ψᵢ` is `1/2`-Hölder, and `ψᵢ` is continuous
and positive off the origin.

## Main results

* `continuousOn_of_holder`, `IsComponentBounded.continuousOn`: a weighted Hölder bound on a
  subset of the quadrant gives continuity there; a function bounded in `Xᵢ` is continuous on the
  quadrant (all functions).
* `componentDecayWeight_ge`, `componentGrowWeight_ge`: the lower bounds `|x|⁻²/250` of the
  decaying weights on the unit disc (all `ν ≥ 2`) and `|x|^{1/16}/250` of the growing weights
  outside it (all `ν`).
* `abs_le_strainEnvelope_of_mul_le`, `IsComponentBounded.abs_le_strainEnvelope`: `|f| ≤ 250 K e`
  at a point with the two weighted bounds, and on the quadrant for `f` bounded by `K` in `Xᵢ`
  (all functions, all `ν ≥ 2`).
* `abs_mul_componentWeight_le_of_modifiedEnergy₄`, `abs_le_strainEnvelope_of_modifiedEnergy₄`:
  the weighted bounds of `W₁` on the whole quadrant, and `|W₁ⱼ| ≤ 16750 E e` (all states with
  `E_{4,m}(W₁, W) ≤ E`; the second for `ν ≥ 2`).
* `exists_isComponentBounded_modeRange`: the ranges of the linear modes are bounded in `X₁` and
  `X₂` by one constant (all profiles with `P.Spec`, data and budgets with the bundle, all `ν`;
  the constant exists and is not computed).
* `Boussinesq.BoundaryBlowup.strainEnvelope_eq_of_le_one`,
  `Boussinesq.BoundaryBlowup.strainEnvelope_eq_of_one_le`, `le_mul_strainEnvelope_of_mul_le`: the
  envelope is `|y|²` on the unit disc and `|y|^{-1/16}` outside it, and a value with the two
  weighted bounds is below it.

## Relations

The envelope `strainEnvelope` and the bound `abs_strainPairing_le_of_abs_le` of the pairings are
in `BoussinesqBlowup/Boundary/Stability/StrainPairingBounds.lean`, where they serve the energy
`E₄`. `IsComponentBounded` and the weights of the components are defined in
`InnerComparisons.lean`; their signs and `holderWeight_bounds` are in `ComponentBounds.lean`.
The lower bound of the gap weights is `one_le_two_mul_holderGap_mul_sqrt`
(`Velocity/SourceBounds.lean`). The ranges of the modes are bounded by
`exists_abs_modeRange_mul_le` and `exists_holder_modeRange_le` (`ModeRangeBounds.lean`).

`SplitHistory.exists_abs_strainPairing_remainderDeriv_sub_le` (`StrainForcingComparison.lean`)
uses `continuousOn_of_holder`, `abs_le_strainEnvelope_of_mul_le`,
`IsComponentBounded.abs_le_strainEnvelope`, `abs_le_strainEnvelope_of_modifiedEnergy₄` and
`exists_isComponentBounded_modeRange`: the pieces of the comparison forcing are below the
envelope, so their strain pairings are bounded. No other module uses the remaining results.

## What stays open

The bundle `Certificates P D B` is a hypothesis of `exists_isComponentBounded_modeRange`, and
its constant is not computed. The other statements hold for all functions with the stated
bounds.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (4.65), (6.74)-(6.76), (C.1)-(C.4).
-/

@[expose] public noncomputable section

open EuclideanSpace (abs_apply_le_norm)
namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup
open scoped ENNReal Topology

set_option linter.missingDocs true

/-! ### The envelope -/

/-- On the unit disc the envelope is `|y|²`. -/
theorem _root_.Boussinesq.BoundaryBlowup.strainEnvelope_eq_of_le_one {y : ℝ^2}
    (hy0 : 0 < ‖y‖) (hy : ‖y‖ ≤ 1) : strainEnvelope y = ‖y‖ ^ (2 : ℝ) :=
  min_eq_left ((Real.rpow_le_one hy0.le hy (by norm_num)).trans
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy0 hy (by norm_num)))

/-- Outside the unit disc the envelope is `|y|^{-1/16}`. -/
theorem _root_.Boussinesq.BoundaryBlowup.strainEnvelope_eq_of_one_le {y : ℝ^2}
    (hy : 1 ≤ ‖y‖) : strainEnvelope y = ‖y‖ ^ (-(1 / 16) : ℝ) :=
  min_eq_right ((Real.rpow_le_one_of_one_le_of_nonpos hy (by norm_num)).trans
    (Real.one_le_rpow hy (by norm_num)))

/-- **A value below the envelope**: if `v |y|⁻² ≤ A` on the unit disc and `v |y|^{1/16} ≤ A`
outside it, then `v ≤ A e(y)`. -/
theorem le_mul_strainEnvelope_of_mul_le {v A : ℝ} {y : ℝ^2} (hy0 : 0 < ‖y‖)
    (hnear : ‖y‖ ≤ 1 → v * ‖y‖ ^ (-2 : ℝ) ≤ A)
    (hfar : 1 ≤ ‖y‖ → v * ‖y‖ ^ (1 / 16 : ℝ) ≤ A) : v ≤ A * strainEnvelope y := by
  rcases le_total ‖y‖ 1 with h1 | h1
  · rw [strainEnvelope_eq_of_le_one hy0 h1]
    have hp : 0 < ‖y‖ ^ (2 : ℝ) := Real.rpow_pos_of_pos hy0 _
    have e : ‖y‖ ^ (-2 : ℝ) * ‖y‖ ^ (2 : ℝ) = 1 := by
      rw [← Real.rpow_add hy0]; norm_num
    calc v = v * ‖y‖ ^ (-2 : ℝ) * ‖y‖ ^ (2 : ℝ) := by rw [mul_assoc, e, mul_one]
      _ ≤ A * ‖y‖ ^ (2 : ℝ) := mul_le_mul_of_nonneg_right (hnear h1) hp.le
  · rw [strainEnvelope_eq_of_one_le h1]
    have hp : 0 < ‖y‖ ^ (-(1 / 16) : ℝ) := Real.rpow_pos_of_pos hy0 _
    have e : ‖y‖ ^ (1 / 16 : ℝ) * ‖y‖ ^ (-(1 / 16) : ℝ) = 1 := by
      rw [← Real.rpow_add hy0]; norm_num
    calc v = v * ‖y‖ ^ (1 / 16 : ℝ) * ‖y‖ ^ (-(1 / 16) : ℝ) := by rw [mul_assoc, e, mul_one]
      _ ≤ A * ‖y‖ ^ (-(1 / 16) : ℝ) := mul_le_mul_of_nonneg_right (hfar h1) hp.le

/-! ### Continuity from the Hölder seminorm -/

/-- **Continuity from a weighted Hölder bound**: if `|f ψᵢ(x) - f ψᵢ(z)| gᵢ(x - z) ≤ K` for the
distinct points of a set `U` of the quadrant, then `f` is continuous on `U`: `f ψᵢ` is
`1/2`-Hölder there, `|f ψᵢ(z) - f ψᵢ(x)| ≤ 2 K |z - x|^{1/2}` since `gᵢ(h) ≥ |h|^{-1/2}/2`, and
`ψᵢ` is continuous and positive off the origin. The comparison of the strain forcing uses it to
make a term measurable on a part of the quadrant. -/
theorem continuousOn_of_holder {U : Set (ℝ^2)} (hU : U ⊆ quadrant) {i : Fin 3}
    {f : ℝ^2 → ℝ} {K : ℝ}
    (h : ∀ x ∈ U, ∀ z ∈ U, x ≠ z →
      |f x * holderWeight i x - f z * holderWeight i z| * holderGap i (x - z) ≤ K) :
    ContinuousOn f U := by
  set F : ℝ^2 → ℝ := fun y ↦ f y * holderWeight i y with hFdef
  -- `f ψᵢ` is `1/2`-Hölder on `U`, because `2 gᵢ(h) |h|^{1/2} ≥ 1`
  have hF : ∀ x ∈ U, ∀ z ∈ U, |F z - F x| ≤ 2 * K * √‖z - x‖ := by
    intro x hx z hz
    by_cases hzx : z = x
    · subst hzx; simp
    · have hne : z - x ≠ 0 := sub_ne_zero.2 hzx
      have hH := h z hz x hx hzx
      have hg := one_le_two_mul_holderGap_mul_sqrt i hne
      calc |F z - F x| ≤ |F z - F x| * (2 * (holderGap i (z - x) * √‖z - x‖)) :=
            le_mul_of_one_le_right (abs_nonneg _) hg
        _ = 2 * √‖z - x‖ * (|F z - F x| * holderGap i (z - x)) := by ring
        _ ≤ 2 * √‖z - x‖ * K := mul_le_mul_of_nonneg_left hH (by positivity)
        _ = 2 * K * √‖z - x‖ := by ring
  -- so `f ψᵢ` is continuous at each point of `U`, and `f` is its quotient by `ψᵢ > 0`
  intro x hx
  have hx0 := ne_zero_of_mem_quadrant (hU hx)
  have hψc : ContinuousAt (holderWeight i) x := (holderWeight_bounds i hx0).1.continuousAt
  have hψ0 : holderWeight i x ≠ 0 := (holderWeight_pos i hx0).ne'
  have hFc : ContinuousWithinAt F U x := by
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have hc : Continuous fun z : ℝ^2 ↦ 2 * K * √‖z - x‖ :=
      continuous_const.mul (Real.continuous_sqrt.comp
        (continuous_norm.comp (continuous_id.sub continuous_const)))
    have ht : Tendsto (fun z : ℝ^2 ↦ 2 * K * √‖z - x‖) (𝓝[U] x) (𝓝 0) := by
      have := (hc.tendsto x).mono_left (nhdsWithin_le_nhds (s := U))
      simpa using this
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_nhdsWithin_of_forall fun z hz ↦ by
        rw [Real.norm_eq_abs]; exact hF x hx z hz) ht
  refine (hFc.div hψc.continuousWithinAt hψ0).congr (fun z hz ↦ ?_) ?_
  · have hz0 : holderWeight i z ≠ 0 := (holderWeight_pos i (ne_zero_of_mem_quadrant (hU hz))).ne'
    simp only [hFdef, Pi.div_apply]
    field_simp
  · simp only [hFdef, Pi.div_apply]
    field_simp

/-- **A function bounded in `Xᵢ` is continuous on the quadrant**, by the Hölder part of the norm
(`continuousOn_of_holder`). -/
theorem IsComponentBounded.continuousOn {ν : ℝ} {i : Fin 3} {f : ℝ^2 → ℝ} {K : ℝ}
    (h : IsComponentBounded ν i f K) : ContinuousOn f quadrant :=
  continuousOn_of_holder subset_rfl h.holder

/-! ### The weights of `E_{4,m}` from below -/

/-- The first summand of `φᵢ`: `|x₀|^{-1/2} p_{i1} |x|^{e_{i1}} ≤ φᵢ(x)`. -/
private theorem decayWeight_ge_first (i : Fin 3) (x : ℝ^2) :
    |x 0| ^ (-(1 / 2) : ℝ) * ((decayCoeff i 0 : ℝ) * ‖x‖ ^ (decayExponent i 0 : ℝ)) ≤
      decayWeight i x := by
  have hc : ∀ k, 0 ≤ (decayCoeff i k : ℝ) := by
    intro k; fin_cases i <;> fin_cases k <;> norm_num [decayCoeff]
  have h1 := Finset.single_le_sum (s := (Finset.univ : Finset (Fin 3)))
    (f := fun k : Fin 3 ↦ (decayCoeff i (Fin.castLE (by norm_num) k) : ℝ) *
      ‖x‖ ^ (decayExponent i (Fin.castLE (by norm_num) k) : ℝ))
    (fun k _ ↦ mul_nonneg (hc _) (Real.rpow_nonneg (norm_nonneg _) _)) (Finset.mem_univ 0)
  have h2 : 0 ≤ ∑ k : Fin 2, (decayCoeff i (Fin.natAdd 3 k) : ℝ) *
      ‖x‖ ^ (decayExponent i (Fin.natAdd 3 k) : ℝ) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc _) (Real.rpow_nonneg (norm_nonneg _) _)
  unfold decayWeight
  exact (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (abs_nonneg _) _)).trans
    (le_add_of_nonneg_right h2)

/-- The decaying weights are at least `|x|⁻²/250` on the unit disc. -/
private theorem decayWeight_ge (i : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant) (h1 : ‖x‖ ≤ 1) :
    1 / 250 * ‖x‖ ^ (-2 : ℝ) ≤ decayWeight i x := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 (ne_zero_of_mem_quadrant hx)
  have ha : 0 < |x 0| := abs_pos.2 hx.1.ne'
  have hax : |x 0| ≤ ‖x‖ := abs_apply_le_norm x 0
  have hc : (1 / 250 : ℝ) ≤ decayCoeff i 0 := by fin_cases i <;> norm_num [decayCoeff]
  have he : (decayExponent i 0 : ℝ) ≤ -(3 / 2) := by
    fin_cases i <;> norm_num [decayExponent]
  have e1 : ‖x‖ ^ (-(1 / 2) : ℝ) ≤ |x 0| ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos ha hax (by norm_num)
  have e2 : ‖x‖ ^ (-(3 / 2) : ℝ) ≤ ‖x‖ ^ (decayExponent i 0 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hx0 h1 he
  have e3 : ‖x‖ ^ (-2 : ℝ) = ‖x‖ ^ (-(1 / 2) : ℝ) * ‖x‖ ^ (-(3 / 2) : ℝ) := by
    rw [← Real.rpow_add hx0]; norm_num
  have p1 : 0 ≤ ‖x‖ ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hx0.le _
  have p2 : 0 ≤ ‖x‖ ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg hx0.le _
  refine le_trans ?_ (decayWeight_ge_first i x)
  rw [e3]
  calc 1 / 250 * (‖x‖ ^ (-(1 / 2) : ℝ) * ‖x‖ ^ (-(3 / 2) : ℝ))
      ≤ |x 0| ^ (-(1 / 2) : ℝ) * ((decayCoeff i 0 : ℝ) * ‖x‖ ^ (-(3 / 2) : ℝ)) := by
        rw [show 1 / 250 * (‖x‖ ^ (-(1 / 2) : ℝ) * ‖x‖ ^ (-(3 / 2) : ℝ)) =
          ‖x‖ ^ (-(1 / 2) : ℝ) * (1 / 250 * ‖x‖ ^ (-(3 / 2) : ℝ)) by ring]
        exact mul_le_mul e1 (mul_le_mul_of_nonneg_right hc p2) (by positivity)
          (Real.rpow_nonneg (abs_nonneg _) _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 (by linarith))
        (Real.rpow_nonneg (abs_nonneg _) _)

/-- The growing weights are at least `|x|^{1/16}/250` outside the unit disc. -/
private theorem growWeight_ge (i : Fin 3) (x : ℝ^2) (h1 : 1 ≤ ‖x‖) :
    1 / 250 * ‖x‖ ^ (1 / 16 : ℝ) ≤ growWeight i x := by
  have hc : ∀ k, 0 ≤ (growCoeff i k : ℝ) := by
    intro k; fin_cases i <;> fin_cases k <;> norm_num [growCoeff]
  have hc0 : (1 / 250 : ℝ) ≤ growCoeff i 0 := by fin_cases i <;> norm_num [growCoeff]
  have he : (1 / 16 : ℝ) ≤ growWeightExponent i 0 := by
    fin_cases i <;> norm_num [growWeightExponent]
  have h0 := Finset.single_le_sum (s := (Finset.univ : Finset (Fin 2)))
    (f := fun k : Fin 2 ↦ (growCoeff i k : ℝ) * ‖x‖ ^ (growWeightExponent i k : ℝ))
    (fun k _ ↦ mul_nonneg (hc _) (Real.rpow_nonneg (norm_nonneg _) _)) (Finset.mem_univ 0)
  have e : ‖x‖ ^ (1 / 16 : ℝ) ≤ ‖x‖ ^ (growWeightExponent i 0 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1 he
  unfold growWeight
  calc 1 / 250 * ‖x‖ ^ (1 / 16 : ℝ) ≤ (growCoeff i 0 : ℝ) * ‖x‖ ^ (growWeightExponent i 0 : ℝ) :=
        mul_le_mul hc0 e (Real.rpow_nonneg (norm_nonneg _) _) (hc 0)
    _ ≤ ∑ k : Fin 2, (growCoeff i k : ℝ) * ‖x‖ ^ (growWeightExponent i k : ℝ) := h0
    _ ≤ _ := le_add_of_nonneg_left (decayWeight_nonneg i x)

/-- **The decaying weights of `E_{4,m}` from below**: for `ν ≥ 2`, `φᵢ ≥ |x|⁻²/250` on the unit
disc of the quadrant (for `ξ` the disc lies inside `|x| ≤ ν/2`; on its boundary circle the far
weight `p₆₅ ≥ 1/250` takes over). -/
theorem componentDecayWeight_ge {ν : ℝ} (hν : 2 ≤ ν) (i : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant)
    (h1 : ‖x‖ ≤ 1) : 1 / 250 * ‖x‖ ^ (-2 : ℝ) ≤ componentDecayWeight ν i x := by
  fin_cases i
  · exact decayWeight_ge 0 hx h1
  · exact decayWeight_ge 1 hx h1
  · simp only [componentDecayWeight, Fin.reduceFinMk, Matrix.cons_val]
    by_cases hxν : ‖x‖ < ν / 2
    · rw [modifiedDecayWeight_of_lt hxν]; exact decayWeight_ge 2 hx h1
    · push Not at hxν
      have hx1 : ‖x‖ = 1 := le_antisymm h1 (by linarith)
      rw [modifiedDecayWeight_of_le hxν]
      simp only [farWeight, Matrix.cons_val_zero, hx1, Real.one_rpow]
      norm_num [decayCoeff]

/-- **The growing weights of `E_{4,m}` from below**: for every `ν`, `φ_{g,i} ≥ |x|^{1/16}/250`
outside the unit disc (for `ξ` beyond `|x| = ν/2` the far weight `p₉₂ |x|^{α_{g,n}}`). -/
theorem componentGrowWeight_ge (ν : ℝ) (i : Fin 3) {x : ℝ^2} (h1 : 1 ≤ ‖x‖) :
    1 / 250 * ‖x‖ ^ (1 / 16 : ℝ) ≤ componentGrowWeight ν i x := by
  fin_cases i
  · exact growWeight_ge 0 x h1
  · exact growWeight_ge 1 x h1
  · simp only [componentGrowWeight, Fin.reduceFinMk, Matrix.cons_val]
    by_cases hxν : ‖x‖ < ν / 2
    · rw [modifiedGrowWeight_of_lt hxν]; exact growWeight_ge 2 x h1
    · push Not at hxν
      rw [modifiedGrowWeight_of_le hxν]
      change (1 / 250 : ℝ) * ‖x‖ ^ (1 / 16 : ℝ) ≤ (growCoeff 2 1 : ℝ) * ‖x‖ ^ (growExponent : ℝ)
      have e : ‖x‖ ^ (1 / 16 : ℝ) ≤ ‖x‖ ^ (growExponent : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by norm_num [growExponent])
      have hc : (1 / 250 : ℝ) ≤ growCoeff 2 1 := by norm_num [growCoeff]
      exact mul_le_mul hc e (Real.rpow_nonneg (norm_nonneg _) _) (by linarith)

/-- **A function with the two weighted bounds at a point is below the envelope there**: for
`ν ≥ 2`, `|f(y)| φ_{M,i}(y) ≤ K` and `|f(y)| φ_{g,M,i}(y) ≤ K` give `|f(y)| ≤ 250 K e(y)`. Here
`φ_{M,i}`, `φ_{g,M,i}` are the weights of the component `i` of `E_{4,m}`. Proof: the decaying
weight is at least `|y|⁻²/250` on the unit disc and the growing weight at least `|y|^{1/16}/250`
outside it. -/
theorem abs_le_strainEnvelope_of_mul_le {ν : ℝ} {i : Fin 3} {f : ℝ^2 → ℝ} {K : ℝ}
    (hν : 2 ≤ ν) {y : ℝ^2} (hy : y ∈ quadrant) (hd : |f y| * componentDecayWeight ν i y ≤ K)
    (hg : |f y| * componentGrowWeight ν i y ≤ K) : |f y| ≤ 250 * K * strainEnvelope y := by
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 (ne_zero_of_mem_quadrant hy)
  refine le_mul_strainEnvelope_of_mul_le hy0 (fun h1 ↦ ?_) (fun h1 ↦ ?_)
  · have hw := componentDecayWeight_ge hν i hy h1
    nlinarith [abs_nonneg (f y), mul_le_mul_of_nonneg_left hw (abs_nonneg (f y))]
  · have hw := componentGrowWeight_ge ν i h1
    nlinarith [abs_nonneg (f y), mul_le_mul_of_nonneg_left hw (abs_nonneg (f y))]

/-- **A function bounded in `Xᵢ` is below the envelope**: `|f| ≤ 250 K e` on the quadrant for
`ν ≥ 2`. Its strain pairings are then at most `250 K` times the integral of `|y|⁻² e`
(`abs_strainPairing_le_of_abs_le`). Proof: `abs_le_strainEnvelope_of_mul_le` with the two sup
parts of the norm. -/
theorem IsComponentBounded.abs_le_strainEnvelope {ν : ℝ} {i : Fin 3} {f : ℝ^2 → ℝ} {K : ℝ}
    (h : IsComponentBounded ν i f K) (hν : 2 ≤ ν) {y : ℝ^2} (hy : y ∈ quadrant) :
    |f y| ≤ 250 * K * strainEnvelope y :=
  abs_le_strainEnvelope_of_mul_le hν hy (h.decay y hy) (h.grow y hy)

/-! ### The energy component -/

/-- **The weighted bounds of `W₁` on the whole quadrant**: `E_{4,m}(W₁, W) ≤ E` gives
`|W₁ⱼ| φ_{M,j} ≤ E` and `μ_{g,j} |W₁ⱼ| φ_{g,j} ≤ E` with the weights of `E_{4,m}`, the modified
weights `φ_{3,m}`, `φ_{g,3,m}` for `ξ₁`. Proof: each of these weighted sup norms is one of the
terms of the maximum that defines `E_{4,m}`. -/
theorem abs_mul_componentWeight_le_of_modifiedEnergy₄ {ν E : ℝ} {W₁ W : PerturbationState}
    (hE0 : 0 ≤ E) (hE : modifiedEnergy₄ ν W₁ W ≤ ENNReal.ofReal E) (j : Fin 3) {y : ℝ^2}
    (hy : y ∈ quadrant) :
    |W₁.component j y| * componentDecayWeight ν j y ≤ E ∧
      growScale j * (|W₁.component j y| * componentGrowWeight ν j y) ≤ E := by
  -- a weighted sup norm below the energy bounds the weighted value at the point `y`
  have hpt : ∀ {f ρ : ℝ^2 → ℝ}, weightedNorm f ρ ≤ modifiedEnergy₄ ν W₁ W →
      |f y * ρ y| ≤ E := fun {f ρ} h ↦ by
    have h' := (enorm_le_weightedNorm (f := f) (ρ := ρ) hy).trans (h.trans hE)
    rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hE0] at h'
  have hsc : ∀ {μ : ℝ} {f ρ : ℝ^2 → ℝ}, 0 < μ →
      ENNReal.ofReal μ * weightedNorm f ρ ≤ modifiedEnergy₄ ν W₁ W → μ * |f y * ρ y| ≤ E := by
    intro μ f ρ hμ h
    have h' := (mul_le_mul_of_nonneg_left (enorm_le_weightedNorm (f := f) (ρ := ρ) hy)
      (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal μ)).trans (h.trans hE)
    rwa [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hμ.le,
      ENNReal.ofReal_le_ofReal_iff hE0] at h'
  -- the six weighted sup norms of `W₁` are terms of the maximum `E_{4,m}`
  have kd : ∀ i : Fin 2, weightedNorm (W₁.component (Fin.castLE (by norm_num) i))
      (decayWeight (Fin.castLE (by norm_num) i)) ≤ modifiedEnergy₄ ν W₁ W := fun i ↦
    (le_iSup (fun i : Fin 2 ↦ weightedNorm (W₁.component (Fin.castLE (by norm_num) i))
      (decayWeight (Fin.castLE (by norm_num) i))) i).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  have kg : ∀ i : Fin 2, ENNReal.ofReal (growScale (Fin.castLE (by norm_num) i)) *
      weightedNorm (W₁.component (Fin.castLE (by norm_num) i))
        (growWeight (Fin.castLE (by norm_num) i)) ≤ modifiedEnergy₄ ν W₁ W := fun i ↦
    (le_iSup (fun i : Fin 2 ↦ ENNReal.ofReal (growScale (Fin.castLE (by norm_num) i)) *
      weightedNorm (W₁.component (Fin.castLE (by norm_num) i))
        (growWeight (Fin.castLE (by norm_num) i))) i).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  have xd : weightedNorm W₁.xi (modifiedDecayWeight ν) ≤ modifiedEnergy₄ ν W₁ W :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_left _ _).trans (le_max_right _ _)))
  have xg : ENNReal.ofReal (growScale 2) * weightedNorm W₁.xi (modifiedGrowWeight ν) ≤
      modifiedEnergy₄ ν W₁ W :=
    (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_left _ _).trans (le_max_right _ _)))
  have hμ : ∀ k : Fin 3, (0 : ℝ) < growScale k := by
    intro k; fin_cases k <;> norm_num [growScale]
  -- the three components; `ξ₁` has the modified weights
  fin_cases j
  · have h1 := hpt (kd 0)
    have h2 := hsc (hμ 0) (kg 0)
    rw [abs_mul, abs_of_nonneg (decayWeight_nonneg _ _)] at h1
    rw [abs_mul, abs_of_nonneg (growWeight_nonneg _ _)] at h2
    exact ⟨h1, h2⟩
  · have h1 := hpt (kd 1)
    have h2 := hsc (hμ 1) (kg 1)
    rw [abs_mul, abs_of_nonneg (decayWeight_nonneg _ _)] at h1
    rw [abs_mul, abs_of_nonneg (growWeight_nonneg _ _)] at h2
    exact ⟨h1, h2⟩
  · have hd0 : 0 ≤ modifiedDecayWeight ν y := componentDecayWeight_nonneg ν 2 y
    have hg0 : 0 ≤ modifiedGrowWeight ν y := componentGrowWeight_nonneg ν 2 y
    have h1 := hpt xd
    have h2 := hsc (hμ 2) xg
    rw [abs_mul, abs_of_nonneg hd0] at h1
    rw [abs_mul, abs_of_nonneg hg0] at h2
    exact ⟨h1, h2⟩

/-- **`W₁` is below the envelope**: for `ν ≥ 2` and `E_{4,m}(W₁, W) ≤ E`,
`|W₁ⱼ| ≤ 16750 E e` on the quadrant for every component (`μ_{g,j} ≥ 1/67`). The comparison of the
strain forcing uses it for the terms that are products with `W₁`. Proof: the weighted bounds of
`abs_mul_componentWeight_le_of_modifiedEnergy₄` and the lower bounds of the weights. -/
theorem abs_le_strainEnvelope_of_modifiedEnergy₄ {ν E : ℝ} {W₁ W : PerturbationState}
    (hν : 2 ≤ ν) (hE0 : 0 ≤ E) (hE : modifiedEnergy₄ ν W₁ W ≤ ENNReal.ofReal E) (j : Fin 3)
    {y : ℝ^2} (hy : y ∈ quadrant) : |W₁.component j y| ≤ 16750 * E * strainEnvelope y := by
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 (ne_zero_of_mem_quadrant hy)
  obtain ⟨hd, hg⟩ := abs_mul_componentWeight_le_of_modifiedEnergy₄ hE0 hE j hy
  have hμ : (1 / 67 : ℝ) ≤ growScale j := by fin_cases j <;> norm_num [growScale]
  have ha := abs_nonneg (W₁.component j y)
  refine le_mul_strainEnvelope_of_mul_le hy0 (fun h1 ↦ ?_) (fun h1 ↦ ?_)
  · have hw := componentDecayWeight_ge hν j hy h1
    nlinarith [mul_le_mul_of_nonneg_left hw ha]
  · have hw := componentGrowWeight_ge ν j h1
    have hw0 := componentGrowWeight_nonneg ν j y
    have hp : 0 ≤ |W₁.component j y| * componentGrowWeight ν j y := mul_nonneg ha hw0
    nlinarith [mul_le_mul_of_nonneg_left hw ha, mul_le_mul_of_nonneg_right hμ hp]

/-! ### The ranges of the linear modes -/

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}

/-- **The ranges of the linear modes are bounded in `X₁` and `X₂`**: with the certificate bundle,
one constant bounds the weighted sup norms (`exists_abs_modeRange_mul_le`) and the weighted Hölder
seminorms (`exists_holder_modeRange_le`) of the `ω` and `η` components of every range `F̄ᵢ`, for
every `ν` (the weights of these components do not depend on `ν`). The comparison of the strain
forcing uses it for the differences of the linear modes. -/
theorem exists_isComponentBounded_modeRange (hP : P.Spec) (C : Certificates P D B) :
    ∃ M, 0 ≤ M ∧ ∀ (ν : ℝ) i (j : Fin 3), j ≠ 2 →
      IsComponentBounded ν j ((P.modeRange D.approx i).component j) M := by
  obtain ⟨K, hK, hKb⟩ := exists_abs_modeRange_mul_le hP C
  obtain ⟨M, hM, hMb⟩ := exists_holder_modeRange_le hP C
  refine ⟨max K M, le_max_of_le_left hK, fun ν i j hj ↦ ?_⟩
  have hw : componentDecayWeight ν j = decayWeight j ∧ componentGrowWeight ν j = growWeight j := by
    fin_cases j
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd rfl hj
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx z hz _ ↦ ?_⟩
  · rw [hw.1]; exact (hKb i j x hx).1.trans (le_max_left _ _)
  · rw [hw.2]; exact (hKb i j x hx).2.1.trans (le_max_left _ _)
  · exact (hMb i j x hx z hz).trans (le_max_right _ _)

end Euler.BoundaryBlowup
