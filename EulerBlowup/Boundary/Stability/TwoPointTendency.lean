/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.OnePointBounds
public import EulerBlowup.Boundary.Stability.PlanarTail
public import EulerBlowup.Boundary.Stability.VelocityTermSupport

/-!
# The comparison forcing in the Hölder weights

## Motivation

The two-point bounds need the difference of the Euler and the Boussinesq right sides at single
points, measured in the Hölder weights `ψⱼ`. The one-point comparisons bound this difference
in the growing weights of the energy. Is it also small in the Hölder weights? (step 4 of the
Euler outline, the comparison of Part I, Sections 6.4.4-6.4.9; question `bb-euler`)

## The idea

The two-point estimates compare the Euler right side `R^E` with the Boussinesq right side
`R^B` at the Euler state; their difference is the comparison forcing `Comp` of the one-point
estimates (`SplitHistory.IsComparisonPoint.holderTendency_sub_planarTendency`). This module
bounds `Comp` with the Hölder weight `ψⱼ` at the points of the active region, the field
`tendencyPoint` of `TwoPointComparisons`, from the comparisons of `InnerComparisons` and
`OnePointComparisons`.

`Comp` is the jet-corrected residual difference, the jet-corrected operator difference on
`Ŵ₂`, the rate difference and the stretching difference on `W₁`, the coupling difference, the
jet-corrected velocity term difference on `Ŵ₂` and the differences of the linear-mode
coefficients. The comparisons bound them in the growing weights of `E_{4,m}`; the Hölder
weight is within them, `ψⱼ ≤ 600 φ_{g,j,m}` (`holderWeight_le_mul_growWeight`,
`holderWeight_two_le_mul_farWeight`), and `|W₁ₖ| ψₖ ≤ 600 E_* Σ μ_{g,i}⁻¹` from `E_{4,m}`.
Beyond `|x| = ν/2` the finite-rank velocity difference of `ξ` vanishes
(`velocityTermDifference_duhamelSum_component_eq_zero`).

## Main results

* `InnerComparisons.exists_tendencyPointComparison`: the field `tendencyPoint` of
  `TwoPointComparisons`. From `InnerComparisons` and `OnePointComparisons` with the constant
  `K` and the threshold `ν₁ ≥ 1`, `P.Spec` and the bundle `Certificates P D B`, there are `K'`
  and `ν₁' ≥ 1` such that at every bootstrap time, for every half-plane stream `ψ` of `ω` and
  every point of the quadrant with `|y| ≤ 2 S(t)`, `μ_{h,j} |Comp_j ψⱼ|(y) ≤ K' (δ + ν^{-γ})`
  (all profiles, data and budgets with these hypotheses).
* `SplitHistory.abs_remainder_mul_holderWeight_le`: `|W₁ₖ| ψₖ ≤ 600 E_* Σ μ_{g,i}⁻¹` on the
  quadrant at a time with `E_{4,m} ≤ E_*`, for `ν ≥ 2`.
* `remainderHolderBound` (definition): the constant `600 E_* Σ μ_{g,i}⁻¹`, with
  `remainderHolderBound_nonneg`.
* `holderWeight_le_mul_componentGrowWeight`: `ψⱼ ≤ 600 φ_{g,j,m}` on the quadrant for `ν ≥ 2`.

## Relations

The pieces of the comparison forcing and their bounds at a comparison point are
`SplitHistory.comparisonForcing_component` and `SplitHistory.IsComparisonPoint.abs_pieces_le`
(`OnePointBounds.lean`). The comparisons of the weights are in `PlanarTail.lean`, and the
vanishing of the velocity term difference beyond the modes in `VelocityTermSupport.lean`.

`exists_twoPointComparisons` (`InnerInputs.lean`) uses
`InnerComparisons.exists_tendencyPointComparison` for the field `tendencyPoint`.
`ComparisonForcingHolder.lean` and `WeightTransport.lean` use
`SplitHistory.abs_remainder_mul_holderWeight_le` and `remainderHolderBound`.

## What stays open

Nothing in this module beyond its hypotheses. `InnerComparisons` and `OnePointComparisons` are
hypotheses here; they are proved in `InnerInputs.lean`. The constant
`K' = K (2400 + 7 · 600 E_* Σ μ_{g,i}⁻¹ + 600 n K)` is a formula in `K`, which is not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Sections 6.4.4-6.4.9.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup PDE IncompressibleFlow
open scoped Topology ENNReal

set_option linter.missingDocs true

variable {S : SplitHistory} {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}
  {χ : ℝ → ℝ} {ν : ℝ}

/-! ### The weights of `E_{4,m}` -/

/-- The Hölder weight is within the growing weight of `E_{4,m}`: `ψⱼ ≤ 600 φ_{g,j,m}` on the
quadrant for `ν ≥ 2`. -/
theorem holderWeight_le_mul_componentGrowWeight (j : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant)
    (hν : 2 ≤ ν) : holderWeight j x ≤ 600 * componentGrowWeight ν j x := by
  fin_cases j
  · exact holderWeight_le_mul_growWeight 0 hx
  · exact holderWeight_le_mul_growWeight 1 hx
  · change holderWeight 2 x ≤ 600 * modifiedGrowWeight ν x
    by_cases hxν : ‖x‖ < ν / 2
    · rw [modifiedGrowWeight_of_lt hxν]
      exact holderWeight_le_mul_growWeight 2 hx
    · rw [modifiedGrowWeight_of_le (not_lt.1 hxν)]
      have h := holderWeight_two_le_mul_farWeight (x := x) (by linarith [not_lt.1 hxν])
      have := farWeight_nonneg 1 x
      linarith

/-- The bound `600 E_* Σ μ_{g,i}⁻¹` of the components of `W₁` in the Hölder weights. -/
def remainderHolderBound : ℝ :=
  600 * energyThreshold * ∑ i, (growScale i : ℝ)⁻¹

/-- The bound `600 E_* Σ μ_{g,i}⁻¹` is nonnegative. -/
theorem remainderHolderBound_nonneg : 0 ≤ remainderHolderBound := by
  have h : ∀ i : Fin 3, 0 ≤ (growScale i : ℝ)⁻¹ := fun i ↦ (inv_pos.2 (growScale_pos i)).le
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  exact mul_nonneg (mul_nonneg (by norm_num) hE0) (Finset.sum_nonneg fun i _ ↦ h i)

/-- **The components of `W₁` in the Hölder weights**: at a time with `E_{4,m} ≤ E_*`, for
`ν ≥ 2`, `|W₁ₖ(x)| ψₖ(x) ≤ 600 E_* Σ μ_{g,i}⁻¹` on the quadrant: from the growing weights of
`E_{4,m}`, with the far weight of `ξ₁` beyond `ν/2`. -/
theorem SplitHistory.abs_remainder_mul_holderWeight_le {t : ℝ}
    (hEt : S.energy P χ ν t ≤ ENNReal.ofReal energyThreshold) (hν : 2 ≤ ν) {x : ℝ^2}
    (hx : x ∈ quadrant) (k : Fin 3) :
    |(S.remainder t).component k x| * holderWeight k x ≤ remainderHolderBound := by
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have hsum : ∀ i : Fin 3, 600 * energyThreshold * (growScale i : ℝ)⁻¹ ≤
      remainderHolderBound := fun i ↦ by
    have h : (growScale i : ℝ)⁻¹ ≤ ∑ i, (growScale i : ℝ)⁻¹ :=
      Finset.single_le_sum (f := fun i ↦ (growScale i : ℝ)⁻¹)
        (fun i _ ↦ (inv_pos.2 (growScale_pos i)).le) (Finset.mem_univ i)
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hg : ∀ i : Fin 3, (i = 2 → ‖x‖ < ν / 2) →
      |(S.remainder t).component i x| * holderWeight i x ≤ remainderHolderBound := by
    intro i hi
    have hw := (abs_mul_weight_le_of_modifiedEnergy₄ hE0 hEt hx i hi).2
    have hψ := holderWeight_le_mul_growWeight i hx
    have hμ := growScale_pos i
    refine le_trans ?_ (hsum i)
    rw [← div_eq_mul_inv, le_div_iff₀ hμ]
    calc |(S.remainder t).component i x| * holderWeight i x * growScale i
        ≤ |(S.remainder t).component i x| * (600 * growWeight i x) * growScale i := by
          gcongr
      _ = 600 * (growScale i * (|(S.remainder t).component i x| * growWeight i x)) := by ring
      _ ≤ 600 * energyThreshold := by linarith
  by_cases hk : k = 2 → ‖x‖ < ν / 2
  · exact hg k hk
  · push Not at hk
    obtain ⟨rfl, hxν⟩ := hk
    have h1 : 1 ≤ ‖x‖ := by linarith
    have hξ := SplitHistory.abs_remainder_xi_mul_farWeight_le hEt 1 (x := x) ⟨hx, hxν⟩
    have hψ := holderWeight_two_le_mul_farWeight h1
    have hμ := growScale_pos 2
    refine le_trans ?_ (hsum 2)
    change |(S.remainder t).xi x| * holderWeight 2 x ≤ _
    calc |(S.remainder t).xi x| * holderWeight 2 x
        ≤ |(S.remainder t).xi x| * (300 * farWeight 1 x) :=
          mul_le_mul_of_nonneg_left hψ (abs_nonneg _)
      _ = 300 * (|(S.remainder t).xi x| * farWeight 1 x) := by ring
      _ ≤ 300 * (energyThreshold / growScale 2) := by gcongr
      _ ≤ 600 * energyThreshold * (growScale 2 : ℝ)⁻¹ := by
          rw [div_eq_mul_inv]
          have := inv_pos.2 hμ
          nlinarith

/-! ### The field `tendencyPoint` -/

/-- Seven pieces with a nonnegative weight: `|a + b + c + d + e + f - g| w` is at most the sum of
the bounds of the pieces. -/
private theorem abs_seven_mul_le {a b c d e f g w A₁ A₂ A₃ A₄ A₅ A₆ A₇ : ℝ} (hw : 0 ≤ w)
    (h₁ : |a| * w ≤ A₁) (h₂ : |b| * w ≤ A₂) (h₃ : |c| * w ≤ A₃) (h₄ : |d| * w ≤ A₄)
    (h₅ : |e| * w ≤ A₅) (h₆ : |f| * w ≤ A₆) (h₇ : |g| * w ≤ A₇) :
    |a + b + c + d + e + f - g| * w ≤ A₁ + A₂ + A₃ + A₄ + A₅ + A₆ + A₇ := by
  have hs : |a + b + c + d + e + f - g| ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| := by
    have e1 := abs_sub (a + b + c + d + e + f) g
    have e2 := abs_add_le (a + b + c + d + e) f
    have e3 := abs_add_le (a + b + c + d) e
    have e4 := abs_add_le (a + b + c) d
    have e5 := abs_add_le (a + b) c
    have e6 := abs_add_le a b
    linarith
  calc |a + b + c + d + e + f - g| * w
      ≤ (|a| + |b| + |c| + |d| + |e| + |f| + |g|) * w := mul_le_mul_of_nonneg_right hs hw
    _ = |a| * w + |b| * w + |c| * w + |d| * w + |e| * w + |f| * w + |g| * w := by ring
    _ ≤ _ := by linarith

/-- A piece bounded in the growing weight of `E_{4,m}` is bounded in the Hölder weight. -/
private theorem abs_mul_holderWeight_le_of_grow {j : Fin 3} {x : ℝ^2} (hx : x ∈ quadrant)
    (hν : 2 ≤ ν) {f ε : ℝ} (h : |f| * componentGrowWeight ν j x ≤ ε) :
    |f| * holderWeight j x ≤ 600 * ε := by
  calc |f| * holderWeight j x ≤ |f| * (600 * componentGrowWeight ν j x) :=
        mul_le_mul_of_nonneg_left (holderWeight_le_mul_componentGrowWeight j hx hν) (abs_nonneg _)
    _ = 600 * (|f| * componentGrowWeight ν j x) := by ring
    _ ≤ 600 * ε := by linarith

/-- A piece bounded in the growing weight `φ_{g,j}` is bounded in the Hölder weight. -/
private theorem abs_mul_holderWeight_le_of_growWeight {j : Fin 3} {x : ℝ^2} (hx : x ∈ quadrant)
    {f ε : ℝ} (h : |f| * growWeight j x ≤ ε) : |f| * holderWeight j x ≤ 600 * ε := by
  calc |f| * holderWeight j x ≤ |f| * (600 * growWeight j x) :=
        mul_le_mul_of_nonneg_left (holderWeight_le_mul_growWeight j hx) (abs_nonneg _)
    _ = 600 * (|f| * growWeight j x) := by ring
    _ ≤ 600 * ε := by linarith

/-- **The field `tendencyPoint` of `TwoPointComparisons`** from the comparisons, Part I, Sections
6.4.4-6.4.9: given `InnerComparisons` and `OnePointComparisons` with the constant `K` and the
threshold `ν₁ ≥ 1`, from `P.Spec` and the bundle, under the bootstrap premise on
`[0, t]`, at the points of the quadrant with `|y| ≤ 2 S(t)`, for every half-plane stream `ψ` of
`ω`, `μ_{h,j} |Comp_j ψⱼ|(y) ≤ K' (δ + ν^{-γ})` with
`K' = K (2400 + 7 · 600 E_* Σ μ_{g,i}⁻¹ + 600 n K)`, `n` the rank of the velocity approximation.
The residual, finite-rank and coupling differences are bounded in `φ_{g,j,m}`, the rate and the
stretching differences by `3ε|W₁ⱼ|` and `3ε|W₁ⱼ| + ε|W₁ₖ|` (`ψ₂ = ψ₃`), the finite-rank velocity
difference in `φ_{g,j}` inside `ν/2` and zero beyond, and the linear modes by `n ε K`. The
two-point bounds use it on the pairs that leave the active disc: there the Hölder difference of
`(R^E - R^B) ψⱼ` is bounded by `|Comp_j ψⱼ|` at the inner point and `|R^B ψⱼ|` at the outer
point. -/
theorem InnerComparisons.exists_tendencyPointComparison {ν₂ K ν₁ γ : ℝ}
    (IC : InnerComparisons P D B χ ν₂ K ν₁ γ) (OC : OnePointComparisons P D B χ ν₂ K ν₁ γ)
    (hP : P.Spec) (C : Certificates P D B) (hK : 0 ≤ K) (hν₁ : 1 ≤ ν₁) :
    ∃ K' ν₁', 0 ≤ K' ∧ 1 ≤ ν₁' ∧ ∀ ν, ν₁' ≤ ν → ∀ δ, δ ≤ ν₁'⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ ψ,
        IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ → ∀ j,
        ∀ y ∈ quadrant, ‖y‖ ≤ 2 * S.support t →
          (holderScale j : ℝ) *
              |(S.comparisonForcing P D χ ν ψ t).component j y * holderWeight j y| ≤
            K' * (δ + ν ^ (-γ)) := by
  have hEψ := remainderHolderBound_nonneg
  have hn : (0 : ℝ) ≤ D.approx.rank := Nat.cast_nonneg _
  refine ⟨K * (2400 + 7 * remainderHolderBound + 600 * D.approx.rank * K),
    max ν₁ (max 42 (4 * B.spaceTime.support + 3)), by positivity,
    hν₁.trans (le_max_left _ _), fun ν hν δ hδ S t ht ψ hψ j y hy hyS ↦ ?_⟩
  -- the thresholds
  have hν1 : ν₁ ≤ ν := (le_max_left _ _).trans hν
  have hν42 : 42 ≤ ν := ((le_max_left _ _).trans (le_max_right _ _)).trans hν
  have hνL : 4 * B.spaceTime.support + 3 ≤ ν :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hν
  have hδ1 : δ ≤ ν₁⁻¹ := hδ.trans (inv_anti₀ (by linarith) (le_max_left _ _))
  have hν0 : 0 < ν := by linarith
  have hν2 : 2 ≤ ν := by linarith
  have hs := ht.history.toIsSupportedHistory
  have hEt : S.energy P χ ν t ≤ ENNReal.ofReal energyThreshold :=
    (le_iSup₂ (f := fun s (_ : s ∈ Icc 0 t) ↦ S.energy P χ ν s) t
      ⟨ht.mem.1, le_rfl⟩).trans ht.energy_lt.le
  have hEf : S.energy P χ ν t ≠ ⊤ := (hEt.trans_lt ENNReal.ofReal_lt_top).ne
  have hct : S.IsComparisonTime P D χ ν ν₂ δ t := ⟨ht.history, ht.mem, hEt⟩
  have h := hs.isComparisonPoint hP C hν0 ht.mem hEf hψ hy.2 (hs.scale_mul_lt_one ht.mem hyS).ne
  have hR4 := hs.norm_lt_cutoffRadius ht.mem hyS
  set σ := δ + ν ^ (-γ) with hσdef
  have hσ : 0 ≤ σ := add_nonneg hs.delta_pos.le (Real.rpow_nonneg hν0.le _)
  set ε := K * σ with hεdef
  have hε : 0 ≤ ε := mul_nonneg hK hσ
  -- the velocity comparisons at `y`
  have hPV := (IC.profileVelocity ν hν1 δ hδ1 S t hct).1 y hy hR4
  have hPR := (IC.profileVelocity ν hν1 δ hδ1 S t hct).2
  have hUV := IC.perturbationVelocity ν hν1 δ hδ1 S t ht ψ hψ y hy hR4
  have hst := IC.strain ν hν1 δ hδ1 S t ht
  obtain ⟨hrate, hstretch, -, -⟩ := h.abs_pieces_le hP hψ hy hPV hPR hUV hst
  have hψ0 : 0 ≤ holderWeight j y :=
    (holderWeight_pos j (Boussinesq.BoundaryBlowup.ne_zero_of_mem_quadrant hy)).le
  have hW := fun k ↦ S.abs_remainder_mul_holderWeight_le hEt hν2 hy k
  have h12 : holderWeight 1 y = holderWeight 2 y := by rw [holderWeight_one_eq_two]
  -- the pieces
  have pres := abs_mul_holderWeight_le_of_grow hy hν2
    ((IC.residual ν hν1 δ hδ1 S t hct j).grow y hy)
  have pfr := abs_mul_holderWeight_le_of_grow hy hν2
    ((IC.finiteRank ν hν1 δ hδ1 S t ht j).grow y hy)
  have pcoup := abs_mul_holderWeight_le_of_grow hy hν2
    ((IC.coupling ν hν1 δ hδ1 S t hct _ h.remainderStream j).grow y hy)
  have prate : |(rateDifference P (S.scale t) (S.profileStream t) (S.remainder t)).component j y| *
      holderWeight j y ≤ 3 * ε * remainderHolderBound := by
    calc _ ≤ 3 * ε * |(S.remainder t).component j y| * holderWeight j y :=
          mul_le_mul_of_nonneg_right (hrate j) hψ0
      _ = 3 * ε * (|(S.remainder t).component j y| * holderWeight j y) := by ring
      _ ≤ 3 * ε * remainderHolderBound := mul_le_mul_of_nonneg_left (hW j) (by positivity)
  have pstretch : |(rescaledStretch (S.scale t) (S.stream t) (S.remainder t) -
      stretchTerm (streamVelocity ψ) (streamStrain ψ) (S.remainder t)).component j y| *
        holderWeight j y ≤ 4 * ε * remainderHolderBound := by
    obtain ⟨s0, s1, s2⟩ := hstretch
    have w0 := hW 0
    have w1 := hW 1
    have w2 := hW 2
    simp only [PerturbationState.component_zero, PerturbationState.component_one,
      PerturbationState.component_two] at w0 w1 w2
    fin_cases j
    · change |(rescaledStretch (S.scale t) (S.stream t) (S.remainder t) -
        stretchTerm (streamVelocity ψ) (streamStrain ψ) (S.remainder t)).omega y| *
          holderWeight 0 y ≤ _
      calc _ ≤ ε * |(S.remainder t).omega y| * holderWeight 0 y :=
            mul_le_mul_of_nonneg_right s0 hψ0
        _ = ε * (|(S.remainder t).omega y| * holderWeight 0 y) := by ring
        _ ≤ ε * remainderHolderBound := mul_le_mul_of_nonneg_left w0 hε
        _ ≤ 4 * ε * remainderHolderBound := by nlinarith
    · change |(rescaledStretch (S.scale t) (S.stream t) (S.remainder t) -
        stretchTerm (streamVelocity ψ) (streamStrain ψ) (S.remainder t)).eta y| *
          holderWeight 1 y ≤ _
      rw [h12] at w1 ⊢
      calc _ ≤ (3 * ε * |(S.remainder t).eta y| + ε * |(S.remainder t).xi y|) *
              holderWeight 2 y := mul_le_mul_of_nonneg_right s1 (by rw [← h12]; exact hψ0)
        _ = 3 * ε * (|(S.remainder t).eta y| * holderWeight 2 y) +
              ε * (|(S.remainder t).xi y| * holderWeight 2 y) := by ring
        _ ≤ 3 * ε * remainderHolderBound + ε * remainderHolderBound :=
            add_le_add (mul_le_mul_of_nonneg_left w1 (by positivity))
              (mul_le_mul_of_nonneg_left w2 hε)
        _ = 4 * ε * remainderHolderBound := by ring
    · change |(rescaledStretch (S.scale t) (S.stream t) (S.remainder t) -
        stretchTerm (streamVelocity ψ) (streamStrain ψ) (S.remainder t)).xi y| *
          holderWeight 2 y ≤ _
      rw [h12] at w1
      calc _ ≤ (3 * ε * |(S.remainder t).xi y| + ε * |(S.remainder t).eta y|) *
              holderWeight 2 y := mul_le_mul_of_nonneg_right s2 hψ0
        _ = 3 * ε * (|(S.remainder t).xi y| * holderWeight 2 y) +
              ε * (|(S.remainder t).eta y| * holderWeight 2 y) := by ring
        _ ≤ 3 * ε * remainderHolderBound + ε * remainderHolderBound :=
            add_le_add (mul_le_mul_of_nonneg_left w2 (by positivity))
              (mul_le_mul_of_nonneg_left w1 hε)
        _ = 4 * ε * remainderHolderBound := by ring
  have pvtd : |(velocityTermDifference (S.scale t) (S.stream t) ψ
      (S.finiteRankPart P D χ ν t)).component j y| * holderWeight j y ≤ 600 * ε := by
    by_cases hj : j = 2 → ‖y‖ < ν / 2
    · exact abs_mul_holderWeight_le_of_growWeight hy
        (OC.finiteRankVelocity ν hν1 δ hδ1 S t ht ψ hψ j y ⟨hy, hj⟩ hyS).2
    · push Not at hj
      obtain ⟨-, hyν⟩ := hj
      have hR : finiteRankRadius B < ‖y‖ := by
        have : max B.spaceTime.support 0 ≤ (ν - 3) / 4 := max_le (by linarith) (by linarith)
        exact max_lt (by linarith) (by linarith)
      have hz : (velocityTermDifference (S.scale t) (S.stream t) ψ
          (S.finiteRankPart P D χ ν t)).component j y = 0 :=
        velocityTermDifference_duhamelSum_component_eq_zero C ht.mem.1 _ _ _ j hy.2 hR
      rw [hz, abs_zero, zero_mul]
      positivity
  have pmodes := abs_mul_holderWeight_le_of_growWeight hy
    (abs_modeRange_sum_mul_le (P := P) (ρ := growWeight j y) (growWeight_pos j hy).le
      (fun i ↦ IC.linearModes ν hν1 δ hδ1 S t hct i) (fun i ↦ (OC.modeRange i j y hy).2.1))
  -- the sum
  have htot := abs_seven_mul_le hψ0 pres pfr prate pcoup pstretch pvtd pmodes
  rw [← SplitHistory.comparisonForcing_component] at htot
  have hμ : (holderScale j : ℝ) ≤ 1 := by fin_cases j <;> norm_num [holderScale]
  have hμ0 : (0 : ℝ) ≤ holderScale j := by fin_cases j <;> norm_num [holderScale]
  rw [abs_mul, abs_of_nonneg hψ0]
  have hc0 : 0 ≤ |(S.comparisonForcing P D χ ν ψ t).component j y| * holderWeight j y :=
    mul_nonneg (abs_nonneg _) hψ0
  calc (holderScale j : ℝ) * (|(S.comparisonForcing P D χ ν ψ t).component j y| *
        holderWeight j y)
      ≤ 1 * (|(S.comparisonForcing P D χ ν ψ t).component j y| * holderWeight j y) :=
        mul_le_mul_of_nonneg_right hμ hc0
    _ ≤ 600 * ε + 600 * ε + 3 * ε * remainderHolderBound + 600 * ε +
          4 * ε * remainderHolderBound + 600 * ε + 600 * (D.approx.rank * ε * K) := by
        rw [one_mul]; exact htot
    _ = K * (2400 + 7 * remainderHolderBound + 600 * D.approx.rank * K) * σ := by
        rw [hεdef]; ring

end Euler.BoundaryBlowup
