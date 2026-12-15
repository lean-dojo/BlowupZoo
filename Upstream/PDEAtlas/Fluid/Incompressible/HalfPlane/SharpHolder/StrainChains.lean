/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import PDE.Fluid.Incompressible.HalfPlane.SharpHolder.StrainConstantCells
public import Upstream.PDEAtlas.Analysis.Integration.CellChains

/-!
# The constant `C₁(b)` from a chain of slabs

## Motivation

The walk over slabs `strainSlabWalk` bounds `∫ M` over one interval of heights in one evaluation.
A bound of `C₁(b)` at many ends `b`, as in the table of Chen and Hou, and a kernel check of one
slab at a time ask for a chain instead (`PDE.Analysis.chainStepOk`): the heights
`2^-17 = z₀ < z₁ < …` with the partial sums `S_m` of the slab values.

## Main definitions

* `strainRowBound N S`: `2^-15 + 8 · 2^-15 + (N + S)/2^64`, the bound of `∫_0^z M` at a row
  `(z, S)` of a chain above the bottom slab of value `N`.
* `strainTopBound`: `4 · 2^-15`, the bound of `∫_{2^30}^∞ M`.
* `strainBoundOk q I t`: `0 ≤ t` and `4 I ≤ t q`, so that `(4/π) I ≤ t` when `q < π`.

## Main results

* `lintegral_strainCost_le_of_chain`: at a row `(z, S)` of a chain from `2^-17` whose steps pass,
  `∫_0^z M ≤ strainRowBound N S`.
* `lintegral_strainCost_le_of_chain_top`: at a row with `z ≥ 2^30`,
  `∫_0^∞ M ≤ strainRowBound N S + strainTopBound`.
* `strainConstant_le_of_boundOk`: `C₁(b) ≤ t` from a bound `I` of `∫ M` over a set that contains
  `(0, b)`, a rational `q < π` and `strainBoundOk q I t`.
-/

@[expose] public section

open MeasureTheory Set PDE.Analysis
open scoped ENNReal

namespace IncompressibleFlow.SharpHolder

/-- The bound `2^-15 + 8 · 2^-15 + (N + S)/2^64` of `∫_0^z M` at a row `(z, S)` of a chain of
slabs above the bottom slab of value `N`: the corner strip of `lintegral_bottom_le`, the far right
`s₁ > 2^30` of `lintegral_strainCostIntegrand_far_right_le`, the bottom slab and the slabs below
`z`. -/
def strainRowBound (N S : ℤ) : ℚ := 1 / 2 ^ 15 + 8 / 2 ^ 15 + (N + S) / 2 ^ 64

/-- The bound `4 · 2^-15 = 4/√(2^30)` of the far top `∫_{2^30}^∞ M`
(`lintegral_strainCost_far_top_le`). -/
def strainTopBound : ℚ := 4 / 2 ^ 15

/-- The check that a bound `I` of `∫ M` gives `C₁ ≤ t` with a rational `q < π`: `0 ≤ t` and
`4 I ≤ t q`. -/
def strainBoundOk (q I t : ℚ) : Bool := decide (0 ≤ t ∧ 4 * I ≤ t * q)

/-- The cost of a height `s₂` splits at `s₁ = 2^30`. -/
theorem strainCost_eq_add (s₂ : ℝ) :
    strainCost s₂ = (∫⁻ s₁ in Iic (strainWalkEnd : ℝ), strainCostIntegrand s₂ s₁) +
      ∫⁻ s₁ in Ioi (strainWalkEnd : ℝ), strainCostIntegrand s₂ s₁ := by
  rw [strainCost_eq, ← lintegral_add_compl _ measurableSet_Iic, compl_Iic]

/-- `√(2^30) = 2^15`. -/
theorem sqrt_strainWalkEnd : Real.sqrt (strainWalkEnd : ℝ) = 2 ^ 15 := by
  rw [show ((strainWalkEnd : ℚ) : ℝ) = (2 ^ 15) ^ 2 by norm_num [strainWalkEnd]]
  exact Real.sqrt_sq (by positivity)

/-- A value of the bottom check is nonnegative. -/
theorem strainBottomSlab_nonneg {N : ℤ} (hN : strainBottomSlab = some N) : 0 ≤ N := by
  unfold strainBottomSlab at hN
  dsimp only at hN
  split_ifs at hN
  exact le_of_cellWalk hN

/-- **The cost below a row of a chain.** If the bottom check returns `N` and the steps of the
chain `(2^-17, 0) :: rows` pass, then at every row `(z, S)`, `0 ≤ S` and
`∫_0^z M ≤ strainRowBound N S`. -/
theorem lintegral_strainCost_le_of_chain {rows : List (ℚ × ℤ)} {N : ℤ}
    (hN : strainBottomSlab = some N)
    (h : ∀ k < rows.length,
      chainStepOk strainSlab (((strainBottomHeight, 0) :: rows).drop k) = true)
    {r : ℚ × ℤ} (hr : r ∈ (strainBottomHeight, 0) :: rows) :
    0 ≤ r.2 ∧
      ∫⁻ s₂ in Ioc 0 (r.1 : ℝ), strainCost s₂ ≤ ENNReal.ofReal (strainRowBound N r.2) := by
  obtain ⟨hS, hchain⟩ := lintegral_le_of_chainStepOk
    (F := fun s₂ ↦ ∫⁻ s₁ in Iic (strainWalkEnd : ℝ), strainCostIntegrand s₂ s₁) (K := 64)
    (fun _ _ _ hn ↦ lintegral_le_strainSlab hn) h r hr
  refine ⟨hS, ?_⟩
  have hright := lintegral_strainCostIntegrand_far_right_le (R := (r.1 : ℝ))
    (R₁ := (strainWalkEnd : ℝ)) (by norm_num [strainWalkEnd])
  rw [sqrt_strainWalkEnd] at hright
  have hS' : (0 : ℝ) ≤ r.2 := by exact_mod_cast hS
  have hN' : (0 : ℝ) ≤ N := by exact_mod_cast strainBottomSlab_nonneg hN
  calc ∫⁻ s₂ in Ioc 0 (r.1 : ℝ), strainCost s₂
      = (∫⁻ s₂ in Ioc 0 (r.1 : ℝ), ∫⁻ s₁ in Iic (strainWalkEnd : ℝ),
            strainCostIntegrand s₂ s₁) +
          ∫⁻ s₂ in Ioc 0 (r.1 : ℝ), ∫⁻ s₁ in Ioi (strainWalkEnd : ℝ),
            strainCostIntegrand s₂ s₁ := by
        simp_rw [strainCost_eq_add]
        exact lintegral_add_left (measurable_lintegral_strainCostIntegrand _) _
    _ ≤ ((∫⁻ s₂ in Ioc 0 (strainBottomHeight : ℝ), ∫⁻ s₁ in Iic (strainWalkEnd : ℝ),
            strainCostIntegrand s₂ s₁) +
          ∫⁻ s₂ in Ioc (strainBottomHeight : ℝ) r.1, ∫⁻ s₁ in Iic (strainWalkEnd : ℝ),
            strainCostIntegrand s₂ s₁) + ENNReal.ofReal (8 / 2 ^ 15) :=
        add_le_add (lintegral_Ioc_le_add _) hright
    _ ≤ (ENNReal.ofReal (1 / 2 ^ 15) + ENNReal.ofReal (N / 2 ^ 64) +
          ENNReal.ofReal (r.2 / 2 ^ 64)) + ENNReal.ofReal (8 / 2 ^ 15) := by
        refine add_le_add (add_le_add (lintegral_bottom_le hN) ?_) le_rfl
        simpa using hchain
    _ = ENNReal.ofReal (strainRowBound N r.2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        simp only [strainRowBound]
        push_cast
        ring

/-- **The cost of all heights from a row above `2^30`.** If the bottom check returns `N`, the
steps of the chain `(2^-17, 0) :: rows` pass and a row `(z, S)` has `2^30 ≤ z`, then
`∫_0^∞ M ≤ strainRowBound N S + strainTopBound`. -/
theorem lintegral_strainCost_le_of_chain_top {rows : List (ℚ × ℤ)} {N : ℤ}
    (hN : strainBottomSlab = some N)
    (h : ∀ k < rows.length,
      chainStepOk strainSlab (((strainBottomHeight, 0) :: rows).drop k) = true)
    {r : ℚ × ℤ} (hr : r ∈ (strainBottomHeight, 0) :: rows) (hz : strainWalkEnd ≤ r.1) :
    ∫⁻ s₂ in Ioi 0, strainCost s₂ ≤
      ENNReal.ofReal ((strainRowBound N r.2 + strainTopBound : ℚ) : ℝ) := by
  obtain ⟨hS, hrow⟩ := lintegral_strainCost_le_of_chain hN h hr
  have htop := lintegral_strainCost_far_top_le (R := (strainWalkEnd : ℝ))
    (by norm_num [strainWalkEnd])
  rw [sqrt_strainWalkEnd] at htop
  have hz' : ((strainWalkEnd : ℚ) : ℝ) ≤ r.1 := by exact_mod_cast hz
  have hsub : Ioi (0 : ℝ) ⊆ Ioc 0 (r.1 : ℝ) ∪ Ioi (strainWalkEnd : ℝ) := fun s hs ↦ by
    rcases le_or_gt s r.1 with h' | h'
    · exact Or.inl ⟨hs, h'⟩
    · exact Or.inr (hz'.trans_lt h')
  have hrow0 : (0 : ℝ) ≤ strainRowBound N r.2 := by
    have : (0 : ℝ) ≤ N := by exact_mod_cast strainBottomSlab_nonneg hN
    have : (0 : ℝ) ≤ r.2 := by exact_mod_cast hS
    simp only [strainRowBound]
    push_cast
    positivity
  calc ∫⁻ s₂ in Ioi 0, strainCost s₂
      ≤ (∫⁻ s₂ in Ioc 0 (r.1 : ℝ), strainCost s₂) +
          ∫⁻ s₂ in Ioi (strainWalkEnd : ℝ), strainCost s₂ :=
        (lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)
    _ ≤ ENNReal.ofReal (strainRowBound N r.2) + ENNReal.ofReal (4 / 2 ^ 15) :=
        add_le_add hrow htop
    _ = ENNReal.ofReal ((strainRowBound N r.2 + strainTopBound : ℚ) : ℝ) := by
        rw [← ENNReal.ofReal_add hrow0 (by positivity), Rat.cast_add]
        simp [strainTopBound]

/-- **The constant from a bound of the cost.** If `I` bounds `∫ M` over a set that contains
`(0, b)`, `q < π` and `strainBoundOk q I t`, then `C₁(b) ≤ t`. -/
theorem strainConstant_le_of_boundOk {b : ℝ} {S : Set ℝ} {q I t : ℚ} (hS : Ioo 0 b ⊆ S)
    (hI : ∫⁻ s₂ in S, strainCost s₂ ≤ ENNReal.ofReal I) (hq : (q : ℝ) < Real.pi)
    (h : strainBoundOk q I t = true) : strainConstant b ≤ ENNReal.ofReal t := by
  simp only [strainBoundOk, decide_eq_true_eq] at h
  have ht : (0 : ℝ) ≤ t := by exact_mod_cast h.1
  have hI4 : (4 : ℝ) * I ≤ t * q := by exact_mod_cast h.2
  have hle : 4 / Real.pi * I ≤ t := by
    rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
    nlinarith [mul_le_mul_of_nonneg_left hq.le ht]
  calc strainConstant b = ENNReal.ofReal (4 / Real.pi) * ∫⁻ s₂ in Ioo 0 b, strainCost s₂ := rfl
    _ ≤ ENNReal.ofReal (4 / Real.pi) * ENNReal.ofReal I :=
        mul_le_mul_right ((lintegral_mono_set hS).trans hI) _
    _ = ENNReal.ofReal (4 / Real.pi * I) := (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ ENNReal.ofReal t := ENNReal.ofReal_le_ofReal hle

end IncompressibleFlow.SharpHolder
