/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import PDE.Fluid.Incompressible.HalfPlane.SharpHolder.StrainCrossCells
public import Upstream.PDEAtlas.Analysis.Integration.CellChains
public import Mathlib.Data.Rat.Sqrt

/-!
# The constant `C₂(a)` from a chain of blocks

## Motivation

By `strainCrossConstant_eq`, `C₂(a) = (√2/π) ∫_0^a F` with `F = crossIntegrand`, and PDEAtlas
bounds `∫ F` over a cell `(w², w'²]` from rationals `w < w'` (`lintegral_crossIntegrand_cell`),
near `0` and at infinity. A chain (`PDE.Analysis.chainStepOk`) of rows `(p, S)` stores the ends
`p` of blocks of cells with the partial sums `S` of the block bounds, so that the kernel checks one
block at a time and that every row bounds `∫_0^p F`. The ends are squares `p = w²` of rationals;
a block `(w², w'²]` is a walk of cells from `w` to `w'` by a rule `next`.

The vertical Hölder estimate of `u_x` in Part I of Chen and Hou has the constant
`(τ/2) C₁(b) + C₂(a)`, with `C₁ = strainConstant`; `strainConstant_add_le_of_boundOk` bounds it
from bounds of the two integrals.

## Main definitions

* `crossBlock next fuel l u`: the walk of `crossCell` by `next` from `√l` to `√u`, for squares `l`,
  `u` of rationals.
* `crossRowBound r S`: the bound `2 r + S/2^64` of `∫_0^p F` at a row `(p, S)` of a chain from `r²`.
* `crossBoundOk I t`: `0 ≤ I`, `0 ≤ t` and `2 I² ≤ t²`, so that `√2 I ≤ t`.
* `strainCrossBoundOk q c I₁ I₂ y`: the check of `(C₁/2) s + C₂ ≤ y` for `0 ≤ s ≤ c`, from bounds
  `I₁` of `∫ M` and `I₂` of `∫ F` and a rational `q < π`.

## Main results

* `lintegral_crossIntegrand_block`: soundness of a block.
* `lintegral_crossIntegrand_le_of_chain`: at a row `(p, S)` of a chain from `r²` whose steps
  pass, `∫_0^p F ≤ 2 r + S/2^64`.
* `lintegral_crossIntegrand_le_of_chain_top`: at a row with `R² ≤ p`,
  `∫_0^∞ F ≤ 2 r + S/2^64 + 2/R`.
* `strainCrossConstant_le_of_boundOk`: `C₂(a) ≤ t/π` from a bound `I` of `∫ F` over a set that
  contains `(0, a)` and `crossBoundOk I t`.
* `strainConstant_add_le_of_boundOk`: `(C₁(b)/2) s + C₂(a) ≤ y` from `strainCrossBoundOk`.
-/

@[expose] public section

open MeasureTheory Set PDE.Analysis
open scoped ENNReal

namespace IncompressibleFlow.SharpHolder

/-- The block `(l, u]` of the cross integral: for squares `l = w²`, `u = w'²` of rationals
`w, w' ≥ 0`, the walk of `crossCell` from `w` to `w'` through `min (next v) w'` with `fuel`
steps at most; `none` unless `l` and `u` are squares. -/
def crossBlock (next : ℚ → ℚ) (fuel : ℕ) (l u : ℚ) : Option ℤ :=
  let w := Rat.sqrt l
  let w' := Rat.sqrt u
  if w * w = l ∧ w' * w' = u then cellWalk next crossCell fuel w w' 0 else none

/-- The bound `2 r + S/2^64` of `∫_0^p F` at a row `(p, S)` of a chain from `r²`: the part
`(0, r²]` of `lintegral_Ioc_crossIntegrand_le` and the blocks below `p`. -/
def crossRowBound (r : ℚ) (S : ℤ) : ℚ := 2 * r + S / 2 ^ 64

/-- The check that a bound `I` of `∫ F` gives `C₂ ≤ t/π`: `0 ≤ I`, `0 ≤ t` and `2 I² ≤ t²`. -/
def crossBoundOk (I t : ℚ) : Bool := decide (0 ≤ I ∧ 0 ≤ t ∧ 2 * I ^ 2 ≤ t ^ 2)

/-- The check that bounds `I₁` of `∫ M` and `I₂` of `∫ F` give `(C₁/2) s + C₂ ≤ y` for every
`0 ≤ s ≤ c`, with a rational `q < π`: `0 ≤ I₁`, `0 ≤ y` and `crossBoundOk I₂ (q y - 2 c I₁)`. -/
def strainCrossBoundOk (q c I₁ I₂ y : ℚ) : Bool :=
  decide (0 ≤ I₁ ∧ 0 ≤ y) && crossBoundOk I₂ (q * y - 2 * c * I₁)

/-- **Soundness of a block.** -/
theorem lintegral_crossIntegrand_block {next : ℚ → ℚ} {fuel : ℕ} {l u : ℚ} {s : ℤ}
    (h : crossBlock next fuel l u = some s) :
    ∫⁻ p in Ioc (l : ℝ) u, crossIntegrand p ≤ ENNReal.ofReal (s / 2 ^ 64) := by
  simp only [crossBlock] at h
  split_ifs at h with hsq
  obtain ⟨hl, hu⟩ := hsq
  have hmono : MonotoneOn (fun w : ℚ ↦ (w : ℝ) ^ 2) (Ici 0) := fun a ha b _ hab ↦
    pow_le_pow_left₀ (by exact_mod_cast (show (0 : ℚ) ≤ a from ha)) (by exact_mod_cast hab) 2
  have hcell : ∀ a b : ℚ, ∀ m : ℤ, 0 ≤ a → a < b → crossCell a b = some m →
      ∫⁻ p in Ioc ((a : ℝ) ^ 2) ((b : ℝ) ^ 2), crossIntegrand p ≤
        ENNReal.ofReal (m / 2 ^ 64) := by
    intro a b m ha hab hm
    simp only [crossCell] at hm
    split_ifs at hm with hok
    cases hm
    exact lintegral_crossIntegrand_cell ha hab hok
  have hwalk := lintegral_le_of_cellWalk hmono hcell (Rat.sqrt_nonneg l) (Rat.sqrt_nonneg u) h
  have hl' : ((Rat.sqrt l : ℚ) : ℝ) ^ 2 = l := by rw [sq]; exact_mod_cast hl
  have hu' : ((Rat.sqrt u : ℚ) : ℝ) ^ 2 = u := by rw [sq]; exact_mod_cast hu
  simpa [hl', hu'] using hwalk

/-- **The integral below a row of a chain.** If the steps of the chain `(r², 0) :: rows` of
blocks pass and `r > 0`, then at every row `(p, S)`, `0 ≤ S` and
`∫_0^p F ≤ crossRowBound r S = 2 r + S/2^64`. -/
theorem lintegral_crossIntegrand_le_of_chain {next : ℚ → ℚ} {fuel : ℕ} {r : ℚ} (hr : 0 < r)
    {rows : List (ℚ × ℤ)}
    (h : ∀ k < rows.length, chainStepOk (crossBlock next fuel) (((r ^ 2, 0) :: rows).drop k) = true)
    {x : ℚ × ℤ} (hx : x ∈ (r ^ 2, 0) :: rows) :
    0 ≤ x.2 ∧ ∫⁻ p in Ioc 0 (x.1 : ℝ), crossIntegrand p ≤
      ENNReal.ofReal (crossRowBound r x.2) := by
  obtain ⟨hS, hchain⟩ := lintegral_le_of_chainStepOk (F := crossIntegrand) (K := 64)
    (fun _ _ _ hs ↦ lintegral_crossIntegrand_block hs) h x hx
  refine ⟨hS, ?_⟩
  have hS' : (0 : ℝ) ≤ x.2 := by exact_mod_cast hS
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  calc ∫⁻ p in Ioc 0 (x.1 : ℝ), crossIntegrand p
      ≤ (∫⁻ p in Ioc 0 ((r : ℝ) ^ 2), crossIntegrand p) +
          ∫⁻ p in Ioc ((r : ℝ) ^ 2) x.1, crossIntegrand p := lintegral_Ioc_le_add _
    _ ≤ ENNReal.ofReal (2 * r) + ENNReal.ofReal (x.2 / 2 ^ 64) :=
        add_le_add (lintegral_Ioc_crossIntegrand_le hr') (by simpa using hchain)
    _ = ENNReal.ofReal (crossRowBound r x.2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        simp [crossRowBound]

/-- **The integral of all `p` from a row above `R²`.** If the steps of the chain `(r², 0) :: rows`
pass, `r > 0`, `R > 0` and a row `(p, S)` has `R² ≤ p`, then
`∫_0^∞ F ≤ crossRowBound r S + 2/R`. -/
theorem lintegral_crossIntegrand_le_of_chain_top {next : ℚ → ℚ} {fuel : ℕ} {r R : ℚ}
    (hr : 0 < r) (hR : 0 < R) {rows : List (ℚ × ℤ)}
    (h : ∀ k < rows.length, chainStepOk (crossBlock next fuel) (((r ^ 2, 0) :: rows).drop k) = true)
    {x : ℚ × ℤ} (hx : x ∈ (r ^ 2, 0) :: rows) (hz : R ^ 2 ≤ x.1) :
    ∫⁻ p in Ioi 0, crossIntegrand p ≤ ENNReal.ofReal ((crossRowBound r x.2 + 2 / R : ℚ) : ℝ) := by
  obtain ⟨hS, hrow⟩ := lintegral_crossIntegrand_le_of_chain hr h hx
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hz' : (R : ℝ) ^ 2 ≤ x.1 := by exact_mod_cast hz
  have hsub : Ioi (0 : ℝ) ⊆ Ioc 0 (x.1 : ℝ) ∪ Ioi ((R : ℝ) ^ 2) := fun p hp ↦ by
    rcases le_or_gt p x.1 with h' | h'
    · exact Or.inl ⟨hp, h'⟩
    · exact Or.inr (hz'.trans_lt h')
  have hrow0 : (0 : ℝ) ≤ crossRowBound r x.2 := by
    have hS' : (0 : ℚ) ≤ x.2 := by exact_mod_cast hS
    have : (0 : ℚ) ≤ crossRowBound r x.2 := by
      simp only [crossRowBound]
      positivity
    exact_mod_cast this
  calc ∫⁻ p in Ioi 0, crossIntegrand p
      ≤ (∫⁻ p in Ioc 0 (x.1 : ℝ), crossIntegrand p) +
          ∫⁻ p in Ioi ((R : ℝ) ^ 2), crossIntegrand p :=
        (lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)
    _ ≤ ENNReal.ofReal (crossRowBound r x.2) + ENNReal.ofReal (2 / R) :=
        add_le_add hrow (lintegral_Ioi_crossIntegrand_le hR')
    _ = ENNReal.ofReal ((crossRowBound r x.2 + 2 / R : ℚ) : ℝ) := by
        rw [← ENNReal.ofReal_add hrow0 (by positivity)]
        push_cast
        rfl

/-- **The constant from a bound of the integral.** If `I` bounds `∫ F` over a set that contains
`(0, a)` and `crossBoundOk I t`, then `C₂(a) ≤ t/π`. -/
theorem strainCrossConstant_le_of_boundOk {a : ℝ} {S : Set ℝ} {I t : ℚ} (hS : Ioo 0 a ⊆ S)
    (hI : ∫⁻ p in S, crossIntegrand p ≤ ENNReal.ofReal I) (h : crossBoundOk I t = true) :
    strainCrossConstant a ≤ ENNReal.ofReal (t / Real.pi) := by
  simp only [crossBoundOk, decide_eq_true_eq] at h
  obtain ⟨hI0, ht, hsq⟩ := h
  have hI0' : (0 : ℝ) ≤ I := by exact_mod_cast hI0
  have ht' : (0 : ℝ) ≤ t := by exact_mod_cast ht
  have hsq' : (2 : ℝ) * (I : ℝ) ^ 2 ≤ (t : ℝ) ^ 2 := by exact_mod_cast hsq
  have hle : Real.sqrt 2 * I ≤ t := by
    refine (pow_le_pow_iff_left₀ (mul_nonneg (Real.sqrt_nonneg 2) hI0') ht' two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    exact hsq'
  calc strainCrossConstant a
      = ENNReal.ofReal (Real.sqrt 2 / Real.pi) * ∫⁻ p in Ioo 0 a, crossIntegrand p :=
        strainCrossConstant_eq a
    _ ≤ ENNReal.ofReal (Real.sqrt 2 / Real.pi) * ENNReal.ofReal I :=
        mul_le_mul_right ((lintegral_mono_set hS).trans hI) _
    _ = ENNReal.ofReal (Real.sqrt 2 / Real.pi * I) := (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ ENNReal.ofReal (t / Real.pi) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hle Real.pi_pos.le

/-- **The vertical constant of `u_x` from bounds of the integrals.** If `I₁` bounds `∫ M` over a
set that contains `(0, b)`, `I₂` bounds `∫ F` over a set that contains `(0, a)`, `q < π`,
`0 ≤ s ≤ c` and `strainCrossBoundOk q c I₁ I₂ y`, then `(C₁(b)/2) s + C₂(a) ≤ y`, the constant of
the vertical estimate `abs_sub_div_le_vertical` with the seminorms `C_y = s` and `C_x = 1`. -/
theorem strainConstant_add_le_of_boundOk {a b s : ℝ} {S₁ S₂ : Set ℝ} {q c I₁ I₂ y : ℚ}
    (hS₁ : Ioo 0 b ⊆ S₁) (hI₁ : ∫⁻ s₂ in S₁, strainCost s₂ ≤ ENNReal.ofReal I₁)
    (hS₂ : Ioo 0 a ⊆ S₂) (hI₂ : ∫⁻ p in S₂, crossIntegrand p ≤ ENNReal.ofReal I₂)
    (hq : (q : ℝ) < Real.pi) (hs : 0 ≤ s) (hsc : s ≤ c)
    (h : strainCrossBoundOk q c I₁ I₂ y = true) :
    strainConstant b / 2 * ENNReal.ofReal s + strainCrossConstant a ≤ ENNReal.ofReal y := by
  have he : strainConstant b / 2 * ENNReal.ofReal s =
      ENNReal.ofReal (s / 2) * strainConstant b := by
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat, div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [he]
  simp only [strainCrossBoundOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hI₁0, hy⟩, h⟩ := h
  have hC₂ := strainCrossConstant_le_of_boundOk hS₂ hI₂ h
  simp only [crossBoundOk, decide_eq_true_eq] at h
  have ht : (0 : ℝ) ≤ ((q * y - 2 * c * I₁ : ℚ) : ℝ) := by exact_mod_cast h.2.1
  have hI₁0' : (0 : ℝ) ≤ I₁ := by exact_mod_cast hI₁0
  have hy' : (0 : ℝ) ≤ y := by exact_mod_cast hy
  have hC₁ : strainConstant b ≤ ENNReal.ofReal (4 / Real.pi * I₁) :=
    calc strainConstant b = ENNReal.ofReal (4 / Real.pi) * ∫⁻ s₂ in Ioo 0 b, strainCost s₂ := rfl
      _ ≤ ENNReal.ofReal (4 / Real.pi) * ENNReal.ofReal I₁ :=
          mul_le_mul_right ((lintegral_mono_set hS₁).trans hI₁) _
      _ = ENNReal.ofReal (4 / Real.pi * I₁) := (ENNReal.ofReal_mul (by positivity)).symm
  calc ENNReal.ofReal (s / 2) * strainConstant b + strainCrossConstant a
      ≤ ENNReal.ofReal (s / 2) * ENNReal.ofReal (4 / Real.pi * I₁) +
          ENNReal.ofReal (((q * y - 2 * c * I₁ : ℚ) : ℝ) / Real.pi) :=
        add_le_add (mul_le_mul_right hC₁ _) hC₂
    _ = ENNReal.ofReal (s / 2 * (4 / Real.pi * I₁) +
          ((q * y - 2 * c * I₁ : ℚ) : ℝ) / Real.pi) := by
        rw [← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (div_nonneg ht Real.pi_pos.le)]
    _ ≤ ENNReal.ofReal y := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [show s / 2 * (4 / Real.pi * I₁) = 2 * s * I₁ / Real.pi by ring, ← add_div,
          div_le_iff₀ Real.pi_pos]
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left hq.le hy', mul_le_mul_of_nonneg_right hsc hI₁0']

end IncompressibleFlow.SharpHolder
