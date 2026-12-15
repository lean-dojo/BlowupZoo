/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import Upstream.PDEAtlas.Fluid.Incompressible.HalfPlane.SharpHolder.ShearVerticalWalks
public import Upstream.PDEAtlas.Fluid.Incompressible.HalfPlane.SharpHolder.ShearOuterWalkFrom

/-!
# Rational bounds of `C_in` and `C_out(m₀)` from walks

## Motivation

The constant `C_in = 4 ∫_{q>0} ∫ shearRowDensity p q + ∫_0^1 G` of Part I, Lemma 3.5 of Chen and
Hou (`shearVerticalInnerCost`) enters both `C₃(τ)` and `C₄(τ)`. `shearVerticalInnerCost_le` bounds
it by the values of the walk of rows and of the walk of the remainder with real tails; this file
turns that bound into one rational number, as the window checks of `C₄(τ)` take it
(`shearVerticalTerm_le_of_window_near_one`), and does the same for the bound of `C_out(m₀)` by the
outer walk from `m₀` (`shearVerticalOuterCost_le_of_walk`).

## Main definitions

* `shearInnerCheck Nr Nm sb sδ Ci`: the rational check that the walk values `Nr`, `Nm` with the
  tails below `b = sb²` in `q` and above `1 - δ`, `δ = sδ²`, in `p` give `C_in ≤ Ci`.

## Main results

* `shearVerticalInnerCost_le_of_check`: `C_in ≤ Ci` from the two walks and `shearInnerCheck`.
* `shearVerticalOuterCost_le_rat_of_walk`: `C_out(m₀) ≤ 4 (N/2^64 + 232/sR)` from the outer walk
  from `m₀` to `sR²`.
* `shearSlabFrom_one`, `shearOuterWalkFrom_one`: at `m₀ = 1` the slab and the outer walk from `m₀`
  are PDEAtlas's `shearSlabRight` and `shearOuterWalk`.
-/

@[expose] public section

open PDE.Analysis
open scoped ENNReal

namespace IncompressibleFlow.SharpHolder

/-- The check of `C_in ≤ Ci` from the values `Nr` of the walk of rows from `b = sb²` and `Nm` of the
walk of the remainder to `1 - δ`, `δ = sδ²`, with the rational bound of `√6`: the signs, the ranges
of the tails, and `4 (Nr/2^64 + 2 sb) + Nm/2^64 + 2 √6 sδ ≤ Ci`. -/
def shearInnerCheck (Nr Nm : ℤ) (sb sδ Ci : ℚ) : Bool :=
  decide (0 ≤ Nr ∧ 0 ≤ Nm ∧ 0 < sb ∧ sb * sb ≤ 1 / 4 ∧ 0 < sδ ∧ sδ * sδ ≤ 1 ∧
    4 * ((Nr : ℚ) / 2 ^ 64 + 2 * sb) + ((Nm : ℚ) / 2 ^ 64 + 2 * sqrtHigh 6 * sδ) ≤ Ci)

/-- **`C_in` as one rational number.** If the walk of rows from `b = sb²` to `0.5774` and the walk
of the remainder to `1 - δ`, `δ = sδ²`, have the values `Nr` and `Nm`, and
`shearInnerCheck Nr Nm sb sδ Ci` passes, then `C_in ≤ Ci`. -/
theorem shearVerticalInnerCost_le_of_check {ρ ρq ρ' sb sδ Ci : ℚ} {Nr Nm : ℤ}
    (hr : shearRowWalk ρ ρq (sb * sb) (5774 / 10 ^ 4) = some Nr)
    (hm : shearRemainderWalk ρ' (1 - sδ * sδ) = some Nm)
    (h : shearInnerCheck Nr Nm sb sδ Ci = true) :
    shearVerticalInnerCost ≤ ENNReal.ofReal Ci := by
  obtain ⟨hNr, hNm, hsb, hb4, hsδ, hδ1, hsum⟩ := of_decide_eq_true h
  have hin := shearVerticalInnerCost_le (mul_pos hsb hsb) hb4 (mul_pos hsδ hsδ) hδ1 hr hm
  push_cast at hin
  have hsb' : (0 : ℝ) < sb := by exact_mod_cast hsb
  have hsδ' : (0 : ℝ) < sδ := by exact_mod_cast hsδ
  rw [Real.sqrt_mul_self hsb'.le, Real.sqrt_mul_self hsδ'.le] at hin
  have hNr' : (0 : ℝ) ≤ (Nr : ℝ) / 2 ^ 64 := div_nonneg (by exact_mod_cast hNr) (by positivity)
  have hNm' : (0 : ℝ) ≤ (Nm : ℝ) / 2 ^ 64 := div_nonneg (by exact_mod_cast hNm) (by positivity)
  have h6 := sqrt_le_sqrtHigh (q := 6) (by norm_num)
  push_cast at h6
  have hsum' : (4 * ((Nr : ℝ) / 2 ^ 64 + 2 * sb) + ((Nm : ℝ) / 2 ^ 64 + 2 * sqrtHigh 6 * sδ) : ℝ) ≤
      Ci := by
    have := (Rat.cast_le (K := ℝ)).2 hsum
    push_cast at this
    exact this
  have h6δ : 2 * Real.sqrt 6 * sδ ≤ 2 * (sqrtHigh 6 : ℝ) * sδ := by gcongr
  refine hin.trans (Eq.trans_le ?_ (ENNReal.ofReal_le_ofReal
    (show 4 * ((Nr : ℝ) / 2 ^ 64 + 2 * sb) + ((Nm : ℝ) / 2 ^ 64 + 2 * Real.sqrt 6 * sδ) ≤ Ci by
      linarith)))
  have h6' : 0 ≤ 2 * Real.sqrt 6 * sδ := mul_nonneg (by positivity) hsδ'.le
  have e : ENNReal.ofReal (4 * ((Nr : ℝ) / 2 ^ 64 + 2 * sb)) =
      4 * (ENNReal.ofReal ((Nr : ℝ) / 2 ^ 64) + ENNReal.ofReal (2 * sb)) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add hNr' (by linarith),
      ENNReal.ofReal_ofNat]
  rw [ENNReal.ofReal_add (by linarith) (by linarith), e, ENNReal.ofReal_add hNm' h6']

/-- **`C_out(m₀)` as one rational number.** A value `N ≥ 0` of the outer walk from `m₀` from `a` to
`R = sR²` gives `C_out(m₀) ≤ 4 (N/2^64 + 232/sR)` (`shearVerticalOuterCost_le_of_walk`). -/
theorem shearVerticalOuterCost_le_rat_of_walk {ρ ρt m₀ a sR : ℚ} {N : ℤ} (ha : 0 ≤ a)
    (haR : a ≤ sR * sR) (hR : 3 ≤ sR * sR) (hm : a ^ 2 + 1 ≤ m₀ ^ 2) (hm0 : 0 ≤ m₀)
    (hQ : 0 ≤ shearQuarticRat m₀ a) (hsR : 0 < sR) (hN : 0 ≤ N)
    (h : shearOuterWalkFrom ρ ρt m₀ a (sR * sR) = some N) :
    shearVerticalOuterCost m₀ ≤ ENNReal.ofReal ((4 * ((N : ℚ) / 2 ^ 64 + 232 / sR) : ℚ) : ℝ) := by
  have h1 := shearVerticalOuterCost_le_of_walk ha haR hR hm hm0 hQ h
  have hs : (0 : ℝ) < sR := by exact_mod_cast hsR
  push_cast at h1 ⊢
  rw [Real.sqrt_mul_self hs.le] at h1
  refine h1.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add
    (div_nonneg (by exact_mod_cast hN) (by positivity)) (div_nonneg (by norm_num) hs.le),
    ENNReal.ofReal_ofNat]

/-- At `m₀ = 1` the slab from `m₀` is PDEAtlas's slab `shearSlabRight` from `p = 1`. -/
theorem shearSlabFrom_one (ρ : ℚ) : shearSlabFrom ρ 1 = shearSlabRight ρ := by
  funext t₀ t₁
  simp only [shearSlabFrom, shearSlabRight, show decide ((0 : ℚ) ≤ 1) = true by decide,
    Bool.true_and]
  rfl

/-- At `m₀ = 1` the outer walk from `m₀` is PDEAtlas's outer walk `shearOuterWalk`. -/
theorem shearOuterWalkFrom_one (ρ ρt : ℚ) : shearOuterWalkFrom ρ ρt 1 = shearOuterWalk ρ ρt := by
  funext tA tB
  simp only [shearOuterWalkFrom, shearOuterWalk, shearSlabFrom_one]

end IncompressibleFlow.SharpHolder
