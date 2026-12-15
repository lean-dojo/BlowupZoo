/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import PDE.Fluid.Incompressible.HalfPlane.SharpHolder.ShearInnerCells
public import PDE.Fluid.Incompressible.HalfPlane.SharpHolder.ShearInnerRemainder

/-!
# The constant `C₃(τ)` of `v_x` in `y` from three walks

## Motivation

The constant `C₃(τ) = (C_{mid,2} + τ (C_in + (π/2) √2))/√2` of Part I, Lemma 3.5 of Chen and Hou
(`shearVerticalResidualConstant`) is made of three lower integrals: `C_{mid,2} = 4 ∫_{t>0}
∫_{p>1} shearColumnDensity p t` (`shearVerticalOuterCost_eq`), and `C_in = 4 ∫_{q>0} ∫
shearRowDensity p q + ∫_0^1 G` with the remainder density `G` (`shearInnerRowCost_eq`,
`lintegral_shearRowRemainder_eq`). PDEAtlas bounds each of them on a bounded range by a walk
(`lintegral_le_shearOuterWalk`, `lintegral_le_shearRowWalk`, `lintegral_le_shearRemainderWalk`)
and beyond it by a tail. This file puts the pieces together.

## Main definitions

* `shearVerticalTailsOk τ₀ c No Nr Nm sa sR sb sδ`: the rational check that the walk values `No`,
  `Nr`, `Nm` with the tails below `a = sa²` and above `R = sR²` in `t`, below `b = sb²` in `q` and
  above `1 - δ`, `δ = sδ²`, in `p` give `C₃(τ₀) ≤ c π`.

## Main results

* `shearVerticalOuterCost_one_le`: `C_{mid,2} ≤ 4 (π √a + N/2^64 + 232/√R)` from the outer walk
  from `a` to `R`.
* `shearVerticalInnerCost_le`: `C_in ≤ 4 (N/2^64 + 2 √b) + M/2^64 + 2 √6 √δ` from the walk of
  rows from `b` to `0.5774` and the walk of the remainder to `1 - δ`.
* `shearVerticalResidualConstant_le_of_walks`: `C₃(τ)/π ≤ c` for every `τ ≤ τ₀` from the three
  walks and `shearVerticalTailsOk`.
-/

@[expose] public section

open MeasureTheory Set PDE.Analysis
open scoped ENNReal

namespace IncompressibleFlow.SharpHolder

/-- The check of `C₃(τ₀) ≤ c π` from the values `No`, `Nr`, `Nm` of the outer walk from `a = sa²`
to `R = sR²`, the walk of rows from `b = sb²` and the walk of the remainder to `1 - δ`, `δ = sδ²`,
with `3141592/10^6 < π < 3141593/10^6` and the rational bounds of `√2` and `√6`: the signs, the
ranges of the tails, and `4 O + τ₀ (4 W + G + (π/2) √2) ≤ c √2 π` for the bounds
`O = π sa + No/2^64 + 232/sR`, `W = Nr/2^64 + 2 sb` and `G = Nm/2^64 + 2 √6 sδ`. -/
def shearVerticalTailsOk (τ₀ c : ℚ) (No Nr Nm : ℤ) (sa sR sb sδ : ℚ) : Bool :=
  decide (0 ≤ τ₀ ∧ 0 ≤ c ∧ 0 ≤ No ∧ 0 ≤ Nr ∧ 0 ≤ Nm ∧ 0 < sa ∧ sa ≤ sR ∧ 3 ≤ sR * sR ∧ 0 < sb ∧
    sb * sb ≤ 1 / 4 ∧ 0 < sδ ∧ sδ * sδ ≤ 1 ∧
    4 * ((3141593 / 10 ^ 6) * sa + (No : ℚ) / 2 ^ 64 + 232 / sR) +
      τ₀ * (4 * ((Nr : ℚ) / 2 ^ 64 + 2 * sb) + ((Nm : ℚ) / 2 ^ 64 + 2 * sqrtHigh 6 * sδ) +
        (3141593 / 10 ^ 6) / 2 * sqrtHigh 2) ≤ c * sqrtLow 2 * (3141592 / 10 ^ 6))

/-- **`C_{mid,2}` from the outer walk.** For `0 < a ≤ R`, `3 ≤ R`, a value `N` of the outer walk
from `a` to `R` gives `C_{mid,2} ≤ 4 (π √a + N/2^64 + 232/√R)`. -/
theorem shearVerticalOuterCost_one_le {ρ ρt a R : ℚ} {N : ℤ} (ha : 0 < a) (haR : a ≤ R)
    (hR : 3 ≤ R) (h : shearOuterWalk ρ ρt a R = some N) :
    shearVerticalOuterCost 1 ≤ 4 * (ENNReal.ofReal (Real.pi * Real.sqrt a) +
      ENNReal.ofReal (N / 2 ^ 64) + ENNReal.ofReal (232 / Real.sqrt R)) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have haR' : (a : ℝ) ≤ R := by exact_mod_cast haR
  have hR' : (3 : ℝ) ≤ R := by exact_mod_cast hR
  rw [shearVerticalOuterCost_eq]
  gcongr
  set F : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ p in Ioi (1 : ℝ), shearColumnDensity p t
  have htop : ∫⁻ t in Ioi (R : ℝ), F t ≤ ENNReal.ofReal (232 / Real.sqrt R) :=
    (lintegral_mono fun t ↦ lintegral_mono_set (Ioi_subset_Ioi zero_le_one)).trans
      (lintegral_shearColumnDensity_top_le hR')
  calc ∫⁻ t in Ioi 0, F t
      = ∫⁻ t in Ioc 0 (a : ℝ) ∪ (Ioc (a : ℝ) R ∪ Ioi (R : ℝ)), F t := by
        rw [Ioc_union_Ioi_eq_Ioi haR', Ioc_union_Ioi_eq_Ioi ha'.le]
    _ ≤ (∫⁻ t in Ioc 0 (a : ℝ), F t) + ((∫⁻ t in Ioc (a : ℝ) R, F t) + ∫⁻ t in Ioi (R : ℝ), F t) :=
        (lintegral_union_le _ _ _).trans (add_le_add le_rfl (lintegral_union_le _ _ _))
    _ ≤ _ := by
        rw [← add_assoc]
        exact add_le_add (add_le_add (lintegral_shearColumnDensity_bottom_le ha')
          (lintegral_le_shearOuterWalk ha.le (ha.le.trans haR) h)) htop

/-- **`C_in` from the walk of rows and the walk of the remainder.** For `0 < b ≤ 1/4` and
`0 < δ ≤ 1`, a value `N` of the walk of rows from `b` to `0.5774` and a value `M` of the walk of the
remainder to `1 - δ` give `C_in ≤ 4 (N/2^64 + 2 √b) + M/2^64 + 2 √6 √δ`. -/
theorem shearVerticalInnerCost_le {ρ ρq ρ' b δ : ℚ} {N M : ℤ} (hb : 0 < b) (hb₁ : b ≤ 1 / 4)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hN : shearRowWalk ρ ρq b (5774 / 10 ^ 4) = some N)
    (hM : shearRemainderWalk ρ' (1 - δ) = some M) :
    shearVerticalInnerCost ≤ 4 * (ENNReal.ofReal (N / 2 ^ 64) +
      ENNReal.ofReal (2 * Real.sqrt b)) + (ENNReal.ofReal (M / 2 ^ 64) +
        ENNReal.ofReal (2 * Real.sqrt 6 * Real.sqrt δ)) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hb₁' : (b : ℝ) ≤ 1 / 4 := by
    have := (Rat.cast_le (K := ℝ)).2 hb₁
    push_cast at this
    exact this
  have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hδ₁' : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ₁
  set D : ℝ → ℝ≥0∞ := fun q ↦ ∫⁻ p, shearRowDensity p q
  have hD : Measurable D := (measurable_shearRowDensity.comp measurable_swap).lintegral_prod_right'
  -- the rows
  have hrows : ∫⁻ q in Ioi 0, D q ≤
      ENNReal.ofReal (2 * Real.sqrt b) + ENNReal.ofReal (N / 2 ^ 64) := by
    have hbq : (b : ℝ) ≤ 5774 / 10 ^ 4 := hb₁'.trans (by norm_num)
    calc ∫⁻ q in Ioi 0, D q
        = ∫⁻ q in Ioc 0 (b : ℝ) ∪ (Ioc (b : ℝ) (5774 / 10 ^ 4) ∪ Ioi (5774 / 10 ^ 4)), D q := by
          rw [Ioc_union_Ioi_eq_Ioi hbq, Ioc_union_Ioi_eq_Ioi hb'.le]
      _ ≤ (∫⁻ q in Ioc 0 (b : ℝ), D q) + ((∫⁻ q in Ioc (b : ℝ) (5774 / 10 ^ 4), D q) +
            ∫⁻ q in Ioi (5774 / 10 ^ 4 : ℝ), D q) :=
          (lintegral_union_le _ _ _).trans (add_le_add le_rfl (lintegral_union_le _ _ _))
      _ ≤ _ := by
          rw [lintegral_shearRowDensity_top, add_zero]
          refine add_le_add (lintegral_shearRowDensity_bottom_le hb' hb₁') ?_
          have := lintegral_le_shearRowWalk hb.le (by norm_num) hN
          push_cast at this
          exact this
  -- the remainder
  have hrem : 2 * ∫⁻ q in Ioi 0, shearRowRemainder q ≤
      ENNReal.ofReal (M / 2 ^ 64) + ENNReal.ofReal (2 * Real.sqrt 6 * Real.sqrt δ) := by
    have h2 : ∀ p, 2 * ENNReal.ofReal (shearRemainderDensity p / 2) =
        ENNReal.ofReal (shearRemainderDensity p) := fun p ↦ by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
      ring_nf
    rw [lintegral_shearRowRemainder_eq, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    simp only [h2]
    have hsub : Ioo (0 : ℝ) 1 ⊆ Ioc 0 ((1 - δ : ℚ) : ℝ) ∪ Ioo (1 - δ : ℝ) 1 := fun p hp ↦ by
      rcases le_or_gt p (1 - δ) with h | h
      · exact Or.inl ⟨hp.1, by push_cast; exact h⟩
      · exact Or.inr ⟨h, hp.2⟩
    exact (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans
      (add_le_add (lintegral_le_shearRemainderWalk hM)
        (lintegral_shearRemainderDensity_end_le hδ' hδ₁')))
  have hcost : ∀ q, shearInnerRowCost q = 2 * D q + shearRowRemainder q := fun q ↦ by
    rw [shearInnerRowCost_eq]
    rfl
  rw [shearVerticalInnerCost]
  simp_rw [hcost]
  rw [lintegral_add_left (hD.const_mul _), lintegral_const_mul _ hD, mul_add, ← mul_assoc]
  rw [show (2 : ℝ≥0∞) * 2 = 4 by norm_num]
  exact add_le_add (by gcongr; exact hrows.trans (add_comm _ _).le) hrem

/-- **The bound of `C₃(τ)` from three walks.** If the outer walk from `a = sa²` to `R = sR²`, the
walk of rows from `b = sb²` to `0.5774` and the walk of the remainder to `1 - δ`, `δ = sδ²`, have
the values `No`, `Nr` and `Nm`, and `shearVerticalTailsOk τ₀ c No Nr Nm sa sR sb sδ` passes, then
`C₃(τ)/π ≤ c` for every `τ ≤ τ₀`. -/
theorem shearVerticalResidualConstant_le_of_walks {ρ ρt ρr ρq ρm τ₀ c a R b δ sa sR sb sδ : ℚ}
    {No Nr Nm : ℤ} {τ : ℝ} (hτ : τ ≤ τ₀) (ha : a = sa * sa) (hR : R = sR * sR)
    (hb : b = sb * sb) (hδ : δ = sδ * sδ) (ho : shearOuterWalk ρ ρt a R = some No)
    (hr : shearRowWalk ρr ρq b (5774 / 10 ^ 4) = some Nr)
    (hm : shearRemainderWalk ρm (1 - δ) = some Nm)
    (ht : shearVerticalTailsOk τ₀ c No Nr Nm sa sR sb sδ = true) :
    shearVerticalResidualConstant τ / ENNReal.ofReal Real.pi ≤ ENNReal.ofReal c := by
  unfold shearVerticalTailsOk at ht
  obtain ⟨hτ₀, hc, hNo, hNr, hNm, hsa, hsaR, hR3, hsb, hb4, hsδ, hδ1, hsum⟩ := of_decide_eq_true ht
  have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
  subst ha hR hb hδ
  have hsa' : (0 : ℝ) < sa := by exact_mod_cast hsa
  have hsR' : (0 : ℝ) < sR := by exact_mod_cast hsa.trans_le hsaR
  have hsb' : (0 : ℝ) < sb := by exact_mod_cast hsb
  have hsδ' : (0 : ℝ) < sδ := by exact_mod_cast hsδ
  have hNo' : (0 : ℝ) ≤ No := by exact_mod_cast hNo
  have hNr' : (0 : ℝ) ≤ Nr := by exact_mod_cast hNr
  have hNm' : (0 : ℝ) ≤ Nm := by exact_mod_cast hNm
  have hτ₀' : (0 : ℝ) ≤ τ₀ := by exact_mod_cast hτ₀
  have hout := shearVerticalOuterCost_one_le (mul_pos hsa hsa)
    (mul_self_le_mul_self hsa.le hsaR) hR3 ho
  have hin := shearVerticalInnerCost_le (mul_pos hsb hsb) hb4 (mul_pos hsδ hsδ) hδ1 hr hm
  push_cast at hout hin
  rw [Real.sqrt_mul_self hsa'.le, Real.sqrt_mul_self hsR'.le] at hout
  rw [Real.sqrt_mul_self hsb'.le, Real.sqrt_mul_self hsδ'.le] at hin
  -- the rational bounds of `√2`, `√6` and `π`
  have h2 := sqrt_le_sqrtHigh (q := 2) (by norm_num)
  have h2' := sqrtLow_le_sqrt (q := 2) (by norm_num)
  have h6 := sqrt_le_sqrtHigh (q := 6) (by norm_num)
  have h2p : (0 : ℝ) < sqrtLow 2 := by exact_mod_cast sqrtLow_pos (q := 2) (by norm_num)
  push_cast at h2 h2' h6
  have hπ : Real.pi ≤ 3141593 / 10 ^ 6 := by
    have := Real.pi_lt_d6
    norm_num at this ⊢
    linarith
  have hπ' : (3141592 / 10 ^ 6 : ℝ) ≤ Real.pi := by
    have := Real.pi_gt_d6
    norm_num at this ⊢
    linarith
  have hsum' : (4 * ((3141593 / 10 ^ 6) * sa + No / 2 ^ 64 + 232 / sR) +
      τ₀ * (4 * (Nr / 2 ^ 64 + 2 * sb) + (Nm / 2 ^ 64 + 2 * sqrtHigh 6 * sδ) +
        (3141593 / 10 ^ 6) / 2 * sqrtHigh 2) : ℝ) ≤ c * sqrtLow 2 * (3141592 / 10 ^ 6) := by
    have := (Rat.cast_le (K := ℝ)).2 hsum
    push_cast at this
    linarith
  -- the real bound of the numerator
  set O : ℝ := Real.pi * sa + No / 2 ^ 64 + 232 / sR
  set W : ℝ := Nr / 2 ^ 64 + 2 * sb
  set G : ℝ := Nm / 2 ^ 64 + 2 * Real.sqrt 6 * sδ
  have hO : shearVerticalOuterCost 1 ≤ ENNReal.ofReal (4 * O) := by
    refine hout.trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat 4,
      ← ENNReal.ofReal_mul (by norm_num)]
  have hI : shearVerticalInnerCost ≤ ENNReal.ofReal (4 * W + G) := by
    refine hin.trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat 4,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hY : 4 * O + τ₀ * (4 * W + G + Real.pi / 2 * Real.sqrt 2) ≤
      c * Real.sqrt 2 * Real.pi := by
    have hOq : O ≤ (3141593 / 10 ^ 6) * sa + No / 2 ^ 64 + 232 / sR := by
      simp only [O]
      gcongr
    have hGq : G ≤ Nm / 2 ^ 64 + 2 * sqrtHigh 6 * sδ := by
      simp only [G]
      gcongr
    have hπ2 : Real.pi / 2 * Real.sqrt 2 ≤ (3141593 / 10 ^ 6) / 2 * sqrtHigh 2 := by
      gcongr
    calc 4 * O + τ₀ * (4 * W + G + Real.pi / 2 * Real.sqrt 2)
        ≤ 4 * ((3141593 / 10 ^ 6) * sa + No / 2 ^ 64 + 232 / sR) +
            τ₀ * (4 * W + (Nm / 2 ^ 64 + 2 * sqrtHigh 6 * sδ) +
              (3141593 / 10 ^ 6) / 2 * sqrtHigh 2) := by gcongr
      _ ≤ c * sqrtLow 2 * (3141592 / 10 ^ 6) := hsum'
      _ ≤ c * Real.sqrt 2 * Real.pi := by gcongr
  have hnum : shearVerticalOuterCost 1 + ENNReal.ofReal τ *
      (shearVerticalInnerCost + ENNReal.ofReal (Real.pi / 2 * Real.sqrt 2)) ≤
      ENNReal.ofReal (c * Real.sqrt 2 * Real.pi) := by
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal hY)
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hτ₀',
      ENNReal.ofReal_add (by positivity) (by positivity)]
    gcongr
  rw [shearVerticalResidualConstant]
  refine ENNReal.div_le_of_le_mul (ENNReal.div_le_of_le_mul (hnum.trans (le_of_eq ?_)))
  rw [← ENNReal.ofReal_mul hc', ← ENNReal.ofReal_mul (by positivity)]
  ring_nf

end IncompressibleFlow.SharpHolder
