/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Num.W6Dressed
public import BoussinesqBlowup.Original.Num.DressedRows
public import BoussinesqBlowup.Original.Num.W5RowP
public import BoussinesqBlowup.Original.Num.PreCrossingP
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# The realized Big box

Crossing data and W5 for dressings in the realized Big box, the box the base stage of the tower
actually produces. `RPreBox.Holds` is the crossing data for such dressings, `holdsR_of_cert` proves
it from checked dressed tubes, `rr_crossing_of_holds` gives the realized crossing clause, and
`rr_W5_of_cert` gives W5 from the Big landing chunks with the dressed W5 reading `w5PReadOK`.
-/

public section

noncomputable section

open Real Set Filter Topology

namespace BoussinesqBlowup.Num

open ReducedSystem

/-- The crossing data of a realized pre-crossing certificate: `[Clo, Chi]`, `[sLo, sHi]`, the ranges
of `Φ(s_v)` and `r(s_v)`, and the bound `hr6` on `r` over `[1/2, s_v]`. -/
structure RPreBox where
  /-- The lower end of the range of `ψ₀ c₀`, in units of `2^-60`. -/
  Clo : ℤ
  /-- The upper end of the range of `ψ₀ c₀`, in units of `2^-60`. -/
  Chi : ℤ
  /-- The lower end of the bracket of `s_v`, in units of `2^-60`. -/
  sLo : ℤ
  /-- The upper end of the bracket of `s_v`, in units of `2^-60`. -/
  sHi : ℤ
  /-- A lower bound for `Φ(s_v)`, in units of `2^-60`. -/
  lΦ : ℤ
  /-- An upper bound for `Φ(s_v)`, in units of `2^-60`. -/
  hΦ : ℤ
  /-- A lower bound for `r(s_v) = V / Θ`, in units of `2^-60`. -/
  lr : ℤ
  /-- An upper bound for `r(s_v) = V / Θ`, in units of `2^-60`. -/
  hr : ℤ
  /-- An upper bound for `r` over `[1/2, s_v]`, in units of `2^-60`. -/
  hr6 : ℤ

/-- An `RPreBox` holds when every pre-crossing run from the cell with a `C^1` dressing in the
realized Big box crosses in `[sLo, sHi]` with `C = ψ₀ / tan ψ₀`, the ranges of `Φ` and `r`,
`r ≤ hr6` on `[1/2, s_v]`, and `Θ`, `V` positive. -/
def RPreBox.Holds (c : RPreBox) : Prop :=
  ∀ ψ₀ c₀ Θ₀ w, IsBoxPoint ψ₀ c₀ Θ₀ w → (c.Clo : ℝ) / 2 ^ 60 ≤ ψ₀ * c₀ ∧
    ψ₀ * c₀ ≤ (c.Chi : ℝ) / 2 ^ 60 →
    ∀ d : Dressing, d.IsC1 → d.InRealizedBigBox →
    ∀ R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d,
      (c.sLo : ℝ) / 2 ^ 60 ≤ R.sv ∧ R.sv ≤ (c.sHi : ℝ) / 2 ^ 60 ∧ 1 < R.sv ∧
      (R.x R.sv).C = ψ₀ / tan ψ₀ ∧
      (c.lΦ : ℝ) / 2 ^ 60 ≤ (R.x R.sv).Φ ∧ (R.x R.sv).Φ ≤ (c.hΦ : ℝ) / 2 ^ 60 ∧
      (c.lr : ℝ) / 2 ^ 60 ≤ (R.x R.sv).V / (R.x R.sv).Θ ∧ (R.x R.sv).V / (R.x R.sv).Θ ≤
        (c.hr : ℝ) / 2 ^ 60 ∧
      (∀ s ∈ Icc (1 / 2 : ℝ) R.sv, (R.x s).V / (R.x s).Θ ≤ (c.hr6 : ℝ) / 2 ^ 60) ∧
      0 < (R.x R.sv).Θ ∧ 0 < (R.x R.sv).V

/-- The realized crossing check: `[sLo, sHi] ⊆ [1.8990, 1.9087]`, `r(s_v) ∈ [0.2908, 0.2981]`,
`hr6 ≤ 0.3015`, and `σ` within `[1.3965, 1.4112]` after widening `Φ` by `0.00033`. -/
@[expose] def rrCrossOK (c : RPreBox) : Bool :=
  decide ((FixedInterval.const 1.8990).hi ≤ c.sLo ∧ c.sHi ≤ (FixedInterval.const 1.9087).lo ∧
    (FixedInterval.const 0.2908).hi ≤ c.lr ∧ c.hr ≤ (FixedInterval.const 0.2981).lo ∧
    c.hr6 ≤ (FixedInterval.const 0.3015).lo ∧
    (FixedInterval.const (1.3965 + 0.00033)).hi ≤ c.lΦ ∧
    (c.hΦ + (FixedInterval.const 0.00033).hi) * ThiM ≤ (FixedInterval.const 1.4112).lo * ONE)

/-- The realized crossing clause: `s_v ∈ [1.8990, 1.9087]`, `σ ∈ [1.3965, 1.4112]`,
`r(s_v) ∈ [0.2908, 0.2981]` and `r ≤ 0.3015` up to the crossing. -/
theorem rr_crossing_of_holds (c : RPreBox) (hc : c.Holds) (hok : rrCrossOK c = true)
    {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) (hsb : (c.Clo : ℝ) / 2 ^ 60 ≤ ψ₀ * c₀ ∧
      ψ₀ * c₀ ≤ (c.Chi : ℝ) / 2 ^ 60)
    (d : Dressing) (hd : d.IsC1) (hdb : d.InRealizedBigBox)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d) :
    R.sv ∈ Icc (1.8990 : ℝ) 1.9087 ∧ dressedCoastSigma ψ₀ d R.sv (R.x R.sv) ∈
      Icc (1.3965 : ℝ) 1.4112 ∧
    (R.x R.sv).V / (R.x R.sv).Θ ∈ Icc (0.2908 : ℝ) 0.2981 ∧
    ∀ s ∈ Icc 0 R.sv, (R.x s).V / (R.x s).Θ ≤ 0.3015 := by
  obtain ⟨hIB, hΘ₀⟩ := hbox
  have hψ := hIB.ψ₀_pos
  have hψ1 := hIB.ψ₀_le
  have h2pos : (0 : ℝ) < 2 ^ 60 := by positivity
  obtain ⟨hsvlo, hsvhi, -, hCv, hΦlo, hΦhi, hrlo, hrhi, hr6, -, -⟩ :=
    hc ψ₀ c₀ Θ₀ w ⟨hIB, hΘ₀⟩ hsb d hd hdb R
  simp only [rrCrossOK, decide_eq_true_eq] at hok
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hok
  have m1 := FixedInterval.mem_const (1.8990 : ℚ)
  have m2 := FixedInterval.mem_const (1.9087 : ℚ)
  have m3 := FixedInterval.mem_const (0.2908 : ℚ)
  have m4 := FixedInterval.mem_const (0.2981 : ℚ)
  have m5 := FixedInterval.mem_const (0.3015 : ℚ)
  have m6 := FixedInterval.mem_const (1.3965 + 0.00033 : ℚ)
  have m7 := FixedInterval.mem_const (0.00033 : ℚ)
  have m8 := FixedInterval.mem_const (1.4112 : ℚ)
  have q1 : ((1.8990 : ℚ) : ℝ) = 1.8990 := by norm_num
  have q2 : ((1.9087 : ℚ) : ℝ) = 1.9087 := by norm_num
  have q3 : ((0.2908 : ℚ) : ℝ) = 0.2908 := by norm_num
  have q4 : ((0.2981 : ℚ) : ℝ) = 0.2981 := by norm_num
  have q5 : ((0.3015 : ℚ) : ℝ) = 0.3015 := by norm_num
  have q6 : ((1.3965 + 0.00033 : ℚ) : ℝ) = 1.3965 + 0.00033 := by norm_num
  have q7 : ((0.00033 : ℚ) : ℝ) = 0.00033 := by norm_num
  have q8 : ((1.4112 : ℚ) : ℝ) = 1.4112 := by norm_num
  rw [q1] at m1
  rw [q2] at m2
  rw [q3] at m3
  rw [q4] at m4
  rw [q5] at m5
  rw [q6] at m6
  rw [q7] at m7
  rw [q8] at m8
  have k1R : (((FixedInterval.const 1.8990).hi : ℤ) : ℝ) ≤ (c.sLo : ℝ) := by exact_mod_cast k1
  have k2R : (c.sHi : ℝ) ≤ (((FixedInterval.const 1.9087).lo : ℤ) : ℝ) := by exact_mod_cast k2
  have k3R : (((FixedInterval.const 0.2908).hi : ℤ) : ℝ) ≤ (c.lr : ℝ) := by exact_mod_cast k3
  have k4R : (c.hr : ℝ) ≤ (((FixedInterval.const 0.2981).lo : ℤ) : ℝ) := by exact_mod_cast k4
  have k5R : (c.hr6 : ℝ) ≤ (((FixedInterval.const 0.3015).lo : ℤ) : ℝ) := by exact_mod_cast k5
  have k6R : (((FixedInterval.const (1.3965 + 0.00033)).hi : ℤ) : ℝ) ≤ (c.lΦ : ℝ) := by
    exact_mod_cast k6
  have k7R : ((c.hΦ : ℝ) + (((FixedInterval.const 0.00033).hi : ℤ) : ℝ)) * (ThiM : ℝ) ≤
      (((FixedInterval.const 1.4112).lo : ℤ) : ℝ) * (ONE : ℝ) := by
    exact_mod_cast k7
  rw [ONE_eq] at k7R
  have hsv1 : (1.8990 : ℝ) ≤ R.sv := by
    have : (1.8990 : ℝ) * 2 ^ 60 ≤ R.sv * 2 ^ 60 :=
      (m1.2.trans k1R).trans (by rw [← div_le_iff₀ h2pos]; exact hsvlo)
    exact le_of_mul_le_mul_right this h2pos
  have hsv2 : R.sv ≤ 1.9087 := by
    have : R.sv * 2 ^ 60 ≤ 1.9087 * 2 ^ 60 :=
      (by rw [← le_div_iff₀ h2pos]; exact hsvhi : R.sv * 2 ^ 60 ≤ (c.sHi : ℝ)).trans
          (k2R.trans m2.1)
    exact le_of_mul_le_mul_right this h2pos
  have hr1 : (0.2908 : ℝ) ≤ (R.x R.sv).V / (R.x R.sv).Θ := by
    have : (0.2908 : ℝ) * 2 ^ 60 ≤ (R.x R.sv).V / (R.x R.sv).Θ * 2 ^ 60 :=
      (m3.2.trans k3R).trans (by rw [← div_le_iff₀ h2pos]; exact hrlo)
    exact le_of_mul_le_mul_right this h2pos
  have hr2 : (R.x R.sv).V / (R.x R.sv).Θ ≤ 0.2981 := by
    have : (R.x R.sv).V / (R.x R.sv).Θ * 2 ^ 60 ≤ 0.2981 * 2 ^ 60 :=
      (by rw [← le_div_iff₀ h2pos]; exact hrhi : (R.x R.sv).V /
           (R.x R.sv).Θ * 2 ^ 60 ≤ (c.hr : ℝ)).trans (k4R.trans m4.1)
    exact le_of_mul_le_mul_right this h2pos
  have heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015 :=
    fun s ↦ ⟨hdb.eps1 s, hdb.eps2 s, hdb.eps3 s⟩
  have hΛ : ∀ s, |d.Λ s| ≤ 0.00032 := hdb.lam
  have hη : ∀ s, |d.ηadd s| ≤ 0.002 := fun s ↦ (hdb.eta s).trans (by norm_num)
  obtain ⟨-, hhalf⟩ := r_half_barrier_master ⟨hIB, hΘ₀⟩ d hd heps hΛ hη 0.00032 1e-10 hdb.lam
      hdb.eta (by norm_num) R
  have hsup : ∀ s ∈ Icc 0 R.sv, (R.x s).V / (R.x s).Θ ≤ 0.3015 := by
    intro s hs
    by_cases hs2 : s ≤ 1 / 2
    · exact ((hhalf s ⟨hs.1, hs2⟩).2).trans (by norm_num)
    · push Not at hs2
      have h := hr6 s ⟨hs2.le, hs.2⟩
      have : (c.hr6 : ℝ) / 2 ^ 60 ≤ 0.3015 := by rw [div_le_iff₀ h2pos]; exact k5R.trans m5.1
      exact h.trans this
  obtain ⟨htan0, hT1, -⟩ := flat_E1g_smallD_tau_aux hψ hψ1
  have hσeq : dressedCoastSigma ψ₀ d R.sv (R.x R.sv) = ((R.x R.sv).Φ + d.η R.sv (R.x R.sv).C) *
      (tan ψ₀ / ψ₀) := by
    unfold dressedCoastSigma; ring
  have hCv0 : 0 < (R.x R.sv).C := by rw [hCv]; exact div_pos hψ htan0
  have hCv1 : (R.x R.sv).C ≤ 1 := by
    rw [hCv, div_le_one htan0]
    exact (one_le_div hψ).1 hT1
  have hηabs : |d.η R.sv (R.x R.sv).C| ≤ (0.00033 : ℝ) := by
    unfold Dressing.η
    have h1 : |d.Λ R.sv * (R.x R.sv).C| ≤ 0.00032 * 1 := by
      rw [abs_mul, abs_of_pos hCv0]
      exact mul_le_mul (hdb.lam R.sv) hCv1 hCv0.le (by norm_num)
    have h2 := hdb.eta R.sv
    calc |d.Λ R.sv * (R.x R.sv).C + d.ηadd R.sv| ≤ |d.Λ R.sv * (R.x R.sv).C| +
          |d.ηadd R.sv| := abs_add_le _ _
      _ ≤ 0.00032 * 1 + 1e-10 := add_le_add h1 h2
      _ ≤ 0.00033 := by norm_num
  obtain ⟨hηlo, hηhi⟩ := abs_le.1 hηabs
  have hψsq : ψ₀ ^ 2 ≤ 1 / 10000 :=
    calc ψ₀ ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ hψ.le hψ1 2
      _ = 1 / 10000 := by norm_num
  have hT5 : tan ψ₀ / ψ₀ ≤ 1 + 1 / 30000 + 14 / 10000000000 := by
    have ht := (tan_ratio_bounds hψ hψ1).2
    have h4 : ψ₀ ^ 4 ≤ 1 / 100000000 := by
      have := mul_le_mul hψsq hψsq (sq_nonneg ψ₀) (by norm_num)
      rw [show ψ₀ ^ 4 = ψ₀ ^ 2 * ψ₀ ^ 2 by ring]; linarith only [this]
    linarith only [ht, h4, hψsq]
  have hcT := FixedInterval.mem_const (1 + 1 / 30000 + 14 / 10000000000 : ℚ)
  have hqT : ((1 + 1 / 30000 + 14 / 10000000000 : ℚ) : ℝ) =
      (1 + 1 / 30000 + 14 / 10000000000 : ℝ) := by norm_num
  rw [hqT] at hcT
  have hTle : tan ψ₀ / ψ₀ ≤ (ThiM : ℝ) / 2 ^ 60 := by
    rw [le_div_iff₀ h2pos]; unfold ThiM; exact (mul_le_mul_of_nonneg_right hT5 h2pos.le).trans hcT.2
  have hΦloR : (1.3965 : ℝ) + 0.00033 ≤ (R.x R.sv).Φ := by
    have : ((1.3965 : ℝ) + 0.00033) * 2 ^ 60 ≤ (R.x R.sv).Φ * 2 ^ 60 :=
      (m6.2.trans k6R).trans (by rw [← div_le_iff₀ h2pos]; exact hΦlo)
    exact le_of_mul_le_mul_right this h2pos
  have hΦη0 : 0 ≤ (R.x R.sv).Φ + d.η R.sv (R.x R.sv).C := by linarith only [hΦloR, hηlo]
  have hσlo : (1.3965 : ℝ) ≤ dressedCoastSigma ψ₀ d R.sv (R.x R.sv) := by
    rw [hσeq]
    have h1 : (1.3965 : ℝ) ≤ (R.x R.sv).Φ + d.η R.sv (R.x R.sv).C := by linarith only [hΦloR, hηlo]
    exact h1.trans (le_mul_of_one_le_right hΦη0 hT1)
  have hσhi : dressedCoastSigma ψ₀ d R.sv (R.x R.sv) ≤ 1.4112 := by
    rw [hσeq]
    have hA : (R.x R.sv).Φ + d.η R.sv (R.x R.sv).C ≤
        ((c.hΦ : ℝ) + (((FixedInterval.const 0.00033).hi : ℤ) : ℝ)) / 2 ^ 60 := by
      rw [le_div_iff₀ h2pos, add_mul]
      have hΦ' : (R.x R.sv).Φ * 2 ^ 60 ≤ (c.hΦ : ℝ) := by rw [← le_div_iff₀ h2pos]; exact hΦhi
      have hη' : d.η R.sv (R.x R.sv).C * 2 ^ 60 ≤ (((FixedInterval.const 0.00033).hi : ℤ) : ℝ) :=
        (mul_le_mul_of_nonneg_right hηhi h2pos.le).trans m7.2
      exact add_le_add hΦ' hη'
    have hB : ((R.x R.sv).Φ + d.η R.sv (R.x R.sv).C) * (tan ψ₀ / ψ₀) ≤
        (((c.hΦ : ℝ) + (((FixedInterval.const 0.00033).hi : ℤ) : ℝ)) / 2 ^ 60) *
          ((ThiM : ℝ) / 2 ^ 60) :=
      mul_le_mul hA hTle (zero_le_one.trans hT1) (div_nonneg (by
        have h0 := hΦη0.trans hA
        rwa [le_div_iff₀ h2pos, zero_mul] at h0) h2pos.le)
    refine hB.trans ?_
    rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
    calc ((c.hΦ : ℝ) + (((FixedInterval.const 0.00033).hi : ℤ) : ℝ)) * (ThiM : ℝ)
        ≤ (((FixedInterval.const 1.4112).lo : ℤ) : ℝ) * 2 ^ 60 := k7R
      _ ≤ 1.4112 * 2 ^ 60 * 2 ^ 60 := mul_le_mul_of_nonneg_right m8.1 h2pos.le
      _ = 1.4112 * (2 ^ 60 * 2 ^ 60) := by ring
  exact ⟨⟨hsv1, hsv2⟩, ⟨hσlo, hσhi⟩, ⟨hr1, hr2⟩, hsup⟩

/-- The realized crossing data from checked tubes: with perturbation boxes for `|εᵢ| ≤ 0.0015`,
`|Λ| ≤ 0.00032`, `|η| ≤ 10⁻¹⁰`, both dressed phases chained and checked, and `initBPOK`,
`preRowsPOK`, the `RPreBox` built from the readings off phase B holds. -/
theorem holdsR_of_cert (tab : List HCell) (hs : TableSound tab) (A B : List PieceCert)
    (P OmA OmB : Array FixedInterval)
    (initA initB : Array FixedInterval) (Clo Chi0 sLo sHi : ℤ)
    (hP : P = #[⟨0, (FixedInterval.const (1 / 10000)).hi⟩])
    (hinitA : initA = #[⟨Clo, Chi0⟩, ⟨0, 0⟩])
    (hOmA : omPOKA OmA 0.0015 0.00032 (1 / 10000000000) = true)
    (hOmB : omPOKB OmB 0.0015 0.0015 0.0015 0.00032 (1 / 10000000000) = true)
    (hA : chainOK (preFieldAP tab).toFieldData initA A = true)
    (hApcs : ∀ pc ∈ A, pCheckPiece (preFieldAP tab) OmA P pc = true)
    (hB : chainOK (preFieldBP tab).toFieldData initB B = true)
    (hBpcs : ∀ pc ∈ B, pCheckPiece (preFieldBP tab) OmB P pc = true)
    (hinitB : initBPOK A initB = true) (hrows : preRowsPOK A B sLo sHi ThiM = true)
    (lΦ hΦ lr hr hr6 hΦ1 lC1 : ℤ) (hlΦ : infLo B 1 sLo sHi = some lΦ)
    (hhΦ : supHi B 1 sLo sHi = some hΦ)
    (hlr : infLo B 2 sLo sHi = some lr) (hhr : supHi B 2 sLo sHi = some hr)
    (hhr6 : supHi B 2 (ONE / 2) sHi = some hr6)
    (hhΦ1 : supHi B 1 ONE ONE = some hΦ1) (hlC1 : infLo B 0 ONE ONE = some lC1) :
    (⟨Clo, Chi0, sLo, sHi, lΦ, hΦ, lr, hr, hr6⟩ : RPreBox).Holds := by
  intro ψ₀ c₀ Θ₀ w hbox hsb d hd hdb R
  have q15 : ((0.0015 : ℚ) : ℝ) = 0.0015 := by norm_num
  have q32 : ((0.00032 : ℚ) : ℝ) = 0.00032 := by norm_num
  have q10 : ((1 / 10000000000 : ℚ) : ℝ) = 1e-10 := by norm_num
  have hε₁ : ∀ s, |d.ε₁ s| ≤ ((0.0015 : ℚ) : ℝ) := fun s ↦ by rw [q15]; exact hdb.eps1 s
  have hε₂ : ∀ s, |d.ε₂ s| ≤ ((0.0015 : ℚ) : ℝ) := fun s ↦ by rw [q15]; exact hdb.eps2 s
  have hε₃ : ∀ s, |d.ε₃ s| ≤ ((0.0015 : ℚ) : ℝ) := fun s ↦ by rw [q15]; exact hdb.eps3 s
  have hΛb : ∀ s, |d.Λ s| ≤ ((0.00032 : ℚ) : ℝ) := fun s ↦ by rw [q32]; exact hdb.lam s
  have hηb : ∀ s, |d.ηadd s| ≤ ((1 / 10000000000 : ℚ) : ℝ) := fun s ↦ by rw [q10]; exact hdb.eta s
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -, -⟩ :=
    preP_tight_of_cert tab hs A B P OmA OmB initA initB Clo Chi0 sLo sHi 0.0015 0.0015 0.0015
      0.00032 (1 / 10000000000)
      hP hinitA hOmA hOmB hA hApcs hB hBpcs hinitB hrows hbox hsb d hd hε₁ hε₂ hε₃ hΛb hηb
      (by rw [q15, q32, q10]; norm_num) R lΦ hΦ lr hr hr6 hΦ1 lC1 hlΦ hhΦ hlr hhr hhr6 hhΦ1 hlC1
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- The dressed W5 reading: the slab readings of `otPDDPE` with bounds `εbar`, `ηbar`, `ηdbar` lie
in `[-15.5, 15.5]`. -/
@[expose] def w5PReadOK (tab : List HCell) (εbar ηbar ηdbar : ℚ) (P : Array FixedInterval)
    (pcs : List PieceCert)
    (b : ℤ) : Bool :=
  match slabSupExpr (otFieldW5P tab εbar ηbar ηdbar) P pcs otPDDPE 0 b,
    slabInfExpr (otFieldW5P tab εbar ηbar ηdbar) P pcs otPDDPE 0 b with
  | some vhi, some vlo => decide (vhi ≤ (FixedInterval.const 15.5).lo ∧
      (FixedInterval.const (-15.5)).hi ≤ vlo)
  | _, _ => false

/-- W5 in the realized Big box, from the Big landing chunks of a cell that pass `w5PReadOK` with
`εbar = 0.0015`, `ηbar = 0.00175`, `ηdbar = 0.0015`, given the dressed Big windows and a bound
`0.0015` on the derivative of `η` along the manoeuvre. -/
theorem rr_W5_of_cert (tab : List HCell) (hs : TableSound tab) (hW : FlatWindowsDressedBig)
    (c : DPreBox) (hc : c.Holds 0.0015 0.002) (zlo zhi : ℚ)
    (landChunks : List ODChunk) (hlcov : dChunksCover landChunks zlo zhi = true)
    (hok : ∀ ch ∈ landChunks, ch.ok tab c 0.0015 0.002 = true ∧
      ∀ pc ∈ ch.pcs, pCheckPiece (otField3P tab) ch.Om ch.P pc = true)
    (hw5 : ∀ ch ∈ landChunks, w5PReadOK tab 0.0015 0.00175 0.0015 ch.P ch.pcs ch.whi = true)
    {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) (hsb : (c.Clo : ℝ) / 2 ^ 60 ≤ ψ₀ * c₀ ∧
      ψ₀ * c₀ ≤ (c.Chi : ℝ) / 2 ^ 60)
    (hz : rbZlo (ψ₀ * c₀) = zlo ∧ rbZhi (ψ₀ * c₀) = zhi)
    (d : Dressing) (hd : d.IsC1) (hdb : d.InRealizedBigBox) (M : FlatManoeuvre ψ₀ c₀ Θ₀ w d)
    (hM : M.IsLanding)
    (hη' : ∀ s ∈ Icc 0 (M.R.sv + M.D),
      |derivWithin (fun τ ↦ d.η τ (M.traj τ).C) (Ici 0) s| ≤ 0.0015) :
    ∀ s ∈ Icc 0 (M.R.sv + M.D), |iteratedDerivWithin 2 M.control (Ici 0) s| ≤ 15.5 := by
  obtain ⟨hIB, hΘ₀⟩ := hbox
  have h2pos : (0 : ℝ) < 2 ^ 60 := by positivity
  have heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015 :=
    fun s ↦ ⟨hdb.eps1 s, hdb.eps2 s, hdb.eps3 s⟩
  have hΛ : ∀ s, |d.Λ s| ≤ 0.00032 := hdb.lam
  have hη : ∀ s, |d.ηadd s| ≤ 0.002 := fun s ↦ (hdb.eta s).trans (by norm_num)
  obtain ⟨D₁, hD₁I, hroot₁⟩ := realized_firstRoot_exists hW ψ₀ c₀ Θ₀ w ⟨hIB, hΘ₀⟩ d hd hdb M.R
  have hDeq : M.D = D₁ := realized_landing_cost_small_root_unique_aux hM hroot₁
  have hDI : M.D ∈ Ioo (rbZlo (ψ₀ * c₀)) (rbZhi (ψ₀ * c₀)) := hDeq ▸ hD₁I
  have hZD : rbZhi (ψ₀ * c₀) ≤ rbD2 := by unfold rbZhi rbD2; split_ifs <;> norm_num
  have hZlo : u0 ≤ rbZlo (ψ₀ * c₀) := by unfold rbZlo u0; split_ifs <;> norm_num
  have hDr : M.D ∈ Ioc 0 rbD2 := ⟨M.D_pos, hDI.2.le.trans hZD⟩
  have hu0 : u0 ≤ M.D := hZlo.trans hDI.1.le
  obtain ⟨Cfun, R', _, hsv, hm1, hm2, hσ, hy'⟩ :=
    realized_firstRoot_exists_fold_aux ⟨hIB, hΘ₀⟩ hd heps hdb.lam hdb.eta
    le_rfl le_rfl (by norm_num) (by norm_num : (0.00032 : ℝ) * 6 + 1e-10 ≤ 0.002) M.R hDr M.overTilt
  obtain ⟨hzlo, hzhi⟩ := hz
  have hDq : M.D ∈ Icc (zlo : ℝ) zhi :=
    ⟨by rw [← hzlo]; exact hDI.1.le, by rw [← hzhi]; exact hDI.2.le⟩
  obtain ⟨ch, hch, hDch⟩ := dChunksCover_sound landChunks zlo zhi hlcov M.D hDq
  obtain ⟨hok1, hpcs1⟩ := hok ch hch
  have hokU := hok1
  simp only [ODChunk.ok, Bool.and_eq_true, decide_eq_true_eq] at hokU
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, -, -⟩, -⟩, -⟩, hL⟩, hPar⟩, -⟩, -⟩, -⟩, hcov0⟩ := hokU
  obtain ⟨-, htubeI⟩ := d_chunk_tube tab hs c hc ch hok1 hpcs1 ⟨hIB, hΘ₀⟩ hsb (d.fold Cfun) hm1
      hm2 R' hDch hy'
  obtain ⟨-, ⟨hP0, hP1, hP2, hP3⟩, -⟩ :=
    d_launch_mem c hc ch.init ch.P ch.Da ch.Db hL hPar ⟨hIB, hΘ₀⟩ hsb (d.fold Cfun) hm1 hm2 R' hDch
  rw [hσ] at hP2
  rw [hsv] at htubeI
  have hP : ∀ k : Fin 4, FixedInterval.mem (otParams ψ₀ M.σv M.D k) (ch.P.getD k ⟨0, 0⟩) := by
    intro k
    fin_cases k
    exacts [hP0, hP1, hP2, hP3]
  have hDwhi : M.D * 2 ^ 60 ≤ (ch.whi : ℝ) :=
    (mul_le_mul_of_nonneg_right hDch.2 h2pos.le).trans (FixedInterval.mem_const ch.Db).2
  have htube : ∀ u ∈ Icc 0 M.D, ∀ k : Fin 3, tubeLo ch.pcs k u ≤ yB M.y M.R.sv k u ∧
      yB M.y M.R.sv k u ≤ tubeHi ch.pcs k u := by
    intro u hu k
    have hmem : FixedInterval.mem u ⟨0, ch.whi⟩ :=
      ⟨by simp only [Int.cast_zero]; nlinarith [hu.1, h2pos],
        (mul_le_mul_of_nonneg_right hu.2 h2pos.le).trans hDwhi⟩
    obtain ⟨hsome, -, -⟩ := supHi_infLo_sound ch.pcs 0 0 ch.whi hcov0 u hmem
    exact tube_bounds_of_InTube ch.pcs (yB M.y M.R.sv) u (htubeI u hu) hsome k
  have hr := hw5 ch hch
  simp only [w5PReadOK] at hr
  split at hr
  swap
  · exact absurd hr Bool.false_ne_true
  rename_i vhi vlo hvhi hvlo
  simp only [decide_eq_true_eq] at hr
  obtain ⟨hhi, hlo⟩ := hr
  obtain ⟨-, hCy, -⟩ := stretch_bound ψ₀ c₀ Θ₀ w ⟨hIB, hΘ₀⟩ d hd heps hΛ hη M.R M.D
      hDr M.y M.overTilt
  obtain ⟨-, hΛC1, hηC1⟩ : ContDiff ℝ 1 d.ε₃ ∧ ContDiff ℝ 1 d.Λ ∧ ContDiff ℝ 1 d.ηadd := hd.2.2
  have hηdiff : ∀ s ∈ Ioo M.R.sv (M.R.sv + M.D), HasDerivAt (fun τ ↦ d.η τ (M.y τ).C)
      (deriv (fun τ ↦ d.η τ (M.y τ).C) s) s := by
    intro s hs'
    have hCd : DifferentiableAt ℝ (fun τ ↦ (M.y τ).C) s := by
      have := (hasDerivAt_pi.1 (M.overTilt.2.2 s hs')) 0
      exact this.differentiableAt
    have h : DifferentiableAt ℝ (fun τ ↦ d.η τ (M.y τ).C) s := by
      unfold Dressing.η
      exact ((hΛC1.differentiable one_ne_zero s).mul hCd).add (hηC1.differentiable one_ne_zero s)
    exact h.hasDerivAt
  have hηb : ∀ s ∈ Ioo M.R.sv (M.R.sv + M.D), |d.η s (M.y s).C| ≤ ((0.00175 : ℚ) : ℝ) := by
    intro s hs'
    have hC := hCy s (Ioo_subset_Icc_self hs')
    unfold Dressing.η
    have h1 : |d.Λ s * (M.y s).C| ≤ 0.00032 * 5.44 := by
      rw [abs_mul]; exact mul_le_mul (hΛ s) hC (abs_nonneg _) (by norm_num)
    calc |d.Λ s * (M.y s).C + d.ηadd s| ≤ |d.Λ s * (M.y s).C| + |d.ηadd s| := abs_add_le _ _
      _ ≤ 0.00032 * 5.44 + 1e-10 := add_le_add h1 (hdb.eta s)
      _ ≤ ((0.00175 : ℚ) : ℝ) := by norm_num
  have hηdb : ∀ s ∈ Ioo M.R.sv (M.R.sv + M.D), |deriv (fun τ ↦ d.η τ (M.y τ).C) s| ≤
      ((0.0015 : ℚ) : ℝ) := by
    intro s hs'
    have hs0 : 0 < s := M.R.sv_pos.trans hs'.1
    have hEq : (fun τ ↦ d.η τ (M.traj τ).C) =ᶠ[𝓝 s] fun τ ↦ d.η τ (M.y τ).C := by
      filter_upwards [Ioo_mem_nhds hs'.1 hs'.2] with τ hτ
      simp only [FlatManoeuvre.traj, ite_eq_right (not_le.2 hτ.1), ite_eq_left hτ.2.le]
    have h := hη' s ⟨hs0.le, hs'.2.le⟩
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hs0), hEq.deriv_eq] at h
    exact h.trans (by norm_num)
  have hε : ∀ s, |d.ε₁ s| ≤ ((0.0015 : ℚ) : ℝ) ∧ |d.ε₂ s| ≤ ((0.0015 : ℚ) : ℝ) ∧
      |d.ε₃ s| ≤ ((0.0015 : ℚ) : ℝ) := by
    intro s
    have q : ((0.0015 : ℚ) : ℝ) = 0.0015 := by norm_num
    rw [q]; exact heps s
  exact W5P_of_cert tab hs 0.0015 0.00175 0.0015 ch.pcs ch.P ch.whi vhi vlo ⟨hIB, hΘ₀⟩ d hd hε
      (by norm_num) hΛ hη M hu0
    hηdiff hηb hηdb hP hcov0 hDwhi htube hvhi hvlo hhi hlo

end BoussinesqBlowup.Num
