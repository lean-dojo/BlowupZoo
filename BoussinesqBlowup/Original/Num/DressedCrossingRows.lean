/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.DressedRows
import BoussinesqBlowup.Original.Num.W6Dressed
public import BoussinesqBlowup.Original.Num.PreCrossingP
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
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
# Dressed crossing clauses and W6

The dressed crossing data with the bound `hr6` on `r` over `[1/2, s_v]` (`DPreBox6`), proved from
checked dressed pre-crossing tubes by `DPreBox6.holds_of_cert`. `d_W6_of_holds` gives the dressed
W6, `r ≤ 0.32` up to the crossing, and `ds_crossing_of_holds` the Small crossing clause:
`s_v ∈ [1.8994, 1.9084]`, `σ ∈ [1.3965, 1.4112]`, `r(s_v) ∈ [0.2912, 0.2977]` and `r ≤ 0.3012`.
-/

public section

noncomputable section
open Real Set

namespace BoussinesqBlowup.Num
open ReducedSystem

/-- A `DPreBox` with one more bound, `hr6`, on `r` over `[1/2, s_v]`. -/
structure DPreBox6 extends DPreBox where
  /-- An upper bound for `r` over `[1/2, s_v]`, in units of `2^-60`. -/
  hr6 : ℤ

/-- `DPreBox.Holds` together with `r ≤ hr6` on `[1/2, s_v]`. -/
def DPreBox6.Holds (c : DPreBox6) (εbar ηbar : ℝ) : Prop :=
  ∀ ψ₀ c₀ Θ₀ w, IsBoxPoint ψ₀ c₀ Θ₀ w → (c.Clo : ℝ) / 2 ^ 60 ≤ ψ₀ * c₀ ∧
    ψ₀ * c₀ ≤ (c.Chi : ℝ) / 2 ^ 60 →
    ∀ d : Dressing, d.IsC1 → d.InAdditiveBox εbar ηbar →
    ∀ R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d,
      (c.sLo : ℝ) / 2 ^ 60 ≤ R.sv ∧ R.sv ≤ (c.sHi : ℝ) / 2 ^ 60 ∧ 1 < R.sv ∧
      (R.x R.sv).C = ψ₀ / tan ψ₀ ∧
      (c.lΦ : ℝ) / 2 ^ 60 ≤ (R.x R.sv).Φ ∧ (R.x R.sv).Φ ≤ (c.hΦ : ℝ) / 2 ^ 60 ∧
      (c.lr : ℝ) / 2 ^ 60 ≤ (R.x R.sv).V / (R.x R.sv).Θ ∧ (R.x R.sv).V / (R.x R.sv).Θ ≤
        (c.hr : ℝ) / 2 ^ 60 ∧
      (∀ s ∈ Icc (1 / 2 : ℝ) R.sv, (R.x s).V / (R.x s).Θ ≤ (c.hr6 : ℝ) / 2 ^ 60) ∧
      0 < (R.x R.sv).Θ ∧ 0 < (R.x R.sv).V

/-- A `DPreBox6` that holds gives its `DPreBox`. -/
theorem DPreBox6.toHolds (c : DPreBox6) {εbar ηbar : ℝ} (hc : c.Holds εbar ηbar) :
    c.toDPreBox.Holds εbar ηbar := by
  intro ψ₀ c₀ Θ₀ w hbox hsb d hd hdb R
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, h10, h11⟩ := hc ψ₀ c₀ Θ₀ w hbox hsb d hd hdb R
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h10, h11⟩

/-- The dressed crossing data from checked tubes. If the perturbation boxes contain the additive box
(with `Λ = 0`), both dressed phases chain and check, and `initBPOK` and `preRowsPOK` hold, then the
`DPreBox6` built from the readings off phase B holds for that box. -/
theorem DPreBox6.holds_of_cert (tab : List HCell) (hs : TableSound tab) (εbar ηbar : ℚ)
    (hm : εbar ≤ 0.0015 ∧ ηbar ≤ 0.002)
    (A B : List PieceCert) (P OmA OmB : Array FixedInterval) (initA initB : Array FixedInterval)
    (Clo Chi0 sLo sHi : ℤ)
    (hP : P = #[⟨0, (FixedInterval.const (1 / 10000)).hi⟩])
    (hinitA : initA = #[⟨Clo, Chi0⟩, ⟨0, 0⟩])
    (hOmA : omPOKA OmA εbar 0 ηbar = true) (hOmB : omPOKB OmB εbar εbar εbar 0 ηbar = true)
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
    ({ Clo := Clo, Chi := Chi0, sLo := sLo, sHi := sHi, lΦ := lΦ, hΦ := hΦ, lr := lr,
        hr := hr, hr6 := hr6 } : DPreBox6).Holds εbar ηbar := by
  intro ψ₀ c₀ Θ₀ w hbox hsb d hd hdb R
  have hε₁ : ∀ s, |d.ε₁ s| ≤ ((εbar : ℚ) : ℝ) := fun s ↦ hdb.eps1 s
  have hε₂ : ∀ s, |d.ε₂ s| ≤ ((εbar : ℚ) : ℝ) := fun s ↦ hdb.eps2 s
  have hε₃ : ∀ s, |d.ε₃ s| ≤ ((εbar : ℚ) : ℝ) := fun s ↦ hdb.eps3 s
  have hΛb : ∀ s, |d.Λ s| ≤ ((0 : ℚ) : ℝ) := fun s ↦ by rw [hdb.lam s]; simp
  have hηb : ∀ s, |d.ηadd s| ≤ ((ηbar : ℚ) : ℝ) := fun s ↦ hdb.eta s
  have hm' : ((εbar : ℚ) : ℝ) ≤ 0.0015 ∧ ((εbar : ℚ) : ℝ) ≤ 0.0015 ∧ ((εbar : ℚ) : ℝ) ≤ 0.0015 ∧
      ((0 : ℚ) : ℝ) ≤ 0.00032 ∧
      ((ηbar : ℚ) : ℝ) ≤ 0.002 ∧ ((0 : ℚ) : ℝ) * 6 + ((ηbar : ℚ) : ℝ) ≤ 0.002 := by
    have h1 : ((εbar : ℚ) : ℝ) ≤ 0.0015 := by
      have := (Rat.cast_le (K := ℝ)).2 hm.1; push_cast at this; linarith
    have h2 : ((ηbar : ℚ) : ℝ) ≤ 0.002 := by
      have := (Rat.cast_le (K := ℝ)).2 hm.2; push_cast at this; linarith
    refine ⟨h1, h1, h1, by norm_num, h2, by push_cast; linarith⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -, -⟩ :=
    preP_tight_of_cert tab hs A B P OmA OmB initA initB Clo Chi0 sLo sHi εbar εbar εbar 0 ηbar
      hP hinitA hOmA hOmB hA hApcs hB hBpcs hinitB hrows hbox hsb d hd hε₁ hε₂ hε₃ hΛb hηb hm' R lΦ
        hΦ lr hr hr6 hΦ1 lC1
      hlΦ hhΦ hlr hhr hhr6 hhΦ1 hlC1
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- The bound `hr6` is at most `0.32`. -/
@[expose] def dW6OK (c : DPreBox6) : Bool := decide (c.hr6 ≤ (FixedInterval.const 0.32).lo)

/-- The Small crossing check: `[sLo, sHi] ⊆ [1.8994, 1.9084]`, `r(s_v) ∈ [0.2912, 0.2977]`,
`hr6 ≤ 0.3012`, and `σ` within `[1.3965, 1.4112]` after widening `Φ` by `ηbar`. -/
@[expose] def dsCrossOK (c : DPreBox6) (ηbar : ℚ) : Bool :=
  decide ((FixedInterval.const 1.8994).hi ≤ c.sLo ∧ c.sHi ≤ (FixedInterval.const 1.9084).lo ∧
    (FixedInterval.const 0.2912).hi ≤ c.lr ∧ c.hr ≤ (FixedInterval.const 0.2977).lo ∧
    c.hr6 ≤ (FixedInterval.const 0.3012).lo ∧
    (FixedInterval.const (1.3965 + ηbar)).hi ≤ c.lΦ ∧
    (c.hΦ + (FixedInterval.const ηbar).hi) * ThiM ≤ (FixedInterval.const 1.4112).lo * ONE)

/-- Dressed W6: for a `DPreBox6` that holds and passes `dW6OK`, every dressed run from the cell has
`r ≤ 0.32` on `[0, s_v]`. -/
theorem d_W6_of_holds (c : DPreBox6) {εbar ηbar : ℚ} (hc : c.Holds εbar ηbar)
    (hε : (εbar : ℝ) ≤ 0.0015) (hη : (ηbar : ℝ) ≤ 0.002)
    (hok : dW6OK c = true)
    {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) (hsb : (c.Clo : ℝ) / 2 ^ 60 ≤ ψ₀ * c₀ ∧
      ψ₀ * c₀ ≤ (c.Chi : ℝ) / 2 ^ 60)
    (d : Dressing) (hd : d.IsC1) (hdb : d.InAdditiveBox εbar ηbar)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d) :
    ∀ s ∈ Icc 0 R.sv, (R.x s).V / (R.x s).Θ ≤ 0.32 := by
  obtain ⟨hIB, hΘ₀⟩ := hbox
  have h2pos : (0 : ℝ) < 2 ^ 60 := by positivity
  obtain ⟨-, -, -, -, -, -, -, -, hr6, -, -⟩ := hc ψ₀ c₀ Θ₀ w ⟨hIB, hΘ₀⟩ hsb d hd hdb R
  simp only [dW6OK, decide_eq_true_eq] at hok
  have m := FixedInterval.mem_const (0.32 : ℚ)
  have q : ((0.32 : ℚ) : ℝ) = 0.32 := by norm_num
  rw [q] at m
  have kR : (c.hr6 : ℝ) ≤ (((FixedInterval.const 0.32).lo : ℤ) : ℝ) := by exact_mod_cast hok
  have heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015 := fun s ↦
    ⟨(hdb.eps1 s).trans hε, (hdb.eps2 s).trans hε, (hdb.eps3 s).trans hε⟩
  have hΛ : ∀ s, |d.Λ s| ≤ 0.00032 := fun s ↦ by rw [hdb.lam s]; norm_num
  have hΛ0 : ∀ s, |d.Λ s| ≤ 0 := fun s ↦ by rw [hdb.lam s]; norm_num
  have hηa : ∀ s, |d.ηadd s| ≤ 0.002 := fun s ↦ (hdb.eta s).trans hη
  obtain ⟨-, hhalf⟩ := r_half_barrier_master ⟨hIB, hΘ₀⟩ d hd heps hΛ hηa 0 0.002 hΛ0 hηa
      (by norm_num) R
  intro s hs
  by_cases hs2 : s ≤ 1 / 2
  · exact ((hhalf s ⟨hs.1, hs2⟩).2).trans (by norm_num)
  · push Not at hs2
    have h := hr6 s ⟨hs2.le, hs.2⟩
    have : (c.hr6 : ℝ) / 2 ^ 60 ≤ 0.32 := by rw [div_le_iff₀ h2pos]; exact kR.trans m.1
    exact h.trans this

/-- The Small crossing clause from a `DPreBox6` that holds for the Small box and passes `dsCrossOK`.
-/
theorem ds_crossing_of_holds (c : DPreBox6) (hc : c.Holds 0.0008 0.0002)
    (hok : dsCrossOK c 0.0002 = true)
    {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) (hsb : (c.Clo : ℝ) / 2 ^ 60 ≤ ψ₀ * c₀ ∧
      ψ₀ * c₀ ≤ (c.Chi : ℝ) / 2 ^ 60)
    (d : Dressing) (hd : d.IsC1) (hdb : d.InAdditiveBox 0.0008 0.0002)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d) :
    R.sv ∈ Icc (1.8994 : ℝ) 1.9084 ∧ dressedCoastSigma ψ₀ d R.sv (R.x R.sv) ∈
      Icc (1.3965 : ℝ) 1.4112 ∧
    (R.x R.sv).V / (R.x R.sv).Θ ∈ Icc (0.2912 : ℝ) 0.2977 ∧
    ∀ s ∈ Icc 0 R.sv, (R.x s).V / (R.x s).Θ ≤ 0.3012 := by
  obtain ⟨hIB, hΘ₀⟩ := hbox
  have hψ := hIB.ψ₀_pos
  have hψ1 := hIB.ψ₀_le
  have h2pos : (0 : ℝ) < 2 ^ 60 := by positivity
  obtain ⟨hsvlo, hsvhi, -, _, hΦlo, hΦhi, hrlo, hrhi, hr6, -, -⟩ :=
    hc ψ₀ c₀ Θ₀ w ⟨hIB, hΘ₀⟩ hsb d hd
    (by exact_mod_cast hdb) R
  simp only [dsCrossOK, decide_eq_true_eq] at hok
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hok
  have m1 := FixedInterval.mem_const (1.8994 : ℚ)
  have m2 := FixedInterval.mem_const (1.9084 : ℚ)
  have m3 := FixedInterval.mem_const (0.2912 : ℚ)
  have m4 := FixedInterval.mem_const (0.2977 : ℚ)
  have m5 := FixedInterval.mem_const (0.3012 : ℚ)
  have m6 := FixedInterval.mem_const (1.3965 + 0.0002 : ℚ)
  have m7 := FixedInterval.mem_const (0.0002 : ℚ)
  have m8 := FixedInterval.mem_const (1.4112 : ℚ)
  have q1 : ((1.8994 : ℚ) : ℝ) = 1.8994 := by norm_num
  have q2 : ((1.9084 : ℚ) : ℝ) = 1.9084 := by norm_num
  have q3 : ((0.2912 : ℚ) : ℝ) = 0.2912 := by norm_num
  have q4 : ((0.2977 : ℚ) : ℝ) = 0.2977 := by norm_num
  have q5 : ((0.3012 : ℚ) : ℝ) = 0.3012 := by norm_num
  have q6 : ((1.3965 + 0.0002 : ℚ) : ℝ) = 1.3965 + 0.0002 := by norm_num
  have q7 : ((0.0002 : ℚ) : ℝ) = 0.0002 := by norm_num
  have q8 : ((1.4112 : ℚ) : ℝ) = 1.4112 := by norm_num
  rw [q1] at m1
  rw [q2] at m2
  rw [q3] at m3
  rw [q4] at m4
  rw [q5] at m5
  rw [q6] at m6
  rw [q7] at m7
  rw [q8] at m8
  have k1R : (((FixedInterval.const 1.8994).hi : ℤ) : ℝ) ≤ (c.sLo : ℝ) := by exact_mod_cast k1
  have k2R : (c.sHi : ℝ) ≤ (((FixedInterval.const 1.9084).lo : ℤ) : ℝ) := by exact_mod_cast k2
  have k3R : (((FixedInterval.const 0.2912).hi : ℤ) : ℝ) ≤ (c.lr : ℝ) := by exact_mod_cast k3
  have k4R : (c.hr : ℝ) ≤ (((FixedInterval.const 0.2977).lo : ℤ) : ℝ) := by exact_mod_cast k4
  have k5R : (c.hr6 : ℝ) ≤ (((FixedInterval.const 0.3012).lo : ℤ) : ℝ) := by exact_mod_cast k5
  have k6R : (((FixedInterval.const (1.3965 + 0.0002)).hi : ℤ) : ℝ) ≤ (c.lΦ : ℝ) := by
    exact_mod_cast k6
  have k7R : ((c.hΦ : ℝ) + (((FixedInterval.const 0.0002).hi : ℤ) : ℝ)) * (ThiM : ℝ) ≤
      (((FixedInterval.const 1.4112).lo : ℤ) : ℝ) * (ONE : ℝ) := by
    exact_mod_cast k7
  rw [ONE_eq] at k7R
  have hsv1 : (1.8994 : ℝ) ≤ R.sv := by
    have : (1.8994 : ℝ) * 2 ^ 60 ≤ R.sv * 2 ^ 60 :=
      (m1.2.trans k1R).trans (by rw [← div_le_iff₀ h2pos]; exact hsvlo)
    exact le_of_mul_le_mul_right this h2pos
  have hsv2 : R.sv ≤ 1.9084 := by
    have : R.sv * 2 ^ 60 ≤ 1.9084 * 2 ^ 60 :=
      (by rw [← le_div_iff₀ h2pos]; exact hsvhi : R.sv * 2 ^ 60 ≤ (c.sHi : ℝ)).trans
          (k2R.trans m2.1)
    exact le_of_mul_le_mul_right this h2pos
  have hr1 : (0.2912 : ℝ) ≤ (R.x R.sv).V / (R.x R.sv).Θ := by
    have : (0.2912 : ℝ) * 2 ^ 60 ≤ (R.x R.sv).V / (R.x R.sv).Θ * 2 ^ 60 :=
      (m3.2.trans k3R).trans (by rw [← div_le_iff₀ h2pos]; exact hrlo)
    exact le_of_mul_le_mul_right this h2pos
  have hr2 : (R.x R.sv).V / (R.x R.sv).Θ ≤ 0.2977 := by
    have : (R.x R.sv).V / (R.x R.sv).Θ * 2 ^ 60 ≤ 0.2977 * 2 ^ 60 :=
      (by rw [← le_div_iff₀ h2pos]; exact hrhi : (R.x R.sv).V /
           (R.x R.sv).Θ * 2 ^ 60 ≤ (c.hr : ℝ)).trans (k4R.trans m4.1)
    exact le_of_mul_le_mul_right this h2pos
  have heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015 := fun s ↦
    ⟨(hdb.eps1 s).trans (by norm_num), (hdb.eps2 s).trans (by norm_num),
      (hdb.eps3 s).trans (by norm_num)⟩
  have hΛ : ∀ s, |d.Λ s| ≤ 0.00032 := fun s ↦ by rw [hdb.lam s]; norm_num
  have hΛ0 : ∀ s, |d.Λ s| ≤ 0 := fun s ↦ by rw [hdb.lam s]; norm_num
  have hη : ∀ s, |d.ηadd s| ≤ 0.002 := fun s ↦ (hdb.eta s).trans (by norm_num)
  obtain ⟨-, hhalf⟩ := r_half_barrier_master ⟨hIB, hΘ₀⟩ d hd heps hΛ hη 0 0.0002 hΛ0 hdb.eta
      (by norm_num) R
  have hsup : ∀ s ∈ Icc 0 R.sv, (R.x s).V / (R.x s).Θ ≤ 0.3012 := by
    intro s hs
    by_cases hs2 : s ≤ 1 / 2
    · exact ((hhalf s ⟨hs.1, hs2⟩).2).trans (by norm_num)
    · push Not at hs2
      have h := hr6 s ⟨hs2.le, hs.2⟩
      have : (c.hr6 : ℝ) / 2 ^ 60 ≤ 0.3012 := by rw [div_le_iff₀ h2pos]; exact k5R.trans m5.1
      exact h.trans this
  obtain ⟨_, hT1, -⟩ := flat_E1g_smallD_tau_aux hψ hψ1
  have hσeq : dressedCoastSigma ψ₀ d R.sv (R.x R.sv) = ((R.x R.sv).Φ + d.η R.sv (R.x R.sv).C) *
      (tan ψ₀ / ψ₀) := by
    unfold dressedCoastSigma; ring
  have hηabs : |d.η R.sv (R.x R.sv).C| ≤ (0.0002 : ℝ) := by
    unfold Dressing.η
    rw [hdb.lam R.sv, zero_mul, zero_add]
    exact hdb.eta R.sv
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
  have hΦloR : (1.3965 : ℝ) + 0.0002 ≤ (R.x R.sv).Φ := by
    have : ((1.3965 : ℝ) + 0.0002) * 2 ^ 60 ≤ (R.x R.sv).Φ * 2 ^ 60 :=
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
        ((c.hΦ : ℝ) + (((FixedInterval.const 0.0002).hi : ℤ) : ℝ)) / 2 ^ 60 := by
      rw [le_div_iff₀ h2pos, add_mul]
      have hΦ' : (R.x R.sv).Φ * 2 ^ 60 ≤ (c.hΦ : ℝ) := by rw [← le_div_iff₀ h2pos]; exact hΦhi
      have hη' : d.η R.sv (R.x R.sv).C * 2 ^ 60 ≤ (((FixedInterval.const 0.0002).hi : ℤ) : ℝ) :=
        (mul_le_mul_of_nonneg_right hηhi h2pos.le).trans m7.2
      exact add_le_add hΦ' hη'
    have hB : ((R.x R.sv).Φ + d.η R.sv (R.x R.sv).C) * (tan ψ₀ / ψ₀) ≤
        (((c.hΦ : ℝ) + (((FixedInterval.const 0.0002).hi : ℤ) : ℝ)) / 2 ^ 60) *
          ((ThiM : ℝ) / 2 ^ 60) :=
      mul_le_mul hA hTle (zero_le_one.trans hT1) (div_nonneg (by
        have h0 := hΦη0.trans hA
        rwa [le_div_iff₀ h2pos, zero_mul] at h0) h2pos.le)
    refine hB.trans ?_
    rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
    calc ((c.hΦ : ℝ) + (((FixedInterval.const 0.0002).hi : ℤ) : ℝ)) * (ThiM : ℝ)
        ≤ (((FixedInterval.const 1.4112).lo : ℤ) : ℝ) * 2 ^ 60 := k7R
      _ ≤ 1.4112 * 2 ^ 60 * 2 ^ 60 := mul_le_mul_of_nonneg_right m8.1 h2pos.le
      _ = 1.4112 * (2 ^ 60 * 2 ^ 60) := by ring
  exact ⟨⟨hsv1, hsv2⟩, ⟨hσlo, hσhi⟩, ⟨hr1, hr2⟩, hsup⟩

/-- Dressed W6 on one cell: every run with a `C^1` dressing in the Big additive box has `r ≤ 0.32`
up to the crossing. -/
@[expose] def RbW6On (c : DPreBox) : Prop :=
  ∀ ψ₀ c₀ Θ₀ w, IsBoxPoint ψ₀ c₀ Θ₀ w → (c.Clo : ℝ) / 2 ^ 60 ≤ ψ₀ * c₀ ∧
    ψ₀ * c₀ ≤ (c.Chi : ℝ) / 2 ^ 60 →
    ∀ d : Dressing, d.IsC1 → d.InAdditiveBox 0.0015 0.002 →
    ∀ R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d,
      ∀ s ∈ Icc 0 R.sv, (R.x s).V / (R.x s).Θ ≤ 0.32

/-- The Small crossing clause on one cell, for every run with a `C^1` dressing in the Small box. -/
@[expose] def RsCrossOn (c : DPreBox) : Prop :=
  ∀ ψ₀ c₀ Θ₀ w, IsBoxPoint ψ₀ c₀ Θ₀ w → (c.Clo : ℝ) / 2 ^ 60 ≤ ψ₀ * c₀ ∧
    ψ₀ * c₀ ≤ (c.Chi : ℝ) / 2 ^ 60 →
    ∀ d : Dressing, d.IsC1 → d.InAdditiveBox 0.0008 0.0002 →
    ∀ R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d,
      R.sv ∈ Icc (1.8994 : ℝ) 1.9084 ∧ dressedCoastSigma ψ₀ d R.sv (R.x R.sv) ∈
        Icc (1.3965 : ℝ) 1.4112 ∧
      (R.x R.sv).V / (R.x R.sv).Θ ∈ Icc (0.2912 : ℝ) 0.2977 ∧
      ∀ s ∈ Icc 0 R.sv, (R.x s).V / (R.x s).Θ ≤ 0.3012

/-- `RbW6On` from a `DPreBox6` that holds for the Big box and passes `dW6OK`. -/
theorem rbW6On_of_holds (c : DPreBox6) (hc : c.Holds 0.0015 0.002) (hok : dW6OK c = true) :
    RbW6On c.toDPreBox := by
  intro ψ₀ c₀ Θ₀ w hbox hsb d hd hdb R
  exact d_W6_of_holds c (εbar := 0.0015)
      (ηbar := 0.002) (by exact_mod_cast hc) (by norm_num) (by norm_num) hok hbox hsb d hd
    (by exact_mod_cast hdb) R

/-- `RsCrossOn` from a `DPreBox6` that holds for the Small box and passes `dsCrossOK`. -/
theorem rsCrossOn_of_holds (c : DPreBox6) (hc : c.Holds 0.0008 0.0002)
    (hok : dsCrossOK c 0.0002 = true) : RsCrossOn c.toDPreBox := by
  intro ψ₀ c₀ Θ₀ w hbox hsb d hd hdb R
  exact ds_crossing_of_holds c hc hok hbox hsb d hd hdb R

end BoussinesqBlowup.Num
