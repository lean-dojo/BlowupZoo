/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Elementary
import BoussinesqBlowup.Original.Num.ThetaSmallDDressed

public import BoussinesqBlowup.Original.Num.DressedRows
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
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The dressed Small windows

The windows for dressings in the Small box `|εᵢ| ≤ 0.0008`, `|η| ≤ 0.0002`, which the later stages
of the tower read. Here the sign clauses come from covers by negative chunks as well as positive
ones (`slope_neg_dcover`), and `ds_rows_of_cert` collects the Small windows of one cell.
-/

public section

noncomputable section

open Real Set

namespace BoussinesqBlowup.Num

open ReducedSystem

/-- The arithmetic of the Small landing bracket: `1.48 ≤ zlo ≤ zhi ≤ 1.59`, `sHi + zhi ≤ 3.5`,
`1 ≤ lΦ`, `hΦ ≤ 3/2` and `r(s_v) ∈ [0.28, 0.32]`. -/
@[expose] def dsArithOK (c : DPreBox) (zlo zhi : ℚ) : Bool :=
  decide (0 < zlo ∧ zlo ≤ zhi ∧ (1.48 : ℚ) ≤ zlo ∧ zhi ≤ (1.59 : ℚ) ∧
    (c.sHi : ℚ) / 2 ^ 60 + zhi ≤ 3.5 ∧
          1 ≤ (c.lΦ : ℚ) / 2 ^ 60 ∧ (c.hΦ : ℚ) / 2 ^ 60 ≤ 3 / 2 ∧ 0.28 ≤ (c.lr : ℚ) / 2 ^ 60 ∧
          (c.hr : ℚ) / 2 ^ 60 ≤ 0.32)

/-- The dressed landing slope is negative on `[a, b]` when a cover of checked negative chunks covers
it. -/
theorem slope_neg_dcover (tab : List HCell) (hs : TableSound tab) (c : DPreBox) {εbar ηbar : ℚ}
    (hc : c.Holds εbar ηbar)
    (l : List ODChunk) (a b : ℚ) (hcov : dChunksCover l a b = true)
    (hok : ∀ ch ∈ l, ch.ok tab c εbar ηbar = true ∧
      ∀ pc ∈ ch.pcs, pCheckPiece (otField3P tab) ch.Om ch.P pc = true)
    (hneg : ∀ ch ∈ l, ch.negOK = true)
    {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) (hsb : (c.Clo : ℝ) / 2 ^ 60 ≤ ψ₀ * c₀ ∧
      ψ₀ * c₀ ≤ (c.Chi : ℝ) / 2 ^ 60)
    (d : Dressing) (hd : d.IsC1) (hdb : d.InAdditiveBox εbar ηbar)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d)
    {D : ℝ} (hD : D ∈ Icc (a : ℝ) b) {r : ℝ}
    (hr : FlatLandingSlope ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) R.sv d (R.x R.sv) D r) :
      r < 0 := by
  obtain ⟨ch, hch, hDch⟩ := dChunksCover_sound l a b hcov D hD
  obtain ⟨hok1, hpcs1⟩ := hok ch hch
  exact slope_neg_dchunk tab hs c hc ch hok1 hpcs1 (hneg ch hch) hbox hsb d hd hdb R hDch hr

/-- The dressed Small windows of one cell: `Θ > 0` for `D ≤ rsD2`, a positive landing slope on
`[0.0005, 1.48]` and up to `rsZlo`, a negative one on `[1.59, 1.75]` and at `rsZhi`, and the stage
length and landing ranges for `D` between `rsZlo` and `rsZhi`. -/
theorem ds_rows_of_cert (tab : List HCell) (hs : TableSound tab) (c : DPreBox)
    (hc : c.Holds 0.0008 0.0002) (zlo zhi : ℚ)
    (thetaChunks posChunks negChunks landChunks : List ODChunk)
    (hθcov : dChunksCover thetaChunks 0.27 (6648498547 / 2 ^ 32) = true)
    (hpcov : dChunksCover posChunks 0.27 zlo = true)
    (hncov : dChunksCover negChunks zhi 1.75 = true)
    (hlcov : dChunksCover landChunks zlo zhi = true)
    (hok : ∀ ch ∈ thetaChunks ++ posChunks ++ negChunks ++ landChunks,
      ch.ok tab c 0.0008 0.0002 = true ∧
      ∀ pc ∈ ch.pcs, pCheckPiece (otField3P tab) ch.Om ch.P pc = true)
    (hpos : ∀ ch ∈ posChunks, ch.posOK = true) (hneg : ∀ ch ∈ negChunks, ch.negOK = true)
    (hland : ∀ ch ∈ landChunks, ch.landOK tab = true) (harith : dsArithOK c zlo zhi = true)
    {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) (hsb : (c.Clo : ℝ) / 2 ^ 60 ≤ ψ₀ * c₀ ∧
      ψ₀ * c₀ ≤ (c.Chi : ℝ) / 2 ^ 60)
    (hz : rsZlo (ψ₀ * c₀) = zlo ∧ rsZhi (ψ₀ * c₀) = zhi)
    (d : Dressing) (hd : d.IsC1) (hdb : d.InAdditiveBox 0.0008 0.0002)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d) :
    (∀ D ∈ Ioc 0 rsD2, ∀ y : ℝ → St,
      IsFlatOverTiltTrajectory ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D R.sv d (R.x R.sv) y →
      ∀ s ∈ Icc R.sv (R.sv + D), 0 < (y s).Θ) ∧
    (∀ D ∈ Icc (0.0005 : ℝ) 1.48, ∀ r, FlatLandingSlope ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv))
      R.sv d (R.x R.sv) D r → 0 < r) ∧
    (∀ D ∈ Icc (1.59 : ℝ) 1.75, ∀ r, FlatLandingSlope ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv))
      R.sv d (R.x R.sv) D r → r < 0) ∧
    (∀ D ∈ Ioc 0 (rsZlo (ψ₀ * c₀)), ∀ r,
      FlatLandingSlope ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) R.sv d (R.x R.sv) D r → 0 < r) ∧
    (∀ r, FlatLandingSlope ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) R.sv d (R.x R.sv)
      (rsZhi (ψ₀ * c₀)) r → r < 0) ∧
    (∀ D ∈ Icc (rsZlo (ψ₀ * c₀)) (rsZhi (ψ₀ * c₀)), R.sv + D ≤ 3.8 ∧ R.sv + D ≤ 3.5 ∧
      ∀ y : ℝ → St, IsFlatOverTiltTrajectory ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D R.sv
        d (R.x R.sv) y →
        (y (R.sv + D)).Φ ∈ Icc (2.12 : ℝ) 2.42 ∧ (y (R.sv + D)).Φ ∈ Icc (2.13 : ℝ) 2.41 ∧
        (y (R.sv + D)).C ∈ Icc (3.2 : ℝ) 5.7 ∧ (y (R.sv + D)).C ∈ Icc (3.90 : ℝ) 4.10 ∧
        arctan (ψ₀ / (y (R.sv + D)).C) / ψ₀ ∈ Icc (0.175 : ℝ) 0.311 ∧
        ∀ s ∈ Icc R.sv (R.sv + D), flatBeta ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D (s - R.sv)
          (y s).C - 1 ≤ 0.35) := by
  obtain ⟨hIB, hΘ₀⟩ := hbox
  have hψ := hIB.ψ₀_pos
  have hψ1 := hIB.ψ₀_le
  have h2pos : (0 : ℝ) < 2 ^ 60 := by positivity
  obtain ⟨-, hsvhi, -, hCv, hΦlo, hΦhi, hrlo, hrhi, hΘv, hVv⟩ :=
    hc ψ₀ c₀ Θ₀ w ⟨hIB, hΘ₀⟩ hsb d hd hdb R
  have ha := harith
  simp only [dsArithOK, decide_eq_true_eq] at ha
  obtain ⟨_, _, h148q, h159q, hW4q, hΦ1q, hΦ32q, hr28q, hr32q⟩ := ha
  have h148 : (1.48 : ℝ) ≤ (zlo : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).2 h148q; push_cast at h; exact h
  have h159 : (zhi : ℝ) ≤ 1.59 := by
    have h := (Rat.cast_le (K := ℝ)).2 h159q; push_cast at h; exact h
  have hW4 : (c.sHi : ℝ) / 2 ^ 60 + (zhi : ℝ) ≤ 3.5 := by
    have h := (Rat.cast_le (K := ℝ)).2 hW4q; push_cast at h; exact h
  have hΦv1 : (1 : ℝ) ≤ (R.x R.sv).Φ := by
    have h := (Rat.cast_le (K := ℝ)).2 hΦ1q; push_cast at h; exact h.trans hΦlo
  have hΦv32 : (R.x R.sv).Φ ≤ 3 / 2 := by
    have h := (Rat.cast_le (K := ℝ)).2 hΦ32q; push_cast at h; exact hΦhi.trans h
  have hrv : (0.28 : ℝ) ≤ (R.x R.sv).V / (R.x R.sv).Θ := by
    have h := (Rat.cast_le (K := ℝ)).2 hr28q; push_cast at h; exact h.trans hrlo
  have hrv' : (R.x R.sv).V / (R.x R.sv).Θ ≤ 0.32 := by
    have h := (Rat.cast_le (K := ℝ)).2 hr32q; push_cast at h; exact hrhi.trans h
  obtain ⟨_, hT1, -⟩ := flat_E1g_smallD_tau_aux hψ hψ1
  have hσeq : dressedCoastSigma ψ₀ d R.sv (R.x R.sv) = ((R.x R.sv).Φ + d.η R.sv (R.x R.sv).C) *
      (tan ψ₀ / ψ₀) := by
    unfold dressedCoastSigma; ring
  have hηabs : |d.η R.sv (R.x R.sv).C| ≤ (0.002 : ℝ) := by
    rw [Dressing.η, hdb.lam]
    have := hdb.eta R.sv
    simp only [zero_mul, zero_add]
    linarith only [this]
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
  have hΦη0 : 0 ≤ (R.x R.sv).Φ + d.η R.sv (R.x R.sv).C := by linarith only [hΦv1, hηlo]
  have hσ0 : 0 ≤ dressedCoastSigma ψ₀ d R.sv (R.x R.sv) := by
    rw [hσeq]; exact mul_nonneg hΦη0 (zero_le_one.trans hT1)
  have hσ53 : dressedCoastSigma ψ₀ d R.sv (R.x R.sv) ≤ 5 / 3 := by
    rw [hσeq]
    have : ((R.x R.sv).Φ + d.η R.sv (R.x R.sv).C) * (tan ψ₀ / ψ₀) ≤
        (3 / 2 + 0.002) * (1 + 1 / 30000 + 14 / 10000000000) :=
      mul_le_mul (by linarith only [hΦv32, hηhi]) hT5 (zero_le_one.trans hT1) (by norm_num)
    linarith only [this]
  obtain ⟨hzlo, hzhi⟩ := hz
  have q27 : ((0.27 : ℚ) : ℝ) = (0.27 : ℝ) := by norm_num
  have q175 : ((1.75 : ℚ) : ℝ) = (1.75 : ℝ) := by norm_num
  have qD2 : ((6648498547 / 2 ^ 32 : ℚ) : ℝ) = rsD2 := by unfold rsD2; push_cast; ring
  have hΘ : ∀ D ∈ Ioc 0 rsD2, ∀ y : ℝ → St,
      IsFlatOverTiltTrajectory ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D R.sv d (R.x R.sv) y →
      ∀ s ∈ Icc R.sv (R.sv + D), 0 < (y s).Θ := by
    intro D hD y hy
    by_cases hsm : D ≤ 0.27
    · exact theta_pos_smallD_dressed hψ hψ1 hd hdb (by norm_num) (by norm_num) hCv hΦv1 hΦv32 hΘv
          hVv hσ0 hσ53 hrv hrv'
        ⟨hD.1, hsm⟩ y hy
    · push Not at hsm
      obtain ⟨ch, hch, hDch⟩ := dChunksCover_sound thetaChunks 0.27 (6648498547 / 2 ^ 32) hθcov D
        ⟨by rw [q27]; exact hsm.le, by rw [qD2]; exact hD.2⟩
      obtain ⟨hok1, hpcs1⟩ := hok ch (by simp [hch])
      exact fun s hs' ↦
          ((d_chunk_tube tab hs c hc ch hok1 hpcs1 ⟨hIB, hΘ₀⟩ hsb d hd hdb R hDch hy).1 s hs').1
  have hP : ∀ D ∈ Ioc (0 : ℝ) zlo, ∀ r, FlatLandingSlope ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv))
      R.sv d (R.x R.sv) D r → 0 < r := by
    intro D hD r hr
    by_cases hsm : D ≤ 0.27
    · exact slope_pos_smallD_dressed hψ hψ1 hd hdb (by norm_num) (by norm_num) hCv hΦv1 hΦv32 hΘv
          hVv hσ0 hσ53 hrv hrv'
        ⟨hD.1, hsm⟩ hr
    · push Not at hsm
      obtain ⟨ch, hch, hDch⟩ :=
        dChunksCover_sound posChunks 0.27 zlo hpcov D ⟨by rw [q27]; exact hsm.le, hD.2⟩
      obtain ⟨hok1, hpcs1⟩ := hok ch (by simp [hch])
      exact slope_pos_dchunk tab hs c hc ch hok1 hpcs1 (hpos ch hch) ⟨hIB, hΘ₀⟩ hsb d
          hd hdb R hDch hr
  have hN : ∀ D ∈ Icc (zhi : ℝ) 1.75, ∀ r,
      FlatLandingSlope ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) R.sv d (R.x R.sv) D r →
      r < 0 := by
    intro D hD r hr
    exact slope_neg_dcover tab hs c hc negChunks zhi 1.75 hncov (fun ch hch ↦
        hok ch (by simp [hch])) hneg ⟨hIB, hΘ₀⟩ hsb
      d hd hdb R ⟨hD.1, by rw [q175]; exact hD.2⟩ hr
  refine ⟨hΘ, ?_, ?_, ?_, ?_, ?_⟩
  · intro D hD r hr
    exact hP D ⟨by linarith only [hD.1], hD.2.trans h148⟩ r hr
  · intro D hD r hr
    exact hN D ⟨h159.trans hD.1, hD.2⟩ r hr
  · rw [hzlo]
    exact hP
  · rw [hzhi]
    intro r hr
    exact hN zhi ⟨le_rfl, h159.trans (by norm_num)⟩ r hr
  · rw [hzlo, hzhi]
    intro D hD
    refine ⟨?_, ?_, ?_⟩
    · linarith only [hsvhi, hD.2, hW4]
    · linarith only [hsvhi, hD.2, hW4]
    · intro y hy
      obtain ⟨ch, hchL, hDch⟩ := dChunksCover_sound landChunks zlo zhi hlcov D hD
      obtain ⟨hok1, hpcs1⟩ := hok ch (by simp [hchL])
      have hl := hland ch hchL
      simp only [ODChunk.landOK] at hl
      split at hl
      swap
      · exact absurd hl Bool.false_ne_true
      rename_i lC hC lΦ hΦ bm e1 e2 e3 e4 e5
      simp only [decide_eq_true_eq] at hl
      obtain ⟨w1, w2, w3, w4, w5⟩ := hl
      obtain ⟨⟨hClo, hChi⟩, ⟨hΦlo', hΦhi'⟩, hβ⟩ :=
        landing_dchunk tab hs c hc ch hok1 hpcs1 lC hC lΦ hΦ bm e1 e2 e3 e4 e5 ⟨hIB, hΘ₀⟩ hsb d
          hd hdb R hDch hy
      have c1 := FixedInterval.mem_const (3.90 : ℚ)
      have c2 := FixedInterval.mem_const (4.10 : ℚ)
      have c3 := FixedInterval.mem_const (2.13 : ℚ)
      have c4 := FixedInterval.mem_const (2.41 : ℚ)
      have c5 := FixedInterval.mem_const (0.35 : ℚ)
      have p1 : ((3.90 : ℚ) : ℝ) = (3.90 : ℝ) := by norm_num
      have p2 : ((4.10 : ℚ) : ℝ) = (4.10 : ℝ) := by norm_num
      have p3 : ((2.13 : ℚ) : ℝ) = (2.13 : ℝ) := by norm_num
      have p4 : ((2.41 : ℚ) : ℝ) = (2.41 : ℝ) := by norm_num
      have p5 : ((0.35 : ℚ) : ℝ) = (0.35 : ℝ) := by norm_num
      have w1R : (((FixedInterval.const 3.90).hi : ℤ) : ℝ) ≤ (lC : ℝ) := by exact_mod_cast w1
      have w2R : (hC : ℝ) ≤ (((FixedInterval.const 4.10).lo : ℤ) : ℝ) := by exact_mod_cast w2
      have w3R : (((FixedInterval.const 2.13).hi : ℤ) : ℝ) ≤ (lΦ : ℝ) := by exact_mod_cast w3
      have w4R : (hΦ : ℝ) ≤ (((FixedInterval.const 2.41).lo : ℤ) : ℝ) := by exact_mod_cast w4
      have w5R : (bm : ℝ) ≤ (((FixedInterval.const 0.35).lo : ℤ) : ℝ) := by exact_mod_cast w5
      have hC1 : (3.90 : ℝ) ≤ (y (R.sv + D)).C := by
        refine le_trans ?_ hClo
        rw [le_div_iff₀ h2pos, ← p1]; exact c1.2.trans w1R
      have hC2 : (y (R.sv + D)).C ≤ 4.10 := by
        refine hChi.trans ?_
        rw [div_le_iff₀ h2pos, ← p2]; exact w2R.trans c2.1
      have hΦ1 : (2.13 : ℝ) ≤ (y (R.sv + D)).Φ := by
        refine le_trans ?_ hΦlo'
        rw [le_div_iff₀ h2pos, ← p3]; exact c3.2.trans w3R
      have hΦ2 : (y (R.sv + D)).Φ ≤ 2.41 := by
        refine hΦhi'.trans ?_
        rw [div_le_iff₀ h2pos, ← p4]; exact w4R.trans c4.1
      have hbm : (bm : ℝ) / 2 ^ 60 ≤ 0.35 := by
        rw [div_le_iff₀ h2pos, ← p5]; exact w5R.trans c5.1
      have hGpos : 0 < (y (R.sv + D)).C := by linarith only [hC1]
      obtain ⟨ht1, ht2⟩ := tilt_from_stretch hψ hGpos
      have hW2 : arctan (ψ₀ / (y (R.sv + D)).C) / ψ₀ ∈ Icc (0.175 : ℝ) 0.311 := by
        constructor
        · have hinv : (1 : ℝ) / 4.10 ≤ 1 / (y (R.sv + D)).C := one_div_le_one_div_of_le hGpos hC2
          have hG3 : (1 : ℝ) ≤ 3 * (y (R.sv + D)).C ^ 3 := by
            have := one_le_pow₀ (show (1 : ℝ) ≤ (y (R.sv + D)).C by linarith only [hC1]) (n := 3)
            linarith only [this]
          have hfrac : ψ₀ ^ 2 / (3 * (y (R.sv + D)).C ^ 3) ≤ ψ₀ ^ 2 := div_le_self (sq_nonneg _) hG3
          have : (1 : ℝ) / 4.10 - 1 / 10000 ≤ arctan (ψ₀ / (y (R.sv + D)).C) / ψ₀ := by
            linarith only [ht1, hinv, hfrac, hψsq]
          refine le_trans ?_ this
          norm_num
        · have hinv : (1 : ℝ) / (y (R.sv + D)).C ≤
              1 / 3.90 := one_div_le_one_div_of_le (by norm_num) hC1
          refine ht2.trans (hinv.trans ?_)
          norm_num
      refine ⟨⟨by linarith only [hΦ1], by linarith only [hΦ2]⟩, ⟨hΦ1, hΦ2⟩,
          ⟨by linarith only [hC1], by linarith only [hC2]⟩,
        ⟨hC1, hC2⟩, hW2, fun s hsI ↦ (hβ s hsI).trans hbm⟩

end BoussinesqBlowup.Num
