/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Elementary
import BoussinesqBlowup.Num.ThetaSmallDDressed

public import BoussinesqBlowup.Num.DressedRows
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

/-- The dressed Small windows of one cell: `Θ > 0` for `D ≤ rsD2`, a positive landing slope up
to `rsZlo`, a negative one at `rsZhi`, and the stage length and landing ranges for `D` between
`rsZlo` and `rsZhi`. All but the negative slope are `d_rows_core` in the box `(0.0008, 0.0002)`. -/
theorem ds_rows_of_cert (tab : List HCell) (hs : TableSound tab) (c : DPreBox)
    (hc : c.Holds 0.0008 0.0002) (zlo zhi : ℚ)
    (thetaChunks posChunks negChunks landChunks : List ODChunk)
    (hθcov : dChunksCover thetaChunks 0.27 (6648498547 / 2 ^ 32) = true)
    (hpcov : dChunksCover posChunks 0.27 zlo = true)
    (hncov : dChunksCover negChunks zhi zhi = true)
    (hlcov : dChunksCover landChunks zlo zhi = true)
    (hok : ∀ ch ∈ thetaChunks ++ posChunks ++ negChunks ++ landChunks,
      ch.ok tab c 0.0008 0.0002 = true ∧
      ∀ pc ∈ ch.pcs, pCheckPiece (otField3P tab) ch.Om ch.P pc = true)
    (hpos : ∀ ch ∈ posChunks, ch.posOK = true) (hneg : ∀ ch ∈ negChunks, ch.negOK = true)
    (hland : ∀ ch ∈ landChunks, ch.landOK tab = true) (harith : dsArithOK c zlo zhi = true)
    {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) (hsb : (c.Clo : ℝ) / 2 ^ 60 ≤ ψ₀ * c₀ ∧
      ψ₀ * c₀ ≤ (c.Chi : ℝ) / 2 ^ 60)
    (hz : rsZlo = zlo ∧ rsZhi = zhi)
    (d : Dressing) (hd : d.IsC1) (hdb : d.InAdditiveBox 0.0008 0.0002)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d) :
    (∀ D ∈ Ioc 0 rsD2, ∀ y : ℝ → St,
      IsFlatOverTiltTrajectory ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D R.sv d (R.x R.sv) y →
      ∀ s ∈ Icc R.sv (R.sv + D), 0 < (y s).Θ) ∧
    (∀ D ∈ Ioc 0 rsZlo, ∀ r,
      FlatLandingSlope ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) R.sv d (R.x R.sv) D r → 0 < r) ∧
    (∀ r, FlatLandingSlope ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) R.sv d (R.x R.sv)
      rsZhi r → r < 0) ∧
    (∀ D ∈ Icc rsZlo rsZhi, R.sv + D ≤ 3.8 ∧ R.sv + D ≤ 3.5 ∧
      ∀ y : ℝ → St, IsFlatOverTiltTrajectory ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D R.sv
        d (R.x R.sv) y →
        (y (R.sv + D)).Φ ∈ Icc (2.12 : ℝ) 2.42 ∧ (y (R.sv + D)).Φ ∈ Icc (2.13 : ℝ) 2.41 ∧
        (y (R.sv + D)).C ∈ Icc (3.2 : ℝ) 5.7 ∧ (y (R.sv + D)).C ∈ Icc (3.90 : ℝ) 4.10 ∧
        arctan (ψ₀ / (y (R.sv + D)).C) / ψ₀ ∈ Icc (0.175 : ℝ) 0.311 ∧
        ∀ s ∈ Icc R.sv (R.sv + D), flatBeta ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D (s - R.sv)
          (y s).C - 1 ≤ 0.35) := by
  have ha := harith
  simp only [dsArithOK, decide_eq_true_eq] at ha
  obtain ⟨_, _, -, -, hW4q, hΦ1q, hΦ32q, hr28q, hr32q⟩ := ha
  obtain ⟨hΘ, hP, hL⟩ := d_rows_core (εbar := 0.0008) (ηbar := 0.0002) tab hs c hc (by norm_num)
    (by norm_num) zlo zhi (6648498547 / 2 ^ 32) thetaChunks posChunks landChunks hθcov hpcov hlcov
    (fun ch hch ↦ hok ch (by
      rcases List.mem_append.1 hch with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_right _ h))
    hpos hland hW4q hΦ1q hΦ32q hr28q hr32q hbox hsb d hd hdb R
  obtain ⟨hzlo, hzhi⟩ := hz
  have qD2 : ((6648498547 / 2 ^ 32 : ℚ) : ℝ) = rsD2 := by unfold rsD2; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← qD2]
    exact hΘ
  · rw [hzlo]
    exact hP
  · rw [hzhi]
    intro r hr
    exact slope_neg_dcover tab hs c hc negChunks zhi zhi hncov (fun ch hch ↦
        hok ch (by simp [hch])) hneg hbox hsb
      d hd hdb R ⟨le_rfl, le_rfl⟩ hr
  · rw [hzlo, hzhi]
    exact hL

end BoussinesqBlowup.Num
