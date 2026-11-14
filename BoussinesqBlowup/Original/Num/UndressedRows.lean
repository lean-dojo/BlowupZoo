/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Num.PreCrossingTight

public import BoussinesqBlowup.Original.Num.OverTiltRows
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
import Mathlib.Tactic.Echelon.Zsqrtd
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
# Undressed sub-boxes and the undressed windows

A `SubBoxCert` is one sub-box of the `ψ₀ c₀` axis with everything the undressed windows need: the
pre-crossing certificate and the over-tilt chunk lists for the θ, positive and landing covers, with
the separate negative chunk at `1.55`. `SubBoxCert.Valid` lists the checks, and `subBoxesCover`
checks that some sub-box contains `ψ₀ c₀ = 0`, the only value of the undressed stage.

The `sb_*` theorems read the windows off one checked sub-box, and `flatWindowsUndressedODE_of_certs`
assembles `FlatWindowsUndressedODE` from a list of checked sub-boxes.
-/

public section

noncomputable section
open Real Set Filter Topology

namespace BoussinesqBlowup.Num
open ReducedSystem

/-- An undressed sub-box certificate: the pre-crossing certificate, the over-tilt chunks of the θ,
positive and landing covers, and the separate negative chunk at `1.55`. -/
structure SubBoxCert where
  /-- The pre-crossing certificate of the sub-box. -/
  pre : PreCert
  /-- The θ chunks, which cover the hump lengths `[0.0005, 1.55]`. -/
  thetaChunks : List OTChunk
  /-- The positive chunks, which cover `[0.0005, 1.51]`. -/
  posChunks : List OTChunk
  /-- The landing chunks, which cover `[1.51, 1.55]`. -/
  landChunks : List OTChunk
  /-- The separate negative chunk, which contains the hump length `1.55`. -/
  negChunk : OTChunk

/-- The checks of an undressed sub-box certificate. -/
structure SubBoxCert.Valid (tab : List HCell) (S : SubBoxCert) : Prop where
  /-- The pre-crossing certificate passes its checks. -/
  pre : S.pre.Valid tab
  /-- The θ chunks cover `[0.0005, 1.55]`. -/
  θcov : chunksCover S.thetaChunks 0.0005 1.55 = true
  /-- The positive chunks cover `[0.0005, 1.51]`. -/
  pcov : chunksCover S.posChunks 0.0005 1.51 = true
  /-- The landing chunks cover `[1.51, 1.55]`. -/
  lcov : chunksCover S.landChunks 1.51 1.55 = true
  /-- The separate negative chunk contains `1.55`. -/
  n155 : S.negChunk.Da ≤ 1.55 ∧ 1.55 ≤ S.negChunk.Db
  /-- Every θ, positive and landing chunk and the separate negative chunk pass `OTChunk.ok`, and
  their pieces pass `checkPiece`. -/
  chunks : ∀ ch ∈ S.thetaChunks ++ S.posChunks ++ S.landChunks ++ [S.negChunk],
    ch.ok tab S.pre = true ∧ ∀ pc ∈ ch.pcs, checkPiece (otField3F tab) ch.P pc = true
  /-- Every positive chunk passes `posOK`. -/
  pos : ∀ ch ∈ S.posChunks, ch.posOK = true
  /-- The separate negative chunk passes `negOK`. -/
  neg : S.negChunk.negOK = true
  /-- Every landing chunk passes `landOK`. -/
  land : ∀ ch ∈ S.landChunks, ch.landOK tab = true

/-- Some sub-box of the list contains `ψ₀ c₀ = 0`: its range `[Clo, Chi]` contains `0`. -/
@[expose] def subBoxesCover (l : List SubBoxCert) : Bool :=
  l.any fun S => decide (S.pre.Clo ≤ 0 ∧ 0 ≤ S.pre.Chi)

/-- Soundness of `subBoxesCover`: some sub-box `[Clo, Chi]` of the list contains `0`. -/
theorem subBoxesCover_sound (l : List SubBoxCert) (h : subBoxesCover l = true) :
    ∃ S ∈ l, (S.pre.Clo : ℝ) / 2 ^ 60 ≤ 0 ∧ (0 : ℝ) ≤ (S.pre.Chi : ℝ) / 2 ^ 60 := by
  obtain ⟨S, hS, hc⟩ := List.any_eq_true.1 h
  have hc : S.pre.Clo ≤ 0 ∧ 0 ≤ S.pre.Chi := of_decide_eq_true hc
  have h20 : (0 : ℝ) < 2 ^ 60 := by positivity
  exact ⟨S, hS, div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hc.1) h20.le,
    div_nonneg (by exact_mod_cast hc.2) h20.le⟩

/-- The undressed crossing clause and W6 for every run from a checked sub-box. -/
theorem sb_crossing_W6 (tab : List HCell) (hs : TableSound tab) (S : SubBoxCert) (hS : S.Valid tab)
    {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w)
    (hsb : (S.pre.Clo : ℝ) / 2 ^ 60 ≤ ψ₀ * c₀ ∧ ψ₀ * c₀ ≤ (S.pre.Chi : ℝ) / 2 ^ 60)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl
      BoussinesqBlowup.ReducedSystem.Dressing.trivial) :
    (R.sv ∈ Icc (1.90026 : ℝ) 1.90748 ∧ coastSigma ψ₀ (R.x R.sv) ∈ Icc (1.40024 : ℝ) 1.40752 ∧
      (R.x R.sv).V / (R.x R.sv).Θ ∈ Icc (0.29240 : ℝ) 0.29652) ∧
    (∀ s ∈ Icc 0 R.sv, (R.x s).V / (R.x s).Θ ≤ 0.32) := by
  exact pre_rows_of_cert₂ tab hs S.pre.A S.pre.B preP #[⟨S.pre.Clo, S.pre.Chi⟩, ⟨0, 0⟩] S.pre.initB
    S.pre.Clo S.pre.Chi S.pre.sLo S.pre.sHi rfl rfl hS.pre.chainA hS.pre.piecesA
      hS.pre.chainB hS.pre.piecesB
    hS.pre.initB hS.pre.rows hbox hsb R

/-- The undressed landing windows W7, W4, W1, W3, W2 and W9 from a checked sub-box. -/
theorem sb_ot_rows (tab : List HCell) (hs : TableSound tab) (S : SubBoxCert) (hS : S.Valid tab)
    {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w)
    (hsb : (S.pre.Clo : ℝ) / 2 ^ 60 ≤ ψ₀ * c₀ ∧ ψ₀ * c₀ ≤ (S.pre.Chi : ℝ) / 2 ^ 60)
    (M : FlatManoeuvre ψ₀ c₀ Θ₀ w BoussinesqBlowup.ReducedSystem.Dressing.trivial)
    (hM : M.IsLanding) :
    M.D ∈ Icc (1.47 : ℝ) 1.60 ∧
    M.R.sv + M.D ≤ 3.8 ∧
    (M.y (M.R.sv + M.D)).Φ ∈ Icc (2.12 : ℝ) 2.42 ∧
    (M.y (M.R.sv + M.D)).C ∈ Icc (3.2 : ℝ) 5.7 ∧
    (M.y (M.R.sv + M.D)).C ∈ Icc (3.94 : ℝ) 4.06 ∧
    arctan (ψ₀ / (M.y (M.R.sv + M.D)).C) / ψ₀ ∈ Icc (0.175 : ℝ) 0.311 ∧
    (∀ s ∈ Icc M.R.sv (M.R.sv + M.D), flatBeta ψ₀ M.σv M.D (s - M.R.sv) (M.y s).C - 1 ≤ 0.35) := by
  exact ot_rows_of_cert tab hs S.pre hS.pre S.thetaChunks S.posChunks S.landChunks S.negChunk
      hS.θcov hS.pcov hS.lcov
    hS.n155 hS.chunks hS.pos hS.neg hS.land hbox hsb M hM

/-- The undressed windows `FlatWindowsUndressedODE` from a sound table and a list of checked
sub-boxes, one of which contains `ψ₀ c₀ = 0`. -/
theorem flatWindowsUndressedODE_of_certs (tab : List HCell) (hs : TableSound tab)
    (l : List SubBoxCert)
    (hl : ∀ S ∈ l, S.Valid tab) (hcov : subBoxesCover l = true) :
    FlatWindowsUndressedODE := by
  obtain ⟨S, hS, hlo, hhi⟩ := subBoxesCover_sound l hcov
  have hV := hl S hS
  have hsb : ∀ ψ₀ : ℝ,
      (S.pre.Clo : ℝ) / 2 ^ 60 ≤ ψ₀ * 0 ∧ ψ₀ * 0 ≤ (S.pre.Chi : ℝ) / 2 ^ 60 := fun ψ₀ => by
    rw [mul_zero]
    exact ⟨hlo, hhi⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ψ₀ Θ₀ w hbox R
    exact (sb_crossing_W6 tab hs S hV hbox (hsb ψ₀) R).1
  · intro ψ₀ Θ₀ w hbox R
    exact (sb_crossing_W6 tab hs S hV hbox (hsb ψ₀) R).2
  · intro ψ₀ Θ₀ w hbox M hM
    exact (sb_ot_rows tab hs S hV hbox (hsb ψ₀) M hM).1
  · intro ψ₀ Θ₀ w hbox M hM
    exact (sb_ot_rows tab hs S hV hbox (hsb ψ₀) M hM).2.1
  · intro ψ₀ Θ₀ w hbox M hM
    exact (sb_ot_rows tab hs S hV hbox (hsb ψ₀) M hM).2.2.1
  · intro ψ₀ Θ₀ w hbox M hM
    exact (sb_ot_rows tab hs S hV hbox (hsb ψ₀) M hM).2.2.2.2.1
  · intro ψ₀ Θ₀ w hbox M hM
    exact (sb_ot_rows tab hs S hV hbox (hsb ψ₀) M hM).2.2.2.2.2.1

end BoussinesqBlowup.Num
