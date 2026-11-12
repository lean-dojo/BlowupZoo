/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.DressedRowsSmall
public import BoussinesqBlowup.Original.Num.W5RowP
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
import Mathlib.Topology.Sheaves.Init
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# W5 in the realized Small box

`rsW5ReadOK` is the dressed W5 reading with the Small box bounds `εbar = 0.0008`, `ηbar = 0.0002`
and `|η'| ≤ 0.0002`, and `rs_W5_of_cert` proves W5 for every landing manoeuvre with a dressing in
that box from the Small dressed chunks of a cell.
-/

public section

noncomputable section
open Real Set

namespace BoussinesqBlowup.Num
open ReducedSystem

/-- The slab readings of `otPDDPE` with the Small box bounds lie in `[-15.5, 15.5]`. -/
@[expose]
def rsW5ReadOK (tab : List HCell) (P : Array FixedInterval) (pcs : List PieceCert) (b : ℤ) : Bool :=
  match slabSupExpr (otFieldW5P tab 0.0008 0.0002 0.0002) P pcs otPDDPE 0 b,
    slabInfExpr (otFieldW5P tab 0.0008 0.0002 0.0002) P pcs otPDDPE 0 b with
  | some vhi, some vlo => decide (vhi ≤ (FixedInterval.const 15.5).lo ∧
      (FixedInterval.const (-15.5)).hi ≤ vlo)
  | _, _ => false

/-- W5 in the Small box. Given a dressed pre-crossing box that holds, Small chunk covers of the θ,
positive, negative and landing ranges, the chunk checks, the landing arithmetic and `rsW5ReadOK` on
every landing chunk, every landing manoeuvre from the cell with a `C^1` dressing in the Small box
has the control's second derivative at most `15.5` in absolute value on `[0, s_v + D]`. -/
theorem rs_W5_of_cert (tab : List HCell) (hs : TableSound tab) (c : DPreBox)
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
    (hw5 : ∀ ch ∈ landChunks, rsW5ReadOK tab ch.P ch.pcs ch.whi = true)
    {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) (hsb : (c.Clo : ℝ) / 2 ^ 60 ≤ ψ₀ * c₀ ∧
      ψ₀ * c₀ ≤ (c.Chi : ℝ) / 2 ^ 60)
    (hz : rsZlo (ψ₀ * c₀) = zlo ∧ rsZhi (ψ₀ * c₀) = zhi)
    (d : Dressing) (hd : d.IsC1) (hdb : d.InAdditiveBox 0.0008 0.0002)
    (hηd : ∀ s, |deriv d.ηadd s| ≤ 0.0002)
    (M : FlatManoeuvre ψ₀ c₀ Θ₀ w d) (hM : M.IsLanding) :
    ∀ s ∈ Icc 0 (M.R.sv + M.D), |iteratedDerivWithin 2 M.control (Ici 0) s| ≤ 15.5 := by
  obtain ⟨hIB, hΘ₀⟩ := hbox
  have h2pos : (0 : ℝ) < 2 ^ 60 := by positivity
  obtain ⟨hθ, -, -, hpos2, hneg2, -⟩ :=
    ds_rows_of_cert tab hs c hc zlo zhi thetaChunks posChunks negChunks landChunks hθcov hpcov
    hncov hlcov hok hpos hneg hland harith ⟨hIB, hΘ₀⟩ hsb hz d hd hdb M.R
  have heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015 := fun s ↦
    ⟨(hdb.eps1 s).trans (by norm_num), (hdb.eps2 s).trans (by norm_num),
      (hdb.eps3 s).trans (by norm_num)⟩
  have hΛ : ∀ s, |d.Λ s| ≤ 0.00032 := fun s ↦ by rw [hdb.lam s]; norm_num
  have hη : ∀ s, |d.ηadd s| ≤ 0.002 := fun s ↦ (hdb.eta s).trans (by norm_num)
  have hZlo0 : 0 < rsZlo (ψ₀ * c₀) := by unfold rsZlo; split_ifs <;> norm_num
  have hZZ : rsZlo (ψ₀ * c₀) < rsZhi (ψ₀ * c₀) := by unfold rsZlo rsZhi; split_ifs <;> norm_num
  have hZD : rsZhi (ψ₀ * c₀) ≤ rsD2 := by unfold rsZhi rsD2; split_ifs <;> norm_num
  obtain ⟨Dstar, hDI, hroot⟩ :=
    BoussinesqBlowup.additive_firstRoot_exists_generic_aux ⟨hIB, hΘ₀⟩ hd heps hΛ hη
        M.R hZlo0 hZZ hZD
    hθ hpos2 hneg2
  have hDeq : M.D = Dstar := BoussinesqBlowup.realized_landing_cost_small_root_unique_aux hM hroot
  have hDI' : M.D ∈ Icc (zlo : ℝ) zhi := by
    rw [hDeq, ← hz.1, ← hz.2]; exact ⟨hDI.1.le, hDI.2.le⟩
  obtain ⟨ch, hch, hDch⟩ := dChunksCover_sound landChunks zlo zhi hlcov M.D hDI'
  have hokch := hok ch (by simp [hch])
  have hokb := hokch.1
  simp only [ODChunk.ok, Bool.and_eq_true, decide_eq_true_eq] at hokb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, -, -⟩, -⟩, -⟩, hL⟩, hPar⟩, -⟩, -⟩, -⟩, hcov0⟩ := hokb
  obtain ⟨-, hIn⟩ := d_chunk_tube tab hs c hc ch hokch.1 hokch.2 ⟨hIB, hΘ₀⟩ hsb d hd hdb M.R
      hDch M.overTilt
  obtain ⟨-, ⟨m0, m1, m2, m3⟩, -⟩ :=
    d_launch_mem c hc ch.init ch.P ch.Da ch.Db hL hPar ⟨hIB, hΘ₀⟩ hsb d hd hdb M.R hDch
  have hP' : ∀ k : Fin 4, FixedInterval.mem (otParams ψ₀ M.σv M.D k) (ch.P.getD k ⟨0, 0⟩) := by
    intro k
    fin_cases k
    exacts [m0, m1, m2, m3]
  have hb : M.D * 2 ^ 60 ≤ (ch.whi : ℝ) :=
    (mul_le_mul_of_nonneg_right hDch.2 h2pos.le).trans (FixedInterval.mem_const ch.Db).2
  have htube : ∀ u ∈ Icc 0 M.D, ∀ k : Fin 3,
      tubeLo ch.pcs k u ≤ yB M.y M.R.sv k u ∧ yB M.y M.R.sv k u ≤ tubeHi ch.pcs k u := by
    intro u hu k
    have hmemu : FixedInterval.mem u ⟨0, ch.whi⟩ := by
      change (((0 : ℤ) : ℤ) : ℝ) ≤ u * 2 ^ 60 ∧ u * 2 ^ 60 ≤ ((ch.whi : ℤ) : ℝ)
      push_cast
      exact ⟨mul_nonneg hu.1 h2pos.le, (mul_le_mul_of_nonneg_right hu.2 h2pos.le).trans hb⟩
    obtain ⟨hsomeu, -, -⟩ := supHi_infLo_sound ch.pcs 0 0 ch.whi hcov0 u hmemu
    exact tube_bounds_of_InTube ch.pcs (yB M.y M.R.sv) u (hIn u hu) hsomeu k
  have hrd := hw5 ch hch
  simp only [rsW5ReadOK] at hrd
  split at hrd
  · rename_i vhi vlo hvhi hvlo
    simp only [decide_eq_true_eq] at hrd
    obtain ⟨hhi, hlo⟩ := hrd
    have ha := harith
    simp only [dsArithOK, decide_eq_true_eq] at ha
    obtain ⟨-, -, h148q, -⟩ := ha
    have h148 : (1.48 : ℝ) ≤ (zlo : ℝ) := by
      have h := (Rat.cast_le (K := ℝ)).2 h148q; push_cast at h; exact h
    have hu0D : u0 ≤ M.D := by unfold u0; linarith [hDI'.1]
    have hηfun : (fun τ ↦ d.η τ (M.y τ).C) = d.ηadd := by
      funext τ
      simp [Dressing.η, hdb.lam τ]
    obtain ⟨-, -, -, -, hηC1⟩ := id hd
    have hηd' : ∀ s ∈ Ioo M.R.sv (M.R.sv + M.D),
        HasDerivAt (fun τ ↦ d.η τ (M.y τ).C) (deriv d.ηadd s) s := by
      intro s _
      rw [hηfun]
      exact ((hηC1.differentiable (by norm_num)) s).hasDerivAt
    have q8 : ((0.0008 : ℚ) : ℝ) = 0.0008 := by norm_num
    have q2 : ((0.0002 : ℚ) : ℝ) = 0.0002 := by norm_num
    have hε : ∀ s, |d.ε₁ s| ≤ ((0.0008 : ℚ) : ℝ) ∧ |d.ε₂ s| ≤ ((0.0008 : ℚ) : ℝ) ∧
        |d.ε₃ s| ≤ ((0.0008 : ℚ) : ℝ) :=
      fun s ↦ by rw [q8]; exact ⟨hdb.eps1 s, hdb.eps2 s, hdb.eps3 s⟩
    have hεb : ((0.0008 : ℚ) : ℝ) ≤ 0.0015 := by rw [q8]; norm_num
    have hηb : ∀ s ∈ Ioo M.R.sv (M.R.sv + M.D), |d.η s (M.y s).C| ≤ ((0.0002 : ℚ) : ℝ) := by
      intro s _
      rw [show d.η s (M.y s).C = d.ηadd s from congrFun hηfun s, q2]
      exact hdb.eta s
    have hηdb : ∀ s ∈ Ioo M.R.sv (M.R.sv + M.D), |deriv d.ηadd s| ≤ ((0.0002 : ℚ) : ℝ) := by
      intro s _
      rw [q2]
      exact hηd s
    exact W5P_of_cert tab hs 0.0008 0.0002 0.0002 ch.pcs ch.P ch.whi vhi vlo ⟨hIB, hΘ₀⟩ d hd hε hεb
        hΛ hη M hu0D hηd' hηb hηdb
      hP' hcov0 hb htube hvhi hvlo hhi hlo
  · exact absurd hrd Bool.false_ne_true

end BoussinesqBlowup.Num
