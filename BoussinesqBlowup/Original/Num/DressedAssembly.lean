/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.RealizedRows
public import BoussinesqBlowup.Original.Num.DressedCrossingRows
public import BoussinesqBlowup.Original.Num.RsW5Row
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
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Dressed cells and the dressed windows

A `DSubBoxCert` is one cell `[a, b]` of the `ψ₀ c₀` axis with everything the dressed windows need:
the Big crossing data and over-tilt chunks, the Small crossing data and chunks, the realized
crossing data, and the landing bracket constants. `DSubBoxCert.Valid` lists the checks,
`dCellsCover` checks that the cells meet exactly and cover `[0, 1/100]`, and the bracket constants
agree with `rbZlo`, `rbZhi`, `rsZlo`, `rsZhi` by `rbBranchOK` and `rsBranchOK`.

`dressedGroups_of_certs` proves the dressed Big and Small windows and the realized cost windows from
a list of checked cells that cover the axis.
-/

public section

noncomputable section
open Real Set Filter Topology

namespace BoussinesqBlowup.Num
open ReducedSystem

/-- The Big landing bracket constants of a cell are the branch of `rbZlo`, `rbZhi` for it: for a
cell below `5/800` they are `[6468109919, 6674268347] / 2^32`, for one above it
`[6485289788, 6691448216] / 2^32`. -/
@[expose] def rbBranchOK (a b zlo zhi : ℚ) : Bool :=
  decide ((b ≤ 5 / 800 ∧ zlo = 6468109919 / 2 ^ 32 ∧ zhi = 6674268347 / 2 ^ 32) ∨
          (5 / 800 ≤ a ∧ zlo = 6485289788 / 2 ^ 32 ∧ zhi = 6691448216 / 2 ^ 32))

/-- The Small landing bracket constants of a cell are the branch of `rsZlo`, `rsZhi` for it, with
breaks at `4/800` for the lower end and at `1/800` and `6/800` for the upper end. -/
@[expose] def rsBranchOK (a b zlo zhi : ℚ) : Bool :=
  decide (((b ≤ 4 / 800 ∧ zlo = 6528239461 / 2 ^ 32) ∨ (4 / 800 ≤ a ∧ zlo = 6545419330 / 2 ^ 32)) ∧
          ((b ≤ 1 / 800 ∧ zhi = 6596958937 / 2 ^ 32) ∨
            (1 / 800 ≤ a ∧ b ≤ 6 / 800 ∧ zhi = 6614138806 / 2 ^ 32) ∨
           (6 / 800 ≤ a ∧ zhi = 6631318675 / 2 ^ 32)))

/-- On a cell that passes `rbBranchOK`, `rbZlo` and `rbZhi` take the cell's constants. -/
theorem rbBranchOK_sound (a b zlo zhi : ℚ) (h : rbBranchOK a b zlo zhi = true) (x : ℝ)
    (hxb : x ≤ (b : ℝ))
    (hxa : (a : ℝ) < x ∨ a ≤ 0) : rbZlo x = zlo ∧ rbZhi x = zhi := by
  simp only [rbBranchOK, decide_eq_true_eq] at h
  unfold rbZlo rbZhi
  rcases h with ⟨hb, rfl, rfl⟩ | ⟨ha, rfl, rfl⟩
  · have hx : x ≤ 5 / 800 := hxb.trans
        (by have h' := (Rat.cast_le (K := ℝ)).2 hb; push_cast at h'; exact h')
    rw [ite_eq_left hx, ite_eq_left hx]; push_cast; exact ⟨rfl, rfl⟩
  · have hx : ¬ x ≤ 5 / 800 := by
      rcases hxa with h1 | h2
      · exact not_le.2 ((show (5 / 800 : ℝ) ≤
            a by have h' := (Rat.cast_le (K := ℝ)).2 ha; push_cast at h'; exact h').trans_lt h1)
      · exfalso; have : (5 / 800 : ℚ) ≤ 0 := ha.trans h2; norm_num at this
    rw [ite_eq_right hx, ite_eq_right hx]; push_cast; exact ⟨rfl, rfl⟩

/-- On a cell that passes `rsBranchOK`, `rsZlo` and `rsZhi` take the cell's constants. -/
theorem rsBranchOK_sound (a b zlo zhi : ℚ) (h : rsBranchOK a b zlo zhi = true) (x : ℝ)
    (hxb : x ≤ (b : ℝ))
    (hxa : (a : ℝ) < x ∨ a ≤ 0) : rsZlo x = zlo ∧ rsZhi x = zhi := by
  simp only [rsBranchOK, decide_eq_true_eq] at h
  obtain ⟨hlo, hhi⟩ := h
  have above : ∀ q : ℚ, 0 < q → q ≤ a → ¬ x ≤ (q : ℝ) := by
    intro q hq hqa
    rcases hxa with h1 | h2
    · exact not_le.2 ((show (q : ℝ) ≤ a by exact_mod_cast hqa).trans_lt h1)
    · exfalso; exact absurd (hqa.trans h2) (not_le.2 hq)
  constructor
  · unfold rsZlo
    rcases hlo with ⟨hb, rfl⟩ | ⟨ha, rfl⟩
    · have hx : x ≤ 4 / 800 := hxb.trans
          (by have h' := (Rat.cast_le (K := ℝ)).2 hb; push_cast at h'; exact h')
      rw [ite_eq_left hx]; push_cast; rfl
    · have hx := above (4 / 800) (by norm_num) ha
      push_cast at hx
      rw [ite_eq_right hx]; push_cast; rfl
  · unfold rsZhi
    rcases hhi with ⟨hb, rfl⟩ | ⟨ha, hb, rfl⟩ | ⟨ha, rfl⟩
    · have hx : x ≤ 1 / 800 := hxb.trans
          (by have h' := (Rat.cast_le (K := ℝ)).2 hb; push_cast at h'; exact h')
      rw [ite_eq_left hx]; push_cast; rfl
    · have hx1 := above (1 / 800) (by norm_num) ha
      push_cast at hx1
      have hx6 : x ≤ 6 / 800 :=
        hxb.trans (by have h' := (Rat.cast_le (K := ℝ)).2 hb; push_cast at h'; exact h')
      rw [ite_eq_right hx1, ite_eq_left hx6]; push_cast; rfl
    · have hx1 := above (1 / 800) (by norm_num)
          ((show (1 / 800 : ℚ) ≤ 6 / 800 by norm_num).trans ha)
      have hx6 := above (6 / 800) (by norm_num) ha
      push_cast at hx1 hx6
      rw [ite_eq_right hx1, ite_eq_right hx6]; push_cast; rfl

/-- A dressed cell `[a, b]` of the `ψ₀ c₀` axis: the Big crossing data `cB` with bracket
`[zloB, zhiB]` and chunks for the θ, positive, landing and negative clauses, the Small crossing data
`cS` with bracket `[zloS, zhiS]` and its chunks, and the realized crossing data `cR`. -/
structure DSubBoxCert where
  /-- The lower end of the cell on the `ψ₀ c₀` axis. -/
  a : ℚ
  /-- The upper end of the cell on the `ψ₀ c₀` axis. -/
  b : ℚ
  /-- The Big crossing data, with the bound `hr6`. -/
  cB : DPreBox6
  /-- The lower end of the Big landing bracket, the cell's value of `rbZlo`. -/
  zloB : ℚ
  /-- The upper end of the Big landing bracket, the cell's value of `rbZhi`. -/
  zhiB : ℚ
  /-- The Big θ chunks, which cover `[0.27, 6691448220 / 2^32]`. -/
  thB : List ODChunk
  /-- The Big positive chunks, which cover `[0.27, zloB]`. -/
  posB : List ODChunk
  /-- The Big landing chunks, which cover `[zloB, zhiB]`. -/
  landB : List ODChunk
  /-- The Big negative chunk, which contains `zhiB`. -/
  negB : ODChunk
  /-- The Small crossing data, with the bound `hr6`. -/
  cS : DPreBox6
  /-- The lower end of the Small landing bracket, the cell's value of `rsZlo`. -/
  zloS : ℚ
  /-- The upper end of the Small landing bracket, the cell's value of `rsZhi`. -/
  zhiS : ℚ
  /-- The Small θ chunks, which cover `[0.27, 6648498547 / 2^32]`. -/
  thS : List ODChunk
  /-- The Small positive chunks, which cover `[0.27, zloS]`. -/
  posS : List ODChunk
  /-- The Small negative chunks, which cover `[zhiS, 1.75]`. -/
  negS : List ODChunk
  /-- The Small landing chunks, which cover `[zloS, zhiS]`. -/
  landS : List ODChunk
  /-- The realized crossing data of the cell. -/
  cR : RPreBox

/-- The checks of a dressed cell, for the Big box, the Small box and the realized box. -/
structure DSubBoxCert.Valid (tab : List HCell) (S : DSubBoxCert) : Prop where
  /-- The Big crossing data covers the cell. -/
  cellB : (S.cB.Clo : ℚ) / 2 ^ 60 ≤ S.a ∧ S.b ≤ (S.cB.Chi : ℚ) / 2 ^ 60
  /-- The Small crossing data covers the cell. -/
  cellS : (S.cS.Clo : ℚ) / 2 ^ 60 ≤ S.a ∧ S.b ≤ (S.cS.Chi : ℚ) / 2 ^ 60
  /-- The realized crossing data covers the cell. -/
  cellR : (S.cR.Clo : ℚ) / 2 ^ 60 ≤ S.a ∧ S.b ≤ (S.cR.Chi : ℚ) / 2 ^ 60
  /-- The Big bracket constants are the cell's branch of `rbZlo`, `rbZhi`. -/
  brB : rbBranchOK S.a S.b S.zloB S.zhiB = true
  /-- The Small bracket constants are the cell's branch of `rsZlo`, `rsZhi`. -/
  brS : rsBranchOK S.a S.b S.zloS S.zhiS = true
  /-- The Big crossing data holds for `|εᵢ| ≤ 0.0015`, `|η| ≤ 0.002`. -/
  holdsB : S.cB.Holds 0.0015 0.002
  /-- The Big θ chunks cover `[0.27, 6691448220 / 2^32]`. -/
  θcovB : dChunksCover S.thB 0.27 (6691448220 / 2 ^ 32) = true
  /-- The Big positive chunks cover `[0.27, zloB]`. -/
  pcovB : dChunksCover S.posB 0.27 S.zloB = true
  /-- The Big landing chunks cover `[zloB, zhiB]`. -/
  lcovB : dChunksCover S.landB S.zloB S.zhiB = true
  /-- The Big negative chunk contains `zhiB`. -/
  nzB : S.negB.Da ≤ S.zhiB ∧ S.zhiB ≤ S.negB.Db
  /-- Every Big chunk passes `ODChunk.ok` and its pieces pass `pCheckPiece`. -/
  okB : ∀ ch ∈ S.thB ++ S.posB ++ S.landB ++ [S.negB],
    ch.ok tab S.cB.toDPreBox 0.0015 0.002 = true ∧
    ∀ pc ∈ ch.pcs, pCheckPiece (otField3P tab) ch.Om ch.P pc = true
  /-- Every Big positive chunk passes `posOK`. -/
  posB' : ∀ ch ∈ S.posB, ch.posOK = true
  /-- The Big negative chunk passes `negOK`. -/
  negB' : S.negB.negOK = true
  /-- Every Big landing chunk passes `landOK`. -/
  landB' : ∀ ch ∈ S.landB, ch.landOK tab = true
  /-- The Big bracket passes `dArithOK`. -/
  arithB : dArithOK S.cB.toDPreBox 0.002 S.zloB S.zhiB = true
  /-- The Big crossing data passes `dW6OK`. -/
  w6B : dW6OK S.cB = true
  /-- The Small crossing data holds for `|εᵢ| ≤ 0.0008`, `|η| ≤ 0.0002`. -/
  holdsS : S.cS.Holds 0.0008 0.0002
  /-- The Small θ chunks cover `[0.27, 6648498547 / 2^32]`. -/
  θcovS : dChunksCover S.thS 0.27 (6648498547 / 2 ^ 32) = true
  /-- The Small positive chunks cover `[0.27, zloS]`. -/
  pcovS : dChunksCover S.posS 0.27 S.zloS = true
  /-- The Small negative chunks cover `[zhiS, 1.75]`. -/
  ncovS : dChunksCover S.negS S.zhiS 1.75 = true
  /-- The Small landing chunks cover `[zloS, zhiS]`. -/
  lcovS : dChunksCover S.landS S.zloS S.zhiS = true
  /-- Every Small chunk passes `ODChunk.ok` and its pieces pass `pCheckPiece`. -/
  okS : ∀ ch ∈ S.thS ++ S.posS ++ S.negS ++ S.landS,
    ch.ok tab S.cS.toDPreBox 0.0008 0.0002 = true ∧
    ∀ pc ∈ ch.pcs, pCheckPiece (otField3P tab) ch.Om ch.P pc = true
  /-- Every Small positive chunk passes `posOK`. -/
  posS' : ∀ ch ∈ S.posS, ch.posOK = true
  /-- Every Small negative chunk passes `negOK`. -/
  negS' : ∀ ch ∈ S.negS, ch.negOK = true
  /-- Every Small landing chunk passes `landOK`. -/
  landS' : ∀ ch ∈ S.landS, ch.landOK tab = true
  /-- The Small bracket passes `dsArithOK`. -/
  arithS : dsArithOK S.cS.toDPreBox S.zloS S.zhiS = true
  /-- The Small crossing data passes `dsCrossOK`. -/
  crossS : dsCrossOK S.cS 0.0002 = true
  /-- Every Small landing chunk passes the Small W5 reading. -/
  w5S : ∀ ch ∈ S.landS, rsW5ReadOK tab ch.P ch.pcs ch.whi = true

  /-- The realized crossing data holds. -/
  holdsR : S.cR.Holds
  /-- The realized crossing data passes `rrCrossOK`. -/
  crossR : rrCrossOK S.cR = true
  /-- Every Big landing chunk passes the realized W5 reading. -/
  w5R : ∀ ch ∈ S.landB, w5PReadOK tab 0.0015 0.00175 0.0015 ch.P ch.pcs ch.whi = true

/-- The dressed cells cover `[0, 1/100]`: the first starts at or below `0`, each starts exactly
where the last ends, and the last ends at or above `1/100`. -/
@[expose] def dCellsCover (l : List DSubBoxCert) : Bool :=
  match l with
  | [] => false
  | S :: rest => decide (S.a ≤ 0) && go S rest
where
  /-- Checks that each cell starts exactly where the previous one ends and that the last ends at or
  above `1/100`. -/
  go : DSubBoxCert → List DSubBoxCert → Bool
  | S, [] => decide ((1 : ℚ) / 100 ≤ S.b)
  | S, S' :: rest => decide (S'.a = S.b) && go S' rest

/-- A point between the first cell's start and `1/100` lies in some cell of a list accepted by
`dCellsCover.go`, in the half-open sense the branch checks need. -/
private theorem dCells_route_go_aux : ∀ (rest : List DSubBoxCert) (S : DSubBoxCert),
    dCellsCover.go S rest = true →
    ∀ x : ℝ, ((S.a : ℝ) < x ∨ S.a ≤ 0) → x ≤ 1 / 100 →
      ∃ S' ∈ S :: rest, x ≤ (S'.b : ℝ) ∧ ((S'.a : ℝ) < x ∨ S'.a ≤ 0) := by
  intro rest
  induction rest with
  | nil =>
    intro S h x hxa hx1
    simp only [dCellsCover.go, decide_eq_true_eq] at h
    exact ⟨S, List.mem_cons_self,
        hx1.trans (by have h' := (Rat.cast_le (K := ℝ)).2 h; push_cast at h'; exact h'), hxa⟩
  | cons S' rest ih =>
    intro S h x hxa hx1
    simp only [dCellsCover.go, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases le_or_gt x (S.b : ℝ) with hle | hlt
    · exact ⟨S, List.mem_cons_self, hle, hxa⟩
    · have hxa' : (S'.a : ℝ) < x ∨ S'.a ≤ 0 := Or.inl (by rw [h.1]; exact hlt)
      obtain ⟨T, hT, hTx⟩ := ih S' h.2 x hxa' hx1
      exact ⟨T, List.mem_cons_of_mem _ hT, hTx⟩

/-- Every `x ∈ [0, 1/100]` lies in a cell `[a, b]` of a covering list, with `a < x` or `a ≤ 0`. -/
theorem dCells_route (l : List DSubBoxCert) (h : dCellsCover l = true) (x : ℝ) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1 / 100) :
    ∃ S ∈ l, (S.a : ℝ) ≤ x ∧ x ≤ (S.b : ℝ) ∧ ((S.a : ℝ) < x ∨ S.a ≤ 0) := by
  cases l with
  | nil => simp [dCellsCover] at h
  | cons S rest =>
    simp only [dCellsCover, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨T, hT, hxb, hxa⟩ := dCells_route_go_aux rest S h.2 x (Or.inr h.1) hx1
    refine ⟨T, hT, ?_, hxb, hxa⟩
    rcases hxa with h1 | h2
    · exact h1.le
    · exact le_trans (by exact_mod_cast h2) hx0

/-- For a box point, some checked cell of a covering list contains `ψ₀ c₀` in its Big, Small and
realized data, and its bracket constants are the values of `rbZlo`, `rbZhi`, `rsZlo`, `rsZhi` there.
-/
theorem dCells_pick (tab : List HCell) (l : List DSubBoxCert) (hl : ∀ S ∈ l, S.Valid tab)
    (hcov : dCellsCover l = true)
    {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) :
    ∃ S ∈ l, ((S.cB.Clo : ℝ) / 2 ^ 60 ≤ ψ₀ * c₀ ∧ ψ₀ * c₀ ≤ (S.cB.Chi : ℝ) / 2 ^ 60) ∧
      ((S.cS.Clo : ℝ) / 2 ^ 60 ≤ ψ₀ * c₀ ∧ ψ₀ * c₀ ≤ (S.cS.Chi : ℝ) / 2 ^ 60) ∧
      ((S.cR.Clo : ℝ) / 2 ^ 60 ≤ ψ₀ * c₀ ∧ ψ₀ * c₀ ≤ (S.cR.Chi : ℝ) / 2 ^ 60) ∧
      (rbZlo (ψ₀ * c₀) = S.zloB ∧ rbZhi (ψ₀ * c₀) = S.zhiB) ∧
      (rsZlo (ψ₀ * c₀) = S.zloS ∧ rsZhi (ψ₀ * c₀) = S.zhiS) := by
  obtain ⟨hIB, -⟩ := hbox
  have hx0 : 0 ≤ ψ₀ * c₀ := mul_nonneg hIB.ψ₀_pos.le hIB.c₀_mem.1
  have hx1 : ψ₀ * c₀ ≤ 1 / 100 := by
    have := mul_le_mul hIB.ψ₀_le hIB.c₀_mem.2 hIB.c₀_mem.1 (by norm_num)
    linarith only [this]
  obtain ⟨S, hS, hxa, hxb, hroute⟩ := dCells_route l hcov (ψ₀ * c₀) hx0 hx1
  have hOK := hl S hS
  have cB1 : (S.cB.Clo : ℝ) / 2 ^ 60 ≤ (S.a : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).2 hOK.cellB.1; push_cast at h; exact h
  have cB2 : (S.b : ℝ) ≤ (S.cB.Chi : ℝ) / 2 ^ 60 := by
    have h := (Rat.cast_le (K := ℝ)).2 hOK.cellB.2; push_cast at h; exact h
  have cS1 : (S.cS.Clo : ℝ) / 2 ^ 60 ≤ (S.a : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).2 hOK.cellS.1; push_cast at h; exact h
  have cS2 : (S.b : ℝ) ≤ (S.cS.Chi : ℝ) / 2 ^ 60 := by
    have h := (Rat.cast_le (K := ℝ)).2 hOK.cellS.2; push_cast at h; exact h
  have cR1 : (S.cR.Clo : ℝ) / 2 ^ 60 ≤ (S.a : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).2 hOK.cellR.1; push_cast at h; exact h
  have cR2 : (S.b : ℝ) ≤ (S.cR.Chi : ℝ) / 2 ^ 60 := by
    have h := (Rat.cast_le (K := ℝ)).2 hOK.cellR.2; push_cast at h; exact h
  exact ⟨S, hS, ⟨cB1.trans hxa, hxb.trans cB2⟩, ⟨cS1.trans hxa, hxb.trans cS2⟩,
      ⟨cR1.trans hxa, hxb.trans cR2⟩,
    rbBranchOK_sound S.a S.b S.zloB S.zhiB hOK.brB _ hxb hroute,
      rsBranchOK_sound S.a S.b S.zloS S.zhiS hOK.brS _ hxb hroute⟩

/-- The dressed Big windows `FlatWindowsDressedBig` from checked cells that cover the axis. -/
theorem flatWindowsDressedBig_of_certs (tab : List HCell) (hs : TableSound tab)
    (l : List DSubBoxCert) (hl : ∀ S ∈ l, S.Valid tab)
    (hcov : dCellsCover l = true) : FlatWindowsDressedBig := by
  have key : ∀ ψ₀ c₀ Θ₀ w, IsBoxPoint ψ₀ c₀ Θ₀ w → ∀ d : Dressing, d.IsC1 →
      d.InAdditiveBox 0.0015 0.002 →
      ∀ R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d, ∃ S ∈ l,
        ((S.cB.Clo : ℝ) / 2 ^ 60 ≤ ψ₀ * c₀ ∧ ψ₀ * c₀ ≤ (S.cB.Chi : ℝ) / 2 ^ 60) ∧
        ((∀ D ∈ Ioc 0 rbD2, ∀ y : ℝ → St,
          IsFlatOverTiltTrajectory ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D R.sv
          d (R.x R.sv) y →
            ∀ s ∈ Icc R.sv (R.sv + D), 0 < (y s).Θ) ∧
        (∀ D ∈ Ioc 0 (rbZlo (ψ₀ * c₀)), ∀ r,
          FlatLandingSlope ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) R.sv d
          (R.x R.sv) D r → 0 < r) ∧
        (∀ r, FlatLandingSlope ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) R.sv d (R.x R.sv)
          (rbZhi (ψ₀ * c₀)) r → r < 0) ∧
        (∀ D ∈ Icc (rbZlo (ψ₀ * c₀)) (rbZhi (ψ₀ * c₀)),
          4 * (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) * D / 27 ∈ Icc (0.305 : ℝ) 0.3275 ∧
          R.sv + D ≤ 3.8 ∧ R.sv + D ≤ 3.5 ∧
          ∀ y : ℝ → St, IsFlatOverTiltTrajectory ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D R.sv
            d (R.x R.sv) y →
            (y (R.sv + D)).Φ ∈ Icc (2.12 : ℝ) 2.42 ∧ (y (R.sv + D)).Φ ∈ Icc (2.13 : ℝ) 2.41 ∧
            (y (R.sv + D)).C ∈ Icc (3.2 : ℝ) 5.7 ∧ (y (R.sv + D)).C ∈ Icc (3.90 : ℝ) 4.10 ∧
            arctan (ψ₀ / (y (R.sv + D)).C) / ψ₀ ∈ Icc (0.175 : ℝ) 0.311 ∧
            ∀ s ∈ Icc R.sv (R.sv + D),
              flatBeta ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D (s - R.sv) (y s).C -
              1 ≤ 0.35)) := by
    intro ψ₀ c₀ Θ₀ w hbox d hd hdb R
    obtain ⟨S, hS, hsbB, -, -, hzB, -⟩ := dCells_pick tab l hl hcov hbox
    have hOK := hl S hS
    exact ⟨S, hS, hsbB, d_rows_of_cert tab hs S.cB.toDPreBox (DPreBox6.toHolds S.cB hOK.holdsB)
        S.zloB S.zhiB S.thB S.posB S.landB S.negB hOK.θcovB hOK.pcovB
      hOK.lcovB hOK.nzB hOK.okB hOK.posB' hOK.negB' hOK.landB' hOK.arithB hbox hsbB hzB d hd hdb R⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ψ₀ c₀ Θ₀ w hbox d hd hdb R
    obtain ⟨S, hS, hsbB, -⟩ := dCells_pick tab l hl hcov hbox
    exact rbW6On_of_holds S.cB (hl S hS).holdsB (hl S hS).w6B ψ₀ c₀ Θ₀ w hbox hsbB d hd hdb R
  · intro ψ₀ c₀ Θ₀ w hbox d hd hdb R
    obtain ⟨S, -, -, -, h1, h2, -⟩ := key ψ₀ c₀ Θ₀ w hbox d hd hdb R
    exact ⟨h1, h2⟩
  · intro ψ₀ c₀ Θ₀ w hbox d hd hdb R
    obtain ⟨S, -, -, h0, -⟩ := key ψ₀ c₀ Θ₀ w hbox d hd hdb R
    exact h0
  · intro ψ₀ c₀ Θ₀ w hbox d hd hdb R D hD
    obtain ⟨S, -, -, -, -, -, hW⟩ := key ψ₀ c₀ Θ₀ w hbox d hd hdb R
    exact (hW D hD).1
  · intro ψ₀ c₀ Θ₀ w hbox d hd hdb R D hD
    obtain ⟨S, -, -, -, -, -, hW⟩ := key ψ₀ c₀ Θ₀ w hbox d hd hdb R
    exact (hW D hD).2.1
  · intro ψ₀ c₀ Θ₀ w hbox d hd hdb R D hD
    obtain ⟨S, -, -, -, -, -, hW⟩ := key ψ₀ c₀ Θ₀ w hbox d hd hdb R
    exact (hW D hD).2.2.1
  · intro ψ₀ c₀ Θ₀ w hbox d hd hdb R D hD y hy
    obtain ⟨S, -, -, -, -, -, hW⟩ := key ψ₀ c₀ Θ₀ w hbox d hd hdb R
    exact ((hW D hD).2.2.2 y hy).1
  · intro ψ₀ c₀ Θ₀ w hbox d hd hdb R D hD y hy
    obtain ⟨S, -, -, -, -, -, hW⟩ := key ψ₀ c₀ Θ₀ w hbox d hd hdb R
    exact ((hW D hD).2.2.2 y hy).2.1
  · intro ψ₀ c₀ Θ₀ w hbox d hd hdb R D hD y hy
    obtain ⟨S, -, -, -, -, -, hW⟩ := key ψ₀ c₀ Θ₀ w hbox d hd hdb R
    exact ((hW D hD).2.2.2 y hy).2.2.1
  · intro ψ₀ c₀ Θ₀ w hbox d hd hdb R D hD y hy
    obtain ⟨S, -, -, -, -, -, hW⟩ := key ψ₀ c₀ Θ₀ w hbox d hd hdb R
    exact ((hW D hD).2.2.2 y hy).2.2.2.1
  · intro ψ₀ c₀ Θ₀ w hbox d hd hdb R D hD y hy
    obtain ⟨S, -, -, -, -, -, hW⟩ := key ψ₀ c₀ Θ₀ w hbox d hd hdb R
    exact ((hW D hD).2.2.2 y hy).2.2.2.2.1
  · intro ψ₀ c₀ Θ₀ w hbox d hd hdb R D hD y hy
    obtain ⟨S, -, -, -, -, -, hW⟩ := key ψ₀ c₀ Θ₀ w hbox d hd hdb R
    exact ((hW D hD).2.2.2 y hy).2.2.2.2.2

/-- The dressed Small windows `FlatWindowsDressedSmall` from checked cells that cover the axis. -/
theorem flatWindowsDressedSmall_of_certs (tab : List HCell) (hs : TableSound tab)
    (l : List DSubBoxCert) (hl : ∀ S ∈ l, S.Valid tab)
    (hcov : dCellsCover l = true) : FlatWindowsDressedSmall := by
  have key : ∀ ψ₀ c₀ Θ₀ w, IsBoxPoint ψ₀ c₀ Θ₀ w → ∀ d : Dressing, d.IsC1 →
      d.InAdditiveBox 0.0008 0.0002 →
      ∀ R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d, ∃ S ∈ l,
        ((S.cS.Clo : ℝ) / 2 ^ 60 ≤ ψ₀ * c₀ ∧ ψ₀ * c₀ ≤ (S.cS.Chi : ℝ) / 2 ^ 60) ∧
        ((∀ D ∈ Ioc 0 rsD2, ∀ y : ℝ → St,
          IsFlatOverTiltTrajectory ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D R.sv
          d (R.x R.sv) y →
            ∀ s ∈ Icc R.sv (R.sv + D), 0 < (y s).Θ) ∧
        (∀ D ∈ Icc (0.0005 : ℝ) 1.48, ∀ r,
          FlatLandingSlope ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) R.sv d
          (R.x R.sv) D r → 0 < r) ∧
        (∀ D ∈ Icc (1.59 : ℝ) 1.75, ∀ r,
          FlatLandingSlope ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) R.sv d
          (R.x R.sv) D r → r < 0) ∧
        (∀ D ∈ Ioc 0 (rsZlo (ψ₀ * c₀)), ∀ r,
          FlatLandingSlope ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) R.sv d
          (R.x R.sv) D r → 0 < r) ∧
        (∀ r, FlatLandingSlope ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) R.sv d (R.x R.sv)
          (rsZhi (ψ₀ * c₀)) r → r < 0) ∧
        (∀ D ∈ Icc (rsZlo (ψ₀ * c₀)) (rsZhi (ψ₀ * c₀)), R.sv + D ≤ 3.8 ∧ R.sv + D ≤ 3.5 ∧
          ∀ y : ℝ → St, IsFlatOverTiltTrajectory ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D R.sv
            d (R.x R.sv) y →
            (y (R.sv + D)).Φ ∈ Icc (2.12 : ℝ) 2.42 ∧ (y (R.sv + D)).Φ ∈ Icc (2.13 : ℝ) 2.41 ∧
            (y (R.sv + D)).C ∈ Icc (3.2 : ℝ) 5.7 ∧ (y (R.sv + D)).C ∈ Icc (3.90 : ℝ) 4.10 ∧
            arctan (ψ₀ / (y (R.sv + D)).C) / ψ₀ ∈ Icc (0.175 : ℝ) 0.311 ∧
            ∀ s ∈ Icc R.sv (R.sv + D),
              flatBeta ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D (s - R.sv) (y s).C -
              1 ≤ 0.35)) := by
    intro ψ₀ c₀ Θ₀ w hbox d hd hdb R
    obtain ⟨S, hS, -, hsbS, -, -, hzS⟩ := dCells_pick tab l hl hcov hbox
    have hOK := hl S hS
    exact ⟨S, hS, hsbS, ds_rows_of_cert tab hs S.cS.toDPreBox (DPreBox6.toHolds S.cS hOK.holdsS)
        S.zloS S.zhiS S.thS S.posS S.negS S.landS hOK.θcovS hOK.pcovS
      hOK.ncovS hOK.lcovS hOK.okS hOK.posS' hOK.negS' hOK.landS' hOK.arithS hbox hsbS
        hzS d hd hdb R⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ψ₀ c₀ Θ₀ w hbox d hd hdb R
    obtain ⟨S, hS, -, hsbS, -⟩ := dCells_pick tab l hl hcov hbox
    exact rsCrossOn_of_holds S.cS (hl S hS).holdsS (hl S hS).crossS ψ₀ c₀ Θ₀ w hbox hsbS d hd hdb R
  · intro ψ₀ c₀ Θ₀ w hbox d hd hdb R s hs'
    obtain ⟨S, hS, -, hsbS, -⟩ := dCells_pick tab l hl hcov hbox
    have :=
      (rsCrossOn_of_holds S.cS (hl S hS).holdsS (hl S hS).crossS ψ₀ c₀ Θ₀ w
          hbox hsbS d hd hdb R).2.2.2 s hs'
    linarith only [this]
  · intro ψ₀ c₀ Θ₀ w hbox d hd hdb R
    obtain ⟨S, -, -, -, h1, h2, -⟩ := key ψ₀ c₀ Θ₀ w hbox d hd hdb R
    exact ⟨h1, h2⟩
  · intro ψ₀ c₀ Θ₀ w hbox d hd hdb R
    obtain ⟨S, -, -, -, -, -, h3, h4, -⟩ := key ψ₀ c₀ Θ₀ w hbox d hd hdb R
    exact ⟨h3, h4⟩
  · intro ψ₀ c₀ Θ₀ w hbox d hd hdb R
    obtain ⟨S, -, -, h0, -⟩ := key ψ₀ c₀ Θ₀ w hbox d hd hdb R
    exact h0
  · intro ψ₀ c₀ Θ₀ w hbox d hd hdb R D hD
    obtain ⟨S, -, -, -, -, -, -, -, hW⟩ := key ψ₀ c₀ Θ₀ w hbox d hd hdb R
    exact (hW D hD).1
  · intro ψ₀ c₀ Θ₀ w hbox d hd hdb R D hD
    obtain ⟨S, -, -, -, -, -, -, -, hW⟩ := key ψ₀ c₀ Θ₀ w hbox d hd hdb R
    exact (hW D hD).2.1
  · intro ψ₀ c₀ Θ₀ w hbox d hd hdb R D hD y hy
    obtain ⟨S, -, -, -, -, -, -, -, hW⟩ := key ψ₀ c₀ Θ₀ w hbox d hd hdb R
    exact ((hW D hD).2.2 y hy).1
  · intro ψ₀ c₀ Θ₀ w hbox d hd hdb R D hD y hy
    obtain ⟨S, -, -, -, -, -, -, -, hW⟩ := key ψ₀ c₀ Θ₀ w hbox d hd hdb R
    exact ((hW D hD).2.2 y hy).2.1
  · intro ψ₀ c₀ Θ₀ w hbox d hd hdb R D hD y hy
    obtain ⟨S, -, -, -, -, -, -, -, hW⟩ := key ψ₀ c₀ Θ₀ w hbox d hd hdb R
    exact ((hW D hD).2.2 y hy).2.2.1
  · intro ψ₀ c₀ Θ₀ w hbox d hd hdb R D hD y hy
    obtain ⟨S, -, -, -, -, -, -, -, hW⟩ := key ψ₀ c₀ Θ₀ w hbox d hd hdb R
    exact ((hW D hD).2.2 y hy).2.2.2.1
  · intro ψ₀ c₀ Θ₀ w hbox d hd hdb R D hD y hy
    obtain ⟨S, -, -, -, -, -, -, -, hW⟩ := key ψ₀ c₀ Θ₀ w hbox d hd hdb R
    exact ((hW D hD).2.2 y hy).2.2.2.2.1
  · intro ψ₀ c₀ Θ₀ w hbox d hd hdb R D hD y hy
    obtain ⟨S, -, -, -, -, -, -, -, hW⟩ := key ψ₀ c₀ Θ₀ w hbox d hd hdb R
    exact ((hW D hD).2.2 y hy).2.2.2.2.2
  · intro ψ₀ c₀ Θ₀ w hbox d hd hdb hη M hM
    obtain ⟨S, hS, -, hsbS, -, -, hzS⟩ := dCells_pick tab l hl hcov hbox
    have hOK := hl S hS
    exact rs_W5_of_cert tab hs S.cS.toDPreBox (DPreBox6.toHolds S.cS hOK.holdsS) S.zloS S.zhiS S.thS
        S.posS S.negS S.landS hOK.θcovS
      hOK.pcovS hOK.ncovS hOK.lcovS hOK.okS hOK.posS' hOK.negS' hOK.landS' hOK.arithS hOK.w5S hbox
        hsbS hzS d hd hdb hη M hM

/-- The realized cost windows `FlatCostRealizedBig` from checked cells that cover the axis. -/
theorem flatCostRealizedBig_of_certs (tab : List HCell) (hs : TableSound tab) (l : List DSubBoxCert)
    (hl : ∀ S ∈ l, S.Valid tab)
    (hcov : dCellsCover l = true) : FlatCostRealizedBig := by
  have hW := flatWindowsDressedBig_of_certs tab hs l hl hcov
  refine ⟨?_, ?_⟩
  · intro ψ₀ c₀ Θ₀ w hbox d hd hdb R
    obtain ⟨S, hS, -, -, hsbR, -⟩ := dCells_pick tab l hl hcov hbox
    exact rr_crossing_of_holds S.cR (hl S hS).holdsR (hl S hS).crossR hbox hsbR d hd hdb R
  · intro ψ₀ c₀ Θ₀ w hbox d hd hdb M hM hη
    obtain ⟨S, hS, hsbB, -, -, hzB, -⟩ := dCells_pick tab l hl hcov hbox
    have hOK := hl S hS
    have hokL : ∀ ch ∈ S.landB, ch.ok tab S.cB.toDPreBox 0.0015 0.002 = true ∧
        ∀ pc ∈ ch.pcs, pCheckPiece (otField3P tab) ch.Om ch.P pc = true :=
      fun ch hch ↦ hOK.okB ch (by simp [hch])
    exact rr_W5_of_cert tab hs hW S.cB.toDPreBox (DPreBox6.toHolds S.cB hOK.holdsB) S.zloB S.zhiB
        S.landB hOK.lcovB hokL hOK.w5R hbox hsbB hzB d hd hdb M hM hη

/-- The three dressed groups of windows, Big, Small and realized, from checked cells that cover the
axis. -/
theorem dressedGroups_of_certs (tab : List HCell) (hs : TableSound tab) (l : List DSubBoxCert)
    (hl : ∀ S ∈ l, S.Valid tab)
    (hcov : dCellsCover l = true) : FlatWindowsDressedBig ∧ FlatWindowsDressedSmall ∧
    FlatCostRealizedBig := by
  exact ⟨flatWindowsDressedBig_of_certs tab hs l hl hcov,
      flatWindowsDressedSmall_of_certs tab hs l hl hcov,
    flatCostRealizedBig_of_certs tab hs l hl hcov⟩

end BoussinesqBlowup.Num
