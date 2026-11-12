/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Elementary

public import BoussinesqBlowup.Original.Num.OverTiltTube
public import BoussinesqBlowup.Original.Num.SlabRead
import BoussinesqBlowup.Original.Num.PreCrossingTight
import BoussinesqBlowup.Original.Num.ThetaSmallD
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Ring.Star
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
# Undressed over-tilt chunks and the landing windows

The over-tilt window is certified chunk by chunk. An `OTChunk` is a range `[Da, Db]` of hump lengths
with a chain of pieces for the window field, a parameter box and a launch box. `OTChunk.ok` checks
the chain, the barrier for `Θ`, that the launch box contains the crossing state of the pre-crossing
certificate (`otLaunchOK`) and that the parameter box contains the run's parameters (`otParamsOK`).
The sign, landing and cover checks `posOK`, `negOK`, `landOK` and `chunksCover` then read the
windows off the tubes.

`ot_rows_of_cert` collects them: for every undressed landing manoeuvre from the sub-box, the landing
root lies in `[1.47, 1.60]` (W7), the stage is at most `3.8` long (W4), and the landing values of
`Φ`, `C`, the hold control and `β - 1` meet W1, W3, W2 and W9. This is the over-tilt part of chapter
06 of the book.
-/

public section

noncomputable section
open Real Set

namespace BoussinesqBlowup.Num
open ReducedSystem

/-- `β - 1` in factored form as a formula, read by `OTChunk.landOK` for W9. -/
@[expose] def otBm1E : Expr :=
  Expr.add
    (Expr.mul (Expr.sub (Expr.mul (Expr.var 0) (Expr.var 4)) (Expr.const 1))
      (Expr.sub (Expr.const 1) (Expr.var 8)))
    (Expr.mul otBtE (Expr.var 8))

/-- `otBm1E` evaluates to `otBeta - 1` in the window variables. -/
theorem otBm1E_eval (tab : List HCell) (hs : TableSound tab) (ψ₀ σv D u : ℝ) (x : Fin 3 → ℝ) :
    evalR otBm1E ((otSem3F tab hs).env u x (otParams ψ₀ σv D)) =
      otBeta (tan ψ₀ / ψ₀) σv D u (x 0) (otH1 u) (otH2 D u) - 1 := by
  simp [FieldSem.env, evalR, otBm1E, otBtE, otSem3F, otAuxR, otParams, otBeta]
  ring

/-- The parameter box `[0, 1/10000]` of every pre-crossing certificate, for `e = ψ₀²`. -/
@[expose] def preP : Array FixedInterval := #[⟨0, (FixedInterval.const (1 / 10000)).hi⟩]

/-- An undressed pre-crossing certificate for one sub-box: the pieces of phases A and B, the start
box of phase B, the range `[Clo, Chi]` of `ψ₀ c₀` and the bracket `[sLo, sHi]` of the crossing time.
-/
structure PreCert where
  /-- The pieces of phase A, which cover `[0, 1/2]`. -/
  A : List PieceCert
  /-- The pieces of phase B, which cover `[1/2, sHi]`. -/
  B : List PieceCert
  /-- The start box of phase B at `1/2`. -/
  initB : Array FixedInterval
  /-- The lower end of the range of `ψ₀ c₀`, in units of `2^-60`. -/
  Clo : ℤ
  /-- The upper end of the range of `ψ₀ c₀`, in units of `2^-60`. -/
  Chi : ℤ
  /-- The lower end of the bracket of the crossing time, in units of `2^-60`. -/
  sLo : ℤ
  /-- The upper end of the bracket of the crossing time, in units of `2^-60`. -/
  sHi : ℤ

/-- The checks a pre-crossing certificate must pass: both chains, every piece, `initBOK` and
`preRowsOK`. -/
structure PreCert.Valid (tab : List HCell) (c : PreCert) : Prop where
  /-- Phase A chains from the start box `[Clo, Chi] × {0}`. -/
  chainA : chainOK (preFieldA tab) #[⟨c.Clo, c.Chi⟩, ⟨0, 0⟩] c.A = true
  /-- Every phase A piece checks against `preFieldA`. -/
  piecesA : ∀ pc ∈ c.A, checkPiece (preFieldA tab) preP pc = true
  /-- Phase B chains from its start box. -/
  chainB : chainOK (preFieldB tab) c.initB c.B = true
  /-- Every phase B piece checks against `preFieldB`. -/
  piecesB : ∀ pc ∈ c.B, checkPiece (preFieldB tab) preP pc = true
  /-- Phase B starts in a box containing what phase A and `preRun_half` give at `1/2`. -/
  initB : initBOK c.A c.initB = true
  /-- The crossing clause and W6 read off phase B. -/
  rows : preRowsOK c.A c.B c.sLo c.sHi ThiM = true

/-- The launch box of an over-tilt chain contains the crossing state: the box for `C` contains
`[1 / ThiM, 1]`, and the boxes for `Φ` and `r` contain phase B's walls on `[sLo, sHi]`. -/
@[expose] def otLaunchOK (c : PreCert) (init : Array FixedInterval) : Bool :=
  decide ((init.getD 0 ⟨0, 0⟩).lo * ThiM ≤ ONE * ONE ∧ ONE ≤ (init.getD 0 ⟨0, 0⟩).hi) &&
  (match infLo c.B 1 c.sLo c.sHi, supHi c.B 1 c.sLo c.sHi, infLo c.B 2 c.sLo c.sHi,
    supHi c.B 2 c.sLo c.sHi with
   | some lΦ, some hΦ, some lr, some hr =>
     decide ((init.getD 1 ⟨0, 0⟩).lo ≤ lΦ ∧ hΦ ≤ (init.getD 1 ⟨0, 0⟩).hi ∧
             (init.getD 2 ⟨0, 0⟩).lo ≤ lr ∧ hr ≤ (init.getD 2 ⟨0, 0⟩).hi)
   | _, _, _, _ => false)

/-- The parameter box of an over-tilt chain contains `e ∈ [0, 1/10000]`, `T ∈ [1, ThiM]`, `σ` as
read off phase B, and the hump lengths `[Da, Db]`. -/
@[expose] def otParamsOK (P : Array FixedInterval) (c : PreCert) (Da Db : ℚ) : Bool :=
  decide ((P.getD 0 ⟨0, 0⟩).lo ≤ 0 ∧ (FixedInterval.const (1 / 10000)).hi ≤ (P.getD 0 ⟨0, 0⟩).hi) &&
  decide ((P.getD 1 ⟨0, 0⟩).lo ≤ ONE ∧ ThiM ≤ (P.getD 1 ⟨0, 0⟩).hi) &&
  (match infLo c.B 1 c.sLo c.sHi, supHi c.B 1 c.sLo c.sHi with
   | some lΦ, some hΦ => decide ((P.getD 2 ⟨0, 0⟩).lo ≤ lΦ ∧ hΦ * ThiM ≤ (P.getD 2 ⟨0, 0⟩).hi * ONE)
   | _, _ => false) &&
  decide ((P.getD 3 ⟨0, 0⟩).lo ≤ (FixedInterval.const Da).lo ∧ (FixedInterval.const Db).hi ≤
       (P.getD 3 ⟨0, 0⟩).hi)

/-- An undressed over-tilt chunk: a range `[Da, Db]` of hump lengths, the parameter box `P`, the
launch box `init`, the chain of pieces, the end time `E` of the barrier check and its constant `K`.
-/
structure OTChunk where
  /-- The start of the chunk's range of hump lengths. -/
  Da : ℚ
  /-- The end of the chunk's range of hump lengths. -/
  Db : ℚ
  /-- The parameter box for `ψ₀²`, `tan ψ₀ / ψ₀`, `σ` and the hump length `D`. -/
  P : Array FixedInterval
  /-- The launch box for `C`, `Φ` and `r = V / Θ` at the crossing. -/
  init : Array FixedInterval
  /-- The chain of pieces for the window field `otField3F`. -/
  pcs : List PieceCert
  /-- The end time of the barrier check, in units of `2^-60`. -/
  E : ℤ
  /-- The barrier constant: the lower wall of `r` is at least `-K` on `[0, E]`. -/
  K : ℤ

/-- The start `Da` of the chunk's range, rounded down to the fixed-point scale. -/
@[expose] def OTChunk.wlo (ch : OTChunk) : ℤ := (FixedInterval.const ch.Da).lo
/-- The end `Db` of the chunk's range, rounded up to the fixed-point scale. -/
@[expose] def OTChunk.whi (ch : OTChunk) : ℤ := (FixedInterval.const ch.Db).hi

/-- The checks of a chunk against a pre-crossing certificate: `0 < Da ≤ Db`, the chain from `init`,
the barrier `r ≥ -K` up to `E ≥ Db`, the launch and parameter boxes, and the chain covering both
`[0, Db]` and `[Da, Db]`. -/
@[expose] def OTChunk.ok (tab : List HCell) (c : PreCert) (ch : OTChunk) : Bool :=
  decide (0 < ch.Da ∧ ch.Da ≤ ch.Db) && chainOK (otField3F tab) ch.init ch.pcs &&
    otBarrierOK ch.pcs ch.E ch.K &&
  otLaunchOK c ch.init && otParamsOK ch.P c ch.Da ch.Db && decide (ch.whi ≤ ch.E) &&
  covers ch.pcs ch.wlo ch.whi && covers ch.pcs 0 ch.whi

/-- The lower wall of `r` is positive on `[Da, Db]`, so the landing slope is positive for every hump
length of the chunk. -/
@[expose] def OTChunk.posOK (ch : OTChunk) : Bool :=
  match infLo ch.pcs 2 ch.wlo ch.whi with
  | some v => decide (0 < v)
  | none => false

/-- The upper wall of `r` is negative on `[Da, Db]`, so the landing slope is negative for every hump
length of the chunk. -/
@[expose] def OTChunk.negOK (ch : OTChunk) : Bool :=
  match supHi ch.pcs 2 ch.wlo ch.whi with
  | some v => decide (v < 0)
  | none => false

/-- The landing reading on `[Da, Db]`: `C ∈ [3.94, 4.06]`, `Φ ∈ [2.12, 2.42]`, and `β - 1 ≤ 0.35`
over the whole window. -/
@[expose] def OTChunk.landOK (tab : List HCell) (ch : OTChunk) : Bool :=
  match infLo ch.pcs 0 ch.wlo ch.whi, supHi ch.pcs 0 ch.wlo ch.whi, infLo ch.pcs 1 ch.wlo ch.whi,
    supHi ch.pcs 1 ch.wlo ch.whi,
    slabSupExpr (otField3F tab) ch.P ch.pcs otBm1E 0 ch.whi with
  | some lC, some hC, some lΦ, some hΦ, some bm =>
    decide ((FixedInterval.const 3.94).hi ≤ lC ∧ hC ≤ (FixedInterval.const 4.06).lo ∧
        (FixedInterval.const 2.12).hi ≤ lΦ ∧
        hΦ ≤ (FixedInterval.const 2.42).lo ∧
      bm ≤ (FixedInterval.const 0.35).lo)
  | _, _, _, _, _ => false

/-- A list of chunks with ranges `[Da c, Db c]` covers `[a, b]`: the first starts at or before `a`,
each starts at or before the end of the one before, and the last ends at or after `b`. The chunk
lists of the undressed, dressed and W11 windows are all checked by this walk. -/
@[expose] def coverWalk {α : Type*} (Da Db : α → ℚ) (l : List α) (a b : ℚ) : Bool :=
  match l with
  | [] => false
  | ch :: rest => decide (Da ch ≤ a) && go ch rest
where
  /-- Checks that each chunk starts at or before the previous end and that the last ends at or after
  `b`. -/
  go : α → List α → Bool
  | ch, [] => decide (b ≤ Db ch)
  | ch, ch' :: rest => decide (Da ch' ≤ Db ch) && go ch' rest

/-- Every point between the first chunk's start and `b` lies in some chunk of a list accepted
by `coverWalk.go`. -/
private theorem coverWalk_sound_go_aux {α : Type*} (Da Db : α → ℚ) (b : ℚ) :
    ∀ (rest : List α) (ch : α), coverWalk.go Da Db b ch rest = true →
      ∀ D : ℝ, (Da ch : ℝ) ≤ D → D ≤ (b : ℝ) → ∃ ch' ∈ ch :: rest, D ∈
        Icc (Da ch' : ℝ) (Db ch') := by
  intro rest
  induction rest with
  | nil =>
    intro ch h D h1 h2
    simp only [coverWalk.go, decide_eq_true_eq] at h
    exact ⟨ch, List.mem_cons_self, h1, h2.trans (by exact_mod_cast h)⟩
  | cons ch' rest ih =>
    intro ch h D h1 h2
    simp only [coverWalk.go, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases le_or_gt D (Db ch : ℝ) with hle | hlt
    · exact ⟨ch, List.mem_cons_self, h1, hle⟩
    · have hnext : (Da ch' : ℝ) ≤
          D := (show (Da ch' : ℝ) ≤ Db ch by exact_mod_cast h.1).trans hlt.le
      obtain ⟨c', hc', hDc⟩ := ih ch' h.2 D hnext h2
      exact ⟨c', List.mem_cons_of_mem _ hc', hDc⟩

/-- Soundness of `coverWalk`: every point of `[a, b]` lies in some chunk. -/
theorem coverWalk_sound {α : Type*} (Da Db : α → ℚ) (l : List α) (a b : ℚ)
    (h : coverWalk Da Db l a b = true) (D : ℝ) (hD : D ∈ Icc (a : ℝ) b) :
    ∃ ch ∈ l, D ∈ Icc (Da ch : ℝ) (Db ch) := by
  cases l with
  | nil => simp [coverWalk] at h
  | cons ch rest =>
    simp only [coverWalk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact coverWalk_sound_go_aux Da Db b rest ch h.2 D
      ((show (Da ch : ℝ) ≤ a by exact_mod_cast h.1).trans hD.1) hD.2

/-- A list of over-tilt chunks covers `[a, b]`, by `coverWalk` on their ranges `[Da, Db]`. -/
@[expose]
def chunksCover (l : List OTChunk) (a b : ℚ) : Bool := coverWalk OTChunk.Da OTChunk.Db l a b

/-- Soundness of `chunksCover`: every hump length in `[a, b]` lies in some chunk. -/
theorem chunksCover_sound (l : List OTChunk) (a b : ℚ) (h : chunksCover l a b = true) (D : ℝ)
    (hD : D ∈ Icc (a : ℝ) b) :
    ∃ ch ∈ l, D ∈ Icc (ch.Da : ℝ) ch.Db :=
  coverWalk_sound _ _ l a b h D hD

/-- From the launch checks to the run. For an undressed run from the sub-box of a checked
pre-crossing certificate and a hump length in `[Da, Db]`, the parameters lie in `P` and the crossing
state lies in `init`, with the signs the window needs. -/
theorem ot_launch_mem (tab : List HCell) (hs : TableSound tab) (c : PreCert) (hc : c.Valid tab)
    (init P : Array FixedInterval) (Da Db : ℚ)
    (hL : otLaunchOK c init = true) (hPar : otParamsOK P c Da Db = true)
    {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) (hsb : (c.Clo : ℝ) / 2 ^ 60 ≤ ψ₀ * c₀ ∧
      ψ₀ * c₀ ≤ (c.Chi : ℝ) / 2 ^ 60)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl Dressing.trivial)
    {D : ℝ} (hD : D ∈ Icc (Da : ℝ) Db) :
    (0 < ψ₀ / tan ψ₀ ∧ ψ₀ / tan ψ₀ * (tan ψ₀ / ψ₀) = 1 ∧ 0 ≤ coastSigma ψ₀ (R.x R.sv) ∧
      (R.x R.sv).C = ψ₀ / tan ψ₀ ∧ 0 ≤ (R.x R.sv).Φ ∧ 0 < (R.x R.sv).Θ ∧ 0 < (R.x R.sv).V) ∧
    (FixedInterval.mem (ψ₀ ^ 2) (P.getD 0 ⟨0, 0⟩) ∧
      FixedInterval.mem (tan ψ₀ / ψ₀) (P.getD 1 ⟨0, 0⟩) ∧
      FixedInterval.mem (coastSigma ψ₀ (R.x R.sv)) (P.getD 2 ⟨0, 0⟩) ∧
      FixedInterval.mem D (P.getD 3 ⟨0, 0⟩)) ∧
    (FixedInterval.mem (R.x R.sv).C (init.getD 0 ⟨0, 0⟩) ∧
      FixedInterval.mem (R.x R.sv).Φ (init.getD 1 ⟨0, 0⟩) ∧
      FixedInterval.mem ((R.x R.sv).V / (R.x R.sv).Θ) (init.getD 2 ⟨0, 0⟩)) := by
  obtain ⟨hIB, hΘ₀⟩ := hbox
  have hψ := hIB.ψ₀_pos
  have hψ1 := hIB.ψ₀_le
  have h2pos : (0 : ℝ) < 2 ^ 60 := by positivity
  have hONE : ((ONE : ℤ) : ℝ) = 2 ^ 60 := ONE_eq
  have hlaunch := hL
  have hparams := hPar
  simp only [otLaunchOK, Bool.and_eq_true, decide_eq_true_eq] at hlaunch
  obtain ⟨⟨hi0lo, hi0hi⟩, hmatchL⟩ := hlaunch
  split at hmatchL
  swap
  · exact absurd hmatchL Bool.false_ne_true
  rename_i lΦ hΦ lr hr e1 e2 e3 e4
  simp only [decide_eq_true_eq] at hmatchL
  obtain ⟨hi1lo, hi1hi, hi2lo, hi2hi⟩ := hmatchL
  simp only [otParamsOK, Bool.and_eq_true, decide_eq_true_eq] at hparams
  obtain ⟨⟨⟨⟨hP0lo, hP0hi⟩, hP1lo, hP1hi⟩, hmatchP⟩, hP3lo, hP3hi⟩ := hparams
  split at hmatchP
  swap
  · exact absurd hmatchP Bool.false_ne_true
  rename_i lΦ' hΦ' f1 f2
  simp only [decide_eq_true_eq] at hmatchP
  obtain ⟨hP2lo, hP2hi⟩ := hmatchP
  have elΦ : lΦ' = lΦ := Option.some.inj (f1.symm.trans e1)
  have ehΦ : hΦ' = hΦ := Option.some.inj (f2.symm.trans e2)
  rw [elΦ] at hP2lo
  rw [ehΦ] at hP2hi
  obtain ⟨-, -, -, hCv, hΦlo, hΦhi, hrlo, hrhi, hΘv, hVv⟩ :=
    pre_tight_of_cert₂ tab hs c.A c.B preP _ c.initB
    c.Clo c.Chi c.sLo c.sHi rfl rfl hc.chainA hc.piecesA hc.chainB hc.piecesB hc.initB hc.rows
      ⟨hIB, hΘ₀⟩ hsb R
    lΦ hΦ lr hr e1 e2 e3 e4
  obtain ⟨-, -, -, -, hCle1, hΦ1, -⟩ := preRun_crossing_facts ⟨hIB, hΘ₀⟩ R
  obtain ⟨htan0, hT1, -⟩ := flat_E1g_smallD_tau_aux hψ hψ1
  have hψsq : ψ₀ ^ 2 ≤ 1 / 10000 :=
    calc ψ₀ ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ hψ.le hψ1 2
      _ = 1 / 10000 := by norm_num
  have hcT := pre_rows_of_cert_const_aux (1 + 1 / 30000 + 14 / 10000000000)
  have hqT : ((1 + 1 / 30000 + 14 / 10000000000 : ℚ) : ℝ) =
      (1 + 1 / 30000 + 14 / 10000000000 : ℝ) := by
    norm_num
  rw [hqT] at hcT
  have hTle : tan ψ₀ / ψ₀ * 2 ^ 60 ≤ (ThiM : ℝ) := by
    have ht := (tan_ratio_bounds hψ hψ1).2
    have h4 : ψ₀ ^ 4 ≤ 1 / 100000000 := by
      have := mul_le_mul hψsq hψsq (sq_nonneg ψ₀) (by norm_num)
      rw [show ψ₀ ^ 4 = ψ₀ ^ 2 * ψ₀ ^ 2 by ring]; linarith only [this]
    have h5 : tan ψ₀ / ψ₀ ≤ 1 + 1 / 30000 + 14 / 10000000000 := by linarith only [ht, h4, hψsq]
    unfold ThiM
    exact (mul_le_mul_of_nonneg_right h5 h2pos.le).trans hcT.2
  have hThiMpos : (0 : ℝ) < (ThiM : ℝ) := by
    have := mul_le_mul_of_nonneg_right hT1 h2pos.le
    linarith only [this, hTle]
  have hΦv0 : 0 ≤ (R.x R.sv).Φ := zero_le_one.trans hΦ1
  have hCv0 : 0 < ψ₀ / tan ψ₀ := div_pos hψ htan0
  have hτ : ψ₀ / tan ψ₀ * (tan ψ₀ / ψ₀) = 1 := by
    rw [div_mul_div_comm, mul_comm, div_self (by positivity)]
  have hσeq : coastSigma ψ₀ (R.x R.sv) = (R.x R.sv).Φ * (tan ψ₀ / ψ₀) := by
    unfold coastSigma; ring
  have hσ : 0 ≤ coastSigma ψ₀ (R.x R.sv) := by rw [hσeq]; positivity
  have hcDa := pre_rows_of_cert_const_aux Da
  have hcDb := pre_rows_of_cert_const_aux Db
  have hc4 := pre_rows_of_cert_const_aux (1 / 10000)
  have hq4 : ((1 / 10000 : ℚ) : ℝ) = (1 / 10000 : ℝ) := by norm_num
  rw [hq4] at hc4
  have hP0loR : (((P.getD 0 ⟨0, 0⟩).lo : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hP0lo
  have hP0hiR : (((FixedInterval.const (1 / 10000)).hi : ℤ) : ℝ) ≤
      (((P.getD 0 ⟨0, 0⟩).hi : ℤ) : ℝ) := by
    exact_mod_cast hP0hi
  have hP1loR : (((P.getD 1 ⟨0, 0⟩).lo : ℤ) : ℝ) ≤ 2 ^ 60 := by rw [← hONE]; exact_mod_cast hP1lo
  have hP1hiR : ((ThiM : ℤ) : ℝ) ≤ (((P.getD 1 ⟨0, 0⟩).hi : ℤ) : ℝ) := by exact_mod_cast hP1hi
  have hP2loR : (((P.getD 2 ⟨0, 0⟩).lo : ℤ) : ℝ) ≤ (lΦ : ℝ) := by exact_mod_cast hP2lo
  have hP2hiR : (hΦ : ℝ) * (ThiM : ℝ) ≤ (((P.getD 2 ⟨0, 0⟩).hi : ℤ) : ℝ) * 2 ^ 60 := by
    have h := (Int.cast_le (R := ℝ)).2 hP2hi
    push_cast at h; rw [hONE] at h; exact h
  have hP3loR : (((P.getD 3 ⟨0, 0⟩).lo : ℤ) : ℝ) ≤ (((FixedInterval.const Da).lo : ℤ) : ℝ) := by
    exact_mod_cast hP3lo
  have hP3hiR : (((FixedInterval.const Db).hi : ℤ) : ℝ) ≤ (((P.getD 3 ⟨0, 0⟩).hi : ℤ) : ℝ) := by
    exact_mod_cast hP3hi
  have hi0loR : (((init.getD 0 ⟨0, 0⟩).lo : ℤ) : ℝ) * (ThiM : ℝ) ≤ 2 ^ 60 * 2 ^ 60 := by
    have h := (Int.cast_le (R := ℝ)).2 hi0lo
    push_cast at h; rw [hONE] at h; exact h
  have hi0hiR : (2 : ℝ) ^ 60 ≤ (((init.getD 0 ⟨0, 0⟩).hi : ℤ) : ℝ) := by
    rw [← hONE]; exact_mod_cast hi0hi
  have hi1loR : (((init.getD 1 ⟨0, 0⟩).lo : ℤ) : ℝ) ≤ (lΦ : ℝ) := by exact_mod_cast hi1lo
  have hi1hiR : (hΦ : ℝ) ≤ (((init.getD 1 ⟨0, 0⟩).hi : ℤ) : ℝ) := by exact_mod_cast hi1hi
  have hi2loR : (((init.getD 2 ⟨0, 0⟩).lo : ℤ) : ℝ) ≤ (lr : ℝ) := by exact_mod_cast hi2lo
  have hi2hiR : (hr : ℝ) ≤ (((init.getD 2 ⟨0, 0⟩).hi : ℤ) : ℝ) := by exact_mod_cast hi2hi
  have hΦloR := (div_le_iff₀ h2pos).1 hΦlo
  have hΦhiR := (le_div_iff₀ h2pos).1 hΦhi
  have hrloR := (div_le_iff₀ h2pos).1 hrlo
  have hrhiR := (le_div_iff₀ h2pos).1 hrhi
  have mP0 : FixedInterval.mem (ψ₀ ^ 2) (P.getD 0 ⟨0, 0⟩) := by
    refine ⟨hP0loR.trans (by positivity), ?_⟩
    exact ((mul_le_mul_of_nonneg_right hψsq h2pos.le).trans hc4.2).trans hP0hiR
  have mP1 : FixedInterval.mem (tan ψ₀ / ψ₀) (P.getD 1 ⟨0, 0⟩) := by
    refine ⟨hP1loR.trans ?_, hTle.trans hP1hiR⟩
    have := mul_le_mul_of_nonneg_right hT1 h2pos.le
    linarith only [this]
  have mP2 : FixedInterval.mem (coastSigma ψ₀ (R.x R.sv)) (P.getD 2 ⟨0, 0⟩) := by
    rw [hσeq]
    constructor
    · have h1 : (R.x R.sv).Φ * 2 ^ 60 ≤ (R.x R.sv).Φ * (tan ψ₀ / ψ₀) * 2 ^ 60 := by
        have := mul_le_mul_of_nonneg_left hT1 hΦv0
        nlinarith only [this, h2pos]
      exact (hP2loR.trans hΦloR).trans h1
    · have hhΦ0 : (0 : ℝ) ≤ (hΦ : ℝ) := (mul_nonneg hΦv0 h2pos.le).trans hΦhiR
      have h1 : (R.x R.sv).Φ * (tan ψ₀ / ψ₀) * 2 ^ 60 ≤ (hΦ : ℝ) * (ThiM : ℝ) / 2 ^ 60 := by
        rw [le_div_iff₀ h2pos]
        have := mul_le_mul hΦhiR hTle (by positivity) hhΦ0
        nlinarith only [this]
      have h2 : (hΦ : ℝ) * (ThiM : ℝ) / 2 ^ 60 ≤ (((P.getD 2 ⟨0, 0⟩).hi : ℤ) : ℝ) := by
        rw [div_le_iff₀ h2pos]; exact hP2hiR
      exact h1.trans h2
  have mP3 : FixedInterval.mem D (P.getD 3 ⟨0, 0⟩) := by
    refine ⟨(hP3loR.trans hcDa.1).trans (mul_le_mul_of_nonneg_right hD.1 h2pos.le),
      ((mul_le_mul_of_nonneg_right hD.2 h2pos.le).trans hcDb.2).trans hP3hiR⟩
  rw [hCv] at hCle1
  have mI0 : FixedInterval.mem (R.x R.sv).C (init.getD 0 ⟨0, 0⟩) := by
    rw [hCv]
    constructor
    · have h1 : (2 : ℝ) ^ 60 * 2 ^ 60 ≤ ψ₀ / tan ψ₀ * 2 ^ 60 * (ThiM : ℝ) := by
        have := mul_le_mul_of_nonneg_left hTle (mul_nonneg hCv0.le h2pos.le)
        calc (2 : ℝ) ^ 60 * 2 ^ 60 = ψ₀ / tan ψ₀ * (tan ψ₀ / ψ₀) * 2 ^ 60 * 2 ^
              60 := by rw [hτ, one_mul]
          _ = ψ₀ / tan ψ₀ * 2 ^ 60 * (tan ψ₀ / ψ₀ * 2 ^ 60) := by ring
          _ ≤ ψ₀ / tan ψ₀ * 2 ^ 60 * (ThiM : ℝ) := this
      exact le_of_mul_le_mul_right (hi0loR.trans h1) hThiMpos
    · exact ((mul_le_mul_of_nonneg_right hCle1 h2pos.le).trans (by rw [one_mul])).trans hi0hiR
  have mI1 : FixedInterval.mem (R.x R.sv).Φ (init.getD 1 ⟨0, 0⟩) :=
    ⟨hi1loR.trans hΦloR, hΦhiR.trans hi1hiR⟩
  have mI2 : FixedInterval.mem ((R.x R.sv).V / (R.x R.sv).Θ) (init.getD 2 ⟨0, 0⟩) :=
    ⟨hi2loR.trans hrloR, hrhiR.trans hi2hiR⟩
  exact ⟨⟨hCv0, hτ, hσ, hCv, hΦv0, hΘv, hVv⟩, ⟨mP0, mP1, mP2, mP3⟩, ⟨mI0, mI1, mI2⟩⟩

/-- `ot_launch_mem` for a checked chunk, together with the parameter condition of `otSem3F` and
`D ≤ E`. -/
theorem ot_chunk_launch (tab : List HCell) (hs : TableSound tab) (c : PreCert)
    (hc : c.Valid tab) (ch : OTChunk)
    (hch : ch.ok tab c = true)
    {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) (hsb : (c.Clo : ℝ) / 2 ^ 60 ≤ ψ₀ * c₀ ∧
      ψ₀ * c₀ ≤ (c.Chi : ℝ) / 2 ^ 60)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl Dressing.trivial)
    {D : ℝ} (hD : D ∈ Icc (ch.Da : ℝ) ch.Db) :
    (0 < ψ₀ / tan ψ₀ ∧ ψ₀ / tan ψ₀ * (tan ψ₀ / ψ₀) = 1 ∧ 0 ≤ coastSigma ψ₀ (R.x R.sv) ∧ 0 < D ∧
      (R.x R.sv).C = ψ₀ / tan ψ₀ ∧ 0 ≤ (R.x R.sv).Φ ∧ 0 < (R.x R.sv).Θ) ∧
    (otSem3F tab hs).pOK (otParams ψ₀ (coastSigma ψ₀ (R.x R.sv)) D) ∧
    (FixedInterval.mem (ψ₀ ^ 2) (ch.P.getD 0 ⟨0, 0⟩) ∧
      FixedInterval.mem (tan ψ₀ / ψ₀) (ch.P.getD 1 ⟨0, 0⟩) ∧
      FixedInterval.mem (coastSigma ψ₀ (R.x R.sv)) (ch.P.getD 2 ⟨0, 0⟩) ∧
      FixedInterval.mem D (ch.P.getD 3 ⟨0, 0⟩)) ∧
    (FixedInterval.mem (R.x R.sv).C (ch.init.getD 0 ⟨0, 0⟩) ∧
      FixedInterval.mem (R.x R.sv).Φ (ch.init.getD 1 ⟨0, 0⟩) ∧
      FixedInterval.mem ((R.x R.sv).V / (R.x R.sv).Θ) (ch.init.getD 2 ⟨0, 0⟩)) ∧
    D * 2 ^ 60 ≤ (ch.E : ℝ) := by
  obtain ⟨hIB, hΘ₀⟩ := hbox
  have h2pos : (0 : ℝ) < 2 ^ 60 := by positivity
  have hok := hch
  simp only [OTChunk.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hDa0, -⟩, -⟩, -⟩, hlaunch⟩, hparams⟩, hwhiE⟩, -⟩, -⟩ := hok
  obtain ⟨⟨hCv0, hτ, hσ, hCv, hΦv0, hΘv, -⟩, hPm, hIm⟩ :=
    ot_launch_mem tab hs c hc ch.init ch.P ch.Da ch.Db hlaunch hparams ⟨hIB, hΘ₀⟩ hsb R hD
  have hDa0R : (0 : ℝ) < (ch.Da : ℝ) := by exact_mod_cast hDa0
  have hD0 : 0 < D := hDa0R.trans_le hD.1
  have hψsq : ψ₀ ^ 2 ≤ 1 / 10000 :=
    calc ψ₀ ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ hIB.ψ₀_pos.le hIB.ψ₀_le 2
      _ = 1 / 10000 := by norm_num
  have hpOK : (otSem3F tab hs).pOK (otParams ψ₀ (coastSigma ψ₀ (R.x R.sv)) D) := by
    change 0 < ψ₀ ^ 2 ∧ ψ₀ ^ 2 ≤ 1 / 10000 ∧ 0 < D
    exact ⟨by have := hIB.ψ₀_pos; positivity, hψsq, hD0⟩
  have hwhiER : (((FixedInterval.const ch.Db).hi : ℤ) : ℝ) ≤ (ch.E : ℝ) := by exact_mod_cast hwhiE
  have hDE : D * 2 ^ 60 ≤ (ch.E : ℝ) :=
    ((mul_le_mul_of_nonneg_right hD.2 h2pos.le).trans
      (FixedInterval.mem_const ch.Db).2).trans hwhiER
  exact ⟨⟨hCv0, hτ, hσ, hD0, hCv, hΦv0, hΘv⟩, hpOK, hPm, hIm, hDE⟩

/-- For a checked chunk, every undressed over-tilt trajectory from the crossing of a run in the
sub-box, with hump length in the chunk, keeps `Θ > 0` and stays in the chunk's tube. -/
theorem ot_chunk_tube (tab : List HCell) (hs : TableSound tab) (c : PreCert)
    (hc : c.Valid tab) (ch : OTChunk)
    (hch : ch.ok tab c = true) (hpcs : ∀ pc ∈ ch.pcs, checkPiece (otField3F tab) ch.P pc = true)
    {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) (hsb : (c.Clo : ℝ) / 2 ^ 60 ≤ ψ₀ * c₀ ∧
      ψ₀ * c₀ ≤ (c.Chi : ℝ) / 2 ^ 60)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl Dressing.trivial)
    {D : ℝ} (hD : D ∈ Icc (ch.Da : ℝ) ch.Db) {y : ℝ → St}
    (hy : IsFlatOverTiltTrajectory ψ₀ (coastSigma ψ₀ (R.x R.sv)) D R.sv
      Dressing.trivial (R.x R.sv) y) :
    (∀ s ∈ Icc R.sv (R.sv + D), 0 < (y s).Θ) ∧ (∀ u ∈ Icc 0 D, InTube 3 ch.pcs (yB y R.sv) u) := by
  obtain ⟨hIB, hΘ₀⟩ := hbox
  obtain ⟨⟨hCv0, hτ, hσ, hD0, hxC, hxΦ, hxΘ⟩, -, hP, hinit, hDE⟩ :=
    ot_chunk_launch tab hs c hc ch hch ⟨hIB, hΘ₀⟩ hsb R hD
  have hok := hch
  simp only [OTChunk.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨-, hchain⟩, hbar⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hok
  exact ot_tube_of_cert tab hs ch.pcs ch.P ch.init ch.E ch.K hchain hpcs hbar hIB.ψ₀_pos hIB.ψ₀_le
      hCv0 hτ hσ hD0 hxC
    hxΦ hxΘ hy hP hinit hDE

/-- For a checked chunk with `posOK`, the landing slope is positive at every hump length of the
chunk. -/
theorem slope_pos_chunk (tab : List HCell) (hs : TableSound tab) (c : PreCert)
    (hc : c.Valid tab) (ch : OTChunk)
    (hch : ch.ok tab c = true) (hpcs : ∀ pc ∈ ch.pcs, checkPiece (otField3F tab) ch.P pc = true)
    (hpos : ch.posOK = true)
    {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) (hsb : (c.Clo : ℝ) / 2 ^ 60 ≤ ψ₀ * c₀ ∧
      ψ₀ * c₀ ≤ (c.Chi : ℝ) / 2 ^ 60)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl Dressing.trivial)
    {D : ℝ} (hD : D ∈ Icc (ch.Da : ℝ) ch.Db) {r : ℝ}
    (hr : FlatLandingSlope ψ₀ (coastSigma ψ₀ (R.x R.sv)) R.sv Dressing.trivial (R.x R.sv) D r) :
      0 < r := by
  obtain ⟨y, hy, hr⟩ := hr
  have h2pos : (0 : ℝ) < 2 ^ 60 := by positivity
  have hok := hch
  simp only [OTChunk.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hDa0, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hcovW⟩, -⟩ := hok
  have hD0 : (0 : ℝ) ≤ D := (show (0 : ℝ) ≤ ch.Da by exact_mod_cast hDa0.le).trans hD.1
  obtain ⟨-, hIn⟩ := ot_chunk_tube tab hs c hc ch hch hpcs hbox hsb R hD hy
  have hmem : FixedInterval.mem D ⟨ch.wlo, ch.whi⟩ := by
    change ((ch.wlo : ℤ) : ℝ) ≤ D * 2 ^ 60 ∧ D * 2 ^ 60 ≤ ((ch.whi : ℤ) : ℝ)
    exact ⟨(FixedInterval.mem_const ch.Da).1.trans (mul_le_mul_of_nonneg_right hD.1 h2pos.le),
      (mul_le_mul_of_nonneg_right hD.2 h2pos.le).trans (FixedInterval.mem_const ch.Db).2⟩
  obtain ⟨hsome, -, hinf⟩ := supHi_infLo_sound ch.pcs 2 ch.wlo ch.whi hcovW D hmem
  have hb : tubeLo ch.pcs 2 D ≤ (y (R.sv + D)).V / (y (R.sv + D)).Θ ∧
      (y (R.sv + D)).V / (y (R.sv + D)).Θ ≤ tubeHi ch.pcs 2 D :=
    tube_bounds_of_InTube ch.pcs (yB y R.sv) D (hIn D ⟨hD0, le_rfl⟩) hsome 2
  simp only [OTChunk.posOK] at hpos
  split at hpos
  · rename_i v hv
    simp only [decide_eq_true_eq] at hpos
    rw [hr]
    exact (div_pos (by exact_mod_cast hpos) h2pos).trans_le ((hinf v hv).trans hb.1)
  · exact absurd hpos Bool.false_ne_true

/-- For a checked chunk with `negOK`, the landing slope is negative at every hump length of the
chunk. -/
theorem slope_neg_chunk (tab : List HCell) (hs : TableSound tab) (c : PreCert)
    (hc : c.Valid tab) (ch : OTChunk)
    (hch : ch.ok tab c = true) (hpcs : ∀ pc ∈ ch.pcs, checkPiece (otField3F tab) ch.P pc = true)
    (hneg : ch.negOK = true)
    {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) (hsb : (c.Clo : ℝ) / 2 ^ 60 ≤ ψ₀ * c₀ ∧
      ψ₀ * c₀ ≤ (c.Chi : ℝ) / 2 ^ 60)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl Dressing.trivial)
    {D : ℝ} (hD : D ∈ Icc (ch.Da : ℝ) ch.Db) {r : ℝ}
    (hr : FlatLandingSlope ψ₀ (coastSigma ψ₀ (R.x R.sv)) R.sv Dressing.trivial (R.x R.sv) D r) :
      r < 0 := by
  obtain ⟨y, hy, hr⟩ := hr
  have h2pos : (0 : ℝ) < 2 ^ 60 := by positivity
  have hok := hch
  simp only [OTChunk.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hDa0, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hcovW⟩, -⟩ := hok
  have hD0 : (0 : ℝ) ≤ D := (show (0 : ℝ) ≤ ch.Da by exact_mod_cast hDa0.le).trans hD.1
  obtain ⟨-, hIn⟩ := ot_chunk_tube tab hs c hc ch hch hpcs hbox hsb R hD hy
  have hmem : FixedInterval.mem D ⟨ch.wlo, ch.whi⟩ := by
    change ((ch.wlo : ℤ) : ℝ) ≤ D * 2 ^ 60 ∧ D * 2 ^ 60 ≤ ((ch.whi : ℤ) : ℝ)
    exact ⟨(FixedInterval.mem_const ch.Da).1.trans (mul_le_mul_of_nonneg_right hD.1 h2pos.le),
      (mul_le_mul_of_nonneg_right hD.2 h2pos.le).trans (FixedInterval.mem_const ch.Db).2⟩
  obtain ⟨hsome, hsup, -⟩ := supHi_infLo_sound ch.pcs 2 ch.wlo ch.whi hcovW D hmem
  have hb : tubeLo ch.pcs 2 D ≤ (y (R.sv + D)).V / (y (R.sv + D)).Θ ∧
      (y (R.sv + D)).V / (y (R.sv + D)).Θ ≤ tubeHi ch.pcs 2 D :=
    tube_bounds_of_InTube ch.pcs (yB y R.sv) D (hIn D ⟨hD0, le_rfl⟩) hsome 2
  simp only [OTChunk.negOK] at hneg
  split at hneg
  · rename_i v hv
    simp only [decide_eq_true_eq] at hneg
    rw [hr]
    exact (hb.2.trans (hsup v hv)).trans_lt (div_neg_of_neg_of_pos (by exact_mod_cast hneg) h2pos)
  · exact absurd hneg Bool.false_ne_true

/-- For a checked chunk, the landing values `C(s_v + D)` and `Φ(s_v + D)` lie between the walls read
off the chunk, and `β - 1` is at most the slab reading over the window. -/
theorem landing_chunk (tab : List HCell) (hs : TableSound tab) (c : PreCert)
    (hc : c.Valid tab) (ch : OTChunk)
    (hch : ch.ok tab c = true) (hpcs : ∀ pc ∈ ch.pcs, checkPiece (otField3F tab) ch.P pc = true)
    (lC hC lΦ hΦ bm : ℤ) (hlC : infLo ch.pcs 0 ch.wlo ch.whi = some lC)
    (hhC : supHi ch.pcs 0 ch.wlo ch.whi = some hC)
    (hlΦ : infLo ch.pcs 1 ch.wlo ch.whi = some lΦ) (hhΦ : supHi ch.pcs 1 ch.wlo ch.whi = some hΦ)
    (hbm : slabSupExpr (otField3F tab) ch.P ch.pcs otBm1E 0 ch.whi = some bm)
    {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) (hsb : (c.Clo : ℝ) / 2 ^ 60 ≤ ψ₀ * c₀ ∧
      ψ₀ * c₀ ≤ (c.Chi : ℝ) / 2 ^ 60)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl Dressing.trivial)
    {D : ℝ} (hD : D ∈ Icc (ch.Da : ℝ) ch.Db) {y : ℝ → St}
    (hy : IsFlatOverTiltTrajectory ψ₀ (coastSigma ψ₀ (R.x R.sv)) D R.sv
      Dressing.trivial (R.x R.sv) y) :
    ((lC : ℝ) / 2 ^ 60 ≤ (y (R.sv + D)).C ∧ (y (R.sv + D)).C ≤ (hC : ℝ) / 2 ^ 60) ∧
    ((lΦ : ℝ) / 2 ^ 60 ≤ (y (R.sv + D)).Φ ∧ (y (R.sv + D)).Φ ≤ (hΦ : ℝ) / 2 ^ 60) ∧
    (∀ s ∈ Icc R.sv (R.sv + D), flatBeta ψ₀ (coastSigma ψ₀ (R.x R.sv)) D (s - R.sv) (y s).C -
      1 ≤ (bm : ℝ) / 2 ^ 60) := by
  have h2pos : (0 : ℝ) < 2 ^ 60 := by positivity
  have hok := hch
  simp only [OTChunk.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hDa0, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hcovW⟩, hcov0⟩ := hok
  have hD0 : (0 : ℝ) ≤ D := (show (0 : ℝ) ≤ ch.Da by exact_mod_cast hDa0.le).trans hD.1
  obtain ⟨-, hpOK, ⟨m0, m1, m2, m3⟩, -, -⟩ := ot_chunk_launch tab hs c hc ch hch hbox hsb R hD
  obtain ⟨-, hIn⟩ := ot_chunk_tube tab hs c hc ch hch hpcs hbox hsb R hD hy
  have hmemD : FixedInterval.mem D ⟨ch.wlo, ch.whi⟩ := by
    change ((ch.wlo : ℤ) : ℝ) ≤ D * 2 ^ 60 ∧ D * 2 ^ 60 ≤ ((ch.whi : ℤ) : ℝ)
    exact ⟨(FixedInterval.mem_const ch.Da).1.trans (mul_le_mul_of_nonneg_right hD.1 h2pos.le),
      (mul_le_mul_of_nonneg_right hD.2 h2pos.le).trans (FixedInterval.mem_const ch.Db).2⟩
  obtain ⟨hsomeD, hsup0, hinf0⟩ := supHi_infLo_sound ch.pcs 0 ch.wlo ch.whi hcovW D hmemD
  obtain ⟨-, hsup1, hinf1⟩ := supHi_infLo_sound ch.pcs 1 ch.wlo ch.whi hcovW D hmemD
  have hInD := hIn D ⟨hD0, le_rfl⟩
  have hbC : tubeLo ch.pcs 0 D ≤ (y (R.sv + D)).C ∧ (y (R.sv + D)).C ≤ tubeHi ch.pcs 0 D :=
    tube_bounds_of_InTube ch.pcs (yB y R.sv) D hInD hsomeD 0
  have hbΦ : tubeLo ch.pcs 1 D ≤ (y (R.sv + D)).Φ ∧ (y (R.sv + D)).Φ ≤ tubeHi ch.pcs 1 D :=
    tube_bounds_of_InTube ch.pcs (yB y R.sv) D hInD hsomeD 1
  refine ⟨⟨(hinf0 lC hlC).trans hbC.1, hbC.2.trans (hsup0 hC hhC)⟩,
    ⟨(hinf1 lΦ hlΦ).trans hbΦ.1, hbΦ.2.trans (hsup1 hΦ hhΦ)⟩, ?_⟩
  intro s hsI
  have hu : s - R.sv ∈ Icc 0 D := ⟨by linarith only [hsI.1], by linarith only [hsI.2]⟩
  have hInu := hIn (s - R.sv) hu
  have hmemu : FixedInterval.mem (s - R.sv) ⟨0, ch.whi⟩ := by
    change (((0 : ℤ) : ℤ) : ℝ) ≤ (s - R.sv) * 2 ^ 60 ∧ (s - R.sv) * 2 ^ 60 ≤ ((ch.whi : ℤ) : ℝ)
    push_cast
    exact ⟨mul_nonneg hu.1 h2pos.le,
      (mul_le_mul_of_nonneg_right (hu.2.trans hD.2) h2pos.le).trans
        (FixedInterval.mem_const ch.Db).2⟩
  obtain ⟨hsomeu, -, -⟩ := supHi_infLo_sound ch.pcs 0 0 ch.whi hcov0 (s - R.sv) hmemu
  have hx : ∀ k : Fin 3, tubeLo ch.pcs k (s - R.sv) ≤ (fun k ↦ yB y R.sv k (s - R.sv)) k ∧
      (fun k ↦ yB y R.sv k (s - R.sv)) k ≤ tubeHi ch.pcs k (s - R.sv) :=
    fun k ↦ tube_bounds_of_InTube ch.pcs (yB y R.sv) (s - R.sv) hInu hsomeu k
  have hP' : ∀ k : Fin 4, FixedInterval.mem (otParams ψ₀ (coastSigma ψ₀ (R.x R.sv)) D k)
      (ch.P.getD k ⟨0, 0⟩) := by
    intro k
    fin_cases k
    exacts [m0, m1, m2, m3]
  have hread :=
    (slabSupInfExpr_sound (otField3F tab) (otSem3F tab hs) ch.P ch.pcs otBm1E 0 ch.whi hcov0
    (otParams ψ₀ (coastSigma ψ₀ (R.x R.sv)) D) hpOK hP' (s - R.sv) hmemu (fun k ↦
      yB y R.sv k (s - R.sv)) hx).1 bm hbm
  rw [otBm1E_eval] at hread
  have e0 : yB y R.sv 0 (s - R.sv) = (y s).C := by simp [yB]
  rw [e0] at hread
  rw [flatBeta_eq_otBeta]
  exact hread

/-- The landing root of every undressed manoeuvre from the sub-box lies in `(1.51, 1.55)`, from the
θ cover on `[0.0005, 1.55]`, the positive cover on `[0.0005, 1.51]` and a negative chunk at `1.55`.
-/
theorem landing_D_window_of_cert (tab : List HCell) (hs : TableSound tab) (c : PreCert)
    (hc : c.Valid tab)
    (thetaChunks posChunks : List OTChunk) (negChunk : OTChunk)
    (hθcov : chunksCover thetaChunks 0.0005 1.55 = true)
    (hpcov : chunksCover posChunks 0.0005 1.51 = true)
    (hn155 : negChunk.Da ≤ 1.55 ∧ 1.55 ≤ negChunk.Db)
    (hok : ∀ ch ∈ thetaChunks ++ posChunks ++ [negChunk],
      ch.ok tab c = true ∧ ∀ pc ∈ ch.pcs, checkPiece (otField3F tab) ch.P pc = true)
    (hpos : ∀ ch ∈ posChunks, ch.posOK = true) (hneg : negChunk.negOK = true)
    {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) (hsb : (c.Clo : ℝ) / 2 ^ 60 ≤ ψ₀ * c₀ ∧
      ψ₀ * c₀ ≤ (c.Chi : ℝ) / 2 ^ 60)
    (M : FlatManoeuvre ψ₀ c₀ Θ₀ w Dressing.trivial) (hM : M.IsLanding) :
    M.D ∈ Ioo (1.51 : ℝ) 1.55 := by
  obtain ⟨hIB, hΘ₀⟩ := hbox
  have hψ := hIB.ψ₀_pos
  have hψ1 := hIB.ψ₀_le
  obtain ⟨-, hCeq, -, -, -, hΘv, hVv, hσeq, -, -, -⟩ := manoeuvre_crossing_state ⟨hIB, hΘ₀⟩ M
  obtain ⟨-, -, -, -, -, hΦ1, -, -⟩ := preRun_crossing_facts ⟨hIB, hΘ₀⟩ M.R
  obtain ⟨⟨-, hσwin, hrwin⟩, -⟩ :=
    pre_rows_of_cert₂ tab hs c.A c.B preP _ c.initB c.Clo c.Chi c.sLo c.sHi rfl rfl
    hc.chainA hc.piecesA hc.chainB hc.piecesB hc.initB hc.rows ⟨hIB, hΘ₀⟩ hsb M.R
  obtain ⟨-, hT1, -⟩ := flat_E1g_smallD_tau_aux hψ hψ1
  have q1 : ((0.0005 : ℚ) : ℝ) = (0.0005 : ℝ) := by norm_num
  have q3 : ((1.51 : ℚ) : ℝ) = (1.51 : ℝ) := by norm_num
  have q4 : ((1.55 : ℚ) : ℝ) = (1.55 : ℝ) := by norm_num
  have hΦle : (M.R.x M.R.sv).Φ ≤ 3 / 2 := by
    have h1 : (M.R.x M.R.sv).Φ ≤ coastSigma ψ₀ (M.R.x M.R.sv) := by
      unfold coastSigma
      rw [mul_div_assoc]
      have := mul_le_mul_of_nonneg_left hT1 (zero_le_one.trans hΦ1)
      linarith only [this]
    linarith only [h1, hσwin.2]
  have hrv : (0.2924 : ℝ) ≤ (M.R.x M.R.sv).V / (M.R.x M.R.sv).Θ := by linarith only [hrwin.1]
  have hrv' : (M.R.x M.R.sv).V / (M.R.x M.R.sv).Θ ≤ 0.32 := by linarith only [hrwin.2]
  have hΘsmall : ∀ D ∈ Ioc (0 : ℝ) 0.0005, ∀ y : ℝ → St,
      IsFlatOverTiltTrajectory ψ₀ M.σv D M.R.sv Dressing.trivial (M.R.x M.R.sv) y →
        ∀ s ∈ Icc M.R.sv (M.R.sv + D), 0 < (y s).Θ :=
    fun D hD ↦ theta_pos_smallD hψ hψ1 hCeq (zero_le_one.trans hΦ1) hΦle hΘv hVv hσeq hrv hrv' hD
  have hΘ : ∀ D ∈ Ioc (0 : ℝ) 1.55, ∀ y : ℝ → St,
      IsFlatOverTiltTrajectory ψ₀ M.σv D M.R.sv Dressing.trivial (M.R.x M.R.sv) y →
        ∀ s ∈ Icc M.R.sv (M.R.sv + D), 0 < (y s).Θ := by
    intro D hD y hy
    by_cases hsm : D ≤ 0.0005
    · exact hΘsmall D ⟨hD.1, hsm⟩ y hy
    · push Not at hsm
      obtain ⟨ch, hch, hDch⟩ := chunksCover_sound thetaChunks 0.0005 1.55 hθcov D
        ⟨by rw [q1]; exact hsm.le, by rw [q4]; exact hD.2⟩
      obtain ⟨hok1, hpcs1⟩ := hok ch (by simp [hch])
      rw [hσeq] at hy
      exact (ot_chunk_tube tab hs c hc ch hok1 hpcs1 ⟨hIB, hΘ₀⟩ hsb M.R hDch hy).1
  have hpos' : ∀ D ∈ Ioc (0 : ℝ) 1.51, ∀ r,
      FlatLandingSlope ψ₀ M.σv M.R.sv Dressing.trivial (M.R.x M.R.sv) D r → 0 < r := by
    intro D hD r hr
    by_cases hsm : D ≤ 0.0005
    · exact slope_pos_smallD hψ hψ1 hCeq (zero_le_one.trans hΦ1) hΦle hΘv hVv hσeq hrv
          hrv' ⟨hD.1, hsm⟩
        (fun y hy ↦ hΘ D ⟨hD.1, hD.2.trans (by norm_num)⟩ y hy) hr
    · push Not at hsm
      obtain ⟨ch, hch, hDch⟩ := chunksCover_sound posChunks 0.0005 1.51 hpcov D
        ⟨by rw [q1]; exact hsm.le, by rw [q3]; exact hD.2⟩
      obtain ⟨hok1, hpcs1⟩ := hok ch (by simp [hch])
      rw [hσeq] at hr
      exact slope_pos_chunk tab hs c hc ch hok1 hpcs1 (hpos ch hch) ⟨hIB, hΘ₀⟩ hsb M.R hDch hr
  have hneg' : ∀ r, FlatLandingSlope ψ₀ M.σv M.R.sv Dressing.trivial (M.R.x M.R.sv) 1.55 r →
      r < 0 := by
    intro r hr
    obtain ⟨hok1, hpcs1⟩ := hok negChunk (by simp)
    rw [hσeq] at hr
    have hDch : (1.55 : ℝ) ∈ Icc (negChunk.Da : ℝ) negChunk.Db :=
      ⟨by rw [← q4]; exact_mod_cast hn155.1, by rw [← q4]; exact_mod_cast hn155.2⟩
    exact slope_neg_chunk tab hs c hc negChunk hok1 hpcs1 hneg ⟨hIB, hΘ₀⟩ hsb M.R hDch hr
  exact landing_D_mem ⟨hIB, hΘ₀⟩ M hM (by norm_num) (by norm_num) (by norm_num) hΘ hpos' hneg'

/-- The undressed landing windows from the over-tilt chunks: for every landing manoeuvre from the
sub-box, `D ∈ [1.47, 1.60]` (W7), `s_v + D ≤ 3.8` (W4), `Φ ∈ [2.12, 2.42]` (W1),
`C ∈ [3.94, 4.06] ⊆ [3.2, 5.7]` (W3), the hold control in `[0.175, 0.311]` (W2) and `β - 1 ≤ 0.35`
(W9). -/
theorem ot_rows_of_cert (tab : List HCell) (hs : TableSound tab) (c : PreCert) (hc : c.Valid tab)
    (thetaChunks posChunks landChunks : List OTChunk) (negChunk : OTChunk)
    (hθcov : chunksCover thetaChunks 0.0005 1.55 = true)
    (hpcov : chunksCover posChunks 0.0005 1.51 = true)
    (hlcov : chunksCover landChunks 1.51 1.55 = true)
    (hn155 : negChunk.Da ≤ 1.55 ∧ 1.55 ≤ negChunk.Db)
    (hok : ∀ ch ∈ thetaChunks ++ posChunks ++ landChunks ++ [negChunk],
      ch.ok tab c = true ∧ ∀ pc ∈ ch.pcs, checkPiece (otField3F tab) ch.P pc = true)
    (hpos : ∀ ch ∈ posChunks, ch.posOK = true) (hneg : negChunk.negOK = true)
    (hland : ∀ ch ∈ landChunks, ch.landOK tab = true)
    {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) (hsb : (c.Clo : ℝ) / 2 ^ 60 ≤ ψ₀ * c₀ ∧
      ψ₀ * c₀ ≤ (c.Chi : ℝ) / 2 ^ 60)
    (M : FlatManoeuvre ψ₀ c₀ Θ₀ w Dressing.trivial) (hM : M.IsLanding) :
    M.D ∈ Icc (1.47 : ℝ) 1.60 ∧
    M.R.sv + M.D ≤ 3.8 ∧
    (M.y (M.R.sv + M.D)).Φ ∈ Icc (2.12 : ℝ) 2.42 ∧
    (M.y (M.R.sv + M.D)).C ∈ Icc (3.2 : ℝ) 5.7 ∧
    (M.y (M.R.sv + M.D)).C ∈ Icc (3.94 : ℝ) 4.06 ∧
    arctan (ψ₀ / (M.y (M.R.sv + M.D)).C) / ψ₀ ∈ Icc (0.175 : ℝ) 0.311 ∧
    (∀ s ∈ Icc M.R.sv (M.R.sv + M.D), flatBeta ψ₀ M.σv M.D (s - M.R.sv) (M.y s).C - 1 ≤ 0.35) := by
  obtain ⟨hIB, hΘ₀⟩ := hbox
  have hψ := hIB.ψ₀_pos
  have hψ1 := hIB.ψ₀_le
  have h2pos : (0 : ℝ) < 2 ^ 60 := by positivity
  have hok' : ∀ ch ∈ thetaChunks ++ posChunks ++ [negChunk],
      ch.ok tab c = true ∧ ∀ pc ∈ ch.pcs, checkPiece (otField3F tab) ch.P pc = true := by
    intro ch hch
    apply hok ch
    simp only [List.mem_append, List.mem_singleton] at hch ⊢
    tauto
  have hDwin := landing_D_window_of_cert tab hs c hc thetaChunks posChunks negChunk hθcov hpcov
      hn155 hok' hpos hneg
    ⟨hIB, hΘ₀⟩ hsb M hM
  obtain ⟨-, _, _, -, -, _, _, hσeq, -, -, -⟩ := manoeuvre_crossing_state ⟨hIB, hΘ₀⟩ M
  obtain ⟨⟨hsvwin, -, -⟩, -⟩ :=
    pre_rows_of_cert₂ tab hs c.A c.B preP _ c.initB c.Clo c.Chi c.sLo c.sHi rfl rfl
    hc.chainA hc.piecesA hc.chainB hc.piecesB hc.initB hc.rows ⟨hIB, hΘ₀⟩ hsb M.R
  have q3 : ((1.51 : ℚ) : ℝ) = (1.51 : ℝ) := by norm_num
  have q4 : ((1.55 : ℚ) : ℝ) = (1.55 : ℝ) := by norm_num
  obtain ⟨ch, hchL, hDch⟩ := chunksCover_sound landChunks 1.51 1.55 hlcov M.D
    ⟨by rw [q3]; exact hDwin.1.le, by rw [q4]; exact hDwin.2.le⟩
  obtain ⟨hok1, hpcs1⟩ := hok ch (by simp [hchL])
  have hl := hland ch hchL
  simp only [OTChunk.landOK] at hl
  split at hl
  swap
  · exact absurd hl Bool.false_ne_true
  rename_i lC hC lΦ hΦ bm e1 e2 e3 e4 e5
  simp only [decide_eq_true_eq] at hl
  obtain ⟨w1, w2, w3, w4, w5⟩ := hl
  have hy : IsFlatOverTiltTrajectory ψ₀ M.σv M.D M.R.sv Dressing.trivial (M.R.x M.R.sv) M.y :=
    M.overTilt
  rw [hσeq] at hy
  obtain ⟨⟨hClo, hChi⟩, ⟨hΦlo, hΦhi⟩, hβ⟩ :=
    landing_chunk tab hs c hc ch hok1 hpcs1 lC hC lΦ hΦ bm e1 e2 e3 e4 e5 ⟨hIB, hΘ₀⟩ hsb M.R hDch hy
  have c1 := FixedInterval.mem_const (3.94 : ℚ)
  have c2 := FixedInterval.mem_const (4.06 : ℚ)
  have c3 := FixedInterval.mem_const (2.12 : ℚ)
  have c4 := FixedInterval.mem_const (2.42 : ℚ)
  have c5 := FixedInterval.mem_const (0.35 : ℚ)
  have p1 : ((3.94 : ℚ) : ℝ) = (3.94 : ℝ) := by norm_num
  have p2 : ((4.06 : ℚ) : ℝ) = (4.06 : ℝ) := by norm_num
  have p3 : ((2.12 : ℚ) : ℝ) = (2.12 : ℝ) := by norm_num
  have p4 : ((2.42 : ℚ) : ℝ) = (2.42 : ℝ) := by norm_num
  have p5 : ((0.35 : ℚ) : ℝ) = (0.35 : ℝ) := by norm_num
  have w1R : (((FixedInterval.const 3.94).hi : ℤ) : ℝ) ≤ (lC : ℝ) := by exact_mod_cast w1
  have w2R : (hC : ℝ) ≤ (((FixedInterval.const 4.06).lo : ℤ) : ℝ) := by exact_mod_cast w2
  have w3R : (((FixedInterval.const 2.12).hi : ℤ) : ℝ) ≤ (lΦ : ℝ) := by exact_mod_cast w3
  have w4R : (hΦ : ℝ) ≤ (((FixedInterval.const 2.42).lo : ℤ) : ℝ) := by exact_mod_cast w4
  have w5R : (bm : ℝ) ≤ (((FixedInterval.const 0.35).lo : ℤ) : ℝ) := by exact_mod_cast w5
  have hC1 : (3.94 : ℝ) ≤ (M.y (M.R.sv + M.D)).C := by
    refine le_trans ?_ hClo
    rw [le_div_iff₀ h2pos, ← p1]; exact c1.2.trans w1R
  have hC2 : (M.y (M.R.sv + M.D)).C ≤ 4.06 := by
    refine hChi.trans ?_
    rw [div_le_iff₀ h2pos, ← p2]; exact w2R.trans c2.1
  have hΦ1 : (2.12 : ℝ) ≤ (M.y (M.R.sv + M.D)).Φ := by
    refine le_trans ?_ hΦlo
    rw [le_div_iff₀ h2pos, ← p3]; exact c3.2.trans w3R
  have hΦ2 : (M.y (M.R.sv + M.D)).Φ ≤ 2.42 := by
    refine hΦhi.trans ?_
    rw [div_le_iff₀ h2pos, ← p4]; exact w4R.trans c4.1
  have hbm : (bm : ℝ) / 2 ^ 60 ≤ 0.35 := by
    rw [div_le_iff₀ h2pos, ← p5]; exact w5R.trans c5.1
  have hGpos : 0 < (M.y (M.R.sv + M.D)).C := by linarith only [hC1]
  obtain ⟨ht1, ht2⟩ := tilt_from_stretch hψ hGpos
  have hψsq : ψ₀ ^ 2 ≤ 1 / 10000 :=
    calc ψ₀ ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ hψ.le hψ1 2
      _ = 1 / 10000 := by norm_num
  have hW2 : arctan (ψ₀ / (M.y (M.R.sv + M.D)).C) / ψ₀ ∈ Icc (0.175 : ℝ) 0.311 := by
    constructor
    · have hinv : (1 : ℝ) / 4.06 ≤ 1 / (M.y (M.R.sv + M.D)).C := one_div_le_one_div_of_le hGpos hC2
      have hG3 : (1 : ℝ) ≤ 3 * (M.y (M.R.sv + M.D)).C ^ 3 := by
        have := one_le_pow₀ (show (1 : ℝ) ≤ (M.y (M.R.sv + M.D)).C by linarith only [hC1]) (n := 3)
        linarith only [this]
      have hfrac : ψ₀ ^ 2 / (3 * (M.y (M.R.sv + M.D)).C ^ 3) ≤ ψ₀ ^ 2 :=
        div_le_self (sq_nonneg _) hG3
      have : (1 : ℝ) / 4.06 - 1 / 10000 ≤ arctan (ψ₀ / (M.y (M.R.sv + M.D)).C) / ψ₀ := by
        linarith only [ht1, hinv, hfrac, hψsq]
      refine le_trans ?_ this
      norm_num
    · have hinv : (1 : ℝ) / (M.y (M.R.sv + M.D)).C ≤
          1 / 3.94 := one_div_le_one_div_of_le (by norm_num) hC1
      refine ht2.trans (hinv.trans ?_)
      norm_num
  refine ⟨⟨by linarith only [hDwin.1], by linarith only [hDwin.2]⟩,
      by linarith only [hsvwin.2, hDwin.2],
    ⟨hΦ1, hΦ2⟩, ⟨by linarith only [hC1], by linarith only [hC2]⟩, ⟨hC1, hC2⟩, hW2, ?_⟩
  intro s hsI
  have := hβ s hsI
  rw [← hσeq] at this
  exact this.trans hbm

end BoussinesqBlowup.Num
