/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Elementary

public import BoussinesqBlowup.Num.OverTiltRows
public import BoussinesqBlowup.Num.OverTiltTubeP
import BoussinesqBlowup.Num.ThetaSmallDDressed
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
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Dressed over-tilt chunks and the dressed Big windows

The over-tilt window under a dressing in the additive box. A `DPreBox` records what the dressed
pre-crossing certificates prove about the crossing (`DPreBox.Holds`): the bracket of `s_v` and the
ranges of `Φ` and `r` there, for every dressing in the box. An `ODChunk` is a dressed over-tilt
chunk, checked against `otField3P` with a perturbation box, and `ODChunk.ok` checks its chain,
barriers, launch, parameters and perturbation box against a `DPreBox`.

`d_sigma_bounds` bounds the dressed coast slope at the crossing. `d_rows_core` proves, for an
additive box of any size up to `(0.0015, 0.002)`, the windows that the Big and the Small box share:
`Θ` stays positive, the landing slope is positive up to the lower end of the bracket, and every
hump length in the bracket meets the landing ranges. The shortest humps, `D ≤ 0.27`, come from
`theta_pos_smallD_dressed`. `d_rows_of_cert` collects the dressed Big windows for one cell from
them, with the negative slope at `rbZhi` and the hump height.
-/

public section

noncomputable section
open Real Set

namespace BoussinesqBlowup.Num
open ReducedSystem

/-- The crossing data of a dressed pre-crossing certificate: the range `[Clo, Chi]` of `ψ₀ c₀`, the
bracket `[sLo, sHi]` of `s_v`, and the ranges `[lΦ, hΦ]` of `Φ(s_v)` and `[lr, hr]` of `r(s_v)`, all
on the fixed-point scale. -/
structure DPreBox where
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

/-- A `DPreBox` holds for the additive box `(εbar, ηbar)` when every dressed pre-crossing run from a
box point of the cell, with a `C^1` dressing in that box, crosses in `[sLo, sHi]` with
`C = ψ₀ / tan ψ₀`, `Φ` and `r` in their ranges and `Θ`, `V` positive. -/
@[expose] def DPreBox.Holds (c : DPreBox) (εbar ηbar : ℝ) : Prop :=
  ∀ ψ₀ c₀ Θ₀ w, IsBoxPoint ψ₀ c₀ Θ₀ w → (c.Clo : ℝ) / 2 ^ 60 ≤ ψ₀ * c₀ ∧
    ψ₀ * c₀ ≤ (c.Chi : ℝ) / 2 ^ 60 →
    ∀ d : Dressing, d.IsC1 → d.InAdditiveBox εbar ηbar →
    ∀ R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d,
      (c.sLo : ℝ) / 2 ^ 60 ≤ R.sv ∧ R.sv ≤ (c.sHi : ℝ) / 2 ^ 60 ∧ 1 < R.sv ∧
      (R.x R.sv).C = ψ₀ / tan ψ₀ ∧
      (c.lΦ : ℝ) / 2 ^ 60 ≤ (R.x R.sv).Φ ∧ (R.x R.sv).Φ ≤ (c.hΦ : ℝ) / 2 ^ 60 ∧
      (c.lr : ℝ) / 2 ^ 60 ≤ (R.x R.sv).V / (R.x R.sv).Θ ∧ (R.x R.sv).V / (R.x R.sv).Θ ≤
        (c.hr : ℝ) / 2 ^ 60 ∧
      0 < (R.x R.sv).Θ ∧ 0 < (R.x R.sv).V

/-- The launch box of a dressed chunk contains the crossing state of a `DPreBox`. -/
@[expose] def dLaunchOK (c : DPreBox) (init : Array FixedInterval) : Bool :=
  decide ((init.getD 0 ⟨0, 0⟩).lo * ThiM ≤ ONE * ONE ∧ ONE ≤ (init.getD 0 ⟨0, 0⟩).hi ∧
    (init.getD 1 ⟨0, 0⟩).lo ≤ c.lΦ ∧ c.hΦ ≤ (init.getD 1 ⟨0, 0⟩).hi ∧ (init.getD 2 ⟨0, 0⟩).lo ≤
      c.lr ∧ c.hr ≤ (init.getD 2 ⟨0, 0⟩).hi)

/-- The parameter box of a dressed chunk contains `e ∈ [0, 1/10000]`, `T ∈ [1, ThiM]`, the dressed
`σ` (from `Φ` widened by `ηbar`) and the hump lengths `[Da, Db]`. -/
@[expose] def dParamsOK (P : Array FixedInterval) (c : DPreBox) (Da Db ηbar : ℚ) : Bool :=
  decide ((P.getD 0 ⟨0, 0⟩).lo ≤ 0 ∧ (FixedInterval.const (1 / 10000)).hi ≤ (P.getD 0 ⟨0, 0⟩).hi) &&
  decide ((P.getD 1 ⟨0, 0⟩).lo ≤ ONE ∧ ThiM ≤ (P.getD 1 ⟨0, 0⟩).hi) &&
  decide ((FixedInterval.const ηbar).hi ≤ c.lΦ ∧ (P.getD 2 ⟨0, 0⟩).lo ≤
    c.lΦ - (FixedInterval.const ηbar).hi ∧
    (c.hΦ + (FixedInterval.const ηbar).hi) * ThiM ≤ (P.getD 2 ⟨0, 0⟩).hi * ONE) &&
  decide ((P.getD 3 ⟨0, 0⟩).lo ≤ (FixedInterval.const Da).lo ∧ (FixedInterval.const Db).hi ≤
    (P.getD 3 ⟨0, 0⟩).hi)

/-- A dressed over-tilt chunk: hump lengths `[Da, Db]`, parameter box `P`, launch box `init`,
perturbation box `Om`, the chain of pieces, and the barrier data `E`, `K`, `Cmin`. -/
structure ODChunk where
  /-- The start of the chunk's range of hump lengths. -/
  Da : ℚ
  /-- The end of the chunk's range of hump lengths. -/
  Db : ℚ
  /-- The parameter box for `ψ₀²`, `tan ψ₀ / ψ₀`, the dressed `σ` and the hump length `D`. -/
  P : Array FixedInterval
  /-- The launch box for `C`, `Φ` and `r` at the crossing. -/
  init : Array FixedInterval
  /-- The perturbation box for the dressing values `η`, `ε₁`, `ε₂` and `ε₃`. -/
  Om : Array FixedInterval
  /-- The chain of pieces for the dressed window field `otField3P`. -/
  pcs : List PieceCert
  /-- The end time of the barrier checks, in units of `2^-60`. -/
  E : ℤ
  /-- The barrier constant for `r`: its lower wall is at least `-K` on `[0, E]`. -/
  K : ℤ
  /-- The barrier for `C`: its lower wall is at least `Cmin > 0` on `[0, E]`. -/
  Cmin : ℤ

/-- The start `Da` of the chunk's range, rounded down to the fixed-point scale. -/
@[expose] def ODChunk.wlo (ch : ODChunk) : ℤ := (FixedInterval.const ch.Da).lo
/-- The end `Db` of the chunk's range, rounded up to the fixed-point scale. -/
@[expose] def ODChunk.whi (ch : ODChunk) : ℤ := (FixedInterval.const ch.Db).hi

/-- The checks of a dressed chunk against a `DPreBox` and an additive box: `0 < Da ≤ Db`,
`εbar < 1`, the chain from `init`, the barriers `r ≥ -K` and `C ≥ Cmin` up to `E ≥ Db`, the launch,
parameter and perturbation boxes, and the chain covering `[0, Db]` and `[Da, Db]`. -/
@[expose] def ODChunk.ok (tab : List HCell) (c : DPreBox) (εbar ηbar : ℚ) (ch : ODChunk) : Bool :=
  decide (0 < ch.Da ∧ ch.Da ≤ ch.Db ∧ εbar < 1) && chainOK (otField3P tab).toFieldData ch.init
    ch.pcs && otPBarrierOK ch.pcs ch.E ch.K ch.Cmin &&
  dLaunchOK c ch.init && dParamsOK ch.P c ch.Da ch.Db ηbar && otOmOK ch.Om εbar ηbar &&
    decide (ch.whi ≤ ch.E) &&
  covers ch.pcs ch.wlo ch.whi && covers ch.pcs 0 ch.whi

/-- The lower wall of `r` is positive on `[Da, Db]`. -/
@[expose] def ODChunk.posOK (ch : ODChunk) : Bool :=
  match infLo ch.pcs 2 ch.wlo ch.whi with | some v => decide (0 < v) | none => false
/-- The upper wall of `r` is negative on `[Da, Db]`. -/
@[expose] def ODChunk.negOK (ch : ODChunk) : Bool :=
  match supHi ch.pcs 2 ch.wlo ch.whi with | some v => decide (v < 0) | none => false
/-- The dressed landing reading on `[Da, Db]`: `C ∈ [3.90, 4.10]`, `Φ ∈ [2.13, 2.41]` and
`β - 1 ≤ 0.35` over the window. -/
@[expose] def ODChunk.landOK (tab : List HCell) (ch : ODChunk) : Bool :=
  match infLo ch.pcs 0 ch.wlo ch.whi, supHi ch.pcs 0 ch.wlo ch.whi, infLo ch.pcs 1 ch.wlo ch.whi,
    supHi ch.pcs 1 ch.wlo ch.whi,
    slabSupExpr (otField3P tab).toFieldData ch.P ch.pcs otBm1E 0 ch.whi with
  | some lC, some hC, some lΦ, some hΦ, some bm =>
    decide ((FixedInterval.const 3.90).hi ≤ lC ∧ hC ≤ (FixedInterval.const 4.10).lo ∧
        (FixedInterval.const 2.13).hi ≤ lΦ ∧
        hΦ ≤ (FixedInterval.const 2.41).lo ∧ bm ≤ (FixedInterval.const 0.35).lo)
  | _, _, _, _, _ => false

/-- A list of dressed chunks covers `[a, b]`, by `coverWalk` on their ranges `[Da, Db]`. -/
@[expose]
def dChunksCover (l : List ODChunk) (a b : ℚ) : Bool := coverWalk ODChunk.Da ODChunk.Db l a b

/-- Soundness of `dChunksCover`: every hump length in `[a, b]` lies in some dressed chunk. -/
theorem dChunksCover_sound (l : List ODChunk) (a b : ℚ) (h : dChunksCover l a b = true) (D : ℝ)
    (hD : D ∈ Icc (a : ℝ) b) :
    ∃ ch ∈ l, D ∈ Icc (ch.Da : ℝ) ch.Db :=
  coverWalk_sound _ _ l a b h D hD

/-- `otBm1E` evaluates to `otBeta - 1` under the dressed field's semantics. -/
theorem otBm1E_evalP (tab : List HCell) (hs : TableSound tab) (ψ₀ σv D u : ℝ) (x : Fin 3 → ℝ) :
    evalR otBm1E ((otSem3P tab hs).env u x (otParams ψ₀ σv D)) =
      otBeta (tan ψ₀ / ψ₀) σv D u (x 0) (otH1 u) (otH2 D u) - 1 := by
  simp [FieldSem.env, evalR, otBm1E, otBtE, otSem3P, otAuxR, otParams, otBeta]
  ring

/-- The arithmetic of the dressed Big landing bracket: `0 < zlo ≤ zhi`, the hump height `4 σ D / 27`
between `0.305` and `0.3275` for `D ∈ [zlo, zhi]`, `sHi + zhi ≤ 3.5`, `1 ≤ lΦ`, `hΦ ≤ 3/2` and
`r(s_v) ∈ [0.28, 0.32]`. -/
@[expose] def dArithOK (c : DPreBox) (ηbar zlo zhi : ℚ) : Bool :=
  decide (0 < zlo ∧ zlo ≤ zhi ∧ 4 * ((c.lΦ : ℚ) / 2 ^ 60 - ηbar) * zlo / 27 ≥ 0.305 ∧
          4 * (((c.hΦ : ℚ) / 2 ^ 60 + ηbar) * ((ThiM : ℚ) / 2 ^ 60)) * zhi / 27 ≤ 0.3275 ∧
          (c.sHi : ℚ) / 2 ^ 60 + zhi ≤ 3.5 ∧
          1 ≤ (c.lΦ : ℚ) / 2 ^ 60 ∧ (c.hΦ : ℚ) / 2 ^ 60 ≤ 3 / 2 ∧ 0.28 ≤ (c.lr : ℚ) / 2 ^ 60 ∧
          (c.hr : ℚ) / 2 ^ 60 ≤ 0.32)

/-- From the launch checks to a dressed run: for a dressing in the box and a hump length in
`[Da, Db]`, the parameters lie in `P` and the crossing state in `init`, with the signs the window
needs. -/
theorem d_launch_mem (c : DPreBox) {εbar ηbar : ℚ} (hc : c.Holds εbar ηbar)
    (init P : Array FixedInterval)
    (Da Db : ℚ) (hL : dLaunchOK c init = true) (hPar : dParamsOK P c Da Db ηbar = true)
    {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) (hsb : (c.Clo : ℝ) / 2 ^ 60 ≤ ψ₀ * c₀ ∧
      ψ₀ * c₀ ≤ (c.Chi : ℝ) / 2 ^ 60)
    (d : Dressing) (hd : d.IsC1) (hdb : d.InAdditiveBox εbar ηbar)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d)
    {D : ℝ} (hD : D ∈ Icc (Da : ℝ) Db) :
    (0 < ψ₀ / tan ψ₀ ∧ ψ₀ / tan ψ₀ * (tan ψ₀ / ψ₀) = 1 ∧ (R.x R.sv).C = ψ₀ / tan ψ₀ ∧
      0 ≤ (R.x R.sv).Φ ∧
      0 < (R.x R.sv).Θ ∧ 0 < (R.x R.sv).V) ∧
    (FixedInterval.mem (ψ₀ ^ 2) (P.getD 0 ⟨0, 0⟩) ∧
      FixedInterval.mem (tan ψ₀ / ψ₀) (P.getD 1 ⟨0, 0⟩) ∧
      FixedInterval.mem (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) (P.getD 2 ⟨0, 0⟩) ∧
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
  simp only [dLaunchOK, decide_eq_true_eq] at hlaunch
  obtain ⟨hi0lo, hi0hi, hi1lo, hi1hi, hi2lo, hi2hi⟩ := hlaunch
  simp only [dParamsOK, Bool.and_eq_true, decide_eq_true_eq] at hparams
  obtain ⟨⟨⟨⟨hP0lo, hP0hi⟩, hP1lo, hP1hi⟩, hηlΦ, hP2lo, hP2hi⟩, hP3lo, hP3hi⟩ := hparams
  obtain ⟨-, -, -, hCv, hΦlo, hΦhi, hrlo, hrhi, hΘv, hVv⟩ := hc ψ₀ c₀ Θ₀ w ⟨hIB, hΘ₀⟩ hsb d hd hdb R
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
  have hCv0 : 0 < ψ₀ / tan ψ₀ := div_pos hψ htan0
  have hτ : ψ₀ / tan ψ₀ * (tan ψ₀ / ψ₀) = 1 := by
    rw [div_mul_div_comm, mul_comm, div_self (by positivity)]
  have hσeq : dressedCoastSigma ψ₀ d R.sv (R.x R.sv) = ((R.x R.sv).Φ + d.η R.sv (R.x R.sv).C) *
      (tan ψ₀ / ψ₀) := by
    unfold dressedCoastSigma; ring
  have hηabs : |d.η R.sv (R.x R.sv).C| ≤ (ηbar : ℝ) := by
    rw [Dressing.η, hdb.lam]; simpa using hdb.eta R.sv
  obtain ⟨hηlo, hηhi⟩ := abs_le.1 hηabs
  have hcη := pre_rows_of_cert_const_aux ηbar
  have hηlΦR : (((FixedInterval.const ηbar).hi : ℤ) : ℝ) ≤ (c.lΦ : ℝ) := by exact_mod_cast hηlΦ
  have hCle1 : ψ₀ / tan ψ₀ ≤ 1 := (le_mul_of_one_le_right hCv0.le hT1).trans_eq hτ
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
  have hP2loR : (((P.getD 2 ⟨0, 0⟩).lo : ℤ) : ℝ) ≤
      (c.lΦ : ℝ) - (((FixedInterval.const ηbar).hi : ℤ) : ℝ) := by
    exact_mod_cast hP2lo
  have hP2hiR : ((c.hΦ : ℝ) + (((FixedInterval.const ηbar).hi : ℤ) : ℝ)) * (ThiM : ℝ) ≤
      (((P.getD 2 ⟨0, 0⟩).hi : ℤ) : ℝ) * 2 ^ 60 := by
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
  have hi1loR : (((init.getD 1 ⟨0, 0⟩).lo : ℤ) : ℝ) ≤ (c.lΦ : ℝ) := by exact_mod_cast hi1lo
  have hi1hiR : (c.hΦ : ℝ) ≤ (((init.getD 1 ⟨0, 0⟩).hi : ℤ) : ℝ) := by exact_mod_cast hi1hi
  have hi2loR : (((init.getD 2 ⟨0, 0⟩).lo : ℤ) : ℝ) ≤ (c.lr : ℝ) := by exact_mod_cast hi2lo
  have hi2hiR : (c.hr : ℝ) ≤ (((init.getD 2 ⟨0, 0⟩).hi : ℤ) : ℝ) := by exact_mod_cast hi2hi
  have hΦloR := (div_le_iff₀ h2pos).1 hΦlo
  have hΦhiR := (le_div_iff₀ h2pos).1 hΦhi
  have hrloR := (div_le_iff₀ h2pos).1 hrlo
  have hrhiR := (le_div_iff₀ h2pos).1 hrhi
  have hηnn : (0 : ℝ) ≤ (ηbar : ℝ) := (abs_nonneg _).trans (hdb.eta 0)
  have hlΦnn : (ηbar : ℝ) * 2 ^ 60 ≤ (c.lΦ : ℝ) := hcη.2.trans hηlΦR
  have hΦv0 : 0 ≤ (R.x R.sv).Φ := by
    have h : 0 * 2 ^ 60 ≤ (R.x R.sv).Φ * 2 ^ 60 := by
      rw [zero_mul]; exact le_trans (by positivity) (hlΦnn.trans hΦloR)
    exact le_of_mul_le_mul_right h h2pos
  have hΦη0 : 0 ≤ (R.x R.sv).Φ + d.η R.sv (R.x R.sv).C := by
    have : (ηbar : ℝ) ≤ (R.x R.sv).Φ := by
      have h : (ηbar : ℝ) * 2 ^ 60 ≤ (R.x R.sv).Φ * 2 ^ 60 := hlΦnn.trans hΦloR
      exact le_of_mul_le_mul_right h h2pos
    linarith only [this, hηlo]
  have mP0 : FixedInterval.mem (ψ₀ ^ 2) (P.getD 0 ⟨0, 0⟩) := by
    refine ⟨hP0loR.trans (by positivity), ?_⟩
    exact ((mul_le_mul_of_nonneg_right hψsq h2pos.le).trans hc4.2).trans hP0hiR
  have mP1 : FixedInterval.mem (tan ψ₀ / ψ₀) (P.getD 1 ⟨0, 0⟩) := by
    refine ⟨hP1loR.trans ?_, hTle.trans hP1hiR⟩
    have := mul_le_mul_of_nonneg_right hT1 h2pos.le
    linarith only [this]
  have mP2 : FixedInterval.mem (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) (P.getD 2 ⟨0, 0⟩) := by
    rw [hσeq]
    constructor
    · have h1 : ((R.x R.sv).Φ + d.η R.sv (R.x R.sv).C) * 2 ^ 60 ≤
          ((R.x R.sv).Φ + d.η R.sv (R.x R.sv).C) * (tan ψ₀ / ψ₀) * 2 ^ 60 := by
        have := mul_le_mul_of_nonneg_left hT1 hΦη0
        nlinarith only [this, h2pos]
      have h0 : (c.lΦ : ℝ) - (((FixedInterval.const ηbar).hi : ℤ) : ℝ) ≤
          ((R.x R.sv).Φ + d.η R.sv (R.x R.sv).C) * 2 ^ 60 := by
        have := mul_le_mul_of_nonneg_right hηlo h2pos.le
        rw [add_mul]; linarith only [hΦloR, hcη.2, this]
      exact (hP2loR.trans h0).trans h1
    · have hsum : ((R.x R.sv).Φ + d.η R.sv (R.x R.sv).C) * 2 ^ 60 ≤
          (c.hΦ : ℝ) + (((FixedInterval.const ηbar).hi : ℤ) : ℝ) := by
        have := mul_le_mul_of_nonneg_right hηhi h2pos.le
        rw [add_mul]; linarith only [hΦhiR, hcη.2, this]
      have hhΦ0 : (0 : ℝ) ≤ (c.hΦ : ℝ) + (((FixedInterval.const ηbar).hi : ℤ) : ℝ) :=
        (mul_nonneg hΦη0 h2pos.le).trans hsum
      have h1 : ((R.x R.sv).Φ + d.η R.sv (R.x R.sv).C) * (tan ψ₀ / ψ₀) * 2 ^ 60 ≤
          ((c.hΦ : ℝ) + (((FixedInterval.const ηbar).hi : ℤ) : ℝ)) * (ThiM : ℝ) / 2 ^ 60 := by
        rw [le_div_iff₀ h2pos]
        have := mul_le_mul hsum hTle (by positivity) hhΦ0
        nlinarith only [this]
      have h2 : ((c.hΦ : ℝ) + (((FixedInterval.const ηbar).hi : ℤ) : ℝ)) * (ThiM : ℝ) / 2 ^ 60 ≤
          (((P.getD 2 ⟨0, 0⟩).hi : ℤ) : ℝ) := by
        rw [div_le_iff₀ h2pos]; exact hP2hiR
      exact h1.trans h2
  have mP3 : FixedInterval.mem D (P.getD 3 ⟨0, 0⟩) := by
    refine ⟨(hP3loR.trans hcDa.1).trans (mul_le_mul_of_nonneg_right hD.1 h2pos.le),
      ((mul_le_mul_of_nonneg_right hD.2 h2pos.le).trans hcDb.2).trans hP3hiR⟩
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
  exact ⟨⟨hCv0, hτ, hCv, hΦv0, hΘv, hVv⟩, ⟨mP0, mP1, mP2, mP3⟩, ⟨mI0, mI1, mI2⟩⟩

/-- For a checked dressed chunk, every dressed over-tilt trajectory from the crossing keeps `Θ` and
`C` positive and stays in the chunk's tube. -/
theorem d_chunk_tube (tab : List HCell) (hs : TableSound tab) (c : DPreBox) {εbar ηbar : ℚ}
    (hc : c.Holds εbar ηbar) (ch : ODChunk)
    (hch : ch.ok tab c εbar ηbar = true)
    (hpcs : ∀ pc ∈ ch.pcs, pCheckPiece (otField3P tab) ch.Om ch.P pc = true)
    {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) (hsb : (c.Clo : ℝ) / 2 ^ 60 ≤ ψ₀ * c₀ ∧
      ψ₀ * c₀ ≤ (c.Chi : ℝ) / 2 ^ 60)
    (d : Dressing) (hd : d.IsC1) (hdb : d.InAdditiveBox εbar ηbar)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d)
    {D : ℝ} (hD : D ∈ Icc (ch.Da : ℝ) ch.Db) {y : ℝ → St}
    (hy : IsFlatOverTiltTrajectory ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv))
      D R.sv d (R.x R.sv) y) :
    (∀ s ∈ Icc R.sv (R.sv + D), 0 < (y s).Θ ∧ 0 < (y s).C) ∧
    (∀ u ∈ Icc 0 D, InTube 3 ch.pcs (yB y R.sv) u) := by
  obtain ⟨hIB, hΘ₀⟩ := hbox
  have h2pos : (0 : ℝ) < 2 ^ 60 := by positivity
  have hok := hch
  simp only [ODChunk.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hDa0, -, hε1⟩, hchain⟩, hbar⟩, hL⟩, hPar⟩, hOm⟩, hwhiE⟩, -⟩, -⟩ := hok
  obtain ⟨⟨hCv0, _, hCv, _, hΘv, -⟩, hP, hinit⟩ :=
    d_launch_mem c hc ch.init ch.P ch.Da ch.Db hL hPar ⟨hIB, hΘ₀⟩ hsb d hd hdb R hD
  have hD0 : 0 < D := (show (0 : ℝ) < ch.Da by exact_mod_cast hDa0).trans_le hD.1
  have hxC : 0 < (R.x R.sv).C := by rw [hCv]; exact hCv0
  have hε : ((εbar : ℚ) : ℝ) < 1 := by exact_mod_cast hε1
  have hDE : D * 2 ^ 60 ≤ (ch.E : ℝ) :=
    ((mul_le_mul_of_nonneg_right hD.2 h2pos.le).trans (FixedInterval.mem_const ch.Db).2).trans
      (by exact_mod_cast hwhiE)
  exact otP_tube_of_cert tab hs ch.pcs ch.Om ch.P ch.init ch.E ch.K ch.Cmin εbar ηbar hchain hpcs
      hbar hOm hε hIB.ψ₀_pos
    hIB.ψ₀_le hdb hD0 hxC hΘv hy hP hinit hDE

/-- For a checked dressed chunk with `posOK`, the dressed landing slope is positive on the chunk. -/
theorem slope_pos_dchunk (tab : List HCell) (hs : TableSound tab) (c : DPreBox) {εbar ηbar : ℚ}
    (hc : c.Holds εbar ηbar) (ch : ODChunk)
    (hch : ch.ok tab c εbar ηbar = true)
    (hpcs : ∀ pc ∈ ch.pcs, pCheckPiece (otField3P tab) ch.Om ch.P pc = true)
    (hpos : ch.posOK = true)
    {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) (hsb : (c.Clo : ℝ) / 2 ^ 60 ≤ ψ₀ * c₀ ∧
      ψ₀ * c₀ ≤ (c.Chi : ℝ) / 2 ^ 60)
    (d : Dressing) (hd : d.IsC1) (hdb : d.InAdditiveBox εbar ηbar)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d)
    {D : ℝ} (hD : D ∈ Icc (ch.Da : ℝ) ch.Db) {r : ℝ}
    (hr : FlatLandingSlope ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) R.sv d (R.x R.sv) D r) :
      0 < r := by
  obtain ⟨y, hy, hr⟩ := hr
  have h2pos : (0 : ℝ) < 2 ^ 60 := by positivity
  have hok := hch
  simp only [ODChunk.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hDa0, -, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hcovW⟩, -⟩ := hok
  have hD0 : (0 : ℝ) ≤ D := (show (0 : ℝ) ≤ ch.Da by exact_mod_cast hDa0.le).trans hD.1
  obtain ⟨-, hIn⟩ := d_chunk_tube tab hs c hc ch hch hpcs hbox hsb d hd hdb R hD hy
  have hmem : FixedInterval.mem D ⟨ch.wlo, ch.whi⟩ := by
    change ((ch.wlo : ℤ) : ℝ) ≤ D * 2 ^ 60 ∧ D * 2 ^ 60 ≤ ((ch.whi : ℤ) : ℝ)
    exact ⟨(FixedInterval.mem_const ch.Da).1.trans (mul_le_mul_of_nonneg_right hD.1 h2pos.le),
      (mul_le_mul_of_nonneg_right hD.2 h2pos.le).trans (FixedInterval.mem_const ch.Db).2⟩
  obtain ⟨hsome, -, hinf⟩ := supHi_infLo_sound ch.pcs 2 ch.wlo ch.whi hcovW D hmem
  have hb : tubeLo ch.pcs 2 D ≤ (y (R.sv + D)).V / (y (R.sv + D)).Θ ∧
      (y (R.sv + D)).V / (y (R.sv + D)).Θ ≤ tubeHi ch.pcs 2 D :=
    tube_bounds_of_InTube ch.pcs (yB y R.sv) D (hIn D ⟨hD0, le_rfl⟩) hsome 2
  simp only [ODChunk.posOK] at hpos
  split at hpos
  · rename_i v hv
    simp only [decide_eq_true_eq] at hpos
    rw [hr]
    exact (div_pos (by exact_mod_cast hpos) h2pos).trans_le ((hinf v hv).trans hb.1)
  · exact absurd hpos Bool.false_ne_true

/-- For a checked dressed chunk with `negOK`, the dressed landing slope is negative on the chunk. -/
theorem slope_neg_dchunk (tab : List HCell) (hs : TableSound tab) (c : DPreBox) {εbar ηbar : ℚ}
    (hc : c.Holds εbar ηbar) (ch : ODChunk)
    (hch : ch.ok tab c εbar ηbar = true)
    (hpcs : ∀ pc ∈ ch.pcs, pCheckPiece (otField3P tab) ch.Om ch.P pc = true)
    (hneg : ch.negOK = true)
    {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) (hsb : (c.Clo : ℝ) / 2 ^ 60 ≤ ψ₀ * c₀ ∧
      ψ₀ * c₀ ≤ (c.Chi : ℝ) / 2 ^ 60)
    (d : Dressing) (hd : d.IsC1) (hdb : d.InAdditiveBox εbar ηbar)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d)
    {D : ℝ} (hD : D ∈ Icc (ch.Da : ℝ) ch.Db) {r : ℝ}
    (hr : FlatLandingSlope ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) R.sv d (R.x R.sv) D r) :
      r < 0 := by
  obtain ⟨y, hy, hr⟩ := hr
  have h2pos : (0 : ℝ) < 2 ^ 60 := by positivity
  have hok := hch
  simp only [ODChunk.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hDa0, -, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hcovW⟩, -⟩ := hok
  have hD0 : (0 : ℝ) ≤ D := (show (0 : ℝ) ≤ ch.Da by exact_mod_cast hDa0.le).trans hD.1
  obtain ⟨-, hIn⟩ := d_chunk_tube tab hs c hc ch hch hpcs hbox hsb d hd hdb R hD hy
  have hmem : FixedInterval.mem D ⟨ch.wlo, ch.whi⟩ := by
    change ((ch.wlo : ℤ) : ℝ) ≤ D * 2 ^ 60 ∧ D * 2 ^ 60 ≤ ((ch.whi : ℤ) : ℝ)
    exact ⟨(FixedInterval.mem_const ch.Da).1.trans (mul_le_mul_of_nonneg_right hD.1 h2pos.le),
      (mul_le_mul_of_nonneg_right hD.2 h2pos.le).trans (FixedInterval.mem_const ch.Db).2⟩
  obtain ⟨hsome, hsup, -⟩ := supHi_infLo_sound ch.pcs 2 ch.wlo ch.whi hcovW D hmem
  have hb : tubeLo ch.pcs 2 D ≤ (y (R.sv + D)).V / (y (R.sv + D)).Θ ∧
      (y (R.sv + D)).V / (y (R.sv + D)).Θ ≤ tubeHi ch.pcs 2 D :=
    tube_bounds_of_InTube ch.pcs (yB y R.sv) D (hIn D ⟨hD0, le_rfl⟩) hsome 2
  simp only [ODChunk.negOK] at hneg
  split at hneg
  · rename_i v hv
    simp only [decide_eq_true_eq] at hneg
    rw [hr]
    exact (hb.2.trans (hsup v hv)).trans_lt (div_neg_of_neg_of_pos (by exact_mod_cast hneg) h2pos)
  · exact absurd hneg Bool.false_ne_true

/-- For a checked dressed chunk, the landing `C` and `Φ` lie between the walls read off the chunk
and `β - 1` is at most the slab reading over the window. -/
theorem landing_dchunk (tab : List HCell) (hs : TableSound tab) (c : DPreBox) {εbar ηbar : ℚ}
    (hc : c.Holds εbar ηbar) (ch : ODChunk)
    (hch : ch.ok tab c εbar ηbar = true)
    (hpcs : ∀ pc ∈ ch.pcs, pCheckPiece (otField3P tab) ch.Om ch.P pc = true)
    (lC hC lΦ hΦ bm : ℤ) (hlC : infLo ch.pcs 0 ch.wlo ch.whi = some lC)
    (hhC : supHi ch.pcs 0 ch.wlo ch.whi = some hC)
    (hlΦ : infLo ch.pcs 1 ch.wlo ch.whi = some lΦ) (hhΦ : supHi ch.pcs 1 ch.wlo ch.whi = some hΦ)
    (hbm : slabSupExpr (otField3P tab).toFieldData ch.P ch.pcs otBm1E 0 ch.whi = some bm)
    {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) (hsb : (c.Clo : ℝ) / 2 ^ 60 ≤ ψ₀ * c₀ ∧
      ψ₀ * c₀ ≤ (c.Chi : ℝ) / 2 ^ 60)
    (d : Dressing) (hd : d.IsC1) (hdb : d.InAdditiveBox εbar ηbar)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d)
    {D : ℝ} (hD : D ∈ Icc (ch.Da : ℝ) ch.Db) {y : ℝ → St}
    (hy : IsFlatOverTiltTrajectory ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv))
      D R.sv d (R.x R.sv) y) :
    ((lC : ℝ) / 2 ^ 60 ≤ (y (R.sv + D)).C ∧ (y (R.sv + D)).C ≤ (hC : ℝ) / 2 ^ 60) ∧
    ((lΦ : ℝ) / 2 ^ 60 ≤ (y (R.sv + D)).Φ ∧ (y (R.sv + D)).Φ ≤ (hΦ : ℝ) / 2 ^ 60) ∧
    (∀ s ∈ Icc R.sv (R.sv + D), flatBeta ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D (s - R.sv)
      (y s).C - 1 ≤ (bm : ℝ) / 2 ^ 60) := by
  have h2pos : (0 : ℝ) < 2 ^ 60 := by positivity
  have hok := hch
  simp only [ODChunk.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hDa0, -, -⟩, -⟩, -⟩, hL⟩, hPar⟩, -⟩, -⟩, hcovW⟩, hcov0⟩ := hok
  have hD0 : (0 : ℝ) ≤ D := (show (0 : ℝ) ≤ ch.Da by exact_mod_cast hDa0.le).trans hD.1
  obtain ⟨-, ⟨m0, m1, m2, m3⟩, -⟩ :=
    d_launch_mem c hc ch.init ch.P ch.Da ch.Db hL hPar hbox hsb d hd hdb R hD
  have hpOK : (otSem3P tab hs).pOK (otParams ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D) := by
    obtain ⟨hIB, -⟩ := hbox
    have hψsq : ψ₀ ^ 2 ≤ 1 / 10000 :=
      calc ψ₀ ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ hIB.ψ₀_pos.le hIB.ψ₀_le 2
        _ = 1 / 10000 := by norm_num
    change 0 < ψ₀ ^ 2 ∧ ψ₀ ^ 2 ≤ 1 / 10000 ∧ 0 < D
    exact ⟨by have := hIB.ψ₀_pos; positivity, hψsq,
        (show (0 : ℝ) < ch.Da by exact_mod_cast hDa0).trans_le hD.1⟩
  obtain ⟨-, hIn⟩ := d_chunk_tube tab hs c hc ch hch hpcs hbox hsb d hd hdb R hD hy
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
  have hP' : ∀ k : Fin 4, FixedInterval.mem
      (otParams ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D k)
      (ch.P.getD k ⟨0, 0⟩) := by
    intro k
    fin_cases k
    exacts [m0, m1, m2, m3]
  have hread :=
    (slabSupInfExpr_sound (otField3P tab).toFieldData (otSem3P tab hs) ch.P ch.pcs
        otBm1E 0 ch.whi hcov0
    (otParams ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D) hpOK hP' (s - R.sv) hmemu (fun k ↦
      yB y R.sv k (s - R.sv)) hx).1 bm hbm
  rw [otBm1E_evalP] at hread
  have e0 : yB y R.sv 0 (s - R.sv) = (y s).C := by simp [yB]
  rw [e0] at hread
  rw [flatBeta_eq_otBeta]
  exact hread

/-- The dressed coast slope `σ` at the crossing, for a `DPreBox` that holds for an additive box with
`ηbar ≤ 0.002`, `1 ≤ lΦ` and `hΦ ≤ 3/2`: `0 ≤ σ ≤ 5/3` and
`lΦ - 0.002 ≤ σ ≤ (hΦ + 0.002) · ThiM`. -/
theorem d_sigma_bounds (c : DPreBox) {εbar ηbar : ℚ} (hc : c.Holds εbar ηbar)
    (hη : (ηbar : ℝ) ≤ 0.002) (hΦ1q : 1 ≤ (c.lΦ : ℚ) / 2 ^ 60) (hΦ32q : (c.hΦ : ℚ) / 2 ^ 60 ≤ 3 / 2)
    {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) (hsb : (c.Clo : ℝ) / 2 ^ 60 ≤ ψ₀ * c₀ ∧
      ψ₀ * c₀ ≤ (c.Chi : ℝ) / 2 ^ 60)
    (d : Dressing) (hd : d.IsC1) (hdb : d.InAdditiveBox εbar ηbar)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d) :
    0 ≤ dressedCoastSigma ψ₀ d R.sv (R.x R.sv) ∧ dressedCoastSigma ψ₀ d R.sv (R.x R.sv) ≤ 5 / 3 ∧
    (c.lΦ : ℝ) / 2 ^ 60 - 0.002 ≤ dressedCoastSigma ψ₀ d R.sv (R.x R.sv) ∧
    dressedCoastSigma ψ₀ d R.sv (R.x R.sv) ≤
      ((c.hΦ : ℝ) / 2 ^ 60 + 0.002) * ((ThiM : ℝ) / 2 ^ 60) := by
  obtain ⟨hIB, hΘ₀⟩ := hbox
  have hψ := hIB.ψ₀_pos
  have hψ1 := hIB.ψ₀_le
  have h2pos : (0 : ℝ) < 2 ^ 60 := by positivity
  obtain ⟨-, -, -, -, hΦlo, hΦhi, -, -, -, -⟩ := hc ψ₀ c₀ Θ₀ w ⟨hIB, hΘ₀⟩ hsb d hd hdb R
  obtain ⟨_, hT1, -⟩ := flat_E1g_smallD_tau_aux hψ hψ1
  have hΦv1 : (1 : ℝ) ≤ (R.x R.sv).Φ := by
    have h := (Rat.cast_le (K := ℝ)).2 hΦ1q; push_cast at h; exact h.trans hΦlo
  have hΦv32 : (R.x R.sv).Φ ≤ 3 / 2 := by
    have h := (Rat.cast_le (K := ℝ)).2 hΦ32q; push_cast at h; exact hΦhi.trans h
  have hσeq : dressedCoastSigma ψ₀ d R.sv (R.x R.sv) = ((R.x R.sv).Φ + d.η R.sv (R.x R.sv).C) *
      (tan ψ₀ / ψ₀) := by
    unfold dressedCoastSigma; ring
  have hηabs : |d.η R.sv (R.x R.sv).C| ≤ (0.002 : ℝ) := by
    rw [Dressing.η, hdb.lam]
    have := hdb.eta R.sv
    simp only [zero_mul, zero_add]
    linarith only [this, hη]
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
  have hΦη0 : 0 ≤ (R.x R.sv).Φ + d.η R.sv (R.x R.sv).C := by linarith only [hΦv1, hηlo]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hσeq]; exact mul_nonneg hΦη0 (zero_le_one.trans hT1)
  · rw [hσeq]
    have : ((R.x R.sv).Φ + d.η R.sv (R.x R.sv).C) * (tan ψ₀ / ψ₀) ≤
        (3 / 2 + 0.002) * (1 + 1 / 30000 + 14 / 10000000000) :=
      mul_le_mul (by linarith only [hΦv32, hηhi]) hT5 (zero_le_one.trans hT1) (by norm_num)
    linarith only [this]
  · rw [hσeq]
    have h1 : (c.lΦ : ℝ) / 2 ^ 60 - 0.002 ≤ (R.x R.sv).Φ + d.η R.sv (R.x R.sv).C := by
      linarith only [hΦlo, hηlo]
    exact h1.trans (le_mul_of_one_le_right hΦη0 hT1)
  · rw [hσeq]
    exact mul_le_mul (by linarith only [hΦhi, hηhi]) hTle (zero_le_one.trans hT1)
        (by linarith only [hΦη0, hΦhi, hηhi])

/-- The windows that the Dressed Big and the Dressed Small box of one cell share. Let a `DPreBox`
hold for an additive box `(εbar, ηbar)` with `εbar ≤ 0.0015` and `ηbar ≤ 0.002`, with checked chunk
covers of `[0.27, D2]`, `[0.27, zlo]` and `[zlo, zhi]` and the arithmetic `sHi + zhi ≤ 3.5`,
`1 ≤ lΦ`, `hΦ ≤ 3/2` and `r(s_v) ∈ [0.28, 0.32]`. Then every dressed run from the cell has `Θ > 0`
for `D ≤ D2`, a positive landing slope for `D ≤ zlo`, and for `D` in `[zlo, zhi]` the stage length
and the landing ranges. The shortest humps, `D ≤ 0.27`, come from `theta_pos_smallD_dressed` and
`slope_pos_smallD_dressed`. -/
theorem d_rows_core (tab : List HCell) (hs : TableSound tab) (c : DPreBox) {εbar ηbar : ℚ}
    (hc : c.Holds εbar ηbar) (hε : (εbar : ℝ) ≤ 0.0015) (hη : (ηbar : ℝ) ≤ 0.002)
    (zlo zhi D2 : ℚ) (thetaChunks posChunks landChunks : List ODChunk)
    (hθcov : dChunksCover thetaChunks 0.27 D2 = true)
    (hpcov : dChunksCover posChunks 0.27 zlo = true)
    (hlcov : dChunksCover landChunks zlo zhi = true)
    (hok : ∀ ch ∈ thetaChunks ++ posChunks ++ landChunks,
      ch.ok tab c εbar ηbar = true ∧
      ∀ pc ∈ ch.pcs, pCheckPiece (otField3P tab) ch.Om ch.P pc = true)
    (hpos : ∀ ch ∈ posChunks, ch.posOK = true)
    (hland : ∀ ch ∈ landChunks, ch.landOK tab = true)
    (hW4q : (c.sHi : ℚ) / 2 ^ 60 + zhi ≤ 3.5) (hΦ1q : 1 ≤ (c.lΦ : ℚ) / 2 ^ 60)
    (hΦ32q : (c.hΦ : ℚ) / 2 ^ 60 ≤ 3 / 2) (hr28q : 0.28 ≤ (c.lr : ℚ) / 2 ^ 60)
    (hr32q : (c.hr : ℚ) / 2 ^ 60 ≤ 0.32)
    {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) (hsb : (c.Clo : ℝ) / 2 ^ 60 ≤ ψ₀ * c₀ ∧
      ψ₀ * c₀ ≤ (c.Chi : ℝ) / 2 ^ 60)
    (d : Dressing) (hd : d.IsC1) (hdb : d.InAdditiveBox εbar ηbar)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d) :
    (∀ D ∈ Ioc (0 : ℝ) D2, ∀ y : ℝ → St,
      IsFlatOverTiltTrajectory ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D R.sv d (R.x R.sv) y →
      ∀ s ∈ Icc R.sv (R.sv + D), 0 < (y s).Θ) ∧
    (∀ D ∈ Ioc (0 : ℝ) zlo, ∀ r,
      FlatLandingSlope ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) R.sv d (R.x R.sv) D r → 0 < r) ∧
    (∀ D ∈ Icc (zlo : ℝ) zhi, R.sv + D ≤ 3.8 ∧ R.sv + D ≤ 3.5 ∧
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
  have hψsq : ψ₀ ^ 2 ≤ 1 / 10000 :=
    calc ψ₀ ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ hψ.le hψ1 2
      _ = 1 / 10000 := by norm_num
  obtain ⟨hσ0, hσ53, -, -⟩ := d_sigma_bounds c hc hη hΦ1q hΦ32q ⟨hIB, hΘ₀⟩ hsb d hd hdb R
  have q27 : ((0.27 : ℚ) : ℝ) = (0.27 : ℝ) := by norm_num
  have hΘ : ∀ D ∈ Ioc (0 : ℝ) D2, ∀ y : ℝ → St,
      IsFlatOverTiltTrajectory ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D R.sv d (R.x R.sv) y →
      ∀ s ∈ Icc R.sv (R.sv + D), 0 < (y s).Θ := by
    intro D hD y hy
    by_cases hsm : D ≤ 0.27
    · exact theta_pos_smallD_dressed hψ hψ1 hd hdb hε hη hCv hΦv1 hΦv32 hΘv
          hVv hσ0 hσ53 hrv hrv'
        ⟨hD.1, hsm⟩ y hy
    · push Not at hsm
      obtain ⟨ch, hch, hDch⟩ := dChunksCover_sound thetaChunks 0.27 D2 hθcov D
        ⟨by rw [q27]; exact hsm.le, hD.2⟩
      obtain ⟨hok1, hpcs1⟩ := hok ch (by simp [hch])
      exact fun s hs' ↦
          ((d_chunk_tube tab hs c hc ch hok1 hpcs1 ⟨hIB, hΘ₀⟩ hsb d hd hdb R hDch hy).1 s hs').1
  have hP : ∀ D ∈ Ioc (0 : ℝ) zlo, ∀ r, FlatLandingSlope ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv))
      R.sv d (R.x R.sv) D r → 0 < r := by
    intro D hD r hr
    by_cases hsm : D ≤ 0.27
    · exact slope_pos_smallD_dressed hψ hψ1 hd hdb hε hη hCv hΦv1 hΦv32 hΘv
          hVv hσ0 hσ53 hrv hrv'
        ⟨hD.1, hsm⟩ hr
    · push Not at hsm
      obtain ⟨ch, hch, hDch⟩ :=
        dChunksCover_sound posChunks 0.27 zlo hpcov D ⟨by rw [q27]; exact hsm.le, hD.2⟩
      obtain ⟨hok1, hpcs1⟩ := hok ch (by simp [hch])
      exact slope_pos_dchunk tab hs c hc ch hok1 hpcs1 (hpos ch hch) ⟨hIB, hΘ₀⟩ hsb d
          hd hdb R hDch hr
  refine ⟨hΘ, hP, ?_⟩
  · intro D hD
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

/-- The dressed Big windows of one cell. From a `DPreBox` that holds for `|εᵢ| ≤ 0.0015`,
`|η| ≤ 0.002`, chunk covers of `[0.27, rbD2]`, `[0.27, zlo]` and `[zlo, zhi]`, a negative chunk at
`zhi`, the chunk checks and `dArithOK`, every dressed run from the cell has `Θ > 0` for `D ≤ rbD2`,
a positive landing slope up to `rbZlo`, a negative one at `rbZhi`, and for `D` between them the hump
height, stage length and landing ranges of W1, W2, W3 and W9. All but the negative slope and the
hump height are `d_rows_core`, and the hump height is `d_sigma_bounds`. -/
theorem d_rows_of_cert (tab : List HCell) (hs : TableSound tab) (c : DPreBox)
    (hc : c.Holds 0.0015 0.002)
    (zlo zhi : ℚ)
    (thetaChunks posChunks landChunks : List ODChunk) (negChunk : ODChunk)
    (hθcov : dChunksCover thetaChunks 0.27 (6691448220 / 2 ^ 32) = true)
    (hpcov : dChunksCover posChunks 0.27 zlo = true)
    (hlcov : dChunksCover landChunks zlo zhi = true) (hnz : negChunk.Da ≤ zhi ∧ zhi ≤ negChunk.Db)
    (hok : ∀ ch ∈ thetaChunks ++ posChunks ++ landChunks ++ [negChunk],
      ch.ok tab c 0.0015 0.002 = true ∧
      ∀ pc ∈ ch.pcs, pCheckPiece (otField3P tab) ch.Om ch.P pc = true)
    (hpos : ∀ ch ∈ posChunks, ch.posOK = true) (hneg : negChunk.negOK = true)
    (hland : ∀ ch ∈ landChunks, ch.landOK tab = true)
    (harith : dArithOK c 0.002 zlo zhi = true)
    {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) (hsb : (c.Clo : ℝ) / 2 ^ 60 ≤ ψ₀ * c₀ ∧
      ψ₀ * c₀ ≤ (c.Chi : ℝ) / 2 ^ 60)
    (hz : rbZlo = zlo ∧ rbZhi = zhi)
    (d : Dressing) (hd : d.IsC1) (hdb : d.InAdditiveBox 0.0015 0.002)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d) :
    (∀ D ∈ Ioc 0 rbD2, ∀ y : ℝ → St,
      IsFlatOverTiltTrajectory ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D R.sv d (R.x R.sv) y →
      ∀ s ∈ Icc R.sv (R.sv + D), 0 < (y s).Θ) ∧
    (∀ D ∈ Ioc 0 rbZlo, ∀ r,
      FlatLandingSlope ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) R.sv d (R.x R.sv) D r → 0 < r) ∧
    (∀ r, FlatLandingSlope ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) R.sv d (R.x R.sv)
      rbZhi r → r < 0) ∧
    (∀ D ∈ Icc rbZlo rbZhi, 4 * (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) *
      D / 27 ∈ Icc (0.305 : ℝ) 0.3275 ∧ R.sv + D ≤ 3.8 ∧ R.sv + D ≤ 3.5 ∧
      ∀ y : ℝ → St, IsFlatOverTiltTrajectory ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D R.sv
        d (R.x R.sv) y →
        (y (R.sv + D)).Φ ∈ Icc (2.12 : ℝ) 2.42 ∧ (y (R.sv + D)).Φ ∈ Icc (2.13 : ℝ) 2.41 ∧
        (y (R.sv + D)).C ∈ Icc (3.2 : ℝ) 5.7 ∧ (y (R.sv + D)).C ∈ Icc (3.90 : ℝ) 4.10 ∧
        arctan (ψ₀ / (y (R.sv + D)).C) / ψ₀ ∈ Icc (0.175 : ℝ) 0.311 ∧
        ∀ s ∈ Icc R.sv (R.sv + D), flatBeta ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D (s - R.sv)
          (y s).C - 1 ≤ 0.35) := by
  have ha := harith
  simp only [dArithOK, decide_eq_true_eq] at ha
  obtain ⟨hz0q, _, hb1q, hb2q, hW4q, hΦ1q, hΦ32q, hr28q, hr32q⟩ := ha
  have hz0 : (0 : ℝ) < (zlo : ℝ) := by exact_mod_cast hz0q
  have hb1 : (0.305 : ℝ) ≤ 4 * ((c.lΦ : ℝ) / 2 ^ 60 - 0.002) * (zlo : ℝ) / 27 := by
    have h := (Rat.cast_le (K := ℝ)).2 hb1q; push_cast at h; exact h
  have hb2 : 4 * (((c.hΦ : ℝ) / 2 ^ 60 + 0.002) * ((ThiM : ℝ) / 2 ^ 60)) * (zhi : ℝ) /
      27 ≤ 0.3275 := by
    have h := (Rat.cast_le (K := ℝ)).2 hb2q; push_cast at h; exact h
  obtain ⟨hσ0, -, hσlo, hσhi⟩ :=
    d_sigma_bounds (εbar := 0.0015) (ηbar := 0.002) c hc (by norm_num) hΦ1q hΦ32q hbox hsb d hd
      hdb R
  obtain ⟨hΘ, hP, hL⟩ := d_rows_core (εbar := 0.0015) (ηbar := 0.002) tab hs c hc (by norm_num)
    (by norm_num) zlo zhi (6691448220 / 2 ^ 32) thetaChunks posChunks landChunks hθcov hpcov hlcov
    (fun ch hch ↦ hok ch (List.mem_append_left _ hch)) hpos hland hW4q hΦ1q hΦ32q hr28q hr32q
    hbox hsb d hd hdb R
  obtain ⟨hzlo, hzhi⟩ := hz
  have qD2 : ((6691448220 / 2 ^ 32 : ℚ) : ℝ) = rbD2 := by unfold rbD2; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← qD2]
    exact hΘ
  · rw [hzlo]
    exact hP
  · rw [hzhi]
    intro r hr
    obtain ⟨hok1, hpcs1⟩ := hok negChunk (by simp)
    have hDch : ((zhi : ℚ) : ℝ) ∈ Icc (negChunk.Da : ℝ) negChunk.Db :=
      ⟨by exact_mod_cast hnz.1, by exact_mod_cast hnz.2⟩
    exact slope_neg_dchunk tab hs c hc negChunk hok1 hpcs1 hneg hbox hsb d hd hdb R hDch hr
  · rw [hzlo, hzhi]
    intro D hD
    have hD0 : 0 < D := hz0.trans_le hD.1
    obtain ⟨h38, h35, hy⟩ := hL D hD
    refine ⟨⟨?_, ?_⟩, h38, h35, hy⟩
    · have h1 : 4 * ((c.lΦ : ℝ) / 2 ^ 60 - 0.002) * (zlo : ℝ) / 27 ≤
          4 * dressedCoastSigma ψ₀ d R.sv (R.x R.sv) * D / 27 := by
        have := mul_le_mul hσlo hD.1 hz0.le hσ0
        linarith only [this]
      exact hb1.trans h1
    · have h1 : 4 * dressedCoastSigma ψ₀ d R.sv (R.x R.sv) * D / 27 ≤
          4 * (((c.hΦ : ℝ) / 2 ^ 60 + 0.002) * ((ThiM : ℝ) / 2 ^ 60)) * (zhi : ℝ) / 27 := by
        have := mul_le_mul hσhi hD.2 hD0.le (hσ0.trans hσhi)
        linarith only [this]
      exact h1.trans hb2

end BoussinesqBlowup.Num
