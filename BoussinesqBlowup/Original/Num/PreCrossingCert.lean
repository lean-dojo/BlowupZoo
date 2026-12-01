/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Check
public import BoussinesqBlowup.Original.Num.FlatStepLookup
public import BoussinesqBlowup.Original.Num.PreCrossing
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
import Mathlib.Tactic.ENatToNat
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The pre-crossing certificates

The fields and readings of the undressed pre-crossing certificates. Phase A follows `C` and `Φ` on
`[0, 1/2]` (`preFieldA`) and phase B follows `C`, `Φ` and `r = V / Θ` from `1/2` to past the
crossing (`preFieldB`). The parameter is `e = ψ₀²` and the auxiliaries `S = sin (ψ₀ p) / ψ₀` and
`K = cos (ψ₀ p)` come from `preAux`, which reads the smooth step from the table and applies the
Taylor bounds of chapter 06 of the book (`preAux_sound`).

`supHi` and `infLo` read bounds for one unknown over a time range off a chain of pieces, and
`supHi_infLo_sound` proves them. `initBOK` checks that phase B starts in a box containing what phase
A and `preRun_half` allow, and `preRowsOK` reads the crossing clause and W6 off phase B.
-/

public section

noncomputable section
open Real Set

namespace BoussinesqBlowup.Num
open ReducedSystem

/-- The phase B field in `(C, Φ, r)` with parameter `e = ψ₀²` and auxiliaries `S`, `K`: `C' = Φ`,
`Φ' = S`, `r' = K - C S - r² / (e + C²)`. -/
@[expose] def preRhsB : Fin 3 → Expr := fun i ↦
  [Expr.var 1, Expr.var 4,
   Expr.sub (Expr.sub (Expr.var 5) (Expr.mul (Expr.var 0) (Expr.var 4)))
     (Expr.div (Expr.sqr (Expr.var 2)) (Expr.add (Expr.var 3) (Expr.sqr (Expr.var 0))))].getD
       i.val (Expr.const 0)

/-- The phase A field in `(C, Φ)`: `C' = Φ`, `Φ' = S`. -/
@[expose] def preRhsA : Fin 2 → Expr := fun i ↦ [Expr.var 1, Expr.var 3].getD i.val (Expr.const 0)

/-- Enclosures of the auxiliaries `S = sin (√e y) / √e` and `K = cos (√e y)` with `y = flatStep u`,
and of their time derivatives, over a time interval `U`, from the table lookup `tabH` and the bounds
`S ∈ y [1 - e y²/6, 1]`, `K ∈ [1 - e y²/2, 1]`. Requires a one-entry parameter box. -/
@[expose] def preAux (tab : List HCell) (U : FixedInterval) (P : Array FixedInterval) :
    Option (Array (FixedInterval × FixedInterval)) :=
  if P.size = 1 then
    let E := P.getD 0 ⟨0, 0⟩
    let H0 := tabH tab 0 U
    let H1 := tabH tab 1 U
    let one : FixedInterval := ⟨ONE, ONE⟩
    let eH2 := FixedInterval.mul E (FixedInterval.sqr H0)
    let fS := FixedInterval.hull
         (FixedInterval.sub one (FixedInterval.mul eH2 (FixedInterval.const (1 / 6)))) one
    let fK := FixedInterval.hull
         (FixedInterval.sub one (FixedInterval.mul eH2 (FixedInterval.const (1 / 2)))) one
    let Sval := FixedInterval.mul H0 fS
    let Sder := FixedInterval.mul H1 fK
    let Kval := fK
    let Kder := FixedInterval.neg (FixedInterval.mul (FixedInterval.mul E Sval) H1)
    some #[(Sval, Sder), (Kval, Kder)]
  else none

/-- The phase B field as `FieldData`: three unknowns, one parameter, two auxiliaries. -/
abbrev preFieldB (tab : List HCell) : FieldData := ⟨3, 1, 2, preRhsB, preAux tab⟩
/-- The phase A field as `FieldData`: two unknowns, one parameter, two auxiliaries. -/
abbrev preFieldA (tab : List HCell) : FieldData := ⟨2, 1, 2, preRhsA, preAux tab⟩

/-- The real auxiliaries: `sin (√e flatStep u) / √e` for `k = 0` and `cos (√e flatStep u)` for
`k = 1`. -/
@[expose] def preAuxR (u : ℝ) (e : ℝ) (k : ℕ) : ℝ :=
  if k =
    0 then
    sin (Real.sqrt e * flatStep u) /
     Real.sqrt e else if k = 1 then cos (Real.sqrt e * flatStep u) else 0
/-- The time derivatives of the real auxiliaries `preAuxR`. -/
def preAuxR' (u : ℝ) (e : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then cos (Real.sqrt e * flatStep u) * deriv flatStep u
  else if k = 1 then -e * (sin (Real.sqrt e * flatStep u) / Real.sqrt e) * deriv flatStep u else 0

/-- Soundness of `preAux` for `0 < e ≤ 1/10000` and a sound table: the intervals contain the two
real auxiliaries and their time derivatives at every time of `U`. -/
theorem preAux_sound (tab : List HCell) (hs : TableSound tab) (e : ℝ)
    (he : 0 < e ∧ e ≤ 1 / 10000) (P : Array FixedInterval)
    (hP : FixedInterval.mem e (P.getD 0 ⟨0, 0⟩)) (U : FixedInterval)
    (arr : Array (FixedInterval × FixedInterval))
    (harr : preAux tab U P = some arr)
    (u : ℝ) (hu : FixedInterval.mem u U) (k : ℕ) (hk : k < 2) :
    FixedInterval.mem (preAuxR u e k) (arr.getD k (⟨0, 0⟩, ⟨0, 0⟩)).1 ∧
    FixedInterval.mem (preAuxR' u e k) (arr.getD k (⟨0, 0⟩, ⟨0, 0⟩)).2 := by
  obtain ⟨h0, _⟩ := flatRealizedControl_smooth_step_aux u
  have hψ : 0 < Real.sqrt e := Real.sqrt_pos.mpr he.1
  have h2 : Real.sqrt e ^ 2 = e := Real.sq_sqrt he.1.le
  obtain ⟨hS1, -, hK1, -⟩ := preTimeInputs_enclosure hψ u
  rw [h2] at hS1 hK1
  have hSH : sin (Real.sqrt e * flatStep u) / Real.sqrt e ≤ flatStep u := by
    rw [div_le_iff₀ hψ]
    calc sin (Real.sqrt e * flatStep u) ≤
          Real.sqrt e * flatStep u := Real.sin_le (mul_nonneg hψ.le h0)
      _ = flatStep u * Real.sqrt e := mul_comm _ _
  have hK2 : cos (Real.sqrt e * flatStep u) ≤ 1 := Real.cos_le_one _
  obtain ⟨hH0, hH1, -⟩ := tabH_sound' tab hs hu
  have hone : FixedInterval.mem (1 : ℝ) ⟨ONE, ONE⟩ := by
    have h := FixedInterval.mem_exact ONE
    rwa [ONE_eq, div_self (by positivity)] at h
  have hc6 : FixedInterval.mem ((1 : ℝ) / 6) (FixedInterval.const (1 / 6)) := by
    have h := FixedInterval.mem_const (1 / 6)
    push_cast at h
    exact h
  have hc2 : FixedInterval.mem ((1 : ℝ) / 2) (FixedInterval.const (1 / 2)) := by
    have h := FixedInterval.mem_const (1 / 2)
    push_cast at h
    exact h
  have heH2 := FixedInterval.mem_mul hP (FixedInterval.mem_sqr hH0)
  have hgS := FixedInterval.mem_sub hone (FixedInterval.mem_mul heH2 hc6)
  have hgK := FixedInterval.mem_sub hone (FixedInterval.mem_mul heH2 hc2)
  have hKmem := FixedInterval.mem_hull_of_between hgK hone
    ((min_le_left _ _).trans (by linarith [hK1])) (hK2.trans (le_max_right _ _))
  have hSmem : FixedInterval.mem (sin (Real.sqrt e * flatStep u) / Real.sqrt e)
      (FixedInterval.mul (tabH tab 0 U)
        (FixedInterval.hull (FixedInterval.sub ⟨ONE, ONE⟩
          (FixedInterval.mul (FixedInterval.mul (P.getD 0 ⟨0, 0⟩)
        (FixedInterval.sqr (tabH tab 0 U))) (FixedInterval.const (1 / 6)))) ⟨ONE, ONE⟩)) := by
    rcases eq_or_lt_of_le h0 with hH | hH
    · have hf := FixedInterval.mem_mul hH0
          (FixedInterval.mem_hull_right
            (FixedInterval.sub ⟨ONE, ONE⟩ (FixedInterval.mul (FixedInterval.mul (P.getD 0 ⟨0, 0⟩)
        (FixedInterval.sqr (tabH tab 0 U))) (FixedInterval.const (1 / 6)))) hone)
      have hS0 : sin (Real.sqrt e * flatStep u) / Real.sqrt e = flatStep u * 1 := by
        rw [← hH]
        simp
      rw [hS0]
      exact hf
    · have hf1 : 1 - e * flatStep u ^ 2 * (1 / 6) ≤ sin (Real.sqrt e * flatStep u) / Real.sqrt e /
          flatStep u := by
        rw [le_div_iff₀ hH]
        linarith [hS1]
      have hf2 : sin (Real.sqrt e * flatStep u) / Real.sqrt e / flatStep u ≤ 1 := by
        rw [div_le_iff₀ hH]
        linarith [hSH]
      have hf := FixedInterval.mem_mul hH0 (FixedInterval.mem_hull_of_between hgS hone
        ((min_le_left _ _).trans hf1) (hf2.trans (le_max_right _ _)))
      have hS0 : flatStep u * (sin (Real.sqrt e * flatStep u) / Real.sqrt e / flatStep u)
          = sin (Real.sqrt e * flatStep u) / Real.sqrt e := by
        field_simp
      rw [hS0] at hf
      exact hf
  have hSder := FixedInterval.mem_mul hH1 hKmem
  rw [mul_comm (deriv flatStep u)] at hSder
  have hKder := FixedInterval.mem_neg (FixedInterval.mem_mul (FixedInterval.mem_mul hP hSmem) hH1)
  unfold preAux at harr
  split_ifs at harr with hsz
  dsimp only at harr
  obtain rfl := Option.some.inj harr
  rcases Nat.lt_or_ge k 1 with hk1 | hk1
  · obtain rfl : k = 0 := by omega
    simp only [preAuxR, preAuxR']
    exact ⟨hSmem, hSder⟩
  · obtain rfl : k = 1 := by omega
    simp only [preAuxR, preAuxR']
    refine ⟨hKmem, ?_⟩
    have hv : -e * (sin (Real.sqrt e * flatStep u) / Real.sqrt e) * deriv flatStep u
        = -(e * (sin (Real.sqrt e * flatStep u) / Real.sqrt e) * deriv flatStep u) := by ring
    rw [hv]
    exact hKder

/-- `preAuxR'` is the time derivative of `preAuxR`, for `e > 0`. -/
theorem preAuxR_hasDerivAt (e : ℝ) (he : 0 < e) (k : ℕ) (u : ℝ) :
    HasDerivAt (fun u ↦ preAuxR u e k) (preAuxR' u e k) u := by
  have hψ : 0 < Real.sqrt e := Real.sqrt_pos.mpr he
  obtain ⟨hS, hK⟩ := preTimeInputs_hasDerivAt hψ u
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k
    · simp only [preAuxR, preAuxR']
      exact hS
    · have h2 : Real.sqrt e ^ 2 = e := Real.sq_sqrt he.le
      rw [h2] at hK
      simp only [preAuxR, preAuxR']
      exact hK
  · have h0 : k ≠ 0 := by omega
    have h1 : k ≠ 1 := by omega
    have hf : (fun u ↦ preAuxR u e k) = fun _ ↦ (0 : ℝ) := by
      funext v
      simp [preAuxR, h0, h1]
    have hd : preAuxR' u e k = 0 := by simp [preAuxR', h0, h1]
    rw [hf, hd]
    exact hasDerivAt_const u 0

/-- The real meaning of the phase B field, with parameter condition `0 < e ≤ 1/10000`. -/
@[expose] def preSemB (tab : List HCell) (hs : TableSound tab) : FieldSem (preFieldB tab) where
  pOK p := 0 < p 0 ∧ p 0 ≤ 1 / 10000
  auxR u p k := preAuxR u (p 0) k.val
  auxR' u p k := preAuxR' u (p 0) k.val
  aux_hasDeriv p hp k u := preAuxR_hasDerivAt (p 0) hp.1 k.val u
  aux_sound p P hp hP U arr harr u hu k :=
    preAux_sound tab hs (p 0) hp P (hP 0) U arr harr u hu k.val k.isLt

/-- The real meaning of the phase A field, with parameter condition `0 < e ≤ 1/10000`. -/
@[expose] def preSemA (tab : List HCell) (hs : TableSound tab) : FieldSem (preFieldA tab) where
  pOK p := 0 < p 0 ∧ p 0 ≤ 1 / 10000
  auxR u p k := preAuxR u (p 0) k.val
  auxR' u p k := preAuxR' u (p 0) k.val
  aux_hasDeriv p hp k u := preAuxR_hasDerivAt (p 0) hp.1 k.val u
  aux_sound p P hp hP U arr harr u hu k :=
    preAux_sound tab hs (p 0) hp P (hP 0) U arr harr u hu k.val k.isLt

/-- The phase B unknowns of a run: `C`, `Φ` and `r = V / Θ`. -/
@[expose]
def xB {ψ₀ c₀ Θ₀ w : ℝ} (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl Dressing.trivial) :
    Fin 3 → ℝ → ℝ :=
  fun i s ↦ [ (R.x s).C, (R.x s).Φ, (R.x s).V / (R.x s).Θ ].getD i.val 0
/-- The phase A unknowns of a run: `C` and `Φ`. -/
@[expose]
def xA {ψ₀ c₀ Θ₀ w : ℝ} (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl Dressing.trivial) :
    Fin 2 → ℝ → ℝ :=
  fun i s ↦ [ (R.x s).C, (R.x s).Φ ].getD i.val 0

/-- An undressed pre-crossing run solves the phase B field on `(0, s_v)` with `e = ψ₀²`. -/
theorem preRun_solvesB (tab : List HCell) (hs : TableSound tab) {ψ₀ c₀ Θ₀ w : ℝ}
    (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl Dressing.trivial) :
    (∀ i, ContinuousOn (xB R i) (Icc 0 R.sv)) ∧
    (∀ i, ∀ s ∈ Ioo 0 R.sv, HasDerivAt (xB R i)
      ((preSemB tab hs).rhsR i s (fun j ↦ xB R j s) (fun _ ↦ ψ₀ ^ 2)) s) := by
  obtain ⟨hB, hΘ₀⟩ := hbox
  have hψ := hB.ψ₀_pos
  have hsq : Real.sqrt (ψ₀ ^ 2) = ψ₀ := Real.sqrt_sq hψ.le
  obtain ⟨hCc, hΦc, hrc, hCd, hΦd, hrd, -⟩ := preRun_components ⟨hB, hΘ₀⟩ R
  constructor
  · intro i
    fin_cases i
    · exact hCc
    · exact hΦc
    · exact hrc
  · intro i s hs
    fin_cases i
    · refine (hCd s hs).congr_deriv ?_
      simp [FieldSem.rhsR, FieldSem.env, preRhsB, evalR, xB]
    · refine (hΦd s hs).congr_deriv ?_
      simp [FieldSem.rhsR, FieldSem.env, preRhsB, evalR, xB, preSemB, preAuxR, hsq]
    · refine (hrd s hs).congr_deriv ?_
      simp [FieldSem.rhsR, FieldSem.env, preRhsB, evalR, xB, preSemB, preAuxR, hsq, mul_div_assoc]

/-- An undressed pre-crossing run solves the phase A field on `(0, s_v)` with `e = ψ₀²`. -/
theorem preRun_solvesA (tab : List HCell) (hs : TableSound tab) {ψ₀ c₀ Θ₀ w : ℝ}
    (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl Dressing.trivial) :
    (∀ i, ContinuousOn (xA R i) (Icc 0 R.sv)) ∧
    (∀ i, ∀ s ∈ Ioo 0 R.sv, HasDerivAt (xA R i)
      ((preSemA tab hs).rhsR i s (fun j ↦ xA R j s) (fun _ ↦ ψ₀ ^ 2)) s) := by
  obtain ⟨hB, hΘ₀⟩ := hbox
  have hsq : Real.sqrt (ψ₀ ^ 2) = ψ₀ := Real.sqrt_sq hB.ψ₀_pos.le
  obtain ⟨hCc, hΦc, -, hCd, hΦd, -⟩ := preRun_components ⟨hB, hΘ₀⟩ R
  refine ⟨fun i ↦ ?_, fun i s hs ↦ ?_⟩
  · fin_cases i
    · exact hCc
    · exact hΦc
  · fin_cases i
    · refine (hCd s hs).congr_deriv ?_
      simp [FieldSem.rhsR, FieldSem.env, preRhsA, evalR, xA]
    · refine (hΦd s hs).congr_deriv ?_
      simp [FieldSem.rhsR, FieldSem.env, preRhsA, evalR, xA, preSemA, preAuxR, hsq]

/-- The first piece of a list whose time interval contains `s`. -/
@[expose] def pieceAt (pcs : List PieceCert) (s : ℝ) : Option PieceCert :=
  pcs.find? fun pc ↦ decide (((pc.u0 : ℤ) : ℝ) / 2 ^ 60 ≤ s ∧
    s ≤ ((pc.u0 + pc.len : ℤ) : ℝ) / 2 ^ 60)

/-- The lower wall of unknown `i` at time `s` from the piece containing `s`, or `0` if there is
none. -/
@[expose] def tubeLo (pcs : List PieceCert) (i : ℕ) (s : ℝ) : ℝ :=
  match pieceAt pcs s with | some pc => pc.loR i s | none => 0
/-- The upper wall of unknown `i` at time `s` from the piece containing `s`, or `0` if there is
none. -/
@[expose] def tubeHi (pcs : List PieceCert) (i : ℕ) (s : ℝ) : ℝ :=
  match pieceAt pcs s with | some pc => pc.hiR i s | none => 0

/-- A trajectory in the tube of a list of pieces lies between `tubeLo` and `tubeHi` at any time some
piece covers. -/
theorem tube_bounds_of_InTube {n : ℕ} (pcs : List PieceCert) (x : Fin n → ℝ → ℝ) (s : ℝ)
    (h : InTube n pcs x s)
    (hcov : (pieceAt pcs s).isSome) (i : Fin n) : tubeLo pcs i s ≤ x i s ∧
    x i s ≤ tubeHi pcs i s := by
  cases hp : pieceAt pcs s with
  | none => simp [hp] at hcov
  | some pc =>
    have hfind : pcs.find? (fun pc ↦ decide (((pc.u0 : ℤ) : ℝ) / 2 ^ 60 ≤ s ∧
        s ≤ ((pc.u0 + pc.len : ℤ) : ℝ) / 2 ^ 60)) = some pc := hp
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [decide_eq_true_eq] at hpred
    have hb := h pc hmem hpred.1 hpred.2 i
    simp only [tubeLo, tubeHi, hp]
    exact hb

/-- The cuts of a piece start at `0`, increase strictly and end at its positive length. -/
@[expose] def cutsOK (pc : PieceCert) : Bool :=
  match pc.cuts with
  | [] => false
  | c0 :: cs => decide (c0 = 0) && decide (0 < pc.len) && go c0 cs
where
  /-- Checks that the remaining cuts increase strictly and end at the piece's length. -/
  go : ℤ → List ℤ → Bool
  | c, [] => decide (c = pc.len)
  | c, c' :: cs => decide (c < c') && go c' cs

/-- The largest upper end of a wall polynomial's enclosure over the leaves of one piece that meet
the local time range `[a, b]`, folded into an accumulator. -/
@[expose] def supHiLeaves (p : IPoly) (a b : ℤ) : List ℤ → Option ℤ → Option ℤ
  | c :: c' :: cs, acc =>
    let t1 := max a c
    let t2 := min b c'
    let acc' :=
      if t1 ≤ t2 then
        let T : FixedInterval := ⟨t1, t2⟩
        let M : FixedInterval := ⟨(t1 + t2) / 2, -((-(t1 + t2)) / 2)⟩
        let R : FixedInterval := let r : ℤ := -((-(t2 - t1)) / 2); ⟨-r, r⟩
        let v := (p.encl T M R).r0.hi
        some (match acc with | none => v | some w => max w v)
      else acc
    supHiLeaves p a b (c' :: cs) acc'
  | _, acc => acc
/-- The smallest lower end of a wall polynomial's enclosure over the leaves of one piece that meet
the local time range `[a, b]`, folded into an accumulator. -/
@[expose] def infLoLeaves (p : IPoly) (a b : ℤ) : List ℤ → Option ℤ → Option ℤ
  | c :: c' :: cs, acc =>
    let t1 := max a c
    let t2 := min b c'
    let acc' :=
      if t1 ≤ t2 then
        let T : FixedInterval := ⟨t1, t2⟩
        let M : FixedInterval := ⟨(t1 + t2) / 2, -((-(t1 + t2)) / 2)⟩
        let R : FixedInterval := let r : ℤ := -((-(t2 - t1)) / 2); ⟨-r, r⟩
        let v := (p.encl T M R).r0.lo
        some (match acc with | none => v | some w => min w v)
      else acc
    infLoLeaves p a b (c' :: cs) acc'
  | _, acc => acc

/-- An upper bound for the upper wall of unknown `i` over the time range `[a, b]`, read from every
leaf of every piece that meets it. -/
@[expose] def supHi (pcs : List PieceCert) (i : ℕ) (a b : ℤ) : Option ℤ :=
  pcs.foldl (fun acc pc ↦ supHiLeaves (pc.hi.getD i []) (a - pc.u0) (b - pc.u0) pc.cuts acc) none
/-- A lower bound for the lower wall of unknown `i` over the time range `[a, b]`, read from every
leaf of every piece that meets it. -/
@[expose] def infLo (pcs : List PieceCert) (i : ℕ) (a b : ℤ) : Option ℤ :=
  pcs.foldl (fun acc pc ↦ infLoLeaves (pc.lo.getD i []) (a - pc.u0) (b - pc.u0) pc.cuts acc) none

/-- A list of pieces covers `[a, b]`: the first starts at or before `a`, each starts where the last
ends, every piece has valid cuts, and the last ends at or after `b`. -/
@[expose] def covers (pcs : List PieceCert) (a b : ℤ) : Bool :=
  match pcs with
  | [] => false
  | pc :: rest => decide (pc.u0 ≤ a) && cutsOK pc && go pc rest
where
  /-- Checks that each piece starts where the previous one ends with valid cuts and that the last
  ends at or after `b`. -/
  go : PieceCert → List PieceCert → Bool
  | pc, [] => decide (b ≤ pc.u0 + pc.len)
  | pc, pc' :: rest => decide (pc'.u0 = pc.u0 + pc.len) && cutsOK pc' && go pc' rest

/-- `supHiLeaves` never lowers an accumulator. -/
private theorem supHi_infLo_sound_aux_supMono (p : IPoly) (a b : ℤ) :
    ∀ (cs : List ℤ) (acc : Option ℤ) (w : ℤ), (∃ w0, acc = some w0 ∧ w ≤ w0) →
      ∃ w', supHiLeaves p a b cs acc = some w' ∧ w ≤ w' := by
  intro cs
  induction cs with
  | nil =>
    intro acc w hacc
    obtain ⟨w0, rfl, hw⟩ := hacc
    exact ⟨w0, supHiLeaves.eq_2 p a b [] (some w0) (fun c c' cs h ↦ by simp at h), hw⟩
  | cons c tl ih =>
    intro acc w hacc
    obtain ⟨w0, rfl, hw⟩ := hacc
    cases tl with
    | nil => exact ⟨w0, supHiLeaves.eq_2 p a b [c] (some w0) (fun c0 c' cs h ↦ by simp at h), hw⟩
    | cons c' rest =>
      rw [supHiLeaves.eq_1]
      by_cases hle : max a c ≤ min b c'
      · simp only [ite_eq_left hle]
        refine ih _ _ ⟨_, rfl, ?_⟩
        exact hw.trans (le_max_left _ _)
      · simp only [ite_eq_right hle]
        exact ih _ _ ⟨_, rfl, hw⟩

/-- `supHiLeaves` is at least the enclosure's upper end on any leaf that meets `[a, b]`. -/
private theorem supHi_infLo_sound_aux_supLeaf (p : IPoly) (a b c1 c2 : ℤ) (post : List ℤ)
    (hle : max a c1 ≤ min b c2) :
    ∀ (pre : List ℤ) (acc : Option ℤ), ∃ w',
      supHiLeaves p a b (pre ++ c1 :: c2 :: post) acc = some w' ∧
      (p.encl ⟨max a c1, min b c2⟩ ⟨(max a c1 + min b c2) / 2, -((-(max a c1 + min b c2)) / 2)⟩
        ⟨-(-((-(min b c2 - max a c1)) / 2)), -((-(min b c2 - max a c1)) / 2)⟩).r0.hi ≤ w' := by
  intro pre
  induction pre with
  | nil =>
    intro acc
    rw [List.nil_append, supHiLeaves.eq_1]
    simp only [ite_eq_left hle]
    refine supHi_infLo_sound_aux_supMono p a b _ _ _ ⟨_, rfl, ?_⟩
    cases acc with
    | none => dsimp only; exact le_rfl
    | some w0 => dsimp only; exact le_max_right _ _
  | cons d pre' ih =>
    intro acc
    cases pre' with
    | nil =>
      rw [List.cons_append, List.nil_append, supHiLeaves.eq_1]
      exact ih _
    | cons e pre'' =>
      rw [List.cons_append, List.cons_append, supHiLeaves.eq_1]
      exact ih _

/-- Folding `supHiLeaves` over pieces never lowers an accumulator. -/
private theorem supHi_infLo_sound_aux_supFold (i : ℕ) (a b : ℤ) :
    ∀ (l : List PieceCert) (acc : Option ℤ) (w : ℤ), (∃ w0, acc = some w0 ∧ w ≤ w0) →
      ∃ w', l.foldl (fun acc pc ↦ supHiLeaves (pc.hi.getD i []) (a - pc.u0) (b - pc.u0) pc.cuts acc)
        acc = some w' ∧
        w ≤ w' := by
  intro l
  induction l with
  | nil => intro acc w hacc; obtain ⟨w0, rfl, hw⟩ := hacc; exact ⟨w0, rfl, hw⟩
  | cons pc l ih =>
    intro acc w hacc
    rw [List.foldl_cons]
    exact ih _ _ (supHi_infLo_sound_aux_supMono _ _ _ _ _ _ hacc)

/-- `infLoLeaves` never raises an accumulator. -/
private theorem supHi_infLo_sound_aux_infMono (p : IPoly) (a b : ℤ) :
    ∀ (cs : List ℤ) (acc : Option ℤ) (w : ℤ), (∃ w0, acc = some w0 ∧ w0 ≤ w) →
      ∃ w', infLoLeaves p a b cs acc = some w' ∧ w' ≤ w := by
  intro cs
  induction cs with
  | nil =>
    intro acc w hacc
    obtain ⟨w0, rfl, hw⟩ := hacc
    exact ⟨w0, infLoLeaves.eq_2 p a b [] (some w0) (fun c c' cs h ↦ by simp at h), hw⟩
  | cons c tl ih =>
    intro acc w hacc
    obtain ⟨w0, rfl, hw⟩ := hacc
    cases tl with
    | nil => exact ⟨w0, infLoLeaves.eq_2 p a b [c] (some w0) (fun c0 c' cs h ↦ by simp at h), hw⟩
    | cons c' rest =>
      rw [infLoLeaves.eq_1]
      by_cases hle : max a c ≤ min b c'
      · simp only [ite_eq_left hle]
        refine ih _ _ ⟨_, rfl, ?_⟩
        exact (min_le_left _ _).trans hw
      · simp only [ite_eq_right hle]
        exact ih _ _ ⟨_, rfl, hw⟩

/-- `infLoLeaves` is at most the enclosure's lower end on any leaf that meets `[a, b]`. -/
private theorem supHi_infLo_sound_aux_infLeaf (p : IPoly) (a b c1 c2 : ℤ) (post : List ℤ)
    (hle : max a c1 ≤ min b c2) :
    ∀ (pre : List ℤ) (acc : Option ℤ), ∃ w',
      infLoLeaves p a b (pre ++ c1 :: c2 :: post) acc = some w' ∧
      (p.encl ⟨max a c1, min b c2⟩ ⟨(max a c1 + min b c2) / 2, -((-(max a c1 + min b c2)) / 2)⟩
        ⟨-(-((-(min b c2 - max a c1)) / 2)), -((-(min b c2 - max a c1)) / 2)⟩).r0.lo ≥ w' := by
  intro pre
  induction pre with
  | nil =>
    intro acc
    rw [List.nil_append, infLoLeaves.eq_1]
    simp only [ite_eq_left hle]
    refine supHi_infLo_sound_aux_infMono p a b _ _ _ ⟨_, rfl, ?_⟩
    cases acc with
    | none => dsimp only; exact le_rfl
    | some w0 => dsimp only; exact min_le_right _ _
  | cons d pre' ih =>
    intro acc
    cases pre' with
    | nil =>
      rw [List.cons_append, List.nil_append, infLoLeaves.eq_1]
      exact ih _
    | cons e pre'' =>
      rw [List.cons_append, List.cons_append, infLoLeaves.eq_1]
      exact ih _

/-- Folding `infLoLeaves` over pieces never raises an accumulator. -/
private theorem supHi_infLo_sound_aux_infFold (i : ℕ) (a b : ℤ) :
    ∀ (l : List PieceCert) (acc : Option ℤ) (w : ℤ), (∃ w0, acc = some w0 ∧ w0 ≤ w) →
      ∃ w', l.foldl (fun acc pc ↦ infLoLeaves (pc.lo.getD i []) (a - pc.u0) (b - pc.u0) pc.cuts acc)
        acc = some w' ∧
        w' ≤ w := by
  intro l
  induction l with
  | nil => intro acc w hacc; obtain ⟨w0, rfl, hw⟩ := hacc; exact ⟨w0, rfl, hw⟩
  | cons pc l ih =>
    intro acc w hacc
    rw [List.foldl_cons]
    exact ih _ _ (supHi_infLo_sound_aux_infMono _ _ _ _ _ _ hacc)

/-- Every piece of a list accepted by `covers.go` has valid cuts. -/
theorem supHi_infLo_sound_aux_allcuts (b : ℤ) :
    ∀ (rest : List PieceCert) (pc : PieceCert), covers.go b pc rest = true → cutsOK pc = true →
      ∀ q ∈ pc :: rest, cutsOK q = true := by
  intro rest
  induction rest with
  | nil =>
    intro pc _ hck q hq
    rw [List.mem_singleton] at hq
    rw [hq]; exact hck
  | cons pc' rest ih =>
    intro pc hgo hck q hq
    simp only [covers.go, Bool.and_eq_true, decide_eq_true_eq] at hgo
    obtain ⟨⟨_, hck'⟩, hgo'⟩ := hgo
    rcases List.mem_cons.1 hq with hq | hq
    · rw [hq]; exact hck
    · exact ih pc' hgo' hck' q hq

/-- A time between the first piece's start and `b` lies in some piece of a list accepted by
`covers.go`. -/
theorem supHi_infLo_sound_aux_exists (b : ℤ) (σ : ℝ) (hσb : σ ≤ (b : ℝ)) :
    ∀ (rest : List PieceCert) (pc : PieceCert), covers.go b pc rest = true → ((pc.u0 : ℤ) : ℝ) ≤ σ →
      ∃ q ∈ pc :: rest, ((q.u0 : ℤ) : ℝ) ≤ σ ∧ σ ≤ ((q.u0 + q.len : ℤ) : ℝ) := by
  intro rest
  induction rest with
  | nil =>
    intro pc hgo hu
    simp only [covers.go, decide_eq_true_eq] at hgo
    have hb : (b : ℝ) ≤ ((pc.u0 + pc.len : ℤ) : ℝ) := by exact_mod_cast hgo
    exact ⟨pc, List.mem_cons_self, hu, hσb.trans hb⟩
  | cons pc' rest ih =>
    intro pc hgo hu
    simp only [covers.go, Bool.and_eq_true, decide_eq_true_eq] at hgo
    obtain ⟨⟨hu', _⟩, hgo'⟩ := hgo
    by_cases hc : σ ≤ ((pc.u0 + pc.len : ℤ) : ℝ)
    · exact ⟨pc, List.mem_cons_self, hu, hc⟩
    · have hu'' : ((pc'.u0 : ℤ) : ℝ) ≤ σ := by
        rw [hu']; exact le_of_lt (lt_of_not_ge hc)
      obtain ⟨q, hq, h1, h2⟩ := ih pc' hgo' hu''
      exact ⟨q, List.mem_cons_of_mem _ hq, h1, h2⟩

/-- A local time in `[c, len]` lies between two consecutive cuts of a piece with valid cuts. -/
theorem supHi_infLo_sound_aux_leaf (pc : PieceCert) (t : ℝ) (ht : t ≤ (pc.len : ℝ)) :
    ∀ (cs : List ℤ) (c : ℤ), cutsOK.go pc c cs = true → (c : ℝ) ≤ t → cs ≠ [] →
      ∃ (pre post : List ℤ) (c1 c2 : ℤ), c :: cs = pre ++ c1 :: c2 :: post ∧ (c1 : ℝ) ≤ t ∧
      t ≤ (c2 : ℝ) := by
  intro cs
  induction cs with
  | nil => intro c _ _ h; exact absurd rfl h
  | cons c' rest ih =>
    intro c hgo hc _
    simp only [cutsOK.go, Bool.and_eq_true, decide_eq_true_eq] at hgo
    obtain ⟨_, hgo'⟩ := hgo
    by_cases htc : t ≤ (c' : ℝ)
    · exact ⟨[], rest, c, c', rfl, hc, htc⟩
    · have hc't : (c' : ℝ) ≤ t := le_of_lt (lt_of_not_ge htc)
      have hne : rest ≠ [] := by
        intro hr
        subst hr
        simp only [cutsOK.go, decide_eq_true_eq] at hgo'
        rw [hgo'] at htc
        exact htc ht
      obtain ⟨pre, post, c1, c2, heq, h1, h2⟩ := ih c' hgo' hc't hne
      exact ⟨c :: pre, post, c1, c2, by rw [List.cons_append, heq], h1, h2⟩

/-- Soundness of the readings. If the pieces cover `[a, b]` and `s` lies in `[a, b]` (scale
`2^-60`), then some piece contains `s`, `tubeHi` at `s` is at most `supHi`, and `tubeLo` at `s` is
at least `infLo`. -/
theorem supHi_infLo_sound (pcs : List PieceCert) (i : ℕ) (a b : ℤ)
    (hcov : covers pcs a b = true) (s : ℝ)
    (hs : FixedInterval.mem s ⟨a, b⟩) :
    (pieceAt pcs s).isSome ∧
    (∀ v, supHi pcs i a b = some v → tubeHi pcs i s ≤ (v : ℝ) / 2 ^ 60) ∧
    (∀ v, infLo pcs i a b = some v → (v : ℝ) / 2 ^ 60 ≤ tubeLo pcs i s) := by
  have h20 : (0 : ℝ) < 2 ^ 60 := by positivity
  obtain ⟨hsa, hsb⟩ := hs
  dsimp only at hsa hsb
  cases pcs with
  | nil => simp [covers] at hcov
  | cons pc0 rest =>
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at hcov
    obtain ⟨⟨hu0a, hck0⟩, hgo⟩ := hcov
    have hu0 : ((pc0.u0 : ℤ) : ℝ) ≤ s * 2 ^ 60 := le_trans (by exact_mod_cast hu0a) hsa
    have hall := supHi_infLo_sound_aux_allcuts b rest pc0 hgo hck0
    obtain ⟨q, hq, hq1, hq2⟩ := supHi_infLo_sound_aux_exists b (s * 2 ^ 60) hsb rest pc0 hgo hu0
    have hsome : (pieceAt (pc0 :: rest) s).isSome := by
      unfold pieceAt
      rw [List.find?_isSome]
      refine ⟨q, hq, ?_⟩
      rw [decide_eq_true_eq]
      constructor
      · rw [div_le_iff₀ h20]; exact hq1
      · rw [le_div_iff₀ h20]; exact hq2
    obtain ⟨pcS, hpS⟩ := Option.isSome_iff_exists.1 hsome
    have hfind : (pc0 :: rest).find? (fun pc ↦ decide (((pc.u0 : ℤ) : ℝ) / 2 ^ 60 ≤ s ∧
        s ≤ ((pc.u0 + pc.len : ℤ) : ℝ) / 2 ^ 60)) = some pcS := hpS
    have hmemS := List.mem_of_find?_eq_some hfind
    have hpredS := List.find?_some hfind
    simp only [decide_eq_true_eq] at hpredS
    obtain ⟨hS1, hS2⟩ := hpredS
    rw [div_le_iff₀ h20] at hS1
    rw [le_div_iff₀ h20] at hS2
    push_cast at hS2
    have hckS := hall pcS hmemS
    have hThi : tubeHi (pc0 :: rest) i s = pcS.hiR i s := by simp only [tubeHi, hpS]
    have hTlo : tubeLo (pc0 :: rest) i s = pcS.loR i s := by simp only [tubeLo, hpS]
    have et : (s - (pcS.u0 : ℝ) / 2 ^ 60) * 2 ^ 60 = s * 2 ^ 60 - (pcS.u0 : ℝ) := by field_simp
    simp only [cutsOK] at hckS
    split at hckS
    · exact absurd hckS (by simp)
    · rename_i c0 cs hcuts
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hckS
      obtain ⟨⟨hc0, hlen⟩, hgoS⟩ := hckS
      have hne : cs ≠ [] := by
        intro h; subst h
        simp only [cutsOK.go, decide_eq_true_eq] at hgoS
        omega
      have hlenR : s * 2 ^ 60 - (pcS.u0 : ℝ) ≤ (pcS.len : ℝ) := by linarith
      obtain ⟨pre, post, c1, c2, hsplit, hc1, hc2⟩ :=
        supHi_infLo_sound_aux_leaf pcS (s * 2 ^ 60 - (pcS.u0 : ℝ)) hlenR cs c0 hgoS
          (by rw [hc0]; push_cast; linarith) hne
      have ht1 : ((max (a - pcS.u0) c1 : ℤ) : ℝ) ≤ s * 2 ^ 60 - (pcS.u0 : ℝ) := by
        rw [Int.cast_max]; exact max_le (by push_cast; linarith) hc1
      have ht2 : s * 2 ^ 60 - (pcS.u0 : ℝ) ≤ ((min (b - pcS.u0) c2 : ℤ) : ℝ) := by
        rw [Int.cast_min]; exact le_min (by push_cast; linarith) hc2
      have hle : max (a - pcS.u0) c1 ≤ min (b - pcS.u0) c2 := by exact_mod_cast ht1.trans ht2
      have hτ : FixedInterval.mem (s - (pcS.u0 : ℝ) / 2 ^ 60)
          ⟨max (a - pcS.u0) c1, min (b - pcS.u0) c2⟩ := by
        refine ⟨?_, ?_⟩
        · dsimp only; rw [et]; exact ht1
        · dsimp only; rw [et]; exact ht2
      obtain ⟨hτmM, hτmT, hτR⟩ := leafOK_sound_aux_mid _ _ hτ
      have hR : (⟨-(-((-(min (b - pcS.u0) c2 - max (a - pcS.u0) c1)) / 2)),
          -((-(min (b - pcS.u0) c2 - max (a - pcS.u0) c1)) / 2)⟩ : FixedInterval).lo
          = -(⟨-(-((-(min (b - pcS.u0) c2 - max (a - pcS.u0) c1)) / 2)),
          -((-(min (b - pcS.u0) c2 - max (a - pcS.u0) c1)) / 2)⟩ : FixedInterval).hi := rfl
      have hcutsS : pcS.cuts = pre ++ c1 :: c2 :: post := by rw [hcuts, hsplit]
      obtain ⟨ppre, ppost, hps⟩ := List.append_of_mem hmemS
      refine ⟨hsome, ?_, ?_⟩
      · intro v hv
        have henc := (IPoly.encl_sound (pcS.hi.getD i []) hτ hτmT hτmM hR hτR).2.2.1
        obtain ⟨w0, hw0, hVw0⟩ :=
          supHi_infLo_sound_aux_supLeaf (pcS.hi.getD i []) (a - pcS.u0) (b - pcS.u0) c1 c2 post
          hle pre (ppre.foldl (fun acc pc ↦
            supHiLeaves (pc.hi.getD i []) (a - pc.u0) (b - pc.u0) pc.cuts acc) none)
        obtain ⟨w', hw', hVw'⟩ := supHi_infLo_sound_aux_supFold i a b ppost _ _ ⟨w0, hw0, hVw0⟩
        have hv' : supHi (pc0 :: rest) i a b = some w' := by
          unfold supHi
          rw [hps, List.foldl_append, List.foldl_cons, hcutsS]
          exact hw'
        rw [hv] at hv'
        have hvw : v = w' := Option.some.inj hv'
        subst hvw
        rw [hThi, le_div_iff₀ h20]
        have hcast : (( _ : ℤ) : ℝ) ≤ (v : ℝ) := Int.cast_le.2 hVw'
        exact henc.2.trans hcast
      · intro v hv
        have henc := (IPoly.encl_sound (pcS.lo.getD i []) hτ hτmT hτmM hR hτR).2.2.1
        obtain ⟨w0, hw0, hVw0⟩ :=
          supHi_infLo_sound_aux_infLeaf (pcS.lo.getD i []) (a - pcS.u0) (b - pcS.u0) c1 c2 post
          hle pre (ppre.foldl (fun acc pc ↦
            infLoLeaves (pc.lo.getD i []) (a - pc.u0) (b - pc.u0) pc.cuts acc) none)
        obtain ⟨w', hw', hVw'⟩ := supHi_infLo_sound_aux_infFold i a b ppost _ _ ⟨w0, hw0, hVw0⟩
        have hv' : infLo (pc0 :: rest) i a b = some w' := by
          unfold infLo
          rw [hps, List.foldl_append, List.foldl_cons, hcutsS]
          exact hw'
        rw [hv] at hv'
        have hvw : v = w' := Option.some.inj hv'
        subst hvw
        rw [hTlo, div_le_iff₀ h20]
        have hcast : (v : ℝ) ≤ (( _ : ℤ) : ℝ) := Int.cast_le.2 hVw'
        exact hcast.trans henc.1

/-- The first piece of a list starts at `u`. -/
@[expose] def headIs (pcs : List PieceCert) (u : ℤ) : Bool :=
  match pcs with
  | [] => false
  | pc :: _ => decide (pc.u0 = u)

/-- Phase B starts in a box that contains phase A's walls at `1/2` for `C` and `Φ`, and
`[0, 0.0732]` for `r`, the range `preRun_half` proves. -/
@[expose] def initBOK (A : List PieceCert) (initB : Array FixedInterval) : Bool :=
  let half : ℤ := ONE / 2
  decide (initB.size = 3) &&
  (match infLo A 0 half half, supHi A 0 half half, infLo A 1 half half, supHi A 1 half half with
   | some lC, some hC, some lΦ, some hΦ =>
     decide ((initB.getD 0 ⟨0,0⟩).lo ≤ lC ∧ hC ≤ (initB.getD 0 ⟨0,0⟩).hi ∧
             (initB.getD 1 ⟨0,0⟩).lo ≤ lΦ ∧ hΦ ≤ (initB.getD 1 ⟨0,0⟩).hi ∧
             (initB.getD 2 ⟨0,0⟩).lo ≤ 0 ∧ (FixedInterval.const 0.0732).hi ≤
               (initB.getD 2 ⟨0,0⟩).hi)
   | _, _, _, _ => false)

/-- The reading of the crossing clause and W6 off the two phases. Phase A starts at `0` and covers
`[0, 1/2]`, phase B starts at `1/2` and covers `[1/2, sHi]`, `1 ≤ sLo ≤ sHi`, the upper wall of `C`
times `Thi` stays below `1` on `[1, sLo]`, the lower wall of `C` is at least `1` at `sHi`,
`[sLo, sHi] ⊆ [1.90026, 1.90748]`, the walls of `Φ` and `r` on `[sLo, sHi]` meet the window ranges
for `σ` and `r(s_v)`, and the upper wall of `r` on `[1/2, sHi]` is at most `0.32`. -/
@[expose] def preRowsOK (A B : List PieceCert) (sLo sHi Thi : ℤ) : Bool :=
  let half : ℤ := ONE / 2
  let c (q : ℚ) : FixedInterval := FixedInterval.const q
  headIs A 0 && covers A 0 half && headIs B half && covers B half sHi &&
    decide (ONE ≤ sLo ∧ sLo ≤ sHi) &&
  (match supHi B 0 ONE sLo, infLo B 0 sHi sHi, infLo B 1 sLo sHi, supHi B 1 sLo sHi,
    infLo B 2 sLo sHi, supHi B 2 sLo sHi,
         supHi B 2 half sHi with
   | some hC, some lC, some lΦ, some hΦ, some lr, some hr, some hr6 =>
     decide (hC * Thi < ONE * ONE) && decide (ONE * ONE ≤ lC * ONE) &&
     decide ((c 1.90026).hi ≤ sLo ∧ sHi ≤ (c 1.90748).lo) &&
     decide ((c 1.40024).hi ≤ lΦ ∧ hΦ * Thi ≤ (c 1.40752).lo * ONE) &&
     decide ((c 0.29240).hi ≤ lr ∧ hr ≤ (c 0.29652).lo) &&
     decide (hr6 ≤ (c 0.32).lo)
   | _, _, _, _, _, _, _ => false)

/-- The certified upper bound `1 + 1/30000 + 1.4 × 10⁻⁹` for `tan ψ₀ / ψ₀` (scale `2^-60`). -/
@[expose] def ThiM : ℤ := (FixedInterval.const (1 + 1 / 30000 + 14 / 10000000000)).hi

/-- `covers.go` still holds for a smaller end point. -/
private theorem pre_rows_of_cert_go_mono_aux {b b' : ℤ} (hb : b' ≤ b) :
    ∀ (rest : List PieceCert) (pc : PieceCert), covers.go b pc rest = true →
    covers.go b' pc rest = true := by
  intro rest
  induction rest with
  | nil =>
    intro pc h
    simp only [covers.go, decide_eq_true_eq] at h ⊢
    exact hb.trans h
  | cons pc' rest ih =>
    intro pc h
    simp only [covers.go, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨⟨h.1.1, h.1.2⟩, ih pc' h.2⟩

/-- Covering `[a, b]` implies covering any `[a', b']` inside it. -/
theorem pre_rows_of_cert_covers_mono_aux {pcs : List PieceCert} {a b a' b' : ℤ}
    (ha : a ≤ a') (hb : b' ≤ b)
    (h : covers pcs a b = true) : covers pcs a' b' = true := by
  cases pcs with
  | nil => simp [covers] at h
  | cons pc rest =>
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨⟨h.1.1.trans ha, h.1.2⟩, pre_rows_of_cert_go_mono_aux hb rest pc h.2⟩

/-- `headIs pcs u` says the first piece starts at `u`. -/
theorem pre_rows_of_cert_head_aux {pcs : List PieceCert} {u : ℤ} (h : headIs pcs u = true) :
    ∀ pc, pcs.head? = some pc → pc.u0 = u := by
  cases pcs with
  | nil => simp [headIs] at h
  | cons pc rest =>
    simp only [headIs, decide_eq_true_eq] at h
    intro pc' hpc'
    simp only [List.head?_cons, Option.some.injEq] at hpc'
    rw [← hpc']; exact h

/-- `FixedInterval.const q` brackets `q * 2^60`. -/
theorem pre_rows_of_cert_const_aux (q : ℚ) :
    (((FixedInterval.const q).lo : ℤ) : ℝ) ≤ ((q : ℚ) : ℝ) * 2 ^ 60 ∧ ((q : ℚ) : ℝ) * 2 ^ 60 ≤
      (((FixedInterval.const q).hi : ℤ) : ℝ) :=
  FixedInterval.mem_const q

end BoussinesqBlowup.Num
