/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Num.Kernel
public import BoussinesqBlowup.Original.Num.FlatStepTable
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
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
# Reading the smooth step from the table

`tabH tab j Y` encloses the `j`-th derivative of the smooth step (`j = 0, 1, 2`) over an interval
`Y` of arguments, from a sound table. For the value it uses that `flatStep` increases and reads the
two end cells. For the derivatives it takes the hull of every cell that `Y` meets, or a crude global
bound when `Y` meets more than `maxCells` cells. `tabH_sound` and `tabH_sound'` prove the
enclosures, and the auxiliaries of every pre-crossing and over-tilt field are built on them.
-/

public section

open Real Set

namespace BoussinesqBlowup.Num

open BoussinesqBlowup.Lit

/-- `flatStep` and its first and second derivatives, indexed by `j = 0, 1, 2`. -/
noncomputable def flatDer (j : Fin 3) (y : ℝ) : ℝ :=
  match j.val with
  | 0 => flatStep y
  | 1 => deriv flatStep y
  | _ => iteratedDeriv 2 flatStep y

/-- The polynomial of a cell for derivative `j`. -/
@[expose] def HCell.pj (c : HCell) (j : Fin 3) : List ℤ :=
  match j.val with
  | 0 => c.p0
  | 1 => c.p1
  | _ => c.p2

/-- The error radius of a cell for derivative `j`. -/
@[expose] def HCell.ej (c : HCell) (j : Fin 3) : ℕ :=
  match j.val with
  | 0 => c.e0
  | 1 => c.e1
  | _ => c.e2

/-- The width of one table cell on the scale `2^-60`, `2^53 = 2^60 / 128`. -/
@[expose] def CW : ℤ := 9007199254740992

/-- The largest number of cells a derivative lookup scans before it falls back to `crudeH`. -/
@[expose] def maxCells : ℕ := 32

/-- Clamps a fixed-point argument to `[0, 1]`. -/
@[expose] def clampM (m : ℤ) : ℤ := imax 0 (imin m ONE)

/-- The table cell that contains a fixed-point argument in `[0, 1]`, the last cell for `1`. -/
@[expose] def cellOf (m : ℤ) : ℕ := min (m / CW).toNat 127

/-- Interval Horner evaluation of an integer polynomial at an interval of local times. -/
@[expose] def hornerDI (T : FixedInterval) : List ℤ → FixedInterval
  | [] => ⟨0, 0⟩
  | n :: ns =>
      forceDI (hornerDI T ns) fun r ↦
       FixedInterval.add (FixedInterval.ofMant n) (FixedInterval.mul T r)

/-- Encloses derivative `j` of the smooth step on the part of cell `k` that meets `[lo, hi]`: the
cell polynomial over that part, widened by the cell's radius. -/
@[expose] def evalCell (tab : List HCell) (j : Fin 3) (k : ℕ) (lo hi : ℤ) : FixedInterval :=
  let c := tab.getD k HCell.dflt
  let b : ℤ := (k : ℤ) * CW
  forceDI (hornerDI ⟨imax lo b - b, imin hi (b + CW) - b⟩ (c.pj j)) fun r ↦
    ⟨r.lo - (c.ej j : ℤ), r.hi + (c.ej j : ℤ)⟩

/-- The hull of `evalCell` over `fuel` consecutive cells starting at `k`, reading cells by index. -/
def scanCells (tab : List HCell) (j : Fin 3) (lo hi : ℤ) : ℕ → ℕ → FixedInterval → FixedInterval
  | 0, _, acc => acc
  | fuel + 1, k, acc =>
      forceDI (FixedInterval.hull acc (evalCell tab j k lo hi)) fun acc' ↦
       scanCells tab j lo hi fuel (k + 1) acc'

/-- Global bounds for the smooth step and its derivatives: the value in `[0, 1]`, the slope in
`[0, 3]`, the second derivative in `[-12, 12]`. -/
@[expose] def crudeH (j : Fin 3) : FixedInterval :=
  match j.val with
  | 0 => ⟨0, ONE⟩
  | 1 => ⟨0, 3458764513820540928⟩
  | _ => ⟨-13835058055282163712, 13835058055282163712⟩

/-- `evalCell` for a cell that lies wholly inside the argument interval. -/
@[expose] def evalCellFull (c : HCell) (j : Fin 3) : FixedInterval :=
  forceDI (hornerDI ⟨0, CW⟩ (c.pj j)) fun r ↦ ⟨r.lo - (c.ej j : ℤ), r.hi + (c.ej j : ℤ)⟩

/-- `evalCell` for a given cell and its left end `b`, without looking the cell up. -/
@[expose] def evalCellAt (c : HCell) (j : Fin 3) (b lo hi : ℤ) : FixedInterval :=
  forceDI (hornerDI ⟨imax lo b - b, imin hi (b + CW) - b⟩ (c.pj j)) fun r ↦
    ⟨r.lo - (c.ej j : ℤ), r.hi + (c.ej j : ℤ)⟩

/-- The hull of the cell enclosures along a list of cells, walking the list instead of indexing the
table. Computes the same as `scanCells` (`scanCellsL_eq`) and is cheaper for the kernel. -/
@[expose]
def scanCellsL (j : Fin 3) (lo hi : ℤ) : List HCell → ℕ → ℤ → FixedInterval → FixedInterval
  | _, 0, _, acc => acc
  | [], fuel + 1, b, acc =>
    forceDI (FixedInterval.hull acc (evalCellAt HCell.dflt j b lo hi)) fun acc' ↦
      scanCellsL j lo hi [] fuel (b + CW) acc'
  | c :: cs, fuel + 1, b, acc =>
    forceDI
        (FixedInterval.hull acc (if ible lo b && ible (b + CW) hi then
          evalCellFull c j else evalCellAt c j b lo hi))
      fun acc' ↦ scanCellsL j lo hi cs fuel (b + CW) acc'

/-- The reference lookup: end cells for the value, `crudeH` for wide arguments, otherwise
`scanCells` over the cells met. -/
private def tabHOld (tab : List HCell) (j : Fin 3) (Y : FixedInterval) : FixedInterval :=
  let lo := clampM Y.lo
  let hi := clampM Y.hi
  let k1 := cellOf lo
  let k2 := cellOf hi
  if j.val = 0 then
    forceDI (evalCell tab j k1 lo lo) fun A ↦ forceDI (evalCell tab j k2 hi hi) fun B ↦
      ⟨imax 0 A.lo, imin ONE B.hi⟩
  else if k1 + maxCells ≤ k2 then crudeH j
  else scanCells tab j lo hi (k2 - k1) (k1 + 1) (evalCell tab j k1 lo hi)

/-- The lookup the checker uses: the enclosure of derivative `j` of the smooth step over the
interval `Y`. Equal to `tabHOld` by `tabH_eq_tabHOld`. -/
@[expose] def tabH (tab : List HCell) (j : Fin 3) (Y : FixedInterval) : FixedInterval :=
  let lo := clampM Y.lo
  let hi := clampM Y.hi
  let k1 := cellOf lo
  let k2 := cellOf hi
  if j.val = 0 then
    forceDI (evalCell tab j k1 lo lo) fun A ↦ forceDI (evalCell tab j k2 hi hi) fun B ↦
      ⟨imax 0 A.lo, imin ONE B.hi⟩
  else if k1 + maxCells ≤ k2 then crudeH j
  else scanCellsL j lo hi (tab.drop (k1 + 1)) (k2 - k1) (((k1 + 1 : ℕ) : ℤ) * CW)
        (evalCell tab j k1 lo hi)

/-- `evalCellAt` at the left end of cell `k` is `evalCell` of cell `k`. -/
theorem evalCellAt_eq (tab : List HCell) (j : Fin 3) (k : ℕ) (lo hi : ℤ) :
    evalCellAt (tab.getD k HCell.dflt) j ((k : ℤ) * CW) lo hi = evalCell tab j k lo hi := by
  simp only [evalCellAt, evalCell]

/-- For a cell inside `[lo, hi]`, `evalCellFull` is `evalCell`. -/
theorem evalCellFull_eq (tab : List HCell) (j : Fin 3) (k : ℕ) (lo hi : ℤ)
    (h1 : lo ≤ (k : ℤ) * CW) (h2 : (k : ℤ) * CW + CW ≤ hi) :
    evalCellFull (tab.getD k HCell.dflt) j = evalCell tab j k lo hi := by
  have e1 : imax lo ((k : ℤ) * CW) - (k : ℤ) * CW = 0 := by
    rw [imax_eq, max_eq_right h1, sub_self]
  have e2 : imin hi ((k : ℤ) * CW + CW) - (k : ℤ) * CW = CW := by
    rw [imin_eq, min_eq_right h2, add_sub_cancel_left]
  simp only [evalCellFull, evalCell, e1, e2]

/-- Walking a list that agrees with the table from cell `k` on gives the same hull as `scanCells`.
-/
theorem scanCellsL_eq (tab : List HCell) (j : Fin 3) (lo hi : ℤ) (fuel : ℕ) :
    ∀ (L : List HCell) (k : ℕ) (acc : FixedInterval),
      (∀ i, L.getD i HCell.dflt = tab.getD (k + i) HCell.dflt) →
      scanCellsL j lo hi L fuel ((k : ℤ) * CW) acc = scanCells tab j lo hi fuel k acc := by
  induction fuel with
  | zero =>
    intro L k acc _
    cases L with
    | nil => simp only [scanCellsL, scanCells]
    | cons c cs => simp only [scanCellsL, scanCells]
  | succ fuel ih =>
    intro L k acc hL
    have hb : (k : ℤ) * CW + CW = ((k + 1 : ℕ) : ℤ) * CW := by simp only [CW]; omega
    have step : scanCells tab j lo hi (fuel + 1) k acc =
        scanCells tab j lo hi fuel (k + 1) (FixedInterval.hull acc (evalCell tab j k lo hi)) := by
      simp only [scanCells, forceDI_eq]
    rw [step]
    cases L with
    | nil =>
      have h0 : tab.getD k HCell.dflt = HCell.dflt := by
        have h := hL 0
        rw [Nat.add_zero] at h
        rw [← h]
        rfl
      have hc : evalCellAt HCell.dflt j ((k : ℤ) * CW) lo hi = evalCell tab j k lo hi := by
        rw [← h0]
        exact evalCellAt_eq tab j k lo hi
      have hL' : ∀ i, ([] : List HCell).getD i HCell.dflt = tab.getD (k + 1 + i) HCell.dflt := by
        intro i
        have h := hL (i + 1)
        rw [show k + (i + 1) = k + 1 + i by omega] at h
        rw [← h]
        rfl
      simp only [scanCellsL, forceDI_eq]
      rw [hc, hb]
      exact ih [] (k + 1) _ hL'
    | cons c cs =>
      have h0 : c = tab.getD k HCell.dflt := by
        have h := hL 0
        rw [Nat.add_zero] at h
        rw [← h]
        rfl
      have hL' : ∀ i, cs.getD i HCell.dflt = tab.getD (k + 1 + i) HCell.dflt := by
        intro i
        have h := hL (i + 1)
        rw [show k + (i + 1) = k + 1 + i by omega] at h
        rw [← h]
        rfl
      have hc : (if ible lo ((k : ℤ) * CW) && ible ((k : ℤ) * CW + CW) hi then evalCellFull c j
          else evalCellAt c j ((k : ℤ) * CW) lo hi) = evalCell tab j k lo hi := by
        rw [h0]
        split
        · rename_i hg
          rw [ible_eq, ible_eq, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hg
          exact evalCellFull_eq tab j k lo hi hg.1 hg.2
        · exact evalCellAt_eq tab j k lo hi
      simp only [scanCellsL, forceDI_eq]
      rw [hc, hb]
      exact ih cs (k + 1) _ hL'

/-- `tabH` and `tabHOld` agree. -/
private theorem tabH_eq_tabHOld (tab : List HCell) (j : Fin 3) (Y : FixedInterval) :
    tabH tab j Y = tabHOld tab j Y := by
  have hs : ∀ (k1 fuel : ℕ) (acc : FixedInterval),
      scanCellsL j (clampM Y.lo) (clampM Y.hi) (tab.drop (k1 + 1)) fuel
        (((k1 + 1 : ℕ) : ℤ) * CW) acc =
        scanCells tab j (clampM Y.lo) (clampM Y.hi) fuel (k1 + 1) acc := by
    intro k1 fuel acc
    refine scanCellsL_eq tab j (clampM Y.lo) (clampM Y.hi) fuel (tab.drop (k1 + 1)) (k1 + 1) acc ?_
    intro i
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
  simp only [tabH, tabHOld, hs]

/-- `hornerDI` is sound: for `t ∈ T`, the polynomial at `t` lies in `hornerDI T ns`. -/
theorem hornerDI_sound (T : FixedInterval) (ns : List ℤ) {t : ℝ} (ht : FixedInterval.mem t T) :
    FixedInterval.mem (pevalM ns t) (hornerDI T ns) := by
  induction ns with
  | nil =>
    change FixedInterval.mem 0 ⟨0, 0⟩
    exact FixedInterval.mem_zero
  | cons n ns ih =>
    have hn : FixedInterval.mem ((((n : ℚ) / 1152921504606846976 : ℚ)) : ℝ)
        (FixedInterval.ofMant n) := by
      have h : FixedInterval.mem ((n : ℝ) / 2 ^ 60) (FixedInterval.ofMant n) :=
        FixedInterval.mem_exact n
      convert h using 1
      push_cast
      norm_num
    change FixedInterval.mem (((((n : ℚ) / 1152921504606846976 : ℚ)) : ℝ) + t * pevalM ns t) _
    rw [hornerDI, forceDI_eq]
    exact FixedInterval.mem_add hn (FixedInterval.mem_mul ht ih)

/-- For `0 ≤ m ≤ 1` (fixed point), `cellOf m` is a cell `k < 128` with `k CW ≤ m ≤ (k + 1) CW`, and
`m` is strictly below the cell's right end unless `m = 1`. -/
theorem cellOf_spec (m : ℤ) (h0 : 0 ≤ m) (h1 : m ≤ ONE) :
    (cellOf m : ℤ) * CW ≤ m ∧ m ≤ ((cellOf m : ℤ) + 1) * CW ∧ cellOf m < 128 ∧
      (m < ONE → m < ((cellOf m : ℤ) + 1) * CW) := by
  unfold cellOf CW ONE at *
  omega

/-- `cellOf` is monotone. -/
theorem cellOf_mono {m m' : ℤ} (h : m ≤ m') : cellOf m ≤ cellOf m' := by
  unfold cellOf CW
  omega

/-- A point of `[lo, hi] ⊆ [0, 1]` lies in some cell between `cellOf lo` and `cellOf hi`. -/
theorem exists_cell {x : ℝ} {lo hi : ℤ} (h0 : 0 ≤ lo) (h1 : hi ≤ ONE)
    (hx : FixedInterval.mem x ⟨lo, hi⟩) :
    ∃ k : ℕ, cellOf lo ≤ k ∧ k ≤ cellOf hi ∧ k < 128 ∧
      ((k : ℤ) * CW : ℝ) ≤ x * 2 ^ 60 ∧ x * 2 ^ 60 ≤ (((k : ℤ) + 1) * CW : ℝ) := by
  obtain ⟨hx1, hx2⟩ := hx
  dsimp only at hx1 hx2
  have hn1 : lo ≤ ⌊x * 2 ^ 60⌋ := Int.le_floor.2 hx1
  have hn2 : ⌊x * 2 ^ 60⌋ ≤ hi := by
    have h : ((⌊x * 2 ^ 60⌋ : ℤ) : ℝ) ≤ (hi : ℝ) := (Int.floor_le _).trans hx2
    exact_mod_cast h
  have hn0 : 0 ≤ ⌊x * 2 ^ 60⌋ := h0.trans hn1
  have hnONE : ⌊x * 2 ^ 60⌋ ≤ ONE := hn2.trans h1
  obtain ⟨s1, s2, s3, s4⟩ := cellOf_spec _ hn0 hnONE
  refine ⟨cellOf ⌊x * 2 ^ 60⌋, cellOf_mono hn1, cellOf_mono hn2, s3, ?_, ?_⟩
  · have h : (((cellOf ⌊x * 2 ^ 60⌋ : ℕ) : ℤ) * CW : ℝ) ≤
        ((⌊x * 2 ^ 60⌋ : ℤ) : ℝ) := by exact_mod_cast s1
    exact h.trans (Int.floor_le _)
  · rcases lt_or_eq_of_le hnONE with hlt | heq
    · have h := s4 hlt
      have h' : ⌊x * 2 ^ 60⌋ + 1 ≤ ((cellOf ⌊x * 2 ^ 60⌋ : ℕ) : ℤ) * CW + CW := by linarith
      have h'' : (((⌊x * 2 ^ 60⌋ + 1 : ℤ)) : ℝ) ≤
          ((((cellOf ⌊x * 2 ^ 60⌋ : ℕ) : ℤ) + 1) * CW : ℤ) := by
        have := (Int.cast_le (R := ℝ)).2 h'
        push_cast at this ⊢
        linarith
      have h3 := Int.lt_floor_add_one (x * 2 ^ 60)
      push_cast at h'' h3 ⊢
      linarith
    · have h3 : hi ≤ (((cellOf ⌊x * 2 ^ 60⌋ : ℕ) : ℤ) + 1) * CW := by
        have h := s2
        unfold CW at h ⊢
        omega
      calc x * 2 ^ 60 ≤ (hi : ℝ) := hx2
        _ ≤ _ := by exact_mod_cast h3

/-- The smooth step and its derivatives do not change when the argument is clamped to `[0, 1]`. -/
theorem flatDer_clamp (j : Fin 3) (y : ℝ) : flatDer j y = flatDer j (max (min y 1) 0) := by
  have key : ∀ u : ℝ, u ∉ Ioo (0 : ℝ) 1 → deriv flatStep u = 0 ∧
      iteratedDeriv 2 flatStep u = 0 := by
    intro u hu
    refine ⟨?_, iteratedDeriv_two_flatStep_of_not_mem u hu⟩
    rw [(BoussinesqBlowup.ReducedSystem.flatStep_hasDerivAt_aux u).deriv,
        BoussinesqBlowup.ReducedSystem.flatStep_contDiff_aux2 hu, zero_div]
  by_cases h0 : y ≤ 0
  · have hc : max (min y 1) 0 = 0 := max_eq_right ((min_le_left _ _).trans h0)
    rw [hc]
    have hy : y ∉ Ioo (0 : ℝ) 1 := fun h ↦ not_lt.2 h0 h.1
    have hz : (0 : ℝ) ∉ Ioo (0 : ℝ) 1 := fun h ↦ lt_irrefl _ h.1
    rcases j with ⟨_ | _ | _ | n, hj⟩
    · change flatStep y = flatStep 0
      rw [BoussinesqBlowup.ReducedSystem.flatStep_of_nonpos y h0,
          BoussinesqBlowup.ReducedSystem.flatStep_of_nonpos 0 le_rfl]
    · change deriv flatStep y = deriv flatStep 0
      rw [(key y hy).1, (key 0 hz).1]
    · change iteratedDeriv 2 flatStep y = iteratedDeriv 2 flatStep 0
      rw [(key y hy).2, (key 0 hz).2]
    · exact absurd hj (by omega)
  by_cases h1 : 1 ≤ y
  · have hc : max (min y 1) 0 = 1 := by rw [min_eq_right h1, max_eq_left zero_le_one]
    rw [hc]
    have hy : y ∉ Ioo (0 : ℝ) 1 := fun h ↦ not_lt.2 h1 h.2
    have hz : (1 : ℝ) ∉ Ioo (0 : ℝ) 1 := fun h ↦ lt_irrefl _ h.2
    rcases j with ⟨_ | _ | _ | n, hj⟩
    · change flatStep y = flatStep 1
      rw [BoussinesqBlowup.ReducedSystem.flatStep_of_one_le y h1,
          BoussinesqBlowup.ReducedSystem.flatStep_of_one_le 1 le_rfl]
    · change deriv flatStep y = deriv flatStep 1
      rw [(key y hy).1, (key 1 hz).1]
    · change iteratedDeriv 2 flatStep y = iteratedDeriv 2 flatStep 1
      rw [(key y hy).2, (key 1 hz).2]
    · exact absurd hj (by omega)
  push Not at h0 h1
  rw [min_eq_left h1.le, max_eq_left h0.le]

/-- Clamping the interval clamps its points: `max (min y 1) 0` lies in the clamped interval, which
lies in `[0, 1]`. -/
theorem mem_clampM {y : ℝ} {Y : FixedInterval} (hy : FixedInterval.mem y Y) :
    FixedInterval.mem (max (min y 1) 0) ⟨clampM Y.lo, clampM Y.hi⟩ ∧ 0 ≤ clampM Y.lo ∧
    clampM Y.hi ≤ ONE := by
  obtain ⟨h1, h2⟩ := hy
  have e : ((ONE : ℤ) : ℝ) = 2 ^ 60 := by norm_num [ONE]
  have hz : max (min y 1) 0 * 2 ^ 60 = max (min (y * 2 ^ 60) (2 ^ 60)) 0 := by
    rw [max_mul_of_nonneg _ _ (by positivity), min_mul_of_nonneg _ _ (by positivity)]
    simp
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · change ((clampM Y.lo : ℤ) : ℝ) ≤ max (min y 1) 0 * 2 ^ 60
    simp only [clampM, imax_eq, imin_eq, Int.cast_max, Int.cast_min, Int.cast_zero, e, hz]
    rw [max_comm]
    exact max_le_max (min_le_min h1 le_rfl) le_rfl
  · change max (min y 1) 0 * 2 ^ 60 ≤ ((clampM Y.hi : ℤ) : ℝ)
    simp only [clampM, imax_eq, imin_eq, Int.cast_max, Int.cast_min, Int.cast_zero, e, hz]
    rw [max_comm]
    exact max_le_max le_rfl (min_le_min h2 le_rfl)
  · simp only [clampM, imax_eq, imin_eq]
    exact le_max_left _ _
  · simp only [clampM, imax_eq, imin_eq]
    exact max_le (by norm_num [ONE]) (min_le_right _ _)

/-- On cell `k` of a sound table, derivative `j` of the smooth step is within the cell's radius of
the cell's polynomial. -/
private theorem evalCell_sound_aux (tab : List HCell) (hs : TableSound tab) (j : Fin 3) {k : ℕ}
    (hk : k < 128) {y : ℝ}
    (hy : y ∈ Icc ((k : ℝ) / 128) (((k : ℝ) + 1) / 128)) :
    |flatDer j y - pevalM ((tab.getD k HCell.dflt).pj j) (y - (k : ℝ) / 128)| ≤
      (((tab.getD k HCell.dflt).ej j : ℕ) : ℝ) / 2 ^ 60 := by
  obtain ⟨h0, h1, h2⟩ := hs k hk y hy
  have he : ∀ e : ℕ, ((erat e : ℚ) : ℝ) = (e : ℝ) / 2 ^ 60 := by
    intro e
    push_cast [erat]
    norm_num
  rw [he] at h0 h1 h2
  rcases j with ⟨_ | _ | _ | n, hj⟩
  · exact h0
  · exact h1
  · exact h2
  · exact absurd hj (by omega)

/-- `evalCell` is sound: for `y` in `[lo, hi]` and in cell `k` of a sound table, derivative `j` of
the smooth step at `y` lies in `evalCell tab j k lo hi`. -/
theorem evalCell_sound (tab : List HCell) (hs : TableSound tab) (j : Fin 3) {k : ℕ} (hk : k < 128)
    {y : ℝ} {lo hi : ℤ}
    (hy : FixedInterval.mem y ⟨lo, hi⟩) (hlo : ((k : ℤ) * CW : ℝ) ≤ y * 2 ^ 60)
    (hhi : y * 2 ^ 60 ≤ (((k : ℤ) + 1) * CW : ℝ)) :
    FixedInterval.mem (flatDer j y) (evalCell tab j k lo hi) := by
  obtain ⟨h1, h2⟩ := hy
  dsimp only at h1 h2
  have hCW : ((CW : ℤ) : ℝ) = 2 ^ 53 := by norm_num [CW]
  have hlo' : (k : ℝ) * 2 ^ 53 ≤ y * 2 ^ 60 := by
    have h := hlo
    push_cast at h
    rwa [hCW] at h
  have hhi' : y * 2 ^ 60 ≤ ((k : ℝ) + 1) * 2 ^ 53 := by
    have h := hhi
    push_cast at h
    rwa [hCW] at h
  have hyI : y ∈ Icc ((k : ℝ) / 128) (((k : ℝ) + 1) / 128) := by
    constructor
    · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 128)]
      linarith
    · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 128)]
      linarith
  have htab := evalCell_sound_aux tab hs j hk hyI
  have ht : FixedInterval.mem (y - (k : ℝ) / 128)
      ⟨imax lo ((k : ℤ) * CW) - (k : ℤ) * CW, imin hi ((k : ℤ) * CW + CW) - (k : ℤ) * CW⟩ := by
    have ey : (y - (k : ℝ) / 128) * 2 ^ 60 = y * 2 ^ 60 - (k : ℝ) * 2 ^ 53 := by ring
    have hm1 : ((imax lo ((k : ℤ) * CW) : ℤ) : ℝ) ≤ y * 2 ^ 60 := by
      rw [imax_eq, Int.cast_max]
      refine max_le h1 ?_
      push_cast
      rw [hCW]
      linarith
    have hm2 : y * 2 ^ 60 ≤ ((imin hi ((k : ℤ) * CW + CW) : ℤ) : ℝ) := by
      rw [imin_eq, Int.cast_min]
      refine le_min h2 ?_
      push_cast
      rw [hCW]
      linarith
    constructor
    · change ((imax lo ((k : ℤ) * CW) - (k : ℤ) * CW : ℤ) : ℝ) ≤ (y - (k : ℝ) / 128) * 2 ^ 60
      rw [ey, Int.cast_sub, Int.cast_mul, Int.cast_natCast, hCW]
      linarith
    · change (y - (k : ℝ) / 128) * 2 ^ 60 ≤ ((imin hi ((k : ℤ) * CW + CW) - (k : ℤ) * CW : ℤ) : ℝ)
      rw [ey, Int.cast_sub, Int.cast_mul, Int.cast_natCast, hCW]
      linarith
  obtain ⟨hh1, hh2⟩ := hornerDI_sound _ ((tab.getD k HCell.dflt).pj j) ht
  obtain ⟨ha1, ha2⟩ := abs_le.1 htab
  simp only [evalCell, forceDI_eq]
  constructor
  · push_cast
    linarith
  · push_cast
    linarith

/-- `scanCells` only widens: it contains its starting accumulator and every `evalCell` it scans. -/
theorem scanCells_sound (tab : List HCell) (j : Fin 3) (lo hi : ℤ) {x : ℝ} (fuel k : ℕ)
    (acc : FixedInterval) :
    (FixedInterval.mem x acc → FixedInterval.mem x (scanCells tab j lo hi fuel k acc)) ∧
    (∀ k' : ℕ, k ≤ k' → k' < k + fuel → FixedInterval.mem x (evalCell tab j k' lo hi) →
      FixedInterval.mem x (scanCells tab j lo hi fuel k acc)) := by
  induction fuel generalizing k acc with
  | zero => exact ⟨fun h ↦ h, fun k' h1 h2 _ ↦ absurd h2 (by omega)⟩
  | succ fuel ih =>
    have step : scanCells tab j lo hi (fuel + 1) k acc =
        scanCells tab j lo hi fuel (k + 1) (FixedInterval.hull acc (evalCell tab j k lo hi)) := by
      simp only [scanCells, forceDI_eq]
    rw [step]
    obtain ⟨ih1, ih2⟩ := ih (k + 1) (FixedInterval.hull acc (evalCell tab j k lo hi))
    refine ⟨fun h ↦ ih1 (FixedInterval.mem_hull_left h _), fun k' h1 h2 hk' ↦ ?_⟩
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · subst h
      exact ih1 (FixedInterval.mem_hull_right _ hk')
    · exact ih2 k' h (by omega) hk'

/-- The crude bounds `crudeH` hold everywhere. -/
theorem crudeH_sound (j : Fin 3) (y : ℝ) : FixedInterval.mem (flatDer j y) (crudeH j) := by
  have hm := BoussinesqBlowup.ReducedSystem.flatStep_monotone
  rcases j with ⟨_ | _ | _ | n, hj⟩
  · change FixedInterval.mem (flatStep y) ⟨0, ONE⟩
    have h0 : 0 ≤ flatStep y := by
      have h := hm.1 (min_le_left y 0)
      rwa [BoussinesqBlowup.ReducedSystem.flatStep_of_nonpos _ (min_le_right y 0)] at h
    have h1 : flatStep y ≤ 1 := by
      have h := hm.1 (le_max_left y 1)
      rwa [BoussinesqBlowup.ReducedSystem.flatStep_of_one_le _ (le_max_right y 1)] at h
    constructor
    · push_cast; nlinarith
    · push_cast [ONE]; nlinarith
  · change FixedInterval.mem (deriv flatStep y) ⟨0, 3458764513820540928⟩
    have h0 := hm.2 y
    have h1 := BoussinesqBlowup.ReducedSystem.flatStep_deriv_le y
    have he := exp_neg_four_mem.2.2
    have hZ := crude_bounds.1
    have h3 : Real.exp (-4) / flatZ ≤ 3 := by
      rw [div_le_iff₀ (by linarith)]
      have h' : ((expNeg4Hi : ℚ) : ℝ) ≤ 3 * 0.00702 := by norm_num [expNeg4Hi]
      linarith
    constructor
    · push_cast; nlinarith
    · push_cast; nlinarith
  · change FixedInterval.mem (iteratedDeriv 2 flatStep y) ⟨-13835058055282163712,
        13835058055282163712⟩
    have h := abs_le.1 (flatStep_rampCost y)
    constructor
    · push_cast; nlinarith [h.1]
    · push_cast; nlinarith [h.2]
  · exact absurd hj (by omega)

/-- `tabHOld` is sound for a sound table: derivative `j` of the smooth step at any `y ∈ Y` lies in
`tabHOld tab j Y`. -/
private theorem tabHOld_sound (tab : List HCell) (hs : TableSound tab) (j : Fin 3) {y : ℝ}
    {Y : FixedInterval}
    (hy : FixedInterval.mem y Y) :
    FixedInterval.mem (flatDer j y) (tabHOld tab j Y) := by
  rw [flatDer_clamp j y]
  obtain ⟨hc, hlo0, hhi1⟩ := mem_clampM hy
  generalize hz : max (min y 1) 0 = z at hc ⊢
  have hz0 : 0 ≤ z := by rw [← hz]; exact le_max_right _ _
  have hz1 : z ≤ 1 := by rw [← hz]; exact max_le (min_le_right _ _) zero_le_one
  simp only [tabHOld]
  generalize hlo : clampM Y.lo = lo at hc hlo0 ⊢
  generalize hhi : clampM Y.hi = hi at hc hhi1 ⊢
  have hc1 := hc.1
  have hc2 := hc.2
  dsimp only at hc1 hc2
  have hlohi : lo ≤ hi := by exact_mod_cast hc1.trans hc2
  obtain ⟨s1a, s1b, s1c, -⟩ := cellOf_spec lo hlo0 (hlohi.trans hhi1)
  obtain ⟨s2a, s2b, s2c, -⟩ := cellOf_spec hi (hlo0.trans hlohi) hhi1
  by_cases hj : j.val = 0
  · have hj' : j = 0 := Fin.ext hj
    subst hj'
    simp only [hj, ite_true, forceDI_eq]
    have hA := evalCell_sound tab hs 0 s1c (y := (lo : ℝ) / 2 ^ 60) (lo := lo)
        (hi := lo) (FixedInterval.mem_exact lo)
      (by rw [div_mul_cancel₀ _ (by positivity)]; exact_mod_cast s1a)
      (by rw [div_mul_cancel₀ _ (by positivity)]; exact_mod_cast s1b)
    have hB := evalCell_sound tab hs 0 s2c (y := (hi : ℝ) / 2 ^ 60) (lo := hi)
        (hi := hi) (FixedInterval.mem_exact hi)
      (by rw [div_mul_cancel₀ _ (by positivity)]; exact_mod_cast s2a)
      (by rw [div_mul_cancel₀ _ (by positivity)]; exact_mod_cast s2b)
    obtain ⟨hA1, -⟩ := hA
    obtain ⟨-, hB2⟩ := hB
    change ((evalCell tab 0 (cellOf lo) lo lo).lo : ℝ) ≤
        flatStep ((lo : ℝ) / 2 ^ 60) * 2 ^ 60 at hA1
    change flatStep ((hi : ℝ) / 2 ^ 60) * 2 ^ 60 ≤
        ((evalCell tab 0 (cellOf hi) hi hi).hi : ℝ) at hB2
    have hm := BoussinesqBlowup.ReducedSystem.flatStep_monotone.1
    have h1 : flatStep ((lo : ℝ) / 2 ^ 60) ≤ flatStep z :=
      hm (by rw [div_le_iff₀ (by positivity)]; exact hc1)
    have h2 : flatStep z ≤ flatStep ((hi : ℝ) / 2 ^ 60) :=
      hm (by rw [le_div_iff₀ (by positivity)]; exact hc2)
    have h0 : 0 ≤ flatStep z := by
      have h := hm hz0
      rwa [BoussinesqBlowup.ReducedSystem.flatStep_of_nonpos 0 le_rfl] at h
    have h3 : flatStep z ≤ 1 := by
      have h := hm hz1
      rwa [BoussinesqBlowup.ReducedSystem.flatStep_of_one_le 1 le_rfl] at h
    change FixedInterval.mem (flatStep z) _
    constructor
    · simp only [imax_eq, Int.cast_max, Int.cast_zero]
      exact max_le (mul_nonneg h0 (by positivity))
          (hA1.trans (mul_le_mul_of_nonneg_right h1 (by positivity)))
    · simp only [imin_eq, Int.cast_min]
      refine le_min ?_ ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans hB2)
      calc flatStep z * 2 ^ 60 ≤ 1 * 2 ^ 60 := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = ((ONE : ℤ) : ℝ) := by norm_num [ONE]
  · simp only [hj, ite_false]
    by_cases hw : cellOf lo + maxCells ≤ cellOf hi
    · simp only [hw, ite_true]
      exact crudeH_sound j z
    · simp only [hw, ite_false]
      obtain ⟨k, hk1, hk2, hk, hkz1, hkz2⟩ := exists_cell hlo0 hhi1 hc
      have hE := evalCell_sound tab hs j hk hc hkz1 hkz2
      obtain ⟨S1, S2⟩ := scanCells_sound tab j lo hi (x := flatDer j z) (cellOf hi - cellOf lo)
          (cellOf lo + 1)
        (evalCell tab j (cellOf lo) lo hi)
      rcases Nat.eq_or_lt_of_le hk1 with h | h
      · subst h
        exact S1 hE
      · exact S2 k h (by omega) hE

/-- `tabH` is sound for a sound table: derivative `j` of the smooth step at any `y ∈ Y` lies in
`tabH tab j Y`. -/
theorem tabH_sound (tab : List HCell) (hs : TableSound tab) (j : Fin 3) {y : ℝ} {Y : FixedInterval}
    (hy : FixedInterval.mem y Y) :
    FixedInterval.mem (flatDer j y) (tabH tab j Y) := by
  rw [tabH_eq_tabHOld]
  exact tabHOld_sound tab hs j hy

/-- `tabH_sound` for the three derivatives at once, written with `flatStep`, `deriv` and
`iteratedDeriv`. -/
theorem tabH_sound' (tab : List HCell) (hs : TableSound tab) {y : ℝ} {Y : FixedInterval}
    (hy : FixedInterval.mem y Y) :
    FixedInterval.mem (flatStep y) (tabH tab 0 Y) ∧
    FixedInterval.mem (deriv flatStep y) (tabH tab 1 Y) ∧
      FixedInterval.mem (iteratedDeriv 2 flatStep y) (tabH tab 2 Y) := by
  exact ⟨tabH_sound tab hs 0 hy, tabH_sound tab hs 1 hy, tabH_sound tab hs 2 hy⟩

end BoussinesqBlowup.Num
