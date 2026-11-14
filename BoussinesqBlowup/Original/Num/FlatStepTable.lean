/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Lit.FlatConstants
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Algebra.Order.Star.Real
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
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The certified table of the smooth step

The smooth step `flatStep y = Z⁻¹ ∫₀ʸ g` with the bump `g y = exp (-1 / (y (1 - y)))` has no closed
form, so the checker reads it from a table of 128 cells of width `1/128`. Cell `k` carries three
polynomials in `y - k/128` with error radii, and `CellOK` says that `flatStep`, its derivative and
its second derivative lie within the radii of the polynomials. `TableSound` is that claim for all
128 cells.

`tableCertOK` certifies a table. It marches from `y = 1/2`, where `g = e⁻⁴`, down to `y = KA/128`,
treating cell `k` with its mirror `127 - k` because `g` is symmetric. Each step supplies rational
polynomials above and below `g` and proves them so by a comparison argument for the bump's equation
`y² (1 - y)² g' = (1 - 2y) g`, accumulating bounds for `∫ g` as it goes. The `KA` outermost cells at
each end are handled by the cruder tail bounds `flatStep_tail` and its companions.
`tableCertOK_sound` turns a `true` into `TableSound` and two-sided bounds on `Z`. Chapter 06 of the
book describes the march.
-/

public section

open Real Set MeasureTheory Filter Topology

namespace BoussinesqBlowup.Num

open BoussinesqBlowup.Lit

/-- Reads a list of integers as rationals on the scale `2^-60`. -/
@[expose] def toQ (l : List ℤ) : List ℚ := l.map fun n ↦ (n : ℚ) / 1152921504606846976

/-- The real value of a polynomial with integer coefficients on the scale `2^-60`. -/
@[expose] noncomputable def pevalM (l : List ℤ) (t : ℝ) : ℝ := pevalR (toQ l) t

/-- Composition of rational polynomials, `p ∘ s`, by Horner's rule. -/
@[expose] def pcompL : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | c :: cs, s => paddL [c] (pmulL s (pcompL cs s))

/-- The antiderivative of a rational polynomial that vanishes at `0`. -/
@[expose] def pantiL (p : List ℚ) : List ℚ := 0 :: go 0 p
where
  /-- Divides the coefficient of `t^(k + j)` by `k + j + 1`. -/
  go : ℕ → List ℚ → List ℚ
    | _, [] => []
    | k, c :: cs => (c / ((k : ℚ) + 1)) :: go (k + 1) cs

/-- Tests that the lower bound `pbndL` gives for a rational polynomial on `[0, h]` is nonnegative.
-/
@[expose] def pnonnegB (h : ℚ) (p : List ℚ) : Bool := decide (0 ≤ (pbndL h p).1)

/-- One cell of the smooth-step table: integer polynomials `p0`, `p1`, `p2` (scale `2^-60`) in
`y - k/128` for `flatStep`, its derivative and its second derivative, with natural-number error
radii `e0`, `e1`, `e2` on the same scale. -/
structure HCell where
  /-- The polynomial for `flatStep` on the cell, in `y - k/128` on the scale `2^-60`. -/
  p0 : List ℤ
  /-- The polynomial for the derivative of `flatStep` on the cell. -/
  p1 : List ℤ
  /-- The polynomial for the second derivative of `flatStep` on the cell. -/
  p2 : List ℤ
  /-- The error radius of `p0`, on the scale `2^-60`. -/
  e0 : ℕ
  /-- The error radius of `p1`, on the scale `2^-60`. -/
  e1 : ℕ
  /-- The error radius of `p2`, on the scale `2^-60`. -/
  e2 : ℕ
deriving DecidableEq, Repr

/-- The empty cell: zero polynomials and zero radii. -/
@[expose] def HCell.dflt : HCell := ⟨[], [], [], 0, 0, 0⟩

/-- A natural-number radius read as a rational on the scale `2^-60`. -/
@[expose] def erat (e : ℕ) : ℚ := (e : ℚ) / 1152921504606846976

/-- The state of the table march at the point `b`: bounds `Flo ≤ g b ≤ Fhi` on the bump and
`Ilo ≤ flatW b ≤ Ihi` on the integral of the bump from `b` to `1/2`. -/
structure CState where
  /-- The point the march has reached. -/
  b : ℚ
  /-- An upper bound for the bump `g` at `b`. -/
  Fhi : ℚ
  /-- A lower bound for the bump `g` at `b`. -/
  Flo : ℚ
  /-- An upper bound for `flatW b`, the integral of the bump from `b` to `1/2`. -/
  Ihi : ℚ
  /-- A lower bound for `flatW b`, the integral of the bump from `b` to `1/2`. -/
  Ilo : ℚ
deriving DecidableEq, Repr

/-- The six polynomial inequalities that place the table cell's value, slope and second derivative
within their radii of the true smooth step on a sub-interval below `1/2`, given polynomials
`Q ≤ g ≤ P` and `Wlo ≤ flatW ≤ Whi` there and bounds `Zlo ≤ Z ≤ Zhi`. -/
@[expose] def cellTestsLo (Zlo Zhi h b c : ℚ) (P Q Wlo Whi : List ℚ) (ck : HCell) : Bool :=
  let s : List ℚ := [c, -1]
  let q0 := pcompL (toQ ck.p0) s
  let q1 := pcompL (toQ ck.p1) s
  let q2 := pcompL (toQ ck.p2) s
  pnonnegB h (paddL (paddL q0 [erat ck.e0 - 1 / 2]) (psmulL (1 / Zhi) Wlo)) &&
  pnonnegB h (paddL (psmulL (-1) (paddL q0 [-(erat ck.e0) - 1 / 2])) (psmulL (-1 / Zlo) Whi)) &&
  pnonnegB h (paddL (paddL q1 [erat ck.e1]) (psmulL (-1 / Zlo) P)) &&
  pnonnegB h (paddL (psmulL (-1) (paddL q1 [-(erat ck.e1)])) (psmulL (1 / Zhi) Q)) &&
  pnonnegB h (paddL (psmulL Zlo (pmulL (qcoefL b) (paddL q2 [erat ck.e2])))
    (psmulL (-1) (pmulL (rcoefL b) P))) &&
  pnonnegB h (paddL (pmulL (rcoefL b) Q)
    (psmulL (-Zhi) (pmulL (qcoefL b) (paddL q2 [-(erat ck.e2)]))))

/-- The mirror of `cellTestsLo` for the cell `127 - k` above `1/2`, using
`flatStep (1 - y) = 1 - flatStep y` and the symmetry of the bump. -/
@[expose] def cellTestsHi (Zlo Zhi h b c' : ℚ) (P Q Wlo Whi : List ℚ) (ck : HCell) : Bool :=
  let s : List ℚ := [c', 1]
  let q0 := pcompL (toQ ck.p0) s
  let q1 := pcompL (toQ ck.p1) s
  let q2 := pcompL (toQ ck.p2) s
  pnonnegB h (paddL (paddL q0 [erat ck.e0 - 1 / 2]) (psmulL (-1 / Zlo) Whi)) &&
  pnonnegB h (paddL (psmulL (-1) (paddL q0 [-(erat ck.e0) - 1 / 2])) (psmulL (1 / Zhi) Wlo)) &&
  pnonnegB h (paddL (paddL q1 [erat ck.e1]) (psmulL (-1 / Zlo) P)) &&
  pnonnegB h (paddL (psmulL (-1) (paddL q1 [-(erat ck.e1)])) (psmulL (1 / Zhi) Q)) &&
  pnonnegB h (paddL (psmulL Zhi (pmulL (qcoefL b) (paddL q2 [erat ck.e2])))
    (pmulL (rcoefL b) Q)) &&
  pnonnegB h (paddL (psmulL (-Zlo) (pmulL (qcoefL b) (paddL q2 [-(erat ck.e2)])))
    (psmulL (-1) (pmulL (rcoefL b) P)))

/-- One step of the march, from `b` down to `b - h`. With the step's polynomials `P` and `Q` for the
bump on `[b - h, b]` it checks that `P` starts above and `Q` below the current bounds, that `P` is a
supersolution and `Q` a subsolution of the bump's equation, that `Q ≥ 0`, and that both mirrored
cells pass their tests. It returns the state at `b - h`, with the integral bounds advanced by `∫ P`
and `∫ Q`. -/
@[expose]
def subStep (Zlo Zhi : ℚ) (ck ck' : HCell) (k : ℕ) (st : CState) (cell : ℚ × List ℚ × List ℚ) :
    Option CState :=
  let h := cell.1
  let P := cell.2.1
  let Q := cell.2.2
  let Wlo := paddL [st.Ilo] (pantiL Q)
  let Whi := paddL [st.Ihi] (pantiL P)
  if 0 < h ∧ 0 < st.b - h ∧ st.Fhi ≤ pevalQ P 0 ∧ 0 ≤ (pbndL h (dcoefL st.b P)).1 ∧
      pevalQ Q 0 ≤ st.Flo ∧ (pbndL h (dcoefL st.b Q)).2 ≤ 0 ∧ 0 ≤ (pbndL h Q).1 ∧
      cellTestsLo Zlo Zhi h st.b (st.b - (k : ℚ) / 128) P Q Wlo Whi ck = true ∧
      cellTestsHi Zlo Zhi h st.b (((k : ℚ) + 1) / 128 - st.b) P Q Wlo Whi ck' = true then
    some ⟨st.b - h, pevalQ P h, pevalQ Q h, st.Ihi + pevalQ (pantiL P) h,
        st.Ilo + pevalQ (pantiL Q) h⟩
  else none

/-- Runs `subStep` over the sub-steps of one cell pair `k`, `127 - k`. -/
@[expose] def runGroup (Zlo Zhi : ℚ) (ck ck' : HCell) (k : ℕ) : CState →
    List (ℚ × List ℚ × List ℚ) → Option CState
  | st, [] => some st
  | st, cell :: cells =>
    match subStep Zlo Zhi ck ck' k st cell with
    | none => none
    | some st' => runGroup Zlo Zhi ck ck' k st' cells

/-- Runs the march cell by cell from cell `k` downward, checking after each group that the state has
reached `k/128`. -/
@[expose]
def runTab (Zlo Zhi : ℚ) (tab : List HCell) : ℕ → CState → List (List (ℚ × List ℚ × List ℚ)) →
    Option (ℕ × CState)
  | k, st, [] => some (k, st)
  | k, st, grp :: rest =>
    match runGroup Zlo Zhi (tab.getD k HCell.dflt) (tab.getD (127 - k) HCell.dflt) k st grp with
    | none => none
    | some st' =>
        if st'.b = (k : ℚ) / 128 ∧ 1 ≤ k then runTab Zlo Zhi tab (k - 1) st' rest else none

/-- The check of one outer cell pair `k`, `127 - k` by crude bounds: on `[0, 1/128]` the cell's
polynomials plus or minus their radii must cover `[0, T0]`, `[0, T1]` and `[0, T2]` below `1/2` (and
the mirrored ranges above). -/
@[expose] def tailCellOK (T0 T1 T2 : ℚ) (ck ck' : HCell) : Bool :=
  let h : ℚ := 1 / 128
  let b0 := pbndL h (toQ ck.p0)
  let b1 := pbndL h (toQ ck.p1)
  let b2 := pbndL h (toQ ck.p2)
  let b0' := pbndL h (toQ ck'.p0)
  let b1' := pbndL h (toQ ck'.p1)
  let b2' := pbndL h (toQ ck'.p2)
  decide (b0.2 - erat ck.e0 ≤ 0 ∧ T0 ≤ b0.1 + erat ck.e0 ∧ b1.2 - erat ck.e1 ≤ 0 ∧
    T1 ≤ b1.1 + erat ck.e1 ∧
    b2.2 - erat ck.e2 ≤ 0 ∧ T2 ≤ b2.1 + erat ck.e2 ∧
    b0'.2 - erat ck'.e0 ≤ 1 - T0 ∧ 1 ≤ b0'.1 + erat ck'.e0 ∧ b1'.2 - erat ck'.e1 ≤ 0 ∧
    T1 ≤ b1'.1 + erat ck'.e1 ∧
    b2'.2 - erat ck'.e2 ≤ -T2 ∧ 0 ≤ b2'.1 + erat ck'.e2)

/-- `tailCellOK` for the `KA` outermost cell pairs. -/
@[expose] def tailOK (KA : ℕ) (T0 T1 T2 : ℚ) (tab : List HCell) : Bool :=
  (List.range KA).all fun k ↦
    tailCellOK T0 T1 T2 (tab.getD k HCell.dflt) (tab.getD (127 - k) HCell.dflt)

/-- The certificate check of a smooth-step table. It requires `1 ≤ KA ≤ 25`, `Zlo > 0` and 128
cells, runs the march from `1/2` with `e⁻⁴` bounds down to `KA/128`, checks that the accumulated
integrals give `Zlo ≤ Z ≤ Zhi`, and checks the `KA` tail cell pairs against `tailOK`. -/
@[expose] def tableCertOK (KA : ℕ) (Zlo Zhi : ℚ) (gData : List (List (ℚ × List ℚ × List ℚ)))
    (tab : List HCell) : Bool :=
  decide (1 ≤ KA ∧ KA ≤ 25 ∧ 0 < Zlo ∧ tab.length = 128) &&
  match runTab Zlo Zhi tab 63 ⟨1 / 2, expNeg4Hi, expNeg4Lo, 0, 0⟩ gData with
  | none => false
  | some (k, st) =>
    let a : ℚ := (KA : ℚ) / 128
    decide (k + 1 = KA ∧ st.b = a ∧ Zlo ≤ 2 * st.Ilo ∧ 2 * (st.Ihi + a * st.Fhi) ≤ Zhi) &&
    tailOK KA (a * st.Fhi / Zlo) (st.Fhi / Zlo) (st.Fhi / (a ^ 2 * (1 - a) ^ 2 * Zlo)) tab

/-- `flatW y = Z (1/2 - flatStep y)`, the integral of the bump from `y` to `1/2`. -/
noncomputable def flatW (y : ℝ) : ℝ := flatZ * (1 / 2 - flatStep y)

/-- On `(0, 1)` the derivative of `flatStep` is `g / Z`. -/
theorem flatStep_hasDerivAt_bumpG (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt flatStep (bumpG y / flatZ) y := by
  exact BoussinesqBlowup.ReducedSystem.flatStep_hasDerivAt y hy

/-- Below `a ≤ 1/2`, where `g a ≤ Fa`, the derivative of `flatStep` lies in `[0, Fa / Z]`. -/
theorem deriv_flatStep_tail (a Fa : ℝ) (ha2 : a ≤ 1 / 2) (hFa : bumpG a ≤ Fa)
    (y : ℝ) (hya : y ≤ a) :
    0 ≤ deriv flatStep y ∧ deriv flatStep y ≤ Fa / flatZ := by
  have hZ := BoussinesqBlowup.ReducedSystem.flatZ_pos
  have hF0 : 0 ≤ Fa := (Real.exp_pos _).le.trans hFa
  rw [(BoussinesqBlowup.ReducedSystem.flatStep_hasDerivAt_aux y).deriv]
  by_cases hy : y ∈ Ioo (0 : ℝ) 1
  · rw [← BoussinesqBlowup.ReducedSystem.flatStep_contDiff_aux1 hy]
    exact ⟨div_nonneg (Real.exp_pos _).le hZ.le,
      div_le_div_of_nonneg_right ((bumpG_mono y a hy.1 hya ha2).trans hFa) hZ.le⟩
  · rw [BoussinesqBlowup.ReducedSystem.flatStep_contDiff_aux2 hy, zero_div]
    exact ⟨le_rfl, div_nonneg hF0 hZ.le⟩

/-- For `0 ≤ y ≤ a ≤ 1/2` and `g a ≤ Fa`, `flatStep y` lies in `[0, a Fa / Z]`. -/
theorem flatStep_tail (a Fa : ℝ) (ha : 0 < a) (ha2 : a ≤ 1 / 2) (hFa : bumpG a ≤ Fa)
    (y : ℝ) (hy0 : 0 ≤ y) (hya : y ≤ a) :
    0 ≤ flatStep y ∧ flatStep y ≤ a * Fa / flatZ := by
  have hZ := BoussinesqBlowup.ReducedSystem.flatZ_pos
  have hF0 : 0 ≤ Fa := (Real.exp_pos _).le.trans hFa
  rcases hy0.eq_or_lt with h | hy
  · rw [← h, BoussinesqBlowup.ReducedSystem.flatStep_of_nonpos 0 le_rfl]
    exact ⟨le_rfl, by positivity⟩
  · obtain ⟨hI0, hI⟩ := bumpG_tail y Fa hy (hya.trans ha2) ((bumpG_mono y a hy hya ha2).trans hFa)
    have e : flatStep y = (∫ t in (0 : ℝ)..y, bumpG t) / flatZ := by
      unfold flatStep
      rw [max_eq_left hy.le, min_eq_left (by linarith)]
      rfl
    rw [e]
    refine ⟨div_nonneg hI0 hZ.le, ?_⟩
    rw [div_le_div_iff_of_pos_right hZ]
    nlinarith

/-- `g x / x²` increases on `(0, 1/4]`. -/
private theorem bumpQ_tail_sharp_aux (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1 / 4) :
    bumpG x / x ^ 2 ≤ bumpG y / y ^ 2 := by
  have hy0 : 0 < y := lt_of_lt_of_le hx hxy
  have hx1 : 0 < 1 - x := by linarith
  have hy1 : 0 < 1 - y := by linarith
  have hpos : 0 < x * (1 - x) * (y * (1 - y)) := by positivity
  have hb : 0 ≤ 1 - x - y - 2 * y * (1 - x) * (1 - y) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hxy) (show 0 ≤ 1 - 2 * y + 2 * y ^ 2 by nlinarith),
      mul_nonneg hy0.le (mul_nonneg hy0.le hy0.le), sq_nonneg (1 - 2 * y)]
  have hgap : 2 * (y / x - 1) ≤ 1 / (x * (1 - x)) - 1 / (y * (1 - y)) := by
    have e1 : 2 * (y / x - 1) = 2 * (y - x) / x := by field_simp
    have e2 : 1 / (x * (1 - x)) - 1 / (y * (1 - y))
        = (y - x) * (1 - x - y) / (x * (1 - x) * (y * (1 - y))) := by
      field_simp
      ring
    rw [e1, e2, div_le_div_iff₀ hx hpos]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hxy) hx.le) hb,
        mul_nonneg (sub_nonneg.2 hxy) hx.le]
  have hkey : (y / x) ^ 2 ≤ Real.exp (1 / (x * (1 - x)) - 1 / (y * (1 - y))) := by
    have h1 : (y / x) ^ 2 ≤ Real.exp (y / x - 1) ^ 2 := by
      have := Real.add_one_le_exp (y / x - 1)
      rw [sub_add_cancel] at this
      exact pow_le_pow_left₀ (by positivity) this 2
    have h2 : Real.exp (y / x - 1) ^ 2 = Real.exp (2 * (y / x - 1)) := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [h2] at h1
    exact h1.trans (Real.exp_le_exp.2 hgap)
  unfold bumpG
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have e3 : Real.exp (-1 / (y * (1 - y))) = Real.exp (-1 / (x * (1 - x))) *
      Real.exp (1 / (x * (1 - x)) - 1 / (y * (1 - y))) := by
    rw [← Real.exp_add]; congr 1; ring
  have e4 : y ^ 2 = x ^ 2 * (y / x) ^ 2 := by field_simp
  rw [e3, e4]
  have hE : 0 < Real.exp (-1 / (x * (1 - x))) := Real.exp_pos _
  nlinarith [mul_le_mul_of_nonneg_left hkey (mul_pos hE (pow_pos hx 2)).le]
/-- For `0 < y ≤ a ≤ 1/5`, `bumpQ y`, the derivative of the bump, lies in
`[0, g a / (a² (1 - a)²)]`. -/
theorem bumpQ_tail_sharp (a y : ℝ) (hy : 0 < y) (hya : y ≤ a) (ha : a ≤ 1 / 5) :
    0 ≤ bumpQ y ∧ bumpQ y ≤ bumpG a / (a ^ 2 * (1 - a) ^ 2) := by
  have h1 : 0 < 1 - y := by linarith
  have ha0 : 0 < a := lt_of_lt_of_le hy hya
  have ha1 : 0 < 1 - a := by linarith
  have hq : 0 ≤ bumpQ y := by
    unfold bumpQ bumpG
    exact mul_nonneg (Real.exp_pos _).le (div_nonneg (by linarith) (by positivity))
  refine ⟨hq, ?_⟩
  have hmono := bumpQ_tail_sharp_aux y a hy hya (by linarith)
  have hfac : bumpQ y = bumpG y / y ^ 2 * ((1 - 2 * y) / (1 - y) ^ 2) := by
    unfold bumpQ
    field_simp
  have hle1 : (1 - 2 * y) / (1 - y) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg y]
  have hg0 : 0 ≤ bumpG a := (Real.exp_pos _).le
  rw [hfac]
  calc bumpG y / y ^ 2 * ((1 - 2 * y) / (1 - y) ^ 2)
      ≤ bumpG a / a ^ 2 * 1 :=
        mul_le_mul hmono hle1 (div_nonneg (by linarith) (by positivity))
          (div_nonneg hg0 (sq_nonneg a))
    _ = bumpG a / a ^ 2 := mul_one _
    _ ≤ bumpG a / (a ^ 2 * (1 - a) ^ 2) :=
        div_le_div_of_nonneg_left hg0 (mul_pos (pow_pos ha0 2) (pow_pos ha1 2))
          (mul_le_of_le_one_right (sq_nonneg a) (by nlinarith))

/-- For `y ≤ a ≤ 1/5` and `g a ≤ Fa`, the second derivative of `flatStep` lies in
`[0, Fa / (a² (1 - a)² Z)]`. -/
theorem iteratedDeriv_two_flatStep_tail (a Fa : ℝ) (ha5 : a ≤ 1 / 5)
    (hFa : bumpG a ≤ Fa)
    (y : ℝ) (hya : y ≤ a) :
    0 ≤ iteratedDeriv 2 flatStep y ∧ iteratedDeriv 2 flatStep y ≤
      Fa / (a ^ 2 * (1 - a) ^ 2 * flatZ) := by
  have hZ := BoussinesqBlowup.ReducedSystem.flatZ_pos
  have hF0 : 0 ≤ Fa := (Real.exp_pos _).le.trans hFa
  have hD : 0 ≤ a ^ 2 * (1 - a) ^ 2 := by positivity
  rw [← div_div]
  by_cases hy : y ∈ Ioo (0 : ℝ) 1
  · obtain ⟨h0, h1⟩ := bumpQ_tail_sharp a y hy.1 hya ha5
    rw [iteratedDeriv_two_flatStep y hy]
    exact ⟨div_nonneg h0 hZ.le,
      div_le_div_of_nonneg_right (h1.trans (div_le_div_of_nonneg_right hFa hD)) hZ.le⟩
  · rw [iteratedDeriv_two_flatStep_of_not_mem y hy]
    exact ⟨le_rfl, by positivity⟩

/-- `flatW (1/2) = 0`. -/
private theorem flatW_hasDerivAt_aux : flatW (1 / 2) = 0 := by
  have h := BoussinesqBlowup.ReducedSystem.flatStep_symm (1 / 2)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  unfold flatW
  rw [show flatStep (1 / 2) = 1 / 2 by linarith]
  ring
/-- On `(0, 1)` the derivative of `flatW` is `-g`. -/
theorem flatW_hasDerivAt (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : HasDerivAt flatW (-bumpG y) y := by
  have hZ := BoussinesqBlowup.ReducedSystem.flatZ_pos
  have h :=
    ((hasDerivAt_const y (1 / 2 : ℝ)).sub
        (BoussinesqBlowup.ReducedSystem.flatStep_hasDerivAt y hy)).const_mul flatZ
  have e : flatW = fun y ↦ flatZ * (1 / 2 - flatStep y) := rfl
  rw [e]
  refine h.congr_deriv ?_
  unfold bumpG
  field_simp
  ring

/-- On `[0, 1]`, `flatW a = Z/2 - ∫₀ᵃ g`. -/
theorem flatW_eq (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) :
    flatW a = flatZ / 2 - ∫ y in (0 : ℝ)..a, bumpG y := by
  have hZ := BoussinesqBlowup.ReducedSystem.flatZ_pos
  have e : flatStep a = (∫ t in (0 : ℝ)..a, bumpG t) / flatZ := by
    unfold flatStep
    rw [max_eq_left ha.1, min_eq_left ha.2]
    rfl
  unfold flatW
  rw [e]
  field_simp

/-- The derivative of `flatStep` is `g / Z` on `(0, 1)` and `0` elsewhere. -/
private theorem flatStep_reflect_aux (y : ℝ) :
    deriv flatStep y = if y ∈ Ioo (0 : ℝ) 1 then bumpG y / flatZ else 0 := by
  rw [(BoussinesqBlowup.ReducedSystem.flatStep_hasDerivAt_aux y).deriv]
  split_ifs with hy
  · rw [← BoussinesqBlowup.ReducedSystem.flatStep_contDiff_aux1 hy]
    rfl
  · rw [BoussinesqBlowup.ReducedSystem.flatStep_contDiff_aux2 hy, zero_div]
/-- Symmetry of the smooth step: `flatStep (1 - y) = 1 - flatStep y`, the derivative is symmetric
and the second derivative antisymmetric. -/
theorem flatStep_reflect (y : ℝ) :
    flatStep (1 - y) = 1 - flatStep y ∧ deriv flatStep (1 - y) = deriv flatStep y ∧
      iteratedDeriv 2 flatStep (1 - y) = -iteratedDeriv 2 flatStep y := by
  refine ⟨by linarith [BoussinesqBlowup.ReducedSystem.flatStep_symm y], ?_, ?_⟩
  · rw [flatStep_reflect_aux, flatStep_reflect_aux y]
    by_cases hy : y ∈ Ioo (0 : ℝ) 1
    · have hy' : 1 - y ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      rw [ite_eq_left hy, ite_eq_left hy', (bumpG_symm y).1]
    · have hy' : 1 - y ∉ Ioo (0 : ℝ) 1 := fun h ↦ hy ⟨by linarith [h.2], by linarith [h.1]⟩
      rw [ite_eq_right hy, ite_eq_right hy']
  · by_cases hy : y ∈ Ioo (0 : ℝ) 1
    · have hy' : 1 - y ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      rw [iteratedDeriv_two_flatStep _ hy, iteratedDeriv_two_flatStep _ hy',
          (bumpG_symm y).2, neg_div]
    · have hy' : 1 - y ∉ Ioo (0 : ℝ) 1 := fun h ↦ hy ⟨by linarith [h.2], by linarith [h.1]⟩
      rw [iteratedDeriv_two_flatStep_of_not_mem _ hy,
          iteratedDeriv_two_flatStep_of_not_mem _ hy', neg_zero]

/-- `pcompL` is composition of polynomials. -/
theorem pevalR_pcompL (p s : List ℚ) (t : ℝ) : pevalR (pcompL p s) t = pevalR p (pevalR s t) := by
  induction p with
  | nil => simp [pcompL, pevalR]
  | cons c cs ih =>
    simp only [pcompL, pevalR_paddL, pevalR_pmulL, pevalR, ih]
    ring

/-- Derivative of `u^(k+1)` times the `pantiL.go k` polynomial, the induction step of
`pevalR_pantiL_hasDerivAt`. -/
private theorem pevalR_pantiL_hasDerivAt_aux (k : ℕ) (cs : List ℚ) (u : ℝ) :
    HasDerivAt (fun u : ℝ ↦ u ^ (k + 1) * pevalR (pantiL.go k cs) u) (u ^ k * pevalR cs u) u := by
  induction cs generalizing k with
  | nil =>
    have e : (fun v : ℝ ↦ v ^ (k + 1) * pevalR (pantiL.go k []) v) = fun _ ↦ (0 : ℝ) := by
      funext v; simp [pantiL.go, pevalR]
    rw [e]
    simpa [pevalR] using hasDerivAt_const u (0 : ℝ)
  | cons c cs ih =>
    have e : (fun v : ℝ ↦ v ^ (k + 1) * pevalR (pantiL.go k (c :: cs)) v)
        = fun v ↦ ((c : ℝ) / ((k : ℝ) + 1)) * v ^ (k + 1)
            + v ^ (k + 1 + 1) * pevalR (pantiL.go (k + 1) cs) v := by
      funext v
      simp only [pantiL.go, pevalR]
      push_cast
      ring
    rw [e]
    have h1 := (hasDerivAt_pow (k + 1) u).const_mul ((c : ℝ) / ((k : ℝ) + 1))
    have h2 := ih (k + 1)
    refine (h1.add h2).congr_deriv ?_
    simp only [pevalR, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
/-- `pantiL p` is an antiderivative of `p`. -/
theorem pevalR_pantiL_hasDerivAt (p : List ℚ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ pevalR (pantiL p) u) (pevalR p t) t := by
  have e : (fun u : ℝ ↦ pevalR (pantiL p) u) = fun u ↦ u ^ (0 + 1) * pevalR (pantiL.go 0 p) u := by
    funext v
    simp [pantiL, pevalR]
  rw [e]
  simpa using pevalR_pantiL_hasDerivAt_aux 0 p t

/-- `pantiL p` vanishes at `0`. -/
theorem pevalR_pantiL_zero (p : List ℚ) : pevalR (pantiL p) 0 = 0 := by
  simp [pantiL, pevalR]

/-- The coefficient polynomials of the bump's equation in the local variable: `qcoefL b` is
`(b - t)² (1 - (b - t))²` and `rcoefL b` is `1 - 2 (b - t)`. -/
theorem pevalR_qcoefL (b : ℚ) (t : ℝ) :
    pevalR (qcoefL b) t = ((b : ℝ) - t) ^ 2 * (1 - ((b : ℝ) - t)) ^ 2 ∧
      pevalR (rcoefL b) t = 1 - 2 * ((b : ℝ) - t) := by
  unfold qcoefL rcoefL
  simp only [pevalR_pmulL, pevalR]
  push_cast
  constructor <;> ring

/-- Running the march over two lists of groups is running it over the first and then the second. -/
theorem runTab_append (Zlo Zhi : ℚ) (tab : List HCell) (gs1 gs2 : List (List (ℚ × List ℚ × List ℚ)))
    (k : ℕ) (st : CState) :
    runTab Zlo Zhi tab k st (gs1 ++ gs2) =
      (runTab Zlo Zhi tab k st gs1).bind fun r ↦ runTab Zlo Zhi tab r.1 r.2 gs2 := by
  induction gs1 generalizing k st with
  | nil => simp [runTab]
  | cons grp rest ih =>
    simp only [List.cons_append, runTab]
    cases runGroup Zlo Zhi (tab.getD k HCell.dflt) (tab.getD (127 - k) HCell.dflt) k st grp with
    | none => rfl
    | some st' =>
      by_cases hc : st'.b = (k : ℚ) / 128 ∧ 1 ≤ k
      · simp only [ite_eq_left hc, ih]
      · simp only [ite_eq_right hc]
        rfl

/-- Cell `k` of the table is correct at `y`: `flatStep`, its derivative and its second derivative
are within `e0`, `e1`, `e2` of the cell's polynomials at `y - k/128`. -/
@[expose] def CellOK (ck : HCell) (k : ℕ) (y : ℝ) : Prop :=
  |flatStep y - pevalM ck.p0 (y - (k : ℝ) / 128)| ≤ ((erat ck.e0 : ℚ) : ℝ) ∧
  |deriv flatStep y - pevalM ck.p1 (y - (k : ℝ) / 128)| ≤ ((erat ck.e1 : ℚ) : ℝ) ∧
  |iteratedDeriv 2 flatStep y - pevalM ck.p2 (y - (k : ℝ) / 128)| ≤ ((erat ck.e2 : ℚ) : ℝ)

/-- A table is sound when each of its 128 cells is correct on its interval `[k/128, (k + 1)/128]`.
-/
@[expose] def TableSound (tab : List HCell) : Prop :=
  ∀ k : ℕ, k < 128 → ∀ y ∈ Icc ((k : ℝ) / 128) (((k : ℝ) + 1) / 128),
    CellOK (tab.getD k HCell.dflt) k y

/-- The invariant of the march: `0 < b ≤ 1/2`, `Flo ≤ g b ≤ Fhi`, `Ilo ≤ flatW b ≤ Ihi` and
`Ilo ≥ 0`. -/
def CInv (st : CState) : Prop :=
  0 < st.b ∧ st.b ≤ 1 / 2 ∧ bumpG st.b ≤ st.Fhi ∧ (st.Flo : ℝ) ≤ bumpG st.b ∧
    flatW st.b ≤ st.Ihi ∧ (st.Ilo : ℝ) ≤ flatW st.b ∧ 0 ≤ st.Ilo

/-- A polynomial whose `pbndL` lower bound on `[0, h]` is nonnegative is nonnegative there. -/
private theorem cellTestsLo_sound_aux0 (h : ℚ) (l : List ℚ) (hh : 0 ≤ h) (τ : ℝ)
    (hτ : τ ∈ Icc (0 : ℝ) h)
    (ht : 0 ≤ (pbndL h l).1) : 0 ≤ pevalR l τ := by
  have h1 := (pbndL_sound h l hh τ hτ).1
  have h2 : ((0 : ℚ) : ℝ) ≤ ((pbndL h l).1 : ℝ) := by exact_mod_cast ht
  push_cast at h2
  linarith
/-- The value test: from `H = 1/2 - W / Z` with bounds on `W` and `Z`, the two polynomial
inequalities give `|H - p| ≤ e`. -/
private theorem cellTestsLo_sound_auxH (H W Z Zlo Zhi Wlo Whi p e : ℝ) (hZ0 : 0 < Zlo)
    (hZlo : Zlo ≤ Z)
    (hZhi : Z ≤ Zhi) (hH : H = 1 / 2 - W / Z) (hWlo : Wlo ≤ W) (hWhi : W ≤ Whi) (hWlo0 : 0 ≤ Wlo)
    (u1 : 0 ≤ p + (e - 1 / 2) + 1 / Zhi * Wlo) (u2 : 0 ≤ -1 * (p + (-e - 1 / 2)) + -1 / Zlo * Whi) :
    |H - p| ≤ e := by
  have hZ : 0 < Z := lt_of_lt_of_le hZ0 hZlo
  have hW0 : 0 ≤ W := hWlo0.trans hWlo
  have a1 : Wlo / Zhi ≤ W / Z := div_le_div₀ hW0 hWlo hZ hZhi
  have a2 : W / Z ≤ Whi / Zlo := div_le_div₀ (hW0.trans hWhi) hWhi hZ0 hZlo
  have e1 : 1 / Zhi * Wlo = Wlo / Zhi := by ring
  have e2 : -1 / Zlo * Whi = -(Whi / Zlo) := by ring
  rw [e1] at u1
  rw [e2] at u2
  rw [hH, abs_sub_le_iff]
  constructor <;> linarith
/-- The slope test: from `D = g / Z` with `Q ≤ g ≤ P` and bounds on `Z`, the two inequalities give
`|D - p| ≤ e`. -/
private theorem cellTestsLo_sound_auxH1 (D g Z Zlo Zhi Pv Qv p e : ℝ) (hZ0 : 0 < Zlo)
    (hZlo : Zlo ≤ Z)
    (hZhi : Z ≤ Zhi) (hD : D = g / Z) (hQ : Qv ≤ g) (hP : g ≤ Pv) (hQ0 : 0 ≤ Qv)
    (u3 : 0 ≤ p + e + -1 / Zlo * Pv) (u4 : 0 ≤ -1 * (p + -e) + 1 / Zhi * Qv) :
    |D - p| ≤ e := by
  have hZ : 0 < Z := lt_of_lt_of_le hZ0 hZlo
  have hg0 : 0 ≤ g := hQ0.trans hQ
  have a1 : Qv / Zhi ≤ g / Z := div_le_div₀ hg0 hQ hZ hZhi
  have a2 : g / Z ≤ Pv / Zlo := div_le_div₀ (hg0.trans hP) hP hZ0 hZlo
  have e1 : 1 / Zhi * Qv = Qv / Zhi := by ring
  have e2 : -1 / Zlo * Pv = -(Pv / Zlo) := by ring
  rw [e1] at u4
  rw [e2] at u3
  rw [hD, abs_sub_le_iff]
  constructor <;> linarith
/-- The second-derivative test: from `D = g (r / q) / Z` with `q > 0`, `r ≥ 0`, `Q ≤ g ≤ P` and
bounds on `Z`, the two inequalities give `|D - p| ≤ e`. -/
private theorem cellTestsLo_sound_auxH2 (D g Z Zlo Zhi Pv Qv q r p e : ℝ) (hZ0 : 0 < Zlo)
    (hZlo : Zlo ≤ Z)
    (hZhi : Z ≤ Zhi) (hD : D = g * (r / q) / Z) (hq : 0 < q) (hr : 0 ≤ r)
    (hQ : Qv ≤ g) (hP : g ≤ Pv)
    (hQ0 : 0 ≤ Qv) (u5 : 0 ≤ Zlo * (q * (p + e)) + -1 * (r * Pv))
    (u6 : 0 ≤ r * Qv + -Zhi * (q * (p + -e))) :
    |D - p| ≤ e := by
  have hZ : 0 < Z := lt_of_lt_of_le hZ0 hZlo
  have hg0 : 0 ≤ g := hQ0.trans hQ
  have hqZ : 0 < q * Z := mul_pos hq hZ
  have eD : D = r * g / (q * Z) := by
    rw [hD]; field_simp
  have s1 : r * g ≤ r * Pv := mul_le_mul_of_nonneg_left hP hr
  have s1' : r * Qv ≤ r * g := mul_le_mul_of_nonneg_left hQ hr
  have hrg : 0 ≤ r * g := mul_nonneg hr hg0
  rw [eD, abs_sub_le_iff, sub_le_iff_le_add, div_le_iff₀ hqZ, sub_le_comm, le_div_iff₀ hqZ]
  constructor
  · have s2 : 0 ≤ p + e := by
      by_contra hne
      push Not at hne
      have : Zlo * (q * (p + e)) < 0 := mul_neg_of_pos_of_neg hZ0 (mul_neg_of_pos_of_neg hq hne)
      linarith
    have s3 : Zlo * (q * (p + e)) ≤ Z * (q * (p + e)) :=
      mul_le_mul_of_nonneg_right hZlo (mul_nonneg hq.le s2)
    nlinarith
  · rcases le_or_gt (p - e) 0 with hpe | hpe
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hpe hqZ.le]
    · have s3 : (p - e) * (q * Z) ≤ (p - e) * (q * Zhi) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZhi hq.le) hpe.le
      nlinarith
/-- Soundness of `cellTestsLo`: if `Q ≤ g ≤ P` and `Wlo ≤ flatW ≤ Whi` on the sub-step, then cell
`k` is correct at every point `b - τ` of it. -/
theorem cellTestsLo_sound (Zlo Zhi h b : ℚ) (k : ℕ) (P Q Wlo Whi : List ℚ) (ck : HCell)
    (hZ0 : 0 < Zlo) (hZlo : (Zlo : ℝ) ≤ flatZ) (hZhi : flatZ ≤ (Zhi : ℝ))
    (hh : 0 < h) (hb0 : 0 < b - h) (hb1 : b ≤ 1 / 2)
    (hg : ∀ τ ∈ Icc (0 : ℝ) h, pevalR Q τ ≤ bumpG ((b : ℝ) - τ) ∧ bumpG ((b : ℝ) - τ) ≤
      pevalR P τ ∧ 0 ≤ pevalR Q τ)
    (hW : ∀ τ ∈ Icc (0 : ℝ) h, pevalR Wlo τ ≤ flatW ((b : ℝ) - τ) ∧
      flatW ((b : ℝ) - τ) ≤ pevalR Whi τ ∧
      0 ≤ pevalR Wlo τ)
    (ht : cellTestsLo Zlo Zhi h b (b - (k : ℚ) / 128) P Q Wlo Whi ck = true) :
    ∀ τ ∈ Icc (0 : ℝ) h, CellOK ck k ((b : ℝ) - τ) := by
  intro τ hτ
  simp only [cellTestsLo, Bool.and_eq_true, pnonnegB, decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := ht
  have hh' : (0 : ℚ) ≤ h := hh.le
  have u1 := cellTestsLo_sound_aux0 h _ hh' τ hτ t1
  have u2 := cellTestsLo_sound_aux0 h _ hh' τ hτ t2
  have u3 := cellTestsLo_sound_aux0 h _ hh' τ hτ t3
  have u4 := cellTestsLo_sound_aux0 h _ hh' τ hτ t4
  have u5 := cellTestsLo_sound_aux0 h _ hh' τ hτ t5
  have u6 := cellTestsLo_sound_aux0 h _ hh' τ hτ t6
  simp only [pevalR_paddL, pevalR_psmulL, pevalR_pmulL, pevalR_pcompL, pevalR,
      (pevalR_qcoefL b τ).1,
    (pevalR_qcoefL b τ).2, mul_zero, add_zero] at u1 u2 u3 u4 u5 u6
  push_cast at u1 u2 u3 u4 u5 u6
  have ea : (b : ℝ) - (k : ℝ) / 128 + τ * -1 = ((b : ℝ) - τ) - (k : ℝ) / 128 := by ring
  rw [ea] at u1 u2 u3 u4 u5 u6
  obtain ⟨hgQ, hgP, hQ0⟩ := hg τ hτ
  obtain ⟨hWlo, hWhi, hWlo0⟩ := hW τ hτ
  have hbh : (0 : ℝ) < (b : ℝ) - (h : ℝ) := by
    have := (Rat.cast_lt (K := ℝ)).2 hb0; push_cast at this; linarith
  have hb1' : (b : ℝ) ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 hb1; push_cast at this; linarith
  have hy0 : 0 < (b : ℝ) - τ := by linarith [hτ.2]
  have hy1 : (b : ℝ) - τ ≤ 1 / 2 := by linarith [hτ.1]
  have hyI : (b : ℝ) - τ ∈ Ioo (0 : ℝ) 1 := ⟨hy0, by linarith⟩
  have hZ : 0 < flatZ := BoussinesqBlowup.ReducedSystem.flatZ_pos
  have hH : flatStep ((b : ℝ) - τ) = 1 / 2 - flatW ((b : ℝ) - τ) / flatZ := by
    unfold flatW; field_simp; ring
  have hD1 : deriv flatStep ((b : ℝ) - τ) = bumpG ((b : ℝ) - τ) / flatZ :=
    (flatStep_hasDerivAt_bumpG _ hyI).deriv
  have hD2 : iteratedDeriv 2 flatStep ((b : ℝ) - τ) =
      bumpG ((b : ℝ) - τ) * ((1 - 2 * ((b : ℝ) - τ)) /
        (((b : ℝ) - τ) ^ 2 * (1 - ((b : ℝ) - τ)) ^ 2)) / flatZ := by
    rw [iteratedDeriv_two_flatStep _ hyI]; rfl
  have hq : 0 < ((b : ℝ) - τ) ^ 2 * (1 - ((b : ℝ) - τ)) ^ 2 := by
    have : 0 < 1 - ((b : ℝ) - τ) := by linarith
    positivity
  have hr : 0 ≤ 1 - 2 * ((b : ℝ) - τ) := by linarith
  have hZ0' : (0 : ℝ) < Zlo := by exact_mod_cast hZ0
  refine ⟨cellTestsLo_sound_auxH _ _ _ _ _ _ _ _ _ hZ0' hZlo hZhi hH hWlo hWhi hWlo0 u1 u2,
    cellTestsLo_sound_auxH1 _ _ _ _ _ _ _ _ _ hZ0' hZlo hZhi hD1 hgQ hgP hQ0 u3 u4,
    cellTestsLo_sound_auxH2 _ _ _ _ _ _ _ _ _ _ _ hZ0' hZlo hZhi hD2 hq hr hgQ hgP hQ0 u5 u6⟩

/-- The mirrored value test: from `H = 1/2 + W / Z`, the two inequalities give `|H - p| ≤ e`. -/
private theorem cellTestsHi_sound_auxH (H W Z Zlo Zhi Wlo Whi p e : ℝ) (hZ0 : 0 < Zlo)
    (hZlo : Zlo ≤ Z)
    (hZhi : Z ≤ Zhi) (hH : H = 1 / 2 + W / Z) (hWlo : Wlo ≤ W) (hWhi : W ≤ Whi) (hWlo0 : 0 ≤ Wlo)
    (u1 : 0 ≤ p + (e - 1 / 2) + -1 / Zlo * Whi) (u2 : 0 ≤ -1 * (p + (-e - 1 / 2)) + 1 / Zhi * Wlo) :
    |H - p| ≤ e := by
  have hZ : 0 < Z := lt_of_lt_of_le hZ0 hZlo
  have hW0 : 0 ≤ W := hWlo0.trans hWlo
  have a1 : Wlo / Zhi ≤ W / Z := div_le_div₀ hW0 hWlo hZ hZhi
  have a2 : W / Z ≤ Whi / Zlo := div_le_div₀ (hW0.trans hWhi) hWhi hZ0 hZlo
  have e1 : 1 / Zhi * Wlo = Wlo / Zhi := by ring
  have e2 : -1 / Zlo * Whi = -(Whi / Zlo) := by ring
  rw [e2] at u1
  rw [e1] at u2
  rw [hH, abs_sub_le_iff]
  constructor <;> linarith
/-- The mirrored second-derivative test, with `D = -(g (r / q) / Z)`. -/
private theorem cellTestsHi_sound_auxH2 (D g Z Zlo Zhi Pv Qv q r p e : ℝ) (hZ0 : 0 < Zlo)
    (hZlo : Zlo ≤ Z)
    (hZhi : Z ≤ Zhi) (hD : D = -(g * (r / q) / Z)) (hq : 0 < q) (hr : 0 ≤ r)
    (hQ : Qv ≤ g) (hP : g ≤ Pv)
    (hQ0 : 0 ≤ Qv) (u5 : 0 ≤ Zhi * (q * (p + e)) + r * Qv)
    (u6 : 0 ≤ -Zlo * (q * (p + -e)) + -1 * (r * Pv)) :
    |D - p| ≤ e := by
  have hZ : 0 < Z := lt_of_lt_of_le hZ0 hZlo
  have hg0 : 0 ≤ g := hQ0.trans hQ
  have hqZ : 0 < q * Z := mul_pos hq hZ
  have eD : D = -(r * g) / (q * Z) := by
    rw [hD]; field_simp
  have s1 : r * g ≤ r * Pv := mul_le_mul_of_nonneg_left hP hr
  have s1' : r * Qv ≤ r * g := mul_le_mul_of_nonneg_left hQ hr
  have hrg : 0 ≤ r * g := mul_nonneg hr hg0
  rw [eD, abs_sub_le_iff, sub_le_iff_le_add, div_le_iff₀ hqZ, sub_le_comm, le_div_iff₀ hqZ]
  constructor
  · rcases le_or_gt 0 (p + e) with hpe | hpe
    · nlinarith [mul_nonneg hpe hqZ.le]
    · have s3 : (p + e) * (q * Zhi) ≤ (p + e) * (q * Z) :=
        mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left hZhi hq.le) hpe.le
      nlinarith
  · have s2 : p - e ≤ 0 := by
      by_contra hne
      push Not at hne
      have : 0 < Zlo * (q * (p - e)) := mul_pos hZ0 (mul_pos hq hne)
      linarith
    have s3 : (p - e) * (q * Z) ≤ (p - e) * (q * Zlo) :=
      mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left hZlo hq.le) s2
    nlinarith
/-- Soundness of `cellTestsHi`: under the same bounds, cell `127 - k` is correct at every point
`1 - (b - τ)` of the mirrored sub-step. -/
theorem cellTestsHi_sound (Zlo Zhi h b : ℚ) (k : ℕ) (P Q Wlo Whi : List ℚ) (ck : HCell)
    (hZ0 : 0 < Zlo) (hZlo : (Zlo : ℝ) ≤ flatZ) (hZhi : flatZ ≤ (Zhi : ℝ))
    (hh : 0 < h) (hb0 : 0 < b - h) (hb1 : b ≤ 1 / 2) (hk : k ≤ 63)
    (hg : ∀ τ ∈ Icc (0 : ℝ) h, pevalR Q τ ≤ bumpG ((b : ℝ) - τ) ∧ bumpG ((b : ℝ) - τ) ≤
      pevalR P τ ∧ 0 ≤ pevalR Q τ)
    (hW : ∀ τ ∈ Icc (0 : ℝ) h, pevalR Wlo τ ≤ flatW ((b : ℝ) - τ) ∧
      flatW ((b : ℝ) - τ) ≤ pevalR Whi τ ∧
      0 ≤ pevalR Wlo τ)
    (ht : cellTestsHi Zlo Zhi h b (((k : ℚ) + 1) / 128 - b) P Q Wlo Whi ck = true) :
    ∀ τ ∈ Icc (0 : ℝ) h, CellOK ck (127 - k) (1 - ((b : ℝ) - τ)) := by
  intro τ hτ
  simp only [cellTestsHi, Bool.and_eq_true, pnonnegB, decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := ht
  have hh' : (0 : ℚ) ≤ h := hh.le
  have u1 := cellTestsLo_sound_aux0 h _ hh' τ hτ t1
  have u2 := cellTestsLo_sound_aux0 h _ hh' τ hτ t2
  have u3 := cellTestsLo_sound_aux0 h _ hh' τ hτ t3
  have u4 := cellTestsLo_sound_aux0 h _ hh' τ hτ t4
  have u5 := cellTestsLo_sound_aux0 h _ hh' τ hτ t5
  have u6 := cellTestsLo_sound_aux0 h _ hh' τ hτ t6
  simp only [pevalR_paddL, pevalR_psmulL, pevalR_pmulL, pevalR_pcompL, pevalR,
      (pevalR_qcoefL b τ).1,
    (pevalR_qcoefL b τ).2, mul_zero, add_zero] at u1 u2 u3 u4 u5 u6
  push_cast at u1 u2 u3 u4 u5 u6
  have ea : ((k : ℝ) + 1) / 128 - (b : ℝ) + τ * 1 = (1 - ((b : ℝ) - τ)) -
      ((127 - k : ℕ) : ℝ) / 128 := by
    rw [Nat.cast_sub (by omega : k ≤ 127)]; push_cast; ring
  rw [ea] at u1 u2 u3 u4 u5 u6
  obtain ⟨hgQ, hgP, hQ0⟩ := hg τ hτ
  obtain ⟨hWlo, hWhi, hWlo0⟩ := hW τ hτ
  have hbh : (0 : ℝ) < (b : ℝ) - (h : ℝ) := by
    have := (Rat.cast_lt (K := ℝ)).2 hb0; push_cast at this; linarith
  have hb1' : (b : ℝ) ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 hb1; push_cast at this; linarith
  have hy0 : 0 < (b : ℝ) - τ := by linarith [hτ.2]
  have hy1 : (b : ℝ) - τ ≤ 1 / 2 := by linarith [hτ.1]
  have hyI : (b : ℝ) - τ ∈ Ioo (0 : ℝ) 1 := ⟨hy0, by linarith⟩
  have hZ : 0 < flatZ := BoussinesqBlowup.ReducedSystem.flatZ_pos
  obtain ⟨r0, r1, r2⟩ := flatStep_reflect ((b : ℝ) - τ)
  have hH : flatStep (1 - ((b : ℝ) - τ)) = 1 / 2 + flatW ((b : ℝ) - τ) / flatZ := by
    rw [r0]; unfold flatW; field_simp; ring
  have hD1 : deriv flatStep (1 - ((b : ℝ) - τ)) = bumpG ((b : ℝ) - τ) / flatZ := by
    rw [r1]; exact (flatStep_hasDerivAt_bumpG _ hyI).deriv
  have hD2 : iteratedDeriv 2 flatStep (1 - ((b : ℝ) - τ)) =
      -(bumpG ((b : ℝ) - τ) * ((1 - 2 * ((b : ℝ) - τ)) /
        (((b : ℝ) - τ) ^ 2 * (1 - ((b : ℝ) - τ)) ^ 2)) / flatZ) := by
    rw [r2, iteratedDeriv_two_flatStep _ hyI]; rfl
  have hq : 0 < ((b : ℝ) - τ) ^ 2 * (1 - ((b : ℝ) - τ)) ^ 2 := by
    have : 0 < 1 - ((b : ℝ) - τ) := by linarith
    positivity
  have hr : 0 ≤ 1 - 2 * ((b : ℝ) - τ) := by linarith
  have hZ0' : (0 : ℝ) < Zlo := by exact_mod_cast hZ0
  refine ⟨cellTestsHi_sound_auxH _ _ _ _ _ _ _ _ _ hZ0' hZlo hZhi hH hWlo hWhi hWlo0 u1 u2,
    cellTestsLo_sound_auxH1 _ _ _ _ _ _ _ _ _ hZ0' hZlo hZhi hD1 hgQ hgP hQ0 u3 u4,
    cellTestsHi_sound_auxH2 _ _ _ _ _ _ _ _ _ _ _ hZ0' hZlo hZhi hD2 hq hr hgQ hgP hQ0 u5 u6⟩

/-- A polynomial whose `pbndL` upper bound on `[0, h]` is nonpositive is nonpositive there. -/
private theorem subStep_sound_aux0 (h : ℚ) (l : List ℚ) (hh : 0 ≤ h) (τ : ℝ)
    (hτ : τ ∈ Icc (0 : ℝ) h)
    (ht : (pbndL h l).2 ≤ 0) : pevalR l τ ≤ 0 := by
  have h1 := (pbndL_sound h l hh τ hτ).2
  have h2 : ((pbndL h l).2 : ℝ) ≤ ((0 : ℚ) : ℝ) := by exact_mod_cast ht
  push_cast at h2
  linarith
/-- A function with nonnegative derivative on `[0, h]` is at least its value at `0` there. -/
private theorem subStep_sound_aux1 (f f' : ℝ → ℝ) (h : ℝ)
    (hf : ∀ τ ∈ Icc (0 : ℝ) h, HasDerivAt f (f' τ) τ)
    (hnn : ∀ τ ∈ Icc (0 : ℝ) h, 0 ≤ f' τ) : ∀ τ ∈ Icc (0 : ℝ) h, f 0 ≤ f τ := by
  have hmono : MonotoneOn f (Icc (0 : ℝ) h) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun u hu ↦ (hf u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hf u (interior_subset hu)).hasDerivWithinAt)
      (fun u hu ↦ hnn u (interior_subset hu))
  intro τ hτ
  exact hmono ⟨le_rfl, hτ.1.trans hτ.2⟩ hτ hτ.1
/-- Soundness of one march step: the new state satisfies `CInv` and lies strictly left of the old
one, and, once `Zlo ≤ Z ≤ Zhi` is known, both mirrored cells are correct on the stretch just
covered. -/
theorem subStep_sound (Zlo Zhi : ℚ) (ck ck' : HCell) (k : ℕ) (st st' : CState)
    (cell : ℚ × List ℚ × List ℚ)
    (hk : k ≤ 63) (hinv : CInv st) (hrun : subStep Zlo Zhi ck ck' k st cell = some st') :
    CInv st' ∧ st'.b < st.b ∧
      ((0 < Zlo ∧ (Zlo : ℝ) ≤ flatZ ∧ flatZ ≤ (Zhi : ℝ)) →
        ∀ y ∈ Icc (st'.b : ℝ) st.b, CellOK ck k y ∧ CellOK ck' (127 - k) (1 - y)) := by
  obtain ⟨h, P, Q⟩ := cell
  obtain ⟨hb, hbhalf, hFhi, hFlo, hIhi, hIlo, hIlo0⟩ := hinv
  unfold subStep at hrun
  simp only at hrun
  split_ifs at hrun with hc
  simp only [Option.some.injEq] at hrun
  subst hrun
  obtain ⟨hh, hb0, cP0, cDP, cQ0, cDQ, cQnn, cLo, cHi⟩ := hc
  have hh' : (0 : ℚ) ≤ h := hh.le
  set b : ℚ := st.b
  have hbh : (0 : ℝ) < (b : ℝ) - (h : ℝ) := by
    have := (Rat.cast_lt (K := ℝ)).2 hb0; push_cast at this; linarith
  have hb1' : (b : ℝ) ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 hbhalf; push_cast at this; linarith
  have hyI : ∀ τ ∈ Icc (0 : ℝ) h, (b : ℝ) - τ ∈ Ioo (0 : ℝ) 1 := fun τ hτ ↦
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hP0 : bumpG (b : ℝ) ≤ pevalR P 0 := by
    have e := pevalR_ratCast P 0
    push_cast at e
    rw [e]
    exact hFhi.trans (by exact_mod_cast cP0)
  have hQ0 : pevalR Q 0 ≤ bumpG (b : ℝ) := by
    have e := pevalR_ratCast Q 0
    push_cast at e
    rw [e]
    exact hFlo.trans' (by exact_mod_cast cQ0)
  have hP : ∀ τ ∈ Icc (0 : ℝ) h, bumpG ((b : ℝ) - τ) ≤ pevalR P τ :=
    cell_upper b h P hh hb0 hbhalf hP0 (fun t ht ↦ cellTestsLo_sound_aux0 h _ hh' t ht cDP)
  have hQ : ∀ τ ∈ Icc (0 : ℝ) h, pevalR Q τ ≤ bumpG ((b : ℝ) - τ) :=
    cell_lower b h Q hh hb0 hbhalf hQ0 (fun t ht ↦ subStep_sound_aux0 h _ hh' t ht cDQ)
  have hQnn : ∀ τ ∈ Icc (0 : ℝ) h, 0 ≤ pevalR Q τ :=
    fun t ht ↦ cellTestsLo_sound_aux0 h _ hh' t ht cQnn
  have hg : ∀ τ ∈ Icc (0 : ℝ) h, pevalR Q τ ≤ bumpG ((b : ℝ) - τ) ∧
      bumpG ((b : ℝ) - τ) ≤ pevalR P τ ∧
      0 ≤ pevalR Q τ := fun τ hτ ↦ ⟨hQ τ hτ, hP τ hτ, hQnn τ hτ⟩
  have hWd : ∀ τ ∈ Icc (0 : ℝ) h,
      HasDerivAt (fun u : ℝ ↦ flatW ((b : ℝ) - u)) (bumpG ((b : ℝ) - τ)) τ := by
    intro τ hτ
    have h1 := flatW_hasDerivAt ((b : ℝ) - τ) (hyI τ hτ)
    have h2 : HasDerivAt (fun u : ℝ ↦ (b : ℝ) - u) (-1) τ := by
      simpa using (hasDerivAt_id τ).const_sub (b : ℝ)
    have h3 := h1.comp τ h2
    have e : -bumpG ((b : ℝ) - τ) * -1 = bumpG ((b : ℝ) - τ) := by ring
    rw [e] at h3
    exact h3
  have hWhi : ∀ τ ∈ Icc (0 : ℝ) h, flatW ((b : ℝ) - τ) ≤ (st.Ihi : ℝ) + pevalR (pantiL P) τ := by
    have hm := subStep_sound_aux1 (fun u ↦ pevalR (pantiL P) u - flatW ((b : ℝ) - u))
      (fun u ↦ pevalR P u - bumpG ((b : ℝ) - u)) h
      (fun u hu ↦ (pevalR_pantiL_hasDerivAt P u).sub (hWd u hu))
      (fun u hu ↦ sub_nonneg.2 (hP u hu))
    intro τ hτ
    have := hm τ hτ
    simp only [pevalR_pantiL_zero, sub_zero, zero_sub] at this
    linarith
  have hWlo : ∀ τ ∈ Icc (0 : ℝ) h, (st.Ilo : ℝ) + pevalR (pantiL Q) τ ≤ flatW ((b : ℝ) - τ) := by
    have hm := subStep_sound_aux1 (fun u ↦ flatW ((b : ℝ) - u) - pevalR (pantiL Q) u)
      (fun u ↦ bumpG ((b : ℝ) - u) - pevalR Q u) h
      (fun u hu ↦ (hWd u hu).sub (pevalR_pantiL_hasDerivAt Q u))
      (fun u hu ↦ sub_nonneg.2 (hQ u hu))
    intro τ hτ
    have := hm τ hτ
    simp only [pevalR_pantiL_zero, sub_zero] at this
    linarith
  have hAQ : ∀ τ ∈ Icc (0 : ℝ) h, 0 ≤ pevalR (pantiL Q) τ := by
    have hm := subStep_sound_aux1 (fun u ↦ pevalR (pantiL Q) u) (fun u ↦ pevalR Q u) h
      (fun u _ ↦ pevalR_pantiL_hasDerivAt Q u) hQnn
    intro τ hτ
    have := hm τ hτ
    simpa only [pevalR_pantiL_zero] using this
  have hIlo0' : (0 : ℝ) ≤ st.Ilo := by exact_mod_cast hIlo0
  have hW : ∀ τ ∈ Icc (0 : ℝ) h, pevalR (paddL [st.Ilo] (pantiL Q)) τ ≤ flatW ((b : ℝ) - τ) ∧
      flatW ((b : ℝ) - τ) ≤ pevalR (paddL [st.Ihi] (pantiL P)) τ ∧
      0 ≤ pevalR (paddL [st.Ilo] (pantiL Q)) τ := by
    intro τ hτ
    simp only [pevalR_paddL, pevalR, mul_zero, add_zero]
    exact ⟨hWlo τ hτ, hWhi τ hτ, by linarith [hAQ τ hτ]⟩
  have hhI : (h : ℝ) ∈ Icc (0 : ℝ) h := ⟨by exact_mod_cast hh', le_rfl⟩
  refine ⟨⟨hb0, by simp only; linarith, ?_, ?_, ?_, ?_, ?_⟩, by simp only; linarith, ?_⟩
  · have := hP h hhI
    have e := pevalR_ratCast P h
    simp only; push_cast; rw [← e]; exact this
  · have := hQ h hhI
    have e := pevalR_ratCast Q h
    simp only; push_cast; rw [← e]; exact this
  · have := hWhi h hhI
    have e := pevalR_ratCast (pantiL P) h
    simp only; push_cast; rw [← e]; exact this
  · have := hWlo h hhI
    have e := pevalR_ratCast (pantiL Q) h
    simp only; push_cast; rw [← e]; exact this
  · have := hAQ h hhI
    have e := pevalR_ratCast (pantiL Q) h
    rw [e] at this
    have : (0 : ℚ) ≤ pevalQ (pantiL Q) h := by exact_mod_cast this
    simp only; linarith
  · rintro ⟨hZ0, hZlo, hZhi⟩ y hy
    simp only at hy
    push_cast at hy
    have hτ : (b : ℝ) - y ∈ Icc (0 : ℝ) h := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have e : (b : ℝ) - ((b : ℝ) - y) = y := by ring
    have c1 := cellTestsLo_sound Zlo Zhi h b k P Q _ _ ck hZ0 hZlo hZhi hh hb0 hbhalf hg hW cLo _ hτ
    have c2 := cellTestsHi_sound Zlo Zhi h b k P Q _ _ ck' hZ0 hZlo hZhi hh hb0 hbhalf
        hk hg hW cHi _ hτ
    rw [e] at c1 c2
    exact ⟨c1, c2⟩

/-- Soundness of `runGroup`: the invariant is kept, `b` does not increase, and the mirrored cells
are correct on the stretch covered. -/
theorem runGroup_sound (Zlo Zhi : ℚ) (ck ck' : HCell) (k : ℕ) (hk : k ≤ 63)
    (cells : List (ℚ × List ℚ × List ℚ)) :
    ∀ st st' : CState, CInv st → runGroup Zlo Zhi ck ck' k st cells = some st' →
      CInv st' ∧ st'.b ≤ st.b ∧
        ((0 < Zlo ∧ (Zlo : ℝ) ≤ flatZ ∧ flatZ ≤ (Zhi : ℝ)) → st'.b < st.b →
          ∀ y ∈ Icc (st'.b : ℝ) st.b, CellOK ck k y ∧ CellOK ck' (127 - k) (1 - y)) := by
  induction cells with
  | nil =>
    intro st st' hinv hrun
    simp only [runGroup, Option.some.injEq] at hrun
    subst hrun
    exact ⟨hinv, le_rfl, fun _ hlt ↦ absurd hlt (lt_irrefl _)⟩
  | cons cell cells ih =>
    intro st st' hinv hrun
    simp only [runGroup] at hrun
    rcases hsub : subStep Zlo Zhi ck ck' k st cell with _ | st1
    · rw [hsub] at hrun
      simp at hrun
    · rw [hsub] at hrun
      simp only at hrun
      obtain ⟨hinv1, hlt1, hcov1⟩ := subStep_sound Zlo Zhi ck ck' k st st1 cell hk hinv hsub
      obtain ⟨hinv', hle', hcov'⟩ := ih st1 st' hinv1 hrun
      refine ⟨hinv', hle'.trans hlt1.le, fun hZ _ y hy ↦ ?_⟩
      by_cases hy1 : (st1.b : ℝ) ≤ y
      · exact hcov1 hZ y ⟨hy1, hy.2⟩
      · push Not at hy1
        have hlt : st'.b < st1.b := by
          by_contra h
          push Not at h
          have h' : ((st1.b : ℚ) : ℝ) ≤ st'.b := by exact_mod_cast h
          linarith [hy.1]
        exact hcov' hZ hlt y ⟨hy.1, hy1.le⟩

/-- Soundness of `runTab`: starting at `(k + 1)/128` with the invariant, the march ends at some
`(k' + 1)/128` with `k' ≤ k`, and every cell pair `j`, `127 - j` with `k' < j ≤ k` is correct on its
interval, given `Zlo ≤ Z ≤ Zhi`. -/
theorem runTab_sound (Zlo Zhi : ℚ) (tab : List HCell) (gs : List (List (ℚ × List ℚ × List ℚ))) :
    ∀ (k : ℕ) (st : CState) (k' : ℕ) (st' : CState), CInv st → st.b = ((k : ℚ) + 1) / 128 → k ≤ 63 →
      runTab Zlo Zhi tab k st gs = some (k', st') →
      CInv st' ∧ st'.b = ((k' : ℚ) + 1) / 128 ∧ k' ≤ k ∧
        ((0 < Zlo ∧ (Zlo : ℝ) ≤ flatZ ∧ flatZ ≤ (Zhi : ℝ)) →
          ∀ j : ℕ, k' < j → j ≤ k → ∀ y ∈ Icc ((j : ℝ) / 128) (((j : ℝ) + 1) / 128),
            CellOK (tab.getD j HCell.dflt) j y ∧
            CellOK (tab.getD (127 - j) HCell.dflt) (127 - j) (1 - y)) := by
  induction gs with
  | nil =>
    intro k st k' st' hinv hb _ hrun
    simp only [runTab, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨hinv, hb, le_rfl, fun _ j hj1 hj2 ↦ absurd (lt_of_lt_of_le hj1 hj2) (lt_irrefl _)⟩
  | cons grp rest ih =>
    intro k st k' st' hinv hb hk hrun
    simp only [runTab] at hrun
    rcases hrg : runGroup Zlo Zhi (tab.getD k HCell.dflt) (tab.getD (127 - k) HCell.dflt) k st
        grp with _ | st1
    · rw [hrg] at hrun
      simp at hrun
    · rw [hrg] at hrun
      simp only at hrun
      by_cases hc : st1.b = (k : ℚ) / 128 ∧ 1 ≤ k
      · rw [ite_eq_left hc] at hrun
        obtain ⟨hb1, hk1⟩ := hc
        obtain ⟨hinv1, -, hcov1⟩ :=
          runGroup_sound Zlo Zhi (tab.getD k HCell.dflt) (tab.getD (127 - k) HCell.dflt) k hk grp
            st st1 hinv hrg
        have hb1' : st1.b = (((k - 1 : ℕ) : ℚ) + 1) / 128 := by
          rw [hb1, Nat.cast_sub hk1]
          push_cast
          ring
        obtain ⟨hinv', hb', hk', hcov'⟩ := ih (k - 1) st1 k' st' hinv1 hb1' (by omega) hrun
        refine ⟨hinv', hb', by omega, fun hZ j hj1 hj2 y hy ↦ ?_⟩
        by_cases hjk : j = k
        · subst hjk
          have hlt : st1.b < st.b := by
            rw [hb1, hb]
            linarith
          have hy' : y ∈ Icc ((st1.b : ℚ) : ℝ) ((st.b : ℚ) : ℝ) := by
            rw [hb1, hb]
            push_cast
            exact hy
          exact hcov1 hZ hlt y hy'
        · exact hcov' hZ j hj1 (by omega) y hy
      · rw [ite_eq_right hc] at hrun
        simp at hrun

/-- If `lo ≤ p ≤ hi`, `hi - e ≤ L ≤ v ≤ U ≤ lo + e`, then `|v - p| ≤ e`. -/
private theorem tailOK_sound_aux (v p e lo hi L U : ℝ) (hlo : lo ≤ p) (hhi : p ≤ hi)
    (h1 : hi - e ≤ L)
    (h2 : U ≤ lo + e) (hL : L ≤ v) (hU : v ≤ U) : |v - p| ≤ e := by
  rw [abs_le]
  constructor <;> linarith
/-- Soundness of `tailOK`: with `g (KA/128) ≤ Fa` and `Zlo ≤ Z`, the `KA` outermost cells at each
end are correct, by the tail bounds on `flatStep` and its first two derivatives. -/
theorem tailOK_sound (KA : ℕ) (Zlo Fa : ℚ) (tab : List HCell) (hKA1 : 1 ≤ KA) (hKA2 : KA ≤ 25)
    (hZ0 : 0 < Zlo) (hZlo : (Zlo : ℝ) ≤ flatZ) (hFa : bumpG ((KA : ℝ) / 128) ≤ (Fa : ℝ))
    (ht : tailOK KA ((KA : ℚ) / 128 * Fa / Zlo) (Fa / Zlo)
      (Fa / (((KA : ℚ) / 128) ^ 2 * (1 - (KA : ℚ) / 128) ^ 2 * Zlo)) tab = true) :
    ∀ k : ℕ, k < KA →
      (∀ y ∈ Icc ((k : ℝ) / 128) (((k : ℝ) + 1) / 128), CellOK (tab.getD k HCell.dflt) k y) ∧
      (∀ y ∈ Icc (((127 - k : ℕ) : ℝ) / 128) ((((127 - k : ℕ) : ℝ) + 1) / 128),
        CellOK (tab.getD (127 - k) HCell.dflt) (127 - k) y) := by
  intro k hk
  have hk127 : k ≤ 127 := by omega
  have hKA25 : (KA : ℝ) ≤ 25 := by exact_mod_cast hKA2
  have hk1 : (k : ℝ) + 1 ≤ KA := by exact_mod_cast hk
  have ha0 : 0 < (KA : ℝ) / 128 := by positivity
  have ha5 : (KA : ℝ) / 128 ≤ 1 / 5 := by linarith
  have ha2 : (KA : ℝ) / 128 ≤ 1 / 2 := by linarith
  have ha1 : 0 < 1 - (KA : ℝ) / 128 := by linarith
  have hFa0 : 0 ≤ (Fa : ℝ) := (Real.exp_pos _).le.trans hFa
  have hZlo0 : (0 : ℝ) < Zlo := by exact_mod_cast hZ0
  have htc := List.all_eq_true.1 ht k (List.mem_range.2 hk)
  simp only [tailCellOK, decide_eq_true_eq] at htc
  obtain ⟨h1, h2, h3, h4, h5, h6, h1', h2', h3', h4', h5', h6'⟩ := htc
  have hT0 : (KA : ℝ) / 128 * Fa / flatZ ≤ (((KA : ℚ) / 128 * Fa / Zlo : ℚ) : ℝ) := by
    push_cast
    exact div_le_div_of_nonneg_left (by positivity) hZlo0 hZlo
  have hT1 : (Fa : ℝ) / flatZ ≤ ((Fa / Zlo : ℚ) : ℝ) := by
    push_cast
    exact div_le_div_of_nonneg_left hFa0 hZlo0 hZlo
  have hT2 : (Fa : ℝ) / (((KA : ℝ) / 128) ^ 2 * (1 - (KA : ℝ) / 128) ^ 2 * flatZ)
      ≤ ((Fa / (((KA : ℚ) / 128) ^ 2 * (1 - (KA : ℚ) / 128) ^ 2 * Zlo) : ℚ) : ℝ) := by
    push_cast
    apply div_le_div_of_nonneg_left hFa0 (by positivity)
    exact mul_le_mul_of_nonneg_left hZlo (by positivity)
  have h128 : (0 : ℚ) ≤ 1 / 128 := by norm_num
  have left : ∀ y ∈ Icc ((k : ℝ) / 128) (((k : ℝ) + 1) / 128),
      CellOK (tab.getD k HCell.dflt) k y := by
    intro y hy
    have hy0 : 0 ≤ y := le_trans (by positivity) hy.1
    have hya : y ≤ (KA : ℝ) / 128 := le_trans hy.2 (by linarith)
    have hty : y - (k : ℝ) / 128 ∈ Icc (0 : ℝ) ((1 / 128 : ℚ) : ℝ) :=
      ⟨by linarith [hy.1], by push_cast; linarith [hy.2]⟩
    obtain ⟨hH0, hH1⟩ := flatStep_tail _ _ ha0 ha2 hFa y hy0 hya
    obtain ⟨hD0, hD1⟩ := deriv_flatStep_tail _ _ ha2 hFa y hya
    obtain ⟨hE0, hE1⟩ := iteratedDeriv_two_flatStep_tail _ _ ha5 hFa y hya
    have hb0 := pbndL_sound (1 / 128) (toQ (tab.getD k HCell.dflt).p0) h128 _ hty
    have hb1 := pbndL_sound (1 / 128) (toQ (tab.getD k HCell.dflt).p1) h128 _ hty
    have hb2 := pbndL_sound (1 / 128) (toQ (tab.getD k HCell.dflt).p2) h128 _ hty
    refine ⟨tailOK_sound_aux _ _ _ _ _ _ _ hb0.1 hb0.2 (by exact_mod_cast h1)
        (by exact_mod_cast h2) hH0
        (hH1.trans hT0),
      tailOK_sound_aux _ _ _ _ _ _ _ hb1.1 hb1.2 (by exact_mod_cast h3) (by exact_mod_cast h4) hD0
        (hD1.trans hT1),
      tailOK_sound_aux _ _ _ _ _ _ _ hb2.1 hb2.2 (by exact_mod_cast h5) (by exact_mod_cast h6) hE0
        (hE1.trans hT2)⟩
  refine ⟨left, ?_⟩
  intro y' hy'
  rw [Nat.cast_sub hk127] at hy'
  push_cast at hy'
  have hy0 : 0 ≤ 1 - y' := by linarith [hy'.2]
  have hya : 1 - y' ≤ (KA : ℝ) / 128 := by linarith [hy'.1]
  have hty : y' - ((127 - k : ℕ) : ℝ) / 128 ∈ Icc (0 : ℝ) ((1 / 128 : ℚ) : ℝ) := by
    rw [Nat.cast_sub hk127]
    push_cast
    exact ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
  obtain ⟨hH0, hH1⟩ := flatStep_tail _ _ ha0 ha2 hFa (1 - y') hy0 hya
  obtain ⟨hD0, hD1⟩ := deriv_flatStep_tail _ _ ha2 hFa (1 - y') hya
  obtain ⟨hE0, hE1⟩ := iteratedDeriv_two_flatStep_tail _ _ ha5 hFa (1 - y') hya
  obtain ⟨hr0, hr1, hr2⟩ := flatStep_reflect (1 - y')
  rw [show (1 : ℝ) - (1 - y') = y' by ring] at hr0 hr1 hr2
  have hb0 := pbndL_sound (1 / 128) (toQ (tab.getD (127 - k) HCell.dflt).p0) h128 _ hty
  have hb1 := pbndL_sound (1 / 128) (toQ (tab.getD (127 - k) HCell.dflt).p1) h128 _ hty
  have hb2 := pbndL_sound (1 / 128) (toQ (tab.getD (127 - k) HCell.dflt).p2) h128 _ hty
  refine ⟨tailOK_sound_aux _ _ _ _ _ (1 - (((KA : ℚ) / 128 * Fa / Zlo : ℚ) : ℝ)) 1 hb0.1 hb0.2
      (by exact_mod_cast h1') (by exact_mod_cast h2')
      (by rw [hr0]; linarith [hH1.trans hT0]) (by rw [hr0]; linarith),
    tailOK_sound_aux _ _ _ _ _ 0 ((Fa / Zlo : ℚ) : ℝ) hb1.1 hb1.2 (by exact_mod_cast h3')
      (by exact_mod_cast h4')
      (by rw [hr1]; exact hD0) (by rw [hr1]; exact hD1.trans hT1),
    tailOK_sound_aux _ _ _ _ _
      (-((Fa / (((KA : ℚ) / 128) ^ 2 * (1 - (KA : ℚ) / 128) ^ 2 * Zlo) : ℚ) : ℝ)) 0
      hb2.1 hb2.2 (by exact_mod_cast h5') (by exact_mod_cast h6')
      (by rw [hr2]; linarith [hE1.trans hT2]) (by rw [hr2]; linarith)⟩

/-- Soundness of the table certificate: a table accepted by `tableCertOK` is sound, and
`Zlo ≤ Z ≤ Zhi`. -/
theorem tableCertOK_sound (KA : ℕ) (Zlo Zhi : ℚ) (gData : List (List (ℚ × List ℚ × List ℚ)))
    (tab : List HCell) (h : tableCertOK KA Zlo Zhi gData tab = true) :
    TableSound tab ∧ (Zlo : ℝ) ≤ flatZ ∧ flatZ ≤ (Zhi : ℝ) := by
  unfold tableCertOK at h
  rcases hr : runTab Zlo Zhi tab 63 ⟨1 / 2, expNeg4Hi, expNeg4Lo, 0, 0⟩ gData with _ | ⟨k', st⟩
  · rw [hr] at h
    simp at h
  rw [hr] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hKA1, hKA2, hZ0, -⟩, ⟨hk', hb, hIlo, hIhi⟩, htail⟩ := h
  obtain ⟨e4, hlo4, hhi4⟩ := exp_neg_four_mem
  have hhalf : bumpG (((1 / 2 : ℚ)) : ℝ) = Real.exp (-4) := by
    rw [← e4]; push_cast; rfl
  have hW : flatW (((1 / 2 : ℚ)) : ℝ) = 0 := by
    push_cast
    exact flatW_hasDerivAt_aux
  have hinit : CInv ⟨1 / 2, expNeg4Hi, expNeg4Lo, 0, 0⟩ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (0 : ℚ) < 1 / 2
      norm_num
    · change (1 / 2 : ℚ) ≤ 1 / 2
      norm_num
    · change bumpG (((1 / 2 : ℚ)) : ℝ) ≤ ((expNeg4Hi : ℚ) : ℝ)
      rw [hhalf]; exact hhi4
    · change ((expNeg4Lo : ℚ) : ℝ) ≤ bumpG (((1 / 2 : ℚ)) : ℝ)
      rw [hhalf]; exact hlo4
    · change flatW (((1 / 2 : ℚ)) : ℝ) ≤ ((0 : ℚ) : ℝ)
      rw [hW, Rat.cast_zero]
    · change ((0 : ℚ) : ℝ) ≤ flatW (((1 / 2 : ℚ)) : ℝ)
      rw [hW, Rat.cast_zero]
    · change (0 : ℚ) ≤ 0
      exact le_rfl
  obtain ⟨hinv, -, -, hcells⟩ :=
    runTab_sound Zlo Zhi tab gData 63 _ k' st hinit (by norm_num) le_rfl hr
  obtain ⟨hb0, hbh, hFhi, -, hIhiW, hIloW, -⟩ := hinv
  have hbR : ((st.b : ℚ) : ℝ) = (KA : ℝ) / 128 := by
    rw [hb]; push_cast; rfl
  have hb0R : (0 : ℝ) < (st.b : ℝ) := by exact_mod_cast hb0
  have hbhR : ((st.b : ℚ) : ℝ) ≤ 1 / 2 := by
    have h1 := (Rat.cast_le (K := ℝ)).2 hbh; push_cast at h1; exact h1
  have hWeq := flatW_eq (st.b : ℝ) ⟨hb0R.le, by linarith⟩
  obtain ⟨hI0, hI1⟩ := bumpG_tail (st.b : ℝ) (st.Fhi : ℝ) hb0R hbhR hFhi
  have hZlo : (Zlo : ℝ) ≤ flatZ := by
    have h1 := (Rat.cast_le (K := ℝ)).2 hIlo
    push_cast at h1
    linarith
  have hZhi : flatZ ≤ (Zhi : ℝ) := by
    have h1 := (Rat.cast_le (K := ℝ)).2 hIhi
    push_cast at h1
    rw [← hbR] at h1
    linarith
  have hFa : bumpG ((KA : ℝ) / 128) ≤ (st.Fhi : ℝ) := by rw [← hbR]; exact hFhi
  have htl := tailOK_sound KA Zlo st.Fhi tab hKA1 hKA2 hZ0 hZlo hFa htail
  have hZ : 0 < Zlo ∧ (Zlo : ℝ) ≤ flatZ ∧ flatZ ≤ (Zhi : ℝ) := ⟨hZ0, hZlo, hZhi⟩
  refine ⟨?_, hZlo, hZhi⟩
  intro k hk y hy
  by_cases h1 : k < KA
  · exact (htl k h1).1 y hy
  by_cases h2 : k ≤ 63
  · exact (hcells hZ k (by omega) h2 y hy).1
  by_cases h3 : k ≤ 127 - KA
  · have hy' : 1 - y ∈ Icc (((127 - k : ℕ) : ℝ) / 128) ((((127 - k : ℕ) : ℝ) + 1) / 128) := by
      rw [Nat.cast_sub (by omega : k ≤ 127)]
      push_cast
      constructor
      · linarith [hy.2]
      · linarith [hy.1]
    have hc := (hcells hZ (127 - k) (by omega) (by omega) (1 - y) hy').2
    rwa [show 127 - (127 - k) = k from by omega, sub_sub_cancel] at hc
  · have hc := (htl (127 - k) (by omega)).2
    rw [show 127 - (127 - k) = k from by omega] at hc
    exact hc y hy

end BoussinesqBlowup.Num
