/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.SpecialFunctions.SphericalBessel.DerivativeBounds
public import PDE.Analysis.SpecialFunctions.SphericalBessel.Enclosure
public import CAS.Continuum.TaylorJet
public import Upstream.SymLean.Numerics.NatHorner
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.List.GetD
public import Mathlib.Data.List.Iterate
public import Mathlib.Data.Rat.Cast.Order

/-!
# Values of `j_l` at all nodes of a cell from one centre: programs for the kernel

## Motivation

A quadrature of the Stokes modes of a ball needs `j_l` at tens of thousands of nodes and for a
hundred degrees. A certified series at every node costs too much. Can one centre serve all the
nodes near it, for all degrees at once, with a proved error and by a computation that the kernel
can run?

## The idea

At a rational centre `a` take enclosures of `j_0(a), …, j_{N-1}(a)` and their midpoints. The
ladder `(2l + 1) j_l' = l j_{l-1} - (l + 1) j_{l+1}` turns the row of the values into the row of
the first derivatives, then of the second derivatives, and so on. This gives a table of `d + 1`
rows, computed once for the centre in exact rational arithmetic. At a node `a + h` the Taylor
sum `∑_{k ≤ d} (row k)_l hᵏ/k!` is then within `3 ε + |h|^(d+1)/(d + 1)!` of `j_l(a + h)` when
`|h| ≤ 1` and `ε` bounds the half-widths of the enclosures at the centre: the ladder does not
increase the error of the centre values, and every derivative of `j_l` is at most `1`. The work
at a node is one sum of `d + 1` terms. For many nodes the coefficients are scaled by `2^s`,
floored once, and the sum is Horner's rule on integers or on natural numbers.

## Main results

* `sphericalBesselLadderRow`, `sphericalBesselLadderTable`, `sphericalBesselCellSum`: the
  program. `getD_iterate_sphericalBesselLadderRow` (all rows `v`, all `k`, all `l` with
  `l + k` inside the row): the rows of the table are the iterated ladder
  `sphericalBesselLadder` of `DerivativeBounds`.
* `abs_getD_sphericalBesselLadderTable_sub_iteratedDeriv_le` (all rows `v` within `ε` of the
  centre values at a real centre `a`, all `k ≤ d`, all `l` with `l + k` inside the row): entry
  `l` of row `k` of the table is within `ε` of `j_l⁽ᵏ⁾(a)`.
* `abs_sphericalBesselCellSum_sub_le` (all rows `v` within `ε` of the centre values, all `l`,
  `d` with `l + d` inside the row, all rational `a` and `|h| ≤ 1`): the Taylor sum of the table
  is within `3 ε + |h|^(d+1)/(d + 1)!` of `j_l(a + h)`.
* `sphericalBesselCentreValues`, `sphericalBesselCentreCheck`,
  `abs_getD_sphericalBesselCentreValues_sub_le` (all `N`, all rational `a`, `ε`): the midpoints
  of the enclosures `sphericalBesselInterval` are within `ε` of `j_n(a)` once the check of the
  widths passes.
* `abs_sphericalBesselJ_sub_le_of_cellCheck` (all `N`, `l`, `d` with `l + d < N`, all rational
  `a`, `ε`, `δ`, all lists of nodes): the kernel form. Two Boolean checks give
  `|j_l(a + h) - c| ≤ δ` for every pair `(h, c)` of the list.
* `abs_sphericalBesselJ_sub_le_of_cellCheck_of_near` (the same, all real `y`): a point `y`
  within `η` of the node `a + h` has `|j_l(y) - c| ≤ δ + η`. This is the form for arguments
  `α r` with an irrational root `α`.
* `sphericalBesselCellInt`, `abs_sphericalBesselCellInt_sub_le` (all `N`, `l`, `d` with
  `l + d < N`, all rational `a`, all `m > 0`, all scales `2^s`, all integers `|i| ≤ m`): the
  fixed-point form. After one check of the centre, the integer value at the node `a + i/m`,
  computed by Horner's rule on the floors of the scaled Taylor coefficients and divided by
  `2^s`, is within `(d + 1) mᵈ/2^s + 3 ε + |i/m|^(d+1)/(d + 1)!` of `j_l(a + i/m)`.
* `sphericalBesselCellNatParts`, `sphericalBesselCellNat`, `sphericalBesselCellNat_eq`,
  `abs_sphericalBesselCellNat_sub_le` (the same scope, natural numbers `i ≤ m` on either side
  of the centre): the same integers as differences of two natural numbers computed with
  Horner's rule on natural numbers, the form for many nodes.
  `abs_sphericalBesselCellNat_sub_le_of_near` (the same, all real `y`): a point within `η` of
  the node costs `η` more, which covers arguments `α r` with `α` known to a tolerance.

## Relations

The Horner recurrences are `CAS.Continuum.finiteHornerEval` of SymLean and
`CAS.Numerics.natHornerDown` of `Numerics.NatHorner`.
Uses `abs_sum_iterate_sphericalBesselLadder_sub_le` of `DerivativeBounds` (the Taylor cell bound
with the ladder), `sphericalBesselInterval_sound` of `SphericalBessel.Enclosure` for the centre,
and `abs_sphericalBesselJ_sub_le` of `SphericalBessel.Bounds` for nearby points.
`sphericalBesselIntervalOn` of `SphericalBessel.Enclosure` is the case `d = 0` with the
Lipschitz bound in place of the Taylor remainder.

## What stays open

The table of a centre is a list of rows of rational numbers. The rational sum at a node
(`sphericalBesselCellSum`) is slow for many nodes; the fixed-point form on natural numbers
(`sphericalBesselCellNat`) is the one for grids. A version that evaluates all nodes of a cell
at once on packed rows is not written. The bound `3 ε` uses `|h| ≤ 1`; for longer cells the
factor is `e^{|h|}`.
-/

@[expose] public section

namespace PDE.Analysis.SpecialFunctions

/-! ### The ladder on rows of rational numbers -/

/-- One step of the ladder on the row of the values of the degrees `0, …, N - 1`: entry `l`
becomes `(l v_{l-1} - (l + 1) v_{l+1}) / (2l + 1)`. Entries outside the row count as `0`, so
the last entry of the result is not a ladder value. -/
def sphericalBesselLadderRow (v : List ℚ) : List ℚ :=
  (List.range v.length).map fun (l : ℕ) ↦
    ((l : ℚ) * v.getD (l - 1) 0 - ((l : ℚ) + 1) * v.getD (l + 1) 0) / (2 * (l : ℚ) + 1)

/-- The ladder step keeps the length of the row. -/
@[simp]
theorem length_sphericalBesselLadderRow (v : List ℚ) :
    (sphericalBesselLadderRow v).length = v.length := by
  simp [sphericalBesselLadderRow]

/-- The entries of the ladder step, for every index inside the row. -/
theorem getD_sphericalBesselLadderRow {v : List ℚ} {l : ℕ} (hl : l < v.length) :
    (sphericalBesselLadderRow v).getD l 0 =
      ((l : ℚ) * v.getD (l - 1) 0 - ((l : ℚ) + 1) * v.getD (l + 1) 0) / (2 * (l : ℚ) + 1) := by
  unfold sphericalBesselLadderRow
  conv_lhs =>
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hl, Option.map_some,
      Option.getD_some]

/-- The iterated ladder step keeps the length of the row. -/
theorem length_iterate_sphericalBesselLadderRow (k : ℕ) (v : List ℚ) :
    (sphericalBesselLadderRow^[k] v).length = v.length := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', length_sphericalBesselLadderRow, ih]

/-- **The rows are the ladder.** For every row `v`, every `k` and every `l` with
`l + k < length v`, entry `l` of the ladder step applied `k` times is entry `l` of the ladder
`sphericalBesselLadder` applied `k` times to the sequence `n ↦ v_n`. The condition keeps the
entries that the truncation of the row has not touched. -/
theorem getD_iterate_sphericalBesselLadderRow (v : List ℚ) (k : ℕ) {l : ℕ}
    (hl : l + k < v.length) :
    (((sphericalBesselLadderRow^[k] v).getD l 0 : ℚ) : ℝ) =
      (sphericalBesselLadder^[k] fun n ↦ ((v.getD n 0 : ℚ) : ℝ)) l := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    have hlen : l < (sphericalBesselLadderRow^[k] v).length := by
      rw [length_iterate_sphericalBesselLadderRow]
      omega
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      getD_sphericalBesselLadderRow hlen, sphericalBesselLadder]
    push_cast
    rw [ih (l := l - 1) (by omega), ih (l := l + 1) (by omega)]

/-- The table of the rows `v, D v, …, Dᵈ v` of the ladder step `D`. -/
def sphericalBesselLadderTable (v : List ℚ) (d : ℕ) : List (List ℚ) :=
  List.iterate sphericalBesselLadderRow v (d + 1)

/-- Row `k ≤ d` of the table is the ladder step applied `k` times. -/
theorem getD_sphericalBesselLadderTable (v : List ℚ) {d k : ℕ} (hk : k ≤ d) :
    (sphericalBesselLadderTable v d).getD k [] = sphericalBesselLadderRow^[k] v := by
  unfold sphericalBesselLadderTable
  rw [List.getD_eq_getElem?_getD, List.getElem?_iterate _ _ _ _ (by omega), Option.getD_some]

/-- **The table holds the derivatives at the centre.** Let the row `v` be within `ε` of the
centre values `j_n(a)`, `n < length v`, at a real centre `a`. Then for every `k ≤ d` and every
`l` with `l + k < length v`, entry `l` of row `k` of the table is within `ε` of `j_l⁽ᵏ⁾(a)`.
So the table gives the Taylor coefficients at the centre to any program that evaluates the
nodes, on lists or on packed rows. -/
theorem abs_getD_sphericalBesselLadderTable_sub_iteratedDeriv_le {v : List ℚ} {d k l : ℕ}
    {a ε : ℝ} (hk : k ≤ d) (hl : l + k < v.length)
    (hv : ∀ n < v.length, |((v.getD n 0 : ℚ) : ℝ) - sphericalBesselJ n a| ≤ ε) :
    |((((sphericalBesselLadderTable v d).getD k []).getD l 0 : ℚ) : ℝ) -
        iteratedDeriv k (sphericalBesselJ l) a| ≤ ε := by
  rw [getD_sphericalBesselLadderTable v hk, getD_iterate_sphericalBesselLadderRow v k hl,
    iteratedDeriv_sphericalBesselJ_eq_ladder]
  have h1 := abs_iterate_sphericalBesselLadder_le (ε := ε) k
    (w := fun n ↦ ((v.getD n 0 : ℚ) : ℝ) - sphericalBesselJ n a) (l := l)
    fun n _ hn ↦ hv n (by omega)
  rwa [iterate_sphericalBesselLadder_sub] at h1

/-! ### The Taylor sum at a node -/

/-- The Taylor sum `∑_{k ≤ d} (row k)_l hᵏ/k!` read from a table `T` of rows. -/
def sphericalBesselCellSum (T : List (List ℚ)) (l : ℕ) (h : ℚ) : ℕ → ℚ
  | 0 => (T.getD 0 []).getD l 0
  | k + 1 => sphericalBesselCellSum T l h k +
      (T.getD (k + 1) []).getD l 0 * h ^ (k + 1) / ((k + 1).factorial : ℚ)

/-- The recursion of `sphericalBesselCellSum` is the sum over `k ≤ d`. -/
theorem sphericalBesselCellSum_eq (T : List (List ℚ)) (l : ℕ) (h : ℚ) (d : ℕ) :
    sphericalBesselCellSum T l h d =
      ∑ k ∈ Finset.range (d + 1), (T.getD k []).getD l 0 * h ^ k / (k.factorial : ℚ) := by
  induction d with
  | zero => simp [sphericalBesselCellSum]
  | succ d ih => rw [sphericalBesselCellSum, ih, Finset.sum_range_succ _ (d + 1)]

/-- **The Taylor sum of the table is close to `j_l` on the cell.** Let the row `v` be within
`ε` of the centre values `j_n(a)`, `n < length v`, and let `l + d < length v`. Then for every
rational `h` with `|h| ≤ 1` the sum `∑_{k ≤ d} (Dᵏ v)_l hᵏ/k!`, read from the table of `v`, is
within `3 ε + |h|^(d+1)/(d + 1)!` of `j_l(a + h)`. The table does not depend on `h` or on `l`. -/
theorem abs_sphericalBesselCellSum_sub_le {v : List ℚ} {l d : ℕ} {a h ε : ℚ}
    (hld : l + d < v.length) (hh : |h| ≤ 1)
    (hv : ∀ n < v.length, |((v.getD n 0 : ℚ) : ℝ) - sphericalBesselJ n a| ≤ ε) :
    |((sphericalBesselCellSum (sphericalBesselLadderTable v d) l h d : ℚ) : ℝ) -
        sphericalBesselJ l ((a : ℝ) + h)| ≤
      3 * (ε : ℝ) + |(h : ℝ)| ^ (d + 1) / ((d + 1).factorial : ℝ) := by
  have hε : (0 : ℝ) ≤ ε := (abs_nonneg _).trans (hv 0 (by omega))
  have hh' : |(h : ℝ)| ≤ 1 := by exact_mod_cast hh
  have hmain := abs_sum_iterate_sphericalBesselLadder_sub_le l d (a : ℝ) (h : ℝ) (ε := (ε : ℝ))
    (v := fun n ↦ ((v.getD n 0 : ℚ) : ℝ)) fun n _ hn ↦ hv n (by omega)
  have hval : ((sphericalBesselCellSum (sphericalBesselLadderTable v d) l h d : ℚ) : ℝ) =
      ∑ k ∈ Finset.range (d + 1),
        (sphericalBesselLadder^[k] fun n ↦ ((v.getD n 0 : ℚ) : ℝ)) l * (h : ℝ) ^ k /
          (k.factorial : ℝ) := by
    rw [sphericalBesselCellSum_eq]
    push_cast
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [getD_sphericalBesselLadderTable v hk',
      getD_iterate_sphericalBesselLadderRow v k (by omega)]
  rw [hval]
  have hsum : ∑ k ∈ Finset.range (d + 1), |(h : ℝ)| ^ k / (k.factorial : ℝ) ≤ 3 :=
    (Real.sum_le_exp_of_nonneg (abs_nonneg _) _).trans
      ((Real.exp_le_exp.mpr hh').trans Real.exp_one_lt_three.le)
  have hpow : 0 ≤ |(h : ℝ)| ^ (d + 1) / ((d + 1).factorial : ℝ) := by positivity
  have hs : 1 / √((2 * ((d + 1 : ℕ) : ℝ) + 1) * (2 * l + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg h1 h2]
  have h1 : (ε : ℝ) * ∑ k ∈ Finset.range (d + 1), |(h : ℝ)| ^ k / (k.factorial : ℝ) ≤
      3 * ε := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hsum hε
  have h2 : 1 / √((2 * ((d + 1 : ℕ) : ℝ) + 1) * (2 * l + 1)) * |(h : ℝ)| ^ (d + 1) /
      ((d + 1).factorial : ℝ) ≤ |(h : ℝ)| ^ (d + 1) / ((d + 1).factorial : ℝ) := by
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_right hs hpow).trans_eq (one_mul _)
  exact hmain.trans (add_le_add h1 h2)

/-! ### The centre values -/

/-- The midpoints of the enclosures `sphericalBesselInterval n a` of `j_n(a)` for `n < N`. -/
def sphericalBesselCentreValues (N : ℕ) (a : ℚ) : List ℚ :=
  (List.range N).map fun (n : ℕ) ↦
    ((sphericalBesselInterval n a).lo + (sphericalBesselInterval n a).hi) / 2

/-- The check that each of the enclosures `sphericalBesselInterval n a`, `n < N`, has width at
most `2 ε`. -/
def sphericalBesselCentreCheck (N : ℕ) (a ε : ℚ) : Bool :=
  (List.range N).all fun (n : ℕ) ↦
    decide ((sphericalBesselInterval n a).hi - (sphericalBesselInterval n a).lo ≤ 2 * ε)

/-- The row of the centre values has `N` entries. -/
@[simp]
theorem length_sphericalBesselCentreValues (N : ℕ) (a : ℚ) :
    (sphericalBesselCentreValues N a).length = N := by
  simp [sphericalBesselCentreValues]

/-- **The centre values are within `ε`.** If the check of the widths passes, the midpoint of the
enclosure of `j_n(a)` is within `ε` of `j_n(a)` for every `n < N`. -/
theorem abs_getD_sphericalBesselCentreValues_sub_le {N : ℕ} {a ε : ℚ}
    (hcheck : sphericalBesselCentreCheck N a ε = true) {n : ℕ} (hn : n < N) :
    |(((sphericalBesselCentreValues N a).getD n 0 : ℚ) : ℝ) - sphericalBesselJ n a| ≤ ε := by
  have hget : (sphericalBesselCentreValues N a).getD n 0 =
      ((sphericalBesselInterval n a).lo + (sphericalBesselInterval n a).hi) / 2 := by
    unfold sphericalBesselCentreValues
    conv_lhs =>
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hn,
        Option.map_some, Option.getD_some]
  unfold sphericalBesselCentreCheck at hcheck
  have hw : (sphericalBesselInterval n a).hi - (sphericalBesselInterval n a).lo ≤ 2 * ε :=
    of_decide_eq_true (List.all_eq_true.mp hcheck n (List.mem_range.mpr hn))
  have hw' : (((sphericalBesselInterval n a).hi : ℚ) : ℝ) -
      ((sphericalBesselInterval n a).lo : ℚ) ≤ 2 * (ε : ℝ) := by
    exact_mod_cast hw
  obtain ⟨h1, h2⟩ := sphericalBesselInterval_sound n a
  rw [hget, abs_le]
  push_cast
  constructor <;> linarith

/-! ### The kernel form -/

/-- The check of one cell and one degree: for every pair `(h, c)` of the list, `|h| ≤ 1` and
the Taylor sum of the table `T` at `h` is within `δ - 3 ε - |h|^(d+1)/(d + 1)!` of `c`. -/
def sphericalBesselCellCheck (T : List (List ℚ)) (l d : ℕ) (ε δ : ℚ)
    (nodes : List (ℚ × ℚ)) : Bool :=
  nodes.all fun p ↦ decide (|p.1| ≤ 1 ∧
    |sphericalBesselCellSum T l p.1 d - p.2| + 3 * ε +
      |p.1| ^ (d + 1) / ((d + 1).factorial : ℚ) ≤ δ)

/-- **Values of `j_l` at the nodes of a cell, in the kernel form.** Let `l + d < N`, let the
enclosures of `j_0(a), …, j_{N-1}(a)` have widths at most `2 ε`, and let the check of the cell
pass for the table of their midpoints. Then `|j_l(a + h) - c| ≤ δ` for every pair `(h, c)` of
the list. Both hypotheses are evaluations of Boolean programs on rational numbers. -/
theorem abs_sphericalBesselJ_sub_le_of_cellCheck {N l d : ℕ} {a ε δ : ℚ}
    {nodes : List (ℚ × ℚ)} (hld : l + d < N)
    (hcentre : sphericalBesselCentreCheck N a ε = true)
    (hcell : sphericalBesselCellCheck
      (sphericalBesselLadderTable (sphericalBesselCentreValues N a) d) l d ε δ nodes = true)
    {p : ℚ × ℚ} (hp : p ∈ nodes) :
    |sphericalBesselJ l ((a : ℝ) + p.1) - p.2| ≤ δ := by
  unfold sphericalBesselCellCheck at hcell
  obtain ⟨hh, hval⟩ := of_decide_eq_true (List.all_eq_true.mp hcell p hp)
  have hlen := length_sphericalBesselCentreValues N a
  have hmain := abs_sphericalBesselCellSum_sub_le (v := sphericalBesselCentreValues N a)
    (l := l) (d := d) (a := a) (h := p.1) (ε := ε) (by rw [hlen]; exact hld) hh
    fun n hn ↦ abs_getD_sphericalBesselCentreValues_sub_le hcentre (by rwa [hlen] at hn)
  set V : ℝ := ((sphericalBesselCellSum
    (sphericalBesselLadderTable (sphericalBesselCentreValues N a) d) l p.1 d : ℚ) : ℝ) with hV
  have hval' : |V - (p.2 : ℝ)| + 3 * (ε : ℝ) +
      |(p.1 : ℝ)| ^ (d + 1) / ((d + 1).factorial : ℝ) ≤ δ := by
    rw [hV]
    exact_mod_cast hval
  calc |sphericalBesselJ l ((a : ℝ) + p.1) - p.2|
      = |(V - (p.2 : ℝ)) - (V - sphericalBesselJ l ((a : ℝ) + p.1))| := by
        congr 1
        ring
    _ ≤ |V - (p.2 : ℝ)| + |V - sphericalBesselJ l ((a : ℝ) + p.1)| := abs_sub _ _
    _ ≤ δ := by linarith

/-- **Values of `j_l` near the nodes of a cell.** Under the hypotheses of
`abs_sphericalBesselJ_sub_le_of_cellCheck`, a real point `y` within `η` of the node `a + h` has
`|j_l(y) - c| ≤ δ + η`, since `j_l` is `1`-Lipschitz. This is the form for an argument `α r`
with a real `α` known to a tolerance. -/
theorem abs_sphericalBesselJ_sub_le_of_cellCheck_of_near {N l d : ℕ} {a ε δ η : ℚ}
    {nodes : List (ℚ × ℚ)} (hld : l + d < N)
    (hcentre : sphericalBesselCentreCheck N a ε = true)
    (hcell : sphericalBesselCellCheck
      (sphericalBesselLadderTable (sphericalBesselCentreValues N a) d) l d ε δ nodes = true)
    {p : ℚ × ℚ} (hp : p ∈ nodes) {y : ℝ} (hy : |y - ((a : ℝ) + p.1)| ≤ η) :
    |sphericalBesselJ l y - p.2| ≤ δ + η := by
  have h1 := abs_sphericalBesselJ_sub_le_of_cellCheck hld hcentre hcell hp
  have h2 := abs_sphericalBesselJ_sub_le l y ((a : ℝ) + p.1)
  calc |sphericalBesselJ l y - p.2|
      ≤ |sphericalBesselJ l y - sphericalBesselJ l ((a : ℝ) + p.1)| +
          |sphericalBesselJ l ((a : ℝ) + p.1) - p.2| := abs_sub_le _ _ _
    _ ≤ δ + η := by linarith

/-! ### Fixed-point values at the nodes `a + i/m` -/

/-- The fixed-point Taylor coefficient of order `k` for the nodes `a + i/m`: the floor of
`2^s (row k)_l / (k! mᵏ)`, read from a table `T` of rows. -/
def sphericalBesselCellCoefficient (T : List (List ℚ)) (l s m k : ℕ) : ℤ :=
  ⌊(T.getD k []).getD l 0 * 2 ^ s / ((k.factorial : ℚ) * (m : ℚ) ^ k)⌋

/-- The integer value of the cell program at the node `a + i/m`: Horner's rule for
`∑_{k ≤ d} C_k iᵏ` with the fixed-point coefficients `C_k`. It approximates
`2^s j_l(a + i/m)`. The work at a node is `d` products and sums of integers. -/
def sphericalBesselCellInt (T : List (List ℚ)) (l d s m : ℕ) (i : ℤ) : ℤ :=
  CAS.Continuum.finiteHornerEval d i (sphericalBesselCellCoefficient T l s m)

/-- The integer value of the cell program is within `(d + 1) mᵈ` units of `2^s` times the
Taylor sum of the table at `h = i/m`, for every table, every `m > 0` and every integer `i`
with `|i| ≤ m`. Each coefficient is a floor, which costs one unit, and `|i|ᵏ ≤ mᵈ`. -/
theorem abs_sphericalBesselCellInt_sub_cellSum_le (T : List (List ℚ)) (l d s : ℕ) {m : ℕ}
    (hm : 0 < m) {i : ℤ} (hi : |i| ≤ m) :
    |((sphericalBesselCellInt T l d s m i : ℤ) : ℚ) / 2 ^ s -
        sphericalBesselCellSum T l ((i : ℚ) / m) d| ≤ ((d : ℚ) + 1) * (m : ℚ) ^ d / 2 ^ s := by
  have hm0 : (0 : ℚ) < m := by exact_mod_cast hm
  have hm' : (m : ℚ) ≠ 0 := hm0.ne'
  have him : |(i : ℚ)| ≤ m := by exact_mod_cast hi
  have hs0 : (0 : ℚ) < 2 ^ s := by positivity
  have hconst : ((d : ℚ) + 1) * (m : ℚ) ^ d / 2 ^ s =
      ∑ _k ∈ Finset.range (d + 1), (m : ℚ) ^ d / 2 ^ s := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  rw [sphericalBesselCellInt, CAS.Continuum.finiteHornerEval_eq_sum, sphericalBesselCellSum_eq,
    hconst]
  push_cast
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  set x : ℚ := (T.getD k []).getD l 0 * 2 ^ s / ((k.factorial : ℚ) * (m : ℚ) ^ k) with hx
  have hc : sphericalBesselCellCoefficient T l s m k = ⌊x⌋ := rfl
  have hfl : |((⌊x⌋ : ℤ) : ℚ) - x| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]
  have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hx2 : (T.getD k []).getD l 0 * ((i : ℚ) / m) ^ k / (k.factorial : ℚ) =
      x * ((i : ℚ) ^ k / 2 ^ s) := by
    rw [hx, div_pow]
    field
  have hik : |(i : ℚ) ^ k / 2 ^ s| ≤ (m : ℚ) ^ d / 2 ^ s := by
    rw [abs_div, abs_pow, abs_of_pos hs0]
    refine div_le_div_of_nonneg_right ?_ hs0.le
    calc |(i : ℚ)| ^ k ≤ (m : ℚ) ^ k := pow_le_pow_left₀ (abs_nonneg _) him k
      _ ≤ (m : ℚ) ^ d := pow_le_pow_right₀ (by exact_mod_cast hm) hk'
  rw [hc, hx2, show ((⌊x⌋ : ℤ) : ℚ) * (i : ℚ) ^ k / 2 ^ s - x * ((i : ℚ) ^ k / 2 ^ s) =
    (((⌊x⌋ : ℤ) : ℚ) - x) * ((i : ℚ) ^ k / 2 ^ s) by ring, abs_mul]
  exact (mul_le_mul hfl hik (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- **Fixed-point values of `j_l` at the nodes `a + i/m` of a cell.** Let `l + d < N` and let
the enclosures of `j_0(a), …, j_{N-1}(a)` have widths at most `2 ε` (one Boolean check). Then for
every `m > 0`, every scale `2^s` and every integer `i` with `|i| ≤ m`, the integer
`sphericalBesselCellInt … i` over `2^s` is within
`(d + 1) mᵈ/2^s + 3 ε + |i/m|^(d+1)/(d + 1)!` of `j_l(a + i/m)`. The integers are computed by
Horner's rule from coefficients that depend on the centre and on `l` only, so the kernel
computes them once and spends `d` integer products at a node. -/
theorem abs_sphericalBesselCellInt_sub_le {N l d s m : ℕ} {a ε : ℚ} (hld : l + d < N)
    (hm : 0 < m) (hcentre : sphericalBesselCentreCheck N a ε = true) {i : ℤ} (hi : |i| ≤ m) :
    |((sphericalBesselCellInt (sphericalBesselLadderTable (sphericalBesselCentreValues N a) d)
        l d s m i : ℤ) : ℝ) / 2 ^ s - sphericalBesselJ l ((a : ℝ) + (i : ℝ) / m)| ≤
      ((d : ℝ) + 1) * (m : ℝ) ^ d / 2 ^ s + 3 * (ε : ℝ) +
        |(i : ℝ) / m| ^ (d + 1) / ((d + 1).factorial : ℝ) := by
  have hm0 : (0 : ℚ) < m := by exact_mod_cast hm
  have hh : |(i : ℚ) / m| ≤ 1 := by
    rw [abs_div, abs_of_pos hm0, div_le_one hm0]
    exact_mod_cast hi
  have hlen := length_sphericalBesselCentreValues N a
  have hA := abs_sphericalBesselCellSum_sub_le (v := sphericalBesselCentreValues N a) (l := l)
    (d := d) (a := a) (h := (i : ℚ) / m) (ε := ε) (by rw [hlen]; exact hld) hh
    fun n hn ↦ abs_getD_sphericalBesselCentreValues_sub_le hcentre (by rwa [hlen] at hn)
  have hcast : (((i : ℚ) / m : ℚ) : ℝ) = (i : ℝ) / m := by
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  rw [hcast] at hA
  have hB := abs_sphericalBesselCellInt_sub_cellSum_le
    (sphericalBesselLadderTable (sphericalBesselCentreValues N a) d) l d s hm hi
  have hB' : |((sphericalBesselCellInt
      (sphericalBesselLadderTable (sphericalBesselCentreValues N a) d) l d s m i : ℤ) : ℝ) /
        2 ^ s - ((sphericalBesselCellSum
          (sphericalBesselLadderTable (sphericalBesselCentreValues N a) d) l ((i : ℚ) / m) d :
            ℚ) : ℝ)| ≤ ((d : ℝ) + 1) * (m : ℝ) ^ d / 2 ^ s := by
    have h := (Rat.cast_le (K := ℝ)).mpr hB
    push_cast at h
    exact h
  refine (abs_sub_le _ ((sphericalBesselCellSum
    (sphericalBesselLadderTable (sphericalBesselCentreValues N a) d) l ((i : ℚ) / m) d : ℚ) : ℝ)
    _).trans ?_
  linarith

/-! ### The same values with natural numbers -/

/-- The fixed-point coefficient with the sign of the side: `C_k` for the nodes `a + i/m`, and
`(-1)ᵏ C_k` for the nodes `a - i/m` (`neg = true`). -/
def sphericalBesselCellSideCoefficient (T : List (List ℚ)) (l s m : ℕ) (neg : Bool) (k : ℕ) :
    ℤ :=
  cond neg ((-1) ^ k * sphericalBesselCellCoefficient T l s m k)
    (sphericalBesselCellCoefficient T l s m k)

/-- The positive part (`part = false`) or the negative part (`part = true`) of the coefficient
of the side, as a natural number. It is a function of `k` alone once the other arguments are
fixed, so the kernel computes each coefficient once and then reads it. -/
def sphericalBesselCellNatCoefficient (T : List (List ℚ)) (l s m : ℕ) (neg part : Bool)
    (k : ℕ) : ℕ :=
  (cond part (-sphericalBesselCellSideCoefficient T l s m neg k)
    (sphericalBesselCellSideCoefficient T l s m neg k)).toNat

/-- The two natural numbers of the cell program at the node `a + i/m`, or `a - i/m` when `neg`
is `true`, for a natural number `i`: Horner's rule on natural numbers
(`CAS.Numerics.natHornerDown`) for the positive and for the negative coefficients. Their
difference is the integer value. The kernel performs `2 d` products and sums of natural numbers
at a node, and a program that adds weighted values over many nodes can keep the two parts
apart. -/
def sphericalBesselCellNatParts (T : List (List ℚ)) (l d s m : ℕ) (neg : Bool) (i : ℕ) :
    ℕ × ℕ :=
  (CAS.Numerics.natHornerDown (sphericalBesselCellNatCoefficient T l s m neg false) i d d,
    CAS.Numerics.natHornerDown (sphericalBesselCellNatCoefficient T l s m neg true) i d d)

/-- The integer value of the cell program at the node `a + i/m`, or `a - i/m` when `neg` is
`true`, computed with natural numbers: the difference of the two parts of
`sphericalBesselCellNatParts`. This is the form for many nodes. -/
def sphericalBesselCellNat (T : List (List ℚ)) (l d s m : ℕ) (neg : Bool) (i : ℕ) : ℤ :=
  ((sphericalBesselCellNatParts T l d s m neg i).1 : ℤ) -
    ((sphericalBesselCellNatParts T l d s m neg i).2 : ℤ)

/-- The value computed with natural numbers is the integer value `sphericalBesselCellInt` at
`i`, respectively at `-i`, for every table and all parameters. -/
theorem sphericalBesselCellNat_eq (T : List (List ℚ)) (l d s m : ℕ) (neg : Bool) (i : ℕ) :
    sphericalBesselCellNat T l d s m neg i =
      sphericalBesselCellInt T l d s m (cond neg (-(i : ℤ)) i) := by
  rw [sphericalBesselCellNat, sphericalBesselCellNatParts, sphericalBesselCellInt,
    CAS.Continuum.finiteHornerEval_eq_sum, CAS.Numerics.natHornerDown_eq_sum,
    CAS.Numerics.natHornerDown_eq_sum]
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [sphericalBesselCellNatCoefficient, Bool.cond_false, Bool.cond_true]
  rw [← sub_mul, Int.toNat_sub_toNat_neg]
  cases neg
  · simp only [sphericalBesselCellSideCoefficient, Bool.cond_false]
  · simp only [sphericalBesselCellSideCoefficient, Bool.cond_true]
    rw [neg_pow]
    ring

/-- **Fixed-point values of `j_l` at the nodes of a cell, computed with natural numbers.** Under
the hypotheses of `abs_sphericalBesselCellInt_sub_le`, for every natural number `i ≤ m` the
integer `sphericalBesselCellNat … neg i` over `2^s` is within
`(d + 1) mᵈ/2^s + 3 ε + (i/m)^(d+1)/(d + 1)!` of `j_l(a + i/m)`, or of `j_l(a - i/m)` when
`neg` is `true`. -/
theorem abs_sphericalBesselCellNat_sub_le {N l d s m : ℕ} {a ε : ℚ} (hld : l + d < N)
    (hm : 0 < m) (hcentre : sphericalBesselCentreCheck N a ε = true) (neg : Bool) {i : ℕ}
    (hi : i ≤ m) :
    |((sphericalBesselCellNat (sphericalBesselLadderTable (sphericalBesselCentreValues N a) d)
        l d s m neg i : ℤ) : ℝ) / 2 ^ s -
        sphericalBesselJ l ((a : ℝ) + ((cond neg (-(i : ℤ)) i : ℤ) : ℝ) / m)| ≤
      ((d : ℝ) + 1) * (m : ℝ) ^ d / 2 ^ s + 3 * (ε : ℝ) +
        |((cond neg (-(i : ℤ)) i : ℤ) : ℝ) / m| ^ (d + 1) / ((d + 1).factorial : ℝ) := by
  rw [sphericalBesselCellNat_eq]
  exact abs_sphericalBesselCellInt_sub_le hld hm hcentre (by cases neg <;> simp [hi])

/-- **Fixed-point values of `j_l` near the nodes of a cell.** Under the hypotheses of
`abs_sphericalBesselCellNat_sub_le`, a real point `y` within `η` of the node `a ± i/m` has
`j_l(y)` within the same bound plus `η` of the integer over `2^s`, since `j_l` is
`1`-Lipschitz. This is the form for an argument `α r` with a real `α` known to a tolerance and
a rational `r`: the node is `α̃ r` for a rational `α̃`, with `m` a common denominator of `a` and
`α̃ r`, and `η = |α - α̃| r`. -/
theorem abs_sphericalBesselCellNat_sub_le_of_near {N l d s m : ℕ} {a ε : ℚ} (hld : l + d < N)
    (hm : 0 < m) (hcentre : sphericalBesselCentreCheck N a ε = true) (neg : Bool) {i : ℕ}
    (hi : i ≤ m) {y η : ℝ}
    (hy : |y - ((a : ℝ) + ((cond neg (-(i : ℤ)) i : ℤ) : ℝ) / m)| ≤ η) :
    |((sphericalBesselCellNat (sphericalBesselLadderTable (sphericalBesselCentreValues N a) d)
        l d s m neg i : ℤ) : ℝ) / 2 ^ s - sphericalBesselJ l y| ≤
      ((d : ℝ) + 1) * (m : ℝ) ^ d / 2 ^ s + 3 * (ε : ℝ) +
        |((cond neg (-(i : ℤ)) i : ℤ) : ℝ) / m| ^ (d + 1) / ((d + 1).factorial : ℝ) + η := by
  have h1 := abs_sphericalBesselCellNat_sub_le (s := s) hld hm hcentre neg hi
  have h2 := abs_sphericalBesselJ_sub_le l
    ((a : ℝ) + ((cond neg (-(i : ℤ)) i : ℤ) : ℝ) / m) y
  rw [abs_sub_comm] at hy
  refine (abs_sub_le _
    (sphericalBesselJ l ((a : ℝ) + ((cond neg (-(i : ℤ)) i : ℤ) : ℝ) / m)) _).trans ?_
  linarith

end PDE.Analysis.SpecialFunctions
