/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.TableRowPrograms
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.IntermediateBallDerivs

/-!
# The rows of a stored table at a node of the ball rule: what the programs compute

## Motivation

The node kernel of the ball rule takes, for every field, six packed rows of a table field at the
node. `TableRowPrograms.lean` computes them from a stored table of any layout. Are these rows the
frame components of the field of the table at the node, and how far off?

## The idea

Level 8 proves this for its own table, in three steps. First the integers: a wide stored row is
the narrow row with the same signed slots, so the first stage is the combination of the stored
coefficients with the mode values of the node, and a slot of the coefficient row is a rounded
product with the weight. Second the error: the modes are within `4m` of `2 ^ 100 cos 2mβ`, the
weight within `2` of `2 ^ 79 cos² β / sin β`, and the rounding adds half a unit, so a coefficient
at the node is within one unit of the grid `2 ^ (-47)` of the exact one. Third the rows: a
coefficient goes to the two slots of its frequency, so the packed row is a sum of elementary
rows, its trigonometric sum is the angular series of the coefficients, and it is symmetric or
antisymmetric about its middle slot.

The same three steps hold for every layout whose widths satisfy five inequalities
(`TableLayout.Valid`), with level 8's proofs: the numbers `25`, `135`, `162`, `264`, `2850` of
level 8 become the widths of the layout. The third step does not depend on the layout at all and
is stated for any list of coefficients.

## Main results

* `TableLayout.Valid` (a structure of facts, decidable for a given layout).
* `spreadTableRow_eq`, `ballFirstStage_eq`, `ballPRows_eq`, `evenTablePackOf_eq`,
  `evenTableRowsOf_eq`, `evenTableRows_eq`, `evenTabAbsOk_eq` (one example each): level 8's
  programs are the programs of `TableRowPrograms.lean` at the layout `⟨19, 25, 30⟩`.
* `tableRowsOf_get`, `nodeTableRows_get` (all layouts, all rows): the packed rows are
  `zPack 128 601` of the coefficient functions `tableRowCoef`.
* `tableRowCoef_eq_zero_of_le`, `tableRowCoef_reflect`, `abs_tableRowCoef_le`,
  `tableTrig_tableRowCoef` (all lists of coefficients): support, symmetry, size and
  trigonometric sum of the rows.
* `signedSlot_tableFirstStage`, `slot_tableCoefRows`, `abs_tableCoef_sub_le`,
  `abs_tableCoef_le` (all valid layouts, all tables whose wide rows are the spread narrow rows,
  all nodes with `v ≤ 2 ^ 20 u`): a coefficient at the node is within one unit of `2 ^ 47` times
  the exact coefficient `tableCoefExact`.
* `abs_tableTrig_sub_nodeTableExact_le`, `abs_nodeTableExact_le`, `nodeTableExact_eq_inner`
  (the same scope): the trigonometric sum of the rows of a field is within `150 / 2 ^ 47` of
  the exact series `nodeTableExact`, which is at most the sum `tableAbsOf` over `2 ^ 47` and is
  the frame component of `tableField 22` of the table at the point of the node.
* `mapRows_neg_get`, `tableTrig_neg` (all rows): the rows with the opposite sign.

## Relations

Level 8's statements for its table are `signedSlot_spreadTableRow`, `signedSlot_ballFirstStage`
(`Profile/FiniteRank/IntermediateBallSound.lean`), `slot_ballPRows`, `abs_ballPCoef_sub_le`,
`inner_frame_intermediateField_ballNode` (`IntermediateBallRows.lean`), `evenTableRows_get`,
`evenTableCoef_reflect`, `zFits_evenTableCoef`, `abs_tableTrig_evenTableCoef_sub_le`,
`abs_evenTableExact_le` (`IntermediateBallTable.lean`). Used as they are, because they do not
depend on the table: `abs_ballModeVal_sub_le`, `abs_ballModeVal_le`, `abs_ballWeight_sub_le`,
`ballWeight_lt`, `evenBallPRowOf` with `evenBallPRowOf_eq_sum`, `abs_evenBallPRowOf_le`,
`sum_ballElem_trig`, `sum_elemRow_pack`, `elemRow_reflect`, `elemPackPN_sub`. The node theorem
of the kernel, `Forcing.nodeOut_cs`, takes its hypotheses on the tables from here.

## What stays open

`TableLayout.Valid` is not derived here from `coefWidth ≤ grid + 13` and `150 · fields ≤ 4096`,
which imply it; a given layout proves its five facts by `norm_num`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open CAS.Numerics PDE.CoordinateSystems.Spherical PDE.Analysis.TrigPoly2 Finset
open PDE.Analysis (TrigPoly2)
open NavierStokes.Nonuniqueness.Ball (TableRows tableTrig trigSum trigFun trigArg gramNodeU
  gramNodeV evenTablePackOf evenTableRowsOf evenTabAbsOk)
open NavierStokes.Nonuniqueness.Determinant.ResidualKernel (spread_lt slot_spread
  spread_eq_packSlots)
open NavierStokes.Nonuniqueness.FiniteRank
open scoped RealInnerProductSpace

variable {T : TableLayout} {u v : ℕ}

/-! ### Level 8 is the case of its own layout -/

/-- The layout of level 8's intermediate table: `19` fields, coefficients in signed slots of
`25` bits, on the grid `2 ^ (-30)`. -/
def levelEightLayout : TableLayout := ⟨19, 25, 30⟩

-- The seven equations below are `rfl` up to arithmetic on literals (`25 + 110`,
-- `2 ^ (30 + 132)`, `150 * 19`).

/-- Level 8's `spreadTableRow` is `tableSpreadRow` at its layout and its stored rows. -/
theorem spreadTableRow_eq (k : Fin 3) (m : ℕ) :
    spreadTableRow k m = tableSpreadRow levelEightLayout (intermediateTableRow k m) := rfl

/-- Level 8's `ballFirstStage` is `tableFirstStage` at its layout and its wide rows. -/
theorem ballFirstStage_eq (k : Fin 3) (u v : ℕ) :
    ballFirstStage k u v = tableFirstStage levelEightLayout (intermediateWideRow k) u v := rfl

/-- Level 8's `ballPRows` is `tableCoefRows` at its layout and its wide rows. -/
theorem ballPRows_eq (k : Fin 3) (u v : ℕ) :
    ballPRows k u v = tableCoefRows levelEightLayout (intermediateWideRow k) u v := rfl

/-- Level 8's `evenTablePackOf` is `tablePack` at its layout. -/
theorem evenTablePackOf_eq (B W a : ℕ) (i : Fin 3) :
    evenTablePackOf B W a i = tablePack levelEightLayout B W a i := rfl

/-- Level 8's `evenTableRowsOf` is `tableRowsOf` at its layout. -/
theorem evenTableRowsOf_eq (W B0 B1 B2 a : ℕ) :
    evenTableRowsOf W B0 B1 B2 a = tableRowsOf levelEightLayout W B0 B1 B2 a := rfl

/-- Level 8's `evenTableRows` is `nodeTableRows` at its layout and its wide rows. -/
theorem evenTableRows_eq (u v a : ℕ) :
    evenTableRows u v a = nodeTableRows levelEightLayout intermediateWideRow u v a := rfl

/-- Level 8's `evenTabAbsOk` is `nodeTableAbsOk` at its layout, its wide rows and the cap
`2 ^ 51`. -/
theorem evenTabAbsOk_eq (p i : ℕ) :
    evenTabAbsOk p i = nodeTableAbsOk levelEightLayout intermediateWideRow (gramNodeU p i)
      (gramNodeV 40 i) (2 ^ 51) := rfl

/-! ### The rows of a list of coefficients -/

/-- The coefficients at a node as a list: entry `idx < T.slots` is slot `idx` of the row `B`
(`tableCoefRows`) less the weight `W`, an integer on the grid `2 ^ (-47)`. Level 8's
`evenBallCoefs k u v` is the case of its layout, `B = ballPRows k u v`, `W = ballWeight u v`. -/
def tableCoefList (T : TableLayout) (B W : ℕ) : List ℤ :=
  (List.range T.slots).map fun idx ↦ (slot T.prodWidth idx B : ℤ) - W

/-- An entry of the list of coefficients inside the row. -/
theorem tableCoefList_getD (T : TableLayout) (B W : ℕ) {idx : ℕ} (h : idx < T.slots) :
    (tableCoefList T B W).getD idx 0 = (slot T.prodWidth idx B : ℤ) - W := by
  rw [tableCoefList, List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map,
    List.getElem_range]

/-- An entry of the list of coefficients past the row is `0`. -/
theorem tableCoefList_getD_of_le (T : TableLayout) (B W : ℕ) {idx : ℕ} (h : T.slots ≤ idx) :
    (tableCoefList T B W).getD idx 0 = 0 :=
  List.getD_eq_default _ _ (by simpa [tableCoefList] using h)

/-- **The coefficient functions of the table rows.** For the lists `half k` of the coefficients
of the three frame components (entry `150 a + l`, grid `2 ^ (-47)`): the part `τ` of the row of
the component `i` of the field `a`, level 8's two-sided row `evenBallPRowOf` for the part of the
component (cosine for `i = 0`, sine otherwise) and `0` for the other part. Level 8's
`evenTableCoef u v a` is the case `half k = evenBallCoefs k u v`. -/
def tableRowCoef (half : Fin 3 → List ℤ) (a : ℕ) (i : Fin 3) (τ : Bool) (q : ℕ) : ℤ :=
  if τ = decide (i ≠ 0) then evenBallPRowOf (half i) a i q else 0

/-- Level 8's `evenTableCoef` is `tableRowCoef` for its lists of coefficients. -/
theorem evenTableCoef_eq (u v a : ℕ) :
    evenTableCoef u v a = tableRowCoef (fun k ↦ evenBallCoefs k u v) a := rfl

/-- A row vanishes from the slot `601`. -/
theorem tableRowCoef_eq_zero_of_le (half : Fin 3 → List ℤ) (a : ℕ) (i : Fin 3) (τ : Bool)
    {q : ℕ} (hq : 601 ≤ q) : tableRowCoef half a i τ q = 0 := by
  unfold tableRowCoef
  split_ifs
  · unfold evenBallPRowOf
    dsimp only
    rw [ite_eq_left (Or.inl (by omega))]
  · rfl

/-- **The rows are symmetric (cosine part) or antisymmetric (sine part) about the slot `300`**,
for every list of coefficients. -/
theorem tableRowCoef_reflect (half : Fin 3 → List ℤ) (a : ℕ) (i : Fin 3) (τ : Bool) {q : ℕ}
    (hq : q < 601) :
    tableRowCoef half a i τ (600 - q) =
      if τ then -tableRowCoef half a i τ q else tableRowCoef half a i τ q := by
  have hel : ∀ l < 150, ballElem i l (600 - q) =
      if (i : ℕ) = 0 then ballElem i l q else -ballElem i l q := by
    intro l hl
    unfold ballElem
    rw [elemRow_reflect _ (evenBallFreq_le (k := i) hl) hq]
    by_cases hi : (i : ℕ) = 0 <;> simp [hi]
  unfold tableRowCoef
  by_cases hτ : τ = decide (i ≠ 0)
  · rw [ite_eq_left hτ, ite_eq_left hτ, evenBallPRowOf_eq_sum _ a i (by omega),
      evenBallPRowOf_eq_sum _ a i (by omega)]
    rw [sum_congr rfl fun l hl ↦ by rw [hel l (mem_range.mp hl)]]
    subst hτ
    by_cases hi : (i : ℕ) = 0
    · have hi' : i = 0 := Fin.ext hi
      simp [hi']
    · have hi' : i ≠ 0 := fun h ↦ hi (by rw [h]; rfl)
      simp [hi, hi', sum_neg_distrib]
  · rw [ite_eq_right hτ, ite_eq_right hτ]
    simp

/-- The reflection hypothesis of the node kernel for the rows, with the defect `0`. -/
theorem abs_tableRowCoef_sub_reflect_le (half : Fin 3 → List ℤ) (a : ℕ) (i : Fin 3) (τ : Bool)
    {q : ℕ} (hq : q < 601) :
    |(tableRowCoef half a i τ q : ℝ) - (if τ then -(tableRowCoef half a i τ (600 - q) : ℝ)
      else (tableRowCoef half a i τ (600 - q) : ℝ))| ≤ 0 := by
  rw [tableRowCoef_reflect half a i τ hq]
  cases τ <;> simp

/-- A slot of a row is at most twice a bound of the coefficients of the lists. -/
theorem abs_tableRowCoef_le {half : Fin 3 → List ℤ} {B : ℤ}
    (hB : ∀ k idx, |(half k).getD idx 0| ≤ B) (a : ℕ) (i : Fin 3) (τ : Bool) (q : ℕ) :
    |tableRowCoef half a i τ q| ≤ 2 * B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  unfold tableRowCoef
  split_ifs
  · exact abs_evenBallPRowOf_le (fun l _ ↦ hB i _) q
  · rw [abs_zero]; linarith

/-- **The trigonometric sum of the rows of a field is the angular series of its coefficients**
(grid `2 ^ (-47)` for a coefficient, `2 ^ (-48)` for a slot), for every list of coefficients. -/
theorem tableTrig_tableRowCoef (half : Fin 3 → List ℤ) (a : ℕ) (i : Fin 3) (θ : ℝ) :
    tableTrig (tableRowCoef half a) i θ =
      ∑ l ∈ range 150, ((half i).getD (150 * a + l) 0 : ℝ) / 2 ^ 47 * thetaMode i l θ := by
  have hsum : ∑ q ∈ range 601, (evenBallPRowOf (half i) a i q : ℝ) / 2 ^ 48 *
        trigFun (decide (i ≠ 0)) (trigArg 300 q θ) =
      ∑ l ∈ range 150, ((half i).getD (150 * a + l) 0 : ℝ) / 2 ^ 47 * thetaMode i l θ := by
    rw [sum_congr rfl fun q hq ↦ by
      rw [evenBallPRowOf_eq_sum _ a i (by have := mem_range.mp hq; omega)]]
    push_cast
    simp only [sum_div, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun l hl ↦ ?_
    have h := sum_ballElem_trig i (mem_range.mp hl) θ
    calc ∑ q ∈ range 601, ((half i).getD (150 * a + l) 0 : ℝ) * (ballElem i l q : ℝ) / 2 ^ 48 *
          trigFun (decide (i ≠ 0)) (trigArg 300 q θ)
        = ((half i).getD (150 * a + l) 0 : ℝ) / 2 ^ 48 * ∑ q ∈ range 601, (ballElem i l q : ℝ) *
            trigFun (decide (i ≠ 0)) (trigArg 300 q θ) := by
          rw [mul_sum]; refine sum_congr rfl fun q _ ↦ ?_; ring
      _ = _ := by rw [h]; ring
  rw [← hsum]
  unfold tableTrig trigSum tableRowCoef
  by_cases hi : i = 0
  · subst hi
    simp
  · simp [hi]

/-- **The pack of a component is the sum of the elementary rows of its coefficients.** -/
theorem tablePack_eq (T : TableLayout) (B W : ℕ) {a : ℕ} (ha : a < T.fields) (k : Fin 3) :
    tablePack T B W a k = ∑ l ∈ range 150, (tableCoefList T B W).getD (150 * a + l) 0 *
      elemPack (decide ((k : ℕ) = 0)) (evenBallFreq k l) := by
  have hslots : T.slots = 150 * T.fields := rfl
  unfold tablePack
  rw [natSum_eq_sum, natSum_eq_sum, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Nat.cast_sum,
    Nat.cast_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun l hl ↦ ?_
  have hidx : 150 * a + l < T.slots := by have := mem_range.mp hl; omega
  rw [elemPackPN_sub, tableCoefList_getD T B W hidx]
  congr 1
  simp only [Nat.sub_eq]
  omega

/-- **The packed rows are those of the kernel**: row `(i, τ)` of `tableRowsOf` is the packed row
of `tableRowCoef` for the lists of the three coefficient rows, for every layout, every weight,
every three rows `B 0`, `B 1`, `B 2` and every field `a` (the rows vanish for `a ≥ T.fields`). -/
theorem tableRowsOf_get (T : TableLayout) (W : ℕ) (B : Fin 3 → ℕ) (a : ℕ) (i : Fin 3)
    (τ : Bool) :
    (tableRowsOf T W (B 0) (B 1) (B 2) a).get i τ =
      zPack 128 601 (tableRowCoef (fun k ↦ tableCoefList T (B k) W) a i τ) := by
  have hslots : T.slots = 150 * T.fields := rfl
  by_cases ha : a < T.fields
  swap
  · have e : tableRowCoef (fun k ↦ tableCoefList T (B k) W) a i τ = fun _ ↦ 0 :=
      funext fun q ↦ by
        have hz : ∀ l, (tableCoefList T (B i) W).getD (150 * a + l) 0 = 0 := fun l ↦
          tableCoefList_getD_of_le T _ W (by omega)
        have hz0 : (tableCoefList T (B i) W).getD (150 * a) 0 = 0 := by simpa using hz 0
        unfold tableRowCoef evenBallPRowOf
        dsimp only
        split_ifs <;> simp only [hz, hz0, mul_zero, neg_zero]
    rw [e]
    unfold tableRowsOf
    rw [ite_eq_right ha]
    fin_cases i <;> cases τ <;> simp [TableRows.get, zPack]
  have hpack : ∀ k : Fin 3, tablePack T (B k) W a k =
      zPack 128 601 (evenBallPRowOf (tableCoefList T (B k) W) a k) := by
    intro k
    rw [tablePack_eq T (B k) W ha]
    unfold zPack
    symm
    calc ∑ q ∈ range 601, evenBallPRowOf (tableCoefList T (B k) W) a k q * 2 ^ (128 * q)
        = ∑ q ∈ range 601, ∑ l ∈ range 150,
            (tableCoefList T (B k) W).getD (150 * a + l) 0 * ballElem k l q * 2 ^ (128 * q) :=
          sum_congr rfl fun q hq ↦ by
            rw [evenBallPRowOf_eq_sum _ a k (by have := mem_range.mp hq; omega), sum_mul]
      _ = ∑ l ∈ range 150, ∑ q ∈ range 601,
            (tableCoefList T (B k) W).getD (150 * a + l) 0 * ballElem k l q * 2 ^ (128 * q) :=
          sum_comm
      _ = _ := sum_congr rfl fun l hl ↦ by
          rw [← sum_elemRow_pack _ (evenBallFreq_le (k := k) (mem_range.mp hl)), mul_sum]
          refine sum_congr rfl fun q _ ↦ ?_
          unfold ballElem
          ring
  have key : ∀ k : Fin 3, ∀ τ : Bool, (tableRowsOf T W (B 0) (B 1) (B 2) a).get k τ =
      if τ = decide (k ≠ 0) then tablePack T (B k) W a k else 0 := by
    intro k τ
    fin_cases k <;> cases τ <;> simp [TableRows.get, tableRowsOf, ha]
  rw [key]
  by_cases hτ : τ = decide (i ≠ 0)
  · have e : tableRowCoef (fun k ↦ tableCoefList T (B k) W) a i τ =
        evenBallPRowOf (tableCoefList T (B i) W) a i :=
      funext fun q ↦ by unfold tableRowCoef; rw [ite_eq_left hτ]
    rw [ite_eq_left hτ, e, hpack]
  · have e : tableRowCoef (fun k ↦ tableCoefList T (B k) W) a i τ = fun _ ↦ 0 :=
      funext fun q ↦ by unfold tableRowCoef; rw [ite_eq_right hτ]
    rw [ite_eq_right hτ, e]
    simp only [zPack, zero_mul, sum_const_zero]

/-! ### The rows with the opposite sign -/

/-- The rows of a table with the opposite sign are the packed rows of the negated
coefficients. -/
theorem mapRows_neg_get (t : TableRows) (i : Fin 3) (τ : Bool) {c : ℕ → ℤ}
    (h : t.get i τ = zPack 128 601 c) :
    (t.mapRows Int.neg).get i τ = zPack 128 601 fun q ↦ -c q := by
  rw [TableRows.get_mapRows, h]
  exact zPack_neg 128 601 c

/-- The trigonometric sums of negated rows are the negated sums. -/
theorem tableTrig_neg (tc : Fin 3 → Bool → ℕ → ℤ) (i : Fin 3) (θ : ℝ) :
    tableTrig (fun i τ q ↦ -tc i τ q) i θ = -tableTrig tc i θ := by
  unfold tableTrig trigSum
  simp only [Int.cast_neg, neg_div, neg_mul, sum_neg_distrib]
  ring

/-! ### The widths of a layout -/

/-- **The facts about the widths of a layout that the proofs use.** Each is an inequality of
natural numbers; for a given layout `norm_num` proves it. They follow from
`T.coefWidth ≤ T.grid + 13`, `0 < T.coefWidth` and `150 · T.fields ≤ 4096`. -/
structure TableLayout.Valid (T : TableLayout) : Prop where
  /-- A coefficient slot has at least one bit. -/
  coefWidth_pos : 0 < T.coefWidth
  /-- A row has at most `2 ^ 12` slots, which `spread` handles in `12` levels. -/
  slots_le : T.slots ≤ 2 ^ 12
  /-- A wide slot is no wider than a product slot. -/
  wide_le : T.wideWidth ≤ T.prodWidth
  /-- The bias of a wide slot is at most the offset `2 ^ T.shift` of a product slot. -/
  wide_le_shift : T.wideWidth ≤ T.shift + 1
  /-- A first-stage value fits a wide slot: `301` products of a mode of at most `2 ^ 101` and a
  coefficient of at most `2 ^ (T.coefWidth - 1)`. -/
  stage_fits : 2 * 301 * 2 ^ 101 * 2 ^ (T.coefWidth - 1) < 2 ^ T.wideWidth
  /-- The product of a rebiased first-stage value with a weight below `2 ^ 100`, plus the
  rounding offset, fits a product slot. -/
  prod_fits : (2 ^ T.wideWidth + 2 ^ T.shift) * 2 ^ 100 + 2 ^ (T.shift - 1) < 2 ^ T.prodWidth
  /-- The errors of the modes and of the weight add up to at most half a unit of the grid
  `2 ^ (-47)`. -/
  round_le : 301 * (1200 * 2 ^ (T.coefWidth - 1)) * 2 ^ 100 +
    2 ^ 100 * (301 * 2 ^ (T.coefWidth - 1)) * 2 ≤ 2 ^ (T.shift - 1)

set_option exponentiation.threshold 300 in
/-- Level 8's layout is valid. -/
theorem levelEightLayout_valid : levelEightLayout.Valid := by
  -- seven numeric facts with powers up to `2 ^ 264`
  constructor <;>
    norm_num [levelEightLayout, TableLayout.slots, TableLayout.wideWidth, TableLayout.shift,
      TableLayout.prodWidth, Nat.add_eq, Nat.mul_eq]

private theorem two_pow_pred {n : ℕ} (hn : 0 < n) : 2 ^ n = 2 * 2 ^ (n - 1) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  rw [Nat.add_sub_cancel, pow_succ, mul_comm]

private theorem slotBias_eq_pred {w : ℕ} (hw : 0 < w) : slotBias w = 2 ^ (w - 1) := by
  rw [slotBias_eq, two_pow_pred hw, Nat.mul_div_cancel_left _ (by norm_num)]

/-- A value below `2 ^ cw` plus the difference of the biases of the widths `ww ≥ cw` is below
`2 ^ ww`. Proved without `omega`, which knows nothing about powers with a variable exponent. -/
private theorem add_bias_lt {x cw ww : ℕ} (hcw0 : 0 < cw) (hcw : cw ≤ ww) (hx : x < 2 ^ cw) :
    x + (2 ^ (ww - 1) - 2 ^ (cw - 1)) < 2 ^ ww := by
  have hA := two_pow_pred hcw0
  have hB := two_pow_pred (lt_of_lt_of_le hcw0 hcw)
  have hAB : 2 ^ (cw - 1) ≤ 2 ^ (ww - 1) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_right hcw 1)
  calc x + (2 ^ (ww - 1) - 2 ^ (cw - 1))
      < 2 ^ cw + (2 ^ (ww - 1) - 2 ^ (cw - 1)) := Nat.add_lt_add_right hx _
    _ = 2 ^ (cw - 1) + 2 ^ (ww - 1) := by
        rw [hA, two_mul, Nat.add_assoc, Nat.add_sub_cancel' hAB]
    _ ≤ 2 ^ (ww - 1) + 2 ^ (ww - 1) := Nat.add_le_add_right hAB _
    _ = 2 ^ ww := by rw [hB, two_mul]

/-- Two steps of at most `1 / 2` make a step of at most `1`. Stated for variables: the terms
it is used on are large. -/
private theorem abs_sub_le_one_of_half {a b c : ℝ} (h1 : |a - b| ≤ 1 / 2)
    (h2 : |b - c| ≤ 1 / 2) : |a - c| ≤ 1 := by
  have h := abs_sub_le a b c
  linarith

private theorem TableLayout.shift_pos (T : TableLayout) : 0 < T.shift := by
  simp only [TableLayout.shift, Nat.add_eq]
  omega

private theorem TableLayout.prodWidth_eq (T : TableLayout) : T.prodWidth = 102 + T.shift := by
  simp only [TableLayout.prodWidth, TableLayout.shift, Nat.add_eq]
  omega

/-! ### The integers of the programs -/

/-- **A spread row has the signed slots of the narrow row.** Generalizes level 8's
`signedSlot_spreadTableRow`. -/
theorem signedSlot_tableSpreadRow (hT : T.Valid) (row : ℕ) {t : ℕ} (ht : t < T.slots) :
    signedSlot T.wideWidth t (tableSpreadRow T row) = signedSlot T.coefWidth t row := by
  have hcw : T.coefWidth ≤ T.wideWidth := Nat.le_add_right _ _
  have hw0 : 0 < T.wideWidth := lt_of_lt_of_le hT.coefWidth_pos hcw
  have hwin := slotWindow_lt T.coefWidth T.slots 0 row
  have hsp := spread_lt (p := 12) hcw hT.slots_le hwin
  have hs : ∀ q < T.slots, slot T.wideWidth q (spread T.coefWidth T.wideWidth 12
      (FiniteRank.slotWindow T.coefWidth T.slots 0 row)) = slot T.coefWidth q row := fun q hq ↦ by
    rw [slot_spread hcw hT.slots_le hwin hq, FiniteRank.slot_slotWindow hq, Nat.add_zero]
  have hAB : 2 ^ (T.coefWidth - 1) ≤ 2 ^ (T.wideWidth - 1) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_right hcw 1)
  unfold tableSpreadRow signedSlot
  rw [show ∀ a b : ℕ, a.add b = a + b from fun _ _ ↦ rfl,
    slot_add_constSlots_of_lt hw0 hsp (fun q hq ↦ by
      rw [hs q hq]
      exact add_bias_lt hT.coefWidth_pos hcw (slot_lt T.coefWidth q row)) ht, hs t ht,
    slotBias_eq_pred hw0, slotBias_eq_pred hT.coefWidth_pos]
  push_cast [Nat.cast_sub hAB]
  ring

/-- A spread row is below the base of a wide row. -/
theorem tableSpreadRow_lt (hT : T.Valid) (row : ℕ) :
    tableSpreadRow T row < 2 ^ (T.wideWidth * T.slots) := by
  have hcw : T.coefWidth ≤ T.wideWidth := Nat.le_add_right _ _
  have hw0 : 0 < T.wideWidth := lt_of_lt_of_le hT.coefWidth_pos hcw
  have hwin := slotWindow_lt T.coefWidth T.slots 0 row
  have hsp := spread_lt (p := 12) hcw hT.slots_le hwin
  have hs : ∀ q < T.slots, slot T.wideWidth q (spread T.coefWidth T.wideWidth 12
      (FiniteRank.slotWindow T.coefWidth T.slots 0 row)) = slot T.coefWidth q row := fun q hq ↦ by
    rw [slot_spread hcw hT.slots_le hwin hq, FiniteRank.slot_slotWindow hq, Nat.add_zero]
  have hc : 2 ^ (T.wideWidth - 1) - 2 ^ (T.coefWidth - 1) < 2 ^ T.wideWidth :=
    lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hz : constSlots T.wideWidth T.slots (2 ^ (T.wideWidth - 1) - 2 ^ (T.coefWidth - 1)) <
      2 ^ (T.wideWidth * T.slots) := by
    rw [constSlots_eq hw0]; exact packSlots_lt fun _ _ ↦ hc
  have hsl : ∀ j < T.slots, slot T.wideWidth j (constSlots T.wideWidth T.slots
      (2 ^ (T.wideWidth - 1) - 2 ^ (T.coefWidth - 1))) =
      2 ^ (T.wideWidth - 1) - 2 ^ (T.coefWidth - 1) := fun j hj ↦ by
    rw [constSlots_eq hw0, slot_packed_eq (fun _ _ ↦ hc), ite_eq_left hj]
  exact (slot_add_of_lt hsp hz fun j hj ↦ by
    rw [hs j hj, hsl j hj]
    exact add_bias_lt hT.coefWidth_pos hcw (slot_lt T.coefWidth j row)).2

/-- **The first stage at the node.** When the wide rows are the spread narrow rows, slot `t` of
`tableFirstStage` is the combination of the stored coefficients of the slot `t` with the mode
values of the node. Generalizes level 8's `signedSlot_ballFirstStage`. -/
theorem signedSlot_tableFirstStage (hT : T.Valid) {narrow wide : ℕ → ℕ}
    (hw : ∀ m < 301, wide m = tableSpreadRow T (narrow m)) (hv : 0 < v) {t : ℕ}
    (ht : t < T.slots) :
    signedSlot T.wideWidth t (tableFirstStage T wide u v) =
      ∑ m ∈ range 301, ballModeVal u v m * signedSlot T.coefWidth t (narrow m) := by
  have hrow : ∀ q < T.slots, ∀ m < 301, signedSlot T.wideWidth q (wide m) =
      signedSlot T.coefWidth q (narrow m) := fun q hq m hm ↦ by
    rw [hw m hm, signedSlot_tableSpreadRow hT _ hq]
  unfold tableFirstStage
  rw [signedSlot_packedRowCombination
    (fun m hm ↦ by rw [hw m hm]; exact tableSpreadRow_lt hT _) (fun q hq ↦ ?_) ht]
  · refine sum_congr rfl fun m hm ↦ ?_
    rw [hrow t ht m (mem_range.mp hm), ballModeVal]
    push_cast
    rfl
  · refine fitsSlot_sum_mul (a := 2 ^ 101) (b := 2 ^ (T.coefWidth - 1)) (fun m hm ↦ ?_)
      (fun m hm ↦ ?_) hT.stage_fits
    · have h := abs_ballModeVal_le (u := u) hv (m := m) (by omega)
      have e : ((slot 104 m (ballModeRows u v).1 : ℤ) - ((2 ^ 102 : ℕ) : ℤ)) =
          ballModeVal u v m := by
        rw [ballModeVal, Nat.cast_pow, Nat.cast_ofNat]
      rw [e]
      rw [Int.abs_eq_natAbs] at h
      exact_mod_cast h
    · rw [hrow q hq m hm]
      have h2 := natAbs_signedSlot_le_slotBias T.coefWidth q (narrow m)
      rwa [slotBias_eq_pred hT.coefWidth_pos] at h2

private theorem packed_bound (hT : T.Valid) {s W : ℕ} (hs : s < 2 ^ T.wideWidth)
    (hW : W < 2 ^ 100) :
    (s + (2 ^ T.shift - 2 ^ (T.wideWidth - 1))) * W + 2 ^ (T.shift - 1) < 2 ^ T.prodWidth := by
  have h1 : (s + (2 ^ T.shift - 2 ^ (T.wideWidth - 1))) * W ≤
      (2 ^ T.wideWidth + 2 ^ T.shift) * 2 ^ 100 :=
    Nat.mul_le_mul (Nat.add_le_add hs.le (Nat.sub_le _ _)) hW.le
  exact lt_of_le_of_lt (Nat.add_le_add_right h1 _) hT.prod_fits

/-- **A slot of the coefficient row** is the rounded product of the rebiased first-stage slot
with the weight. Generalizes level 8's `slot_ballPRows`. -/
theorem slot_tableCoefRows (hT : T.Valid) (rows : ℕ → ℕ) (hv : 0 < v) (huv : v ≤ 2 ^ 20 * u)
    {i : ℕ} (hi : i < T.slots) :
    slot T.prodWidth i (tableCoefRows T rows u v) =
      ((slot T.wideWidth i (tableFirstStage T rows u v) +
        (2 ^ T.shift - 2 ^ (T.wideWidth - 1))) * ballWeight u v + 2 ^ (T.shift - 1)) /
        2 ^ T.shift := by
  set F := tableFirstStage T rows u v
  set W := ballWeight u v
  have hW : W < 2 ^ 100 := ballWeight_lt hv huv
  have hp0 : 0 < T.prodWidth := by rw [T.prodWidth_eq]; omega
  have hsh : T.shift ≤ T.prodWidth := by rw [T.prodWidth_eq]; omega
  have h102 : T.prodWidth - T.shift = 102 := by rw [T.prodWidth_eq]; omega
  have hwin := slotWindow_lt T.wideWidth T.slots 0 F
  have hsp : spread T.wideWidth T.prodWidth 12
      (FiniteRank.slotWindow T.wideWidth T.slots 0 F) =
      packSlots T.prodWidth T.slots fun q ↦ slot T.wideWidth q F := by
    rw [spread_eq_packSlots hT.wide_le hT.slots_le hwin]
    exact packSlots_congr fun q hq ↦ by rw [FiniteRank.slot_slotWindow hq, Nat.add_zero]
  set f : ℕ → ℕ := fun q ↦
    (slot T.wideWidth q F + (2 ^ T.shift - 2 ^ (T.wideWidth - 1))) * W + 2 ^ (T.shift - 1)
  have hf : ∀ q < T.slots, f q < 2 ^ T.prodWidth := fun q _ ↦
    packed_bound hT (slot_lt T.wideWidth q F) hW
  have hP : Nat.add (Nat.mul (Nat.add (spread T.wideWidth T.prodWidth 12
      (FiniteRank.slotWindow T.wideWidth T.slots 0 F))
      (constSlots T.prodWidth T.slots (2 ^ T.shift - 2 ^ (T.wideWidth - 1)))) W)
      (constSlots T.prodWidth T.slots (2 ^ (T.shift - 1))) =
      packSlots T.prodWidth T.slots f := by
    simp only [Nat.add_eq, Nat.mul_eq]
    rw [hsp, constSlots_eq hp0, constSlots_eq hp0, packSlots_add, mul_comm, mul_packSlots,
      packSlots_add]
    exact packSlots_congr fun q _ ↦ by simp only [f]; ring
  unfold tableCoefRows
  rw [hP, show (2 ^ 102 - 1 : ℕ) = Nat.sub (2 ^ (T.prodWidth - T.shift)) 1 from
      congrArg (fun k ↦ Nat.sub (2 ^ k) 1) h102.symm,
    land_shiftRight_packSlots hp0 hsh hf,
    slot_packed_eq (fun q hq ↦ lt_of_le_of_lt (Nat.div_le_self _ _) (hf q hq)), ite_eq_left hi]

/-! ### The error of the coefficients -/

/-- The coefficient of the entry `idx` of one frame component at the node `r = 32 u / v`, on the
grid `2 ^ (-47)`. Level 8's `ballPCoef k u v idx` is the case of its layout and wide rows. -/
def tableCoef (T : TableLayout) (rows : ℕ → ℕ) (u v idx : ℕ) : ℤ :=
  (slot T.prodWidth idx (tableCoefRows T rows u v) : ℤ) - ballWeight u v

/-- The exact coefficient `(cos² β / sin β) ∑_m C_m 2 ^ (-grid) cos 2mβ` of the entry `idx`, for
the narrow rows `narrow m` of one frame component. Level 8's `ballPCoefExact k u v idx` is the
case of its layout and rows. -/
def tableCoefExact (T : TableLayout) (narrow : ℕ → ℕ) (u v idx : ℕ) : ℝ :=
  Real.cos (ballNodeBeta u v) ^ 2 / Real.sin (ballNodeBeta u v) *
    ∑ m ∈ range 301, (signedSlot T.coefWidth idx (narrow m) : ℝ) / 2 ^ T.grid *
      Real.cos (2 * m * ballNodeBeta u v)

private theorem abs_signedSlot_coef_le (hT : T.Valid) (i x : ℕ) :
    |(signedSlot T.coefWidth i x : ℝ)| ≤ 2 ^ (T.coefWidth - 1) := by
  have h := natAbs_signedSlot_le_slotBias T.coefWidth i x
  rw [slotBias_eq_pred hT.coefWidth_pos] at h
  have h' : |signedSlot T.coefWidth i x| ≤ ((2 ^ (T.coefWidth - 1) : ℕ) : ℤ) := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast h
  exact_mod_cast h'

/-- The first-stage slot is within `301 · 1200 · 2 ^ (coefWidth - 1)` of
`2 ^ 100 ∑_m C_m cos 2mβ`. -/
private theorem abs_firstStage_sub_le (hT : T.Valid) {narrow wide : ℕ → ℕ}
    (hw : ∀ m < 301, wide m = tableSpreadRow T (narrow m)) (hv : 0 < v) {i : ℕ}
    (hi : i < T.slots) :
    |(signedSlot T.wideWidth i (tableFirstStage T wide u v) : ℝ) - 2 ^ 100 * ∑ m ∈ range 301,
        (signedSlot T.coefWidth i (narrow m) : ℝ) * Real.cos (2 * m * ballNodeBeta u v)| ≤
      301 * (1200 * 2 ^ (T.coefWidth - 1)) := by
  rw [signedSlot_tableFirstStage hT hw hv hi]
  push_cast
  rw [mul_sum, ← sum_sub_distrib]
  calc |∑ m ∈ range 301, ((ballModeVal u v m : ℝ) * (signedSlot T.coefWidth i (narrow m)) -
        2 ^ 100 * ((signedSlot T.coefWidth i (narrow m) : ℝ) *
          Real.cos (2 * m * ballNodeBeta u v)))|
      ≤ ∑ m ∈ range 301, |((ballModeVal u v m : ℝ) * (signedSlot T.coefWidth i (narrow m)) -
        2 ^ 100 * ((signedSlot T.coefWidth i (narrow m) : ℝ) *
          Real.cos (2 * m * ballNodeBeta u v)))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ range 301, (1200 * 2 ^ (T.coefWidth - 1) : ℝ) := sum_le_sum fun m hm ↦ by
        have hm' : m ≤ 300 := by have := mem_range.mp hm; omega
        have h1 := abs_ballModeVal_sub_le (u := u) hv hm'
        have h2 := abs_signedSlot_coef_le hT i (narrow m)
        have hm'' : (m : ℝ) ≤ 300 := by exact_mod_cast hm'
        rw [show (ballModeVal u v m : ℝ) * (signedSlot T.coefWidth i (narrow m)) -
            2 ^ 100 * ((signedSlot T.coefWidth i (narrow m) : ℝ) *
              Real.cos (2 * m * ballNodeBeta u v)) =
            ((ballModeVal u v m : ℝ) - 2 ^ 100 * Real.cos (2 * m * ballNodeBeta u v)) *
              (signedSlot T.coefWidth i (narrow m)) by ring, abs_mul]
        calc |(ballModeVal u v m : ℝ) - 2 ^ 100 * Real.cos (2 * m * ballNodeBeta u v)| *
              |(signedSlot T.coefWidth i (narrow m) : ℝ)| ≤ (4 * 300) * 2 ^ (T.coefWidth - 1) :=
              mul_le_mul (h1.trans (by linarith)) h2 (abs_nonneg _) (by norm_num)
          _ = 1200 * 2 ^ (T.coefWidth - 1) := by norm_num
    _ = 301 * (1200 * 2 ^ (T.coefWidth - 1)) := by
        rw [sum_const, card_range, nsmul_eq_mul]; norm_num

private theorem abs_sum_coef_le (hT : T.Valid) (narrow : ℕ → ℕ) (i : ℕ) (β : ℝ) :
    |∑ m ∈ range 301, (signedSlot T.coefWidth i (narrow m) : ℝ) * Real.cos (2 * m * β)| ≤
      301 * 2 ^ (T.coefWidth - 1) := by
  calc |∑ m ∈ range 301, (signedSlot T.coefWidth i (narrow m) : ℝ) * Real.cos (2 * m * β)|
      ≤ ∑ m ∈ range 301, |(signedSlot T.coefWidth i (narrow m) : ℝ) *
        Real.cos (2 * m * β)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ range 301, (2 ^ (T.coefWidth - 1) : ℝ) := sum_le_sum fun m _ ↦ by
        rw [abs_mul]
        calc |(signedSlot T.coefWidth i (narrow m) : ℝ)| * |Real.cos (2 * m * β)|
            ≤ 2 ^ (T.coefWidth - 1) * 1 := mul_le_mul (abs_signedSlot_coef_le hT i _)
              (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
          _ = 2 ^ (T.coefWidth - 1) := by ring
    _ = 301 * 2 ^ (T.coefWidth - 1) := by rw [sum_const, card_range, nsmul_eq_mul]; norm_num

/-- **The coefficients at the nodes.** For a valid layout, wide rows that are the spread narrow
rows and a node `r = 32 u / v` with `v ≤ 2 ^ 20 u`: on the grid `2 ^ (-47)` the program is
within one unit of the exact coefficient. Generalizes level 8's `abs_ballPCoef_sub_le`. -/
theorem abs_tableCoef_sub_le (hT : T.Valid) {narrow wide : ℕ → ℕ}
    (hw : ∀ m < 301, wide m = tableSpreadRow T (narrow m)) (hv : 0 < v)
    (huv : v ≤ 2 ^ 20 * u) {i : ℕ} (hi : i < T.slots) :
    |(tableCoef T wide u v i : ℝ) - 2 ^ 47 * tableCoefExact T narrow u v i| ≤ 1 := by
  have hu : 0 < u := by omega
  have hcw : T.coefWidth ≤ T.wideWidth := Nat.le_add_right _ _
  have hw0 : 0 < T.wideWidth := lt_of_lt_of_le hT.coefWidth_pos hcw
  set F := tableFirstStage T wide u v
  set W := ballWeight u v
  set s := slot T.wideWidth i F
  set β := ballNodeBeta u v
  set S : ℝ := ∑ m ∈ range 301, (signedSlot T.coefWidth i (narrow m) : ℝ) *
    Real.cos (2 * m * β)
  set w : ℝ := Real.cos β ^ 2 / Real.sin β
  have hW : (W : ℝ) < 2 ^ 100 := by exact_mod_cast ballWeight_lt hv huv
  have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have hWe : |(W : ℝ) - 2 ^ 79 * w| ≤ 2 := by
    have := abs_ballWeight_sub_le hu hv
    rwa [ballWeightExact, ← cos_sq_div_sin_ballNodeBeta hu hv] at this
  have hbO : 2 ^ (T.wideWidth - 1) ≤ 2 ^ T.shift :=
    Nat.pow_le_pow_right (by norm_num) (by have := hT.wide_le_shift; omega)
  have hP : (0 : ℝ) < 2 ^ T.shift := by positivity
  have hhalf : (2 : ℝ) ^ (T.shift - 1) = 2 ^ T.shift / 2 := by
    have h := two_pow_pred T.shift_pos
    have h' : ((2 ^ T.shift : ℕ) : ℝ) = ((2 * 2 ^ (T.shift - 1) : ℕ) : ℝ) := by rw [← h]
    push_cast at h'
    linarith
  -- the rounding of the program
  set N := (s + (2 ^ T.shift - 2 ^ (T.wideWidth - 1))) * W + 2 ^ (T.shift - 1)
  have hV : tableCoef T wide u v i = ((N / 2 ^ T.shift : ℕ) : ℤ) - W := by
    rw [tableCoef, slot_tableCoefRows hT wide hv huv hi]
  have hdm := Nat.div_add_mod N (2 ^ T.shift)
  have hmod := Nat.mod_lt N (show 0 < 2 ^ T.shift by positivity)
  have hNr : (N : ℝ) = (s - 2 ^ (T.wideWidth - 1) + 2 ^ T.shift) * W + 2 ^ T.shift / 2 := by
    simp only [N]; push_cast [Nat.cast_sub hbO]; rw [hhalf]; ring
  have hdm' : (N : ℝ) = 2 ^ T.shift * ((N / 2 ^ T.shift : ℕ) : ℝ) +
      ((N % 2 ^ T.shift : ℕ) : ℝ) := by exact_mod_cast hdm.symm
  have hmod' : ((N % 2 ^ T.shift : ℕ) : ℝ) < 2 ^ T.shift := by exact_mod_cast hmod
  have hmod0 : (0 : ℝ) ≤ ((N % 2 ^ T.shift : ℕ) : ℝ) := Nat.cast_nonneg _
  have hc : (signedSlot T.wideWidth i F : ℝ) = s - 2 ^ (T.wideWidth - 1) := by
    unfold signedSlot
    rw [slotBias_eq_pred hw0]
    push_cast; ring
  have hround : |(tableCoef T wide u v i : ℝ) -
      (s - 2 ^ (T.wideWidth - 1)) * W / 2 ^ T.shift| ≤ 1 / 2 := by
    have key : (((N / 2 ^ T.shift : ℕ) : ℝ) - W) * 2 ^ T.shift -
        (s - 2 ^ (T.wideWidth - 1)) * W = 2 ^ T.shift / 2 - ((N % 2 ^ T.shift : ℕ) : ℝ) := by
      linear_combination hNr - hdm'
    have e1 : (tableCoef T wide u v i : ℝ) - (s - 2 ^ (T.wideWidth - 1)) * W / 2 ^ T.shift =
        (2 ^ T.shift / 2 - ((N % 2 ^ T.shift : ℕ) : ℝ)) / 2 ^ T.shift := by
      rw [hV, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, eq_div_iff hP.ne', sub_mul,
        div_mul_cancel₀ _ hP.ne']
      exact key
    rw [e1, abs_div, abs_of_pos hP, div_le_iff₀ hP, abs_le]
    constructor <;> linarith
  -- the exact value
  have hgO : (2 : ℝ) ^ T.shift = 2 ^ T.grid * 2 ^ 132 := by
    simp only [TableLayout.shift, Nat.add_eq]
    rw [pow_add]
  have hex : 2 ^ 47 * tableCoefExact T narrow u v i = 2 ^ 47 / 2 ^ T.grid * w * S := by
    simp only [tableCoefExact, S, w, β, mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    ring
  have h1 := abs_firstStage_sub_le (u := u) hT hw hv hi
  rw [hc] at h1
  have h2 := abs_sum_coef_le hT narrow i β
  have hround_le : (301 * (1200 * 2 ^ (T.coefWidth - 1)) * 2 ^ 100 +
      2 ^ 100 * (301 * 2 ^ (T.coefWidth - 1)) * 2 : ℝ) ≤ 1 / 2 * 2 ^ T.shift := by
    have h' : ((301 * (1200 * 2 ^ (T.coefWidth - 1)) * 2 ^ 100 +
        2 ^ 100 * (301 * 2 ^ (T.coefWidth - 1)) * 2 : ℕ) : ℝ) ≤
        ((2 ^ (T.shift - 1) : ℕ) : ℝ) := by exact_mod_cast hT.round_le
    push_cast at h'
    rw [hhalf] at h'
    linarith
  -- the error of the product
  have herr : |((s : ℝ) - 2 ^ (T.wideWidth - 1)) * W / 2 ^ T.shift -
      2 ^ 47 / 2 ^ T.grid * w * S| ≤ 1 / 2 := by
    have e : ((s : ℝ) - 2 ^ (T.wideWidth - 1)) * W / 2 ^ T.shift - 2 ^ 47 / 2 ^ T.grid * w * S =
        ((((s : ℝ) - 2 ^ (T.wideWidth - 1)) - 2 ^ 100 * S) * W +
          2 ^ 100 * S * (W - 2 ^ 79 * w)) / 2 ^ T.shift := by
      -- `2 ^ T.shift = 2 ^ T.grid * 2 ^ 132`, then a field identity
      rw [hgO]
      field_simp
      ring
    rw [e, abs_div, abs_of_pos hP, div_le_iff₀ hP]
    calc |(((s : ℝ) - 2 ^ (T.wideWidth - 1)) - 2 ^ 100 * S) * W +
          2 ^ 100 * S * (W - 2 ^ 79 * w)|
        ≤ |(((s : ℝ) - 2 ^ (T.wideWidth - 1)) - 2 ^ 100 * S) * W| +
          |2 ^ 100 * S * (W - 2 ^ 79 * w)| := abs_add_le _ _
      _ ≤ 301 * (1200 * 2 ^ (T.coefWidth - 1)) * 2 ^ 100 +
          2 ^ 100 * (301 * 2 ^ (T.coefWidth - 1)) * 2 := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hW0, abs_of_pos (by positivity :
            (0 : ℝ) < 2 ^ 100)]
          gcongr
      _ ≤ 1 / 2 * 2 ^ T.shift := hround_le
  rw [hex]
  exact abs_sub_le_one_of_half hround herr

/-- The coefficients at a node are at most `2 ^ 102` in absolute value. Generalizes level 8's
`abs_ballPCoef_lt`. -/
theorem abs_tableCoef_le (hT : T.Valid) (rows : ℕ → ℕ) (hv : 0 < v) (huv : v ≤ 2 ^ 20 * u)
    {i : ℕ} (hi : i < T.slots) : |tableCoef T rows u v i| ≤ 2 ^ 102 := by
  have hW := ballWeight_lt hv huv
  have hs : slot T.prodWidth i (tableCoefRows T rows u v) < 2 ^ 102 := by
    rw [slot_tableCoefRows hT rows hv huv hi, Nat.div_lt_iff_lt_mul (by positivity)]
    calc _ < 2 ^ T.prodWidth :=
          packed_bound hT (slot_lt T.wideWidth i (tableFirstStage T rows u v)) hW
      _ = 2 ^ 102 * 2 ^ T.shift := by rw [T.prodWidth_eq, pow_add]
  have hs' : ((slot T.prodWidth i (tableCoefRows T rows u v) : ℕ) : ℤ) < 2 ^ 102 := by
    exact_mod_cast hs
  have hW' : ((ballWeight u v : ℕ) : ℤ) < 2 ^ 100 := by exact_mod_cast hW
  have h0 : (0 : ℤ) ≤ ((slot T.prodWidth i (tableCoefRows T rows u v) : ℕ) : ℤ) :=
    Nat.cast_nonneg _
  have h0' : (0 : ℤ) ≤ ((ballWeight u v : ℕ) : ℤ) := Nat.cast_nonneg _
  unfold tableCoef
  rw [abs_le]
  constructor <;> linarith

/-! ### The rows of a field at a node -/

/-- The lists of the coefficients of the three frame components at the node `r = 32 u / v`, for
the wide rows `rows k m`. -/
def nodeCoefList (T : TableLayout) (rows : Fin 3 → ℕ → ℕ) (u v : ℕ) (k : Fin 3) : List ℤ :=
  tableCoefList T (tableCoefRows T (rows k) u v) (ballWeight u v)

/-- An entry of the list of a component is the coefficient of the node. -/
theorem nodeCoefList_getD (T : TableLayout) (rows : Fin 3 → ℕ → ℕ) (u v : ℕ) (k : Fin 3)
    {idx : ℕ} (h : idx < T.slots) :
    (nodeCoefList T rows u v k).getD idx 0 = tableCoef T (rows k) u v idx :=
  tableCoefList_getD T _ _ h

/-- **The packed rows at a node are those of the kernel.** Generalizes level 8's
`evenTableRows_get`. -/
theorem nodeTableRows_get (T : TableLayout) (rows : Fin 3 → ℕ → ℕ) (u v a : ℕ) (i : Fin 3)
    (τ : Bool) :
    (nodeTableRows T rows u v a).get i τ =
      zPack 128 601 (tableRowCoef (nodeCoefList T rows u v) a i τ) :=
  tableRowsOf_get T (ballWeight u v) (fun k ↦ tableCoefRows T (rows k) u v) a i τ

/-- **The rows at a node fit in signed slots of `128` bits**, with either sign. -/
theorem abs_nodeTableRowCoef_le (hT : T.Valid) (rows : Fin 3 → ℕ → ℕ) (hv : 0 < v)
    (huv : v ≤ 2 ^ 20 * u) (a : ℕ) (i : Fin 3) (τ : Bool) (q : ℕ) :
    |tableRowCoef (nodeCoefList T rows u v) a i τ q| ≤ 2 * 2 ^ 102 := by
  refine abs_tableRowCoef_le (fun k idx ↦ ?_) a i τ q
  by_cases h : idx < T.slots
  · rw [nodeCoefList_getD T rows u v k h]
    exact abs_tableCoef_le hT (rows k) hv huv h
  · rw [nodeCoefList, tableCoefList_getD_of_le T _ _ (not_lt.mp h), abs_zero]
    positivity

/-- The exact angular series of the component `i` of the field `a` of a table at the node
`r = 32 u / v`, for the narrow rows `narrow k m`. Level 8's `evenTableExact u v a i` is the case
of its layout and rows. -/
def nodeTableExact (T : TableLayout) (narrow : Fin 3 → ℕ → ℕ) (u v a : ℕ) (i : Fin 3)
    (θ : ℝ) : ℝ :=
  ∑ l ∈ range 150, tableCoefExact T (narrow i) u v (150 * a + l) * thetaMode i l θ

/-- The exact series is continuous in the polar angle. -/
theorem continuous_nodeTableExact (T : TableLayout) (narrow : Fin 3 → ℕ → ℕ) (u v a : ℕ)
    (i : Fin 3) : Continuous (nodeTableExact T narrow u v a i) :=
  continuous_finsetSum _ fun l _ ↦ continuous_const.mul (continuous_thetaMode i l)

private theorem abs_sub_add_one_le (x W : ℕ) :
    |(x : ℤ) - W| + 1 ≤ ((x - W + (W - x) + 1 : ℕ) : ℤ) := by
  rcases le_total x W with h | h
  · rw [abs_of_nonpos (by omega)]; omega
  · rw [abs_of_nonneg (by omega)]; omega

/-- **The trigonometric sums of the rows against the exact series**: within `150 / 2 ^ 47` at
every angle. Generalizes level 8's `abs_tableTrig_evenTableCoef_sub_le`. -/
theorem abs_tableTrig_sub_nodeTableExact_le (hT : T.Valid) {narrow wide : Fin 3 → ℕ → ℕ}
    (hw : ∀ k, ∀ m < 301, wide k m = tableSpreadRow T (narrow k m)) (hv : 0 < v)
    (huv : v ≤ 2 ^ 20 * u) {a : ℕ} (ha : a < T.fields) (i : Fin 3) (θ : ℝ) :
    |tableTrig (tableRowCoef (nodeCoefList T wide u v) a) i θ -
        nodeTableExact T narrow u v a i θ| ≤ 150 / 2 ^ 47 := by
  have hslots : T.slots = 150 * T.fields := rfl
  rw [tableTrig_tableRowCoef, nodeTableExact, ← sum_sub_distrib]
  have hb : ∀ l ∈ range 150,
      |((nodeCoefList T wide u v i).getD (150 * a + l) 0 : ℝ) / 2 ^ 47 * thetaMode i l θ -
        tableCoefExact T (narrow i) u v (150 * a + l) * thetaMode i l θ| ≤ 1 / 2 ^ 47 := by
    intro l hl
    have hidx : 150 * a + l < T.slots := by have := mem_range.mp hl; omega
    rw [nodeCoefList_getD T wide u v i hidx]
    have h := abs_tableCoef_sub_le hT (hw i) hv huv hidx
    have hm := abs_thetaMode_le i l θ
    have h1 : |(tableCoef T (wide i) u v (150 * a + l) : ℝ) / 2 ^ 47 -
        tableCoefExact T (narrow i) u v (150 * a + l)| ≤ 1 / 2 ^ 47 := by
      rw [show (tableCoef T (wide i) u v (150 * a + l) : ℝ) / 2 ^ 47 -
          tableCoefExact T (narrow i) u v (150 * a + l) =
          ((tableCoef T (wide i) u v (150 * a + l) : ℝ) -
            2 ^ 47 * tableCoefExact T (narrow i) u v (150 * a + l)) / 2 ^ 47 by field_simp,
        abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 47)]
      exact div_le_div_of_nonneg_right h (by positivity)
    rw [← sub_mul, abs_mul]
    calc _ ≤ (1 : ℝ) / 2 ^ 47 * 1 := mul_le_mul h1 hm (abs_nonneg _) (by positivity)
      _ = 1 / 2 ^ 47 := mul_one _
  calc _ ≤ ∑ l ∈ range 150, (1 : ℝ) / 2 ^ 47 := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hb)
    _ = 150 / 2 ^ 47 := by rw [sum_const, card_range]; norm_num

/-- **The exact series is at most the sum of the coefficients**: `tableAbsOf` of the row of the
component, over `2 ^ 47`. Generalizes level 8's `abs_evenTableExact_le`. -/
theorem abs_nodeTableExact_le (hT : T.Valid) {narrow wide : Fin 3 → ℕ → ℕ}
    (hw : ∀ k, ∀ m < 301, wide k m = tableSpreadRow T (narrow k m)) (hv : 0 < v)
    (huv : v ≤ 2 ^ 20 * u) {a : ℕ} (ha : a < T.fields) (i : Fin 3) (θ : ℝ) :
    |nodeTableExact T narrow u v a i θ| ≤
      (tableAbsOf T (tableCoefRows T (wide i) u v) (ballWeight u v) a : ℝ) / 2 ^ 47 := by
  have hslots : T.slots = 150 * T.fields := rfl
  unfold nodeTableExact tableAbsOf
  rw [natSum_eq_sum, Nat.cast_sum, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l hl ↦ ?_)
  have hidx : 150 * a + l < T.slots := by have := mem_range.mp hl; omega
  have h := abs_tableCoef_sub_le hT (hw i) hv huv hidx
  have hm := abs_thetaMode_le i l θ
  have hpn : |(tableCoef T (wide i) u v (150 * a + l) : ℝ)| + 1 ≤
      ((Nat.sub (slot T.prodWidth (150 * a + l) (tableCoefRows T (wide i) u v))
          (ballWeight u v) +
        Nat.sub (ballWeight u v)
          (slot T.prodWidth (150 * a + l) (tableCoefRows T (wide i) u v)) + 1 : ℕ) : ℝ) := by
    have hz : |tableCoef T (wide i) u v (150 * a + l)| + 1 ≤
        ((Nat.sub (slot T.prodWidth (150 * a + l) (tableCoefRows T (wide i) u v))
            (ballWeight u v) +
          Nat.sub (ballWeight u v)
            (slot T.prodWidth (150 * a + l) (tableCoefRows T (wide i) u v)) + 1 : ℕ) : ℤ) := by
      unfold tableCoef
      exact abs_sub_add_one_le _ _
    exact_mod_cast hz
  have hc : |tableCoefExact T (narrow i) u v (150 * a + l)| ≤
      ((Nat.sub (slot T.prodWidth (150 * a + l) (tableCoefRows T (wide i) u v))
          (ballWeight u v) +
        Nat.sub (ballWeight u v)
          (slot T.prodWidth (150 * a + l) (tableCoefRows T (wide i) u v)) + 1 : ℕ) : ℝ) /
        2 ^ 47 := by
    rw [le_div_iff₀ (by positivity)]
    have h3 := abs_sub_abs_le_abs_sub (2 ^ 47 * tableCoefExact T (narrow i) u v (150 * a + l))
      (tableCoef T (wide i) u v (150 * a + l) : ℝ)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 47), abs_sub_comm] at h3
    linarith
  rw [abs_mul]
  calc _ ≤ ((Nat.sub (slot T.prodWidth (150 * a + l) (tableCoefRows T (wide i) u v))
          (ballWeight u v) +
        Nat.sub (ballWeight u v)
          (slot T.prodWidth (150 * a + l) (tableCoefRows T (wide i) u v)) + 1 : ℕ) : ℝ) /
        2 ^ 47 * 1 := mul_le_mul hc hm (abs_nonneg _) (by positivity)
    _ = _ := mul_one _

/-- The real coefficients of the field `a` of a stored table: the signed slot `150 a + l` of the
narrow row `m` of the component `k` over `2 ^ grid`. Level 8's `intermediateCoeffs j` is the
case of its layout and rows. -/
def tableCoeffs (T : TableLayout) (narrow : Fin 3 → ℕ → ℕ) (a : ℕ) (k : Fin 3)
    (m : Fin (300 + 1)) (l : Fin 150) : ℝ :=
  (signedSlot T.coefWidth (150 * a + l) (narrow k m) : ℝ) / 2 ^ T.grid

/-- **The exact series is the frame component of the field of the table at the node.** For the
table with the coefficients `tableCoeffs T narrow a`, read at any degrees: at the point of
radius `32 u / v` and polar angle `θ ∈ (0, π)`, component `i` of `tableField 22` of the table is
`nodeTableExact T narrow u v a i θ`. Generalizes level 8's
`inner_frame_intermediateField_ballNode`, which has the factor `(4π)^(-1/2)` of its fields. -/
theorem nodeTableExact_eq_inner (T : TableLayout) (narrow : Fin 3 → ℕ → ℕ) (hu : 0 < u)
    (hv : 0 < v) (a : ℕ) (i : Fin 3) {Dβ Dθ : ℕ} (h₁ : 2 * 300 ≤ Dβ) (h₂ : 2 * 150 ≤ Dθ)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    nodeTableExact T narrow u v a i θ =
      ⟪frame θ 0 i, tableField 22 (fun k ↦
        ((intermediateTable (tableCoeffs T narrow a) k).resize : TrigPoly2 Dβ Dθ ℝ))
        (point (32 * u / v) θ 0)⟫ := by
  have hβ := ballNodeBeta_mem hu hv
  set β := ballNodeBeta u v
  have hsn : Real.sin β ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, Real.pi_pos])).ne'
  have hcs : Real.cos β ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, Real.pi_pos],
    hβ.2⟩).ne'
  have h := inner_frame_compactifiedFrameField (s := 22)
    (T := fun k β θ ↦ ((intermediateTable (tableCoeffs T narrow a) k).resize :
      TrigPoly2 Dβ Dθ ℝ).eval β θ) (by norm_num) hβ hθ 0 i
  rw [← tan_ballNodeBeta hv]
  change _ = ⟪frame θ 0 i, compactifiedFrameField 22 (fun k β θ ↦
    ((intermediateTable (tableCoeffs T narrow a) k).resize : TrigPoly2 Dβ Dθ ℝ).eval β θ)
    (point (22 * Real.tan β) θ 0)⟫
  have h' : ⟪frame θ 0 i, compactifiedFrameField 22 (fun k β θ ↦
      ((intermediateTable (tableCoeffs T narrow a) k).resize : TrigPoly2 Dβ Dθ ℝ).eval β θ)
      (point (22 * Real.tan β) θ 0)⟫ =
      Real.cos β ^ 2 / Real.sin β *
        ((intermediateTable (tableCoeffs T narrow a) i).resize : TrigPoly2 Dβ Dθ ℝ).eval β θ := by
    rw [← h]; field_simp
  rw [h', eval_resize h₁ h₂, eval_intermediateTable]
  -- the two double sums agree term by term after the sums over `range` are sums over `Fin`;
  -- level 8's proof of `inner_frame_intermediateField_ballNode` ends the same way
  simp only [nodeTableExact, tableCoefExact, tableCoeffs, Finset.sum_range, mul_sum, sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun m _ ↦ ?_
  ring

end NavierStokes.Nonuniqueness.Exact.InverseResidual
