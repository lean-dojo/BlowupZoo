/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.MassBound
public import NavierStokes.Nonuniqueness.Exact.Trial.MassRowPrograms
public import CAS.Numerics.TwoStageRowBounds

/-!
# The mass of a combination of decaying fields from rounded first-stage rows

## Motivation

Level 8 bounds the mass `∫ |∑ⱼ cⱼ φⱼ|²` of every combination of its 19 even fields by an integer
matrix that the kernel computes (`integral_norm_sq_sum_smul_le_massRowGram`). The theorem fixes
19 fields, the scale 22, and data rows of numerators below `2⁴⁵` on the grid `2⁻³⁶` in slots of
127 bits. The 18 even inverse fields of November are exact binary64 numbers: numerators up to
`2¹⁰³` on the grid `2⁻¹⁰³`, in slots of 186 bits. Which statement holds for any number of fields
and any such data, and still uses level 8's kernel programs for the angular part?

## The idea

Level 8's program has three parts. The first stage contracts the data rows of a field with the
words of `sin((2m+2)βₐ)`: 150 slots. The slots are rounded to 67 bits (`massRounded`). The
rounded slots of two fields are paired with a stored integer Gram matrix of the angular parts
(`massEntry`, `massCombined`, `massHatColumn`). Only the first part sees the data, and the
other two read it through `massRounded` of a row of 127-bit slots. So for wider data it is
enough to round the first stage, slot by slot, into 127-bit slots (`roundRow`): the two
roundings together cost `1/2 + 2⁻⁶³` units of the grid `2^-(D - r)`, where `2ʳ` is the first
rounding. With `r = w - 127` the biases of the two slot widths correspond.

The rest is level 8's argument with the sizes as variables: the sine rule on the rounded angular
parts is below the form of `massHatPlus` (`sum_quarterSinWeight_mul_sq_le_massEntry_grid`), the
node Gram form is below the weighted form of the row Gram matrices (`sum_nodeGram_le_rowGramOf`),
and the mass of every combination is below that form plus the node errors
(`integral_norm_sq_sum_smul_le_rowGramOf`).

## Main results

* `DecayingCoefficients.massNodeValue`, `eval_weightedVelocityTrig_massNode` (scope: all decaying
  fields with 300 by 150 modes): the weighted velocity tables at the nodes of the mass rule.
* `roundedNodeV`, `sum_quarterSinWeight_mul_sq_le_massEntry_grid`,
  `sum_nodeGram_le_rowGramOf`, `integral_norm_sq_sum_smul_le_rowGramOf` (all families of `n`
  such fields of one positive scale, all rows, all grids `g`): the mass bound from rows.
* `slot_roundRowOf` (all slot widths, all numbers of slots): the slots of a row rounded slot by
  slot into narrower slots.
* `slot_roundRow`, `abs_massRounded_roundRow_sub_le` (all rows of 150 slots, all widths
  `w = r + 127` with `1 ≤ r`): the two roundings.
* `abs_sepSum_sub_rounded_le` (all separable sums `∑ₗ (∑ₘ cₘₗ βₘ) τₗ`, all rounded slots within
  `ε`) and its case `abs_factor_sub_rounded_le` for a factor table: the general form of level
  8's `abs_factor_sub_massRounded_le`, which is the case `ε = 1/2`.
* `abs_sepSum_sub_roundRow_le` (all separable sums, all widths `w = r + 127` with `1 ≤ r ≤ D`,
  all first stages with bounds per coefficient whose slots fit `r + 125` bits) and its case
  `abs_factor_sub_roundRow_le` for a factor table and one bound for all coefficients: the value
  from the rounded first stage on the grid `2^-(D - r)`.
* `abs_transportedValue_sub_roundedValue_le` (all decaying fields with data rows
  `FieldRows F D w d`, `w = r + 127`, `1 ≤ r ≤ D`, and a numerator bound `d` that meets the slot
  conditions `h₁`, `h₂`): the velocity factors from the rounded first stage.
* `roundedNodeError`, `abs_massNodeValue_sub_roundedNodeV_le` (all families with such data
  rows): the hypothesis `hδ` of `integral_norm_sq_sum_smul_le_rowGramOf` for the rows
  `roundedRowStage`.
* `rowPartialOf_eq_sum`, `abs_sub_le_of_rowPartialCheckOf` (all `n`): the check of the weighted
  partial sums of the row Gram matrices of `n` fields.

## Relations

The programs `roundRowOf`, `roundRow`, `roundedStage`, `roundedRowStage`, `rowGramOf`,
`rowPartialOf` and `rowPartialCheckOf` are defined in `Exact/Trial/MassRowPrograms.lean`, which
has no proofs. Level 8's `massNodeW F j` is `(F j).massNodeValue`, `massRowGram lit a rad pol sw`
is `rowGramOf` of the rows `massRowStage lit a rad pol sw`, `massPartialCheckOf` is
`rowPartialCheckOf 19`. The columns are level 8's `massHatColumn` with `massHatColumn_spec`,
`sum_sum_massTheta_le_massHatPlus` and the stored `massCol`; the `β` weights are `massOmega`
with `quarterTrapezoidWeight_mul_massNodeT_sq_le`. The data rows of the November fields are
`Exact.Interaction.fieldRows` (`ExactCert/Interaction/Fields.lean`) with `D = 103`, `w = 186`,
so `r = 59` and the grid is `2⁻⁴⁴`. The first stage is read by SymLean's
`signedSlot_packedRowCombination` with `fitsSlot_sum_mul_le`
(`CAS/Numerics/PackedLinearAlgebra.lean`, `TwoStageRowBounds.lean`).
`abs_sepSum_sub_roundRow_le` is stated for the first stages of the gradient factors too; their
fit is `natAbs_signedSlot_gradientFirstStage_le` (`Exact/Trial/GradRows.lean`).

## What stays open

The instance for the November fields is not in this module: its programs are in
`Exact/Trial/MassPrograms.lean`, the stored partial sums and the checks of the 76 batches in
`ExactCert/TrialGram/`, the final matrix in `Exact/Trial/MassFinal.lean`. The gradient Gram
needs other angular kinds and is not covered by these rows; its programs are in
`Exact/Trial/GradRowPrograms.lean`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open MeasureTheory PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset
open CAS.Analysis

variable {n : ℕ}

/-! ### The nodes of one field -/

namespace DecayingCoefficients

/-- The velocity table `k` of a field at the node of the mass rule, its `β`-derivative at
`β = π/2`. Level 8's `massNodeW F j` is `(F j).massNodeValue`. -/
def massNodeValue (B : DecayingCoefficients 300 150) (k : Fin 3) (a : Fin 304) (b : Fin 613) :
    ℝ :=
  if (a : ℕ) = 303 then
    (B.velocityTrig k).dβ.eval ((a : ℕ) * Real.pi / (2 * 303)) ((b : ℕ) * Real.pi / (2 * 612))
  else
    (B.velocityTrig k).eval ((a : ℕ) * Real.pi / (2 * 303)) ((b : ℕ) * Real.pi / (2 * 612))

/-- The weighted velocity tables of a field at the nodes of the mass rule: level 8's
`weightedVelocityTrig_eq_massNode` for the family that is constantly `B`. -/
theorem eval_weightedVelocityTrig_massNode (B : DecayingCoefficients 300 150) (k : Fin 3)
    (a : Fin (303 + 1)) (b : Fin (612 + 1)) :
    (B.weightedVelocityTrig k).eval (a * Real.pi / (2 * (303 : ℕ)))
      (b * Real.pi / (2 * (612 : ℕ))) = massNodeT a * B.massNodeValue k a b :=
  weightedVelocityTrig_eq_massNode (fun _ ↦ B) 0 k a b

end DecayingCoefficients

/-! ### The mass form from rounded rows -/

/-- The node value from the rounded slots of a row `X j k a` of 150 slots of 127 bits and the
rounded angular parts, on the grid `2^-g`. -/
def roundedNodeV (g : ℕ) (X : ℕ → ℕ → ℕ → ℕ) (j : Fin n) (k : Fin 3) (a : Fin 304)
    (b : Fin 613) : ℝ :=
  (∑ l : Fin 150, (massRounded (X j k a) l : ℝ) *
    massTheta k l ((b : ℕ) * Real.pi / (2 * 612))) / 2 ^ g

/-- One component, any number of fields, any grid: the sine-rule form of a combination of the
node values is at most the form of the integer Gram entries over `2^193 (2^g)²`. Twin of
`sum_quarterSinWeight_mul_sq_le_massEntry`. -/
theorem sum_quarterSinWeight_mul_sq_le_massEntry_grid (hconv : massConvBoundCheck = true)
    {Mcol : ℕ → ℕ} {k : ℕ} (hk : k < 3) (hcol : ∀ l' < 150, Mcol l' = massHatColumn k l')
    {g : ℕ} (H : Fin n → ℕ) (c : Fin n → ℝ) :
    ∑ b : Fin 613, quarterSinWeight 612 b * (∑ j, c j * ((∑ l : Fin 150,
      (massRounded (H j) l : ℝ) * massTheta k l ((b : ℕ) * Real.pi / (2 * 612))) / 2 ^ g)) ^ 2 ≤
    (∑ i, ∑ j, c i * c j * (massEntry (massSpread (H i)) (massCombined (H j) Mcol) : ℝ)) /
      (2 ^ 193 * (2 ^ g) ^ 2) := by
  set θ : Fin 613 → ℝ := fun b ↦ (b : ℕ) * Real.pi / (2 * 612)
  set w : Fin 613 → ℝ := fun b ↦ quarterSinWeight 612 b
  set x : Fin n → ℕ → ℝ := fun j l ↦ (massRounded (H j) l : ℝ)
  set v : ℕ → ℝ := fun l ↦ ∑ j, c j * x j l
  set T : ℕ → ℕ → Fin 613 → ℝ := fun l l' b ↦ massTheta k l (θ b) * massTheta k l' (θ b)
  have hv : ∀ b : Fin 613, ∑ j, c j * ((∑ l : Fin 150, x j l * massTheta k l (θ b)) / 2 ^ g) =
      (∑ l ∈ range 150, v l * massTheta k l (θ b)) / 2 ^ g := by
    intro b
    have e1 : ∀ j, c j * ((∑ l : Fin 150, x j l * massTheta k l (θ b)) / 2 ^ g) =
        (∑ l ∈ range 150, c j * x j l * massTheta k l (θ b)) / 2 ^ g := by
      intro j
      rw [mul_div_assoc', Finset.mul_sum,
        Fin.sum_univ_eq_sum_range (fun l ↦ c j * (x j l * massTheta k l (θ b))) 150]
      refine congrArg (· / (2 : ℝ) ^ g) (sum_congr rfl fun l _ ↦ by ring)
    rw [sum_congr rfl fun j _ ↦ e1 j, ← Finset.sum_div, Finset.sum_comm]
    refine congrArg (· / (2 : ℝ) ^ g) (sum_congr rfl fun l _ ↦ ?_)
    simp only [v, Finset.sum_mul]
  have hb : ∀ b : Fin 613, w b * ((∑ l ∈ range 150, v l * massTheta k l (θ b)) / 2 ^ g) ^ 2 =
      (∑ l ∈ range 150, ∑ l' ∈ range 150, v l * v l' * (2 ^ 193 * (w b * T l l' b))) /
        (2 ^ 193 * (2 ^ g) ^ 2) := by
    intro b
    rw [div_pow, sq, Finset.sum_mul_sum, ← mul_div_assoc, Finset.mul_sum, Finset.sum_div,
      Finset.sum_div]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div]
    refine sum_congr rfl fun l' _ ↦ ?_
    simp only [T]
    field_simp
  have hentry : ∀ i j : Fin n, (massEntry (massSpread (H i)) (massCombined (H j) Mcol) : ℝ) =
      ∑ l ∈ range 150, x i l * ∑ l' ∈ range 150, x j l' * (massHatPlus k l l' : ℝ) := by
    intro i j
    have hMlt : ∀ l' < 150, Mcol l' < 2 ^ (massWidth * 150) := fun l' hl' ↦ by
      rw [hcol l' hl']; exact (massHatColumn_spec hconv hk hl').1
    have hM : ∀ l < 150, ∀ l' < 150, signedSlot massWidth (149 - l) (Mcol l') =
        massHatPlus k l l' := fun l hl l' hl' ↦ by
      rw [hcol l' hl']; exact (massHatColumn_spec hconv hk hl').2 l hl
    rw [massEntry_eq hMlt hM fun l hl l' hl' ↦ natAbs_massHatPlus_le hconv hk hl hl']
    push_cast
    rfl
  calc ∑ b : Fin 613, quarterSinWeight 612 b * (∑ j, c j * ((∑ l : Fin 150,
        (massRounded (H j) l : ℝ) * massTheta k l ((b : ℕ) * Real.pi / (2 * 612))) / 2 ^ g)) ^ 2
      = ∑ b : Fin 613, (∑ l ∈ range 150, ∑ l' ∈ range 150,
          v l * v l' * (2 ^ 193 * (w b * T l l' b))) / (2 ^ 193 * (2 ^ g) ^ 2) :=
        sum_congr rfl fun b _ ↦ by rw [← hb b, ← hv b]
    _ = (∑ l ∈ range 150, ∑ l' ∈ range 150, v l * v l' * (2 ^ 193 *
          ∑ b : Fin 613, w b * T l l' b)) / (2 ^ 193 * (2 ^ g) ^ 2) := by
        rw [← Finset.sum_div]
        refine congrArg (· / ((2 : ℝ) ^ 193 * (2 ^ g) ^ 2)) ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun l' _ ↦ ?_
        rw [Finset.mul_sum univ (fun b ↦ w b * T l l' b) (2 ^ 193),
          Finset.mul_sum univ _ (v l * v l')]
    _ ≤ (∑ l ∈ range 150, ∑ l' ∈ range 150, v l * v l' * (massHatPlus k l l' : ℝ)) /
          (2 ^ 193 * (2 ^ g) ^ 2) :=
        div_le_div_of_nonneg_right (sum_sum_massTheta_le_massHatPlus hk v) (by positivity)
    _ = _ := by
        rw [← sum_sum_mul_mul_sum_sum c x (fun l l' ↦ (massHatPlus k l l' : ℝ)) 150]
        simp only [hentry]

/-- The node Gram form is at most the row-weighted form of the row Gram matrices, for any
nonnegative row weights `ω`, given the stored columns of `massHatPlus`. Twin of
`sum_nodeGram_le_massRowGram`. -/
theorem sum_nodeGram_le_rowGramOf (hconv : massConvBoundCheck = true) {Mcol : ℕ → ℕ → ℕ}
    (hcol : ∀ k < 3, ∀ l' < 150, Mcol k l' = massHatColumn k l') {g : ℕ} (ω : Fin 304 → ℝ)
    (hω0 : ∀ a, 0 ≤ ω a) (X : ℕ → ℕ → ℕ → ℕ) (c : Fin n → ℝ) :
    ∑ i, ∑ j, c i * c j * nodeGram ω (fun b : Fin 613 ↦ quarterSinWeight 612 b)
        (roundedNodeV g X) i j ≤
      ∑ a : Fin 304, ω a / (2 ^ 193 * (2 ^ g) ^ 2) *
        ∑ i, ∑ j, c i * c j * (rowGramOf (fun j k ↦ X j k a) Mcol i j : ℝ) := by
  rw [sum_sum_mul_mul_nodeGram]
  refine sum_le_sum fun a _ ↦ ?_
  set E : ℕ → Fin n → Fin n → ℝ := fun k i j ↦
    (massEntry (massSpread (X i k a)) (massCombined (X j k a) (Mcol k)) : ℝ)
  have hk : ∀ k : Fin 3, ∑ b : Fin 613, quarterSinWeight 612 b *
      (∑ j, c j * roundedNodeV g X j k a b) ^ 2 ≤
      (∑ i, ∑ j, c i * c j * E k i j) / (2 ^ 193 * (2 ^ g) ^ 2) := fun k ↦
    sum_quarterSinWeight_mul_sq_le_massEntry_grid hconv k.isLt (hcol k k.isLt)
      (fun j : Fin n ↦ X j k a) c
  have hrow : ∀ i j : Fin n, (rowGramOf (fun j k ↦ X j k a) Mcol i j : ℝ) =
      E 0 i j + E 1 i j + E 2 i j := by
    intro i j
    simp only [rowGramOf, E]
    push_cast
    rfl
  have hω := hω0 a
  calc ∑ b : Fin 613, ω a * quarterSinWeight 612 b *
        ∑ k, (∑ j, c j * roundedNodeV g X j k a b) ^ 2
      = ω a * ∑ k : Fin 3, ∑ b : Fin 613, quarterSinWeight 612 b *
          (∑ j, c j * roundedNodeV g X j k a b) ^ 2 := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact sum_congr rfl fun k _ ↦ sum_congr rfl fun b _ ↦ by ring
    _ ≤ ω a * ∑ k : Fin 3, (∑ i, ∑ j, c i * c j * E k i j) / (2 ^ 193 * (2 ^ g) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun k _ ↦ hk k) hω
    _ = _ := by
        simp only [Fin.sum_univ_three, hrow, Fin.val_zero, Fin.val_one, Fin.val_two]
        rw [mul_comm, div_mul_eq_mul_div, mul_comm]
        simp only [← add_div, ← Finset.sum_add_distrib, mul_add]
        ring

/-- **The mass of a combination from rounded rows.** For `n` decaying fields of one scale
`s > 0` and rows `X j k a` whose node values `roundedNodeV g X` are within `δ j k` of the
velocity tables at the nodes of the mass rule, the mass of every combination is at most the
weighted form of the row Gram matrices plus the node errors. Twin of
`integral_norm_sq_sum_smul_le_massRowGram`. -/
theorem integral_norm_sq_sum_smul_le_rowGramOf {F : Fin n → DecayingCoefficients 300 150}
    {s : ℝ} (hs : 0 < s) (hF : ∀ j, (F j).scale = s) {g : ℕ} (X : ℕ → ℕ → ℕ → ℕ)
    (δ : Fin n → Fin 3 → ℝ)
    (hδ : ∀ j k (a : Fin 304) (b : Fin 613),
      |(F j).massNodeValue k a b - roundedNodeV g X j k a b| ≤ δ j k)
    {lit : ℕ} (hlit : WordsSound 606 lit) (hconv : massConvBoundCheck = true)
    {Mcol : ℕ → ℕ → ℕ} (hcol : ∀ k < 3, ∀ l' < 150, Mcol k l' = massHatColumn k l') {η : ℝ}
    (hη : 0 < η) (c : Fin n → ℝ) :
    ∫ x, ‖∑ j, c j • (F j).cartesianVelocity x‖ ^ 2 ≤
      4 * Real.pi * s ^ 3 * ((1 + η) * ∑ a : Fin 304,
          massOmega lit a / (2 ^ 193 * (2 ^ g) ^ 2) *
            ∑ i, ∑ j, c i * c j * (rowGramOf (fun j k ↦ X j k a) Mcol i j : ℝ) +
        (1 + 1 / η) * ((∑ a : Fin 304, massOmega lit a) * (∑ j, ∑ k, δ j k ^ 2)) *
          ∑ j, c j ^ 2) := by
  refine (integral_norm_sq_sum_smul_le_of_nodes F hs hF (N := 303) (P := 612) (by norm_num)
    (by norm_num) (by norm_num) (fun a ↦ massNodeT a)
    (fun j k a b ↦ (F j).massNodeValue k a b) (roundedNodeV g X)
    (fun j k a b ↦ (F j).eval_weightedVelocityTrig_massNode k a b) δ hδ
    (massOmega lit) (fun b ↦ quarterSinWeight 612 b)
    (quarterTrapezoidWeight_mul_massNodeT_sq_le hlit) (fun _ ↦ le_rfl) hη c).trans ?_
  rw [sum_quarterSinWeight (by norm_num), mul_one]
  gcongr
  exact sum_nodeGram_le_rowGramOf hconv hcol (massOmega lit) (massOmega_nonneg lit) X c

/-! ### Two roundings of a slot -/

/-- **Two roundings of one slot.** A slot `x` of width `w = r + 127` whose signed value is below
`2^(r + 125)` in absolute value, rounded by `2^r` into a slot of width `127` and then by level
8's `massRoundSlot`, is within `1/2 + 2⁻⁶³` of its signed value over `2^(r + 62)`. -/
theorem abs_massRoundSlot_roundSlotBiased_sub_le {w r x : ℕ} (hr : 1 ≤ r) (hrw : r + 127 = w)
    (hz : |(x : ℝ) - slotBias w| < 2 ^ (r + 125)) :
    roundSlotBiased w 127 r x < 2 ^ 127 ∧
      |((massRoundSlot (roundSlotBiased w 127 r x) : ℤ) - slotBias 67 : ℝ) -
        ((x : ℤ) - slotBias w : ℝ) / 2 ^ (r + 62)| ≤ 1 / 2 + 1 / 2 ^ 63 := by
  have hsw : r < w := by omega
  obtain ⟨hlo, hlt⟩ := roundSlotBiased_fits (w := w) (o := 127) (s := r) (b := 125) hsw
    (by norm_num) hz
  refine ⟨hlt, ?_⟩
  have h1 := abs_roundSlotBiased_sub_le (o := 127) hr hsw hlo
  have h2 := (massRoundSlot_spec (roundSlotBiased w 127 r x) hlt).2
  have h3 : |((roundSlotBiased w 127 r x : ℤ) - slotBias 127 : ℝ) / 2 ^ 62 -
      ((x : ℤ) - slotBias w : ℝ) / 2 ^ (r + 62)| ≤ 1 / 2 ^ 63 := by
    have e3 : ((roundSlotBiased w 127 r x : ℤ) - slotBias 127 : ℝ) / 2 ^ 62 -
        ((x : ℤ) - slotBias w : ℝ) / 2 ^ (r + 62) =
        (((roundSlotBiased w 127 r x : ℤ) - slotBias 127 : ℝ) -
          ((x : ℤ) - slotBias w : ℝ) / 2 ^ r) / 2 ^ 62 := by
      rw [pow_add]
      field_simp
    rw [e3, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 62)]
    calc _ ≤ (1 / 2 : ℝ) / 2 ^ 62 := div_le_div_of_nonneg_right h1 (by positivity)
      _ = 1 / 2 ^ 63 := by norm_num
  calc |((massRoundSlot (roundSlotBiased w 127 r x) : ℤ) - slotBias 67 : ℝ) -
        ((x : ℤ) - slotBias w : ℝ) / 2 ^ (r + 62)|
      ≤ |((massRoundSlot (roundSlotBiased w 127 r x) : ℤ) - slotBias 67 : ℝ) -
          ((roundSlotBiased w 127 r x : ℤ) - slotBias 127 : ℝ) / 2 ^ 62| +
        |((roundSlotBiased w 127 r x : ℤ) - slotBias 127 : ℝ) / 2 ^ 62 -
          ((x : ℤ) - slotBias w : ℝ) / 2 ^ (r + 62)| := abs_sub_le _ _ _
    _ ≤ 1 / 2 + 1 / 2 ^ 63 := add_le_add h2 h3

/-- The slots of a rounded row `roundRowOf`, for all widths, all depths `d` and all numbers
`q ≤ 2^d` of slots. The widths are variables here, so that no step meets a closed power of
two. -/
theorem slot_roundRowOf (w o r d q H : ℕ) {l : ℕ} (hl : l < q) (hq : q ≤ 2 ^ d) :
    slot o l (roundRowOf w o r d q H) = roundSlotBiased w o r (slot w l H) % 2 ^ o := by
  have h := slot_mapRowByHalving
    (f := fun x ↦ Nat.mod (roundSlotBiased w o r x) (Nat.pow 2 o)) (w := w) (o := o) d
    (x := H) fun k _ ↦ Nat.mod_lt _ (Nat.two_pow_pos o)
  have e₁ : slot o l (roundRowOf w o r d q H) =
      slot o l (mapRowByHalving (fun x ↦ Nat.mod (roundSlotBiased w o r x) (Nat.pow 2 o))
        w o d H) := slot_mod_two_pow hl _
  exact e₁.trans (h.2 l (lt_of_lt_of_le hl hq))

/-- The slots of the rounded row `roundRow`. -/
theorem slot_roundRow (w r H : ℕ) {l : ℕ} (hl : l < 150) :
    slot 127 l (roundRow w r H) = roundSlotBiased w 127 r (slot w l H) % 2 ^ 127 :=
  slot_roundRowOf w 127 r 8 150 H hl (by norm_num)

/-- **The rounded slots of a rounded row**: for a row `H` of slots of width `w = r + 127` whose
signed slot `l < 150` is below `2^(r + 125)` in absolute value, `massRounded (roundRow w r H) l`
is within `1/2 + 2⁻⁶³` of the signed slot over `2^(r + 62)`. -/
theorem abs_massRounded_roundRow_sub_le {w r H : ℕ} (hr : 1 ≤ r) (hrw : r + 127 = w) {l : ℕ}
    (hl : l < 150) (hb : |((signedSlot w l H : ℤ) : ℝ)| < 2 ^ (r + 125)) :
    |(massRounded (roundRow w r H) l : ℝ) - ((signedSlot w l H : ℤ) : ℝ) / 2 ^ (r + 62)| ≤
      1 / 2 + 1 / 2 ^ 63 := by
  have e : ((signedSlot w l H : ℤ) : ℝ) = ((slot w l H : ℤ) - slotBias w : ℝ) := by
    rw [signedSlot]
    push_cast
    ring
  have hz : |((slot w l H : ℕ) : ℝ) - slotBias w| < 2 ^ (r + 125) := by
    rw [e] at hb
    exact_mod_cast hb
  obtain ⟨hlt, h⟩ := abs_massRoundSlot_roundSlotBiased_sub_le hr hrw hz
  have hslot : slot 127 l (roundRow w r H) = roundSlotBiased w 127 r (slot w l H) := by
    rw [slot_roundRow w r H hl, Nat.mod_eq_of_lt hlt]
  have e' : (massRounded (roundRow w r H) l : ℝ) =
      ((massRoundSlot (roundSlotBiased w 127 r (slot w l H)) : ℤ) - slotBias 67 : ℝ) := by
    rw [massRounded, hslot]
    push_cast
    ring
  rw [e', e]
  exact h

/-! ### A factor value from rounded slots -/

/-- **A separable sum from any rounded slots.** A separable sum `∑ₗ (∑ₘ cₘₗ βₘ(A)) τₗ(Θ)`,
numbers `x l` with `x l / 2^g` within `ε / 2^g` of `λₗ ∑ₘ cₘₗ βₘ(A')` for other modes `A'`, and
any numbers `φₗ` close to `τₗ(Θ) / λₗ`: the value `∑ₗ xₗ φₗ / 2^g` is within
`(∑ |c| w)(2⁻⁶² T + (1 + 2⁻⁶²) e) + L Φ ε / 2^g` of the sum. For all coefficient arrays and all
parts `βp`, `θp`. -/
theorem abs_sepSum_sub_rounded_le {n₁ L : ℕ} (c : Fin n₁ → Fin L → ℝ)
    (βp : (Fin 2 → ℕ → ℝ) → ℕ → ℝ) (θp : (Fin 2 → ℕ → ℝ) → Fin L → ℝ)
    (A A' Θ : Fin 2 → ℕ → ℝ) (w : ℕ → ℝ)
    (hβ1 : ∀ m : Fin n₁, |βp A m| ≤ w m)
    (hβ2 : ∀ m : Fin n₁, |βp A m - βp A' m| ≤ w m * (1 / 2 ^ 62))
    {T et Φ ε : ℝ} (hT : ∀ l, |θp Θ l| ≤ T) {g : ℕ} (lam : Fin L → ℝ)
    (x : Fin L → ℝ)
    (hx : ∀ l, |x l / 2 ^ g - lam l * ∑ m : Fin n₁, c m l * βp A' m| ≤ ε / 2 ^ g)
    (φ : Fin L → ℝ) (het : ∀ l, |θp Θ l - lam l * φ l| ≤ et)
    (hφ : ∀ l, |φ l| ≤ Φ) :
    |∑ l : Fin L, (∑ m : Fin n₁, c m l * βp A m) * θp Θ l -
        (∑ l : Fin L, x l * φ l) / 2 ^ g| ≤
      (∑ l : Fin L, ∑ m : Fin n₁, |c m l| * w m) * (1 / 2 ^ 62 * T + (1 + 1 / 2 ^ 62) * et) +
        L * Φ * ε / 2 ^ g := by
  -- The second half of the proof of `abs_factor_sub_massRounded_le`.
  set α' : Fin n₁ → ℝ := fun m ↦ βp A' m
  set sv : Fin L → ℝ := fun l ↦ ∑ m : Fin n₁, c m l * α' m
  have hsplit : ∑ l : Fin L, (∑ m : Fin n₁, c m l * βp A m) * θp Θ l -
        (∑ l : Fin L, x l * φ l) / 2 ^ g =
      (∑ l : Fin L, (∑ m : Fin n₁, c m l * βp A m) * θp Θ l -
        ∑ l : Fin L, sv l * (lam l * φ l)) +
      ∑ l : Fin L, (lam l * sv l - x l / 2 ^ g) * φ l := by
    rw [sum_div]
    simp only [sub_mul, sum_sub_distrib]
    have : ∀ l : Fin L, x l * φ l / 2 ^ g = x l / 2 ^ g * φ l := fun l ↦ by ring
    simp only [this]
    have h2 : ∀ l : Fin L, sv l * (lam l * φ l) = lam l * sv l * φ l := fun l ↦ by ring
    simp only [h2]
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact abs_sepSum_sub_le univ univ c (fun m : Fin n₁ ↦ βp A m) α'
      (fun m : Fin n₁ ↦ w m) (θp Θ) (fun l ↦ lam l * φ l)
      (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 62) (fun m _ ↦ hβ2 m)
      (fun m _ ↦ hβ1 m) (fun l _ ↦ hT l) (fun l _ ↦ het l)
  · calc |∑ l : Fin L, (lam l * sv l - x l / 2 ^ g) * φ l| ≤
          ∑ l : Fin L, |(lam l * sv l - x l / 2 ^ g) * φ l| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin L, ε / 2 ^ g * Φ := by
          refine sum_le_sum fun l _ ↦ ?_
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul (hx l) (hφ l) (abs_nonneg _) ((abs_nonneg _).trans (hx l))
      _ = L * Φ * ε / 2 ^ g := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

/-- **A factor value from any rounded slots**: `abs_sepSum_sub_rounded_le` for a factor table
that is a separable sum `∑ₗ (∑ₘ cₘₗ αₘ) τₗ`, at the modes of the angles `β`, `θ`. Level 8's
`abs_factor_sub_massRounded_le` is the case `ε = 1/2` with `x = massRounded` of its first
stage. -/
theorem abs_factor_sub_rounded_le {Mβ Mθ n₁ L : ℕ} (F : TrigPoly2 Mβ Mθ ℝ)
    (c : Fin n₁ → Fin L → ℝ) (βp : (Fin 2 → ℕ → ℝ) → ℕ → ℝ)
    (θp : (Fin 2 → ℕ → ℝ) → Fin L → ℝ)
    (hF : ∀ A Θ, F.approxEval A Θ = ∑ l : Fin L, (∑ m : Fin n₁, c m l * βp A m) * θp Θ l)
    (A' : Fin 2 → ℕ → ℝ) (β θ : ℝ) (w : ℕ → ℝ)
    (hβ1 : ∀ m : Fin n₁, |βp (trigModes β) m| ≤ w m)
    (hβ2 : ∀ m : Fin n₁, |βp (trigModes β) m - βp A' m| ≤ w m * (1 / 2 ^ 62))
    {T et Φ ε : ℝ} (hT : ∀ l, |θp (trigModes θ) l| ≤ T) {g : ℕ} (lam : Fin L → ℝ)
    (x : Fin L → ℝ)
    (hx : ∀ l, |x l / 2 ^ g - lam l * ∑ m : Fin n₁, c m l * βp A' m| ≤ ε / 2 ^ g)
    (φ : Fin L → ℝ) (het : ∀ l, |θp (trigModes θ) l - lam l * φ l| ≤ et)
    (hφ : ∀ l, |φ l| ≤ Φ) :
    |F.eval β θ - (∑ l : Fin L, x l * φ l) / 2 ^ g| ≤
      (∑ l : Fin L, ∑ m : Fin n₁, |c m l| * w m) * (1 / 2 ^ 62 * T + (1 + 1 / 2 ^ 62) * et) +
        L * Φ * ε / 2 ^ g := by
  rw [F.eval_eq_approxEval, hF]
  exact abs_sepSum_sub_rounded_le c βp θp (trigModes β) A' (trigModes θ) w hβ1 hβ2 hT lam x hx
    φ het hφ

/-- **A separable sum from the rounded first stage at slot width `w = r + 127`.** The first
stage `∑ₘ (Rₘ - α) Dₘ` in slots of width `w` is rounded by `roundRow`; with data on the grid
`2^-D` the value `∑ₗ massRounded (…) l · φₗ / 2^(D - r)` is within
`(∑ |c| w)(2⁻⁶² T + (1 + 2⁻⁶²) e) + 150 Φ (1/2 + 2⁻⁶³) / 2^(D - r)` of the sum
`∑ₗ (∑ₘ cₘₗ βₘ(A)) τₗ(Θ)`. The coefficients have bounds `ρ m` per term, and the fit of the first
stage in `r + 125` bits is a hypothesis on its slots, so that it can come from the data. For all
coefficient arrays and all parts `βp`, `θp`. -/
theorem abs_sepSum_sub_roundRow_le {n₁ : ℕ} (c : Fin n₁ → Fin 150 → ℝ)
    (βp : (Fin 2 → ℕ → ℝ) → ℕ → ℝ) (θp : (Fin 2 → ℕ → ℝ) → Fin 150 → ℝ)
    (A A' Θ : Fin 2 → ℕ → ℝ) (wt : ℕ → ℝ)
    (hβ1 : ∀ m : Fin n₁, |βp A m| ≤ wt m)
    (hβ2 : ∀ m : Fin n₁, |βp A m - βp A' m| ≤ wt m * (1 / 2 ^ 62))
    {T et Φ : ℝ} (hT : ∀ l, |θp Θ l| ≤ T)
    {D w r α d : ℕ} (lam : Fin 150 → ℝ) (R Drow ρ : ℕ → ℕ)
    (hc : ∀ m l, c m l = (signedSlot w l (Drow m) : ℝ) / (lam l * 2 ^ D))
    (hlam : ∀ l, lam l ≠ 0)
    (hR : ∀ m < n₁, ((R m : ℤ) - α : ℝ) = 2 ^ 62 * βp A' m)
    (φ : Fin 150 → ℝ) (het : ∀ l, |θp Θ l - lam l * φ l| ≤ et)
    (hφ : ∀ l, |φ l| ≤ Φ)
    (hD : ∀ m < n₁, Drow m < 2 ^ (w * 150))
    (hRb : ∀ m < n₁, ((R m : ℤ) - α).natAbs ≤ ρ m)
    (hDb : ∀ m < n₁, ∀ l < 150, (signedSlot w l (Drow m)).natAbs ≤ d)
    (hr : 1 ≤ r) (hrw : r + 127 = w) (hrD : r ≤ D)
    (h₁ : 2 * (∑ m ∈ range n₁, ρ m) * d < 2 ^ w)
    (hfit : ∀ l < 150,
      (signedSlot w l (packedRowCombination w 150 n₁ α R Drow)).natAbs < 2 ^ (r + 125)) :
    |∑ l : Fin 150, (∑ m : Fin n₁, c m l * βp A m) * θp Θ l -
        (∑ l : Fin 150, (massRounded (roundRow w r
          (packedRowCombination w 150 n₁ α R Drow)) l : ℝ) * φ l) / 2 ^ (D - r)| ≤
      (∑ l : Fin 150, ∑ m : Fin n₁, |c m l| * wt m) *
          (1 / 2 ^ 62 * T + (1 + 1 / 2 ^ 62) * et) +
        150 * Φ * (1 / 2 + 1 / 2 ^ 63) / 2 ^ (D - r) := by
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = packedRowCombination w 150 n₁ α R Drow := ⟨_, rfl⟩
  rw [← hH]
  -- the first-stage slots, as in `abs_factor_sub_massRounded_le`
  have hh : ∀ l : Fin 150, ((signedSlot w l H : ℤ) : ℝ) =
      2 ^ (D + 62) * lam l * ∑ m : Fin n₁, c m l * βp A' m := by
    intro l
    have hone : signedSlot w l (packedRowCombination w 150 n₁ α R Drow) =
        ∑ m ∈ range n₁, ((R m : ℤ) - α) * signedSlot w l (Drow m) :=
      signedSlot_packedRowCombination hD (fun k hk ↦ fitsSlot_sum_mul_le ρ
        (fun m hm ↦ hRb m hm) (fun m hm ↦ hDb m hm k hk) h₁) l.isLt
    rw [hH, hone]
    push_cast
    rw [← Fin.sum_univ_eq_sum_range (fun m ↦ ((R m : ℝ) - α) * (signedSlot w l (Drow m) : ℝ)),
      mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    have hRm := hR m m.isLt
    push_cast at hRm
    rw [hRm, hc m l]
    have := hlam l
    field_simp
    ring
  have hbound : ∀ l : Fin 150, |((signedSlot w l H : ℤ) : ℝ)| < 2 ^ (r + 125) := by
    intro l
    have h := hfit l l.isLt
    rw [← hH] at h
    have h' : (((signedSlot w l H).natAbs : ℕ) : ℝ) < ((2 ^ (r + 125) : ℕ) : ℝ) := by
      exact_mod_cast h
    rw [Nat.cast_natAbs, Int.cast_abs] at h'
    exact_mod_cast h'
  have hpow : (2 : ℝ) ^ (D + 62) = 2 ^ (D - r) * 2 ^ (r + 62) := by
    rw [← pow_add]
    congr 1
    omega
  have hx : ∀ l : Fin 150, |(massRounded (roundRow w r H) l : ℝ) / 2 ^ (D - r) -
      lam l * ∑ m : Fin n₁, c m l * βp A' m| ≤ (1 / 2 + 1 / 2 ^ 63) / 2 ^ (D - r) := by
    intro l
    have h := abs_massRounded_roundRow_sub_le hr hrw l.isLt (hbound l)
    rw [hh l, hpow] at h
    have e : (massRounded (roundRow w r H) l : ℝ) / 2 ^ (D - r) -
        lam l * ∑ m : Fin n₁, c m l * βp A' m =
        ((massRounded (roundRow w r H) l : ℝ) - 2 ^ (D - r) * 2 ^ (r + 62) * lam l *
          (∑ m : Fin n₁, c m l * βp A' m) / 2 ^ (r + 62)) / 2 ^ (D - r) := by
      field_simp
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (D - r))]
    exact div_le_div_of_nonneg_right h (by positivity)
  exact abs_sepSum_sub_rounded_le c βp θp A A' Θ wt hβ1 hβ2 hT (g := D - r) lam
    (fun l ↦ (massRounded (roundRow w r H) l : ℝ)) hx φ het hφ

/-- **A factor value from the rounded first stage at slot width `w = r + 127`**:
`abs_sepSum_sub_roundRow_le` for a factor table that is a separable sum, at the modes of the
angles `β`, `θ`, with one bound `ρ` for all coefficients and the fit `n₁ ρ d < 2^(r + 125)`. -/
theorem abs_factor_sub_roundRow_le {Mβ Mθ n₁ : ℕ} (F : TrigPoly2 Mβ Mθ ℝ)
    (c : Fin n₁ → Fin 150 → ℝ) (βp : (Fin 2 → ℕ → ℝ) → ℕ → ℝ)
    (θp : (Fin 2 → ℕ → ℝ) → Fin 150 → ℝ)
    (hF : ∀ A Θ, F.approxEval A Θ = ∑ l : Fin 150, (∑ m : Fin n₁, c m l * βp A m) * θp Θ l)
    (A' : Fin 2 → ℕ → ℝ) (β θ : ℝ) (wt : ℕ → ℝ)
    (hβ1 : ∀ m : Fin n₁, |βp (trigModes β) m| ≤ wt m)
    (hβ2 : ∀ m : Fin n₁, |βp (trigModes β) m - βp A' m| ≤ wt m * (1 / 2 ^ 62))
    {T et Φ : ℝ} (hT : ∀ l, |θp (trigModes θ) l| ≤ T)
    {D w r α ρ d : ℕ} (lam : Fin 150 → ℝ) (R Drow : ℕ → ℕ)
    (hc : ∀ m l, c m l = (signedSlot w l (Drow m) : ℝ) / (lam l * 2 ^ D))
    (hlam : ∀ l, lam l ≠ 0)
    (hR : ∀ m < n₁, ((R m : ℤ) - α : ℝ) = 2 ^ 62 * βp A' m)
    (φ : Fin 150 → ℝ) (het : ∀ l, |θp (trigModes θ) l - lam l * φ l| ≤ et)
    (hφ : ∀ l, |φ l| ≤ Φ)
    (hD : ∀ m < n₁, Drow m < 2 ^ (w * 150))
    (hRb : ∀ m < n₁, ((R m : ℤ) - α).natAbs ≤ ρ)
    (hDb : ∀ m < n₁, ∀ l < 150, (signedSlot w l (Drow m)).natAbs ≤ d)
    (hr : 1 ≤ r) (hrw : r + 127 = w) (hrD : r ≤ D)
    (h₁ : 2 * n₁ * ρ * d < 2 ^ w) (h₂ : n₁ * ρ * d < 2 ^ (r + 125)) :
    |F.eval β θ - (∑ l : Fin 150, (massRounded (roundRow w r
        (packedRowCombination w 150 n₁ α R Drow)) l : ℝ) * φ l) / 2 ^ (D - r)| ≤
      (∑ l : Fin 150, ∑ m : Fin n₁, |c m l| * wt m) *
          (1 / 2 ^ 62 * T + (1 + 1 / 2 ^ 62) * et) +
        150 * Φ * (1 / 2 + 1 / 2 ^ 63) / 2 ^ (D - r) := by
  have h₁' : 2 * (∑ m ∈ range n₁, (fun _ : ℕ ↦ ρ) m) * d < 2 ^ w := by
    simpa only [sum_const, card_range, smul_eq_mul, mul_assoc] using h₁
  rw [F.eval_eq_approxEval, hF]
  exact abs_sepSum_sub_roundRow_le c βp θp (trigModes β) A' (trigModes θ) wt hβ1 hβ2 hT lam R
    Drow (fun _ ↦ ρ) hc hlam hR φ het hφ hD hRb hDb hr hrw hrD h₁'
    fun l hl ↦ lt_of_le_of_lt (natAbs_signedSlot_firstStage_le hD hRb hDb h₁ hl) h₂

/-! ### The velocity factors from the rounded first stage -/

set_option exponentiation.threshold 20000 in
/-- **The velocity factors of a decaying field from the rounded first stage.** The values `0, 1,
2` are the velocity tables, `3, 4, 5` their `β`-derivatives. Twin of
`abs_transportedValue_sub_massValue_le` for data rows of any width `w = r + 127` on the grid
`2^-D`, with the node values on the grid `2^-(D - r)`. -/
theorem abs_transportedValue_sub_roundedValue_le {F : DecayingCoefficients 300 150}
    {D w r d : ℕ}
    {rad pol sw : ℕ → ℕ} (hF : FieldRows F D w d rad pol sw)
    (hcb : ∀ n < 303, slot 640 n SpectralProfile.centralBinomLiteral = centralBinomRec n)
    {T : ℕ → ℝ} (hT : ∀ κ < 7, ∀ (l : Fin 150) (θ : ℝ), |angularPart 150 κ (trigModes θ) l| ≤ T κ)
    {N lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit) (a : ℕ)
    (hr : 1 ≤ r) (hrw : r + 127 = w) (hrD : r ≤ D)
    (h₁ : 2 * (300 + 1) * ((2 * 300 + 2) * 2 ^ 63) * d < 2 ^ w)
    (h₂ : (300 + 1) * ((2 * 300 + 2) * 2 ^ 63) * d < 2 ^ (r + 125)) (v : Fin 6) (θ : ℝ) :
    |transportedValues F ((a : ℝ) * Real.pi / (2 * N)) θ ⟨v, by omega⟩ -
      (∑ l : Fin 150, (massRounded (roundedStage w r N lit a (factorBeta v) (factorArray v)
        rad pol sw) l : ℝ) * massTheta (factorArray v) l θ) / 2 ^ (D - r)| ≤
      fieldCoeffSum F (factorArray v) (factorBeta v) *
        (1 / 2 ^ 62 * T (2 * factorArray v) + (1 + 1 / 2 ^ 62) * (361200 * 151 / 2 ^ 65)) +
        150 * (T (2 * factorArray v) + 1) * (1 / 2 + 1 / 2 ^ 63) / 2 ^ (D - r) := by
  have key : ∀ {Mβ Mθ n₁ : ℕ} (Tb : TrigPoly2 Mβ Mθ ℝ) (_ : n₁ ≤ 301) (βk : Bool) (c : ℕ)
      (_ : c < 3) (coef : Fin n₁ → Fin 150 → ℝ) (rows : ℕ → ℕ)
      (_ : ∀ m l, coef m l = (signedSlot w l (rows m) : ℝ) / (angularScale (2 * c) l * 2 ^ D))
      (_ : ∀ A Θ', Tb.approxEval A Θ' = ∑ l : Fin 150,
        (∑ m : Fin n₁, coef m l * betaPart βk A m) * angularPart 150 (2 * c) Θ' l)
      (_ : ∀ m < n₁, rows m < 2 ^ (w * 150))
      (_ : ∀ m < n₁, ∀ l < 150, (signedSlot w l (rows m)).natAbs ≤ d)
      (S : ℕ) (_ : roundRow w r (packedRowCombination w 150 n₁ (betaOffset βk 300)
        (betaCoef βk N 300 lit a) rows) = S) (W : ℝ)
      (_ : (∑ l : Fin 150, ∑ m : Fin n₁, |coef m l| * betaWeight βk m) = W),
      |Tb.eval ((a : ℝ) * Real.pi / (2 * N)) θ -
        (∑ l : Fin 150, (massRounded S l : ℝ) * massTheta c l θ) / 2 ^ (D - r)| ≤
        W * (1 / 2 ^ 62 * T (2 * c) + (1 + 1 / 2 ^ 62) * (361200 * 151 / 2 ^ 65)) +
          150 * (T (2 * c) + 1) * (1 / 2 + 1 / 2 ^ 63) / 2 ^ (D - r) := by
    intro Mβ Mθ n₁ Tb hn₁ βk c hc coef rows hcoef hTb hrows hrowsb S hS W hW
    subst hS hW
    have hT0 : 0 ≤ T (2 * c) := (abs_nonneg _).trans (hT (2 * c) (by omega) 0 0)
    have hρ : n₁ * ((2 * 300 + 2) * 2 ^ 63) * d ≤ (300 + 1) * ((2 * 300 + 2) * 2 ^ 63) * d :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn₁)
    refine abs_factor_sub_roundRow_le Tb coef (betaPart βk) (angularPart 150 (2 * c)) hTb
      (wordModes N lit a) _ θ (betaWeight βk) ?_ ?_ (fun l ↦ hT (2 * c) (by omega) l θ)
      (D := D) (α := betaOffset βk 300) (ρ := (2 * 300 + 2) * 2 ^ 63) (d := d)
      (fun l ↦ (angularScale (2 * c) l : ℝ)) (betaCoef βk N 300 lit a) rows hcoef
      (fun l ↦ (lt_of_lt_of_le zero_lt_one (one_le_angularScale _ _)).ne') ?_
      (fun l ↦ massTheta c l θ) (fun l ↦ ?_) (fun l ↦ ?_) hrows ?_ hrowsb hr hrw hrD ?_ ?_
    · intro m
      cases βk
      · exact abs_sinPart_trigModes_le _ _
      · exact abs_dsinPart_trigModes_le _ _
    · intro m
      cases βk
      · simpa [betaPart, betaWeight] using abs_sinPart_sub_le hN hlit a m
      · simpa [betaPart, betaWeight] using abs_dsinPart_sub_le hN hlit a m
    · intro m hm
      cases βk
      · simpa [betaPart, betaCoef, betaOffset] using betaSinCoef_sub N lit a m
      · simpa [betaPart, betaCoef, betaOffset] using betaDSinCoef_sub (N := N) (lit := lit)
          (a := a) (by omega : m ≤ 300)
    · have h := abs_angularPart_div_sub_massTheta_le hcb hc l θ
      have hsc := one_le_angularScale (2 * c) l
      have hsc' := angularScale_le (c := c) l.isLt
      have e : angularPart 150 (2 * c) (trigModes θ) l - (angularScale (2 * c) l : ℝ) *
          massTheta c l θ = (angularScale (2 * c) l : ℝ) * (angularPart 150 (2 * c)
            (trigModes θ) l / angularScale (2 * c) l - massTheta c l θ) := by
        field_simp
      rw [e, abs_mul, abs_of_pos (by linarith)]
      calc (angularScale (2 * c) l : ℝ) * |angularPart 150 (2 * c) (trigModes θ) l /
            angularScale (2 * c) l - massTheta c l θ| ≤ 361200 * (151 / 2 ^ 65) :=
            mul_le_mul hsc' h (abs_nonneg _) (by norm_num)
        _ = 361200 * 151 / 2 ^ 65 := by ring
    · have h := abs_angularPart_div_sub_massTheta_le hcb hc l θ
      have hsc := one_le_angularScale (2 * c) l
      have hA := hT (2 * c) (by omega) l θ
      have h1 : |angularPart 150 (2 * c) (trigModes θ) l / angularScale (2 * c) l| ≤
          T (2 * c) := by
        rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < (angularScale (2 * c) l : ℝ))]
        exact (div_le_self (abs_nonneg _) hsc).trans hA
      have h2 := abs_sub_abs_le_abs_sub (angularPart 150 (2 * c) (trigModes θ) l /
        angularScale (2 * c) l) (massTheta c l θ)
      rw [abs_sub_comm] at h
      have h3 : |massTheta c l θ| ≤ T (2 * c) + 151 / 2 ^ 65 := by
        have := abs_sub_abs_le_abs_sub (massTheta c l θ)
          (angularPart 150 (2 * c) (trigModes θ) l / angularScale (2 * c) l)
        linarith
      linarith [show (151 : ℝ) / 2 ^ 65 ≤ 1 by norm_num]
    · intro m hm
      cases βk
      · simpa [betaCoef, betaOffset] using natAbs_betaSinCoef_sub_le (M := 300) N lit a m
      · simpa [betaCoef, betaOffset] using natAbs_betaDSinCoef_sub_le (N := N) (lit := lit)
          (a := a) (by omega : m ≤ 300)
    · calc 2 * n₁ * ((2 * 300 + 2) * 2 ^ 63) * d = 2 * (n₁ * ((2 * 300 + 2) * 2 ^ 63) * d) := by
            ring
        _ ≤ 2 * ((300 + 1) * ((2 * 300 + 2) * 2 ^ 63) * d) := Nat.mul_le_mul_left _ hρ
        _ = 2 * (300 + 1) * ((2 * 300 + 2) * 2 ^ 63) * d := by ring
        _ < 2 ^ w := h₁
    · exact lt_of_le_of_lt hρ h₂
  -- The six values are read off for arbitrary degrees: for the fields of degree 300, reading them
  -- by unfolding makes the kernel expand the trigonometric sums, which does not end when the
  -- bodies of Mathlib's definitions are visible.
  have tv : ∀ {m l : ℕ} (B : DecayingCoefficients m l) (x y : ℝ),
      transportedValues B x y ⟨0, by omega⟩ = B.radialTrig.eval x y ∧
      transportedValues B x y ⟨1, by omega⟩ = B.polarTrig.eval x y ∧
      transportedValues B x y ⟨2, by omega⟩ = B.swirlTrig.eval x y ∧
      transportedValues B x y ⟨3, by omega⟩ = B.radialTrig.dβ.eval x y ∧
      transportedValues B x y ⟨4, by omega⟩ = B.polarTrig.dβ.eval x y ∧
      transportedValues B x y ⟨5, by omega⟩ = B.swirlTrig.dβ.eval x y :=
    fun _ _ _ ↦ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := tv F ((a : ℝ) * Real.pi / (2 * N)) θ
  fin_cases v
  · rw [t0]
    exact key (F.radialTrig) (by omega) false 0 (by norm_num) F.radial rad hF.rad_eq
      (fun A Θ' ↦ by rw [DecayingCoefficients.approxEval_radialTrig]; rfl) hF.rad_lt hF.rad_le
      _ (by rw [roundedStage]; rfl) _ (by
        rw [fieldCoeffSum, show Nat.beq (factorArray 0) 0 = true from rfl, Bool.cond_true]
        rfl)
  · rw [t1]
    exact key (F.polarTrig) (by omega) false 1 (by norm_num) F.overwrittenPolar pol hF.pol_eq
      (fun A Θ' ↦ by rw [DecayingCoefficients.approxEval_polarTrig]; rfl) hF.pol_lt hF.pol_le
      _ (by rw [roundedStage]; rfl) _ (by
        rw [fieldCoeffSum, show Nat.beq (factorArray 1) 0 = false from rfl, Bool.cond_false,
          show Nat.beq (factorArray 1) 1 = true from rfl, Bool.cond_true]
        rfl)
  · rw [t2]
    exact key (F.swirlTrig) (by omega) false 2 (by norm_num) F.swirl sw hF.sw_eq
      (fun A Θ' ↦ by rw [DecayingCoefficients.approxEval_swirlTrig]; rfl) hF.sw_lt hF.sw_le
      _ (by rw [roundedStage]; rfl) _ (by
        rw [fieldCoeffSum, show Nat.beq (factorArray 2) 0 = false from rfl, Bool.cond_false,
          show Nat.beq (factorArray 2) 1 = false from rfl, Bool.cond_false]
        rfl)
  · rw [t3]
    exact key (F.radialTrig.dβ) (by omega) true 0 (by norm_num) F.radial rad hF.rad_eq
      (fun A Θ' ↦ by rw [DecayingCoefficients.approxEval_dβ_radialTrig]; rfl) hF.rad_lt hF.rad_le
      _ (by rw [roundedStage]; rfl) _ (by
        rw [fieldCoeffSum, show Nat.beq (factorArray 3) 0 = true from rfl, Bool.cond_true]
        rfl)
  · rw [t4]
    exact key (F.polarTrig.dβ) (by omega) true 1 (by norm_num) F.overwrittenPolar pol hF.pol_eq
      (fun A Θ' ↦ by rw [DecayingCoefficients.approxEval_dβ_polarTrig]; rfl) hF.pol_lt hF.pol_le
      _ (by rw [roundedStage]; rfl) _ (by
        rw [fieldCoeffSum, show Nat.beq (factorArray 4) 0 = false from rfl, Bool.cond_false,
          show Nat.beq (factorArray 4) 1 = true from rfl, Bool.cond_true]
        rfl)
  · rw [t5]
    exact key (F.swirlTrig.dβ) (by omega) true 2 (by norm_num) F.swirl sw hF.sw_eq
      (fun A Θ' ↦ by rw [DecayingCoefficients.approxEval_dβ_swirlTrig]; rfl) hF.sw_lt hF.sw_le
      _ (by rw [roundedStage]; rfl) _ (by
        rw [fieldCoeffSum, show Nat.beq (factorArray 5) 0 = false from rfl, Bool.cond_false,
          show Nat.beq (factorArray 5) 1 = false from rfl, Bool.cond_false]
        rfl)

/-! ### The node values of a family from the rounded rows -/

/-- The uniform error of the node values of the velocity table `k` on the grid `2^-g`. Level
8's `massNodeError` has `1/2` for `1/2 + 2⁻⁶³` and `g = 36`. -/
def roundedNodeError (C : ℝ) (T : ℕ → ℝ) (g k : ℕ) : ℝ :=
  C * (1 / 2 ^ 62 * T (2 * k) + (1 + 1 / 2 ^ 62) * (361200 * 151 / 2 ^ 65)) +
    150 * (T (2 * k) + 1) * (1 / 2 + 1 / 2 ^ 63) / 2 ^ g

/-- The node values from the rounded first stages are within `roundedNodeError` of the velocity
tables, for every family of fields with data rows of width `w = r + 127` on the grid `2^-D`.
Twin of `abs_massNodeW_sub_massNodeV_le`. -/
theorem abs_massNodeValue_sub_roundedNodeV_le {F : Fin n → DecayingCoefficients 300 150}
    {D w r d : ℕ}
    {rad pol sw : ℕ → ℕ → ℕ}
    (hF : ∀ j : Fin n, FieldRows (F j) D w d (rad j) (pol j) (sw j))
    (hcb : ∀ n < 303, slot 640 n SpectralProfile.centralBinomLiteral = centralBinomRec n)
    {T : ℕ → ℝ} (hT : ∀ κ < 7, ∀ (l : Fin 150) (θ : ℝ), |angularPart 150 κ (trigModes θ) l| ≤ T κ)
    (hT0 : ∀ κ, 0 ≤ T κ) {lit : ℕ} (hlit : WordsSound 606 lit)
    (hr : 1 ≤ r) (hrw : r + 127 = w) (hrD : r ≤ D)
    (h₁ : 2 * (300 + 1) * ((2 * 300 + 2) * 2 ^ 63) * d < 2 ^ w)
    (h₂ : (300 + 1) * ((2 * 300 + 2) * 2 ^ 63) * d < 2 ^ (r + 125)) {C : ℝ}
    (hC : ∀ (j : Fin n) arr βk, fieldCoeffSum (F j) arr βk ≤ C) (j : Fin n) (k : Fin 3)
    (a : Fin 304) (b : Fin 613) :
    |(F j).massNodeValue k a b -
        roundedNodeV (D - r) (roundedRowStage w r lit rad pol sw) j k a b| ≤
      roundedNodeError C T (D - r) k := by
  set θ := ((b : ℕ) : ℝ) * Real.pi / (2 * 612)
  have hβ : ((2 * (a : ℕ) : ℕ) : ℝ) * Real.pi / (2 * ((606 : ℕ) : ℝ)) =
      ((a : ℕ) : ℝ) * Real.pi / (2 * 303) := by
    push_cast; ring
  have hv : ∀ v : Fin 6, factorArray v = k → factorBeta v = Nat.beq a 303 →
      transportedValues (F j) (((a : ℕ) : ℝ) * Real.pi / (2 * 303)) θ ⟨v, by omega⟩ =
        (F j).massNodeValue k a b →
      |(F j).massNodeValue k a b -
        roundedNodeV (D - r) (roundedRowStage w r lit rad pol sw) j k a b| ≤
      roundedNodeError C T (D - r) k := by
    intro v hk hb hW
    have h := abs_transportedValue_sub_roundedValue_le (hF j) hcb hT (N := 606) (by norm_num)
      hlit (2 * a) hr hrw hrD h₁ h₂ v θ
    rw [hβ, hW, hk, hb] at h
    refine h.trans (add_le_add (mul_le_mul_of_nonneg_right (hC _ _ _) ?_) le_rfl)
    have := hT0 (2 * (k : ℕ))
    positivity
  -- The values are read off for arbitrary degrees: for the fields of degree 300, reading them by
  -- unfolding makes the kernel expand the trigonometric sums, which does not end when the bodies
  -- of Mathlib's definitions are visible.
  have tv : ∀ {m l : ℕ} (B : DecayingCoefficients m l) (x y : ℝ) (k : Fin 3),
      transportedValues B x y ⟨(k : ℕ) + 3, by omega⟩ = (B.velocityTrig k).dβ.eval x y ∧
        transportedValues B x y ⟨k, by omega⟩ = (B.velocityTrig k).eval x y := by
    intro m l B x y k
    fin_cases k <;> exact ⟨rfl, rfl⟩
  by_cases h3 : (a : ℕ) = 303
  · have hb : Nat.beq a 303 = true := by rw [h3]; rfl
    refine hv ⟨k + 3, by omega⟩ ?_ ?_ ?_
    · fin_cases k <;> simp [factorArray]
    · rw [hb]; fin_cases k <;> simp only [factorBeta] <;> decide
    · simp only [DecayingCoefficients.massNodeValue, h3, ↓reduceIte]
      exact (tv (F j) _ _ k).1
  · have hb : Nat.beq a 303 = false := Bool.eq_false_iff.mpr fun h ↦ h3 (Nat.eq_of_beq_eq_true h)
    refine hv ⟨k, by omega⟩ ?_ ?_ ?_
    · fin_cases k <;> simp [factorArray]
    · rw [hb]; fin_cases k <;> simp only [factorBeta] <;> decide
    · simp only [DecayingCoefficients.massNodeValue, h3, ↓reduceIte]
      exact (tv (F j) _ _ k).2

/-! ### The checks of the partial sums for `n` fields -/

/-- Level 8's check is the check for 19 fields. -/
theorem massPartialCheckOf_eq (r : ℕ) (S : ℕ → ℤ) (P : ℕ → ℕ → ℤ) :
    massPartialCheckOf r S P = rowPartialCheckOf 19 r S P := rfl

/-- The partial sum of the rows `a₀ ≤ a < a₀ + cnt`. Twin of `massPartial_eq_sum`. -/
theorem rowPartialOf_eq_sum (lit : ℕ) (X : ℕ → ℕ → ℕ → ℕ) (Mcol : ℕ → ℕ → ℕ)
    (a₀ cnt i j : ℕ) :
    rowPartialOf lit X Mcol a₀ cnt i j = ∑ m ∈ range cnt,
      (massRowWeight lit (a₀ + m) : ℤ) * rowGramOf (fun j k ↦ X j k (a₀ + m)) Mcol i j := by
  induction cnt with
  | zero => rfl
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; rfl

/-- A passing check bounds the distance of each partial sum from the stored value. Twin of
`abs_massPartial_sub_le`. -/
theorem abs_sub_le_of_rowPartialCheckOf {n r : ℕ} {S : ℕ → ℤ} {P : ℕ → ℕ → ℤ}
    (h : rowPartialCheckOf n r S P = true) {i j : ℕ} (hi : i < n) (hj : j < n) :
    |P i j - 2 ^ r * S (n * i + j)| ≤ 2 ^ r := by
  unfold rowPartialCheckOf at h
  exact of_decide_eq_true (natAll_spec (natAll_spec h hi) hj)

end NavierStokes.Nonuniqueness.FiniteRank
