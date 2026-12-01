/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Model
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.Exact.Compensation.InnerChecks
public import NavierStokes.Nonuniqueness.Exact.Compensation.ModelCell
public import NavierStokes.Nonuniqueness.ExactCert.Compensation.Derivatives

/-!
# The tests of (4.71) inside the ball at the points of the mesh of `Q`

## Motivation

A passing test `innerRow` is a statement about the integers in the slots of four rows of the
mesh of `G` and of the rows of `Q` on some lines. What does it say about the two matrices of
the bound (4.71) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 42) at the points that it
tests, and about the second differences of `G` at the corners of a cell?

## The idea

Three links. A slot of a row of `G`, read with its reflection beyond the two ends of the row,
is within `10⁻¹¹ / 44` of the entry at the node (`abs_eval_sub_readValue_le`). So the tests of
a cell bound the distance of the centred second differences of an entry at the four corners
from the curvature of the model, `modelBeta` across the rows and `modelTheta` along them. A
slot of a row of `Q` on a line is within `evalError 12` of the entry of `Q` at the node. And at
a tested point the six values of the program are, after division by the scale, the model of
the slots at the stored coordinate of the line plus the slots of `Q`. The model of the slots
differs from the model with the true corner values by `48` slot errors, and moving the line
from its stored coordinate to its true place changes the model by at most the slope of the
cell times the error of the coordinate. So the form of `model + Q` at the true point is at
least minus the shift, up to three times the sum of these errors.

## Main results

* `readValue`, `abs_eval_sub_readValue_le` (one example, the November profile): the slots of
  the rows against the entries. Conditional: the tests `rowTest` of all rows.
* `modelBeta`, `modelTheta` (definitions): the curvatures of the model of a cell.
* `abs_centralDiff_beta_corner`, `abs_centralDiff_theta_corner` (one example, all cells): the
  second differences at the four corners against the curvatures.
* `abs_entry_sub_slot_le` (one example, the two setups of `Q`): the slots of `Q` against its
  entries.
* `abs_model_sub_poly_le` (all real numbers): the model with the true corner values at the true
  place of a line against the polynomial of the slots at the stored place.
* `kernelValue`, `trueValue` (definitions), `abs_trueValue_sub_kernelValue_le` (one example,
  all cells `j < 869`, `n < 1410` and tested points): the value of the program is within
  `pointError` of the entry of `model + Q`.
* `model_add_eq` (one example): the matrix of `model + Q` at a point is the symmetric matrix of
  the six values `trueValue`.
* `pointError`, `le_form_model_add_of_point` (one example, all cells and tested points): the
  form of `model + Q` at a tested point.

## Relations

`abs_eval_theta_at_sub_le` and `cast_thetaAt` (`Strain/Fourth.lean`,
`Compensation/GradientFourthChecks.lean`), `CellBounds`, `entryValue_div_eq`,
`coefInt_poly_div`, `cast_cellCoef`, `cellOffset_ge` (`Compensation/InnerChecks.lean`),
`Evaluates.abs_value_sub_le` (`Compensation/Evaluation.lean`),
`neg_le_sum_symmetricSixWeight_of_abs_sub_le` (`Compensation/SymmetricTables.lean`),
`quadModel_symmetricMatrixFromSix` (`Compensation/ModelCell.lean`). `Strain/Inner.lean` joins
the points to the bound on a cell.

## What stays open

The statements are conditional on the tests of the rows, which the kernel has run:
`Strain/InnerFinal.lean` discharges them.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November.Strain

open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.Exact.Compensation CAS.Numerics
  PDE.Analysis PDE.Analysis.TrigPoly2 PDE.Analysis.Approximation Set Finset Matrix

/-! ### The slots of the rows against the entries -/

/-- The value that a reader of the row `i` holds at the index `m`: the slot of the node
`m - 2`, with its reflection beyond the ends, without the bias and over `44 · 2^430`. -/
noncomputable def readValue (i m : ℕ) (e : Fin 6) : ℝ :=
  (((rowRead 1410 (rowPack i) e m : ℕ) : ℝ) - (slotBias 512 : ℝ)) / (44 * 2 ^ 430)

/-- **The readers against the entries.** If the tests of all rows pass, the entry `e` on the
row `i ≤ 1410` at the node `m - 2`, `m ≤ 2822`, is within `10⁻¹¹ / 44` of the value of the
reader. -/
theorem abs_eval_sub_readValue_le (h : ∀ j ≤ 1410, rowTest j = true) (e : Fin 6) {i m : ℕ}
    (hi : i ≤ 1410) (hm : m ≤ 2 * 1410 + 2) {y : ℝ} (hy : y = m * meshStep - 2 * meshStep) :
    |(entryTable e).eval (i * meshStep) y - readValue i m e| ≤ 1 / (44 * 10 ^ 11) := by
  have key := abs_eval_theta_at_sub_le h e hi hm hy
  have e1 : readValue i m e =
      (thetaAtValue 1410 evenAtAxis evenAtEquator (packRow 1410 (rowPack i)) e m : ℝ) /
        (44 * 2 ^ 430) := by
    unfold readValue rowRead
    rw [← cast_thetaAt]
    push_cast
    rfl
  rw [e1]
  exact key

/-- A reader of a row holds at most twice the bias of the slots. -/
theorem rowRead_le (R e k : ℕ) : rowRead 1410 R e k ≤ 2 * slotBias 512 := by
  have h := cast_thetaAt 1410 evenAtAxis evenAtEquator (packRow 1410 R) e k
  have hb : ∀ n, |signedSlot 512 n (packRow 1410 R e)| ≤ (slotBias 512 : ℤ) := fun n ↦ by
    have := natAbs_signedSlot_le_slotBias 512 n (packRow 1410 R e)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast this
  have hv : |thetaAtValue 1410 evenAtAxis evenAtEquator (packRow 1410 R) e k| ≤
      (slotBias 512 : ℤ) := by
    unfold thetaAtValue
    split_ifs
    · cases evenAtAxis e
      · simpa using hb _
      · simpa using hb _
    · cases evenAtEquator e
      · simpa using hb _
      · simpa using hb _
    · exact hb _
  have hv' := abs_le.mp hv
  unfold rowRead
  omega

/-! ### The curvatures of the model of a cell -/

/-- The sum of the slots of the four corners of the cell `(j, n)`, for the entry `e`. -/
def cellCorner (j n : ℕ) (e : Fin 6) : ℕ :=
  cornerSum (rowRead 1410 (rowPack j) e) (rowRead 1410 (rowPack (j + 1)) e) n

/-- The sum of the second differences across the rows at the four corners of the cell
`(j, n)`, in units of the slots. -/
def cellBeta (j n : ℕ) (e : Fin 6) : ℤ :=
  (cornerSum (rowRead 1410 (rowPack (prevRow j)) e) (rowRead 1410 (rowPack (j + 2)) e) n : ℤ) -
    cellCorner j n e

/-- The sum of the second differences along the rows at the four corners of the cell
`(j, n)`, in units of the slots. -/
def cellTheta (j n : ℕ) (e : Fin 6) : ℤ :=
  (thetaSum (rowRead 1410 (rowPack j) e) (rowRead 1410 (rowPack (j + 1)) e) n : ℤ) -
    cellCorner j n e

/-- **The curvature of the model of the cell `(j, n)` across the rows**: the mean over the
four corners of the centred second differences in `β` of the slots. -/
noncomputable def modelBeta (j n : ℕ) (e : Fin 6) : ℝ :=
  (cellBeta j n e : ℝ) / (4 * (44 * 2 ^ 430) * meshStep ^ 2)

/-- **The curvature of the model of the cell `(j, n)` along the rows**: the mean over the four
corners of the centred second differences in `θ` of the slots. -/
noncomputable def modelTheta (j n : ℕ) (e : Fin 6) : ℝ :=
  (cellTheta j n e : ℝ) / (4 * (44 * 2 ^ 430) * meshStep ^ 2)

/-! ### The second differences at the corners -/

/-- A second difference of three numbers that are within `δ` of three slots over `K`, against
an integer `Z` over `4 K h²`: if `|4 (a + c - 2 m) - Z| ≤ H` for the slots, the distance is at
most `(H / (4 K) + 4 δ) / h²`. Equal biases `b` of the slots cancel. -/
theorem abs_secondDiff_sub_le {f₀ f₁ f₂ δ K h b : ℝ} {a m c H : ℕ} {Z : ℤ} (hK : 0 < K)
    (hh : 0 < h) (h₀ : |f₀ - ((a : ℝ) - b) / K| ≤ δ) (h₁ : |f₁ - ((m : ℝ) - b) / K| ≤ δ)
    (h₂ : |f₂ - ((c : ℝ) - b) / K| ≤ δ)
    (hZ : |4 * ((a : ℤ) + c - 2 * m) - Z| ≤ (H : ℤ)) :
    |(f₀ - 2 * f₁ + f₂) / h ^ 2 - (Z : ℝ) / (4 * K * h ^ 2)| ≤
      ((H : ℝ) / (4 * K) + 4 * δ) / h ^ 2 := by
  have hh2 := pow_pos hh 2
  have hZ' : |4 * ((a : ℝ) + c - 2 * m) - (Z : ℝ)| ≤ (H : ℝ) := by exact_mod_cast hZ
  have e : (f₀ - 2 * f₁ + f₂) / h ^ 2 - (Z : ℝ) / (4 * K * h ^ 2) =
      (f₀ - 2 * f₁ + f₂ - (Z : ℝ) / (4 * K)) / h ^ 2 := by
    field_simp
  rw [e, abs_div, abs_of_pos hh2]
  refine div_le_div_of_nonneg_right ?_ hh2.le
  have e2 : ((a : ℝ) - b) / K + ((c : ℝ) - b) / K - 2 * (((m : ℝ) - b) / K) -
      (Z : ℝ) / (4 * K) = (4 * ((a : ℝ) + c - 2 * m) - (Z : ℝ)) / (4 * K) := by
    field_simp
    ring
  have h3 : |((a : ℝ) - b) / K + ((c : ℝ) - b) / K - 2 * (((m : ℝ) - b) / K) -
      (Z : ℝ) / (4 * K)| ≤ (H : ℝ) / (4 * K) := by
    rw [e2, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * K)]
    exact div_le_div_of_nonneg_right hZ' (by positivity)
  have a₀ := abs_le.mp h₀
  have a₁ := abs_le.mp h₁
  have a₂ := abs_le.mp h₂
  have a₃ := abs_le.mp h3
  rw [abs_le]
  constructor <;> linarith [a₀.1, a₀.2, a₁.1, a₁.2, a₂.1, a₂.2, a₃.1, a₃.2]

/-- The second difference in `β` of an entry at a node, with the rows `i₀`, `i₁`, `i₂` below,
at and above it, against an integer over `4 · 44 · 2^430 h²`. -/
theorem abs_centralDiff_beta_sub_le (h : ∀ j ≤ 1410, rowTest j = true) (e : Fin 6)
    {i₀ i₁ i₂ m : ℕ} (hi₀ : i₀ ≤ 1410) (hi₁ : i₁ ≤ 1410) (hi₂ : i₂ ≤ 1410)
    (hm : m ≤ 2 * 1410 + 2) {u v : ℝ} (hv : v = m * meshStep - 2 * meshStep)
    (hu₁ : u = i₁ * meshStep)
    (hu₀ : (entryTable e).eval (u - meshStep) v = (entryTable e).eval (i₀ * meshStep) v)
    (hu₂ : (entryTable e).eval (u + meshStep) v = (entryTable e).eval (i₂ * meshStep) v)
    {Z : ℤ} {H : ℕ}
    (hZ : |4 * ((rowRead 1410 (rowPack i₀) e m : ℤ) + rowRead 1410 (rowPack i₂) e m -
      2 * rowRead 1410 (rowPack i₁) e m) - Z| ≤ (H : ℤ)) :
    |centralDiff meshStep 2 (fun z ↦ (entryTable e).eval z v) u -
        (Z : ℝ) / (4 * (44 * 2 ^ 430) * meshStep ^ 2)| ≤
      ((H : ℝ) / (4 * (44 * 2 ^ 430)) + 4 * (1 / (44 * 10 ^ 11))) / meshStep ^ 2 := by
  rw [centralDiff_two, hu₀, hu₂, hu₁]
  exact abs_secondDiff_sub_le (by positivity) meshStep_pos
    (abs_eval_sub_readValue_le h e hi₀ hm hv) (abs_eval_sub_readValue_le h e hi₁ hm hv)
    (abs_eval_sub_readValue_le h e hi₂ hm hv) hZ

/-- The second difference in `θ` of an entry at the node `m - 1` of the row `i`, with the
readers at the indices `m`, `m + 1`, `m + 2`, against an integer over `4 · 44 · 2^430 h²`. -/
theorem abs_centralDiff_theta_sub_le (h : ∀ j ≤ 1410, rowTest j = true) (e : Fin 6) {i m : ℕ}
    (hi : i ≤ 1410) (hm : m + 2 ≤ 2 * 1410 + 2) {u v : ℝ} (hu : u = i * meshStep)
    (hv : v = ((m + 1 : ℕ) : ℝ) * meshStep - 2 * meshStep) {Z : ℤ} {H : ℕ}
    (hZ : |4 * ((rowRead 1410 (rowPack i) e m : ℤ) + rowRead 1410 (rowPack i) e (m + 2) -
      2 * rowRead 1410 (rowPack i) e (m + 1)) - Z| ≤ (H : ℤ)) :
    |centralDiff meshStep 2 (fun z ↦ (entryTable e).eval u z) v -
        (Z : ℝ) / (4 * (44 * 2 ^ 430) * meshStep ^ 2)| ≤
      ((H : ℝ) / (4 * (44 * 2 ^ 430)) + 4 * (1 / (44 * 10 ^ 11))) / meshStep ^ 2 := by
  rw [centralDiff_two, hu]
  exact abs_secondDiff_sub_le (by positivity) meshStep_pos
    (abs_eval_sub_readValue_le h e hi (m := m) (by omega) (by rw [hv]; push_cast; ring))
    (abs_eval_sub_readValue_le h e hi (m := m + 1) (by omega) hv)
    (abs_eval_sub_readValue_le h e hi (m := m + 2) (by omega)
      (by rw [hv]; push_cast; ring)) hZ

/-- **The second differences across the rows at the corners of a cell.** If the tests of all
rows pass and the cell `(j, n)`, `j < 869`, `n < 1410`, has the bounds of `CellBounds` for the
entry `e`, the centred second difference in `β` of the entry at each of the four corners is
within `(Hβ / (4 · 44 · 2^430) + 4 · 10⁻¹¹ / 44) / h²` of `modelBeta j n e`. -/
theorem abs_centralDiff_beta_corner (h : ∀ j ≤ 1410, rowTest j = true) {j n : ℕ}
    (hj : j < 869) (hn : n < 1410) (e : Fin 6) {Hβ Hθ Cβ Cθ L : ℕ}
    (hc : CellBounds Hβ Hθ Cβ Cθ L (rowRead 1410 (rowPack (prevRow j)) e)
      (rowRead 1410 (rowPack j) e) (rowRead 1410 (rowPack (j + 1)) e)
      (rowRead 1410 (rowPack (j + 2)) e) n) :
    ∀ u ∈ ({(j : ℝ) * meshStep, j * meshStep + meshStep} : Set ℝ),
      ∀ v ∈ ({(n : ℝ) * meshStep, n * meshStep + meshStep} : Set ℝ),
        |centralDiff meshStep 2 (fun z ↦ (entryTable e).eval z v) u - modelBeta j n e| ≤
          ((Hβ : ℝ) / (4 * (44 * 2 ^ 430)) + 4 * (1 / (44 * 10 ^ 11))) / meshStep ^ 2 := by
  have hp : prevRow j ≤ 1410 := prevRow_le (by omega)
  have e1 : ((j + 1 : ℕ) : ℝ) * meshStep = j * meshStep + meshStep := by
    push_cast
    ring
  have e2 : ((j + 2 : ℕ) : ℝ) * meshStep = j * meshStep + meshStep + meshStep := by
    push_cast
    ring
  have ev0 : (n : ℝ) * meshStep = ((n + 2 : ℕ) : ℝ) * meshStep - 2 * meshStep := by
    push_cast
    ring
  have ev1 : (n : ℝ) * meshStep + meshStep = ((n + 3 : ℕ) : ℝ) * meshStep - 2 * meshStep := by
    push_cast
    ring
  intro u hu v hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact abs_centralDiff_beta_sub_le h e hp (by omega) (by omega : j + 1 ≤ 1410)
      (m := n + 2) (by omega) ev0 rfl (eval_sub_step e j _) (by rw [e1]) hc.beta₀₀
  · exact abs_centralDiff_beta_sub_le h e hp (by omega) (by omega : j + 1 ≤ 1410)
      (m := n + 3) (by omega) ev1 rfl (eval_sub_step e j _) (by rw [e1]) hc.beta₀₁
  · exact abs_centralDiff_beta_sub_le h e (by omega : j ≤ 1410) (by omega : j + 1 ≤ 1410)
      (by omega : j + 2 ≤ 1410) (m := n + 2) (by omega) ev0 e1.symm
      (by rw [add_sub_cancel_right]) (by rw [e2]) hc.beta₁₀
  · exact abs_centralDiff_beta_sub_le h e (by omega : j ≤ 1410) (by omega : j + 1 ≤ 1410)
      (by omega : j + 2 ≤ 1410) (m := n + 3) (by omega) ev1 e1.symm
      (by rw [add_sub_cancel_right]) (by rw [e2]) hc.beta₁₁

/-- **The second differences along the rows at the corners of a cell.** Under the hypotheses
of `abs_centralDiff_beta_corner`, the centred second difference in `θ` of the entry at each of
the four corners is within `(Hθ / (4 · 44 · 2^430) + 4 · 10⁻¹¹ / 44) / h²` of
`modelTheta j n e`. -/
theorem abs_centralDiff_theta_corner (h : ∀ j ≤ 1410, rowTest j = true) {j n : ℕ}
    (hj : j < 869) (hn : n < 1410) (e : Fin 6) {Hβ Hθ Cβ Cθ L : ℕ}
    (hc : CellBounds Hβ Hθ Cβ Cθ L (rowRead 1410 (rowPack (prevRow j)) e)
      (rowRead 1410 (rowPack j) e) (rowRead 1410 (rowPack (j + 1)) e)
      (rowRead 1410 (rowPack (j + 2)) e) n) :
    ∀ u ∈ ({(j : ℝ) * meshStep, j * meshStep + meshStep} : Set ℝ),
      ∀ v ∈ ({(n : ℝ) * meshStep, n * meshStep + meshStep} : Set ℝ),
        |centralDiff meshStep 2 (fun z ↦ (entryTable e).eval u z) v - modelTheta j n e| ≤
          ((Hθ : ℝ) / (4 * (44 * 2 ^ 430)) + 4 * (1 / (44 * 10 ^ 11))) / meshStep ^ 2 := by
  have e1 : (j : ℝ) * meshStep + meshStep = ((j + 1 : ℕ) : ℝ) * meshStep := by
    push_cast
    ring
  have ev0 : (n : ℝ) * meshStep = ((n + 1 + 1 : ℕ) : ℝ) * meshStep - 2 * meshStep := by
    push_cast
    ring
  have ev1 : (n : ℝ) * meshStep + meshStep =
      ((n + 2 + 1 : ℕ) : ℝ) * meshStep - 2 * meshStep := by
    push_cast
    ring
  intro u hu v hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact abs_centralDiff_theta_sub_le h e (by omega : j ≤ 1410) (m := n + 1) (by omega) rfl
      ev0 hc.theta₀₀
  · exact abs_centralDiff_theta_sub_le h e (by omega : j ≤ 1410) (m := n + 2) (by omega) rfl
      ev1 hc.theta₀₁
  · exact abs_centralDiff_theta_sub_le h e (by omega : j + 1 ≤ 1410) (m := n + 1) (by omega)
      e1 ev0 hc.theta₁₀
  · exact abs_centralDiff_theta_sub_le h e (by omega : j + 1 ≤ 1410) (m := n + 2) (by omega)
      e1 ev1 hc.theta₁₁

/-! ### The slots of `Q` against its entries -/

/-- **The slots of the rows of `Q` on a line against the entries of `Q`.** For a band with one
of the two setups of `Q`, the signed slot `k ≤ nθ` of the row of the entry `e` on the line `I`,
over `2²⁰⁸`, is within `evalError 12` of the entry at `t = I π / 16384`, `θ = k π / (2 nθ)`. -/
theorem abs_entry_sub_slot_le {B : InnerBand}
    (hB : B.setup = Bands.q2049 ∧ B.cells = 2048 ∨ B.setup = Bands.q4097 ∧ B.cells = 4096)
    (e : Fin 6) (I : ℕ) {k : ℕ} (hk : k ≤ B.cells) :
    |((signedSlot 256 k (B.setup.value e I) : ℤ) : ℝ) / 2 ^ 208 -
        compensation.normalizedEntry e (I * Real.pi / 16384) (k * Real.pi / (2 * B.cells))| ≤
      evalError ((12 : ℕ) : ℝ) := by
  have e1 : node 8192 I = I * Real.pi / 16384 := by
    unfold node
    push_cast
    ring
  rcases hB with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2] at hk
    rw [h1, h2]
    have key := (Bands.evaluates_q Bands.ang2049 2049).abs_value_sub_le
      (Bands.sound .cosOdd false Bands.ang2049_eq) e I (J := k) (show k < 2049 by omega)
    have e2 : node 8192 (k * 4) = k * Real.pi / (2 * ((2048 : ℕ) : ℝ)) := by
      unfold node
      push_cast
      ring
    rw [e1, e2] at key
    exact key
  · rw [h2] at hk
    rw [h1, h2]
    have key := (Bands.evaluates_q Bands.ang4097 4097).abs_value_sub_le
      (Bands.sound .cosOdd false Bands.ang4097_eq) e I (J := k) (show k < 4097 by omega)
    have e2 : node 8192 (k * 2) = k * Real.pi / (2 * ((4096 : ℕ) : ℝ)) := by
      unfold node
      push_cast
      ring
    rw [e1, e2] at key
    exact key

/-! ### The model in local coordinates -/

/-- The entry of the quadratic model on the cell `[a, a + h] × [c, c + h]` at the point
`(a + r h, c + s h)`, in the local coordinates `r`, `s`. -/
theorem quadModel_entry_local (A₀₀ A₁₀ A₀₁ A₁₁ B₀ B₁ a c h r s : ℝ) (hh : h ≠ 0) :
    ((a + h - (a + r * h)) * (c + h - (c + s * h)) * A₀₀ +
          (a + r * h - a) * (c + h - (c + s * h)) * A₁₀ +
          (a + h - (a + r * h)) * (c + s * h - c) * A₀₁ +
          (a + r * h - a) * (c + s * h - c) * A₁₁) / ((a + h - a) * (c + h - c)) +
        bubble a (a + h) (a + r * h) * B₀ + bubble c (c + h) (c + s * h) * B₁ =
      (1 - r) * (1 - s) * A₀₀ + r * (1 - s) * A₁₀ + (1 - r) * s * A₀₁ + r * s * A₁₁ +
        r * (r - 1) * (h ^ 2 * B₀ / 2) + s * (s - 1) * (h ^ 2 * B₁ / 2) := by
  unfold bubble
  rw [show a + h - a = h by ring, show c + h - c = h by ring, div_add' _ _ _ (mul_ne_zero hh hh),
    div_add' _ _ _ (mul_ne_zero hh hh), div_eq_iff (mul_ne_zero hh hh)]
  ring

/-- A product of three numbers with bounded absolute values. -/
theorem abs_mul_mul_le {x y z X Y Z : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) (hz : |z| ≤ Z) :
    |x * y * z| ≤ X * Y * Z := by
  rw [abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)) hz
    (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans hx) ((abs_nonneg _).trans hy))

/-- **The model with the true corner values at the true place of a line, against the model of
the slots at the stored place.** Let the polynomial with the coefficients `c` be `8 K` times
the model of the values `V` with the curvature sums `Zβ`, `Zθ`. If the corner values `G` are
within `δ` of `V`, the stored coordinate `r'` lies in `[-2, 3]` within `η ≤ 1` of the true one
`r`, `s` lies in `[-2, 3]` and `|c₁| + 5 |c₃| + 11 |c₄| ≤ L`, then the model of `G` at `(r, s)`
is within `48 δ + η L / (8 K)` of the polynomial at `(r', s)` over `8 K`. -/
theorem abs_model_sub_poly_le {G₀₀ G₁₀ G₀₁ G₁₁ V₀₀ V₁₀ V₀₁ V₁₁ Zβ Zθ K δ η L r r' s : ℝ}
    {c : ℕ → ℝ} (hK : 0 < K) (h₀₀ : |G₀₀ - V₀₀| ≤ δ) (h₁₀ : |G₁₀ - V₁₀| ≤ δ)
    (h₀₁ : |G₀₁ - V₀₁| ≤ δ) (h₁₁ : |G₁₁ - V₁₁| ≤ δ)
    (hpoly : c 0 + c 1 * (r + 2) + c 2 * (s + 2) + c 3 * ((r + 2) * (s + 2)) +
        c 4 * (r + 2) ^ 2 + c 5 * (s + 2) ^ 2 =
      8 * (K * ((1 - r) * (1 - s) * V₀₀ + r * (1 - s) * V₁₀ + (1 - r) * s * V₀₁ +
        r * s * V₁₁)) + r * (r - 1) * Zβ + s * (s - 1) * Zθ)
    (hL : |c 1| + 5 * |c 3| + 11 * |c 4| ≤ L) (hr' : -2 ≤ r' ∧ r' ≤ 3) (hη : |r - r'| ≤ η)
    (hη1 : η ≤ 1) (hs : -2 ≤ s ∧ s ≤ 3) :
    |((1 - r) * (1 - s) * G₀₀ + r * (1 - s) * G₁₀ + (1 - r) * s * G₀₁ + r * s * G₁₁ +
          r * (r - 1) * (Zβ / (8 * K)) + s * (s - 1) * (Zθ / (8 * K))) -
        (c 0 + c 1 * (r' + 2) + c 2 * (s + 2) + c 3 * ((r' + 2) * (s + 2)) +
          c 4 * (r' + 2) ^ 2 + c 5 * (s + 2) ^ 2) / (8 * K)| ≤
      48 * δ + η * (L / (8 * K)) := by
  have hK8 : (0 : ℝ) < 8 * K := by positivity
  have hrr := abs_le.mp hη
  -- the difference is the corner errors plus the change of the polynomial in `r`
  have key : ((1 - r) * (1 - s) * G₀₀ + r * (1 - s) * G₁₀ + (1 - r) * s * G₀₁ + r * s * G₁₁ +
        r * (r - 1) * (Zβ / (8 * K)) + s * (s - 1) * (Zθ / (8 * K))) -
      (c 0 + c 1 * (r' + 2) + c 2 * (s + 2) + c 3 * ((r' + 2) * (s + 2)) +
        c 4 * (r' + 2) ^ 2 + c 5 * (s + 2) ^ 2) / (8 * K) =
      ((1 - r) * (1 - s) * (G₀₀ - V₀₀) + r * (1 - s) * (G₁₀ - V₁₀) +
          (1 - r) * s * (G₀₁ - V₀₁) + r * s * (G₁₁ - V₁₁)) +
        (r - r') * ((c 1 + c 3 * (s + 2) + c 4 * (r + r' + 4)) / (8 * K)) := by
    field_simp
    linear_combination (-1 : ℝ) * hpoly
  rw [key]
  have hr1 : |1 - r| ≤ 4 := abs_le.mpr ⟨by linarith [hr'.2, hrr.2], by linarith [hr'.1, hrr.1]⟩
  have hr2 : |r| ≤ 4 := abs_le.mpr ⟨by linarith [hr'.1, hrr.1], by linarith [hr'.2, hrr.2]⟩
  have hs1 : |1 - s| ≤ 3 := abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hs2 : |s| ≤ 3 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have b1 := abs_mul_mul_le hr1 hs1 h₀₀
  have b2 := abs_mul_mul_le hr2 hs1 h₁₀
  have b3 := abs_mul_mul_le hr1 hs2 h₀₁
  have b4 := abs_mul_mul_le hr2 hs2 h₁₁
  -- the slope of the polynomial in `r`
  have hc : |c 1 + c 3 * (s + 2) + c 4 * (r + r' + 4)| ≤ L := by
    have h3 : |c 3 * (s + 2)| ≤ 5 * |c 3| := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩) (abs_nonneg _)
    have h4 : |c 4 * (r + r' + 4)| ≤ 11 * |c 4| := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (abs_le.mpr ⟨by linarith [hr'.1, hrr.1], by linarith [hr'.2, hrr.2]⟩) (abs_nonneg _)
    have t1 := abs_add_le (c 1 + c 3 * (s + 2)) (c 4 * (r + r' + 4))
    have t2 := abs_add_le (c 1) (c 3 * (s + 2))
    linarith
  have b5 : |(r - r') * ((c 1 + c 3 * (s + 2) + c 4 * (r + r' + 4)) / (8 * K))| ≤
      η * (L / (8 * K)) := by
    rw [abs_mul, abs_div, abs_of_pos hK8]
    exact mul_le_mul hη (div_le_div_of_nonneg_right hc hK8.le)
      (div_nonneg (abs_nonneg _) hK8.le) ((abs_nonneg _).trans hη)
  have t1 := abs_add_le ((1 - r) * (1 - s) * (G₀₀ - V₀₀) + r * (1 - s) * (G₁₀ - V₁₀) +
      (1 - r) * s * (G₀₁ - V₀₁) + r * s * (G₁₁ - V₁₁))
    ((r - r') * ((c 1 + c 3 * (s + 2) + c 4 * (r + r' + 4)) / (8 * K)))
  have t2 := abs_add_le ((1 - r) * (1 - s) * (G₀₀ - V₀₀) + r * (1 - s) * (G₁₀ - V₁₀) +
      (1 - r) * s * (G₀₁ - V₀₁)) (r * s * (G₁₁ - V₁₁))
  have t3 := abs_add_le ((1 - r) * (1 - s) * (G₀₀ - V₀₀) + r * (1 - s) * (G₁₀ - V₁₀))
    ((1 - r) * s * (G₀₁ - V₀₁))
  have t4 := abs_add_le ((1 - r) * (1 - s) * (G₀₀ - V₀₀)) (r * (1 - s) * (G₁₀ - V₁₀))
  linarith

/-! ### The six values at a tested point -/

/-- The error of the six values at a tested point: `48` slot errors of the corner values, the
error `16 · 2⁻⁶⁴` of the stored coordinate of the line times the slope of the model, and the
error of a value of `Q`. -/
noncomputable def pointError (slope : ℕ) : ℝ :=
  48 * (1 / (44 * 10 ^ 11)) + 16 / 2 ^ 64 * ((slope : ℝ) / (8 * (44 * 2 ^ 430))) +
    evalError ((12 : ℕ) : ℝ)

/-- The value that the program forms for the entry `e` at a point, without its bias and on the
scale of the entries: the cell `(j, n)`, the line `I` with the stored coordinate `ρ`, the
angular node `k`. -/
noncomputable def kernelValue (B : InnerBand) (j n I ρ k : ℕ) (e : Fin 6) : ℝ :=
  (((entryValue
        (cellCoefAt (rowRead 1410 (rowPack (prevRow j)) e) (rowRead 1410 (rowPack j) e)
          (rowRead 1410 (rowPack (j + 1)) e) (rowRead 1410 (rowPack (j + 2)) e) n)
        (monomial (2 ^ 64) B.cells (lineCoord 64 j ρ) (nodeCoord B.cells 1410 n k))
        (pointScale (monomial (2 ^ 64) B.cells (lineCoord 64 j ρ) (nodeCoord B.cells 1410 n k)))
        (slot 256 k (B.setup.value e I)) : ℕ) : ℝ) -
      (pointBias (monomial (2 ^ 64) B.cells (lineCoord 64 j ρ) (nodeCoord B.cells 1410 n k)) :
        ℝ)) /
    (8 * (monomial (2 ^ 64) B.cells (lineCoord 64 j ρ) (nodeCoord B.cells 1410 n k) 0 : ℝ) *
      (44 * 2 ^ 430))

/-- The entry `e` of `model + Q` at the point of the line `I` and the angular node `k`: the
quadratic model of the cell `(j, n)` with the corner values of the entry and the curvatures
`modelBeta`, `modelTheta`, plus the entry of `Q` at `t = (11 π / 32) tan β`. -/
noncomputable def trueValue (B : InnerBand) (j n I k : ℕ) (e : Fin 6) : ℝ :=
  ((j * meshStep + meshStep - Real.arctan (I / 5632)) *
          (n * meshStep + meshStep - k * Real.pi / (2 * B.cells)) *
          (entryTable e).eval (j * meshStep) (n * meshStep) +
        (Real.arctan (I / 5632) - j * meshStep) *
          (n * meshStep + meshStep - k * Real.pi / (2 * B.cells)) *
          (entryTable e).eval (j * meshStep + meshStep) (n * meshStep) +
        (j * meshStep + meshStep - Real.arctan (I / 5632)) *
          (k * Real.pi / (2 * B.cells) - n * meshStep) *
          (entryTable e).eval (j * meshStep) (n * meshStep + meshStep) +
        (Real.arctan (I / 5632) - j * meshStep) *
          (k * Real.pi / (2 * B.cells) - n * meshStep) *
          (entryTable e).eval (j * meshStep + meshStep) (n * meshStep + meshStep)) /
      ((j * meshStep + meshStep - j * meshStep) * (n * meshStep + meshStep - n * meshStep)) +
    bubble (j * meshStep) (j * meshStep + meshStep) (Real.arctan (I / 5632)) * modelBeta j n e +
    bubble (n * meshStep) (n * meshStep + meshStep) (k * Real.pi / (2 * B.cells)) *
      modelTheta j n e +
    compensation.normalizedEntry e (11 * Real.pi / 32 * Real.tan (Real.arctan (I / 5632)))
      (k * Real.pi / (2 * B.cells))

/-- The curvature term of the model in local coordinates. -/
theorem sq_mul_div_div_two {Z K h : ℝ} (hK : K ≠ 0) (hh : h ≠ 0) :
    h ^ 2 * (Z / (4 * K * h ^ 2)) / 2 = Z / (8 * K) := by
  field_simp
  ring

/-- **The value of the program against the entry of `model + Q` at a tested point.** Let the
tests of all rows pass, let the band have one of the two setups of `Q`, and let the cell
`(j, n)` have the bounds of `CellBounds` for the entry `e`. For a line `I` whose stored
coordinate `ρ` is within `16 · 2⁻⁶⁴` of its place `arctan(I / 5632) / h`, with coordinates in
their ranges, and an angular node `k ≤ nθ`, the value of the program is within
`pointError B.slope` of the entry of `model + Q` at the point. -/
theorem abs_trueValue_sub_kernelValue_le (h : ∀ j ≤ 1410, rowTest j = true) {B : InnerBand}
    (hB : B.setup = Bands.q2049 ∧ B.cells = 2048 ∨ B.setup = Bands.q4097 ∧ B.cells = 4096)
    {j n I ρ k : ℕ} (hj : j < 869) (hn : n < 1410)
    (hρ : |Real.arctan ((I : ℝ) / 5632) / meshStep - (ρ : ℝ) / 2 ^ 64| ≤ 16 / 2 ^ 64)
    (hcoord : j * 2 ^ 64 ≤ ρ + 2 * 2 ^ 64) (hcoord' : lineCoord 64 j ρ ≤ 5 * 2 ^ 64)
    (hk : k ≤ B.cells) (hnode : B.cells * n ≤ 1410 * k + 2 * B.cells)
    (hnode' : nodeCoord B.cells 1410 n k ≤ 5 * B.cells) (e : Fin 6)
    (hc : CellBounds (B.devBeta e) (B.devTheta e) (B.curvBeta e) (B.curvTheta e) B.slope
      (rowRead 1410 (rowPack (prevRow j)) e) (rowRead 1410 (rowPack j) e)
      (rowRead 1410 (rowPack (j + 1)) e) (rowRead 1410 (rowPack (j + 2)) e) n) :
    |trueValue B j n I k e - kernelValue B j n I ρ k e| ≤ pointError B.slope := by
  have hDs : 0 < B.cells := by
    rcases hB with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  have hDsR : (0 : ℝ) < (B.cells : ℝ) := Nat.cast_pos.mpr hDs
  have hst := meshStep_pos
  have hK : (0 : ℝ) < 44 * 2 ^ 430 := by positivity
  have hD : (0 : ℝ) < ((2 ^ 64 : ℕ) : ℝ) := by positivity
  -- the sums of the slots of the cell
  have hg : cellCorner j n e = rowRead 1410 (rowPack j) e (n + 2) +
      rowRead 1410 (rowPack (j + 1)) e (n + 2) + rowRead 1410 (rowPack j) e (n + 3) +
      rowRead 1410 (rowPack (j + 1)) e (n + 3) := by
    unfold cellCorner cornerSum
    simp only [Nat.add_eq]
    ring
  have hu : cornerSum (rowRead 1410 (rowPack (prevRow j)) e) (rowRead 1410 (rowPack (j + 2)) e)
      n ≤ 8 * slotBias 512 := by
    unfold cornerSum
    simp only [Nat.add_eq]
    have h1 := rowRead_le (rowPack (prevRow j)) e (n + 2)
    have h2 := rowRead_le (rowPack (j + 2)) e (n + 2)
    have h3 := rowRead_le (rowPack (prevRow j)) e (n + 3)
    have h4 := rowRead_le (rowPack (j + 2)) e (n + 3)
    omega
  have hv : thetaSum (rowRead 1410 (rowPack j) e) (rowRead 1410 (rowPack (j + 1)) e) n ≤
      8 * slotBias 512 := by
    unfold thetaSum
    simp only [Nat.add_eq]
    have h1 := rowRead_le (rowPack j) e (n + 1)
    have h2 := rowRead_le (rowPack j) e (n + 4)
    have h3 := rowRead_le (rowPack (j + 1)) e (n + 1)
    have h4 := rowRead_le (rowPack (j + 1)) e (n + 4)
    omega
  -- the integer coefficients of the model of the slots
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ → ℤ, c =
      coefInt ((rowRead 1410 (rowPack j) e (n + 2) : ℤ) - slotBias 512)
        ((rowRead 1410 (rowPack (j + 1)) e (n + 2) : ℤ) - slotBias 512)
        ((rowRead 1410 (rowPack j) e (n + 3) : ℤ) - slotBias 512)
        ((rowRead 1410 (rowPack (j + 1)) e (n + 3) : ℤ) - slotBias 512)
        ((cellCorner j n e : ℤ) - 4 * slotBias 512)
        ((cornerSum (rowRead 1410 (rowPack (prevRow j)) e) (rowRead 1410 (rowPack (j + 2)) e)
          n : ℤ) - 4 * slotBias 512)
        ((thetaSum (rowRead 1410 (rowPack j) e) (rowRead 1410 (rowPack (j + 1)) e) n : ℤ) -
          4 * slotBias 512) := ⟨_, rfl⟩
  -- the value of the program is the polynomial plus the signed slot of `Q`
  have hker : kernelValue B j n I ρ k e =
      ((c 0 : ℝ) + c 1 * ((lineCoord 64 j ρ : ℝ) / ((2 ^ 64 : ℕ) : ℝ)) +
          c 2 * ((nodeCoord B.cells 1410 n k : ℝ) / B.cells) +
          c 3 * ((lineCoord 64 j ρ : ℝ) / ((2 ^ 64 : ℕ) : ℝ) *
            ((nodeCoord B.cells 1410 n k : ℝ) / B.cells)) +
          c 4 * ((lineCoord 64 j ρ : ℝ) / ((2 ^ 64 : ℕ) : ℝ)) ^ 2 +
          c 5 * ((nodeCoord B.cells 1410 n k : ℝ) / B.cells) ^ 2) / (8 * (44 * 2 ^ 430)) +
        ((slot 256 k (B.setup.value e I) : ℝ) - (slotBias 256 : ℝ)) / 2 ^ 208 :=
    entryValue_div_eq (rowRead_le _ _ _) (rowRead_le _ _ _) (rowRead_le _ _ _)
      (rowRead_le _ _ _) hg hu hv (by positivity) hDs _ _ _ c hcdef
  -- the local coordinates of the point
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.arctan ((I : ℝ) / 5632) / meshStep - j := ⟨_, rfl⟩
  obtain ⟨r', hr'⟩ : ∃ r' : ℝ, r' = (lineCoord 64 j ρ : ℝ) / ((2 ^ 64 : ℕ) : ℝ) - 2 :=
    ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (nodeCoord B.cells 1410 n k : ℝ) / B.cells - 2 := ⟨_, rfl⟩
  have hR : ((lineCoord 64 j ρ : ℕ) : ℝ) = (ρ : ℝ) + 2 * 2 ^ 64 - j * 2 ^ 64 := by
    unfold lineCoord
    rw [Nat.cast_sub hcoord]
    push_cast
    ring
  have hS : ((nodeCoord B.cells 1410 n k : ℕ) : ℝ) =
      1410 * (k : ℝ) + 2 * B.cells - B.cells * n := by
    unfold nodeCoord
    rw [Nat.cast_sub hnode]
    push_cast
    ring
  have hr'eq : r' = (ρ : ℝ) / 2 ^ 64 - j := by
    rw [hr', hR]
    push_cast
    field_simp
    ring
  have hrr' : |r - r'| ≤ 16 / 2 ^ 64 := by
    rw [hr, hr'eq]
    have e1 : Real.arctan ((I : ℝ) / 5632) / meshStep - j - ((ρ : ℝ) / 2 ^ 64 - j) =
        Real.arctan ((I : ℝ) / 5632) / meshStep - (ρ : ℝ) / 2 ^ 64 := by ring
    rw [e1]
    exact hρ
  have hr'rng : -2 ≤ r' ∧ r' ≤ 3 := by
    have h5 : ((lineCoord 64 j ρ : ℕ) : ℝ) ≤ 5 * ((2 ^ 64 : ℕ) : ℝ) := by exact_mod_cast hcoord'
    have h0 : (0 : ℝ) ≤ (lineCoord 64 j ρ : ℝ) / ((2 ^ 64 : ℕ) : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) hD.le
    have h1 : (lineCoord 64 j ρ : ℝ) / ((2 ^ 64 : ℕ) : ℝ) ≤ 5 := (div_le_iff₀ hD).mpr h5
    rw [hr']
    constructor <;> linarith
  have hsrng : -2 ≤ s ∧ s ≤ 3 := by
    have h5 : ((nodeCoord B.cells 1410 n k : ℕ) : ℝ) ≤ 5 * (B.cells : ℝ) := by
      exact_mod_cast hnode'
    have h0 : (0 : ℝ) ≤ (nodeCoord B.cells 1410 n k : ℝ) / B.cells :=
      div_nonneg (Nat.cast_nonneg _) hDsR.le
    have h1 : (nodeCoord B.cells 1410 n k : ℝ) / B.cells ≤ 5 := (div_le_iff₀ hDsR).mpr h5
    rw [hs]
    constructor <;> linarith
  have hβ : Real.arctan ((I : ℝ) / 5632) = j * meshStep + r * meshStep := by
    rw [hr]
    field_simp
    ring
  have hφ : (k : ℝ) * Real.pi / (2 * B.cells) = n * meshStep + s * meshStep := by
    rw [hs, hS]
    unfold meshStep
    push_cast
    field_simp
    ring
  -- the polynomial at the true coordinates is the model of the slots
  have hpoly := coefInt_poly_div hg (slotBias 512) hK.ne' r s c hcdef
  -- the slope of the model
  have hL : |((c 1 : ℤ) : ℝ)| + 5 * |((c 3 : ℤ) : ℝ)| + 11 * |((c 4 : ℤ) : ℝ)| ≤
      (B.slope : ℝ) := by
    have h1 := cast_cellCoef cellOffset_ge (rowRead_le (rowPack j) e (n + 2))
      (rowRead_le (rowPack (j + 1)) e (n + 2)) (rowRead_le (rowPack j) e (n + 3))
      (rowRead_le (rowPack (j + 1)) e (n + 3)) hg hu hv (a := 1) (by norm_num)
    have h3 := cast_cellCoef cellOffset_ge (rowRead_le (rowPack j) e (n + 2))
      (rowRead_le (rowPack (j + 1)) e (n + 2)) (rowRead_le (rowPack j) e (n + 3))
      (rowRead_le (rowPack (j + 1)) e (n + 3)) hg hu hv (a := 3) (by norm_num)
    have h4 := cast_cellCoef cellOffset_ge (rowRead_le (rowPack j) e (n + 2))
      (rowRead_le (rowPack (j + 1)) e (n + 2)) (rowRead_le (rowPack j) e (n + 3))
      (rowRead_le (rowPack (j + 1)) e (n + 3)) hg hu hv (a := 4) (by norm_num)
    rw [ite_eq_right (by norm_num), add_zero, ← hcdef] at h1 h3 h4
    have hsl := hc.slope
    change |((cellCoef cellOffset (rowRead 1410 (rowPack j) e (n + 2))
          (rowRead 1410 (rowPack (j + 1)) e (n + 2)) (rowRead 1410 (rowPack j) e (n + 3))
          (rowRead 1410 (rowPack (j + 1)) e (n + 3)) (cellCorner j n e)
          (cornerSum (rowRead 1410 (rowPack (prevRow j)) e) (rowRead 1410 (rowPack (j + 2)) e) n)
          (thetaSum (rowRead 1410 (rowPack j) e) (rowRead 1410 (rowPack (j + 1)) e) n) 1 :
          ℕ) : ℤ) - (cellOffset : ℤ)| +
        5 * |((cellCoef cellOffset (rowRead 1410 (rowPack j) e (n + 2))
          (rowRead 1410 (rowPack (j + 1)) e (n + 2)) (rowRead 1410 (rowPack j) e (n + 3))
          (rowRead 1410 (rowPack (j + 1)) e (n + 3)) (cellCorner j n e)
          (cornerSum (rowRead 1410 (rowPack (prevRow j)) e) (rowRead 1410 (rowPack (j + 2)) e) n)
          (thetaSum (rowRead 1410 (rowPack j) e) (rowRead 1410 (rowPack (j + 1)) e) n) 3 :
          ℕ) : ℤ) - (cellOffset : ℤ)| +
        11 * |((cellCoef cellOffset (rowRead 1410 (rowPack j) e (n + 2))
          (rowRead 1410 (rowPack (j + 1)) e (n + 2)) (rowRead 1410 (rowPack j) e (n + 3))
          (rowRead 1410 (rowPack (j + 1)) e (n + 3)) (cellCorner j n e)
          (cornerSum (rowRead 1410 (rowPack (prevRow j)) e) (rowRead 1410 (rowPack (j + 2)) e) n)
          (thetaSum (rowRead 1410 (rowPack j) e) (rowRead 1410 (rowPack (j + 1)) e) n) 4 :
          ℕ) : ℤ) - (cellOffset : ℤ)| ≤ (B.slope : ℤ) at hsl
    rw [h1, h3, h4, add_sub_cancel_left, add_sub_cancel_left, add_sub_cancel_left] at hsl
    exact_mod_cast hsl
  -- the four corner values against the slots
  have e0 : (n : ℝ) * meshStep = ((n + 2 : ℕ) : ℝ) * meshStep - 2 * meshStep := by
    push_cast
    ring
  have e1 : (n : ℝ) * meshStep + meshStep = ((n + 3 : ℕ) : ℝ) * meshStep - 2 * meshStep := by
    push_cast
    ring
  have ej : (j : ℝ) * meshStep + meshStep = ((j + 1 : ℕ) : ℝ) * meshStep := by
    push_cast
    ring
  have g₀₀ := abs_eval_sub_readValue_le h e (by omega : j ≤ 1410) (m := n + 2) (by omega) e0
  have g₁₀ := abs_eval_sub_readValue_le h e (by omega : j + 1 ≤ 1410) (m := n + 2) (by omega)
    e0
  have g₀₁ := abs_eval_sub_readValue_le h e (by omega : j ≤ 1410) (m := n + 3) (by omega) e1
  have g₁₁ := abs_eval_sub_readValue_le h e (by omega : j + 1 ≤ 1410) (m := n + 3) (by omega)
    e1
  rw [← ej] at g₁₀ g₁₁
  have hmodel := abs_model_sub_poly_le (c := fun a ↦ ((c a : ℤ) : ℝ)) (η := 16 / 2 ^ 64) hK
    g₀₀ g₁₀ g₀₁ g₁₁ hpoly hL hr'rng hrr' (by norm_num) hsrng
  -- the entry of `Q`
  have hQ := abs_entry_sub_slot_le hB e I hk
  have etan : 11 * Real.pi / 32 * Real.tan (Real.arctan ((I : ℝ) / 5632)) =
      I * Real.pi / 16384 := by
    rw [Real.tan_arctan]
    ring
  have esig : ((signedSlot 256 k (B.setup.value e I) : ℤ) : ℝ) =
      (slot 256 k (B.setup.value e I) : ℝ) - (slotBias 256 : ℝ) := by
    unfold signedSlot
    push_cast
    ring
  rw [esig] at hQ
  -- the entry of `model + Q` in local coordinates
  have htrue : trueValue B j n I k e =
      ((1 - r) * (1 - s) * (entryTable e).eval (j * meshStep) (n * meshStep) +
          r * (1 - s) * (entryTable e).eval (j * meshStep + meshStep) (n * meshStep) +
          (1 - r) * s * (entryTable e).eval (j * meshStep) (n * meshStep + meshStep) +
          r * s * (entryTable e).eval (j * meshStep + meshStep) (n * meshStep + meshStep) +
          r * (r - 1) * ((cellBeta j n e : ℝ) / (8 * (44 * 2 ^ 430))) +
          s * (s - 1) * ((cellTheta j n e : ℝ) / (8 * (44 * 2 ^ 430)))) +
        compensation.normalizedEntry e (I * Real.pi / 16384)
          (k * Real.pi / (2 * B.cells)) := by
    unfold trueValue modelBeta modelTheta
    rw [etan, hβ, hφ, quadModel_entry_local _ _ _ _ _ _ _ _ _ _ _ hst.ne',
      sq_mul_div_div_two hK.ne' hst.ne', sq_mul_div_div_two hK.ne' hst.ne']
  rw [htrue, hker]
  have er : (lineCoord 64 j ρ : ℝ) / ((2 ^ 64 : ℕ) : ℝ) = r' + 2 := by
    rw [hr']
    ring
  have es : (nodeCoord B.cells 1410 n k : ℝ) / B.cells = s + 2 := by
    rw [hs]
    ring
  rw [er, es]
  have a₁ := abs_le.mp hmodel
  have a₂ := abs_le.mp hQ
  unfold pointError cellBeta cellTheta
  -- the scale stays a variable, so that no tactic evaluates `2^430`
  generalize (8 * (44 * 2 ^ 430) : ℝ) = K8 at a₁ ⊢
  rw [abs_le]
  constructor <;> linarith [a₁.1, a₁.2, a₂.1, a₂.2]

/-- **The matrix of `model + Q` at a point** is the symmetric matrix of the six values
`trueValue`. -/
theorem model_add_eq (B : InnerBand) (j n I k : ℕ) :
    quadModel (symmetricMatrixFromSix fun e ↦ (entryTable e).eval (j * meshStep) (n * meshStep))
        (symmetricMatrixFromSix fun e ↦
          (entryTable e).eval (j * meshStep + meshStep) (n * meshStep))
        (symmetricMatrixFromSix fun e ↦
          (entryTable e).eval (j * meshStep) (n * meshStep + meshStep))
        (symmetricMatrixFromSix fun e ↦
          (entryTable e).eval (j * meshStep + meshStep) (n * meshStep + meshStep))
        (symmetricMatrixFromSix (modelBeta j n)) (symmetricMatrixFromSix (modelTheta j n))
        (j * meshStep) (j * meshStep + meshStep) (n * meshStep) (n * meshStep + meshStep)
        (Real.arctan (I / 5632)) (k * Real.pi / (2 * B.cells)) +
      compensation.normalizedMatrix (11 * Real.pi / 32 * Real.tan (Real.arctan (I / 5632)))
        (k * Real.pi / (2 * B.cells)) =
    symmetricMatrixFromSix (trueValue B j n I k) := by
  rw [quadModel_symmetricMatrixFromSix]
  ext a b
  fin_cases a <;> fin_cases b <;> rfl

/-- **The form of `model + Q` at a tested point.** Under the hypotheses of
`abs_trueValue_sub_kernelValue_le` for the six entries, if the test at the point passes (its
statement for the six values of the program is `hpt`), the form of `model + Q` at the point of
the line `I` and the angular node `k` is at least
`-(B.shift / (44 · 2^430) + 3 pointError B.slope) |w|²`. -/
theorem le_form_model_add_of_point (h : ∀ j ≤ 1410, rowTest j = true) {B : InnerBand}
    (hB : B.setup = Bands.q2049 ∧ B.cells = 2048 ∨ B.setup = Bands.q4097 ∧ B.cells = 4096)
    {j n I ρ k : ℕ} (hj : j < 869) (hn : n < 1410)
    (hρ : |Real.arctan ((I : ℝ) / 5632) / meshStep - (ρ : ℝ) / 2 ^ 64| ≤ 16 / 2 ^ 64)
    (hcoord : j * 2 ^ 64 ≤ ρ + 2 * 2 ^ 64) (hcoord' : lineCoord 64 j ρ ≤ 5 * 2 ^ 64)
    (hk : k ≤ B.cells) (hnode : B.cells * n ≤ 1410 * k + 2 * B.cells)
    (hnode' : nodeCoord B.cells 1410 n k ≤ 5 * B.cells)
    (hcell : ∀ e : Fin 6, CellBounds (B.devBeta e) (B.devTheta e) (B.curvBeta e)
      (B.curvTheta e) B.slope (rowRead 1410 (rowPack (prevRow j)) e)
      (rowRead 1410 (rowPack j) e) (rowRead 1410 (rowPack (j + 1)) e)
      (rowRead 1410 (rowPack (j + 2)) e) n)
    (w : Fin 3 → ℝ)
    (hpt : -((8 * monomial (2 ^ 64) B.cells (lineCoord 64 j ρ) (nodeCoord B.cells 1410 n k) 0 *
        B.shift : ℕ) : ℝ) * ∑ i, w i ^ 2 ≤
      ∑ e : Fin 6, symmetricSixWeight w e *
        (((entryValue
            (cellCoefAt (rowRead 1410 (rowPack (prevRow j)) e) (rowRead 1410 (rowPack j) e)
              (rowRead 1410 (rowPack (j + 1)) e) (rowRead 1410 (rowPack (j + 2)) e) n)
            (monomial (2 ^ 64) B.cells (lineCoord 64 j ρ) (nodeCoord B.cells 1410 n k))
            (pointScale
              (monomial (2 ^ 64) B.cells (lineCoord 64 j ρ) (nodeCoord B.cells 1410 n k)))
            (slot 256 k (B.setup.value e I)) : ℕ) : ℝ) -
          (pointBias
            (monomial (2 ^ 64) B.cells (lineCoord 64 j ρ) (nodeCoord B.cells 1410 n k)) : ℝ))) :
    -((B.shift : ℝ) / (44 * 2 ^ 430) + 3 * pointError B.slope) * ∑ i, w i ^ 2 ≤
      w ⬝ᵥ (quadModel
          (symmetricMatrixFromSix fun e ↦ (entryTable e).eval (j * meshStep) (n * meshStep))
          (symmetricMatrixFromSix fun e ↦
            (entryTable e).eval (j * meshStep + meshStep) (n * meshStep))
          (symmetricMatrixFromSix fun e ↦
            (entryTable e).eval (j * meshStep) (n * meshStep + meshStep))
          (symmetricMatrixFromSix fun e ↦
            (entryTable e).eval (j * meshStep + meshStep) (n * meshStep + meshStep))
          (symmetricMatrixFromSix (modelBeta j n)) (symmetricMatrixFromSix (modelTheta j n))
          (j * meshStep) (j * meshStep + meshStep) (n * meshStep) (n * meshStep + meshStep)
          (Real.arctan (I / 5632)) (k * Real.pi / (2 * B.cells)) +
        compensation.normalizedMatrix (11 * Real.pi / 32 * Real.tan (Real.arctan (I / 5632)))
          (k * Real.pi / (2 * B.cells))) *ᵥ w := by
  have hDs : 0 < B.cells := by
    rcases hB with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  rw [model_add_eq, ← CAS.Analysis.Matrix.sum_sum_mul_mul_eq_dotProduct_mulVec,
    quadForm_symmetricMatrixFromSix_eq_sum]
  refine neg_le_sum_symmetricSixWeight_of_abs_sub_le (V := kernelValue B j n I ρ k)
    (fun e ↦ abs_trueValue_sub_kernelValue_le h hB hj hn hρ hcoord hcoord' hk hnode hnode' e
      (hcell e)) ?_
  -- the statement of the test, divided by the scale
  unfold kernelValue
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 44 * 2 ^ 430 := ⟨_, rfl⟩
  have hK : 0 < K := by
    rw [hKdef]
    positivity
  rw [← hKdef]
  have hm0 : (0 : ℝ) < (monomial (2 ^ 64) B.cells (lineCoord 64 j ρ)
      (nodeCoord B.cells 1410 n k) 0 : ℝ) :=
    Nat.cast_pos.mpr (by
      change 0 < 2 ^ 64 * 2 ^ 64 * (B.cells * B.cells)
      positivity)
  have hZ : (0 : ℝ) < 8 * (monomial (2 ^ 64) B.cells (lineCoord 64 j ρ)
      (nodeCoord B.cells 1410 n k) 0 : ℝ) * K := by positivity
  have h1 := div_le_div_of_nonneg_right hpt hZ.le
  have eL : (-((8 * monomial (2 ^ 64) B.cells (lineCoord 64 j ρ) (nodeCoord B.cells 1410 n k) 0 *
        B.shift : ℕ) : ℝ) * ∑ i, w i ^ 2) /
      (8 * (monomial (2 ^ 64) B.cells (lineCoord 64 j ρ) (nodeCoord B.cells 1410 n k) 0 : ℝ) *
        K) = -((B.shift : ℝ) / K) * ∑ i, w i ^ 2 := by
    generalize monomial (2 ^ 64) B.cells (lineCoord 64 j ρ) (nodeCoord B.cells 1410 n k) 0 =
      m₀ at hm0 ⊢
    generalize ∑ i, w i ^ 2 = S
    push_cast
    field_simp
  rw [eL, Finset.sum_div] at h1
  refine h1.trans_eq (Finset.sum_congr rfl fun e _ ↦ ?_)
  rw [mul_div_assoc]

end NavierStokes.Nonuniqueness.Exact.November.Strain
