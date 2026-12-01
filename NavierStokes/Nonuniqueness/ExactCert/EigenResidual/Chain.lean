/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.RowCheck
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeights
public import NavierStokes.Nonuniqueness.Exact.Odd.ResidualRule
public import NavierStokes.Nonuniqueness.Profile.ResidualNodes

/-!
# The energy and the mass of a stored odd eigenpair from row bounds

## Motivation

`November.rawResidualBound_of_integrals` asks for a number `m` with `m ≤ ∫ |v|²` and
`∫ |E|² ≤ ε_v² m`, where `E` is the residual of the stored eigenpair. Both integrals are sums
over the `4 NB` nodes of the period rule in `β`, with weights of both signs. Which facts about
the `NB + 1` rows `β_j = j π / (2 NB)` give the two inequalities?

## The idea

Every node is `β_j`, `π - β_j`, `π + β_j` or `2π - β_j` for a row `j ≤ NB` (`nodeRow`,
`nodePattern`). By the parities of the three parts of the residual table, the value at the node
is `±a ± p + b` at the row (`eval_rawResidualTrig_node`), so the sum over `θ` at a node is one
of four row sums. A row sum of exact values is compared with the row sum of the program values:
values within `δ` change the square root by at most `√3 δ` (`sqrt_rowSum_le`), and
`2xy ≤ κ x² + y²/κ` turns this into two linear bounds with no square root
(`rowSum_le_of_abs_sub_le`). A node with the weight `W ≤ whi` and a row sum in `[lo, hi]`
contributes at most `whi · hi` if `whi ≥ 0` and `whi · lo` otherwise (`upperProd`), and at
least `lowerProd`. Summing over the nodes gives the bound of the energy; the mass is the same
with the weighted velocity and the lower products.

## Main results

* `le_of_sqrt_le_add`, `sqrt_rowSum_le`, `rowSum_le_of_abs_sub_le` (all real data): the
  perturbation of a row sum without square roots.
* `upperProd`, `lowerProd`, `nodeSum_le_upper`, `nodeSum_ge_lower` (all real data): a signed
  node sum from enclosures of the weights and of the row sums.
* `nodeRow`, `nodePattern`, `TrigPoly2.eval_node_eq` (all tables with parities at `0` and
  `π/2`): the value at a node of the period from the value at its row.
* `eval_rawResidualTrig_node`, `eval_weightedVelocityTrig_node` (all stored odd fields and
  profiles): the same for the residual table and for the weighted velocity.
* `abs_comboFormula_sub_le` (scale `22`, stored eigenvalue): the error of a sign combination
  from the errors of the 53 node variables.
* `massErr`, `abs_massFormula_sub_le`, `abs_mul_sub_mul_le` (all real data): the error of the
  weighted velocity from the errors of the eight node variables that it uses.
* `integral_inner_rawResidual_le_of_rows`, `le_integral_inner_cartesianVelocity_of_rows` (all
  stored odd fields and profiles of one positive scale): the two inequalities.

## Relations

This is the twin of `Exact.Residual.compactifiedResidualEnergy_le_of_ruleNodeBounds` for
weights of both signs. The rule is `CandidateCoefficients.integral_inner_rawResidual_eq_periodRule`
and `integral_inner_cartesianVelocity_eq_periodRule` (`Exact/Odd/ResidualRule.lean`); the
reflections are `TrigPoly2.eval_pi_sub_of_parity`, `eval_pi_add_of_parity` and
`eval_two_pi_sub_of_parity` (`PeriodOrbits.lean`); the parities are those of
`Profile/FiniteRank/Odd` and `Exact/Odd/ResidualTable.lean`. The weighted Minkowski inequality
is `NavierStokes.Nonuniqueness.sqrt_sum_mul_sq_le`. `November.rawResidualBound_of_integrals`
takes the two conclusions.

## What stays open

The hypothesis `hnode` of the two main theorems, that the program values are within `δ` of the
exact combinations, is not proved here. `EigenResidual.Assembly` derives it from
`abs_comboFormula_sub_le` and `abs_massFormula_sub_le`, with the node formula at the exact node
variables (`comboFormula_eigenExactVars`, `massFormula_eigenExactVars` of
`EigenResidual.ExactVars`) and with sizes and errors of the 53 program variables, which
`EigenResidual.NodeVars` proves for the November eigenpair.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open CAS.Numerics CAS.Analysis Finset PDE.Analysis PDE.Analysis.TrigPoly2
open NavierStokes.SpectralProfile

/-! ### A row sum under a perturbation of its values -/

/-- From `√S ≤ √T + d` to a linear bound: `S ≤ (1 + κ) T + (1 + 1/κ) d²`, for nonnegative
`S`, `T` and every `κ > 0`. -/
theorem le_of_sqrt_le_add {S T d κ : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T) (hκ : 0 < κ)
    (h : √S ≤ √T + d) : S ≤ (1 + κ) * T + (1 + 1 / κ) * d ^ 2 := by
  obtain ⟨x, hx0, rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ T = x ^ 2 :=
    ⟨√T, Real.sqrt_nonneg T, (Real.sq_sqrt hT).symm⟩
  rw [Real.sqrt_sq hx0] at h
  have h1 : S ≤ (x + d) ^ 2 :=
    calc S = √S ^ 2 := (Real.sq_sqrt hS).symm
      _ ≤ (x + d) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg S) h 2
  have key : 2 * x * d ≤ κ * x ^ 2 + d ^ 2 / κ := by
    have h3 : κ * x ^ 2 + d ^ 2 / κ - 2 * x * d = (κ * x - d) ^ 2 / κ := by
      field_simp
      ring
    have h4 : 0 ≤ (κ * x - d) ^ 2 / κ := by positivity
    linarith
  have h5 : (1 + 1 / κ) * d ^ 2 = d ^ 2 + d ^ 2 / κ := by ring
  have h6 : (x + d) ^ 2 = x ^ 2 + 2 * x * d + d ^ 2 := by ring
  have h7 : (1 + κ) * x ^ 2 = x ^ 2 + κ * x ^ 2 := by ring
  linarith

/-- **The square root of a row sum under a perturbation.** For `P > 0` and values `F`, `G` of
three components at the `θ` nodes that differ by at most `δ`, the square roots of the
sine-weighted sums of squares differ by at most `√3 δ`. -/
theorem sqrt_rowSum_le {P : ℕ} (hP : 0 < P) {F G : ℕ → Fin 3 → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ m < P + 1, ∀ c, |F m c - G m c| ≤ δ) :
    √(∑ m : Fin (P + 1), quarterSinWeight P m * ∑ c, F m c ^ 2) ≤
      √(∑ m : Fin (P + 1), quarterSinWeight P m * ∑ c, G m c ^ 2) + δ * √3 := by
  have key := NavierStokes.Nonuniqueness.sqrt_sum_mul_sq_le
    (Finset.univ : Finset (Fin (P + 1) × Fin 3)) (fun x ↦ quarterSinWeight P x.1)
    (fun x ↦ F x.1 x.2) (fun x ↦ G x.1 x.2) (fun x _ ↦ (quarterSinWeight_pos hP _).le) hδ
    (fun x _ ↦ h x.1 x.1.isLt x.2)
  have e1 : ∀ H : ℕ → Fin 3 → ℝ,
      ∑ x : Fin (P + 1) × Fin 3, quarterSinWeight P x.1 * H x.1 x.2 ^ 2 =
        ∑ m : Fin (P + 1), quarterSinWeight P m * ∑ c, H m c ^ 2 := fun H ↦ by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun m _ ↦ by simp only [mul_sum]
  have e2 : ∑ x : Fin (P + 1) × Fin 3, quarterSinWeight P x.1 = 3 := by
    rw [Fintype.sum_prod_type]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_sum, sum_quarterSinWeight hP]
    norm_num
  rw [e1 F, e1 G, e2] at key
  exact key

/-- **A row sum under a perturbation, without square roots.** For `P > 0`, values `F`, `G`
within `δ` of each other and every `κ > 0`:
`∑ ω |F|² ≤ (1 + κ) ∑ ω |G|² + (1 + 1/κ) 3δ²`. -/
theorem rowSum_le_of_abs_sub_le {P : ℕ} (hP : 0 < P) {F G : ℕ → Fin 3 → ℝ} {δ κ : ℝ}
    (hδ : 0 ≤ δ) (hκ : 0 < κ) (h : ∀ m < P + 1, ∀ c, |F m c - G m c| ≤ δ) :
    ∑ m : Fin (P + 1), quarterSinWeight P m * ∑ c, F m c ^ 2 ≤
      (1 + κ) * (∑ m : Fin (P + 1), quarterSinWeight P m * ∑ c, G m c ^ 2) +
        (1 + 1 / κ) * (3 * δ ^ 2) := by
  have hnn : ∀ H : ℕ → Fin 3 → ℝ,
      0 ≤ ∑ m : Fin (P + 1), quarterSinWeight P m * ∑ c, H m c ^ 2 := fun H ↦
    sum_nonneg fun m _ ↦ mul_nonneg (quarterSinWeight_pos hP _).le
      (sum_nonneg fun c _ ↦ sq_nonneg _)
  have h1 := le_of_sqrt_le_add (hnn F) (hnn G) hκ (sqrt_rowSum_le hP hδ h)
  rwa [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), mul_comm (δ ^ 2) 3] at h1

/-- **The enclosure of an exact row sum from an enclosure of the program's row sum.** For
`P > 0`, exact values `F` within `δ` of program values `G`, every `κ > 0` and bounds
`sLo ≤ ∑ ω |G|² ≤ sHi`: the exact sum lies between `(sLo - (1 + 1/κ) 3δ²) / (1 + κ)` and
`(1 + κ) sHi + (1 + 1/κ) 3δ²`. -/
theorem rowSum_mem_of_abs_sub_le {P : ℕ} (hP : 0 < P) {F G : ℕ → Fin 3 → ℝ} {δ κ : ℝ}
    (hδ : 0 ≤ δ) (hκ : 0 < κ) (h : ∀ m < P + 1, ∀ c, |F m c - G m c| ≤ δ) {sLo sHi : ℝ}
    (hG : sLo ≤ ∑ m : Fin (P + 1), quarterSinWeight P m * ∑ c, G m c ^ 2 ∧
      ∑ m : Fin (P + 1), quarterSinWeight P m * ∑ c, G m c ^ 2 ≤ sHi) :
    (sLo - (1 + 1 / κ) * (3 * δ ^ 2)) / (1 + κ) ≤
        ∑ m : Fin (P + 1), quarterSinWeight P m * ∑ c, F m c ^ 2 ∧
      ∑ m : Fin (P + 1), quarterSinWeight P m * ∑ c, F m c ^ 2 ≤
        (1 + κ) * sHi + (1 + 1 / κ) * (3 * δ ^ 2) := by
  have h1 := rowSum_le_of_abs_sub_le hP hδ hκ h
  have h2 := rowSum_le_of_abs_sub_le hP hδ hκ
    (fun m hm c ↦ by rw [abs_sub_comm]; exact h m hm c)
  have hκ1 : (0 : ℝ) < 1 + κ := by linarith
  constructor
  · rw [div_le_iff₀ hκ1]
    linarith [hG.1, mul_comm (1 + κ) (∑ m : Fin (P + 1), quarterSinWeight P m * ∑ c, F m c ^ 2)]
  · have := mul_le_mul_of_nonneg_left hG.2 hκ1.le
    linarith

/-! ### A signed node sum -/

/-- The largest value of `W · S` for `W ≤ w` and `S` in `[lo, hi]`: `w · hi` if `w ≥ 0` and
`w · lo` otherwise. -/
noncomputable def upperProd (w lo hi : ℝ) : ℝ := if 0 ≤ w then w * hi else w * lo

/-- The smallest value of `W · S` for `W ≥ w` and `S` in `[lo, hi]`: `w · lo` if `w ≥ 0` and
`w · hi` otherwise. -/
noncomputable def lowerProd (w lo hi : ℝ) : ℝ := if 0 ≤ w then w * lo else w * hi

/-- `W · S ≤ upperProd whi lo hi` for `W ≤ whi` and `0 ≤ S`, `lo ≤ S ≤ hi`. -/
theorem mul_le_upperProd {W S whi lo hi : ℝ} (hW : W ≤ whi) (hS : 0 ≤ S) (hlo : lo ≤ S)
    (hhi : S ≤ hi) : W * S ≤ upperProd whi lo hi := by
  unfold upperProd
  split_ifs with h
  · exact (mul_le_mul_of_nonneg_right hW hS).trans (mul_le_mul_of_nonneg_left hhi h)
  · exact (mul_le_mul_of_nonneg_right hW hS).trans
      (mul_le_mul_of_nonpos_left hlo (not_le.mp h).le)

/-- `lowerProd wlo lo hi ≤ W · S` for `wlo ≤ W` and `0 ≤ S`, `lo ≤ S ≤ hi`. -/
theorem lowerProd_le_mul {W S wlo lo hi : ℝ} (hW : wlo ≤ W) (hS : 0 ≤ S) (hlo : lo ≤ S)
    (hhi : S ≤ hi) : lowerProd wlo lo hi ≤ W * S := by
  unfold lowerProd
  split_ifs with h
  · exact (mul_le_mul_of_nonneg_left hlo h).trans (mul_le_mul_of_nonneg_right hW hS)
  · exact (mul_le_mul_of_nonpos_left hhi (not_le.mp h).le).trans
      (mul_le_mul_of_nonneg_right hW hS)

/-- **An upper bound of a signed node sum.** For `n` nodes with weights `W i ≤ whi i`,
nonnegative values `g i m` at the `θ` nodes and enclosures `[lo i, hi i]` of their sine-weighted
sums: the double sum is at most the sum of the upper products. For every `n` and `P > 0`. -/
theorem nodeSum_le_upper {n P : ℕ} (hP : 0 < P) {W whi lo hi : ℕ → ℝ} {g : ℕ → ℕ → ℝ}
    (hg : ∀ i m, 0 ≤ g i m) (hW : ∀ i < n, W i ≤ whi i)
    (hS : ∀ i < n, lo i ≤ ∑ m : Fin (P + 1), quarterSinWeight P m * g i m ∧
      ∑ m : Fin (P + 1), quarterSinWeight P m * g i m ≤ hi i) :
    ∑ i : Fin n, ∑ m : Fin (P + 1), W i * quarterSinWeight P m * g i m ≤
      ∑ i ∈ range n, upperProd (whi i) (lo i) (hi i) := by
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ upperProd (whi i) (lo i) (hi i)) n]
  refine sum_le_sum fun i _ ↦ ?_
  have e : ∑ m : Fin (P + 1), W i * quarterSinWeight P m * g i m =
      W i * ∑ m : Fin (P + 1), quarterSinWeight P m * g i m := by
    rw [mul_sum]
    exact sum_congr rfl fun m _ ↦ mul_assoc _ _ _
  rw [e]
  exact mul_le_upperProd (hW i i.isLt)
    (sum_nonneg fun m _ ↦ mul_nonneg (quarterSinWeight_pos hP _).le (hg i m))
    (hS i i.isLt).1 (hS i i.isLt).2

/-- **A lower bound of a signed node sum.** The twin of `nodeSum_le_upper` with weights
`wlo i ≤ W i` and the lower products. -/
theorem nodeSum_ge_lower {n P : ℕ} (hP : 0 < P) {W wlo lo hi : ℕ → ℝ} {g : ℕ → ℕ → ℝ}
    (hg : ∀ i m, 0 ≤ g i m) (hW : ∀ i < n, wlo i ≤ W i)
    (hS : ∀ i < n, lo i ≤ ∑ m : Fin (P + 1), quarterSinWeight P m * g i m ∧
      ∑ m : Fin (P + 1), quarterSinWeight P m * g i m ≤ hi i) :
    ∑ i ∈ range n, lowerProd (wlo i) (lo i) (hi i) ≤
      ∑ i : Fin n, ∑ m : Fin (P + 1), W i * quarterSinWeight P m * g i m := by
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ lowerProd (wlo i) (lo i) (hi i)) n]
  refine sum_le_sum fun i _ ↦ ?_
  have e : ∑ m : Fin (P + 1), W i * quarterSinWeight P m * g i m =
      W i * ∑ m : Fin (P + 1), quarterSinWeight P m * g i m := by
    rw [mul_sum]
    exact sum_congr rfl fun m _ ↦ mul_assoc _ _ _
  rw [e]
  exact lowerProd_le_mul (hW i i.isLt)
    (sum_nonneg fun m _ ↦ mul_nonneg (quarterSinWeight_pos hP _).le (hg i m))
    (hS i i.isLt).1 (hS i i.isLt).2

/-! ### The nodes of the period by rows -/

/-- The row `j ≤ NB` of the node `i < 4 NB` of the period: the node is `β_j`, `π - β_j`,
`π + β_j` or `2π - β_j`. -/
def nodeRow (NB i : ℕ) : ℕ :=
  if i ≤ NB then i else if i ≤ 2 * NB then 2 * NB - i else if i ≤ 3 * NB then i - 2 * NB
  else 4 * NB - i

/-- The place of the node `i < 4 NB` in the orbit of its row, in the order of the row check:
`0` for `β_j`, `1` for `2π - β_j`, `2` for `π - β_j`, `3` for `π + β_j`. -/
def nodePattern (NB i : ℕ) : ℕ :=
  if i ≤ NB then 0 else if i ≤ 2 * NB then 2 else if i ≤ 3 * NB then 3 else 1

/-- The row of a node `i < 4 NB` is at most `NB`. -/
theorem nodeRow_le {NB i : ℕ} (hi : i < 2 * (2 * NB)) : nodeRow NB i ≤ NB := by
  unfold nodeRow
  split_ifs <;> omega

/-- The place of a node in its orbit is below `4`. -/
theorem nodePattern_lt (NB i : ℕ) : nodePattern NB i < 4 := by
  unfold nodePattern
  split_ifs <;> omega

/-- The sign that a table with the parities `e₀` at `β = 0` and `eπ` at `β = π/2` takes at the
place `q` of an orbit. -/
noncomputable def nodeSign (e₀ eπ : Bool) : ℕ → ℝ
  | 0 => 1
  | 1 => cond eπ 1 (-1) * (cond e₀ 1 (-1) * cond eπ 1 (-1))
  | 2 => cond eπ 1 (-1)
  | _ => cond eπ 1 (-1) * cond e₀ 1 (-1)

/-- The signs of the part `a` and of the weighted velocity of column 0: negative at the places
`1` and `3`. -/
theorem comboNegA_values :
    comboNegA 0 = false ∧ comboNegA 1 = true ∧ comboNegA 2 = false ∧ comboNegA 3 = true := by
  decide

/-- The signs of the part `p`: negative at the places `1` and `2`. -/
theorem comboNegP_values :
    comboNegP 0 = false ∧ comboNegP 1 = true ∧ comboNegP 2 = true ∧ comboNegP 3 = false := by
  decide

/-- A table odd at `0` and even at `π/2` has the signs of the part `a`. -/
theorem nodeSign_false_true {q : ℕ} (hq : q < 4) :
    nodeSign false true q = cond (comboNegA q) (-1) 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := comboNegA_values
  interval_cases q <;> simp [nodeSign, h0, h1, h2, h3]

/-- A table odd at `0` and at `π/2` has the signs of the part `p`. -/
theorem nodeSign_false_false {q : ℕ} (hq : q < 4) :
    nodeSign false false q = cond (comboNegP q) (-1) 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := comboNegP_values
  interval_cases q <;> simp [nodeSign, h0, h1, h2, h3]

/-- A table even at `0` and at `π/2` has the sign `1` everywhere. -/
theorem nodeSign_true_true {q : ℕ} (hq : q < 4) : nodeSign true true q = 1 := by
  interval_cases q <;> simp [nodeSign]

end NavierStokes.Nonuniqueness.Exact.EigenResidual

namespace PDE.Analysis.TrigPoly2

open NavierStokes.Nonuniqueness.Exact.EigenResidual

variable {Mβ Mθ : ℕ} {t : TrigPoly2 Mβ Mθ ℝ} {e₀ eπ : Bool}

/-- **The value at a node of the period from the value at its row.** A table with the parities
`e₀` about `β = 0` and `eπ` about `β = π/2` takes at the node `i π / (2 NB)`, `i < 4 NB`, its
value at the row `nodeRow NB i`, with the sign `nodeSign e₀ eπ (nodePattern NB i)`. For every
`NB > 0`. -/
theorem eval_node_eq (h₀ : ParityAtβ 0 e₀ t) (hπ : ParityAtβ (Real.pi / 2) eπ t) {NB : ℕ}
    (hNB : 0 < NB) {i : ℕ} (hi : i < 2 * (2 * NB)) (θ : ℝ) :
    t.eval (i * Real.pi / ((2 * NB : ℕ) : ℝ)) θ =
      nodeSign e₀ eπ (nodePattern NB i) *
        t.eval ((nodeRow NB i : ℕ) * Real.pi / ((2 * NB : ℕ) : ℝ)) θ := by
  have hD : (((2 * NB : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNB' : (NB : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNB.ne'
  have hDD : (((2 * NB : ℕ) : ℝ)) = 2 * (NB : ℝ) := by push_cast; ring
  by_cases h1 : i ≤ NB
  · simp [nodeRow, nodePattern, h1, nodeSign]
  by_cases h2 : i ≤ 2 * NB
  · have hr : nodeRow NB i = 2 * NB - i := by simp [nodeRow, h1, h2]
    have hp : nodePattern NB i = 2 := by simp [nodePattern, h1, h2]
    have ha : (i : ℝ) * Real.pi / ((2 * NB : ℕ) : ℝ) =
        Real.pi - ((2 * NB - i : ℕ) : ℝ) * Real.pi / ((2 * NB : ℕ) : ℝ) := by
      rw [Nat.cast_sub h2, hDD]
      field_simp
      ring
    rw [hr, hp, ha, eval_pi_sub_of_parity hπ]
    rfl
  by_cases h3 : i ≤ 3 * NB
  · have hr : nodeRow NB i = i - 2 * NB := by simp [nodeRow, h1, h2, h3]
    have hp : nodePattern NB i = 3 := by simp [nodePattern, h1, h2, h3]
    have ha : (i : ℝ) * Real.pi / ((2 * NB : ℕ) : ℝ) =
        Real.pi + ((i - 2 * NB : ℕ) : ℝ) * Real.pi / ((2 * NB : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), hDD]
      field_simp
      ring
    rw [hr, hp, ha, eval_pi_add_of_parity h₀ hπ, ← mul_assoc]
    rfl
  · have hr : nodeRow NB i = 4 * NB - i := by simp [nodeRow, h1, h2, h3]
    have hp : nodePattern NB i = 1 := by simp [nodePattern, h1, h2, h3]
    have ha : (i : ℝ) * Real.pi / ((2 * NB : ℕ) : ℝ) =
        2 * Real.pi - ((4 * NB - i : ℕ) : ℝ) * Real.pi / ((2 * NB : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), hDD]
      push_cast
      field_simp
      ring
    rw [hr, hp, ha, eval_two_pi_sub_of_parity h₀ hπ, ← mul_assoc, ← mul_assoc]
    simp only [nodeSign]
    ring

end PDE.Analysis.TrigPoly2

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open CAS.Numerics CAS.Analysis Finset PDE.Analysis PDE.Analysis.TrigPoly2
open NavierStokes.SpectralProfile NavierStokes.SpectralProfile.Eigenpair
open NavierStokes.Nonuniqueness.FiniteRank (OddCoefficients)
open scoped RealInnerProductSpace

/-! ### The error of a sign combination from the errors of the node variables -/

/-- Component `c` of the combination `±a ± p + b` at the values `y` of the node variables, at
the scale `22` and the stored eigenvalue. -/
noncomputable def comboFormula (na np : Bool) (y : ℕ → ℝ) : Fin 3 → ℝ :=
  ![cond na (-1) 1 * firstFormula0 (1 / 22) (1 / 484) (-4077108353970909 / 2 ^ 55) y +
      cond np (-1) 1 * pressureFormula0 (1 / 22) (1 / 484) (-4077108353970909 / 2 ^ 55) y +
      laterFormula0 (1 / 22) (1 / 484) (-4077108353970909 / 2 ^ 55) y,
    cond na (-1) 1 * firstFormula1 (1 / 22) (1 / 484) (-4077108353970909 / 2 ^ 55) y +
      cond np (-1) 1 * pressureFormula1 (1 / 22) (1 / 484) (-4077108353970909 / 2 ^ 55) y +
      laterFormula1 (1 / 22) (1 / 484) (-4077108353970909 / 2 ^ 55) y,
    cond na (-1) 1 * firstFormula2 (1 / 22) (1 / 484) (-4077108353970909 / 2 ^ 55) y +
      laterFormula2 (1 / 22) (1 / 484) (-4077108353970909 / 2 ^ 55) y]

/-- The squares of the row check are the squares of the components of `comboFormula`. -/
theorem comboSquares_eq_sum (na np : Bool) (y : ℕ → ℝ) :
    comboSquares na np y = ∑ c, comboFormula na np y c ^ 2 := by
  rw [Fin.sum_univ_three]
  rfl

/-- Component `c` of the weighted velocity `±w v₀ + w v₁` at the values `y`. -/
noncomputable def massFormula (neg : Bool) (y : ℕ → ℝ) : Fin 3 → ℝ :=
  ![y 0 * (cond neg (-1) 1 * (y 48 * y 3) + y 37),
    y 0 * (cond neg (-1) 1 * (y 49 * y 2) + y 38), y 0 * y 39]

/-- The squares of the mass in the row check are the squares of `massFormula`. -/
theorem massSquares_eq_sum (neg : Bool) (y : ℕ → ℝ) :
    massSquares neg y = ∑ c, massFormula neg y c ^ 2 := by
  rw [Fin.sum_univ_three]
  rfl

/-- The perturbation bounds of the three components of a combination: the sums of the bounds
of its parts. -/
noncomputable def comboErr (X e : ℕ → ℝ) : Fin 3 → ℝ :=
  ![pairPolyErr firstMonomials0 X e + pairPolyErr pressureMonomials0 X e +
      pairPolyErr laterMonomials0 X e,
    pairPolyErr firstMonomials1 X e + pairPolyErr pressureMonomials1 X e +
      pairPolyErr laterMonomials1 X e,
    pairPolyErr firstMonomials2 X e + pairPolyErr laterMonomials2 X e]

/-- A bound of the difference of two numbers scaled by `K > 0` is `K` times a bound of their
difference. -/
private theorem abs_sub_le_of_scaled {K a a' err : ℝ} (hK : 0 < K)
    (h : |K * a - K * a'| ≤ err) : |a - a'| ≤ err / K := by
  rw [← mul_sub, abs_mul, abs_of_pos hK] at h
  rw [le_div_iff₀ hK]
  linarith [mul_comm K |a - a'|]

/-- A sign in front of two numbers does not change the size of their difference. -/
private theorem abs_cond_mul_sub (n : Bool) (u u' : ℝ) :
    |cond n (-1) 1 * u - cond n (-1) 1 * u'| = |u - u'| := by
  rw [← mul_sub, abs_mul]
  cases n <;> simp

-- The units of the node formula and of the row sums are powers of two with exponents above 256,
-- the default limit up to which a power of natural numbers is evaluated during elaboration.
set_option exponentiation.threshold 1024 in
/-- **The error of a sign combination.** If the values `y'` of the 53 node variables are
bounded by `X` and within `e` of the values `y`, and `968 · 2^55 · δ` bounds the three
perturbation bounds, then every component of every sign combination changes by at most `δ`. -/
theorem abs_comboFormula_sub_le (na np : Bool) (y y' X e : ℕ → ℝ)
    (hX : ∀ v < 53, |y' v| ≤ X v) (he : ∀ v < 53, |y v - y' v| ≤ e v) {δ : ℝ}
    (hδ : ∀ c, comboErr X e c ≤ 968 * 2 ^ 55 * δ) (c : Fin 3) :
    |comboFormula na np y c - comboFormula na np y' c| ≤ δ := by
  have hK : (0 : ℝ) < 968 * 2 ^ 55 := by positivity
  have hA0 := abs_sub_le_of_scaled hK (by
    have h := abs_pairPolyValue_sub_le_of_lt firstMonomials0 y y' X e firstMonomials0_vars_lt
      hX he
    rewrite [pairPolyValue_firstMonomials0, pairPolyValue_firstMonomials0] at h
    exact h)
  have hA1 := abs_sub_le_of_scaled hK (by
    have h := abs_pairPolyValue_sub_le_of_lt firstMonomials1 y y' X e firstMonomials1_vars_lt
      hX he
    rewrite [pairPolyValue_firstMonomials1, pairPolyValue_firstMonomials1] at h
    exact h)
  have hA2 := abs_sub_le_of_scaled hK (by
    have h := abs_pairPolyValue_sub_le_of_lt firstMonomials2 y y' X e firstMonomials2_vars_lt
      hX he
    rewrite [pairPolyValue_firstMonomials2, pairPolyValue_firstMonomials2] at h
    exact h)
  have hP0 := abs_sub_le_of_scaled hK (by
    have h := abs_pairPolyValue_sub_le_of_lt pressureMonomials0 y y' X e
      pressureMonomials0_vars_lt hX he
    rewrite [pairPolyValue_pressureMonomials0, pairPolyValue_pressureMonomials0] at h
    exact h)
  have hP1 := abs_sub_le_of_scaled hK (by
    have h := abs_pairPolyValue_sub_le_of_lt pressureMonomials1 y y' X e
      pressureMonomials1_vars_lt hX he
    rewrite [pairPolyValue_pressureMonomials1, pairPolyValue_pressureMonomials1] at h
    exact h)
  have hB0 := abs_sub_le_of_scaled hK (by
    have h := abs_pairPolyValue_sub_le_of_lt laterMonomials0 y y' X e laterMonomials0_vars_lt
      hX he
    rewrite [pairPolyValue_laterMonomials0, pairPolyValue_laterMonomials0] at h
    exact h)
  have hB1 := abs_sub_le_of_scaled hK (by
    have h := abs_pairPolyValue_sub_le_of_lt laterMonomials1 y y' X e laterMonomials1_vars_lt
      hX he
    rewrite [pairPolyValue_laterMonomials1, pairPolyValue_laterMonomials1] at h
    exact h)
  have hB2 := abs_sub_le_of_scaled hK (by
    have h := abs_pairPolyValue_sub_le_of_lt laterMonomials2 y y' X e laterMonomials2_vars_lt
      hX he
    rewrite [pairPolyValue_laterMonomials2, pairPolyValue_laterMonomials2] at h
    exact h)
  have hd0 := hδ 0
  have hd1 := hδ 1
  have hd2 := hδ 2
  simp only [comboErr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons] at hd0 hd1 hd2
  have three : ∀ {u v w u' v' w' : ℝ}, |u + v + w - (u' + v' + w')| ≤
      |u - u'| + |v - v'| + |w - w'| := fun {u v w u' v' w'} ↦ by
    rw [show u + v + w - (u' + v' + w') = (u - u') + (v - v') + (w - w') by ring]
    exact abs_add_three _ _ _
  have two : ∀ {u w u' w' : ℝ}, |u + w - (u' + w')| ≤ |u - u'| + |w - w'| :=
    fun {u w u' w'} ↦ by
      rw [show u + w - (u' + w') = (u - u') + (w - w') by ring]
      exact abs_add_le _ _
  have hdiv : ∀ {s : ℝ}, s ≤ 968 * 2 ^ 55 * δ → s / (968 * 2 ^ 55) ≤ δ := fun {s} hs ↦ by
    rw [div_le_iff₀ hK]
    linarith
  have r0 : |comboFormula na np y 0 - comboFormula na np y' 0| ≤ δ := by
    simp only [comboFormula, Matrix.cons_val_zero]
    refine three.trans ?_
    rw [abs_cond_mul_sub, abs_cond_mul_sub]
    have := hdiv hd0
    rw [add_div, add_div] at this
    linarith
  have r1 : |comboFormula na np y 1 - comboFormula na np y' 1| ≤ δ := by
    simp only [comboFormula, Matrix.cons_val_one]
    refine three.trans ?_
    rw [abs_cond_mul_sub, abs_cond_mul_sub]
    have := hdiv hd1
    rw [add_div, add_div] at this
    linarith
  have r2 : |comboFormula na np y 2 - comboFormula na np y' 2| ≤ δ := by
    simp only [comboFormula, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine two.trans ?_
    rw [abs_cond_mul_sub]
    have := hdiv hd2
    rw [add_div] at this
    linarith
  fin_cases c
  · exact r0
  · exact r1
  · exact r2

/-- A product under a perturbation of its factors: `|ab - a'b'| ≤ e_a (X_b + e_b) + X_a e_b` for
`|a - a'| ≤ e_a`, `|b - b'| ≤ e_b`, `|a'| ≤ X_a`, `|b'| ≤ X_b`. -/
theorem abs_mul_sub_mul_le {a a' b b' ea eb Xa Xb : ℝ} (ha : |a - a'| ≤ ea)
    (hb : |b - b'| ≤ eb) (hXa : |a'| ≤ Xa) (hXb : |b'| ≤ Xb) :
    |a * b - a' * b'| ≤ ea * (Xb + eb) + Xa * eb := by
  have hea : 0 ≤ ea := (abs_nonneg _).trans ha
  have heb : 0 ≤ eb := (abs_nonneg _).trans hb
  have hXa0 : 0 ≤ Xa := (abs_nonneg _).trans hXa
  have hbb : |b| ≤ Xb + eb := by
    have h := abs_add_le b' (b - b')
    rw [add_sub_cancel] at h
    linarith
  rw [show a * b - a' * b' = (a - a') * b + a' * (b - b') by ring]
  calc |(a - a') * b + a' * (b - b')| ≤ |a - a'| * |b| + |a'| * |b - b'| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
    _ ≤ ea * (Xb + eb) + Xa * eb := by gcongr

/-- A signed number plus a number under a perturbation: the sign does not matter. -/
private theorem abs_cond_mul_add_sub_le (n : Bool) {u u' w w' eu ew : ℝ} (hu : |u - u'| ≤ eu)
    (hw : |w - w'| ≤ ew) :
    |(cond n (-1) 1 * u + w) - (cond n (-1) 1 * u' + w')| ≤ eu + ew := by
  rw [show cond n (-1) 1 * u + w - (cond n (-1) 1 * u' + w') =
    (cond n (-1) 1 * u - cond n (-1) 1 * u') + (w - w') by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_cond_mul_sub]
  linarith

/-- The size of a signed number plus a number. -/
private theorem abs_cond_mul_add_le (n : Bool) {u w Xu Xw : ℝ} (hu : |u| ≤ Xu) (hw : |w| ≤ Xw) :
    |cond n (-1) 1 * u + w| ≤ Xu + Xw := by
  refine (abs_add_le _ _).trans ?_
  have h : |cond n (-1) 1 * u| = |u| := by
    cases n <;> simp
  rw [h]
  linarith

/-- The perturbation bounds of the three components of the weighted velocity, from bounds `X`
of the values and `e` of the errors of the node variables `0`, `2`, `3`, `37`, `38`, `39`,
`48`, `49`. -/
noncomputable def massErr (X e : ℕ → ℝ) : Fin 3 → ℝ :=
  ![e 0 * (X 48 * X 3 + X 37 + (e 48 * (X 3 + e 3) + X 48 * e 3 + e 37)) +
      X 0 * (e 48 * (X 3 + e 3) + X 48 * e 3 + e 37),
    e 0 * (X 49 * X 2 + X 38 + (e 49 * (X 2 + e 2) + X 49 * e 2 + e 38)) +
      X 0 * (e 49 * (X 2 + e 2) + X 49 * e 2 + e 38),
    e 0 * (X 39 + e 39) + X 0 * e 39]

/-- **The error of the weighted velocity.** If the values `y'` of the 53 node variables are
bounded by `X` and within `e` of the values `y`, then every component of `±w v₀ + w v₁`
changes by at most `massErr X e`, for both signs. -/
theorem abs_massFormula_sub_le (neg : Bool) (y y' X e : ℕ → ℝ)
    (hX : ∀ v < 53, |y' v| ≤ X v) (he : ∀ v < 53, |y v - y' v| ≤ e v) (c : Fin 3) :
    |massFormula neg y c - massFormula neg y' c| ≤ massErr X e c := by
  have hX0 := hX 0 (by norm_num)
  have he0 := he 0 (by norm_num)
  fin_cases c
  · change |y 0 * (cond neg (-1) 1 * (y 48 * y 3) + y 37) -
        y' 0 * (cond neg (-1) 1 * (y' 48 * y' 3) + y' 37)| ≤
      e 0 * (X 48 * X 3 + X 37 + (e 48 * (X 3 + e 3) + X 48 * e 3 + e 37)) +
        X 0 * (e 48 * (X 3 + e 3) + X 48 * e 3 + e 37)
    have hP := abs_mul_sub_mul_le (he 48 (by norm_num)) (he 3 (by norm_num))
      (hX 48 (by norm_num)) (hX 3 (by norm_num))
    have hP' : |y' 48 * y' 3| ≤ X 48 * X 3 := by
      rw [abs_mul]
      exact mul_le_mul (hX 48 (by norm_num)) (hX 3 (by norm_num)) (abs_nonneg _)
        ((abs_nonneg _).trans (hX 48 (by norm_num)))
    exact abs_mul_sub_mul_le he0 (abs_cond_mul_add_sub_le neg hP (he 37 (by norm_num))) hX0
      (abs_cond_mul_add_le neg hP' (hX 37 (by norm_num)))
  · change |y 0 * (cond neg (-1) 1 * (y 49 * y 2) + y 38) -
        y' 0 * (cond neg (-1) 1 * (y' 49 * y' 2) + y' 38)| ≤
      e 0 * (X 49 * X 2 + X 38 + (e 49 * (X 2 + e 2) + X 49 * e 2 + e 38)) +
        X 0 * (e 49 * (X 2 + e 2) + X 49 * e 2 + e 38)
    have hP := abs_mul_sub_mul_le (he 49 (by norm_num)) (he 2 (by norm_num))
      (hX 49 (by norm_num)) (hX 2 (by norm_num))
    have hP' : |y' 49 * y' 2| ≤ X 49 * X 2 := by
      rw [abs_mul]
      exact mul_le_mul (hX 49 (by norm_num)) (hX 2 (by norm_num)) (abs_nonneg _)
        ((abs_nonneg _).trans (hX 49 (by norm_num)))
    exact abs_mul_sub_mul_le he0 (abs_cond_mul_add_sub_le neg hP (he 38 (by norm_num))) hX0
      (abs_cond_mul_add_le neg hP' (hX 38 (by norm_num)))
  · change |y 0 * y 39 - y' 0 * y' 39| ≤ e 0 * (X 39 + e 39) + X 0 * e 39
    exact abs_mul_sub_mul_le he0 (he 39 (by norm_num)) hX0 (hX 39 (by norm_num))

/-! ### The residual table and the weighted velocity at the nodes of the period -/

variable {M L N K Nβ Nθ : ℕ} (B : Eigenpair.CandidateCoefficients M L)
  (A : SpectralProfile.CandidateCoefficients N K)

/-- **The residual table at a node of the period.** For a stored odd field, a profile and
every `NB > 0`, at the node `i π / (2 NB)`, `i < 4 NB`, component `c` of the residual table is
`±a ± p + b` at the row of the node: `a` the velocity part of column 0, `p` minus the pressure
gradient, `b` the part of the later columns, with the signs of the place of the node. -/
theorem eval_rawResidualTrig_node (lam : ℝ) (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ)
    (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) {NB : ℕ} (hNB : 0 < NB) {i : ℕ} (hi : i < 2 * (2 * NB))
    (θ : ℝ) (c : Fin 3) :
    (B.rawResidualTrig A lam c : TrigPoly2 Nβ Nθ ℝ).eval
        (i * Real.pi / ((2 * NB : ℕ) : ℝ)) θ =
      cond (comboNegA (nodePattern NB i)) (-1) 1 *
          (B.firstColumn.residualTrig A lam 0 c : TrigPoly2 Nβ Nθ ℝ).eval
            ((nodeRow NB i : ℕ) * Real.pi / ((2 * NB : ℕ) : ℝ)) θ +
        cond (comboNegP (nodePattern NB i)) (-1) 1 *
          -(B.firstColumn.pressureGradientTrig c : TrigPoly2 Nβ Nθ ℝ).eval
            ((nodeRow NB i : ℕ) * Real.pi / ((2 * NB : ℕ) : ℝ)) θ +
        (B.laterResidualTrig A lam c : TrigPoly2 Nβ Nθ ℝ).eval
          ((nodeRow NB i : ℕ) * Real.pi / ((2 * NB : ℕ) : ℝ)) θ := by
  have hq := nodePattern_lt NB i
  have hp := B.firstColumn.pressureGradientTrig_parity (Nβ := Nβ) (Nθ := Nθ) h₂ (by omega) c
  rw [CandidateCoefficients.rawResidualTrig, eval_add, B.firstColumn.eval_residualTrig_eq,
    eval_node_eq (B.firstColumn.residualTrig_parityAtβ_zero A lam 0 h₁ h₂ c)
      (B.firstColumn.residualTrig_zero_parityAtβ_pi_div_two A lam h₁ h₂ c) hNB hi,
    eval_node_eq hp.1 hp.2.1 hNB hi,
    eval_node_eq (B.laterResidualTrig_parityAtβ_zero A h₁ h₂ lam c)
      (B.laterResidualTrig_parityAtβ_pi_div_two A h₁ h₂ lam c) hNB hi,
    nodeSign_false_true hq, nodeSign_false_false hq, nodeSign_true_true hq]
  ring

/-- The weighted velocity of the later columns is even about `β = 0`. -/
theorem laterWeighted_parityAtβ_zero (k : Fin 3) :
    ParityAtβ 0 true ((sinβ.mul (divCosβ (B.laterVelocityTrig k))).resize :
      TrigPoly2 (2 * M + 3) (2 * L) ℝ) := by
  have hD := ParityAtβ.divCosβ_zero (B.laterVelocityTrig_coeff_of_even k)
    (B.laterVelocityTrig_parityAtβ_zero k)
  trig_parity

/-- The weighted velocity of the later columns is even about `β = π/2`. -/
theorem laterWeighted_parityAtβ_pi_div_two (k : Fin 3) :
    ParityAtβ (Real.pi / 2) true ((sinβ.mul (divCosβ (B.laterVelocityTrig k))).resize :
      TrigPoly2 (2 * M + 3) (2 * L) ℝ) := by
  have hD := ParityAtβ.divCosβ_pi_div_two (B.laterVelocityTrig_coeff_of_even k)
    (B.laterVelocityTrig_parityAtβ_pi_div_two k)
  trig_parity

/-- **The weighted velocity at a node of the period.** At the node `i π / (2 NB)`,
`i < 4 NB`, component `c` of the weighted velocity is `±w v₀ + w v₁` at the row of the node,
with the sign of the part `a`. For every stored odd field and `NB > 0`. -/
theorem eval_weightedVelocityTrig_node {NB : ℕ} (hNB : 0 < NB) {i : ℕ}
    (hi : i < 2 * (2 * NB)) (θ : ℝ) (c : Fin 3) :
    (B.weightedVelocityTrig c).eval (i * Real.pi / ((2 * NB : ℕ) : ℝ)) θ =
      cond (comboNegA (nodePattern NB i)) (-1) 1 *
          (B.firstColumn.weightedVelocityTrig c).eval
            ((nodeRow NB i : ℕ) * Real.pi / ((2 * NB : ℕ) : ℝ)) θ +
        ((sinβ.mul (divCosβ (B.laterVelocityTrig c))).resize :
          TrigPoly2 (2 * M + 3) (2 * L) ℝ).eval
            ((nodeRow NB i : ℕ) * Real.pi / ((2 * NB : ℕ) : ℝ)) θ := by
  have hq := nodePattern_lt NB i
  rw [CandidateCoefficients.weightedVelocityTrig, eval_add,
    eval_node_eq (B.firstColumn.weightedVelocityTrig_parityAtβ_zero c)
      (B.firstColumn.weightedVelocityTrig_parityAtβ_pi_div_two c) hNB hi,
    eval_node_eq (laterWeighted_parityAtβ_zero B c) (laterWeighted_parityAtβ_pi_div_two B c)
      hNB hi,
    nodeSign_false_true hq, nodeSign_true_true hq, one_mul]

/-! ### The two inequalities -/

/-- **The energy of the residual from row bounds.** For a stored odd field `B` and a profile
`A` of one positive scale `s`, every `λ`, a rule with `4 NB` nodes in `β` and `P` panels in
`θ` that is exact for the residual table, program values `F j q m c` within `δ` of the exact
combination of the place `q` at the row `j` and the node `m`, enclosures `[sLo j q, sHi j q]`
of the row sums of the program values, upper bounds `whi i` of the weights, and every `κ > 0`:
`∫ |L_A v - λ v - ∇q|² ≤ 4π s³ Q`, where `Q` bounds the sum of the upper products. -/
theorem integral_inner_rawResidual_le_of_rows (hs : 0 < B.scale) (hA : A.scale = B.scale)
    (lam : ℝ) (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ) (h₂ : 2 * K + 2 * L + 1 ≤ Nθ)
    {NB P : ℕ} (hNB : 0 < NB) (hN : Nβ + Nβ < 2 * NB) (hP : 0 < P) (hNP : (Nθ + Nθ) / 2 ≤ P)
    (F : ℕ → ℕ → ℕ → Fin 3 → ℝ) {δ : ℝ} {κ : ℕ → ℝ} (hδ : 0 ≤ δ) (hκ : ∀ q, 0 < κ q)
    (hnode : ∀ j ≤ NB, ∀ q < 4, ∀ m < P + 1, ∀ c : Fin 3,
      |(cond (comboNegA q) (-1) 1 *
            (B.firstColumn.residualTrig A lam 0 c : TrigPoly2 Nβ Nθ ℝ).eval
              ((j : ℕ) * Real.pi / ((2 * NB : ℕ) : ℝ)) (m * Real.pi / (2 * P)) +
          cond (comboNegP q) (-1) 1 *
            -(B.firstColumn.pressureGradientTrig c : TrigPoly2 Nβ Nθ ℝ).eval
              ((j : ℕ) * Real.pi / ((2 * NB : ℕ) : ℝ)) (m * Real.pi / (2 * P)) +
          (B.laterResidualTrig A lam c : TrigPoly2 Nβ Nθ ℝ).eval
            ((j : ℕ) * Real.pi / ((2 * NB : ℕ) : ℝ)) (m * Real.pi / (2 * P))) -
        F j q m c| ≤ δ)
    {sLo sHi : ℕ → ℕ → ℝ}
    (hrow : ∀ j ≤ NB, ∀ q < 4,
      sLo j q ≤ ∑ m : Fin (P + 1), quarterSinWeight P m * ∑ c, F j q m c ^ 2 ∧
        ∑ m : Fin (P + 1), quarterSinWeight P m * ∑ c, F j q m c ^ 2 ≤ sHi j q)
    {whi : ℕ → ℝ} (hW : ∀ i < 2 * (2 * NB), quarterPeriodWeight (2 * NB) i ≤ whi i) {Q : ℝ}
    (hQ : ∑ i ∈ range (2 * (2 * NB)), upperProd (whi i)
        ((sLo (nodeRow NB i) (nodePattern NB i) -
            (1 + 1 / κ (nodePattern NB i)) * (3 * δ ^ 2)) / (1 + κ (nodePattern NB i)))
        ((1 + κ (nodePattern NB i)) * sHi (nodeRow NB i) (nodePattern NB i) +
          (1 + 1 / κ (nodePattern NB i)) * (3 * δ ^ 2)) ≤ Q) :
    ∫ x, ⟪B.rawResidual A lam x, B.rawResidual A lam x⟫ ≤ 4 * Real.pi * B.scale ^ 3 * Q := by
  rw [B.integral_inner_rawResidual_eq_periodRule A hs hA lam h₁ h₂ hN hP hNP]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hQ) (by positivity)
  refine nodeSum_le_upper hP
    (g := fun i m ↦ ∑ k, (B.rawResidualTrig A lam k : TrigPoly2 Nβ Nθ ℝ).eval
        (i * Real.pi / ((2 * NB : ℕ) : ℝ)) (m * Real.pi / (2 * P)) *
      (B.rawResidualTrig A lam k : TrigPoly2 Nβ Nθ ℝ).eval
        (i * Real.pi / ((2 * NB : ℕ) : ℝ)) (m * Real.pi / (2 * P)))
    (fun i m ↦ sum_nonneg fun k _ ↦ mul_self_nonneg _) hW fun i hi ↦ ?_
  have hj := nodeRow_le hi
  have hq := nodePattern_lt NB i
  have hval : ∀ m < P + 1, ∀ c : Fin 3,
      |(B.rawResidualTrig A lam c : TrigPoly2 Nβ Nθ ℝ).eval
          (i * Real.pi / ((2 * NB : ℕ) : ℝ)) (m * Real.pi / (2 * P)) -
        F (nodeRow NB i) (nodePattern NB i) m c| ≤ δ := fun m hm c ↦ by
    rw [eval_rawResidualTrig_node B A lam h₁ h₂ hNB hi]
    exact hnode _ hj _ hq m hm c
  have h := rowSum_mem_of_abs_sub_le hP hδ (hκ (nodePattern NB i))
    (F := fun m c ↦ (B.rawResidualTrig A lam c : TrigPoly2 Nβ Nθ ℝ).eval
      (i * Real.pi / ((2 * NB : ℕ) : ℝ)) (m * Real.pi / (2 * P)))
    (G := fun m c ↦ F (nodeRow NB i) (nodePattern NB i) m c) hval (hrow _ hj _ hq)
  simpa only [pow_two] using h

/-- **The mass from row bounds.** For a stored odd field `B` of positive scale `s`, a rule with
`4 NB` nodes in `β` and `P` panels in `θ` that is exact for the weighted velocity, program
values `G j q m c` within `δ` of `±w v₀ + w v₁` at the row `j` and the node `m`, with the sign
of the place `q`, enclosures `[sLo j q, sHi j q]` of their row sums, lower bounds `wlo i` of the
weights and every `κ > 0`: `4π s³ Q ≤ ∫ |v|²`, where `Q` is below the sum of the lower
products. -/
theorem le_integral_inner_cartesianVelocity_of_rows (hs : 0 < B.scale) {NB P : ℕ}
    (hNB : 0 < NB) (hN : 2 * M + 3 + (2 * M + 3) < 2 * NB) (hP : 0 < P)
    (hLP : (2 * L + 2 * L) / 2 ≤ P) (G : ℕ → ℕ → ℕ → Fin 3 → ℝ) {δ : ℝ} {κ : ℕ → ℝ}
    (hδ : 0 ≤ δ)
    (hκ : ∀ q, 0 < κ q)
    (hnode : ∀ j ≤ NB, ∀ q < 4, ∀ m < P + 1, ∀ c : Fin 3,
      |(cond (comboNegA q) (-1) 1 * (B.firstColumn.weightedVelocityTrig c).eval
            ((j : ℕ) * Real.pi / ((2 * NB : ℕ) : ℝ)) (m * Real.pi / (2 * P)) +
          ((sinβ.mul (divCosβ (B.laterVelocityTrig c))).resize :
            TrigPoly2 (2 * M + 3) (2 * L) ℝ).eval
              ((j : ℕ) * Real.pi / ((2 * NB : ℕ) : ℝ)) (m * Real.pi / (2 * P))) -
        G j q m c| ≤ δ)
    {sLo sHi : ℕ → ℕ → ℝ}
    (hrow : ∀ j ≤ NB, ∀ q < 4,
      sLo j q ≤ ∑ m : Fin (P + 1), quarterSinWeight P m * ∑ c, G j q m c ^ 2 ∧
        ∑ m : Fin (P + 1), quarterSinWeight P m * ∑ c, G j q m c ^ 2 ≤ sHi j q)
    {wlo : ℕ → ℝ} (hW : ∀ i < 2 * (2 * NB), wlo i ≤ quarterPeriodWeight (2 * NB) i) {Q : ℝ}
    (hQ : Q ≤ ∑ i ∈ range (2 * (2 * NB)), lowerProd (wlo i)
        ((sLo (nodeRow NB i) (nodePattern NB i) -
            (1 + 1 / κ (nodePattern NB i)) * (3 * δ ^ 2)) / (1 + κ (nodePattern NB i)))
        ((1 + κ (nodePattern NB i)) * sHi (nodeRow NB i) (nodePattern NB i) +
          (1 + 1 / κ (nodePattern NB i)) * (3 * δ ^ 2))) :
    4 * Real.pi * B.scale ^ 3 * Q ≤ ∫ x, ⟪B.cartesianVelocity x, B.cartesianVelocity x⟫ := by
  rw [B.integral_inner_cartesianVelocity_eq_periodRule hs hN hP hLP]
  refine mul_le_mul_of_nonneg_left (le_trans hQ ?_) (by positivity)
  refine nodeSum_ge_lower hP
    (g := fun i m ↦ ∑ k, (B.weightedVelocityTrig k).eval
        (i * Real.pi / ((2 * NB : ℕ) : ℝ)) (m * Real.pi / (2 * P)) *
      (B.weightedVelocityTrig k).eval
        (i * Real.pi / ((2 * NB : ℕ) : ℝ)) (m * Real.pi / (2 * P)))
    (fun i m ↦ sum_nonneg fun k _ ↦ mul_self_nonneg _) hW fun i hi ↦ ?_
  have hj := nodeRow_le hi
  have hq := nodePattern_lt NB i
  have hval : ∀ m < P + 1, ∀ c : Fin 3,
      |(B.weightedVelocityTrig c).eval
          (i * Real.pi / ((2 * NB : ℕ) : ℝ)) (m * Real.pi / (2 * P)) -
        G (nodeRow NB i) (nodePattern NB i) m c| ≤ δ := fun m hm c ↦ by
    rw [eval_weightedVelocityTrig_node B hNB hi]
    exact hnode _ hj _ hq m hm c
  have h := rowSum_mem_of_abs_sub_le hP hδ (hκ (nodePattern NB i))
    (F := fun m c ↦ (B.weightedVelocityTrig c).eval
      (i * Real.pi / ((2 * NB : ℕ) : ℝ)) (m * Real.pi / (2 * P)))
    (G := fun m c ↦ G (nodeRow NB i) (nodePattern NB i) m c) hval (hrow _ hj _ hq)
  simpa only [pow_two] using h

end NavierStokes.Nonuniqueness.Exact.EigenResidual
