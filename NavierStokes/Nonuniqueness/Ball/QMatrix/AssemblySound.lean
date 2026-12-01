/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QMatrix.Assembly
public import CAS.Numerics.PackedAppend

/-!
# The block accumulators as sums

`blockStep` adds `(cb - 2 ^ 140) P` to the positive and `(2 ^ 140 - cb) P` to the negative
accumulator (one of the two truncated differences vanishes), so the accumulators of a block are
sums over the nodes of the terms `nodeTerms` of each node (`blockAccUpTo_eq`). The augmented
factor windows are packed rows of the node-row slots followed by `1` (`augWindow_eq`), the spread
column windows their slots at stride `S` (`spread_augWindow_eq`), and each product a packed row of
all products of row and column factors (`nodeProduct_eq`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics PDE.Fluid.Stokes.Ball Finset

/-- One signed node contribution splits into positive and negative natural accumulators at bias
`2^140`; exactly one of the two truncated coefficient differences can contribute. -/
theorem blockStep_eq (cb P u v : ℕ) :
    blockStep cb P (u, v) = (u + (cb - 2 ^ 140) * P, v + (2 ^ 140 - cb) * P) := by
  unfold blockStep
  by_cases hc : 2 ^ 140 ≤ cb
  · rw [show Nat.ble (2 ^ 140) cb = true from Nat.ble_eq.mpr hc, Bool.cond_true]
    simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, show 2 ^ 140 - cb = 0 by omega, zero_mul,
      add_zero]
  · rw [show Nat.ble (2 ^ 140) cb = false from
      Bool.eq_false_iff.mpr fun h ↦ hc (Nat.ble_eq.mp h), Bool.cond_false]
    simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, show cb - 2 ^ 140 = 0 by omega, zero_mul,
      add_zero]

/-- The node weights and augmented products of the frame slot pairs of a node. -/
def nodeTerms (kA kB : ModeKind) (t : List (ℕ × ℕ)) (g m : Fin 6 → ℕ) (A₀ A₁ B₀ B₁ : ℕ) :
    List (ℕ × ℕ) :=
  match kA, kB with
  | .meridional, .meridional =>
    [(cNodeFast (pairAt t 0).1 (pairAt t 0).2 (g 0) (m 0), Nat.mul A₀ B₀),
      (cNodeFast (pairAt t 1).1 (pairAt t 1).2 (g 1) (m 1), Nat.mul A₀ B₁),
      (cNodeFast (pairAt t 2).1 (pairAt t 2).2 (g 1) (m 1), Nat.mul A₁ B₀),
      (cNodeFast (pairAt t 3).1 (pairAt t 3).2 (g 3) (m 3), Nat.mul A₁ B₁)]
  | .meridional, .azimuthal =>
    [(cNodeFast (pairAt t 0).1 (pairAt t 0).2 (g 2) (m 2), Nat.mul A₀ B₀),
      (cNodeFast (pairAt t 1).1 (pairAt t 1).2 (g 4) (m 4), Nat.mul A₁ B₀)]
  | .azimuthal, .meridional =>
    [(cNodeFast (pairAt t 0).1 (pairAt t 0).2 (g 2) (m 2), Nat.mul A₀ B₀),
      (cNodeFast (pairAt t 1).1 (pairAt t 1).2 (g 4) (m 4), Nat.mul A₀ B₁)]
  | .azimuthal, .azimuthal =>
    [(cNodeFast (pairAt t 0).1 (pairAt t 0).2 (g 5) (m 5), Nat.mul A₀ B₀)]

/-- The positive part `∑ (cb - 2 ^ 140) P` of a list of terms. -/
def posPart : List (ℕ × ℕ) → ℕ
  | [] => 0
  | x :: xs => (x.1 - 2 ^ 140) * x.2 + posPart xs

/-- The negative part `∑ (2 ^ 140 - cb) P` of a list of terms. -/
def negPart : List (ℕ × ℕ) → ℕ
  | [] => 0
  | x :: xs => (2 ^ 140 - x.1) * x.2 + negPart xs

/-- A node updates the two accumulators by the positive and negative sums of its frame-slot-pair
contributions, independently of the two mode kinds. -/
theorem blockNode_eq (kA kB : ModeKind) (t : List (ℕ × ℕ)) (g m : Fin 6 → ℕ)
    (A₀ A₁ B₀ B₁ u v : ℕ) :
    blockNode kA kB t g m A₀ A₁ B₀ B₁ (u, v) =
      (u + posPart (nodeTerms kA kB t g m A₀ A₁ B₀ B₁),
        v + negPart (nodeTerms kA kB t g m A₀ A₁ B₀ B₁)) := by
  cases kA <;> cases kB <;> unfold blockNode nodeTerms <;> simp only [posPart, negPart]
  · generalize cNodeFast (pairAt t 0).1 (pairAt t 0).2 (g 0) (m 0) = c₀
    generalize cNodeFast (pairAt t 1).1 (pairAt t 1).2 (g 1) (m 1) = c₁
    generalize cNodeFast (pairAt t 2).1 (pairAt t 2).2 (g 1) (m 1) = c₂
    generalize cNodeFast (pairAt t 3).1 (pairAt t 3).2 (g 3) (m 3) = c₃
    generalize Nat.mul A₀ B₀ = P₀
    generalize Nat.mul A₀ B₁ = P₁
    generalize Nat.mul A₁ B₀ = P₂
    generalize Nat.mul A₁ B₁ = P₃
    rw [blockStep_eq, blockStep_eq, blockStep_eq, blockStep_eq, Prod.mk.injEq]
    constructor <;> omega
  · generalize cNodeFast (pairAt t 0).1 (pairAt t 0).2 (g 2) (m 2) = c₀
    generalize cNodeFast (pairAt t 1).1 (pairAt t 1).2 (g 4) (m 4) = c₁
    generalize Nat.mul A₀ B₀ = P₀
    generalize Nat.mul A₁ B₀ = P₁
    rw [blockStep_eq, blockStep_eq, Prod.mk.injEq]
    constructor <;> omega
  · generalize cNodeFast (pairAt t 0).1 (pairAt t 0).2 (g 2) (m 2) = c₀
    generalize cNodeFast (pairAt t 1).1 (pairAt t 1).2 (g 4) (m 4) = c₁
    generalize Nat.mul A₀ B₀ = P₀
    generalize Nat.mul A₀ B₁ = P₁
    rw [blockStep_eq, blockStep_eq, Prod.mk.injEq]
    constructor <;> omega
  · generalize cNodeFast (pairAt t 0).1 (pairAt t 0).2 (g 5) (m 5) = c₀
    generalize Nat.mul A₀ B₀ = P₀
    rw [blockStep_eq, Prod.mk.injEq]
    constructor <;> omega

/-- The terms of node `k` of a block. -/
def blockTerms (S : ℕ) (nodeRow : ℕ → ℕ → ℕ → ℕ) (G G' : ModeGroup) (t : List (ℕ × ℕ))
    (k : ℕ) : List (ℕ × ℕ) :=
  nodeTerms G.kind G'.kind t (gAt k) (fun e ↦ cNodeBias (gAt k e))
    (augWindow (nodeRow 0 (k / 32) (k % 32)) G.start G.size)
    (augWindow (nodeRow 1 (k / 32) (k % 32)) G.start G.size)
    (spreadSlots 210 S (G'.size + 1) (augWindow (nodeRow 0 (k / 32) (k % 32)) G'.start G'.size))
    (spreadSlots 210 S (G'.size + 1) (augWindow (nodeRow 1 (k / 32) (k % 32)) G'.start G'.size))

/-- The block recursion over the first `m` nodes is exactly the pair of positive and negative
contribution sums, including the empty sum at `m = 0`. -/
theorem blockAccUpTo_eq (S : ℕ) (nodeRow : ℕ → ℕ → ℕ → ℕ) (G G' : ModeGroup)
    (t : List (ℕ × ℕ)) (m : ℕ) :
    blockAccUpTo S nodeRow G G' t m =
      (∑ k ∈ range m, posPart (blockTerms S nodeRow G G' t k),
        ∑ k ∈ range m, negPart (blockTerms S nodeRow G G' t k)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hs : blockAccUpTo S nodeRow G G' t (m + 1) =
        blockNode G.kind G'.kind t (gAt m) (fun e ↦ cNodeBias (gAt m e))
          (augWindow (nodeRow 0 (m / 32) (m % 32)) G.start G.size)
          (augWindow (nodeRow 1 (m / 32) (m % 32)) G.start G.size)
          (spreadSlots 210 S (G'.size + 1)
            (augWindow (nodeRow 0 (m / 32) (m % 32)) G'.start G'.size))
          (spreadSlots 210 S (G'.size + 1)
            (augWindow (nodeRow 1 (m / 32) (m % 32)) G'.start G'.size))
          (blockAccUpTo S nodeRow G G' t m) := rfl
    rw [hs, ih, blockNode_eq, sum_range_succ, sum_range_succ]
    rfl

/-! ### Frame slot pairs -/

/-- The number of frame slot pairs of a block of kinds `kA`, `kB`. -/
def fpCount : ModeKind → ModeKind → ℕ
  | .meridional, .meridional => 4
  | .meridional, .azimuthal => 2
  | .azimuthal, .meridional => 2
  | .azimuthal, .azimuthal => 1

/-- The row component of frame slot pair `j`. -/
def fpRow (kA kB : ModeKind) (j : ℕ) : ℕ :=
  match kA, kB with
  | .meridional, .meridional => if j < 2 then 0 else 1
  | .meridional, .azimuthal => j
  | _, _ => 0

/-- The column component of frame slot pair `j`. -/
def fpCol (kA kB : ModeKind) (j : ℕ) : ℕ :=
  match kA, kB with
  | .meridional, .meridional => j % 2
  | .azimuthal, .meridional => j
  | _, _ => 0

/-- The stored compensation entry of frame slot pair `j`. -/
def fpEntry (kA kB : ModeKind) (j : ℕ) : Fin 6 :=
  match kA, kB with
  | .meridional, .meridional => if j = 0 then 0 else if j = 3 then 3 else 1
  | .meridional, .azimuthal => if j = 0 then 2 else 4
  | .azimuthal, .meridional => if j = 0 then 2 else 4
  | .azimuthal, .azimuthal => 5

/-- `X₀` for component `0`, `X₁` otherwise. -/
def selComp (c X₀ X₁ : ℕ) : ℕ := if c = 0 then X₀ else X₁

/-- The node weight of frame slot pair `j`. -/
def fpWeight (kA kB : ModeKind) (t : List (ℕ × ℕ)) (g m : Fin 6 → ℕ) (j : ℕ) : ℕ :=
  cNodeFast (pairAt t j).1 (pairAt t j).2 (g (fpEntry kA kB j)) (m (fpEntry kA kB j))

/-- The positive contribution of a node is the sum over its valid frame pairs of the positive
coefficient part times the selected augmented row and column factors. -/
theorem posPart_nodeTerms (kA kB : ModeKind) (t : List (ℕ × ℕ)) (g m : Fin 6 → ℕ)
    (A₀ A₁ B₀ B₁ : ℕ) :
    posPart (nodeTerms kA kB t g m A₀ A₁ B₀ B₁) =
      ∑ j ∈ range (fpCount kA kB), (fpWeight kA kB t g m j - 2 ^ 140) *
        Nat.mul (selComp (fpRow kA kB j) A₀ A₁) (selComp (fpCol kA kB j) B₀ B₁) := by
  cases kA <;> cases kB <;>
    simp only [nodeTerms, posPart, fpCount, sum_range_succ, sum_range_zero, zero_add, add_zero,
      fpWeight, selComp, fpRow, fpCol, fpEntry, Nat.reduceLT, Nat.reduceMod, Nat.reduceEqDiff,
          add_assoc,
      ↓reduceIte, -Nat.reducePow]

/-- The negative contribution of a node is the sum over its valid frame pairs of the negative
coefficient part times the selected augmented row and column factors. -/
theorem negPart_nodeTerms (kA kB : ModeKind) (t : List (ℕ × ℕ)) (g m : Fin 6 → ℕ)
    (A₀ A₁ B₀ B₁ : ℕ) :
    negPart (nodeTerms kA kB t g m A₀ A₁ B₀ B₁) =
      ∑ j ∈ range (fpCount kA kB), (2 ^ 140 - fpWeight kA kB t g m j) *
        Nat.mul (selComp (fpRow kA kB j) A₀ A₁) (selComp (fpCol kA kB j) B₀ B₁) := by
  cases kA <;> cases kB <;>
    simp only [nodeTerms, negPart, fpCount, sum_range_succ, sum_range_zero, zero_add, add_zero,
      fpWeight, selComp, fpRow, fpCol, fpEntry, Nat.reduceLT, Nat.reduceMod, Nat.reduceEqDiff,
          add_assoc,
      ↓reduceIte, -Nat.reducePow]

/-! ### The products as packed rows -/

/-- The augmented factor `x` of the modes from `b0`: the slot of mode `b0 + x` for `x < n`,
and `1` for `x = n`. -/
def augFactor (row b0 n x : ℕ) : ℕ := if x < n then slot 210 (b0 + x) row else 1

/-- Every augmented radial factor fits a 210-bit slot, including the constant-one fallback beyond
the mode window. -/
theorem augFactor_lt (row b0 n x : ℕ) : augFactor row b0 n x < 2 ^ 210 := by
  unfold augFactor
  split_ifs
  · exact slot_lt _ _ _
  · norm_num

/-- Appending the constant one to a mode window gives the packed augmented factor row; that extra
entry later supplies marginal and total-weight corrections. -/
theorem augWindow_eq (row b0 n : ℕ) :
    augWindow row b0 n = packSlots 210 (n + 1) (augFactor row b0 n) := by
  have hwin : bWindow row b0 n = packSlots 210 n fun x ↦ slot 210 (b0 + x) row := by
    rw [bWindow_eq]
    have hlt : row / 2 ^ (210 * b0) % 2 ^ (210 * n) < 2 ^ (210 * n) :=
      Nat.mod_lt _ (by positivity)
    rw [← packSlots_slot hlt]
    refine packSlots_congr fun x hx ↦ ?_
    rw [slot_mod_two_pow hx, slot_div_two_pow, Nat.add_comm]
  unfold augWindow
  rw [Nat.add_eq, Nat.pow_eq, hwin, packSlots_succ]
  congr 1
  · exact packSlots_congr fun x hx ↦ by simp [augFactor, hx]
  · simp [augFactor]

/-- An augmented window occupies at most its `n + 1` width-210 slots, so spreading it reads no
higher digits. -/
theorem augWindow_lt (row b0 n : ℕ) : augWindow row b0 n < 2 ^ (210 * (n + 1)) := by
  rw [augWindow_eq]
  exact packSlots_lt fun x _ ↦ augFactor_lt _ _ _ _

/-- When the stride exceeds the augmented length, spreading the factor window places the same digits
in slots of width `210*S`. -/
theorem spread_augWindow_eq {S n : ℕ} (hS : n + 1 < S) (row b0 : ℕ) :
    spreadSlots 210 S (n + 1) (augWindow row b0 n) =
      packSlots (210 * S) (n + 1) (augFactor row b0 n) := by
  rw [spreadSlots_eq hS (augWindow_lt row b0 n)]
  refine packSlots_congr fun x hx ↦ ?_
  rw [augWindow_eq, slot_packed_eq (fun x _ ↦ augFactor_lt _ _ _ _), ite_eq_left hx]

/-- The augmented Kronecker product of the factors of the modes `a0, …` of `rowA` and `b0, …` of
`rowB`, as a packed row. -/
theorem nodeProduct_eq {S r s : ℕ} (hr : r + 1 ≤ S) (hs : s + 1 < S) (rowA a0 rowB b0 : ℕ) :
    Nat.mul (augWindow rowA a0 r) (spreadSlots 210 S (s + 1) (augWindow rowB b0 s)) =
      packSlots 210 (S * (s + 1)) fun q ↦
        if q % S < r + 1 then augFactor rowA a0 r (q % S) * augFactor rowB b0 s (q / S) else 0 := by
  rw [Nat.mul_eq, augWindow_eq, spread_augWindow_eq hs, packSlots_mul_spread hr]

/-! ### The pieces of `blockSums` -/

/-- For positive stride, the repeated-one column multiplier is the packed constant-one row at width
`210*S`. -/
theorem onesY_eq (S s : ℕ) (hS : 0 < S) :
    constSlots (210 * S) s 1 = packSlots (210 * S) s fun _ ↦ 1 :=
  constSlots_eq (by omega) _ _

/-- A mask covering `n` width-`w` slots is the packing of the all-ones digit `2^w - 1` in every
slot. -/
theorem slotMask_eq_packSlots (w n : ℕ) :
    slotMask (w * n) = packSlots w n fun _ ↦ 2 ^ w - 1 := by
  rw [packSlots_slotMask, slotMask_eq]

/-- With fitting 210-bit input digits and a spare stride slot, the Kronecker mask keeps the `r`
entry columns in each of the first `s` rows and discards the augmented margins. -/
theorem kron_piece {S r s : ℕ} (hr : r + 1 < S) {F : ℕ → ℕ}
    (hF : ∀ q < S * (s + 1), F q < 2 ^ 210) :
    Nat.land (packSlots 210 (S * (s + 1)) F)
        (Nat.mul (slotMask (210 * r)) (constSlots (210 * S) s 1)) =
      packSlots 210 (S * s) fun q ↦ if q % S < r then F q else 0 := by
  have hmask : Nat.mul (slotMask (210 * r)) (constSlots (210 * S) s 1) =
      packSlots 210 (S * (s + 1)) fun q ↦ if q < S * s ∧ q % S < r then 2 ^ 210 - 1 else 0 := by
    rw [Nat.mul_eq, slotMask_eq_packSlots, onesY_eq S s (by omega),
      packSlots_mul_spread (by omega)]
    rw [packSlots_of_zero (n := S * s) (N := S * (s + 1)) (by nlinarith)
      (fun q h₁ _ ↦ by simp [show ¬ q < S * s by omega])]
    refine packSlots_congr fun q hq ↦ ?_
    simp only [hq, true_and, mul_one]
  rw [hmask, land_packSlots_mask hF]
  rw [packSlots_of_zero (n := S * s) (by nlinarith) (fun q h₁ _ ↦ by
    simp [show ¬ q < S * s by omega])]
  refine packSlots_congr fun q hq ↦ ?_
  simp only [hq, true_and]

/-- The augmented final row contains the row-factor marginals; masking and multiplying by column
ones broadcasts each marginal to every entry row. -/
theorem aSums_piece {S r s : ℕ} (hr : r + 1 < S) {F : ℕ → ℕ}
    (hF : ∀ q < S * (s + 1), F q < 2 ^ 210) :
    Nat.mul (Nat.land (Nat.shiftRight (packSlots 210 (S * (s + 1)) F) (210 * (S * s)))
        (slotMask (210 * r))) (constSlots (210 * S) s 1) =
      packSlots 210 (S * s) fun q ↦ if q % S < r then F (q % S + S * s) else 0 := by
  rw [shiftRight_packSlots _ _ _ _ hF, show S * (s + 1) - S * s = S by rw [Nat.mul_succ]; omega]
  have hF' : ∀ q < S, F (q + S * s) < 2 ^ 210 := fun q hq ↦ hF _ (by rw [Nat.mul_succ]; omega)
  have hmask : slotMask (210 * r) =
      packSlots 210 S fun q ↦ if q < r then 2 ^ 210 - 1 else 0 := by
    rw [slotMask_eq_packSlots, packSlots_of_zero (n := r) (N := S) (by omega)
      (fun q h₁ _ ↦ by simp [show ¬ q < r by omega])]
    exact packSlots_congr fun q hq ↦ by simp [hq]
  rw [hmask, land_packSlots_mask hF', packSlots_of_zero (n := r) (N := S) (by omega)
      (fun q h₁ _ ↦ by simp [show ¬ q < r by omega])]
  rw [Nat.mul_eq, onesY_eq S s (by omega), packSlots_congr (n := r)
      (g := fun q ↦ F (q + S * s)) (fun q hq ↦ by simp [hq]),
    packSlots_mul_spread (by omega)]
  refine packSlots_congr fun q hq ↦ ?_
  split_ifs <;> simp

/-- The augmented final column contains the column-factor marginals; shifting and multiplying by row
ones broadcasts each marginal across the entry columns. -/
theorem bSums_piece {S r s : ℕ} (hr : r + 1 < S) {F : ℕ → ℕ}
    (hF : ∀ q < S * (s + 1), F q < 2 ^ 210) :
    Nat.mul (Nat.shiftRight (Nat.land (packSlots 210 (S * (s + 1)) F)
        (constSlots (210 * S) s (Nat.mul (2 ^ 210 - 1) (2 ^ (210 * r))))) (210 * r))
        (constSlots 210 r 1) =
      packSlots 210 (S * s) fun q ↦ if q % S < r then F (r + S * (q / S)) else 0 := by
  have hS : 0 < S := by omega
  have hcol : constSlots (210 * S) s (Nat.mul (2 ^ 210 - 1) (2 ^ (210 * r))) =
      packSlots 210 (S * (s + 1)) fun q ↦ if q < S * s ∧ q % S = r then 2 ^ 210 - 1 else 0 := by
    have h1 : Nat.mul (2 ^ 210 - 1) (2 ^ (210 * r)) =
        packSlots 210 (r + 1) fun x ↦ if x = r then 2 ^ 210 - 1 else 0 := by
      rw [packSlots_succ, packSlots_of_zero (n := 0) (by omega)
        (fun q _ hq ↦ by simp [show q ≠ r by omega])]
      simp [packSlots_eq_sum, Nat.mul_eq]
    rw [constSlots_eq (by omega), show (packSlots (210 * S) s fun _ ↦
        Nat.mul (2 ^ 210 - 1) (2 ^ (210 * r))) =
        Nat.mul (2 ^ 210 - 1) (2 ^ (210 * r)) * packSlots (210 * S) s (fun _ ↦ 1) by
      rw [mul_packSlots]; simp, h1, packSlots_mul_spread (by omega)]
    rw [packSlots_of_zero (n := S * s) (N := S * (s + 1)) (by nlinarith)
      (fun q h₁ _ ↦ by simp [show ¬ q < S * s by omega])]
    refine packSlots_congr fun q hq ↦ ?_
    by_cases h : q % S = r
    · simp [hq, h]
    · simp only [hq, h, true_and, ↓reduceIte]
      split_ifs <;> simp
  rw [hcol, land_packSlots_mask hF]
  have hF2 : ∀ q < S * (s + 1),
      (if q < S * s ∧ q % S = r then F q else 0) < 2 ^ 210 := fun q hq ↦ by
    split_ifs
    · exact hF q hq
    · positivity
  rw [shiftRight_packSlots _ _ _ _ hF2]
  have hreg : (packSlots 210 (S * (s + 1) - r) fun q ↦
      if q + r < S * s ∧ (q + r) % S = r then F (q + r) else 0) =
      packSlots (210 * S) s fun y ↦ F (S * y + r) := by
    rw [← packSlots_regroup hS]
    rw [packSlots_of_zero (n := S * s) (N := S * (s + 1) - r) (by rw [Nat.mul_succ]; omega)
      (fun q h₁ _ ↦ by simp [show ¬ q + r < S * s by omega])]
    refine packSlots_congr fun q hq ↦ ?_
    have : (q + r) % S = r ↔ q % S = 0 := by
      constructor
      · intro h
        have hq2 : q = S * ((q + r) / S) := by
          have := Nat.mod_add_div (q + r) S
          omega
        rw [hq2, Nat.mul_mod_right]
      · intro h
        rw [Nat.add_mod, h, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    by_cases h : q % S = 0
    · have hq' : q + r < S * s := by
        have := Nat.mod_add_div q S
        have : q / S < s := by
          rw [Nat.div_lt_iff_lt_mul hS]; nlinarith
        nlinarith
      simp only [hq', this.mpr h, and_self, ↓reduceIte, h]
      congr 1
      have := Nat.mod_add_div q S
      omega
    · simp only [h, ↓reduceIte]
      rw [ite_eq_right (by rw [this]; tauto)]
  rw [hreg, Nat.mul_eq, constSlots_eq (by norm_num), mul_comm (packSlots (210 * S) s _) _,
    packSlots_mul_spread (by omega)]
  refine packSlots_congr fun q hq ↦ ?_
  split_ifs <;> simp [Nat.add_comm]

/-- The augmented corner contains the total coefficient weight, and multiplication by the two
one-rows broadcasts it to every genuine block entry. -/
theorem corner_piece {S r s : ℕ} (hr : r + 1 < S) {F : ℕ → ℕ}
    (hF : ∀ q < S * (s + 1), F q < 2 ^ 210) :
    Nat.mul (slot 210 (r + S * s) (packSlots 210 (S * (s + 1)) F))
        (Nat.mul (constSlots 210 r 1) (constSlots (210 * S) s 1)) =
      packSlots 210 (S * s) fun q ↦ if q % S < r then F (r + S * s) else 0 := by
  rw [slot_packed_eq hF, ite_eq_left (by rw [Nat.mul_succ]; omega), constSlots_eq (by norm_num),
    onesY_eq S s (by omega), Nat.mul_eq, Nat.mul_eq, packSlots_mul_spread (by omega),
    mul_packSlots]
  refine packSlots_congr fun q hq ↦ ?_
  split_ifs <;> simp

/-- The positive side of the biased sum of entry `q` from the slot values of the accumulators. -/
def sumsPos (S r s : ℕ) (Fp Fn : ℕ → ℕ) (q : ℕ) : ℕ :=
  Fp q + 2 ^ 61 * Fn (q % S + S * s) + 2 ^ 61 * Fn (r + S * (q / S)) + 2 ^ 122 * Fp (r + S * s)

/-- The negative side of the biased sum of entry `q`. -/
def sumsNeg (S r s : ℕ) (Fp Fn : ℕ → ℕ) (q : ℕ) : ℕ :=
  Fn q + 2 ^ 61 * Fp (q % S + S * s) + 2 ^ 61 * Fp (r + S * (q / S)) + 2 ^ 122 * Fn (r + S * s)

/-- For fitting accumulator digits and nonnegative biased differences, the marginal/corner
correction packs the biased entry sums; unused stride columns retain the bias `2^209`. -/
theorem blockSums_eq {S r s : ℕ} (hr : r + 1 < S) {Fp Fn : ℕ → ℕ}
    (hFp : ∀ q < S * (s + 1), Fp q < 2 ^ 210) (hFn : ∀ q < S * (s + 1), Fn q < 2 ^ 210)
    (hle : ∀ q < S * s, q % S < r → sumsNeg S r s Fp Fn q ≤ sumsPos S r s Fp Fn q + 2 ^ 209) :
    blockSums S r s (packSlots 210 (S * (s + 1)) Fp, packSlots 210 (S * (s + 1)) Fn) =
      packSlots 210 (S * s) fun q ↦
        if q % S < r then sumsPos S r s Fp Fn q + 2 ^ 209 - sumsNeg S r s Fp Fn q else 2 ^ 209 := by
  unfold blockSums
  simp only
  rw [kron_piece hr hFp, kron_piece hr hFn, aSums_piece hr hFp, aSums_piece hr hFn,
    bSums_piece hr hFp, bSums_piece hr hFn, corner_piece hr hFp, corner_piece hr hFn,
    constSlots_eq (by norm_num)]
  simp only [Nat.mul_eq, Nat.add_eq, Nat.sub_eq, mul_packSlots, packSlots_add]
  rw [packSlots_sub fun q hq ↦ by
    split_ifs with h
    · have := hle q hq h
      unfold sumsPos sumsNeg at this
      omega
    · simp]
  refine packSlots_congr fun q hq ↦ ?_
  unfold sumsPos sumsNeg
  split_ifs with h
  · omega
  · simp

/-! ### The accumulators of a block as packed rows -/

/-- The node row of component `c` at node `k`. -/
def nodeRowAt (nodeRow : ℕ → ℕ → ℕ → ℕ) (c k : ℕ) : ℕ := nodeRow c (k / 32) (k % 32)

/-- Slot `q` of the augmented product of frame slot pair `j` at node `k` of a block with stride
`S`. -/
def kronAt (S : ℕ) (nodeRow : ℕ → ℕ → ℕ → ℕ) (G G' : ModeGroup) (k j q : ℕ) : ℕ :=
  if q % S < G.size + 1 then
    augFactor (nodeRowAt nodeRow (fpRow G.kind G'.kind j) k) G.start G.size (q % S) *
      augFactor (nodeRowAt nodeRow (fpCol G.kind G'.kind j) k) G'.start G'.size (q / S)
  else 0

/-- The node weight of frame slot pair `j` at node `k` of a block, plus `2 ^ 140`. -/
def weightAt (G G' : ModeGroup) (t : List (ℕ × ℕ)) (k j : ℕ) : ℕ :=
  fpWeight G.kind G'.kind t (gAt k) (fun e ↦ cNodeBias (gAt k e)) j

/-- Slot `q` of the positive accumulator of a block, as a sum. -/
def accPos (S : ℕ) (nodeRow : ℕ → ℕ → ℕ → ℕ) (G G' : ModeGroup) (t : List (ℕ × ℕ)) (q : ℕ) :
    ℕ :=
  ∑ k ∈ range 768, ∑ j ∈ range (fpCount G.kind G'.kind),
    (weightAt G G' t k j - 2 ^ 140) * kronAt S nodeRow G G' k j q

/-- Slot `q` of the negative accumulator of a block, as a sum. -/
def accNeg (S : ℕ) (nodeRow : ℕ → ℕ → ℕ → ℕ) (G G' : ModeGroup) (t : List (ℕ × ℕ)) (q : ℕ) :
    ℕ :=
  ∑ k ∈ range 768, ∑ j ∈ range (fpCount G.kind G'.kind),
    (2 ^ 140 - weightAt G G' t k j) * kronAt S nodeRow G G' k j q

/-- A valid frame-slot pair always selects one of the two stored radial row components. -/
theorem fpRow_lt (kA kB : ModeKind) {j : ℕ} (hj : j < fpCount kA kB) : fpRow kA kB j < 2 := by
  cases kA <;> cases kB <;> simp only [fpRow, fpCount] at hj ⊢ <;>
    first | omega | (split_ifs <;> omega)

/-- A valid frame-slot pair always selects one of the two stored radial column components. -/
theorem fpCol_lt (kA kB : ModeKind) {j : ℕ} (hj : j < fpCount kA kB) : fpCol kA kB j < 2 := by
  cases kA <;> cases kB <;> simp only [fpCol, fpCount] at hj ⊢ <;> omega

/-- On indices below two, selecting between the stored component values agrees with evaluating the
component function. -/
theorem selComp_eq (F : ℕ → ℕ) {c : ℕ} (hc : c < 2) : selComp c (F 0) (F 1) = F c := by
  unfold selComp
  rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> rfl

/-- Weighted finite sums commute with packing as polynomials in `2^w`; bounds on the resulting
coefficients are supplied separately when digits are decoded. -/
theorem sum_mul_packSlots {ι : Type*} (T : Finset ι) (c : ι → ℕ) (w N : ℕ) (f : ι → ℕ → ℕ) :
    ∑ i ∈ T, c i * packSlots w N (f i) = packSlots w N fun q ↦ ∑ i ∈ T, c i * f i q := by
  simp only [packSlots_eq_sum, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun q _ ↦ sum_congr rfl fun i _ ↦ ?_
  ring

/-- Adding packed rows equals packing their coefficientwise sums; this algebraic identity does not
require the sums to fit individual slots. -/
theorem sum_packSlots {ι : Type*} (T : Finset ι) (w N : ℕ) (f : ι → ℕ → ℕ) :
    ∑ i ∈ T, packSlots w N (f i) = packSlots w N fun q ↦ ∑ i ∈ T, f i q := by
  simp only [packSlots_eq_sum, sum_mul]
  rw [sum_comm]

/-- For a valid frame pair and strides accommodating both augmented windows, their product is the
packing of all augmented Kronecker coefficients. -/
theorem blockTerms_product {S : ℕ} (nodeRow : ℕ → ℕ → ℕ → ℕ) (G G' : ModeGroup)
    (hr : G.size + 1 ≤ S) (hs : G'.size + 1 < S) (k : ℕ) {j : ℕ}
    (hj : j < fpCount G.kind G'.kind) :
    Nat.mul (selComp (fpRow G.kind G'.kind j)
        (augWindow (nodeRow 0 (k / 32) (k % 32)) G.start G.size)
        (augWindow (nodeRow 1 (k / 32) (k % 32)) G.start G.size))
      (selComp (fpCol G.kind G'.kind j)
        (spreadSlots 210 S (G'.size + 1)
          (augWindow (nodeRow 0 (k / 32) (k % 32)) G'.start G'.size))
        (spreadSlots 210 S (G'.size + 1)
          (augWindow (nodeRow 1 (k / 32) (k % 32)) G'.start G'.size))) =
      packSlots 210 (S * (G'.size + 1)) (kronAt S nodeRow G G' k j) := by
  rw [selComp_eq (fun c ↦ augWindow (nodeRow c (k / 32) (k % 32)) G.start G.size)
      (fpRow_lt _ _ hj),
    selComp_eq (fun c ↦ spreadSlots 210 S (G'.size + 1)
      (augWindow (nodeRow c (k / 32) (k % 32)) G'.start G'.size)) (fpCol_lt _ _ hj),
    nodeProduct_eq hr hs]
  rfl

/-- With strides accommodating the augmented groups, the two block accumulators pack their positive
and negative sums over all 768 nodes. Later coefficient bounds justify digit extraction. -/
theorem blockAccOf_eq {S : ℕ} (nodeRow : ℕ → ℕ → ℕ → ℕ) (G G' : ModeGroup)
    (t : List (ℕ × ℕ)) (hr : G.size + 1 ≤ S) (hs : G'.size + 1 < S) :
    blockAccOf S nodeRow G G' t =
      (packSlots 210 (S * (G'.size + 1)) (accPos S nodeRow G G' t),
        packSlots 210 (S * (G'.size + 1)) (accNeg S nodeRow G G' t)) := by
  unfold blockAccOf
  rw [blockAccUpTo_eq]
  unfold blockTerms
  simp only [posPart_nodeTerms, negPart_nodeTerms]
  have h (k : ℕ) (c : ℕ → ℕ) :
      ∑ j ∈ range (fpCount G.kind G'.kind), c j *
        Nat.mul (selComp (fpRow G.kind G'.kind j)
          (augWindow (nodeRow 0 (k / 32) (k % 32)) G.start G.size)
          (augWindow (nodeRow 1 (k / 32) (k % 32)) G.start G.size))
        (selComp (fpCol G.kind G'.kind j)
          (spreadSlots 210 S (G'.size + 1)
            (augWindow (nodeRow 0 (k / 32) (k % 32)) G'.start G'.size))
          (spreadSlots 210 S (G'.size + 1)
            (augWindow (nodeRow 1 (k / 32) (k % 32)) G'.start G'.size))) =
        ∑ j ∈ range (fpCount G.kind G'.kind), c j *
          packSlots 210 (S * (G'.size + 1)) (kronAt S nodeRow G G' k j) :=
    sum_congr rfl fun j hj ↦ by rw [blockTerms_product nodeRow G G' hr hs k (mem_range.mp hj)]
  simp only [h, sum_mul_packSlots, sum_packSlots]
  rfl

/-! ### Slot values and bounds -/

section Slots

variable {S : ℕ} {nodeRow : ℕ → ℕ → ℕ → ℕ} {G G' : ModeGroup}

/-- If every stored node digit is below `2^62`, each augmented factor is at most `2^62`, including
the appended one. -/
theorem augFactor_le {row : ℕ} (hrow : ∀ x, slot 210 x row < 2 ^ 62) (b0 n x : ℕ) :
    augFactor row b0 n x ≤ 2 ^ 62 := by
  unfold augFactor
  split_ifs
  · exact (hrow _).le
  · norm_num

/-- Node digits below `2^62` bound every augmented Kronecker coefficient by `2^124`, uniformly in
the node, frame pair and packed position. -/
theorem kronAt_le (hrow : ∀ c p i x, slot 210 x (nodeRow c p i) < 2 ^ 62) (k j q : ℕ) :
    kronAt S nodeRow G G' k j q ≤ 2 ^ 124 := by
  unfold kronAt
  split_ifs
  · calc _ ≤ 2 ^ 62 * 2 ^ 62 := Nat.mul_le_mul (augFactor_le (fun x ↦ hrow _ _ _ x) _ _ _)
          (augFactor_le (fun x ↦ hrow _ _ _ x) _ _ _)
      _ = 2 ^ 124 := by norm_num
  · exact Nat.zero_le _

/-- With a spare stride slot, the augmented corner address decodes to the final row-factor and
column-factor indices. -/
theorem mod_div_corner (hr : G.size + 1 < S) :
    (G.size + S * G'.size) % S = G.size ∧ (G.size + S * G'.size) / S = G'.size := by
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]

/-- Both augmented factors equal one at the corner, so its Kronecker coefficient records the weight
alone. -/
theorem kronAt_corner (hr : G.size + 1 < S) (k j : ℕ) :
    kronAt S nodeRow G G' k j (G.size + S * G'.size) = 1 := by
  obtain ⟨h₁, h₂⟩ := mod_div_corner (G := G) (G' := G') hr
  unfold kronAt augFactor
  simp [h₁, h₂]

/-- Along the augmented final row, multiplying by the appended column one leaves exactly the
selected row-factor digit. -/
theorem kronAt_aSlot (hr : G.size + 1 < S) (k j : ℕ) {x : ℕ} (hx : x < G.size) :
    kronAt S nodeRow G G' k j (x + S * G'.size) =
      slot 210 (G.start + x) (nodeRowAt nodeRow (fpRow G.kind G'.kind j) k) := by
  have h₁ : (x + S * G'.size) % S = x := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have h₂ : (x + S * G'.size) / S = G'.size := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  unfold kronAt augFactor
  simp [h₁, h₂, hx, show x < G.size + 1 by omega]

/-- Along the augmented final column, multiplying by the appended row one leaves exactly the
selected column-factor digit. -/
theorem kronAt_bSlot (hr : G.size + 1 < S) (k j : ℕ) {y : ℕ} (hy : y < G'.size) :
    kronAt S nodeRow G G' k j (G.size + S * y) =
      slot 210 (G'.start + y) (nodeRowAt nodeRow (fpCol G.kind G'.kind j) k) := by
  have h₁ : (G.size + S * y) % S = G.size := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have h₂ : (G.size + S * y) / S = y := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  unfold kronAt augFactor
  simp [h₁, h₂, hy]

/-- At a genuine block entry, the augmented Kronecker coefficient is the product of the selected row
and column node digits. -/
theorem kronAt_entry (hr : G.size + 1 < S) (k j : ℕ) {x y : ℕ} (hx : x < G.size)
    (hy : y < G'.size) :
    kronAt S nodeRow G G' k j (x + S * y) =
      slot 210 (G.start + x) (nodeRowAt nodeRow (fpRow G.kind G'.kind j) k) *
        slot 210 (G'.start + y) (nodeRowAt nodeRow (fpCol G.kind G'.kind j) k) := by
  have h₁ : (x + S * y) % S = x := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have h₂ : (x + S * y) / S = y := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  unfold kronAt augFactor
  simp [h₁, h₂, hx, hy, show x < G.size + 1 by omega]

/-- The total weight `∑ (cb - 2 ^ 140)` of the positive accumulator is its corner slot. -/
theorem accPos_corner (hr : G.size + 1 < S) (t : List (ℕ × ℕ)) :
    accPos S nodeRow G G' t (G.size + S * G'.size) =
      ∑ k ∈ range 768, ∑ j ∈ range (fpCount G.kind G'.kind), (weightAt G G' t k j - 2 ^ 140) := by
  unfold accPos
  simp only [kronAt_corner hr, mul_one]

/-- The negative accumulator's augmented corner is its total negative coefficient weight over the
768 nodes and valid frame pairs. -/
theorem accNeg_corner (hr : G.size + 1 < S) (t : List (ℕ × ℕ)) :
    accNeg S nodeRow G G' t (G.size + S * G'.size) =
      ∑ k ∈ range 768, ∑ j ∈ range (fpCount G.kind G'.kind), (2 ^ 140 - weightAt G G' t k j) := by
  unfold accNeg
  simp only [kronAt_corner hr, mul_one]

/-- Every positive accumulator coefficient is bounded by its corner weight times `2^124`; this turns
the weight check into a uniform no-overflow bound. -/
theorem accPos_le (hr : G.size + 1 < S) (hrow : ∀ c p i x, slot 210 x (nodeRow c p i) < 2 ^ 62)
    (t : List (ℕ × ℕ)) (q : ℕ) :
    accPos S nodeRow G G' t q ≤ accPos S nodeRow G G' t (G.size + S * G'.size) * 2 ^ 124 := by
  rw [accPos_corner hr]
  unfold accPos
  rw [sum_mul]
  refine sum_le_sum fun k _ ↦ ?_
  rw [sum_mul]
  exact sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ (kronAt_le hrow k j q)

/-- Every negative accumulator coefficient is bounded by its corner weight times `2^124`; this turns
the weight check into a uniform no-overflow bound. -/
theorem accNeg_le (hr : G.size + 1 < S) (hrow : ∀ c p i x, slot 210 x (nodeRow c p i) < 2 ^ 62)
    (t : List (ℕ × ℕ)) (q : ℕ) :
    accNeg S nodeRow G G' t q ≤ accNeg S nodeRow G G' t (G.size + S * G'.size) * 2 ^ 124 := by
  rw [accNeg_corner hr]
  unfold accNeg
  rw [sum_mul]
  refine sum_le_sum fun k _ ↦ ?_
  rw [sum_mul]
  exact sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ (kronAt_le hrow k j q)

/-- A positive row-factor marginal is at most its corner weight times `2^62`, since its augmented
column factor is one. -/
theorem accPos_aSlot_le (hr : G.size + 1 < S)
    (hrow : ∀ c p i x, slot 210 x (nodeRow c p i) < 2 ^ 62) (t : List (ℕ × ℕ)) {x : ℕ}
    (hx : x < G.size) :
    accPos S nodeRow G G' t (x + S * G'.size) ≤
      accPos S nodeRow G G' t (G.size + S * G'.size) * 2 ^ 62 := by
  rw [accPos_corner hr]
  unfold accPos
  rw [sum_mul]
  refine sum_le_sum fun k _ ↦ ?_
  rw [sum_mul]
  exact sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ (by rw [kronAt_aSlot hr k j hx]; exact (hrow _ _
      _ _).le)

/-- A negative row-factor marginal is at most its corner weight times `2^62`, since its augmented
column factor is one. -/
theorem accNeg_aSlot_le (hr : G.size + 1 < S)
    (hrow : ∀ c p i x, slot 210 x (nodeRow c p i) < 2 ^ 62) (t : List (ℕ × ℕ)) {x : ℕ}
    (hx : x < G.size) :
    accNeg S nodeRow G G' t (x + S * G'.size) ≤
      accNeg S nodeRow G G' t (G.size + S * G'.size) * 2 ^ 62 := by
  rw [accNeg_corner hr]
  unfold accNeg
  rw [sum_mul]
  refine sum_le_sum fun k _ ↦ ?_
  rw [sum_mul]
  exact sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ (by rw [kronAt_aSlot hr k j hx]; exact (hrow _ _
      _ _).le)

/-- A positive column-factor marginal is at most its corner weight times `2^62`, since its augmented
row factor is one. -/
theorem accPos_bSlot_le (hr : G.size + 1 < S)
    (hrow : ∀ c p i x, slot 210 x (nodeRow c p i) < 2 ^ 62) (t : List (ℕ × ℕ)) {y : ℕ}
    (hy : y < G'.size) :
    accPos S nodeRow G G' t (G.size + S * y) ≤
      accPos S nodeRow G G' t (G.size + S * G'.size) * 2 ^ 62 := by
  rw [accPos_corner hr]
  unfold accPos
  rw [sum_mul]
  refine sum_le_sum fun k _ ↦ ?_
  rw [sum_mul]
  exact sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ (by rw [kronAt_bSlot hr k j hy]; exact (hrow _ _
      _ _).le)

/-- A negative column-factor marginal is at most its corner weight times `2^62`, since its augmented
row factor is one. -/
theorem accNeg_bSlot_le (hr : G.size + 1 < S)
    (hrow : ∀ c p i x, slot 210 x (nodeRow c p i) < 2 ^ 62) (t : List (ℕ × ℕ)) {y : ℕ}
    (hy : y < G'.size) :
    accNeg S nodeRow G G' t (G.size + S * y) ≤
      accNeg S nodeRow G G' t (G.size + S * G'.size) * 2 ^ 62 := by
  rw [accNeg_corner hr]
  unfold accNeg
  rw [sum_mul]
  refine sum_le_sum fun k _ ↦ ?_
  rw [sum_mul]
  exact sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ (by rw [kronAt_bSlot hr k j hy]; exact (hrow _ _
      _ _).le)

end Slots

/-! ### The entries of a certified block -/

/-- The exact integer `∑ c a b` of entry `(x, y)` of a block over the nodes and frame slot pairs,
with `c = cb - 2 ^ 140`, `a = a' - 2 ^ 61`, `b = b' - 2 ^ 61` from the stored slots. -/
def blockExact (nodeRow : ℕ → ℕ → ℕ → ℕ) (G G' : ModeGroup) (t : List (ℕ × ℕ)) (x y : ℕ) : ℤ :=
  ∑ k ∈ range 768, ∑ j ∈ range (fpCount G.kind G'.kind),
    ((weightAt G G' t k j : ℤ) - 2 ^ 140) *
      ((slot 210 (G.start + x) (nodeRowAt nodeRow (fpRow G.kind G'.kind j) k) : ℤ) - 2 ^ 61) *
      ((slot 210 (G'.start + y) (nodeRowAt nodeRow (fpCol G.kind G'.kind j) k) : ℤ) - 2 ^ 61)

/-- For an entry inside both groups, subtracting the corrected positive and negative sums removes
the factor biases `2^61` and recovers the exact signed node sum `blockExact`. -/
theorem sums_sub_eq {S : ℕ} {nodeRow : ℕ → ℕ → ℕ → ℕ} {G G' : ModeGroup}
    (hr : G.size + 1 < S) (t : List (ℕ × ℕ)) {x y : ℕ} (hx : x < G.size) (hy : y < G'.size) :
    (sumsPos S G.size G'.size (accPos S nodeRow G G' t) (accNeg S nodeRow G G' t) (x + S * y) :
        ℤ) - sumsNeg S G.size G'.size (accPos S nodeRow G G' t) (accNeg S nodeRow G G' t)
          (x + S * y) = blockExact nodeRow G G' t x y := by
  have h₁ : (x + S * y) % S = x := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have h₂ : (x + S * y) / S = y := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  unfold sumsPos sumsNeg
  rw [h₁, h₂]
  unfold accPos accNeg blockExact
  simp only [kronAt_entry hr _ _ hx hy, kronAt_aSlot hr _ _ hx, kronAt_bSlot hr _ _ hy,
    kronAt_corner hr, mul_one]
  push_cast
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ ↦ sum_congr rfl fun j _ ↦ ?_
  have e : ((weightAt G G' t k j - 2 ^ 140 : ℕ) : ℤ) - ((2 ^ 140 - weightAt G G' t k j : ℕ) : ℤ) =
      (weightAt G G' t k j : ℤ) - 2 ^ 140 := by
    have : (((2 : ℕ) ^ 140 : ℕ) : ℤ) = 2 ^ 140 := by norm_num
    omega
  generalize ((weightAt G G' t k j - 2 ^ 140 : ℕ) : ℤ) = P at e ⊢
  generalize ((2 ^ 140 - weightAt G G' t k j : ℕ) : ℤ) = N at e ⊢
  rw [show P = N + ((weightAt G G' t k j : ℤ) - 2 ^ 140) by linarith]
  ring

set_option exponentiation.threshold 600 in
/-- A nonzero block certificate holds, from slot `3 + x + S y`, every entry of the block
rounded: within `1/2` of `∑ c a b / 2 ^ 109`, plus `2 ^ 63`. -/
theorem blockCert_entry {S d : ℕ} {nodeRow : ℕ → ℕ → ℕ → ℕ} {G G' : ModeGroup}
    {t : List (ℕ × ℕ)} (hr : G.size + 1 < S) (hs : G'.size + 1 < S)
    (hrow : ∀ c p i x, slot 210 x (nodeRow c p i) < 2 ^ 62)
    (h : blockCert S G.size G'.size d (blockAccOf S nodeRow G G' t) ≠ 0) {x y : ℕ}
    (hx : x < G.size) (hy : y < G'.size) :
    |((slot 64 (3 + (x + S * y)) (blockCert S G.size G'.size d (blockAccOf S nodeRow G G' t)) :
        ℤ) - 2 ^ 63 : ℝ) - (blockExact nodeRow G G' t x y : ℝ) / 2 ^ 109| ≤ 1 / 2 := by
  have hacc := blockAccOf_eq nodeRow G G' t hr.le hs
  unfold blockCert at h ⊢
  simp only at h ⊢
  rw [hacc] at h ⊢
  have hexact := sums_sub_eq (nodeRow := nodeRow) hr t hx hy
  have e3 := fun {x'} (hx' : x' < G.size) ↦ accPos_aSlot_le (G' := G') hr hrow t hx'
  have e4 := fun {x'} (hx' : x' < G.size) ↦ accNeg_aSlot_le (G' := G') hr hrow t hx'
  have e5 := fun {y'} (hy' : y' < G'.size) ↦ accPos_bSlot_le (G' := G') hr hrow t hy'
  have e6 := fun {y'} (hy' : y' < G'.size) ↦ accNeg_bSlot_le (G' := G') hr hrow t hy'
  have e1 := accPos_le (G' := G') hr hrow t
  have e2 := accNeg_le (G' := G') hr hrow t
  set r := G.size
  set s := G'.size
  set Fp := accPos S nodeRow G G' t
  set Fn := accNeg S nodeRow G G' t
  split_ifs at h ⊢ with hc
  swap
  · exact absurd rfl h
  unfold blockCheck at hc
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hc
  obtain ⟨⟨hW, hd⟩, hguard⟩ := hc
  -- the corner sums
  have hcorner : Fp (r + S * s) + Fn (r + S * s) < 2 ^ 82 := by
    have hq : r + S * s < S * (s + 1) := by rw [Nat.mul_succ]; omega
    have h1 := le_shiftRight_packSlots (w := 210) Fp hq
    have h2 := le_shiftRight_packSlots (w := 210) Fn hq
    unfold blockWeightSum at hW
    simp only [Nat.add_eq] at hW
    omega
  have hFp : ∀ q < S * (s + 1), Fp q < 2 ^ 210 := fun q _ ↦ by
    calc Fp q ≤ Fp (r + S * s) * 2 ^ 124 := e1 q
      _ < 2 ^ 82 * 2 ^ 124 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ ≤ 2 ^ 210 := by norm_num
  have hFn : ∀ q < S * (s + 1), Fn q < 2 ^ 210 := fun q _ ↦ by
    calc Fn q ≤ Fn (r + S * s) * 2 ^ 124 := e2 q
      _ < 2 ^ 82 * 2 ^ 124 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ ≤ 2 ^ 210 := by norm_num
  -- the sides of the biased sums
  have hside : ∀ q < S * s, q % S < r → sumsNeg S r s Fp Fn q < 2 ^ 208 ∧
      sumsPos S r s Fp Fn q < 2 ^ 208 := by
    intro q hq hqr
    have hqs : q / S < s := by rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith [Nat.mul_comm S s]
    have f1 := e1 q
    have f2 := e2 q
    have f3 := e3 hqr
    have f4 := e4 hqr
    have f5 := e5 hqs
    have f6 := e6 hqs
    unfold sumsPos sumsNeg
    constructor <;> nlinarith
  have hle : ∀ q < S * s, q % S < r → sumsNeg S r s Fp Fn q ≤ sumsPos S r s Fp Fn q + 2 ^ 209 :=
    fun q hq hqr ↦ by have := hside q hq hqr; omega
  have hz := blockSums_eq hr hFp hFn hle
  rw [hz] at hguard ⊢
  set Zf : ℕ → ℕ := fun q ↦ if q % S < r then sumsPos S r s Fp Fn q + 2 ^ 209 -
    sumsNeg S r s Fp Fn q else 2 ^ 209 with hZf
  have hZlt : ∀ q < S * s, Zf q < 2 ^ 210 := by
    intro q hq
    simp only [hZf]
    split_ifs with h'
    · have := hside q hq h'; omega
    · norm_num
  -- the entry slot
  set q := x + S * y
  have hq : q < S * s := by
    have : S * y + S ≤ S * s := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hy
    omega
  have hqr : q % S < r := by
    rw [show q % S = x by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]]; exact hx
  have hfit := fitsSlot_of_signedGuardCheck (by norm_num) hguard hq
  unfold FitsSlot signedSlot at hfit
  rw [slot_packed_eq hZlt, ite_eq_left hq] at hfit
  -- all rounded slots fit
  have hround : ∀ k < 2 ^ d, roundSlotBiased 210 64 109 (slot 210 k (packSlots 210 (S * s) Zf)) <
      2 ^ 64 := by
    intro k hk
    rw [slot_packed_eq hZlt]
    split_ifs with hk'
    · have hf := fitsSlot_of_signedGuardCheck (by norm_num) hguard hk'
      unfold FitsSlot signedSlot at hf
      rw [slot_packed_eq hZlt, ite_eq_left hk'] at hf
      rw [show slotBias 172 = 2 ^ 171 by rw [slotBias_eq]; norm_num] at hf
      push_cast at hf
      have h1 : (-2 ^ 171 : ℤ) ≤ (Zf k : ℤ) - slotBias 210 := by linarith [hf.1]
      have h2 : (Zf k : ℤ) - slotBias 210 < 2 ^ 171 := by linarith [hf.2]
      refine (roundSlotBiased_fits' (b := 62) (by norm_num) (by norm_num) ?_ ?_).2
      · have : ((Zf k : ℤ) - slotBias 210 : ℝ) ≥ -2 ^ 171 := by exact_mod_cast h1
        push_cast at this ⊢
        linarith
      · have : ((Zf k : ℤ) - slotBias 210 : ℝ) < 2 ^ 171 := by exact_mod_cast h2
        push_cast at this ⊢
        linarith
    · unfold roundSlotBiased
      simp only [Nat.add_eq, Nat.sub_eq]
      rw [show slotBias 64 = 2 ^ 63 by rw [slotBias_eq]; norm_num,
        show slotBias 210 = 2 ^ 209 by rw [slotBias_eq]; norm_num]
      norm_num
  obtain ⟨-, hRslot⟩ := slot_roundRowByHalving d hround
  -- the entry in the certificate
  have hW' : blockWeightSum S r s (packSlots 210 (S * (s + 1)) Fp, packSlots 210 (S * (s + 1)) Fn)
      < 2 ^ 82 := hW
  generalize blockWeightSum S r s (packSlots 210 (S * (s + 1)) Fp,
    packSlots 210 (S * (s + 1)) Fn) = W at hW' ⊢
  generalize hR : roundRowByHalving 210 64 109 d (packSlots 210 (S * s) Zf) = R at hRslot ⊢
  have hlo : Nat.add 1 (Nat.mul (2 ^ 64) W) < 2 ^ (64 * 3) := by
    simp only [Nat.add_eq, Nat.mul_eq]
    calc 1 + 2 ^ 64 * W < 1 + 2 ^ 64 * 2 ^ 82 := by
          have := Nat.mul_lt_mul_of_pos_left hW' (by positivity : 0 < 2 ^ 64); omega
      _ ≤ 2 ^ (64 * 3) := by norm_num
  have hslot3 : slot 64 (3 + q) (Nat.add (Nat.add 1 (Nat.mul (2 ^ 64) W))
      (Nat.mul (2 ^ 192) (Nat.land R (slotMask (64 * (S * s)))))) =
        slot 64 q R := by
    rw [show Nat.add (Nat.add 1 (Nat.mul (2 ^ 64) W))
        (Nat.mul (2 ^ 192) (Nat.land R (slotMask (64 * (S * s))))) =
        Nat.add 1 (Nat.mul (2 ^ 64) W) + Nat.land R (slotMask (64 * (S * s))) * 2 ^ (64 * 3) by
      simp only [Nat.add_eq, Nat.mul_eq]; ring,
      slot_add_mul_pow hlo, ite_eq_right (by omega), show 3 + q - 3 = q by omega, slot_land,
      slotMask_eq_packSlots 64 (S * s)]
    rw [slot_packed_eq (fun _ _ ↦ by have := Nat.one_le_two_pow (n := 64); omega),
      ite_eq_left hq]
    change slot 64 q R &&& 2 ^ 64 - 1 = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (slot_lt _ _ _)]
  rw [hslot3, hRslot q (by omega), slot_packed_eq hZlt, ite_eq_left hq]
  rw [show slotBias 172 = 2 ^ 171 by rw [slotBias_eq]; norm_num] at hfit
  push_cast at hfit
  have hq1 : (-2 ^ 171 : ℤ) ≤ (Zf q : ℤ) - slotBias 210 := by linarith [hfit.1]
  have hq2 : (Zf q : ℤ) - slotBias 210 < 2 ^ 171 := by linarith [hfit.2]
  have hfits := (roundSlotBiased_fits' (b := 62) (w := 210) (o := 64) (s := 109) (x := Zf q)
    (by norm_num) (by norm_num)
    (by
      have : ((Zf q : ℤ) - slotBias 210 : ℝ) ≥ -2 ^ 171 := by exact_mod_cast hq1
      push_cast at this ⊢
      linarith)
    (by
      have : ((Zf q : ℤ) - slotBias 210 : ℝ) < 2 ^ 171 := by exact_mod_cast hq2
      push_cast at this ⊢
      linarith)).1
  have hab := abs_roundSlotBiased_sub_le (by norm_num) (by norm_num) hfits
  have hZqZ : (Zf q : ℤ) - slotBias 210 = blockExact nodeRow G G' t x y := by
    rw [← hexact]
    have hZ : (Zf q : ℤ) = sumsPos S r s Fp Fn q + 2 ^ 209 - sumsNeg S r s Fp Fn q := by
      simp only [hZf, hqr, ↓reduceIte]
      rw [Nat.cast_sub (hle q hq hqr)]
      push_cast
      ring
    rw [hZ, show slotBias 210 = 2 ^ 209 by rw [slotBias_eq]; norm_num]
    push_cast
    ring
  have hZq : ((Zf q : ℤ) - slotBias 210 : ℝ) = (blockExact nodeRow G G' t x y : ℝ) := by
    have := congrArg (fun z : ℤ ↦ (z : ℝ)) hZqZ
    push_cast at this ⊢
    linarith
  have key : ((roundSlotBiased 210 64 109 (Zf q) : ℤ) - slotBias 64 : ℝ) =
      ((roundSlotBiased 210 64 109 (Zf q) : ℤ) - 2 ^ 63 : ℝ) := by
    rw [show slotBias 64 = 2 ^ 63 by rw [slotBias_eq]; norm_num]
    push_cast
    ring
  rw [key, hZq] at hab
  exact hab

/-! ### Tiles -/

/-- If every list element fits width `W`, slot extraction recovers that element, with the same zero
fallback beyond the list length. -/
theorem slot_listPack {W : ℕ} (l : List ℕ) (hl : ∀ v ∈ l, v < 2 ^ W) (b : ℕ) :
    slot W b (listPack W l) = l.getD b 0 := by
  induction l generalizing b with
  | nil => simp [listPack, slot_eq]
  | cons v vs ih =>
    have hv := hl v (by simp)
    have hlo : v < 2 ^ (W * 1) := by simpa using hv
    change slot W b (v + listPack W vs * 2 ^ W) = _
    rw [show 2 ^ W = 2 ^ (W * 1) by rw [Nat.mul_one], slot_add_mul_pow hlo]
    rcases b with _ | b
    · simp [slot_of_lt hv]
    · simp only [show ¬ (b + 1 < 1) by omega, ↓reduceIte, Nat.add_sub_cancel, List.getD_cons_succ]
      exact ih (fun u hu ↦ hl u (by simp [hu])) b

/-- Every block certificate fits its three metadata slots followed by `S*sB` entry slots of width
64, including the zero certificate returned on failure. -/
theorem blockCert_lt (S sA sB d : ℕ) (acc : ℕ × ℕ) :
    blockCert S sA sB d acc < 2 ^ (64 * (3 + S * sB)) := by
  unfold blockCert
  simp only
  split_ifs with hc
  · unfold blockCheck at hc
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hc
    have hW := hc.1.1
    have hm : Nat.land (roundRowByHalving 210 64 109 d (blockSums S sA sB acc))
        (slotMask (64 * (S * sB))) < 2 ^ (64 * (S * sB)) := by
      have hand (a b : ℕ) : Nat.land a b ≤ b := by
        change a &&& b ≤ b
        exact Nat.and_le_right
      refine lt_of_le_of_lt (hand _ _) ?_
      rw [slotMask_eq]
      have := Nat.one_le_two_pow (n := 64 * (S * sB))
      omega
    simp only [Nat.add_eq, Nat.mul_eq]
    generalize Nat.land (roundRowByHalving 210 64 109 d (blockSums S sA sB acc))
      (slotMask (64 * (S * sB))) = M at hm
    generalize blockWeightSum S sA sB acc = W at hW
    have : 1 + 2 ^ 64 * W < 2 ^ 192 := by
      calc 1 + 2 ^ 64 * W < 1 + 2 ^ 64 * 2 ^ 82 := by
            have := Nat.mul_lt_mul_of_pos_left hW (by positivity : 0 < 2 ^ 64); omega
        _ ≤ 2 ^ 192 := by norm_num
    calc 1 + 2 ^ 64 * W + 2 ^ 192 * M < 2 ^ 192 + 2 ^ 192 * M := by omega
      _ = 2 ^ 192 * (M + 1) := by ring
      _ ≤ 2 ^ 192 * 2 ^ (64 * (S * sB)) := Nat.mul_le_mul_left _ hm
      _ = 2 ^ (64 * (3 + S * sB)) := by rw [← pow_add]; ring_nf
  · positivity

/-- Slot `j` of a tile certificate is the certificate of block `j` of the tile. -/
theorem slot_tileCert {S d W : ℕ} {nodeRow : ℕ → ℕ → ℕ → ℕ} {G : ModeGroup}
    {cols : List (ModeGroup × List (ℕ × ℕ))} (hW : ∀ c ∈ cols, 64 * (3 + S * c.1.size) ≤ W)
    {j : ℕ} (hj : j < cols.length) :
    slot W j (tileCert S d W nodeRow G cols) =
      blockCert S G.size cols[j].1.size d (blockAccOf S nodeRow G cols[j].1 cols[j].2) := by
  unfold tileCert
  rw [tileAccs_eq, slot_listPack]
  · rw [List.getD_eq_getElem _ _ (by simp [hj])]
    simp
  · intro v hv
    rw [List.mem_iff_getElem] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    simp only [List.getElem_zipWith, List.getElem_map]
    have hi' : i < cols.length := by simpa using hi
    exact lt_of_lt_of_le (blockCert_lt _ _ _ _ _)
      (Nat.pow_le_pow_right (by norm_num) (hW _ (List.getElem_mem hi')))

end NavierStokes.Nonuniqueness.Ball
