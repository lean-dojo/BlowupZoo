/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.EnergyRowTables
public import NavierStokes.Nonuniqueness.Profile.AngularConversionRows
public import CAS.Numerics.MatrixPositivity

/-!
# Kernel-evaluable angular rows of the energy kernel

The packed angular rows `energyRowPack W L qK f l` are `biasedPack W (4L + 1)` of the rounded
rows `rowInt`, written with the stored central binomial coefficients `centralBinomLiteral` in
place of `Nat.centralBinom` and with the tail sums of the polar quotient as a recursion
(`energyRowPack_eq`). A stored row equal to its packed definition, with every entry at most
`Kmax` (`energyRowBound`), gives the row and shape hypotheses of the energy kernel
(`rowsSpec_of_rowChecks`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open PDE.Analysis CAS.Numerics Finset NavierStokes.SpectralProfile

/-- `oddCosineInt l j` from the stored central binomial coefficients. -/
def oddCosineFast (l j : ℕ) : ℕ :=
  cond (Nat.ble j l) (Nat.mul (Nat.mul 2 (slot 640 (l + j + 1) centralBinomLiteral))
    (slot 640 (l - j) centralBinomLiteral)) 0

/-- The tails `∑_{l - n + i < j ≤ l} (2j + 1) oddCosineInt l j`, `i ≤ n`, each from the next. -/
def oddTailList (l : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | n + 1 =>
    match oddTailList l n with
    | [] => []
    | x :: xs => Nat.add x (Nat.mul (2 * (l - n) + 1) (oddCosineFast l (l - n))) :: x :: xs

/-- `rowNum` with the stored binomial coefficients; the polar-quotient tails are read from
`oddTailList`. -/
def rowNumFast (L f l t : ℕ) : ℤ :=
  let k := tDist (2 * L) t / 2
  match f with
  | 0 => if oddSlot L t then oddCosineFast l k else 0
  | 1 => if oddSlot L t then slotSide L t * tDist (2 * L) t * oddCosineFast l k else 0
  | 2 => if oddSlot L t then -(slotSide L t * tDist (2 * L) t * oddCosineFast l k) else 0
  | 3 => if oddSlot L t then -((tDist (2 * L) t : ℤ) ^ 2 * oddCosineFast l k) else 0
  | 4 => if oddSlot L t then -((tDist (2 * L) t : ℤ) * oddCosineFast l k +
      2 * ((oddTailList l l).getD k 0 : ℤ)) else 0
  | 5 => if tDist (2 * L) t = 2 * l + 2 then slotSide L t else 0
  | 6 => if tDist (2 * L) t = 2 * l + 2 then (l + 1 : ℤ) else 0
  | _ => if tDist (2 * L) t = 0 then 2
      else if tDist (2 * L) t % 2 = 0 ∧ tDist (2 * L) t / 2 ≤ l then 2
      else if tDist (2 * L) t = 2 * l + 2 then 1 else 0

/-- `rowInt` from `rowNumFast`. -/
def rowIntFast (L qK f l t : ℕ) : ℤ := symRound ((2 ^ qK : ℕ) * rowNumFast L f l t) (rowDen f l)

/-- The packed angular row of family `f` and index `l`. -/
def energyRowPack (W L qK f l : ℕ) : ℕ := biasedPack W (4 * L + 1) (rowIntFast L qK f l)

/-- Every entry of the row is at most `Kmax` in absolute value, and the absolute values sum to at
most `Fmax`. -/
def energyRowBound (L qK Kmax Fmax f l : ℕ) : Bool :=
  natAll (4 * L + 1) (fun t ↦ Nat.ble (rowIntFast L qK f l t).natAbs Kmax) &&
    Nat.ble (natSum (4 * L + 1) fun t ↦ (rowIntFast L qK f l t).natAbs) Fmax

section Sound

variable (hcb : ∀ n < 303, slot 640 n centralBinomLiteral = centralBinomRec n)
include hcb

/-- If the first 303 stored central binomial coefficients are correct, the fast odd Legendre cosine
coefficient agrees with its exact integer definition for degree index below 151 and every
coefficient index. -/
theorem oddCosineFast_eq {l : ℕ} (hl : l < 151) (j : ℕ) : oddCosineFast l j = oddCosineInt l j := by
  unfold oddCosineFast oddCosineInt
  by_cases h : j ≤ l
  · rw [show Nat.ble j l = true from Nat.ble_eq.mpr h, Bool.cond_true, hcb _ (by omega),
      hcb _ (by omega), centralBinomRec_eq, centralBinomRec_eq, ite_eq_left h]
    rfl
  · rw [show Nat.ble j l = false from Bool.eq_false_iff.mpr fun e ↦ h (Nat.ble_eq.mp e),
      Bool.cond_false, ite_eq_right h]

/-- The tail of the polar quotient after `k`. -/
private def oddTail (l k : ℕ) : ℕ := ∑ j ∈ Ioo k (l + 1), (2 * j + 1) * oddCosineInt l j

omit hcb in
private theorem oddTail_pred {l n : ℕ} (hn : n + 1 ≤ l) :
    oddTail l (l - n - 1) = oddTail l (l - n) + (2 * (l - n) + 1) * oddCosineInt l (l - n) := by
  unfold oddTail
  rw [show Ioo (l - n - 1) (l + 1) = insert (l - n) (Ioo (l - n) (l + 1)) by
    ext j; simp only [mem_insert, mem_Ioo]; omega, sum_insert (by simp), add_comm]

private theorem oddTailList_eq {l : ℕ} (hl : l < 151) {n : ℕ} (hn : n ≤ l) :
    oddTailList l n = (List.range (n + 1)).map fun i ↦ oddTail l (l - n + i) := by
  induction n with
  | zero =>
    simp only [oddTailList, zero_add, List.range_one, List.map_cons, List.map_nil, Nat.sub_zero,
      add_zero, List.cons.injEq, and_true]
    unfold oddTail
    rw [show Ioo l (l + 1) = ∅ by ext j; simp only [mem_Ioo, notMem_empty, iff_false]; omega,
      sum_empty]
  | succ n ih =>
    rw [oddTailList, ih (by omega), List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [oddCosineFast_eq hcb hl, add_zero]
    rw [List.range_succ_eq_map (n := n + 1), List.map_cons, List.map_map]
    congr 1
    · rw [show l - (n + 1) + 0 = l - n - 1 by omega, oddTail_pred (by omega)]
      rfl
    · rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · simp only [Function.comp]
        congr 1
        omega
      · refine List.map_congr_left fun i _ ↦ ?_
        simp only [Function.comp]
        congr 1
        omega

private theorem oddTailList_getD {l : ℕ} (hl : l < 151) (k : ℕ) :
    (oddTailList l l).getD k 0 = ∑ j ∈ Ioo k (l + 1), (2 * j + 1) * oddCosineInt l j := by
  rw [oddTailList_eq hcb hl le_rfl, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hk : k < l + 1
  · rw [List.getElem?_range hk, Option.map_some, Option.getD_some, Nat.sub_self, zero_add]
    rfl
  · rw [List.getElem?_eq_none (by simp only [List.length_range]; omega), Option.map_none,
      Option.getD_none,
      show Ioo k (l + 1) = ∅ by ext j; simp only [mem_Ioo, notMem_empty, iff_false]; omega,
      sum_empty]

omit hcb in
private theorem tail_eq {L l : ℕ} (hl : l < L) (k : ℕ) :
    ∑ j ∈ Ioo k L, (2 * (j : ℤ) + 1) * oddCosineInt l j =
      ∑ j ∈ Ioo k (l + 1), (2 * (j : ℤ) + 1) * oddCosineInt l j := by
  refine (sum_subset (Ioo_subset_Ioo_right (by omega)) fun j hj hj' ↦ ?_).symm
  simp only [mem_Ioo] at hj hj'
  rw [oddCosineInt, ite_eq_right (by omega), Nat.cast_zero, mul_zero]

/-- For at most 151 angular columns, stored binomial coefficients and recursively accumulated polar
tails give the exact numerator of every angular energy family, including its fallback family. -/
theorem rowNumFast_eq {L : ℕ} (hL : L ≤ 151) (f : ℕ) {l : ℕ} (hl : l < L) (t : ℕ) :
    rowNumFast L f l t = rowNum L f l t := by
  have hc := oddCosineFast_eq hcb (show l < 151 by omega)
  have ht : ∀ k, ((oddTailList l l).getD k 0 : ℤ) =
      ∑ j ∈ Ioo k L, (2 * (j : ℤ) + 1) * oddCosineInt l j := fun k ↦ by
    rw [tail_eq hl, oddTailList_getD hcb (by omega)]
    push_cast
    rfl
  unfold rowNumFast rowNum
  rcases f with _ | _ | _ | _ | _ | _ | _ | f <;> simp only [hc, ht]

/-- The fast angular-row numerator produces exactly the same symmetric rounding as the scalar
definition, for every slot and precision with at most 151 columns. -/
theorem rowIntFast_eq {L : ℕ} (hL : L ≤ 151) (qK f : ℕ) {l : ℕ} (hl : l < L) (t : ℕ) :
    rowIntFast L qK f l t = rowInt L qK f l t := by
  rw [rowIntFast, rowInt, rowNumFast_eq hcb hL f hl t]
  push_cast
  rfl

/-- The kernel-evaluable angular row is exactly the biased packing of its scalar rounded
coefficients, assuming the stored binomial table is correct and `L ≤ 151`. -/
theorem energyRowPack_eq {L : ℕ} (hL : L ≤ 151) (W qK f : ℕ) {l : ℕ} (hl : l < L) :
    energyRowPack W L qK f l = biasedPack W (4 * L + 1) (rowInt L qK f l) := by
  unfold energyRowPack
  congr 1
  funext t
  exact rowIntFast_eq hcb hL qK f hl t

/-- A successful fast angular-row check bounds each scalar rounded coefficient by `Kmax` within the
`4*L+1` positions; the fast/scalar identity requires the binomial table and column bound. -/
theorem natAbs_rowInt_le {L : ℕ} (hL : L ≤ 151) {qK Kmax Fmax f l : ℕ} (hl : l < L)
    (h : energyRowBound L qK Kmax Fmax f l = true) {t : ℕ} (ht : t < 4 * L + 1) :
    (rowInt L qK f l t).natAbs ≤ Kmax := by
  rw [← rowIntFast_eq hcb hL qK f hl t]
  simp only [energyRowBound, Bool.and_eq_true] at h
  have h1 := natAll_spec h.1 ht
  exact Nat.ble_eq.mp h1

/-- The `ℓ¹` norm of an angular row is at most `(Fmax + (4L+1)/2) / 2^{qK}`. -/
theorem famNorm_le {L : ℕ} (hL : L ≤ 151) {qK Kmax Fmax f : ℕ} (l : Fin L)
    (h : energyRowBound L qK Kmax Fmax f l = true) :
    famNorm L (4 * L + 1) f l ≤ (Fmax + (4 * L + 1 : ℕ) / 2) / 2 ^ qK := by
  simp only [energyRowBound, Bool.and_eq_true] at h
  have hs := Nat.ble_eq.mp h.2
  rw [natSum_eq_sum] at hs
  have hs' : ∑ t ∈ Finset.range (4 * L + 1), ((rowInt L qK f l t).natAbs : ℝ) ≤ Fmax := by
    have : ∑ t ∈ Finset.range (4 * L + 1), (rowInt L qK f l t).natAbs ≤ Fmax := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun t _ ↦ ?_)) hs
      rw [rowIntFast_eq hcb hL qK f l.isLt t]
    exact_mod_cast this
  have hp : (0 : ℝ) < 2 ^ qK := by positivity
  rw [le_div_iff₀ hp, famNorm, Finset.sum_mul]
  calc ∑ t ∈ Finset.range (4 * L + 1), |energyFamily L f l t| * 2 ^ qK
      ≤ ∑ t ∈ Finset.range (4 * L + 1), (((rowInt L qK f l t).natAbs : ℝ) + 1 / 2) := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        have h1 := abs_rowInt_sub_le qK f l t
        rw [Nat.cast_natAbs, Int.cast_abs]
        have h2 := abs_sub_abs_le_abs_sub (2 ^ qK * energyFamily L f l t) (rowInt L qK f l t : ℝ)
        rw [abs_sub_comm] at h1
        rw [abs_mul, abs_of_pos hp] at h2
        linarith
    _ = ∑ t ∈ Finset.range (4 * L + 1), ((rowInt L qK f l t).natAbs : ℝ) +
          ((4 * L + 1 : ℕ) : ℝ) / 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
    _ ≤ Fmax + ((4 * L + 1 : ℕ) : ℝ) / 2 := by linarith

/-- **The stored rows.** Rows of an energy kernel that equal their packed definitions, with
entries inside their slots, satisfy the row and shape hypotheses. -/
theorem rowsSpec_of_rowChecks {K : EnergyKernel} {L : ℕ} (hL : K.L = L) (hL1 : L ≤ 151)
    (qK : ℕ) {Kmax Fmax : ℕ} (hK : 2 * Kmax < 2 ^ K.W) (hrows : ∀ f < 8, ∀ l < L,
      K.rows f l = energyRowPack K.W L qK f l ∧ energyRowBound L qK Kmax Fmax f l = true) :
    K.RowsSpec (L := L) qK ∧ K.Shape L := by
  have hq : K.q = 4 * L + 1 := by rw [EnergyKernel.q, hL]
  refine rowsSpec_of_rowInt hL qK (fun f hf l ↦ ?_) (fun f hf l t ht ↦ ?_)
  · rw [(hrows f hf l l.isLt).1, energyRowPack_eq hcb hL1 K.W qK f l.isLt, hq]
  · exact fitsSlot_of_natAbs_le (natAbs_rowInt_le hcb hL1 l.isLt (hrows f hf l l.isLt).2
      (hq ▸ ht)) hK

end Sound

end NavierStokes.Nonuniqueness.Determinant
