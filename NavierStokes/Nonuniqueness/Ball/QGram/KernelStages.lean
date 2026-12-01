/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.KernelSound

/-!
# The per-node stages of the Gram kernel as rows

Given the rows of the compensation entries, the frame components of the fields and the moment
row as signed packed rows of known coefficients, the products `M_IJ` (`mPart_eq`), their
rounding (`mRound_eq`), the kernel rows `N` (`nRat_eq`, `nPi_eq`), the rows `h` (`hRow_eq`) and
the pairing rows (`uRow_eq`, `vRow_eq`) are signed packed rows of explicit coefficients.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- The sign `-1` of a product of two sines, `1` otherwise. -/
def zSign (s t : Bool) : ℤ := if s && t then -1 else 1

/-- The sine-product sign operation is multiplication by the scalar sign `zSign`, allowing it to
pass through signed row packing. -/
theorem zSigned_eq (s t : Bool) (x : ℤ) : zSigned s t x = zSign s t * x := by
  unfold zSigned zSign
  cases s <;> cases t <;> simp only [Bool.and_self, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul]
  rfl

/-- Every sine-product sign has absolute value one, so changing trigonometric type preserves
coefficient magnitudes. -/
theorem abs_zSign (s t : Bool) : |zSign s t| = 1 := by
  unfold zSign; cases s <;> cases t <;> simp

/-- The sign of `tripleSigned`. -/
def tripleSign (I J : Fin 3) (τ : Bool) : ℤ :=
  zSign (compIsSin I) τ * zSign (compIsSin I != τ) (compIsSin J)

/-- The two sign corrections of a three-factor trigonometric product combine into multiplication by
`tripleSign`. -/
theorem tripleSigned_eq (I J : Fin 3) (τ : Bool) (x : ℤ) :
    tripleSigned I J τ x = tripleSign I J τ * x := by
  unfold tripleSigned tripleSign
  rw [zSigned_eq, zSigned_eq]; ring

/-- The combined three-factor trigonometric sign has absolute value one. -/
theorem abs_tripleSign (I J : Fin 3) (τ : Bool) : |tripleSign I J τ| = 1 := by
  unfold tripleSign; rw [abs_mul, abs_zSign, abs_zSign, one_mul]

/-- Constructing the nine frame-pair rows from a function and selecting one entry recovers that
function's value. -/
theorem Nine.get_ofFun (f : Fin 3 → Fin 3 → ℤ) (I J : Fin 3) : (Nine.ofFun f).get I J = f I J := by
  fin_cases I <;> fin_cases J <;> rfl

/-! ### The products `M` -/

/-- The coefficients of the part of type `τ` of `M_IJ = ∑_i Q_iI Q_iJ` from the coefficients `Qc`
of the six doubled entry rows. -/
def mCoeff (Qc : Fin 6 → ℕ → ℤ) (I J : Fin 3) (τ : Bool) (x : ℕ) : ℤ :=
  ∑ i : Fin 3, if (entryIsSin (compensationSlot i I) != entryIsSin (compensationSlot i J)) = τ
    then zSign (entryIsSin (compensationSlot i I)) (entryIsSin (compensationSlot i J)) *
      zConv 601 601 (Qc (compensationSlot i I)) (Qc (compensationSlot i J)) x
    else 0

/-- The raw product part of each frame pair is the signed packing of its type-selected convolutions,
with the sine-product signs included and 1202 coefficient positions. -/
theorem mPart_eq {q : Fin 6 → ℤ} {Qc : Fin 6 → ℕ → ℤ} (hq : ∀ s, q s = zPack 128 601 (Qc s))
    (I J : Fin 3) (τ : Bool) : mPart q I J τ = zPack 128 1202 (mCoeff Qc I J τ) := by
  have hterm : ∀ i : Fin 3, (if (entryIsSin (compensationSlot i I) !=
      entryIsSin (compensationSlot i J)) = τ then zSigned (entryIsSin (compensationSlot i I))
        (entryIsSin (compensationSlot i J))
        (Int.mul (q (compensationSlot i I)) (q (compensationSlot i J))) else 0) =
      zPack 128 1202 fun x ↦ if (entryIsSin (compensationSlot i I) !=
        entryIsSin (compensationSlot i J)) = τ then
          zSign (entryIsSin (compensationSlot i I)) (entryIsSin (compensationSlot i J)) *
            zConv 601 601 (Qc (compensationSlot i I)) (Qc (compensationSlot i J)) x
        else 0 := fun i ↦ by
    split_ifs
    · rw [zSigned_eq, Int.mul_def, hq, hq, zPack_mul, zPack_smul]
    · simp
  unfold mPart
  simp only [Int.add_def]
  rw [hterm 0, hterm 1, hterm 2, zPack_add, zPack_add]
  refine zPack_congr fun x _ ↦ ?_
  simp only [mCoeff, Fin.sum_univ_three]

/-- Entry coefficients bounded by `2^55` give every type-selected product coefficient the uniform
bound `2^121`, accounting for at most three length-601 convolutions. -/
theorem abs_mCoeff_le {Qc : Fin 6 → ℕ → ℤ} (hQ : ∀ s x, |Qc s x| ≤ 2 ^ 55) (I J : Fin 3)
    (τ : Bool) (x : ℕ) : |mCoeff Qc I J τ x| ≤ 2 ^ 121 := by
  unfold mCoeff
  rw [Fin.sum_univ_three]
  have hterm : ∀ i : Fin 3, |(if (entryIsSin (compensationSlot i I) !=
      entryIsSin (compensationSlot i J)) = τ then
        zSign (entryIsSin (compensationSlot i I)) (entryIsSin (compensationSlot i J)) *
          zConv 601 601 (Qc (compensationSlot i I)) (Qc (compensationSlot i J)) x else 0)| ≤
      601 * (2 ^ 55 * 2 ^ 55) := fun i ↦ by
    split_ifs
    · rw [abs_mul, abs_zSign, one_mul]
      exact_mod_cast abs_zConv_le' (by positivity) (hQ _) (hQ _) x
    · simp
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  refine (add_le_add (add_le_add (hterm 0) (hterm 1)) (hterm 2)).trans ?_
  norm_num

/-- **The rounded products `M`.** -/
theorem mRound_eq {q : Fin 6 → ℤ} {Qc : Fin 6 → ℕ → ℤ} (hq : ∀ s, q s = zPack 128 601 (Qc s))
    (hQ : ∀ s x, |Qc s x| ≤ 2 ^ 55) (I J : Fin 3) (τ : Bool) :
    zRound 128 1201 48 (mPart q I J τ) =
      zPack 128 1201 fun x ↦ zShift 48 (mCoeff Qc I J τ x) := by
  have h1201 : zPack 128 1202 (mCoeff Qc I J τ) = zPack 128 1201 (mCoeff Qc I J τ) :=
    zPack_extend (by norm_num) fun x hx hx' ↦ by
      have hx1 : x = 1201 := by omega
      subst hx1
      unfold mCoeff
      refine sum_eq_zero fun i _ ↦ ?_
      split_ifs
      · rw [zConv_eq_zero_of_le _ _ (by norm_num), mul_zero]
      · rfl
  rw [mPart_eq hq, h1201, zRound_zPack (by norm_num) fun x _ ↦ by
    have := abs_mCoeff_le hQ I J τ x
    rw [abs_le] at this
    constructor <;> norm_num <;> linarith [this.1, this.2]]
  refine zPack_congr fun x _ ↦ ?_
  rw [zShift_eq]

/-! ### The kernel rows `N` -/

/-- The coefficients of the rational kernel row `N_IJ` from the rounded parts `mt` of `M` and
the moment row `μc`. -/
def nRatCoeff (mt : Bool → Fin 3 → Fin 3 → ℕ → ℤ) (μc : ℕ → ℤ) (I J : Fin 3) (y : ℕ) : ℤ :=
  zShift 56 (tripleSign I J (ratType I J) *
    zConv 1201 1597 (mt (ratType I J) I J) μc (1200 + y))

/-- The coefficients of the kernel row `N^π_IJ`. -/
def nPiCoeff (mt : Bool → Fin 3 → Fin 3 → ℕ → ℤ) (I J : Fin 3) (y : ℕ) : ℤ :=
  zShift 8 (tripleSign I J (!ratType I J) *
    (mt (!ratType I J) I J (403 + y) - mt (!ratType I J) I J (401 + y)))

/-- Under product magnitude bound `2^62` and moment bound `2^49`, the rational kernel row is the
397-coefficient window of their signed convolution, rounded by 56 bits in the prescribed sign
convention. -/
theorem nRat_eq {mr : Bool → Nine} {mt : Bool → Fin 3 → Fin 3 → ℕ → ℤ} {μ : ℤ} {μc : ℕ → ℤ}
    (hmr : ∀ τ I J, (mr τ).get I J = zPack 128 1201 (mt τ I J))
    (hmt : ∀ τ I J x, |mt τ I J x| ≤ 2 ^ 62) (hμ : μ = zPack 128 1597 μc)
    (hμc : ∀ x, |μc x| ≤ 2 ^ 49) (I J : Fin 3) :
    nRat mr μ I J = zPack 128 397 (nRatCoeff mt μc I J) := by
  set τ := ratType I J
  have hb : ∀ x, |tripleSign I J τ * zConv 1201 1597 (mt τ I J) μc x| ≤ 2 ^ 122 := fun x ↦ by
    rw [abs_mul, abs_tripleSign, one_mul]
    calc _ ≤ ((1201 : ℕ) : ℤ) * (2 ^ 62 * 2 ^ 49) :=
          abs_zConv_le' (by positivity) (hmt τ I J) hμc x
      _ ≤ 2 ^ 122 := by norm_num
  unfold nRat
  rw [hmr, hμ, Int.mul_def, zPack_mul' 128 1201 1597,
    tripleSigned_eq, zPack_smul,
    zRestrict_zPack (by norm_num) (zFits_of_abs_le (g := 122) (by norm_num) fun x _ ↦ hb x)
      (by norm_num),
    zRound_zPack (by norm_num) fun x _ ↦ by
      have := hb (1200 + x)
      rw [abs_le] at this
      constructor <;> norm_num <;> linarith [this.1, this.2]]
  refine zPack_congr fun y _ ↦ ?_
  rw [nRatCoeff, zShift_eq]

/-- Under the product coefficient bound, the π-kernel row packs the signed difference of
coefficients two frequencies apart, rounded by eight bits over its 397 positions. -/
theorem nPi_eq {mr : Bool → Nine} {mt : Bool → Fin 3 → Fin 3 → ℕ → ℤ}
    (hmr : ∀ τ I J, (mr τ).get I J = zPack 128 1201 (mt τ I J))
    (hmt : ∀ τ I J x, |mt τ I J x| ≤ 2 ^ 62) (I J : Fin 3) :
    nPi mr I J = zPack 128 397 (nPiCoeff mt I J) := by
  have hf : ∀ τ, ZFits 128 1201 (mt τ I J) := fun τ ↦
    zFits_of_abs_le (g := 62) (by norm_num) fun x _ ↦ hmt τ I J x
  have hd : ∀ y, |tripleSign I J (!ratType I J) * (mt (!ratType I J) I J (403 + y) -
      mt (!ratType I J) I J (401 + y))| ≤ 2 ^ 63 := fun y ↦ by
    rw [abs_mul, abs_tripleSign, one_mul]
    calc _ ≤ |mt (!ratType I J) I J (403 + y)| + |mt (!ratType I J) I J (401 + y)| :=
          abs_sub _ _
      _ ≤ 2 ^ 62 + 2 ^ 62 := add_le_add (hmt _ _ _ _) (hmt _ _ _ _)
      _ = 2 ^ 63 := by norm_num
  unfold nPi
  simp only [Int.Internal.Linear.sub_fold]
  rw [hmr, zRestrict_zPack (by norm_num) (hf _) (by norm_num),
    zRestrict_zPack (by norm_num) (hf _) (by norm_num), zPack_sub, tripleSigned_eq, zPack_smul,
    zRound_zPack (by norm_num) fun y _ ↦ by
      have := hd y
      rw [abs_le] at this
      constructor <;> norm_num <;> linarith [this.1, this.2]]
  refine zPack_congr fun y _ ↦ ?_
  rw [nPiCoeff, zShift_eq]

/-! ### The rows `h` and the pairing rows -/

/-- The coefficients of the row `h_I` from the kernel rows `nc` and the frame components `pc`. -/
def hCoeff (nc : Fin 3 → Fin 3 → ℕ → ℤ) (pc : Fin 3 → ℕ → ℤ) (I : Fin 3) (r : ℕ) : ℤ :=
  zShift 56 (∑ J : Fin 3, zConv 397 199 (nc I J) (pc J) (198 + r))

/-- Applying a kernel row to the three field components gives their summed convolution window at
`198 + r`, rounded by 56 bits into 199 signed coefficients; the input bounds justify packed
extraction. -/
theorem hRow_eq {N : Nine} {nc : Fin 3 → Fin 3 → ℕ → ℤ} {psi : Fin 3 → ℤ}
    {pc : Fin 3 → ℕ → ℤ} (hN : ∀ I J, N.get I J = zPack 128 397 (nc I J))
    (hnc : ∀ I J x, |nc I J x| ≤ 2 ^ 55) (hpsi : ∀ J, psi J = zPack 128 199 (pc J))
    (hpc : ∀ J x, |pc J x| ≤ 2 ^ 57) (I : Fin 3) :
    hRow N psi I = zPack 128 199 (hCoeff nc pc I) := by
  have hb : ∀ x, |∑ J : Fin 3, zConv 397 199 (nc I J) (pc J) x| ≤ 2 ^ 123 := fun x ↦ by
    rw [Fin.sum_univ_three]
    have hJ : ∀ J, |zConv 397 199 (nc I J) (pc J) x| ≤ 397 * (2 ^ 55 * 2 ^ 57) := fun J ↦
      abs_zConv_le' (by positivity) (hnc I J) (hpc J) x
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    refine (add_le_add (add_le_add (hJ 0) (hJ 1)) (hJ 2)).trans ?_
    norm_num
  unfold hRow
  simp only [Int.add_def, Int.mul_def]
  rw [hN, hN, hN, hpsi, hpsi, hpsi, zPack_mul' 128 397 199,
    zPack_mul' 128 397 199,
    zPack_mul' 128 397 199, zPack_add, zPack_add]
  have hfit : ZFits 128 595 fun x ↦ zConv 397 199 (nc I 0) (pc 0) x +
      zConv 397 199 (nc I 1) (pc 1) x + zConv 397 199 (nc I 2) (pc 2) x :=
    zFits_of_abs_le (g := 123) (by norm_num) fun x _ ↦ by
      have := hb x; rwa [Fin.sum_univ_three] at this
  rw [show (397 + 199 - 1 : ℕ) = 595 from rfl, zRestrict_zPack (by norm_num) hfit (by norm_num),
    zRound_zPack (by norm_num) fun x _ ↦ by
      have := hb (198 + x)
      rw [Fin.sum_univ_three, abs_le] at this
      constructor <;> norm_num <;> linarith [this.1, this.2]]
  refine zPack_congr fun r _ ↦ ?_
  rw [hCoeff, zShift_eq, Fin.sum_univ_three]

/-- The coefficients of the pairing row `[ψ_0 | ψ_1 | ψ_2]`. -/
def uCoeff (pc : Fin 3 → ℕ → ℤ) (x : ℕ) : ℤ :=
  if x < 199 then pc 0 x else if x < 398 then pc 1 (x - 199) else pc 2 (x - 398)

/-- The coefficients of the paired row `[h_2 | h_1 | h_0]` followed, `1194` slots up, by the
same for the `π` part. -/
def vCoeff (hc hpc : Fin 3 → ℕ → ℤ) (x : ℕ) : ℤ :=
  if x < 199 then hc 2 x else if x < 398 then hc 1 (x - 199) else if x < 597 then hc 0 (x - 398)
  else if x < 1194 then 0 else if x < 1393 then hpc 2 (x - 1194)
  else if x < 1592 then hpc 1 (x - 1393) else hpc 0 (x - 1592)

/-- The pairing input row concatenates the three 199-coefficient frame components in forward
component order, producing 597 signed slots. -/
theorem uRow_eq {psi : Fin 3 → ℤ} {pc : Fin 3 → ℕ → ℤ}
    (hpsi : ∀ J, psi J = zPack 128 199 (pc J)) : uRow psi = zPack 128 597 (uCoeff pc) := by
  unfold uRow
  simp only [Int.add_def]
  rw [hpsi, hpsi, hpsi, zUp_zPack, zUp_zPack, zPack_truncate (n := 199) (N := 597) (by norm_num),
    zPack_truncate (n := 199 + 199) (N := 597) (by norm_num), zPack_add, zPack_add]
  refine zPack_congr fun x hx ↦ ?_
  unfold uCoeff
  split_ifs <;> omega

/-- The paired row reverses frame-component order and places the π-part 1194 slots above the
rational block, separating the two convolution outputs in 1791 signed slots. -/
theorem vRow_eq {h hp : Fin 3 → ℤ} {hc hpc : Fin 3 → ℕ → ℤ}
    (hh : ∀ J, h J = zPack 128 199 (hc J)) (hhp : ∀ J, hp J = zPack 128 199 (hpc J)) :
    vRow h hp = zPack 128 1791 (vCoeff hc hpc) := by
  unfold vRow
  simp only [Int.add_def]
  rw [hh, hh, hh, hhp, hhp, hhp, zUp_zPack, zUp_zPack, zUp_zPack, zUp_zPack]
  rw [zPack_truncate (n := 199) (N := 597) (by norm_num) (hc 2),
    zPack_truncate (n := 199 + 199) (N := 597) (by norm_num),
    zPack_truncate (n := 199) (N := 597) (by norm_num) (hpc 2),
    zPack_truncate (n := 199 + 199) (N := 597) (by norm_num), zPack_add, zPack_add, zPack_add,
    zPack_add, zUp_zPack, show (597 + 1194 : ℕ) = 1791 from rfl,
    zPack_truncate (n := 199 + 398) (N := 1791) (by norm_num), zPack_add]
  refine zPack_congr fun x hx ↦ ?_
  unfold vCoeff
  split_ifs <;> first | omega | simp_all [Nat.sub_sub]

/-! ### The pairings -/

/-- The rational part of the pairing of the rows of coefficients `uc` and `vc`. -/
def pairRat (uc vc : ℕ → ℤ) : ℤ := zConv 597 1791 uc vc 596

/-- The part multiplying `π / 2` of the pairing of the rows of coefficients `uc` and `vc`. -/
def pairPi (uc vc : ℕ → ℤ) : ℤ := zConv 597 1791 uc vc 1790

/-- The pairs `(x_i, x_j)`, `i ≤ j`, of a list in the order of `pairsPackedFrom`. -/
def pairList : List (ℤ × ℤ) → List ((ℤ × ℤ) × (ℤ × ℤ))
  | [] => []
  | x :: xs => (x :: xs).map (fun y ↦ (x, y)) ++ pairList xs

/-- Pairing one field with a list adds the corresponding pair-slot contributions in order and
advances the cursor by two slots per partner. -/
theorem foldl_pairStep (pr : ℤ → ℤ → ℕ → ℕ) (x : ℤ × ℤ) (ys : List (ℤ × ℤ)) (acc k : ℕ) :
    ys.foldl (fun (st' : ℕ × ℕ) y ↦ (Nat.add st'.1 (pr x.1 y.2 st'.2), Nat.add st'.2 2))
        (acc, k) =
      (acc + ∑ j ∈ range ys.length, pr x.1 (ys.getD j (0, 0)).2 (k + 2 * j),
        k + 2 * ys.length) := by
  induction ys generalizing acc k with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons, ih, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_eq, Prod.mk.injEq, mul_zero,
      add_zero]
    constructor
    · rw [add_assoc, add_comm (pr x.1 y.2 k)]
      congr 2
      refine sum_congr rfl fun j _ ↦ ?_
      rw [show k + 2 + 2 * j = k + 2 * (j + 1) by ring]
    · ring

/-- The pair packing with any packing function of the pairs. -/
def pairsPackedWith (pr : ℤ → ℤ → ℕ → ℕ) : List (ℤ × ℤ) → ℕ × ℕ → ℕ × ℕ
  | [], st => st
  | x :: xs, st => pairsPackedWith pr xs ((x :: xs).foldl (fun (st' : ℕ × ℕ) y ↦
      (Nat.add st'.1 (pr x.1 y.2 st'.2), Nat.add st'.2 2)) st)

/-- The concrete pair packer is the generic upper-triangular packer instantiated with `pairSlots`,
preserving the initial accumulator and cursor. -/
theorem pairsPackedFrom_eq_with (rows : List (ℤ × ℤ)) (st : ℕ × ℕ) :
    pairsPackedFrom rows st = pairsPackedWith pairSlots rows st := by
  induction rows generalizing st with
  | nil => rfl
  | cons x xs ih => exact ih _

/-- The first block of the upper-triangular pair list pairs its head field with every field from
that head onward, including its diagonal pair. -/
theorem pairList_getD_cons_left {x : ℤ × ℤ} {xs : List (ℤ × ℤ)} {j : ℕ}
    (hj : j < (x :: xs).length) :
    (pairList (x :: xs)).getD j default = (x, (x :: xs).getD j (0, 0)) := by
  change ((x :: xs).map (fun y ↦ (x, y)) ++ pairList xs).getD j default = _
  rw [List.getD_append _ _ _ _ (by rw [List.length_map]; exact hj),
    List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map,
    List.getD_eq_getElem _ _ hj]

/-- After the head-field block, upper-triangular pair lookup is exactly lookup in the tail's pair
list, with the same fallback beyond its end. -/
theorem pairList_getD_cons_right (x : ℤ × ℤ) (xs : List (ℤ × ℤ)) (p : ℕ) :
    (pairList (x :: xs)).getD ((x :: xs).length + p) default = (pairList xs).getD p default := by
  change ((x :: xs).map (fun y ↦ (x, y)) ++ pairList xs).getD ((x :: xs).length + p) default = _
  rw [List.getD_append_right _ _ _ _ (by rw [List.length_map]; omega), List.length_map,
    Nat.add_sub_cancel_left]

/-- Prepending a field adds one diagonal-and-right pair for each field in the enlarged list,
followed by the unchanged pairs of the tail. -/
theorem length_pairList_cons (x : ℤ × ℤ) (xs : List (ℤ × ℤ)) :
    (pairList (x :: xs)).length = (x :: xs).length + (pairList xs).length := by
  change ((x :: xs).map (fun y ↦ (x, y)) ++ pairList xs).length = _
  rw [List.length_append, List.length_map]

/-- **The pair packing.** -/
theorem pairsPackedWith_eq (pr : ℤ → ℤ → ℕ → ℕ) (rows : List (ℤ × ℤ)) (acc k : ℕ) :
    pairsPackedWith pr rows (acc, k) =
      (acc + ∑ p ∈ range (pairList rows).length, pr ((pairList rows).getD p default).1.1
          ((pairList rows).getD p default).2.2 (k + 2 * p),
        k + 2 * (pairList rows).length) := by
  induction rows generalizing acc k with
  | nil => simp [pairsPackedWith, pairList]
  | cons x xs ih =>
    unfold pairsPackedWith
    rw [foldl_pairStep, ih, length_pairList_cons, sum_range_add]
    set n := (x :: xs).length
    simp only [Prod.mk.injEq]
    refine ⟨?_, by ring⟩
    have e1 : ∑ j ∈ range n, pr x.1 ((x :: xs).getD j (0, 0)).2 (k + 2 * j) =
        ∑ j ∈ range n, pr ((pairList (x :: xs)).getD j default).1.1
          ((pairList (x :: xs)).getD j default).2.2 (k + 2 * j) :=
      sum_congr rfl fun j hj ↦ by rw [pairList_getD_cons_left (mem_range.mp hj)]
    have e2 : ∑ p ∈ range (pairList xs).length, pr ((pairList xs).getD p default).1.1
          ((pairList xs).getD p default).2.2 (k + 2 * n + 2 * p) =
        ∑ p ∈ range (pairList xs).length, pr ((pairList (x :: xs)).getD (n + p) default).1.1
          ((pairList (x :: xs)).getD (n + p) default).2.2 (k + 2 * (n + p)) :=
      sum_congr rfl fun p _ ↦ by
        rw [pairList_getD_cons_right x xs p, show k + 2 * n + 2 * p = k + 2 * (n + p) by ring]
    rw [e1, e2, add_assoc]

end NavierStokes.Nonuniqueness.Ball
