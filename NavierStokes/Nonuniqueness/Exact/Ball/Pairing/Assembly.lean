/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Ball.Pairing.Programs
public import NavierStokes.Nonuniqueness.Ball.QMatrix.AssemblySound

/-!
# Blocks of a pairing matrix for any table of radial combinations

## Motivation

The matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 63) has an entry for every
pair of ball modes, about `1.6` million in all, and each is a sum over quadrature nodes. Level 8
computes these sums for its March matrix `Q` a block at a time, with one multiplication of two
long integers for all the entries of a block at a node. Which part of that program depends on
`Q`, and does the rest work for any other `Q`, in particular the November one?

## The idea

A block is the set of pairs of modes of two groups, a group being the modes of one kind and one
degree. At a node the contribution of a frame pair to all entries of the block is a weight times
the outer product of two vectors of radial factors, and the outer product is one product of two
packed rows. The matrix `Q` enters only through the weight, which level 8 reads from one table,
the radial combinations of the March `Q` at the nodes. Here the table is an argument `g`, and
the sums are stated first for an arbitrary weight `w`. Everything about the packed products is
level 8's and is used as it is; only the few statements that mention the table are proved again,
with the same proofs.

## Main results

All for every table `g`, every weight `w`, all node rows, groups, strides and angular rows
(scope: all).

* `accPos`, `accNeg`, `blockExact`: the two accumulators and the exact integer of an entry, for
  a weight `w`.
* `blockCert_entry`: a block certificate that is not `0`, computed from accumulators that are the
  packed sums of `w`, holds every entry within `1/2` of `blockExact / 2 ^ 109`.
* `blockAccOf_eq`, `slot_tileCert`, `tileCert_entry`: for the weight `weightAt`, the
  accumulators `blockAccOf` and the tile certificate `tileCert` of a table `g`, the accumulators
  are the packed sums, a slot of a tile certificate is the certificate of its block, and so
  every entry of a tile is enclosed.

## Relations

The programs `weightAt`, `blockAccOf`, `tileCert` are defined in `Pairing/Programs.lean`.
`blockNode`, `kronAt`, `blockSums`, `blockCert`, `blockSums_eq`, `blockTerms_product` and the
slot lemmas of `kronAt` are level 8's (`NavierStokes/Nonuniqueness/Ball/QMatrix/Assembly.lean`,
`AssemblySound.lean`). Level 8's `weightAt`, `blockAccOf`, `tileCert`, `blockExact` are the case
`g = gAt` of the definitions here (`blockAccOf_gAt`, `tileCert_gAt`, `blockExact_gAt`, all by
`rfl`), and its `blockCert_entry` follows from the one here (the `example` at the end). The
November table is in `ExactCert/Ball/`.

## What stays open

Level 8 keeps its own copies of the statements proved here, so that the released proof stays as
published. Their content is the case `g = gAt` of the statements here.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Ball.Pairing

open CAS.Numerics PDE.Fluid.Stokes.Ball Finset
open NavierStokes.Nonuniqueness.Ball (ModeGroup blockNode cNodeBias augWindow nodeTerms posPart
  negPart blockNode_eq fpCount fpRow fpCol fpWeight selComp posPart_nodeTerms negPart_nodeTerms
  nodeRowAt kronAt blockTerms_product sum_mul_packSlots sum_packSlots kronAt_le kronAt_corner
  kronAt_aSlot kronAt_bSlot kronAt_entry sumsPos sumsNeg blockSums blockSums_eq blockWeightSum
  blockCheck blockCert blockCert_lt listPack slot_listPack rec_zipWith slotMask_eq_packSlots gAt)

/-! ### Accumulators for an arbitrary weight -/

section Weight

variable (w : ℕ → ℕ → ℕ) (S : ℕ) (nodeRow : ℕ → ℕ → ℕ → ℕ) (G G' : ModeGroup)

/-- Slot `q` of the positive accumulator of a block for the weight `w k j` of node `k` and frame
slot pair `j` (stored with the bias `2 ^ 140`), as a sum. -/
def accPos (q : ℕ) : ℕ :=
  ∑ k ∈ range 768, ∑ j ∈ range (fpCount G.kind G'.kind),
    (w k j - 2 ^ 140) * kronAt S nodeRow G G' k j q

/-- Slot `q` of the negative accumulator of a block for the weight `w`, as a sum. -/
def accNeg (q : ℕ) : ℕ :=
  ∑ k ∈ range 768, ∑ j ∈ range (fpCount G.kind G'.kind),
    (2 ^ 140 - w k j) * kronAt S nodeRow G G' k j q

/-- The exact integer `∑ c a b` of entry `(x, y)` of a block over the nodes and frame slot pairs,
with `c = w k j - 2 ^ 140`, `a = a' - 2 ^ 61`, `b = b' - 2 ^ 61` from the stored slots. -/
def blockExact (x y : ℕ) : ℤ :=
  ∑ k ∈ range 768, ∑ j ∈ range (fpCount G.kind G'.kind),
    ((w k j : ℤ) - 2 ^ 140) *
      ((slot 210 (G.start + x) (nodeRowAt nodeRow (fpRow G.kind G'.kind j) k) : ℤ) - 2 ^ 61) *
      ((slot 210 (G'.start + y) (nodeRowAt nodeRow (fpCol G.kind G'.kind j) k) : ℤ) - 2 ^ 61)

variable {w S nodeRow G G'}

/-- The total weight `∑ (w - 2 ^ 140)` of the positive accumulator is its corner slot. -/
theorem accPos_corner (hr : G.size + 1 < S) :
    accPos w S nodeRow G G' (G.size + S * G'.size) =
      ∑ k ∈ range 768, ∑ j ∈ range (fpCount G.kind G'.kind), (w k j - 2 ^ 140) := by
  unfold accPos
  simp only [kronAt_corner hr, mul_one]

/-- The total weight `∑ (2 ^ 140 - w)` of the negative accumulator is its corner slot. -/
theorem accNeg_corner (hr : G.size + 1 < S) :
    accNeg w S nodeRow G G' (G.size + S * G'.size) =
      ∑ k ∈ range 768, ∑ j ∈ range (fpCount G.kind G'.kind), (2 ^ 140 - w k j) := by
  unfold accNeg
  simp only [kronAt_corner hr, mul_one]

/-- Every slot of the positive accumulator is at most its corner weight times `2 ^ 124`. -/
theorem accPos_le (hr : G.size + 1 < S) (hrow : ∀ c p i x, slot 210 x (nodeRow c p i) < 2 ^ 62)
    (q : ℕ) :
    accPos w S nodeRow G G' q ≤ accPos w S nodeRow G G' (G.size + S * G'.size) * 2 ^ 124 := by
  rw [accPos_corner hr]
  unfold accPos
  rw [sum_mul]
  refine sum_le_sum fun k _ ↦ ?_
  rw [sum_mul]
  exact sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ (kronAt_le hrow k j q)

/-- Every slot of the negative accumulator is at most its corner weight times `2 ^ 124`. -/
theorem accNeg_le (hr : G.size + 1 < S) (hrow : ∀ c p i x, slot 210 x (nodeRow c p i) < 2 ^ 62)
    (q : ℕ) :
    accNeg w S nodeRow G G' q ≤ accNeg w S nodeRow G G' (G.size + S * G'.size) * 2 ^ 124 := by
  rw [accNeg_corner hr]
  unfold accNeg
  rw [sum_mul]
  refine sum_le_sum fun k _ ↦ ?_
  rw [sum_mul]
  exact sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ (kronAt_le hrow k j q)

/-- A row marginal of the positive accumulator is at most its corner weight times `2 ^ 62`. -/
theorem accPos_aSlot_le (hr : G.size + 1 < S)
    (hrow : ∀ c p i x, slot 210 x (nodeRow c p i) < 2 ^ 62) {x : ℕ} (hx : x < G.size) :
    accPos w S nodeRow G G' (x + S * G'.size) ≤
      accPos w S nodeRow G G' (G.size + S * G'.size) * 2 ^ 62 := by
  rw [accPos_corner hr]
  unfold accPos
  rw [sum_mul]
  refine sum_le_sum fun k _ ↦ ?_
  rw [sum_mul]
  exact sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _
    (by rw [kronAt_aSlot hr k j hx]; exact (hrow _ _ _ _).le)

/-- A row marginal of the negative accumulator is at most its corner weight times `2 ^ 62`. -/
theorem accNeg_aSlot_le (hr : G.size + 1 < S)
    (hrow : ∀ c p i x, slot 210 x (nodeRow c p i) < 2 ^ 62) {x : ℕ} (hx : x < G.size) :
    accNeg w S nodeRow G G' (x + S * G'.size) ≤
      accNeg w S nodeRow G G' (G.size + S * G'.size) * 2 ^ 62 := by
  rw [accNeg_corner hr]
  unfold accNeg
  rw [sum_mul]
  refine sum_le_sum fun k _ ↦ ?_
  rw [sum_mul]
  exact sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _
    (by rw [kronAt_aSlot hr k j hx]; exact (hrow _ _ _ _).le)

/-- A column marginal of the positive accumulator is at most its corner weight times
`2 ^ 62`. -/
theorem accPos_bSlot_le (hr : G.size + 1 < S)
    (hrow : ∀ c p i x, slot 210 x (nodeRow c p i) < 2 ^ 62) {y : ℕ} (hy : y < G'.size) :
    accPos w S nodeRow G G' (G.size + S * y) ≤
      accPos w S nodeRow G G' (G.size + S * G'.size) * 2 ^ 62 := by
  rw [accPos_corner hr]
  unfold accPos
  rw [sum_mul]
  refine sum_le_sum fun k _ ↦ ?_
  rw [sum_mul]
  exact sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _
    (by rw [kronAt_bSlot hr k j hy]; exact (hrow _ _ _ _).le)

/-- A column marginal of the negative accumulator is at most its corner weight times
`2 ^ 62`. -/
theorem accNeg_bSlot_le (hr : G.size + 1 < S)
    (hrow : ∀ c p i x, slot 210 x (nodeRow c p i) < 2 ^ 62) {y : ℕ} (hy : y < G'.size) :
    accNeg w S nodeRow G G' (G.size + S * y) ≤
      accNeg w S nodeRow G G' (G.size + S * G'.size) * 2 ^ 62 := by
  rw [accNeg_corner hr]
  unfold accNeg
  rw [sum_mul]
  refine sum_le_sum fun k _ ↦ ?_
  rw [sum_mul]
  exact sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _
    (by rw [kronAt_bSlot hr k j hy]; exact (hrow _ _ _ _).le)

/-- For an entry inside both groups, the corrected positive sum minus the corrected negative sum
is the exact integer `blockExact`: the biases `2 ^ 61` of the factors cancel. -/
theorem sums_sub_eq (hr : G.size + 1 < S) {x y : ℕ} (hx : x < G.size) (hy : y < G'.size) :
    (sumsPos S G.size G'.size (accPos w S nodeRow G G') (accNeg w S nodeRow G G') (x + S * y) :
        ℤ) - sumsNeg S G.size G'.size (accPos w S nodeRow G G') (accNeg w S nodeRow G G')
          (x + S * y) = blockExact w nodeRow G G' x y := by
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
  have e : ((w k j - 2 ^ 140 : ℕ) : ℤ) - ((2 ^ 140 - w k j : ℕ) : ℤ) = (w k j : ℤ) - 2 ^ 140 := by
    have : (((2 : ℕ) ^ 140 : ℕ) : ℤ) = 2 ^ 140 := by norm_num
    omega
  generalize ((w k j - 2 ^ 140 : ℕ) : ℤ) = P at e ⊢
  generalize ((2 ^ 140 - w k j : ℕ) : ℤ) = N at e ⊢
  rw [show P = N + ((w k j : ℤ) - 2 ^ 140) by linarith]
  ring

set_option exponentiation.threshold 600 in
/-- **The entries of a certified block**, for any weight `w`. If the accumulators are the packed
sums of `w` and the block certificate computed from them is not `0`, then slot `3 + x + S y` of
the certificate is the entry `(x, y)` rounded: within `1/2` of `∑ c a b / 2 ^ 109`, plus
`2 ^ 63`. This is level 8's `blockCert_entry` with the weight as an argument. -/
theorem blockCert_entry {d : ℕ} {acc : ℕ × ℕ} (hr : G.size + 1 < S) (hs : G'.size + 1 < S)
    (hrow : ∀ c p i x, slot 210 x (nodeRow c p i) < 2 ^ 62)
    (hacc : acc = (packSlots 210 (S * (G'.size + 1)) (accPos w S nodeRow G G'),
      packSlots 210 (S * (G'.size + 1)) (accNeg w S nodeRow G G')))
    (h : blockCert S G.size G'.size d acc ≠ 0) {x y : ℕ} (hx : x < G.size) (hy : y < G'.size) :
    |((slot 64 (3 + (x + S * y)) (blockCert S G.size G'.size d acc) : ℤ) - 2 ^ 63 : ℝ) -
        (blockExact w nodeRow G G' x y : ℝ) / 2 ^ 109| ≤ 1 / 2 := by
  unfold blockCert at h ⊢
  simp only at h ⊢
  rw [hacc] at h ⊢
  have hexact := sums_sub_eq (w := w) (nodeRow := nodeRow) hr hx hy
  have e3 := fun {x'} (hx' : x' < G.size) ↦ accPos_aSlot_le (w := w) (G' := G') hr hrow hx'
  have e4 := fun {x'} (hx' : x' < G.size) ↦ accNeg_aSlot_le (w := w) (G' := G') hr hrow hx'
  have e5 := fun {y'} (hy' : y' < G'.size) ↦ accPos_bSlot_le (w := w) (G := G) hr hrow hy'
  have e6 := fun {y'} (hy' : y' < G'.size) ↦ accNeg_bSlot_le (w := w) (G := G) hr hrow hy'
  have e1 := accPos_le (w := w) (G := G) (G' := G') hr hrow
  have e2 := accNeg_le (w := w) (G := G) (G' := G') hr hrow
  set r := G.size
  set s := G'.size
  set Fp := accPos w S nodeRow G G'
  set Fn := accNeg w S nodeRow G G'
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
  have hZqZ : (Zf q : ℤ) - slotBias 210 = blockExact w nodeRow G G' x y := by
    rw [← hexact]
    have hZ : (Zf q : ℤ) = sumsPos S r s Fp Fn q + 2 ^ 209 - sumsNeg S r s Fp Fn q := by
      simp only [hZf, hqr, ↓reduceIte]
      rw [Nat.cast_sub (hle q hq hqr)]
      push_cast
      ring
    rw [hZ, show slotBias 210 = 2 ^ 209 by rw [slotBias_eq]; norm_num]
    push_cast
    ring
  have hZq : ((Zf q : ℤ) - slotBias 210 : ℝ) = (blockExact w nodeRow G G' x y : ℝ) := by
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

end Weight

/-! ### Blocks and tiles from a table of radial combinations -/

section Table

variable (g : ℕ → Fin 6 → ℕ)

/-- The terms of node `k` of a block. -/
def blockTerms (S : ℕ) (nodeRow : ℕ → ℕ → ℕ → ℕ) (G G' : ModeGroup) (t : List (ℕ × ℕ))
    (k : ℕ) : List (ℕ × ℕ) :=
  nodeTerms G.kind G'.kind t (g k) (fun e ↦ cNodeBias (g k e))
    (augWindow (nodeRow 0 (k / 32) (k % 32)) G.start G.size)
    (augWindow (nodeRow 1 (k / 32) (k % 32)) G.start G.size)
    (spreadSlots 210 S (G'.size + 1) (augWindow (nodeRow 0 (k / 32) (k % 32)) G'.start G'.size))
    (spreadSlots 210 S (G'.size + 1) (augWindow (nodeRow 1 (k / 32) (k % 32)) G'.start G'.size))

/-- The block recursion over the first `m` nodes is the pair of the positive and the negative
sums of the node terms. -/
theorem blockAccUpTo_eq (S : ℕ) (nodeRow : ℕ → ℕ → ℕ → ℕ) (G G' : ModeGroup)
    (t : List (ℕ × ℕ)) (m : ℕ) :
    blockAccUpTo g S nodeRow G G' t m =
      (∑ k ∈ range m, posPart (blockTerms g S nodeRow G G' t k),
        ∑ k ∈ range m, negPart (blockTerms g S nodeRow G G' t k)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hs : blockAccUpTo g S nodeRow G G' t (m + 1) =
        blockNode G.kind G'.kind t (g m) (fun e ↦ cNodeBias (g m e))
          (augWindow (nodeRow 0 (m / 32) (m % 32)) G.start G.size)
          (augWindow (nodeRow 1 (m / 32) (m % 32)) G.start G.size)
          (spreadSlots 210 S (G'.size + 1)
            (augWindow (nodeRow 0 (m / 32) (m % 32)) G'.start G'.size))
          (spreadSlots 210 S (G'.size + 1)
            (augWindow (nodeRow 1 (m / 32) (m % 32)) G'.start G'.size))
          (blockAccUpTo g S nodeRow G G' t m) := rfl
    rw [hs, ih, blockNode_eq, sum_range_succ, sum_range_succ]
    rfl

/-- **The accumulators of a block are packed sums.** With strides that hold both augmented
windows, the two accumulators computed from the table `g` are the packed rows of the positive
and the negative sums of the weight `weightAt g`. -/
theorem blockAccOf_eq {S : ℕ} (nodeRow : ℕ → ℕ → ℕ → ℕ) (G G' : ModeGroup)
    (t : List (ℕ × ℕ)) (hr : G.size + 1 ≤ S) (hs : G'.size + 1 < S) :
    blockAccOf g S nodeRow G G' t =
      (packSlots 210 (S * (G'.size + 1)) (accPos (weightAt g G G' t) S nodeRow G G'),
        packSlots 210 (S * (G'.size + 1)) (accNeg (weightAt g G G' t) S nodeRow G G')) := by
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

/-- The accumulators of a tile are those of its blocks. -/
theorem tileAccsUpTo_eq (S : ℕ) (nodeRow : ℕ → ℕ → ℕ → ℕ) (G : ModeGroup)
    (cols : List (ModeGroup × List (ℕ × ℕ))) (m : ℕ) :
    tileAccsUpTo g S nodeRow G cols m =
      cols.map fun c ↦ blockAccUpTo g S nodeRow G c.1 c.2 m := by
  unfold tileAccsUpTo blockAccUpTo
  exact rec_zipWith (fun k (c : ModeGroup × List (ℕ × ℕ)) s ↦ blockNode G.kind c.1.kind c.2
    (g k) (fun e ↦ cNodeBias (g k e))
    (augWindow (nodeRow 0 (k / 32) (k % 32)) G.start G.size)
    (augWindow (nodeRow 1 (k / 32) (k % 32)) G.start G.size)
    (spreadSlots 210 S (c.1.size + 1) (augWindow (nodeRow 0 (k / 32) (k % 32)) c.1.start c.1.size))
    (spreadSlots 210 S (c.1.size + 1) (augWindow (nodeRow 1 (k / 32) (k % 32)) c.1.start c.1.size))
    s) cols (0, 0) m

/-- One pass over the `768` nodes gives the accumulators of the single blocks of the tile. -/
theorem tileAccs_eq (S : ℕ) (nodeRow : ℕ → ℕ → ℕ → ℕ) (G : ModeGroup)
    (cols : List (ModeGroup × List (ℕ × ℕ))) :
    tileAccs g S nodeRow G cols = cols.map fun c ↦ blockAccOf g S nodeRow G c.1 c.2 :=
  tileAccsUpTo_eq g S nodeRow G cols 768

/-- Slot `j` of a tile certificate is the certificate of block `j` of the tile. -/
theorem slot_tileCert {S d W : ℕ} {nodeRow : ℕ → ℕ → ℕ → ℕ} {G : ModeGroup}
    {cols : List (ModeGroup × List (ℕ × ℕ))} (hW : ∀ c ∈ cols, 64 * (3 + S * c.1.size) ≤ W)
    {j : ℕ} (hj : j < cols.length) :
    slot W j (tileCert g S d W nodeRow G cols) =
      blockCert S G.size cols[j].1.size d (blockAccOf g S nodeRow G cols[j].1 cols[j].2) := by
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

/-- **The entries of a block of a tile.** If the certificate of the block of `G` and `G'` computed
from the table `g` is not `0`, slot `3 + x + S y` of it is the entry `(x, y)` rounded: within
`1/2` of `blockExact (weightAt g G G' t) / 2 ^ 109`, plus `2 ^ 63`. -/
theorem tileCert_entry {S d : ℕ} {nodeRow : ℕ → ℕ → ℕ → ℕ} {G G' : ModeGroup}
    {t : List (ℕ × ℕ)} (hr : G.size + 1 < S) (hs : G'.size + 1 < S)
    (hrow : ∀ c p i x, slot 210 x (nodeRow c p i) < 2 ^ 62)
    (h : blockCert S G.size G'.size d (blockAccOf g S nodeRow G G' t) ≠ 0) {x y : ℕ}
    (hx : x < G.size) (hy : y < G'.size) :
    |((slot 64 (3 + (x + S * y))
        (blockCert S G.size G'.size d (blockAccOf g S nodeRow G G' t)) : ℤ) - 2 ^ 63 : ℝ) -
        (blockExact (weightAt g G G' t) nodeRow G G' x y : ℝ) / 2 ^ 109| ≤ 1 / 2 :=
  blockCert_entry hr hs hrow (blockAccOf_eq g nodeRow G G' t hr.le hs) h hx hy

end Table

/-! ### Level 8's table -/

/-- Level 8's accumulators are those of its table `gAt`. -/
theorem blockAccOf_gAt (S : ℕ) (nodeRow : ℕ → ℕ → ℕ → ℕ) (G G' : ModeGroup) (t : List (ℕ × ℕ)) :
    NavierStokes.Nonuniqueness.Ball.blockAccOf S nodeRow G G' t =
      blockAccOf gAt S nodeRow G G' t :=
  rfl

/-- Level 8's tile certificate is that of its table `gAt`. -/
theorem tileCert_gAt (S d W : ℕ) (nodeRow : ℕ → ℕ → ℕ → ℕ) (G : ModeGroup)
    (cols : List (ModeGroup × List (ℕ × ℕ))) :
    NavierStokes.Nonuniqueness.Ball.tileCert S d W nodeRow G cols =
      tileCert gAt S d W nodeRow G cols := by
  unfold NavierStokes.Nonuniqueness.Ball.tileCert tileCert
  rw [NavierStokes.Nonuniqueness.Ball.tileAccs_eq, tileAccs_eq]
  simp only [blockAccOf_gAt]

/-- Level 8's exact integer of an entry is that of its weight. -/
theorem blockExact_gAt (nodeRow : ℕ → ℕ → ℕ → ℕ) (G G' : ModeGroup) (t : List (ℕ × ℕ))
    (x y : ℕ) :
    NavierStokes.Nonuniqueness.Ball.blockExact nodeRow G G' t x y =
      blockExact (weightAt gAt G G' t) nodeRow G G' x y :=
  rfl

/-- Level 8's `blockCert_entry` is the case of its table. -/
example {S d : ℕ} {nodeRow : ℕ → ℕ → ℕ → ℕ} {G G' : ModeGroup} {t : List (ℕ × ℕ)}
    (hr : G.size + 1 < S) (hs : G'.size + 1 < S)
    (hrow : ∀ c p i x, slot 210 x (nodeRow c p i) < 2 ^ 62)
    (h : blockCert S G.size G'.size d
      (NavierStokes.Nonuniqueness.Ball.blockAccOf S nodeRow G G' t) ≠ 0) {x y : ℕ}
    (hx : x < G.size) (hy : y < G'.size) :
    |((slot 64 (3 + (x + S * y)) (blockCert S G.size G'.size d
        (NavierStokes.Nonuniqueness.Ball.blockAccOf S nodeRow G G' t)) : ℤ) - 2 ^ 63 : ℝ) -
        (NavierStokes.Nonuniqueness.Ball.blockExact nodeRow G G' t x y : ℝ) / 2 ^ 109| ≤ 1 / 2 :=
  tileCert_entry gAt hr hs hrow h hx hy

end NavierStokes.Nonuniqueness.Exact.Ball.Pairing
