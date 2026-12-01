/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Transport.RowPrograms
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Laurent.GramSpec
public import NavierStokes.Nonuniqueness.Ball.QGram.NodeSound
public import NavierStokes.Nonuniqueness.Ball.QGram.QRowsSound

/-!
# The entries of the rows of the forcing program


## Motivation

The kernel program of the forcing rows (`Exact/Transport/RowPrograms.lean`) works on packed
signed rows. Which integers are the entries of each of its rows, as functions of the entries of
the cosine parts of the two fields?

## The idea

A packed signed row is `zPack W n c = ∑ c_q 2^(W q)`. Sums, integer multiples and shifts of rows
are rows of the sums, multiples and shifts of the entries, a product is the row of the
convolution, and a rounding is the row of the rounded entries when every entry fits its slot
(SymLean). So each row of the program is `zPack` of an explicit entry function: `prodVal` for a
rounded product of two parts, `transportVal` for the three rows of a transport, `forcingVal`
for the rounded forcing rows, `pairXVal`, `pairYVal` for the pairing rows. The entry of two
fields is then the double sum of level 8's moment form (`forcingEntryVal`, with level 8's
`uVal`).

## Main results

All for every slot width, every window and all entries, under the stated sizes (scope: all).

* `cosVal`, `sinSqVal`, `prodVal`, `transportVal`, `forcingVal`, `pairXVal`, `pairYVal`,
  `forcingEntryVal`, `Parts.IsPack`, `firstPartVals`: the entries. A row moved up by `k` slots
  is level 8's `Ball.shiftRow`.
* `prodVal_eq_zero`, `zOfBiased_eq_zPack`, `zSlot_zPack`, `zProd_zPack`,
  `zUp_zPack_of_supp`, `zCos_zPack`, `zSinSq_zPack`: the steps on packed rows.
* `transportRows_fst_eq`, `transportRows_snd_eq`, `transportRows_thd_eq`: the three rows of a
  transport are the rows of `transportVal`.
* `firstParts_isPack`, `LaurentKernel.parts_isPack`, `Parts.IsPack.add`: the parts of the
  program are packed rows.

## Relations

SymLean's `zPack`, `zPack_mul`, `zRound_zPack`, `zRestrict_zPack`, `zUp_zPack`, `zPack_extend`,
`zConv` (`CAS/Numerics/PackedSignedRows.lean`); level 8's `signedSlot_cosPart`, `cosPart_lt`
(`Profile/FiniteRank/Laurent/ProgramSpec.lean`), `uVal` (`Laurent/GramSpec.lean`),
`Ball.shiftRow` (`Ball/QGram/QRowsSound.lean`), `Ball.zShift_zero`. `zSlot_zPack`
and `zOfBiased_eq_zPack` are general facts about packed rows and are candidates for SymLean.
The real values of these entries are in `Exact/Transport/RowValues.lean`.

## What stays open

The entries of the pairing rows (`forcingPair`), of an entry (`pairEntry`) and what a passed
`forcingRowCheck` gives (`forcingRowCheck_spec`) are not here: they are in
`Exact/Transport/RowCheckSpec.lean`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.Laurent

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball (shiftRow)

/-! ### The entries -/

/-- The entries of `2 cos θ` times a centered row: the centre moves up by one slot. -/
def cosVal (c : ℕ → ℤ) (q : ℕ) : ℤ := c q + shiftRow 2 c q

/-- The entries of `4 sin² θ` times a centered row: the centre moves up by two slots. -/
def sinSqVal (c : ℕ → ℤ) (q : ℕ) : ℤ := 2 * shiftRow 2 c q - c q - shiftRow 4 c q

/-- The entries of the rounded product of two rows of `n` slots: the convolution, rounded from
`2^s` to `1`. -/
def prodVal (n s : ℕ) (c d : ℕ → ℤ) (q : ℕ) : ℤ := zShift s (zConv n n c d q)

/-- The entries of the three rows of `transportRows`, for the entries `a v`, `b v` of the parts
of the transporting and of the transported field (parts of `n` slots, products rounded by
`2^s`): four times the polynomials `P₀, P₁, P₂` of the transport, with the words `ρa`, `ρb`,
`cb`. -/
def transportVal (n s : ℕ) (ρa ρb cb : ℤ) (a b : ℕ → ℕ → ℤ) (k q : ℕ) : ℤ :=
  match k with
  | 0 => 4 * ρa * shiftRow 2 (prodVal n s (a 0) (b 3)) q -
      4 * ρb * shiftRow 2 (prodVal n s (a 0) (b 0)) q +
      cb * sinSqVal (fun i ↦ prodVal n s (a 1) (b 6) i - prodVal n s (a 1) (b 1) i -
        prodVal n s (a 9) (b 9) i) q
  | 1 => 4 * ρa * shiftRow 2 (prodVal n s (a 0) (b 4)) q -
      4 * ρb * shiftRow 2 (prodVal n s (a 0) (b 1)) q +
      4 * cb * shiftRow 2 (fun i ↦ prodVal n s (a 1) (b 7) i + prodVal n s (a 1) (b 0) i) q -
      2 * cb * shiftRow 1 (cosVal (prodVal n s (a 9) (b 9))) q
  | _ => 4 * ρa * shiftRow 2 (prodVal n s (a 0) (b 5)) q -
      4 * ρb * shiftRow 2 (prodVal n s (a 0) (b 9)) q +
      4 * cb * shiftRow 2 (fun i ↦ prodVal n s (a 1) (b 8) i + prodVal n s (a 9) (b 0) i) q +
      2 * cb * shiftRow 1 (cosVal (prodVal n s (a 9) (b 1))) q

/-- The entries of the rounded forcing row `k` of the fields with the part entries `φ` and `e`:
the sum of the two transports, rounded from `2^s₂` to `1`. -/
def forcingVal (n s₁ s₂ : ℕ) (ρa ρb cb : ℤ) (φ e : ℕ → ℕ → ℤ) (k q : ℕ) : ℤ :=
  zShift s₂ (transportVal n s₁ ρa ρb cb φ e k q + transportVal n s₁ ρa ρb cb e φ k q)

/-- The entries of the forcing row `k` on the pairing window: `PairRows.x0`, `x1`, `x2`. -/
def pairXVal (n s₁ s₂ : ℕ) (ρa ρb cb : ℤ) (φ e : ℕ → ℕ → ℤ) (k : ℕ) : ℕ → ℤ :=
  shiftRow 2 (forcingVal n s₁ s₂ ρa ρb cb φ e k)

/-- The entries of the row that is paired with the forcing row `k` through the moments: four
times the row `0`, and `4 sin² θ` times the rows `1` and `2`. -/
def pairYVal (n s₁ s₂ : ℕ) (ρa ρb cb : ℤ) (φ e : ℕ → ℕ → ℤ) (k : ℕ) : ℕ → ℤ :=
  if k = 0 then fun q ↦ 4 * shiftRow 2 (forcingVal n s₁ s₂ ρa ρb cb φ e 0) q
  else sinSqVal (forcingVal n s₁ s₂ ρa ρb cb φ e k)

/-- The entry of two fields from the rows `ξ k` of one and `η k` of the other, `k < 3`: level 8's
moment form `∑ₜ ξₜ u_{qp-1-t}` of the program `K`, summed over the three rows. -/
def forcingEntryVal (K : LaurentKernel) (ξ η : ℕ → ℕ → ℤ) : ℤ :=
  ∑ k ∈ range 3, ∑ t ∈ range K.qp, ξ k t * K.uVal (η k) (K.qp - 1 - t)

/-- The nine parts are the packed rows of the entries `a v`, rows of `n` slots of width `W`. -/
structure Parts.IsPack (W n : ℕ) (p : Parts) (a : ℕ → ℕ → ℤ) : Prop where
  /-- The radial table. -/
  p0 : p.p0 = zPack W n (a 0)
  /-- The polar table over `sin θ`. -/
  p1 : p.p1 = zPack W n (a 1)
  /-- The `β`-derivative of the radial table. -/
  p3 : p.p3 = zPack W n (a 3)
  /-- The `β`-derivative of the polar table over `sin θ`. -/
  p4 : p.p4 = zPack W n (a 4)
  /-- The `β`-derivative of the swirl table over `sin θ`. -/
  p5 : p.p5 = zPack W n (a 5)
  /-- The `θ`-derivative of the radial table over `sin θ`. -/
  p6 : p.p6 = zPack W n (a 6)
  /-- The `θ`-derivative of the polar table. -/
  p7 : p.p7 = zPack W n (a 7)
  /-- The `θ`-derivative of the swirl table. -/
  p8 : p.p8 = zPack W n (a 8)
  /-- The swirl table over `sin θ`. -/
  p9 : p.p9 = zPack W n (a 9)

/-- The entries of `firstParts W T fh f gh g dfh dg`: one or two nonzero slots a part. -/
def firstPartVals (T : ℕ) (fh f gh g dfh dg : ℤ) (v i : ℕ) : ℤ :=
  match v with
  | 0 => if i = T - 1 ∨ i = T + 1 then fh else 0
  | 1 => if i = T then g else 0
  | 3 => if i = T - 1 ∨ i = T + 1 then dfh else 0
  | 4 => if i = T then dg else 0
  | 6 => if i = T then -f else 0
  | 7 => if i = T - 1 ∨ i = T + 1 then gh else 0
  | _ => 0

/-! ### Steps on packed rows -/

/-- The rounded product of two rows of `n` slots has no entry from the slot `2n - 1` on. -/
theorem prodVal_eq_zero {n s : ℕ} (hs : 1 ≤ s) (c d : ℕ → ℤ) {q : ℕ} (hq : n + n ≤ q + 1) :
    prodVal n s c d q = 0 := by
  rw [prodVal, zConv_eq_zero_of_le c d hq, Ball.zShift_zero hs]

/-- A row moved up by `k` slots has no entry from the slot `N + k` on, if the row has none from
`N` on. -/
theorem shiftRow_eq_zero {k N : ℕ} {c : ℕ → ℤ} (hc : ∀ q, N ≤ q → c q = 0) {q : ℕ}
    (hq : N + k ≤ q) : shiftRow k c q = 0 := by
  rw [shiftRow, ite_eq_left (by omega : k ≤ q)]
  exact hc _ (by omega)

/-- `2 cos θ` times a row has no entry from the slot `N + 2` on, if the row has none from `N`
on. -/
theorem cosVal_eq_zero {N : ℕ} {c : ℕ → ℤ} (hc : ∀ q, N ≤ q → c q = 0) {q : ℕ}
    (hq : N + 2 ≤ q) : cosVal c q = 0 := by
  rw [cosVal, hc q (by omega), shiftRow_eq_zero hc hq, add_zero]

/-- **A biased row is the packed row of its signed slots**, for every positive width and every
row of `n` slots. -/
theorem zOfBiased_eq_zPack {W n x : ℕ} (hW : 0 < W) (hx : x < 2 ^ (W * n)) :
    zOfBiased W n x = zPack W n fun i ↦ signedSlot W i x := by
  have hb : (slotBias W : ℤ) = 2 ^ (W - 1) := by
    obtain ⟨w, rfl⟩ : ∃ w, W = w + 1 := ⟨W - 1, by omega⟩
    rw [slotBias_succ, Nat.add_sub_cancel, Nat.cast_pow, Nat.cast_ofNat]
  have hfit : ZFits W n fun i ↦ signedSlot W i x := fun q _ ↦ by
    have h1 : ((slot W q x : ℕ) : ℤ) < 2 ^ W := by exact_mod_cast slot_lt W q x
    have h0 : (0 : ℤ) ≤ ((slot W q x : ℕ) : ℤ) := Int.natCast_nonneg _
    have h2 : (2 : ℤ) ^ W = 2 * 2 ^ (W - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    simp only [signedSlot]
    rw [hb]
    constructor <;> linarith
  have key := zPack_add_zBias hW hfit
  have hfun : (fun q ↦ (signedSlot W q x + 2 ^ (W - 1)).toNat) = fun q ↦ slot W q x := by
    funext q
    rw [signedSlot, hb, sub_add_cancel, Int.toNat_natCast]
  beta_reduce at key
  rw [hfun, packSlots_slot hx] at key
  unfold zOfBiased
  change (x : ℤ) - zBias W n = _
  linarith

/-- **A slot of a packed signed row is its entry**, for entries that fit their slots. -/
theorem zSlot_zPack {W n k : ℕ} (hW : 0 < W) {c : ℕ → ℤ} (h : ZFits W n c) (hk : k < n) :
    zSlot W n k (zPack W n c) = c k := by
  have h0 : 0 ≤ c k + 2 ^ (W - 1) := by linarith [(h k hk).1]
  unfold zSlot
  rw [zPack_biased_toNat hW h, slot_packed_eq (toNat_slots_lt hW h), ite_eq_left hk,
    Int.subNatNat_eq_coe, Int.toNat_of_nonneg h0]
  simp only [Nat.pow_eq, Nat.sub_eq]
  push_cast
  ring

/-- **The rounded product of two packed rows** is the packed row of the rounded convolution,
when every entry of the convolution fits its slot with the rounding offset. -/
theorem zProd_zPack {W n s : ℕ} (hsW : s + 1 ≤ W) {c d : ℕ → ℤ}
    (h : ∀ q < n + n, -2 ^ (W - 1) ≤ zConv n n c d q ∧
      zConv n n c d q + 2 ^ (s - 1) < 2 ^ (W - 1)) :
    zProd W n s (zPack W n c) (zPack W n d) = zPack W (n + n) (prodVal n s c d) := by
  unfold zProd
  change zRound W (2 * n) s (zPack W n c * zPack W n d) = _
  rw [zPack_mul, two_mul, zRound_zPack hsW h]
  exact zPack_congr fun q _ ↦ (zShift_eq s _).symm

/-- The rounded product of two packed rows as a row of `m ≥ 2n` slots. -/
theorem zProd_zPack_extend {W n s m : ℕ} (hsW : s + 1 ≤ W) (hs : 1 ≤ s) (hm : n + n ≤ m)
    {c d : ℕ → ℤ} (h : ∀ q < n + n, -2 ^ (W - 1) ≤ zConv n n c d q ∧
      zConv n n c d q + 2 ^ (s - 1) < 2 ^ (W - 1)) :
    zProd W n s (zPack W n c) (zPack W n d) = zPack W m (prodVal n s c d) := by
  rw [zProd_zPack hsW h]
  exact (zPack_extend hm fun q hq _ ↦ prodVal_eq_zero hs c d (by omega)).symm

/-- **A packed row moved up by `k` slots** inside `m` slots, for a row without entries from the
slot `N` on, `N + k ≤ m`. -/
theorem zUp_zPack_of_supp (W k : ℕ) {N m : ℕ} {c : ℕ → ℤ} (hc : ∀ q, N ≤ q → c q = 0)
    (hN : N + k ≤ m) : zUp W k (zPack W m c) = zPack W m (shiftRow k c) := by
  have h1 : zPack W m c = zPack W N c := zPack_extend (by omega) fun q hq _ ↦ hc q hq
  have h2 : zPack W m (shiftRow k c) = zPack W (N + k) (shiftRow k c) :=
    zPack_extend hN fun q hq _ ↦ shiftRow_eq_zero hc hq
  rw [h1, h2, zUp_zPack]
  rfl

/-- **`2 cos θ` times a packed row** inside `m` slots, for a row without entries from the slot
`N` on, `N + 2 ≤ m`. -/
theorem zCos_zPack (W : ℕ) {N m : ℕ} {c : ℕ → ℤ} (hc : ∀ q, N ≤ q → c q = 0)
    (hN : N + 2 ≤ m) : zCos W (zPack W m c) = zPack W m (cosVal c) := by
  unfold zCos
  change zPack W m c + zUp W 2 (zPack W m c) = _
  rw [zUp_zPack_of_supp W 2 hc hN, zPack_add]
  rfl

/-- **`4 sin² θ` times a packed row** inside `m` slots, for a row without entries from the slot
`N` on, `N + 4 ≤ m`. -/
theorem zSinSq_zPack (W : ℕ) {N m : ℕ} {c : ℕ → ℤ} (hc : ∀ q, N ≤ q → c q = 0)
    (hN : N + 4 ≤ m) : zSinSq W (zPack W m c) = zPack W m (sinSqVal c) := by
  unfold zSinSq
  change 2 * zUp W 2 (zPack W m c) - (zPack W m c + zUp W 4 (zPack W m c)) = _
  rw [zUp_zPack_of_supp W 2 (m := m) hc (by omega), zUp_zPack_of_supp W 4 hc hN, zPack_smul,
    zPack_add, zPack_sub]
  refine zPack_congr fun q _ ↦ ?_
  change 2 * shiftRow 2 c q - (c q + shiftRow 4 c q) = 2 * shiftRow 2 c q - c q - shiftRow 4 c q
  ring

/-! ### The rows of a transport -/

section Transport

variable {W n s : ℕ} {ρa ρb cb : ℤ} {a b : Parts} {α β : ℕ → ℕ → ℤ}

/-- The first row of `transportRows` in the notation of a ring. -/
theorem transportRows_fst (W n s : ℕ) (ρa ρb cb : ℤ) (a b : Parts) :
    (transportRows W n s ρa ρb cb a b).1 =
      4 * ρa * zUp W 2 (zProd W n s a.p0 b.p3) - 4 * ρb * zUp W 2 (zProd W n s a.p0 b.p0) +
        cb * zSinSq W (zProd W n s a.p1 b.p6 - zProd W n s a.p1 b.p1 - zProd W n s a.p9 b.p9) :=
  rfl

/-- The second row of `transportRows` in the notation of a ring. -/
theorem transportRows_snd (W n s : ℕ) (ρa ρb cb : ℤ) (a b : Parts) :
    (transportRows W n s ρa ρb cb a b).2.1 =
      4 * ρa * zUp W 2 (zProd W n s a.p0 b.p4) - 4 * ρb * zUp W 2 (zProd W n s a.p0 b.p1) +
        4 * cb * zUp W 2 (zProd W n s a.p1 b.p7 + zProd W n s a.p1 b.p0) -
        2 * cb * zUp W 1 (zCos W (zProd W n s a.p9 b.p9)) :=
  rfl

/-- The third row of `transportRows` in the notation of a ring. -/
theorem transportRows_thd (W n s : ℕ) (ρa ρb cb : ℤ) (a b : Parts) :
    (transportRows W n s ρa ρb cb a b).2.2 =
      4 * ρa * zUp W 2 (zProd W n s a.p0 b.p5) - 4 * ρb * zUp W 2 (zProd W n s a.p0 b.p9) +
        4 * cb * zUp W 2 (zProd W n s a.p1 b.p8 + zProd W n s a.p9 b.p0) +
        2 * cb * zUp W 1 (zCos W (zProd W n s a.p9 b.p1)) :=
  rfl

/-- The rounded product of the part `v` of `a` and the part `w` of `b` as a row of `2n + 4`
slots, for packed parts whose convolutions fit. -/
theorem zProd_parts (hsW : s + 1 ≤ W) (hs : 1 ≤ s)
    (hfit : ∀ v w, ∀ q < n + n, -2 ^ (W - 1) ≤ zConv n n (α v) (β w) q ∧
      zConv n n (α v) (β w) q + 2 ^ (s - 1) < 2 ^ (W - 1)) {x y : ℤ} (v w : ℕ)
    (hx : x = zPack W n (α v)) (hy : y = zPack W n (β w)) :
    zProd W n s x y = zPack W (n + n + 4) (prodVal n s (α v) (β w)) := by
  rw [hx, hy]
  exact zProd_zPack_extend hsW hs (by omega) (hfit v w)

/-- **The first row of a transport** is the packed row of `transportVal … 0`, a row of `2n + 4`
slots, for packed parts whose convolutions fit their slots. -/
theorem transportRows_fst_eq (hsW : s + 1 ≤ W) (hs : 1 ≤ s) (ha : a.IsPack W n α)
    (hb : b.IsPack W n β)
    (hfit : ∀ v w, ∀ q < n + n, -2 ^ (W - 1) ≤ zConv n n (α v) (β w) q ∧
      zConv n n (α v) (β w) q + 2 ^ (s - 1) < 2 ^ (W - 1)) :
    (transportRows W n s ρa ρb cb a b).1 =
      zPack W (n + n + 4) (transportVal n s ρa ρb cb α β 0) := by
  have hS : ∀ v w q, n + n ≤ q → prodVal n s (α v) (β w) q = 0 := fun v w q hq ↦
    prodVal_eq_zero hs _ _ (by omega)
  have hsin : zSinSq W (zPack W (n + n + 4) fun q ↦ prodVal n s (α 1) (β 6) q -
        prodVal n s (α 1) (β 1) q - prodVal n s (α 9) (β 9) q) =
      zPack W (n + n + 4) (sinSqVal fun q ↦ prodVal n s (α 1) (β 6) q -
        prodVal n s (α 1) (β 1) q - prodVal n s (α 9) (β 9) q) :=
    zSinSq_zPack W (N := n + n) (fun q hq ↦ by
      simp only [hS 1 6 q hq, hS 1 1 q hq, hS 9 9 q hq, sub_self]) (by omega)
  rw [transportRows_fst, zProd_parts hsW hs hfit 0 3 ha.p0 hb.p3,
    zProd_parts hsW hs hfit 0 0 ha.p0 hb.p0, zProd_parts hsW hs hfit 1 6 ha.p1 hb.p6,
    zProd_parts hsW hs hfit 1 1 ha.p1 hb.p1, zProd_parts hsW hs hfit 9 9 ha.p9 hb.p9,
    zUp_zPack_of_supp W 2 (N := n + n) (m := n + n + 4) (hS 0 3) (by omega),
    zUp_zPack_of_supp W 2 (N := n + n) (m := n + n + 4) (hS 0 0) (by omega),
    zPack_sub, zPack_sub, hsin, zPack_smul, zPack_smul, zPack_smul, zPack_sub, zPack_add]
  -- the entries after the rewrites are those of `transportVal … 0` by `rfl`
  exact zPack_congr fun q _ ↦ rfl

/-- **The second row of a transport** is the packed row of `transportVal … 1`. -/
theorem transportRows_snd_eq (hsW : s + 1 ≤ W) (hs : 1 ≤ s) (ha : a.IsPack W n α)
    (hb : b.IsPack W n β)
    (hfit : ∀ v w, ∀ q < n + n, -2 ^ (W - 1) ≤ zConv n n (α v) (β w) q ∧
      zConv n n (α v) (β w) q + 2 ^ (s - 1) < 2 ^ (W - 1)) :
    (transportRows W n s ρa ρb cb a b).2.1 =
      zPack W (n + n + 4) (transportVal n s ρa ρb cb α β 1) := by
  have hS : ∀ v w q, n + n ≤ q → prodVal n s (α v) (β w) q = 0 := fun v w q hq ↦
    prodVal_eq_zero hs _ _ (by omega)
  have hsum : zUp W 2 (zPack W (n + n + 4) fun q ↦ prodVal n s (α 1) (β 7) q +
        prodVal n s (α 1) (β 0) q) =
      zPack W (n + n + 4) (shiftRow 2 fun q ↦ prodVal n s (α 1) (β 7) q +
        prodVal n s (α 1) (β 0) q) :=
    zUp_zPack_of_supp W 2 (N := n + n) (fun q hq ↦ by
      simp only [hS 1 7 q hq, hS 1 0 q hq, add_zero]) (by omega)
  have hcos : zUp W 1 (zCos W (zPack W (n + n + 4) (prodVal n s (α 9) (β 9)))) =
      zPack W (n + n + 4) (shiftRow 1 (cosVal (prodVal n s (α 9) (β 9)))) := by
    rw [zCos_zPack W (N := n + n) (m := n + n + 4) (hS 9 9) (by omega)]
    exact zUp_zPack_of_supp W 1 (N := n + n + 2) (fun q hq ↦ cosVal_eq_zero (hS 9 9) hq)
      (by omega)
  rw [transportRows_snd, zProd_parts hsW hs hfit 0 4 ha.p0 hb.p4,
    zProd_parts hsW hs hfit 0 1 ha.p0 hb.p1, zProd_parts hsW hs hfit 1 7 ha.p1 hb.p7,
    zProd_parts hsW hs hfit 1 0 ha.p1 hb.p0, zProd_parts hsW hs hfit 9 9 ha.p9 hb.p9,
    zUp_zPack_of_supp W 2 (N := n + n) (m := n + n + 4) (hS 0 4) (by omega),
    zUp_zPack_of_supp W 2 (N := n + n) (m := n + n + 4) (hS 0 1) (by omega),
    zPack_add, hsum, hcos, zPack_smul, zPack_smul, zPack_smul, zPack_smul, zPack_sub, zPack_add,
    zPack_sub]
  exact zPack_congr fun q _ ↦ rfl

/-- **The third row of a transport** is the packed row of `transportVal … 2`. -/
theorem transportRows_thd_eq (hsW : s + 1 ≤ W) (hs : 1 ≤ s) (ha : a.IsPack W n α)
    (hb : b.IsPack W n β)
    (hfit : ∀ v w, ∀ q < n + n, -2 ^ (W - 1) ≤ zConv n n (α v) (β w) q ∧
      zConv n n (α v) (β w) q + 2 ^ (s - 1) < 2 ^ (W - 1)) :
    (transportRows W n s ρa ρb cb a b).2.2 =
      zPack W (n + n + 4) (transportVal n s ρa ρb cb α β 2) := by
  have hS : ∀ v w q, n + n ≤ q → prodVal n s (α v) (β w) q = 0 := fun v w q hq ↦
    prodVal_eq_zero hs _ _ (by omega)
  have hsum : zUp W 2 (zPack W (n + n + 4) fun q ↦ prodVal n s (α 1) (β 8) q +
        prodVal n s (α 9) (β 0) q) =
      zPack W (n + n + 4) (shiftRow 2 fun q ↦ prodVal n s (α 1) (β 8) q +
        prodVal n s (α 9) (β 0) q) :=
    zUp_zPack_of_supp W 2 (N := n + n) (fun q hq ↦ by
      simp only [hS 1 8 q hq, hS 9 0 q hq, add_zero]) (by omega)
  have hcos : zUp W 1 (zCos W (zPack W (n + n + 4) (prodVal n s (α 9) (β 1)))) =
      zPack W (n + n + 4) (shiftRow 1 (cosVal (prodVal n s (α 9) (β 1)))) := by
    rw [zCos_zPack W (N := n + n) (m := n + n + 4) (hS 9 1) (by omega)]
    exact zUp_zPack_of_supp W 1 (N := n + n + 2) (fun q hq ↦ cosVal_eq_zero (hS 9 1) hq)
      (by omega)
  rw [transportRows_thd, zProd_parts hsW hs hfit 0 5 ha.p0 hb.p5,
    zProd_parts hsW hs hfit 0 9 ha.p0 hb.p9, zProd_parts hsW hs hfit 1 8 ha.p1 hb.p8,
    zProd_parts hsW hs hfit 9 0 ha.p9 hb.p0, zProd_parts hsW hs hfit 9 1 ha.p9 hb.p1,
    zUp_zPack_of_supp W 2 (N := n + n) (m := n + n + 4) (hS 0 5) (by omega),
    zUp_zPack_of_supp W 2 (N := n + n) (m := n + n + 4) (hS 0 9) (by omega),
    zPack_add, hsum, hcos, zPack_smul, zPack_smul, zPack_smul, zPack_smul, zPack_sub, zPack_add,
    zPack_add]
  exact zPack_congr fun q _ ↦ rfl

/-- The three rows of a transport have no entry from the slot `2n + 3` on. -/
theorem transportVal_eq_zero (hs : 1 ≤ s) (k : ℕ) {q : ℕ} (hq : n + n + 3 ≤ q) :
    transportVal n s ρa ρb cb α β k q = 0 := by
  have hS : ∀ v w i, n + n ≤ i + 1 → prodVal n s (α v) (β w) i = 0 := fun v w i hi ↦
    prodVal_eq_zero hs _ _ hi
  -- a row without entries from the slot `2n - 1` on, moved up by two, by four, times `4 sin² θ`,
  -- and `2 cos θ` times it moved up by one, has no entry at `q ≥ 2n + 3`
  have h2 : ∀ D : ℕ → ℤ, (∀ i, n + n ≤ i + 1 → D i = 0) → shiftRow 2 D q = 0 := fun D hD ↦ by
    rw [shiftRow, ite_eq_left (by omega : 2 ≤ q)]
    exact hD _ (by omega)
  have hsin : ∀ D : ℕ → ℤ, (∀ i, n + n ≤ i + 1 → D i = 0) → sinSqVal D q = 0 := fun D hD ↦ by
    have h4 : shiftRow 4 D q = 0 := by
      rw [shiftRow]
      split_ifs with h
      · exact hD _ (by omega)
      · rfl
    rw [sinSqVal, h2 D hD, h4, hD q (by omega)]
    ring
  have hcos : ∀ D : ℕ → ℤ, (∀ i, n + n ≤ i + 1 → D i = 0) → shiftRow 1 (cosVal D) q = 0 :=
    fun D hD ↦ by
      have h3 : shiftRow 2 D (q - 1) = 0 := by
        rw [shiftRow, ite_eq_left (by omega : 2 ≤ q - 1)]
        exact hD _ (by omega)
      rw [shiftRow, ite_eq_left (by omega : 1 ≤ q), cosVal, h3, hD (q - 1) (by omega), add_zero]
  rcases k with _ | _ | k
  · change 4 * ρa * shiftRow 2 (prodVal n s (α 0) (β 3)) q -
        4 * ρb * shiftRow 2 (prodVal n s (α 0) (β 0)) q +
        cb * sinSqVal (fun i ↦ prodVal n s (α 1) (β 6) i - prodVal n s (α 1) (β 1) i -
          prodVal n s (α 9) (β 9) i) q = 0
    have hD : sinSqVal (fun i ↦ prodVal n s (α 1) (β 6) i - prodVal n s (α 1) (β 1) i -
        prodVal n s (α 9) (β 9) i) q = 0 := hsin _ fun i hi ↦ by
      simp only [hS 1 6 i hi, hS 1 1 i hi, hS 9 9 i hi, sub_self]
    rw [h2 _ (hS 0 3), h2 _ (hS 0 0), hD]
    ring
  · change 4 * ρa * shiftRow 2 (prodVal n s (α 0) (β 4)) q -
        4 * ρb * shiftRow 2 (prodVal n s (α 0) (β 1)) q +
        4 * cb * shiftRow 2 (fun i ↦ prodVal n s (α 1) (β 7) i + prodVal n s (α 1) (β 0) i) q -
        2 * cb * shiftRow 1 (cosVal (prodVal n s (α 9) (β 9))) q = 0
    have hD : shiftRow 2 (fun i ↦ prodVal n s (α 1) (β 7) i + prodVal n s (α 1) (β 0) i) q = 0 :=
      h2 _ fun i hi ↦ by simp only [hS 1 7 i hi, hS 1 0 i hi, add_zero]
    rw [h2 _ (hS 0 4), h2 _ (hS 0 1), hcos _ (hS 9 9), hD]
    ring
  · change 4 * ρa * shiftRow 2 (prodVal n s (α 0) (β 5)) q -
        4 * ρb * shiftRow 2 (prodVal n s (α 0) (β 9)) q +
        4 * cb * shiftRow 2 (fun i ↦ prodVal n s (α 1) (β 8) i + prodVal n s (α 9) (β 0) i) q +
        2 * cb * shiftRow 1 (cosVal (prodVal n s (α 9) (β 1))) q = 0
    have hD : shiftRow 2 (fun i ↦ prodVal n s (α 1) (β 8) i + prodVal n s (α 9) (β 0) i) q = 0 :=
      h2 _ fun i hi ↦ by simp only [hS 1 8 i hi, hS 9 0 i hi, add_zero]
    rw [h2 _ (hS 0 5), h2 _ (hS 0 9), hcos _ (hS 9 1), hD]
    ring

end Transport

/-! ### The parts of the program -/

/-- **The parts of a field of a valid program are packed rows** of level 8's entries
`cosPartVal`. -/
theorem LaurentKernel.parts_isPack {K : LaurentKernel} {Dmax Lmax : ℕ} (hK : K.Valid Dmax Lmax)
    (a : ℕ) {j : ℕ} (hj : j < K.F) :
    (K.parts a j).IsPack K.W K.q fun v i ↦ K.cosPartVal a v j i := by
  have key : ∀ v, K.zPart a v j = zPack K.W K.q fun i ↦ K.cosPartVal a v j i := fun v ↦ by
    unfold LaurentKernel.zPart
    rw [zOfBiased_eq_zPack hK.hW (LaurentKernel.cosPart_lt hK a v j)]
    exact zPack_congr fun i hi ↦ LaurentKernel.signedSlot_cosPart hK a v hj hi
  exact ⟨key 0, key 1, key 3, key 4, key 5, key 6, key 7, key 8, key 9⟩

/-- A number at the slot `k` is the packed row with that one entry. -/
theorem zUp_eq_zPack_single (W : ℕ) {n k : ℕ} (hk : k < n) (x : ℤ) :
    zUp W k x = zPack W n fun i ↦ if i = k then x else 0 := by
  rw [zUp_eq, zPack]
  simp only [ite_mul, zero_mul]
  rw [sum_ite_eq' (range n) k fun q ↦ x * 2 ^ (W * q), ite_eq_left (mem_range.mpr hk)]

/-- **The parts of a field with one angular mode are packed rows** of the entries
`firstPartVals`, on every window `T ≥ 1`. -/
theorem firstParts_isPack (W : ℕ) {T : ℕ} (hT : 1 ≤ T) (fh f gh g dfh dg : ℤ) :
    (firstParts W T fh f gh g dfh dg).IsPack W (2 * T + 1)
      (firstPartVals T fh f gh g dfh dg) := by
  have two : ∀ x : ℤ, Int.add (zUp W (Nat.sub T 1) x) (zUp W (Nat.add T 1) x) =
      zPack W (2 * T + 1) fun i ↦ if i = T - 1 ∨ i = T + 1 then x else 0 := fun x ↦ by
    change zUp W (T - 1) x + zUp W (T + 1) x = _
    rw [zUp_eq_zPack_single W (n := 2 * T + 1) (k := T - 1) (by omega) x,
      zUp_eq_zPack_single W (n := 2 * T + 1) (k := T + 1) (by omega) x, zPack_add]
    refine zPack_congr fun i _ ↦ ?_
    split_ifs <;> omega
  have one : ∀ x : ℤ, zUp W T x = zPack W (2 * T + 1) fun i ↦ if i = T then x else 0 :=
    fun x ↦ zUp_eq_zPack_single W (by omega) x
  have zero : (0 : ℤ) = zPack W (2 * T + 1) fun _ ↦ 0 := by simp [zPack]
  -- the nine fields are those of `firstPartVals` at the literal part indices
  exact ⟨two fh, one g, two dfh, one dg, zero, one (-f), two gh, zero, zero⟩

/-- The sum of two families of packed parts is the packed family of the sums of the entries. -/
theorem Parts.IsPack.add {W n : ℕ} {p p' : Parts} {a a' : ℕ → ℕ → ℤ} (h : p.IsPack W n a)
    (h' : p'.IsPack W n a') : (Parts.add p p').IsPack W n fun v i ↦ a v i + a' v i := by
  have key : ∀ (x y : ℤ) (v : ℕ), x = zPack W n (a v) → y = zPack W n (a' v) →
      Int.add x y = zPack W n fun i ↦ a v i + a' v i := fun x y v hx hy ↦ by
    change x + y = _
    rw [hx, hy, zPack_add]
  exact ⟨key _ _ 0 h.p0 h'.p0, key _ _ 1 h.p1 h'.p1, key _ _ 3 h.p3 h'.p3,
    key _ _ 4 h.p4 h'.p4, key _ _ 5 h.p5 h'.p5, key _ _ 6 h.p6 h'.p6, key _ _ 7 h.p7 h'.p7,
    key _ _ 8 h.p8 h'.p8, key _ _ 9 h.p9 h'.p9⟩

end NavierStokes.Nonuniqueness.FiniteRank.Laurent
