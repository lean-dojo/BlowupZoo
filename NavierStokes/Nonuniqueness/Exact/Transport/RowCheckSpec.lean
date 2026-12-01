/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Transport.RowSpec

/-!
# What a passed check of a forcing row says about the entries

## Motivation

The kernel check `forcingRowCheck` of a forcing row (`Exact/Transport/RowPrograms.lean`)
compares integers that it computes on packed rows with stored integers. Which statement about
the entries of the cosine parts of the fields does a passed check give?

## The idea

The pairing rows of a forcing field are packed rows: the three rounded forcing rows `ξ_k`
(`pairXVal`) and the three moment-weighted rows, which are level 8's applied rows `uVal` of the
rows `η_k` (`pairYVal`), because the signed moment row is the packed row of the weights
`c0 [r = qp - 1] - momentVal r` (`zMoment_eq_zPack`, `zApply_zPack`). The middle slot of a
product of two rows of `q` slots is `∑ₜ c_t d_{q-1-t}` (`zConv_middle`), so an entry of two
fields is `forcingEntryVal`, level 8's moment form summed over the three rows
(`pairEntry_eq`). A passed check then says that these numbers are within `2^r` of `2^r` times
the stored slots (`forcingRowCheck_spec`).

Every step on a packed row needs its entries to fit their slots. These sizes are hypotheses
here; they follow from the guards of the parts by arithmetic.

## Main results

All for every program record, every layout and all entries, under the stated sizes
(scope: all).

* `zMoment_eq_zPack`, `zConv_moment`, `zApply_zPack`: the moment row and the moment-weighted
  row.
* `zConv_middle`: the middle slot of a product.
* `PairRows.IsPack`, `forcingPair_spec`: the pairing rows of a forcing field.
* `pairEntry_eq`: the entry of two fields.
* `forcingRowCheck_entries`, `forcingRowCheck_spec`: what a passed check gives.

## Relations

`RowSpec.lean` (the entries of the rows of a transport); level 8's `uVal`, `momentVal`
(`Profile/FiniteRank/Laurent/GramSpec.lean`), whose double sum against the weights is
`sum_mul_uVal_eq` and whose distance to the node sum is `abs_sum_kernelWeight_sub_le`
(`Laurent/PairingSpec.lean`); `rowCheck_spec` (`Laurent/RowProgram.lean`) is the twin for level
8's row check; `rowPartialCheckOf` (`Exact/Trial/MassRowPrograms.lean`).

## What stays open

The sizes of the convolutions, of the sums of two transports, of the moment-weighted rows and
of the products of the pairing rows are hypotheses of `forcingPair_spec`, `pairEntry_eq` and
`forcingRowCheck_spec`. Their proof from the guards of a passed check is in
`Exact/Transport/RowSizes.lean` and `RowSizesPairing.lean`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.Laurent

open CAS.Numerics Finset

/-! ### The moment row and the moment-weighted row -/

/-- The entries of the signed moment row of a program: the central moment at the slot `qp - 1`,
minus the stored moments. -/
def momentRowVal (K : LaurentKernel) (r : ℕ) : ℤ :=
  (if r = K.qp - 1 then (K.c0 : ℤ) else 0) - (K.momentVal r : ℤ)

/-- **The signed moment row is a packed row**, for a stored moment row that fits its
`2 qp - 1` slots. -/
theorem zMoment_eq_zPack (K : LaurentKernel) (hq : 1 ≤ K.qp)
    (hlt : K.moment < 2 ^ (K.Wp * (2 * K.qp - 1))) :
    zMoment K.Wp K.qp K.c0 K.moment = zPack K.Wp (2 * K.qp - 1) (momentRowVal K) := by
  have h1 : zUp K.Wp (K.qp - 1) (K.c0 : ℤ) =
      zPack K.Wp (2 * K.qp - 1) fun r ↦ if r = K.qp - 1 then (K.c0 : ℤ) else 0 :=
    zUp_eq_zPack_single K.Wp (by omega) _
  have h2 : ((K.moment : ℕ) : ℤ) =
      zPack K.Wp (2 * K.qp - 1) fun r ↦ (K.momentVal r : ℤ) := by
    conv_lhs => rw [← packSlots_slot hlt, packSlots_eq_sum]
    rw [zPack]
    push_cast
    rfl
  unfold zMoment
  change zUp K.Wp (K.qp - 1) (K.c0 : ℤ) - ((K.moment : ℕ) : ℤ) = _
  rw [h1, h2, zPack_sub]
  rfl

/-- **The convolution with the moment row is level 8's applied row**: the entry `qp - 1 + v` of
the convolution of a row of `qp` slots with the signed moment row is `uVal y v`, for `v < qp`. -/
theorem zConv_moment (K : LaurentKernel) (y : ℕ → ℤ) {v : ℕ} (hv : v < K.qp) :
    zConv K.qp (2 * K.qp - 1) y (momentRowVal K) (K.qp - 1 + v) = K.uVal y v := by
  have hinner : ∀ i ∈ range K.qp, (∑ j ∈ range (2 * K.qp - 1),
      if i + j = K.qp - 1 + v then y i * momentRowVal K j else 0) =
      y i * ((if i = v then (K.c0 : ℤ) else 0) -
        (K.momentVal (v + (K.qp - 1) - i) : ℤ)) := by
    intro i hi
    rw [mem_range] at hi
    have hcond : ∀ j, (i + j = K.qp - 1 + v) ↔ (K.qp - 1 + v - i = j) := fun j ↦ by omega
    have e1 : (if K.qp - 1 + v - i = K.qp - 1 then (K.c0 : ℤ) else 0) =
        if i = v then (K.c0 : ℤ) else 0 := by
      by_cases h : i = v
      · rw [ite_eq_left h, ite_eq_left (by omega : K.qp - 1 + v - i = K.qp - 1)]
      · rw [ite_eq_right h, ite_eq_right (by omega : ¬(K.qp - 1 + v - i = K.qp - 1))]
    simp_rw [hcond]
    rw [sum_ite_eq (range (2 * K.qp - 1)) (K.qp - 1 + v - i),
      ite_eq_left (mem_range.mpr (by omega)), momentRowVal, e1,
      (by omega : K.qp - 1 + v - i = v + (K.qp - 1) - i)]
  unfold zConv
  rw [sum_congr rfl hinner]
  unfold LaurentKernel.uVal
  simp only [mul_sub, sum_sub_distrib, mul_ite, mul_zero]
  rw [sum_ite_eq' (range K.qp) v, ite_eq_left (mem_range.mpr hv)]
  congr 1
  · ring
  · exact sum_congr rfl fun s _ ↦ mul_comm _ _

/-- **The moment-weighted row of a packed row** is the packed row of level 8's applied row
`uVal`, when the convolution with the moment row fits its slots. -/
theorem zApply_zPack (K : LaurentKernel) (hW : 0 < K.Wp) (hq : 1 ≤ K.qp)
    (hlt : K.moment < 2 ^ (K.Wp * (2 * K.qp - 1))) {y : ℕ → ℤ}
    (hfit : ZFits K.Wp (K.qp + (2 * K.qp - 1)) (zConv K.qp (2 * K.qp - 1) y (momentRowVal K))) :
    zApply K.Wp K.qp (zMoment K.Wp K.qp K.c0 K.moment) (zPack K.Wp K.qp y) =
      zPack K.Wp K.qp (K.uVal y) := by
  unfold zApply
  change zRestrict K.Wp (3 * K.qp - 1) (K.qp - 1) K.qp
    (zPack K.Wp K.qp y * zMoment K.Wp K.qp K.c0 K.moment) = _
  rw [zMoment_eq_zPack K hq hlt, zPack_mul,
    (by omega : 3 * K.qp - 1 = K.qp + (2 * K.qp - 1)),
    zRestrict_zPack hW hfit (by omega)]
  exact zPack_congr fun v hv ↦ zConv_moment K y hv

/-- **The middle slot of a product of two rows of `q` slots**: `∑ₜ c_t d_{q-1-t}`. -/
theorem zConv_middle (q : ℕ) (c d : ℕ → ℤ) :
    zConv q q c d (q - 1) = ∑ t ∈ range q, c t * d (q - 1 - t) := by
  unfold zConv
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mem_range] at hi
  have hcond : ∀ j, (i + j = q - 1) ↔ (q - 1 - i = j) := fun j ↦ by omega
  simp_rw [hcond]
  rw [sum_ite_eq (range q) (q - 1 - i), ite_eq_left (mem_range.mpr (by omega))]

/-! ### The pairing rows of a forcing field -/

/-- The rounded forcing rows have no entry from the slot `2n + 3` on. -/
theorem forcingVal_eq_zero {n s₁ s₂ : ℕ} {ρa ρb cb : ℤ} {φ e : ℕ → ℕ → ℤ} (hs₁ : 1 ≤ s₁)
    (hs₂ : 1 ≤ s₂) (k : ℕ) {q : ℕ} (hq : n + n + 3 ≤ q) :
    forcingVal n s₁ s₂ ρa ρb cb φ e k q = 0 := by
  rw [forcingVal, transportVal_eq_zero hs₁ k hq, transportVal_eq_zero hs₁ k hq, add_zero,
    Ball.zShift_zero hs₂]

/-- The pairing rows `x` of a forcing field are the packed rows of the entries `ξ k` (the
forcing rows) and of level 8's applied rows `uVal (η k)` of the program `K`. -/
structure PairRows.IsPack (K : LaurentKernel) (x : PairRows) (ξ η : ℕ → ℕ → ℤ) : Prop where
  /-- The forcing row `0`. -/
  x0 : x.x0 = zPack K.Wp K.qp (ξ 0)
  /-- The forcing row `1`. -/
  x1 : x.x1 = zPack K.Wp K.qp (ξ 1)
  /-- The forcing row `2`. -/
  x2 : x.x2 = zPack K.Wp K.qp (ξ 2)
  /-- The moment-weighted row `0`. -/
  g0 : x.g0 = zPack K.Wp K.qp (K.uVal (η 0))
  /-- The moment-weighted row `1`. -/
  g1 : x.g1 = zPack K.Wp K.qp (K.uVal (η 1))
  /-- The moment-weighted row `2`. -/
  g2 : x.g2 = zPack K.Wp K.qp (K.uVal (η 2))

section Pair

variable {K : LaurentKernel} {T : ℕ} {Λ : ForcingLayout} {ρa ρb cb : ℤ} {φ e : Parts}
  {α ε : ℕ → ℕ → ℤ}

/-- The rounded forcing row `k` of `forcingPair`, before it is moved to the pairing window. -/
def forcingRowZ (W T : ℕ) (Λ : ForcingLayout) (ρa ρb cb : ℤ) (φ e : Parts) (k : ℕ) : ℤ :=
  match k with
  | 0 => zRound W (4 * T + 6) Λ.s₂ ((transportRows W (2 * T + 1) Λ.s₁ ρa ρb cb φ e).1 +
      (transportRows W (2 * T + 1) Λ.s₁ ρa ρb cb e φ).1)
  | 1 => zRound W (4 * T + 6) Λ.s₂ ((transportRows W (2 * T + 1) Λ.s₁ ρa ρb cb φ e).2.1 +
      (transportRows W (2 * T + 1) Λ.s₁ ρa ρb cb e φ).2.1)
  | _ => zRound W (4 * T + 6) Λ.s₂ ((transportRows W (2 * T + 1) Λ.s₁ ρa ρb cb φ e).2.2 +
      (transportRows W (2 * T + 1) Λ.s₁ ρa ρb cb e φ).2.2)

/-- The seven fields of `forcingPair` in the notation of a ring. -/
theorem forcingPair_eq (W T : ℕ) (Λ : ForcingLayout) (ρa ρb cb μ : ℤ) (φ e : Parts) :
    forcingPair W T Λ ρa ρb cb μ φ e =
      ⟨zUp W 2 (forcingRowZ W T Λ ρa ρb cb φ e 0), zUp W 2 (forcingRowZ W T Λ ρa ρb cb φ e 1),
        zUp W 2 (forcingRowZ W T Λ ρa ρb cb φ e 2),
        zApply W (4 * T + 9) μ (4 * zUp W 2 (forcingRowZ W T Λ ρa ρb cb φ e 0)),
        zApply W (4 * T + 9) μ (zSinSq W (forcingRowZ W T Λ ρa ρb cb φ e 1)),
        zApply W (4 * T + 9) μ (zSinSq W (forcingRowZ W T Λ ρa ρb cb φ e 2)),
        zGuard W (4 * T + 6) Λ.gX (forcingRowZ W T Λ ρa ρb cb φ e 0) &&
          zGuard W (4 * T + 6) Λ.gX (forcingRowZ W T Λ ρa ρb cb φ e 1) &&
          zGuard W (4 * T + 6) Λ.gX (forcingRowZ W T Λ ρa ρb cb φ e 2)⟩ :=
  rfl

/-- **The rounded forcing rows are packed rows** of `forcingVal`, rows of `4T + 6` slots, for
packed parts whose convolutions and whose sums of two transports fit their slots. -/
theorem forcingRowZ_eq {W : ℕ} (hs₁W : Λ.s₁ + 1 ≤ W) (hs₁ : 1 ≤ Λ.s₁) (hs₂W : Λ.s₂ + 1 ≤ W)
    (hφ : φ.IsPack W (2 * T + 1) α) (he : e.IsPack W (2 * T + 1) ε)
    (hfit : ∀ v w, ∀ q < 2 * T + 1 + (2 * T + 1), -2 ^ (W - 1) ≤ zConv (2 * T + 1) (2 * T + 1)
      (α v) (ε w) q ∧ zConv (2 * T + 1) (2 * T + 1) (α v) (ε w) q + 2 ^ (Λ.s₁ - 1) < 2 ^ (W - 1))
    (hfit' : ∀ v w, ∀ q < 2 * T + 1 + (2 * T + 1), -2 ^ (W - 1) ≤ zConv (2 * T + 1) (2 * T + 1)
      (ε v) (α w) q ∧ zConv (2 * T + 1) (2 * T + 1) (ε v) (α w) q + 2 ^ (Λ.s₁ - 1) < 2 ^ (W - 1))
    {k : ℕ} (hk : k < 3)
    (hsum : ∀ q < 2 * T + 1 + (2 * T + 1) + 4,
      -2 ^ (W - 1) ≤ transportVal (2 * T + 1) Λ.s₁ ρa ρb cb α ε k q +
        transportVal (2 * T + 1) Λ.s₁ ρa ρb cb ε α k q ∧
      transportVal (2 * T + 1) Λ.s₁ ρa ρb cb α ε k q +
        transportVal (2 * T + 1) Λ.s₁ ρa ρb cb ε α k q + 2 ^ (Λ.s₂ - 1) < 2 ^ (W - 1)) :
    forcingRowZ W T Λ ρa ρb cb φ e k =
      zPack W (2 * T + 1 + (2 * T + 1) + 4)
        (forcingVal (2 * T + 1) Λ.s₁ Λ.s₂ ρa ρb cb α ε k) := by
  have hm : 4 * T + 6 = 2 * T + 1 + (2 * T + 1) + 4 := by omega
  have hround : zRound W (2 * T + 1 + (2 * T + 1) + 4) Λ.s₂
      (zPack W (2 * T + 1 + (2 * T + 1) + 4) fun q ↦
        transportVal (2 * T + 1) Λ.s₁ ρa ρb cb α ε k q +
          transportVal (2 * T + 1) Λ.s₁ ρa ρb cb ε α k q) =
      zPack W (2 * T + 1 + (2 * T + 1) + 4)
        (forcingVal (2 * T + 1) Λ.s₁ Λ.s₂ ρa ρb cb α ε k) := by
    rw [zRound_zPack hs₂W hsum]
    exact zPack_congr fun q _ ↦ (zShift_eq Λ.s₂ _).symm
  -- the three cases differ only in the component of `transportRows`
  interval_cases k
  · change zRound W (4 * T + 6) Λ.s₂ ((transportRows W (2 * T + 1) Λ.s₁ ρa ρb cb φ e).1 +
      (transportRows W (2 * T + 1) Λ.s₁ ρa ρb cb e φ).1) = _
    rw [transportRows_fst_eq hs₁W hs₁ hφ he hfit, transportRows_fst_eq hs₁W hs₁ he hφ hfit',
      zPack_add, hm, hround]
  · change zRound W (4 * T + 6) Λ.s₂ ((transportRows W (2 * T + 1) Λ.s₁ ρa ρb cb φ e).2.1 +
      (transportRows W (2 * T + 1) Λ.s₁ ρa ρb cb e φ).2.1) = _
    rw [transportRows_snd_eq hs₁W hs₁ hφ he hfit, transportRows_snd_eq hs₁W hs₁ he hφ hfit',
      zPack_add, hm, hround]
  · change zRound W (4 * T + 6) Λ.s₂ ((transportRows W (2 * T + 1) Λ.s₁ ρa ρb cb φ e).2.2 +
      (transportRows W (2 * T + 1) Λ.s₁ ρa ρb cb e φ).2.2) = _
    rw [transportRows_thd_eq hs₁W hs₁ hφ he hfit, transportRows_thd_eq hs₁W hs₁ he hφ hfit',
      zPack_add, hm, hround]

/-- **The pairing rows of a forcing field are packed rows**: the forcing rows `pairXVal` and
level 8's applied rows of `pairYVal`, for the program `K` of the pairing (`qp = 4T + 9`, its
stored moment row within its slots), packed parts, and sizes that fit: the convolutions of the
parts, the sums of the two transports, and the convolutions with the moment row. -/
theorem forcingPair_spec (hW : 0 < K.Wp) (hq : K.qp = 4 * T + 9)
    (hlt : K.moment < 2 ^ (K.Wp * (2 * K.qp - 1))) (hs₁W : Λ.s₁ + 1 ≤ K.Wp) (hs₁ : 1 ≤ Λ.s₁)
    (hs₂W : Λ.s₂ + 1 ≤ K.Wp) (hs₂ : 1 ≤ Λ.s₂) (hφ : φ.IsPack K.Wp (2 * T + 1) α)
    (he : e.IsPack K.Wp (2 * T + 1) ε)
    (hfit : ∀ v w, ∀ q < 2 * T + 1 + (2 * T + 1), -2 ^ (K.Wp - 1) ≤
      zConv (2 * T + 1) (2 * T + 1) (α v) (ε w) q ∧
      zConv (2 * T + 1) (2 * T + 1) (α v) (ε w) q + 2 ^ (Λ.s₁ - 1) < 2 ^ (K.Wp - 1))
    (hfit' : ∀ v w, ∀ q < 2 * T + 1 + (2 * T + 1), -2 ^ (K.Wp - 1) ≤
      zConv (2 * T + 1) (2 * T + 1) (ε v) (α w) q ∧
      zConv (2 * T + 1) (2 * T + 1) (ε v) (α w) q + 2 ^ (Λ.s₁ - 1) < 2 ^ (K.Wp - 1))
    (hsum : ∀ k < 3, ∀ q < 2 * T + 1 + (2 * T + 1) + 4,
      -2 ^ (K.Wp - 1) ≤ transportVal (2 * T + 1) Λ.s₁ ρa ρb cb α ε k q +
        transportVal (2 * T + 1) Λ.s₁ ρa ρb cb ε α k q ∧
      transportVal (2 * T + 1) Λ.s₁ ρa ρb cb α ε k q +
        transportVal (2 * T + 1) Λ.s₁ ρa ρb cb ε α k q + 2 ^ (Λ.s₂ - 1) < 2 ^ (K.Wp - 1))
    (happly : ∀ k < 3, ZFits K.Wp (K.qp + (2 * K.qp - 1)) (zConv K.qp (2 * K.qp - 1)
      (pairYVal (2 * T + 1) Λ.s₁ Λ.s₂ ρa ρb cb α ε k) (momentRowVal K))) :
    (forcingPair K.Wp T Λ ρa ρb cb (zMoment K.Wp K.qp K.c0 K.moment) φ e).IsPack K
      (pairXVal (2 * T + 1) Λ.s₁ Λ.s₂ ρa ρb cb α ε)
      (pairYVal (2 * T + 1) Λ.s₁ Λ.s₂ ρa ρb cb α ε) := by
  have hq1 : 1 ≤ K.qp := by omega
  -- the three rounded forcing rows, as rows of `qp` slots
  have hrow : ∀ k < 3, forcingRowZ K.Wp T Λ ρa ρb cb φ e k =
      zPack K.Wp K.qp (forcingVal (2 * T + 1) Λ.s₁ Λ.s₂ ρa ρb cb α ε k) := fun k hk ↦ by
    rw [forcingRowZ_eq hs₁W hs₁ hs₂W hφ he hfit hfit' hk (hsum k hk)]
    exact (zPack_extend (by omega) fun q hq' _ ↦
      forcingVal_eq_zero hs₁ hs₂ k (by omega)).symm
  have hsupp : ∀ k q, 2 * T + 1 + (2 * T + 1) + 3 ≤ q →
      forcingVal (2 * T + 1) Λ.s₁ Λ.s₂ ρa ρb cb α ε k q = 0 := fun k q hq' ↦
    forcingVal_eq_zero hs₁ hs₂ k hq'
  -- moved up by two slots, and times `4 sin² θ`
  have hx : ∀ k < 3, zUp K.Wp 2 (forcingRowZ K.Wp T Λ ρa ρb cb φ e k) =
      zPack K.Wp K.qp (pairXVal (2 * T + 1) Λ.s₁ Λ.s₂ ρa ρb cb α ε k) := fun k hk ↦ by
    rw [hrow k hk]
    exact zUp_zPack_of_supp K.Wp 2 (hsupp k) (by omega)
  have hsin : ∀ k < 3, zSinSq K.Wp (forcingRowZ K.Wp T Λ ρa ρb cb φ e k) =
      zPack K.Wp K.qp (sinSqVal (forcingVal (2 * T + 1) Λ.s₁ Λ.s₂ ρa ρb cb α ε k)) :=
    fun k hk ↦ by
      rw [hrow k hk]
      exact zSinSq_zPack K.Wp (hsupp k) (by omega)
  have hy0 : 4 * zUp K.Wp 2 (forcingRowZ K.Wp T Λ ρa ρb cb φ e 0) =
      zPack K.Wp K.qp (pairYVal (2 * T + 1) Λ.s₁ Λ.s₂ ρa ρb cb α ε 0) := by
    rw [hx 0 (by norm_num), zPack_smul]
    rfl
  have hy1 : zSinSq K.Wp (forcingRowZ K.Wp T Λ ρa ρb cb φ e 1) =
      zPack K.Wp K.qp (pairYVal (2 * T + 1) Λ.s₁ Λ.s₂ ρa ρb cb α ε 1) :=
    hsin 1 (by norm_num)
  have hy2 : zSinSq K.Wp (forcingRowZ K.Wp T Λ ρa ρb cb φ e 2) =
      zPack K.Wp K.qp (pairYVal (2 * T + 1) Λ.s₁ Λ.s₂ ρa ρb cb α ε 2) :=
    hsin 2 (by norm_num)
  rw [forcingPair_eq, ← hq]
  -- after `← hq` the slot counts `4 * T + 9` of the three applied rows read `K.qp`; the fields
  -- are then compared one by one
  exact ⟨hx 0 (by norm_num), hx 1 (by norm_num), hx 2 (by norm_num),
    by rw [hy0]; exact zApply_zPack K hW hq1 hlt (happly 0 (by norm_num)),
    by rw [hy1]; exact zApply_zPack K hW hq1 hlt (happly 1 (by norm_num)),
    by rw [hy2]; exact zApply_zPack K hW hq1 hlt (happly 2 (by norm_num))⟩

end Pair

/-! ### The entry of two fields -/

/-- **The entry of two fields** is level 8's moment form of their rows, summed over the three
rows: `forcingEntryVal`, when the products of a forcing row with an applied row fit their
slots. -/
theorem pairEntry_eq {K : LaurentKernel} (hW : 0 < K.Wp) (hq : 1 ≤ K.qp) {x y : PairRows}
    {ξ η ξ' η' : ℕ → ℕ → ℤ} (hx : x.IsPack K ξ η) (hy : y.IsPack K ξ' η')
    (hfit : ∀ k < 3, ZFits K.Wp (K.qp + K.qp) (zConv K.qp K.qp (ξ k) (K.uVal (η' k)))) :
    pairEntry K.Wp K.qp x y = forcingEntryVal K ξ η' := by
  have key : ∀ (X G : ℤ) (k : ℕ), k < 3 → X = zPack K.Wp K.qp (ξ k) →
      G = zPack K.Wp K.qp (K.uVal (η' k)) →
      zSlot K.Wp (Nat.mul 2 K.qp) (Nat.sub K.qp 1) (Int.mul X G) =
        ∑ t ∈ range K.qp, ξ k t * K.uVal (η' k) (K.qp - 1 - t) := fun X G k hk hX hG ↦ by
    change zSlot K.Wp (2 * K.qp) (K.qp - 1) (X * G) = _
    rw [hX, hG, zPack_mul, two_mul, zSlot_zPack hW (hfit k hk) (by omega), zConv_middle]
  unfold pairEntry forcingEntryVal
  rw [key _ _ 0 (by norm_num) hx.x0 hy.g0, key _ _ 1 (by norm_num) hx.x1 hy.g1,
    key _ _ 2 (by norm_num) hx.x2 hy.g2, sum_range_succ, sum_range_succ, sum_range_succ,
    sum_range_zero, zero_add]
  rfl

/-! ### What a passed check gives -/

/-- **A passed check of a forcing row, in the entries of the program**: the guards of the
stages and of the parts of both programs pass, the guards of the forcing rows pass, every entry
`forcingEntry` against the whole odd field is within `2^r` of `2^r` times its stored slot, and
the trace against `first` is at most `2^r` times its stored slot. -/
theorem forcingRowCheck_entries {KΦ Kv : LaurentKernel} {Λ : ForcingLayout} {g gv : ℕ → ℕ}
    {gS gSv : ℕ} {first : Parts} {μ sb cb : ℤ} {a S : ℕ}
    (h : forcingRowCheck KΦ Kv Λ g gv gS gSv first μ sb cb a S = true) :
    KΦ.stageGuards gS a = true ∧ (∀ j < KΦ.F, KΦ.partGuards g a j = true) ∧
      Kv.stageGuards gSv a = true ∧ Kv.partGuards gv a 0 = true ∧
      (∀ j < KΦ.F, (pairRowsOf KΦ Λ μ sb cb (Parts.add (Kv.parts a 0) first) a j).ok = true ∧
        (pairRowsOf KΦ Λ μ sb cb first a j).ok = true) ∧
      (∀ i < KΦ.F, ∀ j < KΦ.F,
        |forcingEntry KΦ Λ μ sb cb (Parts.add (Kv.parts a 0) first) a i j -
          2 ^ Λ.r * signedSlot 128 (KΦ.F * i + j) S| ≤ 2 ^ Λ.r) ∧
      forcingTrace KΦ Λ μ sb cb first a ≤ 2 ^ Λ.r * signedSlot 128 (KΦ.F * KΦ.F) S := by
  simp only [forcingRowCheck, rowPartialCheckOf, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩ := h
  refine ⟨c1, fun j hj ↦ natAll_spec c2 hj, c3, c4, fun j hj ↦ ?_, fun i hi j hj ↦ ?_, c7⟩
  · have h5 := natAll_spec c5 hj
    simp only [Bool.and_eq_true] at h5
    exact h5
  · have h6 := natAll_spec (natAll_spec c6 hi) hj
    simp only [decide_eq_true_eq] at h6
    exact h6

/-- **A passed check of a forcing row, in the entries of the parts.** For the program `KΦ` of
the fields and the program `Kv` of the pairing, packed parts `α j` of the fields, `ε` of the
odd field and `ε₀` of `first`, and sizes that fit (hypotheses `hp`, `hp₀`, `hfit`, `hfit₀`): the
entries `forcingEntryVal` of the rows `pairXVal`, `pairYVal` are within `2^r` of `2^r` times the
stored slots, and the trace against `first` is at most `2^r` times its stored slot. -/
theorem forcingRowCheck_spec {KΦ Kv : LaurentKernel} {Λ : ForcingLayout} {g gv : ℕ → ℕ}
    {gS gSv : ℕ} {first : Parts} {sb cb : ℤ} {a S : ℕ} {α : ℕ → ℕ → ℕ → ℤ} {ε ε₀ : ℕ → ℕ → ℤ}
    (hWp : 0 < Kv.Wp) (hW : KΦ.W = Kv.Wp) (hq : 1 ≤ Kv.qp)
    (h : forcingRowCheck KΦ Kv Λ g gv gS gSv first (zMoment Kv.Wp Kv.qp Kv.c0 Kv.moment) sb cb
      a S = true)
    (hp : ∀ j < KΦ.F, (pairRowsOf KΦ Λ (zMoment Kv.Wp Kv.qp Kv.c0 Kv.moment) sb cb
        (Parts.add (Kv.parts a 0) first) a j).IsPack Kv
      (pairXVal (2 * KΦ.T + 1) Λ.s₁ Λ.s₂ (zShift 124 (sb * (cb * cb)))
        (zShift 124 (sb * sb * cb)) cb (α j) ε)
      (pairYVal (2 * KΦ.T + 1) Λ.s₁ Λ.s₂ (zShift 124 (sb * (cb * cb)))
        (zShift 124 (sb * sb * cb)) cb (α j) ε))
    (hp₀ : ∀ j < KΦ.F, (pairRowsOf KΦ Λ (zMoment Kv.Wp Kv.qp Kv.c0 Kv.moment) sb cb first a
        j).IsPack Kv
      (pairXVal (2 * KΦ.T + 1) Λ.s₁ Λ.s₂ (zShift 124 (sb * (cb * cb)))
        (zShift 124 (sb * sb * cb)) cb (α j) ε₀)
      (pairYVal (2 * KΦ.T + 1) Λ.s₁ Λ.s₂ (zShift 124 (sb * (cb * cb)))
        (zShift 124 (sb * sb * cb)) cb (α j) ε₀))
    (hfit : ∀ i < KΦ.F, ∀ j < KΦ.F, ∀ k < 3, ZFits Kv.Wp (Kv.qp + Kv.qp)
      (zConv Kv.qp Kv.qp
        (pairXVal (2 * KΦ.T + 1) Λ.s₁ Λ.s₂ (zShift 124 (sb * (cb * cb)))
          (zShift 124 (sb * sb * cb)) cb (α i) ε k)
        (Kv.uVal (pairYVal (2 * KΦ.T + 1) Λ.s₁ Λ.s₂ (zShift 124 (sb * (cb * cb)))
          (zShift 124 (sb * sb * cb)) cb (α j) ε k))))
    (hfit₀ : ∀ j < KΦ.F, ∀ k < 3, ZFits Kv.Wp (Kv.qp + Kv.qp)
      (zConv Kv.qp Kv.qp
        (pairXVal (2 * KΦ.T + 1) Λ.s₁ Λ.s₂ (zShift 124 (sb * (cb * cb)))
          (zShift 124 (sb * sb * cb)) cb (α j) ε₀ k)
        (Kv.uVal (pairYVal (2 * KΦ.T + 1) Λ.s₁ Λ.s₂ (zShift 124 (sb * (cb * cb)))
          (zShift 124 (sb * sb * cb)) cb (α j) ε₀ k))))
    (hqT : Kv.qp = 4 * KΦ.T + 9) :
    (∀ i < KΦ.F, ∀ j < KΦ.F,
      |forcingEntryVal Kv
          (pairXVal (2 * KΦ.T + 1) Λ.s₁ Λ.s₂ (zShift 124 (sb * (cb * cb)))
            (zShift 124 (sb * sb * cb)) cb (α i) ε)
          (pairYVal (2 * KΦ.T + 1) Λ.s₁ Λ.s₂ (zShift 124 (sb * (cb * cb)))
            (zShift 124 (sb * sb * cb)) cb (α j) ε) -
        2 ^ Λ.r * signedSlot 128 (KΦ.F * i + j) S| ≤ 2 ^ Λ.r) ∧
      ∑ j ∈ range KΦ.F, forcingEntryVal Kv
          (pairXVal (2 * KΦ.T + 1) Λ.s₁ Λ.s₂ (zShift 124 (sb * (cb * cb)))
            (zShift 124 (sb * sb * cb)) cb (α j) ε₀)
          (pairYVal (2 * KΦ.T + 1) Λ.s₁ Λ.s₂ (zShift 124 (sb * (cb * cb)))
            (zShift 124 (sb * sb * cb)) cb (α j) ε₀) ≤
        2 ^ Λ.r * signedSlot 128 (KΦ.F * KΦ.F) S := by
  obtain ⟨-, -, -, -, -, hE, hT⟩ := forcingRowCheck_entries h
  -- `forcingEntry` is `pairEntry KΦ.W (4 * KΦ.T + 9) …`; the rewrites `hW`, `hqT` bring it to
  -- the form `pairEntry Kv.Wp Kv.qp …` of `pairEntry_eq`
  have hent : ∀ (e : Parts) (ε' : ℕ → ℕ → ℤ),
      (∀ j < KΦ.F, (pairRowsOf KΦ Λ (zMoment Kv.Wp Kv.qp Kv.c0 Kv.moment) sb cb e a j).IsPack Kv
        (pairXVal (2 * KΦ.T + 1) Λ.s₁ Λ.s₂ (zShift 124 (sb * (cb * cb)))
          (zShift 124 (sb * sb * cb)) cb (α j) ε')
        (pairYVal (2 * KΦ.T + 1) Λ.s₁ Λ.s₂ (zShift 124 (sb * (cb * cb)))
          (zShift 124 (sb * sb * cb)) cb (α j) ε')) →
      ∀ i < KΦ.F, ∀ j < KΦ.F,
      (∀ k < 3, ZFits Kv.Wp (Kv.qp + Kv.qp) (zConv Kv.qp Kv.qp
        (pairXVal (2 * KΦ.T + 1) Λ.s₁ Λ.s₂ (zShift 124 (sb * (cb * cb)))
          (zShift 124 (sb * sb * cb)) cb (α i) ε' k)
        (Kv.uVal (pairYVal (2 * KΦ.T + 1) Λ.s₁ Λ.s₂ (zShift 124 (sb * (cb * cb)))
          (zShift 124 (sb * sb * cb)) cb (α j) ε' k)))) →
      forcingEntry KΦ Λ (zMoment Kv.Wp Kv.qp Kv.c0 Kv.moment) sb cb e a i j =
        forcingEntryVal Kv
          (pairXVal (2 * KΦ.T + 1) Λ.s₁ Λ.s₂ (zShift 124 (sb * (cb * cb)))
            (zShift 124 (sb * sb * cb)) cb (α i) ε')
          (pairYVal (2 * KΦ.T + 1) Λ.s₁ Λ.s₂ (zShift 124 (sb * (cb * cb)))
            (zShift 124 (sb * sb * cb)) cb (α j) ε') := fun e ε' hpack i hi j hj hf ↦ by
    unfold forcingEntry
    change pairEntry KΦ.W (4 * KΦ.T + 9) _ _ = _
    rw [hW, ← hqT]
    exact pairEntry_eq hWp hq (hpack i hi) (hpack j hj) hf
  refine ⟨fun i hi j hj ↦ ?_, ?_⟩
  · rw [← hent _ ε hp i hi j hj (hfit i hi j hj)]
    exact hE i hi j hj
  · have htr : forcingTrace KΦ Λ (zMoment Kv.Wp Kv.qp Kv.c0 Kv.moment) sb cb first a =
        ∑ j ∈ range KΦ.F, forcingEntryVal Kv
          (pairXVal (2 * KΦ.T + 1) Λ.s₁ Λ.s₂ (zShift 124 (sb * (cb * cb)))
            (zShift 124 (sb * sb * cb)) cb (α j) ε₀)
          (pairYVal (2 * KΦ.T + 1) Λ.s₁ Λ.s₂ (zShift 124 (sb * (cb * cb)))
            (zShift 124 (sb * sb * cb)) cb (α j) ε₀) := by
      unfold forcingTrace
      rw [zSum_eq]
      exact sum_congr rfl fun j hj ↦
        hent _ ε₀ hp₀ j (mem_range.mp hj) j (mem_range.mp hj) (hfit₀ j (mem_range.mp hj))
    rw [← htr]
    exact hT

end NavierStokes.Nonuniqueness.FiniteRank.Laurent
