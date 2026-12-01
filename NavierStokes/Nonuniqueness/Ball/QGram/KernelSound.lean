/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Kernel

/-!
# The rows of the Gram kernel

The stages of `QGram/Kernel` as signed packed rows (`zPack`): the node values of a group spread
to the field stride (`nodeWindow_eq`), its radial combinations (`groupSum_eq`), rounded
(`groupRounded_eq`) and spread to the stride `200` (`groupSpreadZ_eq`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- The signed node value of mode `k` in a row of `80`-bit slots. -/
def nodeValue (row k : ℕ) : ℤ := signedSlot 80 k row

/-- An 80-bit stored node digit is its signed radial value plus the bias `2^79`. -/
theorem slot_eq_nodeValue (row k : ℕ) : (slot 80 k row : ℤ) = nodeValue row k + 2 ^ 79 := by
  unfold nodeValue signedSlot
  rw [slotBias_eq]
  norm_num

/-- Decoding an arbitrary 80-bit node digit places it in the half-open signed interval `[-2^79,
2^79)`. -/
theorem nodeValue_bounds (row k : ℕ) : -2 ^ 79 ≤ nodeValue row k ∧ nodeValue row k < 2 ^ 79 := by
  have h := slot_lt 80 k row
  have h' : (slot 80 k row : ℤ) < 2 ^ 80 := by exact_mod_cast h
  have h0 : (0 : ℤ) ≤ slot 80 k row := by positivity
  rw [slot_eq_nodeValue] at h' h0
  constructor <;> linarith

/-- **The spread node values.** -/
theorem nodeWindow_eq {S F row start K N : ℕ} (hSF : 80 * S = 256 * F) (hKS : K < S)
    (hN : start + K ≤ N) (hrow : row < 2 ^ (80 * N)) :
    nodeWindow S F row start K =
      zPack 256 (F * K) fun x ↦ if x % F = 0 then nodeValue row (start + x / F) else 0 := by
  have hF : 0 < F := by omega
  have hrow' : row = packSlots 80 N fun k ↦ slot 80 k row := (packSlots_slot hrow).symm
  have hlt : ∀ q < N - start, slot 80 (q + start) row < 2 ^ 80 := fun q _ ↦ slot_lt _ _ _
  have hwin : Nat.land (Nat.shiftRight row (80 * start)) (slotMask (80 * K)) =
      packSlots 80 K fun k ↦ (nodeValue row (start + k) + (2 ^ 79 : ℕ)).toNat := by
    conv_lhs => rw [hrow']
    rw [shiftRight_packSlots 80 N start _ (fun q _ ↦ slot_lt _ _ _),
      packSlots_land_slotMask (by omega) hlt]
    congr 1; funext k
    rw [Nat.add_comm k start]
    have h1 := slot_eq_nodeValue row (start + k)
    have h2 : (0 : ℤ) ≤ nodeValue row (start + k) + ((2 ^ 79 : ℕ) : ℤ) := by
      push_cast; linarith [(nodeValue_bounds row (start + k)).1]
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg h2, h1]
    push_cast; ring
  have hspread := spreadSlots_biased (w := 80) (S := S) (n := K) hKS (by norm_num)
    (u := fun k ↦ nodeValue row (start + k)) (2 ^ 79) (fun k _ ↦ by
      have := nodeValue_bounds row (start + k)
      push_cast
      constructor <;> linarith)
  unfold nodeWindow
  simp only [Nat.mul_eq, Nat.pow_eq]
  have hs := zPack_sparse 256 F K hF (fun i ↦ nodeValue row (start + i))
  rw [hwin, show 256 * F = 80 * S from hSF.symm, hspread, hs]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [show 80 * S * k = 256 * F * k by rw [hSF]]

/-- The radial combination of field `a` over a group of `K` modes from its coefficients
`cw` (`C_{k a} w_k` at `F (K - 1 - k) + a`). -/
def groupSumCoeff (row start K F : ℕ) (cw : ℕ → ℤ) (a : ℕ) : ℤ :=
  ∑ k ∈ range K, nodeValue row (start + k) * cw (F * (K - 1 - k) + a)

/-- **The radial combinations of a group.** -/
theorem groupSum_eq {S F row start K N : ℕ} (hSF : 80 * S = 256 * F) (hKS : K < S)
    (hN : start + K ≤ N) (hrow : row < 2 ^ (80 * N)) (hF : 0 < F) (hK : 1 ≤ K)
    (hFK : F * K ≤ 1024) {cw : ℕ → ℤ} (hcw : ∀ x < F * K, |cw x| ≤ 2 ^ 163) :
    groupSum S F row start K (zPack 256 (F * K) cw) =
      zPack 256 F (groupSumCoeff row start K F cw) := by
  set sp : ℕ → ℤ := fun x ↦ if x % F = 0 then nodeValue row (start + x / F) else 0 with hsp
  have hspb : ∀ x < F * K, |sp x| ≤ 2 ^ 79 := fun x _ ↦ by
    rw [hsp]; simp only
    split_ifs
    · have := nodeValue_bounds row (start + x / F)
      rw [abs_le]; constructor <;> linarith
    · simp
  have hconv : ∀ q, |zConv (F * K) (F * K) sp cw q| ≤ 2 ^ 252 := fun q ↦ by
    have h := abs_zConv_le (by positivity) hspb hcw q
    have hFK' : ((F * K : ℕ) : ℤ) ≤ 2 ^ 10 := by exact_mod_cast hFK
    calc |zConv (F * K) (F * K) sp cw q| ≤ ((F * K : ℕ) : ℤ) * (2 ^ 79 * 2 ^ 163) := h
      _ ≤ 2 ^ 10 * (2 ^ 79 * 2 ^ 163) := by gcongr
      _ = 2 ^ 252 := by norm_num
  have hfits : ZFits 256 (F * K + F * K) (zConv (F * K) (F * K) sp cw) :=
    zFits_of_abs_le (g := 252) (by norm_num) fun q _ ↦ hconv q
  unfold groupSum
  simp only [Nat.mul_eq, Nat.sub_eq, Int.mul_def]
  rw [nodeWindow_eq hSF hKS hN hrow, zPack_mul, show 2 * (F * K) = F * K + F * K by ring,
    zRestrict_zPack (by norm_num) hfits (by
      have : F * (K - 1) + F = F * K := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hK]
      omega)]
  refine zPack_congr fun a ha ↦ ?_
  have h := zConv_sparse_left F K (F * K) hF (fun i ↦ nodeValue row (start + i)) cw
    (F * (K - 1) + a)
  rw [hsp, h, groupSumCoeff]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mem_range] at hk
  have hk1 : k ≤ K - 1 := by omega
  have hsub : F * (K - 1) + a - F * k = F * (K - 1 - k) + a := by
    rw [Nat.mul_sub F (K - 1) k]
    have : F * k ≤ F * (K - 1) := Nat.mul_le_mul_left F hk1
    omega
  rw [ite_eq_left (by
    refine ⟨by have := Nat.mul_le_mul_left F hk1; omega, ?_⟩
    rw [hsub]
    have : F * (K - 1 - k) + F ≤ F * K := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left F (by omega)
    omega), hsub]

/-- A group of at most 32 modes with coefficients bounded by `2^163` has every unrounded radial
combination bounded by `2^247`. -/
theorem abs_groupSumCoeff_le {row start K F : ℕ} (hK : K ≤ 32) {cw : ℕ → ℤ}
    (hcw : ∀ x, |cw x| ≤ 2 ^ 163) (a : ℕ) : |groupSumCoeff row start K F cw a| ≤ 2 ^ 247 := by
  unfold groupSumCoeff
  calc |∑ k ∈ range K, nodeValue row (start + k) * cw (F * (K - 1 - k) + a)|
      ≤ ∑ k ∈ range K, |nodeValue row (start + k) * cw (F * (K - 1 - k) + a)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ range K, (2 : ℤ) ^ 79 * 2 ^ 163 := sum_le_sum fun k _ ↦ by
        rw [abs_mul]
        have := nodeValue_bounds row (start + k)
        exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) (hcw _) (abs_nonneg _)
          (by positivity)
    _ = K * (2 ^ 79 * 2 ^ 163) := by simp
    _ ≤ 32 * (2 ^ 79 * 2 ^ 163) := by gcongr; exact_mod_cast hK
    _ = 2 ^ 247 := by norm_num

/-- **The rounded combinations of a group.** -/
theorem groupRounded_eq {S F row start K N : ℕ} (hSF : 80 * S = 256 * F) (hKS : K < S)
    (hN : start + K ≤ N) (hrow : row < 2 ^ (80 * N)) (hF : 0 < F) (hK : 1 ≤ K) (hK32 : K ≤ 32)
    (hFK : F * K ≤ 1024) {cw : ℕ → ℤ} (hcw : ∀ x, |cw x| ≤ 2 ^ 163) :
    groupRounded S F row start K (zPack 256 (F * K) cw) =
      zPack 256 F fun a ↦ zShift 152 (groupSumCoeff row start K F cw a) := by
  unfold groupRounded
  rw [groupSum_eq hSF hKS hN hrow hF hK hFK fun x _ ↦ hcw x, zRound_zPack (by norm_num) fun q _ ↦ by
      have := abs_groupSumCoeff_le (row := row) (start := start) (F := F) hK32 hcw q
      rw [abs_le] at this
      constructor <;> norm_num <;> linarith [this.1, this.2]]
  refine zPack_congr fun a _ ↦ ?_
  rw [zShift_eq]

/-- **Spreading to the field stride `200`.** -/
theorem groupSpreadZ_eq {F : ℕ} (hF : F < 100) {u : ℕ → ℤ} (hu : ∀ a < F, |u a| ≤ 2 ^ 118) :
    groupSpreadZ F (zPack 256 F u) =
      zPack 128 (200 * F) fun y ↦ if y % 200 = 0 then u (y / 200) else 0 := by
  have hb : ∀ a < F, 0 ≤ u a + ((2 ^ 119 : ℕ) : ℤ) ∧ u a + ((2 ^ 119 : ℕ) : ℤ) < 2 ^ 256 :=
    fun a ha ↦ by
      have := hu a ha
      rw [abs_le] at this
      push_cast
      constructor <;> linarith [this.1, this.2]
  have hadd := zPack_add_const (W := 256) (n := F) (by norm_num) (c := u) (2 ^ 119) hb
  have hspread := spreadSlots_biased (w := 256) (S := 100) (n := F) hF (by norm_num)
    (u := u) (2 ^ 119) hb
  have hs := zPack_sparse 128 200 F (by norm_num) u
  unfold groupSpreadZ
  simp only [Nat.pow_eq, Int.add_def, Int.ofNat_eq_natCast]
  rw [hadd, Int.toNat_natCast]
  simp only [Int.ofNat_eq_natCast, show (256 * 100 : ℕ) = 25600 from rfl] at hspread
  rw [hspread, hs]

/-- **The outer product of a spread row with an angular row.** -/
theorem spread_mul_zPack (F : ℕ) (u A : ℕ → ℤ) :
    zPack 128 (200 * F) (fun y ↦ if y % 200 = 0 then u (y / 200) else 0) * zPack 128 199 A =
      zPack 128 (200 * F + 199) fun x ↦
        if x % 200 < 199 ∧ x / 200 < F then u (x / 200) * A (x % 200) else 0 := by
  rw [zPack_mul]
  refine zPack_congr fun x _ ↦ ?_
  rw [zConv_sparse_left 200 F 199 (by norm_num) u A x]
  by_cases hx : x % 200 < 199 ∧ x / 200 < F
  · rw [ite_eq_left hx, sum_eq_single (x / 200)]
    · rw [ite_eq_left (by constructor <;> omega), show x - 200 * (x / 200) = x % 200 by omega]
    · intro k _ hk
      rw [ite_eq_right (by omega)]
    · intro h
      exact absurd (mem_range.mpr hx.2) h
  · rw [ite_eq_right hx]
    refine sum_eq_zero fun k hk ↦ ?_
    rw [mem_range] at hk
    rw [ite_eq_right (by omega)]

/-- The data of a group entry: rows of bounded coefficients `cw` (`C_{k a} w_k`) and the angular
rows `A0`, `A1`, for a node row of `N` modes. -/
structure GroupRowsOk (F N : ℕ) (cw A0 A1 : ℕ → ℤ) (gc : ModeGroup × ℤ × ℤ × ℤ) : Prop where
  /-- The group contains at least one mode. -/
  size_pos : 1 ≤ gc.1.size
  /-- The group contains at most 32 modes. -/
  size_le : gc.1.size ≤ 32
  /-- The F coefficient slots per mode occupy at most 1024 slots over this group. -/
  fk : F * gc.1.size ≤ 1024
  /-- The group interval [start, start + size) lies within the N node modes. -/
  range : gc.1.start + gc.1.size ≤ N
  /-- The group coefficient word is the signed 256-bit packing of its F * size entries of cw. -/
  row : gc.2.1 = zPack 256 (F * gc.1.size) cw
  /-- Every coefficient numerator cw x has absolute value at most 2^163. -/
  cw_le : ∀ x, |cw x| ≤ 2 ^ 163
  /-- The first angular word is the signed 128-bit packing of the 199 entries of A0. -/
  ang0 : gc.2.2.1 = zPack 128 199 A0
  /-- The second angular word is the signed 128-bit packing of the 199 entries of A1. -/
  ang1 : gc.2.2.2 = zPack 128 199 A1
  /-- Every first-row angular numerator A0 q has absolute value at most 2^59. -/
  a0_le : ∀ q, |A0 q| ≤ 2 ^ 59
  /-- Every second-row angular numerator A1 q has absolute value at most 2^59. -/
  a1_le : ∀ q, |A1 q| ≤ 2 ^ 59

/-- The rounded radial combination of field `a` over group `g` (grid `2 ^ (-56)`). -/
def uRound (row F : ℕ) (cw : ℕ → ℤ) (g : ModeGroup) (a : ℕ) : ℤ :=
  zShift 152 (groupSumCoeff row g.start g.size F cw a)

/-- Rounding such a group combination by 152 bits gives the preliminary bound `2^118`, sufficient to
justify subsequent spreading before the sharper node guard is used. -/
theorem abs_uRound_le {row F : ℕ} {cw : ℕ → ℤ} {g : ModeGroup} (hK : g.size ≤ 32)
    (hcw : ∀ x, |cw x| ≤ 2 ^ 163) (a : ℕ) : |uRound row F cw g a| ≤ 2 ^ 118 := by
  unfold uRound
  rw [zShift_eq]
  have h := abs_groupSumCoeff_le (row := row) (start := g.start) (F := F) hK hcw a
  rw [abs_le] at h ⊢
  have hpos : (0 : ℤ) < 2 ^ 152 := by positivity
  constructor
  · have : (-2 ^ 118 : ℤ) * 2 ^ 152 ≤ groupSumCoeff row g.start g.size F cw a + 2 ^ (152 - 1) := by
      norm_num; linarith [h.1]
    calc (-2 ^ 118 : ℤ) = (-2 ^ 118 * 2 ^ 152) / 2 ^ 152 := by
          rw [Int.mul_ediv_cancel _ hpos.ne']
      _ ≤ _ := Int.ediv_le_ediv hpos this
  · have : groupSumCoeff row g.start g.size F cw a + 2 ^ (152 - 1) < (2 ^ 118 + 1) * 2 ^ 152 := by
      norm_num; linarith [h.2]
    have := (Int.ediv_lt_iff_lt_mul hpos).mpr this
    omega

/-- The term of group `g` in frame component `I` of field `a` at slot `q`. -/
def psiTerm (F row0 row1 : ℕ) (cwOf A0Of A1Of : ModeGroup → ℕ → ℤ) (g : ModeGroup) (I : Fin 3)
    (a q : ℕ) : ℤ :=
  if I = 0 then (if g.kind = .meridional then uRound row0 F (cwOf g) g a * A0Of g q else 0)
  else if I = 1 then (if g.kind = .meridional then uRound row1 F (cwOf g) g a * A1Of g q else 0)
  else (if g.kind = .meridional then 0 else uRound row0 F (cwOf g) g a * A1Of g q)

/-- The frame component `I` of field `a` at slot `q`: `∑_g û_{a g} A_{g I} [q]`. -/
def psiCoeff (L : List (ModeGroup × ℤ × ℤ × ℤ)) (F row0 row1 : ℕ)
    (cwOf A0Of A1Of : ModeGroup → ℕ → ℤ) (I : Fin 3) (a q : ℕ) : ℤ :=
  (L.map fun gc ↦ psiTerm F row0 row1 cwOf A0Of A1Of gc.1 I a q).sum

/-- The batched row of frame component `I`: field `a` at the slots `200 a, …, 200 a + 198`. -/
def psiRowCoeff (L : List (ModeGroup × ℤ × ℤ × ℤ)) (F row0 row1 : ℕ)
    (cwOf A0Of A1Of : ModeGroup → ℕ → ℤ) (I : Fin 3) (x : ℕ) : ℤ :=
  if x % 200 < 199 ∧ x / 200 < F then psiCoeff L F row0 row1 cwOf A0Of A1Of I (x / 200) (x % 200)
  else 0

/-- The spread rounded combinations of a valid group times an angular row. -/
theorem spread_groupRounded_mul {D : GramData} {N row : ℕ} (hSF : 80 * D.S = 256 * D.F)
    (hF : 0 < D.F) (hF100 : D.F < 100) (hrow : row < 2 ^ (80 * N)) {cw A0 A1 : ℕ → ℤ}
    {gc : ModeGroup × ℤ × ℤ × ℤ} (hg : GroupRowsOk D.F N cw A0 A1 gc) (hKS : gc.1.size < D.S)
    (A : ℕ → ℤ) :
    Int.mul (groupSpreadZ D.F (groupRounded D.S D.F row gc.1.start gc.1.size gc.2.1))
        (zPack 128 199 A) =
      zPack 128 (200 * D.F + 199) fun x ↦ if x % 200 < 199 ∧ x / 200 < D.F then
        uRound row D.F cw gc.1 (x / 200) * A (x % 200) else 0 := by
  rw [hg.row, groupRounded_eq hSF hKS hg.range hrow hF hg.size_pos hg.size_le hg.fk hg.cw_le,
    groupSpreadZ_eq (u := fun a ↦ zShift 152 (groupSumCoeff row gc.1.start gc.1.size D.F cw a))
      hF100 fun a _ ↦ abs_uRound_le hg.size_le hg.cw_le a, Int.mul_def]
  exact spread_mul_zPack D.F
    (fun a ↦ zShift 152 (groupSumCoeff row gc.1.start gc.1.size D.F cw a)) A

/-- **The batched frame components.** -/
theorem foldl_psiStep {D : GramData} {N row0 row1 : ℕ} (hSF : 80 * D.S = 256 * D.F)
    (hF : 0 < D.F) (hF100 : D.F < 100) (hrow0 : row0 < 2 ^ (80 * N))
    (hrow1 : row1 < 2 ^ (80 * N)) {cwOf A0Of A1Of : ModeGroup → ℕ → ℤ}
    (L : List (ModeGroup × ℤ × ℤ × ℤ))
    (hL : ∀ gc ∈ L, GroupRowsOk D.F N (cwOf gc.1) (A0Of gc.1) (A1Of gc.1) gc ∧ gc.1.size < D.S)
    (acc : (ℤ × ℤ × ℤ) × Bool) :
    (L.foldl (psiStep D row0 row1) acc).1 =
      (acc.1.1 + zPack 128 (200 * D.F + 199) (psiRowCoeff L D.F row0 row1 cwOf A0Of A1Of 0),
        acc.1.2.1 + zPack 128 (200 * D.F + 199) (psiRowCoeff L D.F row0 row1 cwOf A0Of A1Of 1),
        acc.1.2.2 +
          zPack 128 (200 * D.F + 199) (psiRowCoeff L D.F row0 row1 cwOf A0Of A1Of 2)) := by
  induction L generalizing acc with
  | nil => simp [psiRowCoeff, psiCoeff, zPack]
  | cons gc L ih =>
    have hgc := hL gc (List.mem_cons_self ..)
    rw [List.foldl_cons, ih (fun g hg ↦ hL g (List.mem_cons_of_mem _ hg))]
    set n := 200 * D.F + 199
    set term : Fin 3 → ℕ → ℤ := fun I x ↦ if x % 200 < 199 ∧ x / 200 < D.F then
      psiTerm D.F row0 row1 cwOf A0Of A1Of gc.1 I (x / 200) (x % 200) else 0 with hterm
    have e : ∀ I, zPack 128 n (psiRowCoeff (gc :: L) D.F row0 row1 cwOf A0Of A1Of I) =
        zPack 128 n (term I) + zPack 128 n (psiRowCoeff L D.F row0 row1 cwOf A0Of A1Of I) := by
      intro I
      rw [zPack_add]
      refine zPack_congr fun x _ ↦ ?_
      simp only [hterm, psiRowCoeff, psiCoeff, List.map_cons, List.sum_cons]
      split_ifs <;> simp
    have hstep : (psiStep D row0 row1 acc gc).1 =
        (acc.1.1 + zPack 128 n (term 0), acc.1.2.1 + zPack 128 n (term 1),
          acc.1.2.2 + zPack 128 n (term 2)) := by
      unfold psiStep
      by_cases hk : gc.1.kind = .meridional
      · simp only [hk, ↓reduceIte, Int.add_def]
        rw [hgc.1.ang0, hgc.1.ang1, spread_groupRounded_mul hSF hF hF100 hrow0 hgc.1 hgc.2,
          spread_groupRounded_mul hSF hF hF100 hrow1 hgc.1 hgc.2]
        have h2 : zPack 128 n (term 2) = 0 := by
          rw [← zPack_zero 128 n]
          refine zPack_congr fun x _ ↦ ?_
          simp [hterm, psiTerm, hk]
        rw [h2, add_zero]
        refine Prod.ext ?_ (Prod.ext ?_ rfl)
        · simp only
          congr 1
          refine zPack_congr fun x _ ↦ ?_
          simp [hterm, psiTerm, hk]
        · simp only
          congr 1
          refine zPack_congr fun x _ ↦ ?_
          simp [hterm, psiTerm, hk]
      · simp only [hk, ↓reduceIte, Int.add_def]
        rw [hgc.1.ang1, spread_groupRounded_mul hSF hF hF100 hrow0 hgc.1 hgc.2]
        have h0 : zPack 128 n (term 0) = 0 := by
          rw [← zPack_zero 128 n]
          refine zPack_congr fun x _ ↦ ?_
          simp [hterm, psiTerm, hk]
        have h1 : zPack 128 n (term 1) = 0 := by
          rw [← zPack_zero 128 n]
          refine zPack_congr fun x _ ↦ ?_
          simp [hterm, psiTerm, hk]
        rw [h0, h1, add_zero, add_zero]
        refine Prod.ext rfl (Prod.ext rfl ?_)
        simp only
        congr 1
        refine zPack_congr fun x _ ↦ ?_
        simp [hterm, psiTerm, hk]
    rw [e 0, e 1, e 2, hstep]
    simp only [Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩

/-- The guards of the field sums pass for every group of the list. -/
theorem foldl_psiStep_guard {D : GramData} {row0 row1 : ℕ} (L : List (ModeGroup × ℤ × ℤ × ℤ))
    (acc : (ℤ × ℤ × ℤ) × Bool) (h : (L.foldl (psiStep D row0 row1) acc).2 = true) :
    acc.2 = true ∧ ∀ gc ∈ L,
      zGuard 256 D.F 58 (groupRounded D.S D.F row0 gc.1.start gc.1.size gc.2.1) = true ∧
      (gc.1.kind = .meridional →
        zGuard 256 D.F 58 (groupRounded D.S D.F row1 gc.1.start gc.1.size gc.2.1) = true) := by
  induction L generalizing acc with
  | nil => exact ⟨h, fun gc hgc ↦ absurd hgc List.not_mem_nil⟩
  | cons gc L ih =>
    rw [List.foldl_cons] at h
    obtain ⟨h1, h2⟩ := ih _ h
    unfold psiStep at h1
    by_cases hk : gc.1.kind = .meridional
    · simp only [hk, ↓reduceIte, Bool.and_eq_true] at h1
      refine ⟨h1.1.1, fun g hg ↦ ?_⟩
      rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨h1.1.2, fun _ ↦ h1.2⟩
      · exact h2 g hg
    · simp only [hk, ↓reduceIte, Bool.and_eq_true] at h1
      refine ⟨h1.1, fun g hg ↦ ?_⟩
      rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨h1.2, fun h ↦ absurd h hk⟩
      · exact h2 g hg

/-- A passing guard bounds the rounded combinations by `2 ^ 57`. -/
theorem abs_uRound_le_of_guard {D : GramData} {N row : ℕ} (hSF : 80 * D.S = 256 * D.F)
    (hrow : row < 2 ^ (80 * N)) {cw A0 A1 : ℕ → ℤ}
    {gc : ModeGroup × ℤ × ℤ × ℤ} (hg : GroupRowsOk D.F N cw A0 A1 gc) (hKS : gc.1.size < D.S)
    (hG : zGuard 256 D.F 58 (groupRounded D.S D.F row gc.1.start gc.1.size gc.2.1) = true)
    {a : ℕ} (ha : a < D.F) : |uRound row D.F cw gc.1 a| ≤ 2 ^ 57 := by
  have hF : 0 < D.F := by omega
  rw [hg.row, groupRounded_eq hSF hKS hg.range hrow hF hg.size_pos hg.size_le hg.fk
    hg.cw_le] at hG
  have hfit : ZFits 256 D.F fun a ↦ zShift 152 (groupSumCoeff row gc.1.start gc.1.size D.F cw a) :=
    zFits_of_abs_le (g := 118) (by norm_num) fun a _ ↦ abs_uRound_le hg.size_le hg.cw_le a
  exact abs_le_of_zGuard hfit hG ha

/-- The frame components are bounded once the guards pass. -/
theorem abs_psiCoeff_le {F row0 row1 : ℕ} {cwOf A0Of A1Of : ModeGroup → ℕ → ℤ}
    (L : List (ModeGroup × ℤ × ℤ × ℤ)) {a : ℕ}
    (hu : ∀ gc ∈ L, |uRound row0 F (cwOf gc.1) gc.1 a| ≤ 2 ^ 57 ∧
      (gc.1.kind = .meridional → |uRound row1 F (cwOf gc.1) gc.1 a| ≤ 2 ^ 57))
    (hA : ∀ gc ∈ L, ∀ q, |A0Of gc.1 q| ≤ 2 ^ 59 ∧ |A1Of gc.1 q| ≤ 2 ^ 59) (I : Fin 3) (q : ℕ) :
    |psiCoeff L F row0 row1 cwOf A0Of A1Of I a q| ≤ L.length * 2 ^ 116 := by
  unfold psiCoeff
  induction L with
  | nil => simp
  | cons gc L ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons]
    have hgc := hu gc (List.mem_cons_self ..)
    have hAg := hA gc (List.mem_cons_self ..)
    have hrest := ih (fun g hg ↦ hu g (List.mem_cons_of_mem _ hg))
      (fun g hg ↦ hA g (List.mem_cons_of_mem _ hg))
    have hterm : |psiTerm F row0 row1 cwOf A0Of A1Of gc.1 I a q| ≤ 2 ^ 116 := by
      unfold psiTerm
      have h1 : ∀ x y : ℤ, |x| ≤ 2 ^ 57 → |y| ≤ 2 ^ 59 → |x * y| ≤ 2 ^ 116 := fun x y hx hy ↦ by
        rw [abs_mul]
        calc |x| * |y| ≤ 2 ^ 57 * 2 ^ 59 := mul_le_mul hx hy (abs_nonneg _) (by positivity)
          _ = 2 ^ 116 := by norm_num
      split_ifs with h0 hk h1' hk' hk''
      · exact h1 _ _ hgc.1 (hAg q).1
      · simp
      · exact h1 _ _ (hgc.2 hk') (hAg q).2
      · simp
      · simp
      · exact h1 _ _ hgc.1 (hAg q).2
    calc _ ≤ |psiTerm F row0 row1 cwOf A0Of A1Of gc.1 I a q| +
          |(L.map fun gc ↦ psiTerm F row0 row1 cwOf A0Of A1Of gc.1 I a q).sum| := abs_add_le _ _
      _ ≤ 2 ^ 116 + L.length * 2 ^ 116 := add_le_add hterm hrest
      _ = ((L.length + 1 : ℕ) : ℤ) * 2 ^ 116 := by push_cast; ring

/-- **The rounded frame components of a field.** -/
theorem fieldRow_eq {F a : ℕ} (ha : a < F) {c : ℕ → ℤ} {L : List (ModeGroup × ℤ × ℤ × ℤ)}
    {row0 row1 : ℕ} {cwOf A0Of A1Of : ModeGroup → ℕ → ℤ} {I : Fin 3}
    (hc : c = psiRowCoeff L F row0 row1 cwOf A0Of A1Of I)
    (hball : ∀ b < F, ∀ q, |psiCoeff L F row0 row1 cwOf A0Of A1Of I b q| ≤ 2 ^ 126) :
    fieldRow F a (zPack 128 (200 * F + 199) c) =
      zPack 128 199 fun q ↦ zShift 56 (psiCoeff L F row0 row1 cwOf A0Of A1Of I a q) := by
  have hb : ∀ q, |psiCoeff L F row0 row1 cwOf A0Of A1Of I a q| ≤ 2 ^ 126 := by aesop
  have hext : zPack 128 (200 * F + 199) c = zPack 128 (200 * F) c :=
    zPack_extend (by omega) fun x hx _ ↦ by
      rw [hc, psiRowCoeff, ite_eq_right (by intro h; have := h.2; omega)]
  have hfit : ZFits 128 (200 * F) c := zFits_of_abs_le (g := 126) (by norm_num) fun x _ ↦ by
    rw [hc, psiRowCoeff]
    split_ifs with hx
    · exact hball _ hx.2 _
    · simp
  unfold fieldRow
  simp only [Nat.mul_eq]
  rw [hext, zRestrict_zPack (by norm_num) hfit (by omega),
    zRound_zPack (by norm_num) fun q hq ↦ by
      rw [hc, psiRowCoeff]
      rw [ite_eq_left (by constructor <;> omega), show (200 * a + q) / 200 = a by omega,
        show (200 * a + q) % 200 = q by omega]
      have h := hb q
      rw [abs_le] at h
      constructor <;> norm_num <;> linarith [h.1, h.2]]
  refine zPack_congr fun q hq ↦ ?_
  rw [hc, psiRowCoeff, ite_eq_left (by constructor <;> omega), zShift_eq,
    show (200 * a + q) / 200 = a by omega, show (200 * a + q) % 200 = q by omega]

end NavierStokes.Nonuniqueness.Ball
