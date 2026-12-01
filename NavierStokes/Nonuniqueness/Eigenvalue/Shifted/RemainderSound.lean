/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.RemainderCheck
public import NavierStokes.Nonuniqueness.Eigenvalue.WeightedVelocityTable

/-!
# What the remainder check proves about integers

For data rows `T` of a `Shifted.TableFamily 𝒟` (`IsDataTable 𝒟 T`), a passing
`remainderRowCheck` of the row `i` of the component `k` bounds, for every field `a < 25` and angular
index `j < 150`, with `q` and `p` the entries `150 a + j` of the rows `i` of `Q` and `P`:

* the swirl: `|d (4q - p) + 4n ∑_k D_k tanCosCoeff k i| ≤ 2^(gSw-1)` (`abs_swirlInt_le`);
* the radial and polar components: `|d 2^64 (4q - p) ± 4n ∑_l t_l R_{lj}| ≤ 2^(gMix-1)`, with `t_l`
  the `β` sums of the data at `l` and `R` the rounded conversion entries (`abs_mixInt_le`);
* the entries `q`, `p` by `2^40` (`abs_signedSlot_le_of_guard`) and the `β` sums by `2^44`
  (`abs_tanInt_le_of_check`).

The `β` sums `tanInt 𝒟 src a l i = ∑_k dataInt 𝒟 a src l k · tanCosCoeff k i` are the rows
`tanRow T src i` (`tanRow_eq_zPack`), by one alternating suffix sum (`altSuffix_eq`, `tanRow_eq`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted

open CAS.Numerics Finset FiniteRank

set_option linter.missingDocs true

/-! ### Signed rows of natural numbers -/

/-- `2^W / 2 = 2^(W-1)` over the integers, for `W > 0`. -/
theorem two_pow_div_two_cast {W : ℕ} (hW : 0 < W) : ((2 ^ W / 2 : ℕ) : ℤ) = 2 ^ (W - 1) := by
  rw [show W = W - 1 + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
  push_cast
  congr 1

/-- A natural number below `2^(W n)` less the bias row is the signed row of its slots. -/
theorem natCast_sub_zBias {W n x : ℕ} (hW : 0 < W) (hx : x < 2 ^ (W * n)) :
    (x : ℤ) - zBias W n = zPack W n fun q ↦ signedSlot W q x := by
  rw [zBias_eq hW, zPack]
  conv_lhs => rw [← packSlots_slot hx, packSlots_eq_sum]
  push_cast
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [signedSlot, slotBias_eq, two_pow_div_two_cast hW]
  ring

/-- The signed row of a biased row of `3750` slots. -/
theorem zRow_eq {x : ℕ} (hx : x < 2 ^ (128 * 3750)) :
    zRow x = zPack 128 3750 fun q ↦ signedSlot 128 q x :=
  natCast_sub_zBias (by norm_num) hx

/-- A sum of signed rows with integer weights is the signed row of the weighted sums. -/
theorem sum_zPack_mul {ι : Type*} (s : Finset ι) (W n : ℕ) (c : ι → ℕ → ℤ) (t : ι → ℤ) :
    ∑ k ∈ s, zPack W n (c k) * t k = zPack W n fun q ↦ ∑ k ∈ s, c k q * t k := by
  simp only [zPack, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun q _ ↦ sum_congr rfl fun k _ ↦ ?_
  ring

/-! ### The alternating suffix sums -/

/-- The alternating sum of the last `c` rows, from the first of them. -/
theorem altSuffix_eq (D : ℕ → ℤ) {N c : ℕ} (hc : c ≤ N) :
    altSuffix D N c = ∑ t ∈ range c, (-1) ^ t * D (N - c + t) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    change D (N - 1 - c) - altSuffix D N c = _
    rw [ih (by omega), sum_range_succ', pow_zero, one_mul, add_zero,
      show N - (c + 1) = N - 1 - c by omega, sub_eq_add_neg, add_comm, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun t _ ↦ ?_
    rw [pow_succ, show N - 1 - c + (t + 1) = N - c + t by omega]
    ring

/-- **The `β` sums of a source by one suffix sum**: `D_i - 2 ∑_{k > i} (-1)^(k-i-1) D_k` is
`∑_k D_k tanCosCoeff k i`. -/
theorem tanRow_eq (T : ℕ → ℕ → ℕ) (src : ℕ) {i : ℕ} (hi : i < Determinant.srcRows 300 src) :
    tanRow T src i =
      ∑ k ∈ range (Determinant.srcRows 300 src), zRow (T src k) * tanCosCoeff k i := by
  set N := Determinant.srcRows 300 src
  change zRow (T src i) - 2 * altSuffix (fun k ↦ zRow (T src k)) N (N - 1 - i) = _
  rw [altSuffix_eq _ (by omega), show N - (N - 1 - i) = i + 1 by omega,
    show N = (i + 1) + (N - 1 - i) by omega, sum_range_add, sum_range_succ,
    show i + 1 + (N - 1 - i) - 1 - i = N - 1 - i by omega]
  have h0 : ∑ k ∈ range i, zRow (T src k) * tanCosCoeff k i = 0 :=
    sum_eq_zero fun k hk ↦ by rw [tanCosCoeff_eq_zero (mem_range.mp hk), mul_zero]
  have h1 : tanCosCoeff i i = 1 := by simp [tanCosCoeff]
  have h2 : ∀ t, tanCosCoeff (i + 1 + t) i = 2 * (-1) ^ (t + 1) := fun t ↦ by
    unfold tanCosCoeff
    rw [ite_eq_right (by omega), ite_eq_left (by omega), show i + 1 + t - i = t + 1 by omega]
  rw [h0, h1, zero_add, mul_one, mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun t _ ↦ ?_
  rw [h2, pow_succ]
  ring

/-! ### The data rows -/

variable {𝒟 : TableFamily} {T : ℕ → ℕ → ℕ}

/-- The `β` sum `∑_k D_k tanCosCoeff k i` of the data of the source `src`, field `a` and angular
index `l` at the odd sine `i`. -/
def tanInt (𝒟 : TableFamily) (src a l i : ℕ) : ℤ :=
  ∑ k ∈ range (Determinant.srcRows 300 src), dataInt 𝒟 a src l k * tanCosCoeff k i

/-- The signed slots of the fast data rows are the data entries. -/
theorem signedSlot_dataFast_eq {src : ℕ} (hs : src < 3) {q : ℕ} (hq : q < 3750) (m : ℕ) :
    signedSlot 128 q (dataFast 𝒟 src m) = dataInt 𝒟 (q / 150) src (q % 150) m := by
  have := signedSlot_dataFast 𝒟 hs (a := q / 150) (l := q % 150) (by omega)
    (Nat.mod_lt _ (by norm_num)) m
  rwa [Nat.div_add_mod q 150] at this

/-- The data rows of a source as signed rows. -/
theorem zRow_dataTable (hT : IsDataTable 𝒟 T) {src : ℕ} (hs : src < 3) {k : ℕ}
    (hk : k < Determinant.srcRows 300 src) :
    zRow (T src k) = zPack 128 3750 fun q ↦ dataInt 𝒟 (q / 150) src (q % 150) k := by
  rw [hT.eq hs hk, zRow_eq ((dataFast_lt 𝒟 hs k).trans_eq
    (congrArg (2 ^ ·) (by norm_num)))]
  exact zPack_congr fun q hq ↦ signedSlot_dataFast_eq hs hq k

/-- The `β` sums of a source as a signed row. -/
theorem tanRow_eq_zPack (hT : IsDataTable 𝒟 T) {src : ℕ} (hs : src < 3) {i : ℕ}
    (hi : i < Determinant.srcRows 300 src) :
    tanRow T src i = zPack 128 3750 fun q ↦ tanInt 𝒟 src (q / 150) (q % 150) i := by
  rw [tanRow_eq T src hi]
  rw [sum_congr rfl fun k hk ↦ by rw [zRow_dataTable hT hs (mem_range.mp hk)]]
  exact sum_zPack_mul _ _ _ _ _

/-- The coefficients `tanCosCoeff` are at most `2` in absolute value. -/
theorem abs_tanCosCoeff_le (k i : ℕ) : |tanCosCoeff k i| ≤ 2 := by
  unfold tanCosCoeff
  split_ifs
  · norm_num
  · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    norm_num
  · norm_num

/-- The data entries of the sources are at most `2^44`. -/
theorem abs_dataInt_le_of_isDataTable (hT : IsDataTable 𝒟 T) {src : ℕ} (hs : src < 3) {a l : ℕ}
    (ha : a < 25) (hl : l < 150) {k : ℕ} (hk : k < Determinant.srcRows 300 src) :
    |dataInt 𝒟 a src l k| ≤ 2 ^ 44 := by
  have h := natAbs_signedSlot_le_of_dataGuard 𝒟 hs (hT.guard hs hk) (k := 150 * a + l)
    (by omega)
  rw [signedSlot_dataFast 𝒟 hs ha hl] at h
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h

/-- The `β` sums are at most `2 · 302 · 2^44`. -/
theorem abs_tanInt_le (hT : IsDataTable 𝒟 T) {src : ℕ} (hs : src < 3) {a l : ℕ} (ha : a < 25)
    (hl : l < 150) (i : ℕ) : |tanInt 𝒟 src a l i| ≤ 302 * 2 ^ 45 := by
  unfold tanInt
  have hN : Determinant.srcRows 300 src ≤ 302 := by unfold Determinant.srcRows; split_ifs <;> omega
  calc |∑ k ∈ range (Determinant.srcRows 300 src), dataInt 𝒟 a src l k * tanCosCoeff k i|
      ≤ ∑ k ∈ range (Determinant.srcRows 300 src), |dataInt 𝒟 a src l k * tanCosCoeff k i| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range (Determinant.srcRows 300 src), (2 ^ 44 * 2 : ℤ) :=
        sum_le_sum fun k hk ↦ by
          rw [abs_mul]
          exact mul_le_mul (abs_dataInt_le_of_isDataTable hT hs ha hl (mem_range.mp hk))
            (abs_tanCosCoeff_le k i) (abs_nonneg _) (by norm_num)
    _ ≤ 302 * 2 ^ 45 := by
        rw [sum_const, card_range, nsmul_eq_mul]
        have : ((Determinant.srcRows 300 src : ℕ) : ℤ) ≤ 302 := by exact_mod_cast hN
        nlinarith

/-! ### The mixed rows -/

/-- The shift row holds `2^44` in every slot. -/
theorem tanShift_eq : tanShift = ∑ l ∈ range 150, (2 : ℤ) ^ 44 * 2 ^ (128 * l) := by
  unfold tanShift
  rw [Int.ofNat_eq_natCast, show Nat.pow 2 44 = 2 ^ 44 from rfl, constSlots_eq (by norm_num),
    packSlots_eq_sum]
  push_cast
  rfl

/-- `mixRow` in the notation of the integers. -/
theorem mixRow_def (rows : List ℕ) (rowSum : ℕ) (s G ts : ℤ) (a : ℕ) :
    mixRow rows rowSum s G ts a = zRestrict 128 3750 (150 * a) 150 G +
      s * ((slotDot 128 (zRestrict 128 3750 (150 * a) 150 ts + tanShift).toNat rows : ℤ) -
        ((2 ^ 44 * rowSum : ℕ) : ℤ)) :=
  rfl

/-- **The mixed row of a field.** With the rows `R_l` packed from the entries `R l j` and the
window of `t` within `2^44`, the mixed row of the field `a` is the row of
`g (150 a + j) + s ∑_l t (150 a + l) R l j`. -/
theorem mixRow_eq {rows : List ℕ} {R : ℕ → ℕ → ℕ} (hlen : rows.length = 150)
    (hR : ∀ l < 150, rows.getD l 0 = packSlots 128 150 (R l)) (s : ℤ) {g t : ℕ → ℤ}
    (hg : ZFits 128 3750 g) (ht : ∀ q < 3750, |t q| ≤ 2 ^ 44) {a : ℕ} (ha : a < 25) :
    mixRow rows (listRowSum rows) s (zPack 128 3750 g) (zPack 128 3750 t) a =
      zPack 128 150 fun j ↦ g (150 * a + j) + s * ∑ l ∈ range 150, t (150 * a + l) * R l j := by
  have htf : ZFits 128 3750 t := zFits_of_abs_le (g := 44) (by norm_num) ht
  rw [mixRow_def, zRestrict_zPack (by norm_num) hg (by omega),
    zRestrict_zPack (by norm_num) htf (by omega)]
  set u : ℕ → ℤ := fun l ↦ t (150 * a + l)
  have hu : ∀ l < 150, |u l| ≤ 2 ^ 44 := fun l hl ↦ ht _ (by omega)
  have hpos : ∀ l < 150, 0 ≤ u l + 2 ^ 44 := fun l hl ↦ by
    have := (abs_le.mp (hu l hl)).1; linarith
  have hlt : ∀ l < 150, (u l + 2 ^ 44).toNat < 2 ^ 128 := fun l hl ↦ by
    have := (abs_le.mp (hu l hl)).2
    have h2 : u l + 2 ^ 44 < 2 ^ 128 := by linarith
    omega
  have hS : (zPack 128 150 u + tanShift).toNat =
      packSlots 128 150 fun l ↦ (u l + 2 ^ 44).toNat := by
    have e : zPack 128 150 u + tanShift =
        ((packSlots 128 150 fun l ↦ (u l + 2 ^ 44).toNat : ℕ) : ℤ) := by
      rw [tanShift_eq, zPack, ← sum_add_distrib, packSlots_eq_sum]
      simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      refine sum_congr rfl fun l hl ↦ ?_
      rw [Int.toNat_of_nonneg (hpos l (mem_range.mp hl))]
      ring
    rw [e, Int.toNat_natCast]
  have hdot : (slotDot 128 (zPack 128 150 u + tanShift).toNat rows : ℤ) =
      ∑ l ∈ range 150, (u l + 2 ^ 44) * zPack 128 150 fun j ↦ (R l j : ℤ) := by
    rw [hS, slotDot_eq, hlen]
    simp only [Nat.cast_sum, Nat.cast_mul]
    refine sum_congr rfl fun l hl ↦ ?_
    have hl' := mem_range.mp hl
    rw [slot_packed_eq hlt, ite_eq_left hl', hR l hl', packSlots_eq_sum, zPack,
      Int.toNat_of_nonneg (hpos l hl')]
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hsum : ((2 ^ 44 * listRowSum rows : ℕ) : ℤ) =
      ∑ l ∈ range 150, 2 ^ 44 * zPack 128 150 fun j ↦ (R l j : ℤ) := by
    rw [listRowSum_eq, hlen, mul_sum]
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    refine sum_congr rfl fun l hl ↦ ?_
    rw [hR l (mem_range.mp hl), packSlots_eq_sum, zPack]
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hdot, hsum, ← sum_sub_distrib]
  have e : ∑ l ∈ range 150, ((u l + 2 ^ 44) * zPack 128 150 (fun j ↦ (R l j : ℤ)) -
      2 ^ 44 * zPack 128 150 fun j ↦ (R l j : ℤ)) =
      ∑ l ∈ range 150, zPack 128 150 (fun j ↦ (R l j : ℤ)) * u l :=
    sum_congr rfl fun l _ ↦ by ring
  rw [e, sum_zPack_mul, zPack_smul, zPack_add]
  refine zPack_congr fun j _ ↦ ?_
  simp only [u, mul_comm (R _ j : ℤ)]

/-! ### What a passing check bounds -/

variable {Q : ℕ → ℕ → ℕ} {rows : ℕ → List ℕ} {rowSum : ℕ → ℕ} {n d gMix gSw k i : ℕ}

/-- The sign of the mixed rows: `4n` for the radial component and `-4n` for the polar one. -/
def mixSign (n k : ℕ) : ℤ := if k = 0 then 4 * n else -(4 * n)

/-- The table `P` of the route at the spectral parameter `0`: row `i` of the component `k`. -/
abbrev pRow (k i : ℕ) : ℕ := Determinant.residualKernel.dataRow (4 + k) i

/-- The integer remainder of the radial or polar component checked by the mixed rows. -/
def mixInt (𝒟 : TableFamily) (Q : ℕ → ℕ → ℕ) (n d k i a j : ℕ) : ℤ :=
  (d * 2 ^ 64 : ℤ) * (4 * signedSlot 128 (150 * a + j) (Q k i) -
      signedSlot 128 (150 * a + j) (pRow k i)) +
    mixSign n k * ∑ l ∈ range 150, tanInt 𝒟 k a l i * convRound k l j

/-- The integer remainder of the swirl component. -/
def swirlInt (𝒟 : TableFamily) (Q : ℕ → ℕ → ℕ) (n d i a j : ℕ) : ℤ :=
  (d : ℤ) * (4 * signedSlot 128 (150 * a + j) (Q 2 i) - signedSlot 128 (150 * a + j) (pRow 2 i)) +
    4 * n * tanInt 𝒟 2 a j i

/-- The parts of a passing check. -/
theorem remainderRowCheck_parts (h : remainderRowCheck T Q rows rowSum n d gMix gSw k i = true) :
    signedGuardCheck 128 41 3750 (Q k i) = true ∧ signedGuardCheck 128 41 3750 (pRow k i) = true ∧
      zGuard 128 3750 45 (tanRow T k i) = true ∧
      (k < 2 → ∀ a < 25, zGuard 128 150 gMix (mixRow (rows k) (rowSum k) (mixSign n k)
        ((d * 2 ^ 64 : ℕ) * (4 * zRow (Q k i) - zRow (pRow k i))) (tanRow T k i) a) = true) ∧
      (2 ≤ k → zGuard 128 3750 gSw ((d : ℤ) * (4 * zRow (Q k i) - zRow (pRow k i)) +
        ((4 * n : ℕ) : ℤ) * tanRow T k i) = true) := by
  unfold remainderRowCheck at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := h
  refine ⟨h₁, h₂, h₃, fun hk a ha ↦ ?_, fun hk ↦ ?_⟩
  · rw [show Nat.ble 2 k = false from Bool.eq_false_iff.mpr fun e ↦ by
      have := Nat.ble_eq.mp e; omega, Bool.cond_false] at h₄
    have := natAll_spec h₄ ha
    have hs : cond (Nat.beq k 0) (Int.ofNat (Nat.mul 4 n)) (Int.neg (Int.ofNat (Nat.mul 4 n))) =
        mixSign n k := by
      unfold mixSign
      by_cases h0 : k = 0
      · subst h0; rfl
      · rw [ite_eq_right h0, show Nat.beq k 0 = false from Bool.eq_false_iff.mpr fun e ↦
          h0 (Nat.beq_eq.mp e), Bool.cond_false]
        rfl
    rw [hs] at this
    exact this
  · rw [show Nat.ble 2 k = true from Nat.ble_eq.mpr hk, Bool.cond_true] at h₄
    exact h₄

/-- An entry of a row that passes the guard of `2^40`. -/
theorem abs_signedSlot_le_of_guard {x : ℕ} (h : signedGuardCheck 128 41 3750 x = true) {q : ℕ}
    (hq : q < 3750) : |signedSlot 128 q x| ≤ 2 ^ 40 := by
  have := natAbs_signedSlot_le_of_signedGuardCheck (by norm_num) h hq
  rw [slotBias_succ] at this
  rw [Int.abs_eq_natAbs]
  exact_mod_cast this

/-- The row of a passing guard of `2^40` as a signed row. -/
theorem zRow_eq_of_guard {x : ℕ} (h : signedGuardCheck 128 41 3750 x = true) :
    zRow x = zPack 128 3750 fun q ↦ signedSlot 128 q x :=
  zRow_eq (lt_of_signedGuardCheck h)

/-- `150 a + l` is the entry `l` of the field `a`. -/
theorem div_mod_150 {a l : ℕ} (hl : l < 150) : (150 * a + l) / 150 = a ∧ (150 * a + l) % 150 = l :=
  ⟨by omega, by omega⟩

/-- The source rows past `300` exist. -/
theorem lt_srcRows {i : ℕ} (hi : i < 301) (src : ℕ) : i < Determinant.srcRows 300 src := by
  unfold Determinant.srcRows
  split_ifs <;> omega

/-- The `β` sums of a row that passes the check are at most `2^44`. -/
theorem abs_tanInt_le_of_check (hT : IsDataTable 𝒟 T) (hk : k < 3) (hi : i < 301)
    (h : remainderRowCheck T Q rows rowSum n d gMix gSw k i = true) {a l : ℕ} (ha : a < 25)
    (hl : l < 150) : |tanInt 𝒟 k a l i| ≤ 2 ^ 44 := by
  have hg := (remainderRowCheck_parts h).2.2.1
  rw [tanRow_eq_zPack hT hk (lt_srcRows hi k)] at hg
  have hfit : ZFits 128 3750 fun q ↦ tanInt 𝒟 k (q / 150) (q % 150) i :=
    zFits_of_abs_le (g := 54) (by norm_num) fun q hq ↦
      (abs_tanInt_le hT hk (by omega) (Nat.mod_lt _ (by norm_num)) i).trans (by norm_num)
  have := abs_le_of_zGuard hfit hg (q := 150 * a + l) (by omega)
  simpa only [(div_mod_150 hl).1, (div_mod_150 hl).2] using this

/-- **The radial and polar remainders of a passing check.** For conversion rows that are the
packed rounded entries, below `2^66`, a passing check of the row `i` of the component `k < 2`
bounds the integer remainder of every field and angular index by `2^(gMix-1)`. -/
theorem abs_mixInt_le (hT : IsDataTable 𝒟 T)
    (hrows : ∀ l < 150, (rows k).getD l 0 = convRoundRow k l) (hlen : (rows k).length = 150)
    (hsum : rowSum k = listRowSum (rows k)) (hR : ∀ l < 150, ∀ j < 150, convRound k l j < 2 ^ 66)
    (hn : n ≤ 64) (hd : d ≤ 1024) (hk : k < 2) (hi : i < 301)
    (h : remainderRowCheck T Q rows rowSum n d gMix gSw k i = true) {a j : ℕ} (ha : a < 25)
    (hj : j < 150) : |mixInt 𝒟 Q n d k i a j| ≤ 2 ^ (gMix - 1) := by
  obtain ⟨hq, hp, -, hmix, -⟩ := remainderRowCheck_parts h
  have hm := hmix hk a ha
  set g : ℕ → ℤ := fun q ↦ (d * 2 ^ 64 : ℤ) * (4 * signedSlot 128 q (Q k i) -
    signedSlot 128 q (pRow k i))
  have hG : ((d * 2 ^ 64 : ℕ) : ℤ) * (4 * zRow (Q k i) - zRow (pRow k i)) = zPack 128 3750 g := by
    rw [zRow_eq_of_guard hq, zRow_eq_of_guard hp, zPack_smul, zPack_sub, zPack_smul]
    push_cast
    rfl
  have hgb : ∀ q < 3750, |g q| ≤ 2 ^ 117 := fun q hq' ↦ by
    have h1 := abs_signedSlot_le_of_guard hq hq'
    have h2 := abs_signedSlot_le_of_guard hp hq'
    have hd' : (d : ℤ) ≤ 1024 := by exact_mod_cast hd
    have h3 : |4 * signedSlot 128 q (Q k i) - signedSlot 128 q (pRow k i)| ≤ 5 * 2 ^ 40 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 4)]
      linarith
    simp only [g, abs_mul, Nat.abs_cast, abs_pow, abs_two]
    calc (d : ℤ) * 2 ^ 64 * |4 * signedSlot 128 q (Q k i) - signedSlot 128 q (pRow k i)|
        ≤ 1024 * 2 ^ 64 * (5 * 2 ^ 40) := by gcongr
      _ ≤ 2 ^ 117 := by norm_num
  have hgfit : ZFits 128 3750 g := zFits_of_abs_le (g := 117) (by norm_num) hgb
  have ht : ∀ q < 3750, |tanInt 𝒟 k (q / 150) (q % 150) i| ≤ 2 ^ 44 := fun q hq' ↦
    abs_tanInt_le_of_check hT (by omega) hi h (by omega) (Nat.mod_lt _ (by norm_num))
  rw [hG, tanRow_eq_zPack hT (by omega) (lt_srcRows hi k), hsum,
    mixRow_eq hlen (fun l hl ↦ hrows l hl) _ hgfit ht ha] at hm
  have hs : |mixSign n k| ≤ 256 := by
    unfold mixSign
    have : (n : ℤ) ≤ 64 := by exact_mod_cast hn
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith [Int.natCast_nonneg n]
  have hfit : ZFits 128 150 fun j ↦ g (150 * a + j) + mixSign n k *
      ∑ l ∈ range 150, tanInt 𝒟 k ((150 * a + l) / 150) ((150 * a + l) % 150) i *
        convRound k l j := by
    refine zFits_of_abs_le (g := 126) (by norm_num) fun j hj ↦ ?_
    have h1 := hgb (150 * a + j) (by omega)
    have h2 : |∑ l ∈ range 150, tanInt 𝒟 k ((150 * a + l) / 150) ((150 * a + l) % 150) i *
        convRound k l j| ≤ 150 * (2 ^ 44 * 2 ^ 66) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum (g := fun _ ↦ (2 ^ 44 * 2 ^ 66 : ℤ)) fun l hl ↦ ?_).trans
        (by rw [sum_const, card_range, nsmul_eq_mul]; norm_num)
      have hl' := mem_range.mp hl
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul (ht (150 * a + l) (by omega))
        (by exact_mod_cast (hR l hl' j hj).le) (Nat.cast_nonneg _) (by norm_num)
    calc |g (150 * a + j) + mixSign n k * ∑ l ∈ range 150,
          tanInt 𝒟 k ((150 * a + l) / 150) ((150 * a + l) % 150) i * convRound k l j|
        ≤ 2 ^ 117 + 256 * (150 * (2 ^ 44 * 2 ^ 66)) := by
          refine (abs_add_le _ _).trans (add_le_add h1 ?_)
          rw [abs_mul]
          exact mul_le_mul hs h2 (abs_nonneg _) (by norm_num)
      _ ≤ 2 ^ 126 := by norm_num
  have := abs_le_of_zGuard hfit hm hj
  simp only [g] at this
  unfold mixInt
  convert this using 4
  refine sum_congr rfl fun l hl ↦ ?_
  rw [(div_mod_150 (mem_range.mp hl)).1, (div_mod_150 (mem_range.mp hl)).2]

/-- **The swirl remainders of a passing check.** A passing check of the row `i` of the swirl
bounds the integer remainder of every field and angular index by `2^(gSw-1)`. -/
theorem abs_swirlInt_le (hT : IsDataTable 𝒟 T) (hn : n ≤ 64) (hd : d ≤ 1024) (hi : i < 301)
    (h : remainderRowCheck T Q rows rowSum n d gMix gSw 2 i = true) {a j : ℕ} (ha : a < 25)
    (hj : j < 150) : |swirlInt 𝒟 Q n d i a j| ≤ 2 ^ (gSw - 1) := by
  obtain ⟨hq, hp, -, -, hsw⟩ := remainderRowCheck_parts h
  have hs := hsw le_rfl
  have ht : ∀ q < 3750, |tanInt 𝒟 2 (q / 150) (q % 150) i| ≤ 2 ^ 44 := fun q hq' ↦
    abs_tanInt_le_of_check hT (by omega) hi h (by omega) (Nat.mod_lt _ (by norm_num))
  set c : ℕ → ℤ := fun q ↦ (d : ℤ) * (4 * signedSlot 128 q (Q 2 i) - signedSlot 128 q (pRow 2 i)) +
    4 * n * tanInt 𝒟 2 (q / 150) (q % 150) i
  have hc : (d : ℤ) * (4 * zRow (Q 2 i) - zRow (pRow 2 i)) + ((4 * n : ℕ) : ℤ) * tanRow T 2 i =
      zPack 128 3750 c := by
    rw [zRow_eq_of_guard hq, zRow_eq_of_guard hp, tanRow_eq_zPack hT (by norm_num)
      (lt_srcRows hi 2), zPack_smul, zPack_sub, zPack_smul, zPack_smul, zPack_add]
    push_cast
    rfl
  have hfit : ZFits 128 3750 c := by
    refine zFits_of_abs_le (g := 62) (by norm_num) fun q hq' ↦ ?_
    have h1 := abs_signedSlot_le_of_guard hq hq'
    have h2 := abs_signedSlot_le_of_guard hp hq'
    have h3 := ht q hq'
    have hd' : (d : ℤ) ≤ 1024 := by exact_mod_cast hd
    have hn' : (n : ℤ) ≤ 64 := by exact_mod_cast hn
    simp only [c]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast,
      abs_of_pos (by norm_num : (0 : ℤ) < 4)]
    have h4 : |4 * signedSlot 128 q (Q 2 i) - signedSlot 128 q (pRow 2 i)| ≤ 5 * 2 ^ 40 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 4)]
      linarith
    calc (d : ℤ) * |4 * signedSlot 128 q (Q 2 i) - signedSlot 128 q (pRow 2 i)| +
          4 * n * |tanInt 𝒟 2 (q / 150) (q % 150) i|
        ≤ 1024 * (5 * 2 ^ 40) + 4 * 64 * 2 ^ 44 := by
          gcongr
      _ ≤ 2 ^ 62 := by norm_num
  rw [hc] at hs
  have := abs_le_of_zGuard hfit hs (q := 150 * a + j) (by omega)
  simpa only [c, swirlInt, (div_mod_150 hj).1, (div_mod_150 hj).2] using this

end NavierStokes.Nonuniqueness.Shifted
