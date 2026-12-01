/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.KernelRows
public import NavierStokes.Nonuniqueness.Determinant.ResidualRowsSpec
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Ring.RingNF

/-!
# The residual rows of the even kernel as integer arithmetic

The even field series spread to the product width are rounded by `2^60` to slots `xVal + cf`
(`slot_evFieldXOf`), padded to `301` coefficients (`slot_evPadX`), and their field-only parts
brought to the offset `cF` (`evOnlyFOf_spec`). Slot `q` of a residual row is then the sum of the
products of the rounded field rows with the profile combinations, the field-only parts in their
place and the offset `2^143` (`evResTarget`, `evResRowOf_spec`), and the rows rounded to the
pairing scale have the slots `xiVal + cr` (`evResXiOf_spec`). The widths are those of the odd
program (`RParamSpec`, `GParamSpec`, `XParamSpec`), the roundings of the field series those of
`EvFParamSpec`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics Finset NavierStokes.Nonuniqueness.Determinant
open NavierStokes.Nonuniqueness.Determinant.ResidualRows (prodTerms onlyTerms)

variable (R : ResidualRows)

/-- The roundings of the even field series and of the residual rows. -/
structure EvFParamSpec : Prop where
  /-- Field series are rounded to the product scale by division by `2^60`. -/
  kf : R.kf = 60
  /-- The packed field rounding uses intermediate offset `2^100`. -/
  βf : R.βf = 2 ^ 100
  /-- Rounded field coefficients are stored with offset `2^66`. -/
  cf : R.cf = 2 ^ 66
  /-- Field-only terms require no further power-of-two shift at the even product scale. -/
  sF : R.sF = 0
  /-- Field-only rows are brought to offset `2^127` before insertion in the residual. -/
  cF : R.cF = 2 ^ 127
  /-- Residual rows use 144-bit slots, with signed values offset by `2^143`. -/
  wR : R.wR = 144

variable {R}

private theorem bias_eq (hR : R.RParamSpec) : (slotBias R.K.W : ℤ) = 2 ^ 159 := by
  rw [hR.W, slotBias_succ 159]; norm_num

/-- For the sixteen named even series, the field-series selector is exactly the spread of the
corresponding kernel series. -/
theorem evFieldSAt_eq (st : ℕ → ℕ) (a j : ℕ) {p : ℕ} (hp : p < 16) :
    evFieldSAt R st a j p = R.spreadS (evFieldSeriesOf R.K st a j p) := by
  interval_cases p <;> rfl

/-- Every even compact field series has length 300 or 301, according to its angular parity. -/
theorem evFLen_cases (p : ℕ) : evFLen p = 300 ∨ evFLen p = 301 := by
  unfold evFLen; cases Nat.ble 8 p && Nat.ble p 12 <;> simp

/-! ### Field rows -/

variable (R) in
/-- The value of a spread even series slot rounded to the product scale. -/
def evXVal (fs l : ℕ) : ℤ := ((slot R.Wp l fs : ℤ) - slotBias R.K.W + 2 ^ 59) / 2 ^ 60

/-- **The even field series at the product scale.** With the slots of a spread series within
`2^126` of the bias, the rounded row has the slots `evXVal + cf`. -/
theorem slot_evFieldXOf (hR : R.RParamSpec) (hF : EvFParamSpec R) {fs p : ℕ}
    (hfs : fs < 2 ^ (R.Wp * (evFLen p + 1)))
    (hslot : ∀ l < evFLen p + 1, |(slot R.Wp l fs : ℤ) - slotBias R.K.W| ≤ 2 ^ 126) :
    evFieldXOf R fs p < 2 ^ (R.Wp * (evFLen p + 1)) ∧
      ∀ l < evFLen p + 1, (slot R.Wp l (evFieldXOf R fs p) : ℤ) = evXVal R fs l + R.cf := by
  have hb := bias_eq hR
  have hy : ∀ l < evFLen p + 1, slot R.Wp l fs < 2 ^ R.K.W := by
    intro l hl
    have h := abs_le.mp (hslot l hl)
    rw [hb] at h
    have : (slot R.Wp l fs : ℤ) < 2 ^ 160 := by linarith [h.2]
    rw [hR.W]; exact_mod_cast this
  have h := slot_roundRow_sub (W := R.Wp) (w := R.K.W) (m := evFLen p + 1) (k := R.kf)
    (β := R.βf) (c := R.cf) (by rw [hR.W]; norm_num) (by rw [hF.kf]; norm_num)
    (by rw [hF.kf, hR.Wp]; norm_num) hfs hy (by rw [hR.W, hF.βf, hF.kf]; norm_num)
    (by rw [hR.W, hF.βf, hF.kf, hR.Wp]; norm_num) (by rw [hF.cf, hF.βf]; norm_num)
    (fun l hl ↦ by
      have h1 := abs_le.mp (hslot l hl)
      rw [hb] at h1
      rw [hF.kf, hF.cf, hR.W, abs_le]
      push_cast
      constructor
      · rw [Int.le_ediv_iff_mul_le (by norm_num)]; linarith [h1.1]
      · exact (Int.ediv_le_iff_le_mul (by norm_num)).mpr (by linarith [h1.2]))
  refine ⟨h.1, fun l hl ↦ ?_⟩
  unfold evFieldXOf ResidualRows.cst
  rw [Nat.sub_eq, h.2 l hl, evXVal, hF.kf, hR.W, slotBias_succ 159]
  push_cast
  rfl

variable (R) in
/-- The coefficient `t` of the padded rounded even field series `x` of index `p` (offset `cf`
removed): the series of `301` coefficients as they are, those of `300` with a zero coefficient
above (`top`) or below. -/
def evXpVal (x p : ℕ) (top : Bool) (t : ℕ) : ℤ :=
  if evFLen p = 301 then (slot R.Wp (t + 1) x : ℤ) - R.cf
  else if top then (if t < 300 then (slot R.Wp (t + 1) x : ℤ) - R.cf else 0)
  else if t = 0 then 0 else (slot R.Wp t x : ℤ) - R.cf

/-- **Padded even field rows.** -/
theorem slot_evPadX (hR : R.RParamSpec) (hF : EvFParamSpec R) {x p : ℕ} (top : Bool)
    (hx : x < 2 ^ (R.Wp * (evFLen p + 1))) :
    evPadX R x p top < 2 ^ (R.Wp * 301) ∧
      ∀ t < 301, (slot R.Wp t (evPadX R x p top) : ℤ) = evXpVal R x p top t + R.cf := by
  have hW : 0 < R.Wp := by rw [hR.Wp]; norm_num
  have hcf : R.cf < 2 ^ R.Wp := by rw [hF.cf, hR.Wp]; norm_num
  have hsh : ∀ t, slot R.Wp t (x >>> R.Wp) = slot R.Wp (t + 1) x := fun t ↦ by
    rw [Nat.shiftRight_eq_div_pow, show 2 ^ R.Wp = 2 ^ (R.Wp * 1) by rw [Nat.mul_one],
      slot_div_two_pow]
  have hshlt : ∀ n, x < 2 ^ (R.Wp * (n + 1)) → x >>> R.Wp < 2 ^ (R.Wp * n) := fun n h ↦ by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    rwa [show R.Wp * n + R.Wp = R.Wp * (n + 1) by ring]
  unfold evPadX evXpVal
  simp only [show Nat.shiftRight x R.Wp = x >>> R.Wp from rfl]
  rcases evFLen_cases p with h | h
  · rw [h] at hx ⊢
    simp only [show Nat.beq 300 301 = false from rfl, Bool.cond_false, show (300 : ℕ) ≠ 301 by
      norm_num, ↓reduceIte]
    have h300 := hshlt 300 hx
    cases top
    · simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      have hlt : (x >>> R.Wp) * 2 ^ R.Wp + R.cf < 2 ^ (R.Wp * 301) := by
        calc (x >>> R.Wp) * 2 ^ R.Wp + R.cf < (x >>> R.Wp) * 2 ^ R.Wp + 2 ^ R.Wp := by omega
          _ = (x >>> R.Wp + 1) * 2 ^ R.Wp := by ring
          _ ≤ 2 ^ (R.Wp * 300) * 2 ^ R.Wp := Nat.mul_le_mul_right _ h300
          _ = 2 ^ (R.Wp * 301) := by rw [← pow_add]; ring_nf
      refine ⟨hlt, fun t ht ↦ ?_⟩
      rw [Nat.add_eq, Nat.mul_eq, add_comm, show (x >>> R.Wp) * 2 ^ R.Wp =
        (x >>> R.Wp) * 2 ^ (R.Wp * 1) by rw [Nat.mul_one], slot_add_mul_pow (by rwa [Nat.mul_one])]
      by_cases ht0 : t = 0
      · subst ht0; rw [ite_eq_left (by norm_num), ite_eq_left rfl, slot_of_lt hcf]; simp
      · rw [ite_eq_right (by omega), ite_eq_right ht0, hsh, Nat.sub_add_cancel (by omega)]
        ring
    · simp only [Bool.cond_true, ↓reduceIte]
      have hlt : x >>> R.Wp + R.cf * 2 ^ (R.Wp * 300) < 2 ^ (R.Wp * 301) := by
        calc x >>> R.Wp + R.cf * 2 ^ (R.Wp * 300) < 2 ^ (R.Wp * 300) + R.cf * 2 ^ (R.Wp * 300) := by
              omega
          _ = (R.cf + 1) * 2 ^ (R.Wp * 300) := by ring
          _ ≤ 2 ^ R.Wp * 2 ^ (R.Wp * 300) := Nat.mul_le_mul_right _ hcf
          _ = 2 ^ (R.Wp * 301) := by rw [← pow_add]; ring_nf
      refine ⟨hlt, fun t ht ↦ ?_⟩
      rw [Nat.add_eq, Nat.mul_eq, slot_add_mul_pow h300]
      by_cases ht3 : t < 300
      · rw [ite_eq_left ht3, ite_eq_left ht3, hsh]; ring
      · rw [ite_eq_right ht3, ite_eq_right ht3, show t - 300 = 0 by omega, slot_of_lt hcf]; simp
  · rw [h] at hx ⊢
    simp only [show Nat.beq 301 301 = true from rfl, Bool.cond_true, ↓reduceIte]
    refine ⟨hshlt 301 hx, fun t ht ↦ ?_⟩
    rw [hsh]; ring

/-! ### Field-only series -/

/-- **The even field-only series.** -/
theorem evOnlyFOf_spec (hR : R.RParamSpec) (hF : EvFParamSpec R) {fs p : ℕ} {Fv : ℕ → ℤ}
    (hfs : fs < 2 ^ (R.Wp * (evFLen p + 1)))
    (hs : ∀ i < evFLen p, (slot R.Wp (i + 1) fs : ℤ) = Fv i + slotBias R.K.W)
    (hb : ∀ i < evFLen p, |Fv i| ≤ R.cF) :
    evOnlyFOf R fs p < 2 ^ (R.Wp * evFLen p) ∧
      (evOnlyFOf R fs p : ℤ) = zPack R.Wp (evFLen p) fun i ↦ Fv i + R.cF := by
  have hW : 0 < R.Wp := by rw [hR.Wp]; norm_num
  have hsh : fs >>> R.Wp < 2 ^ (R.Wp * evFLen p) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    rwa [show R.Wp * evFLen p + R.Wp = R.Wp * (evFLen p + 1) by ring]
  have hslot : ∀ i, slot R.Wp i (fs >>> R.Wp) = slot R.Wp (i + 1) fs := fun i ↦ by
    rw [Nat.shiftRight_eq_div_pow, show 2 ^ R.Wp = 2 ^ (R.Wp * 1) by rw [Nat.mul_one],
      slot_div_two_pow]
  have hcF : R.cF ≤ slotBias R.K.W := by rw [hR.W, slotBias_succ 159, hF.cF]; norm_num
  have hge : ∀ i < evFLen p, slotBias R.K.W - R.cF ≤ slot R.Wp i (fs >>> R.Wp) := by
    intro i hi
    have h1 := hs i hi
    have h2 := (abs_le.mp (hb i hi)).1
    rw [hslot]
    have : ((slotBias R.K.W - R.cF : ℕ) : ℤ) ≤ slot R.Wp (i + 1) fs := by
      rw [Nat.cast_sub hcF]; linarith
    exact_mod_cast this
  unfold evOnlyFOf ResidualRows.cst
  rw [Nat.sub_eq, show Nat.shiftRight fs R.Wp = fs >>> R.Wp from rfl,
    slot_sub_constSlots hW hsh hge]
  refine ⟨packSlots_lt fun i _ ↦ lt_of_le_of_lt (Nat.sub_le _ _) (slot_lt _ _ _), ?_⟩
  rw [cast_packSlots]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' := mem_range.mp hi
  dsimp only
  rw [Nat.cast_sub (hge i hi'), hslot, hs i hi', Nat.cast_sub hcF]
  ring

/-! ### Residual rows -/

variable (R) in
/-- The residual row of the component `k` at the coefficient `n`: the products of the rounded
field series and profile combinations, the field-only parts at `2^sF` in their place, and the
offset `2^(wR - 1)`. -/
def evResTarget (xv gv Fv : ℕ → ℕ → ℤ) (k n : ℕ) : ℤ :=
  ((prodTerms k).map fun t ↦ zConv 301 302 (xv t.1) (gv t.2) n).sum +
    2 ^ R.sF * ((onlyTerms k).map fun p ↦
      if evOnlyOff k ≤ n ∧ n - evOnlyOff k < evFLen p then Fv p (n - evOnlyOff k) else 0).sum +
    if n < 602 then 2 ^ (R.wR - 1) else 0

/-- An even residual component uses at most two field-only series of the same compact length; after
their placement offset, they end no later than slot 451. -/
theorem evOnlyTerms_spec {k : ℕ} : (onlyTerms k).length ≤ 2 ∧ ∀ p ∈ onlyTerms k,
    evFLen p = evFLen ((onlyTerms k).headD 0) ∧ evFLen p + evOnlyOff k ≤ 452 := by
  unfold onlyTerms evOnlyOff
  cases h0 : Nat.beq k 0 <;> cases h1 : Nat.beq k 1 <;> cases h2 : Nat.beq k 2 <;>
    simp [evFLen]

private theorem cast_evProdSumOf {xp : ℕ → Bool → ℕ} {cb : ℕ → ℕ} {k : ℕ}
    {a b : ℕ → ℕ → ℤ}
    (hx : ∀ t ∈ prodTerms k, (xp t.1 (!Nat.beq k 2) : ℤ) = zPack R.Wp 301 (a t.1))
    (hg : ∀ t ∈ prodTerms k, (cb t.2 : ℤ) = zPack R.Wp 302 (b t.2)) :
    (evProdSumOf xp cb k : ℤ) = zPack R.Wp 603 fun q ↦
      ((prodTerms k).map fun t ↦ zConv 301 302 (a t.1) (b t.2) q).sum := by
  unfold evProdSumOf
  rw [listRowSum_eq_sum, Nat.cast_list_sum, List.map_map, ← list_sum_pval]
  refine congrArg List.sum (List.map_congr_left fun t ht ↦ ?_)
  simp only [Function.comp_apply, Nat.mul_eq, Nat.cast_mul]
  rw [hx t ht, hg t ht, zPack_mul]

private theorem cast_evProdField (hR : R.RParamSpec) {xp : ℕ → Bool → ℕ} {k : ℕ}
    {a : ℕ → ℕ → ℤ}
    (hx : ∀ t ∈ prodTerms k, (xp t.1 (!Nat.beq k 2) : ℤ) = zPack R.Wp 301 (a t.1)) :
    ((evProdFieldSumOf xp k * R.cst 302 1 : ℕ) : ℤ) = zPack R.Wp 603 fun q ↦
      ((prodTerms k).map fun t ↦ zConv 301 302 (a t.1) (fun _ ↦ 1) q).sum := by
  unfold evProdFieldSumOf
  rw [Nat.cast_mul, listRowSum_eq_sum, Nat.cast_list_sum, List.map_map, R.cast_cst hR]
  have h : ((prodTerms k).map ((Nat.cast : ℕ → ℤ) ∘ fun t ↦ xp t.1 (!Nat.beq k 2))).sum =
      zPack R.Wp 301 fun i ↦ ((prodTerms k).map fun t ↦ a t.1 i).sum := by
    rw [← list_sum_pval]
    exact congrArg List.sum (List.map_congr_left fun t ht ↦ hx t ht)
  rw [h, zPack_mul]
  exact zPack_congr fun q _ ↦ by rw [show ((1 : ℕ) : ℤ) = 1 from rfl, zconv_list_left]

/-- The value of an even residual row as a polynomial in `2^Wp`. -/
private theorem cast_evResRowOf (hR : R.RParamSpec) {xp : ℕ → Bool → ℕ} {fs cb : ℕ → ℕ}
    {k : ℕ} {xv gv Fv : ℕ → ℕ → ℤ}
    (hx : ∀ t ∈ prodTerms k, (xp t.1 (!Nat.beq k 2) : ℤ) = zPack R.Wp 301 fun i ↦ xv t.1 i + R.cf)
    (hg : ∀ t ∈ prodTerms k, (cb t.2 : ℤ) = zPack R.Wp 302 fun j ↦ gv t.2 j + R.cg)
    (hf : ∀ p ∈ onlyTerms k, (evOnlyFOf R (fs p) p : ℤ) =
      zPack R.Wp (evFLen ((onlyTerms k).headD 0)) fun i ↦ Fv p i + R.cF)
    (hpos : ∀ q < 603, 0 ≤ evResTarget R xv gv Fv k q) :
    (evResRowOf R xp fs cb k : ℤ) = zPack R.Wp 603 (evResTarget R xv gv Fv k) := by
  obtain ⟨-, honly⟩ := evOnlyTerms_spec (k := k)
  set L0 := evFLen ((onlyTerms k).headD 0)
  have hL : L0 + evOnlyOff k ≤ 603 := by
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil (onlyTerms k) (by
      unfold onlyTerms; cases Nat.beq k 0 <;> cases Nat.beq k 1 <;> simp)
    have := (honly p hp).2
    rw [(honly p hp).1] at this
    omega
  have hA1 := cast_evProdSumOf (R := R) (a := fun p i ↦ xv p i + R.cf)
    (b := fun g j ↦ gv g j + R.cg) hx hg
  have hA2 : (evOnlyRowOf R fs k : ℤ) = zPack R.Wp 603 fun q ↦ 2 ^ R.sF *
      (if evOnlyOff k ≤ q ∧ q - evOnlyOff k < L0 then
        ((onlyTerms k).map fun p ↦ Fv p (q - evOnlyOff k) + R.cF).sum else 0) := by
    unfold evOnlyRowOf
    rw [Nat.mul_eq, Nat.cast_mul, listRowSum_eq_sum, Nat.cast_list_sum, List.map_map, mul_comm]
    have h : ((onlyTerms k).map ((Nat.cast : ℕ → ℤ) ∘ fun p ↦ evOnlyFOf R (fs p) p)).sum =
        zPack R.Wp L0 fun i ↦ ((onlyTerms k).map fun p ↦ Fv p i + R.cF).sum := by
      rw [← list_sum_pval]
      exact congrArg List.sum (List.map_congr_left fun p hp ↦ hf p hp)
    push_cast
    rw [h, R.cast_shift hL]
  have hA3 : (((prodTerms k).length * R.cf * R.cg * (R.cst 301 1 * R.cst 302 1) : ℕ) : ℤ) =
      zPack R.Wp 603 fun q ↦ ((prodTerms k).length * R.cf * R.cg : ℤ) *
        zConv 301 302 (fun _ ↦ 1) (fun _ ↦ 1) q := by
    rw [Nat.cast_mul, R.cast_ones hR, zPack_smul]; push_cast; rfl
  have hA4 : (R.cst 602 (2 ^ (R.wR - 1)) : ℤ) =
      zPack R.Wp 603 fun q ↦ if q < 602 then 2 ^ (R.wR - 1) else 0 := by
    rw [R.cast_cst hR, pval_extend R.Wp (by norm_num : 602 ≤ 603)]; push_cast; rfl
  have hB1 : ((R.cg * (evProdFieldSumOf xp k * R.cst 302 1) : ℕ) : ℤ) = zPack R.Wp 603 fun q ↦
      (R.cg : ℤ) * ((prodTerms k).map fun t ↦
        zConv 301 302 (fun i ↦ xv t.1 i + R.cf) (fun _ ↦ 1) q).sum := by
    rw [Nat.cast_mul, cast_evProdField hR (a := fun p i ↦ xv p i + R.cf) hx, zPack_smul]
  have hB2 : ((R.cf * R.prodComboOnesOf cb k : ℕ) : ℤ) = zPack R.Wp 603 fun q ↦
      (R.cf : ℤ) * ((prodTerms k).map fun t ↦
        zConv 301 302 (fun _ ↦ 1) (fun j ↦ gv t.2 j + R.cg) q).sum := by
    rw [Nat.cast_mul, R.cast_prodComboOnes hR (b := fun g j ↦ gv g j + R.cg) hg, zPack_smul]
  have hB3 : ((((onlyTerms k).length * R.cF) * (R.cst L0 1 * 2 ^ (R.sF + R.Wp * evOnlyOff k)) :
      ℕ) : ℤ) = zPack R.Wp 603 fun q ↦ ((onlyTerms k).length * R.cF : ℤ) * (2 ^ R.sF *
        (if evOnlyOff k ≤ q ∧ q - evOnlyOff k < L0 then 1 else 0)) := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [R.cast_cst hR, mul_comm (zPack R.Wp L0 _) _, R.cast_shift hL, zPack_smul]
    push_cast
    rfl
  have key : ((Nat.add (Nat.add (evProdSumOf xp cb k) (evOnlyRowOf R fs k))
      (Nat.add (Nat.mul ((prodTerms k).length * R.cf * R.cg)
        (Nat.mul (R.cst 301 1) (R.cst 302 1))) (R.cst 602 (2 ^ (R.wR - 1)))) : ℕ) : ℤ) -
      ((Nat.add (Nat.add (Nat.mul R.cg (Nat.mul (evProdFieldSumOf xp k) (R.cst 302 1)))
        (Nat.mul R.cf (R.prodComboOnesOf cb k)))
        (Nat.mul ((onlyTerms k).length * R.cF)
          (Nat.mul (R.cst (evFLen ((onlyTerms k).headD 0)) 1)
            (2 ^ (R.sF + R.Wp * evOnlyOff k)))) : ℕ) : ℤ) =
      zPack R.Wp 603 (evResTarget R xv gv Fv k) := by
    simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add]
    rw [hA1, hA2, hA3, hA4, hB1, hB2, hB3]
    simp only [zPack_add, zPack_sub]
    refine zPack_congr fun q _ ↦ ?_
    unfold evResTarget
    have hz : ((prodTerms k).map fun t ↦ zConv 301 302 (fun i ↦ xv t.1 i + R.cf)
          (fun j ↦ gv t.2 j + R.cg) q).sum -
        (R.cg : ℤ) * ((prodTerms k).map fun t ↦
          zConv 301 302 (fun i ↦ xv t.1 i + R.cf) (fun _ ↦ 1) q).sum -
        (R.cf : ℤ) * ((prodTerms k).map fun t ↦
          zConv 301 302 (fun _ ↦ 1) (fun j ↦ gv t.2 j + R.cg) q).sum +
        ((prodTerms k).length * R.cf * R.cg : ℤ) * zConv 301 302 (fun _ ↦ 1) (fun _ ↦ 1) q =
        ((prodTerms k).map fun t ↦ zConv 301 302 (xv t.1) (gv t.2) q).sum := by
      rw [← List.sum_map_mul_left, ← List.sum_map_mul_left, show
        ((prodTerms k).length * R.cf * R.cg : ℤ) *
          zConv 301 302 (fun _ ↦ 1) (fun _ ↦ 1) q = (prodTerms k).length *
            ((R.cf : ℤ) * R.cg * zConv 301 302 (fun _ ↦ 1) (fun _ ↦ 1) q) by ring,
        ← sum_map_const_eq, sum_map_sub_sum_map, sum_map_sub_sum_map, ← List.sum_map_add]
      exact congrArg List.sum (List.map_congr_left fun t _ ↦ by
        rw [← zconv_biased 301 302 (xv t.1) (gv t.2) R.cf R.cg q])
    have ho : (if evOnlyOff k ≤ q ∧ q - evOnlyOff k < L0 then
          ((onlyTerms k).map fun p ↦ Fv p (q - evOnlyOff k) + R.cF).sum else 0) -
        ((onlyTerms k).length * R.cF : ℤ) *
          (if evOnlyOff k ≤ q ∧ q - evOnlyOff k < L0 then 1 else 0) =
        ((onlyTerms k).map fun p ↦
          if evOnlyOff k ≤ q ∧ q - evOnlyOff k < evFLen p then Fv p (q - evOnlyOff k)
          else 0).sum := by
      have hcond : ∀ p ∈ onlyTerms k, (evOnlyOff k ≤ q ∧ q - evOnlyOff k < evFLen p) ↔
          (evOnlyOff k ≤ q ∧ q - evOnlyOff k < L0) := fun p hp ↦ by rw [(honly p hp).1]
      split_ifs with h
      · rw [List.sum_map_add, sum_map_const_eq, mul_one]
        have : ((onlyTerms k).map fun p ↦ Fv p (q - evOnlyOff k)) = ((onlyTerms k).map fun p ↦
            if evOnlyOff k ≤ q ∧ q - evOnlyOff k < evFLen p then Fv p (q - evOnlyOff k)
            else 0) :=
          List.map_congr_left fun p hp ↦ by rw [ite_eq_left ((hcond p hp).mpr h)]
        rw [this]; ring
      · rw [mul_zero, sub_zero]
        symm
        refine List.sum_eq_zero fun x hx ↦ ?_
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        rw [ite_eq_right fun h' ↦ h ((hcond p hp).mp h')]
    linear_combination hz + 2 ^ R.sF * ho
  have hge := pval_nonneg (w := R.Wp) hpos
  rw [← key] at hge
  unfold evResRowOf
  rw [Nat.sub_eq, Nat.cast_sub (by exact_mod_cast (sub_nonneg.mp hge)), key]

/-- **The even residual rows.** With rounded field rows within `cf` and combinations within `cg`
of their offsets, and field-only series within `cF`, slot `q` of the residual row of the
component `k` is `evResTarget`: the products, the field-only parts and the offset `2^143`. -/
theorem evResRowOf_spec (hR : R.RParamSpec) (hF : EvFParamSpec R) (hG : R.GParamSpec)
    {xp : ℕ → Bool → ℕ} {fs cb : ℕ → ℕ} {k : ℕ} {xv gv Fv : ℕ → ℕ → ℤ}
    (hx : ∀ t ∈ prodTerms k, xp t.1 (!Nat.beq k 2) < 2 ^ (R.Wp * 301) ∧
      ∀ i < 301, (slot R.Wp i (xp t.1 (!Nat.beq k 2)) : ℤ) = xv t.1 i + R.cf)
    (hg : ∀ t ∈ prodTerms k, cb t.2 < 2 ^ (R.Wp * 302) ∧
      ∀ j < 302, (slot R.Wp j (cb t.2) : ℤ) = gv t.2 j + R.cg)
    (hf : ∀ p ∈ onlyTerms k, fs p < 2 ^ (R.Wp * (evFLen p + 1)) ∧
      ∀ i < evFLen p, (slot R.Wp (i + 1) (fs p) : ℤ) = Fv p i + slotBias R.K.W)
    (hxb : ∀ t ∈ prodTerms k, ∀ i < 301, |xv t.1 i| ≤ R.cf)
    (hgb : ∀ t ∈ prodTerms k, ∀ j < 302, |gv t.2 j| ≤ R.cg)
    (hfb : ∀ p ∈ onlyTerms k, ∀ i < evFLen p, |Fv p i| ≤ R.cF) :
    evResRowOf R xp fs cb k < 2 ^ (R.Wp * 603) ∧
      ∀ q < 603, (slot R.Wp q (evResRowOf R xp fs cb k) : ℤ) = evResTarget R xv gv Fv k q := by
  obtain ⟨hlen, honly⟩ := evOnlyTerms_spec (k := k)
  have hx' : ∀ t ∈ prodTerms k, (xp t.1 (!Nat.beq k 2) : ℤ) =
      zPack R.Wp 301 fun i ↦ xv t.1 i + R.cf := fun t ht ↦ cast_of_slots (hx t ht).1 (hx t ht).2
  have hg' : ∀ t ∈ prodTerms k, (cb t.2 : ℤ) = zPack R.Wp 302 fun j ↦ gv t.2 j + R.cg :=
    fun t ht ↦ cast_of_slots (hg t ht).1 (hg t ht).2
  have hf' : ∀ p ∈ onlyTerms k, (evOnlyFOf R (fs p) p : ℤ) =
      zPack R.Wp (evFLen ((onlyTerms k).headD 0)) fun i ↦ Fv p i + R.cF := fun p hp ↦ by
    rw [← (honly p hp).1]
    exact (evOnlyFOf_spec hR hF (hf p hp).1 (hf p hp).2 (hfb p hp)).2
  have hprod : ∀ q, |((prodTerms k).map fun t ↦ zConv 301 302 (xv t.1) (gv t.2) q).sum| ≤
      6 * (301 * (R.cf * R.cg)) := by
    intro q
    refine (abs_sum_map_le _ _ fun t ht ↦ abs_zconv_le (hxb t ht) (hgb t ht) (by positivity)
      (by positivity) q).trans ?_
    have : ((prodTerms k).length : ℤ) ≤ 6 := by exact_mod_cast ResidualRows.prodTerms_length_le
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have honlyb : ∀ q, |((onlyTerms k).map fun p ↦
      if evOnlyOff k ≤ q ∧ q - evOnlyOff k < evFLen p then Fv p (q - evOnlyOff k) else 0).sum| ≤
      2 * R.cF := by
    intro q
    refine (abs_sum_map_le (M := (R.cF : ℤ)) _ _ fun p hp ↦ ?_).trans ?_
    · split_ifs with h
      · exact hfb p hp _ h.2
      · simp
    · have : ((onlyTerms k).length : ℤ) ≤ 2 := by exact_mod_cast hlen
      exact mul_le_mul_of_nonneg_right this (by positivity)
  have hT : ∀ q < 603, 0 ≤ evResTarget R xv gv Fv k q ∧
      evResTarget R xv gv Fv k q < 2 ^ R.Wp := by
    intro q hq
    unfold evResTarget
    have h1 := abs_le.mp (hprod q)
    have h2 := abs_le.mp (honlyb q)
    rw [hF.cf, hG.cg] at h1
    rw [hF.cF] at h2
    rw [hF.sF, hF.wR, hR.Wp]
    push_cast at h1 h2 ⊢
    by_cases h602 : q < 602
    · rw [ite_eq_left h602]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · have hq' : q = 602 := by omega
      subst hq'
      rw [ite_eq_right h602]
      have hz : ((prodTerms k).map fun t ↦ zConv 301 302 (xv t.1) (gv t.2) 602).sum = 0 :=
        List.sum_eq_zero fun x hx ↦ by
          obtain ⟨t, -, rfl⟩ := List.mem_map.mp hx
          exact zconv_eq_zero_of_le (by norm_num)
      have ho : ((onlyTerms k).map fun p ↦ if evOnlyOff k ≤ 602 ∧ 602 - evOnlyOff k < evFLen p
          then Fv p (602 - evOnlyOff k) else 0).sum = 0 :=
        List.sum_eq_zero fun x hx ↦ by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
          rw [ite_eq_right (by have := (honly p hp).2; omega)]
      rw [hz, ho]
      norm_num
  have hc := cast_evResRowOf hR hx' hg' hf' fun q hq ↦ (hT q hq).1
  exact slot_of_cast_eq_pval hT hc

/-! ### Residual rows at the pairing scale -/

/-- The swirl component has 602 compact residual slots, while every other component selector has
601, reflecting their different angular parities. -/
theorem evRLen_cases (k : ℕ) : (k = 2 ∧ evRLen k = 602) ∨ (k ≠ 2 ∧ evRLen k = 601) := by
  unfold evRLen
  cases hb : Nat.beq k 2 with
  | true => left; exact ⟨Nat.eq_of_beq_eq_true hb, rfl⟩
  | false => right; exact ⟨Nat.ne_of_beq_eq_false hb, rfl⟩

/-- **The even residual rows at the pairing scale.** From a residual row with slots `T` within
`2^142` of the offset `2^143` (the top one zero, and for the even components the last one the
offset) and passing guards, the slots of `evResXiOf` are `xiVal T + cr`, below `2^bXi`. -/
theorem evResXiOf_spec (hR : R.RParamSpec) (hF : EvFParamSpec R) (hX : R.XParamSpec) {r k : ℕ}
    {T : ℕ → ℤ} (hr : r < 2 ^ (R.Wp * 603)) (hs : ∀ q < 603, (slot R.Wp q r : ℤ) = T q)
    (h602 : T 602 = 0) (hb : ∀ q < 602, |T q - 2 ^ 143| ≤ 2 ^ 142)
    (htop : k ≠ 2 → T 601 = 2 ^ 143)
    (hguard : (Nat.ble (R.cst 602 (R.βr - R.cr)) (R.resXiRawOf r) &&
      R.slotsBelow (evRLen k) R.bXi (evResXiOf R r k)) = true) :
    evResXiOf R r k < 2 ^ (R.Wp * evRLen k) ∧ ∀ q < evRLen k,
      (slot R.Wp q (evResXiOf R r k) : ℤ) = ResidualRows.xiVal T q + R.cr ∧
        slot R.Wp q (evResXiOf R r k) < 2 ^ R.bXi := by
  have hW : 0 < R.Wp := by rw [hR.Wp]; norm_num
  rw [Bool.and_eq_true, Nat.ble_eq] at hguard
  obtain ⟨hle, hsb⟩ := hguard
  have hsb' : ∀ q < evRLen k, slot R.Wp q (evResXiOf R r k) < 2 ^ R.bXi := fun q hq ↦
    allSlots_lt_of_guardMask (by unfold ResidualRows.slotsBelow at hsb; simpa using hsb) hq
  have hr602 : r < 2 ^ (R.Wp * 602) :=
    ResidualRows.lt_of_top_slot_zero hr
      (by have := hs 602 (by norm_num); rw [h602] at this; exact_mod_cast this)
  have hy : ∀ l < 602, slot R.Wp l r < 2 ^ R.wR := by
    intro l hl
    have h1 := abs_le.mp (hb l hl)
    rw [hF.wR]
    have : (slot R.Wp l r : ℤ) < 2 ^ 144 := by rw [hs l (by omega)]; linarith [h1.2]
    exact_mod_cast this
  have hraw : ∀ l < 602, (slot R.Wp l (R.resXiRawOf r) : ℤ) =
      ResidualRows.xiVal T l + R.βr := by
    intro l hl
    unfold ResidualRows.resXiRawOf
    rw [slot_packedRoundComb (by rw [hF.wR]; norm_num) (by rw [hX.kr]; norm_num)
      (by rw [hX.kr, hR.Wp]; norm_num) (fun c hc ↦ by
        rw [List.mem_singleton] at hc; subst hc; exact hr602)
      (fun c hc l hl ↦ by rw [List.mem_singleton] at hc; subst hc; exact hy l hl)
      (by change (1 + 0) * 2 ^ (R.wR - 1) ≤ R.βr * 2 ^ R.kr; rw [hF.wR, hX.βr, hX.kr]; norm_num)
      (by change 2 ^ (R.kr - 1) + R.βr * 2 ^ R.kr + (1 + 0) * 2 ^ R.wR < 2 ^ R.Wp
          rw [hF.wR, hX.βr, hX.kr, hR.Wp]; norm_num) hl]
    simp only [combValueN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [hs l (by omega), ResidualRows.xiVal, hF.wR, hX.kr]
    push_cast
    ring_nf
  have hrawlt : R.resXiRawOf r < 2 ^ (R.Wp * 602) :=
    ResidualKernel.packedRoundComb_lt _ _ _ _ _ _ hW
  have hcb : R.βr - R.cr + 2 ^ R.bXi < 2 ^ R.Wp := by
    rw [hX.βr, hX.cr, hX.bXi, hR.Wp]; norm_num
  have hcβ : R.cr ≤ R.βr := by rw [hX.cr, hX.βr]; norm_num
  have h601 : k ≠ 2 → ((R.βr - R.cr : ℕ) : ℤ) ≤ slot R.Wp 601 (R.resXiRawOf r) := fun hk ↦ by
    have h1 := hraw 601 (by norm_num)
    rw [ResidualRows.xiVal, htop hk, show (2 : ℤ) ^ 143 - 2 ^ 143 + 2 ^ 67 = 2 ^ 67 by ring,
      show (2 : ℤ) ^ 67 / 2 ^ 68 = 0 by norm_num, zero_add] at h1
    rw [h1, Nat.cast_sub hcβ]; linarith [Int.natCast_nonneg R.cr]
  have hall : ∀ q < 602, R.βr - R.cr ≤ slot R.Wp q (R.resXiRawOf r) := by
    rcases evRLen_cases k with ⟨rfl, hlen⟩ | ⟨hk, hlen⟩
    · refine le_slot_of_sub_slotsBelow hW hcb.le hrawlt hle fun q hq ↦ ?_
      have := hsb' q (by rw [hlen]; exact hq)
      unfold evResXiOf at this
      rw [hlen] at this
      change slot R.Wp q ((R.resXiRawOf r - constSlots R.Wp 602 (R.βr - R.cr)) %
        2 ^ (R.Wp * 602)) < _ at this
      rwa [Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) hrawlt)] at this
    · have hlow := le_slot_of_sub_mod (n := 601) hW hcb (by norm_num) hrawlt
        (by exact_mod_cast h601 hk) hle (fun q hq ↦ by
          have := hsb' q (by rw [hlen]; exact hq)
          unfold evResXiOf at this
          rw [hlen] at this
          exact this)
      intro q hq
      by_cases hq1 : q = 601
      · subst hq1; exact_mod_cast h601 hk
      · exact hlow q (by omega)
  have hsub := slot_sub_constSlots hW hrawlt hall
  have hslots : ∀ q < evRLen k, (slot R.Wp q (evResXiOf R r k) : ℤ) =
      ResidualRows.xiVal T q + R.cr := by
    intro q hq
    have hq' : q < 602 := by rcases evRLen_cases k with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    unfold evResXiOf ResidualRows.cst
    rw [Nat.sub_eq]
    change (slot R.Wp q ((R.resXiRawOf r - constSlots R.Wp 602 (R.βr - R.cr)) %
      2 ^ (R.Wp * evRLen k)) : ℤ) = _
    rw [slot_mod_two_pow hq, hsub,
      slot_packed_eq (fun l _ ↦ lt_of_le_of_lt (Nat.sub_le _ _) (slot_lt _ _ _)), ite_eq_left hq',
      Nat.cast_sub (hall q hq'), hraw q hq', Nat.cast_sub hcβ]
    ring
  refine ⟨Nat.mod_lt _ (by positivity), fun q hq ↦ ⟨hslots q hq, hsb' q hq⟩⟩

end NavierStokes.Nonuniqueness.EvenResidual
