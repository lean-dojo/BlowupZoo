/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.BlockIntegral
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.Candidates
public import CAS.Continuum.Interval.Rational.DyadicHullEndpoints
public import CAS.Numerics.IntervalBalls

/-!
# Exact block integrals of the stored signed densities on pairs of natural numbers

Every stored entry is an integer over `2 ^ 40`, so each endpoint of a stored density
`storedDensity row j k` is an integer over `2 ^ 20`: the floor or ceiling of the extreme corner
product of the two moments divided by an endpoint of the weight (`storedDensity_ends`).
`densityLoPair` and `densityHiPair` compute these integers on pairs of natural numbers, and
`blockPairCheck n e E` compares their sums over a block with the stored integral endpoints,
deciding `BlockIntegralCheck` exactly (`blockIntegralCheck_of_pairs`).
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

open CAS.Numerics CAS.Continuum RationalInterval

/-- The pair of the smaller value. -/
def pairMin (a b : ℕ × ℕ) : ℕ × ℕ := cond (pairLe a b) a b

/-- The pair of the larger value. -/
def pairMax (a b : ℕ × ℕ) : ℕ × ℕ := cond (pairLe a b) b a

/-- The integer quotient `pairValue x / d`, rounded down. -/
def pairFloorDiv (x : ℕ × ℕ) (d : ℕ) : ℕ × ℕ :=
  cond (Nat.ble x.2 x.1) (Nat.div (Nat.sub x.1 x.2) d, 0)
    (0, Nat.div (Nat.add (Nat.sub x.2 x.1) (Nat.sub d 1)) d)

/-- The integer quotient `pairValue x / d`, rounded up. -/
def pairCeilDiv (x : ℕ × ℕ) (d : ℕ) : ℕ × ℕ := pairNeg (pairFloorDiv (pairNeg x) d)

/-- The two pairs have the same value. -/
def pairEq (a b : ℕ × ℕ) : Bool := Nat.beq (Nat.add a.1 b.2) (Nat.add b.1 a.2)

private theorem pairValue_pairMin (a b : ℕ × ℕ) :
    pairValue (pairMin a b) = min (pairValue a) (pairValue b) := by
  unfold pairMin
  cases h : pairLe a b
  · rw [Bool.cond_false, min_eq_right]
    exact le_of_lt (not_le.mp fun h' ↦ by
      rw [(pairLe_iff a b).mpr h'] at h; exact absurd h (by simp))
  · rw [Bool.cond_true, min_eq_left ((pairLe_iff a b).mp h)]

private theorem pairValue_pairMax (a b : ℕ × ℕ) :
    pairValue (pairMax a b) = max (pairValue a) (pairValue b) := by
  unfold pairMax
  cases h : pairLe a b
  · rw [Bool.cond_false, max_eq_left]
    exact le_of_lt (not_le.mp fun h' ↦ by
      rw [(pairLe_iff a b).mpr h'] at h; exact absurd h (by simp))
  · rw [Bool.cond_true, max_eq_right ((pairLe_iff a b).mp h)]

private theorem pairValue_pairFloorDiv (x : ℕ × ℕ) {d : ℕ} (hd : 0 < d) :
    pairValue (pairFloorDiv x d) = pairValue x / (d : ℤ) := by
  have hdiv : ∀ a b : ℕ, Nat.div a b = a / b := fun _ _ ↦ rfl
  unfold pairFloorDiv
  by_cases hx : x.2 ≤ x.1
  · rw [show Nat.ble x.2 x.1 = true from Nat.ble_eq.mpr hx, Bool.cond_true]
    simp only [pairValue, Nat.cast_zero, sub_zero, Nat.sub_eq, hdiv]
    rw [Int.natCast_div, Nat.cast_sub hx]
  · rw [show Nat.ble x.2 x.1 = false from Bool.eq_false_iff.mpr fun e ↦ hx (Nat.ble_eq.mp e),
      Bool.cond_false]
    simp only [pairValue, Nat.cast_zero, zero_sub, Nat.sub_eq, Nat.add_eq, hdiv]
    set m := x.2 - x.1 with hm
    set q := (m + (d - 1)) / d with hq
    have h₁ := Nat.div_add_mod (m + (d - 1)) d
    have h₂ := Nat.mod_lt (m + (d - 1)) hd
    rw [← hq] at h₁
    have hv : ((x.1 : ℤ) - x.2) = -(m : ℤ) := by rw [hm, Nat.cast_sub (by omega)]; ring
    have k₁ : m ≤ d * q := by omega
    have k₂ : d * q < m + d := by omega
    have k₁' : (m : ℤ) ≤ (d : ℤ) * q := by exact_mod_cast k₁
    have k₂' : (d : ℤ) * q < m + d := by exact_mod_cast k₂
    rw [hv]
    have e := (Int.ediv_emod_unique (a := -(m : ℤ)) (b := (d : ℤ)) (q := -(q : ℤ))
      (r := -(m : ℤ) + d * q) (by exact_mod_cast hd)).mpr ⟨by ring, by linarith, by linarith⟩
    exact e.1.symm

private theorem pairValue_pairCeilDiv (x : ℕ × ℕ) {d : ℕ} (hd : 0 < d) :
    pairValue (pairCeilDiv x d) = -((-pairValue x) / (d : ℤ)) := by
  rw [pairCeilDiv, pairValue_pairNeg, pairValue_pairFloorDiv _ hd, pairValue_pairNeg]

private theorem pairEq_iff (a b : ℕ × ℕ) : pairEq a b = true ↔ pairValue a = pairValue b := by
  simp only [pairEq, Nat.beq_eq, Nat.add_eq, pairValue]
  omega

/-- The sum of `f 0, …, f (n - 1)` on pairs. -/
def pairSum (n : ℕ) (f : ℕ → ℕ × ℕ) : ℕ × ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ × ℕ) (0, 0) (fun r acc ↦ pairAdd acc (f r)) n

private theorem pairValue_pairSum (n : ℕ) (f : ℕ → ℕ × ℕ) :
    pairValue (pairSum n f) = ∑ r ∈ Finset.range n, pairValue (f r) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact pairValue_pairAdd _ _

/-- The smallest corner product of `[a, b] × [c, d]` for `a ≤ b` and `c ≤ d`, by the signs of
the endpoints. -/
def cornerMinPair (a b c d : ℕ × ℕ) : ℕ × ℕ :=
  cond (pairNonneg a) (cond (pairNonneg c) (pairMul a c) (pairMul b c))
    (cond (pairNonneg (pairNeg b)) (cond (pairNonneg (pairNeg d)) (pairMul b d) (pairMul a d))
      (pairMin (pairMul a d) (pairMul b c)))

/-- The largest corner product of `[a, b] × [c, d]` for `a ≤ b` and `c ≤ d`, by the signs of
the endpoints. -/
def cornerMaxPair (a b c d : ℕ × ℕ) : ℕ × ℕ :=
  cond (pairNonneg a) (cond (pairNonneg (pairNeg d)) (pairMul a d) (pairMul b d))
    (cond (pairNonneg (pairNeg b)) (cond (pairNonneg c) (pairMul b c) (pairMul a c))
      (pairMax (pairMul a c) (pairMul b d)))

/-- The lower endpoint of the stored density with moment offsets `oj` and `ok`, in units of
`2 ^ -20`, from the entries `e` of the row: the smallest corner product divided by the upper
weight endpoint when it is nonnegative and by the lower one otherwise, rounded down. -/
def densityLoPair (e : ℕ → ℕ × ℕ) (oj ok : ℕ) : ℕ × ℕ :=
  let w := pairMin (e 0) (e 1)
  let W := pairMax (e 0) (e 1)
  let p := cornerMinPair (pairMin (e oj) (e (oj + 1))) (pairMax (e oj) (e (oj + 1)))
    (pairMin (e ok) (e (ok + 1))) (pairMax (e ok) (e (ok + 1)))
  cond (pairLt (0, 0) w)
    (pairFloorDiv p (cond (pairNonneg p) (Nat.mul (Nat.sub W.1 W.2) 1048576)
      (Nat.mul (Nat.sub w.1 w.2) 1048576))) (0, 0)

/-- The upper endpoint of the stored density with moment offsets `oj` and `ok`, in units of
`2 ^ -20`, from the entries `e` of the row: the largest corner product divided by the lower
weight endpoint when it is nonnegative and by the upper one otherwise, rounded up. -/
def densityHiPair (e : ℕ → ℕ × ℕ) (oj ok : ℕ) : ℕ × ℕ :=
  let w := pairMin (e 0) (e 1)
  let W := pairMax (e 0) (e 1)
  let p := cornerMaxPair (pairMin (e oj) (e (oj + 1))) (pairMax (e oj) (e (oj + 1)))
    (pairMin (e ok) (e (ok + 1))) (pairMax (e ok) (e (ok + 1)))
  cond (pairLt (0, 0) w)
    (pairCeilDiv p (cond (pairNonneg p) (Nat.mul (Nat.sub w.1 w.2) 1048576)
      (Nat.mul (Nat.sub W.1 W.2) 1048576))) (0, 0)

private theorem corner_min_eq {a b c d : ℤ} (hab : a ≤ b) (hcd : c ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) =
      if 0 ≤ a then (if 0 ≤ c then a * c else b * c)
      else if b ≤ 0 then (if d ≤ 0 then b * d else a * d) else min (a * d) (b * c) := by
  split_ifs with h₁ h₂ h₃ h₄
  · rw [min_eq_left (mul_le_mul_of_nonneg_left hcd h₁),
      min_eq_left (mul_le_mul_of_nonneg_left hcd (h₁.trans hab)),
      min_eq_left (mul_le_mul_of_nonneg_right hab h₂)]
  · rw [min_eq_left (mul_le_mul_of_nonneg_left hcd h₁),
      min_eq_left (mul_le_mul_of_nonneg_left hcd (h₁.trans hab)),
      min_eq_right (mul_le_mul_of_nonpos_right hab (le_of_lt (not_le.mp h₂)))]
  · rw [min_eq_right (mul_le_mul_of_nonpos_left hcd (le_of_lt (not_le.mp h₁))),
      min_eq_right (mul_le_mul_of_nonpos_left hcd h₃),
      min_eq_right (mul_le_mul_of_nonpos_right hab h₄)]
  · rw [min_eq_right (mul_le_mul_of_nonpos_left hcd (le_of_lt (not_le.mp h₁))),
      min_eq_right (mul_le_mul_of_nonpos_left hcd h₃),
      min_eq_left (mul_le_mul_of_nonneg_right hab (le_of_lt (not_le.mp h₄)))]
  · rw [min_eq_right (mul_le_mul_of_nonpos_left hcd (le_of_lt (not_le.mp h₁))),
      min_eq_left (mul_le_mul_of_nonneg_left hcd (le_of_lt (not_le.mp h₃)))]

private theorem corner_max_eq {a b c d : ℤ} (hab : a ≤ b) (hcd : c ≤ d) :
    max (max (a * c) (a * d)) (max (b * c) (b * d)) =
      if 0 ≤ a then (if d ≤ 0 then a * d else b * d)
      else if b ≤ 0 then (if 0 ≤ c then b * c else a * c) else max (a * c) (b * d) := by
  split_ifs with h₁ h₂ h₃ h₄
  · rw [max_eq_right (mul_le_mul_of_nonneg_left hcd h₁),
      max_eq_right (mul_le_mul_of_nonneg_left hcd (h₁.trans hab)),
      max_eq_left (mul_le_mul_of_nonpos_right hab h₂)]
  · rw [max_eq_right (mul_le_mul_of_nonneg_left hcd h₁),
      max_eq_right (mul_le_mul_of_nonneg_left hcd (h₁.trans hab)),
      max_eq_right (mul_le_mul_of_nonneg_right hab (le_of_lt (not_le.mp h₂)))]
  · rw [max_eq_left (mul_le_mul_of_nonpos_left hcd (le_of_lt (not_le.mp h₁))),
      max_eq_left (mul_le_mul_of_nonpos_left hcd h₃),
      max_eq_right (mul_le_mul_of_nonneg_right hab h₄)]
  · rw [max_eq_left (mul_le_mul_of_nonpos_left hcd (le_of_lt (not_le.mp h₁))),
      max_eq_left (mul_le_mul_of_nonpos_left hcd h₃),
      max_eq_left (mul_le_mul_of_nonpos_right hab (le_of_lt (not_le.mp h₄)))]
  · rw [max_eq_left (mul_le_mul_of_nonpos_left hcd (le_of_lt (not_le.mp h₁))),
      max_eq_right (mul_le_mul_of_nonneg_left hcd (le_of_lt (not_le.mp h₃)))]

private theorem pairValue_cornerMinPair {a b c d : ℕ × ℕ} (hab : pairValue a ≤ pairValue b)
    (hcd : pairValue c ≤ pairValue d) :
    pairValue (cornerMinPair a b c d) =
      min (min (pairValue a * pairValue c) (pairValue a * pairValue d))
        (min (pairValue b * pairValue c) (pairValue b * pairValue d)) := by
  rw [corner_min_eq hab hcd]
  unfold cornerMinPair
  by_cases h₁ : 0 ≤ pairValue a
  · rw [show pairNonneg a = true from (pairNonneg_iff a).mpr h₁, Bool.cond_true, ite_eq_left h₁]
    by_cases h₂ : 0 ≤ pairValue c
    · rw [show pairNonneg c = true from (pairNonneg_iff c).mpr h₂, Bool.cond_true, ite_eq_left h₂,
        pairValue_pairMul]
    · rw [show pairNonneg c = false from
        Bool.eq_false_iff.mpr fun e ↦ h₂ ((pairNonneg_iff c).mp e),
        Bool.cond_false, ite_eq_right h₂, pairValue_pairMul]
  · rw [show pairNonneg a = false from Bool.eq_false_iff.mpr fun e ↦ h₁ ((pairNonneg_iff a).mp e),
      Bool.cond_false, ite_eq_right h₁]
    by_cases h₃ : pairValue b ≤ 0
    · rw [show pairNonneg (pairNeg b) = true from (pairNonneg_iff _).mpr (by
        rw [pairValue_pairNeg]; omega), Bool.cond_true, ite_eq_left h₃]
      by_cases h₄ : pairValue d ≤ 0
      · rw [show pairNonneg (pairNeg d) = true from (pairNonneg_iff _).mpr (by
          rw [pairValue_pairNeg]; omega), Bool.cond_true, ite_eq_left h₄, pairValue_pairMul]
      · rw [show pairNonneg (pairNeg d) = false from Bool.eq_false_iff.mpr fun e ↦ h₄ (by
          have := (pairNonneg_iff _).mp e; rw [pairValue_pairNeg] at this; omega),
          Bool.cond_false, ite_eq_right h₄, pairValue_pairMul]
    · rw [show pairNonneg (pairNeg b) = false from Bool.eq_false_iff.mpr fun e ↦ h₃ (by
        have := (pairNonneg_iff _).mp e; rw [pairValue_pairNeg] at this; omega),
        Bool.cond_false, ite_eq_right h₃, pairValue_pairMin, pairValue_pairMul, pairValue_pairMul]

private theorem pairValue_cornerMaxPair {a b c d : ℕ × ℕ} (hab : pairValue a ≤ pairValue b)
    (hcd : pairValue c ≤ pairValue d) :
    pairValue (cornerMaxPair a b c d) =
      max (max (pairValue a * pairValue c) (pairValue a * pairValue d))
        (max (pairValue b * pairValue c) (pairValue b * pairValue d)) := by
  rw [corner_max_eq hab hcd]
  unfold cornerMaxPair
  by_cases h₁ : 0 ≤ pairValue a
  · rw [show pairNonneg a = true from (pairNonneg_iff a).mpr h₁, Bool.cond_true, ite_eq_left h₁]
    by_cases h₂ : pairValue d ≤ 0
    · rw [show pairNonneg (pairNeg d) = true from (pairNonneg_iff _).mpr (by
        rw [pairValue_pairNeg]; omega), Bool.cond_true, ite_eq_left h₂, pairValue_pairMul]
    · rw [show pairNonneg (pairNeg d) = false from Bool.eq_false_iff.mpr fun e ↦ h₂ (by
        have := (pairNonneg_iff _).mp e; rw [pairValue_pairNeg] at this; omega),
        Bool.cond_false, ite_eq_right h₂, pairValue_pairMul]
  · rw [show pairNonneg a = false from Bool.eq_false_iff.mpr fun e ↦ h₁ ((pairNonneg_iff a).mp e),
      Bool.cond_false, ite_eq_right h₁]
    by_cases h₃ : pairValue b ≤ 0
    · rw [show pairNonneg (pairNeg b) = true from (pairNonneg_iff _).mpr (by
        rw [pairValue_pairNeg]; omega), Bool.cond_true, ite_eq_left h₃]
      by_cases h₄ : 0 ≤ pairValue c
      · rw [show pairNonneg c = true from (pairNonneg_iff c).mpr h₄, Bool.cond_true, ite_eq_left h₄,
          pairValue_pairMul]
      · rw [show pairNonneg c = false from
          Bool.eq_false_iff.mpr fun e ↦ h₄ ((pairNonneg_iff c).mp e),
          Bool.cond_false, ite_eq_right h₄, pairValue_pairMul]
    · rw [show pairNonneg (pairNeg b) = false from Bool.eq_false_iff.mpr fun e ↦ h₃ (by
        have := (pairNonneg_iff _).mp e; rw [pairValue_pairNeg] at this; omega),
        Bool.cond_false, ite_eq_right h₃, pairValue_pairMax, pairValue_pairMul, pairValue_pairMul]

/-- The smaller of two floored quotients of `p` by `D₁ ≥ D₂ > 0` is the quotient by `D₁` when
`p` is nonnegative and by `D₂` otherwise. -/
private theorem min_ediv_eq (p : ℤ) {D₁ D₂ : ℕ} (h₂ : 0 < D₂) (h : D₂ ≤ D₁) :
    min (p / (D₁ : ℤ)) (p / (D₂ : ℤ)) = p / ((if 0 ≤ p then D₁ else D₂ : ℕ) : ℤ) := by
  have hD₁ : (0 : ℚ) < D₁ := by exact_mod_cast h₂.trans_le h
  have hD₂ : (0 : ℚ) < D₂ := by exact_mod_cast h₂
  have hle : (D₂ : ℚ) ≤ D₁ := by exact_mod_cast h
  rw [← Rat.floor_intCast_div_natCast, ← Rat.floor_intCast_div_natCast,
    ← Rat.floor_intCast_div_natCast]
  split_ifs with hp
  · exact min_eq_left (Int.floor_mono (div_le_div_of_nonneg_left (by exact_mod_cast hp) hD₂ hle))
  · have hn : (0 : ℚ) ≤ -(p : ℚ) := by have : p < 0 := not_le.mp hp; exact_mod_cast (by omega)
    have := div_le_div_of_nonneg_left hn hD₂ hle
    rw [neg_div, neg_div, neg_le_neg_iff] at this
    exact min_eq_right (Int.floor_mono this)

/-- The larger of two ceiled quotients of `q` by `D₁ ≥ D₂ > 0` is the quotient by `D₂` when
`q` is nonnegative and by `D₁` otherwise. -/
private theorem max_ceil_eq (q : ℤ) {D₁ D₂ : ℕ} (h₂ : 0 < D₂) (h : D₂ ≤ D₁) :
    max (-((-q) / (D₁ : ℤ))) (-((-q) / (D₂ : ℤ))) =
      -((-q) / ((if 0 ≤ q then D₂ else D₁ : ℕ) : ℤ)) := by
  rw [max_neg_neg, min_ediv_eq (-q) h₂ h]
  by_cases hq : 0 ≤ q
  · by_cases hq0 : q = 0
    · subst hq0
      simp
    · rw [ite_eq_right (show ¬ 0 ≤ -q by omega), ite_eq_left hq]
  · rw [ite_eq_left (show 0 ≤ -q by omega), ite_eq_right hq]

private theorem pairValue_floorDiv_cond (p : ℕ × ℕ) {D₁ D₂ : ℕ} (h₁ : 0 < D₁) (h₂ : 0 < D₂) :
    pairValue (pairFloorDiv p (cond (pairNonneg p) D₁ D₂)) =
      pairValue p / ((if 0 ≤ pairValue p then D₁ else D₂ : ℕ) : ℤ) := by
  by_cases hp : 0 ≤ pairValue p
  · rw [show pairNonneg p = true from (pairNonneg_iff p).mpr hp, Bool.cond_true, ite_eq_left hp,
      pairValue_pairFloorDiv _ h₁]
  · rw [show pairNonneg p = false from Bool.eq_false_iff.mpr fun e ↦ hp ((pairNonneg_iff p).mp e),
      Bool.cond_false, ite_eq_right hp, pairValue_pairFloorDiv _ h₂]

private theorem pairValue_ceilDiv_cond (q : ℕ × ℕ) {D₁ D₂ : ℕ} (h₁ : 0 < D₁) (h₂ : 0 < D₂) :
    pairValue (pairCeilDiv q (cond (pairNonneg q) D₂ D₁)) =
      -((-pairValue q) / ((if 0 ≤ pairValue q then D₂ else D₁ : ℕ) : ℤ)) := by
  by_cases hq : 0 ≤ pairValue q
  · rw [show pairNonneg q = true from (pairNonneg_iff q).mpr hq, Bool.cond_true, ite_eq_left hq,
      pairValue_pairCeilDiv _ h₂]
  · rw [show pairNonneg q = false from Bool.eq_false_iff.mpr fun e ↦ hq ((pairNonneg_iff q).mp e),
      Bool.cond_false, ite_eq_right hq, pairValue_pairCeilDiv _ h₁]

private theorem storedInterval_ends {row : Array ℤ} {e : ℕ → ℕ × ℕ}
    (he : ∀ c < 14, row[c]?.getD 0 = pairValue (e c)) {o : ℕ} (ho : o + 1 < 14) :
    (storedInterval row o).lo = (pairValue (pairMin (e o) (e (o + 1))) : ℚ) / 2 ^ 40 ∧
      (storedInterval row o).hi = (pairValue (pairMax (e o) (e (o + 1))) : ℚ) / 2 ^ 40 := by
  simp only [storedInterval, he o (by omega), he (o + 1) ho, pairValue_pairMin, pairValue_pairMax,
    Int.cast_min, Int.cast_max]
  exact ⟨min_div_div_right (by positivity) _ _, max_div_div_right (by positivity) _ _⟩

private theorem corner_products (a b c d : ℤ) :
    (min (min ((a : ℚ) / 2 ^ 40 * ((c : ℚ) / 2 ^ 40)) ((a : ℚ) / 2 ^ 40 * ((d : ℚ) / 2 ^ 40)))
        (min ((b : ℚ) / 2 ^ 40 * ((c : ℚ) / 2 ^ 40)) ((b : ℚ) / 2 ^ 40 * ((d : ℚ) / 2 ^ 40))) =
      ((min (min (a * c) (a * d)) (min (b * c) (b * d)) : ℤ) : ℚ) / 2 ^ 80) ∧
    (max (max ((a : ℚ) / 2 ^ 40 * ((c : ℚ) / 2 ^ 40)) ((a : ℚ) / 2 ^ 40 * ((d : ℚ) / 2 ^ 40)))
        (max ((b : ℚ) / 2 ^ 40 * ((c : ℚ) / 2 ^ 40)) ((b : ℚ) / 2 ^ 40 * ((d : ℚ) / 2 ^ 40))) =
      ((max (max (a * c) (a * d)) (max (b * c) (b * d)) : ℤ) : ℚ) / 2 ^ 80) := by
  have e : ∀ x y : ℤ, (x : ℚ) / 2 ^ 40 * ((y : ℚ) / 2 ^ 40) = ((x * y : ℤ) : ℚ) / 2 ^ 80 := by
    intro x y
    push_cast
    ring
  simp only [e, Int.cast_min, Int.cast_max, min_div_div_right (c := (2 : ℚ) ^ 80) (by positivity),
    max_div_div_right (c := (2 : ℚ) ^ 80) (by positivity), and_self]

private theorem floor_quotient (p : ℤ) {w : ℕ} (hw : 0 < w) :
    ⌊(p : ℚ) / 2 ^ 80 / ((w : ℚ) / 2 ^ 40) * 2 ^ 20⌋ = p / ((w * 1048576 : ℕ) : ℤ) := by
  have hw' : (w : ℚ) ≠ 0 := by exact_mod_cast hw.ne'
  have e : (p : ℚ) / 2 ^ 80 / ((w : ℚ) / 2 ^ 40) * 2 ^ 20 = (p : ℚ) / ((w * 1048576 : ℕ) : ℚ) := by
    push_cast
    field_simp
    ring
  rw [e, Rat.floor_intCast_div_natCast]

private theorem ceil_quotient (p : ℤ) {w : ℕ} (hw : 0 < w) :
    ⌈(p : ℚ) / 2 ^ 80 / ((w : ℚ) / 2 ^ 40) * 2 ^ 20⌉ = -((-p) / ((w * 1048576 : ℕ) : ℤ)) := by
  have h := floor_quotient (-p) hw
  rw [Int.cast_neg, neg_div, neg_div, neg_mul, Int.floor_neg] at h
  omega

/-- The endpoints of a stored density, in units of `2 ^ -20`, from the pair entries of its
row. -/
private theorem storedDensity_ends {row : Array ℤ} {e : ℕ → ℕ × ℕ}
    (he : ∀ c < 14, row[c]?.getD 0 = pairValue (e c)) {oj ok : ℕ} (hj : oj + 1 < 14)
    (hk : ok + 1 < 14) :
    ((RationalInterval.divPositiveOrZero ((storedInterval row oj).mul (storedInterval row ok))
        (storedInterval row 0)).dyadicHull 20).lo =
        (pairValue (densityLoPair e oj ok) : ℚ) / 2 ^ 20 ∧
      ((RationalInterval.divPositiveOrZero ((storedInterval row oj).mul (storedInterval row ok))
        (storedInterval row 0)).dyadicHull 20).hi =
        (pairValue (densityHiPair e oj ok) : ℚ) / 2 ^ 20 := by
  obtain ⟨hj₁, hj₂⟩ := storedInterval_ends he hj
  obtain ⟨hk₁, hk₂⟩ := storedInterval_ends he hk
  obtain ⟨hw₁, hw₂⟩ := storedInterval_ends he (o := 0) (by omega)
  rw [dyadicHull_lo, dyadicHull_hi]
  by_cases hw : 0 < pairValue (pairMin (e 0) (e 1))
  · have hle : pairValue (pairMin (e 0) (e 1)) ≤ pairValue (pairMax (e 0) (e 1)) := by
      rw [pairValue_pairMin, pairValue_pairMax]; exact min_le_max
    have hwn : (((pairMin (e 0) (e 1)).1 - (pairMin (e 0) (e 1)).2 : ℕ) : ℤ) =
        pairValue (pairMin (e 0) (e 1)) := by
      simp only [pairValue] at hw ⊢; rw [Nat.cast_sub (by omega)]
    have hWn : (((pairMax (e 0) (e 1)).1 - (pairMax (e 0) (e 1)).2 : ℕ) : ℤ) =
        pairValue (pairMax (e 0) (e 1)) := by
      simp only [pairValue] at hw hle ⊢; rw [Nat.cast_sub (by omega)]
    have hwpos : 0 < (pairMin (e 0) (e 1)).1 - (pairMin (e 0) (e 1)).2 := by
      have : (0 : ℤ) < (((pairMin (e 0) (e 1)).1 - (pairMin (e 0) (e 1)).2 : ℕ) : ℤ) := by
        rw [hwn]; exact hw
      exact_mod_cast this
    have hWpos : 0 < (pairMax (e 0) (e 1)).1 - (pairMax (e 0) (e 1)).2 := by
      have : (0 : ℤ) < (((pairMax (e 0) (e 1)).1 - (pairMax (e 0) (e 1)).2 : ℕ) : ℤ) := by
        rw [hWn]; exact hw.trans_le hle
      exact_mod_cast this
    have hW0 : 0 < (storedInterval row 0).lo := by
      rw [hw₁]; exact div_pos (by exact_mod_cast hw) (by positivity)
    have hlt : pairLt (0, 0) (pairMin (e 0) (e 1)) = true :=
      (pairLt_iff _ _).mpr (by simpa [pairValue] using hw)
    unfold RationalInterval.divPositiveOrZero
    rw [dite_eq_left hW0]
    obtain ⟨elo, ehi⟩ := IntervalBalls.divPositive_endpoints _ _ hW0
    obtain ⟨c₁, c₂⟩ := corner_products (pairValue (pairMin (e oj) (e (oj + 1))))
      (pairValue (pairMax (e oj) (e (oj + 1)))) (pairValue (pairMin (e ok) (e (ok + 1))))
      (pairValue (pairMax (e ok) (e (ok + 1))))
    have hab : pairValue (pairMin (e oj) (e (oj + 1))) ≤
        pairValue (pairMax (e oj) (e (oj + 1))) := by
      rw [pairValue_pairMin, pairValue_pairMax]; exact min_le_max
    have hcd : pairValue (pairMin (e ok) (e (ok + 1))) ≤
        pairValue (pairMax (e ok) (e (ok + 1))) := by
      rw [pairValue_pairMin, pairValue_pairMax]; exact min_le_max
    have hDw : 0 < ((pairMin (e 0) (e 1)).1 - (pairMin (e 0) (e 1)).2) * 1048576 :=
      Nat.mul_pos hwpos (by norm_num)
    have hDW : 0 < ((pairMax (e 0) (e 1)).1 - (pairMax (e 0) (e 1)).2) * 1048576 :=
      Nat.mul_pos hWpos (by norm_num)
    have hD : ((pairMin (e 0) (e 1)).1 - (pairMin (e 0) (e 1)).2) * 1048576 ≤
        ((pairMax (e 0) (e 1)).1 - (pairMax (e 0) (e 1)).2) * 1048576 := by
      have : (((pairMin (e 0) (e 1)).1 - (pairMin (e 0) (e 1)).2 : ℕ) : ℤ) ≤
          (((pairMax (e 0) (e 1)).1 - (pairMax (e 0) (e 1)).2 : ℕ) : ℤ) := by
        rw [hwn, hWn]; exact hle
      exact Nat.mul_le_mul_right _ (by exact_mod_cast this)
    rw [elo, ehi, RationalInterval.mul_lo, RationalInterval.mul_hi, hj₁, hj₂, hk₁, hk₂, hw₁, hw₂,
      c₁, c₂, ← hwn, ← hWn, Int.cast_natCast, Int.cast_natCast,
      min_mul_of_nonneg _ _ (by positivity), max_mul_of_nonneg _ _ (by positivity),
      Monotone.map_min Int.floor_mono, Monotone.map_max Int.ceil_mono,
      floor_quotient _ hwpos, floor_quotient _ hWpos, ceil_quotient _ hwpos, ceil_quotient _ hWpos,
      min_ediv_eq _ hDw hD, max_ceil_eq _ hDw hD, ← pairValue_cornerMinPair hab hcd,
      ← pairValue_cornerMaxPair hab hcd]
    simp only [densityLoPair, densityHiPair, hlt, Bool.cond_true, Nat.mul_eq, Nat.sub_eq]
    rw [pairValue_floorDiv_cond _ hDW hDw, pairValue_ceilDiv_cond _ hDW hDw]
    exact ⟨rfl, rfl⟩
  · have hW0 : ¬ 0 < (storedInterval row 0).lo := by
      rw [hw₁]; intro h; exact hw (by exact_mod_cast (div_pos_iff_of_pos_right
        (by positivity : (0 : ℚ) < 2 ^ 40)).mp h)
    have hlt : pairLt (0, 0) (pairMin (e 0) (e 1)) = false :=
      Bool.eq_false_iff.mpr fun h ↦ hw (by simpa [pairValue] using (pairLt_iff _ _).mp h)
    unfold RationalInterval.divPositiveOrZero
    rw [dite_eq_right hW0]
    simp only [densityLoPair, densityHiPair, hlt, Bool.cond_false, const_lo, const_hi, zero_mul,
      Int.floor_zero, Int.ceil_zero, Int.cast_zero, zero_div, pairValue]
    norm_num

/-- The moment offset `2 + 4 j.1 + 2 j.2` of the stored row. -/
def momentOffset (j : Fin 3 × Bool) : ℕ := 2 + 4 * j.1.val + if j.2 then 2 else 0

/-- The index `2 j.1 + j.2` of a moment in the paired order. -/
def momentIndex (j : Fin 3 × Bool) : ℕ := 2 * j.1.val + j.2.toNat

private theorem momentOffset_eq (j : Fin 3 × Bool) : momentOffset j = 2 + 2 * momentIndex j := by
  obtain ⟨⟨j₁, hj₁⟩, j₂⟩ := j
  cases j₂ <;> simp [momentOffset, momentIndex] <;> omega

private theorem momentIndex_lt (j : Fin 3 × Bool) : momentIndex j < 6 := by
  obtain ⟨⟨j₁, hj₁⟩, j₂⟩ := j
  cases j₂ <;> simp [momentIndex] <;> omega

private theorem interval_mul_comm (I J : RationalInterval) : I.mul J = J.mul I := by
  apply RationalInterval.ext
  · simp only [RationalInterval.mul_lo, mul_comm I.lo, mul_comm I.hi]
    exact min_min_min_comm _ _ _ _
  · simp only [RationalInterval.mul_hi, mul_comm I.lo, mul_comm I.hi]
    exact max_max_max_comm _ _ _ _

private theorem blockIntegral_comm (n : ℕ) (rows : Array (Array ℤ)) (j k : Fin 3 × Bool) :
    blockIntegral n rows j k = blockIntegral n rows k j := by
  unfold blockIntegral storedDensity
  simp only [interval_mul_comm (storedMoment _ j)]

/-- The endpoints of a block integral are the sums of the density endpoints of its rows. -/
private theorem blockIntegral_ends {n : ℕ} {rows : Array (Array ℤ)} {e : ℕ → ℕ → ℕ × ℕ}
    (hrows : ∀ r < n, ∀ c < 14, (rows[r]?.getD #[])[c]?.getD 0 = pairValue (e r c))
    (j k : Fin 3 × Bool) :
    (blockIntegral n rows j k).lo = ((∑ r ∈ Finset.range n,
        pairValue (densityLoPair (e r) (momentOffset j) (momentOffset k)) : ℤ) : ℚ) / 838860800 ∧
      (blockIntegral n rows j k).hi = ((∑ r ∈ Finset.range n,
        pairValue (densityHiPair (e r) (momentOffset j) (momentOffset k)) : ℤ) : ℚ) /
          838860800 := by
  have hd := fun (i : Fin n) ↦ storedDensity_ends (row := rows[i.val]?.getD #[]) (e := e i.val)
    (hrows i.val i.isLt) (oj := momentOffset j) (ok := momentOffset k)
    (by have := momentIndex_lt j; rw [momentOffset_eq]; omega)
    (by have := momentIndex_lt k; rw [momentOffset_eq]; omega)
  have hq : (0 : ℚ) ≤ 1 / 800 := by norm_num
  have hscale : ∀ I : RationalInterval, (I.scaleNonneg (1 / 800) hq).lo = 1 / 800 * I.lo ∧
      (I.scaleNonneg (1 / 800) hq).hi = 1 / 800 * I.hi := fun I ↦ by
    obtain ⟨h₁, h₂⟩ := IntervalBalls.const_mul_endpoints (1 / 800) I
    have hle : (1 / 800 : ℚ) * I.lo ≤ 1 / 800 * I.hi := mul_le_mul_of_nonneg_left I.hle hq
    exact ⟨h₁.trans (min_eq_left hle), h₂.trans (max_eq_right hle)⟩
  have hst : ∀ row : Array ℤ, storedDensity row j k =
      (RationalInterval.divPositiveOrZero ((storedInterval row (momentOffset j)).mul
        (storedInterval row (momentOffset k))) (storedInterval row 0)).dyadicHull 20 :=
    fun _ ↦ rfl
  constructor
  · change ∑ i : Fin n, ((storedDensity (rows[i.val]?.getD #[]) _ _).scaleNonneg _ hq).lo = _
    simp only [hscale, hst, (hd _).1]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ 1 / 800 * ((pairValue (densityLoPair (e i)
      (momentOffset j) (momentOffset k)) : ℚ) / 2 ^ 20)), ← Finset.mul_sum, ← Finset.sum_div]
    push_cast
    ring
  · change ∑ i : Fin n, ((storedDensity (rows[i.val]?.getD #[]) _ _).scaleNonneg _ hq).hi = _
    simp only [hscale, hst, (hd _).2]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ 1 / 800 * ((pairValue (densityHiPair (e i)
      (momentOffset j) (momentOffset k)) : ℚ) / 2 ^ 20)), ← Finset.mul_sum, ← Finset.sum_div]
    push_cast
    ring

/-- The endpoints of an entry of the stored integral matrix. -/
private theorem blockIntegralBox_ends {data : Array (ℤ × ℤ)} {E : ℕ → Bool → ℕ × ℕ}
    (hdata : ∀ m < 36, data[m]?.getD (0, 0) = (pairValue (E m false), pairValue (E m true)))
    (j k : Fin 3 × Bool) :
    (blockIntegralBox data j k).lo = ((min (pairValue (E (6 * momentIndex j + momentIndex k) false))
        (pairValue (E (6 * momentIndex j + momentIndex k) true)) : ℤ) : ℚ) / 838860800 ∧
      (blockIntegralBox data j k).hi = ((max (pairValue (E (6 * momentIndex j + momentIndex k)
        false)) (pairValue (E (6 * momentIndex j + momentIndex k) true)) : ℤ) : ℚ) /
          838860800 := by
  have hm : 6 * (2 * j.1.val + j.2.toNat) + 2 * k.1.val + k.2.toNat =
      6 * momentIndex j + momentIndex k := by simp only [momentIndex]; omega
  have hm36 : 6 * momentIndex j + momentIndex k < 36 := by
    have := momentIndex_lt j; have := momentIndex_lt k; omega
  simp only [blockIntegralBox, hm, hdata _ hm36, Int.cast_min, Int.cast_max]
  exact ⟨min_div_div_right (c := (838860800 : ℚ)) (by norm_num) _ _,
    max_div_div_right (c := (838860800 : ℚ)) (by norm_num) _ _⟩

/-- The lower density sums of a block for the moment indices `u` and `v`. -/
def blockLoSum (n : ℕ) (e : ℕ → ℕ → ℕ × ℕ) (u v : ℕ) : ℕ × ℕ :=
  pairSum n fun r ↦ densityLoPair (e r) (2 + 2 * u) (2 + 2 * v)

/-- The upper density sums of a block for the moment indices `u` and `v`. -/
def blockHiSum (n : ℕ) (e : ℕ → ℕ → ℕ × ℕ) (u v : ℕ) : ℕ × ℕ :=
  pairSum n fun r ↦ densityHiPair (e r) (2 + 2 * u) (2 + 2 * v)

/-- `BlockIntegralCheck` for a block of `n` rows with pair entries `e r c` and stored integral
endpoints `E m upper`, on pairs. The densities of the moment indices `u ≤ v` are summed once
and compared with the entries `(u, v)` and `(v, u)`, equal by symmetry. -/
def blockPairCheck (n : ℕ) (e : ℕ → ℕ → ℕ × ℕ) (E : ℕ → Bool → ℕ × ℕ) : Bool :=
  natAll 6 fun u ↦ natAll 6 fun v ↦ Nat.blt v u ||
    (pairEq (blockLoSum n e u v) (pairMin (E (6 * u + v) false) (E (6 * u + v) true)) &&
      pairEq (blockHiSum n e u v) (pairMax (E (6 * u + v) false) (E (6 * u + v) true)) &&
      pairEq (blockLoSum n e u v) (pairMin (E (6 * v + u) false) (E (6 * v + u) true)) &&
      pairEq (blockHiSum n e u v) (pairMax (E (6 * v + u) false) (E (6 * v + u) true)))

/-- If the rows and the integral data store the pair values `e r c` and `E m upper`, a true
`blockPairCheck n e E` proves `BlockIntegralCheck n rows data`. -/
theorem blockIntegralCheck_of_pairs {n : ℕ} {rows : Array (Array ℤ)} {data : Array (ℤ × ℤ)}
    {e : ℕ → ℕ → ℕ × ℕ} {E : ℕ → Bool → ℕ × ℕ}
    (hrows : ∀ r < n, ∀ c < 14, (rows[r]?.getD #[])[c]?.getD 0 = pairValue (e r c))
    (hdata : ∀ m < 36, data[m]?.getD (0, 0) = (pairValue (E m false), pairValue (E m true)))
    (h : blockPairCheck n e E = true) : BlockIntegralCheck n rows data := by
  intro j k
  have hj := momentIndex_lt j
  have hk := momentIndex_lt k
  obtain ⟨hb₁, hb₂⟩ := blockIntegralBox_ends hdata j k
  by_cases hjk : momentIndex j ≤ momentIndex k
  · have hc := natAll_spec (natAll_spec h hj) hk
    rw [show Nat.blt (momentIndex k) (momentIndex j) = false from
      Bool.eq_false_iff.mpr fun e ↦ by have := Nat.blt_eq.mp e; omega, Bool.false_or] at hc
    simp only [blockLoSum, blockHiSum, Bool.and_eq_true, pairEq_iff, pairValue_pairSum,
      pairValue_pairMin, pairValue_pairMax, ← momentOffset_eq] at hc
    obtain ⟨hs₁, hs₂⟩ := blockIntegral_ends (n := n) hrows j k
    rw [hs₁, hs₂, hb₁, hb₂, hc.1.1.1, hc.1.1.2]
  · have hc := natAll_spec (natAll_spec h hk) hj
    rw [show Nat.blt (momentIndex j) (momentIndex k) = false from
      Bool.eq_false_iff.mpr fun e ↦ by have := Nat.blt_eq.mp e; omega, Bool.false_or] at hc
    simp only [blockLoSum, blockHiSum, Bool.and_eq_true, pairEq_iff, pairValue_pairSum,
      pairValue_pairMin, pairValue_pairMax, ← momentOffset_eq] at hc
    obtain ⟨hs₁, hs₂⟩ := blockIntegral_ends (n := n) hrows k j
    rw [blockIntegral_comm n rows j k, hs₁, hs₂, hb₁, hb₂, hc.1.2, hc.2]

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells
