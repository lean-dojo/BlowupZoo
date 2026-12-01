/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.MassGramRows
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.InteractionCertificate

/-!
# The checks of the mass rule of the stored even fields

The mass rule uses the nodes `βₐ = a π / 606`, `a ≤ 303`, of the trapezoid rule (index `2a` of
the words of `trigTableLiteral606`) and the `613` nodes of the sine rule in `θ`. Row `a < 303`
uses the velocity factors, row `303` (`β = π/2`) their `β`-derivatives; row `0` has weight zero.
At row `a` the node Gram matrix of the nineteen fields is `massRowGram`, three entries
`massEntry` per pair (one per velocity component), and the row weight `massRowWeight` is
`2 · 2^64 tan² βₐ` rounded up for `a < 303` and `2^64` for `a = 303`
(`tan_sq_le_massTanWeight`).

A check of rows `a₀ ≤ a < a₀ + cnt` (`massPartialCheck`) compares the weighted partial sums
`massPartial` with stored values times `2^r`, within `2^r`. Compiled code evaluates the check
with the first-stage, spread and combined rows of each `β` row computed once
(`massPartialCheckFast`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank

open CAS.Numerics Finset

/-- The weight `⌈2^64 (s + 1)² / (c - 1)²⌉` from the words `s`, `c` of `sin`, `cos` at the
index `a'` of the rule with `N = 606`. -/
def massTanWeight (lit a' : ℕ) : ℕ :=
  let s := Nat.sub (sinWord 606 lit a') (2 ^ 63)
  let c := Nat.sub (cosWord 606 lit a') (2 ^ 63)
  Nat.div (Nat.sub (Nat.add (Nat.mul (Nat.pow (Nat.add s 1) 2) (2 ^ 64))
    (Nat.pow (Nat.sub c 1) 2)) 1) (Nat.pow (Nat.sub c 1) 2)

/-- The weight of the `β` row `a`: `2 · 2^64 tan² βₐ` rounded up for `a < 303`, `2^64` at
`β = π/2`. -/
def massRowWeight (lit a : ℕ) : ℕ :=
  cond (Nat.beq a 303) (2 ^ 64) (Nat.mul 2 (massTanWeight lit (2 * a)))

/-- The first-stage row of field `j` and component `c` at the `β` row `a`. -/
def massRowStage (lit a : ℕ) (rad pol sw : ℕ → ℕ → ℕ) (j c : ℕ) : ℕ :=
  massStageOne 606 lit (2 * a) (Nat.beq a 303) c (rad j) (pol j) (sw j)

/-- The node Gram entry of fields `i`, `j` at the `β` row `a`, summed over the components. -/
def massRowGram (lit a : ℕ) (rad pol sw : ℕ → ℕ → ℕ) (Mcol : ℕ → ℕ → ℕ) (i j : ℕ) : ℤ :=
  massEntry (massSpread (massRowStage lit a rad pol sw i 0))
      (massCombined (massRowStage lit a rad pol sw j 0) (Mcol 0)) +
    massEntry (massSpread (massRowStage lit a rad pol sw i 1))
      (massCombined (massRowStage lit a rad pol sw j 1) (Mcol 1)) +
    massEntry (massSpread (massRowStage lit a rad pol sw i 2))
      (massCombined (massRowStage lit a rad pol sw j 2) (Mcol 2))

/-- The weighted partial sum over the `β` rows `a₀ ≤ a < a₀ + cnt`. -/
def massPartial (lit : ℕ) (rad pol sw : ℕ → ℕ → ℕ) (Mcol : ℕ → ℕ → ℕ) (a₀ cnt i j : ℕ) : ℤ :=
  Nat.rec (motive := fun _ ↦ ℤ) 0 (fun n acc ↦ acc + (massRowWeight lit (a₀ + n) : ℤ) *
    massRowGram lit (a₀ + n) rad pol sw Mcol i j) cnt

/-- The check of the partial sums of the rows `a₀ ≤ a < a₀ + cnt` against `2^r` times the stored
values `S (19 i + j)` within `2^r`. -/
def massPartialCheckOf (r : ℕ) (S : ℕ → ℤ) (P : ℕ → ℕ → ℤ) : Bool :=
  natAll 19 fun i ↦ natAll 19 fun j ↦ decide (|P i j - 2 ^ r * S (19 * i + j)| ≤ 2 ^ r)

/-- The check of the rows `a₀ ≤ a < a₀ + cnt`. -/
def massPartialCheck (lit : ℕ) (rad pol sw : ℕ → ℕ → ℕ) (Mcol : ℕ → ℕ → ℕ)
    (a₀ cnt r : ℕ) (S : ℕ → ℤ) : Bool :=
  massPartialCheckOf r S (massPartial lit rad pol sw Mcol a₀ cnt)

/-! ### The row weights -/

/-- The words at an interior node bound `tan²` from above. -/
theorem tan_sq_le_massTanWeight {lit a' : ℕ} (hlit : WordsSound 606 lit) (h0 : 0 < a')
    (h1 : a' < 606) :
    Real.tan (a' * Real.pi / (2 * 606)) ^ 2 ≤ (massTanWeight lit a' : ℝ) / 2 ^ 64 := by
  set β := (a' : ℝ) * Real.pi / (2 * 606)
  have hπ := Real.pi_pos
  have ha0 : (1 : ℝ) ≤ a' := by exact_mod_cast h0
  have ha1 : (a' : ℝ) ≤ 605 := by exact_mod_cast (by omega : a' ≤ 605)
  have hβ0 : Real.pi / 1212 ≤ β := by
    simp only [β]; rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
  have hβ1 : β ≤ Real.pi / 2 - Real.pi / 1212 := by
    simp only [β]; rw [div_le_iff₀ (by norm_num)]; nlinarith
  have hsin : 1 / 606 ≤ Real.sin β := by
    have := Real.mul_le_sin (by positivity : 0 ≤ β) (by linarith)
    calc (1 : ℝ) / 606 = 2 / Real.pi * (Real.pi / 1212) := by field_simp; ring
      _ ≤ 2 / Real.pi * β := mul_le_mul_of_nonneg_left hβ0 (by positivity)
      _ ≤ _ := this
  have hcos : 1 / 606 ≤ Real.cos β := by
    rw [← Real.sin_pi_div_two_sub]
    have := Real.mul_le_sin (by linarith : 0 ≤ Real.pi / 2 - β) (by linarith)
    calc (1 : ℝ) / 606 = 2 / Real.pi * (Real.pi / 1212) := by field_simp; ring
      _ ≤ 2 / Real.pi * (Real.pi / 2 - β) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := this
  obtain ⟨hc, hs⟩ := hlit a' (by omega)
  have hβeq : (a' : ℝ) * Real.pi / (2 * 606) = β := rfl
  rw [show ((a' : ℕ) : ℝ) * Real.pi / (2 * (606 : ℕ)) = β by push_cast; rfl] at hc hs
  set sw := signedSlot 64 (2 * a' + 1) lit
  set cw := signedSlot 64 (2 * a') lit
  have hsw : sinWord 606 lit a' = sw + 2 ^ 63 := by
    simp only [sw, signedSlot, sinWord, slotBias_succ 63,
      Nat.mod_eq_of_lt (by omega : a' < 4 * 606)]
    ring
  have hcw : cosWord 606 lit a' = cw + 2 ^ 63 := by
    simp only [cw, signedSlot, cosWord, slotBias_succ 63,
      Nat.mod_eq_of_lt (by omega : a' < 4 * 606)]
    ring
  have h62 : (2 : ℝ) ^ 62 / 606 ≥ 4 := by norm_num
  have hsw0 : (3 : ℝ) ≤ sw := by have := (abs_le.mp hs).1; nlinarith
  have hcw0 : (3 : ℝ) ≤ cw := by have := (abs_le.mp hc).1; nlinarith
  -- the natural-number words
  set sN := Nat.sub (sinWord 606 lit a') (2 ^ 63)
  set cN := Nat.sub (cosWord 606 lit a') (2 ^ 63)
  have hsN : (sN : ℝ) = sw := by
    have h : (sinWord 606 lit a' : ℤ) = sw + 2 ^ 63 := hsw
    have hle : 2 ^ 63 ≤ sinWord 606 lit a' := by
      have : (3 : ℤ) ≤ sw := by exact_mod_cast hsw0
      omega
    simp only [sN, Nat.sub_eq]
    rw [Nat.cast_sub hle]
    have : ((sinWord 606 lit a' : ℕ) : ℝ) = (sw : ℝ) + 2 ^ 63 := by exact_mod_cast h
    rw [this]; push_cast; ring
  have hcN : (cN : ℝ) = cw := by
    have h : (cosWord 606 lit a' : ℤ) = cw + 2 ^ 63 := hcw
    have hle : 2 ^ 63 ≤ cosWord 606 lit a' := by
      have : (3 : ℤ) ≤ cw := by exact_mod_cast hcw0
      omega
    simp only [cN, Nat.sub_eq]
    rw [Nat.cast_sub hle]
    have : ((cosWord 606 lit a' : ℕ) : ℝ) = (cw : ℝ) + 2 ^ 63 := by exact_mod_cast h
    rw [this]; push_cast; ring
  have hc1 : (1 : ℝ) ≤ cN := by rw [hcN]; linarith
  have hcN1 : ((Nat.sub cN 1 : ℕ) : ℝ) = cN - 1 := by
    rw [Nat.sub_eq, Nat.cast_sub (by exact_mod_cast hc1)]; push_cast; ring
  -- tan² from the words
  have htan : Real.tan β ^ 2 ≤ ((sN : ℝ) + 1) ^ 2 / ((cN : ℝ) - 1) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, div_pow]
    have hsin' : 0 ≤ 2 ^ 62 * Real.sin β := by positivity
    have hnum : (2 ^ 62 * Real.sin β) ^ 2 ≤ ((sN : ℝ) + 1) ^ 2 := by
      rw [hsN]; have := (abs_le.mp hs).1; nlinarith
    have hden : ((cN : ℝ) - 1) ^ 2 ≤ (2 ^ 62 * Real.cos β) ^ 2 := by
      rw [hcN]; have := (abs_le.mp hc).2; nlinarith
    have hd0 : 0 < ((cN : ℝ) - 1) ^ 2 := by rw [hcN]; nlinarith
    rw [div_le_div_iff₀ (by positivity) hd0]
    have e1 : Real.sin β ^ 2 = (2 ^ 62 * Real.sin β) ^ 2 / 2 ^ 124 := by ring
    have e2 : Real.cos β ^ 2 = (2 ^ 62 * Real.cos β) ^ 2 / 2 ^ 124 := by ring
    rw [e1, e2]
    nlinarith [mul_le_mul hnum hden (le_of_lt hd0) (by positivity)]
  -- the rounded weight
  have hceil : ((sN : ℝ) + 1) ^ 2 / ((cN : ℝ) - 1) ^ 2 ≤ (massTanWeight lit a' : ℝ) / 2 ^ 64 := by
    set X := (Nat.add sN 1) ^ 2 * 2 ^ 64
    set Y := (Nat.sub cN 1) ^ 2
    have hY : 0 < Y := by
      simp only [Y]
      have : (0 : ℝ) < ((Nat.sub cN 1 : ℕ) : ℝ) := by rw [hcN1, hcN]; linarith
      exact pow_pos (by exact_mod_cast this) 2
    have hw : massTanWeight lit a' = (X + Y - 1) / Y := rfl
    have hdiv : X ≤ (X + Y - 1) / Y * Y := by
      have h := Nat.lt_div_mul_add (a := X + Y - 1) hY
      clear_value X Y
      omega
    have hXr : (X : ℝ) = ((sN : ℝ) + 1) ^ 2 * 2 ^ 64 := by simp only [X]; push_cast; ring
    have hYr : (Y : ℝ) = ((cN : ℝ) - 1) ^ 2 := by simp only [Y]; rw [Nat.cast_pow, hcN1]
    have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY
    rw [hw, div_le_div_iff₀ (by rw [← hYr]; exact hYpos) (by positivity), ← hYr]
    have : (X : ℝ) ≤ (((X + Y - 1) / Y : ℕ) : ℝ) * Y := by exact_mod_cast hdiv
    rw [hXr] at this
    linarith
  exact htan.trans hceil

/-! ### The compiled evaluation -/

/-- The node Gram matrix of one `β` row from arrays of the spread rows `sp` and the combined
rows `cb` of the nineteen fields and three components. -/
@[noinline] def massRowMatrixOf (sp cb : Array ℕ) : Array ℤ :=
  Array.ofFn (n := 361) fun idx ↦
    massEntry (sp.getD (3 * (idx.val / 19)) 0) (cb.getD (3 * (idx.val % 19)) 0) +
      massEntry (sp.getD (3 * (idx.val / 19) + 1) 0) (cb.getD (3 * (idx.val % 19) + 1) 0) +
      massEntry (sp.getD (3 * (idx.val / 19) + 2) 0) (cb.getD (3 * (idx.val % 19) + 2) 0)

/-- The spread and combined rows of one `β` row from the array of its first-stage rows. -/
@[noinline] def massRowMatrixSt (Mcol : ℕ → ℕ → ℕ) (st : Array ℕ) : Array ℤ :=
  massRowMatrixOf (Array.ofFn (n := 57) fun k ↦ massSpread (st.getD k.val 0))
    (Array.ofFn (n := 57) fun k ↦ massCombined (st.getD k.val 0) (Mcol (k.val % 3)))

/-- The node Gram matrix of one `β` row with the rows of every field computed once. -/
def massRowMatrix (lit a : ℕ) (rad pol sw : ℕ → ℕ → ℕ) (Mcol : ℕ → ℕ → ℕ) : Array ℤ :=
  massRowMatrixSt Mcol
    (Array.ofFn (n := 57) fun k ↦ massRowStage lit a rad pol sw (k.val / 3) (k.val % 3))

/-- The weighted partial sums of the rows `a₀ ≤ a < a₀ + n` as one array. -/
def massPartialArr (lit : ℕ) (rad pol sw : ℕ → ℕ → ℕ) (Mcol : ℕ → ℕ → ℕ) (a₀ : ℕ) :
    ℕ → Array ℤ
  | 0 => Array.ofFn (n := 361) fun _ ↦ 0
  | n + 1 => massPartialStep (massPartialArr lit rad pol sw Mcol a₀ n)
      (massRowMatrix lit (a₀ + n) rad pol sw Mcol) (massRowWeight lit (a₀ + n))
where
  /-- One step of the partial sums. -/
  massPartialStep (acc R : Array ℤ) (w : ℕ) : Array ℤ :=
    Array.ofFn (n := 361) fun idx ↦ acc.getD idx.val 0 + (w : ℤ) * R.getD idx.val 0

/-- The check with the partial sums read from one array. -/
@[noinline] def massPartialCheckArr (r : ℕ) (S : ℕ → ℤ) (P : ℕ → ℕ → ℤ) (A : Array ℤ) : Bool :=
  massPartialCheckOf r S fun i j ↦ if i < 19 ∧ j < 19 then A.getD (19 * i + j) 0 else P i j

/-- The check of the rows `a₀ ≤ a < a₀ + cnt` with the partial sums computed as one array. -/
def massPartialCheckFast (lit : ℕ) (rad pol sw : ℕ → ℕ → ℕ) (Mcol : ℕ → ℕ → ℕ)
    (a₀ cnt r : ℕ) (S : ℕ → ℤ) : Bool :=
  massPartialCheckArr r S (massPartial lit rad pol sw Mcol a₀ cnt)
    (massPartialArr lit rad pol sw Mcol a₀ cnt)

/-- The row-major array of 19 by 19 mass Gram entries returns `massRowGram` at index
`19 * i + j`. -/
theorem massRowMatrix_getD {lit a : ℕ} {rad pol sw : ℕ → ℕ → ℕ} {Mcol : ℕ → ℕ → ℕ} {i j : ℕ}
    (hi : i < 19) (hj : j < 19) :
    (massRowMatrix lit a rad pol sw Mcol).getD (19 * i + j) 0 =
      massRowGram lit a rad pol sw Mcol i j := by
  set st := Array.ofFn (n := 57) fun k ↦ massRowStage lit a rad pol sw (k.val / 3) (k.val % 3)
  have hst : ∀ k (hk : k < 57), st.getD k 0 = massRowStage lit a rad pol sw (k / 3) (k % 3) :=
    fun k hk ↦ getD_ofFn_of_lt _ hk 0
  have hsp : ∀ k (hk : k < 57), (Array.ofFn (n := 57) fun k ↦ massSpread (st.getD k.val 0)).getD
      k 0 = massSpread (massRowStage lit a rad pol sw (k / 3) (k % 3)) := fun k hk ↦ by
    rw [getD_ofFn_of_lt _ hk 0, hst k hk]
  have hcb : ∀ k (hk : k < 57), (Array.ofFn (n := 57) fun k ↦
      massCombined (st.getD k.val 0) (Mcol (k.val % 3))).getD k 0 =
        massCombined (massRowStage lit a rad pol sw (k / 3) (k % 3)) (Mcol (k % 3)) :=
    fun k hk ↦ by rw [getD_ofFn_of_lt _ hk 0, hst k hk]
  have h1 : (19 * i + j) / 19 = i := by omega
  have h2 : (19 * i + j) % 19 = j := by omega
  unfold massRowMatrix massRowMatrixSt massRowMatrixOf
  rw [getD_ofFn_of_lt _ (by omega : 19 * i + j < 361) 0]
  simp only [h1, h2]
  rw [hsp _ (by omega), hsp _ (by omega), hsp _ (by omega), hcb _ (by omega), hcb _ (by omega),
    hcb _ (by omega)]
  unfold massRowGram
  rw [show 3 * i / 3 = i by omega, show 3 * i % 3 = 0 by omega,
    show (3 * i + 1) / 3 = i by omega, show (3 * i + 1) % 3 = 1 by omega,
    show (3 * i + 2) / 3 = i by omega, show (3 * i + 2) % 3 = 2 by omega,
    show 3 * j / 3 = j by omega, show 3 * j % 3 = 0 by omega,
    show (3 * j + 1) / 3 = j by omega, show (3 * j + 1) % 3 = 1 by omega,
    show (3 * j + 2) / 3 = j by omega, show (3 * j + 2) % 3 = 2 by omega]

/-- The accumulated mass array returns the specified weighted partial Gram sum at each of its 19 by
19 entries. -/
theorem massPartialArr_getD {lit : ℕ} {rad pol sw : ℕ → ℕ → ℕ} {Mcol : ℕ → ℕ → ℕ} {a₀ : ℕ}
    (n : ℕ) {i j : ℕ} (hi : i < 19) (hj : j < 19) :
    (massPartialArr lit rad pol sw Mcol a₀ n).getD (19 * i + j) 0 =
      massPartial lit rad pol sw Mcol a₀ n i j := by
  have hidx : 19 * i + j < 361 := by omega
  induction n with
  | zero =>
    rw [massPartialArr, getD_ofFn_of_lt _ hidx 0]
    rfl
  | succ n ih =>
    rw [massPartialArr, massPartialArr.massPartialStep, getD_ofFn_of_lt _ hidx 0]
    simp only
    rw [ih, massRowMatrix_getD hi hj]
    rfl

/-- The array-based partial mass checker equals the original checker, enabling its compiled
implementation. -/
@[csimp] theorem massPartialCheck_eq_fast : @massPartialCheck = @massPartialCheckFast := by
  funext lit rad pol sw Mcol a₀ cnt r S
  unfold massPartialCheck massPartialCheckFast massPartialCheckArr
  congr 1
  funext i j
  split_ifs with h
  · exact (massPartialArr_getD cnt h.1 h.2).symm
  · rfl

end NavierStokes.Nonuniqueness.FiniteRank
