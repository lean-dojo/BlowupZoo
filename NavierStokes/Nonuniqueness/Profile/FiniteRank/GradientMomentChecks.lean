/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.GradientTableModes
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.GradientTraceChecks
import NavierStokes.Nonuniqueness.Profile.FiniteRank.BiasRow
import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2BlockMoments

/-!
# The moment checks of the gradient tables

The moments of the nine gradient tables of a field (with the entry `(2, 2)` replaced by
`-(G₀₀ + G₁₁)`, `gradientTrigTrace`) at the orders `(1,0), (2,0), (0,1), (0,2)` are bounded by
finite natural-number sums (`moment_le_of_gradMomentCheck`). The radial and polar arrays are
combined with rounded conversion rows of width `W`, within `1/2` of `2^110` times the exact
conversion coefficients (`ConvRowsSound`, `convRow`); the rows at the odd frequency `2i + 1` are
the window combinations of the radial weights (`radialRow`) and of the suffix sums for the
quotient weights (`quotRow`, `sufRow`). The entries of the radial and polar arrays carry the
rounding error `8 C₀ / 2^(D + 111)` per weight (`abs_xBase_sub_le`); the swirl entries are exact,
and the entry `(1, 2)` is bounded through the sums of the swirl quotient moments
(`moment_le_oneTwo`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset
open NavierStokes.SpectralProfile (conversionNumerator)

variable {M L : ℕ}

open CAS.Numerics

/-! ### Packed rows of the moment checks -/

/-- A combination with natural coefficients, reduced to `q` slots. -/
def natRowCombination (w q n : ℕ) (s rows : ℕ → ℕ) : ℕ :=
  packedRowCombination w q n 0 s rows % 2 ^ (w * q)

/-- Reduction modulo the row base makes every natural-coefficient combination fit `q` slots of width
`w`. -/
theorem natRowCombination_lt (w q n : ℕ) (s rows : ℕ → ℕ) :
    natRowCombination w q n s rows < 2 ^ (w * q) := Nat.mod_lt _ (by positivity)

/-- When the input rows and resulting coefficients fit, signed decoding commutes with their
natural-coefficient linear combination. -/
theorem signedSlot_natRowCombination {w q n : ℕ} {s rows : ℕ → ℕ}
    (hrows : ∀ j < n, rows j < 2 ^ (w * q))
    (hfit : ∀ k < q, FitsSlot w (∑ j ∈ range n, (s j : ℤ) * signedSlot w k (rows j)))
    {k : ℕ} (hk : k < q) :
    signedSlot w k (natRowCombination w q n s rows) =
      ∑ j ∈ range n, (s j : ℤ) * signedSlot w k (rows j) := by
  have h := signedSlot_packedRowCombination (α := 0) (s := s) hrows
    (fun k hk ↦ by simpa using hfit k hk) hk
  simp only [Nat.cast_zero, sub_zero] at h
  unfold natRowCombination
  rw [signedSlot, slot_mod_two_pow hk, ← signedSlot, h]

/-- The suffix rows `∑_{n - j ≤ m < n} X m`. -/
def sufRow (w q n : ℕ) (X : ℕ → ℕ) (j : ℕ) : ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ) (biasRow w q)
    (fun j S ↦ natRowCombination w q 2 (fun _ ↦ 1) (fun c ↦ cond (Nat.beq c 0) S (X (n - 1 - j))))
    j

/-- The empty suffix row is the biased encoding of zero. -/
theorem sufRow_zero (w q n : ℕ) (X : ℕ → ℕ) : sufRow w q n X 0 = biasRow w q := rfl

/-- The next suffix row adds the input row at the next index counted backward from `n - 1`. -/
theorem sufRow_succ (w q n : ℕ) (X : ℕ → ℕ) (j : ℕ) :
    sufRow w q n X (j + 1) = natRowCombination w q 2 (fun _ ↦ 1)
      (fun c ↦ cond (Nat.beq c 0) (sufRow w q n X j) (X (n - 1 - j))) := rfl

/-- Every suffix row fits its prescribed number of positive-width slots. -/
theorem sufRow_lt {w q n : ℕ} (hw : 0 < w) (X : ℕ → ℕ) (j : ℕ) :
    sufRow w q n X j < 2 ^ (w * q) := by
  cases j with
  | zero => exact biasRow_lt' hw
  | succ j => rw [sufRow_succ]; exact natRowCombination_lt _ _ _ _ _

/-- The slots of the suffix rows are the suffix sums when `2 j b < 2^w` for slots bounded by
`b`. -/
theorem signedSlot_sufRow {w q n b : ℕ} (hw : 0 < w) {X : ℕ → ℕ}
    (hX : ∀ m < n, X m < 2 ^ (w * q))
    (hXb : ∀ m < n, ∀ k < q, (signedSlot w k (X m)).natAbs ≤ b) {j : ℕ} (hj : j ≤ n)
    (hfit : 2 * (j * b) < 2 ^ w) {k : ℕ} (hk : k < q) :
    signedSlot w k (sufRow w q n X j) = ∑ m ∈ Ico (n - j) n, signedSlot w k (X m) ∧
      (signedSlot w k (sufRow w q n X j)).natAbs ≤ j * b := by
  induction j generalizing k with
  | zero =>
    simp only [sufRow_zero, Nat.sub_zero, Ico_self, sum_empty, signedSlot_biasRow hw hk,
      Int.natAbs_zero, zero_mul, le_refl, and_self]
  | succ j ih =>
    have ih' : ∀ k < q, signedSlot w k (sufRow w q n X j) =
        ∑ m ∈ Ico (n - j) n, signedSlot w k (X m) ∧
          (signedSlot w k (sufRow w q n X j)).natAbs ≤ j * b := fun k hk ↦
      ih (by omega) (lt_of_le_of_lt (by gcongr; omega) hfit) hk
    have hsum : ∀ k < q, ∑ c ∈ range 2, ((1 : ℕ) : ℤ) * signedSlot w k
        (cond (Nat.beq c 0) (sufRow w q n X j) (X (n - 1 - j))) =
        signedSlot w k (sufRow w q n X j) + signedSlot w k (X (n - 1 - j)) := fun k _ ↦ by
      simp [sum_range_succ]
    have hrows : ∀ c < 2, cond (Nat.beq c 0) (sufRow w q n X j) (X (n - 1 - j)) <
        2 ^ (w * q) := fun c hc ↦ by
      interval_cases c
      · exact sufRow_lt hw X j
      · exact hX _ (by omega)
    have hb : ∀ k < q, (signedSlot w k (sufRow w q n X j) +
        signedSlot w k (X (n - 1 - j))).natAbs ≤ (j + 1) * b := fun k hk ↦ by
      refine (Int.natAbs_add_le _ _).trans ?_
      have := (ih' k hk).2
      have := hXb (n - 1 - j) (by omega) k hk
      nlinarith
    have hfit' : ∀ k < q, FitsSlot w (∑ c ∈ range 2, ((fun _ ↦ 1 : ℕ → ℕ) c : ℤ) *
        signedSlot w k (cond (Nat.beq c 0) (sufRow w q n X j) (X (n - 1 - j)))) := fun k hk ↦ by
      rw [hsum k hk]
      exact fitsSlot_of_natAbs_le (hb k hk) (by linarith)
    have e := signedSlot_natRowCombination hrows hfit' hk
    rw [sufRow_succ, e, hsum k hk, (ih' k hk).1]
    constructor
    · rw [show n - (j + 1) = n - 1 - j by omega]
      rw [sum_Ico_eq_sub _ (by omega : n - 1 - j ≤ n), sum_Ico_eq_sub _ (by omega : n - j ≤ n)]
      rw [show n - j = n - 1 - j + 1 by omega, sum_range_succ]
      ring
    · rw [← (ih' k hk).1]; exact hb k hk

/-- The combination `∑_m w(2i+1, m) X m` of the radial weights, over the window
`i - 2 ≤ m < i + 2`. -/
def radialRow (w q n : ℕ) (X : ℕ → ℕ) (i : ℕ) : ℕ :=
  natRowCombination w q 4 (fun d ↦ radialWeight (2 * i + 1) (i - 2 + d))
    (fun d ↦ cond (Nat.blt (i - 2 + d) n) (X (i - 2 + d)) (biasRow w q))

/-- The combination `4 ∑_j sqWeight (2j+1) (2i+1) S j` of suffix rows over `i - 1 ≤ j < i + 2`. -/
def quotRow (w q : ℕ) (S : ℕ → ℕ) (i : ℕ) : ℕ :=
  natRowCombination w q 3 (fun d ↦ 4 * sqWeight (2 * (i - 1 + d) + 1) (2 * i + 1))
    (fun d ↦ S (i - 1 + d))

/-- Each squared-trigonometric weight is at most four. -/
theorem sqWeight_le (n K : ℕ) : sqWeight n K ≤ 4 := by
  unfold sqWeight; split_ifs <;> omega

/-- The radial weight of mode `m` is at most `16m + 16`. -/
theorem radialWeight_le (K m : ℕ) : radialWeight K m ≤ 16 * m + 16 := by
  have h1 := sqWeight_le (2 * m + 3) K
  have h2 := sqWeight_le (2 * m + 1) K
  unfold radialWeight
  nlinarith

/-- The window sum of the radial weights, reindexed from `i - 2`. -/
theorem sum_radialWeight_window (i n : ℕ) (x : ℕ → ℝ) :
    ∑ d ∈ range 4, (if i - 2 + d < n then (radialWeight (2 * i + 1) (i - 2 + d) : ℝ) *
      x (i - 2 + d) else 0) = ∑ m ∈ range n, (radialWeight (2 * i + 1) m : ℝ) * x m := by
  rw [sum_radialWeight_mul]
  have hinj : Set.InjOn (fun d ↦ i - 2 + d) (range 4 : Finset ℕ) := fun a _ b _ h ↦ by
    simp only at h; omega
  rw [← sum_filter]
  rw [show (range 4).filter (fun d ↦ i - 2 + d < n) =
    ((range 4).filter (fun d ↦ i - 2 + d < n)) from rfl]
  have himg : ((range 4).filter (fun d ↦ i - 2 + d < n)).image (fun d ↦ i - 2 + d) =
      Ico (i - 2) (min n (i + 2)) ∪ ((range 4).filter (fun d ↦ i - 2 + d < n ∧
        i + 2 ≤ i - 2 + d)).image (fun d ↦ i - 2 + d) := by
    ext m
    simp only [mem_image, mem_filter, mem_range, mem_Ico, mem_union]
    constructor
    · rintro ⟨d, ⟨hd, hdn⟩, rfl⟩
      by_cases h : i - 2 + d < i + 2
      · left; omega
      · right; exact ⟨d, ⟨hd, hdn, by omega⟩, rfl⟩
    · rintro (⟨h1, h2⟩ | ⟨d, ⟨hd, hdn, _⟩, rfl⟩)
      · exact ⟨m - (i - 2), ⟨by omega, by omega⟩, by omega⟩
      · exact ⟨d, ⟨hd, hdn⟩, rfl⟩
  rw [← sum_image (s := (range 4).filter (fun d ↦ i - 2 + d < n))
    (f := fun m ↦ (radialWeight (2 * i + 1) m : ℝ) * x m)
    (fun a ha b hb h ↦ hinj (mem_filter.mp ha).1 (mem_filter.mp hb).1 h), himg]
  rw [sum_union]
  · rw [add_eq_left]
    refine sum_eq_zero fun m hm ↦ ?_
    simp only [mem_image, mem_filter, mem_range] at hm
    obtain ⟨d, ⟨hd, hdn, hdi⟩, rfl⟩ := hm
    rw [radialWeight_eq_zero (by omega), Nat.cast_zero, zero_mul]
  · rw [disjoint_left]
    intro m hm hm'
    simp only [mem_image, mem_filter, mem_range, mem_Ico] at hm hm'
    obtain ⟨d, ⟨_, _, hdi⟩, rfl⟩ := hm'
    omega

/-- A sum over `range n` of a function supported in `[lo, lo + c)` is the window sum. -/
theorem sum_range_eq_sum_window {n lo c : ℕ} (f : ℕ → ℝ)
    (hf : ∀ j, (j < lo ∨ lo + c ≤ j ∨ n ≤ j) → f j = 0) :
    ∑ j ∈ range n, f j = ∑ d ∈ range c, f (lo + d) := by
  have h1 : ∑ j ∈ range n, f j = ∑ j ∈ range n ∩ Ico lo (lo + c), f j :=
    (sum_subset inter_subset_left fun j hj hj' ↦ hf j (by
      simp only [mem_inter, mem_Ico, mem_range] at hj hj'; omega)).symm
  have h2 : ∑ j ∈ Ico lo (lo + c), f j = ∑ j ∈ range n ∩ Ico lo (lo + c), f j :=
    (sum_subset inter_subset_right fun j hj hj' ↦ hf j (by
      simp only [mem_inter, mem_Ico, mem_range] at hj hj'; omega)).symm
  rw [h1, ← h2, sum_Ico_eq_sum_range, show lo + c - lo = c by omega]

/-- The quotient weights at `2 i + 1` against `x` from the suffix sums over the window
`i - 1 ≤ j < i + 2`. -/
theorem sum_quotWeight_window (i n : ℕ) (x : ℕ → ℝ) :
    ∑ m ∈ range n, (quotWeight (2 * i + 1) m : ℝ) * x m =
      ∑ d ∈ range 3, (4 * sqWeight (2 * (i - 1 + d) + 1) (2 * i + 1) : ℕ) *
        ∑ m ∈ Ico (i - 1 + d) n, x m := by
  have e : ∀ m, (quotWeight (2 * i + 1) m : ℝ) =
      ∑ j ∈ range (m + 1), (4 * (sqWeight (2 * j + 1) (2 * i + 1) : ℝ)) := fun m ↦ by
    rw [quotWeight, ← mul_sum]; push_cast; rfl
  simp only [e]
  rw [sum_cumulative_mul (fun j ↦ 4 * (sqWeight (2 * j + 1) (2 * i + 1) : ℝ)) x n]
  rw [sum_range_eq_sum_window (lo := i - 1) (c := 3)
    (fun j ↦ 4 * (sqWeight (2 * j + 1) (2 * i + 1) : ℝ) * ∑ m ∈ Ico j n, x m) fun j hj ↦ by
      rcases hj with hj | hj | hj
      · rw [sqWeight_odd_eq_zero (by omega)]; simp
      · rw [sqWeight_odd_eq_zero (by omega)]; simp
      · rw [Ico_eq_empty_of_le hj]; simp]
  push_cast
  rfl

/-- The four-row radial window decodes to the full radial-weighted coefficient sum, with the stated
coefficient bound when the slots fit. -/
theorem signedSlot_radialRow {w q n b : ℕ} (hw : 0 < w) {X : ℕ → ℕ}
    (hX : ∀ m < n, X m < 2 ^ (w * q))
    (hXb : ∀ m < n, ∀ k < q, (signedSlot w k (X m)).natAbs ≤ b) (i : ℕ)
    (hfit : 2 * (4 * (16 * (i + 4) * b)) < 2 ^ w) {k : ℕ} (hk : k < q) :
    ((signedSlot w k (radialRow w q n X i) : ℤ) : ℝ) =
        ∑ m ∈ range n, (radialWeight (2 * i + 1) m : ℝ) * (signedSlot w k (X m) : ℝ) ∧
      (signedSlot w k (radialRow w q n X i)).natAbs ≤ 4 * (16 * (i + 4) * b) := by
  set rows : ℕ → ℕ := fun d ↦ cond (Nat.blt (i - 2 + d) n) (X (i - 2 + d)) (biasRow w q)
  have hrows : ∀ d < 4, rows d < 2 ^ (w * q) := fun d _ ↦ by
    simp only [rows]
    cases h : Nat.blt (i - 2 + d) n
    · exact biasRow_lt' hw
    · exact hX _ (Nat.blt_eq.mp h)
  have hslot : ∀ d k, k < q → signedSlot w k (rows d) =
      if i - 2 + d < n then signedSlot w k (X (i - 2 + d)) else 0 := fun d k hk ↦ by
    simp only [rows]
    split_ifs with h
    · rw [show Nat.blt (i - 2 + d) n = true from Nat.blt_eq.mpr h]; rfl
    · rw [show Nat.blt (i - 2 + d) n = false from
        Bool.eq_false_iff.mpr fun h' ↦ h (Nat.blt_eq.mp h')]
      exact signedSlot_biasRow hw hk
  have hterm : ∀ k < q, ∀ d < 4, (((radialWeight (2 * i + 1) (i - 2 + d) : ℕ) : ℤ) *
      signedSlot w k (rows d)).natAbs ≤ 16 * (i + 4) * b := fun k hk d hd ↦ by
    rw [Int.natAbs_mul, Int.natAbs_natCast, hslot d k hk]
    have hw1 := radialWeight_le (2 * i + 1) (i - 2 + d)
    split_ifs with h
    · exact Nat.mul_le_mul (by omega) (hXb _ h k hk)
    · simp
  have hbound : ∀ k < q, (∑ d ∈ range 4, ((radialWeight (2 * i + 1) (i - 2 + d) : ℕ) : ℤ) *
      signedSlot w k (rows d)).natAbs ≤ 4 * (16 * (i + 4) * b) := fun k hk ↦ by
    refine (Int.natAbs_sum_le _ _).trans ?_
    calc _ ≤ ∑ _d ∈ range 4, 16 * (i + 4) * b :=
          sum_le_sum fun d hd ↦ hterm k hk d (mem_range.mp hd)
      _ = 4 * (16 * (i + 4) * b) := by simp
  have e := signedSlot_natRowCombination (s := fun d ↦ radialWeight (2 * i + 1) (i - 2 + d))
    hrows (fun k hk ↦ fitsSlot_of_natAbs_le (hbound k hk) (by linarith)) hk
  refine ⟨?_, ?_⟩
  · rw [radialRow, e, ← sum_radialWeight_window]
    push_cast
    refine sum_congr rfl fun d _ ↦ ?_
    rw [hslot d k hk]
    split_ifs <;> simp
  · rw [radialRow, e]; exact hbound k hk

/-- The three-row suffix combination decodes to the quotient-weighted coefficient sum, with bound
`3 * 16 * n * b`. -/
theorem signedSlot_quotRow {w q n b : ℕ} (hw : 0 < w) {X : ℕ → ℕ}
    (hX : ∀ m < n, X m < 2 ^ (w * q))
    (hXb : ∀ m < n, ∀ k < q, (signedSlot w k (X m)).natAbs ≤ b) (i : ℕ)
    (hfit : 2 * (3 * (16 * (n * b))) < 2 ^ w) {k : ℕ} (hk : k < q) :
    ((signedSlot w k (quotRow w q (fun j ↦ sufRow w q n X (n - j)) i) : ℤ) : ℝ) =
        ∑ m ∈ range n, (quotWeight (2 * i + 1) m : ℝ) * (signedSlot w k (X m) : ℝ) ∧
      (signedSlot w k (quotRow w q (fun j ↦ sufRow w q n X (n - j)) i)).natAbs ≤
        3 * (16 * (n * b)) := by
  have hfit1 : ∀ j, 2 * ((n - j) * b) < 2 ^ w := fun j ↦ lt_of_le_of_lt (by
    have : (n - j) * b ≤ n * b := Nat.mul_le_mul_right _ (Nat.sub_le n j)
    omega) hfit
  have hsuf : ∀ j k, k < q → signedSlot w k (sufRow w q n X (n - j)) =
      ∑ m ∈ Ico j n, signedSlot w k (X m) ∧
        (signedSlot w k (sufRow w q n X (n - j))).natAbs ≤ n * b := fun j k hk ↦ by
    obtain ⟨h1, h2⟩ := signedSlot_sufRow hw hX hXb (j := n - j) (by omega) (hfit1 j) hk
    refine ⟨?_, h2.trans (by gcongr; omega)⟩
    rw [h1]
    rcases le_total j n with h | h
    · rw [show n - (n - j) = j by omega]
    · rw [show n - (n - j) = n by omega, Ico_self, Ico_eq_empty_of_le h]
  have hrows : ∀ d < 3, sufRow w q n X (n - (i - 1 + d)) < 2 ^ (w * q) := fun d _ ↦
    sufRow_lt hw X _
  have hterm : ∀ k < q, ∀ d < 3, (((4 * sqWeight (2 * (i - 1 + d) + 1) (2 * i + 1) : ℕ) : ℤ) *
      signedSlot w k (sufRow w q n X (n - (i - 1 + d)))).natAbs ≤ 16 * (n * b) :=
    fun k hk d _ ↦ by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      have := sqWeight_le (2 * (i - 1 + d) + 1) (2 * i + 1)
      exact Nat.mul_le_mul (by omega) (hsuf _ k hk).2
  have hbound : ∀ k < q, (∑ d ∈ range 3,
      ((4 * sqWeight (2 * (i - 1 + d) + 1) (2 * i + 1) : ℕ) : ℤ) *
        signedSlot w k (sufRow w q n X (n - (i - 1 + d)))).natAbs ≤ 3 * (16 * (n * b)) :=
    fun k hk ↦ by
      refine (Int.natAbs_sum_le _ _).trans ?_
      calc _ ≤ ∑ _d ∈ range 3, 16 * (n * b) :=
            sum_le_sum fun d hd ↦ hterm k hk d (mem_range.mp hd)
        _ = 3 * (16 * (n * b)) := by simp
  have e := signedSlot_natRowCombination
    (s := fun d ↦ 4 * sqWeight (2 * (i - 1 + d) + 1) (2 * i + 1))
    (rows := fun d ↦ sufRow w q n X (n - (i - 1 + d))) hrows
    (fun k hk ↦ fitsSlot_of_natAbs_le (hbound k hk) (by linarith)) hk
  refine ⟨?_, ?_⟩
  · rw [quotRow, e, sum_quotWeight_window]
    push_cast
    refine sum_congr rfl fun d _ ↦ ?_
    rw [(hsuf _ k hk).1]
    push_cast
    rfl
  · rw [quotRow, e]; exact hbound k hk

/-! ### Row tables -/

/-- The rows `f 0, …, f (n - 1)` as a list, read by index; every read of index `m` returns the
same entry of the list. -/
def rowTable (n : ℕ) (f : ℕ → ℕ) (m : ℕ) : ℕ := ((List.range n).map f).getD m 0

/-- A tabulated row agrees with its defining row function at every in-range index. -/
theorem rowTable_of_lt {n m : ℕ} (f : ℕ → ℕ) (h : m < n) : rowTable n f m = f m := by
  unfold rowTable
  rw [List.getD_eq_getElem _ _ (by simpa using h)]
  simp

/-! ### The conversion rows -/

/-- The combination `∑_l σ_l ρ l` of rounded conversion rows `ρ l` with the slots `σ_l` of a data
row of width `w₁`, reduced to `q` slots of width `W`. -/
def convRow (W q L w₁ : ℕ) (ρ : ℕ → ℕ) (row : ℕ) : ℕ :=
  packedRowCombination W q L (slotBias w₁) (fun l ↦ slot w₁ l row) ρ % 2 ^ (W * q)

/-- The converted coefficient row fits `q` slots of width `W`. -/
theorem convRow_lt (W q L w₁ : ℕ) (ρ : ℕ → ℕ) (row : ℕ) : convRow W q L w₁ ρ row < 2 ^ (W * q) :=
  Nat.mod_lt _ (by positivity)

/-- A converted slot is the angular dot product of the input row and conversion rows, with
coefficient bound `L * d * r` under the fit condition. -/
theorem signedSlot_convRow {W q L w₁ d r : ℕ} {ρ : ℕ → ℕ} (hρ : ∀ l < L, ρ l < 2 ^ (W * q))
    (hρb : ∀ l < L, ∀ k < q, (signedSlot W k (ρ l)).natAbs ≤ r) {row : ℕ}
    (hrow : ∀ l < L, (signedSlot w₁ l row).natAbs ≤ d) (hfit : 2 * L * d * r < 2 ^ W) {k : ℕ}
    (hk : k < q) :
    signedSlot W k (convRow W q L w₁ ρ row) =
        ∑ l ∈ range L, signedSlot w₁ l row * signedSlot W k (ρ l) ∧
      (signedSlot W k (convRow W q L w₁ ρ row)).natAbs ≤ L * d * r := by
  have e := signedSlot_packedRowCombination_slots (wc := w₁) (coefficients := row) hρ
    (fun k hk ↦ fitsSlot_sum_mul (fun l hl ↦ hrow l hl) (fun l hl ↦ hρb l hl k hk) hfit) hk
  have e' : signedSlot W k (convRow W q L w₁ ρ row) =
      ∑ l ∈ range L, signedSlot w₁ l row * signedSlot W k (ρ l) := by
    unfold convRow; rw [signedSlot, slot_mod_two_pow hk, ← signedSlot, e]
  refine ⟨e', ?_⟩
  rw [e']
  have := natAbs_sum_mul_le_sum_bound (n := L) (fun _ ↦ d) (fun l hl ↦ hrow l hl)
    (fun l hl ↦ hρb l hl k hk)
  rwa [sum_const, card_range, smul_eq_mul] at this

/-- **Rounding.** If the rounded coefficients are within `1/2` of `2^110 c_l`, the combination of
the data slots over `2^(D + 110)` is within `∑ |σ_l| / 2^(D + 111)` of `∑ (σ_l / 2^D) c_l`. -/
theorem abs_sum_sub_convRow_le {L D : ℕ} (σ : ℕ → ℤ) (ρ : ℕ → ℤ) (c : ℕ → ℝ)
    (hρ : ∀ l < L, |(ρ l : ℝ) - 2 ^ 110 * c l| ≤ 1 / 2) :
    |∑ l ∈ range L, (σ l : ℝ) / 2 ^ D * c l -
        ((∑ l ∈ range L, σ l * ρ l : ℤ) : ℝ) / 2 ^ (D + 110)| ≤
      (∑ l ∈ range L, |(σ l : ℝ)|) / 2 ^ (D + 111) := by
  push_cast
  rw [sum_div, sum_div, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l hl ↦ ?_)
  have e : (σ l : ℝ) / 2 ^ D * c l - (σ l : ℝ) * (ρ l : ℝ) / 2 ^ (D + 110) =
      -((σ l : ℝ) / 2 ^ (D + 110) * ((ρ l : ℝ) - 2 ^ 110 * c l)) := by
    rw [pow_add]; field_simp; ring
  rw [e, abs_neg, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (D + 110))]
  calc |(σ l : ℝ)| / 2 ^ (D + 110) * |(ρ l : ℝ) - 2 ^ 110 * c l| ≤
        |(σ l : ℝ)| / 2 ^ (D + 110) * (1 / 2) :=
        mul_le_mul_of_nonneg_left (hρ l (mem_range.mp hl)) (by positivity)
    _ = |(σ l : ℝ)| / 2 ^ (D + 111) := by rw [show D + 111 = D + 110 + 1 by ring, pow_succ]; ring

/-- **The weighted conversion sums.** For data `c m l = σ m l / (λ_l 2^D)` and rounded rows within
`1/2` of `2^110 a l k / λ_l`, the weighted sum `∑_m w m ∑_l c m l a l k` is within
`∑_m |w m| ∑_l |σ m l| / 2^(D + 111)` of the weighted integer sums over `2^(D + 110)`. -/
theorem abs_weighted_sub_le {n D : ℕ} (c : Fin n → Fin L → ℝ) (σ : ℕ → ℕ → ℤ) (lam : ℕ → ℝ)
    (hlam : ∀ l, lam l ≠ 0) (hc : ∀ (m : Fin n) (l : Fin L), c m l = (σ m l : ℝ) / (lam l * 2 ^ D))
    (ρ : ℕ → ℤ) (a : ℕ → ℝ) (hρ : ∀ l < L, |(ρ l : ℝ) - 2 ^ 110 * a l / lam l| ≤ 1 / 2)
    (w : ℕ → ℝ) :
    |∑ m : Fin n, w m * ∑ l : Fin L, c m l * a l -
        (∑ m ∈ range n, w m * ((∑ l ∈ range L, σ m l * ρ l : ℤ) : ℝ)) / 2 ^ (D + 110)| ≤
      (∑ m ∈ range n, |w m| * ∑ l ∈ range L, |(σ m l : ℝ)|) / 2 ^ (D + 111) := by
  rw [← Fin.sum_univ_eq_sum_range (fun m ↦ w m * ((∑ l ∈ range L, σ m l * ρ l : ℤ) : ℝ)),
    ← Fin.sum_univ_eq_sum_range (fun m ↦ |w m| * ∑ l ∈ range L, |(σ m l : ℝ)|), sum_div,
    sum_div, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ ↦ ?_)
  have hm := abs_sum_sub_convRow_le (L := L) (D := D) (σ m) ρ (fun l ↦ a l / lam l)
    (fun l hl ↦ by rw [mul_div_assoc']; exact hρ l hl)
  have e : ∑ l : Fin L, c m l * a l = ∑ l ∈ range L, (σ m l : ℝ) / 2 ^ D * (a l / lam l) := by
    rw [← Fin.sum_univ_eq_sum_range (fun l ↦ (σ m l : ℝ) / 2 ^ D * (a l / lam l))]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [hc m l]
    have := hlam l
    field_simp
  rw [e, show w m * ∑ l ∈ range L, (σ m l : ℝ) / 2 ^ D * (a l / lam l) -
      w m * ((∑ l ∈ range L, σ m l * ρ l : ℤ) : ℝ) / 2 ^ (D + 110) =
    w m * (∑ l ∈ range L, (σ m l : ℝ) / 2 ^ D * (a l / lam l) -
      ((∑ l ∈ range L, σ m l * ρ l : ℤ) : ℝ) / 2 ^ (D + 110)) by ring, abs_mul,
    mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)

/-- The quotient weight of mode `m` is at most `16m + 16`. -/
theorem quotWeight_le (K m : ℕ) : quotWeight K m ≤ 16 * m + 16 := by
  unfold quotWeight
  have : ∑ i ∈ range (m + 1), sqWeight (2 * i + 1) K ≤ ∑ _i ∈ range (m + 1), 4 :=
    sum_le_sum fun i _ ↦ sqWeight_le _ _
  simp only [sum_const, card_range, smul_eq_mul] at this
  omega

/-- The weighted absolute row sums of a data array are at most `C₀ / 2` with weights up to
`16 m + 16` scaled by `1/8`. -/
theorem sum_weight_abs_le {n L w₁ C₀ : ℕ} (rows : ℕ → ℕ) (h : rowsWeightedSum n L w₁ rows ≤ C₀)
    (w : ℕ → ℝ) (hw0 : ∀ m, 0 ≤ w m) (hw : ∀ m, w m ≤ 16 * m + 16) :
    ∑ m ∈ range n, |w m| * ∑ l ∈ range L, |((signedSlot w₁ l (rows m) : ℤ) : ℝ)| ≤ 8 * C₀ := by
  have hc := cast_rowsWeightedSum n L w₁ rows
  have hr : ((rowsWeightedSum n L w₁ rows : ℕ) : ℝ) ≤ C₀ := by exact_mod_cast h
  have hc' : ((rowsWeightedSum n L w₁ rows : ℕ) : ℝ) = ∑ m ∈ range n, (2 * m + 2 : ℝ) *
      ∑ l ∈ range L, |((signedSlot w₁ l (rows m) : ℤ) : ℝ)| := by
    have := congrArg (fun x : ℤ ↦ (x : ℝ)) hc
    push_cast at this
    exact this
  calc ∑ m ∈ range n, |w m| * ∑ l ∈ range L, |((signedSlot w₁ l (rows m) : ℤ) : ℝ)| ≤
        ∑ m ∈ range n, 8 * ((2 * m + 2 : ℝ) *
          ∑ l ∈ range L, |((signedSlot w₁ l (rows m) : ℤ) : ℝ)|) :=
        sum_le_sum fun m _ ↦ by
          rw [abs_of_nonneg (hw0 m)]
          have := hw m
          have h0 : 0 ≤ ∑ l ∈ range L, |((signedSlot w₁ l (rows m) : ℤ) : ℝ)| :=
            sum_nonneg fun _ _ ↦ abs_nonneg _
          nlinarith
    _ = 8 * ((rowsWeightedSum n L w₁ rows : ℕ) : ℝ) := by rw [hc', mul_sum]
    _ ≤ 8 * C₀ := by linarith

/-! ### The moment rows of a field -/

/-- Rounded conversion rows in `L + 1` slots of width `W` bounded by `r`: `ρ0 l` within `1/2` of
`2^110 κ_{lk} / 2^(4L)` and `ρ2 l` within `1/2` of `2^110 2k κ_{lk} / (λ_l 2^(4L))`. -/
structure ConvRowsSound (L W r : ℕ) (ρ0 ρ2 : ℕ → ℕ) : Prop where
  /-- Each row ρ0 l with l < L fits in L + 1 slots of width W. -/
  lt0 : ∀ l < L, ρ0 l < 2 ^ (W * (L + 1))
  /-- Each row ρ2 l with l < L fits in L + 1 slots of width W. -/
  lt2 : ∀ l < L, ρ2 l < 2 ^ (W * (L + 1))
  /-- For l < L and k ≤ L, the signed numerator in slot k of ρ0 l has magnitude at most r. -/
  le0 : ∀ l < L, ∀ k < L + 1, (signedSlot W k (ρ0 l)).natAbs ≤ r
  /-- For l < L and k ≤ L, the signed numerator in slot k of ρ2 l has magnitude at most r. -/
  le2 : ∀ l < L, ∀ k < L + 1, (signedSlot W k (ρ2 l)).natAbs ≤ r
  /-- For l < L and k ≤ L, the decoded ρ0 numerator approximates 2^110 * convCoeff L l k within
  1/2. -/
  err0 : ∀ l < L, ∀ k < L + 1,
    |(signedSlot W k (ρ0 l) : ℝ) - 2 ^ 110 * convCoeff L l k / (angularScale 0 l : ℝ)| ≤ 1 / 2
  /-- For l < L and k ≤ L, the decoded ρ2 numerator approximates 2^110 times convCoeff L l k *
  (2*k) / (4*(2*l+2)*(2*l+3)) within 1/2. -/
  err2 : ∀ l < L, ∀ k < L + 1, |(signedSlot W k (ρ2 l) : ℝ) -
    2 ^ 110 * (convCoeff L l k * (2 * k)) / (angularScale 2 l : ℝ)| ≤ 1 / 2

section Bases

variable {n D w₁ d W r C₀ : ℕ} (c : Fin n → Fin L → ℝ) (κ : ℕ) (rows : ℕ → ℕ)
  (hc : ∀ (m : Fin n) (l : Fin L),
    c m l = (signedSlot w₁ l (rows m) : ℝ) / (angularScale κ l * 2 ^ D))
  (hrowsb : ∀ m < n, ∀ l < L, (signedSlot w₁ l (rows m)).natAbs ≤ d)
  (hW : rowsWeightedSum n L w₁ rows ≤ C₀) (ρ : ℕ → ℕ) (a : ℕ → ℕ → ℝ)
  (hρlt : ∀ l < L, ρ l < 2 ^ (W * (L + 1)))
  (hρle : ∀ l < L, ∀ k < L + 1, (signedSlot W k (ρ l)).natAbs ≤ r)
  (hρerr : ∀ l < L, ∀ k < L + 1,
    |(signedSlot W k (ρ l) : ℝ) - 2 ^ 110 * a l k / (angularScale κ l : ℝ)| ≤ 1 / 2)
  (hfitX : 2 * L * d * r < 2 ^ W)
include hc hrowsb hW hρlt hρle hρerr hfitX

omit hc hW hρerr in
private theorem convRow_slot_eq {m : ℕ} (hm : m < n) {k : ℕ} (hk : k < L + 1) :
    signedSlot W k (convRow W (L + 1) L w₁ ρ (rows m)) =
      ∑ l ∈ range L, signedSlot w₁ l (rows m) * signedSlot W k (ρ l) ∧
    (signedSlot W k (convRow W (L + 1) L w₁ ρ (rows m))).natAbs ≤ L * d * r :=
  signedSlot_convRow hρlt (fun l hl k hk ↦ hρle l hl k hk) (fun l hl ↦ hrowsb m hm l hl)
    hfitX hk

private theorem abs_base_sub_le (w : ℕ → ℕ) (hw : ∀ m, w m ≤ 16 * m + 16) {k : ℕ}
    (hk : k < L + 1) (S : ℤ)
    (hS : (S : ℝ) = ∑ m ∈ range n, (w m : ℝ) *
      (signedSlot W k (convRow W (L + 1) L w₁ ρ (rows m)) : ℝ)) :
    |∑ m : Fin n, (w m : ℝ) * ∑ l : Fin L, c m l * a l k - (S : ℝ) / 2 ^ (D + 110)| ≤
      8 * C₀ / 2 ^ (D + 111) := by
  have hlam : ∀ l, (angularScale κ l : ℝ) ≠ 0 := fun l ↦ by
    have : 0 < angularScale κ l := by
      unfold angularScale; cases (Nat.beq κ 2 || Nat.beq κ 3) <;> simp
    positivity
  have hmain := abs_weighted_sub_le c (fun m l ↦ signedSlot w₁ l (rows m))
    (fun l ↦ (angularScale κ l : ℝ)) hlam hc (fun l ↦ signedSlot W k (ρ l)) (fun l ↦ a l k)
    (fun l hl ↦ hρerr l hl k hk) (fun m ↦ (w m : ℝ))
  have hS' : (S : ℝ) = ∑ m ∈ range n, (w m : ℝ) *
      ((∑ l ∈ range L, signedSlot w₁ l (rows m) * signedSlot W k (ρ l) : ℤ) : ℝ) := by
    rw [hS]
    refine sum_congr rfl fun m hm ↦ ?_
    rw [(convRow_slot_eq rows hrowsb ρ hρlt hρle hfitX (mem_range.mp hm)
      hk).1]
  rw [hS']
  refine hmain.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  exact sum_weight_abs_le rows hW (fun m ↦ (w m : ℝ)) (fun _ ↦ Nat.cast_nonneg _)
    (fun m ↦ by exact_mod_cast hw m)

/-- The radial-weight base against its kernel row. -/
theorem abs_radialBase_sub_le (hWpos : 0 < W) (i : ℕ)
    (hfitR : 2 * (4 * (16 * (i + 4) * (L * d * r))) < 2 ^ W)
    {k : ℕ} (hk : k < L + 1) :
    |∑ m : Fin n, (radialWeight (2 * i + 1) m : ℝ) * ∑ l : Fin L, c m l * a l k -
        (signedSlot W k (radialRow W (L + 1) n
          (rowTable n fun m ↦ convRow W (L + 1) L w₁ ρ (rows m)) i) : ℝ) / 2 ^ (D + 110)| ≤
      8 * C₀ / 2 ^ (D + 111) ∧
    (signedSlot W k (radialRow W (L + 1) n
      (rowTable n fun m ↦ convRow W (L + 1) L w₁ ρ (rows m)) i)).natAbs ≤
        4 * (16 * (i + 4) * (L * d * r)) := by
  have hR := signedSlot_radialRow (X := rowTable n fun m ↦ convRow W (L + 1) L w₁ ρ (rows m))
    hWpos (fun m hm ↦ by
      rw [rowTable_of_lt _ hm]; exact convRow_lt W (L + 1) L w₁ ρ (rows m))
    (fun m hm k hk ↦ by
      rw [rowTable_of_lt _ hm]; exact (convRow_slot_eq rows hrowsb ρ hρlt hρle hfitX hm hk).2)
    i hfitR hk
  refine ⟨abs_base_sub_le c κ rows hc hrowsb hW ρ a hρlt hρle hρerr hfitX _
    (radialWeight_le _) hk _ ?_, hR.2⟩
  rw [hR.1]
  exact sum_congr rfl fun m hm ↦ by rw [rowTable_of_lt _ (mem_range.mp hm)]

/-- The quotient-weight base against its kernel row. -/
theorem abs_quotBase_sub_le (hWpos : 0 < W) (i : ℕ)
    (hfitQ : 2 * (3 * (16 * (n * (L * d * r)))) < 2 ^ W)
    {k : ℕ} (hk : k < L + 1) :
    |∑ m : Fin n, (quotWeight (2 * i + 1) m : ℝ) * ∑ l : Fin L, c m l * a l k -
        (signedSlot W k (quotRow W (L + 1) (fun j ↦ sufRow W (L + 1) n
          (rowTable n fun m ↦ convRow W (L + 1) L w₁ ρ (rows m)) (n - j)) i) : ℝ) /
            2 ^ (D + 110)| ≤
      8 * C₀ / 2 ^ (D + 111) ∧
    (signedSlot W k (quotRow W (L + 1) (fun j ↦ sufRow W (L + 1) n
      (rowTable n fun m ↦ convRow W (L + 1) L w₁ ρ (rows m)) (n - j)) i)).natAbs ≤
        3 * (16 * (n * (L * d * r))) := by
  have hQ := signedSlot_quotRow (X := rowTable n fun m ↦ convRow W (L + 1) L w₁ ρ (rows m))
    hWpos (fun m hm ↦ by
      rw [rowTable_of_lt _ hm]; exact convRow_lt W (L + 1) L w₁ ρ (rows m))
    (fun m hm k hk ↦ by
      rw [rowTable_of_lt _ hm]; exact (convRow_slot_eq rows hrowsb ρ hρlt hρle hfitX hm hk).2)
    i hfitQ hk
  refine ⟨abs_base_sub_le c κ rows hc hrowsb hW ρ a hρlt hρle hρerr hfitX _
    (quotWeight_le _) hk _ ?_, hQ.2⟩
  rw [hQ.1]
  exact sum_congr rfl fun m hm ↦ by rw [rowTable_of_lt _ (mem_range.mp hm)]

end Bases

/-! ### Odd frequencies -/

/-- Radial weights vanish at even β frequencies. -/
theorem radialWeight_even (i m : ℕ) : radialWeight (2 * i) m = 0 := by
  unfold radialWeight
  rw [sqWeight_even _ _ (by omega), sqWeight_even _ _ (by omega), mul_zero, mul_zero, add_zero]

/-- Quotient weights vanish at even β frequencies. -/
theorem quotWeight_even (i m : ℕ) : quotWeight (2 * i) m = 0 := by
  unfold quotWeight
  rw [sum_eq_zero fun j _ ↦ sqWeight_even _ _ (by omega), mul_zero]

/-! ### The entries from the radial and polar arrays -/

/-- `|∑ c_j (x_j - B)|` for slots `x_j` of width `W` with bias `B`. -/
def xAbs (W : ℕ) (c : ℕ × ℕ × ℕ × ℕ) (x0 x1 x2 x3 : ℕ) : ℕ :=
  biasedAbs ((c.1 + c.2.1 + c.2.2.1 + c.2.2.2) * slotBias W)
    (c.1 * x0 + c.2.1 * x1 + c.2.2.1 * x2 + c.2.2.2 * x3)

/-- The integer absolute-value program equals the absolute value of the four-term weighted
combination after subtracting each slot bias. -/
theorem cast_xAbs (W : ℕ) (c : ℕ × ℕ × ℕ × ℕ) (x0 x1 x2 x3 : ℕ) :
    (xAbs W c x0 x1 x2 x3 : ℝ) = |(c.1 : ℝ) * ((x0 : ℝ) - slotBias W) +
      c.2.1 * ((x1 : ℝ) - slotBias W) + c.2.2.1 * ((x2 : ℝ) - slotBias W) +
        c.2.2.2 * ((x3 : ℝ) - slotBias W)| := by
  have h := cast_biasedAbs ((c.1 + c.2.1 + c.2.2.1 + c.2.2.2) * slotBias W)
    (c.1 * x0 + c.2.1 * x1 + c.2.2.1 * x2 + c.2.2.2 * x3)
  have h' := congrArg (fun x : ℤ ↦ (x : ℝ)) h
  push_cast at h'
  unfold xAbs
  rw [h']
  congr 1
  ring

section XEntries

variable (W L M w₁ : ℕ) (ρ0 ρ2 rad pol : ℕ → ℕ)

/-- The radial-weight row of the radial array at `2 i + 1`. -/
def xRowR0 (i : ℕ) : ℕ :=
  radialRow W (L + 1) M (rowTable M fun m ↦ convRow W (L + 1) L w₁ ρ0 (rad m)) i

/-- The quotient-weight row of the radial array at `2 i + 1`. -/
def xRowQ0 (i : ℕ) : ℕ :=
  quotRow W (L + 1) (fun j ↦ sufRow W (L + 1) M
    (rowTable M fun m ↦ convRow W (L + 1) L w₁ ρ0 (rad m)) (M - j)) i

/-- The radial-weight row of the polar array at `2 i + 1`. -/
def xRowR2 (i : ℕ) : ℕ :=
  radialRow W (L + 1) (M + 1) (rowTable (M + 1) fun m ↦ convRow W (L + 1) L w₁ ρ2 (pol m)) i

/-- The quotient-weight row of the polar array at `2 i + 1`. -/
def xRowQ2 (i : ℕ) : ℕ :=
  quotRow W (L + 1) (fun j ↦ sufRow W (L + 1) (M + 1)
    (rowTable (M + 1) fun m ↦ convRow W (L + 1) L w₁ ρ2 (pol m)) (M + 1 - j)) i

/-- `∑_k |entry| (2k)^b` at `2 i + 1` for the coefficients `cf k`. -/
def xInner (cf : ℕ → ℕ × ℕ × ℕ × ℕ) (i b : ℕ) : ℕ :=
  natSum (L + 1) fun k ↦ Nat.mul (xAbs W (cf k) (slot W k (xRowR0 W L M w₁ ρ0 rad i))
    (slot W k (xRowQ0 W L M w₁ ρ0 rad i)) (slot W k (xRowR2 W L M w₁ ρ2 pol i))
    (slot W k (xRowQ2 W L M w₁ ρ2 pol i))) ((2 * k) ^ b)

/-- The moment sum `∑_i (2i+1)^a ∑_k |entry| (2k)^b`. -/
def xMomentSum (cf : ℕ → ℕ × ℕ × ℕ × ℕ) (a b : ℕ) : ℕ :=
  natSum (M + 3) fun i ↦ Nat.mul ((2 * i + 1) ^ a) (xInner W L M w₁ ρ0 ρ2 rad pol cf i b)

end XEntries

/-- The weight sum `∑_{i < n} ∑_{k < q} (2i+1)^a (f k)^b`, as a product. -/
def momentWeightSum (n q : ℕ) (f : ℕ → ℕ) (a b : ℕ) : ℕ :=
  natSum n (fun i ↦ (2 * i + 1) ^ a) * natSum q fun k ↦ f k ^ b

section SEntries

variable (L M w₁ : ℕ) (sw : ℕ → ℕ)

/-- The radial-weight row of the swirl array at `2 i + 1`. -/
def sRowR (i : ℕ) : ℕ := radialRow w₁ L M (rowTable M sw) i

/-- The quotient-weight row of the swirl array at `2 i + 1`. -/
def sRowQ (i : ℕ) : ℕ := quotRow w₁ L (fun j ↦ sufRow w₁ L M (rowTable M sw) (M - j)) i

/-- `∑_l |slot l| wt l (2l+1)^b` of the row `row i`. -/
def sInner (row : ℕ → ℕ) (wt : ℕ → ℕ) (i b : ℕ) : ℕ :=
  natSum L fun l ↦ Nat.mul (Nat.mul (biasedAbs (slotBias w₁) (slot w₁ l (row i))) (wt l))
    ((2 * l + 1) ^ b)

/-- The moment sum `∑_i (2i+1)^a ∑_l |slot l| wt l (2l+1)^b`. -/
def sMomentSum (row : ℕ → ℕ) (wt : ℕ → ℕ) (a b : ℕ) : ℕ :=
  natSum (M + 3) fun i ↦ Nat.mul ((2 * i + 1) ^ a) (sInner L w₁ row wt i b)

end SEntries

/-- The `β` orders `1, 2, 0, 0, 0` of the packed moments `o < 5`. -/
def packedOrdA (o : ℕ) : ℕ := [1, 2, 0, 0, 0].getD o 0

/-- The `β` orders `1, 2, 0, 0` of the four moments. -/
def gradMomA (o : ℕ) : ℕ := [1, 2, 0, 0].getD o 0

/-- The `θ` orders `0, 0, 1, 2` of the four moments. -/
def gradMomB (o : ℕ) : ℕ := [0, 0, 1, 2].getD o 0

/-- The coefficients of the entries `(0,0), (0,1), (1,0), (1,1), (2,2)` from the radial and
polar moments. -/
def xCoef (e k : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  cond (Nat.beq e 0) (1, 0, 0, 0) <| cond (Nat.beq e 1) (0, 2 * k, 0, 1) <|
    cond (Nat.beq e 2) (0, 0, 1, 0) <| cond (Nat.beq e 3) (0, 1, 0, 2 * k) (1, 1, 0, 2 * k)

/-- The four gradient-combination coefficients sum to at most `2L + 2` for angular indices through
`L`. -/
theorem xCoef_sum_le (e k : ℕ) (hk : k ≤ L) :
    (xCoef e k).1 + (xCoef e k).2.1 + (xCoef e k).2.2.1 + (xCoef e k).2.2.2 ≤ 2 * L + 2 := by
  unfold xCoef
  rcases Nat.lt_or_ge e 5 with he | he
  · interval_cases e <;> simp <;> omega
  · have h0 : Nat.beq e 0 = false := by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; omega
    have h1 : Nat.beq e 1 = false := by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; omega
    have h2 : Nat.beq e 2 = false := by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; omega
    have h3 : Nat.beq e 3 = false := by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; omega
    simp only [h0, h1, h2, h3, Bool.cond_false]
    omega

/-! ### Packed accumulation of the three `θ` orders -/

/-- `1 + f 2^300 + f² 2^600`: one product accumulates the orders `0, 1, 2` in `θ`. -/
def triplePow (f : ℕ) : ℕ := 1 + f * 2 ^ 300 + f * f * 2 ^ 600

set_option exponentiation.threshold 700 in
/-- Summing triple-packed moment contributions separates the constant, linear and squared frequency
sums at offsets 0, 300 and 600. -/
theorem natSum_mul_triplePow (n : ℕ) (x f : ℕ → ℕ) :
    natSum n (fun k ↦ x k * triplePow (f k)) = natSum n x +
      natSum n (fun k ↦ x k * f k) * 2 ^ 300 + natSum n (fun k ↦ x k * f k ^ 2) * 2 ^ 600 := by
  simp only [natSum_eq_sum, triplePow, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun k _ ↦ by ring

/-- The moments of orders `(1,0), (2,0), (0,1), (0,2), (0,0)` (`o = 0, …, 4`) from the packed
inner sums `T i`. -/
def packedMoment (n : ℕ) (T : ℕ → ℕ) (o : ℕ) : ℕ :=
  cond (Nat.beq o 0) (natSum n fun i ↦ (2 * i + 1) * (T i % 2 ^ 300)) <|
  cond (Nat.beq o 1) (natSum n fun i ↦ (2 * i + 1) ^ 2 * (T i % 2 ^ 300)) <|
  cond (Nat.beq o 2) (natSum n fun i ↦ T i / 2 ^ 300 % 2 ^ 300) <|
  cond (Nat.beq o 3) (natSum n fun i ↦ T i / 2 ^ 600) (natSum n fun i ↦ T i % 2 ^ 300)

set_option exponentiation.threshold 700 in
/-- Decoding three 300-bit blocks recovers all five selected moment sums when the two lower blocks
fit. -/
theorem packedMoment_eq {n : ℕ} {T A B C : ℕ → ℕ}
    (hT : ∀ i < n, T i = A i + B i * 2 ^ 300 + C i * 2 ^ 600) (hA : ∀ i < n, A i < 2 ^ 300)
    (hB : ∀ i < n, B i < 2 ^ 300) :
    packedMoment n T 0 = natSum n (fun i ↦ (2 * i + 1) * A i) ∧
    packedMoment n T 1 = natSum n (fun i ↦ (2 * i + 1) ^ 2 * A i) ∧
    packedMoment n T 2 = natSum n B ∧ packedMoment n T 3 = natSum n C ∧
    packedMoment n T 4 = natSum n A := by
  have h0 : ∀ i < n, T i % 2 ^ 300 = A i := fun i hi ↦ by
    rw [hT i hi, show A i + B i * 2 ^ 300 + C i * 2 ^ 600 =
      A i + 2 ^ 300 * (B i + C i * 2 ^ 300) by ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (hA i hi)]
  have h1 : ∀ i < n, T i / 2 ^ 300 = B i + C i * 2 ^ 300 := fun i hi ↦ by
    rw [hT i hi, show A i + B i * 2 ^ 300 + C i * 2 ^ 600 =
      A i + 2 ^ 300 * (B i + C i * 2 ^ 300) by ring, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (hA i hi), zero_add]
  have h2 : ∀ i < n, T i / 2 ^ 300 % 2 ^ 300 = B i := fun i hi ↦ by
    rw [h1 i hi, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hB i hi)]
  have h3 : ∀ i < n, T i / 2 ^ 600 = C i := fun i hi ↦ by
    rw [show (2 : ℕ) ^ 600 = 2 ^ 300 * 2 ^ 300 by rw [← pow_add], ← Nat.div_div_eq_div_mul,
      h1 i hi, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (hB i hi), zero_add]
  have hs : ∀ (f g : ℕ → ℕ), (∀ i < n, f i = g i) → natSum n f = natSum n g := fun f g h ↦ by
    simp only [natSum_eq_sum]; exact sum_congr rfl fun i hi ↦ h i (mem_range.mp hi)
  refine ⟨hs _ _ fun i hi ↦ by rw [h0 i hi], hs _ _ fun i hi ↦ by rw [h0 i hi],
    hs _ _ fun i hi ↦ h2 i hi, hs _ _ fun i hi ↦ h3 i hi, hs _ _ fun i hi ↦ h0 i hi⟩

/-- The magnitude of an integer represented relative to bias `β` is at most `β + x`. -/
theorem biasedAbs_le_add (β x : ℕ) : biasedAbs β x ≤ β + x := by
  unfold biasedAbs; rw [Nat.sub_eq, Nat.sub_eq, Nat.add_eq]; omega

/-- The entry `|c · (x - B)|` for the coefficients `xCoef e k`, with the vanishing coefficients
left out. -/
def xAbsFast (W e k x0 x1 x2 x3 : ℕ) : ℕ :=
  cond (Nat.beq e 0) (biasedAbs (slotBias W) x0) <|
  cond (Nat.beq e 1) (biasedAbs ((2 * k + 1) * slotBias W) (2 * k * x1 + x3)) <|
  cond (Nat.beq e 2) (biasedAbs (slotBias W) x2) <|
  cond (Nat.beq e 3) (biasedAbs ((2 * k + 1) * slotBias W) (x1 + 2 * k * x3))
    (biasedAbs ((2 * k + 2) * slotBias W) (x0 + x1 + 2 * k * x3))

/-- The specialized gradient absolute-value program equals the four-coefficient specification. -/
theorem xAbsFast_eq (W e k x0 x1 x2 x3 : ℕ) :
    xAbsFast W e k x0 x1 x2 x3 = xAbs W (xCoef e k) x0 x1 x2 x3 := by
  rcases Nat.lt_or_ge e 5 with he | he
  · interval_cases e
    · change biasedAbs (slotBias W) x0 =
        biasedAbs ((1 + 0 + 0 + 0) * slotBias W) (1 * x0 + 0 * x1 + 0 * x2 + 0 * x3)
      congr 1 <;> ring
    · change biasedAbs ((2 * k + 1) * slotBias W) (2 * k * x1 + x3) =
        biasedAbs ((0 + 2 * k + 0 + 1) * slotBias W) (0 * x0 + 2 * k * x1 + 0 * x2 + 1 * x3)
      congr 1 <;> ring
    · change biasedAbs (slotBias W) x2 =
        biasedAbs ((0 + 0 + 1 + 0) * slotBias W) (0 * x0 + 0 * x1 + 1 * x2 + 0 * x3)
      congr 1 <;> ring
    · change biasedAbs ((2 * k + 1) * slotBias W) (x1 + 2 * k * x3) =
        biasedAbs ((0 + 1 + 0 + 2 * k) * slotBias W) (0 * x0 + 1 * x1 + 0 * x2 + 2 * k * x3)
      congr 1 <;> ring
    · change biasedAbs ((2 * k + 2) * slotBias W) (x0 + x1 + 2 * k * x3) =
        biasedAbs ((1 + 1 + 0 + 2 * k) * slotBias W) (1 * x0 + 1 * x1 + 0 * x2 + 2 * k * x3)
      congr 1 <;> ring
  · unfold xAbsFast xAbs xCoef
    have h0 : Nat.beq e 0 = false := by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; omega
    have h1 : Nat.beq e 1 = false := by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; omega
    have h2 : Nat.beq e 2 = false := by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; omega
    have h3 : Nat.beq e 3 = false := by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; omega
    simp only [h0, h1, h2, h3, Bool.cond_false]
    congr 1 <;> ring

/-- Four width-bounded input words give an absolute-value bound proportional to the sum of their
coefficients. -/
theorem xAbs_le (W : ℕ) (c : ℕ × ℕ × ℕ × ℕ) {x0 x1 x2 x3 : ℕ} (h0 : x0 < 2 ^ W)
    (h1 : x1 < 2 ^ W) (h2 : x2 < 2 ^ W) (h3 : x3 < 2 ^ W) :
    xAbs W c x0 x1 x2 x3 ≤ (c.1 + c.2.1 + c.2.2.1 + c.2.2.2) * 2 ^ (W + 1) := by
  unfold xAbs
  refine (biasedAbs_le_add _ _).trans ?_
  have hb := slotBias_lt W
  have e1 : c.1 * x0 ≤ c.1 * 2 ^ W := Nat.mul_le_mul_left _ h0.le
  have e2 : c.2.1 * x1 ≤ c.2.1 * 2 ^ W := Nat.mul_le_mul_left _ h1.le
  have e3 : c.2.2.1 * x2 ≤ c.2.2.1 * 2 ^ W := Nat.mul_le_mul_left _ h2.le
  have e4 : c.2.2.2 * x3 ≤ c.2.2.2 * 2 ^ W := Nat.mul_le_mul_left _ h3.le
  have e5 : (c.1 + c.2.1 + c.2.2.1 + c.2.2.2) * slotBias W ≤
      (c.1 + c.2.1 + c.2.2.1 + c.2.2.2) * 2 ^ W := Nat.mul_le_mul_left _ hb.le
  rw [pow_succ]
  nlinarith

/-- The biased suffix sums `∑_{k ≤ l < L} x l`. -/
def sufSum (L : ℕ) (x : ℕ → ℕ) (k : ℕ) : ℕ := natSum (L - k) fun d ↦ x (k + d)

/-- `|T_k + T_{k+1}|` for `T_k = ∑_{k ≤ l < L} (x l - B)`, `k < L`. -/
def shiftAbs (L B : ℕ) (x : ℕ → ℕ) (k : ℕ) : ℕ :=
  biasedAbs ((2 * (L - k) - 1) * B) (sufSum L x k + sufSum L x (k + 1))

/-- After `j` steps from `k = L` down: the suffix sum `sufSum L x (L - j)` and the packed sum of
`shiftAbs L B x k` over `L - j ≤ k < L`. -/
def shiftAcc (L B : ℕ) (x : ℕ → ℕ) (j : ℕ) : ℕ × ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ × ℕ) (0, 0)
    (fun j st ↦ (Nat.add st.1 (x (L - 1 - j)), Nat.add st.2
      (Nat.mul (biasedAbs ((2 * j + 1) * B) (Nat.add (Nat.add st.1 (x (L - 1 - j))) st.1))
        (triplePow (2 * (L - 1 - j) + 1))))) j

/-- One reverse accumulation step updates both the suffix sum and its triple-packed,
odd-frequency-weighted shifted magnitude. -/
theorem shiftAcc_succ (L B : ℕ) (x : ℕ → ℕ) (j : ℕ) :
    shiftAcc L B x (j + 1) = (Nat.add (shiftAcc L B x j).1 (x (L - 1 - j)),
      Nat.add (shiftAcc L B x j).2 (Nat.mul (biasedAbs ((2 * j + 1) * B)
        (Nat.add (Nat.add (shiftAcc L B x j).1 (x (L - 1 - j))) (shiftAcc L B x j).1))
          (triplePow (2 * (L - 1 - j) + 1)))) := rfl

/-- Moving a suffix start back by one adds exactly the newly included entry. -/
theorem sufSum_pred {L : ℕ} (x : ℕ → ℕ) {j : ℕ} (hj : j + 1 ≤ L) :
    sufSum L x (L - (j + 1)) = sufSum L x (L - j) + x (L - 1 - j) := by
  unfold sufSum
  rw [show L - (L - (j + 1)) = j + 1 by omega, show L - (L - j) = j by omega,
    natSum_eq_sum, natSum_eq_sum, sum_range_succ']
  congr 1
  · exact sum_congr rfl fun d _ ↦ congrArg x (by omega)
  · exact congrArg x (by omega)

/-- After `j` reverse steps, the accumulator contains the last `j` entries and their weighted
shifted magnitudes. -/
theorem shiftAcc_spec {L : ℕ} (B : ℕ) (x : ℕ → ℕ) {j : ℕ} (hj : j ≤ L) :
    shiftAcc L B x j = (sufSum L x (L - j), natSum j fun d ↦
      Nat.mul (shiftAbs L B x (L - 1 - d)) (triplePow (2 * (L - 1 - d) + 1))) := by
  induction j with
  | zero => simp [shiftAcc, sufSum, natSum]
  | succ j ih =>
    have hs := sufSum_pred x hj
    have hs' : sufSum L x (L - 1 - j) = sufSum L x (L - j) + x (L - 1 - j) :=
      (congrArg (sufSum L x) (by omega : L - 1 - j = L - (j + 1))).trans hs
    have habs : shiftAbs L B x (L - 1 - j) = biasedAbs ((2 * j + 1) * B)
        (Nat.add (Nat.add (sufSum L x (L - j)) (x (L - 1 - j))) (sufSum L x (L - j))) := by
      unfold shiftAbs
      rw [show L - (L - 1 - j) = j + 1 by omega, show L - 1 - j + 1 = L - j by omega, hs',
        Nat.add_eq, Nat.add_eq, show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
    rw [shiftAcc_succ, ih (by omega), natSum_succ, ← habs]
    simp only [Nat.add_eq, hs]

/-- The packed sums of `|T_k + T_{k+1}|` of the row `row i`. -/
def e12Packed (L w₁ : ℕ) (row : ℕ → ℕ) (i : ℕ) : ℕ :=
  (shiftAcc L (slotBias w₁) (fun l ↦ slot w₁ l (row i)) L).2

/-- The moment sum of the entry `(1, 2)`. -/
def e12MomentSum (L M w₁ : ℕ) (row : ℕ → ℕ) (a b : ℕ) : ℕ :=
  natSum (M + 3) fun i ↦ Nat.mul ((2 * i + 1) ^ a) (natSum L fun k ↦
    Nat.mul (shiftAbs L (slotBias w₁) (fun l ↦ slot w₁ l (row i)) k) ((2 * k + 1) ^ b))

section Check

variable (W L M w₁ D C₀ : ℕ) (ρ0 ρ2 rad pol sw : ℕ → ℕ)

/-- The packed inner sums of the entry `e` at `2 i + 1`. -/
def xPacked (e i : ℕ) : ℕ :=
  natSum (L + 1) fun k ↦ Nat.mul (xAbsFast W e k (slot W k (xRowR0 W L M w₁ ρ0 rad i))
    (slot W k (xRowQ0 W L M w₁ ρ0 rad i)) (slot W k (xRowR2 W L M w₁ ρ2 pol i))
    (slot W k (xRowQ2 W L M w₁ ρ2 pol i))) (triplePow (2 * k))

/-- The packed inner sums of the swirl row `row i` with weights `wt`. -/
def sPacked (row : ℕ → ℕ) (wt : ℕ → ℕ) (i : ℕ) : ℕ :=
  natSum L fun l ↦ Nat.mul (Nat.mul (biasedAbs (slotBias w₁) (slot w₁ l (row i))) (wt l))
    (triplePow (2 * l + 1))

/-- The check of the moment `o` of the entry `e` of the radial and polar arrays against `q`. -/
def xCheck (e q o : ℕ) : Bool :=
  Nat.ble ((packedMoment (M + 3) (xPacked W L M w₁ ρ0 ρ2 rad pol e) o +
      4 * (2 * L + 2) * C₀ * momentWeightSum (M + 3) (L + 1) (fun k ↦ 2 * k) (gradMomA o)
        (gradMomB o)) * 2 ^ 30) (q * 2 ^ (D + 110))

/-- The check of the moment `o` of an entry of the swirl array against `q`. -/
def sCheck (useQ : Bool) (wt : ℕ → ℕ) (q o : ℕ) : Bool :=
  Nat.ble (packedMoment (M + 3) (sPacked L w₁
    (fun i ↦ cond useQ (sRowQ L M w₁ sw i) (sRowR L M w₁ sw i)) wt) o * 2 ^ 30) (q * 2 ^ D)

/-- The check of the moment `o` of the entry `(1, 2)` against `q`. -/
def oneTwoCheck (q o : ℕ) : Bool :=
  Nat.ble (packedMoment (M + 3) (e12Packed L w₁ (fun i ↦ sRowQ L M w₁ sw i)) o * 2 ^ 30)
    (q * 2 ^ D)

/-- **The moment checks of a field from the radial and polar arrays**: the moments `o < 4` of
the entries `(0,0), (0,1), (1,0), (1,1), (2,2)` against `qs (4 (3 p + q) + o)` over `2^30`. -/
def gradMomentCheckX (qs : ℕ → ℕ) : Bool :=
  natAll 4 fun o ↦
    xCheck W L M w₁ D C₀ ρ0 ρ2 rad pol 0 (qs (4 * (3 * 0 + 0) + o)) o &&
    xCheck W L M w₁ D C₀ ρ0 ρ2 rad pol 1 (qs (4 * (3 * 0 + 1) + o)) o &&
    xCheck W L M w₁ D C₀ ρ0 ρ2 rad pol 2 (qs (4 * (3 * 1 + 0) + o)) o &&
    xCheck W L M w₁ D C₀ ρ0 ρ2 rad pol 3 (qs (4 * (3 * 1 + 1) + o)) o &&
    xCheck W L M w₁ D C₀ ρ0 ρ2 rad pol 4 (qs (4 * (3 * 2 + 2) + o)) o

/-- **The moment checks of a field from the swirl array**: the moments `o < 4` of the entries
`(0,2), (1,2), (2,0), (2,1)` against `qs (4 (3 p + q) + o)` over `2^30`. -/
def gradMomentCheckS (qs : ℕ → ℕ) : Bool :=
  natAll 4 fun o ↦
    sCheck L M w₁ D sw true (fun _ ↦ 1) (qs (4 * (3 * 0 + 2) + o)) o &&
    oneTwoCheck L M w₁ D sw (qs (4 * (3 * 1 + 2) + o)) o &&
    sCheck L M w₁ D sw false (fun _ ↦ 1) (qs (4 * (3 * 2 + 0) + o)) o &&
    sCheck L M w₁ D sw true (fun l ↦ 2 * l + 1) (qs (4 * (3 * 2 + 1) + o)) o

end Check

set_option exponentiation.threshold 700 in
/-- For the first four orders, the packed radial/polar program decodes to `xMomentSum` when its
lower 300-bit blocks fit. -/
theorem packedMoment_xPacked {W L M w₁ : ℕ} {ρ0 ρ2 rad pol : ℕ → ℕ}
    (hW : (L + 1) * (2 * L + 1) * (2 * L + 2) * 2 ^ (W + 1) < 2 ^ 300) {e o : ℕ}
    (ho : o < 4) :
    packedMoment (M + 3) (xPacked W L M w₁ ρ0 ρ2 rad pol e) o =
      xMomentSum W L M w₁ ρ0 ρ2 rad pol (xCoef e) (gradMomA o) (gradMomB o) := by
  set X : ℕ → ℕ → ℕ := fun i k ↦ xAbs W (xCoef e k) (slot W k (xRowR0 W L M w₁ ρ0 rad i))
    (slot W k (xRowQ0 W L M w₁ ρ0 rad i)) (slot W k (xRowR2 W L M w₁ ρ2 pol i))
    (slot W k (xRowQ2 W L M w₁ ρ2 pol i))
  have hXle : ∀ i k, k < L + 1 → X i k ≤ (2 * L + 2) * 2 ^ (W + 1) := fun i k hk ↦
    (xAbs_le W _ (slot_lt _ _ _) (slot_lt _ _ _) (slot_lt _ _ _) (slot_lt _ _ _)).trans
      (Nat.mul_le_mul_right _ (xCoef_sum_le e k (by omega)))
  have hT : ∀ i < M + 3, xPacked W L M w₁ ρ0 ρ2 rad pol e i = natSum (L + 1) (X i) +
      natSum (L + 1) (fun k ↦ X i k * (2 * k)) * 2 ^ 300 +
        natSum (L + 1) (fun k ↦ X i k * (2 * k) ^ 2) * 2 ^ 600 := fun i _ ↦ by
    rw [← natSum_mul_triplePow]
    unfold xPacked
    simp only [Nat.mul_eq, xAbsFast_eq, X]
  have hsum : ∀ (i : ℕ) (f : ℕ → ℕ), (∀ k < L + 1, f k ≤ 2 * L + 1) →
      natSum (L + 1) (fun k ↦ X i k * f k) < 2 ^ 300 := fun i f hf ↦ by
    rw [natSum_eq_sum]
    calc ∑ k ∈ range (L + 1), X i k * f k ≤ ∑ _k ∈ range (L + 1),
          (2 * L + 2) * 2 ^ (W + 1) * (2 * L + 1) :=
          sum_le_sum fun k hk ↦ Nat.mul_le_mul (hXle i k (mem_range.mp hk)) (hf k (mem_range.mp hk))
      _ = (L + 1) * (2 * L + 1) * (2 * L + 2) * 2 ^ (W + 1) := by simp; ring
      _ < 2 ^ 300 := hW
  have hA : ∀ i < M + 3, natSum (L + 1) (X i) < 2 ^ 300 := fun i _ ↦ by
    have := hsum i (fun _ ↦ 1) (fun _ _ ↦ by omega)
    simpa using this
  have hB : ∀ i < M + 3, natSum (L + 1) (fun k ↦ X i k * (2 * k)) < 2 ^ 300 := fun i _ ↦
    hsum i (fun k ↦ 2 * k) (fun k hk ↦ by omega)
  obtain ⟨e0, e1, e2, e3, -⟩ := packedMoment_eq hT hA hB
  unfold xMomentSum xInner
  have hx : ∀ i b, natSum (L + 1) (fun k ↦ Nat.mul (X i k) ((2 * k) ^ b)) =
      natSum (L + 1) (fun k ↦ X i k * (2 * k) ^ b) := fun _ _ ↦ rfl
  interval_cases o
  · rw [e0, show gradMomA 0 = 1 from rfl, show gradMomB 0 = 0 from rfl]
    simp only [Nat.mul_eq, pow_zero, pow_one, mul_one]; rfl
  · rw [e1, show gradMomA 1 = 2 from rfl, show gradMomB 1 = 0 from rfl]
    simp only [Nat.mul_eq, pow_zero, mul_one]; rfl
  · rw [e2, show gradMomA 2 = 0 from rfl, show gradMomB 2 = 1 from rfl]
    simp only [Nat.mul_eq, pow_zero, pow_one, one_mul]; rfl
  · rw [e3, show gradMomA 3 = 0 from rfl, show gradMomB 3 = 2 from rfl]
    simp only [Nat.mul_eq, pow_zero, one_mul]; rfl

set_option exponentiation.threshold 700 in
/-- For the five selected orders, the packed swirl program decodes to `sMomentSum` under the stated
word and angular-weight bounds. -/
theorem packedMoment_sPacked {L M w₁ : ℕ} {row wt : ℕ → ℕ}
    (hw : L * (2 * L + 1) * (2 * L + 1) * 2 ^ w₁ < 2 ^ 300) (hwt : ∀ l < L, wt l ≤ 2 * L + 1)
    {o : ℕ} (ho : o < 5) :
    packedMoment (M + 3) (sPacked L w₁ row wt) o =
      sMomentSum L M w₁ row wt (packedOrdA o) (gradMomB o) := by
  set X : ℕ → ℕ → ℕ := fun i l ↦ biasedAbs (slotBias w₁) (slot w₁ l (row i)) * wt l
  have hXle : ∀ i l, l < L → X i l ≤ 2 ^ w₁ * (2 * L + 1) := fun i l hl ↦ by
    refine Nat.mul_le_mul ?_ (hwt l hl)
    have h1 := slot_lt w₁ l (row i)
    have h2 := slotBias_lt w₁
    unfold biasedAbs; rw [Nat.sub_eq, Nat.sub_eq, Nat.add_eq]; omega
  have hT : ∀ i < M + 3, sPacked L w₁ row wt i = natSum L (X i) +
      natSum L (fun l ↦ X i l * (2 * l + 1)) * 2 ^ 300 +
        natSum L (fun l ↦ X i l * (2 * l + 1) ^ 2) * 2 ^ 600 := fun i _ ↦ by
    rw [← natSum_mul_triplePow]
    unfold sPacked
    simp only [Nat.mul_eq, X]
  have hsum : ∀ (i : ℕ) (f : ℕ → ℕ), (∀ l < L, f l ≤ 2 * L + 1) →
      natSum L (fun l ↦ X i l * f l) < 2 ^ 300 := fun i f hf ↦ by
    rw [natSum_eq_sum]
    calc ∑ l ∈ range L, X i l * f l ≤ ∑ _l ∈ range L, 2 ^ w₁ * (2 * L + 1) * (2 * L + 1) :=
          sum_le_sum fun l hl ↦ Nat.mul_le_mul (hXle i l (mem_range.mp hl)) (hf l (mem_range.mp hl))
      _ = L * (2 * L + 1) * (2 * L + 1) * 2 ^ w₁ := by simp; ring
      _ < 2 ^ 300 := hw
  have hA : ∀ i < M + 3, natSum L (X i) < 2 ^ 300 := fun i _ ↦ by
    have := hsum i (fun _ ↦ 1) (fun _ _ ↦ by omega)
    simpa using this
  have hB : ∀ i < M + 3, natSum L (fun l ↦ X i l * (2 * l + 1)) < 2 ^ 300 := fun i _ ↦
    hsum i (fun l ↦ 2 * l + 1) (fun l hl ↦ by omega)
  obtain ⟨e0, e1, e2, e3, e4⟩ := packedMoment_eq hT hA hB
  unfold sMomentSum sInner
  interval_cases o
  · rw [e0, show packedOrdA 0 = 1 from rfl, show gradMomB 0 = 0 from rfl]
    simp only [Nat.mul_eq, pow_zero, pow_one, mul_one]; rfl
  · rw [e1, show packedOrdA 1 = 2 from rfl, show gradMomB 1 = 0 from rfl]
    simp only [Nat.mul_eq, pow_zero, mul_one]; rfl
  · rw [e2, show packedOrdA 2 = 0 from rfl, show gradMomB 2 = 1 from rfl]
    simp only [Nat.mul_eq, pow_zero, pow_one, one_mul]; rfl
  · rw [e3, show packedOrdA 3 = 0 from rfl, show gradMomB 3 = 2 from rfl]
    simp only [Nat.mul_eq, pow_zero, one_mul]; rfl
  · rw [e4, show packedOrdA 4 = 0 from rfl, show gradMomB 4 = 0 from rfl]
    simp only [Nat.mul_eq, pow_zero, one_mul, mul_one]; rfl

/-- A suffix of `L` nonnegative entries bounded by `X` has sum at most `L * X`. -/
theorem sufSum_le {L : ℕ} {x : ℕ → ℕ} {X : ℕ} (hx : ∀ l, x l ≤ X) (k : ℕ) :
    sufSum L x k ≤ L * X := by
  unfold sufSum
  rw [natSum_eq_sum]
  calc ∑ d ∈ range (L - k), x (k + d) ≤ ∑ _d ∈ range (L - k), X := sum_le_sum fun d _ ↦ hx _
    _ = (L - k) * X := by simp
    _ ≤ L * X := Nat.mul_le_mul_right _ (Nat.sub_le _ _)

set_option exponentiation.threshold 700 in
/-- For the first four orders, the packed exceptional swirl program decodes to `e12MomentSum` when
its lower blocks fit. -/
theorem packedMoment_e12Packed {L M w₁ : ℕ} {row : ℕ → ℕ}
    (hw : L * (2 * L + 1) * (4 * L) * 2 ^ w₁ < 2 ^ 300) {o : ℕ} (ho : o < 4) :
    packedMoment (M + 3) (e12Packed L w₁ row) o =
      e12MomentSum L M w₁ row (gradMomA o) (gradMomB o) := by
  set X : ℕ → ℕ → ℕ := fun i k ↦ shiftAbs L (slotBias w₁) (fun l ↦ slot w₁ l (row i)) k
  have hXle : ∀ i k, k < L → X i k ≤ 4 * L * 2 ^ w₁ := fun i k hk ↦ by
    refine (biasedAbs_le_add _ _).trans ?_
    have hb := slotBias_lt w₁
    have h1 := sufSum_le (L := L) (X := 2 ^ w₁) (fun l ↦ (slot_lt w₁ l (row i)).le) k
    have h2 := sufSum_le (L := L) (X := 2 ^ w₁) (fun l ↦ (slot_lt w₁ l (row i)).le) (k + 1)
    have h3 : (2 * (L - k) - 1) * slotBias w₁ ≤ 2 * L * 2 ^ w₁ :=
      Nat.mul_le_mul (by omega) hb.le
    nlinarith
  have hT : ∀ i < M + 3, e12Packed L w₁ row i = natSum L (X i) +
      natSum L (fun k ↦ X i k * (2 * k + 1)) * 2 ^ 300 +
        natSum L (fun k ↦ X i k * (2 * k + 1) ^ 2) * 2 ^ 600 := fun i _ ↦ by
    rw [← natSum_mul_triplePow, e12Packed, shiftAcc_spec _ _ le_rfl]
    simp only [Nat.mul_eq, natSum_eq_sum]
    rw [← sum_range_reflect]
    refine sum_congr rfl fun k hk ↦ ?_
    have := mem_range.mp hk
    rw [show L - 1 - (L - 1 - k) = k by omega]
  have hsum : ∀ (i : ℕ) (f : ℕ → ℕ), (∀ k < L, f k ≤ 2 * L + 1) →
      natSum L (fun k ↦ X i k * f k) < 2 ^ 300 := fun i f hf ↦ by
    rw [natSum_eq_sum]
    calc ∑ k ∈ range L, X i k * f k ≤ ∑ _k ∈ range L, 4 * L * 2 ^ w₁ * (2 * L + 1) :=
          sum_le_sum fun k hk ↦ Nat.mul_le_mul (hXle i k (mem_range.mp hk)) (hf k (mem_range.mp hk))
      _ = L * (2 * L + 1) * (4 * L) * 2 ^ w₁ := by simp; ring
      _ < 2 ^ 300 := hw
  have hA : ∀ i < M + 3, natSum L (X i) < 2 ^ 300 := fun i _ ↦ by
    have := hsum i (fun _ ↦ 1) (fun _ _ ↦ by omega)
    simpa using this
  have hB : ∀ i < M + 3, natSum L (fun k ↦ X i k * (2 * k + 1)) < 2 ^ 300 := fun i _ ↦
    hsum i (fun k ↦ 2 * k + 1) (fun k hk ↦ by omega)
  obtain ⟨e0, e1, e2, e3, -⟩ := packedMoment_eq hT hA hB
  unfold e12MomentSum
  interval_cases o
  · rw [e0, show gradMomA 0 = 1 from rfl, show gradMomB 0 = 0 from rfl]
    simp only [Nat.mul_eq, pow_zero, pow_one, mul_one]; rfl
  · rw [e1, show gradMomA 1 = 2 from rfl, show gradMomB 1 = 0 from rfl]
    simp only [Nat.mul_eq, pow_zero, mul_one]; rfl
  · rw [e2, show gradMomA 2 = 0 from rfl, show gradMomB 2 = 1 from rfl]
    simp only [Nat.mul_eq, pow_zero, pow_one, one_mul]; rfl
  · rw [e3, show gradMomA 3 = 0 from rfl, show gradMomB 3 = 2 from rfl]
    simp only [Nat.mul_eq, pow_zero, one_mul]; rfl

namespace DecayingCoefficients

variable (B : DecayingCoefficients M L)

/-- The combination `c₀ RR + c₁ RQ + c₂ PR + c₃ PQ` of the radial and polar moments at `K`. -/
def xBase (K : ℕ) (c : ℕ × ℕ × ℕ × ℕ) (k : ℕ) : ℝ :=
  c.1 * B.radialMoment (fun m ↦ (radialWeight K m : ℝ)) k +
    c.2.1 * B.radialMoment (fun m ↦ (quotWeight K m : ℝ)) k +
    c.2.2.1 * B.polarMoment (fun m ↦ (radialWeight K m : ℝ)) k +
    c.2.2.2 * B.polarMoment (fun m ↦ (quotWeight K m : ℝ)) k

/-- The radial/polar gradient base coefficients vanish at even β frequencies. -/
theorem xBase_even (i : ℕ) (c : ℕ × ℕ × ℕ × ℕ) (k : ℕ) : B.xBase (2 * i) c k = 0 := by
  simp [xBase, radialMoment, polarMoment, radialWeight_even, quotWeight_even]

/-- **The entries from the radial and polar arrays at the kernel rows.** -/
theorem abs_xBase_sub_le {D w₁ d W r C₀ : ℕ} {rad pol sw : ℕ → ℕ}
    (hB : FieldRows B D w₁ d rad pol sw) (hC₀ : coeffSumCheck M L w₁ C₀ rad pol sw = true)
    {ρ0 ρ2 : ℕ → ℕ} (hρ : ConvRowsSound L W r ρ0 ρ2) (hWpos : 0 < W)
    (hfitX : 2 * L * d * r < 2 ^ W)
    (hfitR : 2 * (4 * (16 * (M + 6) * (L * d * r))) < 2 ^ W)
    (hfitQ : 2 * (3 * (16 * ((M + 1) * (L * d * r)))) < 2 ^ W) {i : ℕ} (hi : i < M + 3)
    (c : ℕ × ℕ × ℕ × ℕ) {k : ℕ} (hk : k < L + 1) :
    |B.xBase (2 * i + 1) c k| ≤
      (xAbs W c (slot W k (xRowR0 W L M w₁ ρ0 rad i)) (slot W k (xRowQ0 W L M w₁ ρ0 rad i))
        (slot W k (xRowR2 W L M w₁ ρ2 pol i)) (slot W k (xRowQ2 W L M w₁ ρ2 pol i)) : ℝ) /
          2 ^ (D + 110) +
        (c.1 + c.2.1 + c.2.2.1 + c.2.2.2 : ℕ) * (8 * C₀ / 2 ^ (D + 111)) := by
  simp only [coeffSumCheck, Bool.and_eq_true, Nat.ble_eq] at hC₀
  obtain ⟨⟨hrad, hpol⟩, -⟩ := hC₀
  have hfitR' : 2 * (4 * (16 * (i + 4) * (L * d * r))) < 2 ^ W := lt_of_le_of_lt (by
    have := Nat.mul_le_mul_right (L * d * r) (show 16 * (i + 4) ≤ 16 * (M + 6) by omega)
    omega) hfitR
  have hfitQ0 : 2 * (3 * (16 * (M * (L * d * r)))) < 2 ^ W := lt_of_le_of_lt (by
    have := Nat.mul_le_mul_right (L * d * r) (show M ≤ M + 1 by omega)
    omega) hfitQ
  have hfitX' : 2 * L * d * r < 2 ^ W := hfitX
  have hR0 := abs_radialBase_sub_le B.radial 0 rad (fun m l ↦ hB.rad_eq m l)
    (fun m hm l hl ↦ hB.rad_le m hm l hl) hrad ρ0 (fun l k ↦ convCoeff L l k) hρ.lt0 hρ.le0
    hρ.err0 hfitX' hWpos i hfitR' hk
  have hQ0 := abs_quotBase_sub_le B.radial 0 rad (fun m l ↦ hB.rad_eq m l)
    (fun m hm l hl ↦ hB.rad_le m hm l hl) hrad ρ0 (fun l k ↦ convCoeff L l k) hρ.lt0 hρ.le0
    hρ.err0 hfitX' hWpos i hfitQ0 hk
  have hR2 := abs_radialBase_sub_le B.overwrittenPolar 2 pol (fun m l ↦ hB.pol_eq m l)
    (fun m hm l hl ↦ hB.pol_le m hm l hl) hpol ρ2 (fun l k ↦ convCoeff L l k * (2 * k))
    hρ.lt2 hρ.le2 hρ.err2 hfitX' hWpos i hfitR' hk
  have hQ2 := abs_quotBase_sub_le B.overwrittenPolar 2 pol (fun m l ↦ hB.pol_eq m l)
    (fun m hm l hl ↦ hB.pol_le m hm l hl) hpol ρ2 (fun l k ↦ convCoeff L l k * (2 * k))
    hρ.lt2 hρ.le2 hρ.err2 hfitX' hWpos i hfitQ hk
  set E := 8 * (C₀ : ℝ) / 2 ^ (D + 111)
  set s0 := (signedSlot W k (xRowR0 W L M w₁ ρ0 rad i) : ℝ)
  set s1 := (signedSlot W k (xRowQ0 W L M w₁ ρ0 rad i) : ℝ)
  set s2 := (signedSlot W k (xRowR2 W L M w₁ ρ2 pol i) : ℝ)
  set s3 := (signedSlot W k (xRowQ2 W L M w₁ ρ2 pol i) : ℝ)
  have hcast : (xAbs W c (slot W k (xRowR0 W L M w₁ ρ0 rad i)) (slot W k (xRowQ0 W L M w₁ ρ0 rad i))
      (slot W k (xRowR2 W L M w₁ ρ2 pol i)) (slot W k (xRowQ2 W L M w₁ ρ2 pol i)) : ℝ) =
      |c.1 * s0 + c.2.1 * s1 + c.2.2.1 * s2 + c.2.2.2 * s3| := by
    rw [cast_xAbs]; simp only [s0, s1, s2, s3, signedSlot]; push_cast; ring_nf
  rw [hcast]
  have e : B.xBase (2 * i + 1) c k =
      (c.1 * s0 + c.2.1 * s1 + c.2.2.1 * s2 + c.2.2.2 * s3) / 2 ^ (D + 110) +
      (c.1 * (B.radialMoment (fun m ↦ (radialWeight (2 * i + 1) m : ℝ)) k - s0 / 2 ^ (D + 110)) +
        c.2.1 * (B.radialMoment (fun m ↦ (quotWeight (2 * i + 1) m : ℝ)) k - s1 / 2 ^ (D + 110)) +
        c.2.2.1 * (B.polarMoment (fun m ↦ (radialWeight (2 * i + 1) m : ℝ)) k -
          s2 / 2 ^ (D + 110)) +
        c.2.2.2 * (B.polarMoment (fun m ↦ (quotWeight (2 * i + 1) m : ℝ)) k -
          s3 / 2 ^ (D + 110))) := by
    simp only [xBase]; ring
  rw [e]
  have h0 : (0 : ℝ) ≤ 2 ^ (D + 110) := by positivity
  refine (abs_add_le _ _).trans (add_le_add (by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ (D + 110) by positivity)]) ?_)
  push_cast
  have t : ∀ (n : ℕ) (x : ℝ), |x| ≤ E → |(n : ℝ) * x| ≤ n * E := fun n x hx ↦ by
    rw [abs_mul, Nat.abs_cast]; exact mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
  calc _ ≤ |(c.1 : ℝ) * (B.radialMoment (fun m ↦ (radialWeight (2 * i + 1) m : ℝ)) k -
        s0 / 2 ^ (D + 110))| + |(c.2.1 : ℝ) * (B.radialMoment (fun m ↦
          (quotWeight (2 * i + 1) m : ℝ)) k - s1 / 2 ^ (D + 110))| +
        |(c.2.2.1 : ℝ) * (B.polarMoment (fun m ↦ (radialWeight (2 * i + 1) m : ℝ)) k -
          s2 / 2 ^ (D + 110))| + |(c.2.2.2 : ℝ) * (B.polarMoment (fun m ↦
            (quotWeight (2 * i + 1) m : ℝ)) k - s3 / 2 ^ (D + 110))| :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
          (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ c.1 * E + c.2.1 * E + c.2.2.1 * E + c.2.2.2 * E :=
        add_le_add (add_le_add (add_le_add (t _ _ hR0.1) (t _ _ hQ0.1)) (t _ _ hR2.1))
          (t _ _ hQ2.1)
    _ = _ := by ring

/-- **The moments of an entry from the radial and polar arrays.** -/
theorem moment_le_xEntry (hs : 0 < B.scale) (p q : Fin 3) (j₀ : Fin 2)
    (cf : ℕ → ℕ × ℕ × ℕ × ℕ) (hcf : ∀ k ≤ L, (cf k).1 + (cf k).2.1 + (cf k).2.2.1 + (cf k).2.2.2 ≤
      2 * L + 2) (sgn : ℝ) (hsgn : |sgn| = 1)
    (happ : ∀ (i j : Fin 2) (K t : ℕ), (B.gradientTrigTrace p q).approxEval (indicatorModes i K)
      (indicatorModes j t) = if i = 0 then (8 * B.scale)⁻¹ * ∑ k ∈ range (L + 1),
        sgn * B.xBase K (cf k) k * modeHit j j₀ (2 * k) t else 0)
    {D w₁ d W r C₀ : ℕ} {rad pol sw : ℕ → ℕ}
    (hB : FieldRows B D w₁ d rad pol sw) (hC₀ : coeffSumCheck M L w₁ C₀ rad pol sw = true)
    {ρ0 ρ2 : ℕ → ℕ} (hρ : ConvRowsSound L W r ρ0 ρ2) (hWpos : 0 < W)
    (hfitX : 2 * L * d * r < 2 ^ W)
    (hfitR : 2 * (4 * (16 * (M + 6) * (L * d * r))) < 2 ^ W)
    (hfitQ : 2 * (3 * (16 * ((M + 1) * (L * d * r)))) < 2 ^ W) (a b : ℕ) :
    (B.gradientTrigTrace p q).moment a b ≤ (8 * B.scale)⁻¹ *
      ((xMomentSum W L M w₁ ρ0 ρ2 rad pol cf a b : ℝ) / 2 ^ (D + 110) +
        (2 * L + 2) * (8 * C₀ / 2 ^ (D + 111)) *
          (momentWeightSum (M + 3) (L + 1) (fun k ↦ 2 * k) a b : ℝ)) := by
  have h1 := moment_le_of_indicatorModes (B.gradientTrigTrace p q) j₀ (range (L + 1))
    (fun k ↦ 2 * k) (fun k hk ↦ by have := mem_range.mp hk; omega) (8 * B.scale)⁻¹
    (fun K k ↦ sgn * B.xBase K (cf k) k) happ a b
  refine h1.trans ?_
  rw [abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [show 2 * M + 5 + 1 = 2 * (M + 3) by ring, sum_range_two_mul_of_even_zero (fun i ↦ by
    simp [B.xBase_even])]
  simp only [abs_mul, hsgn, one_mul]
  set E := 8 * (C₀ : ℝ) / 2 ^ (D + 111)
  have hE : 0 ≤ E := by positivity
  have hterm : ∀ i ∈ range (M + 3), ∀ k ∈ range (L + 1),
      |B.xBase (2 * i + 1) (cf k) k| * (((2 * i + 1 : ℕ) : ℝ)) ^ a * (((2 * k : ℕ) : ℝ)) ^ b ≤
        (xAbs W (cf k) (slot W k (xRowR0 W L M w₁ ρ0 rad i))
          (slot W k (xRowQ0 W L M w₁ ρ0 rad i)) (slot W k (xRowR2 W L M w₁ ρ2 pol i))
          (slot W k (xRowQ2 W L M w₁ ρ2 pol i)) : ℝ) * ((2 * i + 1 : ℕ) : ℝ) ^ a *
            ((2 * k : ℕ) : ℝ) ^ b / 2 ^ (D + 110) +
          (2 * L + 2) * E * (((2 * i + 1 : ℕ) : ℝ) ^ a * ((2 * k : ℕ) : ℝ) ^ b) := by
    intro i hi k hk
    have h := B.abs_xBase_sub_le hB hC₀ hρ hWpos hfitX hfitR hfitQ (mem_range.mp hi) (cf k)
      (mem_range.mp hk)
    have hc : ((cf k).1 + (cf k).2.1 + (cf k).2.2.1 + (cf k).2.2.2 : ℕ) ≤ (2 * L + 2 : ℝ) := by
      have := hcf k (by have := mem_range.mp hk; omega)
      exact_mod_cast this
    have hw : 0 ≤ ((2 * i + 1 : ℕ) : ℝ) ^ a * ((2 * k : ℕ) : ℝ) ^ b := by positivity
    calc _ = |B.xBase (2 * i + 1) (cf k) k| * (((2 * i + 1 : ℕ) : ℝ) ^ a *
          ((2 * k : ℕ) : ℝ) ^ b) := by ring
      _ ≤ ((xAbs W (cf k) (slot W k (xRowR0 W L M w₁ ρ0 rad i))
          (slot W k (xRowQ0 W L M w₁ ρ0 rad i)) (slot W k (xRowR2 W L M w₁ ρ2 pol i))
          (slot W k (xRowQ2 W L M w₁ ρ2 pol i)) : ℝ) / 2 ^ (D + 110) +
          (2 * L + 2) * E) * (((2 * i + 1 : ℕ) : ℝ) ^ a * ((2 * k : ℕ) : ℝ) ^ b) :=
          mul_le_mul_of_nonneg_right (h.trans (add_le_add le_rfl
            (mul_le_mul_of_nonneg_right hc hE))) hw
      _ = _ := by ring
  refine (sum_le_sum fun i hi ↦ sum_le_sum fun k hk ↦ hterm i hi k hk).trans (le_of_eq ?_)
  simp only [sum_add_distrib, ← sum_div]
  congr 1
  · unfold xMomentSum xInner
    simp only [Nat.mul_eq]
    rw [natSum_eq_sum]
    push_cast
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    rw [natSum_eq_sum]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    ring
  · simp only [← mul_sum]
    congr 1
    unfold momentWeightSum
    rw [natSum_eq_sum, natSum_eq_sum]
    push_cast
    rw [sum_mul_sum]
    exact sum_congr rfl fun i _ ↦ by rw [mul_sum]

/-- The swirl moments at `K` with the radial (`false`) or quotient (`true`) weights. -/
def sBase (K : ℕ) (useQ : Bool) (l : Fin L) : ℝ :=
  B.swirlMoment (fun m ↦ (cond useQ (quotWeight K m) (radialWeight K m) : ℝ)) l

/-- Both swirl gradient base variants vanish at even β frequencies. -/
theorem sBase_even (i : ℕ) (useQ : Bool) (l : Fin L) : B.sBase (2 * i) useQ l = 0 := by
  cases useQ <;> simp [sBase, swirlMoment, radialWeight_even, quotWeight_even]

/-- At odd β frequencies, either swirl gradient base is exactly the decoded radial or quotient row
divided by coefficient scale `2^D`. -/
theorem sBase_eq {D w₁ d : ℕ} {rad pol sw : ℕ → ℕ} (hB : FieldRows B D w₁ d rad pol sw)
    (hw : 0 < w₁) (hfitR : 2 * (4 * (16 * (M + 6) * d)) < 2 ^ w₁)
    (hfitQ : 2 * (3 * (16 * (M * d))) < 2 ^ w₁) {i : ℕ} (hi : i < M + 3) (useQ : Bool)
    (l : Fin L) :
    B.sBase (2 * i + 1) useQ l =
      (signedSlot w₁ l (cond useQ (sRowQ L M w₁ sw i) (sRowR L M w₁ sw i)) : ℝ) / 2 ^ D := by
  have hsw : ∀ m : Fin M, B.swirl m l = (signedSlot w₁ l (sw m) : ℝ) / 2 ^ D := fun m ↦ by
    rw [hB.sw_eq m l, show angularScale 4 l = 1 from rfl]; push_cast; ring
  have hX : ∀ m < M, rowTable M sw m < 2 ^ (w₁ * L) := fun m hm ↦ by
    rw [rowTable_of_lt _ hm]; exact hB.sw_lt m hm
  have hXb : ∀ m < M, ∀ k < L, (signedSlot w₁ k (rowTable M sw m)).natAbs ≤ d :=
    fun m hm k hk ↦ by rw [rowTable_of_lt _ hm]; exact hB.sw_le m hm k hk
  have hsum : ∀ w : ℕ → ℕ, B.swirlMoment (fun m ↦ (w m : ℝ)) l =
      (∑ m ∈ range M, (w m : ℝ) * (signedSlot w₁ l (sw m) : ℝ)) / 2 ^ D := fun w ↦ by
    rw [swirlMoment, sum_div, ← Fin.sum_univ_eq_sum_range
      (fun m ↦ (w m : ℝ) * (signedSlot w₁ l (sw m) : ℝ) / 2 ^ D)]
    exact sum_congr rfl fun m _ ↦ by rw [hsw]; ring
  cases useQ
  · have hfitR' : 2 * (4 * (16 * (i + 4) * d)) < 2 ^ w₁ := lt_of_le_of_lt (by
      have := Nat.mul_le_mul_right d (show 16 * (i + 4) ≤ 16 * (M + 6) by omega)
      omega) hfitR
    have h := (signedSlot_radialRow hw hX hXb i hfitR' l.isLt).1
    simp only [sBase, Bool.cond_false]
    rw [hsum, sRowR, h]
    congr 1
    exact sum_congr rfl fun m hm ↦ by rw [rowTable_of_lt _ (mem_range.mp hm)]
  · have h := (signedSlot_quotRow hw hX hXb i hfitQ l.isLt).1
    simp only [sBase, Bool.cond_true]
    rw [hsum, sRowQ, h]
    congr 1
    exact sum_congr rfl fun m hm ↦ by rw [rowTable_of_lt _ (mem_range.mp hm)]

/-- **The moments of an entry from the swirl array.** -/
theorem moment_le_sEntry (hs : 0 < B.scale) (p q : Fin 3) (j₀ : Fin 2) (useQ : Bool)
    (wt : ℕ → ℕ) (sgn : ℝ) (hsgn : |sgn| = 1)
    (happ : ∀ (i j : Fin 2) (K t : ℕ), (B.gradientTrigTrace p q).approxEval (indicatorModes i K)
      (indicatorModes j t) = if i = 0 then (8 * B.scale)⁻¹ * ∑ l : Fin L,
        sgn * (wt l : ℝ) * B.sBase K useQ l * modeHit j j₀ (2 * l + 1) t else 0)
    {D w₁ d : ℕ} {rad pol sw : ℕ → ℕ} (hB : FieldRows B D w₁ d rad pol sw) (hw : 0 < w₁)
    (hfitR : 2 * (4 * (16 * (M + 6) * d)) < 2 ^ w₁)
    (hfitQ : 2 * (3 * (16 * (M * d))) < 2 ^ w₁) (a b : ℕ) :
    (B.gradientTrigTrace p q).moment a b ≤ (8 * B.scale)⁻¹ *
      ((sMomentSum L M w₁ (fun i ↦ cond useQ (sRowQ L M w₁ sw i) (sRowR L M w₁ sw i)) wt a b :
        ℝ) / 2 ^ D) := by
  have h1 := moment_le_of_indicatorModes (B.gradientTrigTrace p q) j₀ (univ : Finset (Fin L))
    (fun l ↦ 2 * l + 1) (fun l _ ↦ by have := l.isLt; omega) (8 * B.scale)⁻¹
    (fun K l ↦ sgn * (wt l : ℝ) * B.sBase K useQ l) happ a b
  refine h1.trans ?_
  rw [abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (by positivity)
  rw [show 2 * M + 5 + 1 = 2 * (M + 3) by ring, sum_range_two_mul_of_even_zero (fun i ↦ by
    simp [B.sBase_even])]
  unfold sMomentSum sInner
  simp only [Nat.mul_eq]
  rw [natSum_eq_sum]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [natSum_eq_sum]
  push_cast
  rw [Finset.sum_range, mul_sum, sum_div]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [B.sBase_eq hB hw hfitR hfitQ (mem_range.mp hi) useQ l]
  have hB1 : ((biasedAbs (slotBias w₁) (slot w₁ l (cond useQ (sRowQ L M w₁ sw i)
      (sRowR L M w₁ sw i))) : ℕ) : ℝ) = |(signedSlot w₁ l (cond useQ (sRowQ L M w₁ sw i)
        (sRowR L M w₁ sw i)) : ℝ)| := by
    have := cast_biasedAbs (slotBias w₁) (slot w₁ l (cond useQ (sRowQ L M w₁ sw i)
      (sRowR L M w₁ sw i)))
    have h' := congrArg (fun x : ℤ ↦ (x : ℝ)) this
    push_cast at h'
    rw [h', signedSlot]
    push_cast
    ring_nf
  rw [hB1, abs_mul, abs_mul, hsgn, one_mul, Nat.abs_cast, abs_div,
    abs_of_pos (show (0 : ℝ) < 2 ^ D by positivity)]
  ring

/-- The shifted swirl moment is the sum of the original swirl moments weighted by
`swirlShiftCoeff`. -/
theorem swirlShiftMoment_eq (w : ℕ → ℝ) (k : ℕ) :
    B.swirlShiftMoment w k = ∑ l : Fin L, swirlShiftCoeff l k * B.swirlMoment w l := by
  simp only [swirlShiftMoment, swirlMoment, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun l _ ↦ sum_congr rfl fun m _ ↦ by ring

/-- The swirl shift acts as the sum of two adjacent angular suffix sums. -/
theorem sum_swirlShiftCoeff_mul (y : Fin L → ℝ) {k : ℕ} :
    ∑ l : Fin L, swirlShiftCoeff l k * y l =
      ∑ l : Fin L, (if k ≤ (l : ℕ) then y l else 0) +
        ∑ l : Fin L, (if k + 1 ≤ (l : ℕ) then y l else 0) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  simp only [swirlShiftCoeff]
  split_ifs <;> ring

/-- Restricting a finite-index sum by `k ≤ l` gives the half-open interval sum over `[k, L)`. -/
theorem sum_fin_ite_eq_Ico (x : ℕ → ℝ) (k : ℕ) :
    ∑ l : Fin L, (if k ≤ (l : ℕ) then x l else 0) = ∑ l ∈ Ico k L, x l := by
  rw [Fin.sum_univ_eq_sum_range (fun l ↦ if k ≤ l then x l else 0), ← sum_filter]
  congr 1
  ext l
  simp only [mem_filter, mem_range, mem_Ico]
  omega

/-- Casting a natural suffix sum to ℝ gives the real sum over the interval `[k, L)`. -/
theorem cast_sufSum (x : ℕ → ℕ) (k : ℕ) :
    (sufSum L x k : ℝ) = ∑ l ∈ Ico k L, (x l : ℝ) := by
  unfold sufSum
  rw [natSum_eq_sum, Nat.cast_sum, sum_Ico_eq_sum_range]

/-- **The moments of the entry `(1, 2)`.** -/
theorem moment_le_oneTwo (hs : 0 < B.scale) {D w₁ d : ℕ} {rad pol sw : ℕ → ℕ}
    (hB : FieldRows B D w₁ d rad pol sw) (hw : 0 < w₁)
    (hfitR : 2 * (4 * (16 * (M + 6) * d)) < 2 ^ w₁)
    (hfitQ : 2 * (3 * (16 * (M * d))) < 2 ^ w₁) (a b : ℕ) :
    (B.gradientTrigTrace 1 2).moment a b ≤ (8 * B.scale)⁻¹ *
      ((e12MomentSum L M w₁ (fun i ↦ sRowQ L M w₁ sw i) a b : ℝ) / 2 ^ D) := by
  have happ : ∀ (i j : Fin 2) (K t : ℕ), (B.gradientTrigTrace 1 2).approxEval
      (indicatorModes i K) (indicatorModes j t) = if i = 0 then (8 * B.scale)⁻¹ *
        ∑ k ∈ range (L + 1), -B.swirlShiftMoment (fun m ↦ (quotWeight K m : ℝ)) k *
          modeHit j 0 (2 * k + 1) t else 0 := fun i j K t ↦ by
    rw [gradientTrigTrace, ite_eq_right (by decide)]
    exact B.approxEval_gradientTrig_one_two_indicator i j K t
  have h1 := moment_le_of_indicatorModes (B.gradientTrigTrace 1 2) 0 (range (L + 1))
    (fun k ↦ 2 * k + 1) (fun k hk ↦ by have := mem_range.mp hk; omega) (8 * B.scale)⁻¹
    (fun K k ↦ -B.swirlShiftMoment (fun m ↦ (quotWeight K m : ℝ)) k) happ a b
  refine h1.trans ?_
  rw [abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (by positivity)
  have heven : ∀ i k, B.swirlShiftMoment (fun m ↦ (quotWeight (2 * i) m : ℝ)) k = 0 := by
    intro i k; simp [swirlShiftMoment, quotWeight_even]
  rw [show 2 * M + 5 + 1 = 2 * (M + 3) by ring, sum_range_two_mul_of_even_zero (fun i ↦ by
    simp [heven])]
  unfold e12MomentSum
  simp only [Nat.mul_eq]
  rw [natSum_eq_sum]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [natSum_eq_sum]
  push_cast
  rw [mul_sum, sum_div, sum_range_succ]
  have hL : B.swirlShiftMoment (fun m ↦ (quotWeight (2 * i + 1) m : ℝ)) L = 0 := by
    rw [swirlShiftMoment_eq]
    refine sum_eq_zero fun l _ ↦ ?_
    have := l.isLt
    simp only [swirlShiftCoeff]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    ring
  rw [hL, neg_zero, abs_zero, zero_mul, zero_mul, add_zero]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkL := mem_range.mp hk
  set x : ℕ → ℕ := fun l ↦ slot w₁ l (sRowQ L M w₁ sw i)
  have hsl : ∀ l : Fin L, B.swirlMoment (fun m ↦ (quotWeight (2 * i + 1) m : ℝ)) l =
      ((x l : ℝ) - slotBias w₁) / 2 ^ D := fun l ↦ by
    have := B.sBase_eq hB hw hfitR hfitQ (mem_range.mp hi) true l
    simp only [sBase, Bool.cond_true] at this
    rw [this, signedSlot]
    push_cast
    rfl
  have hshift : B.swirlShiftMoment (fun m ↦ (quotWeight (2 * i + 1) m : ℝ)) k =
      (∑ l ∈ Ico k L, ((x l : ℝ) - slotBias w₁) +
        ∑ l ∈ Ico (k + 1) L, ((x l : ℝ) - slotBias w₁)) / 2 ^ D := by
    rw [swirlShiftMoment_eq, sum_swirlShiftCoeff_mul]
    simp only [hsl]
    rw [sum_fin_ite_eq_Ico (fun l ↦ ((x l : ℝ) - slotBias w₁) / 2 ^ D) k,
      sum_fin_ite_eq_Ico (fun l ↦ ((x l : ℝ) - slotBias w₁) / 2 ^ D) (k + 1), ← sum_div,
      ← sum_div, add_div]
  have habs : (shiftAbs L (slotBias w₁) x k : ℝ) = |∑ l ∈ Ico k L, ((x l : ℝ) - slotBias w₁) +
      ∑ l ∈ Ico (k + 1) L, ((x l : ℝ) - slotBias w₁)| := by
    unfold shiftAbs
    have := cast_biasedAbs ((2 * (L - k) - 1) * slotBias w₁) (sufSum L x k + sufSum L x (k + 1))
    have h' := congrArg (fun z : ℤ ↦ (z : ℝ)) this
    simp only [Int.cast_natCast, Int.cast_abs, Int.cast_sub] at h'
    have hc1 : ((2 * (L - k) - 1 : ℕ) : ℝ) = 2 * (L : ℝ) - 2 * k - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * (L - k)), Nat.cast_mul, Nat.cast_sub (by omega : k ≤ L)]
      push_cast; ring
    have hc2 : ((L - k : ℕ) : ℝ) = L - k := Nat.cast_sub (by omega)
    have hc3 : ((L - (k + 1) : ℕ) : ℝ) = L - k - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [h', Nat.cast_add, Nat.cast_mul, hc1, cast_sufSum x k, cast_sufSum x (k + 1)]
    congr 1
    rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, Nat.card_Ico, Nat.card_Ico,
      nsmul_eq_mul, nsmul_eq_mul, hc2, hc3]
    ring
  rw [hshift, habs, abs_neg, abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ D by positivity)]
  ring

/-! ### The nine entries -/

/-- Trace replacement changes only the `(2, 2)` gradient entry. -/
theorem gradientTrigTrace_of_ne {p q : Fin 3} (h : ¬(p = 2 ∧ q = 2)) :
    B.gradientTrigTrace p q = B.gradientTrig p q := ite_eq_right h

/-- The `(0, 0)` trace table has only cosine β modes and the even cosine θ coefficients from the
radial base. -/
theorem approxEval_trace_zero_zero (i j : Fin 2) (K t : ℕ) :
    (B.gradientTrigTrace 0 0).approxEval (indicatorModes i K) (indicatorModes j t) =
      if i = 0 then (8 * B.scale)⁻¹ * ∑ k ∈ range (L + 1),
        1 * B.xBase K (1, 0, 0, 0) k * modeHit j 0 (2 * k) t else 0 := by
  rw [B.gradientTrigTrace_of_ne (by decide), approxEval_gradientTrig_zero_zero_indicator]
  simp [xBase]

/-- The `(1, 0)` trace table has only cosine β modes and the even sine θ coefficients from the polar
base. -/
theorem approxEval_trace_one_zero (i j : Fin 2) (K t : ℕ) :
    (B.gradientTrigTrace 1 0).approxEval (indicatorModes i K) (indicatorModes j t) =
      if i = 0 then (8 * B.scale)⁻¹ * ∑ k ∈ range (L + 1),
        1 * B.xBase K (0, 0, 1, 0) k * modeHit j 1 (2 * k) t else 0 := by
  rw [B.gradientTrigTrace_of_ne (by decide), approxEval_gradientTrig_one_zero_indicator]
  simp [xBase]

/-- The `(0, 1)` trace table uses the negative radial/polar combination `(0, 2k, 0, 1)` in its even
sine θ coefficients. -/
theorem approxEval_trace_zero_one (i j : Fin 2) (K t : ℕ) :
    (B.gradientTrigTrace 0 1).approxEval (indicatorModes i K) (indicatorModes j t) =
      if i = 0 then (8 * B.scale)⁻¹ * ∑ k ∈ range (L + 1),
        -1 * B.xBase K (0, 2 * k, 0, 1) k * modeHit j 1 (2 * k) t else 0 := by
  rw [B.gradientTrigTrace_of_ne (by decide), approxEval_gradientTrig_zero_one_indicator]
  split_ifs
  · congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [xBase]
    push_cast
    ring
  · rfl

/-- The `(1, 1)` trace table uses the radial/polar combination `(0, 1, 0, 2k)` in its even cosine θ
coefficients. -/
theorem approxEval_trace_one_one (i j : Fin 2) (K t : ℕ) :
    (B.gradientTrigTrace 1 1).approxEval (indicatorModes i K) (indicatorModes j t) =
      if i = 0 then (8 * B.scale)⁻¹ * ∑ k ∈ range (L + 1),
        1 * B.xBase K (0, 1, 0, 2 * k) k * modeHit j 0 (2 * k) t else 0 := by
  rw [B.gradientTrigTrace_of_ne (by decide), approxEval_gradientTrig_one_one_indicator]
  split_ifs
  · congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [xBase]
    push_cast
    ring
  · rfl

/-- The trace-replaced `(2, 2)` table uses the negative combination `(1, 1, 0, 2k)` in its even
cosine θ coefficients. -/
theorem approxEval_trace_two_two (i j : Fin 2) (K t : ℕ) :
    (B.gradientTrigTrace 2 2).approxEval (indicatorModes i K) (indicatorModes j t) =
      if i = 0 then (8 * B.scale)⁻¹ * ∑ k ∈ range (L + 1),
        -1 * B.xBase K (1, 1, 0, 2 * k) k * modeHit j 0 (2 * k) t else 0 := by
  rw [gradientTrigTrace, ite_eq_left ⟨rfl, rfl⟩, approxEval_neg, approxEval_add,
    approxEval_gradientTrig_zero_zero_indicator, approxEval_gradientTrig_one_one_indicator]
  split_ifs
  · rw [← mul_add, ← sum_add_distrib, ← mul_neg, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [xBase]
    push_cast
    ring
  · simp

/-- The `(0, 2)` trace table uses the negative quotient swirl base at odd sine θ frequencies. -/
theorem approxEval_trace_zero_two (i j : Fin 2) (K t : ℕ) :
    (B.gradientTrigTrace 0 2).approxEval (indicatorModes i K) (indicatorModes j t) =
      if i = 0 then (8 * B.scale)⁻¹ * ∑ l : Fin L,
        -1 * ((fun _ ↦ 1 : ℕ → ℕ) l : ℝ) * B.sBase K true l * modeHit j 1 (2 * l + 1) t
      else 0 := by
  rw [B.gradientTrigTrace_of_ne (by decide), approxEval_gradientTrig_zero_two_indicator]
  simp [sBase]

/-- The `(2, 0)` trace table uses the radial swirl base at odd sine θ frequencies. -/
theorem approxEval_trace_two_zero (i j : Fin 2) (K t : ℕ) :
    (B.gradientTrigTrace 2 0).approxEval (indicatorModes i K) (indicatorModes j t) =
      if i = 0 then (8 * B.scale)⁻¹ * ∑ l : Fin L,
        1 * ((fun _ ↦ 1 : ℕ → ℕ) l : ℝ) * B.sBase K false l * modeHit j 1 (2 * l + 1) t
      else 0 := by
  rw [B.gradientTrigTrace_of_ne (by decide), approxEval_gradientTrig_two_zero_indicator]
  simp [sBase]

/-- The `(2, 1)` trace table uses the quotient swirl base weighted by `2l + 1` at odd cosine θ
frequencies. -/
theorem approxEval_trace_two_one (i j : Fin 2) (K t : ℕ) :
    (B.gradientTrigTrace 2 1).approxEval (indicatorModes i K) (indicatorModes j t) =
      if i = 0 then (8 * B.scale)⁻¹ * ∑ l : Fin L,
        1 * ((fun l ↦ 2 * l + 1 : ℕ → ℕ) l : ℝ) * B.sBase K true l *
          modeHit j 0 (2 * l + 1) t else 0 := by
  rw [B.gradientTrigTrace_of_ne (by decide), approxEval_gradientTrig_two_one_indicator]
  simp [sBase]

/-! ### The moment bounds from the checks -/

private theorem bound_of_le {s N q X : ℝ} (hs : 0 < s) (hX : X ≤ (8 * s)⁻¹ * N)
    (hN : N ≤ q / 2 ^ 30) : 8 * s * X ≤ q / 2 ^ 30 := by
  have h8 : (0 : ℝ) < 8 * s := by positivity
  calc 8 * s * X ≤ 8 * s * ((8 * s)⁻¹ * N) := mul_le_mul_of_nonneg_left hX h8.le
    _ = N := by field_simp
    _ ≤ q / 2 ^ 30 := hN

private theorem le_of_ble_mul {x y : ℕ} {e : ℕ} (h : Nat.ble (x * 2 ^ 30) (y * 2 ^ e) = true) :
    (x : ℝ) / 2 ^ e ≤ (y : ℝ) / 2 ^ 30 := by
  have h' : x * 2 ^ 30 ≤ y * 2 ^ e := Nat.ble_eq.mp h
  have h'' : (x : ℝ) * 2 ^ 30 ≤ y * 2 ^ e := by exact_mod_cast h'
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- **The moments of the gradient tables from the moment checks.** -/
theorem moment_le_of_gradMomentCheck (hs : 0 < B.scale) {D w₁ d W r C₀ : ℕ}
    {rad pol sw : ℕ → ℕ} (hB : FieldRows B D w₁ d rad pol sw)
    (hC₀ : coeffSumCheck M L w₁ C₀ rad pol sw = true) {ρ0 ρ2 : ℕ → ℕ}
    (hρ : ConvRowsSound L W r ρ0 ρ2) (hWpos : 0 < W) (hw₁ : 0 < w₁)
    (hfitX : 2 * L * d * r < 2 ^ W)
    (hfitR : 2 * (4 * (16 * (M + 6) * (L * d * r))) < 2 ^ W)
    (hfitQ : 2 * (3 * (16 * ((M + 1) * (L * d * r)))) < 2 ^ W)
    (hfitRS : 2 * (4 * (16 * (M + 6) * d)) < 2 ^ w₁)
    (hfitQS : 2 * (3 * (16 * (M * d))) < 2 ^ w₁)
    (hWfast : (L + 1) * (2 * L + 1) * (2 * L + 2) * 2 ^ (W + 1) < 2 ^ 300)
    (hw₁fast : L * (2 * L + 1) * (2 * L + 1) * 2 ^ w₁ < 2 ^ 300)
    (hw₁e12 : L * (2 * L + 1) * (4 * L) * 2 ^ w₁ < 2 ^ 300) {qs : ℕ → ℕ}
    (hX : gradMomentCheckX W L M w₁ D C₀ ρ0 ρ2 rad pol qs = true)
    (hS : gradMomentCheckS L M w₁ D sw qs = true) (p q : Fin 3) {o : ℕ} (ho : o < 4) :
    8 * B.scale * (B.gradientTrigTrace p q).moment (gradMomA o) (gradMomB o) ≤
      (qs (4 * (3 * p + q) + o) : ℝ) / 2 ^ 30 := by
  have hcX := natAll_spec hX ho
  have hcS := natAll_spec hS ho
  simp only [Bool.and_eq_true] at hcX hcS
  obtain ⟨⟨⟨⟨h00, h01⟩, h10⟩, h11⟩, h22⟩ := hcX
  obtain ⟨⟨⟨h02, h12⟩, h20⟩, h21⟩ := hcS
  have hXe : ∀ (p q : Fin 3) (j₀ : Fin 2) (e : ℕ) (sgn : ℝ), |sgn| = 1 →
      (∀ (i j : Fin 2) (K t : ℕ), (B.gradientTrigTrace p q).approxEval (indicatorModes i K)
        (indicatorModes j t) = if i = 0 then (8 * B.scale)⁻¹ * ∑ k ∈ range (L + 1),
          sgn * B.xBase K (xCoef e k) k * modeHit j j₀ (2 * k) t else 0) →
      ∀ qv, xCheck W L M w₁ D C₀ ρ0 ρ2 rad pol e qv o = true →
      8 * B.scale * (B.gradientTrigTrace p q).moment (gradMomA o) (gradMomB o) ≤
        (qv : ℝ) / 2 ^ 30 := by
    intro p q j₀ e sgn hsgn happ qv hq
    refine bound_of_le hs (B.moment_le_xEntry hs p q j₀ (xCoef e) (fun k hk ↦ xCoef_sum_le e k hk)
      sgn hsgn happ hB hC₀ hρ hWpos hfitX hfitR hfitQ _ _) ?_
    have := le_of_ble_mul hq
    rw [packedMoment_xPacked hWfast ho] at this
    push_cast at this
    calc _ = ((xMomentSum W L M w₁ ρ0 ρ2 rad pol (xCoef e) (gradMomA o) (gradMomB o) : ℝ) +
          4 * (2 * L + 2) * C₀ * (momentWeightSum (M + 3) (L + 1) (fun k ↦ 2 * k) (gradMomA o)
            (gradMomB o) : ℝ)) / 2 ^ (D + 110) := by
          rw [show D + 111 = D + 110 + 1 by ring, pow_succ]; field_simp; ring
      _ ≤ _ := this
  have hord : packedOrdA o = gradMomA o := by interval_cases o <;> rfl
  have hSe : ∀ (p q : Fin 3) (j₀ : Fin 2) (useQ : Bool) (wt : ℕ → ℕ),
      (∀ l < L, wt l ≤ 2 * L + 1) → ∀ (sgn : ℝ), |sgn| = 1 →
      (∀ (i j : Fin 2) (K t : ℕ), (B.gradientTrigTrace p q).approxEval (indicatorModes i K)
        (indicatorModes j t) = if i = 0 then (8 * B.scale)⁻¹ * ∑ l : Fin L,
          sgn * (wt l : ℝ) * B.sBase K useQ l * modeHit j j₀ (2 * l + 1) t else 0) →
      ∀ qv, sCheck L M w₁ D sw useQ wt qv o = true →
      8 * B.scale * (B.gradientTrigTrace p q).moment (gradMomA o) (gradMomB o) ≤
        (qv : ℝ) / 2 ^ 30 := by
    intro p q j₀ useQ wt hwt sgn hsgn happ qv hq
    have := le_of_ble_mul hq
    rw [packedMoment_sPacked hw₁fast hwt (by omega), hord] at this
    exact bound_of_le hs (B.moment_le_sEntry hs p q j₀ useQ wt sgn hsgn happ hB hw₁ hfitRS
      hfitQS _ _) this
  fin_cases p <;> fin_cases q
  · exact hXe 0 0 0 0 1 (by norm_num) B.approxEval_trace_zero_zero _ h00
  · exact hXe 0 1 1 1 (-1) (by norm_num) B.approxEval_trace_zero_one _ h01
  · exact hSe 0 2 1 true (fun _ ↦ 1) (fun _ _ ↦ by omega) (-1) (by norm_num)
      B.approxEval_trace_zero_two _ h02
  · exact hXe 1 0 1 2 1 (by norm_num) B.approxEval_trace_one_zero _ h10
  · exact hXe 1 1 0 3 1 (by norm_num) B.approxEval_trace_one_one _ h11
  · refine bound_of_le hs (B.moment_le_oneTwo hs hB hw₁ hfitRS hfitQS _ _) ?_
    have := le_of_ble_mul h12
    rwa [packedMoment_e12Packed hw₁e12 ho] at this
  · exact hSe 2 0 1 false (fun _ ↦ 1) (fun _ _ ↦ by omega) 1 (by norm_num)
      B.approxEval_trace_two_zero _ h20
  · exact hSe 2 1 0 true (fun l ↦ 2 * l + 1) (fun _ hl ↦ by omega) 1 (by norm_num)
      B.approxEval_trace_two_one _ h21
  · exact hXe 2 2 0 4 (-1) (by norm_num) B.approxEval_trace_two_two _ h22

end DecayingCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
