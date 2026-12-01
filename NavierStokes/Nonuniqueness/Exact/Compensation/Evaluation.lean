/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Compensation.Programs
public import NavierStokes.Nonuniqueness.Exact.Compensation.Bands
public import CAS.Numerics.SeparableEvaluation
public import CAS.Numerics.TrigTable
public import Upstream.SymLean.Numerics.MatrixPerturbation

/-!
# What the programs of the compensation certificates compute

## Motivation

The certificate modules of (4.70) and (4.72) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 42)
run the programs of `Compensation/Programs.lean` in the kernel and get `true`. What does a
passing test say about the matrix of the expansion at a node?

## The idea

The two stages of a row of values are exact integer sums: slot `J` of the row of an entry is
`∑ₗ (∑ₘ scₘ nₘₗ) Aₗ(J)` with the weights `sc` of the radial stage, the numerators `n` of the
coefficients and the stored values `A` of the angular modes. With the coefficients exact over
`2¹²⁸` and the trigonometric values within one unit of `2⁴⁰` times the modes, this sum over
`2²⁰⁸` is within `evalError` of the entry of the expansion at the node, by SymLean's estimate
for separable sums. For the quotient by `cos t` the weights are `quotientSeq` of the values of
`cos(2k t)`, and the sum equals the two-stage sum for the numerators of the quotient, because
`quotientSeq` is a fixed linear combination. The second derivatives are the same sums with the
factors `-ω²`.

A passing Sylvester test at a node bounds the form of the integer matrix, and the entries of
the real matrix are within the error of it, so the form of the matrix of the expansion at the
node is bounded with a loss of three errors. A passing test of the Frobenius norm, which adds
the error to each absolute value, bounds the norm of the second derivative at the node.

## Main results

* `Sound`, `Evaluates` (definitions, for all setups and all expansions of `300` by `150`
  coefficients): what a certificate has to know about its tables, and the link of the stored
  rows with the expansion that is evaluated.
* `Encodes`, `evalError`, `Encodes.abs_sub_le` (all entries with numerators over `2¹²⁸`, all
  points): the two-stage sum over `2²⁰⁸` is within `evalError` of the entry.
* `evaluates_of_rows`, `evaluates_hat` (all expansions with the stored coefficient rows): the
  expansion itself, and its quotient by `cos t`.
* `Evaluates.abs_value_sub_le`, `Evaluates.abs_radialSecond_sub_le`,
  `Evaluates.abs_angularSecond_sub_le` (all nodes): the three rows hold the entries and their
  two second derivatives up to `evalError`.
* `le_quadForm_of_vertexLower`, `quadForm_le_of_vertexUpper`, `frobenius_le_of_frobCheck`,
  `allNodes_spec` (all rows and nodes): what a passing test says about the stored integers.
* `Evaluates.le_dotProduct_of_lineLower`, `Evaluates.dotProduct_le_of_lineUpper`,
  `Evaluates.frobenius_le_of_lineSecond` (all lines): what the three tests of a line prove.

## Relations

`CAS.Numerics.abs_separable_sub_le`, `signedSlot_packedRowCombination`,
`quadForm_nonneg_of_sylvester3SlotCheck` (SymLean), `quotientSeq_eq_sum`
(`Compensation/Quotient.lean`). The statements feed `Expansion.BandSamples.exists_band` of
`Compensation/Bands.lean` through `Compensation/Certificate.lean`; the certificate modules
supply the tables and the passing tests.

## What stays open

The trigonometric precision is fixed at `40` bits and the tables at `300` by `150`
coefficients, the sizes of the November data.
-/

@[expose] public section

open CAS.Numerics Finset Matrix
open NavierStokes.SpectralProfile PDE.Analysis.Approximation

namespace NavierStokes.Nonuniqueness.Exact

/-- The frequency of a function of a family as a natural number and as a real number. -/
theorem TrigFamily.cast_index (f : TrigFamily) (n : ℕ) : (f.index n : ℝ) = f.frequency n := by
  cases f <;> simp [TrigFamily.index, TrigFamily.frequency, TrigFamily.offset]

/-- The frequency of the `n`-th function is at most `2n + 2`. -/
theorem TrigFamily.index_le (f : TrigFamily) (n : ℕ) : f.index n ≤ 2 * n + 2 := by
  cases f <;> simp [TrigFamily.index, TrigFamily.offset]

namespace Compensation

/-! ### The trigonometric lookup -/

/-- A lookup `trig` is sound for the mesh `N` when its entry `k` is within one unit of `2⁴⁰`
times the cosine and the sine of `k π / (2N)`. -/
def TrigSound (trig : ℕ → ℤ × ℤ) (N : ℕ) : Prop :=
  ∀ k, TrigApprox 40 (trig k) (k * Real.pi / (2 * N))

/-- The node `j π / (2N)` of the mesh. -/
noncomputable def node (N j : ℕ) : ℝ := j * Real.pi / (2 * N)

/-- An entry of a sound lookup is within one unit of `2⁴⁰` times the function of the family at
the node. -/
theorem abs_trigEntry_sub_le {trig : ℕ → ℤ × ℤ} {N : ℕ} (h : TrigSound trig N)
    (f : TrigFamily) (n j : ℕ) :
    |(trigEntry trig f n j : ℝ) - 2 ^ 40 * f.mode n (node N j)| ≤ 1 := by
  have hk := h (f.index n * j)
  have e : ((f.index n * j : ℕ) : ℝ) * Real.pi / (2 * N) = f.frequency n * node N j := by
    rw [Nat.cast_mul, TrigFamily.cast_index, node]
    ring
  rw [e] at hk
  rw [TrigFamily.mode_eq_cond]
  unfold trigEntry
  rcases hb : f.isSin with _ | _ <;> simp only [Bool.cond_false, Bool.cond_true]
  · exact hk.1
  · exact hk.2

/-- An entry of a sound lookup is at most `2⁴⁰ + 1` in absolute value. -/
theorem natAbs_trigEntry_le {trig : ℕ → ℤ × ℤ} {N : ℕ} (h : TrigSound trig N)
    (f : TrigFamily) (n j : ℕ) : (trigEntry trig f n j).natAbs ≤ 2 ^ 40 + 1 := by
  have h1 := abs_trigEntry_sub_le h f n j
  have h2 := f.abs_mode_le_one n (node N j)
  have h3 : |(trigEntry trig f n j : ℝ)| ≤ 2 ^ 40 + 1 := by
    have := abs_sub_abs_le_abs_sub (trigEntry trig f n j : ℝ) (2 ^ 40 * f.mode n (node N j))
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 40)] at this
    nlinarith
  have h4 : |trigEntry trig f n j| ≤ 2 ^ 40 + 1 := by exact_mod_cast h3
  have := abs_le.mp h4
  omega

/-! ### The weights of the radial stage -/

/-- `quotientSeq` grows at most linearly: `|aₘ| ≤ (2m + 1) X` when `|xₖ| ≤ X` for `k ≤ m`. -/
theorem abs_quotientSeq_le {x : ℕ → ℤ} {X : ℤ} (m : ℕ) (hx : ∀ k ≤ m, |x k| ≤ X) :
    |quotientSeq x m| ≤ (2 * m + 1) * X := by
  induction m with
  | zero => simpa [quotientSeq] using hx 0 le_rfl
  | succ m ih =>
    have h1 := ih fun k hk ↦ hx k (Nat.le_succ_of_le hk)
    have h2 := hx (m + 1) le_rfl
    rw [quotientSeq]
    have h3 := abs_sub (2 * x (m + 1)) (quotientSeq x m)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)] at h3
    push_cast
    linarith

/-- The radial terms of the modes `k < 300` are at most `2⁴⁰ + 1` in absolute value for the
values (`second = false`) and at most `600² (2⁴⁰ + 1)` for the second derivative
(`second = true`). -/
theorem abs_radialTerm_le {trig : ℕ → ℤ × ℤ} {N : ℕ} (h : TrigSound trig N) (f : TrigFamily)
    (second : Bool) (I : ℕ) {k : ℕ} (hk : k < 300) :
    |radialTerm trig f second I k| ≤ cond second (600 ^ 2 * (2 ^ 40 + 1)) (2 ^ 40 + 1) := by
  have h1 : |trigEntry trig f k I| ≤ 2 ^ 40 + 1 := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast natAbs_trigEntry_le h f k I
  unfold radialTerm
  cases second
  · simpa only [Bool.cond_false] using h1
  · simp only [Bool.cond_true]
    have hidx : (f.index k : ℤ) ≤ 600 := by
      have := f.index_le k
      omega
    have hidx0 : (0 : ℤ) ≤ f.index k := Int.natCast_nonneg _
    rw [abs_neg, abs_mul, abs_of_nonneg (by positivity)]
    have hsq : (f.index k : ℤ) ^ 2 ≤ 600 ^ 2 := by nlinarith
    exact mul_le_mul hsq h1 (abs_nonneg _) (by norm_num)

/-- The weights of the radial stage are at most `600 (2⁴⁰ + 1)` in absolute value for the values
and `600³ (2⁴⁰ + 1)` for the second radial derivative, for the rows `m < 300`. -/
theorem abs_radialScalar_le {trig : ℕ → ℤ × ℤ} {N : ℕ} (h : TrigSound trig N) (f : TrigFamily)
    (hat second : Bool) (I : ℕ) {m : ℕ} (hm : m < 300) :
    |radialScalar trig f hat second I m| ≤
      cond second (600 ^ 3 * (2 ^ 40 + 1)) (600 * (2 ^ 40 + 1)) := by
  have hX : ∀ k ≤ m, |radialTerm trig f second I k| ≤
      cond second (600 ^ 2 * (2 ^ 40 + 1)) (2 ^ 40 + 1) := fun k hk ↦
    abs_radialTerm_le h f second I (lt_of_le_of_lt hk hm)
  unfold radialScalar
  cases hat
  · have h1 := hX m le_rfl
    cases second <;> simp only [Bool.cond_false, Bool.cond_true] at h1 ⊢ <;> linarith
  · have h1 := abs_quotientSeq_le m hX
    have hm' : (2 * (m : ℤ) + 1) ≤ 600 := by omega
    cases second <;> simp only [Bool.cond_false, Bool.cond_true] at h1 ⊢ <;> nlinarith

/-! ### The two stages as integer sums -/

/-- **The radial stage.** Slot `l` of `radialRow rows sc` is `∑ₘ scₘ nₘₗ`, with `nₘₗ` the slot
`l` of the row `m`, for rows that fit their slots with numerators at most `2¹²⁸` and weights at
most `a ≤ 2⁶⁸`. -/
theorem signedSlot_radialRow {rows : ℕ → ℕ} {sc : ℕ → ℤ} {a : ℕ}
    (hrows : ∀ m < 300, rows m < 2 ^ (222 * 150))
    (hnum : ∀ m < 300, ∀ l < 150, (signedSlot 222 l (rows m)).natAbs ≤ 2 ^ 128)
    (hsc : ∀ m < 300, (sc m).natAbs ≤ a) (ha : a ≤ 2 ^ 68) {l : ℕ} (hl : l < 150) :
    signedSlot 222 l (radialRow rows sc) = ∑ m ∈ range 300, sc m * signedSlot 222 l (rows m) := by
  have hs : ∀ m < 300, (((sc m + 2 ^ 200).toNat : ℤ) - ((2 ^ 200 : ℕ) : ℤ)) = sc m := by
    intro m hm
    have h1 := hsc m hm
    have h2 : (a : ℤ) ≤ 2 ^ 200 := by
      have : a ≤ 2 ^ 200 := ha.trans (Nat.pow_le_pow_right (by norm_num) (by norm_num))
      exact_mod_cast this
    have h3 : 0 ≤ sc m + 2 ^ 200 := by omega
    rw [Int.toNat_of_nonneg h3]
    push_cast
    ring
  have hfit : ∀ k < 150, FitsSlot 222 (∑ j ∈ range 300,
      (((sc j + 2 ^ 200).toNat : ℤ) - ((2 ^ 200 : ℕ) : ℤ)) * signedSlot 222 k (rows j)) :=
    fun k hk ↦ fitsSlot_sum_mul (a := a) (b := 2 ^ 128)
      (fun j hj ↦ by rw [hs j hj]; exact hsc j hj) (fun j hj ↦ hnum j hj k hk) (by
        have : 2 * 300 * a * 2 ^ 128 ≤ 2 * 300 * 2 ^ 68 * 2 ^ 128 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ha)
        exact lt_of_le_of_lt this (by norm_num))
  unfold radialRow
  rw [signedSlot_packedRowCombination hrows hfit hl]
  exact sum_congr rfl fun m hm ↦ by rw [hs m (mem_range.mp hm)]

/-- The slots of the radial stage are at most `300 · a · 2¹²⁸` in absolute value. -/
theorem natAbs_signedSlot_radialRow_le {rows : ℕ → ℕ} {sc : ℕ → ℤ} {a : ℕ}
    (hrows : ∀ m < 300, rows m < 2 ^ (222 * 150))
    (hnum : ∀ m < 300, ∀ l < 150, (signedSlot 222 l (rows m)).natAbs ≤ 2 ^ 128)
    (hsc : ∀ m < 300, (sc m).natAbs ≤ a) (ha : a ≤ 2 ^ 68) {l : ℕ} (hl : l < 150) :
    (signedSlot 222 l (radialRow rows sc)).natAbs ≤ 300 * a * 2 ^ 128 := by
  rw [signedSlot_radialRow hrows hnum hsc ha hl]
  have h : |∑ m ∈ range 300, sc m * signedSlot 222 l (rows m)| ≤ ((300 * a * 2 ^ 128 : ℕ) : ℤ) := by
    refine (abs_sum_le_sum_abs _ _).trans
      ((sum_le_card_nsmul _ _ ((a * 2 ^ 128 : ℕ) : ℤ) fun m hm ↦ ?_).trans_eq ?_)
    · rw [abs_mul, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
      have h1 := hsc m (mem_range.mp hm)
      have h2 := hnum m (mem_range.mp hm) l hl
      exact_mod_cast Nat.mul_le_mul h1 h2
    · rw [card_range]
      push_cast
      ring
  have := abs_le.mp h
  omega

/-- **The angular stage.** Slot `J` of `nodeRow count ang U` is `∑ₗ Uₗ Aₗ(J)`, when the row
`ang l` is the packed row of the values `A l` and the sums fit `256` bits. -/
theorem signedSlot_nodeRow {count : ℕ} {ang : ℕ → ℕ} {U u : ℕ} {A : ℕ → ℕ → ℤ}
    (hang : ∀ l < 150, ang l = biasedPack 256 count (A l))
    (hA : ∀ l < 150, ∀ J < count, (A l J).natAbs ≤ 2 ^ 40 + 1)
    (hU : ∀ l < 150, (signedSlot 222 l U).natAbs ≤ u) (hu : u ≤ 2 ^ 205) {J : ℕ}
    (hJ : J < count) :
    signedSlot 256 J (nodeRow count ang U) = ∑ l ∈ range 150, signedSlot 222 l U * A l J := by
  have hrow : ∀ l < 150, ang l < 2 ^ (256 * count) := fun l hl ↦ by
    rw [hang l hl]
    exact biasedPack_lt _ _ _
  have hslot : ∀ l < 150, ∀ k < count, signedSlot 256 k (ang l) = A l k := fun l hl k hk ↦ by
    rw [hang l hl]
    exact signedSlot_biasedPack hk (fitsSlot_of_natAbs_le (hA l hl k hk) (by norm_num))
  have hfit : ∀ k < count, FitsSlot 256
      (∑ l ∈ range 150, signedSlot 222 l U * signedSlot 256 k (ang l)) := fun k hk ↦
    fitsSlot_sum_mul (a := u) (b := 2 ^ 40 + 1) hU
      (fun l hl ↦ by rw [hslot l hl k hk]; exact hA l hl k hk) (by
        have : 2 * 150 * u * (2 ^ 40 + 1) ≤ 2 * 150 * 2 ^ 205 * (2 ^ 40 + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)
        exact lt_of_le_of_lt this (by norm_num))
  unfold nodeRow
  rw [signedSlot_packedRowCombination_slots hrow hfit hJ]
  exact sum_congr rfl fun l hl ↦ by rw [hslot l (mem_range.mp hl) J hJ]

/-- The slot `l < 150` of `angularScale g U` is `-ω²` times the slot `l` of `U`, when the slots
of `U` are at most `u ≤ 2¹⁸⁸` in absolute value, so that the products fit `222` bits. -/
theorem signedSlot_angularScale (g : TrigFamily) {U u : ℕ}
    (hU : ∀ l < 150, (signedSlot 222 l U).natAbs ≤ u) (hu : u ≤ 2 ^ 188) {l : ℕ}
    (hl : l < 150) :
    signedSlot 222 l (angularScale g U) = -((g.index l : ℤ) ^ 2 * signedSlot 222 l U) := by
  unfold angularScale
  refine signedSlot_biasedPack hl (fitsSlot_of_natAbs_le (m := 300 ^ 2 * 2 ^ 188) ?_ (by norm_num))
  rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  have h1 : g.index l ≤ 300 := by
    have := g.index_le l
    omega
  exact Nat.mul_le_mul (Nat.pow_le_pow_left h1 2) ((hU l hl).trans hu)

/-! ### The numerators of an expansion and the error of a value -/

/-- `num` holds the numerators over `2¹²⁸` of the coefficients of the entry `s` of the expansion
`E`, and the absolute values of these coefficients add up to at most `B`. -/
structure Encodes (E : Expansion 300 150) (s : Fin 6) (num : ℕ → ℕ → ℤ) (B : ℝ) : Prop where
  /-- Every coefficient is its numerator over `2 ^ 128`. -/
  coefficient : ∀ (m : Fin 300) (l : Fin 150), E.coefficient s m l = (num m l : ℝ) / 2 ^ 128
  /-- The budget of the entry. -/
  budget : ∑ m : Fin 300, ∑ l : Fin 150, |E.coefficient s m l| ≤ B

/-- The error of a value computed by the two stages, for coefficients of budget `B`, when the
trigonometric values are within `2⁻⁴⁰` of the modes. The first term is the allowance of
`abs_separable_sub_le` for coefficients known within one unit of `2⁻¹²⁸`; the coefficients here
are exact, so it is slack. -/
noncomputable def evalError (B : ℝ) : ℝ :=
  300 * 150 * ((1 + 1 / 2 ^ 40) * (1 + 1 / 2 ^ 40) / 2 ^ 128) +
    B * ((1 + 1 / 2 ^ 40) / 2 ^ 40 + 1 / 2 ^ 40)

/-- **The two-stage sum is the entry of the expansion up to `evalError`.** With the numerators
`num` of an entry, radial values `R` and angular values `A` within one unit of `2⁴⁰` times the
modes at `t` and `θ`, the integer `∑ₗ (∑ₘ Rₘ numₘₗ) Aₗ` over `2²⁰⁸` is within `evalError B` of
the entry at `(t, θ)`. -/
theorem Encodes.abs_sub_le {E : Expansion 300 150} {s : Fin 6} {num : ℕ → ℕ → ℤ} {B : ℝ}
    (h : Encodes E s num B) {R A : ℕ → ℤ} {t θ : ℝ}
    (hR : ∀ m < 300, |(R m : ℝ) - 2 ^ 40 * (E.radial s).mode m t| ≤ 1)
    (hA : ∀ l < 150, |(A l : ℝ) - 2 ^ 40 * (E.angular s).mode l θ| ≤ 1) :
    |((∑ l ∈ range 150, (∑ m ∈ range 300, R m * num m l) * A l : ℤ) : ℝ) / 2 ^ 208 -
        E.normalizedEntry s t θ| ≤ evalError B := by
  have key := abs_separable_sub_le (fun (m : Fin 300) (l : Fin 150) ↦ E.coefficient s m l)
    (fun m : Fin 300 ↦ (E.radial s).mode m t) (fun l : Fin 150 ↦ (E.angular s).mode l θ)
    (fun (m : Fin 300) (l : Fin 150) ↦ num m l) (fun m : Fin 300 ↦ R m)
    (fun l : Fin 150 ↦ A l) 128 40 40 h.budget
    (fun m ↦ (E.radial s).abs_mode_le_one m t) (fun l ↦ (E.angular s).abs_mode_le_one l θ)
    (fun m l ↦ by
      rw [h.coefficient m l, mul_div_cancel₀ _ (by positivity), sub_self, abs_zero]
      exact zero_le_one)
    (fun m ↦ hR m m.isLt) (fun l ↦ hA l l.isLt)
  have e : (∑ l : Fin 150, (∑ m : Fin 300, R m * num m l) * A l : ℤ) =
      ∑ l ∈ range 150, (∑ m ∈ range 300, R m * num m l) * A l := by
    rw [← Fin.sum_univ_eq_sum_range (fun l ↦ (∑ m ∈ range 300, R m * num m l) * A l) 150]
    exact sum_congr rfl fun l _ ↦ by
      rw [← Fin.sum_univ_eq_sum_range (fun m ↦ R m * num m l) 300]
  rw [e, show (2 : ℝ) ^ (128 + 40 + 40) = 2 ^ 208 by norm_num] at key
  simpa only [evalError, Nat.cast_ofNat, Expansion.normalizedEntry] using key

/-- **The numerators of an expansion from its coefficient rows**: if every coefficient of the
entry `s` is the signed slot of its row over `2¹²⁸` and the absolute numerators add up to at
most `B · 2¹²⁸`, the slots encode the entry with budget `B`. -/
theorem encodes_of_rows {Q : Expansion 300 150} {s : Fin 6} {rows : ℕ → ℕ}
    (hcoef : ∀ (m : Fin 300) (l : Fin 150),
      Q.coefficient s m l = (signedSlot 222 l (rows m) : ℝ) / 2 ^ 128)
    {B : ℕ} (hB : ∑ m ∈ range 300, ∑ l ∈ range 150, |(signedSlot 222 l (rows m) : ℝ)| ≤
      (B : ℝ) * 2 ^ 128) :
    Encodes Q s (fun m l ↦ signedSlot 222 l (rows m)) B where
  coefficient := hcoef
  budget := by
    have e : ∑ m : Fin 300, ∑ l : Fin 150, |Q.coefficient s m l| =
        (∑ m ∈ range 300, ∑ l ∈ range 150, |(signedSlot 222 l (rows m) : ℝ)|) / 2 ^ 128 := by
      rw [← Fin.sum_univ_eq_sum_range
        (fun m ↦ ∑ l ∈ range 150, |(signedSlot 222 l (rows m) : ℝ)|) 300, sum_div]
      refine sum_congr rfl fun m _ ↦ ?_
      rw [← Fin.sum_univ_eq_sum_range (fun l ↦ |(signedSlot 222 l (rows m) : ℝ)|) 150, sum_div]
      exact sum_congr rfl fun l _ ↦ by
        rw [hcoef m l, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 128)]
    rw [e, div_le_iff₀ (by positivity)]
    exact hB

/-- **The numerators of the quotient by `cos t`**: `∑ₘ w(k, m) numₘₗ`, with budget `600 B`. -/
theorem Encodes.hat {Q : Expansion 300 150} {s : Fin 6} {num : ℕ → ℕ → ℤ} {B : ℝ}
    (h : Encodes Q s num B) :
    Encodes Q.hat s (fun k l ↦ ∑ m ∈ range 300, quotientWeight k m * num m l) (600 * B) where
  coefficient k l := by
    have e : ∀ m : Fin 300, (quotientWeight k m : ℝ) * Q.coefficient s m l =
        ((quotientWeight k m * num m l : ℤ) : ℝ) / 2 ^ 128 := fun m ↦ by
      rw [h.coefficient m l]
      push_cast
      ring
    change ∑ m : Fin 300, (quotientWeight k m : ℝ) * Q.coefficient s m l = _
    rw [sum_congr rfl fun m _ ↦ e m, ← sum_div,
      Fin.sum_univ_eq_sum_range (fun m ↦ ((quotientWeight k m * num m l : ℤ) : ℝ)) 300]
    push_cast
    rfl
  budget := by
    have hw : ∀ k m : ℕ, |(quotientWeight k m : ℝ)| ≤ 2 := fun k m ↦ by
      have := abs_quotientWeight_le k m
      rw [← Int.cast_abs]
      exact_mod_cast this
    calc ∑ k : Fin 300, ∑ l : Fin 150, |Q.hat.coefficient s k l|
        ≤ ∑ k : Fin 300, ∑ l : Fin 150, ∑ m : Fin 300, 2 * |Q.coefficient s m l| :=
          sum_le_sum fun k _ ↦ sum_le_sum fun l _ ↦ by
            change |∑ m : Fin 300, (quotientWeight k m : ℝ) * Q.coefficient s m l| ≤ _
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ ↦ ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hw k m) (abs_nonneg _)
      _ = ∑ k : Fin 300, 2 * ∑ m : Fin 300, ∑ l : Fin 150, |Q.coefficient s m l| :=
          sum_congr rfl fun k _ ↦ by
            rw [sum_comm, mul_sum]
            exact sum_congr rfl fun m _ ↦ by rw [mul_sum]
      _ = 300 * (2 * ∑ m : Fin 300, ∑ l : Fin 150, |Q.coefficient s m l|) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
      _ ≤ 600 * B := by linarith [h.budget]

/-- **The numerators of the second radial derivative**: `-ω² numₘₗ` with the frequency `ω` of
the radial mode `m`, with budget `600² B`. -/
theorem Encodes.radialSecond {E : Expansion 300 150} {s : Fin 6} {num : ℕ → ℕ → ℤ} {B : ℝ}
    (h : Encodes E s num B) :
    Encodes E.radialSecond s (fun m l ↦ -(((E.radial s).index m : ℤ) ^ 2 * num m l))
      (600 ^ 2 * B) where
  coefficient m l := by
    change -((E.radial s).frequency m ^ 2) * E.coefficient s m l = _
    rw [h.coefficient m l, ← TrigFamily.cast_index]
    push_cast
    ring
  budget := by
    have hf : ∀ m : Fin 300, (E.radial s).frequency m ^ 2 ≤ 600 ^ 2 := fun m ↦ by
      have h1 := (E.radial s).abs_frequency_le m.isLt
      have h0 := ((E.radial s).frequency_mem m).1
      rw [abs_of_nonneg h0] at h1
      norm_num at h1
      nlinarith
    calc ∑ m : Fin 300, ∑ l : Fin 150, |E.radialSecond.coefficient s m l|
        ≤ ∑ m : Fin 300, ∑ l : Fin 150, 600 ^ 2 * |E.coefficient s m l| :=
          sum_le_sum fun m _ ↦ sum_le_sum fun l _ ↦ by
            change |-((E.radial s).frequency m ^ 2) * E.coefficient s m l| ≤ _
            rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
            exact mul_le_mul_of_nonneg_right (hf m) (abs_nonneg _)
      _ = 600 ^ 2 * ∑ m : Fin 300, ∑ l : Fin 150, |E.coefficient s m l| := by
          simp only [mul_sum]
      _ ≤ 600 ^ 2 * B := mul_le_mul_of_nonneg_left h.budget (by norm_num)

/-- **The numerators of the second angular derivative**: `-ω² numₘₗ` with the frequency `ω` of
the angular mode `l`, with budget `300² B`. -/
theorem Encodes.angularSecond {E : Expansion 300 150} {s : Fin 6} {num : ℕ → ℕ → ℤ} {B : ℝ}
    (h : Encodes E s num B) :
    Encodes E.angularSecond s (fun m l ↦ -(((E.angular s).index l : ℤ) ^ 2 * num m l))
      (300 ^ 2 * B) where
  coefficient m l := by
    change -((E.angular s).frequency l ^ 2) * E.coefficient s m l = _
    rw [h.coefficient m l, ← TrigFamily.cast_index]
    push_cast
    ring
  budget := by
    have hf : ∀ l : Fin 150, (E.angular s).frequency l ^ 2 ≤ 300 ^ 2 := fun l ↦ by
      have h1 := (E.angular s).abs_frequency_le l.isLt
      have h0 := ((E.angular s).frequency_mem l).1
      rw [abs_of_nonneg h0] at h1
      norm_num at h1
      nlinarith
    calc ∑ m : Fin 300, ∑ l : Fin 150, |E.angularSecond.coefficient s m l|
        ≤ ∑ m : Fin 300, ∑ l : Fin 150, 300 ^ 2 * |E.coefficient s m l| :=
          sum_le_sum fun m _ ↦ sum_le_sum fun l _ ↦ by
            change |-((E.angular s).frequency l ^ 2) * E.coefficient s m l| ≤ _
            rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
            exact mul_le_mul_of_nonneg_right (hf l) (abs_nonneg _)
      _ = 300 ^ 2 * ∑ m : Fin 300, ∑ l : Fin 150, |E.coefficient s m l| := by
          simp only [mul_sum]
      _ ≤ 300 ^ 2 * B := mul_le_mul_of_nonneg_left h.budget (by norm_num)

/-- The weights `quotientSeq x` against a row are the terms `x` against the row of the
quotient: `∑ₘ quotientSeq x m · cₘ = ∑ₖ xₖ ∑ₘ w(k, m) cₘ`. -/
theorem sum_quotientSeq_mul (x c : ℕ → ℤ) :
    ∑ m ∈ range 300, quotientSeq x m * c m =
      ∑ k ∈ range 300, x k * ∑ m ∈ range 300, quotientWeight k m * c m := by
  calc ∑ m ∈ range 300, quotientSeq x m * c m
      = ∑ m ∈ range 300, ∑ k ∈ range 300, x k * (quotientWeight k m * c m) :=
        sum_congr rfl fun m hm ↦ by
          rw [quotientSeq_eq_sum x (mem_range.mp hm), sum_mul]
          exact sum_congr rfl fun k _ ↦ by
            rw [Int.cast_id]
            ring
    _ = ∑ k ∈ range 300, ∑ m ∈ range 300, x k * (quotientWeight k m * c m) := sum_comm
    _ = _ := sum_congr rfl fun k _ ↦ by rw [mul_sum]

/-! ### The tables of a certificate and the expansion that they evaluate -/

/-- **Sound tables.** The lookup of the setup is sound for the mesh `N`, its coefficient rows
fit their slots with numerators at most `2¹²⁸`, and its stored angular rows are the rows of the
angular modes at the nodes `J · stride` of the lookup. -/
structure Sound (S : Setup) (N stride : ℕ) : Prop where
  /-- The lookup is sound. -/
  trig : TrigSound S.trig N
  /-- Every coefficient row fits `150` slots of `222` bits. -/
  rows_lt : ∀ s, ∀ m < 300, S.rows s m < 2 ^ (222 * 150)
  /-- Every numerator is at most `2 ^ 128` in absolute value. -/
  rows_abs : ∀ s, ∀ m < 300, ∀ l < 150, (signedSlot 222 l (S.rows s m)).natAbs ≤ 2 ^ 128
  /-- The stored angular rows are the rows of the angular modes. -/
  ang : ∀ s, ∀ l < 150, S.ang s l = angularRow S.trig (S.angular s) S.count stride l

/-- **The setup evaluates the expansion `E`**: `num s` are the numerators of the entry `s` of
`E` with budget `B`, the families of `E` are those of the setup, and the weights of the radial
stage against the stored rows are the radial terms against the numerators. -/
structure Evaluates (S : Setup) (E : Expansion 300 150) (num : Fin 6 → ℕ → ℕ → ℤ) (B : ℝ) :
    Prop where
  /-- The numerators of every entry. -/
  encodes : ∀ s, Encodes E s (num s) B
  /-- The radial family of `E` is that of the setup. -/
  radial : ∀ s, E.radial s = S.radial
  /-- The angular families of `E` are those of the setup. -/
  angular : ∀ s, E.angular s = S.angular s
  /-- The radial stage, for any radial terms `x`. -/
  scalar : ∀ (x : ℕ → ℕ → ℤ) (s : Fin 6), ∀ l < 150, ∀ I,
    ∑ m ∈ range 300, cond S.hat (quotientSeq (x I)) (x I) m * signedSlot 222 l (S.rows s m) =
      ∑ k ∈ range 300, x I k * num s k l

/-- **A setup without quotient evaluates the expansion of its rows.** -/
theorem evaluates_of_rows {S : Setup} {Q : Expansion 300 150} (hhat : S.hat = false)
    (hrad : ∀ s, Q.radial s = S.radial) (hang : ∀ s, Q.angular s = S.angular s)
    (hcoef : ∀ s (m : Fin 300) (l : Fin 150),
      Q.coefficient s m l = (signedSlot 222 l (S.rows s m) : ℝ) / 2 ^ 128)
    {B : ℕ} (hB : ∀ s, ∑ m ∈ range 300, ∑ l ∈ range 150,
      |(signedSlot 222 l (S.rows s m) : ℝ)| ≤ (B : ℝ) * 2 ^ 128) :
    Evaluates S Q (fun s m l ↦ signedSlot 222 l (S.rows s m)) B where
  encodes s := encodes_of_rows (hcoef s) (hB s)
  radial := hrad
  angular := hang
  scalar x s l _ I := by
    rw [hhat]
    rfl

/-- **A setup with quotient evaluates `Q̂`**, the quotient by `cos t` of the expansion `Q` of
its rows, with the radial family `cos(2k t)`. -/
theorem evaluates_hat {S : Setup} {Q : Expansion 300 150} (hhat : S.hat = true)
    (hrad : S.radial = .cosEven) (hang : ∀ s, Q.angular s = S.angular s)
    (hcoef : ∀ s (m : Fin 300) (l : Fin 150),
      Q.coefficient s m l = (signedSlot 222 l (S.rows s m) : ℝ) / 2 ^ 128)
    {B : ℕ} (hB : ∀ s, ∑ m ∈ range 300, ∑ l ∈ range 150,
      |(signedSlot 222 l (S.rows s m) : ℝ)| ≤ (B : ℝ) * 2 ^ 128) :
    Evaluates S Q.hat
      (fun s k l ↦ ∑ m ∈ range 300, quotientWeight k m * signedSlot 222 l (S.rows s m))
      (600 * B) where
  encodes s := (encodes_of_rows (hcoef s) (hB s)).hat
  radial _ := hrad.symm
  angular := hang
  scalar x s l _ I := by
    rw [hhat]
    exact sum_quotientSeq_mul (x I) fun m ↦ signedSlot 222 l (S.rows s m)

namespace Evaluates

variable {S : Setup} {N stride : ℕ} {E : Expansion 300 150} {num : Fin 6 → ℕ → ℕ → ℤ} {B : ℝ}

private theorem natAbs_radialScalar_le (hS : Sound S N stride) (second : Bool) (I : ℕ) {m : ℕ}
    (hm : m < 300) : (radialScalar S.trig S.radial S.hat second I m).natAbs ≤
      cond second (600 ^ 3 * (2 ^ 40 + 1)) (600 * (2 ^ 40 + 1)) := by
  have h := abs_radialScalar_le hS.trig S.radial S.hat second I hm
  rw [Int.abs_eq_natAbs] at h
  cases second <;> simp only [Bool.cond_false, Bool.cond_true] at h ⊢ <;> exact_mod_cast h

/-- **The row of values, as integers**: slot `J` of the row of the entry `s` on the line `I` is
the two-stage sum of the values of the radial modes at the node `I`, the numerators of the
evaluated expansion and the values of the angular modes at the node `J · stride`. -/
theorem signedSlot_value (hE : Evaluates S E num B) (hS : Sound S N stride) (s : Fin 6) (I : ℕ)
    {J : ℕ} (hJ : J < S.count) :
    signedSlot 256 J (S.value s I) = ∑ l ∈ range 150,
      (∑ k ∈ range 300, trigEntry S.trig S.radial k I * num s k l) *
        trigEntry S.trig (S.angular s) l (J * stride) := by
  have hsc : ∀ m < 300, (radialScalar S.trig S.radial S.hat false I m).natAbs ≤
      600 * (2 ^ 40 + 1) := fun m hm ↦ natAbs_radialScalar_le hS false I hm
  have ha : 600 * (2 ^ 40 + 1) ≤ 2 ^ 68 := by norm_num
  have hU := fun l (hl : l < 150) ↦
    natAbs_signedSlot_radialRow_le (hS.rows_lt s) (hS.rows_abs s) hsc ha hl
  unfold Setup.value
  rw [signedSlot_nodeRow (A := fun l J ↦ trigEntry S.trig (S.angular s) l (J * stride))
    (hS.ang s) (fun l _ J _ ↦ natAbs_trigEntry_le hS.trig _ _ _) hU (by norm_num) hJ]
  refine sum_congr rfl fun l hl ↦ ?_
  rw [signedSlot_radialRow (hS.rows_lt s) (hS.rows_abs s) hsc ha (mem_range.mp hl)]
  exact congrArg (· * trigEntry S.trig (S.angular s) l (J * stride))
    (hE.scalar (radialTerm S.trig S.radial false) s l (mem_range.mp hl) I)

/-- **The row of the second radial derivative, as integers**: the two-stage sum with the
numerators multiplied by `-ω²` for the frequency of the radial mode. -/
theorem signedSlot_radialSecond (hE : Evaluates S E num B) (hS : Sound S N stride) (s : Fin 6)
    (I : ℕ) {J : ℕ} (hJ : J < S.count) :
    signedSlot 256 J (S.radialSecond s I) = ∑ l ∈ range 150,
      (∑ k ∈ range 300,
        trigEntry S.trig S.radial k I * -((S.radial.index k : ℤ) ^ 2 * num s k l)) *
          trigEntry S.trig (S.angular s) l (J * stride) := by
  have hsc : ∀ m < 300, (radialScalar S.trig S.radial S.hat true I m).natAbs ≤
      600 ^ 3 * (2 ^ 40 + 1) := fun m hm ↦ natAbs_radialScalar_le hS true I hm
  have ha : 600 ^ 3 * (2 ^ 40 + 1) ≤ 2 ^ 68 := by norm_num
  have hU := fun l (hl : l < 150) ↦
    natAbs_signedSlot_radialRow_le (hS.rows_lt s) (hS.rows_abs s) hsc ha hl
  unfold Setup.radialSecond
  rw [signedSlot_nodeRow (A := fun l J ↦ trigEntry S.trig (S.angular s) l (J * stride))
    (hS.ang s) (fun l _ J _ ↦ natAbs_trigEntry_le hS.trig _ _ _) hU (by norm_num) hJ]
  refine sum_congr rfl fun l hl ↦ ?_
  rw [signedSlot_radialRow (hS.rows_lt s) (hS.rows_abs s) hsc ha (mem_range.mp hl)]
  refine congrArg (· * trigEntry S.trig (S.angular s) l (J * stride))
    ((hE.scalar (radialTerm S.trig S.radial true) s l (mem_range.mp hl) I).trans ?_)
  exact sum_congr rfl fun k _ ↦ by
    change -((S.radial.index k : ℤ) ^ 2 * trigEntry S.trig S.radial k I) * num s k l = _
    ring

/-- **The row of the second angular derivative, as integers**: the two-stage sum with the
numerators multiplied by `-ω²` for the frequency of the angular mode. -/
theorem signedSlot_angularSecond (hE : Evaluates S E num B) (hS : Sound S N stride) (s : Fin 6)
    (I : ℕ) {J : ℕ} (hJ : J < S.count) :
    signedSlot 256 J (S.angularSecond s I) = ∑ l ∈ range 150,
      (∑ k ∈ range 300,
        trigEntry S.trig S.radial k I * -(((S.angular s).index l : ℤ) ^ 2 * num s k l)) *
          trigEntry S.trig (S.angular s) l (J * stride) := by
  have hsc : ∀ m < 300, (radialScalar S.trig S.radial S.hat false I m).natAbs ≤
      600 * (2 ^ 40 + 1) := fun m hm ↦ natAbs_radialScalar_le hS false I hm
  have ha : 600 * (2 ^ 40 + 1) ≤ 2 ^ 68 := by norm_num
  have hU := fun l (hl : l < 150) ↦
    natAbs_signedSlot_radialRow_le (hS.rows_lt s) (hS.rows_abs s) hsc ha hl
  have hu : 300 * (600 * (2 ^ 40 + 1)) * 2 ^ 128 ≤ 2 ^ 188 := by norm_num
  have hU' : ∀ l < 150, (signedSlot 222 l (angularScale (S.angular s)
      (radialRow (S.rows s) (radialScalar S.trig S.radial S.hat false I)))).natAbs ≤
        300 ^ 2 * 2 ^ 188 := fun l hl ↦ by
    rw [signedSlot_angularScale (S.angular s) hU hu hl, Int.natAbs_neg, Int.natAbs_mul,
      Int.natAbs_pow, Int.natAbs_natCast]
    have h1 : (S.angular s).index l ≤ 300 := by
      have := (S.angular s).index_le l
      omega
    exact Nat.mul_le_mul (Nat.pow_le_pow_left h1 2) ((hU l hl).trans hu)
  unfold Setup.angularSecond
  rw [signedSlot_nodeRow (A := fun l J ↦ trigEntry S.trig (S.angular s) l (J * stride))
    (hS.ang s) (fun l _ J _ ↦ natAbs_trigEntry_le hS.trig _ _ _) hU' (by norm_num) hJ]
  refine sum_congr rfl fun l hl ↦ ?_
  rw [signedSlot_angularScale (S.angular s) hU hu (mem_range.mp hl),
    signedSlot_radialRow (hS.rows_lt s) (hS.rows_abs s) hsc ha (mem_range.mp hl)]
  refine congrArg (· * trigEntry S.trig (S.angular s) l (J * stride)) ?_
  have h := hE.scalar (radialTerm S.trig S.radial false) s l (mem_range.mp hl) I
  rw [show (∑ m ∈ range 300, radialScalar S.trig S.radial S.hat false I m *
    signedSlot 222 l (S.rows s m)) = ∑ k ∈ range 300, trigEntry S.trig S.radial k I * num s k l
    from h, mul_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun k _ ↦ by ring

/-- **The row of values holds the entries of the expansion** at the nodes of the line, up to
`evalError B`, at the scale `2²⁰⁸`. -/
theorem abs_value_sub_le (hE : Evaluates S E num B) (hS : Sound S N stride) (s : Fin 6) (I : ℕ)
    {J : ℕ} (hJ : J < S.count) :
    |(signedSlot 256 J (S.value s I) : ℝ) / 2 ^ 208 -
        E.normalizedEntry s (node N I) (node N (J * stride))| ≤ evalError B := by
  rw [hE.signedSlot_value hS s I hJ]
  exact (hE.encodes s).abs_sub_le
    (fun m _ ↦ by rw [hE.radial s]; exact abs_trigEntry_sub_le hS.trig _ _ _)
    (fun l _ ↦ by rw [hE.angular s]; exact abs_trigEntry_sub_le hS.trig _ _ _)

/-- **The row of the second radial derivative holds `∂tt` of the entries** at the nodes of the
line, up to `evalError (600² B)`. -/
theorem abs_radialSecond_sub_le (hE : Evaluates S E num B) (hS : Sound S N stride) (s : Fin 6)
    (I : ℕ) {J : ℕ} (hJ : J < S.count) :
    |(signedSlot 256 J (S.radialSecond s I) : ℝ) / 2 ^ 208 -
        E.radialSecond.normalizedEntry s (node N I) (node N (J * stride))| ≤
      evalError (600 ^ 2 * B) := by
  rw [hE.signedSlot_radialSecond hS s I hJ]
  have henc := (hE.encodes s).radialSecond
  rw [hE.radial s] at henc
  exact henc.abs_sub_le
    (fun m _ ↦ by
      change |(trigEntry S.trig S.radial m I : ℝ) - 2 ^ 40 * (E.radial s).mode m (node N I)| ≤ 1
      rw [hE.radial s]
      exact abs_trigEntry_sub_le hS.trig _ _ _)
    (fun l _ ↦ by
      change |(trigEntry S.trig (S.angular s) l (J * stride) : ℝ) -
        2 ^ 40 * (E.angular s).mode l (node N (J * stride))| ≤ 1
      rw [hE.angular s]
      exact abs_trigEntry_sub_le hS.trig _ _ _)

/-- **The row of the second angular derivative holds `∂θθ` of the entries** at the nodes of the
line, up to `evalError (300² B)`. -/
theorem abs_angularSecond_sub_le (hE : Evaluates S E num B) (hS : Sound S N stride) (s : Fin 6)
    (I : ℕ) {J : ℕ} (hJ : J < S.count) :
    |(signedSlot 256 J (S.angularSecond s I) : ℝ) / 2 ^ 208 -
        E.angularSecond.normalizedEntry s (node N I) (node N (J * stride))| ≤
      evalError (300 ^ 2 * B) := by
  rw [hE.signedSlot_angularSecond hS s I hJ]
  have henc := (hE.encodes s).angularSecond
  rw [hE.angular s] at henc
  exact henc.abs_sub_le
    (fun m _ ↦ by
      change |(trigEntry S.trig S.radial m I : ℝ) - 2 ^ 40 * (E.radial s).mode m (node N I)| ≤ 1
      rw [hE.radial s]
      exact abs_trigEntry_sub_le hS.trig _ _ _)
    (fun l _ ↦ by
      change |(trigEntry S.trig (S.angular s) l (J * stride) : ℝ) -
        2 ^ 40 * (E.angular s).mode l (node N (J * stride))| ≤ 1
      rw [hE.angular s]
      exact abs_trigEntry_sub_le hS.trig _ _ _)

end Evaluates

/-! ### The tests at a node -/

/-- The quadratic form of the symmetric matrix of six entries, written out. -/
theorem sum_sum_symmetricMatrixFromSix (c : Fin 6 → ℝ) (v : Fin 3 → ℝ) :
    ∑ a, ∑ b, symmetricMatrixFromSix c a b * v a * v b =
      v 0 ^ 2 * c 0 + 2 * v 0 * v 1 * c 1 + 2 * v 0 * v 2 * c 2 + v 1 ^ 2 * c 3 +
        2 * v 1 * v 2 * c 4 + v 2 ^ 2 * c 5 := by
  rw [quadForm_symmetricMatrixFromSix_eq_sum, Fin.sum_univ_six]
  rfl

/-- The quadratic form of the matrix of six numbers over `2²⁰⁸` is the form of the six numbers
over `2²⁰⁸`. -/
theorem dotProduct_symmetricMatrixFromSix_div (c : Fin 6 → ℝ) (v : Fin 3 → ℝ) :
    v ⬝ᵥ symmetricMatrixFromSix (fun s ↦ c s / 2 ^ 208) *ᵥ v =
      (∑ a, ∑ b, symmetricMatrixFromSix c a b * v a * v b) / 2 ^ 208 := by
  rw [← CAS.Analysis.Matrix.sum_sum_mul_mul_eq_dotProduct_mulVec, sum_sum_symmetricMatrixFromSix,
    sum_sum_symmetricMatrixFromSix]
  ring

/-- The signed slot as a real number. -/
theorem cast_signedSlot (w k x : ℕ) :
    ((signedSlot w k x : ℤ) : ℝ) = (slot w k x : ℝ) - (slotBias w : ℝ) := by
  unfold signedSlot
  push_cast
  ring

/-- A slot of a block of `64` slots is the slot of the row. -/
theorem signedSlot_block (x J : ℕ) :
    signedSlot 256 (J % 64) (slot (256 * 64) (J / 64) x) = signedSlot 256 J x := by
  unfold signedSlot
  rw [slot_slot_mul (Nat.mod_lt J (by norm_num)) x, Nat.div_add_mod]

/-- **A passing test at all nodes** gives the test at the block and the slot of every node. -/
theorem allNodes_spec {count : ℕ} {test : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    {x₀ x₁ x₂ x₃ x₄ x₅ : ℕ} (h : allNodes count test x₀ x₁ x₂ x₃ x₄ x₅ = true) {J : ℕ}
    (hJ : J < count) :
    test (slot (256 * 64) (J / 64) x₀) (slot (256 * 64) (J / 64) x₁)
      (slot (256 * 64) (J / 64) x₂) (slot (256 * 64) (J / 64) x₃) (slot (256 * 64) (J / 64) x₄)
      (slot (256 * 64) (J / 64) x₅) (J % 64) = true := by
  unfold allNodes at h
  have hb : J / 64 < Nat.add (Nat.div count 64) 1 :=
    Nat.lt_succ_of_le (Nat.div_le_div_right hJ.le)
  have h1 := natAll_spec (natAll_spec h hb) (Nat.mod_lt J (by norm_num : 0 < 64))
  rcases Bool.or_eq_true_iff.mp h1 with h2 | h2
  · have h3 : count ≤ 64 * (J / 64) + J % 64 := Nat.le_of_ble_eq_true h2
    rw [Nat.div_add_mod] at h3
    omega
  · exact h2

/-- **Sylvester's test for `C - τ I`.** If the lower test passes at slot `j` of six rows, the
symmetric matrix `C` of their signed slots satisfies `τ |v|² ≤ vᵀ C v`. -/
theorem le_quadForm_of_vertexLower {τ j : ℕ} {xs : Fin 6 → ℕ}
    (h : vertexLower τ (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) j = true) (v : Fin 3 → ℝ) :
    (τ : ℝ) * ∑ i, v i ^ 2 ≤
      ∑ a, ∑ b, symmetricMatrixFromSix (fun s ↦ (signedSlot 256 j (xs s) : ℝ)) a b *
        v a * v b := by
  have hd : slotBias 256 < slot 256 j (xs 0) - τ ∧ slotBias 256 < slot 256 j (xs 3) - τ ∧
      slotBias 256 < slot 256 j (xs 5) - τ := by
    have h' := h
    simp only [vertexLower, sylvester3SlotCheck, Bool.and_eq_true, Nat.blt_eq, Nat.sub_eq] at h'
    exact ⟨h'.1.1.1.1, h'.1.1.1.2, h'.1.1.2⟩
  have key := quadForm_nonneg_of_sylvester3SlotCheck h v
  have key' : 0 ≤ ∑ a, ∑ b, symmetricMatrixFromSix
      (![((slot 256 j (xs 0) - τ : ℕ) : ℝ) - (slotBias 256 : ℕ),
        (slot 256 j (xs 1) : ℝ) - (slotBias 256 : ℕ), (slot 256 j (xs 2) : ℝ) - (slotBias 256 : ℕ),
        ((slot 256 j (xs 3) - τ : ℕ) : ℝ) - (slotBias 256 : ℕ),
        (slot 256 j (xs 4) : ℝ) - (slotBias 256 : ℕ),
        ((slot 256 j (xs 5) - τ : ℕ) : ℝ) - (slotBias 256 : ℕ)] : Fin 6 → ℝ) a b * v a * v b := key
  rw [sum_sum_symmetricMatrixFromSix] at key' ⊢
  change 0 ≤ v 0 ^ 2 * (((slot 256 j (xs 0) - τ : ℕ) : ℝ) - (slotBias 256 : ℕ)) +
    2 * v 0 * v 1 * ((slot 256 j (xs 1) : ℝ) - (slotBias 256 : ℕ)) +
    2 * v 0 * v 2 * ((slot 256 j (xs 2) : ℝ) - (slotBias 256 : ℕ)) +
    v 1 ^ 2 * (((slot 256 j (xs 3) - τ : ℕ) : ℝ) - (slotBias 256 : ℕ)) +
    2 * v 1 * v 2 * ((slot 256 j (xs 4) : ℝ) - (slotBias 256 : ℕ)) +
    v 2 ^ 2 * (((slot 256 j (xs 5) - τ : ℕ) : ℝ) - (slotBias 256 : ℕ)) at key'
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at key'
  simp only [cast_signedSlot, Fin.sum_univ_three]
  linear_combination key'

/-- **Sylvester's test for `τ I - C`.** If the upper test passes at slot `j` of six rows, the
symmetric matrix `C` of their signed slots satisfies `vᵀ C v ≤ τ |v|²`. -/
theorem quadForm_le_of_vertexUpper {τ j : ℕ} {xs : Fin 6 → ℕ}
    (h : vertexUpper τ (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) j = true) (v : Fin 3 → ℝ) :
    ∑ a, ∑ b, symmetricMatrixFromSix (fun s ↦ (signedSlot 256 j (xs s) : ℝ)) a b * v a * v b ≤
      (τ : ℝ) * ∑ i, v i ^ 2 := by
  have hlt : ∀ s, slot 256 j (xs s) < 2 ^ 256 := fun s ↦ slot_lt 256 j (xs s)
  have key := quadForm_nonneg_of_sylvester3SlotCheck h v
  have key' : 0 ≤ ∑ a, ∑ b, symmetricMatrixFromSix
      (![((τ + 2 ^ 256 - slot 256 j (xs 0) : ℕ) : ℝ) - (slotBias 256 : ℕ),
        ((2 ^ 256 - slot 256 j (xs 1) : ℕ) : ℝ) - (slotBias 256 : ℕ),
        ((2 ^ 256 - slot 256 j (xs 2) : ℕ) : ℝ) - (slotBias 256 : ℕ),
        ((τ + 2 ^ 256 - slot 256 j (xs 3) : ℕ) : ℝ) - (slotBias 256 : ℕ),
        ((2 ^ 256 - slot 256 j (xs 4) : ℕ) : ℝ) - (slotBias 256 : ℕ),
        ((τ + 2 ^ 256 - slot 256 j (xs 5) : ℕ) : ℝ) - (slotBias 256 : ℕ)] : Fin 6 → ℝ) a b *
        v a * v b := key
  rw [sum_sum_symmetricMatrixFromSix] at key' ⊢
  change 0 ≤ v 0 ^ 2 * (((τ + 2 ^ 256 - slot 256 j (xs 0) : ℕ) : ℝ) - (slotBias 256 : ℕ)) +
    2 * v 0 * v 1 * (((2 ^ 256 - slot 256 j (xs 1) : ℕ) : ℝ) - (slotBias 256 : ℕ)) +
    2 * v 0 * v 2 * (((2 ^ 256 - slot 256 j (xs 2) : ℕ) : ℝ) - (slotBias 256 : ℕ)) +
    v 1 ^ 2 * (((τ + 2 ^ 256 - slot 256 j (xs 3) : ℕ) : ℝ) - (slotBias 256 : ℕ)) +
    2 * v 1 * v 2 * (((2 ^ 256 - slot 256 j (xs 4) : ℕ) : ℝ) - (slotBias 256 : ℕ)) +
    v 2 ^ 2 * (((τ + 2 ^ 256 - slot 256 j (xs 5) : ℕ) : ℝ) - (slotBias 256 : ℕ)) at key'
  have h0 := hlt 0
  have h1 := hlt 1
  have h2 := hlt 2
  have h3 := hlt 3
  have h4 := hlt 4
  have h5 := hlt 5
  rw [Nat.cast_sub (by omega), Nat.cast_sub h1.le, Nat.cast_sub h2.le, Nat.cast_sub (by omega),
    Nat.cast_sub h4.le, Nat.cast_sub (by omega)] at key'
  have hβ : ((slotBias 256 : ℕ) : ℝ) = 2 ^ 255 := by
    rw [slotBias_succ 255]
    norm_num
  simp only [cast_signedSlot, Fin.sum_univ_three]
  push_cast at key'
  rw [hβ] at key' ⊢
  linear_combination key'

/-- **The test of a Frobenius norm.** If the test passes at slot `j` of six rows and the six
real numbers `e` are within `η / σ` of the signed slots over `σ`, the symmetric matrix of `e`
has Frobenius norm at most `D / σ`. -/
theorem frobenius_le_of_frobCheck {η D j : ℕ} {xs : Fin 6 → ℕ}
    (h : frobCheck η D (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) j = true) {e : Fin 6 → ℝ}
    {σ : ℝ} (hσ : 0 < σ)
    (he : ∀ s, |e s - (signedSlot 256 j (xs s) : ℝ) / σ| ≤ (η : ℝ) / σ) :
    ∑ a, ∑ b, symmetricMatrixFromSix e a b ^ 2 ≤ ((D : ℝ) / σ) ^ 2 := by
  rw [sum_sq_symmetricMatrixFromSix]
  have hb : ∀ s, e s ^ 2 ≤
      ((biasedAbs (slotBias 256) (slot 256 j (xs s)) + η : ℕ) : ℝ) ^ 2 / σ ^ 2 := fun s ↦ by
    have h1 := abs_sub_abs_le_abs_sub (e s) ((signedSlot 256 j (xs s) : ℝ) / σ)
    rw [abs_div, abs_of_pos hσ] at h1
    have h2 : |((signedSlot 256 j (xs s) : ℤ) : ℝ)| =
        ((biasedAbs (slotBias 256) (slot 256 j (xs s)) : ℕ) : ℝ) := by
      have := cast_biasedAbs (slotBias 256) (slot 256 j (xs s))
      rw [← Int.cast_abs]
      unfold signedSlot
      exact_mod_cast this.symm
    have h3 : |e s| ≤ ((biasedAbs (slotBias 256) (slot 256 j (xs s)) + η : ℕ) : ℝ) / σ := by
      push_cast
      rw [add_div, ← h2]
      linarith [he s]
    rw [← sq_abs, ← div_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  have hc : ((biasedAbs (slotBias 256) (slot 256 j (xs 0)) + η : ℕ) : ℝ) ^ 2 +
      ((biasedAbs (slotBias 256) (slot 256 j (xs 3)) + η : ℕ) : ℝ) ^ 2 +
      ((biasedAbs (slotBias 256) (slot 256 j (xs 5)) + η : ℕ) : ℝ) ^ 2 +
      2 * (((biasedAbs (slotBias 256) (slot 256 j (xs 1)) + η : ℕ) : ℝ) ^ 2 +
        ((biasedAbs (slotBias 256) (slot 256 j (xs 2)) + η : ℕ) : ℝ) ^ 2 +
        ((biasedAbs (slotBias 256) (slot 256 j (xs 4)) + η : ℕ) : ℝ) ^ 2) ≤ (D : ℝ) ^ 2 := by
    have h1 := Nat.le_of_ble_eq_true h
    simp only [sqAbs, Nat.add_eq, Nat.mul_eq] at h1
    have h2 := (Nat.cast_le (α := ℝ)).mpr h1
    push_cast at h2 ⊢
    nlinarith [h2]
  rw [div_pow, le_div_iff₀ (by positivity)]
  have hσ2 : (0 : ℝ) < σ ^ 2 := by positivity
  have h0 := (le_div_iff₀ hσ2).mp (hb 0)
  have h1 := (le_div_iff₀ hσ2).mp (hb 1)
  have h2 := (le_div_iff₀ hσ2).mp (hb 2)
  have h3 := (le_div_iff₀ hσ2).mp (hb 3)
  have h4 := (le_div_iff₀ hσ2).mp (hb 4)
  have h5 := (le_div_iff₀ hσ2).mp (hb 5)
  nlinarith [h0, h1, h2, h3, h4, h5, hc]

/-! ### The tests of a line -/

namespace Evaluates

variable {S : Setup} {N stride : ℕ} {E : Expansion 300 150} {num : Fin 6 → ℕ → ℕ → ℤ} {B : ℝ}

/-- The matrix of the expansion at a node is within `evalError B`, entry by entry, of the
matrix of the stored values over `2²⁰⁸`. -/
theorem abs_normalizedMatrix_sub_le (hE : Evaluates S E num B) (hS : Sound S N stride) (I : ℕ)
    {J : ℕ} (hJ : J < S.count) (i j : Fin 3) :
    |E.normalizedMatrix (node N I) (node N (J * stride)) i j -
        symmetricMatrixFromSix (fun s ↦ (signedSlot 256 J (S.value s I) : ℝ) / 2 ^ 208) i j| ≤
      evalError B := by
  have key := fun s ↦ hE.abs_value_sub_le hS s I hJ
  fin_cases i <;> fin_cases j <;> (rw [abs_sub_comm]; exact key _)

/-- At a node of the line `I`, the form of the matrix of the evaluated expansion is within
`3 evalError B |v|²` of the form of the stored integers over `2²⁰⁸`. -/
theorem abs_dotProduct_sub_le (hE : Evaluates S E num B) (hS : Sound S N stride) (I : ℕ)
    {J : ℕ} (hJ : J < S.count) (v : Fin 3 → ℝ) :
    |v ⬝ᵥ E.normalizedMatrix (node N I) (node N (J * stride)) *ᵥ v -
        (∑ a, ∑ b, symmetricMatrixFromSix (fun s ↦ (signedSlot 256 J (S.value s I) : ℝ)) a b *
          v a * v b) / 2 ^ 208| ≤ 3 * evalError B * ∑ i, v i ^ 2 := by
  have h := abs_dotProduct_mulVec_sub_le_of_abs_le_const
    (hE.abs_normalizedMatrix_sub_le hS I hJ) v
  rw [Fintype.card_fin, dotProduct_symmetricMatrixFromSix_div,
    ← CAS.Analysis.Matrix.sum_sq_eq_dotProduct v] at h
  exact_mod_cast h

/-- **A passing lower test on a line.** At every node of the line `I`, the matrix `Q` of the
evaluated expansion `E` satisfies `(τ / 2²⁰⁸ - 3 evalError B) |v|² ≤ vᵀ Q v`. -/
theorem le_dotProduct_of_lineLower (hE : Evaluates S E num B) (hS : Sound S N stride)
    {τ I : ℕ} (h : S.lineLower τ I = true) {J : ℕ} (hJ : J < S.count) (v : Fin 3 → ℝ) :
    ((τ : ℝ) / 2 ^ 208 - 3 * evalError B) * (v ⬝ᵥ v) ≤
      v ⬝ᵥ E.normalizedMatrix (node N I) (node N (J * stride)) *ᵥ v := by
  have hq := le_quadForm_of_vertexLower
    (xs := fun s ↦ slot (256 * 64) (J / 64) (S.value s I)) (allNodes_spec h hJ) v
  simp only [signedSlot_block] at hq
  have hpert := (abs_le.mp (hE.abs_dotProduct_sub_le hS I hJ v)).1
  have hC := div_le_div_of_nonneg_right hq (by positivity : (0 : ℝ) ≤ 2 ^ 208)
  rw [← CAS.Analysis.Matrix.sum_sq_eq_dotProduct v, sub_mul, div_mul_eq_mul_div]
  linarith

/-- **A passing upper test on a line.** At every node of the line `I`, the matrix `Q` of the
evaluated expansion `E` satisfies `vᵀ Q v ≤ (τ / 2²⁰⁸ + 3 evalError B) |v|²`. -/
theorem dotProduct_le_of_lineUpper (hE : Evaluates S E num B) (hS : Sound S N stride)
    {τ I : ℕ} (h : S.lineUpper τ I = true) {J : ℕ} (hJ : J < S.count) (v : Fin 3 → ℝ) :
    v ⬝ᵥ E.normalizedMatrix (node N I) (node N (J * stride)) *ᵥ v ≤
      ((τ : ℝ) / 2 ^ 208 + 3 * evalError B) * (v ⬝ᵥ v) := by
  have hq := quadForm_le_of_vertexUpper
    (xs := fun s ↦ slot (256 * 64) (J / 64) (S.value s I)) (allNodes_spec h hJ) v
  simp only [signedSlot_block] at hq
  have hpert := (abs_le.mp (hE.abs_dotProduct_sub_le hS I hJ v)).2
  have hC := div_le_div_of_nonneg_right hq (by positivity : (0 : ℝ) ≤ 2 ^ 208)
  rw [← CAS.Analysis.Matrix.sum_sq_eq_dotProduct v, add_mul, div_mul_eq_mul_div]
  linarith

/-- **A passing test of the second derivatives on a line.** At every node of the line `I`, the
Frobenius norms of `∂tt` and `∂θθ` of the matrix of the evaluated expansion are at most
`D₀ / 2²⁰⁸` and `D₁ / 2²⁰⁸`, when the error radii `η₀`, `η₁` of the test cover the errors of
the values. -/
theorem frobenius_le_of_lineSecond (hE : Evaluates S E num B) (hS : Sound S N stride)
    {η₀ D₀ η₁ D₁ I : ℕ} (hη₀ : evalError (600 ^ 2 * B) ≤ (η₀ : ℝ) / 2 ^ 208)
    (hη₁ : evalError (300 ^ 2 * B) ≤ (η₁ : ℝ) / 2 ^ 208)
    (h : S.lineSecond η₀ D₀ η₁ D₁ I = true) {J : ℕ} (hJ : J < S.count) :
    ∑ a, ∑ b, E.radialSecond.normalizedMatrix (node N I) (node N (J * stride)) a b ^ 2 ≤
        ((D₀ : ℝ) / 2 ^ 208) ^ 2 ∧
      ∑ a, ∑ b, E.angularSecond.normalizedMatrix (node N I) (node N (J * stride)) a b ^ 2 ≤
        ((D₁ : ℝ) / 2 ^ 208) ^ 2 := by
  unfold Setup.lineSecond at h
  obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.mp h
  constructor
  · refine frobenius_le_of_frobCheck
      (xs := fun s ↦ slot (256 * 64) (J / 64) (S.radialSecond s I))
      (e := fun s ↦ E.radialSecond.normalizedEntry s (node N I) (node N (J * stride)))
      (allNodes_spec h0 hJ) (by positivity) fun s ↦ ?_
    rw [signedSlot_block, abs_sub_comm]
    exact (hE.abs_radialSecond_sub_le hS s I hJ).trans hη₀
  · refine frobenius_le_of_frobCheck
      (xs := fun s ↦ slot (256 * 64) (J / 64) (S.angularSecond s I))
      (e := fun s ↦ E.angularSecond.normalizedEntry s (node N I) (node N (J * stride)))
      (allNodes_spec h1 hJ) (by positivity) fun s ↦ ?_
    rw [signedSlot_block, abs_sub_comm]
    exact (hE.abs_angularSecond_sub_le hS s I hJ).trans hη₁

end Evaluates

end Compensation

end NavierStokes.Nonuniqueness.Exact
