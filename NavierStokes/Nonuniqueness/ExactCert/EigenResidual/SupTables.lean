/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.ExactTables
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.NormSums
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.FirstNorms
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.TrigPoly2CosineMoments
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Mesh

/-!
# Tables with the size of a stored odd field and their moments

## Motivation

The cover of the quadrant by cells bounds `cos² β ∑_k U_k²` from its node values and from the
coefficient moments `∑ |c| k^a l^b` of three tables with the values `cos β · U_k`
(`Eigenpair.CandidateCoefficients.norm_cartesianVelocity_le_of_grid`). Which tables have
moments that a certificate can bound by sums over the stored coefficients?

## The idea

The velocity table `U_k` is the table of the first column plus the table of the later columns.
The first column has the values `f(β) cos θ`, `g(β) sin θ` and `0`, with
`f = ∑ a_m cos ((2m+1)β)` and `g = ∑ b_m cos ((2m+1)β)`. Level 8 builds its table through a
change of basis; here it is written as single modes with the coefficients `a_m`, `b_m`
(`firstModes`), which has the same values. The later columns are sums of single modes by their
definition. A single mode with the frequencies `(k, l)` and the coefficient `c` has the moment
`k^a l^b |c|`, so the moments of both parts are weighted sums of the absolute values of the
arrays: for the later columns the bound `oddNormSum` of the shape `(array, a, b)` of the (4.66)
certificate, which for packed data rows is a natural number that the kernel adds, and for
column 0 the integer norms of its rows. Multiplying by `cos β` raises a frequency in `β` by at
most one, which gives `moment (cos β · p) a b ≤ ∑_{i ≤ a} (a choose i) moment p i b`.

## Main results

All for every stored odd field (scope: all).

* `oddAngularNorm_nonneg`, `absWeightedSum_le_add_sub`, `oddNormSum_le_add_sub`: `oddNormSum` of
  arrays is at most that of other arrays plus that of the differences.
* `laterArray`, `moment_laterVelocityTrig_le`: the moments of the later tables of a field with
  rational arrays are at most `oddNormSum` of the shape `(laterArray k, a, b)`.
* `moment_laterVelocityTrig_le_of_rows`: the same moments from bounds `Nk`, `Dk` of the two
  natural numbers of the shape, for arrays near packed data rows.
* `columnModes`, `eval_columnModes`, `moment_columnModes_le`, `sum_mul_abs_le_of_rows`,
  `moment_columnModes_le_of_rows`: the table of single modes of column 0 of an array, its
  values, and its moments from the integer norm of data rows.
* `firstModes`, `firstModes_zero`, `firstModes_one`, `firstModes_two`, `eval_firstModes`,
  `moment_firstModes_two`: the first column as single modes, with the values of the tables of
  level 8; the swirl table is zero, and so are its moments.
* `supTable`, `eval_supTable`: `cos β` times the sum of the first modes and the later tables,
  with the values `cos β · U_k`.
* `moment_supTable_le`, `supTable_moments_le`: the moments of `supTable k` from those of its two
  parts, and the five moments that the cover reads.

## Relations

Uses the staged `PDE.Analysis.TrigPoly2.moment_cosβ_mul_le`, `moment_sum_monomial_le`,
`isFrequencyOp_iterate` (`Upstream/PDEAtlas/.../TrigPoly2CosineMoments.lean`), PDEAtlas's
`moment_add_le`, `moment_sum_le`, `moment_map`, `l1Norm_iterate_dβ_dθ`, the tables and bounds
`l1Norm_apply_radialTable_le`, `l1Norm_apply_polarTable_le`, `l1Norm_apply_swirlTable_le`,
`oddNormSum` of `EigenResidual.TableNorms`, `oddNormSum_dataArray_eq`, `oddNormSum_le_of_abs_le`
of `EigenResidual.NormSums`, the maps `laterVelocityTrig_zero_eq_map` to `_two_eq_map` of
`EigenResidual.ExactTables`, the values `eval_firstVelocityTrig_zero` to `_two` and
`firstColumnSum` of `EigenResidual.ExactVars`, `firstData` of `EigenResidual.FirstScalars`,
and `firstNormSum`, `sum_abs_firstData_mul` of
`EigenResidual.FirstNorms`. `EigenResidual.SupMoments` evaluates the bounds for the November
eigenfunction. Level 8 computes the moments of `cos β` times the tables of its even fields
exactly (`Profile/FiniteRank/EvenSup/Moments.lean`).

## What stays open

The bound of the moments of `cos β · p` is not sharp, and the weights of `oddNormSum` are those
of the (4.66) certificate. The three statements on `oddNormSum` are general facts about the
definitions of `EigenResidual.TableNorms` and belong there; a move rebuilds the checked norms
of the (4.66) certificate.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.Residual
open NavierStokes.Nonuniqueness.FiniteRank (cosMode)

variable {M L : ℕ}

/-! ### Weighted sums of arrays -/

/-- The weighted norm `∑_j (2j+1)^e c_{l,j}` of a cosine series of the odd layout is
nonnegative. -/
theorem oddAngularNorm_nonneg (L e l : ℕ) : 0 ≤ oddAngularNorm L e l :=
  sum_nonneg fun _ _ ↦ by positivity

/-- A weighted sum of absolute values is at most the sum for another array plus the sum for
the difference, for nonnegative weights in `l`. -/
theorem absWeightedSum_le_add_sub {R : Type} [Field R] [Algebra R ℝ] {M' : ℕ}
    (x d : Fin M' → Fin L → R) (wβ : ℕ → ℕ) {wθ : ℕ → ℝ} (hθ : ∀ l, 0 ≤ wθ l) :
    absWeightedSum x wβ wθ ≤ absWeightedSum d wβ wθ + absWeightedSum (x - d) wβ wθ := by
  simp only [absWeightedSum, ← sum_add_distrib, ← add_mul]
  refine sum_le_sum fun m _ ↦ sum_le_sum fun l _ ↦
    mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg _) (hθ l))
  have h := abs_add_le (algebraMap R ℝ (d m l)) (algebraMap R ℝ ((x - d) m l))
  have e : d m l + (x - d) m l = x m l := by rw [Pi.sub_apply, Pi.sub_apply, add_sub_cancel]
  rwa [← _root_.map_add, e] at h

/-- **The bound of a shape is subadditive.** For all rational arrays and every shape
`(k, a, b)`: `oddNormSum` of the arrays `r`, `p`, `s`, `q` is at most that of `r'`, `p'`, `s'`,
`q'` plus that of the four differences. -/
theorem oddNormSum_le_add_sub (r r' : Fin M → Fin L → ℚ) (p p' : Fin (M + 1) → Fin L → ℚ)
    (s s' q q' : Fin M → Fin L → ℚ) (k : OddArray) (a b : ℕ) :
    oddNormSum r p s q k a b ≤
      oddNormSum r' p' s' q' k a b + oddNormSum (r - r') (p - p') (s - s') (q - q') k a b := by
  cases k
  · exact absWeightedSum_le_add_sub r r' _ fun l ↦ oddAngularNorm_nonneg L b l
  · exact absWeightedSum_le_add_sub p p' _ fun l ↦ oddAngularNorm_nonneg L (b + 1) l
  · exact absWeightedSum_le_add_sub s s' _ fun l ↦ Nat.cast_nonneg _
  · exact absWeightedSum_le_add_sub q q' _ fun l ↦ Nat.cast_nonneg _

/-! ### The later tables -/

/-- The array that the velocity table `k` of the later columns reads: radial, polar, swirl. -/
def laterArray (k : Fin 3) : OddArray := ![OddArray.radial, OddArray.polar, OddArray.swirl] k

/-- **The moments of the later tables.** For a stored odd field whose later radial, later
polar and swirl arrays are the rational arrays `r`, `p`, `s`, every component `k` and all
orders `(a, b)`: the moment `∑ |c| k^a l^b` of the velocity table `k` of the later columns is
at most the bound `oddNormSum` of the shape `(laterArray k, a, b)`. The array `q` is not read. -/
theorem moment_laterVelocityTrig_le (B : Eigenpair.CandidateCoefficients M L)
    {r : Fin M → Fin L → ℚ} {p : Fin (M + 1) → Fin L → ℚ} {s : Fin M → Fin L → ℚ}
    (hr : B.laterRadial = fun m l ↦ (r m l : ℝ)) (hp : B.laterPolar = fun m l ↦ (p m l : ℝ))
    (hs : B.swirl = fun m l ↦ (s m l : ℝ)) (q : Fin M → Fin L → ℚ) (k : Fin 3) (a b : ℕ) :
    (B.laterVelocityTrig k).moment a b ≤ oddNormSum r p s q (laterArray k) a b := by
  have hf : ∀ c : ℚ, algebraMap ℝ ℝ (algebraMap ℚ ℝ c) = algebraMap ℚ ℝ c := fun _ ↦ rfl
  have h0 : (B.laterVelocityTrig 0).moment a b ≤ oddNormSum r p s q .radial a b := by
    rw [laterVelocityTrig_zero_eq_map B hr, moment_map _ hf, ← l1Norm_iterate_dβ_dθ]
    exact l1Norm_apply_radialTable_le (isFrequencyOp_iterate a b) r
  have h1 : (B.laterVelocityTrig 1).moment a b ≤ oddNormSum r p s q .polar a b := by
    rw [laterVelocityTrig_one_eq_map B hp, moment_map _ hf, ← l1Norm_iterate_dβ_dθ]
    exact l1Norm_apply_polarTable_le (isFrequencyOp_iterate a b) p
  have h2 : (B.laterVelocityTrig 2).moment a b ≤ oddNormSum r p s q .swirl a b := by
    rw [laterVelocityTrig_two_eq_map B hs, moment_map _ hf, ← l1Norm_iterate_dβ_dθ]
    exact l1Norm_apply_swirlTable_le (isFrequencyOp_iterate a b) s
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

/-- **The moments of the later tables from data rows.** Let the later radial, later polar and
swirl arrays of a stored odd field be the rational arrays `r`, `p`, `s`, within `ηR`, `ηP`,
`ηS` of the arrays of packed data rows, and let `num e l` be the numerators of the weighted
angular norms. If `Nk` is at least the weighted sum of the data rows of the shape
`(laterArray k, a, b)` and `Dk` at least the product of its two sums of weights, then the
moment of order `(a, b)` of the later table `k` is at most `Nk` over `2^(120 + shift)` plus the
distance of its array from the rows times `Dk` over `2^shift`. The pressure array is not read:
`ηA ≥ 0` is any number and `prRow` any rows. -/
theorem moment_laterVelocityTrig_le_of_rows (B : Eigenpair.CandidateCoefficients M L)
    {r : Fin M → Fin L → ℚ} {p : Fin (M + 1) → Fin L → ℚ} {s : Fin M → Fin L → ℚ}
    (hr : B.laterRadial = fun m l ↦ (r m l : ℝ)) (hp : B.laterPolar = fun m l ↦ (p m l : ℝ))
    (hs : B.swirl = fun m l ↦ (s m l : ℝ)) {num : ℕ → ℕ → ℕ}
    (hnum : ∀ e, ∀ l < L, oddAngularNorm L e l = (num e l : ℝ) / 2 ^ (4 * L))
    (radRow polRow swRow prRow : ℕ → ℕ) {ηR ηP ηS ηA : ℝ} (h0R : 0 ≤ ηR) (h0P : 0 ≤ ηP)
    (h0S : 0 ≤ ηS) (h0A : 0 ≤ ηA)
    (hR : ∀ m l, |(((r - dataArray L M radRow) m l : ℚ) : ℝ)| ≤ ηR)
    (hP : ∀ m l, |(((p - dataArray L (M + 1) polRow) m l : ℚ) : ℝ)| ≤ ηP)
    (hS : ∀ m l, |(((s - dataArray L M swRow) m l : ℚ) : ℝ)| ≤ ηS)
    (k : Fin 3) (a b : ℕ) {Nk Dk : ℕ}
    (hN : oddNormNumerator L M num radRow polRow swRow prRow (laterArray k) a b ≤ Nk)
    (hD : oddNormDelta L M num (laterArray k) a b ≤ Dk) :
    (B.laterVelocityTrig k).moment a b ≤
      (Nk : ℝ) / 2 ^ (120 + oddNormShift L (laterArray k)) +
        oddNormEta ηR ηP ηS ηA (laterArray k) * (Dk : ℝ) / 2 ^ oddNormShift L (laterArray k) := by
  refine (moment_laterVelocityTrig_le B hr hp hs (dataArray L M prRow) k a b).trans ?_
  refine (oddNormSum_le_add_sub r (dataArray L M radRow) p (dataArray L (M + 1) polRow) s
    (dataArray L M swRow) (dataArray L M prRow) (dataArray L M prRow) (laterArray k) a b).trans
    (add_le_add ?_ ?_)
  · rw [oddNormSum_dataArray_eq hnum]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hN) (by positivity)
  · refine (oddNormSum_le_of_abs_le hnum hR hP hS (ηA := ηA)
      (fun m l ↦ by rw [sub_self, Pi.zero_apply, Pi.zero_apply, Rat.cast_zero, abs_zero]
                    exact h0A) (laterArray k) a b).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hD)
      (oddNormEta_nonneg h0R h0P h0S h0A _)) (by positivity)

/-! ### Column 0 as single modes -/

/-- The table of single modes of column 0 of an array `c` with `n ≤ M + 1` rows:
`∑_m c m 0 · cos ((2m+1)β) · t(θ)` with `t = cos θ` for `j = 0` and `t = sin θ` for `j = 1`. The
sum over `l` keeps the column `l = 0`; the table is zero if there is no column. -/
def columnModes (j : Fin 2) {n : ℕ} (hn : n ≤ M + 1) (c : Fin n → Fin L → ℝ) :
    TrigPoly2 (2 * M + 3) (2 * L) ℝ :=
  ∑ l : Fin L, ∑ m : Fin n, monomial 0 j ⟨2 * m + 1, by have := m.isLt; omega⟩
    ⟨1, by have := l.isLt; omega⟩ (if l.val = 0 then c m l else 0)

/-- The value of a single mode `c cos ((2m+1)β)` times `cos θ` or `sin θ`. -/
private theorem eval_firstMode (j : Fin 2) (m : ℕ) (hm : 2 * m + 1 < 2 * M + 3 + 1)
    (hl : 1 < 2 * L + 1) (c β θ : ℝ) :
    (monomial 0 j ⟨2 * m + 1, hm⟩ ⟨1, hl⟩ c : TrigPoly2 (2 * M + 3) (2 * L) ℝ).eval β θ =
      c * cosMode m β * trigMode j θ := by
  rw [eval_monomial, trigMode_zero, Algebra.algebraMap_self, RingHom.id_apply, cosMode]
  push_cast
  rw [one_mul]

/-- **The values of the single modes of column 0**: `(∑_m c m 0 cos ((2m+1)β)) · t(θ)`, for
every array, every `(β, θ)` and both `j`. -/
theorem eval_columnModes (j : Fin 2) {n : ℕ} (hn : n ≤ M + 1) (c : Fin n → Fin L → ℝ)
    (β θ : ℝ) :
    (columnModes j hn c).eval β θ = firstColumnSum c cosMode β * trigMode j θ := by
  rw [columnModes, firstColumnSum, eval_sum, sum_mul]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [eval_sum]
  by_cases hl : l.val = 0
  · rw [ite_eq_left hl, sum_mul]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [eval_firstMode, ite_eq_left hl]
  · rw [ite_eq_right hl, zero_mul]
    refine sum_eq_zero fun m _ ↦ ?_
    rw [eval_firstMode, ite_eq_right hl, zero_mul, zero_mul]

/-- **The moments of the single modes of column 0.** For every array and all orders `(a, b)`:
at most `∑_m (2m+1)^a |c m 0|`. The frequency in `θ` is one, so `b` does not enter. -/
theorem moment_columnModes_le (j : Fin 2) {n : ℕ} (hn : n ≤ M + 1) (c : Fin n → Fin L → ℝ)
    (a b : ℕ) :
    (columnModes j hn c).moment a b ≤ ∑ l : Fin L, ∑ m : Fin n,
      (((2 * (m : ℕ) + 1) ^ a : ℕ) : ℝ) * |if l.val = 0 then c m l else 0| := by
  refine (moment_sum_le _ _ a b).trans (sum_le_sum fun l _ ↦ ?_)
  refine (moment_sum_monomial_le _ _ _ _ _ _ a b).trans (le_of_eq (sum_congr rfl fun m _ ↦ ?_))
  rw [Nat.cast_one, one_pow, mul_one, Algebra.algebraMap_self, RingHom.id_apply, Nat.cast_pow]

/-- **A weighted sum of a column from the integer norm of its data rows.** Let `c m`, `m < n`,
be within `η ≥ 0` of the numbers `firstData rows m` of data rows of one slot, let `w` be
natural weights with `w m ≤ W` for `m < n`, and let `K` be at least the integer norm of the
rows with the weights `w`. Then `∑_m w m |c m| ≤ K / 2^120 + η n W`. -/
theorem sum_mul_abs_le_of_rows {n : ℕ} (rows : ℕ → ℕ) (c : Fin n → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (hc : ∀ m : Fin n, |c m - firstData rows m| ≤ η) (w : ℕ → ℕ) {W K : ℕ}
    (hw : ∀ m < n, w m ≤ W) (hK : firstNormSum n rows w ≤ K) :
    ∑ m : Fin n, (w m : ℝ) * |c m| ≤ (K : ℝ) / 2 ^ 120 + η * ((n * W : ℕ) : ℝ) := by
  have h1 : ∀ m : Fin n, (w m : ℝ) * |c m| ≤
      |firstData rows m| * (w m : ℝ) + η * (W : ℝ) := fun m ↦ by
    have hm : |c m| ≤ |firstData rows m| + η := by
      have := abs_sub_abs_le_abs_sub (c m) (firstData rows m)
      linarith [hc m]
    have hW : (w m : ℝ) ≤ (W : ℝ) := Nat.cast_le.mpr (hw m m.isLt)
    calc (w m : ℝ) * |c m| ≤ (w m : ℝ) * (|firstData rows m| + η) :=
          mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
      _ = |firstData rows m| * (w m : ℝ) + η * (w m : ℝ) := by ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hW hη)
  refine (sum_le_sum fun m _ ↦ h1 m).trans ?_
  have e : (n : ℝ) * (η * (W : ℝ)) = η * ((n * W : ℕ) : ℝ) := by
    push_cast
    ring
  rw [sum_add_distrib, Fin.sum_univ_eq_sum_range (fun m ↦ |firstData rows m| * (w m : ℝ)) n,
    sum_abs_firstData_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, e]
  exact add_le_add (div_le_div_of_nonneg_right (Nat.cast_le.mpr hK) (by positivity)) le_rfl

/-- **The moments of the single modes of column 0 from data rows.** For an array with `L > 0`
columns whose column 0 is within `η ≥ 0` of the numbers of the rows `rows`, and `K` at least
the integer norm of the rows with the weights `(2m+1)^i`: the moment of order `(i, b)` of the
single modes of column 0 is at most `K / 2^120 + η n (2n)^i`. -/
theorem moment_columnModes_le_of_rows (j : Fin 2) {n : ℕ} (hn : n ≤ M + 1)
    (c : Fin n → Fin L → ℝ) (hL : 0 < L) (rows : ℕ → ℕ) {η : ℝ} (hη : 0 ≤ η)
    (hdata : ∀ m : Fin n, |c m ⟨0, hL⟩ - firstData rows m| ≤ η) (i b : ℕ) {K : ℕ}
    (hK : firstNormSum n rows (fun m ↦ (2 * m + 1) ^ i) ≤ K) :
    (columnModes j hn c).moment i b ≤ (K : ℝ) / 2 ^ 120 + η * ((n * (2 * n) ^ i : ℕ) : ℝ) := by
  refine (moment_columnModes_le j hn c i b).trans ?_
  rw [Fintype.sum_eq_single (⟨0, hL⟩ : Fin L) fun l hl ↦ ?_]
  · exact sum_mul_abs_le_of_rows rows (fun m ↦ c m ⟨0, hL⟩) hη hdata (fun m ↦ (2 * m + 1) ^ i)
      (fun m hm ↦ Nat.pow_le_pow_left (by omega) i) hK
  · have h0 : l.val ≠ 0 := fun h ↦ hl (Fin.ext h)
    exact sum_eq_zero fun m _ ↦ by rw [ite_eq_right h0, abs_zero, mul_zero]

/-! ### The first column and the tables of the cover -/

variable (B : Eigenpair.CandidateCoefficients M L)

/-- The first column of a stored odd field as tables of single modes: the radial table
`∑_m a_m cos ((2m+1)β) cos θ` with the radial coefficients of column 0, the polar table
`∑_m b_m cos ((2m+1)β) sin θ` with the overwritten polar coefficients of column 0, and the zero
table for the swirl. -/
def firstModes : Fin 3 → TrigPoly2 (2 * M + 3) (2 * L) ℝ :=
  ![columnModes 0 (Nat.le_succ M) B.radial, columnModes 1 le_rfl B.overwrittenPolar, 0]

/-- The radial table of the first modes is the table of single modes of column 0 of the radial
array. -/
theorem firstModes_zero : firstModes B 0 = columnModes 0 (Nat.le_succ M) B.radial := rfl

/-- The polar table of the first modes is the table of single modes of column 0 of the
overwritten polar array. -/
theorem firstModes_one : firstModes B 1 = columnModes 1 le_rfl B.overwrittenPolar := rfl

/-- The swirl table of the first modes is zero. -/
theorem firstModes_two : firstModes B 2 = 0 := rfl

/-- **The first modes have the values of the first column.** For every stored odd field,
every component and every `(β, θ)`: `f(β) cos θ`, `g(β) sin θ` and `0`. -/
theorem eval_firstModes (k : Fin 3) (β θ : ℝ) :
    (firstModes B k).eval β θ = (B.firstColumn.velocityTrig k).eval β θ := by
  have h0 : (firstModes B 0).eval β θ = (B.firstColumn.velocityTrig 0).eval β θ := by
    rw [eval_firstVelocityTrig_zero, ← trigMode_zero, firstModes_zero, eval_columnModes]
  have h1 : (firstModes B 1).eval β θ = (B.firstColumn.velocityTrig 1).eval β θ := by
    rw [eval_firstVelocityTrig_one, ← trigMode_one, firstModes_one, eval_columnModes]
  have h2 : (firstModes B 2).eval β θ = (B.firstColumn.velocityTrig 2).eval β θ := by
    rw [eval_firstVelocityTrig_two, firstModes_two, eval_zero]
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

/-- The swirl table of the first modes is zero, so its moments are zero. -/
theorem moment_firstModes_two (a b : ℕ) : (firstModes B 2).moment a b = 0 := by
  rw [firstModes_two]
  simp [moment]

/-- The tables of the cover of the quadrant: `cos β` times the sum of the first modes and the
later table. -/
def supTable (k : Fin 3) : TrigPoly2 (1 + (2 * M + 3)) (0 + 2 * L) ℝ :=
  (cosβ : TrigPoly2 1 0 ℝ).mul (firstModes B k + B.laterVelocityTrig k)

/-- **The tables of the cover have the values `cos β · U_k`**, for every stored odd field,
every component and every `(β, θ)`. -/
theorem eval_supTable (k : Fin 3) (β θ : ℝ) :
    (supTable B k).eval β θ = Real.cos β *
      (B.firstColumn.velocityTrig k + B.laterVelocityTrig k).eval β θ := by
  rw [supTable, eval_mul, eval_cosβ, eval_add, eval_add, eval_firstModes]

/-- **The moments of the tables of the cover.** For every stored odd field, every component and
all orders `(a, b)`: the moment of `supTable k` is at most the sum over `i ≤ a` of
`(a choose i)` times the moments of order `(i, b)` of the first modes and of the later table. -/
theorem moment_supTable_le (k : Fin 3) (a b : ℕ) :
    (supTable B k).moment a b ≤ ∑ i ∈ range (a + 1), (a.choose i : ℝ) *
      ((firstModes B k).moment i b + (B.laterVelocityTrig k).moment i b) :=
  (moment_cosβ_mul_le _ a b).trans (sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (moment_add_le _ _ i b) (Nat.cast_nonneg _))

/-- **The five moments that the cover reads.** For every stored odd field and every component
`k`: from bounds `F0`, `F1`, `F2` of the moments of orders `(0, b)`, `(1, 0)`, `(2, 0)` of the
first modes and bounds `V00`, `V10`, `V20`, `V01`, `V02` of the moments of the later table, the
moments of `supTable k` of the orders `(0, 0)`, `(1, 0)`, `(2, 0)`, `(0, 1)`, `(0, 2)`. -/
theorem supTable_moments_le (k : Fin 3) {F0 F1 F2 V00 V10 V20 V01 V02 : ℝ}
    (hF0 : ∀ b, (firstModes B k).moment 0 b ≤ F0) (hF1 : (firstModes B k).moment 1 0 ≤ F1)
    (hF2 : (firstModes B k).moment 2 0 ≤ F2)
    (hV00 : (B.laterVelocityTrig k).moment 0 0 ≤ V00)
    (hV10 : (B.laterVelocityTrig k).moment 1 0 ≤ V10)
    (hV20 : (B.laterVelocityTrig k).moment 2 0 ≤ V20)
    (hV01 : (B.laterVelocityTrig k).moment 0 1 ≤ V01)
    (hV02 : (B.laterVelocityTrig k).moment 0 2 ≤ V02) :
    (supTable B k).moment 0 0 ≤ F0 + V00 ∧
      (supTable B k).moment 1 0 ≤ F0 + V00 + (F1 + V10) ∧
      (supTable B k).moment 2 0 ≤ F0 + V00 + 2 * (F1 + V10) + (F2 + V20) ∧
      (supTable B k).moment 0 1 ≤ F0 + V01 ∧ (supTable B k).moment 0 2 ≤ F0 + V02 := by
  have h00 := moment_supTable_le B k 0 0
  have h10 := moment_supTable_le B k 1 0
  have h20 := moment_supTable_le B k 2 0
  have h01 := moment_supTable_le B k 0 1
  have h02 := moment_supTable_le B k 0 2
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.choose_zero_right, Nat.choose_self,
    Nat.choose_one_right, Nat.cast_one, Nat.cast_ofNat, one_mul] at h00 h10 h20 h01 h02
  have f0 := hF0 0
  have f1 := hF0 1
  have f2 := hF0 2
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

end NavierStokes.Nonuniqueness.Exact.EigenResidual
