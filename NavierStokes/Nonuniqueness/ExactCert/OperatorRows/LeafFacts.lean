/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.NodeVectors
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.RowNear
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.AngularNear
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs

/-!
# What every leaf of the November record needs: fits, entry bounds and sizes

## Motivation

The 27 leaves and the two pressure rows of a mesh row of the row program of (4.77) of
arXiv:2509.25116v3 (p. 43) are series of a vector of scalars on stored angular rows. Each of
their records (`OpLeafNear`, `OpPressNear`) asks for the same side facts: the stored rows have
no bit past their slots, the entries of the vector are small enough for the series to fit, and
the sum of the absolute values of the leaf is at most the cap that the kernel checked. Which
statements serve all leaves at once?

## The idea

The stored angular rows are read through a mask, so as natural numbers they are less than
`2^(224 n)` for their `n` slots. The guards of the kernel bound every entry of every vector by
`2^(g - 1)` for its guard width `g`, and no width exceeds `104`: every entry is at most
`2^103`. The kernel checked the sum of the absolute values of every leaf and of every pressure
row against a cap, on the packed row; the check reads that sum correctly once the entries are
at most `2^300` in absolute value, which is far above every entry. So the size of a leaf is
its cap over its grid, and the size of a pressure row is `2^235`. Last, every leaf theorem
asks for one record `SeriesNear` of its series: the two numbers of the vector of scalars
(`opVec_colsNear`, `opProfVec_colsNear`), the size of the stored rows of the family and their
distance `2^-81` from exact rows. It is stated once for a series of a field and once for a
series of the profile.

## Main results

One example (the November data).

* `opKernel_lam_lt`, `opKernel_plam_lt`: the stored angular rows, as natural numbers, are less
  than `2^(224 · 601)` and `2^(224 · 1401)`: no bit past their slots.
* `opScalarGuard_le`: no guard width of the 23 vectors exceeds `104`.
  `abs_opVecRow_field_le`, `abs_opVecRow_prof_le`: every entry of a vector of a field or of
  the profile is at most `2^103`, at every row of the mesh.
* `opLeaf_size`: for a leaf that is a packed row with entries of absolute value at most
  `2^300`, the absolute values of the entries over the grid of the leaf sum to at most
  `opLeafSize l`.
* `opPress_size`: for a pressure row that is a packed row with entries of absolute value at
  most `2^300`, the absolute values of the entries sum to at most `2^235`.
* `opLeafRow_of_le`, `opLeafEps_nonneg`, `opLeafSize_nonneg`: the integers of a leaf index
  from `27` on are zero, and the two numbers of a leaf are not negative.
* `opSeriesNear_field`, `opSeriesNear_field_of_eq`, `opSeriesNear_prof`: the record `SeriesNear`
  of the series of a vector on a family of stored rows whose entries in the program lie
  within `2^-81` of exact rows `R` (or are equal to them), with the numbers `opVecErr v`,
  `opVecSize v` of the vector and the factor `opLamFScale f` or `opLamPScale f` of the rows.

## Relations

`abs_opVecRow_le`, `opVec_colsNear`, `opProfVec_colsNear` (`NodeVectors.lean`),
`opKernel_lam_rows`, `opKernel_plam_rows`, `abs_signedSlot_opKernel_lam_div_sub_le`,
`abs_signedSlot_opKernel_plam_div_sub_le` (`AngularNear.lean`), `SeriesNear.of_colsNear`,
`abs_sub_le_of_eq` (`Exact/InverseResidual/OperatorVecSums.lean`),
`OperatorKernel.vecLen_of_lt`, `vecLen_of_le` (`Exact/InverseResidual/OperatorVecSpec.lean`),
`opKernel_sizeGuards` (`Instance.lean`), `opKernel_W_gt`, `opKernel_nX_mul_lt`,
`opKernel_caps_cast`, `opKernel_sum_abs_le` (`RowNear.lean`),
`OperatorKernel.sum_abs_leaf_div_le` (`Exact/InverseResidual/OperatorRowNear.lean`), SymLean's
`slotLookup_eq`, `slot_lt`; the definitions `opLeafRow`, `opLeafEps`, `opLeafSize`
(`NodeDefs.lean`). Used by `LeafRounded.lean`, `LeafMoved.lean` and `EvenResidualBound.lean`.

## What stays open

Nothing here.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.Determinant (betaNode)

/-! ### The stored angular rows -/

/-- The stored angular rows of the fields are less than `2^(224 · 601)`: each is read through
a mask of that width. -/
theorem opKernel_lam_lt (f l : ℕ) : opKernel.lam f l < 2 ^ (opKernel.W₂ * opKernel.nA) := by
  have e : opKernel.W₂ * opKernel.nA = 224 * 601 := rfl
  have h : ∀ lit : ℕ, slotLookup (224 * 601) 0 8 lit l < 2 ^ (224 * 601) := fun lit ↦ by
    rw [slotLookup_eq]
    exact slot_lt _ _ _
  rw [e]
  exact h _

/-- The stored angular rows of the profile are less than `2^(224 · 1401)`: each is read
through a mask of that width. -/
theorem opKernel_plam_lt (f l : ℕ) : opKernel.plam f l < 2 ^ (opKernel.W₂ * opKernel.nP) := by
  have e : opKernel.W₂ * opKernel.nP = 224 * 1401 := rfl
  have h : ∀ lit : ℕ, slotLookup (224 * 1401) 0 9 lit l < 2 ^ (224 * 1401) := fun lit ↦ by
    rw [slotLookup_eq]
    exact slot_lt _ _ _
  rw [e]
  exact h _

/-! ### The entries of the vectors -/

/-- No guard width of the 23 vectors exceeds `104`. -/
theorem opScalarGuard_le {v : ℕ} (hv : v < 23) : opScalarGuard v - 1 ≤ 103 := by
  interval_cases v <;> decide

/-- **Every entry of a vector of a field is at most `2^103`**, at every row of the mesh: the
guard of the kernel, whose width is at most `104`. -/
theorem abs_opVecRow_field_le {a : ℕ} (ha : a ≤ 1410) {v : ℕ} (hv : v < 17) {j l : ℕ}
    (hj : j < 18) (hl : l < 150) : |opVecRow a v (150 * j + l)| ≤ 2 ^ 103 := by
  have hq : 150 * j + l < opKernel.vecLen v := by
    rw [opKernel.vecLen_of_lt hv, show opKernel.nF = 2700 from rfl]
    omega
  exact (abs_opVecRow_le ha (by omega) hq).trans
    (pow_le_pow_right₀ (by norm_num) (opScalarGuard_le (by omega)))

/-- **Every entry of a vector of the profile is at most `2^103`**, at every row of the mesh. -/
theorem abs_opVecRow_prof_le {a : ℕ} (ha : a ≤ 1410) {v : ℕ} (h17 : 17 ≤ v) (hv : v < 23)
    {l : ℕ} (hl : l < 350) : |opVecRow a v l| ≤ 2 ^ 103 := by
  have hq : l < opKernel.vecLen v := by
    rw [opKernel.vecLen_of_le h17]
    exact hl
  exact (abs_opVecRow_le ha hv hq).trans (pow_le_pow_right₀ (by norm_num) (opScalarGuard_le hv))

/-! ### The sizes from the caps of the kernel -/

/-- **The size of a leaf from the cap of the kernel.** If the leaf `l < 27` of the field `j` at
the mesh row `a` is the packed row of integers of absolute value at most `2^300`, then the sum
of their absolute values over the grid of the leaf is at most `opLeafSize l`. -/
theorem opLeaf_size {a j l : ℕ} (ha : a ≤ 1410) (hj : j < 18) (hl : l < 27) {c : ℕ → ℤ}
    (hp : opKernel.leaf a j l = zPack opKernel.W (opLeafLen 150 350 l) c)
    (hc : ∀ q < opLeafLen 150 350 l, |c q| ≤ 2 ^ 300) :
    ∑ q ∈ range (opLeafLen 150 350 l), |(c q : ℝ) / 2 ^ opLeafScale l| ≤ opLeafSize l :=
  opKernel.sum_abs_leaf_div_le hp opKernel_W_gt hc opKernel_nX_mul_lt
    ((opKernel_sizeGuards ha hj).1 l hl)

/-- **The size of a pressure row from the cap of the kernel.** If the pressure row `k < 2` of
the field `j` at the mesh row `a` is the packed row of integers of absolute value at most
`2^300`, then the sum of their absolute values is at most `2^235`. -/
theorem opPress_size {a j k : ℕ} (ha : a ≤ 1410) (hj : j < 18) (hk : k < 2) {c : ℕ → ℤ}
    (hp : opKernel.pressRow a j k = zPack opKernel.W (2 * (2 * 150) + 1) c)
    (hc : ∀ q < 2 * (2 * 150) + 1, |c q| ≤ 2 ^ 300) :
    ∑ q ∈ range (2 * (2 * 150) + 1), |c q| ≤ 2 ^ 235 := by
  have hn : 2 * (2 * 150) + 1 ≤ opKernel.nX := by
    rw [show opKernel.nX = 2003 from rfl]
    norm_num
  have hcap := (opKernel_sizeGuards ha hj).2.2 k hk
  rw [hp] at hcap
  exact opKernel_sum_abs_le hn hc opKernel_caps_cast.2 hcap

/-! ### The names of the leaves past the 27th, and the signs of the two numbers -/

/-- The integers of a leaf index from `27` on are zero. -/
theorem opLeafRow_of_le (a j : ℕ) {l : ℕ} (hl : 27 ≤ l) (q : ℕ) : opLeafRow a j l q = 0 := by
  rw [← Nat.sub_add_cancel hl]
  rfl

/-- The distances `opLeafEps` are not negative. -/
theorem opLeafEps_nonneg (l : ℕ) : 0 ≤ opLeafEps l := by
  unfold opLeafEps
  split_ifs <;> positivity

/-- The sizes `opLeafSize` are not negative. -/
theorem opLeafSize_nonneg (l : ℕ) : 0 ≤ opLeafSize l :=
  div_nonneg (Nat.cast_nonneg _) (by positivity)

/-! ### The record of a series from the record of its vector -/

/-- **The numbers of a series of a field.** For the vector `v < 17` of the field `j` at the
node `a` and the family `f < 13` of stored rows, let every entry `angEntry` of the family
over `2^80` lie within `2^-81` of the entry of exact rows `R` (`hR`). Then the series has the
record `SeriesNear` against the exact vector `opVecExact j β_a v` and the rows `R`, with the
numbers `opVecErr v`, `opVecSize v` of the vector, the factor `opLamFScale f` of the stored
rows and the distance `2^-81`. That the stored rows hold the integers `angEntry` is used in
the proof (`abs_signedSlot_opKernel_lam_div_sub_le`, `AngularNear.lean`). -/
theorem opSeriesNear_field (a : ℕ) (j : Fin 18) {v f : ℕ} (hv : v < 17) (hf : f < 13)
    {R : Fin 150 → ℕ → ℝ}
    (hR : ∀ c : Fin 150, ∀ k < 601,
      |(angEntry opBinomField 80 150 f c k : ℝ) / 2 ^ 80 - R c k| ≤ 1 / 2 ^ 81) :
    SeriesNear 80 80 601 (fun c ↦ opVecRow a v (150 * j + c))
      (fun c k ↦ signedSlot 224 k (opKernel.lam f c)) (opVecExact j (betaNode 1410 a) v) R
      (opVecErr v) (opVecSize v) (opLamFScale f) (1 / 2 ^ 81) := by
  have hrows : ∀ c : Fin 150, ∑ k ∈ range 601,
      |signedSlot 224 k (opKernel.lam f c)| ≤ opLamFScale f * 2 ^ 80 := fun c ↦
    opKernel_lam_rows hf c.isLt
  have hnear : ∀ c : Fin 150, ∀ k < 601,
      |(signedSlot 224 k (opKernel.lam f c) : ℝ) / 2 ^ 80 - R c k| ≤ 1 / 2 ^ 81 :=
    fun c k hk ↦ abs_signedSlot_opKernel_lam_div_sub_le hf c hk (hR c k hk)
  have h0 : (0 : ℤ) ≤ opLamFScale f := by
    unfold opLamFScale
    positivity
  exact SeriesNear.of_colsNear (b := 80) (n := 601)
    (s := fun c ↦ opVecRow a v (150 * j + c))
    (Λ := fun c k ↦ signedSlot 224 k (opKernel.lam f c)) (R := R) (opVec_colsNear a j hv)
    hrows h0 hnear (by positivity)

/-- **The numbers of a series of a field on a family with exact entries**: the statement of
`opSeriesNear_field` when every entry `angEntry` of the family over `2^80` is the entry of the
exact rows `R` (the families `6` to `12`). -/
theorem opSeriesNear_field_of_eq (a : ℕ) (j : Fin 18) {v f : ℕ} (hv : v < 17) (hf : f < 13)
    {R : Fin 150 → ℕ → ℝ}
    (hR : ∀ c : Fin 150, ∀ k < 601, (angEntry opBinomField 80 150 f c k : ℝ) / 2 ^ 80 = R c k) :
    SeriesNear 80 80 601 (fun c ↦ opVecRow a v (150 * j + c))
      (fun c k ↦ signedSlot 224 k (opKernel.lam f c)) (opVecExact j (betaNode 1410 a) v) R
      (opVecErr v) (opVecSize v) (opLamFScale f) (1 / 2 ^ 81) :=
  opSeriesNear_field a j hv hf fun c k hk ↦ abs_sub_le_of_eq (hR c k hk) (by positivity)

/-- **The numbers of a series of the profile.** The statement of `opSeriesNear_field` for the
vector `17 ≤ v < 23` of the profile at the node `a` and the family `f < 7` of its stored rows,
whose entries in the program are the entries `angEntry` of the family `opProfileKind f`: the
record `SeriesNear` against `opProfVecExact β_a v` and the rows `R`, with the factor
`opLamPScale f`. -/
theorem opSeriesNear_prof (a : ℕ) {v f : ℕ} (h17 : 17 ≤ v) (hv : v < 23) (hf : f < 7)
    {R : Fin 350 → ℕ → ℝ}
    (hR : ∀ c : Fin 350, ∀ k < 1401,
      |(angEntry opBinomProfile 80 350 (opProfileKind f) c k : ℝ) / 2 ^ 80 - R c k| ≤
        1 / 2 ^ 81) :
    SeriesNear 80 80 1401 (opVecRow a v) (opProfLam f) (opProfVecExact (betaNode 1410 a) v) R
      (opVecErr v) (opVecSize v) (opLamPScale f) (1 / 2 ^ 81) := by
  have hrows : ∀ c : Fin 350, ∑ k ∈ range 1401, |opProfLam f c k| ≤ opLamPScale f * 2 ^ 80 :=
    fun c ↦ by
    unfold opProfLam
    exact opKernel_plam_rows hf c.isLt
  have hnear : ∀ c : Fin 350, ∀ k < 1401,
      |(opProfLam f c k : ℝ) / 2 ^ 80 - R c k| ≤ 1 / 2 ^ 81 := fun c k hk ↦ by
    unfold opProfLam
    exact abs_signedSlot_opKernel_plam_div_sub_le hf c hk (hR c k hk)
  have h0 : (0 : ℤ) ≤ opLamPScale f := by
    unfold opLamPScale
    positivity
  exact SeriesNear.of_colsNear (b := 80) (n := 1401) (s := opVecRow a v) (Λ := opProfLam f)
    (R := R) (opProfVec_colsNear a h17 hv) hrows h0 hnear (by positivity)

end NavierStokes.Nonuniqueness.Exact.November
