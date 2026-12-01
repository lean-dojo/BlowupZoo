/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Transport.RowValues
public import NavierStokes.Nonuniqueness.Exact.Transport.RowPairing
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.MassNodes
public import CAS.Numerics.MapNormChecks
public import PDE.Analysis.LinearAlgebra.InnerProduct

/-!
# The form and the trace of a forcing row from the entries of the program

## Motivation

The bound (4.83) of arXiv:2509.25116v3 (p. 43) needs, at every row `β` of the period rule, an
upper bound of the form `c ↦ ∑ₘ ωₘ ∑ₖ (∑ⱼ cⱼ Wⱼₖ(θₘ))²` of the values `W` of the forcing tables
at the nodes of the sine rule, and of the trace of the form of one part. The kernel compares
integer entries with stored integers. Which quadratic form of the stored integers bounds the
form of the row, with which error?

## The idea

At every node the value `s W` is within `δ` of `sin^ε θ / 4` times the cosine series of the
forcing row of the program (`abs_forcingValue_sub_le`). By `(x + y)² ≤ (1 + η) x² + (1 + 1/η) y²`
and the inequality of Cauchy and Schwarz, the form is at most `(1 + η)` times the form of the
rows of the program plus `(1 + 1/η) · 3 n (δ/s)² |c|²`: the sine weights sum to one. The form of
the rows of the program is the quadratic form of the matrix of node sums of weighted products
of two rows, and that node sum is the entry of the program over `4 · 2^{r₀}` up to the error of
the moments (`abs_forcingEntryVal_sub_le`). A form whose matrix is entrywise within `e` of
another differs from its form by at most `n e |c|²`, which is used twice: for the moments, and
for the stored integers, which are within one unit of the entries over `2^r`. The trace is the
sum over the fields of the form of one field, where no inequality of Cauchy and Schwarz is
needed.

## Main results

All for every number of fields, every window, every program of the pairing with level 8's
moment row, all parts and all words that satisfy the listed hypotheses (scope: all).

* `sum_weight_mul_sum_sq_le_of_abs_sub_le`: a weighted sum of squares of combinations from
  approximate values, for one family of weights.
* `sum_sum_mul_mul_rowProduct`: the form of the matrix of node sums of weighted products.
* `sum_weight_sq_le_of_rowEntries`, `sum_weight_sq_le_of_rowEntry`: the form of `n` fields and
  the sum of squares of one field from integer entries.
* `ForcingRowSetup`, `ForcingRowParts`: the hypotheses on the program and on the parts.
* `rowPairError`, `abs_rowValue_sub_le`, `abs_rowEntry_sub_le`: the two errors of a row.
* `rowForm_le_of_entries`: the form of a row is at most `κ cᵀ σ c + ε |c|²` for the stored
  integers `σ`, with `κ = (1 + η) 2^r / (64 s² 2^{2 gx + r₀})`.
* `rowTrace_le_of_entries`: the trace of a row is at most `κ σ_tr + ε_t`.

## Relations

`abs_forcingValue_sub_le`, `rowValueError` (`Exact/Transport/RowValues.lean`);
`LaurentKernel.abs_forcingEntryVal_sub_le`, `rowProduct` (`Exact/Transport/RowPairing.lean`);
`forcingEntryVal`, `pairXVal`, `pairYVal`, `forcingVal`, `forcingVal_eq_zero` (the forcing row
program); `sum_sum_mul_mul_sum_eq` (`Profile/FiniteRank/MassNodes.lean`);
`sum_sum_mul_mul_le_of_abs_sub_le` (SymLean); `PDE.Analysis.norm_add_sq_le_young` (PDEAtlas).
`sum_weight_mul_sum_sq_le_of_abs_sub_le` is the case of one family of weights of
`sum_nodes_sq_le_nodeGramOf` (`Exact/Trial/NodeGram.lean`), proved with its steps. The
conclusions have the shape of the hypotheses `hq`, `ht` of
`November.integral_norm_sq_sum_smul_forcingEven_le_forcingVz`
(`Exact/Transport/ForcingUpper.lean`); the instance is
`ExactCert/ForcingGram/RowBound.lean`.

## What stays open

The hypotheses of `ForcingRowParts` on the forcing rows (parity, symmetry) follow from those of
the parts; that is `Exact/Transport/RowParity.lean`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.Laurent

open PDE.Analysis CAS.Numerics CAS.Analysis Finset

/-! ### Weighted sums of squares from approximate values -/

/-- A weighted sum of a multiple of numbers plus a constant. -/
theorem sum_weight_mul_add_const {ι : Type*} [Fintype ι] (w A : ι → ℝ) (x K : ℝ) :
    ∑ m, w m * (x * A m + K) = x * ∑ m, w m * A m + (∑ m, w m) * K := by
  rw [sum_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun m _ ↦ by ring

/-- A sum of `n` numbers, each at most `κ b j + C`, is at most `κ S + n C` when the `b j` sum
to at most `S` and `κ ≥ 0`. -/
theorem sum_le_of_forall_le_add {n : ℕ} {a b : Fin n → ℝ} {κ C S : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ j, a j ≤ κ * b j + C) (hb : ∑ j, b j ≤ S) : ∑ j, a j ≤ κ * S + n * C := by
  calc ∑ j, a j ≤ ∑ j, (κ * b j + C) := sum_le_sum fun j _ ↦ h j
    _ = κ * ∑ j, b j + n * C := by
        rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ κ * S + n * C := add_le_add (mul_le_mul_of_nonneg_left hb hκ) le_rfl

/-- **A weighted sum of squares of combinations from approximate values.** For nonnegative
weights `w`, values `W` within `δ` of values `V`, every `c` and every `η > 0`:
`∑ₘ wₘ ∑ₖ (∑ⱼ cⱼ Wⱼₖₘ)² ≤ (1 + η) ∑ₘ wₘ ∑ₖ (∑ⱼ cⱼ Vⱼₖₘ)² + (1 + 1/η) (∑ w) |κ| n δ² |c|²`. -/
theorem sum_weight_mul_sum_sq_le_of_abs_sub_le {ι κ : Type*} [Fintype ι] [Fintype κ] {n : ℕ}
    {w : ι → ℝ} (hw : ∀ m, 0 ≤ w m) (W V : Fin n → κ → ι → ℝ) {δ : ℝ}
    (hδ : ∀ j k m, |W j k m - V j k m| ≤ δ) {η : ℝ} (hη : 0 < η) (c : Fin n → ℝ) :
    ∑ m, w m * ∑ k, (∑ j, c j * W j k m) ^ 2 ≤
      (1 + η) * ∑ m, w m * ∑ k, (∑ j, c j * V j k m) ^ 2 +
        (1 + 1 / η) * ((∑ m, w m) * ((Fintype.card κ : ℝ) * (n * δ ^ 2))) * ∑ j, c j ^ 2 := by
  have hterm : ∀ m k, (∑ j, c j * W j k m) ^ 2 ≤
      (1 + η) * (∑ j, c j * V j k m) ^ 2 + (1 + 1 / η) * ((∑ j, c j ^ 2) * (n * δ ^ 2)) := by
    intro m k
    have hsplit : ∑ j, c j * W j k m =
        ∑ j, c j * V j k m + ∑ j, c j * (W j k m - V j k m) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j _ ↦ by ring
    have herr : (∑ j, c j * (W j k m - V j k m)) ^ 2 ≤ (∑ j, c j ^ 2) * (n * δ ^ 2) := by
      calc (∑ j, c j * (W j k m - V j k m)) ^ 2 ≤
            (∑ j, c j ^ 2) * ∑ j, (W j k m - V j k m) ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
        _ ≤ (∑ j, c j ^ 2) * (n * δ ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ ↦ sq_nonneg _)
            calc ∑ j : Fin n, (W j k m - V j k m) ^ 2 ≤ ∑ _j : Fin n, δ ^ 2 :=
                  sum_le_sum fun j _ ↦
                    sq_le_sq' (abs_le.mp (hδ j k m)).1 (abs_le.mp (hδ j k m)).2
              _ = n * δ ^ 2 := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hy : (∑ j, c j * V j k m + ∑ j, c j * (W j k m - V j k m)) ^ 2 ≤
        (1 + η) * (∑ j, c j * V j k m) ^ 2 +
          (1 + 1 / η) * (∑ j, c j * (W j k m - V j k m)) ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs, one_div] using
        PDE.Analysis.norm_add_sq_le_young (∑ j, c j * V j k m)
          (∑ j, c j * (W j k m - V j k m)) hη
    rw [hsplit]
    exact hy.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left herr (by positivity)))
  have hk : ∀ m, ∑ k, (∑ j, c j * W j k m) ^ 2 ≤
      (1 + η) * ∑ k, (∑ j, c j * V j k m) ^ 2 +
        (1 + 1 / η) * ((Fintype.card κ : ℝ) * (n * δ ^ 2)) * ∑ j, c j ^ 2 := by
    intro m
    have e1 : ∑ k, (1 + η) * (∑ j, c j * V j k m) ^ 2 =
        (1 + η) * ∑ k, (∑ j, c j * V j k m) ^ 2 := (mul_sum _ _ _).symm
    have e2 : ∑ _k : κ, (1 + 1 / η) * ((∑ j, c j ^ 2) * (n * δ ^ 2)) =
        (Fintype.card κ : ℝ) * ((1 + 1 / η) * ((∑ j, c j ^ 2) * (n * δ ^ 2))) := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    calc ∑ k, (∑ j, c j * W j k m) ^ 2 ≤ ∑ k, ((1 + η) * (∑ j, c j * V j k m) ^ 2 +
          (1 + 1 / η) * ((∑ j, c j ^ 2) * (n * δ ^ 2))) := sum_le_sum fun k _ ↦ hterm m k
      _ = (1 + η) * ∑ k, (∑ j, c j * V j k m) ^ 2 +
          (1 + 1 / η) * ((Fintype.card κ : ℝ) * (n * δ ^ 2)) * ∑ j, c j ^ 2 := by
          rw [sum_add_distrib, e1, e2]
          ring
  calc ∑ m, w m * ∑ k, (∑ j, c j * W j k m) ^ 2 ≤
        ∑ m, w m * ((1 + η) * ∑ k, (∑ j, c j * V j k m) ^ 2 +
          (1 + 1 / η) * ((Fintype.card κ : ℝ) * (n * δ ^ 2)) * ∑ j, c j ^ 2) :=
        sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hk m) (hw m)
    _ = (1 + η) * ∑ m, w m * ∑ k, (∑ j, c j * V j k m) ^ 2 +
        (1 + 1 / η) * ((∑ m, w m) * ((Fintype.card κ : ℝ) * (n * δ ^ 2))) * ∑ j, c j ^ 2 := by
        rw [sum_weight_mul_add_const]
        ring

/-- **The form of the matrix of node sums of weighted products of rows** is the weighted node
sum of the squares of the combinations of the weighted series, for all weights `w`, nodes `θ`,
rows `f` and coefficients `c`. -/
theorem sum_sum_mul_mul_rowProduct {n P : ℕ} (N : ℕ) (w θ : Fin (P + 1) → ℝ)
    (f : ℕ → ℕ → ℕ → ℤ) (c : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, c i * c j *
        ∑ m, w m * ∑ k : Fin 3, rowProduct N (f i) (f j) (θ m) k =
      ∑ m, w m * ∑ k : Fin 3, (∑ j : Fin n, c j *
        (![1, Real.sin (θ m), Real.sin (θ m)] k *
          laurentCos N (fun q ↦ (f j k q : ℝ)) (θ m))) ^ 2 := by
  have hΓ : ∀ i j : Fin n, ∑ m, w m * ∑ k : Fin 3, rowProduct N (f i) (f j) (θ m) k =
      ∑ x : Fin (P + 1) × Fin 3, w x.1 *
        (![1, Real.sin (θ x.1), Real.sin (θ x.1)] x.2 *
            laurentCos N (fun q ↦ (f i x.2 q : ℝ)) (θ x.1) *
          (![1, Real.sin (θ x.1), Real.sin (θ x.1)] x.2 *
            laurentCos N (fun q ↦ (f j x.2 q : ℝ)) (θ x.1))) := by
    intro i j
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun k _ ↦ congrArg (w m * ·) (rowProduct_eq N (f i) (f j) (θ m) k)
  calc ∑ i : Fin n, ∑ j : Fin n, c i * c j *
        ∑ m, w m * ∑ k : Fin 3, rowProduct N (f i) (f j) (θ m) k
      = ∑ i : Fin n, ∑ j : Fin n, c i * c j * ∑ x : Fin (P + 1) × Fin 3, w x.1 *
          (![1, Real.sin (θ x.1), Real.sin (θ x.1)] x.2 *
              laurentCos N (fun q ↦ (f i x.2 q : ℝ)) (θ x.1) *
            (![1, Real.sin (θ x.1), Real.sin (θ x.1)] x.2 *
              laurentCos N (fun q ↦ (f j x.2 q : ℝ)) (θ x.1))) :=
        sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [hΓ i j]
    _ = ∑ x : Fin (P + 1) × Fin 3, w x.1 * (∑ i : Fin n, c i *
          (![1, Real.sin (θ x.1), Real.sin (θ x.1)] x.2 *
            laurentCos N (fun q ↦ (f i x.2 q : ℝ)) (θ x.1))) ^ 2 :=
        sum_sum_mul_mul_sum_eq c (fun x : Fin (P + 1) × Fin 3 ↦ w x.1)
          (fun i x ↦ ![1, Real.sin (θ x.1), Real.sin (θ x.1)] x.2 *
            laurentCos N (fun q ↦ (f i x.2 q : ℝ)) (θ x.1))
    _ = ∑ m, w m * ∑ k : Fin 3, (∑ j : Fin n, c j *
          (![1, Real.sin (θ m), Real.sin (θ m)] k *
            laurentCos N (fun q ↦ (f j k q : ℝ)) (θ m))) ^ 2 := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun m _ ↦ ?_
        rw [mul_sum]

/-! ### The form of `n` fields and the squares of one field from integer entries -/

/-- **The form of a row from integer entries, before the stored integers.** Let `s W` be
within `δ` of `(1, sin θ, sin θ)ₖ / 4` times the series of the rows `f j k` on the grid `2^gx`
at every node of the sine rule `P`, and let the integers `Ent i j` over `2^{r₀}` be within
`εp` of four times the node sums of the weighted products of the rows. Then for every `c` and
every `η > 0` the form of the row is at most
`(1 + η) / (64 s² 2^{2 gx + r₀}) cᵀ Ent c + ((1 + η) n εp / (64 s² 2^{2 gx}) +
(1 + 1/η) 3 n (δ/s)²) |c|²`. -/
theorem sum_weight_sq_le_of_rowEntries {n P N gx r₀ : ℕ} {s : ℝ} (hs : 0 < s) (hP : 0 < P)
    (W : Fin n → Fin 3 → Fin (P + 1) → ℝ) (f : ℕ → ℕ → ℕ → ℤ) {δ : ℝ}
    (hW : ∀ (j : Fin n) (k : Fin 3) (m : Fin (P + 1)), |s * W j k m -
      ![1, Real.sin (m * Real.pi / (2 * P)), Real.sin (m * Real.pi / (2 * P))] k / 4 *
        laurentCos N (fun q ↦ (f j k q : ℝ) / 2 ^ gx) (m * Real.pi / (2 * P))| ≤ δ)
    (Ent : ℕ → ℕ → ℤ) {εp : ℝ} (hεp : 0 ≤ εp)
    (hEnt : ∀ i < n, ∀ j < n, |(Ent i j : ℝ) / 2 ^ r₀ -
      4 * ∑ m : Fin (P + 1), quarterSinWeight P m *
        ∑ k : Fin 3, rowProduct N (f i) (f j) (m * Real.pi / (2 * P)) k| ≤ εp)
    {η : ℝ} (hη : 0 < η) (c : Fin n → ℝ) :
    ∑ m : Fin (P + 1), quarterSinWeight P m * ∑ k : Fin 3, (∑ j, c j * W j k m) ^ 2 ≤
      (1 + η) / (64 * s ^ 2 * 2 ^ (2 * gx + r₀)) *
          ∑ i : Fin n, ∑ j : Fin n, c i * c j * (Ent i j : ℝ) +
        ((1 + η) * (n * εp) / (64 * s ^ 2 * 2 ^ (2 * gx)) +
          (1 + 1 / η) * (3 * (n * (δ / s) ^ 2))) * ∑ j, c j ^ 2 := by
  -- the values of the rows of the program
  have hV : ∀ (j : Fin n) (k : Fin 3) (m : Fin (P + 1)), |W j k m -
      ![1, Real.sin (m * Real.pi / (2 * P)), Real.sin (m * Real.pi / (2 * P))] k / 4 *
        (laurentCos N (fun q ↦ (f j k q : ℝ)) (m * Real.pi / (2 * P)) / 2 ^ gx) / s| ≤
      δ / s := by
    intro j k m
    have h := hW j k m
    rw [laurentCos_div] at h
    have e : W j k m -
        ![1, Real.sin (m * Real.pi / (2 * P)), Real.sin (m * Real.pi / (2 * P))] k / 4 *
          (laurentCos N (fun q ↦ (f j k q : ℝ)) (m * Real.pi / (2 * P)) / 2 ^ gx) / s =
        (s * W j k m -
          ![1, Real.sin (m * Real.pi / (2 * P)), Real.sin (m * Real.pi / (2 * P))] k / 4 *
            (laurentCos N (fun q ↦ (f j k q : ℝ)) (m * Real.pi / (2 * P)) / 2 ^ gx)) / s := by
      rw [sub_div, mul_div_cancel_left₀ _ hs.ne']
    rw [e, abs_div, abs_of_pos hs]
    exact div_le_div_of_nonneg_right h hs.le
  -- Young and Cauchy-Schwarz
  have h1 := sum_weight_mul_sum_sq_le_of_abs_sub_le
    (w := fun m : Fin (P + 1) ↦ quarterSinWeight P m)
    (fun m ↦ (quarterSinWeight_pos hP m).le) W
    (fun j k m ↦
      ![1, Real.sin (m * Real.pi / (2 * P)), Real.sin (m * Real.pi / (2 * P))] k / 4 *
        (laurentCos N (fun q ↦ (f j k q : ℝ)) (m * Real.pi / (2 * P)) / 2 ^ gx) / s) hV hη c
  rw [sum_quarterSinWeight hP, Fintype.card_fin, Nat.cast_ofNat] at h1
  -- the form of the rows of the program
  have hVsq : ∀ (m : Fin (P + 1)) (k : Fin 3), (∑ j, c j *
      (![1, Real.sin (m * Real.pi / (2 * P)), Real.sin (m * Real.pi / (2 * P))] k / 4 *
        (laurentCos N (fun q ↦ (f j k q : ℝ)) (m * Real.pi / (2 * P)) / 2 ^ gx) / s)) ^ 2 =
      (∑ j, c j *
        (![1, Real.sin (m * Real.pi / (2 * P)), Real.sin (m * Real.pi / (2 * P))] k *
          laurentCos N (fun q ↦ (f j k q : ℝ)) (m * Real.pi / (2 * P)))) ^ 2 /
        (4 * 2 ^ gx * s) ^ 2 := by
    intro m k
    rw [← div_pow, sum_div]
    congr 1
    exact sum_congr rfl fun j _ ↦ by ring
  have hsum : ∑ m : Fin (P + 1), quarterSinWeight P m * ∑ k : Fin 3, (∑ j, c j *
      (![1, Real.sin (m * Real.pi / (2 * P)), Real.sin (m * Real.pi / (2 * P))] k / 4 *
        (laurentCos N (fun q ↦ (f j k q : ℝ)) (m * Real.pi / (2 * P)) / 2 ^ gx) / s)) ^ 2 =
      (∑ i : Fin n, ∑ j : Fin n, c i * c j *
        ∑ m : Fin (P + 1), quarterSinWeight P m *
          ∑ k : Fin 3, rowProduct N (f i) (f j) (m * Real.pi / (2 * P)) k) /
        (4 * 2 ^ gx * s) ^ 2 := by
    rw [sum_sum_mul_mul_rowProduct N (fun m : Fin (P + 1) ↦ quarterSinWeight P m)
      (fun m : Fin (P + 1) ↦ m * Real.pi / (2 * P)) f c, sum_div]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [hVsq m k]
    exact (mul_div_assoc _ _ _).symm
  -- the entries
  have hΓE : ∀ i j : Fin n, |∑ m : Fin (P + 1), quarterSinWeight P m *
        ∑ k : Fin 3, rowProduct N (f i) (f j) (m * Real.pi / (2 * P)) k -
      (Ent i j : ℝ) / 2 ^ r₀ / 4| ≤ εp / 4 := by
    intro i j
    have h := hEnt i i.isLt j j.isLt
    have e : ∑ m : Fin (P + 1), quarterSinWeight P m *
          ∑ k : Fin 3, rowProduct N (f i) (f j) (m * Real.pi / (2 * P)) k -
        (Ent i j : ℝ) / 2 ^ r₀ / 4 =
        -((Ent i j : ℝ) / 2 ^ r₀ - 4 * ∑ m : Fin (P + 1), quarterSinWeight P m *
          ∑ k : Fin 3, rowProduct N (f i) (f j) (m * Real.pi / (2 * P)) k) / 4 := by
      ring
    rw [e, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact div_le_div_of_nonneg_right h (by norm_num)
  have h3 := sum_sum_mul_mul_le_of_abs_sub_le
    (A := fun i j : Fin n ↦ ∑ m : Fin (P + 1), quarterSinWeight P m *
      ∑ k : Fin 3, rowProduct N (f i) (f j) (m * Real.pi / (2 * P)) k)
    (B := fun i j : Fin n ↦ (Ent i j : ℝ) / 2 ^ r₀ / 4) (e := εp / 4)
    (div_nonneg hεp (by norm_num)) hΓE c
  have hQE : ∑ i : Fin n, ∑ j : Fin n, c i * c j * ((Ent i j : ℝ) / 2 ^ r₀ / 4) =
      (∑ i : Fin n, ∑ j : Fin n, c i * c j * (Ent i j : ℝ)) / (2 ^ r₀ * 4) := by
    rw [sum_div]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_div]
    exact sum_congr rfl fun j _ ↦ by ring
  have hD : (0 : ℝ) < (4 * 2 ^ gx * s) ^ 2 := by positivity
  have e2 : (2 : ℝ) ^ (2 * gx + r₀) = (2 ^ gx) ^ 2 * 2 ^ r₀ := by rw [pow_add, pow_mul']
  have e3 : (2 : ℝ) ^ (2 * gx) = (2 ^ gx) ^ 2 := pow_mul' 2 2 gx
  refine h1.trans ?_
  rw [hsum]
  refine (add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 hD.le)
    (by positivity)) le_rfl).trans (le_of_eq ?_)
  rw [hQE, e2, e3]
  ring

/-- **The squares of one field from one integer entry.** The case of one field of
`sum_weight_sq_le_of_rowEntries`, without the loss of the inequality of Cauchy and Schwarz:
`∑ₘ ωₘ ∑ₖ Wₖₘ² ≤ (1 + η) / (64 s² 2^{2 gx + r₀}) Ent + (1 + η) εp / (64 s² 2^{2 gx}) +
(1 + 1/η) 3 (δ/s)²`. -/
theorem sum_weight_sq_le_of_rowEntry {P N gx r₀ : ℕ} {s : ℝ} (hs : 0 < s) (hP : 0 < P)
    (W : Fin 3 → Fin (P + 1) → ℝ) (f : ℕ → ℕ → ℤ) {δ : ℝ}
    (hW : ∀ (k : Fin 3) (m : Fin (P + 1)), |s * W k m -
      ![1, Real.sin (m * Real.pi / (2 * P)), Real.sin (m * Real.pi / (2 * P))] k / 4 *
        laurentCos N (fun q ↦ (f k q : ℝ) / 2 ^ gx) (m * Real.pi / (2 * P))| ≤ δ)
    (Ent : ℤ) {εp : ℝ} (hεp : 0 ≤ εp)
    (hEnt : |(Ent : ℝ) / 2 ^ r₀ - 4 * ∑ m : Fin (P + 1), quarterSinWeight P m *
      ∑ k : Fin 3, rowProduct N f f (m * Real.pi / (2 * P)) k| ≤ εp)
    {η : ℝ} (hη : 0 < η) :
    ∑ m : Fin (P + 1), quarterSinWeight P m * ∑ k : Fin 3, W k m ^ 2 ≤
      (1 + η) / (64 * s ^ 2 * 2 ^ (2 * gx + r₀)) * (Ent : ℝ) +
        ((1 + η) * εp / (64 * s ^ 2 * 2 ^ (2 * gx)) + (1 + 1 / η) * (3 * (δ / s) ^ 2)) := by
  have h := sum_weight_sq_le_of_rowEntries (n := 1) hs hP (fun _ ↦ W) (fun _ ↦ f)
    (fun _ k m ↦ hW k m) (fun _ _ ↦ Ent) hεp (fun _ _ _ _ ↦ hEnt) hη (fun _ ↦ 1)
  simpa only [Fin.sum_univ_one, one_mul, mul_one, one_pow, Nat.cast_one] using h

/-! ### The hypotheses on the program and on the parts -/

/-- **What the soundness of a forcing row uses of the program**: the sine rule `P`, the program
`K` of the pairing with level 8's moment row on the scale `2^{r₀}` and the window
`K.Tp = 2T + 4 ≤ P`, the shifts `s₁`, `s₂` with the grids `2^g₁` of the rounded products
(`g₁ + s₁ = 2p`) and `2^gx` of the forcing rows (`gx + s₂ = 62 + g₁`), and the three words within
`δw` of `sin β cos² β`, `sin² β cos β`, `cos β`. -/
structure ForcingRowSetup (K : LaurentKernel) (T p s₁ s₂ g₁ gx r₀ P : ℕ) (β : ℝ)
    (ρa ρb cb : ℤ) (δw : ℝ) : Prop where
  /-- The sine rule has at least one panel. -/
  pos : 0 < P
  /-- The stored moment row is level 8's moment row on the scale `2^{r₀}`. -/
  moment : K.moment = packSlots K.Wp (2 * K.qp - 1) (laurentMoment r₀ K.qp)
  /-- The moments fit their slots. -/
  width : r₀ < K.Wp
  /-- The central moment is `2^{r₀}`. -/
  centre : K.c0 = 2 ^ r₀
  /-- The sine rule is exact on the pairing window. -/
  window_le : K.Tp ≤ P
  /-- The pairing window is the window `2T + 2` of the forcing rows plus two. -/
  window : K.Tp = 2 * T + 2 + 2
  /-- The products of two parts are rounded. -/
  shift₁ : 1 ≤ s₁
  /-- The forcing rows are rounded. -/
  shift₂ : 1 ≤ s₂
  /-- The grid of the rounded products. -/
  grid₁ : g₁ + s₁ = 2 * p
  /-- The grid of the forcing rows. -/
  grid : gx + s₂ = 62 + g₁
  /-- The word of `sin β cos² β`. -/
  wordA : |(ρa : ℝ) / 2 ^ 62 - Real.sin β * Real.cos β ^ 2| ≤ δw
  /-- The word of `sin² β cos β`. -/
  wordB : |(ρb : ℝ) / 2 ^ 62 - Real.sin β ^ 2 * Real.cos β| ≤ δw
  /-- The word of `cos β`. -/
  wordC : |(cb : ℝ) / 2 ^ 62 - Real.cos β| ≤ δw

/-- **What the soundness of a forcing row uses of the parts**: for `n` even fields with the
parts `φ j` and an odd field with the parts `e` on the grid `2^p` (symmetric rows of `2T + 1`
slots), the transported values `x j m`, `y m` at the nodes of the sine rule `P` are within `δA`,
`δU` of the values of the parts, the series of the part `w` is bounded by `bΦ w`, `bE w` with
`PartBounds bΦ XΦ BΦ SΦ` and `PartBounds bE XE BE SE`, and the forcing rows `forcingVal` of every
field have one parity `r k` for each `k`, are symmetric on the window `2T + 2` and have entries
of absolute value at most `G`. -/
structure ForcingRowParts (n T p s₁ s₂ P : ℕ) (ρa ρb cb : ℤ)
    (x : Fin n → Fin (P + 1) → Fin 10 → ℝ) (y : Fin (P + 1) → Fin 10 → ℝ)
    (φ : ℕ → ℕ → ℕ → ℤ) (e : ℕ → ℕ → ℤ) (δA δU : ℝ) (bΦ bE : ℕ → ℝ)
    (XΦ BΦ SΦ XE BE SE : ℝ) (G : ℤ) (r : ℕ → ℕ) : Prop where
  /-- The parts of the even fields are symmetric. -/
  symmφ : ∀ j < n, ∀ v < 10, ∀ i < 2 * T + 1, φ j v (2 * T - i) = φ j v i
  /-- The parts of the odd field are symmetric. -/
  symme : ∀ v < 10, ∀ i < 2 * T + 1, e v (2 * T - i) = e v i
  /-- The transported values of the even fields against their parts. -/
  valueφ : ∀ (j : Fin n) (m : Fin (P + 1)) (v : Fin 10),
    |x j m v - partVec (Real.sin (m * Real.pi / (2 * P)))
      (fun w ↦ laurentCos T (fun i ↦ (φ j w i : ℝ) / 2 ^ p) (m * Real.pi / (2 * P))) v| ≤ δA
  /-- The transported values of the odd field against its parts. -/
  valuee : ∀ (m : Fin (P + 1)) (v : Fin 10),
    |y m v - partVec (Real.sin (m * Real.pi / (2 * P)))
      (fun w ↦ laurentCos T (fun i ↦ (e w i : ℝ) / 2 ^ p) (m * Real.pi / (2 * P))) v| ≤ δU
  /-- The part series of the even fields are bounded, part by part. -/
  boundφ : ∀ j < n, ∀ w < 10, ∀ θ : ℝ,
    |laurentCos T (fun i ↦ (φ j w i : ℝ) / 2 ^ p) θ| ≤ bΦ w
  /-- The bounds of the parts of the even fields. -/
  partsφ : PartBounds bΦ XΦ BΦ SΦ
  /-- The part series of the odd field are bounded, part by part. -/
  bounde : ∀ w < 10, ∀ θ : ℝ, |laurentCos T (fun i ↦ (e w i : ℝ) / 2 ^ p) θ| ≤ bE w
  /-- The bounds of the parts of the odd field. -/
  partse : PartBounds bE XE BE SE
  /-- The forcing row `k` of every field has the parity `r k`. -/
  parity : ∀ j < n, ∀ k < 3, ∀ q,
    forcingVal (2 * T + 1) s₁ s₂ ρa ρb cb (φ j) e k q ≠ 0 → q % 2 = r k
  /-- The forcing rows are symmetric on the window `2T + 2`. -/
  symm : ∀ j < n, ∀ k < 3, ∀ q < 2 * (2 * T + 2) + 1,
    forcingVal (2 * T + 1) s₁ s₂ ρa ρb cb (φ j) e k (2 * (2 * T + 2) - q) =
      forcingVal (2 * T + 1) s₁ s₂ ρa ρb cb (φ j) e k q
  /-- The entries of the forcing rows are at most `G`. -/
  guard : ∀ j < n, ∀ k < 3, ∀ q, |forcingVal (2 * T + 1) s₁ s₂ ρa ρb cb (φ j) e k q| ≤ G

/-- The error of the moment form of two forcing rows with entries at most `G`, in units of the
entry over `2^{r₀}`: three rows, each with the `ℓ¹` norms `qp G` and `4 qp G`. -/
def rowPairError (K : LaurentKernel) (G : ℤ) (r₀ : ℕ) : ℝ :=
  3 * ((K.qp : ℝ) * G * ((K.qp : ℝ) * (4 * G)) / 2 ^ r₀)

/-- The error of the moment form is nonnegative. -/
theorem rowPairError_nonneg (K : LaurentKernel) (G : ℤ) (r₀ : ℕ) : 0 ≤ rowPairError K G r₀ := by
  have e : (K.qp : ℝ) * G * ((K.qp : ℝ) * (4 * G)) = 4 * ((K.qp : ℝ) * G) ^ 2 := by ring
  rw [rowPairError, e]
  positivity

section Row

variable {K : LaurentKernel} {n T p s₁ s₂ g₁ gx r₀ P : ℕ} {β : ℝ} {ρa ρb cb : ℤ} {δw : ℝ}
  {x : Fin n → Fin (P + 1) → Fin 10 → ℝ} {y : Fin (P + 1) → Fin 10 → ℝ} {φ : ℕ → ℕ → ℕ → ℤ}
  {e : ℕ → ℕ → ℤ} {δA δU : ℝ} {bΦ bE : ℕ → ℝ} {XΦ BΦ SΦ XE BE SE : ℝ} {G : ℤ} {r : ℕ → ℕ}

/-- **The value of a forcing table against the forcing row of the program, at a node.** If
`s W` is the bilinear expression of the transported values, it is within `rowValueError` of
`(1, sin θ, sin θ)ₖ / 4` times the series of the forcing row. -/
theorem abs_rowValue_sub_le (hK : ForcingRowSetup K T p s₁ s₂ g₁ gx r₀ P β ρa ρb cb δw)
    (hp : ForcingRowParts n T p s₁ s₂ P ρa ρb cb x y φ e δA δU bΦ bE XΦ BΦ SΦ XE BE SE G r)
    {s : ℝ} {W : Fin n → Fin 3 → Fin (P + 1) → ℝ}
    (hW : ∀ j k m, s * W j k m =
      ∑ v, transportOf (x j m) v * interactionCoeff
          ![Real.sin β, Real.cos β, Real.cos (m * Real.pi / (2 * P))] (y m) k v +
        ∑ v, transportOf (y m) v * interactionCoeff
          ![Real.sin β, Real.cos β, Real.cos (m * Real.pi / (2 * P))] (x j m) k v)
    (j : Fin n) (k : Fin 3) (m : Fin (P + 1)) :
    |s * W j k m -
      ![1, Real.sin (m * Real.pi / (2 * P)), Real.sin (m * Real.pi / (2 * P))] k / 4 *
        laurentCos (2 * T + 2)
          (fun q ↦ (forcingVal (2 * T + 1) s₁ s₂ ρa ρb cb (φ j) e k q : ℝ) / 2 ^ gx)
          (m * Real.pi / (2 * P))| ≤
      rowValueError T g₁ gx δw δA δU XΦ BΦ SΦ XE BE SE := by
  rw [hW j k m]
  exact abs_forcingValue_sub_le hK.shift₁ hK.shift₂ hK.grid₁ hK.grid (hp.symmφ j j.isLt)
    hp.symme hK.wordA hK.wordB hK.wordC (hp.valueφ j m) (hp.valuee m)
    (fun w hw ↦ hp.boundφ j j.isLt w hw _) hp.partsφ (fun w hw ↦ hp.bounde w hw _) hp.partse k

/-- **The entry of two fields against the node sum of their forcing rows.** -/
theorem abs_rowEntry_sub_le (hK : ForcingRowSetup K T p s₁ s₂ g₁ gx r₀ P β ρa ρb cb δw)
    (hp : ForcingRowParts n T p s₁ s₂ P ρa ρb cb x y φ e δA δU bΦ bE XΦ BΦ SΦ XE BE SE G r)
    {i j : ℕ} (hi : i < n) (hj : j < n) :
    |((forcingEntryVal K (pairXVal (2 * T + 1) s₁ s₂ ρa ρb cb (φ i) e)
          (pairYVal (2 * T + 1) s₁ s₂ ρa ρb cb (φ j) e) : ℤ) : ℝ) / 2 ^ r₀ -
        4 * ∑ m : Fin (P + 1), quarterSinWeight P m * ∑ k : Fin 3,
          rowProduct (2 * T + 2) (fun k q ↦ forcingVal (2 * T + 1) s₁ s₂ ρa ρb cb (φ i) e k q)
            (fun k q ↦ forcingVal (2 * T + 1) s₁ s₂ ρa ρb cb (φ j) e k q)
            (m * Real.pi / (2 * P)) k| ≤ rowPairError K G r₀ := by
  have hsupp : ∀ i' : ℕ, ∀ k < 3, ∀ q, 2 * (2 * T + 2) + 1 ≤ q →
      forcingVal (2 * T + 1) s₁ s₂ ρa ρb cb (φ i') e k q = 0 := fun i' k _ q hq ↦
    forcingVal_eq_zero hK.shift₁ hK.shift₂ k (by omega)
  exact LaurentKernel.abs_forcingEntryVal_sub_le hK.moment hK.width hK.centre hK.pos
    hK.window_le hK.window (r := r) (hsupp i) (hsupp j) (hp.parity i hi) (hp.parity j hj)
    (hp.symm j hj) (hp.guard i hi) (hp.guard j hj)

/-- **The form of a forcing row from the stored integers.** Under `ForcingRowSetup` and
`ForcingRowParts`, let `s W j k m` be the bilinear expression of the transported values at the
node `m` (`s > 0`), and let every entry of the program be within `2^r` of `2^r` times the stored
integer `σ (n i + j)`. Then for every `c` and every `η > 0`

`∑ₘ ωₘ ∑ₖ (∑ⱼ cⱼ Wⱼₖₘ)² ≤ κ cᵀ σ c + (n κ + (1 + η) n ε_p / (64 s² 2^{2 gx}) +
(1 + 1/η) 3 n (δ/s)²) |c|²`

with `κ = (1 + η) 2^r / (64 s² 2^{2 gx + r₀})`, `ε_p = rowPairError K G r₀` and
`δ = rowValueError T g₁ gx δw δA δU XΦ BΦ SΦ XE BE SE`. -/
theorem rowForm_le_of_entries (hK : ForcingRowSetup K T p s₁ s₂ g₁ gx r₀ P β ρa ρb cb δw)
    (hp : ForcingRowParts n T p s₁ s₂ P ρa ρb cb x y φ e δA δU bΦ bE XΦ BΦ SΦ XE BE SE G r)
    {s : ℝ} (hs : 0 < s) {W : Fin n → Fin 3 → Fin (P + 1) → ℝ}
    (hW : ∀ j k m, s * W j k m =
      ∑ v, transportOf (x j m) v * interactionCoeff
          ![Real.sin β, Real.cos β, Real.cos (m * Real.pi / (2 * P))] (y m) k v +
        ∑ v, transportOf (y m) v * interactionCoeff
          ![Real.sin β, Real.cos β, Real.cos (m * Real.pi / (2 * P))] (x j m) k v)
    {rr : ℕ} {σ : ℕ → ℤ}
    (hent : ∀ i < n, ∀ j < n,
      |forcingEntryVal K (pairXVal (2 * T + 1) s₁ s₂ ρa ρb cb (φ i) e)
          (pairYVal (2 * T + 1) s₁ s₂ ρa ρb cb (φ j) e) - 2 ^ rr * σ (n * i + j)| ≤ 2 ^ rr)
    {η : ℝ} (hη : 0 < η) (c : Fin n → ℝ) :
    ∑ m : Fin (P + 1), quarterSinWeight P m * ∑ k : Fin 3, (∑ j, c j * W j k m) ^ 2 ≤
      (1 + η) * 2 ^ rr / (64 * s ^ 2 * 2 ^ (2 * gx + r₀)) *
          ∑ i : Fin n, ∑ j : Fin n, c i * c j * (σ (n * i + j) : ℝ) +
        (n * ((1 + η) * 2 ^ rr / (64 * s ^ 2 * 2 ^ (2 * gx + r₀))) +
          (1 + η) * (n * rowPairError K G r₀) / (64 * s ^ 2 * 2 ^ (2 * gx)) +
          (1 + 1 / η) * (3 * (n * (rowValueError T g₁ gx δw δA δU XΦ BΦ SΦ XE BE SE / s) ^ 2))) *
          ∑ j, c j ^ 2 := by
  have h := sum_weight_sq_le_of_rowEntries hs hK.pos W
    (fun j k q ↦ forcingVal (2 * T + 1) s₁ s₂ ρa ρb cb (φ j) e k q)
    (fun j k m ↦ abs_rowValue_sub_le hK hp hW j k m)
    (fun i j ↦ forcingEntryVal K (pairXVal (2 * T + 1) s₁ s₂ ρa ρb cb (φ i) e)
      (pairYVal (2 * T + 1) s₁ s₂ ρa ρb cb (φ j) e)) (rowPairError_nonneg K G r₀)
    (fun i hi j hj ↦ abs_rowEntry_sub_le hK hp hi hj) hη c
  have hentR : ∀ i j : Fin n,
      |((forcingEntryVal K (pairXVal (2 * T + 1) s₁ s₂ ρa ρb cb (φ i) e)
          (pairYVal (2 * T + 1) s₁ s₂ ρa ρb cb (φ j) e) : ℤ) : ℝ) -
        2 ^ rr * (σ (n * i + j) : ℝ)| ≤ 2 ^ rr := fun i j ↦ by
    exact_mod_cast hent i i.isLt j j.isLt
  have h4 := sum_sum_mul_mul_le_of_abs_sub_le
    (A := fun i j : Fin n ↦ ((forcingEntryVal K (pairXVal (2 * T + 1) s₁ s₂ ρa ρb cb (φ i) e)
      (pairYVal (2 * T + 1) s₁ s₂ ρa ρb cb (φ j) e) : ℤ) : ℝ))
    (B := fun i j : Fin n ↦ 2 ^ rr * (σ (n * i + j) : ℝ)) (e := 2 ^ rr) (by positivity) hentR c
  have hσ : ∑ i : Fin n, ∑ j : Fin n, c i * c j * (2 ^ rr * (σ (n * i + j) : ℝ)) =
      2 ^ rr * ∑ i : Fin n, ∑ j : Fin n, c i * c j * (σ (n * i + j) : ℝ) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  have hκ : (0 : ℝ) ≤ (1 + η) / (64 * s ^ 2 * 2 ^ (2 * gx + r₀)) := by positivity
  refine h.trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left h4 hκ) le_rfl).trans (le_of_eq ?_)
  rw [hσ]
  ring

/-- **The trace of a forcing row from the stored integer.** Under `ForcingRowSetup` and
`ForcingRowParts`, let `s W j k m` be the bilinear expression of the transported values at the
node `m` (`s > 0`), and let the sum of the diagonal entries of the program be at most `2^r`
times the stored integer `σ_tr`. Then for every `η > 0`

`∑ₘ ωₘ ∑ₖ ∑ⱼ Wⱼₖₘ² ≤ κ σ_tr + n ((1 + η) ε_p / (64 s² 2^{2 gx}) + (1 + 1/η) 3 (δ/s)²)`

with `κ`, `ε_p`, `δ` as in `rowForm_le_of_entries`. -/
theorem rowTrace_le_of_entries (hK : ForcingRowSetup K T p s₁ s₂ g₁ gx r₀ P β ρa ρb cb δw)
    (hp : ForcingRowParts n T p s₁ s₂ P ρa ρb cb x y φ e δA δU bΦ bE XΦ BΦ SΦ XE BE SE G r)
    {s : ℝ} (hs : 0 < s) {W : Fin n → Fin 3 → Fin (P + 1) → ℝ}
    (hW : ∀ j k m, s * W j k m =
      ∑ v, transportOf (x j m) v * interactionCoeff
          ![Real.sin β, Real.cos β, Real.cos (m * Real.pi / (2 * P))] (y m) k v +
        ∑ v, transportOf (y m) v * interactionCoeff
          ![Real.sin β, Real.cos β, Real.cos (m * Real.pi / (2 * P))] (x j m) k v)
    {rr : ℕ} {σtr : ℤ}
    (htr : ∑ j ∈ range n, forcingEntryVal K (pairXVal (2 * T + 1) s₁ s₂ ρa ρb cb (φ j) e)
      (pairYVal (2 * T + 1) s₁ s₂ ρa ρb cb (φ j) e) ≤ 2 ^ rr * σtr)
    {η : ℝ} (hη : 0 < η) :
    ∑ m : Fin (P + 1), quarterSinWeight P m * ∑ k : Fin 3, ∑ j, W j k m ^ 2 ≤
      (1 + η) * 2 ^ rr / (64 * s ^ 2 * 2 ^ (2 * gx + r₀)) * (σtr : ℝ) +
        n * ((1 + η) * rowPairError K G r₀ / (64 * s ^ 2 * 2 ^ (2 * gx)) +
          (1 + 1 / η) * (3 * (rowValueError T g₁ gx δw δA δU XΦ BΦ SΦ XE BE SE / s) ^ 2)) := by
  have hj : ∀ j : Fin n, ∑ m : Fin (P + 1), quarterSinWeight P m * ∑ k : Fin 3, W j k m ^ 2 ≤
      (1 + η) / (64 * s ^ 2 * 2 ^ (2 * gx + r₀)) *
          ((forcingEntryVal K (pairXVal (2 * T + 1) s₁ s₂ ρa ρb cb (φ j) e)
            (pairYVal (2 * T + 1) s₁ s₂ ρa ρb cb (φ j) e) : ℤ) : ℝ) +
        ((1 + η) * rowPairError K G r₀ / (64 * s ^ 2 * 2 ^ (2 * gx)) +
          (1 + 1 / η) *
            (3 * (rowValueError T g₁ gx δw δA δU XΦ BΦ SΦ XE BE SE / s) ^ 2)) := fun j ↦
    sum_weight_sq_le_of_rowEntry hs hK.pos (W j)
      (fun k q ↦ forcingVal (2 * T + 1) s₁ s₂ ρa ρb cb (φ j) e k q)
      (fun k m ↦ abs_rowValue_sub_le hK hp hW j k m) _ (rowPairError_nonneg K G r₀)
      (abs_rowEntry_sub_le hK hp j.isLt j.isLt) hη
  have hsumE : ∑ j : Fin n,
      ((forcingEntryVal K (pairXVal (2 * T + 1) s₁ s₂ ρa ρb cb (φ j) e)
        (pairYVal (2 * T + 1) s₁ s₂ ρa ρb cb (φ j) e) : ℤ) : ℝ) ≤ 2 ^ rr * (σtr : ℝ) := by
    have h := htr
    rw [← Fin.sum_univ_eq_sum_range
      (fun j ↦ forcingEntryVal K (pairXVal (2 * T + 1) s₁ s₂ ρa ρb cb (φ j) e)
        (pairYVal (2 * T + 1) s₁ s₂ ρa ρb cb (φ j) e)) n] at h
    exact_mod_cast h
  have e : ∑ m : Fin (P + 1), quarterSinWeight P m * ∑ k : Fin 3, ∑ j, W j k m ^ 2 =
      ∑ j, ∑ m : Fin (P + 1), quarterSinWeight P m * ∑ k : Fin 3, W j k m ^ 2 := by
    calc ∑ m : Fin (P + 1), quarterSinWeight P m * ∑ k : Fin 3, ∑ j, W j k m ^ 2
        = ∑ m : Fin (P + 1), ∑ j, quarterSinWeight P m * ∑ k : Fin 3, W j k m ^ 2 :=
          sum_congr rfl fun m _ ↦ by rw [sum_comm, mul_sum]
      _ = ∑ j, ∑ m : Fin (P + 1), quarterSinWeight P m * ∑ k : Fin 3, W j k m ^ 2 := sum_comm
  have hκ : (0 : ℝ) ≤ (1 + η) / (64 * s ^ 2 * 2 ^ (2 * gx + r₀)) := by positivity
  rw [e]
  refine (sum_le_of_forall_le_add hκ hj hsumE).trans (le_of_eq ?_)
  ring

end Row

end NavierStokes.Nonuniqueness.FiniteRank.Laurent
