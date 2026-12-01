/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Transport.RowForms
public import NavierStokes.Nonuniqueness.Exact.Transport.RowParity
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Laurent.Bridge

/-!
# The hypotheses of a forcing row from facts about the parts

## Motivation

The soundness of a forcing row (`Exact/Transport/RowSound.lean`) asks, in `ForcingRowParts`,
for the parity and the symmetry of the forcing rows and for facts about the parts of the whole
odd field. The bridges give facts about the parts of the even fields and of the two parts of
the odd field separately. How are the hypotheses of the row assembled from them?

## The idea

The forcing rows inherit parity and symmetry from the parts (`Exact/Transport/RowParity.lean`),
so `ForcingRowParts` follows from the symmetry and the parities of the parts, the two bridges,
the bounds of the part series and the guard of the forcing rows. The parts of the whole odd
field are the sums of the parts of its first column and of its later columns: sums of symmetric
rows are symmetric, sums of rows of one parity have that parity, the errors of the two bridges
add, and so do the bounds of the part series. A bound of the entries of a part bounds its
series by the number of slots.

## Main results

All for every window, all parts and all bounds (scope: all).

* `abs_laurentCos_div_le`: the series of a part from a bound of its entries.
* `partVec_eq_sinFactor_mul`: the values of parts in the form in which the bridges state them.
* `parts_add_symm`, `parts_add_parity`, `abs_add_sub_partVec_parts_add_le`,
  `abs_laurentCos_parts_add_le`, `PartBounds.add`: the parts of a sum of two fields.
* `firstPartVals_symm`, `firstPartVals_parity`: the parts of a field with one angular mode are
  symmetric and, on an even window, have the parities of the odd class.
* `ForcingRowParts.of_parts`: `ForcingRowParts` with the parity `(k + 1) % 2` of the rows, from
  the symmetry and the parities of the parts.

## Relations

`ForcingRowParts`, `PartBounds` (`Exact/Transport/RowSound.lean`, `RowValues.lean`);
`forcingVal_parity`, `forcingVal_symm`, `TransportParities` (`Exact/Transport/RowParity.lean`);
`abs_add_sub_partVec_add_le`, `laurentCos_intCast_add_div` (`Exact/Transport/RowForms.lean`);
`abs_laurentCos_le` (`Profile/FiniteRank/Laurent/Bridge.lean`). The instance for the November
data is `ExactCert/ForcingGram/RowBound.lean`.

## What stays open

Nothing here. The bridges, the guard of the forcing rows and the bounds of the parts of a
concrete program are hypotheses.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.Laurent

open PDE.Analysis CAS.Numerics Finset

/-- **The series of a part from a bound of its entries**: if the `2T + 1` entries of an integer
row are at most `G` in absolute value, its cosine series on the grid `2^p` is at most
`(2T + 1) G / 2^p` at every `θ`. -/
theorem abs_laurentCos_div_le {T p : ℕ} {c : ℕ → ℤ} {G : ℤ} (hc : ∀ i < 2 * T + 1, |c i| ≤ G)
    (θ : ℝ) :
    |laurentCos T (fun i ↦ (c i : ℝ) / 2 ^ p) θ| ≤ ((2 * T + 1 : ℕ) : ℝ) * ((G : ℝ) / 2 ^ p) := by
  refine (abs_laurentCos_le T _ θ).trans ?_
  calc ∑ i ∈ range (2 * T + 1), |(c i : ℝ) / 2 ^ p| ≤
        ∑ _i ∈ range (2 * T + 1), (G : ℝ) / 2 ^ p :=
        sum_le_sum fun i hi ↦ by
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ p)]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hc i (mem_range.mp hi))
            (by positivity)
    _ = ((2 * T + 1 : ℕ) : ℝ) * ((G : ℝ) / 2 ^ p) := by rw [sum_const, card_range, nsmul_eq_mul]

/-- **The values of parts in the form of the bridges**: the value `v` is `sinFactor v θ` times
the part `v`, when the part `2` is the part `9` (the swirl table over `sin θ`). The bridges of
the two classes state their bounds in the second form. -/
theorem partVec_eq_sinFactor_mul (θ : ℝ) {a : ℕ → ℝ} (h29 : a 2 = a 9) (v : Fin 10) :
    partVec (Real.sin θ) a v = LaurentKernel.sinFactor v θ * a v := by
  fin_cases v
  · exact (one_mul _).symm
  · rfl
  · exact congrArg (Real.sin θ * ·) h29.symm
  · exact (one_mul _).symm
  · rfl
  · rfl
  · rfl
  · exact (one_mul _).symm
  · exact (one_mul _).symm
  · exact (one_mul _).symm

/-! ### The parts of a sum of two fields -/

section Add

variable {T p : ℕ} {e₁ e₀ : ℕ → ℕ → ℤ}

/-- The sums of the parts of two fields with symmetric parts are symmetric. -/
theorem parts_add_symm (h₁ : ∀ v < 10, ∀ i < 2 * T + 1, e₁ v (2 * T - i) = e₁ v i)
    (h₀ : ∀ v < 10, ∀ i < 2 * T + 1, e₀ v (2 * T - i) = e₀ v i) :
    ∀ v < 10, ∀ i < 2 * T + 1, e₁ v (2 * T - i) + e₀ v (2 * T - i) = e₁ v i + e₀ v i :=
  fun v hv i hi ↦ by rw [h₁ v hv i hi, h₀ v hv i hi]

/-- The sums of the parts of two fields with the same parities of the parts have these
parities. -/
theorem parts_add_parity {π : ℕ → ℕ} (h₁ : ∀ v < 10, ∀ i < 2 * T + 1, e₁ v i ≠ 0 → i % 2 = π v)
    (h₀ : ∀ v < 10, ∀ i < 2 * T + 1, e₀ v i ≠ 0 → i % 2 = π v) :
    ∀ v < 10, ∀ i < 2 * T + 1, e₁ v i + e₀ v i ≠ 0 → i % 2 = π v := by
  intro v hv i hi h
  by_contra hq
  have a₁ : e₁ v i = 0 := Classical.byContradiction fun hne ↦ hq (h₁ v hv i hi hne)
  have a₀ : e₀ v i = 0 := Classical.byContradiction fun hne ↦ hq (h₀ v hv i hi hne)
  exact h (by rw [a₁, a₀, add_zero])

/-- **The transported values of a sum of two fields against the sums of their parts**: the
errors of the two bridges add. The values are added in the order first field, second field; the
parts in the order second, first, as the program adds them. -/
theorem abs_add_sub_partVec_parts_add_le {s θ : ℝ} {y₀ y₁ : Fin 10 → ℝ} {δ₀ δ₁ : ℝ}
    (h₀ : ∀ v, |y₀ v - partVec s
      (fun w ↦ laurentCos T (fun i ↦ (e₀ w i : ℝ) / 2 ^ p) θ) v| ≤ δ₀)
    (h₁ : ∀ v, |y₁ v - partVec s
      (fun w ↦ laurentCos T (fun i ↦ (e₁ w i : ℝ) / 2 ^ p) θ) v| ≤ δ₁) (v : Fin 10) :
    |y₀ v + y₁ v - partVec s
      (fun w ↦ laurentCos T (fun i ↦ ((e₁ w i + e₀ w i : ℤ) : ℝ) / 2 ^ p) θ) v| ≤ δ₀ + δ₁ := by
  have e : (fun w ↦ laurentCos T (fun i ↦ ((e₁ w i + e₀ w i : ℤ) : ℝ) / 2 ^ p) θ) =
      fun w ↦ laurentCos T (fun i ↦ (e₀ w i : ℝ) / 2 ^ p) θ +
        laurentCos T (fun i ↦ (e₁ w i : ℝ) / 2 ^ p) θ := by
    funext w
    rw [laurentCos_intCast_add_div]
    exact add_comm _ _
  rw [e]
  exact abs_add_sub_partVec_add_le h₀ h₁ v

/-- The series of the sum of two parts is bounded by the sum of two bounds. -/
theorem abs_laurentCos_parts_add_le {b₁ b₀ : ℝ} {w : ℕ} {θ : ℝ}
    (h₁ : |laurentCos T (fun i ↦ (e₁ w i : ℝ) / 2 ^ p) θ| ≤ b₁)
    (h₀ : |laurentCos T (fun i ↦ (e₀ w i : ℝ) / 2 ^ p) θ| ≤ b₀) :
    |laurentCos T (fun i ↦ ((e₁ w i + e₀ w i : ℤ) : ℝ) / 2 ^ p) θ| ≤ b₁ + b₀ := by
  rw [laurentCos_intCast_add_div]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₀)

end Add

/-- The bounds of the parts of a sum of two fields: the three numbers add. -/
theorem PartBounds.add {b b' : ℕ → ℝ} {X B S X' B' S' : ℝ} (h : PartBounds b X B S)
    (h' : PartBounds b' X' B' S') :
    PartBounds (fun w ↦ b w + b' w) (X + X') (B + B') (S + S') :=
  ⟨fun w hw hw' ↦ add_le_add (h.transporting w hw hw') (h'.transporting w hw hw'),
    fun w hw ↦ add_le_add (h.all w hw) (h'.all w hw), by linarith [h.row₀, h'.row₀],
    by linarith [h.row₁, h'.row₁], by linarith [h.row₂, h'.row₂]⟩

/-! ### The parts of a field with one angular mode -/

/-- The parts of a field with one angular mode are symmetric on every window `T ≥ 1`: their
entries sit at the slots `T - 1`, `T + 1` or at the slot `T`. -/
theorem firstPartVals_symm {T : ℕ} (hT : 1 ≤ T) (fh f gh g dfh dg : ℤ) (v : ℕ) {i : ℕ}
    (hi : i < 2 * T + 1) :
    firstPartVals T fh f gh g dfh dg v (2 * T - i) = firstPartVals T fh f gh g dfh dg v i := by
  unfold firstPartVals
  split <;> first | rfl | (split_ifs <;> first | rfl | omega)

/-- The nonzero entries of the parts of a field with one angular mode, on an even window `T`,
have the parities of the odd class: odd indices for the parts `0, 3, 7` (slots `T ± 1`), even
indices for the parts `1, 4, 6` (slot `T`). The parities are given by any function `π` with
these six values. -/
theorem firstPartVals_parity {T : ℕ} (hT : 1 ≤ T) (hT2 : T % 2 = 0) (fh f gh g dfh dg : ℤ)
    {π : ℕ → ℕ} (h0 : π 0 = 1) (h1 : π 1 = 0) (h3 : π 3 = 1) (h4 : π 4 = 0) (h6 : π 6 = 0)
    (h7 : π 7 = 1) {v i : ℕ} (h : firstPartVals T fh f gh g dfh dg v i ≠ 0) : i % 2 = π v := by
  unfold firstPartVals at h
  split at h
  · split_ifs at h with hc
    · rw [h0]
      omega
    · exact absurd rfl h
  · split_ifs at h with hc
    · rw [h1]
      omega
    · exact absurd rfl h
  · split_ifs at h with hc
    · rw [h3]
      omega
    · exact absurd rfl h
  · split_ifs at h with hc
    · rw [h4]
      omega
    · exact absurd rfl h
  · split_ifs at h with hc
    · rw [h6]
      omega
    · exact absurd rfl h
  · split_ifs at h with hc
    · rw [h7]
      omega
    · exact absurd rfl h
  · exact absurd rfl h

/-! ### The hypotheses of a row -/

/-- **`ForcingRowParts` from facts about the parts.** For `n` even fields with the parts `φ j`
and an odd field with the parts `e`: if the parts are symmetric and have parities `πφ`, `πe` on
their `2T + 1` slots that give the parities of the rows in both transports
(`TransportParities`), and the two bridges, the bounds of the part series and the guard of the
forcing rows hold, then `ForcingRowParts` holds with the parity `(k + 1) % 2` of the row `k`. -/
theorem ForcingRowParts.of_parts {n T p s₁ s₂ P : ℕ} {ρa ρb cb : ℤ}
    {x : Fin n → Fin (P + 1) → Fin 10 → ℝ} {y : Fin (P + 1) → Fin 10 → ℝ} {φ : ℕ → ℕ → ℕ → ℤ}
    {e : ℕ → ℕ → ℤ} {δA δU : ℝ} {bΦ bE : ℕ → ℝ} {XΦ BΦ SΦ XE BE SE : ℝ} {G : ℤ}
    {πφ πe : ℕ → ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (hφsym : ∀ j < n, ∀ v < 10, ∀ i < 2 * T + 1, φ j v (2 * T - i) = φ j v i)
    (hesym : ∀ v < 10, ∀ i < 2 * T + 1, e v (2 * T - i) = e v i)
    (hφpar : ∀ j < n, ∀ v < 10, ∀ i < 2 * T + 1, φ j v i ≠ 0 → i % 2 = πφ v)
    (hepar : ∀ v < 10, ∀ i < 2 * T + 1, e v i ≠ 0 → i % 2 = πe v)
    (hπ : TransportParities πφ πe) (hπ' : TransportParities πe πφ)
    (hx : ∀ (j : Fin n) (m : Fin (P + 1)) (v : Fin 10),
      |x j m v - partVec (Real.sin (m * Real.pi / (2 * P)))
        (fun w ↦ laurentCos T (fun i ↦ (φ j w i : ℝ) / 2 ^ p) (m * Real.pi / (2 * P))) v| ≤ δA)
    (hy : ∀ (m : Fin (P + 1)) (v : Fin 10),
      |y m v - partVec (Real.sin (m * Real.pi / (2 * P)))
        (fun w ↦ laurentCos T (fun i ↦ (e w i : ℝ) / 2 ^ p) (m * Real.pi / (2 * P))) v| ≤ δU)
    (hbφ : ∀ j < n, ∀ w < 10, ∀ θ : ℝ,
      |laurentCos T (fun i ↦ (φ j w i : ℝ) / 2 ^ p) θ| ≤ bΦ w)
    (hΦ : PartBounds bΦ XΦ BΦ SΦ)
    (hbe : ∀ w < 10, ∀ θ : ℝ, |laurentCos T (fun i ↦ (e w i : ℝ) / 2 ^ p) θ| ≤ bE w)
    (hE : PartBounds bE XE BE SE)
    (hG : ∀ j < n, ∀ k < 3, ∀ q,
      |forcingVal (2 * T + 1) s₁ s₂ ρa ρb cb (φ j) e k q| ≤ G) :
    ForcingRowParts n T p s₁ s₂ P ρa ρb cb x y φ e δA δU bΦ bE XΦ BΦ SΦ XE BE SE G
      (fun k ↦ (k + 1) % 2) :=
  ⟨hφsym, hesym, hx, hy, hbφ, hΦ, hbe, hE,
    fun j hj _ hk _ h ↦ forcingVal_parity hs₁ hs₂ (hφpar j hj) hepar hπ hπ' hk h,
    fun j hj _ hk _ hq ↦ forcingVal_symm hs₁ (hφsym j hj) hesym hk hq, hG⟩

end NavierStokes.Nonuniqueness.FiniteRank.Laurent
