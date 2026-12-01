/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.ResidualMoments
public import PDE.Analysis.SpecialFunctions.Trigonometric.CosineRuleGram

/-!
# The compact pairings of the residual kernel as Laurent pairings with rounded moments

The kernel stores a row of one frequency parity by its `q` coefficients of that parity and pairs
two such rows `ξ`, `η` by `∑_t ξ_t (2^40 η_{q-1-t} - ∑_u n_{(q-1-t) + (q-1) - u} η_u)`, the applied
row of `η` read backwards, `n = momentEntry q` (`compactPair`). This is `2^40` times the pairing of
the coefficients against the rounded moments `m̃_s` (`1` at `s = 0`, `-momentNat s / 2^40`
otherwise) at the compact distances `|t + u - (q - 1)|` (`compactPair_eq`). Placing the
coefficients at the Laurent slots `2t + r` of the window `T` with `2T = 2(q - 1) + 2r`
(`expandRow`) turns it into the Laurent pairing `∑_{i,j} X_i Y_j ν̃_{i+j-2T}` with
`ν̃ = cosineRuleLaurentMoment m̃` (`compactMoment_sum_eq_laurent`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open Finset PDE.Analysis

/-- The rounded moments of the kernel: `1` at `0`, `-momentNat s / 2^40` otherwise. -/
def residualMoment (s : ℕ) : ℝ := if s = 0 then 1 else -((momentNat s : ℝ) / 2 ^ 40)

/-- The compact pairing of the kernel. -/
def compactPair (q : ℕ) (ξ η : ℕ → ℤ) : ℤ :=
  ∑ t ∈ range q, ξ t * (2 ^ 40 * η (q - 1 - t) -
    ∑ u ∈ range q, (momentEntry q ((q - 1 - t) + (q - 1) - u) : ℤ) * η u)

/-- The compact distance `|t + u - (q - 1)|`. -/
def compactDist (q t u : ℕ) : ℕ := (t + u - (q - 1)) + ((q - 1) - (t + u))

private theorem momentEntry_eq (q t u : ℕ) (ht : t < q) (hu : u < q) :
    (momentEntry q ((q - 1 - t) + (q - 1) - u) : ℝ) =
      if compactDist q t u = 0 then 0 else (momentNat (compactDist q t u) : ℝ) := by
  unfold momentEntry compactDist
  have hd : Nat.add (Nat.sub ((q - 1 - t) + (q - 1) - u) (q - 1))
      (Nat.sub (q - 1) ((q - 1 - t) + (q - 1) - u)) =
      (t + u - (q - 1)) + ((q - 1) - (t + u)) := by
    change ((q - 1 - t) + (q - 1) - u - (q - 1)) + ((q - 1) - ((q - 1 - t) + (q - 1) - u)) = _
    omega
  simp only [hd]
  by_cases h0 : (t + u - (q - 1)) + ((q - 1) - (t + u)) = 0
  · rw [h0]
    simp
  · have : Nat.blt 0 ((t + u - (q - 1)) + ((q - 1) - (t + u))) = true := by
      simpa using Nat.pos_of_ne_zero h0
    rw [this, ite_eq_right h0]
    rfl

/-- **The compact pairing** is `2^40` times the pairing against the rounded moments. -/
theorem compactPair_eq (q : ℕ) (ξ η : ℕ → ℤ) :
    (compactPair q ξ η : ℝ) = 2 ^ 40 * ∑ t ∈ range q, ∑ u ∈ range q,
      (ξ t : ℝ) * η u * residualMoment (compactDist q t u) := by
  unfold compactPair
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun t ht ↦ ?_
  have ht' := mem_range.mp ht
  have hη : (η (q - 1 - t) : ℝ) = ∑ u ∈ range q, (if u = q - 1 - t then (η u : ℝ) else 0) := by
    rw [sum_ite_eq' (range q) (q - 1 - t) (fun u ↦ (η u : ℝ))]
    rw [ite_eq_left (mem_range.mpr (by omega))]
  rw [hη, mul_sum, ← sum_sub_distrib, mul_sum, mul_sum]
  refine sum_congr rfl fun u hu ↦ ?_
  have hu' := mem_range.mp hu
  rw [momentEntry_eq q t u ht' hu', residualMoment]
  by_cases h : u = q - 1 - t
  · have h0 : compactDist q t u = 0 := by unfold compactDist; omega
    rw [ite_eq_left h, ite_eq_left h0, ite_eq_left h0]
    ring
  · have h0 : compactDist q t u ≠ 0 := by unfold compactDist; omega
    rw [ite_eq_right h, ite_eq_right h0, ite_eq_right h0]
    ring

/-- The coefficients `x_t` placed at the Laurent slots `2t + r` (`t < q`). -/
def expandRow (r q : ℕ) (x : ℕ → ℝ) (i : ℕ) : ℝ := if i % 2 = r ∧ i / 2 < q then x (i / 2) else 0

/-- Placing a positive-length compact row at Laurent indices `2*t+r` preserves weighted sums when
its length and parity exactly cover the centered window; all other coefficients are zero. -/
theorem sum_expandRow {r q T : ℕ} (hr : r < 2) (hT : 2 * T = 2 * (q - 1) + 2 * r)
    (hq : 0 < q) (x : ℕ → ℝ) (g : ℕ → ℝ) :
    ∑ i ∈ range (2 * T + 1), expandRow r q x i * g i = ∑ t ∈ range q, x t * g (2 * t + r) := by
  have hsplit : ∑ i ∈ range (2 * T + 1), expandRow r q x i * g i =
      ∑ i ∈ (range q).image (fun t ↦ 2 * t + r), expandRow r q x i * g i := by
    refine (sum_subset (fun i hi ↦ ?_) (fun i hi hni ↦ ?_)).symm
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp hi
      have := mem_range.mp ht
      exact mem_range.mpr (by omega)
    · unfold expandRow
      rw [ite_eq_right (fun h ↦ hni (mem_image.mpr ⟨i / 2, mem_range.mpr h.2, by omega⟩)),
        zero_mul]
  rw [hsplit, sum_image (fun a _ b _ h ↦ by omega)]
  refine sum_congr rfl fun t ht ↦ ?_
  have := mem_range.mp ht
  unfold expandRow
  rw [ite_eq_left ⟨by omega, by omega⟩, show (2 * t + r) / 2 = t by omega]

/-- **The compact pairing as a Laurent pairing.** -/
theorem compactMoment_sum_eq_laurent {r q T : ℕ} (hr : r < 2)
    (hT : 2 * T = 2 * (q - 1) + 2 * r) (hq : 0 < q) (x y : ℕ → ℝ) :
    ∑ t ∈ range q, ∑ u ∈ range q, x t * y u * residualMoment (compactDist q t u) =
      ∑ i ∈ range (2 * T + 1), ∑ j ∈ range (2 * T + 1), expandRow r q x i * expandRow r q y j *
        cosineRuleLaurentMoment residualMoment (((i + j : ℕ) : ℤ) - 2 * T) := by
  have inner : ∀ i, ∑ j ∈ range (2 * T + 1), expandRow r q x i * expandRow r q y j *
      cosineRuleLaurentMoment residualMoment (((i + j : ℕ) : ℤ) - 2 * T) =
      expandRow r q x i * ∑ u ∈ range q, y u *
        cosineRuleLaurentMoment residualMoment (((i + (2 * u + r) : ℕ) : ℤ) - 2 * T) := by
    intro i
    have h := sum_expandRow hr hT hq y
      (fun j ↦ cosineRuleLaurentMoment residualMoment (((i + j : ℕ) : ℤ) - 2 * T))
    rw [← h, mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  simp only [inner]
  rw [sum_expandRow hr hT hq x]
  refine sum_congr rfl fun t ht ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun u hu ↦ ?_
  have ht' := mem_range.mp ht
  have hu' := mem_range.mp hu
  have hd : ((((2 * t + r) + (2 * u + r) : ℕ) : ℤ) - 2 * T).natAbs / 2 = compactDist q t u := by
    unfold compactDist
    omega
  rw [cosineRuleLaurentMoment, hd]
  ring

end NavierStokes.Nonuniqueness.Determinant
