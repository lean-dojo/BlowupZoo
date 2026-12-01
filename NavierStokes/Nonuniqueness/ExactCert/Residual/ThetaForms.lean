/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.Tables

/-!
# The angular parts of the factor tables from sound tables

## Motivation

The residual is a polynomial in 26 factors. Each factor is a sum over the radial and angular
modes of a coefficient, a function of `β` and a function of `θ`. The functions of `θ` come in 16
families. How is each family, at a node `θ_n`, a sum of stored slots?

## The idea

At the node `θ_n` the modes are replaced by the stored modes `betaModesOf P T.lit n`. For each
family the angular part is then a sum over the index `k` of the second stage of three numbers:
a slot of a conversion row over `2^e`, an integer factor, and a slot of a node row over `2^62`.
The plain radial and polar families use the conversion numerators over `2^(4L)`. Their quotients
by `sin θ` use the quotient numerators, by the regrouping lemmas of level 8. The swirl quotients
use the swirl weights, and the single modes use the identity rows. Each statement has exactly
the shape that the error bound of a factor row asks for.

## Main results

All for every `L`, every `P`, sound tables `T`, every angular index `l < L` and every node
`n ≤ P` (scope: all).

* `ThetaTables.Sound.form_radialId`, `form_radialDθ`, `form_polarId`, `form_polarDθ`: the
  conversion rows.
* `form_radialQ`, `form_radialDθQ`, `form_polarQ`, `form_polarDθQ`, `form_polarDθDθQ`: the
  quotient rows.
* `form_swirlQ`, `form_swirlDθQ`, `form_swirlDθDθQ`: the swirl rows.
* `form_swirlId`, `form_swirlDθ`, `form_pressureId`, `form_pressureDθ`: the identity rows.

## Relations

These are the general forms of `NavierStokes.SpectralProfile.thetaForm_radialId` and its 15
companions, which are the case `L = 150`, `P = 612` with level 8's stored tables. The regrouping
lemmas are `sum_conversion_derivModes_divSinModes`, `sum_conversion_two_mul_divSinModes` and
`divSinModes_swirl_eq` of level 8, which hold for every `L`. `Residual.Program` uses each form
once for every factor of its family.

## What stays open

Nothing here.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Residual

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset NavierStokes.SpectralProfile

variable {L P : ℕ} {T : ThetaTables L P}

/-- The angular part of the family `radialId` from the conversion and cosine rows of sound
tables, for every `L`, `P`, `l < L` and node `n ≤ P`. -/
theorem ThetaTables.Sound.form_radialId (hT : T.Sound) (l : Fin L) {n : ℕ} (hn : n < P + 1) :
    let B := betaModesOf P T.lit n
    ∑ j : Fin (L + 1), (conversionNumerator L l j : ℝ) / 2 ^ (4 * L) * B 0 (2 * j) =
      ∑ k ∈ range (L + 1), (signedSlot T.wc k (T.conv l) : ℝ) / 2 ^ (4 * L) *
        ((((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (T.cos (2 * k)) : ℝ) / 2 ^ 62) := by
  intro B
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ ↦ ?_
  have hk := k.isLt
  rw [hT.conv_slot l l.isLt k hk, hT.cos_mode (by omega) hn]
  simp only [B]
  push_cast
  ring

/-- The angular part of the family `radialDθ` from the conversion and sine rows of sound
tables, for every `L`, `P`, `l < L` and node `n ≤ P`. -/
theorem ThetaTables.Sound.form_radialDθ (hT : T.Sound) (l : Fin L) {n : ℕ} (hn : n < P + 1) :
    let B := betaModesOf P T.lit n
    ∑ j : Fin (L + 1), (conversionNumerator L l j : ℝ) / 2 ^ (4 * L) *
        (derivModes B) 0 (2 * j) =
      ∑ k ∈ range (L + 1), (signedSlot T.wc k (T.conv l) : ℝ) / 2 ^ (4 * L) *
        ((((0 : ℕ) : ℤ) - ((2 * k : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (T.sin (2 * k)) : ℝ) / 2 ^ 62) := by
  intro B
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ ↦ ?_
  have hk := k.isLt
  rw [hT.conv_slot l l.isLt k hk, hT.sin_mode (by omega) hn]
  simp only [B, derivModes_zero]
  push_cast
  ring

/-- The angular part of the family `polarId` from the conversion and sine rows of sound tables,
for every `L`, `P`, `l < L` and node `n ≤ P`. -/
theorem ThetaTables.Sound.form_polarId (hT : T.Sound) (l : Fin L) {n : ℕ} (hn : n < P + 1) :
    let B := betaModesOf P T.lit n
    ∑ j : Fin (L + 1), (conversionNumerator L l j : ℝ) / 2 ^ (4 * L) *
        (2 * (j : ℝ) * B 1 (2 * j)) =
      ∑ k ∈ range (L + 1), (signedSlot T.wc k (T.conv l) : ℝ) / 2 ^ (4 * L) *
        ((((2 * k : ℕ) : ℤ) - ((0 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (T.sin (2 * k)) : ℝ) / 2 ^ 62) := by
  intro B
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ ↦ ?_
  have hk := k.isLt
  rw [hT.conv_slot l l.isLt k hk, hT.sin_mode (by omega) hn]
  simp only [B]
  push_cast
  ring

/-- The angular part of the family `polarDθ` from the conversion and cosine rows of sound
tables, for every `L`, `P`, `l < L` and node `n ≤ P`. -/
theorem ThetaTables.Sound.form_polarDθ (hT : T.Sound) (l : Fin L) {n : ℕ} (hn : n < P + 1) :
    let B := betaModesOf P T.lit n
    ∑ j : Fin (L + 1), (conversionNumerator L l j : ℝ) / 2 ^ (4 * L) *
        (2 * (j : ℝ) * (derivModes B) 1 (2 * j)) =
      ∑ k ∈ range (L + 1), (signedSlot T.wc k (T.conv l) : ℝ) / 2 ^ (4 * L) *
        ((((4 * k ^ 2 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (T.cos (2 * k)) : ℝ) / 2 ^ 62) := by
  intro B
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ ↦ ?_
  have hk := k.isLt
  rw [hT.conv_slot l l.isLt k hk, hT.cos_mode (by omega) hn]
  simp only [B, derivModes_one]
  push_cast
  ring

/-- The angular part of the family `radialQ` from the quotient and cosine rows of sound tables,
for every `L`, `P`, `l < L` and node `n ≤ P`. -/
theorem ThetaTables.Sound.form_radialQ (hT : T.Sound) (l : Fin L) {n : ℕ} (hn : n < P + 1) :
    let B := betaModesOf P T.lit n
    ∑ j : Fin (L + 1), (conversionNumerator L l j : ℝ) / 2 ^ (4 * L) *
        (derivModes (divSinModes B)) 0 (2 * j) =
      ∑ k ∈ range L, (signedSlot T.wq k (T.quot l) : ℝ) / 2 ^ (4 * L) *
        ((((0 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (T.cos (2 * k + 1)) : ℝ) / 2 ^ 62) := by
  intro B
  rw [sum_conversion_derivModes_divSinModes l, ← sum_neg_distrib]
  refine sum_congr rfl fun s hs ↦ ?_
  have hs' := mem_range.mp hs
  rw [hT.quot_slot l l.isLt s hs', hT.cos_mode (by omega) hn]
  simp only [B]
  push_cast
  ring

/-- The angular part of the family `radialDθQ` from the quotient and sine rows of sound tables,
for every `L`, `P`, `l < L` and node `n ≤ P`. -/
theorem ThetaTables.Sound.form_radialDθQ (hT : T.Sound) (l : Fin L) {n : ℕ} (hn : n < P + 1) :
    let B := betaModesOf P T.lit n
    ∑ j : Fin (L + 1), (conversionNumerator L l j : ℝ) / 2 ^ (4 * L) *
        (derivModes (divSinModes (derivModes B))) 0 (2 * j) =
      ∑ k ∈ range L, (signedSlot T.wq k (T.quot l) : ℝ) / 2 ^ (4 * L) *
        ((((2 * k + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (T.sin (2 * k + 1)) : ℝ) / 2 ^ 62) := by
  intro B
  rw [sum_conversion_derivModes_divSinModes l, ← sum_neg_distrib]
  refine sum_congr rfl fun s hs ↦ ?_
  have hs' := mem_range.mp hs
  rw [hT.quot_slot l l.isLt s hs', hT.sin_mode (by omega) hn]
  simp only [B, derivModes_zero]
  push_cast
  ring

/-- The angular part of the family `polarQ` from the quotient and cosine rows of sound tables,
for every `L`, `P`, `l < L` and node `n ≤ P`. -/
theorem ThetaTables.Sound.form_polarQ (hT : T.Sound) (l : Fin L) {n : ℕ} (hn : n < P + 1) :
    let B := betaModesOf P T.lit n
    ∑ j : Fin (L + 1), (conversionNumerator L l j : ℝ) / 2 ^ (4 * L) *
        (2 * (j : ℝ) * (divSinModes B) 1 (2 * j)) =
      ∑ k ∈ range L, (signedSlot T.wq k (T.quot l) : ℝ) / 2 ^ (4 * L) *
        ((((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (T.cos (2 * k + 1)) : ℝ) / 2 ^ 62) := by
  intro B
  rw [sum_conversion_two_mul_divSinModes l]
  refine sum_congr rfl fun s hs ↦ ?_
  have hs' := mem_range.mp hs
  rw [hT.quot_slot l l.isLt s hs', hT.cos_mode (by omega) hn]
  simp only [B]
  push_cast
  ring

/-- The angular part of the family `polarDθQ` from the quotient and sine rows of sound tables,
for every `L`, `P`, `l < L` and node `n ≤ P`. -/
theorem ThetaTables.Sound.form_polarDθQ (hT : T.Sound) (l : Fin L) {n : ℕ} (hn : n < P + 1) :
    let B := betaModesOf P T.lit n
    ∑ j : Fin (L + 1), (conversionNumerator L l j : ℝ) / 2 ^ (4 * L) *
        (2 * (j : ℝ) * (divSinModes (derivModes B)) 1 (2 * j)) =
      ∑ k ∈ range L, (signedSlot T.wq k (T.quot l) : ℝ) / 2 ^ (4 * L) *
        ((((0 : ℕ) : ℤ) - ((2 * k + 1 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (T.sin (2 * k + 1)) : ℝ) / 2 ^ 62) := by
  intro B
  rw [sum_conversion_two_mul_divSinModes l]
  refine sum_congr rfl fun s hs ↦ ?_
  have hs' := mem_range.mp hs
  rw [hT.quot_slot l l.isLt s hs', hT.sin_mode (by omega) hn]
  simp only [B, derivModes_zero]
  push_cast
  ring

/-- The angular part of the family `polarDθDθQ` from the quotient and cosine rows of sound
tables, for every `L`, `P`, `l < L` and node `n ≤ P`. -/
theorem ThetaTables.Sound.form_polarDθDθQ (hT : T.Sound) (l : Fin L) {n : ℕ}
    (hn : n < P + 1) :
    let B := betaModesOf P T.lit n
    ∑ j : Fin (L + 1), (conversionNumerator L l j : ℝ) / 2 ^ (4 * L) *
        (2 * (j : ℝ) * (divSinModes (derivModes (derivModes B))) 1 (2 * j)) =
      ∑ k ∈ range L, (signedSlot T.wq k (T.quot l) : ℝ) / 2 ^ (4 * L) *
        ((((0 : ℕ) : ℤ) - (((2 * k + 1) ^ 2 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (T.cos (2 * k + 1)) : ℝ) / 2 ^ 62) := by
  intro B
  rw [sum_conversion_two_mul_divSinModes l]
  refine sum_congr rfl fun s hs ↦ ?_
  have hs' := mem_range.mp hs
  rw [hT.quot_slot l l.isLt s hs', hT.cos_mode (by omega) hn]
  simp only [B, derivModes_zero, derivModes_one]
  push_cast
  ring

/-- The angular part of the family `swirlId` from the identity and sine rows of sound tables,
for every `L`, `P`, `l < L` and node `n ≤ P`. -/
theorem ThetaTables.Sound.form_swirlId (hT : T.Sound) (l : Fin L) {n : ℕ} (hn : n < P + 1) :
    let B := betaModesOf P T.lit n
    B 1 (2 * l + 1) =
      ∑ k ∈ range L, (signedSlot 240 k (T.ident l) : ℝ) / 2 ^ 0 *
        ((((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (T.sin (2 * k + 1)) : ℝ) / 2 ^ 62) := by
  intro B
  rw [sum_eq_single (l : ℕ) (fun k hk hkl ↦ by
      rw [hT.ident_slot l l.isLt k (mem_range.mp hk), ite_eq_right hkl]
      simp)
    (fun h ↦ absurd (mem_range.mpr l.isLt) h),
    hT.ident_slot l l.isLt l l.isLt, ite_eq_left (rfl : (l : ℕ) = l),
    hT.sin_mode (by omega) hn]
  simp only [B]
  push_cast
  ring

/-- The angular part of the family `swirlDθ` from the identity and cosine rows of sound tables,
for every `L`, `P`, `l < L` and node `n ≤ P`. -/
theorem ThetaTables.Sound.form_swirlDθ (hT : T.Sound) (l : Fin L) {n : ℕ} (hn : n < P + 1) :
    let B := betaModesOf P T.lit n
    (derivModes B) 1 (2 * l + 1) =
      ∑ k ∈ range L, (signedSlot 240 k (T.ident l) : ℝ) / 2 ^ 0 *
        ((((2 * k + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (T.cos (2 * k + 1)) : ℝ) / 2 ^ 62) := by
  intro B
  rw [sum_eq_single (l : ℕ) (fun k hk hkl ↦ by
      rw [hT.ident_slot l l.isLt k (mem_range.mp hk), ite_eq_right hkl]
      simp)
    (fun h ↦ absurd (mem_range.mpr l.isLt) h),
    hT.ident_slot l l.isLt l l.isLt, ite_eq_left (rfl : (l : ℕ) = l),
    hT.cos_mode (by omega) hn]
  simp only [B, derivModes_one]
  push_cast
  ring

/-- The angular part of the family `swirlQ` from the swirl and cosine rows of sound tables, for
every `L`, `P`, `l < L` and node `n ≤ P`. -/
theorem ThetaTables.Sound.form_swirlQ (hT : T.Sound) (l : Fin L) {n : ℕ} (hn : n < P + 1) :
    let B := betaModesOf P T.lit n
    (divSinModes B) 1 (2 * l + 1) =
      ∑ k ∈ range L, (signedSlot 240 k (T.swirl l) : ℝ) / 2 ^ 0 *
        ((((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (T.cos (2 * k)) : ℝ) / 2 ^ 62) := by
  intro B
  rw [divSinModes_swirl_eq l]
  refine sum_congr rfl fun t ht ↦ ?_
  have ht' := mem_range.mp ht
  rw [hT.swirl_slot l l.isLt t ht', hT.cos_mode (by omega) hn]
  simp only [B]
  push_cast
  ring

/-- The angular part of the family `swirlDθQ` from the swirl and sine rows of sound tables, for
every `L`, `P`, `l < L` and node `n ≤ P`. -/
theorem ThetaTables.Sound.form_swirlDθQ (hT : T.Sound) (l : Fin L) {n : ℕ} (hn : n < P + 1) :
    let B := betaModesOf P T.lit n
    (divSinModes (derivModes B)) 1 (2 * l + 1) =
      ∑ k ∈ range L, (signedSlot 240 k (T.swirl l) : ℝ) / 2 ^ 0 *
        ((((0 : ℕ) : ℤ) - ((2 * k : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (T.sin (2 * k)) : ℝ) / 2 ^ 62) := by
  intro B
  rw [divSinModes_swirl_eq l]
  refine sum_congr rfl fun t ht ↦ ?_
  have ht' := mem_range.mp ht
  rw [hT.swirl_slot l l.isLt t ht', hT.sin_mode (by omega) hn]
  simp only [B, derivModes_zero]
  push_cast
  ring

/-- The angular part of the family `swirlDθDθQ` from the swirl and cosine rows of sound tables,
for every `L`, `P`, `l < L` and node `n ≤ P`. -/
theorem ThetaTables.Sound.form_swirlDθDθQ (hT : T.Sound) (l : Fin L) {n : ℕ}
    (hn : n < P + 1) :
    let B := betaModesOf P T.lit n
    (divSinModes (derivModes (derivModes B))) 1 (2 * l + 1) =
      ∑ k ∈ range L, (signedSlot 240 k (T.swirl l) : ℝ) / 2 ^ 0 *
        ((((0 : ℕ) : ℤ) - ((4 * k ^ 2 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (T.cos (2 * k)) : ℝ) / 2 ^ 62) := by
  intro B
  rw [divSinModes_swirl_eq l]
  refine sum_congr rfl fun t ht ↦ ?_
  have ht' := mem_range.mp ht
  rw [hT.swirl_slot l l.isLt t ht', hT.cos_mode (by omega) hn]
  simp only [B, derivModes_zero, derivModes_one]
  push_cast
  ring

/-- The angular part of the family `pressureId` from the identity and cosine rows of sound
tables, for every `L`, `P`, `l < L` and node `n ≤ P`. -/
theorem ThetaTables.Sound.form_pressureId (hT : T.Sound) (l : Fin L) {n : ℕ}
    (hn : n < P + 1) :
    let B := betaModesOf P T.lit n
    B 0 (2 * l) =
      ∑ k ∈ range L, (signedSlot 240 k (T.ident l) : ℝ) / 2 ^ 0 *
        ((((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (T.cos (2 * k)) : ℝ) / 2 ^ 62) := by
  intro B
  rw [sum_eq_single (l : ℕ) (fun k hk hkl ↦ by
      rw [hT.ident_slot l l.isLt k (mem_range.mp hk), ite_eq_right hkl]
      simp)
    (fun h ↦ absurd (mem_range.mpr l.isLt) h),
    hT.ident_slot l l.isLt l l.isLt, ite_eq_left (rfl : (l : ℕ) = l),
    hT.cos_mode (by omega) hn]
  simp only [B]
  push_cast
  ring

/-- The angular part of the family `pressureDθ` from the identity and sine rows of sound
tables, for every `L`, `P`, `l < L` and node `n ≤ P`. -/
theorem ThetaTables.Sound.form_pressureDθ (hT : T.Sound) (l : Fin L) {n : ℕ}
    (hn : n < P + 1) :
    let B := betaModesOf P T.lit n
    (derivModes B) 0 (2 * l) =
      ∑ k ∈ range L, (signedSlot 240 k (T.ident l) : ℝ) / 2 ^ 0 *
        ((((0 : ℕ) : ℤ) - ((2 * k : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (T.sin (2 * k)) : ℝ) / 2 ^ 62) := by
  intro B
  rw [sum_eq_single (l : ℕ) (fun k hk hkl ↦ by
      rw [hT.ident_slot l l.isLt k (mem_range.mp hk), ite_eq_right hkl]
      simp)
    (fun h ↦ absurd (mem_range.mpr l.isLt) h),
    hT.ident_slot l l.isLt l l.isLt, ite_eq_left (rfl : (l : ℕ) = l),
    hT.sin_mode (by omega) hn]
  simp only [B, derivModes_zero]
  push_cast
  ring

end NavierStokes.Nonuniqueness.Exact.Residual
