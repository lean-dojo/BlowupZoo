/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Certificates.ThetaConversionRows
public import NavierStokes.Nonuniqueness.Profile.Certificates.ThetaNodeCosRows
public import NavierStokes.Nonuniqueness.Profile.Certificates.ThetaNodeSinRows
public import NavierStokes.Nonuniqueness.Profile.ResidualBetaCoefficients

/-!
# The angular parts of the factor tables from the stored rows

At the node `θ_n` with the stored modes `betaModesOf 612 trigTableLiteral612 n`, the angular part
of each of the 16 angular families of the factor tables (`ResidualFactorModes`) is the sum over
the second-stage index `k` of a stored conversion slot over `2^e`, an integer factor and a stored
node slot over `2^62` (`thetaForm_radialId` and its companions): the conversion numerators for
the plain radial and polar families, the quotient numerators for their quotient families, the
swirl quotient weights and the identity for the single modes.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset

/-- Row `l` of the stored conversion numerators. -/
def thetaConvRow (l : ℕ) : ℕ := slot (840 * 151) l conversionLiteral150

/-- Row `l` of the stored swirl quotient weights. -/
def thetaSwirlRow (l : ℕ) : ℕ := slot (240 * 150) l swirlQuotientLiteral150

/-- Row `l` of the stored identity. -/
def thetaIdentityRow (l : ℕ) : ℕ := slot (240 * 150) l identityLiteral150

/-- The stored 302 by 613 cosine rows decode in signed 352-bit slots to the cosine word modes at
scale `2^62`. -/
theorem thetaCosSlot {i n : ℕ} (hi : i < 302) (hn : n < 613) :
    (signedSlot 352 n (slot (352 * 613) i thetaCosLiteral) : ℝ) / 2 ^ 62 =
      betaModesOf 612 trigTableLiteral612 n 0 i := by
  rw [signedSlot_thetaCosLiteral ⟨i, hi⟩ hn, pairedWordEntry_trigTableWords612, betaModesOf]
  simp [betaWord, signedSlot, slotBias_succ 63]
  norm_num

/-- The stored 302 by 613 sine rows decode in signed 352-bit slots to the sine word modes at scale
`2^62`. -/
theorem thetaSinSlot {i n : ℕ} (hi : i < 302) (hn : n < 613) :
    (signedSlot 352 n (slot (352 * 613) i thetaSinLiteral) : ℝ) / 2 ^ 62 =
      betaModesOf 612 trigTableLiteral612 n 1 i := by
  rw [signedSlot_thetaSinLiteral ⟨i, hi⟩ hn, pairedWordEntry_trigTableWords612, betaModesOf]
  simp [betaWord, signedSlot, slotBias_succ 63]
  norm_num

set_option exponentiation.threshold 1024 in
/-- The angular part of the family `radialId` from the stored conversion and node rows. -/
theorem thetaForm_radialId (l : Fin 150) {n : ℕ} (hn : n < 613) :
    let B := betaModesOf 612 trigTableLiteral612 n
    ∑ j : Fin (150 + 1), (conversionNumerator 150 l j : ℝ) / 2 ^ (4 * 150) *
        B 0 (2 * j) =
      ∑ k ∈ range 151, (signedSlot 840 k (thetaConvRow l) : ℝ) / 2 ^ 600 *
        ((((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (slot (352 * 613) (2 * k) thetaCosLiteral) : ℝ) / 2 ^ 62) := by
  intro B
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ ↦ ?_
  have hk := k.isLt
  rw [thetaConvRow, signedSlot_conversionLiteral150 l k, thetaCosSlot (by omega) hn]
  simp only [B]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The angular part of the family `radialDθ` from the stored conversion and node rows. -/
theorem thetaForm_radialDθ (l : Fin 150) {n : ℕ} (hn : n < 613) :
    let B := betaModesOf 612 trigTableLiteral612 n
    ∑ j : Fin (150 + 1), (conversionNumerator 150 l j : ℝ) / 2 ^ (4 * 150) *
        (derivModes B) 0 (2 * j) =
      ∑ k ∈ range 151, (signedSlot 840 k (thetaConvRow l) : ℝ) / 2 ^ 600 *
        ((((0 : ℕ) : ℤ) - ((2 * k : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (slot (352 * 613) (2 * k) thetaSinLiteral) : ℝ) / 2 ^ 62) := by
  intro B
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ ↦ ?_
  have hk := k.isLt
  rw [thetaConvRow, signedSlot_conversionLiteral150 l k, thetaSinSlot (by omega) hn]
  simp only [B, derivModes_zero]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The angular part of the family `polarId` from the stored conversion and node rows. -/
theorem thetaForm_polarId (l : Fin 150) {n : ℕ} (hn : n < 613) :
    let B := betaModesOf 612 trigTableLiteral612 n
    ∑ j : Fin (150 + 1), (conversionNumerator 150 l j : ℝ) / 2 ^ (4 * 150) *
        (2 * (j : ℝ) * B 1 (2 * j)) =
      ∑ k ∈ range 151, (signedSlot 840 k (thetaConvRow l) : ℝ) / 2 ^ 600 *
        ((((2 * k : ℕ) : ℤ) - ((0 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (slot (352 * 613) (2 * k) thetaSinLiteral) : ℝ) / 2 ^ 62) := by
  intro B
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ ↦ ?_
  have hk := k.isLt
  rw [thetaConvRow, signedSlot_conversionLiteral150 l k, thetaSinSlot (by omega) hn]
  simp only [B]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The angular part of the family `polarDθ` from the stored conversion and node rows. -/
theorem thetaForm_polarDθ (l : Fin 150) {n : ℕ} (hn : n < 613) :
    let B := betaModesOf 612 trigTableLiteral612 n
    ∑ j : Fin (150 + 1), (conversionNumerator 150 l j : ℝ) / 2 ^ (4 * 150) *
        (2 * (j : ℝ) * (derivModes B) 1 (2 * j)) =
      ∑ k ∈ range 151, (signedSlot 840 k (thetaConvRow l) : ℝ) / 2 ^ 600 *
        ((((4 * k ^ 2 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (slot (352 * 613) (2 * k) thetaCosLiteral) : ℝ) / 2 ^ 62) := by
  intro B
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ ↦ ?_
  have hk := k.isLt
  rw [thetaConvRow, signedSlot_conversionLiteral150 l k, thetaCosSlot (by omega) hn]
  simp only [B, derivModes_one]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The angular part of the family `radialQ` from the stored conversion and node rows. -/
theorem thetaForm_radialQ (l : Fin 150) {n : ℕ} (hn : n < 613) :
    let B := betaModesOf 612 trigTableLiteral612 n
    ∑ j : Fin (150 + 1), (conversionNumerator 150 l j : ℝ) / 2 ^ (4 * 150) *
        (derivModes (divSinModes B)) 0 (2 * j) =
      ∑ k ∈ range 150, (signedSlot 856 k (quotientConversionRow150 l) : ℝ) / 2 ^ 600 *
        ((((0 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (slot (352 * 613) (2 * k + 1) thetaCosLiteral) : ℝ) / 2 ^ 62) := by
  intro B
  rw [sum_conversion_derivModes_divSinModes l, ← sum_neg_distrib]
  refine sum_congr rfl fun s hs ↦ ?_
  have hs' := mem_range.mp hs
  rw [(signedSlot_quotientConversionRow150 l hs').1, thetaCosSlot (by omega) hn]
  simp only [B]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The angular part of the family `radialDθQ` from the stored conversion and node rows. -/
theorem thetaForm_radialDθQ (l : Fin 150) {n : ℕ} (hn : n < 613) :
    let B := betaModesOf 612 trigTableLiteral612 n
    ∑ j : Fin (150 + 1), (conversionNumerator 150 l j : ℝ) / 2 ^ (4 * 150) *
        (derivModes (divSinModes (derivModes B))) 0 (2 * j) =
      ∑ k ∈ range 150, (signedSlot 856 k (quotientConversionRow150 l) : ℝ) / 2 ^ 600 *
        ((((2 * k + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (slot (352 * 613) (2 * k + 1) thetaSinLiteral) : ℝ) / 2 ^ 62) := by
  intro B
  rw [sum_conversion_derivModes_divSinModes l, ← sum_neg_distrib]
  refine sum_congr rfl fun s hs ↦ ?_
  have hs' := mem_range.mp hs
  rw [(signedSlot_quotientConversionRow150 l hs').1, thetaSinSlot (by omega) hn]
  simp only [B, derivModes_zero]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The angular part of the family `polarQ` from the stored conversion and node rows. -/
theorem thetaForm_polarQ (l : Fin 150) {n : ℕ} (hn : n < 613) :
    let B := betaModesOf 612 trigTableLiteral612 n
    ∑ j : Fin (150 + 1), (conversionNumerator 150 l j : ℝ) / 2 ^ (4 * 150) *
        (2 * (j : ℝ) * (divSinModes B) 1 (2 * j)) =
      ∑ k ∈ range 150, (signedSlot 856 k (quotientConversionRow150 l) : ℝ) / 2 ^ 600 *
        ((((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (slot (352 * 613) (2 * k + 1) thetaCosLiteral) : ℝ) / 2 ^ 62) := by
  intro B
  rw [sum_conversion_two_mul_divSinModes l]
  refine sum_congr rfl fun s hs ↦ ?_
  have hs' := mem_range.mp hs
  rw [(signedSlot_quotientConversionRow150 l hs').1, thetaCosSlot (by omega) hn]
  simp only [B]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The angular part of the family `polarDθQ` from the stored conversion and node rows. -/
theorem thetaForm_polarDθQ (l : Fin 150) {n : ℕ} (hn : n < 613) :
    let B := betaModesOf 612 trigTableLiteral612 n
    ∑ j : Fin (150 + 1), (conversionNumerator 150 l j : ℝ) / 2 ^ (4 * 150) *
        (2 * (j : ℝ) * (divSinModes (derivModes B)) 1 (2 * j)) =
      ∑ k ∈ range 150, (signedSlot 856 k (quotientConversionRow150 l) : ℝ) / 2 ^ 600 *
        ((((0 : ℕ) : ℤ) - ((2 * k + 1 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (slot (352 * 613) (2 * k + 1) thetaSinLiteral) : ℝ) / 2 ^ 62) := by
  intro B
  rw [sum_conversion_two_mul_divSinModes l]
  refine sum_congr rfl fun s hs ↦ ?_
  have hs' := mem_range.mp hs
  rw [(signedSlot_quotientConversionRow150 l hs').1, thetaSinSlot (by omega) hn]
  simp only [B, derivModes_zero]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The angular part of the family `polarDθDθQ` from the stored conversion and node rows. -/
theorem thetaForm_polarDθDθQ (l : Fin 150) {n : ℕ} (hn : n < 613) :
    let B := betaModesOf 612 trigTableLiteral612 n
    ∑ j : Fin (150 + 1), (conversionNumerator 150 l j : ℝ) / 2 ^ (4 * 150) *
        (2 * (j : ℝ) * (divSinModes (derivModes (derivModes B))) 1 (2 * j)) =
      ∑ k ∈ range 150, (signedSlot 856 k (quotientConversionRow150 l) : ℝ) / 2 ^ 600 *
        ((((0 : ℕ) : ℤ) - (((2 * k + 1) ^ 2 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (slot (352 * 613) (2 * k + 1) thetaCosLiteral) : ℝ) / 2 ^ 62) := by
  intro B
  rw [sum_conversion_two_mul_divSinModes l]
  refine sum_congr rfl fun s hs ↦ ?_
  have hs' := mem_range.mp hs
  rw [(signedSlot_quotientConversionRow150 l hs').1, thetaCosSlot (by omega) hn]
  simp only [B, derivModes_zero, derivModes_one]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The angular part of the family `swirlId` from the stored conversion and node rows. -/
theorem thetaForm_swirlId (l : Fin 150) {n : ℕ} (hn : n < 613) :
    let B := betaModesOf 612 trigTableLiteral612 n
    B 1 (2 * l + 1) =
      ∑ k ∈ range 150, (signedSlot 240 k (thetaIdentityRow l) : ℝ) / 2 ^ 0 *
        ((((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (slot (352 * 613) (2 * k + 1) thetaSinLiteral) : ℝ) / 2 ^ 62) := by
  intro B
  rw [sum_eq_single (l : ℕ) (fun k _ hk ↦ by
      rw [thetaIdentityRow, signedSlot_identityRow150 l (by simp_all),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
      simp)
    (fun h ↦ absurd (mem_range.mpr l.isLt) h), thetaIdentityRow,
    signedSlot_identityRow150 l l.isLt, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    thetaSinSlot (by omega) hn]
  simp only [B]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The angular part of the family `swirlDθ` from the stored conversion and node rows. -/
theorem thetaForm_swirlDθ (l : Fin 150) {n : ℕ} (hn : n < 613) :
    let B := betaModesOf 612 trigTableLiteral612 n
    (derivModes B) 1 (2 * l + 1) =
      ∑ k ∈ range 150, (signedSlot 240 k (thetaIdentityRow l) : ℝ) / 2 ^ 0 *
        ((((2 * k + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (slot (352 * 613) (2 * k + 1) thetaCosLiteral) : ℝ) / 2 ^ 62) := by
  intro B
  rw [sum_eq_single (l : ℕ) (fun k _ hk ↦ by
      rw [thetaIdentityRow, signedSlot_identityRow150 l (by simp_all),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
      simp)
    (fun h ↦ absurd (mem_range.mpr l.isLt) h), thetaIdentityRow,
    signedSlot_identityRow150 l l.isLt, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    thetaCosSlot (by omega) hn]
  simp only [B, derivModes_one]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The angular part of the family `swirlQ` from the stored conversion and node rows. -/
theorem thetaForm_swirlQ (l : Fin 150) {n : ℕ} (hn : n < 613) :
    let B := betaModesOf 612 trigTableLiteral612 n
    (divSinModes B) 1 (2 * l + 1) =
      ∑ k ∈ range 150, (signedSlot 240 k (thetaSwirlRow l) : ℝ) / 2 ^ 0 *
        ((((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (slot (352 * 613) (2 * k) thetaCosLiteral) : ℝ) / 2 ^ 62) := by
  intro B
  rw [divSinModes_swirl_eq l]
  refine sum_congr rfl fun t ht ↦ ?_
  have ht' := mem_range.mp ht
  rw [thetaSwirlRow, signedSlot_swirlQuotientRow150 l ht', thetaCosSlot (by omega) hn]
  simp only [B]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The angular part of the family `swirlDθQ` from the stored conversion and node rows. -/
theorem thetaForm_swirlDθQ (l : Fin 150) {n : ℕ} (hn : n < 613) :
    let B := betaModesOf 612 trigTableLiteral612 n
    (divSinModes (derivModes B)) 1 (2 * l + 1) =
      ∑ k ∈ range 150, (signedSlot 240 k (thetaSwirlRow l) : ℝ) / 2 ^ 0 *
        ((((0 : ℕ) : ℤ) - ((2 * k : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (slot (352 * 613) (2 * k) thetaSinLiteral) : ℝ) / 2 ^ 62) := by
  intro B
  rw [divSinModes_swirl_eq l]
  refine sum_congr rfl fun t ht ↦ ?_
  have ht' := mem_range.mp ht
  rw [thetaSwirlRow, signedSlot_swirlQuotientRow150 l ht', thetaSinSlot (by omega) hn]
  simp only [B, derivModes_zero]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The angular part of the family `swirlDθDθQ` from the stored conversion and node rows. -/
theorem thetaForm_swirlDθDθQ (l : Fin 150) {n : ℕ} (hn : n < 613) :
    let B := betaModesOf 612 trigTableLiteral612 n
    (divSinModes (derivModes (derivModes B))) 1 (2 * l + 1) =
      ∑ k ∈ range 150, (signedSlot 240 k (thetaSwirlRow l) : ℝ) / 2 ^ 0 *
        ((((0 : ℕ) : ℤ) - ((4 * k ^ 2 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (slot (352 * 613) (2 * k) thetaCosLiteral) : ℝ) / 2 ^ 62) := by
  intro B
  rw [divSinModes_swirl_eq l]
  refine sum_congr rfl fun t ht ↦ ?_
  have ht' := mem_range.mp ht
  rw [thetaSwirlRow, signedSlot_swirlQuotientRow150 l ht', thetaCosSlot (by omega) hn]
  simp only [B, derivModes_zero, derivModes_one]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The angular part of the family `pressureId` from the stored conversion and node rows. -/
theorem thetaForm_pressureId (l : Fin 150) {n : ℕ} (hn : n < 613) :
    let B := betaModesOf 612 trigTableLiteral612 n
    B 0 (2 * l) =
      ∑ k ∈ range 150, (signedSlot 240 k (thetaIdentityRow l) : ℝ) / 2 ^ 0 *
        ((((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (slot (352 * 613) (2 * k) thetaCosLiteral) : ℝ) / 2 ^ 62) := by
  intro B
  rw [sum_eq_single (l : ℕ) (fun k _ hk ↦ by
      rw [thetaIdentityRow, signedSlot_identityRow150 l (by simp_all),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
      simp)
    (fun h ↦ absurd (mem_range.mpr l.isLt) h), thetaIdentityRow,
    signedSlot_identityRow150 l l.isLt, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    thetaCosSlot (by omega) hn]
  simp only [B]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The angular part of the family `pressureDθ` from the stored conversion and node rows. -/
theorem thetaForm_pressureDθ (l : Fin 150) {n : ℕ} (hn : n < 613) :
    let B := betaModesOf 612 trigTableLiteral612 n
    (derivModes B) 0 (2 * l) =
      ∑ k ∈ range 150, (signedSlot 240 k (thetaIdentityRow l) : ℝ) / 2 ^ 0 *
        ((((0 : ℕ) : ℤ) - ((2 * k : ℕ) : ℤ) : ℤ) : ℝ) *
          ((signedSlot 352 n (slot (352 * 613) (2 * k) thetaSinLiteral) : ℝ) / 2 ^ 62) := by
  intro B
  rw [sum_eq_single (l : ℕ) (fun k _ hk ↦ by
      rw [thetaIdentityRow, signedSlot_identityRow150 l (by simp_all),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
      simp)
    (fun h ↦ absurd (mem_range.mpr l.isLt) h), thetaIdentityRow,
    signedSlot_identityRow150 l l.isLt, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    thetaSinSlot (by omega) hn]
  simp only [B, derivModes_zero]
  push_cast
  ring

end NavierStokes.SpectralProfile
