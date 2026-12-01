/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.CombinedFieldRows
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.PhysMoments
public import NavierStokes.Nonuniqueness.Profile.Certificates.AngularConversionRows
public import NavierStokes.Nonuniqueness.Profile.GradientColumnMoments
public import NavierStokes.Nonuniqueness.Profile.Certificates.GradientPolarTails
public import CAS.Numerics.SuffixSlots
public import CAS.Numerics.MatrixPositivity
import NavierStokes.Nonuniqueness.Profile.FiniteRank.BiasRow

/-!
# The moments of the physical tables of the combined fields

The coefficients of the radial table of the combined field `k` at `sin ((2m + 2) β) cos (2tθ)`
are the slots of the packed combinations `momR k m` of the conversion rows with the data rows
over `2^676`; the cells `momP k m` of `cos β` times the table add two of them, and the moments
of the physical table are the natural sums `momNatRad` over `2^677`
(`moment_physTrig_radial_combined`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

open Finset PDE.Analysis CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.SpectralProfile NavierStokes.SpectralProfile.CompactifiedTrig

set_option exponentiation.threshold 700 in
/-- Each numerator in the 150-mode angular conversion is at most `2^601`. -/
theorem conversionNumerator_le {l t : ℕ} (hl : l < 150) :
    conversionNumerator 150 l t ≤ 2 ^ 601 := by
  unfold conversionNumerator
  split_ifs with ht ht0
  · have h1 := Nat.centralBinom_le_four_pow (l + 1 + t)
    have h2 := Nat.centralBinom_le_four_pow (l + 1 - t)
    have h3 : (4 : ℕ) ^ (l + 1 + t) * 4 ^ (l + 1 - t) = 2 ^ (4 * (l + 1)) := by
      rw [← pow_add, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; omega
    calc 1 * Nat.centralBinom (l + 1 + t) * Nat.centralBinom (l + 1 - t) *
          2 ^ (4 * 150 - 4 * (l + 1))
        ≤ 1 * (4 ^ (l + 1 + t) * 4 ^ (l + 1 - t)) * 2 ^ (4 * 150 - 4 * (l + 1)) := by
          rw [one_mul, one_mul]; gcongr
      _ = 2 ^ 600 := by rw [h3, one_mul, ← pow_add]; congr 1; omega
      _ ≤ 2 ^ 601 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  · have h1 := Nat.centralBinom_le_four_pow (l + 1 + t)
    have h2 := Nat.centralBinom_le_four_pow (l + 1 - t)
    have h3 : (4 : ℕ) ^ (l + 1 + t) * 4 ^ (l + 1 - t) = 2 ^ (4 * (l + 1)) := by
      rw [← pow_add, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; omega
    calc 2 * Nat.centralBinom (l + 1 + t) * Nat.centralBinom (l + 1 - t) *
          2 ^ (4 * 150 - 4 * (l + 1))
        ≤ 2 * (4 ^ (l + 1 + t) * 4 ^ (l + 1 - t)) * 2 ^ (4 * 150 - 4 * (l + 1)) := by
          rw [mul_assoc 2]; gcongr
      _ = 2 ^ 601 := by rw [h3, ← pow_succ', ← pow_add]; congr 1; omega
  · exact Nat.zero_le _

/-- The stored conversion row of the angular index `l`. -/
def momConvRow (l : ℕ) : ℕ := slot (840 * 151) l conversionLiteral150

/-- The coefficients of the radial table of the combined field `k` at `sin ((2m + 2) β)`. -/
def momR (k m : ℕ) : ℕ :=
  cond (Nat.blt m 300)
    (packedRowCombination 840 151 150 (2 ^ 174) (fun l ↦ slot 175 l (supRad k m)) momConvRow)
    (biasRow 840 151) % 2 ^ (840 * 151)

/-- Each converted radial moment row fits 151 slots of width 840. -/
theorem momR_lt (k m : ℕ) : momR k m < 2 ^ (840 * 151) := Nat.mod_lt _ (by positivity)

/-- Each active 175-bit radial slot of a combined field is bounded by the sum of 19 products of map
and field coefficients. -/
theorem natAbs_signedSlot_supRad_le {k m l : ℕ} (hk : k < 19) (hm : m < 300) (hl : l < 150) :
    (signedSlot 175 l (supRad k m)).natAbs ≤ 19 * (2 ^ 43 * 2 ^ 44) :=
  (fieldRows_combinedEvenField hk).rad_le m hm l hl

set_option exponentiation.threshold 900 in
/-- Decoding a converted radial moment row gives the 150-term angular conversion sum; rows from 300
onward decode to zero. -/
theorem signedSlot_momR {k : ℕ} (hk : k < 19) (m : ℕ) {t : ℕ} (ht : t < 151) :
    signedSlot 840 t (momR k m) = if m < 300 then
      ∑ l ∈ range 150, signedSlot 175 l (supRad k m) * conversionNumerator 150 l t else 0 := by
  have hb : slotBias 175 = 2 ^ 174 := slotBias_succ 174
  unfold momR
  rw [signedSlot, slot_mod_two_pow ht, ← signedSlot]
  by_cases hm : m < 300
  · have hmb : Nat.blt m 300 = true := Nat.blt_eq.mpr hm
    rw [hmb, Bool.cond_true, ite_eq_left hm]
    have hconv : ∀ l < 150, ∀ t < 151,
        signedSlot 840 t (momConvRow l) = conversionNumerator 150 l t := fun l hl t ht ↦
      signedSlot_conversionLiteral150 ⟨l, hl⟩ ⟨t, ht⟩
    have hfit : ∀ t < 151, FitsSlot 840 (∑ l ∈ range 150,
        ((slot 175 l (supRad k m) : ℕ) - ((2 ^ 174 : ℕ) : ℤ)) *
          signedSlot 840 t (momConvRow l)) := by
      intro t ht
      refine fitsSlot_sum_mul (a := 19 * (2 ^ 43 * 2 ^ 44)) (b := 2 ^ 601) (fun l hl ↦ ?_)
        (fun l hl ↦ ?_) (by norm_num)
      · have := natAbs_signedSlot_supRad_le hk hm hl
        rw [signedSlot, hb] at this
        exact_mod_cast this
      · rw [hconv l hl t ht, Int.natAbs_natCast]
        exact conversionNumerator_le hl
    have hrows : ∀ l < 150, momConvRow l < 2 ^ (840 * 151) := fun l _ ↦ slot_lt _ _ _
    rw [signedSlot_packedRowCombination (rows := momConvRow) hrows hfit ht]
    refine sum_congr rfl fun l hl ↦ ?_
    rw [hconv l (mem_range.mp hl) t ht, signedSlot, hb]
  · have hmb : Nat.blt m 300 = false := Bool.eq_false_iff.mpr fun h ↦ hm (Nat.blt_eq.mp h)
    rw [hmb, Bool.cond_false, ite_eq_right hm]
    exact signedSlot_biasRow (by norm_num) ht

set_option exponentiation.threshold 900 in
/-- The coefficients of the radial table of a combined field from the packed rows. -/
theorem radialEvenArray_combined {k : ℕ} (hk : k < 19) (m T : ℕ) :
    DecayingTrig.radialEvenArray (combinedEvenField k).radial m T =
      if T % 2 = 0 ∧ T / 2 < 151 then (signedSlot 840 (T / 2) (momR k m) : ℝ) / 2 ^ 676
      else 0 := by
  unfold DecayingTrig.radialEvenArray
  by_cases hT : T % 2 = 0 ∧ T / 2 < 151
  · rw [ite_eq_left hT, signedSlot_momR hk m hT.2]
    by_cases hm : m < 300
    · rw [dite_eq_left ⟨hm, hT⟩, ite_eq_left hm]
      push_cast
      rw [Finset.sum_div, ← Fin.sum_univ_eq_sum_range (fun l ↦ (signedSlot 175 l (supRad k m) : ℝ) *
        (conversionNumerator 150 l (T / 2) : ℝ) / 2 ^ 676) 150]
      refine sum_congr rfl fun l _ ↦ ?_
      rw [(fieldRows_combinedEvenField hk).rad_eq ⟨m, hm⟩ l,
        evenAngularConversion_eq_conversionNumerator l ⟨T / 2, hT.2⟩]
      rw [show angularScale 0 (l : ℕ) = 1 from rfl]
      push_cast
      field_simp
    · rw [dite_eq_right fun h ↦ hm h.1, ite_eq_right hm]
      simp
  · rw [ite_eq_right hT, dite_eq_right fun h ↦ hT h.2]

set_option exponentiation.threshold 900 in
/-- The converted radial moment slots satisfy the coefficient bound obtained from 150 terms and
conversion numerators at most `2^601`. -/
theorem natAbs_signedSlot_momR_le {k : ℕ} (hk : k < 19) (m : ℕ) {t : ℕ} (ht : t < 151) :
    (signedSlot 840 t (momR k m)).natAbs ≤ 150 * (19 * (2 ^ 43 * 2 ^ 44) * 2 ^ 601) := by
  rw [signedSlot_momR hk m ht]
  split_ifs with hm
  · refine (Int.natAbs_sum_le _ _).trans ?_
    calc ∑ l ∈ range 150, (signedSlot 175 l (supRad k m) *
          (conversionNumerator 150 l t : ℤ)).natAbs
        ≤ ∑ _l ∈ range 150, 19 * (2 ^ 43 * 2 ^ 44) * 2 ^ 601 := sum_le_sum fun l hl ↦ by
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul (natAbs_signedSlot_supRad_le hk hm (mem_range.mp hl))
            (conversionNumerator_le (mem_range.mp hl))
      _ = 150 * (19 * (2 ^ 43 * 2 ^ 44) * 2 ^ 601) := by simp
  · simp

/-- The rows `momR k m`, `m < 302`, as a list (the kernel evaluates each row once). -/
def momRRows (k : ℕ) : List ℕ := (List.range 302).map (momR k)

/-- The 302-entry radial moment-row list returns `momR` at every in-range index. -/
theorem momRRows_getD {k m : ℕ} (hm : m < 302) : (momRRows k).getD m 0 = momR k m := by
  rw [momRRows, List.getD_eq_getElem _ _ (by simpa using hm), List.getElem_map,
    List.getElem_range]

/-- The cells of `cos β` times the radial table: the sum of the rows `m - 1` and `m`. -/
def momP (k m : ℕ) : ℕ :=
  cond (Nat.beq m 0) ((momRRows k).getD 0 0)
    (packedRowCombination 840 151 2 1 (fun _ ↦ 2) fun r ↦ (momRRows k).getD (m - 1 + r) 0)

set_option exponentiation.threshold 900 in
/-- A radial moment-product slot is the sum of its current converted row and the preceding row, with
no preceding term at index zero. -/
theorem signedSlot_momP {k : ℕ} (hk : k < 19) {m : ℕ} (hm2 : m < 302) {t : ℕ} (ht : t < 151) :
    signedSlot 840 t (momP k m) = signedSlot 840 t (momR k m) +
      (if 1 ≤ m then signedSlot 840 t (momR k (m - 1)) else 0) := by
  unfold momP
  by_cases hm : m = 0
  · subst hm
    rw [show Nat.beq 0 0 = true from rfl, Bool.cond_true, momRRows_getD hm2]
    simp
  · have hb : Nat.beq m 0 = false := Bool.eq_false_iff.mpr fun h ↦ hm (Nat.eq_of_beq_eq_true h)
    rw [hb, Bool.cond_false, ite_eq_left (by omega : 1 ≤ m)]
    have hg : ∀ r < 2, (momRRows k).getD (m - 1 + r) 0 = momR k (m - 1 + r) :=
      fun r hr ↦ momRRows_getD (by omega)
    rw [show (fun r ↦ (momRRows k).getD (m - 1 + r) 0) = fun r ↦
      if r < 2 then momR k (m - 1 + r) else (momRRows k).getD (m - 1 + r) 0 by
        funext r; split_ifs with hr
        · exact hg r hr
        · rfl]
    have hfit : ∀ t < 151, FitsSlot 840 (∑ r ∈ range 2, (((2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) *
        signedSlot 840 t (if r < 2 then momR k (m - 1 + r) else
          (momRRows k).getD (m - 1 + r) 0)) := by
      intro t ht
      refine fitsSlot_sum_mul (a := 1) (b := 150 * (19 * (2 ^ 43 * 2 ^ 44) * 2 ^ 601))
        (fun r _ ↦ by norm_num) (fun r hr ↦ by
          rw [ite_eq_left hr]; exact natAbs_signedSlot_momR_le hk _ ht) (by norm_num)
    rw [signedSlot_packedRowCombination (fun r hr ↦ by rw [ite_eq_left hr]; exact momR_lt _ _)
      hfit ht]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [show m - 1 + 1 = m by omega, add_zero]
    push_cast
    ring

/-- The weighted absolute sum of the cells of row `m`. -/
def momAbs (k m b : ℕ) : ℕ :=
  natSum 151 fun t ↦ Nat.mul (biasedAbs (slotBias 840) (slot 840 t (momP k m))) ((2 * t) ^ b)

/-- The moment `(a, b)` of the physical radial table of the combined field `k`, times `2^677`. -/
def momNatRad (k a b : ℕ) : ℕ := natSum 302 fun m ↦ Nat.mul ((2 * m + 1) ^ a) (momAbs k m b)

/-- The biased absolute value of a slot, cast to ℝ, equals the absolute value of its signed
decoding. -/
theorem cast_biasedAbs_slotBias (w t x : ℕ) :
    ((biasedAbs (slotBias w) (slot w t x) : ℕ) : ℝ) = |((signedSlot w t x : ℤ) : ℝ)| := by
  have h := cast_biasedAbs (slotBias w) (slot w t x)
  rw [signedSlot]
  exact_mod_cast h

set_option exponentiation.threshold 1000 in
/-- The radial physical-component moment of a combined field equals its integer moment program
divided by `2^677`. -/
theorem moment_physTrig_radial_combined {k : ℕ} (hk : k < 19) (a b : ℕ) :
    ((combinedEvenField k).physTrig 0).moment a b = (momNatRad k a b : ℝ) / 2 ^ 677 := by
  rw [DecayingCoefficients.moment_physTrig_radial]
  simp only [radialEvenArray_combined hk]
  unfold momNatRad
  rw [natSum_eq_sum, Nat.cast_sum, Finset.sum_div]
  refine sum_congr rfl fun m hm302 ↦ ?_
  rw [sum_range_two_mul_add_one_of_odd (fun i ↦ by simp) 150]
  unfold momAbs
  rw [Nat.mul_eq, Nat.cast_mul, natSum_eq_sum, Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
  refine sum_congr rfl fun t ht ↦ ?_
  have ht' : t < 151 := mem_range.mp ht
  have hc : (2 * t) % 2 = 0 ∧ 2 * t / 2 < 151 := ⟨by omega, by omega⟩
  have h2 : 2 * t / 2 = t := by omega
  rw [ite_eq_left hc, h2]
  have e : ((signedSlot 840 t (momR k m) : ℝ) / 2 ^ 676 + (if 1 ≤ m then
      (if (2 * t) % 2 = 0 ∧ t < 151 then (signedSlot 840 t (momR k (m - 1)) : ℝ) / 2 ^ 676
        else 0) else 0)) / 2 = ((signedSlot 840 t (momP k m) : ℤ) : ℝ) / 2 ^ 677 := by
    rw [signedSlot_momP hk (mem_range.mp hm302) ht']
    have hc' : (2 * t) % 2 = 0 ∧ t < 151 := ⟨by omega, ht'⟩
    split_ifs <;> push_cast <;> ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 677), Nat.mul_eq]
  simp only [Nat.cast_mul, Nat.cast_pow]
  rw [cast_biasedAbs_slotBias]
  push_cast
  ring

/-! ### The polar tables -/

/-- The common polar conversion scale fits below `2^433`. -/
theorem polarScale_lt : polarScale < 2 ^ 433 := by decide +kernel

/-- Each of the 150 polar conversion weights is at most the common polar scale. -/
theorem polarWeight_le {l : ℕ} (hl : l < 150) : polarWeight l ≤ polarScale := by
  have h := polarDivisor_mul_polarWeight hl
  have hd : 1 ≤ polarDivisor l := Nat.one_le_iff_ne_zero.mpr (by unfold polarDivisor; positivity)
  nlinarith

/-- The conversion rows in slots of width `1136`. -/
def momConvWide (l : ℕ) : ℕ := DecayingCoefficients.widenRow 840 1136 8 151 (momConvRow l)

/-- The coefficients of the polar table of the combined field `k` at `sin ((2m + 2) β)`, times
`2 polarScale 2^676 / (2t)`. -/
def momRpol (k m : ℕ) : ℕ :=
  cond (Nat.blt m 301)
    (packedRowCombination 1136 151 150 (2 ^ 525)
      (fun l ↦ (signedSlot 175 l (supPol k m) * polarWeight l + 2 ^ 525).toNat) momConvWide)
    (biasRow 1136 151) % 2 ^ (1136 * 151)

/-- Each converted polar moment row fits 151 slots of width 1136. -/
theorem momRpol_lt (k m : ℕ) : momRpol k m < 2 ^ (1136 * 151) := Nat.mod_lt _ (by positivity)

/-- Each active 175-bit polar slot of a combined field is bounded by the sum of 19 map-field
coefficient products. -/
theorem natAbs_signedSlot_supPol_le {k m l : ℕ} (hk : k < 19) (hm : m < 301) (hl : l < 150) :
    (signedSlot 175 l (supPol k m)).natAbs ≤ 19 * (2 ^ 43 * 2 ^ 44) :=
  (fieldRows_combinedEvenField hk).pol_le m hm l hl

set_option exponentiation.threshold 1200 in
/-- Decoding a polar moment row gives the polar-weighted angular conversion sum; rows from 301
onward decode to zero. -/
theorem signedSlot_momRpol {k : ℕ} (hk : k < 19) (m : ℕ) {t : ℕ} (ht : t < 151) :
    signedSlot 1136 t (momRpol k m) = if m < 301 then ∑ l ∈ range 150,
      signedSlot 175 l (supPol k m) * polarWeight l * conversionNumerator 150 l t else 0 := by
  unfold momRpol
  rw [signedSlot, slot_mod_two_pow ht, ← signedSlot]
  by_cases hm : m < 301
  · have hmb : Nat.blt m 301 = true := Nat.blt_eq.mpr hm
    rw [hmb, Bool.cond_true, ite_eq_left hm]
    have hconv : ∀ l < 150, ∀ t < 151,
        signedSlot 1136 t (momConvWide l) = conversionNumerator 150 l t := fun l hl t ht ↦ by
      rw [momConvWide, DecayingCoefficients.signedSlot_widenRow (by norm_num) (by norm_num) _ ht]
      exact signedSlot_conversionLiteral150 ⟨l, hl⟩ ⟨t, ht⟩
    have hcoef : ∀ l < 150, (((signedSlot 175 l (supPol k m) * polarWeight l + 2 ^ 525).toNat :
        ℕ) : ℤ) - ((2 ^ 525 : ℕ) : ℤ) = signedSlot 175 l (supPol k m) * polarWeight l := by
      intro l hl
      have h1 := natAbs_signedSlot_supPol_le hk hm hl
      have h2 := polarWeight_le hl
      have h3 := polarScale_lt
      have h4 : (signedSlot 175 l (supPol k m) * polarWeight l).natAbs ≤ 2 ^ 525 := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        calc _ ≤ 19 * (2 ^ 43 * 2 ^ 44) * 2 ^ 433 := Nat.mul_le_mul h1 (h2.trans h3.le)
          _ ≤ 2 ^ 525 := by norm_num
      have h5 : -(2 ^ 525 : ℤ) ≤ signedSlot 175 l (supPol k m) * polarWeight l := by
        have h6 : |signedSlot 175 l (supPol k m) * (polarWeight l : ℤ)| ≤ (2 ^ 525 : ℤ) := by
          rw [← Int.natCast_natAbs]; exact_mod_cast h4
        exact (abs_le.mp h6).1
      rw [Int.toNat_of_nonneg (by linarith)]
      push_cast
      ring
    have hfit : ∀ t < 151, FitsSlot 1136 (∑ l ∈ range 150,
        ((((signedSlot 175 l (supPol k m) * polarWeight l + 2 ^ 525).toNat : ℕ) : ℤ) -
          ((2 ^ 525 : ℕ) : ℤ)) * signedSlot 1136 t (momConvWide l)) := by
      intro t ht
      refine fitsSlot_sum_mul (a := 19 * (2 ^ 43 * 2 ^ 44) * 2 ^ 433) (b := 2 ^ 601)
        (fun l hl ↦ ?_) (fun l hl ↦ ?_) (by norm_num)
      · rw [hcoef l hl, Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.mul_le_mul (natAbs_signedSlot_supPol_le hk hm hl)
          ((polarWeight_le hl).trans polarScale_lt.le)
      · rw [hconv l hl t ht, Int.natAbs_natCast]
        exact conversionNumerator_le hl
    have hrows : ∀ l < 150, momConvWide l < 2 ^ (1136 * 151) := fun l _ ↦
      DecayingCoefficients.widenRow_lt _ _ _ _ _
    rw [signedSlot_packedRowCombination (rows := momConvWide) hrows hfit ht]
    refine sum_congr rfl fun l hl ↦ ?_
    rw [hcoef l (mem_range.mp hl), hconv l (mem_range.mp hl) t ht]
  · have hmb : Nat.blt m 301 = false := Bool.eq_false_iff.mpr fun h ↦ hm (Nat.blt_eq.mp h)
    rw [hmb, Bool.cond_false, ite_eq_right hm]
    exact signedSlot_biasRow (by norm_num) ht

set_option exponentiation.threshold 1200 in
/-- The coefficients of the polar table of a combined field from the packed rows. -/
theorem polarEvenArray_combined {k : ℕ} (hk : k < 19) (m T : ℕ) :
    DecayingTrig.polarEvenArray (combinedEvenField k).overwrittenPolar m T =
      if T % 2 = 0 ∧ T / 2 < 151 then
        2 * ((T / 2 : ℕ) : ℝ) * (signedSlot 1136 (T / 2) (momRpol k m) : ℝ) /
          (2 * polarScale * 2 ^ 676)
      else 0 := by
  unfold DecayingTrig.polarEvenArray
  have hS : (0 : ℝ) < polarScale := by exact_mod_cast polarScale_pos
  by_cases hT : T % 2 = 0 ∧ T / 2 < 151
  · rw [ite_eq_left hT, signedSlot_momRpol hk m hT.2]
    by_cases hm : m < 301
    · rw [dite_eq_left ⟨hm, hT⟩, ite_eq_left hm]
      push_cast
      rw [Finset.mul_sum, Finset.sum_div, ← Fin.sum_univ_eq_sum_range (fun l ↦
        2 * ((T / 2 : ℕ) : ℝ) * ((signedSlot 175 l (supPol k m) : ℝ) * (polarWeight l : ℝ) *
          (conversionNumerator 150 l (T / 2) : ℝ)) / (2 * polarScale * 2 ^ 676)) 150]
      refine sum_congr rfl fun l _ ↦ ?_
      rw [(fieldRows_combinedEvenField hk).pol_eq ⟨m, hm⟩ l,
        evenAngularConversion_eq_conversionNumerator l ⟨T / 2, hT.2⟩]
      have hD := polarDivisor_mul_polarWeight l.isLt
      have hsc : (angularScale 2 (l : ℕ) : ℝ) = 2 * polarDivisor l := by
        rw [show angularScale 2 (l : ℕ) = 4 * ((2 * l + 2) * (2 * l + 3)) from rfl, polarDivisor]
        push_cast; ring
      have hD' : (polarDivisor l : ℝ) * polarWeight l = polarScale := by exact_mod_cast hD
      have hW : (0 : ℝ) < polarWeight l := by exact_mod_cast polarWeight_pos l.isLt
      have hd : (0 : ℝ) < polarDivisor l := by
        have : 0 < polarDivisor l := by unfold polarDivisor; positivity
        exact_mod_cast this
      rw [hsc, ← hD']
      push_cast
      field_simp
    · rw [dite_eq_right fun h ↦ hm h.1, ite_eq_right hm, Int.cast_zero, mul_zero, zero_div]
  · rw [ite_eq_right hT, dite_eq_right fun h ↦ hT h.2]

set_option exponentiation.threshold 1200 in
/-- The polar moment slots satisfy the 150-term bound including the `2^433` polar scale and `2^601`
conversion numerators. -/
theorem natAbs_signedSlot_momRpol_le {k : ℕ} (hk : k < 19) (m : ℕ) {t : ℕ} (ht : t < 151) :
    (signedSlot 1136 t (momRpol k m)).natAbs ≤
      150 * (19 * (2 ^ 43 * 2 ^ 44) * 2 ^ 433 * 2 ^ 601) := by
  rw [signedSlot_momRpol hk m ht]
  split_ifs with hm
  · refine (Int.natAbs_sum_le _ _).trans ?_
    calc ∑ l ∈ range 150, (signedSlot 175 l (supPol k m) * (polarWeight l : ℤ) *
          (conversionNumerator 150 l t : ℤ)).natAbs
        ≤ ∑ _l ∈ range 150, 19 * (2 ^ 43 * 2 ^ 44) * 2 ^ 433 * 2 ^ 601 :=
          sum_le_sum fun l hl ↦ by
            rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
            exact Nat.mul_le_mul (Nat.mul_le_mul
              (natAbs_signedSlot_supPol_le hk hm (mem_range.mp hl))
              ((polarWeight_le (mem_range.mp hl)).trans polarScale_lt.le))
              (conversionNumerator_le (mem_range.mp hl))
      _ = 150 * (19 * (2 ^ 43 * 2 ^ 44) * 2 ^ 433 * 2 ^ 601) := by simp
  · simp

/-- The rows `momRpol k m`, `m < 302`, as a list (the kernel evaluates each row once). -/
def momRpolRows (k : ℕ) : List ℕ := (List.range 302).map (momRpol k)

/-- The 302-entry polar moment-row list returns `momRpol` at every in-range index. -/
theorem momRpolRows_getD {k m : ℕ} (hm : m < 302) : (momRpolRows k).getD m 0 = momRpol k m := by
  rw [momRpolRows, List.getD_eq_getElem _ _ (by simpa using hm), List.getElem_map,
    List.getElem_range]

/-- The cells of `cos β` times the polar table. -/
def momPpol (k m : ℕ) : ℕ :=
  cond (Nat.beq m 0) ((momRpolRows k).getD 0 0)
    (packedRowCombination 1136 151 2 1 (fun _ ↦ 2) fun r ↦ (momRpolRows k).getD (m - 1 + r) 0)

set_option exponentiation.threshold 1200 in
/-- A polar moment-product slot adds the current converted row to the preceding row, taking the
preceding term as zero at index zero. -/
theorem signedSlot_momPpol {k : ℕ} (hk : k < 19) {m : ℕ} (hm2 : m < 302) {t : ℕ}
    (ht : t < 151) :
    signedSlot 1136 t (momPpol k m) = signedSlot 1136 t (momRpol k m) +
      (if 1 ≤ m then signedSlot 1136 t (momRpol k (m - 1)) else 0) := by
  unfold momPpol
  by_cases hm : m = 0
  · subst hm
    rw [show Nat.beq 0 0 = true from rfl, Bool.cond_true, momRpolRows_getD hm2]
    simp
  · have hb : Nat.beq m 0 = false := Bool.eq_false_iff.mpr fun h ↦ hm (Nat.eq_of_beq_eq_true h)
    rw [hb, Bool.cond_false, ite_eq_left (by omega : 1 ≤ m)]
    have hg : ∀ r < 2, (momRpolRows k).getD (m - 1 + r) 0 = momRpol k (m - 1 + r) :=
      fun r hr ↦ momRpolRows_getD (by omega)
    rw [show (fun r ↦ (momRpolRows k).getD (m - 1 + r) 0) = fun r ↦
      if r < 2 then momRpol k (m - 1 + r) else (momRpolRows k).getD (m - 1 + r) 0 by
        funext r; split_ifs with hr
        · exact hg r hr
        · rfl]
    have hfit : ∀ t < 151, FitsSlot 1136 (∑ r ∈ range 2, (((2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) *
        signedSlot 1136 t (if r < 2 then momRpol k (m - 1 + r) else
          (momRpolRows k).getD (m - 1 + r) 0)) := by
      intro t ht
      refine fitsSlot_sum_mul (a := 1)
        (b := 150 * (19 * (2 ^ 43 * 2 ^ 44) * 2 ^ 433 * 2 ^ 601))
        (fun r _ ↦ by norm_num) (fun r hr ↦ by
          rw [ite_eq_left hr]; exact natAbs_signedSlot_momRpol_le hk _ ht) (by norm_num)
    rw [signedSlot_packedRowCombination (fun r hr ↦ by rw [ite_eq_left hr]; exact momRpol_lt _ _)
      hfit ht]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [show m - 1 + 1 = m by omega, add_zero]
    push_cast
    ring

/-- The weighted absolute sum of the polar cells of row `m`. -/
def momAbsPol (k m b : ℕ) : ℕ :=
  natSum 151 fun t ↦
    Nat.mul (biasedAbs (slotBias 1136) (slot 1136 t (momPpol k m))) ((2 * t) ^ (b + 1))

/-- The term of row `m` in the polar moment `(a, b)`. -/
def momTermPol (k a b m : ℕ) : ℕ := Nat.mul ((2 * m + 1) ^ a) (momAbsPol k m b)

/-- The moment `(a, b)` of the physical polar table of the combined field `k`, times
`4 polarScale 2^676`. -/
def momNatPol (k a b : ℕ) : ℕ := natSum 302 (momTermPol k a b)

/-- The sum of `f (m₀ + i)` over `i < c`. -/
def natSumFrom (m₀ c : ℕ) (f : ℕ → ℕ) : ℕ := natSum c fun i ↦ f (m₀ + i)

/-- Split a natural-number program sum into its initial `n` terms and the next `c` terms. -/
theorem natSum_add_eq_natSumFrom (n c : ℕ) (f : ℕ → ℕ) :
    natSum (n + c) f = natSum n f + natSumFrom n c f := by
  unfold natSumFrom
  simp only [natSum_eq_sum]
  rw [Finset.sum_range_add]

/-- The polar moment in two halves of the rows. -/
theorem momNatPol_eq_halves (k a b : ℕ) :
    momNatPol k a b =
      natSumFrom 0 151 (momTermPol k a b) + natSumFrom 151 151 (momTermPol k a b) := by
  have h0 : natSumFrom 0 151 (momTermPol k a b) = natSum 151 (momTermPol k a b) := by
    unfold natSumFrom
    simp only [zero_add]
  rw [h0, ← natSum_add_eq_natSumFrom]
  rfl

set_option exponentiation.threshold 1200 in
/-- The polar physical-component moment equals its integer moment program divided by
`4 * polarScale * 2^676`. -/
theorem moment_physTrig_polar_combined {k : ℕ} (hk : k < 19) (a b : ℕ) :
    ((combinedEvenField k).physTrig 1).moment a b =
      (momNatPol k a b : ℝ) / (4 * polarScale * 2 ^ 676) := by
  have hS : (0 : ℝ) < polarScale := by exact_mod_cast polarScale_pos
  rw [DecayingCoefficients.moment_physTrig_polar]
  simp only [polarEvenArray_combined hk]
  unfold momNatPol momTermPol
  rw [natSum_eq_sum, Nat.cast_sum, Finset.sum_div]
  refine sum_congr rfl fun m hm302 ↦ ?_
  rw [sum_range_two_mul_add_one_of_odd (fun i ↦ by simp) 150]
  unfold momAbsPol
  rw [Nat.mul_eq, Nat.cast_mul, natSum_eq_sum, Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
  refine sum_congr rfl fun t ht ↦ ?_
  have ht' : t < 151 := mem_range.mp ht
  have hc : (2 * t) % 2 = 0 ∧ 2 * t / 2 < 151 := ⟨by omega, by omega⟩
  have h2 : 2 * t / 2 = t := by omega
  rw [ite_eq_left hc, h2]
  have e : (2 * (t : ℝ) * (signedSlot 1136 t (momRpol k m) : ℝ) / (2 * polarScale * 2 ^ 676) +
      (if 1 ≤ m then (if (2 * t) % 2 = 0 ∧ t < 151 then 2 * (t : ℝ) *
        (signedSlot 1136 t (momRpol k (m - 1)) : ℝ) / (2 * polarScale * 2 ^ 676) else 0)
          else 0)) / 2 =
      2 * (t : ℝ) * ((signedSlot 1136 t (momPpol k m) : ℤ) : ℝ) / (4 * polarScale * 2 ^ 676) := by
    rw [signedSlot_momPpol hk (mem_range.mp hm302) ht']
    have hc' : (2 * t) % 2 = 0 ∧ t < 151 := ⟨by omega, ht'⟩
    split_ifs <;> push_cast <;> field_simp <;> ring
  rw [e, abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * t),
    abs_of_pos (by positivity : (0 : ℝ) < 4 * polarScale * 2 ^ 676), Nat.mul_eq]
  simp only [Nat.cast_mul, Nat.cast_pow]
  rw [cast_biasedAbs_slotBias]
  push_cast
  ring

/-! ### The swirl tables -/

/-- The swirl rows of the combined field `k`, zero past the last row. -/
def supSwW (k m : ℕ) : ℕ := cond (Nat.blt m 300) (supSw k m) (biasRow 175 150)

/-- Every zero-extended combined swirl row fits 150 slots of width 175. -/
theorem supSwW_lt {k : ℕ} (hk : k < 19) (m : ℕ) : supSwW k m < 2 ^ (175 * 150) := by
  unfold supSwW
  by_cases hm : m < 300
  · rw [(Nat.blt_eq.mpr hm : Nat.blt m 300 = true), Bool.cond_true]
    exact (fieldRows_combinedEvenField hk).sw_lt m hm
  · rw [(Bool.eq_false_iff.mpr fun h ↦ hm (Nat.blt_eq.mp h) : Nat.blt m 300 = false),
      Bool.cond_false, biasRow, constSlots_eq (by norm_num)]
    exact packSlots_lt fun _ _ ↦ slotBias_lt 175

/-- The zero-extended swirl row preserves the original slots below row 300 and decodes to zero
thereafter. -/
theorem signedSlot_supSwW {k : ℕ} (m : ℕ) {l : ℕ} (hl : l < 150) :
    signedSlot 175 l (supSwW k m) = if m < 300 then signedSlot 175 l (supSw k m) else 0 := by
  unfold supSwW
  by_cases hm : m < 300
  · rw [(Nat.blt_eq.mpr hm : Nat.blt m 300 = true), Bool.cond_true, ite_eq_left hm]
  · rw [(Bool.eq_false_iff.mpr fun h ↦ hm (Nat.blt_eq.mp h) : Nat.blt m 300 = false),
      Bool.cond_false, ite_eq_right hm]
    exact signedSlot_biasRow (by norm_num) hl

/-- Every slot of the zero-extended swirl row satisfies the combined 19-field coefficient bound. -/
theorem natAbs_signedSlot_supSwW_le {k : ℕ} (hk : k < 19) (m : ℕ) {l : ℕ} (hl : l < 150) :
    (signedSlot 175 l (supSwW k m)).natAbs ≤ 19 * (2 ^ 43 * 2 ^ 44) := by
  rw [signedSlot_supSwW m hl]
  split_ifs with hm
  · exact (fieldRows_combinedEvenField hk).sw_le m hm l hl
  · simp

/-- The coefficients of the swirl table of a combined field from the stored rows. -/
theorem swirlEvenArray_combined {k : ℕ} (hk : k < 19) (m T : ℕ) :
    DecayingTrig.swirlEvenArray (combinedEvenField k).swirl m T =
      if T % 2 = 1 ∧ T / 2 < 150 then (signedSlot 175 (T / 2) (supSwW k m) : ℝ) / 2 ^ 76
      else 0 := by
  unfold DecayingTrig.swirlEvenArray
  by_cases hT : T % 2 = 1 ∧ T / 2 < 150
  · rw [ite_eq_left hT, signedSlot_supSwW m hT.2]
    by_cases hm : m < 300
    · rw [dite_eq_left ⟨hm, hT⟩, ite_eq_left hm,
        (fieldRows_combinedEvenField hk).sw_eq ⟨m, hm⟩ ⟨T / 2, hT.2⟩]
      rw [show angularScale 4 (T / 2) = 1 from rfl]
      push_cast
      ring
    · rw [dite_eq_right fun h ↦ hm h.1, ite_eq_right hm, Int.cast_zero, zero_div]
  · rw [ite_eq_right hT, dite_eq_right fun h ↦ hT h.2]

/-- The cells of `cos β` times the swirl table. -/
def momPsw (k m : ℕ) : ℕ :=
  cond (Nat.beq m 0) (supSwW k 0)
    (packedRowCombination 175 150 2 1 (fun _ ↦ 2) fun r ↦ supSwW k (m - 1 + r))

/-- A swirl moment-product slot adds the current zero-extended row to the preceding row, omitting
the preceding term at zero. -/
theorem signedSlot_momPsw {k : ℕ} (hk : k < 19) (m : ℕ) {l : ℕ} (hl : l < 150) :
    signedSlot 175 l (momPsw k m) = signedSlot 175 l (supSwW k m) +
      (if 1 ≤ m then signedSlot 175 l (supSwW k (m - 1)) else 0) := by
  unfold momPsw
  by_cases hm : m = 0
  · subst hm
    simp
  · have hb : Nat.beq m 0 = false := Bool.eq_false_iff.mpr fun h ↦ hm (Nat.eq_of_beq_eq_true h)
    rw [hb, Bool.cond_false, ite_eq_left (by omega : 1 ≤ m)]
    have hfit : ∀ l < 150, FitsSlot 175 (∑ r ∈ range 2, (((2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) *
        signedSlot 175 l (supSwW k (m - 1 + r))) := by
      intro l hl
      refine fitsSlot_sum_mul (a := 1) (b := 19 * (2 ^ 43 * 2 ^ 44))
        (fun r _ ↦ by norm_num) (fun r _ ↦ natAbs_signedSlot_supSwW_le hk _ hl) (by norm_num)
    rw [signedSlot_packedRowCombination (fun r _ ↦ supSwW_lt hk _) hfit hl]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [show m - 1 + 1 = m by omega, add_zero]
    push_cast
    ring

/-- The weighted absolute sum of the swirl cells of row `m`. -/
def momAbsSw (k m b : ℕ) : ℕ :=
  natSum 150 fun l ↦ Nat.mul (biasedAbs (slotBias 175) (slot 175 l (momPsw k m))) ((2 * l + 1) ^ b)

/-- The moment `(a, b)` of the physical swirl table of the combined field `k`, times `2^77`. -/
def momNatSw (k a b : ℕ) : ℕ := natSum 302 fun m ↦ Nat.mul ((2 * m + 1) ^ a) (momAbsSw k m b)

/-- The swirl physical-component moment of a combined field equals its integer moment program
divided by `2^77`. -/
theorem moment_physTrig_swirl_combined {k : ℕ} (hk : k < 19) (a b : ℕ) :
    ((combinedEvenField k).physTrig 2).moment a b = (momNatSw k a b : ℝ) / 2 ^ 77 := by
  rw [DecayingCoefficients.moment_physTrig_swirl]
  simp only [swirlEvenArray_combined hk]
  unfold momNatSw
  rw [natSum_eq_sum, Nat.cast_sum, Finset.sum_div]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [sum_range_two_mul_add_one_of_even (fun i ↦ by simp) 150]
  unfold momAbsSw
  rw [Nat.mul_eq, Nat.cast_mul, natSum_eq_sum, Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
  refine sum_congr rfl fun l hl ↦ ?_
  have hl' : l < 150 := mem_range.mp hl
  have hc : (2 * l + 1) % 2 = 1 ∧ (2 * l + 1) / 2 < 150 := ⟨by omega, by omega⟩
  have h2 : (2 * l + 1) / 2 = l := by omega
  rw [ite_eq_left hc, h2]
  have e : ((signedSlot 175 l (supSwW k m) : ℝ) / 2 ^ 76 + (if 1 ≤ m then
      (if (2 * l + 1) % 2 = 1 ∧ l < 150 then (signedSlot 175 l (supSwW k (m - 1)) : ℝ) / 2 ^ 76
        else 0) else 0)) / 2 = ((signedSlot 175 l (momPsw k m) : ℤ) : ℝ) / 2 ^ 77 := by
    rw [signedSlot_momPsw hk m hl']
    have hc' : (2 * l + 1) % 2 = 1 ∧ l < 150 := ⟨by omega, hl'⟩
    split_ifs <;> push_cast <;> ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 77), Nat.mul_eq]
  simp only [Nat.cast_mul, Nat.cast_pow]
  rw [cast_biasedAbs_slotBias]
  push_cast
  ring

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
