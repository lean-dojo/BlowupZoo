/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.ReserveRanges
public import CAS.CEGA
public meta import DeGregorio.Stability.Refined.Canonical.ReserveRanges

/-!
# Rational endpoint boxes for the refined boundary reserve

These inequalities use the coarse endpoint jet intervals certified from the
canonical spline. Cancellation of the simple profile zero occurs before the
box calculation, so every denominator is uniformly separated from zero.
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Stability.Refined.Canonical

open Set Profiles.Comparison
open CAS.Continuum RationalInterval

private def originBox : RationalInterval := ⟨⟨0, 1 / 800⟩, by cega [fast]⟩
private def rightBox : RationalInterval := ⟨⟨3999 / 400, 10⟩, by cega [fast]⟩
private def unitBox : RationalInterval := ⟨⟨-1, 1⟩, by cega [fast]⟩

private theorem origin_bulk_le (x a b : ℝ) (hx : x ∈ Icc (0 : ℝ) (1 / 800))
    (ha : a ∈ Icc (-1 : ℝ) 1) (hb : b ∈ Icc (-1 : ℝ) 1) :
    scaledBulk x a b true ≤ 201 := by
  have hX : originBox.MemReal x := by simpa [originBox, MemReal] using hx
  have hA : unitBox.MemReal a := by simpa [unitBox, MemReal] using ha
  have hB : unitBox.MemReal b := by simpa [unitBox, MemReal] using hb
  let P := (const 10).add originBox
  let D := (const 250).add (originBox.powNat 2)
  have hp : 0 < P.lo := by cega [fast]
  have hd : 0 < D.lo := by cega [fast]
  have hP := invPositive_sound hp (add_sound (memReal_const 10) hX)
  have hD := invPositive_sound hd (add_sound (memReal_const 250) (powNat_sound hX 2))
  have h := bulkRange_sound hX hA hB hP hD true
  have he : (bulkRange originBox unitBox unitBox
      (P.invPositive hp) (D.invPositive hd) true).hi ≤ 201 := by
    clear h hP hD
    revert hp hd
    cega [fast]
  exact h.2.trans (by exact_mod_cast he)

/-- The first endpoint rescaling stays in a fixed bounded interval. -/
theorem abs_origin_scaledCoefficient_le (x F T : ℝ) (hx : x ∈ Icc (0 : ℝ) (1 / 800))
    (hF : F ∈ Icc (-1 : ℝ) (-999 / 1000)) (hT : T ∈ Icc (0 : ℝ) (1 / 10)) :
    |T * (100 - x ^ 2) / (100 * (-F))| ≤ 1 := by
  cega

/-- The natural origin factorization also bounds the rescaled right derivative. -/
theorem abs_origin_scaledCoefficientDeriv_le (x F fx T : ℝ) (hx : x ∈ Icc (0 : ℝ) (1 / 800))
    (hF : F ∈ Icc (-1 : ℝ) (-999 / 1000))
    (hfx : fx ∈ Icc (-1 : ℝ) (-999 / 1000)) (hT : T ∈ Icc (0 : ℝ) (1 / 10)) :
    |(-F * (100 - x ^ 2) * T + T * ((100 - x ^ 2) * fx + (x ^ 2 + 100) * F)) /
      (100 * F ^ 2)| ≤ 1 := by
  cega

/-- The first-panel rational box has a positive refined reserve. -/
theorem origin_reserve_nonneg (x F fx a b : ℝ) (hx : x ∈ Icc (0 : ℝ) (1 / 800))
    (hF : F ∈ Icc (-1 : ℝ) (-999 / 1000))
    (hfx : fx ∈ Icc (-1 : ℝ) (-999 / 1000))
    (ha : a ∈ Icc (-1 : ℝ) 1) (hb : b ∈ Icc (-1 : ℝ) 1) :
    0 ≤ (137 / 20) * kernelNumerator x * (10 - x) -
      scaledBulk x a b true * (x + 10) * (-F + fx / 5) := by
  have hbulk := origin_bulk_le x a b hx ha hb
  have hfactor : 0 ≤ (x + 10) * (-F + fx / 5) :=
    mul_nonneg (by linarith [hx.1]) (by linarith [hF.2, hfx.1])
  have hfactor_upper : (x + 10) * (-F + fx / 5) ≤ 9 := by cega
  have hN := kernelNumerator_lowerBound x
  have hprod := mul_le_mul hN (show (9 : ℝ) ≤ 10 - x by linarith [hx.2])
    (by norm_num : (0 : ℝ) ≤ 9) (by linarith : 0 ≤ kernelNumerator x)
  nlinarith [mul_le_mul_of_nonneg_right hbulk hfactor]

/-- Dividing out the endpoint zero bounds the rescaled coefficient. -/
theorem abs_right_scaledCoefficient_le (x F fxx : ℝ) (hx : x ∈ Icc (3999 / 400 : ℝ) 10)
    (hF : F ∈ Icc (663 / 1000 : ℝ) (665 / 1000))
    (hfxx : fxx ∈ Icc (-1 : ℝ) 0) :
    |fxx * (x + 10) / (100 * F)| ≤ 1 := by
  cega

/-- One further endpoint factor bounds the outgoing derivative. -/
theorem abs_right_scaledCoefficientDeriv_le (x F fx fxx T : ℝ) (hx : x ∈ Icc (3999 / 400 : ℝ) 10)
    (hF : F ∈ Icc (663 / 1000 : ℝ) (665 / 1000))
    (hfx : fx ∈ Icc (663 / 1000 : ℝ) (665 / 1000))
    (hfxx : fxx ∈ Icc (-1 : ℝ) 0) (hT : T ∈ Icc (-200 : ℝ) 200) :
    |(x * (10 - x) * F * (x + 10) * T +
      fxx * (x * (x + 10) * fx - (x ^ 2 + 100) * F)) / (100 * F ^ 2)| ≤ 10 := by
  let J : RationalInterval := ⟨⟨663 / 1000, 665 / 1000⟩, by cega [fast]⟩
  let Q : RationalInterval := ⟨⟨-1, 0⟩, by cega [fast]⟩
  let U : RationalInterval := ⟨⟨-200, 200⟩, by cega [fast]⟩
  have hX : rightBox.MemReal x := by simpa [rightBox, MemReal] using hx
  have hF' : J.MemReal F := by norm_num [J, MemReal]; constructor <;> linarith [hF.1, hF.2]
  have hfx' : J.MemReal fx := by
    norm_num [J, MemReal]; constructor <;> linarith [hfx.1, hfx.2]
  have hfxx' : Q.MemReal fxx := by simpa [Q, MemReal] using hfxx
  have hT' : U.MemReal T := by simpa [U, MemReal] using hT
  have hr := sub_sound (memReal_const 10) hX
  have hp := add_sound hX (memReal_const 10)
  have hnum := add_sound (mul_sound (mul_sound (mul_sound (mul_sound hX hr) hF') hp) hT')
    (mul_sound hfxx' (sub_sound (mul_sound (mul_sound hX hp) hfx')
      (mul_sound (add_sound (powNat_sound hX 2) (memReal_const 100)) hF')))
  have hden := mul_sound (memReal_const 100) (powNat_sound hF' 2)
  have hd : 0 < ((const 100).mul (J.powNat 2)).lo := by cega [fast]
  have h := abs_le_absMax (divPositive_sound hd hnum hden)
  have he :
      ((((((rightBox.mul ((const 10).sub rightBox)).mul J).mul
        (rightBox.add (const 10))).mul U).add
          (Q.mul (((rightBox.mul (rightBox.add (const 10))).mul J).sub
            (((rightBox.powNat 2).add (const 100)).mul J)))).divPositive
              ((const 100).mul (J.powNat 2)) hd).absMax ≤ 10 := by
    clear h
    revert hd
    cega [fast]
  exact h.trans (by exact_mod_cast he)

/-- The right bulk after incorporating one endpoint factor into `c = (10-x)b`. -/
def rightScaledBulk (x a c : ℝ) : ℝ :=
  x ^ 4 * (10 - x) ^ 2 / 2500 +
    625 * (a - 11 / 100 + 13 * x ^ 2 / 10000) ^ 2 * x ^ 2 * (10 - x) ^ 2 +
    (2 + x ^ 2 / 20) * (10 - x) ^ 2 +
    (3 / 100) * x ^ 4 * (1 + (10 - x) ^ 2 / (10 + x) ^ 2) +
    (100 / 27) * c ^ 2 * (10 - x) ^ 4

/-- Incorporating the endpoint factor preserves the exact bulk density. -/
theorem rightScaledBulk_eq (x a b : ℝ) :
    rightScaledBulk x a ((10 - x) * b) = scaledBulk x a b false := by
  unfold rightScaledBulk scaledBulk
  simp only [Bool.false_eq_true, ite_false]
  cas

private theorem right_bulk_le (x a c : ℝ) (hx : x ∈ Icc (3999 / 400 : ℝ) 10)
    (ha : a ∈ Icc (-1 : ℝ) 1) (hc : c ∈ Icc (-10 : ℝ) 10) :
    rightScaledBulk x a c ≤ 302 := by
  have hX : rightBox.MemReal x := by simpa [rightBox, MemReal] using hx
  have hA : unitBox.MemReal a := by simpa [unitBox, MemReal] using ha
  let P := (const 10).add rightBox
  let D := (const 250).add (rightBox.powNat 2)
  have hp : 0 < P.lo := by cega [fast]
  have hd : 0 < D.lo := by cega [fast]
  have hP := invPositive_sound hp (add_sound (memReal_const 10) hX)
  have hD := invPositive_sound hd (add_sound (memReal_const 250) (powNat_sound hX 2))
  have h := bulkRange_sound hX hA (memReal_const 0) hP hD false
  norm_num only [Rat.cast_zero] at h
  have he : (bulkRange rightBox unitBox (const 0)
      (P.invPositive hp) (D.invPositive hd) false).hi ≤ 301 := by
    clear h hP hD
    revert hp hd
    cega [fast]
  have hbase : scaledBulk x a 0 false ≤ 301 := by
    exact h.2.trans (show _ ≤ (301 : ℝ) by exact_mod_cast he)
  have hlast : (100 / 27) * c ^ 2 * (10 - x) ^ 4 ≤ 1 := by cega
  have heq : rightScaledBulk x a c =
      scaledBulk x a 0 false + (100 / 27) * c ^ 2 * (10 - x) ^ 4 := by
    unfold rightScaledBulk scaledBulk
    simp only [Bool.false_eq_true, ite_false]
    cas
  rw [heq]
  linarith

/-- The final two panels have a positive reserve after endpoint cancellation. -/
theorem right_reserve_nonneg (x F fx a c : ℝ) (hx : x ∈ Icc (3999 / 400 : ℝ) 10)
    (hF : F ∈ Icc (663 / 1000 : ℝ) (665 / 1000))
    (hfx : fx ∈ Icc (663 / 1000 : ℝ) (665 / 1000))
    (ha : a ∈ Icc (-1 : ℝ) 1) (hc : c ∈ Icc (-10 : ℝ) 10) :
    0 ≤ (137 / 20) * kernelNumerator x * x -
      rightScaledBulk x a c * (x + 10) * (F - fx / 3) := by
  have hbulk := right_bulk_le x a c hx ha hc
  have hfactor : 0 ≤ (x + 10) * (F - fx / 3) :=
    mul_nonneg (by linarith [hx.1]) (by linarith [hF.1, hfx.2])
  have hfactor_upper : (x + 10) * (F - fx / 3) ≤ 10 := by cega
  have hN := kernelNumerator_lowerBound x
  have hprod := mul_le_mul hN (show (9 : ℝ) ≤ x by linarith [hx.1])
    (by norm_num : (0 : ℝ) ≤ 9) (by linarith : 0 ≤ kernelNumerator x)
  nlinarith [mul_le_mul_of_nonneg_right hbulk hfactor]

end DeGregorio.Stability.Refined.Canonical
