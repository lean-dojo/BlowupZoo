/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.ReserveAlgebra

/-!
# Rational enclosures of the refined reserve

All reciprocals have explicit positive interval denominators. The same arithmetic
expression is replayed for every paper panel; no sampled value is used as evidence
for an interval. Both cutoff factors and the step at `6.5` are checked on their
respective supports.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open CAS.Continuum RationalInterval Profiles.Comparison

/-- Enclosure of `x f'' ψ`, given an enclosure of `1/(-f)`. -/
def coefficientRange (X FXX IU : RationalInterval) : RationalInterval :=
  ((FXX.mul ((const 100).sub (X.powNat 2))).mul IU).mul (const (1 / 100))

/-- Enclosure of `x² (f'' ψ)'`, retaining the signed cancellation. -/
def coefficientDerivRange (X F FX FXX FXXX IU : RationalInterval) : RationalInterval :=
  let V := (const 100).sub (X.powNat 2)
  let R := (((X.mul F.neg).mul V).mul FXXX).add
    (FXX.mul (((X.mul V).mul FX).sub (((X.powNat 2).add (const 100)).mul F.neg)))
  (R.mul (IU.powNat 2)).mul (const (1 / 100))

/-- Enclosure of the bulk density with its endpoint poles removed.
`IP` and `ID` enclose `1/(10+x)` and `1/(250+x²)`, respectively. -/
def bulkRange (X A B IP ID : RationalInterval) (left : Bool) : RationalInterval :=
  let R := (const 10).sub X
  let H := (A.sub (const (11 / 100))).add ((const (13 / 10000)).mul (X.powNat 2))
  let t₀ := ((X.powNat 4).mul (R.powNat 2)).mul (const (1 / 2500))
  let t₁ := ((((const 625).mul (H.powNat 2)).mul (X.powNat 2)).mul (R.powNat 2))
  let t₂ := ((const 2).add ((X.powNat 2).mul (const (1 / 20)))).mul (R.powNat 2)
  let t₃ := ((const (3 / 100)).mul (X.powNat 4)).mul
    ((const 1).add ((R.powNat 2).mul (IP.powNat 2)))
  let t₄ := if left then
    (((((const (20 / 9)).mul (B.powNat 2)).mul (R.powNat 2)).mul (X.powNat 6)).mul ID)
    else ((const (100 / 27)).mul (B.powNat 2)).mul (R.powNat 6)
  (((t₀.add t₁).add t₂).add t₃).add t₄

/-- Enclosure of the cleared reserve for either profile factor. -/
def reserveRange (X F FX E : RationalInterval) (origin : Bool) : RationalInterval :=
  let R := (const 10).sub X
  let N := ((const 100).sub ((X.powNat 2).mul (const (1 / 2)))).add
    ((const (3 / 1000)).mul (X.powNat 4))
  let H := if origin then F.sub ((X.mul FX).mul (const (1 / 5)))
    else F.add ((R.mul FX).mul (const (1 / 3)))
  ((((const (137 / 20)).mul N).mul X).mul R).sub
    ((E.mul (X.add (const 10))).mul H.neg)

/-- Every inverse used by the regular-panel replay has a positive denominator. -/
def RegularPanelCheck (i : ℕ) : Prop :=
  let X := coordinateRange i
  let F := valueRange i
  let P := (const 10).add X
  let D := (const 250).add (X.powNat 2)
  if hF : 0 < F.neg.lo then
    if hP : 0 < P.lo then
      if hD : 0 < D.lo then
        let IU := F.neg.invPositive hF
        let A := coefficientRange X (secondRange i) IU
        let B := coefficientDerivRange X F (firstRange i) (secondRange i) (thirdRange i) IU
        ∀ origin left : Bool,
          (if origin then i < 4800 else 3200 ≤ i) →
          (if left then i ≤ 5200 else 5200 ≤ i) →
          0 ≤ (reserveRange X F (firstRange i)
            (bulkRange X A B (P.invPositive hP) (D.invPositive hD) left) origin).lo
      else False
    else False
  else False

instance (i : ℕ) : Decidable (RegularPanelCheck i) := by
  unfold RegularPanelCheck
  infer_instance

noncomputable section

/-- Soundness of the first coefficient enclosure. -/
theorem coefficientRange_sound {X FXX IU : RationalInterval} {x f fxx : ℝ}
    (hx : X.MemReal x) (hfxx : FXX.MemReal fxx) (hiu : IU.MemReal (-f)⁻¹) :
    (coefficientRange X FXX IU).MemReal (scaledCoefficient x f fxx) := by
  have h := mul_sound (mul_sound
    (mul_sound hfxx (sub_sound (memReal_const 100) (powNat_sound hx 2))) hiu)
      (memReal_const (1 / 100))
  convert h using 1
  · rfl
  · unfold scaledCoefficient
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    ring

/-- Soundness of the signed derivative enclosure. -/
theorem coefficientDerivRange_sound {X F FX FXX FXXX IU : RationalInterval}
    {x f fx fxx fxxx : ℝ} (hx : X.MemReal x) (hf : F.MemReal f)
    (hfx : FX.MemReal fx) (hfxx : FXX.MemReal fxx) (hfxxx : FXXX.MemReal fxxx)
    (hiu : IU.MemReal (-f)⁻¹) :
    (coefficientDerivRange X F FX FXX FXXX IU).MemReal
      (scaledCoefficientDeriv x f fx fxx fxxx) := by
  have hv := sub_sound (memReal_const 100) (powNat_sound hx 2)
  have h := mul_sound (mul_sound (add_sound
    (mul_sound (mul_sound (mul_sound hx (neg_sound hf)) hv) hfxxx)
    (mul_sound hfxx (sub_sound (mul_sound (mul_sound hx hv) hfx)
      (mul_sound (add_sound (powNat_sound hx 2) (memReal_const 100)) (neg_sound hf)))))
    (powNat_sound hiu 2)) (memReal_const (1 / 100))
  convert h using 1
  · rfl
  · unfold scaledCoefficientDeriv
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]
    ring

/-- Soundness of the nonsingular bulk enclosure, including both step branches. -/
theorem bulkRange_sound {X A B IP ID : RationalInterval} {x a b : ℝ}
    (hx : X.MemReal x) (ha : A.MemReal a) (hb : B.MemReal b)
    (hip : IP.MemReal (10 + x)⁻¹) (hid : ID.MemReal (250 + x ^ 2)⁻¹) (left : Bool) :
    (bulkRange X A B IP ID left).MemReal (scaledBulk x a b left) := by
  have hr := sub_sound (memReal_const 10) hx
  have hh := add_sound (sub_sound ha (memReal_const (11 / 100)))
    (mul_sound (memReal_const (13 / 10000)) (powNat_sound hx 2))
  have ht₀ := mul_sound (mul_sound (powNat_sound hx 4) (powNat_sound hr 2))
    (memReal_const (1 / 2500))
  have ht₁ := mul_sound (mul_sound
    (mul_sound (memReal_const 625) (powNat_sound hh 2)) (powNat_sound hx 2))
    (powNat_sound hr 2)
  have ht₂ := mul_sound (add_sound (memReal_const 2)
    (mul_sound (powNat_sound hx 2) (memReal_const (1 / 20)))) (powNat_sound hr 2)
  have ht₃ := mul_sound (mul_sound (memReal_const (3 / 100)) (powNat_sound hx 4))
    (add_sound (memReal_const 1) (mul_sound (powNat_sound hr 2) (powNat_sound hip 2)))
  have htL := mul_sound (mul_sound (mul_sound
    (mul_sound (memReal_const (20 / 9)) (powNat_sound hb 2)) (powNat_sound hr 2))
    (powNat_sound hx 6)) hid
  have htR := mul_sound (mul_sound (memReal_const (100 / 27)) (powNat_sound hb 2))
    (powNat_sound hr 6)
  cases left
  · have h := add_sound (add_sound (add_sound (add_sound ht₀ ht₁) ht₂) ht₃) htR
    convert h using 1
    · rfl
    · unfold scaledBulk
      norm_num only [Bool.false_eq_true, ite_false, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
      simp only [div_eq_mul_inv, inv_pow]
      ring
  · have h := add_sound (add_sound (add_sound (add_sound ht₀ ht₁) ht₂) ht₃) htL
    convert h using 1
    · rfl
    · unfold scaledBulk
      norm_num only [ite_true, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
      simp only [div_eq_mul_inv, inv_pow]
      ring

/-- Soundness of the final reserve enclosure for either cutoff factor. -/
theorem reserveRange_sound {X F FX E : RationalInterval} {x f fx e : ℝ}
    (hx : X.MemReal x) (hf : F.MemReal f) (hfx : FX.MemReal fx) (he : E.MemReal e)
    (origin : Bool) :
    (reserveRange X F FX E origin).MemReal
      (reserveMargin x (if origin then f - x * fx / 5 else f + (10 - x) * fx / 3) e) := by
  have hr := sub_sound (memReal_const 10) hx
  have hn := add_sound (sub_sound (memReal_const 100)
    (mul_sound (powNat_sound hx 2) (memReal_const (1 / 2))))
    (mul_sound (memReal_const (3 / 1000)) (powNat_sound hx 4))
  have hl := mul_sound (mul_sound (mul_sound (memReal_const (137 / 20)) hn) hx) hr
  have ht := mul_sound he (add_sound hx (memReal_const 10))
  have hh₀ := sub_sound hf (mul_sound (mul_sound hx hfx) (memReal_const (1 / 5)))
  have hh₁ := add_sound hf (mul_sound (mul_sound hr hfx) (memReal_const (1 / 3)))
  cases origin
  · have h := sub_sound hl (mul_sound ht (neg_sound hh₁))
    convert h using 1
    · rfl
    · unfold reserveMargin kernelNumerator
      norm_num only [Bool.false_eq_true, ite_false, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
      ring
  · have h := sub_sound hl (mul_sound ht (neg_sound hh₀))
    convert h using 1
    · rfl
    · unfold reserveMargin kernelNumerator
      norm_num only [ite_true, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
      ring

end

end DeGregorio.Stability.Refined.Canonical
