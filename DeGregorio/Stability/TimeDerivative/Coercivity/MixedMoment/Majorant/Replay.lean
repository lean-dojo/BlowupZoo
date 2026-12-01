/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant.Data
public import CAS.Continuum.Interval.Elementary.Sqrt
public import CAS.Continuum.Interval.Rational.Arithmetic

/-!
# Interval evaluation and continuum soundness of the normalized coefficient

The four positive denominators are checked separately. Square roots use checked
integer Newton brackets. `coefficientRangeWith_sound` transports every
arithmetic step to the corresponding real interval and encloses the coefficient
throughout its input box.
-/

@[expose] public section

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant

open CAS.Continuum RationalInterval

/-- The four numerator/denominator range pairs for arbitrary moment and Young bounds. -/
def coefficientTermsWith (parameters : MomentParameters) (X P S : RationalInterval) :
    Fin 4 → RationalInterval × RationalInterval :=
  let r := (const 10).sub X
  let y := (const 10).add X
  let N := ((const 3).mul (X.powNat 4)).sub ((const 500).mul (X.powNat 2)) |>.add (const 100000)
  let C := (const 23).mul ((X.powNat 2).add (const 50))
  let F := (const 17).mul ((X.powNat 2).add (const 100))
  let A := (C.mul (r.powNat 2)).mul (y.powNat 2)
  let B := F.mul (X.powNat 4)
  let T := A.add ((const 2).mul B)
  let H := (((const 250000).mul r).mul ((X.powNat 2).add (const 80))).add
    (((const 448).mul (X.powNat 3)).mul ((const 500).add ((const 11).mul (r.powNat 2))))
  let R0 := sqrtRange ((const (4 / 23)).mul (X.powNat 3))
  let RL := sqrtRange ((const (2000 / 51)).mul r)
  let Q := ((((R0.add (const parameters.M0)).mul C).mul r).mul (y.powNat 2)).add
    ((((const 2).mul (RL.add (const parameters.ML))).mul F).mul (X.powNat 3))
  let n0 := (((const parameters.τ₁).mul A).add ((const parameters.τ₂).mul B)).mul S
  let d0 := y.mul N
  let n1 := (((const parameters.M0).mul A).add ((const (2 * parameters.ML)).mul B)).powNat 2
  let d1 := (const (4 * parameters.τ₃)).mul (T.powNat 2)
  let n2 := (((((const 112000000).mul (X.powNat 3)).mul r).mul y).mul N).mul
    (((const parameters.τ₂).mul A).add ((const (4 * parameters.τ₁)).mul B))
  let d2 := (((const (4 * parameters.τ₁ * parameters.τ₂)).mul H).mul S).mul (T.powNat 2)
  let n3 := (((const 5).mul N).mul P).mul (Q.powNat 2)
  let d3 := (((const (4 * parameters.τ₄)).mul (y.powNat 2)).mul S).mul (T.powNat 2)
  ![(n0, d0), (n1, d1), (n2, d2), (n3, d3)]

/-- Interval evaluation of the normalized coefficient with the supplied Young bounds. -/
def coefficientRangeWith (parameters : MomentParameters) (X P S : RationalInterval) :
    RationalInterval :=
  let t := coefficientTermsWith parameters X P S
  ((((const (parameters.τ₃ + parameters.τ₄)).add (divPositiveOrZero (t 0).1 (t 0).2)).add
    (divPositiveOrZero (t 1).1 (t 1).2)).add
    (divPositiveOrZero (t 2).1 (t 2).2)).add
    (divPositiveOrZero (t 3).1 (t 3).2)

/-- Range of the positive normalized profile proposed by one checked row. -/
def profileRange (r : Row) : RationalInterval :=
  (const 0).hull (const ((r.profileUpper : ℚ) / 1000000))

/-- Range of the positive normalized denominator proposed by one checked row. -/
def denominatorRange (r : Row) : RationalInterval :=
  (const ((r.denominatorLower : ℚ) / 1000000)).hull
    (const ((r.denominatorUpper : ℚ) / 1000000))


end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant

end

/-! ## Continuum soundness -/

@[expose] public section

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant

open CAS.Continuum RationalInterval

/-- The checked rational range encloses the coefficient at every point of its input box. -/
theorem coefficientRangeWith_sound (parameters : MomentParameters)
    {X P S : RationalInterval} {x p s : ℝ}
    (hX : X.MemReal x) (hP : P.MemReal p) (hS : S.MemReal s)
    (hD : ∀ k : Fin 4, 0 < ((coefficientTermsWith parameters X P S) k).2.lo) :
    (coefficientRangeWith parameters X P S).MemReal
      (normalizedCoefficientWith parameters x p s (√(x ^ 3 / (23 / 4)))
        (√((10 - x) / (51 / 2000)))) := by
  have hr := (sub_sound (memReal_const (10)) hX)
  have hy := (add_sound (memReal_const (10)) hX)
  have hN := (add_sound (sub_sound (mul_sound (memReal_const (3)) (powNat_sound hX 4))
    (mul_sound (memReal_const (500)) (powNat_sound hX 2))) (memReal_const (100000)))
  have hC := (mul_sound (memReal_const (23)) (add_sound (powNat_sound hX 2) (memReal_const (50))))
  have hF := (mul_sound (memReal_const (17)) (add_sound (powNat_sound hX 2) (memReal_const (100))))
  have hA := (mul_sound (mul_sound hC (powNat_sound hr 2)) (powNat_sound hy 2))
  have hB := (mul_sound hF (powNat_sound hX 4))
  have hT := (add_sound hA (mul_sound (memReal_const (2)) hB))
  have hH := (add_sound (mul_sound (mul_sound (memReal_const (250000)) hr) (add_sound
    (powNat_sound hX 2) (memReal_const (80)))) (mul_sound (mul_sound (memReal_const (448))
    (powNat_sound hX 3)) (add_sound (memReal_const (500)) (mul_sound (memReal_const (11))
    (powNat_sound hr 2)))))
  have hR0 := (sqrtRange_sound _ (mul_sound (memReal_const (4 / 23)) (powNat_sound hX 3)))
  have hRL := (sqrtRange_sound _ (mul_sound (memReal_const (2000 / 51)) hr))
  have hQ := add_sound
    (mul_sound (mul_sound (mul_sound (add_sound hR0 (memReal_const parameters.M0)) hC) hr)
      (powNat_sound hy 2))
    (mul_sound (mul_sound (mul_sound (memReal_const 2)
      (add_sound hRL (memReal_const parameters.ML))) hF) (powNat_sound hX 3))
  have hn0 := (mul_sound (add_sound (mul_sound (memReal_const parameters.τ₁) hA) (mul_sound
    (memReal_const parameters.τ₂) hB)) hS)
  have hd0 := (mul_sound hy hN)
  have hn1 := powNat_sound (add_sound (mul_sound (memReal_const parameters.M0) hA)
    (mul_sound (memReal_const (2 * parameters.ML)) hB)) 2
  have hd1 := mul_sound (memReal_const (4 * parameters.τ₃)) (powNat_sound hT 2)
  have hn2 := mul_sound
    (mul_sound (mul_sound (mul_sound (mul_sound (memReal_const 112000000)
      (powNat_sound hX 3)) hr) hy) hN)
    (add_sound (mul_sound (memReal_const parameters.τ₂) hA)
      (mul_sound (memReal_const (4 * parameters.τ₁)) hB))
  have hd2 := mul_sound
    (mul_sound (mul_sound (memReal_const (4 * parameters.τ₁ * parameters.τ₂)) hH) hS)
    (powNat_sound hT 2)
  have hn3 := mul_sound (mul_sound (mul_sound (memReal_const 5) hN) hP) (powNat_sound hQ 2)
  have hd3 := mul_sound
    (mul_sound (mul_sound (memReal_const (4 * parameters.τ₄)) (powNat_sound hy 2)) hS)
    (powNat_sound hT 2)
  have hq0 := divPositiveOrZero_sound (hD 0) hn0 hd0
  have hq1 := divPositiveOrZero_sound (hD 1) hn1 hd1
  have hq2 := divPositiveOrZero_sound (hD 2) hn2 hd2
  have hq3 := divPositiveOrZero_sound (hD 3) hn3 hd3
  have hsum := add_sound
    (add_sound (add_sound
      (add_sound (memReal_const (parameters.τ₃ + parameters.τ₄)) hq0) hq1) hq2) hq3
  change (coefficientRangeWith parameters X P S).MemReal _ at hsum
  have hroot₀ : (4 / 23 : ℝ) * x ^ 3 = x ^ 3 / (23 / 4) := by ring
  have hrootL : (2000 / 51 : ℝ) * (10 - x) = (10 - x) / (51 / 2000) := by ring
  norm_num only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, hroot₀, hrootL]
    at hsum
  simpa only [normalizedCoefficientWith, kernelPolynomial, originNumerator, endpointNumerator,
    partitionPolynomial, envelopePolynomial, derivativeNumeratorWith,
    originPolynomial, endpointPolynomial] using hsum

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant

end
