/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments.CurvatureBounds
public import CAS.Numerics.IntervalBallsSquare

/-!
# Balls for the interval evaluation of the moment curvature

`curvatureTermsBalls P X k` and `curvatureRangesBalls P X L` evaluate `curvatureTerms` and
`curvatureRanges` on interval balls at precision `P`, with the same expressions; the squares
of the two logarithmic factors that vanish at the origin use `sqAny`, which needs no sign
decision. Both enclose their exact intervals (`curvatureTermsBalls_encloses`,
`curvatureRangesBalls_encloses`).
-/

@[expose] public section

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments

open CAS.Numerics IntervalBalls CAS.Continuum

/-- The balls of the kernel polynomial `3 X ^ 4 - 500 X ^ 2 + 100000` of `curvatureTerms`. -/
def kernelPolynomialBalls (P : ℕ) (X : IntervalBalls) : IntervalBalls :=
  ((constMul 3 (X.powNat P 4)).sub (constMul 500 (X.powNat P 2))).add (const P 100000)

/-- The numerator of entry `k` of `curvatureTerms`, on balls. -/
def curvatureNumeratorBalls (P : ℕ) (X : IntervalBalls) (k : ℕ) : IntervalBalls :=
  let R := (const P 10).sub X
  let Y := (const P 10).add X
  cond (Nat.beq k 0) (((constMul 10 (X.powNat P 2)).mul P (R.powNat P 2)).mul P Y) <|
  cond (Nat.beq k 1) (((constMul 10 X).mul P (X.sub (const P 10))).mul P
    ((((((((constMul 3 (X.powNat P 6)).add (constMul 30 (X.powNat P 5))).sub
      (constMul 900 (X.powNat P 4))).sub (constMul 5000 (X.powNat P 3))).add
      (constMul 500000 (X.powNat P 2))).add (constMul 1000000 X)).sub (const P 20000000)))) <|
  cond (Nat.beq k 2) (constMul 4000 ((((((((((constMul 3 (X.powNat P 9)).sub
    (constMul 90 (X.powNat P 8))).sub (constMul 7500 (X.powNat P 7))).add
    (constMul 145000 (X.powNat P 6))).sub (constMul 450000 (X.powNat P 5))).sub
    (constMul 10500000 (X.powNat P 4))).add (constMul 475000000 (X.powNat P 3))).sub
    (constMul 2250000000 (X.powNat P 2))).sub (constMul 15000000000 X)).add
    (const P 50000000000))) <|
  cond (Nat.beq k 3) (constMul 10 (X.powNat P 4)) <|
  cond (Nat.beq k 4) ((constMul (-10) (X.powNat P 3)).mul P
    (((((constMul 3 (X.powNat P 5)).add (constMul 500 (X.powNat P 3))).add
      (constMul 10000 (X.powNat P 2))).sub (constMul 300000 X)).sub (const P 4000000))) <|
  cond (Nat.beq k 5) ((constMul 20 (X.powNat P 2)).mul P
    (((((((((constMul 9 (X.powNat P 10)).add (constMul 4500 (X.powNat P 8))).add
      (constMul 120000 (X.powNat P 7))).sub (constMul 3150000 (X.powNat P 6))).sub
      (constMul 72000000 (X.powNat P 5))).sub (constMul 225000000 (X.powNat P 4))).add
      (constMul 15000000000 (X.powNat P 2))).add (constMul 800000000000 X)).add
      (const P 6000000000000))) <|
  cond (Nat.beq k 6) (constMul 20 X) <|
  cond (Nat.beq k 7) (const P 4000) (constMul 40 X)

/-- The denominator of entry `k` of `curvatureTerms`, on balls. -/
def curvatureDenominatorBalls (P : ℕ) (X : IntervalBalls) (k : ℕ) : IntervalBalls :=
  let R := (const P 10).sub X
  let Y := (const P 10).add X
  let N := kernelPolynomialBalls P X
  cond (Nat.beq k 0) N <|
  cond (Nat.beq k 1) (N.powNat P 2) <|
  cond (Nat.beq k 2) (N.powNat P 3) <|
  cond (Nat.beq k 3) (Y.mul P N) <|
  cond (Nat.beq k 4) ((Y.powNat P 2).mul P (N.powNat P 2)) <|
  cond (Nat.beq k 5) ((Y.powNat P 3).mul P (N.powNat P 3)) <|
  cond (Nat.beq k 6) (R.mul P Y) <|
  cond (Nat.beq k 7) ((R.powNat P 2).mul P (Y.powNat P 2)) (R.mul P Y)

/-- The quotient of entry `k` of `curvatureTerms`, on balls. -/
def curvatureQuotientBalls (P : ℕ) (X : IntervalBalls) (k : ℕ) : IntervalBalls :=
  divPositiveOrZero P (curvatureNumeratorBalls P X k) (curvatureDenominatorBalls P X k)

/-- Both second-derivative intervals of `curvatureRanges`, on balls. -/
def curvatureRangesBalls (P : ℕ) (X L : IntervalBalls) : IntervalBalls × IntervalBalls :=
  let R := (const P 10).sub X
  let Y := (const P 10).add X
  let V0 := (X.mul P L).sub (const P 20)
  let V01 := L.add (curvatureQuotientBalls P X 6)
  let VL := ((R.mul P Y).mul P L).add (constMul 20 X)
  let VL1 := (const P 40).sub ((constMul 2 X).mul P L)
  let VL2 := (constMul (-2) L).sub (curvatureQuotientBalls P X 8)
  ((((curvatureQuotientBalls P X 2).mul P (V0.powNat P 2)).add
      (((constMul 4 (curvatureQuotientBalls P X 1)).mul P V0).mul P V01)).add
      ((constMul 2 (curvatureQuotientBalls P X 0)).mul P
        ((sqAny P V01).add (V0.mul P (curvatureQuotientBalls P X 7)))),
    (((curvatureQuotientBalls P X 5).mul P (sqAny P VL)).add
      (((constMul 4 (curvatureQuotientBalls P X 4)).mul P VL).mul P VL1)).add
      ((constMul 2 (curvatureQuotientBalls P X 3)).mul P
        ((VL1.powNat P 2).add (VL.mul P VL2))))

/-! ### Enclosures -/

variable {P : ℕ} {S T : IntervalBalls} {X L : RationalInterval}

private theorem kernelPolynomialBalls_encloses (hX : S.Encloses P X) :
    (kernelPolynomialBalls P S).Encloses P
      ((((RationalInterval.const 3).mul (X.powNat 4)).sub
        ((RationalInterval.const 500).mul (X.powNat 2))).add (RationalInterval.const 100000)) :=
  add_encloses (sub_encloses (constMul_encloses (powNat_encloses hX 4) 3)
    (constMul_encloses (powNat_encloses hX 2) 500)) (const_encloses 100000)

/-- When `S` encloses `X`, `curvatureNumeratorBalls P S k` and `curvatureDenominatorBalls P S k`
enclose the numerator and the denominator of entry `k` of `curvatureTerms X`. -/
theorem curvatureTermsBalls_encloses (hX : S.Encloses P X) (k : Fin 9) :
    (curvatureNumeratorBalls P S k.val).Encloses P ((curvatureTerms X) k).1 ∧
      (curvatureDenominatorBalls P S k.val).Encloses P ((curvatureTerms X) k).2 := by
  have hR := sub_encloses (const_encloses (P := P) 10) hX
  have hY := add_encloses (const_encloses (P := P) 10) hX
  have hN := kernelPolynomialBalls_encloses hX
  have c := fun (q : ℚ) (k : ℕ) ↦ constMul_encloses (powNat_encloses hX k) q
  fin_cases k
  · exact ⟨mul_encloses (mul_encloses (c 10 2) (powNat_encloses hR 2)) hY, hN⟩
  · exact ⟨mul_encloses (mul_encloses (constMul_encloses hX 10) (sub_encloses hX
      (const_encloses 10))) (sub_encloses (add_encloses (add_encloses (sub_encloses (sub_encloses
      (add_encloses (c 3 6) (c 30 5)) (c 900 4)) (c 5000 3)) (c 500000 2))
      (constMul_encloses hX 1000000)) (const_encloses 20000000)), powNat_encloses hN 2⟩
  · exact ⟨constMul_encloses (add_encloses (sub_encloses (sub_encloses (add_encloses
      (sub_encloses (sub_encloses (add_encloses (sub_encloses (sub_encloses (c 3 9) (c 90 8))
      (c 7500 7)) (c 145000 6)) (c 450000 5)) (c 10500000 4)) (c 475000000 3))
      (c 2250000000 2)) (constMul_encloses hX 15000000000)) (const_encloses 50000000000)) 4000,
      powNat_encloses hN 3⟩
  · exact ⟨c 10 4, mul_encloses hY hN⟩
  · exact ⟨mul_encloses (c (-10) 3) (sub_encloses (sub_encloses (add_encloses (add_encloses
      (c 3 5) (c 500 3)) (c 10000 2)) (constMul_encloses hX 300000)) (const_encloses 4000000)),
      mul_encloses (powNat_encloses hY 2) (powNat_encloses hN 2)⟩
  · exact ⟨mul_encloses (c 20 2) (add_encloses (add_encloses (add_encloses (sub_encloses
      (sub_encloses (sub_encloses (add_encloses (add_encloses (c 9 10) (c 4500 8)) (c 120000 7))
      (c 3150000 6)) (c 72000000 5)) (c 225000000 4)) (c 15000000000 2))
      (constMul_encloses hX 800000000000)) (const_encloses 6000000000000)),
      mul_encloses (powNat_encloses hY 3) (powNat_encloses hN 3)⟩
  · exact ⟨constMul_encloses hX 20, mul_encloses hR hY⟩
  · exact ⟨const_encloses 4000, mul_encloses (powNat_encloses hR 2) (powNat_encloses hY 2)⟩
  · exact ⟨constMul_encloses hX 40, mul_encloses hR hY⟩

/-- When `S` encloses `X`, `curvatureQuotientBalls P S k.val` encloses the quotient
(`divPositiveOrZero`) of entry `k` of `curvatureTerms X`. -/
theorem curvatureQuotientBalls_encloses (hX : S.Encloses P X) (k : Fin 9) :
    (curvatureQuotientBalls P S k.val).Encloses P
      (RationalInterval.divPositiveOrZero ((curvatureTerms X) k).1 ((curvatureTerms X) k).2) :=
  divPositiveOrZero_encloses (curvatureTermsBalls_encloses hX k).1
    (curvatureTermsBalls_encloses hX k).2

/-- When `S` encloses `X` and `T` encloses `L`, the two balls of `curvatureRangesBalls P S T`
enclose the two intervals of `curvatureRanges X L`. -/
theorem curvatureRangesBalls_encloses (hX : S.Encloses P X) (hL : T.Encloses P L) :
    (curvatureRangesBalls P S T).1.Encloses P (curvatureRanges X L).1 ∧
      (curvatureRangesBalls P S T).2.Encloses P (curvatureRanges X L).2 := by
  have hQ := curvatureQuotientBalls_encloses hX
  have hR := sub_encloses (const_encloses (P := P) 10) hX
  have hY := add_encloses (const_encloses (P := P) 10) hX
  have hV0 := sub_encloses (mul_encloses hX hL) (const_encloses (P := P) 20)
  have hV01 := add_encloses hL (hQ 6)
  have hVL := add_encloses (mul_encloses (mul_encloses hR hY) hL) (constMul_encloses hX 20)
  have hVL1 := sub_encloses (const_encloses (P := P) 40)
    (mul_encloses (constMul_encloses hX 2) hL)
  have hVL2 := sub_encloses (constMul_encloses hL (-2)) (hQ 8)
  exact ⟨add_encloses (add_encloses (mul_encloses (hQ 2) (powNat_encloses hV0 2))
      (mul_encloses (mul_encloses (constMul_encloses (hQ 1) 4) hV0) hV01))
      (mul_encloses (constMul_encloses (hQ 0) 2)
        (add_encloses (sqAny_encloses hV01) (mul_encloses hV0 (hQ 7)))),
    add_encloses (add_encloses (mul_encloses (hQ 5) (sqAny_encloses hVL))
      (mul_encloses (mul_encloses (constMul_encloses (hQ 4) 4) hVL) hVL1))
      (mul_encloses (constMul_encloses (hQ 3) 2)
        (add_encloses (powNat_encloses hVL1 2) (mul_encloses hVL hVL2)))⟩

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments
