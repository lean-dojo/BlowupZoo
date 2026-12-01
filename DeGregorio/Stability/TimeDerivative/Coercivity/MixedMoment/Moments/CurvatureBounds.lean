/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments.Curvature
public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant.Replay
public import CAS.Continuum.Interval.Elementary.Log

/-! # Rational interval evaluation of the moment curvature

The evaluator preserves the product form of each second derivative. Positive
rational denominators and a certified logarithm range suffice for continuum
soundness; the finite panel checks are supplied separately.
-/

@[expose] public section

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments

open CAS.Continuum RationalInterval Majorant

/-- The endpoint ratio on a rational input interval. -/
def traceRatioRange (X : RationalInterval) : RationalInterval :=
  divPositiveOrZero ((const 10).add X) ((const 10).sub X)

/-- An eight-term logarithm enclosure, with a harmless fallback outside its domain. -/
def traceLogRange (X : RationalInterval) : RationalInterval :=
  if h : 0 < (traceRatioRange X).lo then logRangeWith (traceRatioRange X) 8 h
  else const 0

/-- The ratio and logarithm enclosures contain the logarithmic trace. -/
theorem traceLogRange_sound {X : RationalInterval} {x : ℝ} (hx : X.MemReal x)
    (hr : 0 < ((const 10).sub X).lo) (hq : 0 < (traceRatioRange X).lo) :
    (traceLogRange X).MemReal (traceLog x) := by
  have hratio := divPositiveOrZero_sound hr (add_sound (memReal_const 10) hx)
    (sub_sound (memReal_const 10) hx)
  unfold traceLogRange
  rw [dite_eq_left hq]
  exact logRangeWith_sound _ 8 hq hratio

/-- Numerators and denominators of the six prefactors and three rational trace terms. -/
def curvatureTerms (X : RationalInterval) : Fin 9 → RationalInterval × RationalInterval :=
  let R := ((const (10)).sub X)
  let Y := ((const (10)).add X)
  let N := ((((const (3)).mul (X.powNat 4)).sub ((const (500)).mul (X.powNat 2))).add (const
    (100000)))
  fun k ↦ match k with
  | 0 => (((((const (10)).mul (X.powNat 2)).mul (R.powNat 2)).mul Y), N)
  | 1 => (((((const (10)).mul X).mul (X.sub (const (10)))).mul ((((((((const (3)).mul (X.powNat
    6)).add ((const (30)).mul (X.powNat 5))).sub ((const (900)).mul (X.powNat 4))).sub ((const
    (5000)).mul (X.powNat 3))).add ((const (500000)).mul (X.powNat 2))).add ((const (1000000)).mul
    X)).sub (const (20000000)))), (N.powNat 2))
  | 2 => (((const (4000)).mul (((((((((((const (3)).mul (X.powNat 9)).sub ((const (90)).mul
    (X.powNat 8))).sub ((const (7500)).mul (X.powNat 7))).add ((const (145000)).mul (X.powNat
    6))).sub ((const (450000)).mul (X.powNat 5))).sub ((const (10500000)).mul (X.powNat 4))).add
    ((const (475000000)).mul (X.powNat 3))).sub ((const (2250000000)).mul (X.powNat 2))).sub
    ((const (15000000000)).mul X)).add (const (50000000000)))), (N.powNat 3))
  | 3 => (((const (10)).mul (X.powNat 4)), (Y.mul N))
  | 4 => ((((const (-10)).mul (X.powNat 3)).mul ((((((const (3)).mul (X.powNat 5)).add ((const
    (500)).mul (X.powNat 3))).add ((const (10000)).mul (X.powNat 2))).sub ((const (300000)).mul
    X)).sub (const (4000000)))), ((Y.powNat 2).mul (N.powNat 2)))
  | 5 => ((((const (20)).mul (X.powNat 2)).mul ((((((((((const (9)).mul (X.powNat 10)).add ((const
    (4500)).mul (X.powNat 8))).add ((const (120000)).mul (X.powNat 7))).sub ((const (3150000)).mul
    (X.powNat 6))).sub ((const (72000000)).mul (X.powNat 5))).sub ((const (225000000)).mul
    (X.powNat 4))).add ((const (15000000000)).mul (X.powNat 2))).add ((const (800000000000)).mul
    X)).add (const (6000000000000)))), ((Y.powNat 3).mul (N.powNat 3)))
  | 6 => (((const (20)).mul X), (R.mul Y))
  | 7 => ((const (4000)), ((R.powNat 2).mul (Y.powNat 2)))
  | 8 => (((const (40)).mul X), (R.mul Y))

/-- Both second-derivative intervals, using the same logarithm enclosure. -/
def curvatureRanges (X L : RationalInterval) : RationalInterval × RationalInterval :=
  let R := (const 10).sub X
  let Y := (const 10).add X
  let Q0 := divPositiveOrZero ((curvatureTerms X) 0).1 ((curvatureTerms X) 0).2
  let Q1 := divPositiveOrZero ((curvatureTerms X) 1).1 ((curvatureTerms X) 1).2
  let Q2 := divPositiveOrZero ((curvatureTerms X) 2).1 ((curvatureTerms X) 2).2
  let Q3 := divPositiveOrZero ((curvatureTerms X) 3).1 ((curvatureTerms X) 3).2
  let Q4 := divPositiveOrZero ((curvatureTerms X) 4).1 ((curvatureTerms X) 4).2
  let Q5 := divPositiveOrZero ((curvatureTerms X) 5).1 ((curvatureTerms X) 5).2
  let Q6 := divPositiveOrZero ((curvatureTerms X) 6).1 ((curvatureTerms X) 6).2
  let Q7 := divPositiveOrZero ((curvatureTerms X) 7).1 ((curvatureTerms X) 7).2
  let Q8 := divPositiveOrZero ((curvatureTerms X) 8).1 ((curvatureTerms X) 8).2
  let V0 := ((X.mul L).sub (const (20)))
  let V01 := (L.add Q6)
  let V02 := Q7
  let VL := (((R.mul Y).mul L).add ((const (20)).mul X))
  let VL1 := ((const (40)).sub (((const (2)).mul X).mul L))
  let VL2 := (((const (-2)).mul L).sub Q8)
  ((((Q2.mul (V0.powNat 2)).add ((((const (4)).mul Q1).mul V0).mul V01)).add (((const (2)).mul
    Q0).mul ((V01.powNat 2).add (V0.mul V02)))), (((Q5.mul (VL.powNat 2)).add ((((const (4)).mul
    Q4).mul VL).mul VL1)).add (((const (2)).mul Q3).mul ((VL1.powNat 2).add (VL.mul VL2)))))

/-- The rational evaluator encloses both exact curvature functions on every input box. -/
theorem curvatureRanges_sound {X L : RationalInterval} {x : ℝ}
    (hX : X.MemReal x) (hL : L.MemReal (traceLog x))
    (hD : ∀ k : Fin 9, 0 < ((curvatureTerms X) k).2.lo) :
    (curvatureRanges X L).1.MemReal (originKernelSecond x) ∧
      (curvatureRanges X L).2.MemReal (endpointKernelSecond x) := by
  have hR := (sub_sound (memReal_const (10)) hX)
  have hY := (add_sound (memReal_const (10)) hX)
  have hN := (add_sound (sub_sound (mul_sound (memReal_const (3)) (powNat_sound hX 4)) (mul_sound
    (memReal_const (500)) (powNat_sound hX 2))) (memReal_const (100000)))
  have hQ0 := divPositiveOrZero_sound (hD 0) (mul_sound (mul_sound (mul_sound (memReal_const (10))
    (powNat_sound hX 2)) (powNat_sound hR 2)) hY) hN
  have hQ1 := divPositiveOrZero_sound (hD 1) (mul_sound (mul_sound (mul_sound (memReal_const (10))
    hX) (sub_sound hX (memReal_const (10)))) (sub_sound (add_sound (add_sound (sub_sound (sub_sound
    (add_sound (mul_sound (memReal_const (3)) (powNat_sound hX 6)) (mul_sound (memReal_const (30))
    (powNat_sound hX 5))) (mul_sound (memReal_const (900)) (powNat_sound hX 4))) (mul_sound
    (memReal_const (5000)) (powNat_sound hX 3))) (mul_sound (memReal_const (500000)) (powNat_sound
    hX 2))) (mul_sound (memReal_const (1000000)) hX)) (memReal_const (20000000)))) (powNat_sound hN
    2)
  have hQ2 := divPositiveOrZero_sound (hD 2) (mul_sound (memReal_const (4000)) (add_sound (sub_sound
    (sub_sound (add_sound (sub_sound (sub_sound (add_sound (sub_sound (sub_sound (mul_sound
    (memReal_const (3)) (powNat_sound hX 9)) (mul_sound (memReal_const (90)) (powNat_sound hX 8)))
    (mul_sound (memReal_const (7500)) (powNat_sound hX 7))) (mul_sound (memReal_const (145000))
    (powNat_sound hX 6))) (mul_sound (memReal_const (450000)) (powNat_sound hX 5))) (mul_sound
    (memReal_const (10500000)) (powNat_sound hX 4))) (mul_sound (memReal_const (475000000))
    (powNat_sound hX 3))) (mul_sound (memReal_const (2250000000)) (powNat_sound hX 2))) (mul_sound
    (memReal_const (15000000000)) hX)) (memReal_const (50000000000)))) (powNat_sound hN 3)
  have hQ3 := divPositiveOrZero_sound (hD 3) (mul_sound (memReal_const (10)) (powNat_sound hX 4))
    (mul_sound hY hN)
  have hQ4 := divPositiveOrZero_sound (hD 4) (mul_sound (mul_sound (memReal_const (-10))
    (powNat_sound hX 3)) (sub_sound (sub_sound (add_sound (add_sound (mul_sound (memReal_const (3))
    (powNat_sound hX 5)) (mul_sound (memReal_const (500)) (powNat_sound hX 3))) (mul_sound
    (memReal_const (10000)) (powNat_sound hX 2))) (mul_sound (memReal_const (300000)) hX))
    (memReal_const (4000000)))) (mul_sound (powNat_sound hY 2) (powNat_sound hN 2))
  have hQ5 := divPositiveOrZero_sound (hD 5) (mul_sound (mul_sound (memReal_const (20))
    (powNat_sound hX 2)) (add_sound (add_sound (add_sound (sub_sound (sub_sound (sub_sound
    (add_sound (add_sound (mul_sound (memReal_const (9)) (powNat_sound hX 10)) (mul_sound
    (memReal_const (4500)) (powNat_sound hX 8))) (mul_sound (memReal_const (120000)) (powNat_sound
    hX 7))) (mul_sound (memReal_const (3150000)) (powNat_sound hX 6))) (mul_sound (memReal_const
    (72000000)) (powNat_sound hX 5))) (mul_sound (memReal_const (225000000)) (powNat_sound hX 4)))
    (mul_sound (memReal_const (15000000000)) (powNat_sound hX 2))) (mul_sound (memReal_const
    (800000000000)) hX)) (memReal_const (6000000000000)))) (mul_sound (powNat_sound hY 3)
    (powNat_sound hN 3))
  have hQ6 := divPositiveOrZero_sound (hD 6) (mul_sound (memReal_const (20)) hX) (mul_sound hR hY)
  have hQ7 := divPositiveOrZero_sound (hD 7) (memReal_const (4000)) (mul_sound (powNat_sound hR 2)
    (powNat_sound hY 2))
  have hQ8 := divPositiveOrZero_sound (hD 8) (mul_sound (memReal_const (40)) hX) (mul_sound hR hY)
  have hV0 := (sub_sound (mul_sound hX hL) (memReal_const (20)))
  have hV01 := (add_sound hL hQ6)
  have hV02 := hQ7
  have hVL := (add_sound (mul_sound (mul_sound hR hY) hL) (mul_sound (memReal_const (20)) hX))
  have hVL1 := (sub_sound (memReal_const (40)) (mul_sound (mul_sound (memReal_const (2)) hX) hL))
  have hVL2 := (sub_sound (mul_sound (memReal_const (-2)) hL) hQ8)
  have h0 := (add_sound (add_sound (mul_sound hQ2 (powNat_sound hV0 2)) (mul_sound (mul_sound
    (mul_sound (memReal_const (4)) hQ1) hV0) hV01)) (mul_sound (mul_sound (memReal_const (2)) hQ0)
    (add_sound (powNat_sound hV01 2) (mul_sound hV0 hV02))))
  have hE := (add_sound (add_sound (mul_sound hQ5 (powNat_sound hVL 2)) (mul_sound (mul_sound
    (mul_sound (memReal_const (4)) hQ4) hVL) hVL1)) (mul_sound (mul_sound (memReal_const (2)) hQ3)
    (add_sound (powNat_sound hVL1 2) (mul_sound hVL hVL2))))
  change (curvatureRanges X L).1.MemReal _ at h0
  change (curvatureRanges X L).2.MemReal _ at hE
  norm_num only [Rat.cast_ofNat, Rat.cast_neg] at h0 hE
  exact ⟨h0, hE⟩

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments
