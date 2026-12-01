/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.GramAlgebra
public import DeGregorio.Stability.Refined.Canonical.GramCells
public import DeGregorio.Stability.Refined.Canonical.ReserveRanges
public import CAS.Continuum.Interval.Elementary.Log
public import CAS.Continuum.Interval.Rational.DyadicHull

/-!
# Rational ranges for the signed refined Gram densities

The cutoff enclosure is retained in the profile factor. Each cell calculation
encloses the six rescaled numerators and the reciprocal rescaled reserve.
Positive-denominator tests fail closed. Outward dyadic rounding bounds the
size of the stored rational data without changing its enclosure semantics.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open Profiles Profiles.Comparison CAS.Continuum RationalInterval
open _root_.DeGregorio.LinearStability

/-- The cutoff-dependent profile factor, with the common value collected once. -/
def gramFactorRange (X F FX C : RationalInterval) : RationalInterval :=
  (F.sub ((((C.mul X).mul FX).mul (const (1 / 5))))).add
    (((((const 1).sub C).mul ((const 10).sub X)).mul FX).mul (const (1 / 3)))

/-- The reserve range from the reciprocal factor denominator and the bulk range. -/
def gramWeightRange (X ID E : RationalInterval) : RationalInterval :=
  let N := ((const 100).sub ((X.powNat 2).mul (const (1 / 2)))).add
    ((const (3 / 1000)).mul (X.powNat 4))
  (((((const (147 / 20)).mul N).mul X).mul ((const 10).sub X)).mul ID).sub E

/-- The six signed, pole-free numerator ranges. `C` encloses the scaled logarithm. -/
def gramNumeratorRange (X A B C IP IPI : RationalInterval) (left : Bool)
    (i : Fin 3 × Bool) : RationalInterval :=
  let R := (const 10).sub X
  match i with
  | (0, false) => C
  | (0, true) => (((A.sub (const (7 / 100))).mul X).mul R).add
      (((const (49 / 4400)).mul piInterval).mul C)
  | (1, false) => C.sub ((((const 2).mul X).mul R).mul IPI)
  | (1, true) => if left then (B.mul X).mul R else const 0
  | (2, false) => C.add ((((const 2).mul (X.powNat 3)).mul IPI).mul IP)
  | (2, true) => if left then const 0 else (B.neg).mul (R.powNat 2)

/-- The numerical data needed to bound every signed Gram entry on a cell. -/
structure GramCellBox where
  /-- Enclosures of the six rescaled numerator functions. -/
  numerator : Fin 3 × Bool → RationalInterval
  /-- Enclosure of the reciprocal rescaled boundary weight. -/
  inverseWeight : RationalInterval
deriving DecidableEq

/-- Compute a cell enclosure, rejecting every nonpositive interval denominator. -/
def gramCellBox (k : ℕ) : Option GramCellBox :=
  let X := gramCellCoordinate k
  let F := gramCellHull valueRange k
  let FX := gramCellHull firstRange k
  let FXX := gramCellHull secondRange k
  let FXXX := gramCellHull thirdRange k
  let C := gramCellHull cutoffPanelRange k
  let P := (const 10).add X
  let R := (const 10).sub X
  let D := (const 250).add (X.powNat 2)
  if hF : 0 < F.neg.lo then
    if hP : 0 < P.lo then
      if hR : 0 < R.lo then
        if hD : 0 < D.lo then
          let IU := F.neg.invPositive hF
          let A := dyadicHull 40 (coefficientRange X FXX IU)
          let B := dyadicHull 40 (coefficientDerivRange X F FX FXX FXXX IU)
          let IP := P.invPositive hP
          let E := dyadicHull 40
            (bulkRange X A B IP (D.invPositive hD) (decide (gramCellStart k < 5200)))
          let H := dyadicHull 40 (gramFactorRange X F FX C)
          let Q := P.mul H.neg
          if hQ : 0 < Q.lo then
            let W := dyadicHull 40 (gramWeightRange X (Q.invPositive hQ) E)
            if hW : 0 < W.lo then
              let T := P.mul (R.invPositive hR)
              if hT : 0 < T.lo then
                let IPI := piInterval.invPositive (by norm_num [piInterval, piLower])
                let GC := (((logRange T hT).mul IPI).mul (const (1 / 10)))
                let SC := ((GC.mul (X.powNat 2)).mul R)
                some {
                  numerator := fun i ↦ dyadicHull 32
                    (gramNumeratorRange X A B SC IP IPI
                      (decide (gramCellStart k < 5200)) i)
                  inverseWeight := dyadicHull 40 (W.invPositive hW) }
              else none
            else none
          else none
        else none
      else none
    else none
  else none

noncomputable section

/-- The collected profile factor enclosure preserves the cutoff dependence. -/
theorem gramFactorRange_sound {X F FX C : RationalInterval} {x f fx c : ℝ}
    (hx : X.MemReal x) (hf : F.MemReal f) (hfx : FX.MemReal fx) (hc : C.MemReal c) :
    (gramFactorRange X F FX C).MemReal
      (c * (f - x * fx / 5) + (1 - c) * (f + (10 - x) * fx / 3)) := by
  have h := add_sound (sub_sound hf
    (mul_sound (mul_sound (mul_sound hc hx) hfx) (memReal_const (1 / 5))))
    (mul_sound (mul_sound (mul_sound (sub_sound (memReal_const 1) hc)
      (sub_sound (memReal_const 10) hx)) hfx) (memReal_const (1 / 3)))
  convert h using 1
  · rfl
  · norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    cas

/-- The reciprocal factor denominator and the bulk range enclose the reserve. -/
theorem gramWeightRange_sound {X ID E : RationalInterval} {x d a b : ℝ} {left : Bool}
    (hx : X.MemReal x) (hid : ID.MemReal ((x + 10) * (-d))⁻¹)
    (he : E.MemReal (scaledBulk x a b left)) :
    (gramWeightRange X ID E).MemReal (scaledBoundaryWeight x d a b left) := by
  have hn := add_sound (sub_sound (memReal_const 100)
    (mul_sound (powNat_sound hx 2) (memReal_const (1 / 2))))
    (mul_sound (memReal_const (3 / 1000)) (powNat_sound hx 4))
  have h := sub_sound (mul_sound (mul_sound (mul_sound
    (mul_sound (memReal_const (147 / 20)) hn) hx)
    (sub_sound (memReal_const 10) hx)) hid) he
  convert h using 1
  · rfl
  · unfold scaledBoundaryWeight kernelNumerator
    norm_num only [Rat.cast_div, Rat.cast_ofNat]
    cas

/-- Each numerator range preserves its exact signed, rescaled formula. -/
theorem gramNumeratorRange_sound {X A B C IP IPI : RationalInterval} {x a b : ℝ}
    (hx : X.MemReal x) (ha : A.MemReal a) (hb : B.MemReal b)
    (hc : C.MemReal (VelocityMoments.gc 10 x * x ^ 2 * (10 - x)))
    (hip : IP.MemReal (10 + x)⁻¹) (hipi : IPI.MemReal Real.pi⁻¹)
    (left : Bool) (i : Fin 3 × Bool) :
    (gramNumeratorRange X A B C IP IPI left i).MemReal (scaledNumerator x a b left i) := by
  have hr := sub_sound (memReal_const 10) hx
  obtain ⟨i, bit⟩ := i
  fin_cases i <;> cases bit
  · exact hc
  · have h := add_sound (mul_sound (mul_sound (sub_sound ha (memReal_const (7 / 100)))
        hx) hr) (mul_sound (mul_sound (memReal_const (49 / 4400)) piInterval_sound) hc)
    convert h using 1
    · rfl
    · unfold scaledNumerator
      norm_num only [Rat.cast_div, Rat.cast_ofNat]
      cas
  · have h := sub_sound hc (mul_sound
      (mul_sound (mul_sound (memReal_const 2) hx) hr) hipi)
    convert h using 1
    · rfl
    · unfold scaledNumerator
      norm_num only [Rat.cast_ofNat]
      cas
  · cases left
    · simpa only [gramNumeratorRange, scaledNumerator, Bool.false_eq_true, ite_false,
        Rat.cast_zero] using memReal_const 0
    · simpa only [gramNumeratorRange, scaledNumerator, ite_true, Rat.cast_ofNat] using
        mul_sound (mul_sound hb hx) hr
  · have h := add_sound hc
      (mul_sound (mul_sound (mul_sound (memReal_const 2) (powNat_sound hx 3)) hipi) hip)
    convert h using 1
    · rfl
    · unfold scaledNumerator
      norm_num only [Rat.cast_ofNat]
      simp only [div_eq_mul_inv, mul_inv_rev]
      cas
  · cases left
    · simpa only [gramNumeratorRange, scaledNumerator, Bool.false_eq_true, ite_false,
        Rat.cast_ofNat] using mul_sound (neg_sound hb) (powNat_sound hr 2)
    · simpa only [gramNumeratorRange, scaledNumerator, ite_true, Rat.cast_zero] using
        memReal_const 0

end

end DeGregorio.Stability.Refined.Canonical
