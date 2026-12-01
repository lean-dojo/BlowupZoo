/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments.CurvatureBounds

/-! # Certified midpoint values of the regularized moment kernels

The same positive rational prefactors used in the curvature proof multiply
squared logarithmic traces. At a paper-panel midpoint, a ten-term logarithm
enclosure gives rational upper bounds on both kernels.
-/

@[expose] public section

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments

open CAS.Continuum RationalInterval Majorant

/-- The rational midpoint of an ordinary paper panel. -/
def referenceMidpoint (i : Fin 7999) : ℚ := (2 * i.val + 1) / 1600

/-- The endpoint ratio at the rational midpoint. -/
def midpointRatio (i : Fin 7999) : ℚ :=
  (10 + referenceMidpoint i) / (10 - referenceMidpoint i)

/-- Every ordinary midpoint lies strictly inside the positive support. -/
theorem referenceMidpoint_mem (i : Fin 7999) : referenceMidpoint i ∈ Set.Ioo (0 : ℚ) 10 := by
  have hi : (i.val : ℚ) < 7999 := by exact_mod_cast i.isLt
  unfold referenceMidpoint
  constructor
  · positivity
  · linarith only [hi]

/-- The midpoint logarithm has a positive rational argument. -/
theorem midpointRatio_pos (i : Fin 7999) : 0 < midpointRatio i :=
  div_pos (by linarith only [(referenceMidpoint_mem i).1])
    (sub_pos.mpr (referenceMidpoint_mem i).2)

/-- Interval evaluation of both regularized kernels. -/
def kernelRanges (X L : RationalInterval) : RationalInterval × RationalInterval :=
  let R := (const 10).sub X
  let Y := (const 10).add X
  let P0 := divPositiveOrZero ((curvatureTerms X) 0).1 ((curvatureTerms X) 0).2
  let PE := divPositiveOrZero ((curvatureTerms X) 3).1 ((curvatureTerms X) 3).2
  (P0.mul (((X.mul L).sub (const 20)).powNat 2),
    PE.mul ((((R.mul Y).mul L).add ((const 20).mul X)).powNat 2))

/-- The kernel intervals enclose the exact regularized kernels. -/
private theorem kernelRanges_sound {X L : RationalInterval} {x : ℝ}
    (hX : X.MemReal x) (hL : L.MemReal (traceLog x))
    (h0 : 0 < ((curvatureTerms X) 0).2.lo)
    (hE : 0 < ((curvatureTerms X) 3).2.lo) :
    (kernelRanges X L).1.MemReal (originKernel x) ∧
      (kernelRanges X L).2.MemReal (endpointKernel x) := by
  have hr := sub_sound (memReal_const 10) hX
  have hy := add_sound (memReal_const 10) hX
  have hn := add_sound (sub_sound (mul_sound (memReal_const 3) (powNat_sound hX 4))
    (mul_sound (memReal_const 500) (powNat_sound hX 2))) (memReal_const 100000)
  have hp0 := divPositiveOrZero_sound h0
    (mul_sound (mul_sound (mul_sound (memReal_const 10) (powNat_sound hX 2))
      (powNat_sound hr 2)) hy) hn
  have hpE := divPositiveOrZero_sound hE
    (mul_sound (memReal_const 10) (powNat_sound hX 4)) (mul_sound hy hn)
  have hk0 := mul_sound hp0 (powNat_sound
    (sub_sound (mul_sound hX hL) (memReal_const 20)) 2)
  have hkE := mul_sound hpE (powNat_sound
    (add_sound (mul_sound (mul_sound hr hy) hL) (mul_sound (memReal_const 20) hX)) 2)
  change (kernelRanges X L).1.MemReal _ at hk0
  change (kernelRanges X L).2.MemReal _ at hkE
  norm_num only [Rat.cast_ofNat] at hk0 hkE
  simpa only [originKernel, endpointKernel, kernelPolynomial, div_mul_eq_mul_div] using
    And.intro hk0 hkE

/-- The logarithm enclosure at the exact midpoint. -/
def midpointLogRange (i : Fin 7999) : RationalInterval :=
  logPointInterval (midpointRatio i) (midpointRatio_pos i)

/-- The checked midpoint logarithm encloses the trace logarithm. -/
private theorem midpointLogRange_sound (i : Fin 7999) :
    (midpointLogRange i).MemReal (traceLog (referenceMidpoint i)) := by
  have h := logPointInterval_sound (midpointRatio i) (midpointRatio_pos i)
  simpa only [midpointLogRange, traceLog, midpointRatio, Rat.cast_div, Rat.cast_add,
    Rat.cast_sub, Rat.cast_ofNat] using h

/-- Outward-rounded kernel values, in units of one millionth. -/
structure KernelRow where
  /-- Upper bound on the origin kernel. -/
  originUpper : ℤ
  /-- Upper bound on the reflected kernel. -/
  endpointUpper : ℤ

/-- Rational signs and midpoint upper bounds for both regularized kernels. -/
def MidpointCheck (i : Fin 7999) (r : KernelRow) : Prop :=
  let X := const (referenceMidpoint i)
  let K := kernelRanges X (midpointLogRange i)
  0 < ((curvatureTerms X) 0).2.lo ∧ 0 < ((curvatureTerms X) 3).2.lo ∧
    K.1.hi ≤ (r.originUpper : ℚ) / 1000000 ∧
    K.2.hi ≤ (r.endpointUpper : ℚ) / 1000000

instance (i : Fin 7999) (r : KernelRow) : Decidable (MidpointCheck i r) := by
  unfold MidpointCheck
  infer_instance

/-- A finite midpoint certificate gives upper bounds on both kernel values. -/
theorem MidpointCheck.bounds (i : Fin 7999) (r : KernelRow) (h : MidpointCheck i r) :
    originKernel (referenceMidpoint i) ≤ (r.originUpper : ℝ) / 1000000 ∧
      endpointKernel (referenceMidpoint i) ≤ (r.endpointUpper : ℝ) / 1000000 := by
  obtain ⟨h0, hE⟩ := kernelRanges_sound (memReal_const (referenceMidpoint i))
    (midpointLogRange_sound i) h.1 h.2.1
  exact ⟨h0.2.trans (by exact_mod_cast h.2.2.1), hE.2.trans (by exact_mod_cast h.2.2.2)⟩

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments
