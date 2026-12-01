/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.ThirdSource.Norms
public import DeGregorio.Certificates.Residual.Convolution.ThirdSource.Product.SourceSquareMass
public import DeGregorio.Certificates.Residual.Convolution.DerivativeCheck

/-!
# The square integral of the third spline jet

The existing exact source table supplies this certificate without new sample data.
The square mass retains the small extent of the large third derivatives near
support, instead of charging their maximum on every cell.
-/

@[expose] public section

open CAS.Numerics

noncomputable section

open MeasureTheory DeGregorio.Profiles
open DeGregorio.Stability.Nonlocal.Canonical.Convolution

namespace DeGregorio.Certificates.Residual.Convolution.ThirdSource

/-- The square mass of the piecewise constant third jet is at most `51`. -/
theorem third_jet_square_mass_le :
    (1 / 800 : ℝ) * (∑ i : Fin 8000, (candidateCenteredCoefficients 3 i 0 : ℝ) ^ 2) ≤
      51 := by
  have hrow (i : Fin 8000) :
      (candidateCenteredCoefficients 3 i 0 : ℝ) ^ 2 ≤
        (((Source.data 3).lookup i.val / 2) ^ 2 : ℕ) /
          ((sourceDenominator : ℝ) ^ 2 / 36) := by
    have hs := sourceEntryCheck_sound 3 (Source.data 3) (Source.data_checked 3)
      i.val (show i.val < 2 ^ 13 by omega)
    rw [ite_eq_left i.isLt] at hs
    have hcoeff : candidateCenteredCoefficients 3 i 0 =
        6 * (sourceNumerator 3 i.val : ℚ) / sourceDenominator := by
      rw [candidateCenteredCoefficients_three, Matrix.cons_val_zero, sourceNumerator_eq]
      cas
    rw [hcoeff, ← hs]
    simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_intCast]
    unfold signedCoefficient
    split_ifs <;> simp only [Int.cast_neg, Int.cast_natCast, Nat.cast_pow] <;>
      norm_num [sourceDenominator, GlobalReplay.denominator] <;> cas
  have h := (Source.data 3).sum_le_sumMap (by norm_num)
    (fun i : Fin 8000 ↦ (candidateCenteredCoefficients 3 i 0 : ℝ) ^ 2)
    (fun _ v ↦ (v / 2) ^ 2) ((sourceDenominator : ℝ) ^ 2 / 36) (by positivity) hrow
  rw [Product.source_square_mass] at h
  norm_num [sourceDenominator, GlobalReplay.denominator] at h
  linarith

end DeGregorio.Certificates.Residual.Convolution.ThirdSource
