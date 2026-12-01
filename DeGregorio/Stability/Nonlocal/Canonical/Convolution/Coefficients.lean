/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Enclosures.SplineConvolution

/-!
# Integer coefficients for the canonical midpoint convolutions

Centering each Hermite panel leaves a common denominator for all four
coefficients. The integer formulas retain the exact candidate values and slopes;
no new spline fit or coefficient rounding is introduced.
-/

@[expose] public section

open DeGregorio.Profiles
open DeGregorio.Certificates.Residual CAS.Splines

namespace DeGregorio.Stability.Nonlocal.Canonical.Convolution

/-- A common denominator for all source-centered cubic coefficients. -/
def sourceDenominator : ℕ := 6400 * GlobalReplay.denominator

/-- Exact numerators of the four centered Hermite coefficients. -/
def sourceNumerator (r : Fin 4) (i : ℕ) : ℤ :=
  let a := GlobalReplay.valueInteger i
  let b := GlobalReplay.valueInteger (i + 1)
  let da := GlobalReplay.slopeInteger i
  let db := GlobalReplay.slopeInteger (i + 1)
  ![3200 * (a + b) + da - db,
    7680000 * (b - a) - 1600 * (da + db),
    2560000 * (db - da),
    6553600000000 * (a - b) + 4096000000 * (da + db)] r

/-- The integer representation is the exact source-centered candidate polynomial. -/
theorem sourceNumerator_eq (r : Fin 4) (i : Fin 8000) :
    candidateCenteredCoefficients 0 i r =
      (sourceNumerator r i.val : ℚ) / sourceDenominator := by
  -- Prove the algebra before substituting the stored vectors.
  have h (a b da db : ℤ) (j : ℚ) :
      translatedHermiteCoefficients (j / 800) (1 / 800)
          (a / GlobalReplay.denominator) (b / GlobalReplay.denominator)
          (da / GlobalReplay.denominator) (db / GlobalReplay.denominator)
          ((2 * j + 1) / 1600) r =
        ((![3200 * (a + b) + da - db,
          7680000 * (b - a) - 1600 * (da + db),
          2560000 * (db - da),
          6553600000000 * (a - b) + 4096000000 * (da + db)] r : ℤ) : ℚ) /
          (6400 * GlobalReplay.denominator) := by
    fin_cases r <;>
      simp only [translatedHermiteCoefficients, GlobalReplay.denominator] <;> cas
  simpa only [candidateCenteredCoefficients, Function.iterate_zero_apply,
    candidatePanelCoefficients, candidateValueQ, candidateSlopeQ, sourceNumerator,
    sourceDenominator, referenceMidpointQ, panelLeftQ, Fin.val_castSucc, Fin.val_succ,
    Nat.cast_mul, Nat.cast_ofNat] using
    h (GlobalReplay.valueInteger i.val) (GlobalReplay.valueInteger (i.val + 1))
      (GlobalReplay.slopeInteger i.val) (GlobalReplay.slopeInteger (i.val + 1)) i.val

end DeGregorio.Stability.Nonlocal.Canonical.Convolution
