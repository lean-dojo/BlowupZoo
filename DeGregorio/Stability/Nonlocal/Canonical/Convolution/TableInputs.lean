/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.Coefficients
public import CAS.Numerics.SignedPolynomial
public import DeGregorio.Stability.Nonlocal.Canonical.MomentTable.Kernel

/-!
# Integer input tables for the signed moment products

The source numerators are exact. The kernel numerators represent the centers
of already checked moment enclosures. The finite table checks below identify
every stored integer with one of these two inputs, including zero padding.
-/

@[expose] public section

open CAS.Numerics

open DeGregorio.Certificates.Residual

namespace DeGregorio.Stability.Nonlocal.Canonical.Convolution

/-- All logarithmic moment centers share this denominator. -/
def kernelDenominator : ℕ := 2 ^ 96

/-- The signed integer numerator of a reversed logarithmic moment center. -/
def kernelNumerator (r : Fin 4) (i : ℕ) : ℤ :=
  let d : ℤ := 15999 - i
  let v : ℤ := (MomentTable.data r).lookup d.natAbs + 2 ^ (8 + 5 * r.val) - 2 ^ 96
  if d < 0 then (-1 : ℤ) ^ r.val * v else v

/-- Decoding the kernel integer gives the certified rational center exactly. -/
theorem kernelNumerator_eq (r : Fin 4) (i : Fin 24000) :
    MomentTable.kernel r i = (kernelNumerator r i.val : ℚ) / kernelDenominator := by
  simp only [MomentTable.kernel, MomentTable.signedCenter, MomentTable.center,
    storedMomentCenter, storedMomentRadius, kernelNumerator, kernelDenominator]
  split <;> push_cast <;> ring

/-- A source entry must be its exact centered coefficient, or zero in the padding. -/
def sourceEntryCheck (r : Fin 4) (i value : ℕ) : Bool :=
  decide (signedCoefficient value = if i < 8000 then sourceNumerator r i else 0)

/-- A kernel entry must be the checked moment center, or zero in the padding. -/
def kernelEntryCheck (r : Fin 4) (i value : ℕ) : Bool :=
  decide (signedCoefficient value = if i < 24000 then kernelNumerator r i else 0)

/-- Successful source replay identifies every stored coefficient. -/
theorem sourceEntryCheck_sound (r : Fin 4) {depth : ℕ} (a : CoefficientTree depth)
    (h : a.check (sourceEntryCheck r) 0 = true) (i : ℕ) (hi : i < 2 ^ depth) :
    signedCoefficient (a.lookup i) = if i < 8000 then sourceNumerator r i else 0 := by
  simpa only [sourceEntryCheck, Nat.zero_add, decide_eq_true_eq] using
    a.check_sound (sourceEntryCheck r) 0 h hi

/-- Successful finite replay identifies every stored coefficient. -/
theorem kernelEntryCheck_sound (r : Fin 4) {depth : ℕ} (a : CoefficientTree depth)
    (h : a.check (kernelEntryCheck r) 0 = true) (i : ℕ) (hi : i < 2 ^ depth) :
    signedCoefficient (a.lookup i) = if i < 24000 then kernelNumerator r i else 0 := by
  simpa only [kernelEntryCheck, Nat.zero_add, decide_eq_true_eq] using
    a.check_sound (kernelEntryCheck r) 0 h hi

end DeGregorio.Stability.Nonlocal.Canonical.Convolution
