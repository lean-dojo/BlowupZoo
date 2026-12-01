/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.MomentTable.Table

/-!
# The certified logarithmic kernels for the canonical profile

All four tables contain bounds for centered logarithmic integrals.
Their checks reuse the common logarithm table, including the singular diagonal
cell. Reflection supplies the negative distances. The resulting fixed-point
centers and error bounds have no remaining numerical hypotheses.
-/

@[expose] public section

open DeGregorio.Certificates.Residual

namespace DeGregorio.Stability.Nonlocal.Canonical.MomentTable

/-- The interval at every nonnegative distance contains its integral. -/
private theorem sound (r : Fin 4) (i : Fin 16000) :
    (storedLogMomentTable r (data r) i).MemReal (logMoment r.val i.val) :=
  storedLogMomentTable_sound LogTable.logData
    LogTable.logData_sound r (data r) (data_checked r) i

/-- Rational centers for the nonnegative-distance kernels. -/
def center (r : Fin 4) (i : Fin 16000) : ℚ :=
  storedMomentCenter r ((data r).lookup i.val)

/-- A uniform, degree-dependent bound for each checked fixed-point center. -/
private theorem center_error (r : Fin 4) (i : Fin 16000) :
    |logMoment r.val i.val - (center r i : ℝ)| ≤ (storedMomentRadius r : ℝ) :=
  storedMomentInterval_error r _ (sound r i)

/-- Reflection of the centers uses the parity of the centered monomial. -/
def signedCenter (r : Fin 4) (d : ℤ) (hd : d.natAbs < 16000) : ℚ :=
  if d < 0 then (-1 : ℚ) ^ r.val * center r ⟨d.natAbs, hd⟩
  else center r ⟨d.natAbs, hd⟩

/-- Reflection preserves the certified error bound, including its sign. -/
private theorem signedCenter_error (r : Fin 4) (d : ℤ) (hd : d.natAbs < 16000) :
    |logMoment r.val d - (signedCenter r d hd : ℝ)| ≤
      (storedMomentRadius r : ℝ) := by
  have h := center_error r ⟨d.natAbs, hd⟩
  unfold signedCenter
  split
  · rename_i hneg
    have he : d = -(d.natAbs : ℤ) := by omega
    have heq : logMoment r.val d =
        (-1 : ℝ) ^ r.val * logMoment r.val d.natAbs :=
      (congrArg (logMoment r.val) he).trans (logMoment_neg _ _)
    rw [heq]
    push_cast
    rw [← mul_sub, abs_mul, abs_pow]
    simpa using h
  · have he : (d.natAbs : ℤ) = d := by omega
    simpa only [he] using h

/-- The signed, reversed table used by both direct and reflected convolutions. -/
def kernel (r : Fin 4) (i : Fin 24000) : ℚ :=
  signedCenter r (15999 - (i.val : ℤ)) (by omega)

/-- Every convolution address has a checked absolute error bound. -/
theorem kernel_error (r : Fin 4) (i : Fin 24000) :
    |logMoment r.val (15999 - (i.val : ℤ)) - (kernel r i : ℝ)| ≤
      (storedMomentRadius r : ℝ) :=
  signedCenter_error r _ _

end DeGregorio.Stability.Nonlocal.Canonical.MomentTable
