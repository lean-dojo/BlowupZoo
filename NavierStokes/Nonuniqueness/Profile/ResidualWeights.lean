/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Certificates.TrigTable612
public import NavierStokes.Nonuniqueness.Profile.TrigTableLiterals
public import CAS.Numerics.SinWeightBounds
public import CAS.Numerics.TrigTableQuadrature

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.Profile.TrigTableLiterals -- shake: keep
meta import CAS.Numerics.SinWeightBounds -- shake: keep
meta import CAS.Numerics.PackedSlots -- shake: keep

/-!
# Upper bounds of the quadrature weights of the residual rule

The sine-rule weights at the `613` nodes `n π / 1224` of the residual rule are bounded above by
natural numbers over `612 · 2^100`, computed from the stored cosines of `trigTableWords612`
(`sinWeightUpper`) and stored in slots of `128` bits (`thetaWeightLiteral`). Once the kernel has
compared the stored bounds with their definition (`Certificates.ResidualWeights`), every weight
is at most its stored bound (`quarterSinWeight_le_thetaWeight`).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics CAS.Analysis

/-- The biased cosine word of `trigTableWords612` at index `m` modulo `2448`. -/
def thetaCosWord (m : ℕ) : ℕ := slot 64 (2 * (m % (4 * 612))) trigTableLiteral612

/-- The numerators of the sine-weight bounds at the nodes `n ≤ 612`, over `612 · 2 ^ 100`. -/
def thetaWeightLiteral : ℕ := nat_literal% (packSlots 128 613 (sinWeightUpper 612 100 thetaCosWord))

/-- The stored bound at node `n`. -/
def thetaWeight (n : ℕ) : ℕ := slot 128 n thetaWeightLiteral

/-- Every sine-rule weight is at most its computed bound. -/
theorem quarterSinWeight_le_sinWeightUpper_thetaCosWord (n : ℕ) :
    quarterSinWeight 612 n ≤ (sinWeightUpper 612 100 thetaCosWord n : ℝ) / (612 * 2 ^ 100) := by
  apply quarterSinWeight_le_sinWeightUpper 612 100 (by norm_num) (by norm_num)
  have h := abs_quarterSinWeight_sub_pairedWordEntry_le (N := 612) (p := 62) (by norm_num)
    trigTableWords612_eq n
  convert h using 4
  · funext m
    rw [pairedWordEntry_trigTableWords612, signedSlot, slotBias_succ, thetaCosWord]
    push_cast
    norm_num

end NavierStokes.SpectralProfile
