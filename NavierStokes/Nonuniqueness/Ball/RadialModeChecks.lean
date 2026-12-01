/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.RadialModeData
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.RadialModeData

/-!
# The radial factors of both bases at every rational point of `[0, 1]`

`evenRadialMode_check` and `oddRadialMode_check` decide `radialModeCheck` for all modes of the
two tables. With them, `abs_evenRadialNodeRow_sub_le` and `abs_oddRadialNodeRow_sub_le` state
that one packed evaluation `radialNodeRow` at `s = u / v ∈ [0, 1]` gives `2 ^ 312` times every
component of the reduced radial factors of all `1257` (`1260`) modes at their refined roots, each
within `radialNodeError` units, about `2 ^ -53` of `2 ^ 312`. `evenRadialMode_parity` and
`oddRadialMode_parity` record that the even modes have odd powers of `s` only and the odd modes
even powers.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- Every even mode passes the conditions of the polynomial approximation. -/
theorem evenRadialMode_check : ∀ i : Fin 1257,
    radialModeCheck radialRootExponent radialTailBits radialTermsMax radialPowerCount
      (evenRadialMode i) = true := by
  cega [fast, batch := 1257]

/-- Every odd mode passes the conditions of the polynomial approximation. -/
theorem oddRadialMode_check : ∀ i : Fin 1260,
    radialModeCheck radialRootExponent radialTailBits radialTermsMax radialPowerCount
      (oddRadialMode i) = true := by
  cega [fast, batch := 1260]

/-- Every even mode has radial factors in odd powers of `s`. -/
theorem evenRadialMode_parity : ∀ i : Fin 1257, (evenRadialMode i).parity = 1 := by
  cega [fast, batch := 1257]

/-- Every odd mode has radial factors in even powers of `s`. -/
theorem oddRadialMode_parity : ∀ i : Fin 1260, (oddRadialMode i).parity = 0 := by
  cega [fast, batch := 1260]

/-- The error bound of the packed radial values, in units of `2 ^ -(240 + 72)`. -/
noncomputable def radialNodeError : ℝ :=
  2 ^ radialCoeffMagnitude * (radialPowerCount : ℝ) ^ 2 +
    2 ^ radialPowerBits * (radialPowerCount * (radialTermsMax + 2)) +
      2 ^ (radialPowerBits + radialCoeffBits) * (2 ^ 22 / 2 ^ radialTailBits)

set_option exponentiation.threshold 512 in
private theorem radial_parameters :
    radialTermsMax + 2 ≤ 2 ^ (radialCoeffBits + 167) ∧
      radialCoeffBits + 168 ≤ radialCoeffMagnitude ∧
      2 * (radialPowerCount * 2 ^ radialPowerBits * 2 ^ radialCoeffMagnitude) <
        2 ^ radialSlotWidth := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- The packed radial values of the even modes at `s = u / v ∈ [0, 1]`. -/
theorem abs_evenRadialNodeRow_sub_le (c : ℕ) {u v : ℕ} (hv : 0 < v) (huv : u ≤ v) {k : ℕ}
    (hk : k < 1257) :
    |(signedSlot radialSlotWidth k (radialNodeRow radialRootExponent radialCoeffBits
        radialPowerBits radialSlotWidth radialPowerCount 1257 evenRadialMode c u v) : ℝ) -
        2 ^ (radialPowerBits + radialCoeffBits) * radialFactorReduced (evenRadialMode k)
          ((evenRadialMode k).root radialRootExponent) c ((u : ℝ) / v)| ≤ radialNodeError :=
  abs_signedSlot_radialNodeRow_sub_le (fun k hk ↦ evenRadialMode_check ⟨k, hk⟩)
    radial_parameters.1 radial_parameters.2.1 radial_parameters.2.2 c hv huv hk

/-- The packed radial values of the odd modes at `s = u / v ∈ [0, 1]`. -/
theorem abs_oddRadialNodeRow_sub_le (c : ℕ) {u v : ℕ} (hv : 0 < v) (huv : u ≤ v) {k : ℕ}
    (hk : k < 1260) :
    |(signedSlot radialSlotWidth k (radialNodeRow radialRootExponent radialCoeffBits
        radialPowerBits radialSlotWidth radialPowerCount 1260 oddRadialMode c u v) : ℝ) -
        2 ^ (radialPowerBits + radialCoeffBits) * radialFactorReduced (oddRadialMode k)
          ((oddRadialMode k).root radialRootExponent) c ((u : ℝ) / v)| ≤ radialNodeError :=
  abs_signedSlot_radialNodeRow_sub_le (fun k hk ↦ oddRadialMode_check ⟨k, hk⟩)
    radial_parameters.1 radial_parameters.2.1 radial_parameters.2.2 c hv huv hk

end NavierStokes.Nonuniqueness.Ball
