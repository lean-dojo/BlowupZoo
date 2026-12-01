/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.EnergyEnclosure
public import NavierStokes.Nonuniqueness.Determinant.EnergyStoredKernel
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.EnergyData

/-!
# The energy kernel of a family of stored odd fields

`energyKernel T` is the energy kernel of the route (`Determinant.storedEnergyKernel`: the stored
angular rows, moments and trigonometric table, which do not depend on the fields) with the data
rows `T`. When the rows hold the data of a `Shifted.TableFamily 𝒟` (`IsDataTable 𝒟 T`,
`NavierStokes.Nonuniqueness.Eigenvalue.Shifted.EnergyData`), the kernel satisfies every slot bound
(`energyKernel_valid`, with `Dmax = 2^44`) and encodes the fields of the family
(**`energyKernel_sound`**).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted

open CAS.Numerics FiniteRank
open Determinant

set_option linter.missingDocs true

variable {𝒟 : TableFamily}

/-- The energy kernel of the route with the data rows `T`. -/
def energyKernel (T : ℕ → ℕ → ℕ) : EnergyKernel := { storedEnergyKernel with data := T }

variable {T : ℕ → ℕ → ℕ}

/-- The slot bounds of the energy kernel with the data rows of a family. -/
theorem energyKernel_valid (hT : IsDataTable 𝒟 T) :
    (energyKernel T).Valid (2 ^ 44) (2 ^ 72) (2 ^ 64) :=
  { storedEnergyKernel_valid with
    data_lt := fun src m ↦ by
      rw [show (energyKernel T).w₁ * ((energyKernel T).F * (energyKernel T).L) =
        128 * (25 * 150) from rfl]
      exact hT.lt src m
    data_bound := fun src m _ hk ↦ hT.natAbs_signedSlot_le src m hk }

/-- **The energy kernel of a family.** With the data rows of the family `𝒟` the energy kernel
encodes its fields at `2^37`, the angular rows at `2^64` and the moments within `2^-64`. -/
theorem energyKernel_sound (hT : IsDataTable 𝒟 T) :
    (energyKernel T).Sound 𝒟.fieldN 37 64 64 (1 / 2 ^ 64) :=
  ⟨⟨_, _, _, energyKernel_valid hT⟩, hT.dataSpec rfl rfl rfl rfl rfl,
    (rowsSpec_energyRowTable rfl rfl rfl).1, (rowsSpec_energyRowTable rfl rfl rfl).2,
    EnergyKernel.momentSpec_of_formula rfl energyMomentLiteral_eq (show 64 < 496 by norm_num) rfl,
    by positivity, show 0 < 304 by norm_num, storedTrig304⟩

end NavierStokes.Nonuniqueness.Shifted
