/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.CombinedFields
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.WideRows
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.ThetaRows
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.MapData

/-!
# The combined even fields of the pointwise map-norm certificates

The combined fields `ψₖ = ∑ⱼ Zⱼₖ φⱼ` of the stored even fields with the matrix `Z = evenMapZ / 2^40`
of the coordinate map (`combinedEvenField`), and the builders of their data rows: row `m` of
array `A` of `ψₖ` is the combination of the rows of the fields moved to slots of width `175`
(`supCombinedRow`), stored in chunks of eight rows (`supChunkBuild`). The angular rows move to
slots of width `300` (`thetaWideRow`, `thetaWideChunkBuild`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
open NavierStokes.Nonuniqueness.FiniteRank.EvenMass

/-- Column `k` of the numerators of `Z`. -/
def supZ (k j : ℕ) : ℤ :=
  evenMapZ ⟨j % 19, Nat.mod_lt _ (by norm_num)⟩ ⟨k % 19, Nat.mod_lt _ (by norm_num)⟩

/-- The combined even field `ψₖ = ∑ⱼ (Zⱼₖ / 2^40) φⱼ` of scale `22`. -/
def combinedEvenField (k : ℕ) : DecayingCoefficients 300 150 :=
  DecayingCoefficients.combine storedEvenField (fun j ↦ (supZ k j : ℝ) / 2 ^ 40) 22

/-- Row `m` of array `A` of the combined field `k`, in slots of width `175`. -/
def supCombinedRow (k A m : ℕ) : ℕ :=
  DecayingCoefficients.combinedRow 127 175 8 150 19 (2 ^ 43) (supZ k) fun j ↦ wideRow j A m

/-- Rows `8 c` to `8 c + 7` of array `A` of the combined field `k`, computed slot by slot (the
stored chunks are checked against `supCombinedRow`). -/
def supChunkBuild (k A c : ℕ) : ℕ :=
  natSum 8 fun r ↦
    let rows := Array.ofFn (n := 19) fun j ↦ wideRow j A (8 * c + r)
    biasedPack 175 150 (fun l ↦ ∑ j ∈ Finset.range 19,
      supZ k j * signedSlot 127 l (rows.getD j 0)) * 2 ^ (175 * 150 * r)

/-- The angular row of kind `κ` and index `l` in slots of width `300`. -/
def thetaWideRow (κ l : ℕ) : ℕ := DecayingCoefficients.widenRow 233 300 10 613 (thetaRow κ l)

/-- The angular rows `8 c` to `8 c + 7` of kind `κ` in slots of width `300`. -/
def thetaWideChunkBuild (κ c : ℕ) : ℕ :=
  natSum 8 fun r ↦ thetaWideRow κ (8 * c + r) * 2 ^ (300 * 613 * r)

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
