/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.FieldWide00
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.FieldStencil00
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.FieldWide01
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.FieldStencil01
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.FieldWide02
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.FieldStencil02
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.FieldWide03
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.FieldStencil03
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.FieldWide04
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.FieldStencil04
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.FieldWide05
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.FieldStencil05
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.FieldWide06
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.FieldStencil06
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.FieldWide07
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.FieldStencil07
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.FieldWide08
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.FieldStencil08
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.FieldWide09
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.FieldStencil09
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.FieldWide10
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.FieldStencil10
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.FieldWide11
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.FieldStencil11
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.FieldWide12
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.FieldStencil12
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.FieldWide13
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.FieldStencil13
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.FieldWide14
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.FieldStencil14
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.FieldWide15
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.FieldStencil15
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.FieldWide16
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.FieldStencil16
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.FieldWide17
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.FieldStencil17
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.FieldWide18
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.FieldStencil18
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.ThetaChecks
public import NavierStokes.Nonuniqueness.Profile.Certificates.AngularConversionRows

/-!
# The data rows and the angular rows of the even fields

The checks of the data rows give `FieldRows` of every stored even field (`fieldRows`) and the
bound of their weighted coefficient sums (`coeffSum`); the checks of the angular rows give
`AngularRowsSound` of the stored rows `thetaRow` on the rule `P = 612` (`evenAngularRowsSound`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open PDE.Analysis CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.SpectralProfile MeasureTheory

/-- Every stored even field is represented by its radial, polar and swirl rows at scale `2^36`, in
127-bit slots with absolute numerator bound `2^44`. -/
theorem fieldRows (j : Fin 19) : FieldRows (storedEvenField j) 36 127 (2 ^ 44) (evenRad j)
    (evenPol j) (evenSw j) := by
  fin_cases j
  · exact fieldRows_storedEvenField storedWide_check00 fieldRows_check00
  · exact fieldRows_storedEvenField storedWide_check01 fieldRows_check01
  · exact fieldRows_storedEvenField storedWide_check02 fieldRows_check02
  · exact fieldRows_storedEvenField storedWide_check03 fieldRows_check03
  · exact fieldRows_storedEvenField storedWide_check04 fieldRows_check04
  · exact fieldRows_storedEvenField storedWide_check05 fieldRows_check05
  · exact fieldRows_storedEvenField storedWide_check06 fieldRows_check06
  · exact fieldRows_storedEvenField storedWide_check07 fieldRows_check07
  · exact fieldRows_storedEvenField storedWide_check08 fieldRows_check08
  · exact fieldRows_storedEvenField storedWide_check09 fieldRows_check09
  · exact fieldRows_storedEvenField storedWide_check10 fieldRows_check10
  · exact fieldRows_storedEvenField storedWide_check11 fieldRows_check11
  · exact fieldRows_storedEvenField storedWide_check12 fieldRows_check12
  · exact fieldRows_storedEvenField storedWide_check13 fieldRows_check13
  · exact fieldRows_storedEvenField storedWide_check14 fieldRows_check14
  · exact fieldRows_storedEvenField storedWide_check15 fieldRows_check15
  · exact fieldRows_storedEvenField storedWide_check16 fieldRows_check16
  · exact fieldRows_storedEvenField storedWide_check17 fieldRows_check17
  · exact fieldRows_storedEvenField storedWide_check18 fieldRows_check18

/-- Every stored even field has radial, polar and swirl weighted absolute numerator sums at most
`coeffBound`, with weights `2m + 2`. -/
theorem coeffSum (j : Fin 19) :
    coeffSumCheck 300 150 127 coeffBound (evenRad j) (evenPol j) (evenSw j) = true := by
  fin_cases j
  · exact coeffSum_check00
  · exact coeffSum_check01
  · exact coeffSum_check02
  · exact coeffSum_check03
  · exact coeffSum_check04
  · exact coeffSum_check05
  · exact coeffSum_check06
  · exact coeffSum_check07
  · exact coeffSum_check08
  · exact coeffSum_check09
  · exact coeffSum_check10
  · exact coeffSum_check11
  · exact coeffSum_check12
  · exact coeffSum_check13
  · exact coeffSum_check14
  · exact coeffSum_check15
  · exact coeffSum_check16
  · exact coeffSum_check17
  · exact coeffSum_check18

set_option exponentiation.threshold 4096 in
/-- The angular rows of the even fields on the rule `P = 612`. -/
theorem evenAngularRowsSound : AngularRowsSound 150 612 82 233 (2 ^ 99)
    (fun κ ↦ (angularT κ : ℝ))
    (fun κ ↦ (angularT κ : ℝ) / 2 ^ 62 + 2 * ((4 * (2 * 150) * (2 * 150 + 1) : ℕ) : ℝ) / 2 ^ 82 +
      2 * (150 + 1) * (2 ^ angularShift 400 κ - 1) / 2 ^ angularDenExp 150 κ) thetaRow := by
  have hcb := fun k hk ↦ NavierStokes.SpectralProfile.centralBinomLiteral_check ⟨k, hk⟩
  exact angularRowsSound_of_checks (L := 150) (P := 612) (lit := trigTableLiteral612)
    (w := 352) (R := 400) (α := 2 ^ 230) (q := 82) (w₂ := 233) (t := 2 ^ 99)
    (Tn := angularT) (Θ := thetaRow) (fun κ hκ l hl ↦ by
      have := thetaRows_check ⟨150 * κ + l, by omega⟩
      simp only [show (150 * κ + l) / 150 = κ by omega, show (150 * κ + l) % 150 = l by omega]
        at this
      exact this) nodeRowsSound_thetaNodeRow hcb (by norm_num) (by norm_num)
      wordsSound_trigTableLiteral612 (by norm_num)

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
