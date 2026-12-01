/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.PublishedCompensationData

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Profile.PublishedCompensationData -- shake: keep

/-!
# Angular second-moment rows: A11, rows 30 to 59

All 150 exact source coefficients of each row enter its weighted row sum, checked
with `cega [fast]`. The angular frequency is squared before taking the row sum;
the radial frequency remains available for mixed derivative budgets.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open scoped BigOperators

/-- Exact angular second-moment row block 1 for A11. -/
def publishedCompensationAngularRowBlockA11_1 : Fin 30 → ℚ :=
  ![298117905202272662640329 / 4722366482869645213696,
    248354456993326504436781 / 4722366482869645213696,
    53514534120281960335235 / 1180591620717411303424,
    260142190144555624531369 / 4722366482869645213696,
    40101831295952992850035 / 1180591620717411303424,
    474656517592791789222681 / 9444732965739290427392,
    5032911405257388585414705 / 151115727451828646838272,
    380800166777205419316903 / 9444732965739290427392,
    1360593218834817708554695 / 37778931862957161709568,
    36549210096186667765549 / 1180591620717411303424,
    338933832567950133338307 / 9444732965739290427392,
    1022983027575013569914737 / 37778931862957161709568,
    153041546031245260080679 / 4722366482869645213696,
    1983811433634701537335119 / 75557863725914323419136,
    131390986865256698332905 / 4722366482869645213696,
    234567396731154369125211 / 9444732965739290427392,
    463516065178025354105997 / 18889465931478580854784,
    886299534181518503986909 / 37778931862957161709568,
    833676325311975082796913 / 37778931862957161709568,
    108238343337218102568413 / 4722366482869645213696,
    2926407248016971223156701 / 151115727451828646838272,
    209853647267411089384781 / 9444732965739290427392,
    80025068840993518160815 / 4722366482869645213696,
    24010921414819723520529 / 1180591620717411303424,
    81587201283704512740387 / 4722366482869645213696,
    5167906689631833135698999 / 302231454903657293676544,
    1409820875517197635164649 / 75557863725914323419136,
    16611481449539062901778045 / 1208925819614629174706176,
    696842561717707336660617 / 37778931862957161709568,
    7814350894318599554436527 / 604462909807314587353088]

/-- Each weighted row of block 1 uses every exact A11 source coefficient in that row. -/
theorem publishedCompensation_angular_row_sum_A11Block1 (i : Fin 30) :
    (∑ l : Fin 150,
      |publishedCompensationCoefficient 0 ⟨30 + i.val, by have := i.isLt; omega⟩ l| *
        (compensationAngularFrequencyNat 0 l : ℚ) ^ 2) =
          publishedCompensationAngularRowBlockA11_1 i := by
  have h : ∀ i : Fin 30, (∑ l : Fin 150,
      |publishedCompensationCoefficient 0 ⟨30 + i.val, by have := i.isLt; omega⟩ l| *
        (compensationAngularFrequencyNat 0 l : ℚ) ^ 2) =
          publishedCompensationAngularRowBlockA11_1 i := by
    cega [fast, batch := 1]
  exact h i

end NavierStokes.SpectralProfile
