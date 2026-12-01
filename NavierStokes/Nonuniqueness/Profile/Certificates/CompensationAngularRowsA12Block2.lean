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
# Angular second-moment rows: A12, rows 60 to 89

All 150 exact source coefficients of each row enter its weighted row sum, checked
with `cega [fast]`. The angular frequency is squared before taking the row sum;
the radial frequency remains available for mixed derivative budgets.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open scoped BigOperators

/-- Exact angular second-moment row block 2 for A12. -/
def publishedCompensationAngularRowBlockA12_2 : Fin 30 → ℚ :=
  ![10121446327278806178973757 / 2417851639229258349412352,
    53047823134022763487091 / 9444732965739290427392,
    413558198633277455398233 / 75557863725914323419136,
    2185294875657869475998729 / 604462909807314587353088,
    457750724707923592078363 / 75557863725914323419136,
    237233084627575178503023 / 75557863725914323419136,
    409742947749658085391741 / 75557863725914323419136,
    256770285878072287399941 / 75557863725914323419136,
    36860165625076255990451 / 9444732965739290427392,
    318111909126229548030325 / 75557863725914323419136,
    214828249192221968803083 / 75557863725914323419136,
    336106664318511458039129 / 75557863725914323419136,
    754765098183802804440641 / 302231454903657293676544,
    288794427747901833093851 / 75557863725914323419136,
    3170298117042818889854077 / 1208925819614629174706176,
    1723360193779198277424883 / 604462909807314587353088,
    479162535445264519219371 / 151115727451828646838272,
    661272151231557402890673 / 302231454903657293676544,
    61220358306491449040801 / 18889465931478580854784,
    582049587047568652505505 / 302231454903657293676544,
    103671555474507775361943 / 37778931862957161709568,
    624557419537839616551087 / 302231454903657293676544,
    324344883522352951586419 / 151115727451828646838272,
    1482381112025335962859561 / 604462909807314587353088,
    240094042742272086661519 / 151115727451828646838272,
    367897743701574101569317 / 151115727451828646838272,
    437567785850619522049805 / 302231454903657293676544,
    618163706976391549140443 / 302231454903657293676544,
    268153347813098681703867 / 151115727451828646838272,
    456015201807964388600479 / 302231454903657293676544]

/-- Each weighted row of block 2 uses every exact A12 source coefficient in that row. -/
theorem publishedCompensation_angular_row_sum_A12Block2 (i : Fin 30) :
    (∑ l : Fin 150,
      |publishedCompensationCoefficient 1 ⟨60 + i.val, by have := i.isLt; omega⟩ l| *
        (compensationAngularFrequencyNat 1 l : ℚ) ^ 2) =
          publishedCompensationAngularRowBlockA12_2 i := by
  have h : ∀ i : Fin 30, (∑ l : Fin 150,
      |publishedCompensationCoefficient 1 ⟨60 + i.val, by have := i.isLt; omega⟩ l| *
        (compensationAngularFrequencyNat 1 l : ℚ) ^ 2) =
          publishedCompensationAngularRowBlockA12_2 i := by
    cega [fast, batch := 1]
  exact h i

end NavierStokes.SpectralProfile
