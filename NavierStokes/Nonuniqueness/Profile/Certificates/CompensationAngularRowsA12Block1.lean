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
# Angular second-moment rows: A12, rows 30 to 59

All 150 exact source coefficients of each row enter its weighted row sum, checked
with `cega [fast]`. The angular frequency is squared before taking the row sum;
the radial frequency remains available for mixed derivative budgets.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open scoped BigOperators

/-- Exact angular second-moment row block 1 for A12. -/
def publishedCompensationAngularRowBlockA12_1 : Fin 30 → ℚ :=
  ![572424243278275186541073 / 37778931862957161709568,
    58705323320685432213659 / 2361183241434822606848,
    321734857673608337331163 / 37778931862957161709568,
    431041902488887139180361 / 18889465931478580854784,
    117837253709318505982517 / 9444732965739290427392,
    19363094803910796459305 / 1180591620717411303424,
    329288747044146295482621 / 18889465931478580854784,
    332640579492886965751615 / 37778931862957161709568,
    22383253188288388252361 / 1180591620717411303424,
    480460574552103315096283 / 75557863725914323419136,
    313101263573205957544427 / 18889465931478580854784,
    377555499194039764033821 / 37778931862957161709568,
    427651382247904247896929 / 37778931862957161709568,
    262333247572409444709857 / 18889465931478580854784,
    898192822740224579774757 / 151115727451828646838272,
    136234066762869847942943 / 9444732965739290427392,
    831334770551617116709507 / 151115727451828646838272,
    112357139923628487090189 / 9444732965739290427392,
    159709202027070034226579 / 18889465931478580854784,
    17915253220118661351853 / 2361183241434822606848,
    201352697766546207590431 / 18889465931478580854784,
    2728630323811390582247901 / 604462909807314587353088,
    98926476662990338402565 / 9444732965739290427392,
    92270492377970971726461 / 18889465931478580854784,
    314584938940211324567155 / 37778931862957161709568,
    128765065382343593233473 / 18889465931478580854784,
    382914853434462036720463 / 75557863725914323419136,
    307031142441236162405981 / 37778931862957161709568,
    2217547083223615805368961 / 604462909807314587353088,
    287851173017990509772445 / 37778931862957161709568]

/-- Each weighted row of block 1 uses every exact A12 source coefficient in that row. -/
theorem publishedCompensation_angular_row_sum_A12Block1 (i : Fin 30) :
    (∑ l : Fin 150,
      |publishedCompensationCoefficient 1 ⟨30 + i.val, by have := i.isLt; omega⟩ l| *
        (compensationAngularFrequencyNat 1 l : ℚ) ^ 2) =
          publishedCompensationAngularRowBlockA12_1 i := by
  have h : ∀ i : Fin 30, (∑ l : Fin 150,
      |publishedCompensationCoefficient 1 ⟨30 + i.val, by have := i.isLt; omega⟩ l| *
        (compensationAngularFrequencyNat 1 l : ℚ) ^ 2) =
          publishedCompensationAngularRowBlockA12_1 i := by
    cega [fast, batch := 1]
  exact h i

end NavierStokes.SpectralProfile
