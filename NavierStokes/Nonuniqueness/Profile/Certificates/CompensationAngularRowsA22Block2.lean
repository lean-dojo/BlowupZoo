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
# Angular second-moment rows: A22, rows 60 to 89

All 150 exact source coefficients of each row enter its weighted row sum, checked
with `cega [fast]`. The angular frequency is squared before taking the row sum;
the radial frequency remains available for mixed derivative budgets.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open scoped BigOperators

/-- Exact angular second-moment row block 2 for A22. -/
def publishedCompensationAngularRowBlockA22_2 : Fin 30 → ℚ :=
  ![332993301936877513377575 / 18889465931478580854784,
    2060825922582237149934725 / 151115727451828646838272,
    287373709630027134711205 / 18889465931478580854784,
    257766694480279363778219 / 18889465931478580854784,
    231060172442853834863657 / 18889465931478580854784,
    2008784774862749221090775 / 151115727451828646838272,
    3298239054149457537876649 / 302231454903657293676544,
    30092597872394242526441 / 2361183241434822606848,
    1531251360912781802732909 / 151115727451828646838272,
    214840804417501990541965 / 18889465931478580854784,
    45236885034302649144777 / 4722366482869645213696,
    366352458022039896014965 / 37778931862957161709568,
    192058670970466472876545 / 18889465931478580854784,
    2492307118170177402115603 / 302231454903657293676544,
    94031429898607945248573 / 9444732965739290427392,
    126244286610039172962105 / 18889465931478580854784,
    677080479540659791651747 / 75557863725914323419136,
    529118734311957905979169 / 75557863725914323419136,
    274931074179256632519423 / 37778931862957161709568,
    620256986677559221539141 / 75557863725914323419136,
    1658924268269005957275181 / 302231454903657293676544,
    307007141670847193657371 / 37778931862957161709568,
    361899587249138943303921 / 75557863725914323419136,
    544950680352738974393469 / 75557863725914323419136,
    113905891052783541130897 / 18889465931478580854784,
    1547537999901637026405007 / 302231454903657293676544,
    1076885460559680582230813 / 151115727451828646838272,
    274450538429885436786057 / 75557863725914323419136,
    519579671891830479859097 / 75557863725914323419136,
    80425406056478231050191 / 18889465931478580854784]

/-- Each weighted row of block 2 uses every exact A22 source coefficient in that row. -/
theorem publishedCompensation_angular_row_sum_A22Block2 (i : Fin 30) :
    (∑ l : Fin 150,
      |publishedCompensationCoefficient 3 ⟨60 + i.val, by have := i.isLt; omega⟩ l| *
        (compensationAngularFrequencyNat 3 l : ℚ) ^ 2) =
          publishedCompensationAngularRowBlockA22_2 i := by
  have h : ∀ i : Fin 30, (∑ l : Fin 150,
      |publishedCompensationCoefficient 3 ⟨60 + i.val, by have := i.isLt; omega⟩ l| *
        (compensationAngularFrequencyNat 3 l : ℚ) ^ 2) =
          publishedCompensationAngularRowBlockA22_2 i := by
    cega [fast, batch := 1]
  exact h i

end NavierStokes.SpectralProfile
