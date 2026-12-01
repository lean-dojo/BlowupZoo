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
# Angular second-moment rows: A12, rows 0 to 29

All 150 exact source coefficients of each row enter its weighted row sum, checked
with `cega [fast]`. The angular frequency is squared before taking the row sum;
the radial frequency remains available for mixed derivative budgets.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open scoped BigOperators

/-- Exact angular second-moment row block 0 for A12. -/
def publishedCompensationAngularRowBlockA12_0 : Fin 30 → ℚ :=
  ![3525904522961412346124015 / 4722366482869645213696,
    3067487142278670101120153 / 4722366482869645213696,
    4776854231452597498764901 / 9444732965739290427392,
    2066777018890789104964667 / 4722366482869645213696,
    6738004408587288160565429 / 37778931862957161709568,
    1194001862645053291334469 / 4722366482869645213696,
    3199929450975956120466773 / 37778931862957161709568,
    589618773551558977481333 / 4722366482869645213696,
    686746940125335819174543 / 9444732965739290427392,
    1397862260478713395574239 / 18889465931478580854784,
    677433140379148947432373 / 9444732965739290427392,
    72909185249760465325180991 / 1208925819614629174706176,
    349412942037039745260591 / 4722366482869645213696,
    1162312883348349478583759 / 18889465931478580854784,
    1261949424554282898868899 / 18889465931478580854784,
    588697360517164022780361 / 9444732965739290427392,
    1856977817509618458462109 / 37778931862957161709568,
    565867466868082953977197 / 9444732965739290427392,
    2459192742626865952138941 / 75557863725914323419136,
    272858088676410080916405 / 4722366482869645213696,
    560673900326746632204487 / 18889465931478580854784,
    411882953449211538795013 / 9444732965739290427392,
    345294256179748163149271 / 9444732965739290427392,
    922954927681042241392897 / 37778931862957161709568,
    371494353696435476673647 / 9444732965739290427392,
    9275974147094009933909247 / 604462909807314587353088,
    615401186692310818813755 / 18889465931478580854784,
    365495308614925135199107 / 18889465931478580854784,
    461238025241651439604515 / 18889465931478580854784,
    438937433645222915245353 / 18889465931478580854784]

/-- Each weighted row of block 0 uses every exact A12 source coefficient in that row. -/
theorem publishedCompensation_angular_row_sum_A12Block0 (i : Fin 30) :
    (∑ l : Fin 150,
      |publishedCompensationCoefficient 1 ⟨0 + i.val, by have := i.isLt; omega⟩ l| *
        (compensationAngularFrequencyNat 1 l : ℚ) ^ 2) =
          publishedCompensationAngularRowBlockA12_0 i := by
  have h : ∀ i : Fin 30, (∑ l : Fin 150,
      |publishedCompensationCoefficient 1 ⟨0 + i.val, by have := i.isLt; omega⟩ l| *
        (compensationAngularFrequencyNat 1 l : ℚ) ^ 2) =
          publishedCompensationAngularRowBlockA12_0 i := by
    cega [fast, batch := 1]
  exact h i

end NavierStokes.SpectralProfile
