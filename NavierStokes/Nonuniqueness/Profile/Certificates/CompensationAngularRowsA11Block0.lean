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
# Angular second-moment rows: A11, rows 0 to 29

All 150 exact source coefficients of each row enter its weighted row sum, checked
with `cega [fast]`. The angular frequency is squared before taking the row sum;
the radial frequency remains available for mixed derivative budgets.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open scoped BigOperators

/-- Exact angular second-moment row block 0 for A11. -/
def publishedCompensationAngularRowBlockA11_0 : Fin 30 → ℚ :=
  ![1180874527294289002684675 / 1180591620717411303424,
    4408698875902981559881267 / 4722366482869645213696,
    2337406022609581466984707 / 2361183241434822606848,
    461990973774392538152311 / 590295810358705651712,
    3399064419580327193121551 / 4722366482869645213696,
    1428564514309464984981295 / 2361183241434822606848,
    3224445307322552639155547 / 9444732965739290427392,
    159141617287443132836865 / 295147905179352825856,
    8019271655333464041558999 / 75557863725914323419136,
    1719804135278973291779845 / 4722366482869645213696,
    2122373224533765860745045 / 9444732965739290427392,
    1947908657183222757629053 / 9444732965739290427392,
    311941067589830936281615 / 1180591620717411303424,
    10895469147648124765658845 / 75557863725914323419136,
    1054776442119603627138429 / 4722366482869645213696,
    106644753533281099612916829 / 604462909807314587353088,
    202980046906265713706423 / 1180591620717411303424,
    821570271563523748256279 / 4722366482869645213696,
    660202557078045498977393 / 4722366482869645213696,
    709178707657077595914889 / 4722366482869645213696,
    3972765869116872172695933 / 37778931862957161709568,
    312461310720843944944139 / 2361183241434822606848,
    50268563744109165688585509 / 604462909807314587353088,
    530614662325448893269011 / 4722366482869645213696,
    801887202468987992956969 / 9444732965739290427392,
    367538528222575478171403 / 4722366482869645213696,
    848440804616464139361517 / 9444732965739290427392,
    938501898381926255069615 / 18889465931478580854784,
    383495036000190167940315 / 4722366482869645213696,
    853877371308623663596823 / 18889465931478580854784]

/-- Each weighted row of block 0 uses every exact A11 source coefficient in that row. -/
theorem publishedCompensation_angular_row_sum_A11Block0 (i : Fin 30) :
    (∑ l : Fin 150,
      |publishedCompensationCoefficient 0 ⟨0 + i.val, by have := i.isLt; omega⟩ l| *
        (compensationAngularFrequencyNat 0 l : ℚ) ^ 2) =
          publishedCompensationAngularRowBlockA11_0 i := by
  have h : ∀ i : Fin 30, (∑ l : Fin 150,
      |publishedCompensationCoefficient 0 ⟨0 + i.val, by have := i.isLt; omega⟩ l| *
        (compensationAngularFrequencyNat 0 l : ℚ) ^ 2) =
          publishedCompensationAngularRowBlockA11_0 i := by
    cega [fast, batch := 1]
  exact h i

end NavierStokes.SpectralProfile
