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
# Angular second-moment rows: A22, rows 0 to 29

All 150 exact source coefficients of each row enter its weighted row sum, checked
with `cega [fast]`. The angular frequency is squared before taking the row sum;
the radial frequency remains available for mixed derivative budgets.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open scoped BigOperators

/-- Exact angular second-moment row block 0 for A22. -/
def publishedCompensationAngularRowBlockA22_0 : Fin 30 → ℚ :=
  ![540501732322904085918641285 / 604462909807314587353088,
    3763594420438166174550395 / 4722366482869645213696,
    13191149881718467392550007 / 18889465931478580854784,
    2911860647693155739737525 / 4722366482869645213696,
    7064475034473013935366091 / 18889465931478580854784,
    9082520953753743375811601 / 18889465931478580854784,
    1302525477189934914916425 / 9444732965739290427392,
    13552604298227077465083471 / 37778931862957161709568,
    172284782380006351387987 / 1180591620717411303424,
    4073484861946741623097481 / 18889465931478580854784,
    2055618105789032295563131 / 9444732965739290427392,
    2063188764649104946337071 / 18889465931478580854784,
    1969083970040956461571003 / 9444732965739290427392,
    1003570488154390241374129 / 9444732965739290427392,
    87873374630593232339745 / 590295810358705651712,
    1227787919725728539431401 / 9444732965739290427392,
    3537010064572264877449053 / 37778931862957161709568,
    1229345189514487186842069 / 9444732965739290427392,
    1501078357142541469508573 / 18889465931478580854784,
    499436013770816830970565 / 4722366482869645213696,
    195101409171549302745229 / 2361183241434822606848,
    2933689654239251464244619 / 37778931862957161709568,
    869840813010889273062457 / 9444732965739290427392,
    19749835202210159839063191 / 302231454903657293676544,
    830505162188651814386657 / 9444732965739290427392,
    18026659366289800592913 / 295147905179352825856,
    690442586252036597909741 / 9444732965739290427392,
    619358119389429303856591 / 9444732965739290427392,
    1109893154774313341792079 / 18889465931478580854784,
    645498415537587829821337 / 9444732965739290427392]

/-- Each weighted row of block 0 uses every exact A22 source coefficient in that row. -/
theorem publishedCompensation_angular_row_sum_A22Block0 (i : Fin 30) :
    (∑ l : Fin 150,
      |publishedCompensationCoefficient 3 ⟨0 + i.val, by have := i.isLt; omega⟩ l| *
        (compensationAngularFrequencyNat 3 l : ℚ) ^ 2) =
          publishedCompensationAngularRowBlockA22_0 i := by
  have h : ∀ i : Fin 30, (∑ l : Fin 150,
      |publishedCompensationCoefficient 3 ⟨0 + i.val, by have := i.isLt; omega⟩ l| *
        (compensationAngularFrequencyNat 3 l : ℚ) ^ 2) =
          publishedCompensationAngularRowBlockA22_0 i := by
    cega [fast, batch := 1]
  exact h i

end NavierStokes.SpectralProfile
