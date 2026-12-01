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
# Angular second-moment rows: A22, rows 30 to 59

All 150 exact source coefficients of each row enter its weighted row sum, checked
with `cega [fast]`. The angular frequency is squared before taking the row sum;
the radial frequency remains available for mixed derivative budgets.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open scoped BigOperators

/-- Exact angular second-moment row block 1 for A22. -/
def publishedCompensationAngularRowBlockA22_1 : Fin 30 → ℚ :=
  ![902503083241904924868819 / 18889465931478580854784,
    589588367899879688382063 / 9444732965739290427392,
    218273278987198053408461 / 4722366482869645213696,
    1958491497722755611057919 / 37778931862957161709568,
    122396080744478687878921 / 2361183241434822606848,
    5824085511239668069785145 / 151115727451828646838272,
    500467340895683861756087 / 9444732965739290427392,
    77442797214787006472677 / 2361183241434822606848,
    107209892500639696131529 / 2361183241434822606848,
    712231758678325803559459 / 18889465931478580854784,
    624215868103631696998263 / 18889465931478580854784,
    393563528531093598730423 / 9444732965739290427392,
    14735713578581125538628617 / 604462909807314587353088,
    362089646932773088890939 / 9444732965739290427392,
    521260489659700886792141 / 18889465931478580854784,
    270296621275123631282489 / 9444732965739290427392,
    2439760029373282233536427 / 75557863725914323419136,
    381277141160541467602077 / 18889465931478580854784,
    74776492825128868231769 / 2361183241434822606848,
    3024452975731267843537689 / 151115727451828646838272,
    121148514086257725395547 / 4722366482869645213696,
    450626908724812719480305 / 18889465931478580854784,
    84985367395391722915065 / 4722366482869645213696,
    1854877874613437484441035 / 75557863725914323419136,
    1203118746349150274625491 / 75557863725914323419136,
    407911655820697212003677 / 18889465931478580854784,
    668338927173061713967099 / 37778931862957161709568,
    78710741729636190758661 / 4722366482869645213696,
    176010148182938796885373 / 9444732965739290427392,
    250808066673020847291675 / 18889465931478580854784]

/-- Each weighted row of block 1 uses every exact A22 source coefficient in that row. -/
theorem publishedCompensation_angular_row_sum_A22Block1 (i : Fin 30) :
    (∑ l : Fin 150,
      |publishedCompensationCoefficient 3 ⟨30 + i.val, by have := i.isLt; omega⟩ l| *
        (compensationAngularFrequencyNat 3 l : ℚ) ^ 2) =
          publishedCompensationAngularRowBlockA22_1 i := by
  have h : ∀ i : Fin 30, (∑ l : Fin 150,
      |publishedCompensationCoefficient 3 ⟨30 + i.val, by have := i.isLt; omega⟩ l| *
        (compensationAngularFrequencyNat 3 l : ℚ) ^ 2) =
          publishedCompensationAngularRowBlockA22_1 i := by
    cega [fast, batch := 1]
  exact h i

end NavierStokes.SpectralProfile
