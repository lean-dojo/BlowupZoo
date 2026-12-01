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
# Angular second-moment rows: A11, rows 90 to 119

All 150 exact source coefficients of each row enter its weighted row sum, checked
with `cega [fast]`. The angular frequency is squared before taking the row sum;
the radial frequency remains available for mixed derivative budgets.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open scoped BigOperators

/-- Exact angular second-moment row block 3 for A11. -/
def publishedCompensationAngularRowBlockA11_3 : Fin 30 → ℚ :=
  ![56657003997860314078003 / 9444732965739290427392,
    198961222537390396461335 / 37778931862957161709568,
    196328463427378458988539 / 37778931862957161709568,
    403176971454498915253251 / 75557863725914323419136,
    166314822682388303822817 / 37778931862957161709568,
    385678515665644579244123 / 75557863725914323419136,
    4925079720751096743072773 / 1208925819614629174706176,
    164802257141306312396969 / 37778931862957161709568,
    158926369228322133905743 / 37778931862957161709568,
    16798438403782476678223 / 4722366482869645213696,
    1275176512354584856224619 / 302231454903657293676544,
    473843903370793812087433 / 151115727451828646838272,
    137884378200610543135103 / 37778931862957161709568,
    983390107545460676258487 / 302231454903657293676544,
    110254216160738626791499 / 37778931862957161709568,
    251824912364908971132627 / 75557863725914323419136,
    192581390662252986546481 / 75557863725914323419136,
    220851022911483991508677 / 75557863725914323419136,
    1532705305351119335094655 / 604462909807314587353088,
    89758248988040416990667 / 37778931862957161709568,
    394987625041184273199737 / 151115727451828646838272,
    156883438991455240971855 / 75557863725914323419136,
    87626254489341882435847 / 37778931862957161709568,
    2584671012987565663413099 / 1208925819614629174706176,
    136691356527034862580397 / 75557863725914323419136,
    647948827575924003275327 / 302231454903657293676544,
    246207490162205283292969 / 151115727451828646838272,
    573639550907070031792317 / 302231454903657293676544,
    271285231707519238885857 / 151115727451828646838272,
    423385930930449448605371 / 302231454903657293676544]

/-- Each weighted row of block 3 uses every exact A11 source coefficient in that row. -/
theorem publishedCompensation_angular_row_sum_A11Block3 (i : Fin 30) :
    (∑ l : Fin 150,
      |publishedCompensationCoefficient 0 ⟨90 + i.val, by have := i.isLt; omega⟩ l| *
        (compensationAngularFrequencyNat 0 l : ℚ) ^ 2) =
          publishedCompensationAngularRowBlockA11_3 i := by
  have h : ∀ i : Fin 30, (∑ l : Fin 150,
      |publishedCompensationCoefficient 0 ⟨90 + i.val, by have := i.isLt; omega⟩ l| *
        (compensationAngularFrequencyNat 0 l : ℚ) ^ 2) =
          publishedCompensationAngularRowBlockA11_3 i := by
    cega [fast, batch := 1]
  exact h i

end NavierStokes.SpectralProfile
