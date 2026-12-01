/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationBounds

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationBounds -- shake: keep

/-!
# Exact radial frequency moments through order five

Every proposed rational is checked against the existing certified absolute row
sums with `cega [fast]`. The checks replay only 300 rational terms per moment.
The proof chain retains all 270,000 original coefficients through the already
proved row-sum equalities. These absolute moments supply interpolation remainders;
they do not certify the smaller cancellation-sensitive published bounds of
derivative orders zero to three.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open scoped BigOperators

/-- Exact radial moments of orders zero through five for A11. -/
def publishedCompensationRadialMomentsA11 : Fin 6 → ℚ :=
  ![13779067876498286021543735685 / 1237940039285380274899124224,
    702441523978873915176744920965 / 4951760157141521099596496896,
    1653324549011326803984914548743 / 309485009821345068724781056,
    3027201499519165712365178986962817 / 4951760157141521099596496896,
    184112706735545113262514963599739627 / 1237940039285380274899124224,
    247374156152122254928772162079901608925 / 4951760157141521099596496896]

/-- Exact radial moments of orders zero through five for A12. -/
def publishedCompensationRadialMomentsA12 : Fin 6 → ℚ :=
  ![18769065156084439857689677861 / 2475880078570760549798248448,
    295614814127888154268348536605 / 4951760157141521099596496896,
    4619152005717069681178295032729 / 2475880078570760549798248448,
    990630595192435630167884420110229 / 4951760157141521099596496896,
    118277991069939814998405860223336685 / 2475880078570760549798248448,
    79399628512065966340012067947167706445 / 4951760157141521099596496896]

/-- Exact radial moments of orders zero through five for A13. -/
def publishedCompensationRadialMomentsA13 : Fin 6 → ℚ :=
  ![119847231191596643253166202089 / 79228162514264337593543950336,
    408989117900325876807338035953 / 19807040628566084398385987584,
    5393433066589970959083846785539 / 4951760157141521099596496896,
    6339277046435230712926127191755 / 38685626227668133590597632,
    24959448304285149124193137818886175 / 618970019642690137449562112,
    3975006173648125447208105643664111407 / 309485009821345068724781056]

/-- Exact radial moments of orders zero through five for A22. -/
def publishedCompensationRadialMomentsA22 : Fin 6 → ℚ :=
  ![94081582640725991224843545997 / 9903520314283042199192993792,
    998870613495480000143081932273 / 9903520314283042199192993792,
    45526844187558090727481141128085 / 9903520314283042199192993792,
    5683248285888333035266163708636569 / 9903520314283042199192993792,
    1321047518680129071430110184620822365 / 9903520314283042199192993792,
    417947166408542823348116256947583401473 / 9903520314283042199192993792]

/-- Exact radial moments of orders zero through five for A23. -/
def publishedCompensationRadialMomentsA23 : Fin 6 → ℚ :=
  ![92824292963229880287084642463 / 39614081257132168796771975168,
    449808522034879531280334430269 / 19807040628566084398385987584,
    8634352559142056121138831062627 / 9903520314283042199192993792,
    610942401186934230025350076806789 / 4951760157141521099596496896,
    78997789038562633002210106916533403 / 2475880078570760549798248448,
    13232840230793671442536509359543502669 / 1237940039285380274899124224]

/-- Exact radial moments of orders zero through five for A33. -/
def publishedCompensationRadialMomentsA33 : Fin 6 → ℚ :=
  ![99251629541107744432231135947 / 158456325028528675187087900672,
    80349606376433603122463175507 / 9903520314283042199192993792,
    35380655216559141549543934903 / 77371252455336267181195264,
    1579131076392762498369007293441 / 19342813113834066795298816,
    1757522409446103103768988930229019 / 77371252455336267181195264,
    299668393190845271318955168416141367 / 38685626227668133590597632]

/-- Exact radial frequency moments, indexed by derivative order and source entry. -/
def publishedCompensationRadialMoment (order slot : Fin 6) : ℚ :=
  ![publishedCompensationRadialMomentsA11, publishedCompensationRadialMomentsA12,
    publishedCompensationRadialMomentsA13, publishedCompensationRadialMomentsA22,
    publishedCompensationRadialMomentsA23, publishedCompensationRadialMomentsA33] slot order

private theorem radial_moments_0 : ∀ slot : Fin 6,
    (∑ m : Fin 300, publishedCompensationRowSum slot m *
      (compensationRadialFrequencyNat slot m : ℚ) ^ 0) =
        publishedCompensationRadialMoment 0 slot := by
  cega [fast, batch := 1]

private theorem radial_moments_1 : ∀ slot : Fin 6,
    (∑ m : Fin 300, publishedCompensationRowSum slot m *
      (compensationRadialFrequencyNat slot m : ℚ) ^ 1) =
        publishedCompensationRadialMoment 1 slot := by
  cega [fast, batch := 1]

private theorem radial_moments_2 : ∀ slot : Fin 6,
    (∑ m : Fin 300, publishedCompensationRowSum slot m *
      (compensationRadialFrequencyNat slot m : ℚ) ^ 2) =
        publishedCompensationRadialMoment 2 slot := by
  cega [fast, batch := 1]

private theorem radial_moments_3 : ∀ slot : Fin 6,
    (∑ m : Fin 300, publishedCompensationRowSum slot m *
      (compensationRadialFrequencyNat slot m : ℚ) ^ 3) =
        publishedCompensationRadialMoment 3 slot := by
  cega [fast, batch := 1]

private theorem radial_moments_4 : ∀ slot : Fin 6,
    (∑ m : Fin 300, publishedCompensationRowSum slot m *
      (compensationRadialFrequencyNat slot m : ℚ) ^ 4) =
        publishedCompensationRadialMoment 4 slot := by
  cega [fast, batch := 1]

private theorem radial_moments_5 : ∀ slot : Fin 6,
    (∑ m : Fin 300, publishedCompensationRowSum slot m *
      (compensationRadialFrequencyNat slot m : ℚ) ^ 5) =
        publishedCompensationRadialMoment 5 slot := by
  cega [fast, batch := 1]

/-- All 36 moments equal the weighted sums of the actual certified source rows. -/
theorem publishedCompensation_radial_moment_eq (order slot : Fin 6) :
    (∑ m : Fin 300, publishedCompensationRowSum slot m *
      (compensationRadialFrequencyNat slot m : ℚ) ^ order.val) =
        publishedCompensationRadialMoment order slot := by
  fin_cases order
  · exact radial_moments_0 slot
  · exact radial_moments_1 slot
  · exact radial_moments_2 slot
  · exact radial_moments_3 slot
  · exact radial_moments_4 slot
  · exact radial_moments_5 slot

end NavierStokes.SpectralProfile
