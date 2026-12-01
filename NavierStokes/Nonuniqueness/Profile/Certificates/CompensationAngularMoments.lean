/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA11
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA12
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA13
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA22
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA23
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA33
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRadialMoments

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA11 -- shake: keep
meta import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA12 -- shake: keep
meta import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA13 -- shake: keep
meta import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA22 -- shake: keep
meta import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA23 -- shake: keep
meta import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA33 -- shake: keep

/-!
# Exact mixed angular second moments for radial orders zero through three

The 24 exact rational budgets sum the certified angular second-moment rows
with each radial frequency power, checked with `cega [fast]`. Every original
coefficient is retained. These moments control interpolation errors, rather
than the tight published derivative bounds that depend on cancellation between
signed modes.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open scoped BigOperators

/-- Exact angular second-frequency moment for each source coefficient row. -/
def publishedCompensationAngularRowSum (slot : Fin 6) (m : Fin 300) : ℚ :=
  ![publishedCompensationAngularRowSumA11 m, publishedCompensationAngularRowSumA12 m,
    publishedCompensationAngularRowSumA13 m, publishedCompensationAngularRowSumA22 m,
    publishedCompensationAngularRowSumA23 m, publishedCompensationAngularRowSumA33 m] slot

/-- The row moments contain all 150 angular coefficients with their actual frequencies. -/
theorem publishedCompensation_angular_row_sum (slot : Fin 6) (m : Fin 300) :
    (∑ l : Fin 150, |publishedCompensationCoefficient slot m l| *
      (compensationAngularFrequencyNat slot l : ℚ) ^ 2) =
        publishedCompensationAngularRowSum slot m := by
  fin_cases slot
  · exact publishedCompensation_angular_row_sum_A11 m
  · exact publishedCompensation_angular_row_sum_A12 m
  · exact publishedCompensation_angular_row_sum_A13 m
  · exact publishedCompensation_angular_row_sum_A22 m
  · exact publishedCompensation_angular_row_sum_A23 m
  · exact publishedCompensation_angular_row_sum_A33 m

/-- Mixed angular second moments at radial orders zero to three for A11. -/
def publishedCompensationAngularMomentsA11 : Fin 4 → ℚ :=
  ![12953534644698559633258757571465 / 1237940039285380274899124224,
    374611217578557007008911819238093 / 1237940039285380274899124224,
    34592714404664943610698607910313185 / 1237940039285380274899124224,
    6094601870711388317621934120079311045 / 1237940039285380274899124224]

/-- Mixed angular second moments at radial orders zero to three for A12. -/
def publishedCompensationAngularMomentsA12 : Fin 4 → ℚ :=
  ![2776917630599983543009818016659 / 618970019642690137449562112,
    129291240823665946716319802459113 / 1237940039285380274899124224,
    5897543014661380384575898110641911 / 618970019642690137449562112,
    2122266125171532383867918644843641793 / 1237940039285380274899124224]

/-- Mixed angular second moments at radial orders zero to three for A13. -/
def publishedCompensationAngularMomentsA13 : Fin 4 → ℚ :=
  ![142897960421021114229539595636721 / 79228162514264337593543950336,
    1336535488562389126717737833395801 / 19807040628566084398385987584,
    43502935019326763395629681666455723 / 4951760157141521099596496896,
    280650287034510763237390027196675627 / 154742504910672534362390528]

/-- Mixed angular second moments at radial orders zero to three for A22. -/
def publishedCompensationAngularMomentsA22 : Fin 4 → ℚ :=
  ![20412058428966126586898550393701 / 2475880078570760549798248448,
    709495172899770554387663177733441 / 2475880078570760549798248448,
    80159931231180682241145726335489549 / 2475880078570760549798248448,
    16179261088996227663383181073932261129 / 2475880078570760549798248448]

/-- Mixed angular second moments at radial orders zero to three for A23. -/
def publishedCompensationAngularMomentsA23 : Fin 4 → ℚ :=
  ![966447328549228797917427387073 / 618970019642690137449562112,
    27266217211203739397167562120231 / 618970019642690137449562112,
    194922922645194258984223404459541 / 38685626227668133590597632,
    84998577140630860400348718893899633 / 77371252455336267181195264]

/-- Mixed angular second moments at radial orders zero to three for A33. -/
def publishedCompensationAngularMomentsA33 : Fin 4 → ℚ :=
  ![218964715107310966776792024833 / 309485009821345068724781056,
    15901014690249411936317082312483 / 618970019642690137449562112,
    1201542318203288547617435185753675 / 309485009821345068724781056,
    144224238390387517493199306578504961 / 154742504910672534362390528]

/-- Exact angular second moments, indexed by radial derivative order and source entry. -/
def publishedCompensationAngularMoment (order : Fin 4) (slot : Fin 6) : ℚ :=
  ![publishedCompensationAngularMomentsA11, publishedCompensationAngularMomentsA12,
    publishedCompensationAngularMomentsA13, publishedCompensationAngularMomentsA22,
    publishedCompensationAngularMomentsA23, publishedCompensationAngularMomentsA33] slot order

private theorem angular_moments_0 : ∀ slot : Fin 6,
    (∑ m : Fin 300, publishedCompensationAngularRowSum slot m *
      (compensationRadialFrequencyNat slot m : ℚ) ^ 0) =
        publishedCompensationAngularMoment 0 slot := by
  cega [fast, batch := 1]

private theorem angular_moments_1 : ∀ slot : Fin 6,
    (∑ m : Fin 300, publishedCompensationAngularRowSum slot m *
      (compensationRadialFrequencyNat slot m : ℚ) ^ 1) =
        publishedCompensationAngularMoment 1 slot := by
  cega [fast, batch := 1]

private theorem angular_moments_2 : ∀ slot : Fin 6,
    (∑ m : Fin 300, publishedCompensationAngularRowSum slot m *
      (compensationRadialFrequencyNat slot m : ℚ) ^ 2) =
        publishedCompensationAngularMoment 2 slot := by
  cega [fast, batch := 1]

private theorem angular_moments_3 : ∀ slot : Fin 6,
    (∑ m : Fin 300, publishedCompensationAngularRowSum slot m *
      (compensationRadialFrequencyNat slot m : ℚ) ^ 3) =
        publishedCompensationAngularMoment 3 slot := by
  cega [fast, batch := 1]

/-- All 24 mixed moments equal the weighted sums of the exact angular row moments. -/
theorem publishedCompensation_angular_moment_eq (order : Fin 4) (slot : Fin 6) :
    (∑ m : Fin 300, publishedCompensationAngularRowSum slot m *
      (compensationRadialFrequencyNat slot m : ℚ) ^ order.val) =
        publishedCompensationAngularMoment order slot := by
  fin_cases order
  · exact angular_moments_0 slot
  · exact angular_moments_1 slot
  · exact angular_moments_2 slot
  · exact angular_moments_3 slot

end NavierStokes.SpectralProfile
