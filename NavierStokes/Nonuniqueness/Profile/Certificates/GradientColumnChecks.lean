/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Certificates.GradientRadialColumns0
public import NavierStokes.Nonuniqueness.Profile.Certificates.GradientRadialColumns1
public import NavierStokes.Nonuniqueness.Profile.Certificates.GradientRadialColumns2
public import NavierStokes.Nonuniqueness.Profile.Certificates.GradientRadialColumns3
public import NavierStokes.Nonuniqueness.Profile.Certificates.GradientRadialColumns4
public import NavierStokes.Nonuniqueness.Profile.Certificates.GradientRadialColumns5
public import NavierStokes.Nonuniqueness.Profile.Certificates.GradientRadialColumns6
public import NavierStokes.Nonuniqueness.Profile.Certificates.GradientRadialColumns7
public import NavierStokes.Nonuniqueness.Profile.Certificates.GradientRadialColumns8
public import NavierStokes.Nonuniqueness.Profile.Certificates.GradientRadialColumns9
public import NavierStokes.Nonuniqueness.Profile.Certificates.GradientRadialColumns10
public import NavierStokes.Nonuniqueness.Profile.Certificates.GradientRadialColumns11
public import NavierStokes.Nonuniqueness.Profile.Certificates.GradientRadialColumns12
public import NavierStokes.Nonuniqueness.Profile.Certificates.GradientRadialColumns13
public import NavierStokes.Nonuniqueness.Profile.Certificates.GradientRadialColumns14
public import NavierStokes.Nonuniqueness.Profile.Certificates.GradientRadialColumns15
public import NavierStokes.Nonuniqueness.Profile.Certificates.GradientSwirlColumns0
public import NavierStokes.Nonuniqueness.Profile.Certificates.GradientSwirlColumns1
public import NavierStokes.Nonuniqueness.Profile.Certificates.GradientSwirlColumns2
public import NavierStokes.Nonuniqueness.Profile.Certificates.GradientSwirlColumns3
public import NavierStokes.Nonuniqueness.Profile.Certificates.GradientSwirlColumns4
public import NavierStokes.Nonuniqueness.Profile.Certificates.GradientSwirlColumns5
public import NavierStokes.Nonuniqueness.Profile.Certificates.GradientSwirlColumns6

/-!
# The gradient column checks of all output columns

Every radial output column `j ≤ 150` and every swirl output column `l < 150` passes its check
(`gradientRadialColumnCheck_all`, `gradientSwirlColumnCheck_all`), joined from the shard
modules.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

/-- All `151` radial output columns have their stored integer moments equal to
`∑ i < 1203, |cell(e,c,i)| i^a`, for all `a < 3` and `5` entries.
The entries are `(0,0), (1,0), (0,1), (1,1), (2,2)`, with angular frequency
`2c`; the stored sums use signed `1200`-bit slots. -/
theorem gradientRadialColumnCheck_all {c : ℕ} (hc : c < 151) :
    gradientRadialColumnCheck c = true := by
  by_cases h0 : c < 8
  · exact gradientRadialColumnCheck_0 (by omega) h0
  by_cases h1 : c < 16
  · exact gradientRadialColumnCheck_1 (by omega) h1
  by_cases h2 : c < 24
  · exact gradientRadialColumnCheck_2 (by omega) h2
  by_cases h3 : c < 33
  · exact gradientRadialColumnCheck_3 (by omega) h3
  by_cases h4 : c < 42
  · exact gradientRadialColumnCheck_4 (by omega) h4
  by_cases h5 : c < 51
  · exact gradientRadialColumnCheck_5 (by omega) h5
  by_cases h6 : c < 60
  · exact gradientRadialColumnCheck_6 (by omega) h6
  by_cases h7 : c < 69
  · exact gradientRadialColumnCheck_7 (by omega) h7
  by_cases h8 : c < 78
  · exact gradientRadialColumnCheck_8 (by omega) h8
  by_cases h9 : c < 88
  · exact gradientRadialColumnCheck_9 (by omega) h9
  by_cases h10 : c < 98
  · exact gradientRadialColumnCheck_10 (by omega) h10
  by_cases h11 : c < 108
  · exact gradientRadialColumnCheck_11 (by omega) h11
  by_cases h12 : c < 118
  · exact gradientRadialColumnCheck_12 (by omega) h12
  by_cases h13 : c < 129
  · exact gradientRadialColumnCheck_13 (by omega) h13
  by_cases h14 : c < 140
  · exact gradientRadialColumnCheck_14 (by omega) h14
  exact gradientRadialColumnCheck_15 (by omega) (by omega)

/-- All `150` swirl output columns have their stored integer moments equal to
`∑ i < 1203, |cell(e,c,i)| i^a`, for all `a < 3` and `3` entries.
The entries are `(2,0), (0,2), (1,2)`, with angular frequency
`2c + 1`; the stored sums use signed `1200`-bit slots. -/
theorem gradientSwirlColumnCheck_all {c : ℕ} (hc : c < 150) :
    gradientSwirlColumnCheck c = true := by
  by_cases h0 : c < 23
  · exact gradientSwirlColumnCheck_0 (by omega) h0
  by_cases h1 : c < 46
  · exact gradientSwirlColumnCheck_1 (by omega) h1
  by_cases h2 : c < 69
  · exact gradientSwirlColumnCheck_2 (by omega) h2
  by_cases h3 : c < 92
  · exact gradientSwirlColumnCheck_3 (by omega) h3
  by_cases h4 : c < 115
  · exact gradientSwirlColumnCheck_4 (by omega) h4
  by_cases h5 : c < 138
  · exact gradientSwirlColumnCheck_5 (by omega) h5
  exact gradientSwirlColumnCheck_6 (by omega) (by omega)

end NavierStokes.SpectralProfile
