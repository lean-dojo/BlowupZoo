/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Compensation
public import NavierStokes.Nonuniqueness.Profile.PublishedCompensationData

/-!
# Exact published compensation inputs

The continuum compensation candidate takes all 270,000 exact dyadic coefficients
`publishedCompensationCoefficient` decoded from pinned `approx_Q.mat`. The six
represented entries have the source's exact trigonometric bases and radial cutoff.

## References

* T. Y. Hou, Y. Wang and C. Yang, numerical data and original computer-assisted proof,
  [HouGroup2026/3d-navier-stokes-nonuniqueness](https://github.com/HouGroup2026/3d-navier-stokes-nonuniqueness/tree/615ee6f3eca3abad7b5814fe9334bcd80bea0328),
  file `data/approx_Q.mat`.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

/-- The continuum compensation candidate from every stored frequency coefficient. -/
def publishedCompensation : CompensationCoefficients 300 150 where
  coefficient slot m l := (publishedCompensationCoefficient slot m l : ℝ)

end NavierStokes.SpectralProfile
