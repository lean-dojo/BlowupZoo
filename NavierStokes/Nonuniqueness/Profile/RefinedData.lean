/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.PublishedData
public import NavierStokes.Nonuniqueness.Profile.RefinedDataPolar
public import NavierStokes.Nonuniqueness.Profile.RefinedDataPressure
public import NavierStokes.Nonuniqueness.Profile.RefinedDataRadial
public import NavierStokes.Nonuniqueness.Profile.RefinedDataSwirl

/-!
# The refined stationary candidate

The refined candidate has `1200` radial and `150` angular modes at scale `22`, in the boundary
set and mode families of the published one. Its coefficients come from one Gauss–Newton
least-squares step started from the published coefficients padded to this shape; the binary64
words are stored in `Computation/RefinedProfile/Data` with their provenance and are decoded here
exactly, by `publishedCoefficient`, as for the published candidate. The polar velocity is
reconstructed from the radial words by the exact polar overwrite.

The generic results for coefficient candidates give the same structure as for the published
candidate: an exactly solenoidal, continuous and distributionally divergence-free Cartesian
field. Bounds on the residual, the gradient and the compensation of this candidate are separate
certificates.

`Computation/RefinedProfile/refine-profile.py` computes the step in floating point: it minimizes
the residual linearized at the published candidate over the exactly divergence-free coefficients
with the quadrature that is exact for the squared residual (`2407 × 613` nodes). With 300, 400,
550, 800 and 1200 radial modes the residual energy falls 1.52, 6.37, 31.2, 202 and 1532 times
below the published one, roughly like `M^(-5)`, which is why the stored candidate has 1200 modes.
Its Euclidean residual norm is `1.2768e-6` (published `4.9975e-5`); a rule with 19264 nodes in
`β`, which needs no parity, gives the same value in double-double. The largest coefficient change
of the step is about `2.25e-7`, the angular datum moves by at most `2.14e-7`, and `λ_min` of
`Q + sym ∇Ū` by about `1.2e-7` (`-0.19009` inside radius 32, `-0.17244` outside, against
`-0.199`). None of these numbers is used by the proofs. From `Computation/RefinedProfile`, with
`DATA` the data directory of the source repository and `OUT` an output directory, these commands
reproduce the words (34 minutes and 17 GB for the first):

    python3 -I refine-profile.py --data DATA --out OUT --stage newton --M 1200 --L 150 \
        --maxiter 70 --tag=-1200x150
    python3 -I refine-profile.py --data DATA --out OUT --stage evaluate \
        --candidate OUT/candidate-1200x150.npz --dd --quarter 19264 --tag=-1200x150
    python3 -I refine-profile.py --data DATA --out OUT --stage export \
        --candidate OUT/candidate-1200x150.npz --evaluation OUT/evaluate-1200x150.json \
        --words-dir Data --tag=-1200x150

The same script's stages `compensation`, `eigen`, `even-check` and `moments`, run with
`--candidate Data`, check the stored candidate; `Computation/Closure/freeze-parameters.py` reads
the compensation record `results/compensation-1200x150.json`.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- The exact continuum candidate built from the four refined input arrays. -/
def refinedCandidate : CandidateCoefficients 1200 150 where
  scale := 22
  radial m l := publishedCoefficient refinedRadialWords m l
  storedPolar m l := publishedCoefficient refinedPolarWords m l
  swirl m l := publishedCoefficient refinedSwirlWords m l
  pressure m l := publishedCoefficient refinedPressureWords m l

/-- The refined candidate has the source compactification scale `22`. -/
theorem refinedCandidate_scale : refinedCandidate.scale = 22 := rfl

end NavierStokes.SpectralProfile
