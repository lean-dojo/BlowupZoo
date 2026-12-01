/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.Stokes.Ball.RootCertificate
public import NavierStokes.Nonuniqueness.Ball.RootEnclosureData

/-!
# The root certificate of one degree

`ballRootRowCheck l` runs the three finite checks of degree `l` on the tables of
`NavierStokes.Nonuniqueness.Ball.RootEnclosureData`: the zeros of `j_{l+1}` from those of `j_l`
(`chainCheck`), and for `l ≥ 1` the azimuthal and meridional roots of degree `l` (`azimuthalCheck`,
`meridionalCheck`). The modules `Rows*` prove it for the degrees `0, …, 99` with
`cega [fast, batch := 1]`, one degree per kernel declaration in the kernel profile.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open PDE.Fluid.Stokes.Ball

/-- The three root checks of degree `l`. -/
def ballRootRowCheck (l : ℕ) : Bool :=
  chainCheck l (besselZeroEnclosures l) (besselZeroEnclosures (l + 1)) &&
    (decide (l = 0) ||
      azimuthalCheck l (besselZeroEnclosures l) (azimuthalRootEnclosures l) &&
        meridionalCheck l (besselZeroEnclosures l) (meridionalRootEnclosures l))

end NavierStokes.Nonuniqueness.Ball
