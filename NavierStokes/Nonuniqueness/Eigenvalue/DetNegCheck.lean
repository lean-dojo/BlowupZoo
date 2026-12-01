/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Eigenvalue.DetNegData
public import NavierStokes.Nonuniqueness.Eigenvalue.AmplificationCheck
public import NavierStokes.Nonuniqueness.Eigenvalue.CoordinateField
public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossGram
public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossTotal
public import PDE.Numerics.Certificates.DeterminantSign

/-!
# The checks of the determinant certificate of the frozen odd fields

Checked by `cega [fast]`: the determinant check of `X₀` (`det_sign_check`: `f + p n ε < 1` with
`f = 2 · 10^-12`, `p = 4.211467`, `ε = 6.28 · 10^-4`, and `∏ U_ii < 0`) and the fit of `X₀` to the
centres `Lc = -512 velCrossCenterNum / 2^60` of the ball cross integrals over the range
`[ampKLo, ampKHi]` of the products of the dual weights with the radius
`εL = Ball.velCrossRadius` (`detFitOk_eq`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Eigenvalue

open CAS.Numerics

/-- The fit radius `ε` of the determinant check. -/
def detEps : ℚ := 157 / 250000

/-- The centres of the ball cross integrals `∫_{B(0,32)} ⟪Q ψ̄_i, F_j⟫`. -/
def detLc (i j : Fin 25) : ℚ :=
  -512 * ((Ball.velCrossCenterNum Ball.velCrossTotalLit i j : ℚ) / 2 ^ 60)

set_option maxHeartbeats 1000000 in
-- Dense 25 × 25 integer-matrix checks at about 150 bits exceed the default heartbeat limit.
/-- The determinant certificate. -/
theorem det_sign_check :
    detSignCheck detX0 detL detU detP 40 50 50 (1 / 500000000000) (4211467 / 1000000) detEps =
      true := by
  cega [fast]

/-- The fit of `X₀` over the range of the products of the dual weights. -/
theorem detFitOk_eq : ballFitOk detX0 40 detLc 1 Ball.velCrossRadius detEps = true := by
  cega [fast]

end NavierStokes.Nonuniqueness.Eigenvalue
