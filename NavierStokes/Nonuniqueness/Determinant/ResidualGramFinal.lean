/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualGramNodeRows

/-!
# The split of the final residual Gram error

The final parameters of a residual Gram enclosure are stored per pair `a ≤ b < 25` in the slot
`finalIdx a b` (`Shifted.ResidualCertificate`), and `residualGramErr_split` splits the error bound
into its diagonal and pair parts.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open MeasureTheory PDE.Analysis Finset FiniteRank ResidualRows
open scoped RealInnerProductSpace

/-- The slot of the pair `a ≤ b`. -/
def finalIdx (a b : ℕ) : ℕ := b * (b + 1) / 2 + a

/-- The residual Gram error is its `θ` part `thetaEta / 2 (G_a + G_b)` plus the error at
`G_a = G_b = 0`. -/
theorem residualGramErr_split (Ga Gb Ka Kb Da Db Pa Pb ex ey t t' : ℝ) :
    residualGramErr Ga Gb Ka Kb Da Db Pa Pb ex ey t t' =
      thetaEta / 2 * (Ga + Gb) + residualGramErr 0 0 Ka Kb Da Db Pa Pb ex ey t t' := by
  unfold residualGramErr; ring

end NavierStokes.Nonuniqueness.Determinant
