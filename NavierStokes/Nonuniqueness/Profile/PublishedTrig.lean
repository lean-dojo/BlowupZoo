/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.ResidualTrig
public import NavierStokes.Nonuniqueness.Profile.GradientTrig
public import NavierStokes.Nonuniqueness.Profile.FrozenCandidate

/-!
# Rational tables of the refined candidate

The refined arrays are rational (decoded binary64 words), so the velocity tables of the refined
candidate are the images under `Rat.castHom ℝ` of the rational tables `refinedVelocityTable`
(radial, overwritten polar, swirl) built from the same arrays by the field-generic constructors
(`refinedCandidate_velocityTrig`). Since the gradient tables commute with ring homomorphisms, the
gradient tables of the refined candidate are the images of the rational tables
`CompactifiedTrig.gradient 22` of these data (`refinedCandidate_gradientTrig`), and the frozen
candidate, which is the refined one, inherits them (`frozenCandidate_gradientTrig`). Certificates
therefore work with exact rational coefficients and evaluate through `TrigPoly2.eval_map`.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open PDE.Analysis PDE.Analysis.TrigPoly2 CompactifiedTrig

/-- The rational velocity tables of the refined arrays: radial, overwritten polar, swirl. -/
def refinedVelocityTable : Fin 3 → TrigPoly2 (2 * 1200 + 1) (2 * 150) ℚ :=
  ![radialTable (publishedCoefficient refinedRadialWords),
    polarTable (polarOverwrite (publishedCoefficient refinedRadialWords)),
    swirlTable (publishedCoefficient refinedSwirlWords)]

/-- The refined candidate velocity tables are exactly the published rational tables mapped to ℝ. -/
theorem refinedCandidate_velocityTrig (c : Fin 3) :
    refinedCandidate.velocityTrig c = (refinedVelocityTable c).map (Rat.castHom ℝ) := by
  fin_cases c
  · simp only [Fin.zero_eta, CandidateCoefficients.velocityTrig, refinedVelocityTable,
      Matrix.cons_val_zero, CandidateCoefficients.radialTrig, map_radialTable, Rat.coe_castHom]
    rfl
  · simp only [Fin.mk_one, CandidateCoefficients.velocityTrig, refinedVelocityTable,
      Matrix.cons_val_one, Matrix.cons_val_zero, CandidateCoefficients.polarTrig,
      CandidateCoefficients.overwrittenPolar_eq, map_polarTable, map_polarOverwrite,
      Rat.coe_castHom]
    rfl
  · simp only [Fin.reduceFinMk, CandidateCoefficients.velocityTrig, refinedVelocityTable,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, CandidateCoefficients.swirlTrig,
      map_swirlTable, Rat.coe_castHom]
    rfl

/-- The gradient tables of the refined candidate are the images of rational tables. -/
theorem refinedCandidate_gradientTrig (i j : Fin 3) :
    refinedCandidate.gradientTrig i j =
      (CompactifiedTrig.gradient (22 : ℚ) refinedVelocityTable i j :
        TrigPoly2 (2 * 1200 + 4) (2 * 150 + 4) ℚ).map (Rat.castHom ℝ) := by
  rw [CompactifiedTrig.map_gradient, CandidateCoefficients.gradientTrig, refinedCandidate_scale,
    show (fun c ↦ (refinedVelocityTable c).map (Rat.castHom ℝ)) = refinedCandidate.velocityTrig
      from funext fun c ↦ (refinedCandidate_velocityTrig c).symm, map_ofNat]

open Nonuniqueness in
/-- The gradient tables of the frozen candidate are the images of rational tables. -/
theorem frozenCandidate_gradientTrig (i j : Fin 3) :
    frozenCandidate.gradientTrig i j =
      (CompactifiedTrig.gradient (22 : ℚ) refinedVelocityTable i j :
        TrigPoly2 (2 * 1200 + 4) (2 * 150 + 4) ℚ).map (Rat.castHom ℝ) := by
  rw [frozenCandidate_eq]
  exact refinedCandidate_gradientTrig i j

end NavierStokes.SpectralProfile
