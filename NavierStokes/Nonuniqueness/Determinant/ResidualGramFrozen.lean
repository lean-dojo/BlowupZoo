/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualExactEval
public import NavierStokes.Nonuniqueness.Determinant.ResidualGramAssembly
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.FrozenOddFields

/-!
# The tables of the frozen odd fields

The frozen odd fields are `-(4π)^(-1/2)` times the stored ones, and so are their tables
(`frozenP`): the table field is linear in its table (`oddTableField_smul`). The residual Gram
enclosure of the frozen fields less these tables is `Shifted.Zero.frozenResidualGram_enclosure`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open MeasureTheory PDE.Analysis PDE.Analysis.TrigPoly2 Finset FiniteRank
open scoped RealInnerProductSpace

/-- The table of the frozen field `a`: `-(4π)^(-1/2)` times the stored table. -/
def frozenP (a : ℕ) (k : Fin 3) : ResTab :=
  (-Ball.eigenvectorNormalization) • storedP residualKernel a k

/-- The table field of a scaled table is the scaled table field. -/
theorem oddTableField_smul {Dβ Dθ : ℕ} (s c : ℝ) (p : Fin 3 → TrigPoly2 Dβ Dθ ℝ) :
    oddTableField s (fun k ↦ c • p k) = c • oddTableField s p := by
  funext x
  simp only [oddTableField, PDE.CoordinateSystems.Spherical.compactifiedFrameField,
    PDE.CoordinateSystems.Spherical.axisymmetricField,
    PDE.CoordinateSystems.Spherical.compactifiedProfile, Pi.smul_apply, eval_smul,
    Algebra.algebraMap_self, RingHom.id_apply]
  rw [← _root_.map_smul]
  congr 1
  funext k
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

end NavierStokes.Nonuniqueness.Determinant
