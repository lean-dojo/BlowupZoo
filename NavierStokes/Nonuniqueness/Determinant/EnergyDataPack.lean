/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.EnergyBounds

/-!
# Integer c-forms and polar stencils

The integer forms of the sources of the energy data at the common precision `2^37`: the c-form
`cFormInt` and the polar stencil `stencilInt` of a column of numerators are `2^37` times the real
c-form `cFormOf` and polar stencil `polarStencil` of the column they encode (`cFormInt_eq`,
`stencilInt_eq`). The data entries of a family of fields are built from them in
`NavierStokes.Nonuniqueness.Eigenvalue.Shifted.EnergyData`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open FiniteRank CAS.Numerics Finset

/-- The integer `cFormOf`. -/
def cFormInt (l : ℕ) (x : ℕ → ℤ) (m : ℕ) : ℤ :=
  if l = 0 then x m else x m - if 0 < m then x (m - 1) else 0

/-- The integer `polarStencil` on the `301` stencil rows. -/
def stencilInt (l : ℕ) (x : ℕ → ℤ) (k : ℕ) : ℤ :=
  if k < 301 then
    (if l = 0 then 3 else 4) * x k + ((k : ℤ) - 1 + if l = 0 then 1 else 2) *
      (if 0 < k then x (k - 1) else 0) - ((k : ℤ) + 1) * x (k + 1)
  else 0

/-- The integer c-form is `2^37` times the c-form of the column. -/
theorem cFormInt_eq {N : ℕ} (l : ℕ) (x : ℕ → ℤ) (col : Fin N → ℝ)
    (hx : ∀ m, (x m : ℝ) = 2 ^ 37 * extCol col m) (m : ℕ) :
    (cFormInt l x m : ℝ) = 2 ^ 37 * cFormOf l col m := by
  unfold cFormInt cFormOf predCol
  split_ifs <;> push_cast <;> simp only [hx] <;> ring

/-- The integer polar stencil is `2^37` times the polar stencil of the column. -/
theorem stencilInt_eq (l : ℕ) (x : ℕ → ℤ) (col : Fin 300 → ℝ)
    (hx : ∀ m, (x m : ℝ) = 2 ^ 37 * extCol col m) (k : ℕ) :
    (stencilInt l x k : ℝ) =
      2 ^ 37 * extCol (fun k : Fin 301 ↦ polarStencil l col k) k := by
  unfold stencilInt
  by_cases hk : k < 301
  · rw [ite_eq_left hk, extCol, dite_eq_left hk, polarStencil, predCol]
    split_ifs <;> push_cast <;> simp only [hx] <;> ring
  · rw [ite_eq_right hk, extCol, dite_eq_right hk, Int.cast_zero, mul_zero]

end NavierStokes.Nonuniqueness.Determinant
