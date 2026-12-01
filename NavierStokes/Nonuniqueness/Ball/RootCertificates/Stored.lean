/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.ModeIndex
public import NavierStokes.Nonuniqueness.Ball.RootEnclosureData
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.ModeIndex
public meta import NavierStokes.Nonuniqueness.Ball.RootEnclosureData

/-!
# The stored roots lie in the root enclosures

The root enclosures of `NavierStokes.Nonuniqueness.Ball.RootEnclosureData` are built around the
stored roots of `bessel_zeros.mat`. `storedRootCheck k l` checks for every degree `l ≤ 99` that the
enclosure list of the family `k` has one entry per stored root (the zero root of `e_z` apart) and
that each stored root lies in its interval, of width `33 / 2 ^ 40`.

## References

* T. Y. Hou, Y. Wang and C. Yang, numerical data and original computer-assisted proof,
  [HouGroup2026/3d-navier-stokes-nonuniqueness](https://github.com/HouGroup2026/3d-navier-stokes-nonuniqueness/tree/615ee6f3eca3abad7b5814fe9334bcd80bea0328),
  file `data/bessel_zeros.mat`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open PDE.Fluid.Stokes.Ball

/-- The enclosures of the family `k` and degree `l`. -/
def rootEnclosureList : ModeKind → ℕ → List (ℕ × ℕ)
  | .meridional, l => meridionalRootEnclosures l
  | .azimuthal, l => azimuthalRootEnclosures l

/-- The number of stored roots of a family and degree without an enclosure: one for the zero
root of `e_z` (meridional, degree one), zero otherwise. -/
def unenclosedCount (k : ModeKind) (l : ℕ) : ℕ := if k = .meridional ∧ l = 1 then 1 else 0

/-- The stored roots of the family `k` and degree `l` lie in their enclosures: entry `i` of the
list, of width `33 / 2 ^ 40`, encloses the stored root of column `i + unenclosedCount k l`. -/
def storedRootCheck (k : ModeKind) (l : ℕ) : Bool :=
  decide ((rootEnclosureList k l).length + unenclosedCount k l = rootCount k l) &&
    (List.range (rootEnclosureList k l).length).all fun i ↦
      decide (((rootEnclosureList k l).getD i (0, 0)).2 =
        ((rootEnclosureList k l).getD i (0, 0)).1 + 33) &&
      decide ((((rootEnclosureList k l).getD i (0, 0)).1 : ℚ) / 2 ^ 40 <
          storedRoot ⟨k, l, i + unenclosedCount k l⟩ ∧
        storedRoot ⟨k, l, i + unenclosedCount k l⟩ <
          (((rootEnclosureList k l).getD i (0, 0)).2 : ℚ) / 2 ^ 40)

/-- The meridional stored roots of the degrees `0, …, 99` lie in their enclosures. -/
theorem storedRootCheck_meridional : ∀ i : Fin 100, storedRootCheck .meridional i = true := by
  cega [fast, batch := 10]

/-- The azimuthal stored roots of the degrees `0, …, 99` lie in their enclosures. -/
theorem storedRootCheck_azimuthal : ∀ i : Fin 100, storedRootCheck .azimuthal i = true := by
  cega [fast, batch := 10]

end NavierStokes.Nonuniqueness.Ball
