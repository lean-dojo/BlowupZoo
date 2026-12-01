/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CandidateTrig
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Separable

/-!
# The candidate tables as combinations of separable products

Each table of a coefficient array is the combination `∑_{m, l} a m l • outer (ρ m) (τ l)` of
outer products of a single radial mode `ρ m` in `β` with an angular series `τ l` in `θ`
(`radialTable_eq_sum_outer` and its variants): the radial sines `sin ((2m+1) β)` (cosines for the
pressure) times the cosine series of the even Legendre polynomials, their polar sine series, the
swirl sines `sin ((2l+1) θ)` and the pressure cosines `cos (2lθ)`. The derivatives and quotients
of the operator tables act on one factor, so every factor table of the stationary residual is a
combination of the same form, which the residual certificate evaluates at the quadrature nodes
one variable at a time.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.CompactifiedTrig

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset

variable {M L : ℕ} {R : Type} [Field R]

/-- The radial mode `sin ((2m+1) β)` as a table in `β`. -/
def radialSineMode (m : ℕ) (hm : m < M + 1) : TrigPoly2 (2 * M + 1) 0 R :=
  monomial 1 0 ⟨2 * m + 1, by omega⟩ 0 1

/-- The radial mode `cos ((2m+1) β)` as a table in `β`. -/
def radialCosineMode (m : ℕ) (hm : m < M + 1) : TrigPoly2 (2 * M + 1) 0 R :=
  monomial 0 0 ⟨2 * m + 1, by omega⟩ 0 1

/-- The scalar angular series `∑_j conv l j cos (2jθ)` as a table in `θ`. -/
def scalarAngularTable (l : Fin L) : TrigPoly2 0 (2 * L) R :=
  ∑ j : Fin (L + 1), monomial 0 0 0 ⟨2 * j, by omega⟩ (evenAngularConversion L l j : R)

/-- The polar angular series `∑_j 2j conv l j sin (2jθ)` as a table in `θ`. -/
def polarAngularTable (l : Fin L) : TrigPoly2 0 (2 * L) R :=
  ∑ j : Fin (L + 1), monomial 0 1 0 ⟨2 * j, by omega⟩
    (2 * (j : R) * (evenAngularConversion L l j : R))

/-- The swirl angular mode `sin ((2l+1) θ)` as a table in `θ`. -/
def swirlAngularMode (l : Fin L) : TrigPoly2 0 (2 * L) R :=
  monomial 0 1 0 ⟨2 * l + 1, by omega⟩ 1

/-- The pressure angular mode `cos (2lθ)` as a table in `θ`. -/
def pressureAngularMode (l : Fin L) : TrigPoly2 0 (2 * L) R :=
  monomial 0 0 0 ⟨2 * l, by omega⟩ 1

/-- The radial table is the coefficient-weighted sum of outer products of radial sine modes and
scalar angular tables. -/
theorem radialTable_eq_sum_outer (a : Fin M → Fin L → R) :
    radialTable a = ∑ m : Fin M, ∑ l : Fin L,
      a m l • outer (radialSineMode m (by omega)) (scalarAngularTable l) := by
  unfold radialTable
  rw [sum_comm]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  rw [scalarAngularTable, outer_sum_right, TrigPoly2.smul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  ext i' j' k' l'
  simp only [coeff_smul, coeff_outer, monomial, radialSineMode]
  split_ifs <;> simp_all

/-- The polar table separates into radial sine modes and polar angular tables, including its extra
radial row. -/
theorem polarTable_eq_sum_outer (a : Fin (M + 1) → Fin L → R) :
    polarTable a = ∑ m : Fin (M + 1), ∑ l : Fin L,
      a m l • outer (radialSineMode m m.isLt) (polarAngularTable l) := by
  unfold polarTable
  rw [sum_comm]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  rw [polarAngularTable, outer_sum_right, TrigPoly2.smul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  ext i' j' k' l'
  simp only [coeff_smul, coeff_outer, monomial, radialSineMode]
  split_ifs <;> simp_all

/-- The swirl table separates into radial sine modes and swirl angular modes. -/
theorem swirlTable_eq_sum_outer (a : Fin M → Fin L → R) :
    swirlTable a = ∑ m : Fin M, ∑ l : Fin L,
      a m l • outer (radialSineMode m (by omega)) (swirlAngularMode l) := by
  unfold swirlTable
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  rw [monomial_eq_smul_outer]
  rfl

/-- The pressure table separates into radial cosine modes and pressure angular modes. -/
theorem pressureTable_eq_sum_outer (a : Fin M → Fin L → R) :
    pressureTable a = ∑ m : Fin M, ∑ l : Fin L,
      a m l • outer (radialCosineMode m (by omega)) (pressureAngularMode l) := by
  unfold pressureTable
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  rw [monomial_eq_smul_outer]
  rfl

end NavierStokes.SpectralProfile.CompactifiedTrig
