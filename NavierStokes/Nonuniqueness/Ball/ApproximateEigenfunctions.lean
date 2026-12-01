/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.ModeIndex
public import PDE.Fluid.Stokes.Ball.Normalization

/-!
# Combinations of the ball basis functions

Coordinate `i` of the even class is the function `besselBasis 32 k l α` of the family `k` and
degree `l` of `evenMode i`, at a root `α` of its boundary equation near the stored root
`storedRoot (evenMode i)`, and likewise for the odd class. For coefficients `c` and roots `α`,
`evenBasisCombination c α` and `oddBasisCombination c α` are the sums `∑ i, c i • besselBasis 32
k_i l_i (α i)`. The approximate eigenfunctions `ψ̄_j` of the capture problem are the combinations
whose coefficients are the eigenvectors of the pencil `⟨ψ, Q ψ_n⟩ = λ_n ⟨ψ, ψ_n⟩_E` on these
divergence-free functions. `Eigenfunctions` takes as coefficients the eigenvectors of this
pencil computed on `besselBasis 32`.

Every basis function commutes with the rotations about the axis. The even basis functions at
nonzero roots are even under the equatorial reflection `σ`, and the odd ones are odd at every
root, so the even combinations `f` satisfy `f(σ x) = σ f(x)` and the odd ones
`f(σ x) = -σ f(x)`. The first odd basis function at the root `0` is the zero mode `e_z`
(`oddBasisFunction_zero`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open PDE.Fluid.Stokes.Ball PDE.CoordinateSystems

/-- The function `besselBasis 32` of the family and degree of the even coordinate `i`, at the
root `α`. -/
def evenBasisFunction (i : Fin 1257) (α : ℝ) : ℝ^3 → ℝ^3 :=
  besselBasis 32 (evenMode i).kind (evenMode i).degree α

/-- The function `besselBasis 32` of the family and degree of the odd coordinate `i`, at the
root `α`. -/
def oddBasisFunction (i : Fin 1260) (α : ℝ) : ℝ^3 → ℝ^3 :=
  besselBasis 32 (oddMode i).kind (oddMode i).degree α

/-- The combination `∑ i, c i • besselBasis 32 k_i l_i (α i)` of the even basis functions with
coefficients `c`, at the roots `α i` of the even coordinates. -/
def evenBasisCombination (c α : Fin 1257 → ℝ) (x : ℝ^3) : ℝ^3 :=
  ∑ i, c i • evenBasisFunction i (α i) x

/-- The combination `∑ i, c i • besselBasis 32 k_i l_i (α i)` of the odd basis functions with
coefficients `c`, at the roots `α i` of the odd coordinates. -/
def oddBasisCombination (c α : Fin 1260 → ℝ) (x : ℝ^3) : ℝ^3 :=
  ∑ i, c i • oddBasisFunction i (α i) x

/-- The first odd basis function at the zero root is the zero mode `e_z`. -/
theorem oddBasisFunction_zero : oddBasisFunction 0 0 = zeroMode := by
  rw [oddBasisFunction, oddMode_zero]
  exact besselBasis_meridional_zero 32 1

/-- At a nonzero root the even basis functions are even under the equatorial reflection. -/
theorem evenBasisFunction_equatorialReflection (i : Fin 1257) {α : ℝ} (hα : α ≠ 0)
    (x : ℝ^3) :
    evenBasisFunction i α (equatorialReflection x) =
      equatorialReflection (evenBasisFunction i α x) := by
  rw [evenBasisFunction, besselBasis_equatorialReflection _ _ _ (Or.inr hα),
    modeParity_evenMode, one_smul]

/-- The odd basis functions are odd under the equatorial reflection at every root. -/
theorem oddBasisFunction_equatorialReflection (i : Fin 1260) (α : ℝ) (x : ℝ^3) :
    oddBasisFunction i α (equatorialReflection x) =
      -equatorialReflection (oddBasisFunction i α x) := by
  by_cases h : (oddMode i).kind = .azimuthal ∨ α ≠ 0
  · rw [oddBasisFunction, besselBasis_equatorialReflection _ _ _ h, modeParity_oddMode,
      neg_one_smul]
  · rw [not_or, not_not] at h
    obtain ⟨hk, rfl⟩ := h
    have hk' : (oddMode i).kind = .meridional := by
      cases hc : (oddMode i).kind
      · rfl
      · exact absurd hc hk
    rw [oddBasisFunction, hk', besselBasis_meridional_zero, zeroMode_equatorialReflection]

end NavierStokes.Nonuniqueness.Ball
