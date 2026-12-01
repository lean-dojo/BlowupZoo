/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.ApproximateEigenfunctions
public import NavierStokes.Nonuniqueness.Ball.EvenEigenvectorData
public import NavierStokes.Nonuniqueness.Ball.OddEigenvectorData
public import NavierStokes.Nonuniqueness.Ball.RootEnclosures

/-!
# The approximate eigenfunctions of the capture problem

The approximate eigenfunctions `ψ̄_j` of Section 6.3 of Hou, Wang and Yang are the combinations of
the divergence-free ball modes `besselBasis 32` at the exact roots with the eigenvectors of
`eig-besselbasis.mat`, scaled by `(4π)^(-1/2)`:

* `evenApproximateEigenfunction j = ∑ i, (4π)^(-1/2) V i j • besselBasis 32 k_i l_i (evenRoot i)`
  for the 19 even eigenvectors `V = evenEigenvectors`, with eigenvalue
  `evenEigenvalues j`;
* `oddApproximateEigenfunction j` likewise for the 25 odd eigenvectors `oddEigenvectors`
  over the 1260 odd coordinates, whose first function is the zero mode `e_z`.

The tables satisfy `Vᵀ B V = I` and `Vᵀ A V = Λ̄` up to rounding, for the Gram matrices
`A k l = ⟨b_k, Q b_l⟩` and `B` (energy `∫ ∇u : ∇v + η₂ u · v`) taken in Euclidean volume on
`B(0, 32)` divided by `4π`. The factor `eigenvectorNormalization = (4π)^(-1/2)` converts them to
Euclidean volume, in which every integral here is taken: the energy Gram matrix of the `ψ̄_j` in
Lebesgue measure on `B(0, 32)` is the identity and their compensation Gram matrix is `Λ̄`, up to
the same rounding. The combinations with the tables themselves have energy norm close to `√(4π)`.

Both are the combinations `evenBasisCombination (fun i ↦ (4π)^(-1/2) V i j) evenRoot` and
`oddBasisCombination (fun i ↦ (4π)^(-1/2) V i j) oddRoot` by definition, so every statement about
these combinations for a coefficient matrix applies to them. They commute with the rotations
about the axis; the even ones are even and the odd ones odd under the equatorial reflection.

The eigenpairs are computed on the divergence-free modes `besselBasis 32`: `assemble.py` and
`solve.py` in `Computation/BallEigenpairs` form `A` and `B` for the 1257 even and 1260 odd modes
with roots below `100` and solve the pencil; five quadrature rules agree to `1.3e-11` in the
leading eigenvalues. The solve keeps 19 even pairs (`λ_19 = 0.4486`, next `0.4349`) and the 25
odd pairs above the threshold `0.46` of Section 6.3 (next `0.4435`). `validate.py` checks the
stored words: `Vᵀ B V = I` and `Vᵀ A V = Λ` to `3e-14`, divergence of `ψ̄_j` below `4e-12`
relative, and the compensation Gram from Cartesian vectors equal to `Λ` to `1.3e-12`. These
checks are floating point; the certificates only use the stored numbers.

## Implementation notes

Section 6.3 keeps the eigenvalues at least `0.46`, which gives `19` modes for `U` and `24` for `v`.
Our pencil on `besselBasis 32` has `25` odd eigenvalues above `0.46`, and we keep them all, so the
odd capture uses one mode more than the paper's `v`; in the even sector we keep `19`, as the paper
does for `U`.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3).
  Section 6.3: the approximate eigenfunctions from the matrix problem of equation (6.6).
-/
@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open PDE.Fluid.Stokes.Ball PDE.CoordinateSystems Real

/-- The factor `(4π)^(-1/2)` between the eigenvector tables of `eig-besselbasis.mat`, normalized
in Euclidean volume divided by `4π`, and the coefficients of the approximate eigenfunctions,
normalized in Euclidean volume. -/
def eigenvectorNormalization : ℝ :=
  (√(4 * π))⁻¹

/-- The normalization factor is positive. -/
theorem eigenvectorNormalization_pos : 0 < eigenvectorNormalization := by
  unfold eigenvectorNormalization
  positivity

/-- The square of the normalization factor is `(4π)⁻¹`. -/
theorem eigenvectorNormalization_sq : eigenvectorNormalization ^ 2 = (4 * π)⁻¹ := by
  rw [eigenvectorNormalization, inv_pow, Real.sq_sqrt (by positivity)]

/-- The approximate even eigenfunction `ψ̄_j`: the combination of the even basis functions at
the exact roots with the even eigenvector `j` of `eig-besselbasis.mat` times `(4π)^(-1/2)`. -/
def evenApproximateEigenfunction (j : Fin 19) : ℝ^3 → ℝ^3 :=
  evenBasisCombination (fun i ↦ eigenvectorNormalization * evenEigenvectors i j)
    evenRoot

/-- The approximate odd eigenfunction `ψ̄_j`: the combination of the odd basis functions at the
exact roots, `e_z` first, with the odd eigenvector `j` of `eig-besselbasis.mat` times
`(4π)^(-1/2)`. -/
def oddApproximateEigenfunction (j : Fin 25) : ℝ^3 → ℝ^3 :=
  oddBasisCombination (fun i ↦ eigenvectorNormalization * oddEigenvectors i j) oddRoot

/-- An approximate even eigenfunction is the sum of the even basis functions at the exact roots
weighted by its eigenvector times `(4π)^(-1/2)`. -/
theorem evenApproximateEigenfunction_apply (j : Fin 19) (x : ℝ^3) :
    evenApproximateEigenfunction j x =
      ∑ i, (eigenvectorNormalization * evenEigenvectors i j) •
        evenBasisFunction i (evenRoot i) x :=
  rfl

end NavierStokes.Nonuniqueness.Ball
