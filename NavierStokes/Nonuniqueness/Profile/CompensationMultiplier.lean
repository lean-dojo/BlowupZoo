/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CartesianCompensation
public import PDE.Spaces.Sobolev.Calculus.Product.MatrixPairing

/-!
# Compensation coefficients for the weak similarity form

The Cartesian entries of the spectral compensation define actual `L∞`
multipliers on every domain. Their representatives agree almost everywhere
with the reconstructed operator entries. This supplies the coefficient type
of the weak similarity form, without assuming the numerical coercivity bound.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open SobolevSpace SobolevSpace.GraphSpace MeasureTheory
open scoped ENNReal RealInnerProductSpace BigOperators

/-- Every Cartesian entry remains `L∞` after restricting Lebesgue measure to a domain. -/
theorem CompensationCoefficients.memLp_top_cartesianEntry_domain {M L : ℕ}
    (Q : CompensationCoefficients M L) (Ω : Set (ℝ^3)) (i j : Fin 3) :
    MemLp (Q.cartesianEntry i j) ∞ (domainMeasure 3 Ω) :=
  MemLp.mono_measure Measure.restrict_le_self (Q.memLp_cartesianEntry ∞ i j)

/-- The actual compensation coefficient in the weak similarity operator. -/
def CompensationCoefficients.cartesianMultiplier {M L : ℕ}
    (Q : CompensationCoefficients M L) (Ω : Set (ℝ^3)) (i j : Fin 3) : DerivLp 3 ∞ Ω :=
  (Q.memLp_top_cartesianEntry_domain Ω i j).toLp (Q.cartesianEntry i j)

/-- The completed multiplier retains the exact continuum entry almost everywhere. -/
theorem CompensationCoefficients.cartesianMultiplier_ae {M L : ℕ}
    (Q : CompensationCoefficients M L) (Ω : Set (ℝ^3)) (i j : Fin 3) :
    (Q.cartesianMultiplier Ω i j : ℝ^3 → ℝ) =ᵐ[domainMeasure 3 Ω] Q.cartesianEntry i j :=
  (Q.memLp_top_cartesianEntry_domain Ω i j).coeFn_toLp

/-- The Cartesian operator pairing is the exact finite coordinate pairing. -/
theorem CompensationCoefficients.inner_cartesianOperator_eq_sum {M L : ℕ}
    (Q : CompensationCoefficients M L) (x v : ℝ^3) :
    ⟪Q.cartesianOperator x v, v⟫ =
      ∑ i : Fin 3, ∑ j : Fin 3, Q.cartesianEntry i j x * v j * v i := by
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [continuousLinearMap_apply_coordinate]
  simp only [Finset.sum_mul, cartesianEntry]

end NavierStokes.SpectralProfile
