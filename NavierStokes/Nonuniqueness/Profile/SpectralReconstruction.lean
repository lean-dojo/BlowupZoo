/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Spectral reconstruction of the Hou–Wang–Yang candidate

The even profile uses odd sine modes in the compactified radial coordinate
`β = arctan(r / a)`. The rectangular tridiagonal divergence matrix adds one
radial mode. Its negative inverse-eigenvalue scaling overwrites the supplied
polar coefficients. This is the exact-real counterpart of `div_mat` and
`calc_Utheta_divfree` in `src/My_Fourier.jl`, commit
`615ee6f3eca3abad7b5814fe9334bcd80bea0328` of
`HouGroup2026/3d-navier-stokes-nonuniqueness`.

The angular conversion uses the source's spherical-to-trigonometric
direction. In particular its polar basis is the negative derivative of the
scalar angular basis (`hasDerivAt_scalarAngularBasis`), explaining the
negative coefficient overwrite.

The proved divergence identity is the compactified harmonic identity of
Hou–Wang–Yang, arXiv:2509.25116v3, equation (5.16). Its identification with
Cartesian divergence, regularity at the origin and axis, and numerical
residual bounds are separate obligations.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3).
  Section 5.6: the divergence-free condition (5.16) and the relations (5.18).
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open scoped BigOperators

/-- The zero-based odd radial sine mode used with boundary descriptor `01`. -/
def oddSineMode (m : ℕ) (β : ℝ) : ℝ := Real.sin ((2 * (m : ℝ) + 1) * β)

/-- Evaluate a finite odd-sine coefficient vector at a radial coordinate. -/
def oddSineEvaluation (M : ℕ) (β : ℝ) : (Fin M → ℝ) →ₗ[ℝ] ℝ where
  toFun c := ∑ m, c m * oddSineMode m β
  map_add' c d := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    congr 1
    ext m
    ring

/-- The derivative of a finite radial sine expansion is its finite cosine expansion. -/
theorem hasDerivAt_oddSineEvaluation (M : ℕ) (c : Fin M → ℝ) (β : ℝ) :
    HasDerivAt (fun t ↦ oddSineEvaluation M t c)
      (∑ m, c m * (2 * (m : ℝ) + 1) * Real.cos ((2 * (m : ℝ) + 1) * β)) β := by
  convert HasDerivAt.sum (u := Finset.univ) (fun (m : Fin M) _ ↦
    (((hasDerivAt_id β).const_mul (2 * (m : ℝ) + 1)).sin.const_mul (c m))) using 1
  · ext t
    simp only [oddSineEvaluation, oddSineMode, id_eq, LinearMap.coe_mk, AddHom.coe_mk]
    exact (Finset.sum_apply t (Finset.univ : Finset (Fin M))
      (fun m : Fin M ↦ fun y : ℝ ↦ c m * Real.sin ((2 * (m : ℝ) + 1) * y))).symm
  · apply Finset.sum_congr rfl
    intro m _
    simp only [id_eq]
    ring

/-- The compactified radial part of spherical divergence. -/
def radialDivergence (f : ℝ → ℝ) (β : ℝ) : ℝ :=
  Real.sin (2 * β) / 2 * deriv f β + (3 + Real.cos (2 * β)) / 2 * f β

/-- One mode of the radial divergence stencil, before its coefficients are collected. -/
theorem radialDivergence_oddSineMode (m : ℕ) (β : ℝ) :
    radialDivergence (oddSineMode m) β =
      (3 / 2 : ℝ) * oddSineMode m β + ((m : ℝ) + 1) / 2 * oddSineMode (m + 1) β -
        (m : ℝ) / 2 * Real.sin ((2 * (m : ℝ) - 1) * β) := by
  have hd := ((hasDerivAt_id β).const_mul (2 * (m : ℝ) + 1)).sin
  rw [radialDivergence, show deriv (oddSineMode m) β =
    Real.cos ((2 * (m : ℝ) + 1) * β) * (2 * (m : ℝ) + 1) from
      by unfold oddSineMode; simpa only [id_eq, mul_one] using hd.deriv]
  simp only [oddSineMode, Nat.cast_add, Nat.cast_one]
  rw [show (2 * ((m : ℝ) + 1) + 1) * β = (2 * (m : ℝ) + 1) * β + 2 * β by ring,
    show (2 * (m : ℝ) - 1) * β = (2 * (m : ℝ) + 1) * β - 2 * β by ring,
    Real.sin_add, Real.sin_sub]
  ring

/-- The lower neighbor of a radial mode, including the unused neighbor of mode zero. -/
def lowerRadialIndex {M : ℕ} (m : Fin M) : Fin (M + 1) :=
  ⟨m.val - 1, by omega⟩

/-- A column of `div_mat(M, "01")`, with an additional output row.
At mode zero the lower-neighbor coefficient vanishes. -/
def divergenceColumn {M : ℕ} (m : Fin M) : Fin (M + 1) → ℝ :=
  (3 / 2 : ℝ) • Pi.single m.castSucc 1 +
    (((m : ℝ) + 1) / 2) • Pi.single m.succ 1 -
      ((m : ℝ) / 2) • Pi.single (lowerRadialIndex m) 1

/-- Applying the source's rectangular radial divergence matrix to a coefficient vector. -/
def divergenceCoefficients {M : ℕ} (c : Fin M → ℝ) : Fin (M + 1) → ℝ :=
  ∑ m, c m • divergenceColumn m

/-- The tridiagonal column evaluates to the exact radial divergence of its input mode. -/
theorem oddSineEvaluation_divergenceColumn {M : ℕ} (m : Fin M) (β : ℝ) :
    oddSineEvaluation (M + 1) β (divergenceColumn m) =
      radialDivergence (oddSineMode m) β := by
  classical
  have hsingle (k : Fin (M + 1)) :
      oddSineEvaluation (M + 1) β (Pi.single k 1) = oddSineMode k β := by
    simp [oddSineEvaluation, Pi.single_apply, ite_mul]
  rw [divergenceColumn, map_sub, map_add, map_smul, map_smul, map_smul,
    hsingle, hsingle, hsingle, radialDivergence_oddSineMode]
  simp only [smul_eq_mul, Fin.val_castSucc, Fin.val_succ]
  by_cases hm : m.val = 0
  · simp [hm, oddSineMode]
  · have hpos : 1 ≤ m.val := by omega
    simp only [lowerRadialIndex, Nat.cast_sub hpos, Nat.cast_one, oddSineMode]
    congr 1
    congr 2
    ring

/-- The coefficient overwrite represents the differentiated finite sine expansion exactly. -/
theorem oddSineEvaluation_divergenceCoefficients {M : ℕ} (c : Fin M → ℝ) (β : ℝ) :
    oddSineEvaluation (M + 1) β (divergenceCoefficients c) =
      radialDivergence (fun t ↦ oddSineEvaluation M t c) β := by
  rw [divergenceCoefficients, map_sum]
  simp only [map_smul, smul_eq_mul, oddSineEvaluation_divergenceColumn]
  rw [radialDivergence, (hasDerivAt_oddSineEvaluation M c β).deriv]
  change (∑ m, c m * radialDivergence (oddSineMode m) β) =
    Real.sin (2 * β) / 2 * (∑ m, c m * (2 * (m : ℝ) + 1) *
      Real.cos ((2 * (m : ℝ) + 1) * β)) +
      (3 + Real.cos (2 * β)) / 2 * ∑ m, c m * oddSineMode m β
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  have hd := ((hasDerivAt_id β).const_mul (2 * (m : ℝ) + 1)).sin
  rw [radialDivergence, show deriv (oddSineMode m) β =
    Real.cos ((2 * (m : ℝ) + 1) * β) * (2 * (m : ℝ) + 1) from
      by unfold oddSineMode; simpa only [id_eq, mul_one] using hd.deriv]
  ring

/-- The positive even spherical-harmonic eigenvalue; mode zero is absent. -/
def evenAngularEigenvalue (l : ℕ) : ℝ := (2 * (l : ℝ) + 2) * (2 * (l : ℝ) + 3)

/-- The exact coefficient overwrite used for the even candidate's polar component.
The source evaluates it against the negative angular derivative basis. -/
def polarCoefficients {M : ℕ} (c : Fin M → ℝ) (l : ℕ) : Fin (M + 1) → ℝ :=
  -(evenAngularEigenvalue l)⁻¹ • divergenceCoefficients c

/-- Each overwritten polar mode cancels its compactified radial divergence exactly. -/
theorem modal_divergence_eq_zero {M : ℕ} (c : Fin M → ℝ) (l : ℕ) (β : ℝ) :
    radialDivergence (fun t ↦ oddSineEvaluation M t c) β +
      evenAngularEigenvalue l * oddSineEvaluation (M + 1) β (polarCoefficients c l) = 0 := by
  have hμ : evenAngularEigenvalue l ≠ 0 := by
    unfold evenAngularEigenvalue
    positivity
  rw [polarCoefficients, map_smul, smul_eq_mul, oddSineEvaluation_divergenceCoefficients]
  field_simp
  ring

end NavierStokes.SpectralProfile
