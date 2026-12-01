/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.SpectralReconstruction
public import NavierStokes.Nonuniqueness.Profile.Eigenpair.AngularEigenfunction

/-!
# Radial reconstruction of the odd approximate eigenfunction

The first odd spherical harmonic uses odd radial cosines. All subsequent
harmonics use even radial sines with the zero sine mode omitted. These are the
two branches of `div_mat` used by `calc_Utheta_divfree` for boundary index one
in the pinned numerical source. The rectangular stencil represents the exact
compactified radial divergence, and the polar coefficient overwrite cancels it.

These identities concern finite basis reconstruction. They do not certify an
eigenpair of the temporal Navier–Stokes operator.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3). Section 5.6: the relations (5.19).
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair

open scoped BigOperators

/-- The first spherical column uses odd radial cosines. -/
def oddCosineMode (m : ℕ) (β : ℝ) : ℝ := Real.cos ((2 * (m : ℝ) + 1) * β)

/-- Subsequent columns use even radial sines, starting at frequency two. -/
def evenSineMode (m : ℕ) (β : ℝ) : ℝ := Real.sin ((2 * (m : ℝ) + 2) * β)

/-- The source radial basis, indexed by the zero-based spherical column. -/
def radialMode (l m : ℕ) (β : ℝ) : ℝ :=
  if l = 0 then oddCosineMode m β else evenSineMode m β

/-- The column index selecting the even sine branch `sin((2m+2)β)`, descriptor `00`.
Every nonzero index selects this branch. -/
def evenSineBranch : ℕ := 1

/-- The even sine branch index is nonzero. -/
theorem evenSineBranch_ne_zero : evenSineBranch ≠ 0 := one_ne_zero

/-- Every nonzero column index selects the even sine branch. -/
theorem radialMode_of_ne_zero {l : ℕ} (hl : l ≠ 0) (m : ℕ) :
    radialMode l m = evenSineMode m := by
  funext β
  simp [radialMode, hl]

/-- The named branch index evaluates the even sines. -/
theorem radialMode_evenSineBranch (m : ℕ) : radialMode evenSineBranch m = evenSineMode m :=
  radialMode_of_ne_zero evenSineBranch_ne_zero m

/-- Exact derivative of a source radial mode. -/
def radialModeDerivative (l m : ℕ) (β : ℝ) : ℝ :=
  if l = 0 then -(2 * (m : ℝ) + 1) * Real.sin ((2 * (m : ℝ) + 1) * β)
  else (2 * (m : ℝ) + 2) * Real.cos ((2 * (m : ℝ) + 2) * β)

/-- Both boundary branches have classical derivatives at every radial coordinate. -/
theorem hasDerivAt_radialMode (l m : ℕ) (β : ℝ) :
    HasDerivAt (radialMode l m) (radialModeDerivative l m β) β := by
  by_cases hl : l = 0
  · have heq : radialMode l m = oddCosineMode m := by
      funext t
      simp only [radialMode, hl, ite_true]
    rw [heq]
    simp only [radialModeDerivative, hl, ite_true]
    convert ((hasDerivAt_id β).const_mul (2 * (m : ℝ) + 1)).cos using 1
    · rfl
    · simp only [id_eq, mul_one]
      ring
  · have heq : radialMode l m = evenSineMode m := by
      funext t
      simp only [radialMode, hl, ite_false]
    rw [heq]
    simp only [radialModeDerivative, hl, ite_false]
    convert ((hasDerivAt_id β).const_mul (2 * (m : ℝ) + 2)).sin using 1
    · rfl
    · simp only [id_eq, mul_one]
      ring

/-- Evaluation of a radial coefficient column in its source boundary branch. -/
def radialEvaluation (M l : ℕ) (β : ℝ) : (Fin M → ℝ) →ₗ[ℝ] ℝ where
  toFun c := ∑ m, c m * radialMode l m β
  map_add' c d := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    congr 1
    ext m
    ring

/-- The finite source expansion differentiates term by term. -/
theorem hasDerivAt_radialEvaluation (M l : ℕ) (c : Fin M → ℝ) (β : ℝ) :
    HasDerivAt (fun t ↦ radialEvaluation M l t c)
      (∑ m, c m * radialModeDerivative l m β) β := by
  convert HasDerivAt.sum (u := Finset.univ) (fun (m : Fin M) _ ↦
    (hasDerivAt_radialMode l m β).const_mul (c m)) using 1
  ext t
  simp only [radialEvaluation, Finset.sum_apply, LinearMap.coe_mk, AddHom.coe_mk]

/-- Odd cosine modes have the same neighbor coefficients as the stationary odd sines. -/
theorem radialDivergence_oddCosineMode (m : ℕ) (β : ℝ) :
    radialDivergence (oddCosineMode m) β =
      (3 / 2 : ℝ) * oddCosineMode m β + ((m : ℝ) + 1) / 2 * oddCosineMode (m + 1) β -
        (m : ℝ) / 2 * Real.cos ((2 * (m : ℝ) - 1) * β) := by
  have hd := ((hasDerivAt_id β).const_mul (2 * (m : ℝ) + 1)).cos
  rw [radialDivergence, show deriv (oddCosineMode m) β =
    -Real.sin ((2 * (m : ℝ) + 1) * β) * (2 * (m : ℝ) + 1) from
      by unfold oddCosineMode; simpa only [id_eq, mul_one] using hd.deriv]
  simp only [oddCosineMode, Nat.cast_add, Nat.cast_one]
  rw [show (2 * ((m : ℝ) + 1) + 1) * β = (2 * (m : ℝ) + 1) * β + 2 * β by ring,
    show (2 * (m : ℝ) - 1) * β = (2 * (m : ℝ) + 1) * β - 2 * β by ring,
    Real.cos_add, Real.cos_sub]
  ring

/-- Even sine modes have the source `00` stencil; their lowest lower neighbor is zero. -/
theorem radialDivergence_evenSineMode (m : ℕ) (β : ℝ) :
    radialDivergence (evenSineMode m) β =
      (3 / 2 : ℝ) * evenSineMode m β + (2 * (m : ℝ) + 3) / 4 *
        evenSineMode (m + 1) β - (2 * (m : ℝ) + 1) / 4 * Real.sin (2 * (m : ℝ) * β) := by
  have hd := ((hasDerivAt_id β).const_mul (2 * (m : ℝ) + 2)).sin
  rw [radialDivergence, show deriv (evenSineMode m) β =
    Real.cos ((2 * (m : ℝ) + 2) * β) * (2 * (m : ℝ) + 2) from
      by unfold evenSineMode; simpa only [id_eq, mul_one] using hd.deriv]
  simp only [evenSineMode, Nat.cast_add, Nat.cast_one]
  rw [show (2 * ((m : ℝ) + 1) + 2) * β = (2 * (m : ℝ) + 2) * β + 2 * β by ring,
    show 2 * (m : ℝ) * β = (2 * (m : ℝ) + 2) * β - 2 * β by ring,
    Real.sin_add, Real.sin_sub]
  ring

/-- Upper entry of the rectangular source divergence stencil. -/
def upperCoefficient (l m : ℕ) : ℝ :=
  if l = 0 then ((m : ℝ) + 1) / 2 else (2 * (m : ℝ) + 3) / 4

/-- Lower entry, omitting the zero-frequency sine or vanishing cosine neighbor. -/
def lowerCoefficient (l m : ℕ) : ℝ :=
  if m = 0 then 0 else if l = 0 then (m : ℝ) / 2 else (2 * (m : ℝ) + 1) / 4

/-- One column of the source radial divergence matrix with its additional output row. -/
def divergenceColumn {M : ℕ} (l : ℕ) (m : Fin M) : Fin (M + 1) → ℝ :=
  (3 / 2 : ℝ) • Pi.single m.castSucc 1 +
    upperCoefficient l m • Pi.single m.succ 1 -
      lowerCoefficient l m • Pi.single (lowerRadialIndex m) 1

/-- The source matrix applied to one spherical column of radial coefficients. -/
def divergenceCoefficients {M : ℕ} (l : ℕ) (c : Fin M → ℝ) : Fin (M + 1) → ℝ :=
  ∑ m, c m • divergenceColumn l m

/-- Each source stencil column evaluates to the exact radial divergence. -/
theorem radialEvaluation_divergenceColumn {M : ℕ} (l : ℕ) (m : Fin M) (β : ℝ) :
    radialEvaluation (M + 1) l β (divergenceColumn l m) =
      radialDivergence (radialMode l m) β := by
  classical
  have hsingle (k : Fin (M + 1)) :
      radialEvaluation (M + 1) l β (Pi.single k 1) = radialMode l k β := by
    simp [radialEvaluation, Pi.single_apply, ite_mul]
  rw [divergenceColumn, map_sub, map_add, map_smul, map_smul, map_smul,
    hsingle, hsingle, hsingle]
  simp only [smul_eq_mul, Fin.val_castSucc, Fin.val_succ]
  by_cases hl : l = 0
  · have heq : radialMode l m = oddCosineMode m := by
      funext t
      simp only [radialMode, hl, ite_true]
    rw [heq, radialDivergence_oddCosineMode]
    simp only [radialMode, hl, ite_true, upperCoefficient]
    by_cases hm : m.val = 0
    · simp [lowerCoefficient, hm, oddCosineMode]
    · have hpos : 1 ≤ m.val := by omega
      simp only [lowerCoefficient, hm, ite_false, ite_true, lowerRadialIndex,
        Nat.cast_sub hpos, Nat.cast_one, oddCosineMode]
      congr 1
      congr 2
      ring
  · have heq : radialMode l m = evenSineMode m := by
      funext t
      simp only [radialMode, hl, ite_false]
    rw [heq, radialDivergence_evenSineMode]
    simp only [radialMode, hl, ite_false, upperCoefficient]
    by_cases hm : m.val = 0
    · simp [lowerCoefficient, hm, evenSineMode]
    · have hpos : 1 ≤ m.val := by omega
      simp only [lowerCoefficient, hm, ite_false, hl, lowerRadialIndex,
        Nat.cast_sub hpos, Nat.cast_one, evenSineMode]
      congr 1
      congr 2
      ring

/-- The rectangular matrix represents divergence of the complete finite expansion. -/
theorem radialEvaluation_divergenceCoefficients {M : ℕ} (l : ℕ)
    (c : Fin M → ℝ) (β : ℝ) :
    radialEvaluation (M + 1) l β (divergenceCoefficients l c) =
      radialDivergence (fun t ↦ radialEvaluation M l t c) β := by
  rw [divergenceCoefficients, map_sum]
  simp only [map_smul, smul_eq_mul, radialEvaluation_divergenceColumn]
  rw [radialDivergence, (hasDerivAt_radialEvaluation M l c β).deriv]
  change (∑ m, c m * radialDivergence (radialMode l m) β) =
    Real.sin (2 * β) / 2 * (∑ m, c m * radialModeDerivative l m β) +
      (3 + Real.cos (2 * β)) / 2 * ∑ m, c m * radialMode l m β
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [radialDivergence, (hasDerivAt_radialMode l m β).deriv]
  ring

/-- The polar overwrite uses the odd spherical eigenvalue and the correct radial branch. -/
def polarCoefficients {M L : ℕ} (c : Fin M → ℝ) (l : Fin L) : Fin (M + 1) → ℝ :=
  -(angularEigenvalue l)⁻¹ • divergenceCoefficients l c

/-- The source polar overwrite cancels compactified divergence for every odd harmonic. -/
theorem modal_divergence_eq_zero {M L : ℕ} (c : Fin M → ℝ) (l : Fin L) (β : ℝ) :
    radialDivergence (fun t ↦ radialEvaluation M l t c) β +
      angularEigenvalue l * radialEvaluation (M + 1) l β (polarCoefficients c l) = 0 := by
  have hμ : angularEigenvalue l ≠ 0 := by unfold angularEigenvalue; positivity
  rw [polarCoefficients, map_smul, smul_eq_mul, radialEvaluation_divergenceCoefficients]
  field_simp
  ring

end NavierStokes.SpectralProfile.Eigenpair
