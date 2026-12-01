/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CompensationVertexBounds
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationVertexNodes0
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationVertexNodes1
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationVertexNodes2
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationVertexNodes3
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationVertexNodes4
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationVertexNodes5
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationVertexNodes6
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationVertexNodes7
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationVertexNodes8
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationVertexNodes9
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationVertexNodes10
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationVertexNodes11
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationVertexNodes12
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularBounds
public import NavierStokes.Nonuniqueness.Profile.CompensationAngularReflection
public import NavierStokes.Nonuniqueness.Profile.CartesianCompensation
public import NavierStokes.Nonuniqueness.Profile.FrozenParameters
public import PDE.Analysis.Approximation.BilinearInterpolation
public import PDE.Analysis.Approximation.UniformGrid

/-!
# The largest eigenvalue of the compensation matrix

The published compensation matrix satisfies `⟪Q x v, v⟫ ≤ (9 / 2) |v| ^ 2` at every point `x`
(`publishedCompensation_quadForm_le`), the bound `λmax(Q) ≤ 9 / 2` of Hou, Wang and Yang,
arXiv:2509.25116v2, (4.46). In arXiv v3 it is (4.72), with `4.47`, for the `Q` of that version.

The proof covers the rectangle `[0, π / 2] × [0, π / 2]` of the spectral radial variable
`t = (π / 2) (r / 32)` and the polar angle by `512 × 1024` cells. At each of the `513 × 1025`
vertices the certified vertex test gives the bound `287 / 64 + 3 / 80000`
(`compensationVertex_quadForm_le`). On a cell the entries differ from their bilinear
interpolants by at most `M₂ (π / 1024) ^ 2 / 8 + A₀ (π / 2048) ^ 2 / 8`, with the exact second
moments `M₂` and `A₀` of the coefficients, so the interpolated matrix keeps the vertex bound and
the remainder has Frobenius norm below `1247 / 80000`; the two add up to `9 / 2`. The equatorial
reflection of the angular bases extends the bound to `[0, π]`, and the frame transfer to the
Cartesian operator. Beyond radius `32` the matrix vanishes.

`Computation/Compensation/generate-compensation-vertex-modules.py` writes the mechanical vertex
modules of `Profile/Certificates/`, and `inspect-compensation-vertex-cover.py` gives the float64
vertex maximum `4.46903` behind the choice of the cover.

## Implementation notes

Section 7.4 divides the grid maximum of `vᵀ Q v` by the envelope factor of equation (7.2), which
comes from Bernstein's inequality. We add the interpolation remainder of (7.1) to the vertex bound
instead, with the exact second moments of the coefficients in place of Bernstein's inequality.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3). Section 7.4: the bound (4.72).
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open CAS.Numerics PDE.Analysis.Approximation Finset
open PDE.CoordinateSystems.Spherical
open scoped InnerProductSpace

/-- Every radial node of the vertex cover passes the vertex test. -/
theorem compensationVertexNodeCheck_all {i : ℕ} (hi : i ≤ 512) :
    compensationVertexNodeCheck i = true := by
  obtain ⟨b, r, hr, rfl⟩ : ∃ b r, r < 40 ∧ i = 40 * b + r :=
    ⟨i / 40, i % 40, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod i 40).symm⟩
  have hb : b ≤ 12 := by omega
  interval_cases b
  · exact compensationVertexNodeCheck_range0 ⟨r, hr⟩
  · exact compensationVertexNodeCheck_range1 ⟨r, hr⟩
  · exact compensationVertexNodeCheck_range2 ⟨r, hr⟩
  · exact compensationVertexNodeCheck_range3 ⟨r, hr⟩
  · exact compensationVertexNodeCheck_range4 ⟨r, hr⟩
  · exact compensationVertexNodeCheck_range5 ⟨r, hr⟩
  · exact compensationVertexNodeCheck_range6 ⟨r, hr⟩
  · exact compensationVertexNodeCheck_range7 ⟨r, hr⟩
  · exact compensationVertexNodeCheck_range8 ⟨r, hr⟩
  · exact compensationVertexNodeCheck_range9 ⟨r, hr⟩
  · exact compensationVertexNodeCheck_range10 ⟨r, hr⟩
  · exact compensationVertexNodeCheck_range11 ⟨r, hr⟩
  · exact compensationVertexNodeCheck_range12 ⟨r, by omega⟩

/-- The cell remainder of entry `slot` on the cells of the vertex cover. -/
def compensationVertexCellError (slot : Fin 6) : ℝ :=
  (publishedCompensationRadialMoment 2 slot : ℝ) * (Real.pi / 1024) ^ 2 / 8 +
    (publishedCompensationAngularMoment 0 slot : ℝ) * (Real.pi / 2048) ^ 2 / 8

/-- A rational upper bound of the cell remainder, from `π ^ 2 ≤ 9.8697`. -/
def compensationVertexCellBound (slot : Fin 6) : ℝ :=
  98697 / 10000 * ((publishedCompensationRadialMoment 2 slot : ℝ) / (8 * 1024 ^ 2) +
    (publishedCompensationAngularMoment 0 slot : ℝ) / (8 * 2048 ^ 2))

/-- Each vertex-cell interpolation error is nonnegative and no larger than its stored entrywise
error bound. -/
theorem compensationVertexCellError_le (slot : Fin 6) :
    0 ≤ compensationVertexCellError slot ∧
      compensationVertexCellError slot ≤ compensationVertexCellBound slot := by
  have hπ2 : Real.pi ^ 2 ≤ 98697 / 10000 := by cega
  have hm : (0 : ℝ) ≤ publishedCompensationRadialMoment 2 slot := by
    exact_mod_cast publishedCompensation_radialMoment_nonneg 2 slot
  have ha : (0 : ℝ) ≤ publishedCompensationAngularMoment 0 slot := by
    exact_mod_cast publishedCompensation_angularMoment_nonneg 0 slot
  constructor
  · unfold compensationVertexCellError; positivity
  · have e : compensationVertexCellError slot = Real.pi ^ 2 *
        ((publishedCompensationRadialMoment 2 slot : ℝ) / (8 * 1024 ^ 2) +
          (publishedCompensationAngularMoment 0 slot : ℝ) / (8 * 2048 ^ 2)) := by
      unfold compensationVertexCellError; ring
    rw [e, compensationVertexCellBound]
    exact mul_le_mul_of_nonneg_right hπ2 (by positivity)

/-- The cell remainders have Frobenius norm at most `1247 / 80000`. -/
theorem compensationVertexCellError_frobenius :
    compensationVertexCellError 0 ^ 2 + compensationVertexCellError 3 ^ 2 +
        compensationVertexCellError 5 ^ 2 +
      2 * (compensationVertexCellError 1 ^ 2 + compensationVertexCellError 2 ^ 2 +
        compensationVertexCellError 4 ^ 2) ≤ (1247 / 80000) ^ 2 := by
  have hsq : ∀ slot : Fin 6,
      compensationVertexCellError slot ^ 2 ≤ compensationVertexCellBound slot ^ 2 :=
    fun slot ↦ pow_le_pow_left₀ (compensationVertexCellError_le slot).1
      (compensationVertexCellError_le slot).2 2
  have hnum : compensationVertexCellBound 0 ^ 2 + compensationVertexCellBound 3 ^ 2 +
        compensationVertexCellBound 5 ^ 2 +
      2 * (compensationVertexCellBound 1 ^ 2 + compensationVertexCellBound 2 ^ 2 +
        compensationVertexCellBound 4 ^ 2) ≤ (1247 / 80000) ^ 2 := by
    simp only [compensationVertexCellBound, publishedCompensationRadialMoment,
      publishedCompensationAngularMoment, publishedCompensationRadialMomentsA11,
      publishedCompensationRadialMomentsA12, publishedCompensationRadialMomentsA13,
      publishedCompensationRadialMomentsA22, publishedCompensationRadialMomentsA23,
      publishedCompensationRadialMomentsA33, publishedCompensationAngularMomentsA11,
      publishedCompensationAngularMomentsA12, publishedCompensationAngularMomentsA13,
      publishedCompensationAngularMomentsA22, publishedCompensationAngularMomentsA23,
      publishedCompensationAngularMomentsA33]
    norm_num
  linarith [hsq 0, hsq 1, hsq 2, hsq 3, hsq 4, hsq 5]

/-- The entries on a cell of the vertex cover differ from their bilinear interpolants by at most
the cell remainder. -/
theorem abs_normalizedEntry_sub_bilinearInterpolant_le (slot : Fin 6) {i j : ℕ} {t θ : ℝ}
    (ht : t ∈ Set.Icc (Real.pi / 2 * ((i : ℝ) / 512)) (Real.pi / 2 * (((i : ℝ) + 1) / 512)))
    (hθ : θ ∈ Set.Icc (Real.pi / 2 * ((j : ℝ) / 1024)) (Real.pi / 2 * (((j : ℝ) + 1) / 1024))) :
    |publishedCompensation.normalizedEntry slot t θ -
      bilinearInterpolant (fun u w ↦ publishedCompensation.normalizedEntry slot u w)
        (Real.pi / 2 * ((i : ℝ) / 512)) (Real.pi / 2 * (((i : ℝ) + 1) / 512))
        (Real.pi / 2 * ((j : ℝ) / 1024)) (Real.pi / 2 * (((j : ℝ) + 1) / 1024)) t θ| ≤
      compensationVertexCellError slot := by
  have hπ : 0 < Real.pi := Real.pi_pos
  have h := abs_publishedCompensation_radialDerivative_sub_bilinearInterpolant_le_moments 0 slot
    (by nlinarith) (by nlinarith) ht hθ
  simp only [Fin.val_zero] at h
  have hf : publishedCompensation.radialAngularDerivative slot 0 0 =
      fun u w ↦ publishedCompensation.normalizedEntry slot u w := by
    funext u w
    rw [publishedCompensation.radialAngularDerivative_zero, iteratedDeriv_zero]
  have hm : publishedCompensationRadialMoment ⟨0 + 2, by omega⟩ slot =
      publishedCompensationRadialMoment 2 slot := rfl
  rw [hf, iteratedDeriv_zero, hm] at h
  refine h.trans_eq ?_
  unfold compensationVertexCellError
  ring

/-- **Hemisphere bound.** On the spectral rectangle `[0, π / 2] × [0, π / 2]` the quadratic form
of the compensation matrix is at most `9 / 2` times `|v| ^ 2`. -/
theorem publishedCompensation_hemisphere_quadForm_le {t θ : ℝ} (ht : t ∈ Set.Icc 0 (Real.pi / 2))
    (hθ : θ ∈ Set.Icc 0 (Real.pi / 2)) (v : Fin 3 → ℝ) :
    ∑ a, ∑ b, symmetricMatrixFromSix (fun s ↦ publishedCompensation.normalizedEntry s t θ) a b *
      v a * v b ≤ 9 / 2 * ∑ a, v a ^ 2 := by
  have hπ : 0 < Real.pi / 2 := by positivity
  have hρ : t / (Real.pi / 2) ∈ Set.Icc 0 1 :=
    ⟨div_nonneg ht.1 hπ.le, (div_le_one hπ).mpr ht.2⟩
  have hη : θ / (Real.pi / 2) ∈ Set.Icc 0 1 :=
    ⟨div_nonneg hθ.1 hπ.le, (div_le_one hπ).mpr hθ.2⟩
  obtain ⟨⟨i, hi⟩, hti⟩ := exists_uniform_unit_cell 512 (by norm_num) hρ
  obtain ⟨⟨j, hj⟩, hθj⟩ := exists_uniform_unit_cell 1024 (by norm_num) hη
  simp only at hti hθj
  have hcell (y k n : ℝ) (h : y / (Real.pi / 2) ∈ Set.Icc (k / n) ((k + 1) / n)) :
      y ∈ Set.Icc (Real.pi / 2 * (k / n)) (Real.pi / 2 * ((k + 1) / n)) := by
    obtain ⟨h1, h2⟩ := h
    have e : Real.pi / 2 * (y / (Real.pi / 2)) = y := mul_div_cancel₀ y hπ.ne'
    exact ⟨by simpa [e] using mul_le_mul_of_nonneg_left h1 hπ.le,
      by simpa [e] using mul_le_mul_of_nonneg_left h2 hπ.le⟩
  have htc := hcell t i 512 (by exact_mod_cast hti)
  have hθc := hcell θ j 1024 (by exact_mod_cast hθj)
  set a := Real.pi / 2 * ((i : ℝ) / 512)
  set b := Real.pi / 2 * (((i : ℝ) + 1) / 512)
  set c := Real.pi / 2 * ((j : ℝ) / 1024)
  set d := Real.pi / 2 * (((j : ℝ) + 1) / 1024)
  have hab : a < b := by simp only [a, b]; nlinarith [Real.pi_pos]
  have hcd : c < d := by simp only [c, d]; nlinarith [Real.pi_pos]
  set μ : ℝ := (287 / 64 + 3 / 80000) * ∑ a, v a ^ 2
  -- vertex bounds at the four corners
  have hvertex (k n : ℕ) (hk : k ≤ 512) (hn : n < 1025) :
      ∑ s, symmetricSixWeight v s * publishedCompensation.normalizedEntry s
        (Real.pi / 2 * ((k : ℝ) / 512)) (Real.pi / 2 * ((n : ℝ) / 1024)) ≤ μ := by
    rw [← quadForm_symmetricMatrixFromSix_eq_sum]
    exact compensationVertex_quadForm_le (compensationVertexNodeCheck_all hk) hn v
  have hb' : b = Real.pi / 2 * (((i + 1 : ℕ) : ℝ) / 512) := by push_cast; rfl
  have hd' : d = Real.pi / 2 * (((j + 1 : ℕ) : ℝ) / 1024) := by push_cast; rfl
  -- the interpolated form
  have hbil : ∑ s, symmetricSixWeight v s * bilinearInterpolant
      (fun u w ↦ publishedCompensation.normalizedEntry s u w) a b c d t θ ≤ μ := by
    rw [bilinearInterpolant_linear_combination]
    refine bilinearInterpolant_le hab hcd htc hθc ?_ ?_ ?_ ?_
    · exact hvertex i j (by omega) (by omega)
    · rw [hd']; exact hvertex i (j + 1) (by omega) (by omega)
    · rw [hb']; exact hvertex (i + 1) j (by omega) (by omega)
    · rw [hb', hd']; exact hvertex (i + 1) (j + 1) (by omega) (by omega)
  -- the remainder
  set E : Fin 6 → ℝ := fun s ↦ publishedCompensation.normalizedEntry s t θ -
    bilinearInterpolant (fun u w ↦ publishedCompensation.normalizedEntry s u w) a b c d t θ
  have hE : ∀ s, |E s| ≤ compensationVertexCellError s := fun s ↦
    abs_normalizedEntry_sub_bilinearInterpolant_le s htc hθc
  have hE2 : ∀ s, E s ^ 2 ≤ compensationVertexCellError s ^ 2 := fun s ↦
    sq_le_sq' (abs_le.mp (hE s)).1 (abs_le.mp (hE s)).2
  have hfro : ∑ a, ∑ b, symmetricMatrixFromSix E a b ^ 2 ≤ (1247 / 80000) ^ 2 := by
    rw [sum_sq_symmetricMatrixFromSix]
    have := compensationVertexCellError_frobenius
    linarith [hE2 0, hE2 1, hE2 2, hE2 3, hE2 4, hE2 5]
  have hrem := CAS.Analysis.Matrix.abs_quadForm_le_of_frobenius (by norm_num) hfro v
  rw [quadForm_symmetricMatrixFromSix_eq_sum] at hrem ⊢
  have hsplit : ∑ s, symmetricSixWeight v s * publishedCompensation.normalizedEntry s t θ =
      ∑ s, symmetricSixWeight v s * bilinearInterpolant
        (fun u w ↦ publishedCompensation.normalizedEntry s u w) a b c d t θ +
      ∑ s, symmetricSixWeight v s * E s := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun s _ ↦ ?_
    simp only [E]
    ring
  rw [hsplit]
  have hrem' := (abs_le.mp hrem).2
  have hv : 0 ≤ ∑ a, v a ^ 2 := sum_nonneg fun a _ ↦ sq_nonneg _
  simp only [μ] at hbil
  nlinarith

/-- **Spectral bound.** On `[0, π / 2] × [0, π]` the quadratic form of the compensation matrix
is at most `9 / 2` times `|v| ^ 2`: equatorial reflection reduces the upper polar half to the
hemisphere bound. -/
theorem publishedCompensation_spectral_quadForm_le {t θ : ℝ} (ht : t ∈ Set.Icc 0 (Real.pi / 2))
    (hθ : θ ∈ Set.Icc 0 Real.pi) (v : Fin 3 → ℝ) :
    ∑ a, ∑ b, symmetricMatrixFromSix (fun s ↦ publishedCompensation.normalizedEntry s t θ) a b *
      v a * v b ≤ 9 / 2 * ∑ a, v a ^ 2 := by
  by_cases hle : θ ≤ Real.pi / 2
  · exact publishedCompensation_hemisphere_quadForm_le ht ⟨hθ.1, hle⟩ v
  · have hθ' : Real.pi - θ ∈ Set.Icc 0 (Real.pi / 2) := ⟨by linarith [hθ.2], by linarith⟩
    have hrefl : ∀ s, publishedCompensation.normalizedEntry s t θ =
        compensationAngularReflectionSign s *
          publishedCompensation.normalizedEntry s t (Real.pi - θ) := by
      intro s
      have h := publishedCompensation.iteratedDeriv_normalizedEntry_pi_sub s 0 t (Real.pi - θ)
      simp only [iteratedDeriv_zero, sub_sub_cancel] at h
      exact h
    let w : Fin 3 → ℝ := ![v 0, -v 1, v 2]
    have h := publishedCompensation_hemisphere_quadForm_le ht hθ' w
    rw [quadForm_symmetricMatrixFromSix_eq_sum] at h ⊢
    simp only [hrefl, compensationAngularReflectionSign, symmetricSixWeight, Fin.isValue,
      Fin.sum_univ_six, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h ⊢
    simp [w] at h
    norm_num
    linarith

/-- **Hou, Wang and Yang, arXiv v2, (4.46).** The compensation matrix has largest eigenvalue at
most `9 / 2` at every point: `⟪Q x v, v⟫ ≤ (9 / 2) |v| ^ 2`. -/
theorem publishedCompensation_quadForm_le (x v : ℝ^3) :
    ⟪publishedCompensation.cartesianOperator x v, v⟫_ℝ ≤ (9 / 2 : ℝ) * ‖v‖ ^ 2 := by
  by_cases hx : 32 ≤ ‖x‖
  · rw [publishedCompensation.cartesianOperator_eq_zero_of_le hx]
    simp only [zero_apply, inner_zero_left]
    positivity
  · apply publishedCompensation.inner_cartesianOperator_le_of_quadFormLE
    intro w
    rw [← CAS.Analysis.Matrix.sum_sum_mul_mul_eq_dotProduct_mulVec,
      ← CAS.Analysis.Matrix.sum_sq_eq_dotProduct]
    have hr : ‖x‖ ≤ 32 := (not_le.mp hx).le
    have hentry : ∀ s, publishedCompensation.sphericalEntry s ‖x‖ (polarAngle x) =
        publishedCompensation.normalizedEntry s (Real.pi / 2 * (‖x‖ / 32)) (polarAngle x) :=
      fun s ↦ publishedCompensation.sphericalEntry_eq_unitRadialEntry s hr _
    have ht : Real.pi / 2 * (‖x‖ / 32) ∈ Set.Icc 0 (Real.pi / 2) := by
      constructor
      · positivity
      · have : ‖x‖ / 32 ≤ 1 := by rw [div_le_one (by norm_num)]; exact hr
        nlinarith [Real.pi_pos]
    have hθ : polarAngle x ∈ Set.Icc 0 Real.pi :=
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    have h := publishedCompensation_spectral_quadForm_le ht hθ w
    simpa only [CompensationCoefficients.sphericalMatrix, hentry] using h

end NavierStokes.SpectralProfile
