/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.CoordinateSystems.Spherical.FrameIntegration
public import NavierStokes.Nonuniqueness.Profile.CompensationSymmetry
public import PDE.Fluid.Stokes.Ball.Normalization
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Ball integrals of the basis functions and the compensation matrix

The ball basis functions of Hou, Wang and Yang (`besselBasis R k l α`) have, at the meridian
point `point r θ 0`, the frame coefficients `(Y(r) S_l(θ), X(r) S_l'(θ), 0)` (meridional) and
`(0, 0, Z(r) S_l'(θ))` (azimuthal). The profiles are written here in a form that is smooth on
the whole line: `j_l (x) / x = (j_{l-1} (x) + j_{l+1} (x)) / (2l + 1)` removes the division by
the radius (`basisRadialProfile`, `basisPolarProfile`, `basisAzimuthalProfile`).

The compensation matrix acts in the spherical frame, so the pairing
`⟪ψ x, Q x ψ' x⟫` at a meridian point off the axis is `∑ᵢⱼ cᵢ Qᵢⱼ(r, θ) c'ⱼ`
(`inner_cartesianOperator_point`). Both pairings are invariant under the rotations about the
symmetry axis, so their ball integrals reduce to the meridian:

* `integral_ball_inner_besselBasis`: `∫_{B(0,R)} ⟪ψ, ψ'⟫ = 2π ∫₀ᴿ r² ∫₀^π ∑ᵢ cᵢ c'ᵢ sin θ`;
* `integral_ball_inner_besselBasis_cartesianOperator`:
  `∫_{B(0,R)} ⟪ψ, Q ψ'⟫ = 2π ∫₀ᴿ r² ∫₀^π ∑ᵢⱼ cᵢ Qᵢⱼ c'ⱼ sin θ`.

Each frame coefficient is a product of a radial profile and an angular factor, so the angular
integral splits into the radial profiles times the angular integrals
`compensationAngularIntegral` of the angular factors against the trigonometric modes of the six
matrix entries (`integral_ball_inner_besselBasis_cartesianOperator_eq_radial`). The ball
integral is `2π ∫₀³² f`, with `f = compensationRadialFunction` a finite combination of
spherical Bessel functions, powers and the radial trigonometric modes of `Q`.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3).
  The basis functions of Lemma 4 and the integrals of equation (6.6), with the radial factors of
  Section 7.5.
* *NIST Digital Library of Mathematical Functions*, Release 1.2.8,
  [dlmf.nist.gov](https://dlmf.nist.gov/). Equation (10.51.1).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open MeasureTheory Set Metric Real
open PDE.CoordinateSystems PDE.CoordinateSystems.Spherical PDE.Analysis.SpecialFunctions
open CAS.Analysis.SpecialFunctions
open PDE.Fluid.Stokes.Ball NavierStokes.SpectralProfile
open scoped RealInnerProductSpace ContDiff

/-! ### The compensation pairing in the spherical frame -/

/-- Frame coefficients of a vector against the frame vectors. -/
theorem inner_sum_frame_frame (θ φ : ℝ) (c : Fin 3 → ℝ) (i : Fin 3) :
    ⟪∑ k, c k • frame θ φ k, frame θ φ i⟫ = c i := by
  rw [(orthonormal_frame θ φ).inner_left_fintype]
  simp

/-- At a meridian point off the axis the compensation pairing of two vectors with frame
coefficients `c`, `d` is `∑ᵢⱼ cᵢ Qᵢⱼ(r, θ) dⱼ`. -/
theorem inner_cartesianOperator_point {M L : ℕ} (Q : CompensationCoefficients M L) {r θ : ℝ}
    (hr : 0 < r) (hθ : θ ∈ Ioo 0 π) (c d : Fin 3 → ℝ) :
    ⟪∑ i, c i • frame θ 0 i, Q.cartesianOperator (point r θ 0) (∑ j, d j • frame θ 0 j)⟫ =
      ∑ i, ∑ j, c i * Q.sphericalMatrix r θ i j * d j := by
  have hframe := frame_polarAngle_azimuthalAngle_point hr hθ 0
  rw [CompensationCoefficients.cartesianOperator, matrixInFrame_eq_sum_rankOne, hframe,
    norm_point hr, polarAngle_point hr (Ioo_subset_Icc_self hθ)]
  have hv (j : Fin 3) : ⟪frame θ 0 j, ∑ k, d k • frame θ 0 k⟫ = d j := by
    rw [(orthonormal_frame θ 0).inner_right_fintype]
  simp only [sum_apply, smul_apply, InnerProductSpace.rankOne_apply]
  simp only [hv]
  simp only [inner_sum, inner_smul_right, inner_sum_frame_frame]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- At a meridian point off the axis the compensation matrix acts on frame coefficients:
`Q (∑ⱼ dⱼ eⱼ) = ∑ᵢ (∑ⱼ Qᵢⱼ(r, θ) dⱼ) eᵢ`. -/
theorem cartesianOperator_point_frame {M L : ℕ} (Q : CompensationCoefficients M L) {r θ : ℝ}
    (hr : 0 < r) (hθ : θ ∈ Ioo 0 π) (d : Fin 3 → ℝ) :
    Q.cartesianOperator (point r θ 0) (∑ j, d j • frame θ 0 j) =
      ∑ i, (∑ j, Q.sphericalMatrix r θ i j * d j) • frame θ 0 i := by
  have hframe := frame_polarAngle_azimuthalAngle_point hr hθ 0
  have hv (j : Fin 3) : ⟪frame θ 0 j, ∑ k, d k • frame θ 0 k⟫ = d j := by
    rw [(orthonormal_frame θ 0).inner_right_fintype]
  rw [CompensationCoefficients.cartesianOperator, matrixInFrame_eq_sum_rankOne, hframe,
    norm_point hr, polarAngle_point hr (Ioo_subset_Icc_self hθ)]
  simp only [sum_apply, smul_apply, InnerProductSpace.rankOne_apply, hv, Finset.sum_smul,
    smul_smul]

/-- At a meridian point off the axis `⟪Q u, Q v⟫` for frame coefficients `c`, `d` is
`∑ᵢ (∑ⱼ Qᵢⱼ cⱼ) (∑ₖ Qᵢₖ dₖ)`. -/
theorem inner_cartesianOperator_cartesianOperator_point {M L : ℕ}
    (Q : CompensationCoefficients M L) {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo 0 π)
    (c d : Fin 3 → ℝ) :
    ⟪Q.cartesianOperator (point r θ 0) (∑ j, c j • frame θ 0 j),
        Q.cartesianOperator (point r θ 0) (∑ k, d k • frame θ 0 k)⟫ =
      ∑ i, (∑ j, Q.sphericalMatrix r θ i j * c j) * (∑ k, Q.sphericalMatrix r θ i k * d k) := by
  rw [cartesianOperator_point_frame Q hr hθ, cartesianOperator_point_frame Q hr hθ,
    inner_sum_frame]

/-- Points of the symmetry axis are fixed by the rotations about it. -/
theorem axisRotation_of_mem_symmetryAxis {x : ℝ^3} (hx : x ∈ symmetryAxis) (φ : ℝ) :
    axisRotation φ x = x := by
  obtain ⟨h0, h1⟩ := (mem_symmetryAxis_iff x).mp hx
  ext i
  fin_cases i <;> simp [h0, h1]

/-- The compensation pairing of two equivariant fields is invariant under the rotations about
the axis. -/
theorem isInvariantUnderAxisRotation_inner_cartesianOperator {M L : ℕ}
    (Q : CompensationCoefficients M L) {u v : ℝ^3 → ℝ^3}
    (hu : IsEquivariantUnderAxisRotation u) (hv : IsEquivariantUnderAxisRotation v) :
    IsInvariantUnderAxisRotation fun x ↦ ⟪u x, Q.cartesianOperator x (v x)⟫ := by
  intro φ x
  by_cases hx : x ∈ symmetryAxis
  · simp only [axisRotation_of_mem_symmetryAxis hx]
  · have h := Q.cartesianOperator_axialRotation φ hx (axisRotation φ (v x))
    rw [coe_axialRotation] at h
    have hinv : (axialRotation φ).symm (axisRotation φ (v x)) = v x := by
      rw [← coe_axialRotation, LinearIsometryEquiv.symm_apply_apply]
    simp only [hu φ x, hv φ x, h, hinv, inner_axisRotation_axisRotation]

/-- The compensation pairing of two continuous fields is integrable on every ball. -/
theorem integrableOn_inner_cartesianOperator {M L : ℕ} (Q : CompensationCoefficients M L)
    {u v : ℝ^3 → ℝ^3} (hu : Continuous u) (hv : Continuous v) (R : ℝ) :
    IntegrableOn (fun x ↦ ⟪u x, Q.cartesianOperator x (v x)⟫) (ball 0 R) := by
  obtain ⟨Cu, hCu⟩ := (isCompact_closedBall (0 : ℝ^3) R).exists_bound_of_continuousOn
    hu.continuousOn
  obtain ⟨Cv, hCv⟩ := (isCompact_closedBall (0 : ℝ^3) R).exists_bound_of_continuousOn
    hv.continuousOn
  have happly : Measurable fun x ↦ Q.cartesianOperator x (v x) :=
    isBoundedBilinearMap_apply.continuous.measurable.comp
      (Q.measurable_cartesianOperator.prodMk hv.measurable)
  refine Measure.integrableOn_of_bounded (M := Cu * (Q.operatorBudget * Cv))
    measure_ball_lt_top.ne (Measurable.inner hu.measurable happly).aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_ball).mono fun x hx ↦ ?_
  have hx' : x ∈ closedBall (0 : ℝ^3) R := ball_subset_closedBall hx
  rw [Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have hQv : ‖Q.cartesianOperator x (v x)‖ ≤ Q.operatorBudget * Cv :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (Q.norm_cartesianOperator_le x)
      (hCv x hx') (norm_nonneg _) Q.operatorBudget_nonneg)
  exact mul_le_mul (hCu x hx') hQv (norm_nonneg _) ((norm_nonneg _).trans (hCu x hx'))

/-- The ball integral of the compensation pairing of two equivariant continuous fields with
frame coefficients `c`, `d` on the meridian. -/
theorem integral_ball_inner_cartesianOperator_eq_frame {M L : ℕ}
    (Q : CompensationCoefficients M L) {u v : ℝ^3 → ℝ^3} {R : ℝ} (hR : 0 ≤ R)
    (hu : IsEquivariantUnderAxisRotation u) (hv : IsEquivariantUnderAxisRotation v)
    (hu' : Continuous u) (hv' : Continuous v) (c d : ℝ → ℝ → Fin 3 → ℝ)
    (hc : ∀ r ∈ Ioo 0 R, ∀ θ ∈ Ioo 0 π, u (point r θ 0) = ∑ i, c r θ i • frame θ 0 i)
    (hd : ∀ r ∈ Ioo 0 R, ∀ θ ∈ Ioo 0 π, v (point r θ 0) = ∑ i, d r θ i • frame θ 0 i) :
    ∫ x in ball (0 : ℝ^3) R, ⟪u x, Q.cartesianOperator x (v x)⟫ =
      2 * π * ∫ r in (0 : ℝ)..R, r ^ 2 * ∫ θ in (0 : ℝ)..π,
        (∑ i, ∑ j, c r θ i * Q.sphericalMatrix r θ i j * d r θ j) * sin θ :=
  setIntegral_ball_eq_intervalIntegral hR
    (isInvariantUnderAxisRotation_inner_cartesianOperator Q hu hv)
    (integrableOn_inner_cartesianOperator Q hu' hv' R) _ fun r hr ↦ by
      congr 1
      refine intervalIntegral_congr_Ioo pi_pos.le fun θ hθ ↦ ?_
      rw [hc r hr θ hθ, hd r hr θ hθ, inner_cartesianOperator_point Q hr.1 hθ]

/-- The ball integral of `⟪Q u, Q v⟫` for two equivariant continuous fields with frame
coefficients `c`, `d` on the meridian. -/
theorem integral_ball_inner_cartesianOperator_cartesianOperator_eq_frame {M L : ℕ}
    (Q : CompensationCoefficients M L) {u v : ℝ^3 → ℝ^3} {R : ℝ} (hR : 0 ≤ R)
    (hu : IsEquivariantUnderAxisRotation u) (hv : IsEquivariantUnderAxisRotation v)
    (hint : IntegrableOn (fun x ↦ ⟪Q.cartesianOperator x (u x), Q.cartesianOperator x (v x)⟫)
      (ball 0 R)) (c d : ℝ → ℝ → Fin 3 → ℝ)
    (hc : ∀ r ∈ Ioo 0 R, ∀ θ ∈ Ioo 0 π, u (point r θ 0) = ∑ i, c r θ i • frame θ 0 i)
    (hd : ∀ r ∈ Ioo 0 R, ∀ θ ∈ Ioo 0 π, v (point r θ 0) = ∑ i, d r θ i • frame θ 0 i) :
    ∫ x in ball (0 : ℝ^3) R, ⟪Q.cartesianOperator x (u x), Q.cartesianOperator x (v x)⟫ =
      2 * π * ∫ r in (0 : ℝ)..R, r ^ 2 * ∫ θ in (0 : ℝ)..π,
        (∑ i, (∑ j, Q.sphericalMatrix r θ i j * c r θ j) *
          (∑ k, Q.sphericalMatrix r θ i k * d r θ k)) * sin θ := by
  have hrot : IsInvariantUnderAxisRotation
      fun x ↦ ⟪Q.cartesianOperator x (u x), Q.cartesianOperator x (v x)⟫ := by
    intro φ x
    by_cases hx : x ∈ symmetryAxis
    · simp only [axisRotation_of_mem_symmetryAxis hx]
    · have h (w : ℝ^3) := Q.cartesianOperator_axialRotation φ hx (axisRotation φ w)
      have hinv (w : ℝ^3) : (axialRotation φ).symm (axisRotation φ w) = w := by
        rw [← coe_axialRotation, LinearIsometryEquiv.symm_apply_apply]
      simp only [coe_axialRotation, hinv] at h
      simp only [hu φ x, hv φ x, h, inner_axisRotation_axisRotation]
  exact setIntegral_ball_eq_intervalIntegral hR hrot hint _ fun r hr ↦ by
    congr 1
    refine intervalIntegral_congr_Ioo pi_pos.le fun θ hθ ↦ ?_
    rw [hc r hr θ hθ, hd r hr θ hθ, inner_cartesianOperator_cartesianOperator_point Q hr.1 hθ]

/-! ### Frame coefficients of the basis functions -/

/-- The radial profile `Y(r) = l A s^(l-1) + B j_l(α s) / s`, `s = r / R`, of the meridional
basis function, in the form `l A s^(l-1) + B α (j_{l-1}(α s) + j_{l+1}(α s)) / (2l + 1)` that is
smooth on the whole line. -/
def basisRadialProfile (R : ℝ) (l : ℕ) (α r : ℝ) : ℝ :=
  l * besselBasisCoefficientA l α * (r / R) ^ (l - 1) +
    besselBasisCoefficientB l α * α / (2 * l + 1) *
      (sphericalBesselJ (l - 1) (α * (r / R)) + sphericalBesselJ (l + 1) (α * (r / R)))

/-- The polar profile `X(r) = A s^(l-1) + B (α j_{l-1}(α s) - l j_l(α s) / s) / (l (l + 1))` of
the meridional basis function, in the smooth form
`A s^(l-1) + B α ((l + 1) j_{l-1}(α s) - l j_{l+1}(α s)) / ((2l + 1) l (l + 1))`. -/
def basisPolarProfile (R : ℝ) (l : ℕ) (α r : ℝ) : ℝ :=
  besselBasisCoefficientA l α * (r / R) ^ (l - 1) +
    besselBasisCoefficientB l α * α / ((2 * l + 1) * (l * (l + 1))) *
      ((l + 1) * sphericalBesselJ (l - 1) (α * (r / R)) -
        l * sphericalBesselJ (l + 1) (α * (r / R)))

/-- The profile `Z(r) = √(2α/π) j_l(α r / R)` of the azimuthal basis function. -/
def basisAzimuthalProfile (R : ℝ) (l : ℕ) (α r : ℝ) : ℝ :=
  √(2 * α / π) * sphericalBesselJ l (α * (r / R))

/-- The radial factors of the frame coefficients of `besselBasis R k l α`; the meridional
root `α = 0` is the zero mode `e_z = cos θ e_r - sin θ e_θ`, with radial factors one. -/
def basisFrameRadial (R : ℝ) : ModeKind → ℕ → ℝ → ℝ → Fin 3 → ℝ
  | .meridional, l, α, r =>
      if α = 0 then ![1, 1, 0] else ![basisRadialProfile R l α r, basisPolarProfile R l α r, 0]
  | .azimuthal, l, α, r => ![0, 0, basisAzimuthalProfile R l α r]

/-- The angular factors `(S_l, S_l', 0)` (meridional) and `(0, 0, S_l')` (azimuthal) of the
frame coefficients. -/
def basisFrameAngular : ModeKind → ℕ → ℝ → Fin 3 → ℝ
  | .meridional, l, θ => ![zonalHarmonic l θ, zonalHarmonicDeriv l θ, 0]
  | .azimuthal, l, θ => ![0, 0, zonalHarmonicDeriv l θ]

/-- The parameters for which the frame coefficients describe the basis function: every
azimuthal `α`; for the meridional family a nonzero root of degree `l ≥ 1`, or the zero mode
`l = 1`, `α = 0`. -/
def BasisParameters : ModeKind → ℕ → ℝ → Prop
  | .meridional, l, α => 1 ≤ l ∧ (α = 0 → l = 1) ∧ (α ≠ 0 → boundaryFunction .meridional l α = 0)
  | .azimuthal, _, _ => True

/-- `j_l (α s) / s = α (j_{l-1} (α s) + j_{l+1} (α s)) / (2l + 1)` for `l ≥ 1`. -/
theorem sphericalBesselJ_mul_div {l : ℕ} (hl : 1 ≤ l) (α : ℝ) {s : ℝ} (hs : s ≠ 0) :
    sphericalBesselJ l (α * s) / s =
      α * (sphericalBesselJ (l - 1) (α * s) + sphericalBesselJ (l + 1) (α * s)) / (2 * l + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  have h := mul_sphericalBesselJ_add_sphericalBesselJ m (α * s)
  rw [Nat.add_sub_cancel, show m + 1 + 1 = m + 2 by ring]
  have hpos : (2 * ((m + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  push_cast at h ⊢
  linear_combination -h

/-- The basis function at a meridian point is the frame combination of its coefficients. -/
theorem besselBasis_point_eq_frame {R : ℝ} (hR : R ≠ 0) {k : ModeKind} {l : ℕ} {α : ℝ}
    (hk : BasisParameters k l α) {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    besselBasis R k l α (point r θ 0) =
      ∑ i, (basisFrameRadial R k l α r i * basisFrameAngular k l θ i) • frame θ 0 i := by
  have hs : r / R ≠ 0 := div_ne_zero hr hR
  cases k with
  | meridional =>
    obtain ⟨hl, h0, hroot⟩ := hk
    by_cases hα : α = 0
    · obtain rfl := h0 hα
      subst hα
      rw [besselBasis_meridional_zero]
      simp only [basisFrameRadial, basisFrameAngular, ↓reduceIte, Fin.sum_univ_three, frame,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, one_mul, zero_mul, zero_smul, add_zero]
      ext i
      fin_cases i <;> simp [zeroMode, zonalHarmonic, zonalHarmonicDeriv, legendre_one,
        radialFrame, polarFrame] <;> nlinarith [Real.sin_sq_add_cos_sq θ]
    · rw [besselBasis_meridional_point hR hα hl (hroot hα) hr θ 0]
      simp only [basisFrameRadial, hα, ↓reduceIte, basisFrameAngular, Fin.sum_univ_three, frame,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, zero_mul, zero_smul, add_zero]
      have hj := sphericalBesselJ_mul_div hl α hs
      have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
      congr 2
      · rw [basisRadialProfile, mul_div_assoc, hj]
        ring
      · rw [basisPolarProfile, show (l : ℝ) * sphericalBesselJ l (α * (r / R)) / (r / R) =
          l * (sphericalBesselJ l (α * (r / R)) / (r / R)) by ring, hj]
        field_simp
        ring
  | azimuthal =>
    rw [besselBasis_azimuthal_point hR]
    simp only [basisFrameRadial, basisFrameAngular, Fin.sum_univ_three, frame,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, zero_mul, zero_smul, zero_add, basisAzimuthalProfile]

/-- The basis functions are continuous. -/
theorem continuous_besselBasis (R : ℝ) (k : ModeKind) (l : ℕ) (α : ℝ) :
    Continuous (besselBasis R k l α) := by
  cases k with
  | meridional =>
    by_cases hα : α = 0
    · simp only [besselBasis, hα, ↓reduceIte]
      exact zeroMode_contDiff.continuous
    · simp only [besselBasis, hα, ↓reduceIte]
      exact continuous_const.smul (mode_contDiff R _ l α).continuous
  | azimuthal => exact continuous_const.smul (mode_contDiff R _ l α).continuous

/-- The angular factors are continuous. -/
theorem continuous_basisFrameAngular (k : ModeKind) (l : ℕ) (i : Fin 3) :
    Continuous fun θ ↦ basisFrameAngular k l θ i := by
  cases k <;> fin_cases i <;>
    simp only [basisFrameAngular, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  all_goals first
    | exact continuous_zonalHarmonic l
    | exact continuous_zonalHarmonicDeriv l
    | exact continuous_const

/-- The radial factors are smooth on the whole line. -/
theorem contDiff_basisFrameRadial (R : ℝ) (k : ModeKind) (l : ℕ) (α : ℝ) (i : Fin 3) :
    ContDiff ℝ ∞ fun r ↦ basisFrameRadial R k l α r i := by
  have hj (m : ℕ) : ContDiff ℝ ∞ fun r : ℝ ↦ sphericalBesselJ m (α * (r / R)) :=
    (contDiff_sphericalBesselJ m).comp (by fun_prop)
  cases k with
  | meridional =>
    by_cases hα : α = 0
    · fin_cases i <;> simp only [basisFrameRadial, hα, ↓reduceIte] <;> exact contDiff_const
    · fin_cases i <;>
        simp only [basisFrameRadial, hα, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, basisRadialProfile, basisPolarProfile]
      · exact (contDiff_const.mul ((contDiff_id.div_const R).pow _)).add
          (contDiff_const.mul ((hj _).add (hj _)))
      · exact (contDiff_const.mul ((contDiff_id.div_const R).pow _)).add
          (contDiff_const.mul ((contDiff_const.mul (hj _)).sub (contDiff_const.mul (hj _))))
      · exact contDiff_const
  | azimuthal =>
    fin_cases i <;>
      simp only [basisFrameRadial, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, basisAzimuthalProfile]
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_const.mul (hj l)

/-! ### Ball integrals of the basis functions -/

/-- The integral `∫₀^π aᵢ a'ᵢ sin θ` of the products of the angular factors. -/
def massAngularIntegral (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i : Fin 3) : ℝ :=
  ∫ θ in (0 : ℝ)..π, basisFrameAngular k l θ i * basisFrameAngular k' l' θ i * sin θ

/-- The radial integrand `r² ∑ᵢ Rᵢ R'ᵢ ∫₀^π aᵢ a'ᵢ sin θ` of the mass pairing. -/
def massRadialFunction (R : ℝ) (k : ModeKind) (l : ℕ) (α : ℝ) (k' : ModeKind) (l' : ℕ)
    (α' r : ℝ) : ℝ :=
  r ^ 2 * ∑ i, basisFrameRadial R k l α r i * basisFrameRadial R k' l' α' r i *
    massAngularIntegral k l k' l' i

/-- The mass pairing of two basis functions on `B(0, R)` is `2π ∫₀ᴿ massRadialFunction`. -/
theorem integral_ball_inner_besselBasis {R : ℝ} (hR : 0 < R) {k k' : ModeKind} {l l' : ℕ}
    {α α' : ℝ} (h : BasisParameters k l α) (h' : BasisParameters k' l' α') :
    ∫ x in ball (0 : ℝ^3) R, ⟪besselBasis R k l α x, besselBasis R k' l' α' x⟫ =
      2 * π * ∫ r in (0 : ℝ)..R, massRadialFunction R k l α k' l' α' r := by
  have hcont := (continuous_besselBasis R k l α).inner (𝕜 := ℝ)
    (continuous_besselBasis R k' l' α')
  rw [integral_ball_inner_eq_frame hR.le (besselBasis_isEquivariantUnderAxisRotation R k l α)
    (besselBasis_isEquivariantUnderAxisRotation R k' l' α')
    ((hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      ball_subset_closedBall)
    (fun r θ i ↦ basisFrameRadial R k l α r i * basisFrameAngular k l θ i)
    (fun r θ i ↦ basisFrameRadial R k' l' α' r i * basisFrameAngular k' l' θ i)
    (fun _ hr θ _ ↦ besselBasis_point_eq_frame hR.ne' h hr.1.ne' θ)
    (fun _ hr θ _ ↦ besselBasis_point_eq_frame hR.ne' h' hr.1.ne' θ)]
  congr 1
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  simp only [massRadialFunction, massAngularIntegral, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦ by
    exact (((continuous_const.mul (continuous_basisFrameAngular k l i)).mul
      (continuous_const.mul (continuous_basisFrameAngular k' l' i))).mul
        continuous_sin).intervalIntegrable _ _]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun θ _ ↦ by ring

/-- The pairing of two basis functions through the compensation matrix on `B(0, R)`, in the
frame coefficients. -/
theorem integral_ball_inner_besselBasis_cartesianOperator {M L : ℕ}
    (Q : CompensationCoefficients M L) {R : ℝ} (hR : 0 < R) {k k' : ModeKind} {l l' : ℕ}
    {α α' : ℝ} (h : BasisParameters k l α) (h' : BasisParameters k' l' α') :
    ∫ x in ball (0 : ℝ^3) R, ⟪besselBasis R k l α x,
        Q.cartesianOperator x (besselBasis R k' l' α' x)⟫ =
      2 * π * ∫ r in (0 : ℝ)..R, r ^ 2 * ∫ θ in (0 : ℝ)..π,
        (∑ i, ∑ j, (basisFrameRadial R k l α r i * basisFrameAngular k l θ i) *
          Q.sphericalMatrix r θ i j *
            (basisFrameRadial R k' l' α' r j * basisFrameAngular k' l' θ j)) * sin θ :=
  integral_ball_inner_cartesianOperator_eq_frame Q hR.le
    (besselBasis_isEquivariantUnderAxisRotation R k l α)
    (besselBasis_isEquivariantUnderAxisRotation R k' l' α')
    (continuous_besselBasis R k l α) (continuous_besselBasis R k' l' α') _ _
    (fun _ hr θ _ ↦ besselBasis_point_eq_frame hR.ne' h hr.1.ne' θ)
    (fun _ hr θ _ ↦ besselBasis_point_eq_frame hR.ne' h' hr.1.ne' θ)

/-! ### Separation of the compensation pairing -/

/-- The stored entry `compensationSlot i j` of the symmetric matrix at row `i`, column `j`. -/
def compensationSlot (i j : Fin 3) : Fin 6 :=
  (![![0, 1, 2], ![1, 3, 4], ![2, 4, 5]] : Fin 3 → Fin 3 → Fin 6) i j

/-- Reading a matrix reconstructed from its six symmetric entries selects the entry indexed by
`compensationSlot`. -/
theorem symmetricMatrixFromSix_apply (e : Fin 6 → ℝ) (i j : Fin 3) :
    symmetricMatrixFromSix e i j = e (compensationSlot i j) := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The angular integral `∫₀^π aᵢ a'ⱼ Θₙ sin θ` of the angular factors against the `n`th
angular mode of the stored entry at row `i`, column `j`. -/
def compensationAngularIntegral (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3)
    (n : ℕ) : ℝ :=
  ∫ θ in (0 : ℝ)..π, basisFrameAngular k l θ i * basisFrameAngular k' l' θ j *
    compensationAngularMode (compensationSlot i j) n θ * sin θ

/-- The radial integrand of the compensation pairing on `B(0, 32)`:
`r² ∑ᵢⱼ Rᵢ R'ⱼ ∑ₘₙ qₘₙ ρₘ(π r / 64) ∫₀^π aᵢ a'ⱼ Θₙ sin θ`. -/
def compensationRadialFunction {M L : ℕ} (Q : CompensationCoefficients M L) (k : ModeKind)
    (l : ℕ) (α : ℝ) (k' : ModeKind) (l' : ℕ) (α' r : ℝ) : ℝ :=
  r ^ 2 * ∑ i, ∑ j, basisFrameRadial 32 k l α r i * basisFrameRadial 32 k' l' α' r j *
    ∑ m : Fin M, ∑ n : Fin L, Q.coefficient (compensationSlot i j) m n *
      compensationRadialMode (compensationSlot i j) m (π * r / 64) *
        compensationAngularIntegral k l k' l' i j n

/-- The radial integrand of the compensation pairing is smooth. -/
theorem contDiff_compensationRadialFunction {M L : ℕ} (Q : CompensationCoefficients M L)
    (k : ModeKind) (l : ℕ) (α : ℝ) (k' : ModeKind) (l' : ℕ) (α' : ℝ) :
    ContDiff ℝ ∞ (compensationRadialFunction Q k l α k' l' α') := by
  unfold compensationRadialFunction
  refine (contDiff_id.pow 2).mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_)
  refine ((contDiff_basisFrameRadial 32 k l α i).mul (contDiff_basisFrameRadial 32 k' l' α' j)).mul
    (ContDiff.sum fun m _ ↦ ContDiff.sum fun n _ ↦ ?_)
  exact (contDiff_const.mul ((contDiff_compensationRadialMode _ m).comp (by fun_prop))).mul
    contDiff_const

/-- The ball integral of the compensation pairing of two basis functions is the integral of
the radial integrand: `∫_{B(0,32)} ⟪ψ, Q ψ'⟫ = 2π ∫₀³² compensationRadialFunction`. -/
theorem integral_ball_inner_besselBasis_cartesianOperator_eq_radial {M L : ℕ}
    (Q : CompensationCoefficients M L) {k k' : ModeKind} {l l' : ℕ} {α α' : ℝ}
    (h : BasisParameters k l α) (h' : BasisParameters k' l' α') :
    ∫ x in ball (0 : ℝ^3) 32, ⟪besselBasis 32 k l α x,
        Q.cartesianOperator x (besselBasis 32 k' l' α' x)⟫ =
      2 * π * ∫ r in (0 : ℝ)..32, compensationRadialFunction Q k l α k' l' α' r := by
  rw [integral_ball_inner_besselBasis_cartesianOperator Q (by norm_num) h h']
  congr 1
  refine intervalIntegral_congr_Ioo (by norm_num) fun r hr ↦ ?_
  simp only [compensationRadialFunction]
  congr 1
  have hentry (θ : ℝ) (i j : Fin 3) : Q.sphericalMatrix r θ i j =
      ∑ m : Fin M, ∑ n : Fin L, Q.coefficient (compensationSlot i j) m n *
        compensationRadialMode (compensationSlot i j) m (π * r / 64) *
          compensationAngularMode (compensationSlot i j) n θ := by
    simp only [CompensationCoefficients.sphericalMatrix, symmetricMatrixFromSix_apply,
      CompensationCoefficients.sphericalEntry, hr.2.le, ↓reduceIte,
      CompensationCoefficients.normalizedEntry]
  set C : Fin 3 × Fin 3 × Fin M × Fin L → ℝ := fun p ↦
    basisFrameRadial 32 k l α r p.1 * basisFrameRadial 32 k' l' α' r p.2.1 *
      (Q.coefficient (compensationSlot p.1 p.2.1) p.2.2.1 p.2.2.2 *
        compensationRadialMode (compensationSlot p.1 p.2.1) p.2.2.1 (π * r / 64)) with hC
  set g : Fin 3 × Fin 3 × Fin M × Fin L → ℝ → ℝ := fun p θ ↦
    basisFrameAngular k l θ p.1 * basisFrameAngular k' l' θ p.2.1 *
      compensationAngularMode (compensationSlot p.1 p.2.1) p.2.2.2 θ * sin θ with hg
  have hpt (θ : ℝ) : (∑ i, ∑ j, (basisFrameRadial 32 k l α r i * basisFrameAngular k l θ i) *
      Q.sphericalMatrix r θ i j *
        (basisFrameRadial 32 k' l' α' r j * basisFrameAngular k' l' θ j)) * sin θ =
      ∑ p, C p * g p θ := by
    simp only [hentry, Fintype.sum_prod_type, hC, hg, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  have hgc (p : Fin 3 × Fin 3 × Fin M × Fin L) : Continuous (g p) :=
    (((continuous_basisFrameAngular k l p.1).mul (continuous_basisFrameAngular k' l' p.2.1)).mul
      ((contDiff_compensationAngularMode _ _).continuous)).mul continuous_sin
  rw [intervalIntegral.integral_congr fun θ _ ↦ hpt θ,
    intervalIntegral.integral_finsetSum (f := fun p θ ↦ C p * g p θ) fun p _ ↦
      (continuous_const.mul (hgc p)).intervalIntegrable _ _]
  simp only [intervalIntegral.integral_const_mul, Fintype.sum_prod_type, hC, hg,
    compensationAngularIntegral]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

end NavierStokes.Nonuniqueness.Ball
