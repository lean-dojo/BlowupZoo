/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Analysis.FarFieldCalculus
public import BoussinesqBlowup.Boundary.Interfaces.HolderFarFieldCertificates

/-!
# The decay bounds (8.52) of the profile velocity from the polar form (8.51)

## Motivation

Why do the first and second derivatives of the numerical stream decay like `|x|^{1+ᾱ}` and
`|x|^{ᾱ}` outside the inner box, Supplementary material I (8.52), so that the far-field
certificates can use one coefficient for each? (step 4 of the outline, the bootstrap; question
`bb-steps`)

## The idea

Chen and Hou, Supplementary material I, Section 8.6. Outside the inner box `[0, Y₂]²` the
piecewise polynomial part of the profile vanishes and the numerical stream is
`φ̄^N = r^{2+ᾱ} f̄(β)`, `β = arctan(x₂/x₁)` (8.51). The paper obtains (8.52) from the formulas
`∂ₓ = cos β ∂ᵣ - (sin β / r) ∂_β`, `∂_y = sin β ∂ᵣ + (cos β / r) ∂_β`, the triangle inequality and
the piecewise bounds of `∂_β^i f̄` of Part II, Appendices C.2 and C.3. With `m = 2 + ᾱ`:

* `ū^N₁ = -∂₂φ̄^N = r^{1+ᾱ} H₁(β)` with `H₁ = -(m sin β f̄ + cos β f̄')`, and
  `ū^N₂ = ∂₁φ̄^N = r^{1+ᾱ} H₂(β)` with `H₂ = m cos β f̄ - sin β f̄'`;
* `∂₁ū^N_k = r^{ᾱ} ((1 + ᾱ) cos β Hₖ - sin β Hₖ')` and
  `∂₂ū^N_k = r^{ᾱ} ((1 + ᾱ) sin β Hₖ + cos β Hₖ')`.

The bounds are taken on each signed factor, after forming its sum on the angular cell.
`PolarStream.signedFactors_le_raw` also permits the triangle bounds from the three raw spline
derivatives. Taking the angular maxima then gives (8.52) with coefficients `aₖ` and `a_{jk}`.

The angular profile needs no regularity hypothesis: on `(0, π/2)` it is
`f̄(β) = φ̄^N(R cos β, R sin β) / R^{2+ᾱ}` for one radius `R > Y₂ √2`, and `φ̄^N` is of class
`C⁴` on the closed upper half-plane (`FrozenProfile.Spec`).

## Main results

* `FrozenProfile.Spec.contDiffOn_angular`: an angular profile `f` with
  `φ̄^N = |x|^{2+ᾱ} f(β)` outside `[0, Y₂]²` is of class `C⁴` on `(0, π/2)` (all profiles with
  `FrozenProfile.Spec`, all `Y₂`).
* `ProfileVelocityBounds.value_le`: `|ū^N_k(x)| ≤ aₖ |x|^{1+ᾱ}` outside `[0, Y₂]²`, the first
  derivatives in (8.52) (same hypotheses and `ProfileVelocityBounds`, all `k`).
* `ProfileVelocityBounds.gradient_le`: `|∂ⱼū^N_k(x)| ≤ a_{jk} |x|^{ᾱ}` outside `[0, Y₂]²`, the
  second derivatives in (8.52) (same hypotheses, all `j`, `k`).
* `isOpen_farRegion`: the points of the quadrant outside `[0, Y]²` form an open set (all `Y`).

## Relations

The hypothesis `ProfileVelocityBounds` uses the signed factors of `Analysis/PolarStreamJet.lean`.
The polar
derivatives are `partialDeriv_zero_norm_rpow_mul_arctan` and
`partialDeriv_one_norm_rpow_mul_arctan` (`Analysis/FarFieldCalculus.lean`); the passage between
the derivatives within the closed upper half-plane and the plain ones uses
`PDE.partialDerivWithin_of_mem_nhds` and `PDE.partialDeriv_congr_nhds` of PDEAtlas.

`Stability/FarFieldGlue.lean` uses `ProfileVelocityBounds.value_le` and
`ProfileVelocityBounds.gradient_le` for the bounds of the velocity of the far-field, far-pair and
separated-pair certificates (`ProfileVelocityBounds.velocity_le`, `farField`, `farPair`,
`separatedPair`).

## What stays open

`ProfileVelocityBounds` is a hypothesis: the polar form (8.51) of the stored profile, the bounds
of its angular profile and the comparisons at each angle are stored data and checks of the
computed profile. No value of them is computed here; the paper prints none.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, Supplementary material I, Section 8.6,
  (8.51)-(8.52), and *II: Rigorous Numerics*, arXiv:2305.05660, Appendices C.2 and C.3.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Real Set Filter Topology PolarStream

set_option linter.missingDocs true

/-- The points of the open quadrant outside the box `[0, Y]²` form an open set. -/
theorem isOpen_farRegion (Y : ℝ) : IsOpen (farRegion Y) := by
  have h0 : Continuous fun y : ℝ^2 ↦ y 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1 : Continuous fun y : ℝ^2 ↦ y 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
  exact ((isOpen_lt continuous_const h0).inter (isOpen_lt continuous_const h1)).inter
    ((isOpen_lt continuous_const h0).union (isOpen_lt continuous_const h1))

variable {P : FrozenProfile} {Y₂ : ℝ}

/-- At a sufficiently large radius the whole open quadrant arc is outside a prescribed square.
The closed arc remains in the upper half-plane and reaches the physical vertical axis. -/
theorem exists_exterior_polar_arc (Y₂ : ℝ) : ∃ R : ℝ, 0 < R ∧ ∃ γ : ℝ → ℝ^2,
    ContDiff ℝ 4 γ ∧ (∀ β, ‖γ β‖ = R) ∧ γ (π / 2) = !₂[0, R] ∧
    (∀ β ∈ Icc 0 (π / 2), 0 ≤ γ β 1) ∧ (∀ β ∈ Ioo 0 (π / 2), γ β ∈ farRegion Y₂) ∧
    (∀ β ∈ Ioo 0 (π / 2), arctan (γ β 1 / γ β 0) = β) := by
  set R : ℝ := 2 * |Y₂| + 2 with hR_def
  have hR : 0 < R := by positivity
  set γ : ℝ → ℝ^2 := fun β ↦
    (R * cos β) • EuclideanSpace.single 0 1 + (R * sin β) • EuclideanSpace.single 1 1 with hγ_def
  have hγ0 : ∀ β, γ β 0 = R * cos β := fun β ↦ by simp [γ]
  have hγ1 : ∀ β, γ β 1 = R * sin β := fun β ↦ by simp [γ]
  have hnorm : ∀ β, ‖γ β‖ = R := fun β ↦ by
    rw [norm_eq_sqrt_coord, hγ0, hγ1, mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one,
      Real.sqrt_sq hR.le]
  have hmem : ∀ β ∈ Ioo 0 (π / 2), γ β ∈ farRegion Y₂ := by
    intro β hβ
    have hc : 0 < cos β := cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, pi_pos], hβ.2⟩
    have hs : 0 < sin β := sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, pi_pos])
    refine ⟨⟨by rw [hγ0]; positivity, by rw [hγ1]; positivity⟩, ?_⟩
    rw [hγ0, hγ1]
    by_contra h
    simp only [not_or, not_lt] at h
    have h1 := cos_sq_add_sin_sq β
    have hY : Y₂ ≤ |Y₂| := le_abs_self Y₂
    have ha : 0 ≤ |Y₂| := abs_nonneg Y₂
    nlinarith
  have harc : ∀ β ∈ Ioo 0 (π / 2), arctan (γ β 1 / γ β 0) = β := by
    intro β hβ
    rw [hγ0, hγ1, mul_div_mul_left _ _ hR.ne', ← tan_eq_sin_div_cos,
      arctan_tan (by linarith [hβ.1, pi_pos]) hβ.2]
  have hγc : ContDiff ℝ 4 γ := by
    simp only [hγ_def]
    fun_prop
  refine ⟨R, hR, γ, hγc, hnorm, ?_, ?_, hmem, harc⟩
  · ext k
    fin_cases k <;> simp [hγ0, hγ1]
  · intro β hβ
    rw [hγ1]
    exact mul_nonneg hR.le (sin_nonneg_of_nonneg_of_le_pi hβ.1 (by linarith [hβ.2, pi_pos]))

/-- **The angular profile of the far field is regular**: if `φ̄^N(x) = |x|^{2+ᾱ} f(β)`,
`β = arctan(x₂/x₁)`, outside `[0, Y₂]²`, then `f` is of class `C⁴` on `(0, π/2)`. Proof: on that
interval `f(β) = φ̄^N(R cos β, R sin β) / R^{2+ᾱ}` with `R = 2 |Y₂| + 2`, whose points lie outside
the box, and `φ̄^N` is of class `C⁴` on the closed upper half-plane. -/
theorem FrozenProfile.Spec.contDiffOn_angular (hP : P.Spec) {f : ℝ → ℝ}
    (hf : ∀ x ∈ farRegion Y₂, P.numericalStream x =
      ‖x‖ ^ (2 + P.farFieldExponent) * f (arctan (x 1 / x 0))) :
    ContDiffOn ℝ 4 f (Ioo 0 (π / 2)) := by
  obtain ⟨R, hR, γ, hγc, hnorm, -, -, hmem, harc⟩ := exists_exterior_polar_arc Y₂
  have heq : EqOn f (fun β ↦ P.numericalStream (γ β) / R ^ (2 + P.farFieldExponent))
      (Ioo 0 (π / 2)) := by
    intro β hβ
    simp only
    rw [hf _ (hmem β hβ), hnorm, harc β hβ,
      mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hR _).ne']
  have hφ : ContDiffOn ℝ 4 P.numericalStream {y | 0 ≤ y 1} :=
    hP.numericalStream_regular.contDiffOn
  exact ((hφ.comp hγc.contDiffOn fun β hβ ↦ (hmem β hβ).1.2.le).div_const _).congr heq

namespace ProfileVelocityBounds

variable {a : ProfileVelocityBudget} {bF : FarFieldBudget} {bS : SeparatedPairBudget}
  {Y : ℝ}

private theorem hasDerivAt_velocityFactor {f : ℝ → ℝ} {α β : ℝ}
    (hf : HasDerivAt f (deriv f β) β) (hf' : HasDerivAt (deriv f) (deriv (deriv f) β) β)
    (k : Fin 2) : HasDerivAt (velocityFactor f α k) (velocityFactorDeriv f α k β) β := by
  fin_cases k
  · have := ((((hasDerivAt_sin β).const_mul (2 + α)).mul hf).add
      ((hasDerivAt_cos β).mul hf')).neg
    convert this using 1
    · funext t; simp [velocityFactor]
    · simp [velocityFactorDeriv]; ring
  · have := (((hasDerivAt_cos β).const_mul (2 + α)).mul hf).sub ((hasDerivAt_sin β).mul hf')
    convert this using 1
    · funext t; simp [velocityFactor]
    · simp [velocityFactorDeriv]; ring

/-- The angle of an open quadrant point lies strictly between the axes. -/
theorem angle_mem_Ioo_of_mem_quadrant {x : ℝ^2} (hx : x ∈ quadrant) :
    arctan (x 1 / x 0) ∈ Ioo 0 (π / 2) :=
  ⟨arctan_pos.2 (div_pos hx.2 hx.1), arctan_lt_pi_div_two _⟩

private theorem hasDerivAt_angular (hP : P.Spec) {f : ℝ → ℝ}
    (hf : ∀ x ∈ farRegion Y₂, P.numericalStream x =
      ‖x‖ ^ (2 + P.farFieldExponent) * f (arctan (x 1 / x 0))) {β : ℝ}
    (hβ : β ∈ Ioo 0 (π / 2)) :
    HasDerivAt f (deriv f β) β ∧ HasDerivAt (deriv f) (deriv (deriv f) β) β := by
  have hc := hP.contDiffOn_angular hf
  have hn := isOpen_Ioo.mem_nhds hβ
  refine ⟨((hc.differentiableOn (by norm_num)) β hβ |>.differentiableAt hn).hasDerivAt, ?_⟩
  exact (((hc.deriv_of_isOpen isOpen_Ioo (m := 3) (by norm_num)).differentiableOn
    (by norm_num)) β hβ |>.differentiableAt hn).hasDerivAt

/-- Differentiating the exterior homogeneous stream gives the signed angular velocity factor. -/
theorem numericalVelocity_eq_polar (hP : P.Spec) {f : ℝ → ℝ}
    (hf : ∀ x ∈ farRegion Y₂, P.numericalStream x =
      ‖x‖ ^ (2 + P.farFieldExponent) * f (arctan (x 1 / x 0))) {x : ℝ^2}
    (hx : x ∈ farRegion Y₂) (k : Fin 2) :
    P.numericalVelocity x k = ‖x‖ ^ (1 + P.farFieldExponent) *
      velocityFactor f P.farFieldExponent k (arctan (x 1 / x 0)) := by
  set α := P.farFieldExponent with hα_def
  have hd := (hasDerivAt_angular hP hf (angle_mem_Ioo_of_mem_quadrant hx.1)).1
  have hG : P.numericalStream =ᶠ[𝓝 x] fun w ↦ ‖w‖ ^ (2 + α) * f (arctan (w 1 / w 0)) :=
    Filter.eventually_of_mem ((isOpen_farRegion Y₂).mem_nhds hx) fun w hw ↦ hf w hw
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem
    (show x ∈ Boussinesq.upperHalfPlane from hx.1.2)
  have h2 : (2 + α) - 1 = 1 + α := by ring
  fin_cases k
  · simp only [FrozenProfile.numericalVelocity, PiLp.toLp_apply]
    rw [PDE.partialDerivWithin_of_mem_nhds 1 hH, PDE.partialDeriv_congr_nhds 1 hG,
      partialDeriv_one_norm_rpow_mul_arctan hx.1.1 hd, h2]
    simp only [velocityFactor, Fin.zero_eta, Matrix.cons_val_zero]
    ring
  · simp only [FrozenProfile.numericalVelocity, PiLp.toLp_apply]
    rw [PDE.partialDerivWithin_of_mem_nhds 0 hH, PDE.partialDeriv_congr_nhds 0 hG,
      partialDeriv_zero_norm_rpow_mul_arctan hx.1.1 hd, h2]
    simp [velocityFactor]

private theorem numericalVelocityDeriv_eq_polar (hP : P.Spec) {f : ℝ → ℝ}
    (hf : ∀ x ∈ farRegion Y₂, P.numericalStream x =
      ‖x‖ ^ (2 + P.farFieldExponent) * f (arctan (x 1 / x 0))) {x : ℝ^2}
    (hx : x ∈ farRegion Y₂) (j k : Fin 2) :
    P.numericalVelocityDeriv j k x = ‖x‖ ^ P.farFieldExponent *
      gradientFactor f P.farFieldExponent j k (arctan (x 1 / x 0)) := by
  set α := P.farFieldExponent with hα_def
  obtain ⟨hd, hd'⟩ := hasDerivAt_angular hP hf (angle_mem_Ioo_of_mem_quadrant hx.1)
  have hV := hasDerivAt_velocityFactor (α := α) hd hd' k
  have hG : (fun w ↦ P.numericalVelocity w k) =ᶠ[𝓝 x]
      fun w ↦ ‖w‖ ^ (1 + α) * velocityFactor f α k (arctan (w 1 / w 0)) :=
    Filter.eventually_of_mem ((isOpen_farRegion Y₂).mem_nhds hx) fun w hw ↦
      numericalVelocity_eq_polar hP hf hw k
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem
    (show x ∈ Boussinesq.upperHalfPlane from hx.1.2)
  have h2 : (1 + α) - 1 = α := by ring
  rw [FrozenProfile.numericalVelocityDeriv, PDE.partialDerivWithin_of_mem_nhds j hH,
    PDE.partialDeriv_congr_nhds j hG]
  have e0 := partialDeriv_zero_norm_rpow_mul_arctan (p := 1 + α) hx.1.1 hV
  have e1 := partialDeriv_one_norm_rpow_mul_arctan (p := 1 + α) hx.1.1 hV
  rw [h2] at e0 e1
  unfold gradientFactor
  fin_cases j
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    rw [e0]
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [e1]

/-- **The decay of the profile velocity is proved**, Supplementary material I (8.52) for the
first derivatives of `φ̄^N`: outside `[0, Y₂]²`, `|ū^N_k(x)| ≤ aₖ |x|^{1+ᾱ}`. Proof:
`ū^N_k = |x|^{1+ᾱ} Hₖ(β)` from the polar form (8.51) and the formulas of the derivatives in polar
coordinates. The angular cell height bounds `|Hₖ(β)|`, and `value_ge` bounds that height by `aₖ`. -/
theorem value_le (hP : P.Spec) (hV : ProfileVelocityBounds P a bF Y Y₂) :
    ∀ x ∈ farRegion Y₂, ∀ k,
      |P.numericalVelocity x k| ≤ a.value k * ‖x‖ ^ (1 + P.farFieldExponent) := by
  intro x hx k
  have hθ := angle_mem_Ioo_of_mem_quadrant hx.1
  have hval := (hV.angular_le _ hθ).1 k
  have hr : 0 < ‖x‖ ^ (1 + P.farFieldExponent) :=
    Real.rpow_pos_of_pos (norm_pos_iff.2 fun h ↦ by simpa [h] using hx.1.1) _
  rw [numericalVelocity_eq_polar hP hV.polar hx, abs_mul, abs_of_pos hr, mul_comm]
  exact mul_le_mul_of_nonneg_right (hval.trans (hV.value_ge _ hθ k)) hr.le

/-- The radial quotient and horizontal quotient use the signed first derivatives of the same
polar stream. Dividing by the horizontal coordinate costs the direction cosine, not a uniform
gradient bound from a different angular cell. -/
theorem polarVelocityQuotients (hP : P.Spec) (hV : ProfileVelocityBounds P a bF Y Y₂)
    {x : ℝ^2} (hx : x ∈ farRegion Y₂) :
    let β := arctan (x 1 / x 0)
    |P.numericalVelocity x 0 / x 0| = |velocityFactor a.angularProfile P.farFieldExponent 0 β| /
      cos β * ‖x‖ ^ P.farFieldExponent ∧
      |P.numericalVelocity x 1| / ‖x‖ ≤ a.angularValueCap 1 β * ‖x‖ ^ P.farFieldExponent := by
  dsimp only
  have hx₀ := hx.1.1
  have hr : 0 < ‖x‖ := norm_pos_iff.2 fun h ↦ by simp [h] at hx₀
  have hcos : cos (arctan (x 1 / x 0)) = x 0 / ‖x‖ := by
    rw [norm_eq_sqrt_coord]; exact PDE.Analysis.cos_arctan_div hx₀
  have hpow : ‖x‖ ^ (1 + P.farFieldExponent) = ‖x‖ * ‖x‖ ^ P.farFieldExponent := by
    rw [Real.rpow_add hr, Real.rpow_one]
  have hα := Real.rpow_pos_of_pos hr P.farFieldExponent
  simp only [numericalVelocity_eq_polar hP hV.polar hx, hpow, abs_div, abs_mul,
    abs_of_pos hr, abs_of_pos hx₀, abs_of_pos hα, hcos]
  constructor
  · field_simp [hx₀.ne', hr.ne']
  · rw [div_le_iff₀ hr]
    have hh := (hV.angular_le _ (angle_mem_Ioo_of_mem_quadrant hx.1)).1 1
    nlinarith only [mul_le_mul_of_nonneg_left hh (mul_pos hr hα).le]

/-- Before taking an angular maximum, the polar Hessian gives the height in this cell. -/
theorem angularGradient_le (hP : P.Spec) (hV : ProfileVelocityBounds P a bF Y Y₂) :
    ∀ x ∈ farRegion Y₂, ∀ j k, |P.numericalVelocityDeriv j k x| ≤
      a.angularGradientCap j k (arctan (x 1 / x 0)) * ‖x‖ ^ P.farFieldExponent := by
  intro x hx j k
  set α := P.farFieldExponent with hα_def
  set β := arctan (x 1 / x 0) with hβ_def
  have hθ := angle_mem_Ioo_of_mem_quadrant hx.1
  have hgrad := (hV.angular_le _ hθ).2 j k
  have hr : 0 < ‖x‖ ^ α :=
    Real.rpow_pos_of_pos (norm_pos_iff.2 fun h ↦ by simpa [h] using hx.1.1) _
  rw [numericalVelocityDeriv_eq_polar hP hV.polar hx, abs_mul, abs_of_pos hr, mul_comm]
  exact mul_le_mul_of_nonneg_right hgrad hr.le

/-- **The decay of the gradient of the profile velocity is proved**, Supplementary material I
(8.52) for the second derivatives of `φ̄^N`: outside `[0, Y₂]²`,
`|∂ⱼū^N_k(x)| ≤ a_{jk} |x|^{ᾱ}`. Proof: `∂ⱼū^N_k = |x|^{ᾱ} ((1 + ᾱ) cos β Hₖ - sin β Hₖ')`
(`j = 1`) and `|x|^{ᾱ} ((1 + ᾱ) sin β Hₖ + cos β Hₖ')` (`j = 2`) from the polar form; the
cell height bounds the signed angular factor and `gradient_ge` bounds that height by `a_{jk}`. -/
theorem gradient_le (hP : P.Spec) (hV : ProfileVelocityBounds P a bF Y Y₂) :
    ∀ x ∈ farRegion Y₂, ∀ j k,
      |P.numericalVelocityDeriv j k x| ≤ a.gradient j k * ‖x‖ ^ P.farFieldExponent := by
  intro x hx j k
  exact (hV.angularGradient_le hP x hx j k).trans (mul_le_mul_of_nonneg_right
    (hV.gradient_ge _ (angle_mem_Ioo_of_mem_quadrant hx.1) j k)
    (Real.rpow_nonneg (norm_nonneg _) _))

end ProfileVelocityBounds

end Boussinesq.BoundaryBlowup
