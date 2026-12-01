/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Calculus.SymbolDecay
public import PDE.CoordinateSystems.Axisymmetric.Isometry
public import NavierStokes.Nonuniqueness.Profile.FrozenCandidate
import PDE.Analysis.Calculus.DSlope.Cubic
import PDE.Analysis.Calculus.Parity
import PDE.Fluid.Incompressible.DistributionalDivergence
import PDE.Fluid.Incompressible.DivergenceLimits

/-!
# Far field of the finite candidate

Each mode of the Cartesian candidate is a physical radial factor `F(‖x‖)` times a smooth kernel
of the normalized point, with `F(r) = cos β · ∑ₘ cₘ sin((2m+1)β)` and `β = arctan(r / scale)`.
In the inverted radius `t = 1/r`, `β = π/2 - arctan(scale · t)`, so `F(r) = ψ(1/r)` with `ψ`
smooth on all of `ℝ` and odd, because `sin((2m+1)β)` is symmetric about `β = π/2`. Hence
`ψ(t) = a t + t³ ω(t)` with `ω` smooth and `a = scale · ∑ₘ cₘ sin((2m+1)π/2)`.

Replacing every radial factor by `a / r` gives the angular datum `A`, homogeneous of degree zero,
and the far field `‖x‖⁻¹ A(x)`. The difference between the candidate and its far field has
symbol decay of order `-3` and the candidate itself of order `-1`: every derivative of order
`k` of the difference is `O(‖x‖^{-3-k})` and of the candidate `O(‖x‖^{-1-k})` (Hou, Wang and Yang,
arXiv:2509.25116v3, (1.14)–(1.15)). The far field is the limit of the dilated candidates
`R Ū(R x)` under the majorant `C / ‖x‖`, so it is distributionally divergence free, as in (1.8).

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3).
  Assumption 1: the far-field conditions (1.14) and (1.15), with the divergence constraint (1.8).
-/

@[expose] public noncomputable section

open Filter Set MeasureTheory NormedSpace Polynomial
open PDE.Analysis (HasSymbolDecay hasSymbolDecay_inv_norm hasSymbolDecay_comp_inv_norm
  hasSymbolDecay_comp_normalize)
open scoped ContDiff Topology Real BigOperators

namespace NavierStokes.SpectralProfile

/-! ### The radial factor in the inverted radius -/

/-- The physical radial factor `cos β · ∑ₘ cₘ sin((2m+1)β)` written in the inverted radius
`t = 1 / r`, where `β = π/2 - arctan(scale · t)`. -/
def invertedRadialMode {M : ℕ} (scale : ℝ) (c : Fin M → ℝ) (t : ℝ) : ℝ :=
  Real.cos (π / 2 - Real.arctan (scale * t)) *
    oddSineEvaluation M (π / 2 - Real.arctan (scale * t)) c

/-- The coefficient `scale · ∑ₘ cₘ sin((2m+1)π/2)` of the leading far-field term `a / r`. -/
def farFieldCoefficient {M : ℕ} (scale : ℝ) (c : Fin M → ℝ) : ℝ :=
  scale * oddSineEvaluation M (π / 2) c

/-- The inverted radial factor is smooth on the whole line. -/
theorem contDiff_invertedRadialMode {M : ℕ} (scale : ℝ) (c : Fin M → ℝ) :
    ContDiff ℝ ∞ (invertedRadialMode scale c) := by
  have hβ : ContDiff ℝ ∞ (fun t : ℝ ↦ π / 2 - Real.arctan (scale * t)) :=
    contDiff_const.sub (contDiff_const.mul contDiff_id).arctan
  exact (contDiff_compactifiedRadialMode c).comp hβ

/-- For positive radius the physical radial factor is the inverted factor at `1 / r`. -/
theorem physicalRadialMode_eq_invertedRadialMode {M : ℕ} {scale : ℝ} (hscale : 0 < scale)
    (c : Fin M → ℝ) {r : ℝ} (hr : 0 < r) :
    physicalRadialMode scale c r = invertedRadialMode scale c r⁻¹ := by
  have h := Real.arctan_inv_of_pos (x := scale * r⁻¹) (by positivity)
  rw [show (scale * r⁻¹)⁻¹ = r / scale by field_simp] at h
  simp only [physicalRadialMode, invertedRadialMode, h]

/-- Every odd radial sine mode is symmetric about `π / 2`. -/
theorem oddSineMode_pi_div_two_add (m : ℕ) (γ : ℝ) :
    oddSineMode m (π / 2 + γ) = oddSineMode m (π / 2 - γ) := by
  have hcos : Real.cos ((2 * (m : ℝ) + 1) * (π / 2)) = 0 := by
    rw [show (2 * (m : ℝ) + 1) * (π / 2) = (m : ℝ) * π + π / 2 by ring,
      Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
  simp only [oddSineMode, mul_add, mul_sub, Real.sin_add, Real.sin_sub, hcos, zero_mul,
    add_zero, sub_zero]

/-- The inverted radial factor is odd. -/
theorem invertedRadialMode_neg {M : ℕ} (scale : ℝ) (c : Fin M → ℝ) (t : ℝ) :
    invertedRadialMode scale c (-t) = -invertedRadialMode scale c t := by
  set γ := Real.arctan (scale * t)
  have hf : oddSineEvaluation M (π / 2 + γ) c = oddSineEvaluation M (π / 2 - γ) c := by
    simp only [oddSineEvaluation, LinearMap.coe_mk, AddHom.coe_mk, oddSineMode_pi_div_two_add]
  have hc₁ : Real.cos (π / 2 + γ) = -Real.sin γ := by
    rw [add_comm]
    exact Real.cos_add_pi_div_two γ
  have hc₂ : Real.cos (π / 2 - γ) = Real.sin γ := Real.cos_pi_div_two_sub γ
  simp only [invertedRadialMode, mul_neg, Real.arctan_neg, sub_neg_eq_add]
  rw [← hc₂] at hc₁
  rw [hf, hc₁]
  ring

/-- The inverted radial factor vanishes at the origin. -/
theorem invertedRadialMode_zero {M : ℕ} (scale : ℝ) (c : Fin M → ℝ) :
    invertedRadialMode scale c 0 = 0 := by
  simp only [invertedRadialMode, mul_zero, Real.arctan_zero, sub_zero, Real.cos_pi_div_two,
    zero_mul]

/-- The slope of the inverted radial factor at the origin is the far-field coefficient. -/
theorem hasDerivAt_invertedRadialMode_zero {M : ℕ} (scale : ℝ) (c : Fin M → ℝ) :
    HasDerivAt (invertedRadialMode scale c) (farFieldCoefficient scale c) 0 := by
  have hu : HasDerivAt (fun t : ℝ ↦ π / 2 - Real.arctan (scale * t)) (-scale) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_mul scale).arctan).const_sub (π / 2)
    simpa using h
  have hcos := (Real.hasDerivAt_cos (π / 2 - Real.arctan (scale * 0))).comp 0 hu
  have hsin := (hasDerivAt_oddSineEvaluation M c (π / 2 - Real.arctan (scale * 0))).comp 0 hu
  have h := hcos.mul hsin
  convert h using 1
  · rfl
  · simp only [farFieldCoefficient, mul_zero, Real.arctan_zero, sub_zero, Real.sin_pi_div_two,
      Real.cos_pi_div_two, Function.comp_apply, zero_mul, add_zero]
    ring

/-- The cubic factor `ω` of `ψ(t) - a t = t³ ω(t)`. -/
def farRemainderFactor {M : ℕ} (scale : ℝ) (c : Fin M → ℝ) : ℝ → ℝ :=
  (Function.swap dslope 0)^[3]
    (fun t ↦ invertedRadialMode scale c t - farFieldCoefficient scale c * t)

/-- The cubic factor is smooth. -/
theorem contDiff_farRemainderFactor {M : ℕ} (scale : ℝ) (c : Fin M → ℝ) :
    ContDiff ℝ ∞ (farRemainderFactor scale c) :=
  PDE.Analysis.contDiff_iterate_dslope
    ((contDiff_invertedRadialMode scale c).sub (contDiff_const.mul contDiff_id)) 0 3

/-- The inverted radial factor is its linear term plus a smooth cubic remainder. -/
theorem invertedRadialMode_eq {M : ℕ} (scale : ℝ) (c : Fin M → ℝ) (t : ℝ) :
    invertedRadialMode scale c t =
      farFieldCoefficient scale c * t + t ^ 3 * farRemainderFactor scale c t := by
  set a := farFieldCoefficient scale c
  set ψ := invertedRadialMode scale c
  have hψ : ContDiff ℝ ∞ ψ := contDiff_invertedRadialMode scale c
  have hρ : ContDiff ℝ 2 (fun t ↦ ψ t - a * t) :=
    (hψ.sub (contDiff_const.mul contDiff_id)).of_le (by simp)
  have hderiv : deriv (fun t ↦ ψ t - a * t) = fun t ↦ deriv ψ t - a := by
    funext t
    have h := ((hψ.differentiable (by simp) t).hasDerivAt.sub
      ((hasDerivAt_id t).const_mul a))
    exact h.deriv.trans (by simp)
  have hzero : ψ 0 - a * 0 = 0 := by simp [ψ, invertedRadialMode_zero]
  have hfirst : deriv (fun t ↦ ψ t - a * t) 0 = 0 := by
    have h0 : deriv ψ 0 = a := (hasDerivAt_invertedRadialMode_zero scale c).deriv
    rw [hderiv]
    exact sub_eq_zero.mpr h0
  have hsecond : deriv (deriv (fun t ↦ ψ t - a * t)) 0 = 0 := by
    rw [hderiv, deriv_sub_const]
    exact (PDE.Analysis.odd_deriv_of_even
      (PDE.Analysis.even_deriv_of_odd (invertedRadialMode_neg scale c))).map_zero
  have h := PDE.Analysis.eq_cube_smul_iterate_dslope_of_zero hρ hzero hfirst hsecond t
  simp only [smul_eq_mul] at h
  change ψ t = a * t + t ^ 3 * (Function.swap dslope 0)^[3] (fun t ↦ ψ t - a * t) t
  linarith

/-! ### Modes and their far fields -/

/-- A radial factor times a smooth kernel of the normalized point, minus its far field, has
symbol decay of order `-3`. -/
theorem hasSymbolDecay_radialMode_sub_farField {N : ℕ} {scale : ℝ} (hscale : 0 < scale)
    (c : Fin N → ℝ) {K : ℝ^3 → ℝ^3} (hK : ContDiff ℝ ∞ K) :
    HasSymbolDecay (-3) (fun x : ℝ^3 ↦ physicalRadialMode scale c ‖x‖ • K (normalize x) -
      ‖x‖⁻¹ • (farFieldCoefficient scale c • K (normalize x))) := by
  have h₁ : HasSymbolDecay (-1) (fun x : ℝ^3 ↦ ‖x‖⁻¹) := hasSymbolDecay_inv_norm
  have hω : HasSymbolDecay 0 (fun x : ℝ^3 ↦ farRemainderFactor scale c ‖x‖⁻¹) :=
    hasSymbolDecay_comp_inv_norm (contDiff_farRemainderFactor scale c)
  have hK' : HasSymbolDecay 0 (fun x : ℝ^3 ↦ K (normalize x)) :=
    hasSymbolDecay_comp_normalize hK
  have hprod := ((h₁.mul (h₁.mul h₁)).mul hω).smul hK'
  refine (hprod.mono (by norm_num)).congr fun x hx ↦ ?_
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [physicalRadialMode_eq_invertedRadialMode hscale c hr, invertedRadialMode_eq, smul_smul,
    ← sub_smul]
  congr 1
  ring

/-- The radial kernel is equivariant under rotations about the axis. -/
theorem radialAngularKernel_axialRotation (P : ℝ[X]) (θ : ℝ) (z : ℝ^3) :
    radialAngularKernel P (PDE.CoordinateSystems.axialRotation θ z) =
      PDE.CoordinateSystems.axialRotation θ (radialAngularKernel P z) := by
  simp only [radialAngularKernel, PDE.CoordinateSystems.axialRotation_apply_two, map_smul]

/-- The polar kernel is equivariant under rotations about the axis. -/
theorem polarAngularKernel_axialRotation (P : ℝ[X]) (θ : ℝ) (z : ℝ^3) :
    polarAngularKernel P (PDE.CoordinateSystems.axialRotation θ z) =
      PDE.CoordinateSystems.axialRotation θ (polarAngularKernel P z) := by
  simp only [polarAngularKernel, PDE.CoordinateSystems.axialRotation_apply_two, map_sub,
    map_smul, PDE.CoordinateSystems.axialRotation_single_two]

/-- The swirl kernel is equivariant under rotations about the axis. -/
theorem swirlAngularKernel_axialRotation (P : ℝ[X]) (θ : ℝ) (z : ℝ^3) :
    swirlAngularKernel P (PDE.CoordinateSystems.axialRotation θ z) =
      PDE.CoordinateSystems.axialRotation θ (swirlAngularKernel P z) := by
  ext i
  fin_cases i <;>
    simp [swirlAngularKernel, PDE.CoordinateSystems.axialRotation_apply_zero,
      PDE.CoordinateSystems.axialRotation_apply_one] <;> ring

/-! ### The angular datum -/

variable {M L : ℕ}

/-- The angular datum of a finite candidate: every physical radial factor `F` is replaced by the
coefficient `a` of its far field `a / r`, keeping the kernels of the normalized point. Each
coefficient is the scale times the mode's compactified sine sum at `β = π/2`. -/
def CandidateCoefficients.angularDatum (B : CandidateCoefficients M L) (x : ℝ^3) : ℝ^3 :=
  ∑ l : Fin L,
    (farFieldCoefficient B.scale (fun m ↦ B.radial m l) •
        radialAngularKernel (angularPolynomial L l) (normalize x) +
      farFieldCoefficient B.scale (polarCoefficients (fun m ↦ B.radial m l) l) •
        polarAngularKernel (angularPolynomial L l) (normalize x) +
      farFieldCoefficient B.scale (fun m ↦ B.swirl m l) •
        swirlAngularKernel (Chebyshev.U ℝ (2 * (l.val : ℤ))) (normalize x))

/-- The angular datum is homogeneous of degree zero. -/
theorem CandidateCoefficients.angularDatum_smul (B : CandidateCoefficients M L) (x : ℝ^3)
    {c : ℝ} (hc : 0 < c) : B.angularDatum (c • x) = B.angularDatum x := by
  simp only [CandidateCoefficients.angularDatum, normalize_smul_of_pos hc]

/-- The angular datum is equivariant under rotations about the axis. -/
theorem CandidateCoefficients.angularDatum_axialRotation (B : CandidateCoefficients M L)
    (θ : ℝ) (x : ℝ^3) :
    B.angularDatum (PDE.CoordinateSystems.axialRotation θ x) =
      PDE.CoordinateSystems.axialRotation θ (B.angularDatum x) := by
  have hn : normalize (PDE.CoordinateSystems.axialRotation θ x) =
      PDE.CoordinateSystems.axialRotation θ (normalize x) := by
    simp only [NormedSpace.normalize, LinearIsometryEquiv.norm_map, map_smul]
  simp only [CandidateCoefficients.angularDatum, hn, radialAngularKernel_axialRotation,
    polarAngularKernel_axialRotation, swirlAngularKernel_axialRotation, map_sum, map_add,
    map_smul]

/-- The angular datum has symbol decay of order zero. -/
theorem CandidateCoefficients.hasSymbolDecay_angularDatum (B : CandidateCoefficients M L) :
    HasSymbolDecay 0 B.angularDatum := by
  have hK {K : ℝ^3 → ℝ^3} (hK : ContDiff ℝ ∞ K) (a : ℝ) :
      HasSymbolDecay 0 (fun x : ℝ^3 ↦ a • K (normalize x)) :=
    (hasSymbolDecay_comp_normalize hK).const_smul a
  exact HasSymbolDecay.sum Finset.univ fun l _ ↦
    ((hK (contDiff_radialAngularKernel_infty _) _).add
      (hK (contDiff_polarAngularKernel_infty _) _)).add
      (hK (contDiff_swirlAngularKernel_infty _) _)

/-- The angular datum is smooth away from the origin. -/
theorem CandidateCoefficients.contDiffAt_angularDatum (B : CandidateCoefficients M L)
    {x : ℝ^3} (hx : x ≠ 0) : ContDiffAt ℝ ∞ B.angularDatum x :=
  B.hasSymbolDecay_angularDatum.contDiffAt hx

/-- The candidate minus its far field `‖x‖⁻¹ A(x)` has symbol decay of order `-3`: every
derivative of order `k` is `O(‖x‖^{-3-k})` outside the unit ball. -/
theorem CandidateCoefficients.hasSymbolDecay_cartesianVelocity_sub_farField
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) :
    HasSymbolDecay (-3) (fun x ↦ B.cartesianVelocity x - ‖x‖⁻¹ • B.angularDatum x) := by
  have hsum := HasSymbolDecay.sum Finset.univ fun (l : Fin L) _ ↦
    ((hasSymbolDecay_radialMode_sub_farField hscale (fun m ↦ B.radial m l)
      (contDiff_radialAngularKernel_infty (angularPolynomial L l))).add
      (hasSymbolDecay_radialMode_sub_farField hscale
        (polarCoefficients (fun m ↦ B.radial m l) l)
        (contDiff_polarAngularKernel_infty (angularPolynomial L l)))).add
      (hasSymbolDecay_radialMode_sub_farField hscale (fun m ↦ B.swirl m l)
        (contDiff_swirlAngularKernel_infty (Chebyshev.U ℝ (2 * (l.val : ℤ)))))
  refine hsum.congr fun x _ ↦ ?_
  simp only [CandidateCoefficients.cartesianVelocity, cartesianMeridionalMode_split,
    cartesianAzimuthalMode_split, physicalPolarMode, CandidateCoefficients.angularDatum,
    Finset.smul_sum, ← Finset.sum_sub_distrib, smul_add]
  apply Finset.sum_congr rfl
  intro l _
  abel

/-- The far field `‖x‖⁻¹ A(x)` has symbol decay of order `-1`. -/
theorem CandidateCoefficients.hasSymbolDecay_farField (B : CandidateCoefficients M L) :
    HasSymbolDecay (-1) (fun x ↦ ‖x‖⁻¹ • B.angularDatum x) :=
  (hasSymbolDecay_inv_norm.smul B.hasSymbolDecay_angularDatum).mono (by norm_num)

/-- The candidate has symbol decay of order `-1`: every derivative of order `k` is
`O(‖x‖^{-1-k})` outside the unit ball. -/
theorem CandidateCoefficients.hasSymbolDecay_cartesianVelocity (B : CandidateCoefficients M L)
    (hscale : 0 < B.scale) : HasSymbolDecay (-1) B.cartesianVelocity :=
  (B.hasSymbolDecay_farField.add
    ((B.hasSymbolDecay_cartesianVelocity_sub_farField hscale).mono (by norm_num))).congr
    fun x _ ↦ add_sub_cancel _ _

/-! ### Distributional incompressibility of the far field -/

/-- Dilating the physical radius is the same as dividing the compactification scale. -/
theorem physicalRadialMode_mul {N : ℕ} (scale : ℝ) (c : Fin N → ℝ) (R r : ℝ) :
    physicalRadialMode scale c (R * r) = physicalRadialMode (scale / R) c r := by
  have h : R * r / scale = r / (scale / R) := by
    rw [div_div_eq_mul_div, mul_comm R r]
  simp only [physicalRadialMode, h]

/-- The candidate at a dilated point is the candidate with the divided scale. -/
theorem CandidateCoefficients.cartesianVelocity_smul (B : CandidateCoefficients M L) {R : ℝ}
    (hR : 0 < R) (x : ℝ^3) :
    B.cartesianVelocity (R • x) =
      ({ B with scale := B.scale / R } : CandidateCoefficients M L).cartesianVelocity x := by
  simp only [CandidateCoefficients.cartesianVelocity, cartesianMeridionalMode_split,
    cartesianAzimuthalMode_split, physicalPolarMode, norm_smul, Real.norm_of_nonneg hR.le,
    normalize_smul_of_pos hR, physicalRadialMode_mul]

/-- The dilated radial factor `R F(R r)` tends to its far-field value `a / r`. -/
theorem tendsto_mul_physicalRadialMode {N : ℕ} {scale : ℝ} (hscale : 0 < scale)
    (c : Fin N → ℝ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun R : ℝ ↦ R * physicalRadialMode scale c (R * r)) atTop
      (𝓝 (farFieldCoefficient scale c * r⁻¹)) := by
  have hinv : Tendsto (fun R : ℝ ↦ (R * r)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.atTop_mul_const hr)
  have hω : Tendsto (fun R : ℝ ↦ farRemainderFactor scale c (R * r)⁻¹) atTop
      (𝓝 (farRemainderFactor scale c 0)) :=
    ((contDiff_farRemainderFactor scale c).continuous.tendsto 0).comp hinv
  have hsq : Tendsto (fun R : ℝ ↦ R⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
  have hlim : Tendsto (fun R : ℝ ↦ farFieldCoefficient scale c * r⁻¹ +
      R⁻¹ ^ 2 * (r⁻¹ ^ 3 * farRemainderFactor scale c (R * r)⁻¹)) atTop
      (𝓝 (farFieldCoefficient scale c * r⁻¹)) := by
    simpa using tendsto_const_nhds.add (hsq.mul (tendsto_const_nhds.mul hω))
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  rw [physicalRadialMode_eq_invertedRadialMode hscale c (mul_pos hR hr), invertedRadialMode_eq]
  field_simp

/-- The far field `‖x‖⁻¹ A(x)` of a candidate is distributionally divergence free: it is the
dominated limit of the dilated candidates `R Ū(R x)`. -/
theorem CandidateCoefficients.distributionallyDivergenceFree_farField
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) :
    IncompressibleFlow.DistributionallyDivergenceFree (fun x ↦ ‖x‖⁻¹ • B.angularDatum x) := by
  obtain ⟨C, hC, hbound⟩ := B.exists_inv_radius_bound_cartesianVelocity hscale
  set R : ℕ → ℝ := fun k ↦ (k : ℝ) + 1 with hRdef
  have hRpos (k : ℕ) : 0 < R k := by positivity
  have hRtop : Tendsto R atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  let v : ℕ → ℝ^3 → ℝ^3 := fun k x ↦ R k • B.cartesianVelocity (R k • x)
  have hv (k : ℕ) : IncompressibleFlow.DistributionallyDivergenceFree (v k) := by
    have h := (({ B with scale := B.scale / R k } : CandidateCoefficients M L)
      ).distributionallyDivergenceFree_cartesianVelocity.const_smul (R k)
    convert h using 1
    funext x
    simp only [v, Pi.smul_apply, B.cartesianVelocity_smul (hRpos k)]
  have hvm (k : ℕ) : AEStronglyMeasurable (v k) volume :=
    (show Continuous (v k) from (B.continuous_cartesianVelocity.comp
      (continuous_const_smul (R k))).const_smul (R k)).aestronglyMeasurable
  have hg : LocallyIntegrable (fun x : ℝ^3 ↦ C * ‖x‖⁻¹) volume := by
    refine locallyIntegrable_of_norm_le_rpow (C := C) (α := 1) (by simp) (by simp) ?_
      (by fun_prop)
    filter_upwards with x
    rw [Real.rpow_neg_one, Real.norm_of_nonneg (by positivity)]
  have hvb (k : ℕ) : ∀ᵐ x, ‖v k x‖ ≤ C * ‖x‖⁻¹ := by
    filter_upwards [Measure.ae_ne volume 0] with x hx
    have hRx : R k • x ≠ 0 := smul_ne_zero (hRpos k).ne' hx
    have h := hbound _ hRx
    rw [norm_smul, Real.norm_of_nonneg (hRpos k).le] at h
    simp only [v, norm_smul, Real.norm_of_nonneg (hRpos k).le]
    calc R k * ‖B.cartesianVelocity (R k • x)‖ ≤ R k * (C / (R k * ‖x‖)) :=
          mul_le_mul_of_nonneg_left h (hRpos k).le
      _ = C * ‖x‖⁻¹ := by
        have hR0 := (hRpos k).ne'
        field_simp
  have hlim : ∀ᵐ x, Tendsto (fun k ↦ v k x) atTop (𝓝 (‖x‖⁻¹ • B.angularDatum x)) := by
    filter_upwards [Measure.ae_ne volume 0] with x hx
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hmode {N : ℕ} (c : Fin N → ℝ) (K : ℝ^3) :
        Tendsto (fun k ↦ (R k * physicalRadialMode B.scale c (R k * ‖x‖)) • K) atTop
          (𝓝 (‖x‖⁻¹ • (farFieldCoefficient B.scale c • K))) := by
      rw [smul_smul, mul_comm]
      exact ((tendsto_mul_physicalRadialMode hscale c hr).comp hRtop).smul_const K
    have heq : (fun k ↦ v k x) = fun k ↦ ∑ l : Fin L,
        ((R k * physicalRadialMode B.scale (fun m ↦ B.radial m l) (R k * ‖x‖)) •
            radialAngularKernel (angularPolynomial L l) (normalize x) +
          (R k * physicalRadialMode B.scale (polarCoefficients (fun m ↦ B.radial m l) l)
              (R k * ‖x‖)) • polarAngularKernel (angularPolynomial L l) (normalize x) +
          (R k * physicalRadialMode B.scale (fun m ↦ B.swirl m l) (R k * ‖x‖)) •
            swirlAngularKernel (Chebyshev.U ℝ (2 * (l.val : ℤ))) (normalize x)) := by
      funext k
      simp only [v, CandidateCoefficients.cartesianVelocity, cartesianMeridionalMode_split,
        cartesianAzimuthalMode_split, physicalPolarMode, norm_smul,
        Real.norm_of_nonneg (hRpos k).le, normalize_smul_of_pos (hRpos k), Finset.smul_sum,
        smul_add, smul_smul]
    rw [heq]
    simp only [CandidateCoefficients.angularDatum, Finset.smul_sum, smul_add]
    exact tendsto_finsetSum _ fun l _ ↦ ((hmode _ _).add (hmode _ _)).add (hmode _ _)
  exact IncompressibleFlow.DistributionallyDivergenceFree.of_tendsto_of_norm_le hv hvm hg hvb
    hlim

end NavierStokes.SpectralProfile

namespace NavierStokes.Nonuniqueness

open SpectralProfile

/-- The frozen candidate has a positive compactification scale. -/
theorem frozenCandidate_scale_pos : 0 < frozenCandidate.scale := by
  rw [frozenCandidate_scale]
  norm_num

/-- The angular datum `A` of the frozen candidate: its far field is `‖x‖⁻¹ A(x)`, and each mode
coefficient of `A` is the scale `22` times the mode's compactified sine sum at `β = π/2`. -/
def angularDatum : ℝ^3 → ℝ^3 :=
  frozenCandidate.angularDatum

/-- The angular datum is homogeneous of degree zero. -/
theorem angularDatum_homogeneous : ∀ x (c : ℝ), 0 < c → angularDatum (c • x) = angularDatum x :=
  fun x _ hc ↦ frozenCandidate.angularDatum_smul x hc

/-- The angular datum is smooth away from the origin. -/
theorem angularDatum_contDiffAt : ∀ x : ℝ^3, x ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) angularDatum x :=
  fun _ hx ↦ frozenCandidate.contDiffAt_angularDatum hx

/-- The angular datum is equivariant under rotations about the axis. -/
theorem angularDatum_axisymmetric : ∀ φ x, angularDatum (PDE.CoordinateSystems.axialRotation φ x) =
    PDE.CoordinateSystems.axialRotation φ (angularDatum x) :=
  frozenCandidate.angularDatum_axialRotation

/-- The scale-invariant datum `‖x‖⁻¹ A(x)` is distributionally divergence free (Hou, Wang and
Yang, (1.8)). -/
theorem datum_divergenceFree :
    IncompressibleFlow.DistributionallyDivergenceFree (fun x ↦ ‖x‖⁻¹ • angularDatum x) :=
  frozenCandidate.distributionallyDivergenceFree_farField frozenCandidate_scale_pos

end NavierStokes.Nonuniqueness
