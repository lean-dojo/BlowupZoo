/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Base.Moments.PositiveOrder
import NavierStokes.Profiles.Residual.SlowExpansion
import NavierStokes.Profiles.Radial.Primitives.Weighted
import Mathlib.Analysis.Calculus.Deriv.Support
import CAS.CEGA

/-!
# Positive slow-order tangential stress support

Steps 4 and 5 of the proof of Lemma 5.2 (Section 5.2) for the tangential stress at positive
slow order. The moments are integrals over `0 < R < B`, and the radial and parameter
derivatives are Fréchet partials. Axis parity and compact supports kill the radial boundary
terms, so the vanishing moments `m_n,1 = m_n,2 = m_n,4 = m_n,5 = 0` make the total residual
integrals (5.21) vanish.

The stress is then the negative weighted radial primitive of the residual density, and it
inherits the compact support of the source.

## Main definitions

* `moment`: the truncated radial moment.
* `angularDensity`, `axialDensity`: the weighted residuals in conservative form.
* `stress`: the negative weighted radial primitive.

## Main results

* `angular_integral_zero`, `axial_integral_zero`: the total residual integrals vanish.
* `stress_inner`, `stress_exterior`, `stress_smooth`: support and smoothness of the stress.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 5.2, Steps 4 and 5: the integrals (5.21) and the stress support.
-/

noncomputable section

open Set Function Filter MeasureTheory
open scoped ContDiff Topology BigOperators

namespace NavierStokes.SlowStressSupport

/-- A scalar profile field of `(R, η)`. -/
abbrev Field := ℝ × ℝ → ℝ
/-- A sequence of profile fields indexed by slow order. -/
abbrev History := ℕ → Field
/-- The radial partial derivative `∂_R`. -/
noncomputable def dr := ProfileHistories.radialPartial
/-- The parameter partial derivative `∂_η`. -/
noncomputable def de := ProfileHistories.parameterPartial
/-- The region `ℝ × S` of profile coordinates with parameter in `S`. -/
abbrev region (S : Set ℝ) := (univ : Set ℝ) ×ˢ S
/-- Smoothness on `region S`. -/
abbrev Smooth (S : Set ℝ) (f : Field) := ContDiffOn ℝ ∞ f (region S)

/-- `f` vanishes for `R ≥ B` at every parameter in `S`. -/
noncomputable def Exterior (B : ℝ) (S : Set ℝ) (f : Field) : Prop :=
  ∀ eta ∈ S, ∀ R, B ≤ R → f (R, eta) = 0

/-- The radially weighted field `R^m f`. -/
noncomputable def weighted (m : ℕ) (f : Field) (w : ℝ × ℝ) : ℝ := w.1 ^ m * f w

/-- The truncated radial moment `∫_0^B R^m f(R, η) dR`. -/
noncomputable def moment (B : ℝ) (m : ℕ) (f : Field) (eta : ℝ) : ℝ :=
  ∫ R in (0 : ℝ)..B, R ^ m * f (R, eta)

/-- The profile form of `∂_t` acting on a field of scaling exponent `b`. -/
noncomputable def timeOp (h b : ℝ) (f : Field) (w : ℝ × ℝ) : ℝ :=
  (-b * f w + PositiveAxisSystem.dScale h * w.2 * de f w + w.1 / 2 * dr f w) /
    PositiveAxisSystem.ell h w.2

/-- The profile form of `∂_z` acting on a field of scaling exponent `b`. -/
noncomputable def axialOp (h b : ℝ) (f : Field) (w : ℝ × ℝ) : ℝ :=
  (2 * w.2 * b * f w + PositiveAxisSystem.edge w.2 * de f w - w.2 * w.1 * dr f w) /
    PositiveAxisSystem.ell h w.2

/-- The profile form of `∂_zz`, two applications of `axialOp` with the exponent shifted. -/
noncomputable def axialOp2 (h b : ℝ) (f : Field) : Field :=
  axialOp h (b - PositiveAxisSystem.dScale h) (axialOp h b f)

/-- `∂_R` preserves smoothness on the open region. -/
private theorem smooth_dr {S : Set ℝ} (hS : IsOpen S) {f : Field} (hf : Smooth S f) :
    Smooth S (dr f) :=
  ProfileHistories.radialPartial_smooth (PositiveOrderMoments.parameterDomain S hS) hf

/-- `∂_η` preserves smoothness on the open region. -/
theorem smooth_de {S : Set ℝ} (hS : IsOpen S) {f : Field} (hf : Smooth S f) :
    Smooth S (de f) :=
  ProfileHistories.parameterPartial_smooth (PositiveOrderMoments.parameterDomain S hS) hf

/-- Radial weights preserve smoothness. -/
private theorem smooth_weighted {S : Set ℝ} {f : Field} (hf : Smooth S f) (m : ℕ) :
    Smooth S (weighted m f) := (contDiffOn_fst.pow m).mul hf

/-- A smooth field restricts to a smooth radial slice. -/
theorem slice_smooth {S : Set ℝ} {f : Field} (hf : Smooth S f)
    {eta : ℝ} (heta : eta ∈ S) : ContDiff ℝ ∞ (fun R ↦ f (R, eta)) :=
  contDiffOn_univ.mp
    (hf.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ _ ↦ ⟨mem_univ _, heta⟩)

/-- `dr f` is the derivative of the radial slice. -/
theorem radial_hasDerivAt {S : Set ℝ} (hS : IsOpen S) {f : Field} (hf : Smooth S f)
    {w : ℝ × ℝ} (hw : w.2 ∈ S) : HasDerivAt (fun R ↦ f (R, w.2)) (dr f w) w.1 :=
  ProfileHistories.radialPartial_hasDerivAt (PositiveOrderMoments.parameterDomain S hS)
    hf (p := w) ⟨mem_univ _, hw⟩

/-- `de f` is the derivative of the parameter slice. -/
private theorem parameter_hasDerivAt {S : Set ℝ} (hS : IsOpen S) {f : Field} (hf : Smooth S f)
    {w : ℝ × ℝ} (hw : w.2 ∈ S) : HasDerivAt (fun eta ↦ f (w.1, eta)) (de f w) w.2 :=
  ProfileHistories.parameterPartial_hasDerivAt (PositiveOrderMoments.parameterDomain S hS)
    hf (p := w) ⟨mem_univ _, hw⟩

/-- `∂_η` commutes with the radial weight. -/
private theorem de_weighted {S : Set ℝ} (hS : IsOpen S) {f : Field}
    (hf : Smooth S f) (m : ℕ) {w : ℝ × ℝ} (hw : w.2 ∈ S) :
    de (weighted m f) w = w.1 ^ m * de f w :=
  (parameter_hasDerivAt hS (smooth_weighted hf m) hw).unique
    ((parameter_hasDerivAt hS hf hw).const_mul (w.1 ^ m))

/-- Directional derivatives of a field vanishing for `R ≥ B` also vanish there: where `f` is
differentiable its derivative is determined by its values on `[B, ∞) × S`, and elsewhere it is
`0`. -/
private theorem exterior_partial {S : Set ℝ} (hS : IsOpen S) {f : Field}
    {B : ℝ} (hs : Exterior B S f) (v : ℝ × ℝ) :
    Exterior B S (fun w ↦ fderiv ℝ f w v) := by
  intro eta heta R hR
  change fderiv ℝ f (R, eta) v = 0
  by_cases hd : DifferentiableAt ℝ f (R, eta)
  swap
  · rw [fderiv_zero_of_not_differentiableAt hd]; rfl
  have hz : HasFDerivWithinAt f (0 : ℝ × ℝ →L[ℝ] ℝ) (Ici B ×ˢ S) (R, eta) :=
    (hasFDerivWithinAt_const (0 : ℝ) _ _).congr (fun w hw ↦ hs w.2 hw.2 w.1 hw.1)
      (hs eta heta R hR)
  have hu : UniqueDiffWithinAt ℝ (Ici B ×ˢ S) (R, eta) :=
    (uniqueDiffOn_Ici B R hR).prod (hS.uniqueDiffWithinAt heta)
  rw [hu.eq hd.hasFDerivAt.hasFDerivWithinAt hz]
  rfl

/-- `∂_R` preserves exterior vanishing. -/
theorem exterior_dr {S : Set ℝ} (hS : IsOpen S) {f : Field}
    {B : ℝ} (hs : Exterior B S f) : Exterior B S (dr f) := exterior_partial hS hs (1, 0)

/-- `∂_η` preserves exterior vanishing. -/
theorem exterior_de {S : Set ℝ} (hS : IsOpen S) {f : Field}
    {B : ℝ} (hs : Exterior B S f) : Exterior B S (de f) := exterior_partial hS hs (0, 1)

/-- For a field vanishing beyond `B`, the truncated moment is the positive-radius integral. -/
theorem moment_eq_positive {S : Set ℝ} {f : Field} {B : ℝ} (hB : 0 ≤ B)
    (hs : Exterior B S f) {eta : ℝ} (heta : eta ∈ S) (m : ℕ) :
    moment B m f eta = PositiveOrderMoments.positiveIntegral (fun R ↦ R ^ m * f (R, eta)) :=
  (PositiveOrderMoments.positiveIntegral_eq_primitive hB le_rfl
    fun R hR ↦ by rw [hs eta heta R hR, mul_zero]).symm

/-- Differentiation of the moment in `η` under the integral sign. -/
theorem moment_hasDerivAt {S : Set ℝ} (hS : IsOpen S) {f : Field} (hf : Smooth S f)
    (B : ℝ) (m : ℕ) {eta : ℝ} (heta : eta ∈ S) :
    HasDerivAt (moment B m f) (moment B m (de f) eta) eta := by
  let D := PositiveOrderMoments.parameterDomain S hS
  have hp := parameter_hasDerivAt hS
    (ProfileHistories.primitive_smooth D (smooth_weighted hf m))
    (w := (B, eta)) heta
  change HasDerivAt (fun z ↦ ProfileHistories.primitive (weighted m f) (B, z))
    (ProfileHistories.parameterPartial (ProfileHistories.primitive (weighted m f))
      (B, eta)) eta at hp
  rw [ProfileHistories.parameterPartial_primitive D (smooth_weighted hf m)
    (p := (B, eta)) ⟨mem_univ _, heta⟩] at hp
  have hi : ProfileHistories.primitive (de (weighted m f)) (B, eta) =
      moment B m (de f) eta := by
    apply intervalIntegral.integral_congr
    intro R _
    exact de_weighted hS hf m (w := (R, eta)) heta
  change ProfileHistories.primitive (ProfileHistories.parameterPartial (weighted m f)) (B, eta) =
    moment B m (de f) eta at hi
  rw [hi] at hp
  exact hp

/-- If a moment vanishes identically on `S`, so does the moment of `∂_η f`. -/
private theorem moment_de_zero {S : Set ℝ} (hS : IsOpen S) {f : Field} (hf : Smooth S f)
    (B : ℝ) (m : ℕ) (hm : ∀ eta ∈ S, moment B m f eta = 0)
    {eta : ℝ} (heta : eta ∈ S) : moment B m (de f) eta = 0 := by
  have he : moment B m f =ᶠ[𝓝 eta] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hS.mem_nhds heta] with z hz using hm z hz
  exact (moment_hasDerivAt hS hf B m heta).unique
    ((hasDerivAt_const eta 0).congr_of_eventuallyEq he)

/-- Radial integration by parts, keeping the boundary term at the axis. -/
private theorem moment_dr {S : Set ℝ} (hS : IsOpen S) {f : Field} (hf : Smooth S f)
    (B : ℝ) (m : ℕ) {eta : ℝ} (heta : eta ∈ S) :
    moment B (m + 1) (dr f) eta = B ^ (m + 1) * f (B, eta) -
      ((m + 1 : ℕ) : ℝ) * moment B m f eta := by
  have hp : ∀ R : ℝ, HasDerivAt (fun r : ℝ ↦ r ^ (m + 1))
      (((m + 1 : ℕ) : ℝ) * R ^ m) R := by
    intro R
    simpa using (hasDerivAt_id R).fun_pow (m + 1)
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := B) (u := fun R : ℝ ↦ R ^ (m + 1))
    (u' := fun R ↦ ((m + 1 : ℕ) : ℝ) * R ^ m)
    (v := fun R ↦ f (R, eta)) (v' := fun R ↦ dr f (R, eta))
    (continuous_id.pow (m + 1)).continuousOn (slice_smooth hf heta).continuous.continuousOn
    (fun R _ ↦ hp R) (fun R _ ↦ radial_hasDerivAt hS hf (w := (R, eta)) heta)
    ((continuous_const.mul (continuous_id.pow m)).intervalIntegrable 0 B)
    ((slice_smooth (smooth_dr hS hf) heta).continuous.intervalIntegrable (μ := volume) 0 B)
  simpa only [moment, zero_pow (Nat.succ_ne_zero m), zero_mul, sub_zero,
    mul_assoc, intervalIntegral.integral_const_mul] using hi

/-- Moments are additive. -/
private theorem moment_add {S : Set ℝ} {f g : Field} (hf : Smooth S f) (hg : Smooth S g)
    (B : ℝ) (m : ℕ) {eta : ℝ} (heta : eta ∈ S) :
    moment B m (fun w ↦ f w + g w) eta = moment B m f eta + moment B m g eta := by
  simp only [moment, mul_add]
  exact intervalIntegral.integral_add
    ((slice_smooth (smooth_weighted hf m) heta).continuous.intervalIntegrable (μ := volume) 0 B)
    ((slice_smooth (smooth_weighted hg m) heta).continuous.intervalIntegrable (μ := volume) 0 B)

/-- `axialOp` preserves smoothness where `ell` does not vanish. -/
theorem smooth_axialOp {S : Set ℝ} (hS : IsOpen S) {f : Field} (hf : Smooth S f)
    (h b : ℝ) (hell : ∀ eta ∈ S, PositiveAxisSystem.ell h eta ≠ 0) :
    Smooth S (axialOp h b f) := by
  have hl : Smooth S (fun w ↦ PositiveAxisSystem.ell h w.2) :=
    contDiffOn_const.sub (contDiffOn_const.mul (contDiffOn_snd.pow 2))
  have he : Smooth S (fun w ↦ PositiveAxisSystem.edge w.2) :=
    contDiffOn_const.sub (contDiffOn_snd.pow 2)
  exact (((((contDiffOn_const.mul contDiffOn_snd).mul contDiffOn_const).mul hf).add
    (he.mul (smooth_de hS hf))).sub ((contDiffOn_snd.mul contDiffOn_fst).mul (smooth_dr hS hf))).div
      hl (fun w hw ↦ hell w.2 hw.2)

/-- `axialOp` preserves exterior vanishing. -/
theorem exterior_axialOp {S : Set ℝ} (hS : IsOpen S) {f : Field}
    {B : ℝ} (hs : Exterior B S f) (h b : ℝ) : Exterior B S (axialOp h b f) := by
  intro eta heta R hR
  simp [axialOp, hs eta heta R hR, exterior_dr hS hs eta heta R hR,
    exterior_de hS hs eta heta R hR]

/-- The moment of `axialOp` is the derivative of the weighted moment, with its scaling
coefficient and radial boundary term. -/
theorem moment_axialOp {S : Set ℝ} (hS : IsOpen S) {f : Field} (hf : Smooth S f)
    (h b B : ℝ) (m : ℕ) {eta : ℝ} (heta : eta ∈ S) :
    moment B m (axialOp h b f) eta =
      (2 * eta * b * moment B m f eta + PositiveAxisSystem.edge eta * moment B m (de f) eta -
        eta * (B ^ (m + 1) * f (B, eta) - ((m + 1 : ℕ) : ℝ) * moment B m f eta)) /
        PositiveAxisSystem.ell h eta := by
  have h0 := ((slice_smooth (smooth_weighted hf m) heta).continuous.intervalIntegrable
    (μ := volume) 0 B)
  have h1 := ((slice_smooth
    (smooth_weighted (smooth_de hS hf) m) heta).continuous.intervalIntegrable (μ := volume) 0 B)
  have h2 := ((slice_smooth (smooth_weighted (smooth_dr hS hf) (m + 1))
    heta).continuous.intervalIntegrable (μ := volume) 0 B)
  dsimp only [weighted] at h0 h1 h2
  have he : (fun R ↦ R ^ m * axialOp h b f (R, eta)) =
      (fun R ↦ (2 * eta * b * (R ^ m * f (R, eta)) +
        PositiveAxisSystem.edge eta * (R ^ m * de f (R, eta)) -
        eta * (R ^ (m + 1) * dr f (R, eta))) / PositiveAxisSystem.ell h eta) := by
    funext R
    simp only [axialOp, pow_succ]
    ring
  unfold moment
  rw [he, intervalIntegral.integral_div,
    intervalIntegral.integral_sub ((h0.const_mul _).add (h1.const_mul _)) (h2.const_mul _),
    intervalIntegral.integral_add (h0.const_mul _) (h1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  change (_ + _ - eta * moment B (m + 1) (dr f) eta) / _ = _
  rw [moment_dr hS hf B m heta]
  rfl

/-- The moment of `timeOp`, in terms of the moments of `f` and `∂_η f` and the radial
boundary value at `B`. -/
private theorem moment_timeOp {S : Set ℝ} (hS : IsOpen S) {f : Field} (hf : Smooth S f)
    (h b B : ℝ) (m : ℕ) {eta : ℝ} (heta : eta ∈ S) :
    moment B m (timeOp h b f) eta =
      (-b * moment B m f eta + PositiveAxisSystem.dScale h * eta * moment B m (de f) eta +
        (B ^ (m + 1) * f (B, eta) - ((m + 1 : ℕ) : ℝ) * moment B m f eta) / 2) /
        PositiveAxisSystem.ell h eta := by
  have h0 := ((slice_smooth (smooth_weighted hf m) heta).continuous.intervalIntegrable
    (μ := volume) 0 B)
  have h1 := ((slice_smooth
    (smooth_weighted (smooth_de hS hf) m) heta).continuous.intervalIntegrable (μ := volume) 0 B)
  have h2 := ((slice_smooth (smooth_weighted (smooth_dr hS hf) (m + 1))
    heta).continuous.intervalIntegrable (μ := volume) 0 B)
  dsimp only [weighted] at h0 h1 h2
  have he : (fun R ↦ R ^ m * timeOp h b f (R, eta)) =
      (fun R ↦ (-b * (R ^ m * f (R, eta)) +
        PositiveAxisSystem.dScale h * eta * (R ^ m * de f (R, eta)) +
        (1 / 2 : ℝ) * (R ^ (m + 1) * dr f (R, eta))) / PositiveAxisSystem.ell h eta) := by
    funext R
    simp only [timeOp, pow_succ]
    ring
  unfold moment
  rw [he, intervalIntegral.integral_div,
    intervalIntegral.integral_add ((h0.const_mul _).add (h1.const_mul _)) (h2.const_mul _),
    intervalIntegral.integral_add (h0.const_mul _) (h1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  change (_ + _ + (1 / 2 : ℝ) * moment B (m + 1) (dr f) eta) / _ = _
  rw [moment_dr hS hf B m heta]
  unfold moment
  ring

/-- The moment of `axialOp f` vanishes when `f` vanishes at `B` and its moment vanishes on `S`. -/
private theorem moment_axialOp_zero {S : Set ℝ} (hS : IsOpen S) {f : Field} (hf : Smooth S f)
    (h b B : ℝ) (m : ℕ) (hb : ∀ eta ∈ S, f (B, eta) = 0)
    (hm : ∀ eta ∈ S, moment B m f eta = 0) {eta : ℝ} (heta : eta ∈ S) :
    moment B m (axialOp h b f) eta = 0 := by
  rw [moment_axialOp hS hf h b B m heta, hb eta heta, hm eta heta,
    moment_de_zero hS hf B m hm heta]
  ring

/-- The moment of `timeOp f` vanishes when `f` vanishes at `B` and its moment vanishes on `S`. -/
private theorem moment_timeOp_zero {S : Set ℝ} (hS : IsOpen S) {f : Field} (hf : Smooth S f)
    (h b B : ℝ) (m : ℕ) (hb : ∀ eta ∈ S, f (B, eta) = 0)
    (hm : ∀ eta ∈ S, moment B m f eta = 0) {eta : ℝ} (heta : eta ∈ S) :
    moment B m (timeOp h b f) eta = 0 := by
  rw [moment_timeOp hS hf h b B m heta, hb eta heta, hm eta heta,
    moment_de_zero hS hf B m hm heta]
  ring

/-- The moment of `axialOp2 f` vanishes for an exterior-vanishing `f` with vanishing moment. -/
private theorem moment_axialOp2_zero {S : Set ℝ} (hS : IsOpen S) {f : Field} (hf : Smooth S f)
    (h b B : ℝ) (m : ℕ) (hell : ∀ eta ∈ S, PositiveAxisSystem.ell h eta ≠ 0)
    (hs : Exterior B S f) (hm : ∀ eta ∈ S, moment B m f eta = 0)
    {eta : ℝ} (heta : eta ∈ S) : moment B m (axialOp2 h b f) eta = 0 :=
  moment_axialOp_zero hS (smooth_axialOp hS hf h b hell)
    h (b - PositiveAxisSystem.dScale h) B m
    (fun z hz ↦ exterior_axialOp hS hs h b z hz B le_rfl)
    (fun _ hz ↦ moment_axialOp_zero hS hf h b B m
      (fun z hz ↦ hs z hz B le_rfl) hm hz) heta

/-- The scaling exponent `-a + λ_n` of the order-`n` velocity profile. -/
noncomputable def orderExponent (h : ℝ) (n : ℕ) : ℝ :=
  -PositiveAxisSystem.a h + SlowExpansionResidual.slowOrder h n

/-- The scaling exponent `-2a + λ_n` of order-`n` quadratic terms and pressure. -/
noncomputable def pressureExponent (h : ℝ) (n : ℕ) : ℝ :=
  -2 * PositiveAxisSystem.a h + SlowExpansionResidual.slowOrder h n

/-- The exponents of a product of orders `i` and `j` add to the quadratic exponent of order
`i + j`, independent of the split. -/
private theorem orderExponent_pair (h : ℝ) {i j n : ℕ} (hij : i + j = n) :
    orderExponent h i + orderExponent h j = pressureExponent h n := by
  unfold orderExponent pressureExponent
  rw [← hij, SlowExpansionResidual.slowOrder_add]
  ring

/-- The order-`n` Cauchy product `∑_{i+j=n} u_i v_j`. -/
noncomputable def conv (n : ℕ) (u v : History) (w : ℝ × ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), u i w * v (n - i) w

/-- Cauchy products of smooth histories are smooth. -/
private theorem smooth_conv {S : Set ℝ} {n : ℕ} {u v : History}
    (hu : ∀ j, j ≤ n → Smooth S (u j)) (hv : ∀ j, j ≤ n → Smooth S (v j)) :
    Smooth S (conv n u v) :=
  ContDiffOn.sum fun j hj ↦
    (hu j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).mul (hv (n - j) (Nat.sub_le _ _))

/-- The product rule for `∂_R` of a Cauchy product. -/
private theorem dr_conv {S : Set ℝ} (hS : IsOpen S) {n : ℕ} {u v : History}
    (hu : ∀ j, j ≤ n → Smooth S (u j)) (hv : ∀ j, j ≤ n → Smooth S (v j))
    {w : ℝ × ℝ} (hw : w.2 ∈ S) :
    dr (conv n u v) w = ∑ j ∈ Finset.range (n + 1),
      (dr (u j) w * v (n - j) w + u j w * dr (v (n - j)) w) := by
  apply (radial_hasDerivAt hS (smooth_conv hu hv) hw).unique
  apply HasDerivAt.fun_sum
  intro j hj
  exact (radial_hasDerivAt hS (hu j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) hw).mul
    (radial_hasDerivAt hS (hv (n - j) (Nat.sub_le _ _)) hw)

/-- The product rule for `∂_η` of a Cauchy product. -/
private theorem de_conv {S : Set ℝ} (hS : IsOpen S) {n : ℕ} {u v : History}
    (hu : ∀ j, j ≤ n → Smooth S (u j)) (hv : ∀ j, j ≤ n → Smooth S (v j))
    {w : ℝ × ℝ} (hw : w.2 ∈ S) :
    de (conv n u v) w = ∑ j ∈ Finset.range (n + 1),
      (de (u j) w * v (n - j) w + u j w * de (v (n - j)) w) := by
  apply (parameter_hasDerivAt hS (smooth_conv hu hv) hw).unique
  apply HasDerivAt.fun_sum
  intro j hj
  exact (parameter_hasDerivAt hS (hu j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) hw).mul
    (parameter_hasDerivAt hS (hv (n - j) (Nat.sub_le _ _)) hw)

/-- The product rule for `axialOp` of a Cauchy product, with exponents split by
`orderExponent_pair`. -/
private theorem axialOp_conv {S : Set ℝ} (hS : IsOpen S) {n : ℕ} {u v : History}
    (hu : ∀ j, j ≤ n → Smooth S (u j)) (hv : ∀ j, j ≤ n → Smooth S (v j))
    (h : ℝ) {w : ℝ × ℝ} (hw : w.2 ∈ S) :
    axialOp h (pressureExponent h n) (conv n u v) w =
      ∑ j ∈ Finset.range (n + 1),
        (axialOp h (orderExponent h j) (u j) w * v (n - j) w +
          u j w * axialOp h (orderExponent h (n - j)) (v (n - j)) w) := by
  unfold axialOp
  rw [de_conv hS hu hv hw, dr_conv hS hu hv hw]
  unfold conv
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have he := orderExponent_pair h (i := j) (j := n - j) (n := n)
    (Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  rw [← he]
  ring

/-- The product rule for `∂_R (R^m f)`. -/
private theorem dr_weighted {S : Set ℝ} (hS : IsOpen S) {f : Field} (hf : Smooth S f)
    (m : ℕ) {w : ℝ × ℝ} (hw : w.2 ∈ S) :
    dr (weighted m f) w = (m : ℝ) * w.1 ^ (m - 1) * f w + w.1 ^ m * dr f w := by
  simpa only [id_eq, mul_one, Prod.eta] using
    (radial_hasDerivAt hS (smooth_weighted hf m) hw).unique
      (((hasDerivAt_id w.1).fun_pow m).fun_mul (radial_hasDerivAt hS hf hw))

/-- `∂_R` respects subtraction. -/
private theorem dr_sub {S : Set ℝ} (hS : IsOpen S) {f g : Field}
    (hf : Smooth S f) (hg : Smooth S g) {w : ℝ × ℝ} (hw : w.2 ∈ S) :
    dr (fun p ↦ f p - g p) w = dr f w - dr g w :=
  (radial_hasDerivAt hS (hf.sub hg) hw).unique
    ((radial_hasDerivAt hS hf hw).sub (radial_hasDerivAt hS hg hw))

/-- `axialOp` is additive. -/
private theorem axialOp_add {S : Set ℝ} (hS : IsOpen S) {f g : Field}
    (hf : Smooth S f) (hg : Smooth S g) (h b : ℝ)
    {w : ℝ × ℝ} (hw : w.2 ∈ S) :
    axialOp h b (fun p ↦ f p + g p) w = axialOp h b f w + axialOp h b g w := by
  have hr := (radial_hasDerivAt hS (hf.add hg) hw).unique
    ((radial_hasDerivAt hS hf hw).add (radial_hasDerivAt hS hg hw))
  have he := (parameter_hasDerivAt hS (hf.add hg) hw).unique
    ((parameter_hasDerivAt hS hf hw).add (parameter_hasDerivAt hS hg hw))
  simp only [axialOp, hr, he]
  ring

/-- The angular viscous flux `R² ∂_R e - R e`, whose radial derivative is the weighted
angular viscosity. -/
noncomputable def angularViscousFlux (e : Field) (w : ℝ × ℝ) : ℝ :=
  w.1 ^ 2 * dr e w - w.1 * e w

/-- The axial viscous flux `R ∂_R u`. -/
noncomputable def axialViscousFlux (u : Field) (w : ℝ × ℝ) : ℝ := w.1 * dr u w

/-- The radial derivative of the angular viscous flux. -/
private theorem dr_angularViscousFlux {S : Set ℝ} (hS : IsOpen S) {e : Field} (he : Smooth S e)
    {w : ℝ × ℝ} (hw : w.2 ∈ S) :
    dr (angularViscousFlux e) w = w.1 ^ 2 * dr (dr e) w + w.1 * dr e w - e w := by
  have hfun : angularViscousFlux e = fun p ↦ weighted 2 (dr e) p - weighted 1 e p := by cas
  rw [hfun, dr_sub hS (smooth_weighted (smooth_dr hS he) 2) (smooth_weighted he 1) hw,
    dr_weighted hS (smooth_dr hS he) 2 hw, dr_weighted hS he 1 hw]
  norm_num
  ring

/-- The radial derivative of the axial viscous flux. -/
private theorem dr_axialViscousFlux {S : Set ℝ} (hS : IsOpen S) {u : Field} (hu : Smooth S u)
    {w : ℝ × ℝ} (hw : w.2 ∈ S) :
    dr (axialViscousFlux u) w = w.1 * dr (dr u) w + dr u w := by
  have hfun : axialViscousFlux u = weighted 1 (dr u) := by cas
  rw [hfun, dr_weighted hS (smooth_dr hS hu) 1 hw]
  norm_num
  ring

/-- The weighted angular residual `R² r_θ,n` in advective form. -/
noncomputable def angularWeighted (h : ℝ) (n : ℕ) (v u e : History) (w : ℝ × ℝ) : ℝ :=
  w.1 ^ 2 * timeOp h (orderExponent h n) (e n) w +
    (∑ j ∈ Finset.range (n + 1),
      (w.1 * v j w * dr (e (n - j)) w + v j w * e (n - j) w +
        w.1 ^ 2 * u j w * axialOp h (orderExponent h (n - j)) (e (n - j)) w)) -
    (w.1 ^ 2 * dr (dr (e n)) w + w.1 * dr (e n) w - e n w) -
    w.1 ^ 2 * axialOp2 h (orderExponent h (n - 1)) (e (n - 1)) w

/-- The weighted axial residual `R r_z,n` in advective form. -/
noncomputable def axialWeighted (h : ℝ) (n : ℕ) (v u : History) (p : Field) (w : ℝ × ℝ) : ℝ :=
  w.1 * timeOp h (orderExponent h n) (u n) w +
    (∑ j ∈ Finset.range (n + 1),
      (v j w * dr (u (n - j)) w +
        w.1 * u j w * axialOp h (orderExponent h (n - j)) (u (n - j)) w)) +
    w.1 * axialOp h (pressureExponent h n) p w -
    (w.1 * dr (dr (u n)) w + dr (u n) w) -
    w.1 * axialOp2 h (orderExponent h (n - 1)) (u (n - 1)) w

/-- The weighted angular residual in conservative form. -/
noncomputable def angularDensity (h : ℝ) (n : ℕ) (v u e : History) (w : ℝ × ℝ) : ℝ :=
  w.1 ^ 2 * timeOp h (orderExponent h n) (e n) w +
    dr (weighted 1 (conv n v e)) w +
    w.1 ^ 2 * axialOp h (pressureExponent h n) (conv n u e) w -
    dr (angularViscousFlux (e n)) w -
    w.1 ^ 2 * axialOp2 h (orderExponent h (n - 1)) (e (n - 1)) w

/-- The weighted axial residual in conservative form. -/
noncomputable def axialDensity (h : ℝ) (n : ℕ) (v u : History) (p : Field) (w : ℝ × ℝ) : ℝ :=
  w.1 * timeOp h (orderExponent h n) (u n) w + dr (conv n v u) w +
    w.1 * axialOp h (pressureExponent h n) (fun p' ↦ conv n u u p' + p p') w -
    dr (axialViscousFlux (u n)) w -
    w.1 * axialOp2 h (orderExponent h (n - 1)) (u (n - 1)) w

/-- Incompressibility converts the angular advection terms to conservative form; the
convolution exponents add up by `orderExponent_pair`. -/
theorem angularWeighted_eq_density {S : Set ℝ} (hS : IsOpen S) {n : ℕ}
    {v u e : History} (hv : ∀ j, j ≤ n → Smooth S (v j))
    (hu : ∀ j, j ≤ n → Smooth S (u j)) (he : ∀ j, j ≤ n → Smooth S (e j))
    (h : ℝ) {w : ℝ × ℝ} (hw : w.2 ∈ S)
    (hdiv : ∀ j, j ≤ n → dr (v j) w = -w.1 * axialOp h (orderExponent h j) (u j) w) :
    angularWeighted h n v u e w = angularDensity h n v u e w := by
  unfold angularDensity angularWeighted
  rw [dr_weighted hS (smooth_conv hv he) 1 hw, dr_conv hS hv he hw,
    axialOp_conv hS hu he h hw, dr_angularViscousFlux hS (he n le_rfl) hw]
  norm_num only [Nat.cast_one, pow_zero, pow_one, one_mul, Nat.sub_self]
  unfold conv
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 2
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [hdiv j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  ring

/-- Incompressibility converts the axial advection terms to conservative form. -/
theorem axialWeighted_eq_density {S : Set ℝ} (hS : IsOpen S) {n : ℕ}
    {v u : History} {p : Field} (hv : ∀ j, j ≤ n → Smooth S (v j))
    (hu : ∀ j, j ≤ n → Smooth S (u j)) (hp : Smooth S p)
    (h : ℝ) {w : ℝ × ℝ} (hw : w.2 ∈ S)
    (hdiv : ∀ j, j ≤ n → dr (v j) w = -w.1 * axialOp h (orderExponent h j) (u j) w) :
    axialWeighted h n v u p w = axialDensity h n v u p w := by
  unfold axialDensity axialWeighted
  rw [dr_conv hS hv hu hw, axialOp_add hS (smooth_conv hu hu) hp h _ hw,
    axialOp_conv hS hu hu h hw, dr_axialViscousFlux hS (hu n le_rfl) hw]
  have hs : (∑ j ∈ Finset.range (n + 1),
      (v j w * dr (u (n - j)) w + w.1 * u j w * axialOp h (orderExponent h (n - j))
        (u (n - j)) w)) =
      (∑ j ∈ Finset.range (n + 1), (dr (v j) w * u (n - j) w + v j w * dr (u (n - j)) w)) +
      w.1 * ∑ j ∈ Finset.range (n + 1),
        (axialOp h (orderExponent h j) (u j) w * u (n - j) w +
          u j w * axialOp h (orderExponent h (n - j)) (u (n - j)) w) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hdiv j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    ring
  rw [hs]
  ring

/-- `timeOp` preserves smoothness where `ell` does not vanish. -/
private theorem smooth_timeOp {S : Set ℝ} (hS : IsOpen S) {f : Field} (hf : Smooth S f)
    (h b : ℝ) (hell : ∀ eta ∈ S, PositiveAxisSystem.ell h eta ≠ 0) : Smooth S (timeOp h b f) := by
  have hl : Smooth S (fun w ↦ PositiveAxisSystem.ell h w.2) :=
    contDiffOn_const.sub (contDiffOn_const.mul (contDiffOn_snd.pow 2))
  exact (((contDiffOn_const.mul hf).add
    ((contDiffOn_const.mul contDiffOn_snd).mul (smooth_de hS hf))).add
      ((contDiffOn_fst.div_const 2).mul (smooth_dr hS hf))).div hl
      (fun w hw ↦ hell w.2 hw.2)

/-- `axialOp2` preserves smoothness where `ell` does not vanish. -/
private theorem smooth_axialOp2 {S : Set ℝ} (hS : IsOpen S) {f : Field} (hf : Smooth S f)
    (h b : ℝ) (hell : ∀ eta ∈ S, PositiveAxisSystem.ell h eta ≠ 0) : Smooth S (axialOp2 h b f) :=
  smooth_axialOp hS (smooth_axialOp hS hf h b hell) h _ hell

/-- The angular viscous flux of a smooth field is smooth. -/
private theorem smooth_angularViscousFlux {S : Set ℝ} (hS : IsOpen S) {e : Field}
    (he : Smooth S e) :
    Smooth S (angularViscousFlux e) :=
  ((contDiffOn_fst.pow 2).mul (smooth_dr hS he)).sub (contDiffOn_fst.mul he)

/-- The axial viscous flux of a smooth field is smooth. -/
private theorem smooth_axialViscousFlux {S : Set ℝ} (hS : IsOpen S) {u : Field} (hu : Smooth S u) :
    Smooth S (axialViscousFlux u) := contDiffOn_fst.mul (smooth_dr hS hu)

/-- The zeroth moment of `R^m f` is the `m`-th moment of `f`. -/
private theorem moment_weighted_zero (B : ℝ) (m : ℕ) (f : Field) (eta : ℝ) :
    moment B 0 (weighted m f) eta = moment B m f eta := by simp [moment, weighted]

/-- The zeroth moment of `∂_R f` is the difference of boundary values. -/
private theorem moment_dr_boundary {S : Set ℝ} (hS : IsOpen S) {f : Field} (hf : Smooth S f)
    (B : ℝ) {eta : ℝ} (heta : eta ∈ S) :
    moment B 0 (dr f) eta = f (B, eta) - f (0, eta) := by
  simp only [moment, pow_zero, one_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun R ↦ f (R, eta))
    (fun R _ ↦ radial_hasDerivAt hS hf (w := (R, eta)) heta)
    ((slice_smooth (smooth_dr hS hf) heta).continuous.intervalIntegrable 0 B)

/-- Moments of a signed sum of five fields. -/
theorem moment_five {S : Set ℝ} {f g k l p : Field}
    (hf : Smooth S f) (hg : Smooth S g) (hk : Smooth S k) (hl : Smooth S l) (hp : Smooth S p)
    (B : ℝ) (m : ℕ) {eta : ℝ} (heta : eta ∈ S) :
    moment B m (fun w ↦ f w + g w + k w - l w - p w) eta =
      moment B m f eta + moment B m g eta + moment B m k eta - moment B m l eta -
        moment B m p eta := by
  have hi {f : Field} (hf : Smooth S f) :
      IntervalIntegrable (fun R ↦ R ^ m * f (R, eta)) volume 0 B :=
    (slice_smooth (smooth_weighted hf m) heta).continuous.intervalIntegrable 0 B
  simp only [moment, mul_sub, mul_add]
  rw [intervalIntegral.integral_sub ((((hi hf).add (hi hg)).add (hi hk)).sub (hi hl)) (hi hp),
    intervalIntegral.integral_sub (((hi hf).add (hi hg)).add (hi hk)) (hi hl),
    intervalIntegral.integral_add ((hi hf).add (hi hg)) (hi hk),
    intervalIntegral.integral_add (hi hf) (hi hg)]

/-- A Cauchy product vanishes beyond `B` when its left factors do. -/
theorem exterior_conv_left {S : Set ℝ} {B : ℝ} {n : ℕ} {u v : History}
    (hu : ∀ j, j ≤ n → Exterior B S (u j)) : Exterior B S (conv n u v) :=
  fun eta heta R hR ↦ Finset.sum_eq_zero fun j hj ↦ by
    rw [hu j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) eta heta R hR, zero_mul]

/-- The integrated angular equation, with the previous axial-viscosity term
still displayed. The other four terms cancel by the vanishing moments and the radial
boundary terms. -/
theorem angular_integral_balance {S : Set ℝ} (hS : IsOpen S) {n : ℕ}
    {v u e : History} (hv : ∀ j, j ≤ n → Smooth S (v j))
    (hu : ∀ j, j ≤ n → Smooth S (u j)) (he : ∀ j, j ≤ n → Smooth S (e j))
    (h B : ℝ) (hell : ∀ eta ∈ S, PositiveAxisSystem.ell h eta ≠ 0)
    (hev : Exterior B S (e n)) (hvv : ∀ j, j ≤ n → Exterior B S (v j))
    (hem : ∀ eta ∈ S, moment B 2 (e n) eta = 0)
    (hum : ∀ eta ∈ S, moment B 2 (conv n u e) eta = 0)
    (hug : Exterior B S (conv n u e)) {eta : ℝ} (heta : eta ∈ S) :
    moment B 0 (angularDensity h n v u e) eta =
      -moment B 2 (axialOp2 h (orderExponent h (n - 1)) (e (n - 1))) eta := by
  have ht := smooth_weighted (smooth_timeOp hS (he n le_rfl) h (orderExponent h n) hell) 2
  have hr := smooth_weighted (smooth_conv hv he) 1
  have hz := smooth_weighted (smooth_axialOp hS (smooth_conv hu he) h (pressureExponent h n) hell) 2
  have hk := smooth_angularViscousFlux hS (he n le_rfl)
  have hp := smooth_weighted (smooth_axialOp2 hS (he (n - 1) (Nat.sub_le _ _)) h
    (orderExponent h (n - 1)) hell) 2
  have hd : angularDensity h n v u e = fun w ↦
      weighted 2 (timeOp h (orderExponent h n) (e n)) w +
      dr (weighted 1 (conv n v e)) w +
      weighted 2 (axialOp h (pressureExponent h n) (conv n u e)) w -
      dr (angularViscousFlux (e n)) w -
      weighted 2 (axialOp2 h (orderExponent h (n - 1)) (e (n - 1))) w := by rfl
  rw [hd, moment_five ht (smooth_dr hS hr) hz (smooth_dr hS hk) hp B 0 heta,
    moment_weighted_zero, moment_weighted_zero, moment_weighted_zero,
    moment_dr_boundary hS hr B heta, moment_dr_boundary hS hk B heta,
    moment_timeOp_zero hS (he n le_rfl) h _ B 2 (fun z hz ↦ hev z hz B le_rfl) hem heta,
    moment_axialOp_zero hS (smooth_conv hu he) h _ B 2
      (fun z hz ↦ hug z hz B le_rfl) hum heta]
  simp [weighted, angularViscousFlux, exterior_conv_left hvv eta heta B le_rfl,
    hev eta heta B le_rfl, exterior_dr hS hev eta heta B le_rfl]

/-- The integrated axial equation, with the previous axial-viscosity term still displayed. -/
theorem axial_integral_balance {S : Set ℝ} (hS : IsOpen S) {n : ℕ}
    {v u : History} {p : Field} (hv : ∀ j, j ≤ n → Smooth S (v j))
    (hu : ∀ j, j ≤ n → Smooth S (u j)) (hp : Smooth S p)
    (h B : ℝ) (hell : ∀ eta ∈ S, PositiveAxisSystem.ell h eta ≠ 0)
    (huv : Exterior B S (u n)) (hvv : ∀ j, j ≤ n → Exterior B S (v j))
    (haxis : ∀ eta ∈ S, conv n v u (0, eta) = 0)
    (hum : ∀ eta ∈ S, moment B 1 (u n) eta = 0)
    (hflux : ∀ eta ∈ S, moment B 1 (fun w ↦ conv n u u w + p w) eta = 0)
    (hfluxB : ∀ eta ∈ S, conv n u u (B, eta) + p (B, eta) = 0)
    {eta : ℝ} (heta : eta ∈ S) :
    moment B 0 (axialDensity h n v u p) eta =
      -moment B 1 (axialOp2 h (orderExponent h (n - 1)) (u (n - 1))) eta := by
  have ht := smooth_weighted (smooth_timeOp hS (hu n le_rfl) h (orderExponent h n) hell) 1
  have hr := smooth_conv hv hu
  have hz := smooth_weighted (smooth_axialOp hS ((smooth_conv hu hu).add hp) h
    (pressureExponent h n) hell) 1
  have hk := smooth_axialViscousFlux hS (hu n le_rfl)
  have hl := smooth_weighted (smooth_axialOp2 hS (hu (n - 1) (Nat.sub_le _ _)) h
    (orderExponent h (n - 1)) hell) 1
  have hd : axialDensity h n v u p = fun w ↦
      weighted 1 (timeOp h (orderExponent h n) (u n)) w + dr (conv n v u) w +
      weighted 1 (axialOp h (pressureExponent h n) (fun w ↦ conv n u u w + p w)) w -
      dr (axialViscousFlux (u n)) w -
      weighted 1 (axialOp2 h (orderExponent h (n - 1)) (u (n - 1))) w := by cas
  rw [hd, moment_five ht (smooth_dr hS hr) hz (smooth_dr hS hk) hl B 0 heta,
    moment_weighted_zero, moment_weighted_zero, moment_weighted_zero,
    moment_dr_boundary hS hr B heta, moment_dr_boundary hS hk B heta,
    moment_timeOp_zero hS (hu n le_rfl) h _ B 1 (fun z hz ↦ huv z hz B le_rfl) hum heta,
    moment_axialOp_zero hS ((smooth_conv hu hu).add hp) h _ B 1 hfluxB hflux heta]
  simp [axialViscousFlux, exterior_conv_left hvv eta heta B le_rfl,
    haxis eta heta, exterior_dr hS huv eta heta B le_rfl]

/-- All moment hypotheses used in the integrated balances follow from the
five moment rows `m_n = 0`, with the pressure the forward radial primitive of its source. -/
theorem repaired_moment_data {S : Set ℝ} (hS : IsOpen S) {n : ℕ}
    {u e : History} {omega : Field} (hu : ∀ j, j ≤ n → Smooth S (u j))
    (hq : Smooth S (PositiveOrderMoments.jointPressureGradient n e omega))
    {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ eta ∈ S, ∀ R, B ≤ R → PositiveOrderMoments.jointRowDensity n u e omega (R, eta) = 0)
    (hm : ∀ eta ∈ S, PositiveOrderMoments.moments n (PositiveOrderMoments.slice u eta)
      (PositiveOrderMoments.slice e eta) (fun R ↦ omega (R, eta)) = 0)
    {eta : ℝ} (heta : eta ∈ S) :
    moment B 1 (u n) eta = 0 ∧ moment B 2 (e n) eta = 0 ∧
      moment B 2 (conv n u e) eta = 0 ∧
      moment B 1 (fun w ↦ conv n u u w +
        PositiveOrderMoments.pressureHistory n e omega w) eta = 0 := by
  have hP := PositiveOrderMoments.pressureHistory_contDiffOn hS hq
  have hdP : ∀ w : ℝ × ℝ, w.2 ∈ S →
      dr (PositiveOrderMoments.pressureHistory n e omega) w =
        PositiveOrderMoments.jointPressureGradient n e omega w := by
    intro w hw
    exact ProfileHistories.radialPartial_primitive (PositiveOrderMoments.parameterDomain S hS)
      hq (p := w) ⟨mem_univ _, hw⟩
  have hPB : ∀ z ∈ S, PositiveOrderMoments.pressureHistory n e omega (B, z) = 0 := by
    intro z hz
    exact PositiveOrderMoments.pressureHistory_exterior_on hB
      (fun z hz R hR ↦ congrFun (hs z hz R hR) 2) hm le_rfl hz
  have hrow (i : Fin 5) :
      (∫ R in (0 : ℝ)..B, PositiveOrderMoments.jointRowDensity n u e omega (R, eta) i) = 0 := by
    rw [← PositiveOrderMoments.positiveIntegral_eq_primitive hB le_rfl
      (fun R hR ↦ congrFun (hs eta heta R hR) i)]
    exact congrFun (hm eta heta) i
  refine ⟨?_, hrow 1, hrow 3, ?_⟩
  · have hh := hrow 0
    change (∫ R in (0 : ℝ)..B, R * u n (R, eta)) = 0 at hh
    simpa [moment] using hh
  -- Pressure integration by parts, `∫ R Π_n = -(1/2) ∫ R² ∂_R Π_n`, turns the fifth
  -- moment row into the zero total axial momentum flux of (5.20).
  have hh := hrow 4
  have hfun : (fun R ↦ PositiveOrderMoments.jointRowDensity n u e omega (R, eta) 4) =
      (fun R ↦ R * conv n u u (R, eta) - (1 / 2 : ℝ) *
        (R ^ 2 * dr (PositiveOrderMoments.pressureHistory n e omega) (R, eta))) := by
    funext R
    rw [hdP (R, eta) heta]
    change R * conv n u u (R, eta) - R ^ 2 / 2 *
      PositiveOrderMoments.jointPressureGradient n e omega (R, eta) = _
    ring
  have hi0 := (slice_smooth
    (smooth_weighted (smooth_conv hu hu) 1) heta).continuous.intervalIntegrable
    (μ := volume) 0 B
  have hi1 := (slice_smooth
    (smooth_weighted (smooth_dr hS hP) 2) heta).continuous.intervalIntegrable
    (μ := volume) 0 B
  simp only [weighted, pow_one] at hi0 hi1
  rw [hfun, intervalIntegral.integral_sub hi0 (hi1.const_mul (1 / 2)),
    intervalIntegral.integral_const_mul] at hh
  have hibp := moment_dr hS hP B 1 heta
  rw [hPB eta heta] at hibp
  norm_num at hibp
  rw [moment_add (smooth_conv hu hu) hP B 1 heta]
  simp only [moment, pow_one] at hh hibp ⊢
  linarith

/-- The total angular residual integral `∫ R² r_θ,n dR` vanishes, the first identity after
(5.21). -/
theorem angular_integral_zero {S : Set ℝ} (hS : IsOpen S) {n : ℕ}
    {v u e : History} (hv : ∀ j, j ≤ n → Smooth S (v j))
    (hu : ∀ j, j ≤ n → Smooth S (u j)) (he : ∀ j, j ≤ n → Smooth S (e j))
    (h B : ℝ) (hell : ∀ eta ∈ S, PositiveAxisSystem.ell h eta ≠ 0)
    (hev : Exterior B S (e n)) (hvv : ∀ j, j ≤ n → Exterior B S (v j))
    (hem : ∀ eta ∈ S, moment B 2 (e n) eta = 0)
    (hum : ∀ eta ∈ S, moment B 2 (conv n u e) eta = 0)
    (hug : Exterior B S (conv n u e))
    (heprev : Exterior B S (e (n - 1)))
    (hmprev : ∀ eta ∈ S, moment B 2 (e (n - 1)) eta = 0)
    {eta : ℝ} (heta : eta ∈ S) : moment B 0 (angularDensity h n v u e) eta = 0 := by
  rw [angular_integral_balance hS hv hu he h B hell hev hvv hem hum hug heta,
    moment_axialOp2_zero hS (he (n - 1) (Nat.sub_le _ _)) h _ B 2 hell heprev hmprev heta,
    neg_zero]

/-- The total axial residual integral `∫ R r_z,n dR` vanishes, the second identity after (5.21). -/
theorem axial_integral_zero {S : Set ℝ} (hS : IsOpen S) {n : ℕ}
    {v u : History} {p : Field} (hv : ∀ j, j ≤ n → Smooth S (v j))
    (hu : ∀ j, j ≤ n → Smooth S (u j)) (hp : Smooth S p)
    (h B : ℝ) (hell : ∀ eta ∈ S, PositiveAxisSystem.ell h eta ≠ 0)
    (huv : Exterior B S (u n)) (hvv : ∀ j, j ≤ n → Exterior B S (v j))
    (haxis : ∀ eta ∈ S, conv n v u (0, eta) = 0)
    (hum : ∀ eta ∈ S, moment B 1 (u n) eta = 0)
    (hflux : ∀ eta ∈ S, moment B 1 (fun w ↦ conv n u u w + p w) eta = 0)
    (hfluxB : ∀ eta ∈ S, conv n u u (B, eta) + p (B, eta) = 0)
    (huprev : Exterior B S (u (n - 1)))
    (hmprev : ∀ eta ∈ S, moment B 1 (u (n - 1)) eta = 0)
    {eta : ℝ} (heta : eta ∈ S) : moment B 0 (axialDensity h n v u p) eta = 0 := by
  rw [axial_integral_balance hS hv hu hp h B hell huv hvv haxis hum hflux hfluxB heta,
    moment_axialOp2_zero hS (hu (n - 1) (Nat.sub_le _ _)) h _ B 1 hell huprev hmprev heta,
    neg_zero]

/-- The negative weighted radial primitive. The definition is zero on
nonpositive radii; vanishing of the source near the axis makes this smooth. -/
noncomputable def stress (m : ℕ) (F : Field) (w : ℝ × ℝ) : ℝ :=
  if 0 < w.1 then -ProfileHistories.primitive F w / w.1 ^ m else 0

/-- `stress` on positive radii. -/
theorem stress_of_pos (m : ℕ) (F : Field) {w : ℝ × ℝ} (hw : 0 < w.1) :
    stress m F w = -ProfileHistories.primitive F w / w.1 ^ m := ite_eq_left hw

/-- The stress vanishes near the axis where the source vanishes. -/
theorem stress_inner (m : ℕ) {F : Field} {S : Set ℝ} {a : ℝ}
    (hinner : ∀ eta ∈ S, ∀ R ∈ Icc 0 a, F (R, eta) = 0)
    {R eta : ℝ} (hR : R ≤ a) (heta : eta ∈ S) : stress m F (R, eta) = 0 := by
  by_cases hp : 0 < R
  · rw [stress_of_pos m F hp]
    have hi : ProfileHistories.primitive F (R, eta) = 0 := by
      change (∫ r in (0 : ℝ)..R, F (r, eta)) = 0
      have heq : EqOn (fun r ↦ F (r, eta)) (fun _ ↦ (0 : ℝ)) (uIcc 0 R) := by
        intro r hr
        rw [uIcc_of_le hp.le] at hr
        exact hinner eta heta r ⟨hr.1, hr.2.trans hR⟩
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
    simp [hi]
  · simp [stress, hp]

/-- The stress vanishes beyond `B` when the source does and has zero total moment. -/
theorem stress_exterior (m : ℕ) {F : Field} {S : Set ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hs : Exterior B S F) (hm : ∀ eta ∈ S, moment B 0 F eta = 0)
    {R eta : ℝ} (hR : B ≤ R) (heta : eta ∈ S) : stress m F (R, eta) = 0 := by
  by_cases hp : 0 < R
  · rw [stress_of_pos m F hp]
    have hi : ProfileHistories.primitive F (R, eta) = 0 := by
      change (∫ r in (0 : ℝ)..R, F (r, eta)) = 0
      rw [← PositiveOrderMoments.positiveIntegral_eq_primitive hB hR (hs eta heta)]
      have hh := moment_eq_positive hB hs heta 0
      simpa only [pow_zero, one_mul, hm eta heta] using hh.symm
    simp [hi]
  · simp [stress, hp]

/-- The stress of a smooth source vanishing near the axis is smooth. -/
theorem stress_smooth {S : Set ℝ} (hS : IsOpen S) {F : Field} (hF : Smooth S F)
    (m : ℕ) {a : ℝ} (ha : 0 < a)
    (hinner : ∀ eta ∈ S, ∀ R ∈ Icc 0 a, F (R, eta) = 0) : Smooth S (stress m F) := by
  intro w hw
  apply ContDiffAt.contDiffWithinAt
  by_cases hR : 0 < w.1
  · have hP := (ProfileHistories.primitive_smooth
      (PositiveOrderMoments.parameterDomain S hS) hF).contDiffAt
        ((isOpen_univ.prod hS).mem_nhds hw)
    have ht : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ -ProfileHistories.primitive F p / p.1 ^ m) w :=
      hP.neg.div (contDiffAt_fst.pow m) (pow_ne_zero m hR.ne')
    apply ht.congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt (Ioi_mem_nhds hR)] with p hp
    exact stress_of_pos m F hp
  · have hRa : w.1 < a := (le_of_not_gt hR).trans_lt ha
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(isOpen_Iio.prod hS).mem_nhds ⟨hRa, hw.2⟩] with p hp
    exact stress_inner m hinner hp.1.le hp.2

/-- The weighted stress `R^m T` has derivative `-R^m F`. -/
theorem stress_weighted_hasDerivAt {S : Set ℝ} (hS : IsOpen S) {F : Field} (hF : Smooth S F)
    (m : ℕ) {R eta : ℝ} (hR : 0 < R) (heta : eta ∈ S) :
    HasDerivAt (fun r ↦ r ^ m * stress m F (r, eta)) (-F (R, eta)) R := by
  have hp := (ProfileHistories.primitive_hasDerivAt
    (PositiveOrderMoments.parameterDomain S hS) hF (p := (R, eta)) ⟨mem_univ _, heta⟩).fun_neg
  apply hp.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hR] with r hr
  rw [stress_of_pos m F (w := (r, eta)) hr]
  field_simp [pow_ne_zero m (ne_of_gt (show 0 < r from hr))]

/-- `f` is supported in `a ≤ R ≤ b` at every parameter in `S`. -/
noncomputable def RadialSupport (S : Set ℝ) (a b : ℝ) (f : Field) : Prop :=
  ∀ eta ∈ S, ∀ R, R ∉ Icc a b → f (R, eta) = 0

/-- Outside the radial support, `f` vanishes on a neighborhood. -/
theorem support_eventually_zero {S : Set ℝ} (hS : IsOpen S) {a b : ℝ} {f : Field}
    (hs : RadialSupport S a b f) {w : ℝ × ℝ} (hw : w.2 ∈ S) (hR : w.1 ∉ Icc a b) :
    f =ᶠ[𝓝 w] fun _ ↦ 0 := by
  filter_upwards [(isClosed_Icc.isOpen_compl.prod hS).mem_nhds ⟨hR, hw⟩] with p hp
  exact hs p.2 hp.2 p.1 hp.1

/-- Dividing a radially supported field by a weight nonvanishing on a neighborhood of the
support gives a smooth field. -/
theorem interior_quotient_smooth {S : Set ℝ} (hS : IsOpen S) {f : Field} (hf : Smooth S f)
    {a b l r : ℝ} (hs : RadialSupport S a b f) (hab : Icc a b ⊆ Ioo l r)
    {zeta : ℝ → ℝ} (hz : ContDiffOn ℝ ∞ zeta (Ioo l r))
    (hz0 : ∀ R ∈ Ioo l r, zeta R ≠ 0) :
    Smooth S (fun w ↦ f w / zeta w.1) := by
  intro w hw
  apply ContDiffAt.contDiffWithinAt
  by_cases hR : w.1 ∈ Ioo l r
  · exact (hf.contDiffAt ((isOpen_univ.prod hS).mem_nhds hw)).div
      ((hz.contDiffAt (isOpen_Ioo.mem_nhds hR)).comp w contDiffAt_fst) (hz0 w.1 hR)
  · have ho : w.1 ∉ Icc a b := fun hm ↦ hR (hab hm)
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [support_eventually_zero hS hs hw.2 ho] with p hp
    simp [hp]

/-- Radial weights preserve exterior vanishing. -/
private theorem exterior_weighted {S : Set ℝ} {B : ℝ} {f : Field} (hf : Exterior B S f) (m : ℕ) :
    Exterior B S (weighted m f) := by
  intro eta heta R hR
  simp [weighted, hf eta heta R hR]

/-- `timeOp` preserves exterior vanishing. -/
theorem exterior_timeOp {S : Set ℝ} (hS : IsOpen S) {f : Field}
    {B : ℝ} (hs : Exterior B S f) (h b : ℝ) : Exterior B S (timeOp h b f) := by
  intro eta heta R hR
  simp [timeOp, hs eta heta R hR, exterior_dr hS hs eta heta R hR,
    exterior_de hS hs eta heta R hR]

/-- `axialOp2` preserves exterior vanishing. -/
theorem exterior_axialOp2 {S : Set ℝ} (hS : IsOpen S) {f : Field}
    {B : ℝ} (hs : Exterior B S f) (h b : ℝ) : Exterior B S (axialOp2 h b f) :=
  exterior_axialOp hS (exterior_axialOp hS hs h b) h _

/-- The angular density vanishes beyond `B` when all its ingredients do. -/
theorem exterior_angularDensity {S : Set ℝ} (hS : IsOpen S) {n : ℕ}
    {v u e : History} (h B : ℝ) (hV : ∀ j, j ≤ n → Exterior B S (v j))
    (hU : ∀ j, j ≤ n → Exterior B S (u j)) (hE : Exterior B S (e n))
    (hprev : Exterior B S (axialOp2 h (orderExponent h (n - 1)) (e (n - 1)))) :
    Exterior B S (angularDensity h n v u e) := by
  have hr := exterior_dr hS (exterior_weighted (exterior_conv_left (v := e) hV) 1)
  have hz := exterior_axialOp hS (exterior_conv_left (v := e) hU) h (pressureExponent h n)
  have hvf : Exterior B S (angularViscousFlux (e n)) := by
    intro eta heta R hR
    simp [angularViscousFlux, hE eta heta R hR, exterior_dr hS hE eta heta R hR]
  have hk := exterior_dr hS hvf
  intro eta heta R hR
  simp [angularDensity, exterior_timeOp hS hE h (orderExponent h n) eta heta R hR,
    hr eta heta R hR, hz eta heta R hR, hk eta heta R hR, hprev eta heta R hR]

/-- The axial density vanishes beyond `B` when all its ingredients do. -/
theorem exterior_axialDensity {S : Set ℝ} (hS : IsOpen S) {n : ℕ}
    {v u : History} {p : Field} (h B : ℝ) (hV : ∀ j, j ≤ n → Exterior B S (v j))
    (hU : ∀ j, j ≤ n → Exterior B S (u j)) (hP : Exterior B S p)
    (hprev : Exterior B S (axialOp2 h (orderExponent h (n - 1)) (u (n - 1)))) :
    Exterior B S (axialDensity h n v u p) := by
  have hr := exterior_dr hS (exterior_conv_left (v := u) hV)
  have hcp : Exterior B S (fun w ↦ conv n u u w + p w) := by
    intro eta heta R hR
    change conv n u u (R, eta) + p (R, eta) = 0
    rw [exterior_conv_left hU eta heta R hR, hP eta heta R hR, add_zero]
  have hz := exterior_axialOp hS hcp h (pressureExponent h n)
  have hvf : Exterior B S (axialViscousFlux (u n)) := by
    intro eta heta R hR
    simp [axialViscousFlux, exterior_dr hS (hU n le_rfl) eta heta R hR]
  have hk := exterior_dr hS hvf
  intro eta heta R hR
  simp [axialDensity, exterior_timeOp hS (hU n le_rfl) h
    (orderExponent h n) eta heta R hR,
    hr eta heta R hR, hz eta heta R hR, hk eta heta R hR, hprev eta heta R hR]

end NavierStokes.SlowStressSupport
