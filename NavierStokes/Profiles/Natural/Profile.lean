/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Axis.Natural.Data.Coefficients

/-!
# Natural profiles in the original radial variable

Proposition B.2 builds the axis profile in the scaled radius `Y = Λ X` in the form (B.12):
`ϕ = ϕ∗ Φ`, `U = U∗ + Λ⁻¹ u` and a pressure `Π₀ + Λ⁻¹ P`. Read back in the original radius, the
scaled fixed point solves the unscaled system: the derivative rules of the two shapes in (B.12) turn
the scaled equations into the unscaled ones.

## Main definitions

* `affineProfile`, `angularProfile`: the two shapes in (B.12).
* `IsNaturalSolution`: the unscaled differential and integral system.
* `ProfileFamily`: the scaled fields of one fixed point, with the unscaled system, positivity of
  `ϕ` on `0 ≤ Λ X ≤ 4.1` and the slope bound at `Y = 4`.

## Main results

* `angular_equation_reconstruct`, `axial_equation_reconstruct`: a scaled solution gives the two
  profile equations in the original radius.
* `reconstruct_solution`: reconstruction preserves the full differential and integral system.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition B.2: the form (B.12) and its substitution into the system (B.15), read
  back in the original radius.
-/

public section

noncomputable section

namespace NavierStokes.NaturalProfile

open Set Filter NaturalAxisBridge NaturalAxisCoefficients
open scoped Topology ContDiff


/-- The map `(X, η) ↦ (Λ X, η)` from the original radius to the scaled radius `Y = Λ X`. -/
@[expose] def rescalePoint (Λ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (Λ * p.1, p.2)

/-- The points whose rescaled image lies in the analytic strip. -/
@[expose] def domain (Λ : ℝ) : Set (ℝ × ℝ) :=
  rescalePoint Λ ⁻¹' AxisEvaluation.strip window 20

/-- A scaled-radius field read in the original radius. -/
@[expose] def pullback (Λ : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := F (rescalePoint Λ p)

/-- The profile `b(η) + c F(Λ X, η)`, a fixed axis datum plus a scaled correction. -/
@[expose] def affineProfile (b : ℝ → ℝ) (c Λ : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  b p.2 + c * pullback Λ F p

/-- The profile `a(η) Φ(Λ X, η)`, an amplitude times a scaled angular factor. -/
@[expose] def angularProfile (a : ℝ → ℝ) (Λ : ℝ) (Φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  a p.2 * pullback Λ Φ p

/-- The rescaling map is smooth. -/
private theorem contDiff_rescalePoint (Λ : ℝ) : ContDiff ℝ ∞ (rescalePoint Λ) :=
  (contDiff_const.mul contDiff_fst).prodMk contDiff_snd

/-- The rescaled domain is open. -/
theorem domain_isOpen (Λ : ℝ) : IsOpen (domain Λ) :=
  (AxisEvaluation.strip_isOpen window 20).preimage (contDiff_rescalePoint Λ).continuous

/-- A field smooth on the strip pulls back to a smooth field on the rescaled domain. -/
private theorem pullback_smooth {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F (AxisEvaluation.strip window 20)) (Λ : ℝ) :
    ContDiffOn ℝ ∞ (pullback Λ F) (domain Λ) :=
  hF.comp (contDiff_rescalePoint Λ).contDiffOn (fun _ hp ↦ hp)

/-- Affine profiles built from smooth data are smooth. -/
private theorem affineProfile_smooth {b : ℝ → ℝ}
    (hb : ContDiffOn ℝ ∞ b (Ioo window.left window.right))
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F (AxisEvaluation.strip window 20))
    (c Λ : ℝ) : ContDiffOn ℝ ∞ (affineProfile b c Λ F) (domain Λ) :=
  (hb.comp contDiff_snd.contDiffOn (fun _ ↦ And.right)).add
    (contDiffOn_const.mul (pullback_smooth hF Λ))

/-- A smooth field is smooth along each radial slice. -/
private theorem sliceY_smooth {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F (AxisEvaluation.strip window 20))
    {p : ℝ × ℝ} (hp : p ∈ AxisEvaluation.strip window 20) :
    ContDiffAt ℝ ∞ (fun Y : ℝ ↦ F (Y, p.2)) p.1 :=
  (hF.contDiffAt ((AxisEvaluation.strip_isOpen window 20).mem_nhds hp)).comp p.1
    (contDiffAt_id.prodMk contDiffAt_const)

/-- A smooth field is smooth along each parameter slice. -/
private theorem sliceEta_smooth {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F (AxisEvaluation.strip window 20))
    {p : ℝ × ℝ} (hp : p ∈ AxisEvaluation.strip window 20) :
    ContDiffAt ℝ ∞ (fun η : ℝ ↦ F (p.1, η)) p.2 :=
  (hF.contDiffAt ((AxisEvaluation.strip_isOpen window 20).mem_nhds hp)).comp p.2
    (contDiffAt_const.prodMk contDiffAt_id)

/-- The radial derivative of a pullback carries the factor `Λ`. -/
private theorem pullback_hasDerivAt_Y {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F (AxisEvaluation.strip window 20))
    (Λ : ℝ) {p : ℝ × ℝ} (hp : p ∈ domain Λ) :
    HasDerivAt (fun X : ℝ ↦ pullback Λ F (X, p.2))
      (Λ * partialY F (rescalePoint Λ p)) p.1 := by
  have hf := (sliceY_smooth hF hp).differentiableAt (by norm_num)
  have hd := hf.hasDerivAt.comp p.1 ((hasDerivAt_id p.1).const_mul Λ)
  simp only [Function.comp_def, mul_one] at hd
  convert! hd using 1; simp only [rescalePoint, partialY, mul_comm]

/-- The second radial derivative of a pullback carries the factor `Λ²`. -/
private theorem pullback_second_Y {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F (AxisEvaluation.strip window 20))
    (Λ : ℝ) {p : ℝ × ℝ} (hp : p ∈ domain Λ) :
    iteratedDeriv 2 (fun X : ℝ ↦ pullback Λ F (X, p.2)) p.1 =
      Λ ^ 2 * iteratedDeriv 2 (fun Y : ℝ ↦ F (Y, p.2)) (Λ * p.1) := by
  have hs := sliceY_smooth hF hp
  have hs' : ContDiffAt ℝ 1 (deriv (fun Y : ℝ ↦ F (Y, p.2))) (Λ * p.1) :=
    hs.derivWithin (by simp)
  have hd := ((hs'.differentiableAt (by norm_num)).hasDerivAt.comp p.1
    ((hasDerivAt_id p.1).const_mul Λ)).const_mul Λ
  have heq : deriv (fun X : ℝ ↦ pullback Λ F (X, p.2)) =ᶠ[𝓝 p.1]
      (fun X : ℝ ↦ Λ * deriv (fun Y : ℝ ↦ F (Y, p.2)) (Λ * X)) := by
    have hc : Continuous (fun X : ℝ ↦ (Λ * X, p.2)) :=
      (continuous_const.mul continuous_id).prodMk continuous_const
    filter_upwards [hc.continuousAt.eventually
      ((AxisEvaluation.strip_isOpen window 20).mem_nhds hp)] with X hX
    exact (pullback_hasDerivAt_Y hF Λ (p := (X, p.2)) hX).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, heq.deriv_eq]
  convert! hd.deriv using 1
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  ring

/-- The radial derivative of an affine profile. -/
theorem affineProfile_partialY {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F (AxisEvaluation.strip window 20))
    (b : ℝ → ℝ) (c Λ : ℝ) {p : ℝ × ℝ} (hp : p ∈ domain Λ) :
    partialY (affineProfile b c Λ F) p = c * Λ * partialY F (rescalePoint Λ p) := by
  simpa only [affineProfile, partialY, mul_assoc] using
    ((pullback_hasDerivAt_Y hF Λ hp).const_mul c).const_add (b p.2) |>.deriv

/-- The parameter derivative of an affine profile. -/
theorem affineProfile_partialEta {b : ℝ → ℝ} {b' : ℝ}
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F (AxisEvaluation.strip window 20))
    (c Λ : ℝ) {p : ℝ × ℝ} (hp : p ∈ domain Λ) (hb : HasDerivAt b b' p.2) :
    partialEta (affineProfile b c Λ F) p = b' + c * partialEta F (rescalePoint Λ p) := by
  have hf := (sliceEta_smooth hF hp).differentiableAt (by norm_num)
  exact (hb.add (hf.hasDerivAt.const_mul c)).deriv

/-- The radial derivative of an angular profile. -/
theorem angularProfile_partialY {Φ : ℝ × ℝ → ℝ}
    (hΦ : ContDiffOn ℝ ∞ Φ (AxisEvaluation.strip window 20))
    (a : ℝ → ℝ) (Λ : ℝ) {p : ℝ × ℝ} (hp : p ∈ domain Λ) :
    partialY (angularProfile a Λ Φ) p = a p.2 * Λ * partialY Φ (rescalePoint Λ p) := by
  simpa only [angularProfile, partialY, mul_assoc] using
    ((pullback_hasDerivAt_Y hΦ Λ hp).const_mul (a p.2)).deriv

/-- The parameter derivative of an angular profile. -/
theorem angularProfile_partialEta {a : ℝ → ℝ} {a' : ℝ}
    {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ (AxisEvaluation.strip window 20))
    (Λ : ℝ) {p : ℝ × ℝ} (hp : p ∈ domain Λ) (ha : HasDerivAt a a' p.2) :
    partialEta (angularProfile a Λ Φ) p =
      a' * Φ (rescalePoint Λ p) + a p.2 * partialEta Φ (rescalePoint Λ p) := by
  have hf := (sliceEta_smooth hΦ hp).differentiableAt (by norm_num)
  exact (ha.mul hf.hasDerivAt).deriv

/-- The fixed polynomial and pressure fields, interpreted as real functions. -/
@[expose] def naturalData (h j σ : ℝ) (P0 : ℝ → ℝ) : ParameterData where
  A := NaturalAxisData.A h
  D := NaturalAxisData.D h
  h := h
  chi := NaturalAxisData.chi h j σ
  d := NaturalAxisData.d
  inverseL := fun η ↦ (NaturalAxisData.L h η)⁻¹
  uStar := NaturalAxisData.U j
  uStarEta := fun _ ↦ 4
  wStar := NaturalAxisData.W h j
  hStar := NaturalAxisData.H h j
  kappa := realGradient h j σ
  zStar := NaturalAxisData.Z h j P0

/-- A scaled solution for the coefficient-space parameters is a scaled solution for
`naturalData`, once the amplitude input equals `a₀` on the window. -/
theorem materialize_scaled {h j σ t : ℝ} {P0 a₀ : ℝ → ℝ}
    (v : CoefficientFamily h j σ P0) (a : AxisCoefficientSpace.AxisSpace window v.epsilon)
    (ha : ∀ η ∈ window.interval, inputValue window v.epsilon a η = a₀ η)
    {Φ u B P : ℝ × ℝ → ℝ}
    (hs : IsScaledSolution window
      (parameters window v.epsilon (v.elements .chi) v.axisData) t
      (inputValue window v.epsilon a) Φ u B P) :
    IsScaledSolution window (naturalData h j σ P0) t a₀ Φ u B P := by
  refine {
    phi_smooth := hs.phi_smooth
    u_smooth := hs.u_smooth
    average_smooth := hs.average_smooth
    pressure_smooth := hs.pressure_smooth
    phi_axis := hs.phi_axis
    u_axis := hs.u_axis
    average_axis := hs.average_axis
    pressure_axis := hs.pressure_axis
    average_equation := hs.average_equation
    average_integral := hs.average_integral
    pressure_equation := ?_
    pressure_integral := ?_
    angular_equation := ?_
    axial_equation := ?_
  }
  · intro p hp
    rw [hs.pressure_equation p hp, ha p.2 ⟨hp.2.1.le, hp.2.2.le⟩]
  · intro p hp
    rw [hs.pressure_integral p hp, ha p.2 ⟨hp.2.1.le, hp.2.2.le⟩]
  · intro p hp
    have hv : ∀ k, inputValue window v.epsilon (v.elements k) p.2 =
        realField h j σ P0 k p.2 := fun k ↦ v.value k ⟨hp.2.1.le, hp.2.2.le⟩
    simpa only [angularRemainder, reconstructedW, reconstructedU, reconstructedH,
      naturalData, parameters, CoefficientFamily.axisData, hv, realField] using
      hs.angular_equation p hp
  · intro p hp
    have hv : ∀ k, inputValue window v.epsilon (v.elements k) p.2 =
        realField h j σ P0 k p.2 := fun k ↦ v.value k ⟨hp.2.1.le, hp.2.2.le⟩
    simpa only [axialRemainder, reconstructedW, naturalData, parameters,
      CoefficientFamily.axisData, hv, realField] using hs.axial_equation p hp

/-- The amplitude `a(η)` is smooth on the parameter window, since the phase is analytic there. -/
theorem amplitude_smooth {h j σ : ℝ} {P0 : ℝ → ℝ}
    (d : AnalyticInputs h j σ P0) (Λ C : ℝ) :
    ContDiffOn ℝ ∞ (realAmplitude h j σ Λ C) (Ioo window.left window.right) := by
  intro η hη
  have hc : ContDiffAt ℂ ∞ (axisPhase h j σ) (η : ℂ) :=
    (d.phase_analytic (η : ℂ) (d.real_mem_compact ⟨hη.1.le, hη.2.le⟩)).contDiffAt
  have hr : ContDiffAt ℝ ∞ (realPhase h j σ) η := by
    simpa only [axisPhase_ofReal, Complex.ofReal_re] using hc.real_of_complex
  exact (((contDiffAt_const.mul hr).exp).mul contDiffAt_const).contDiffWithinAt

/-- The axis datum `U(η) = 4 η + j` has derivative `4`. -/
theorem uStar_hasDerivAt (j η : ℝ) : HasDerivAt (NaturalAxisData.U j) 4 η := by
  unfold NaturalAxisData.U; cas

/-- The axis datum `U` is smooth. -/
theorem uStar_smooth (j : ℝ) : ContDiff ℝ ∞ (NaturalAxisData.U j) :=
  (contDiff_const.mul contDiff_id).add contDiff_const

/-- The natural transport coefficient recovered from the true radial average. -/
@[expose] def transportW (h : ℝ) (V : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  1 - 2 * NaturalAxisData.D h * p.2 * V p - NaturalAxisData.d p.2 * partialEta V p

/-- The natural transport coefficient `D η + d(η) U`. -/
@[expose] def transportH (h : ℝ) (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  NaturalAxisData.D h * p.2 + NaturalAxisData.d p.2 * U p

/-- The coefficient `transportW` of an affine average is the reconstructed coefficient `W` of the
scaled problem. -/
theorem transportW_reconstruct {h j σ Λ : ℝ} (P0 : ℝ → ℝ) {B : ℝ × ℝ → ℝ}
    (hB : ContDiffOn ℝ ∞ B (AxisEvaluation.strip window 20))
    {p : ℝ × ℝ} (hp : p ∈ domain Λ) :
    transportW h (affineProfile (NaturalAxisData.U j) (1 / Λ) Λ B) p =
      reconstructedW (naturalData h j σ P0) (1 / Λ) B (rescalePoint Λ p) := by
  unfold transportW
  rw [affineProfile_partialEta hB (1 / Λ) Λ hp (uStar_hasDerivAt j p.2)]
  simp only [affineProfile, pullback, reconstructedW, naturalData, rescalePoint,
    NaturalAxisData.W]
  ring

/-- The coefficient `transportH` of an affine axial profile is the reconstructed coefficient `H` of
the scaled problem. -/
theorem transportH_reconstruct (h j σ Λ : ℝ) (P0 : ℝ → ℝ) (u : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) :
    transportH h (affineProfile (NaturalAxisData.U j) (1 / Λ) Λ u) p =
      reconstructedH (naturalData h j σ P0) (1 / Λ) u (rescalePoint Λ p) := by
  simp only [transportH, affineProfile, pullback, reconstructedH, naturalData,
    rescalePoint, NaturalAxisData.H]
  ring

/-- The identity `H κ = -L χ` between the fixed axis fields. -/
theorem gradient_identity (h j σ η : ℝ) :
    NaturalAxisData.H h j η * realGradient h j σ η =
      -NaturalAxisData.L h η * NaturalAxisData.chi h j σ η := by
  unfold realGradient NaturalAxisData.chi
  ring

/-- The unscaled system, with all derivatives taken on real functions. -/
structure IsNaturalSolution (h j Λ : ℝ) (P0 a₀ : ℝ → ℝ)
    (f U V Pr : ℝ × ℝ → ℝ) : Prop where
  /-- The angular profile is smooth on the natural-profile domain. -/
  f_smooth : ContDiffOn ℝ ∞ f (domain Λ)
  /-- The axial profile is smooth on the natural-profile domain. -/
  U_smooth : ContDiffOn ℝ ∞ U (domain Λ)
  /-- The averaged axial profile is smooth on the natural-profile domain. -/
  average_smooth : ContDiffOn ℝ ∞ V (domain Λ)
  /-- The pressure profile is smooth on the natural-profile domain. -/
  pressure_smooth : ContDiffOn ℝ ∞ Pr (domain Λ)
  /-- The axial profile takes the prescribed natural-axis values. -/
  U_axis : ∀ η ∈ Ioo window.left window.right, U (0, η) = NaturalAxisData.U j η
  /-- The averaged axial profile takes the prescribed natural-axis values. -/
  average_axis : ∀ η ∈ Ioo window.left window.right, V (0, η) = NaturalAxisData.U j η
  /-- The radial pressure derivative equals the squared angular profile. -/
  pressure_equation : ∀ p ∈ domain Λ, partialY Pr p = (f p) ^ 2
  /-- Squared radius times the averaged axial profile is the axial integral from the axis. -/
  average_integral : ∀ p ∈ domain Λ,
    p.1 * V p = ∫ X in (0 : ℝ)..p.1, U (X, p.2)
  /-- The pressure minus the axis datum is the integral of the squared angular profile. -/
  pressure_integral : ∀ p ∈ domain Λ,
    Pr p - P0 p.2 = ∫ X in (0 : ℝ)..p.1, (f (X, p.2)) ^ 2
  /-- The angular profile satisfies the natural-profile angular differential equation. -/
  angular_equation : ∀ p ∈ domain Λ,
    2 * NaturalAxisData.L h p.2 * radialDifferential 2 f p =
      transportW h V p * (p.1 * partialY f p + f p) +
      h * (1 - 2 * p.2 * U p) * f p + transportH h U p * partialEta f p
  /-- The axial profile satisfies the natural-profile axial differential equation. -/
  axial_equation : ∀ p ∈ domain Λ,
    2 * NaturalAxisData.L h p.2 * radialDifferential 1 U p =
      transportW h V p * (p.1 * partialY U p) +
      NaturalAxisData.A h * (1 - 2 * p.2 * U p) * U p +
      transportH h U p * partialEta U p + NaturalAxisData.d p.2 * partialEta Pr p -
      4 * NaturalAxisData.A h * p.2 * Pr p - 2 * p.2 * p.1 * partialY Pr p

/-- The algebra behind `angular_equation_reconstruct`: the scaled angular equation times the
rescaling factors. -/
private theorem angular_rescale_identity
    {Λ L X η h d u U W H Hs κ χ a φ φY φEta R : ℝ}
    (hΛ : Λ ≠ 0) (hL : L ≠ 0) (hχ : Hs * κ = -L * χ)
    (hH : H = Hs + (1 / Λ) * d * u)
    (heq : 2 * R = -χ * φ + (1 / Λ) * L⁻¹ *
      ((W + h * (1 - 2 * η * U) + d * u * κ) * φ +
        W * (Λ * X * φY) + H * φEta)) :
    2 * L * (a * Λ * R) = W * (X * (a * Λ * φY) + a * φ) +
      h * (1 - 2 * η * U) * (a * φ) + H * ((Λ * κ) * a * φ + a * φEta) := by grind

/-- The algebra behind `axial_equation_reconstruct`: the scaled axial equation times the rescaling
factors. -/
private theorem axial_rescale_identity
    {Λ L X η A d Us UsEta Hs W u uY uEta P0 P0Eta P PY PEta R : ℝ}
    (hΛ : Λ ≠ 0) (hL : L ≠ 0)
    (heq : 2 * R = -L⁻¹ *
      (-A * (1 - 2 * η * Us) * Us - Hs * UsEta - d * P0Eta + 4 * A * η * P0) +
      (1 / Λ) * L⁻¹ *
        (A * (1 - 4 * η * Us) * u - 2 * A * η * (1 / Λ) * u ^ 2 +
          W * (Λ * X * uY) + Hs * uEta + d * UsEta * u +
          (1 / Λ) * d * u * uEta - 4 * A * η * P + d * PEta - 2 * η * (Λ * X * PY))) :
    2 * L * R = W * (X * uY) +
      A * (1 - 2 * η * (Us + (1 / Λ) * u)) * (Us + (1 / Λ) * u) +
      (Hs + (1 / Λ) * d * u) * (UsEta + (1 / Λ) * uEta) +
      d * (P0Eta + (1 / Λ) * PEta) - 4 * A * η * (P0 + (1 / Λ) * P) -
      2 * η * X * PY := by grind

/-- A scaled solution gives the angular profile equation in the original radius. -/
private theorem angular_equation_reconstruct {h j σ Λ : ℝ} {P0 a₀ : ℝ → ℝ}
    (hsmall : NaturalAxisRange.Parameters h j) (hΛ : Λ ≠ 0)
    {Φ u B P : ℝ × ℝ → ℝ}
    (hs : IsScaledSolution window (naturalData h j σ P0) (1 / Λ) a₀ Φ u B P)
    {p : ℝ × ℝ} (hp : p ∈ domain Λ)
    (ha : HasDerivAt a₀ ((Λ * realGradient h j σ p.2) * a₀ p.2) p.2) :
    2 * NaturalAxisData.L h p.2 * radialDifferential 2 (angularProfile a₀ Λ Φ) p =
      transportW h (affineProfile (NaturalAxisData.U j) (1 / Λ) Λ B) p *
        (p.1 * partialY (angularProfile a₀ Λ Φ) p + angularProfile a₀ Λ Φ p) +
      h * (1 - 2 * p.2 * affineProfile (NaturalAxisData.U j) (1 / Λ) Λ u p) *
        angularProfile a₀ Λ Φ p +
      transportH h (affineProfile (NaturalAxisData.U j) (1 / Λ) Λ u) p *
        partialEta (angularProfile a₀ Λ Φ) p := by
  have angularProfile_radialDifferential {Φ : ℝ × ℝ → ℝ}
      (hΦ : ContDiffOn ℝ ∞ Φ (AxisEvaluation.strip window 20))
      (a : ℝ → ℝ) (Λ : ℝ) (r : ℕ) {p : ℝ × ℝ} (hp : p ∈ domain Λ) :
      radialDifferential r (angularProfile a Λ Φ) p =
        a p.2 * Λ * radialDifferential r Φ (rescalePoint Λ p) := by
    have hs : ContDiffAt ℝ 2 (fun X : ℝ ↦ pullback Λ Φ (X, p.2)) p.1 :=
      ((sliceY_smooth hΦ hp).comp p.1 (contDiffAt_const.mul contDiffAt_id)).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    unfold radialDifferential
    rw [angularProfile_partialY hΦ a Λ hp]
    change p.1 * iteratedDeriv 2 (fun X ↦ a p.2 * pullback Λ Φ (X, p.2)) p.1 + _ = _
    rw [iteratedDeriv_const_mul (a p.2) hs, pullback_second_Y hΦ Λ hp]
    dsimp [rescalePoint]
    ring
  rw [angularProfile_radialDifferential hs.phi_smooth a₀ Λ 2 hp,
    angularProfile_partialY hs.phi_smooth a₀ Λ hp,
    angularProfile_partialEta hs.phi_smooth Λ hp ha,
    transportW_reconstruct (σ := σ) P0 hs.average_smooth hp,
    transportH_reconstruct h j σ Λ P0 u p]
  have hL : NaturalAxisData.L h p.2 ≠ 0 :=
    (L_pos_on_window hsmall ⟨hp.2.1.le, hp.2.2.le⟩).ne'
  apply angular_rescale_identity hΛ hL (gradient_identity h j σ p.2)
    (H := reconstructedH (naturalData h j σ P0) (1 / Λ) u (rescalePoint Λ p))
    (Hs := NaturalAxisData.H h j p.2)
  · rfl
  · simpa only [angularRemainder, naturalData, reconstructedU, rescalePoint,
      affineProfile, pullback, mul_assoc] using hs.angular_equation (rescalePoint Λ p) hp

/-- A scaled solution gives the axial profile equation in the original radius. -/
private theorem axial_equation_reconstruct {h j σ Λ : ℝ} {P0 a₀ : ℝ → ℝ}
    (hsmall : NaturalAxisRange.Parameters h j) (hΛ : Λ ≠ 0)
    (hP0 : ContDiff ℝ ∞ P0) {Φ u B P : ℝ × ℝ → ℝ}
    (hs : IsScaledSolution window (naturalData h j σ P0) (1 / Λ) a₀ Φ u B P)
    {p : ℝ × ℝ} (hp : p ∈ domain Λ) :
    2 * NaturalAxisData.L h p.2 *
        radialDifferential 1 (affineProfile (NaturalAxisData.U j) (1 / Λ) Λ u) p =
      transportW h (affineProfile (NaturalAxisData.U j) (1 / Λ) Λ B) p *
        (p.1 * partialY (affineProfile (NaturalAxisData.U j) (1 / Λ) Λ u) p) +
      NaturalAxisData.A h *
        (1 - 2 * p.2 * affineProfile (NaturalAxisData.U j) (1 / Λ) Λ u p) *
        affineProfile (NaturalAxisData.U j) (1 / Λ) Λ u p +
      transportH h (affineProfile (NaturalAxisData.U j) (1 / Λ) Λ u) p *
        partialEta (affineProfile (NaturalAxisData.U j) (1 / Λ) Λ u) p +
      NaturalAxisData.d p.2 * partialEta (affineProfile P0 (1 / Λ) Λ P) p -
      4 * NaturalAxisData.A h * p.2 * affineProfile P0 (1 / Λ) Λ P p -
      2 * p.2 * p.1 * partialY (affineProfile P0 (1 / Λ) Λ P) p := by
  have affineProfile_radialDifferential {F : ℝ × ℝ → ℝ}
      (hF : ContDiffOn ℝ ∞ F (AxisEvaluation.strip window 20))
      (b : ℝ → ℝ) (c Λ : ℝ) (r : ℕ) {p : ℝ × ℝ} (hp : p ∈ domain Λ) :
      radialDifferential r (affineProfile b c Λ F) p =
        c * Λ * radialDifferential r F (rescalePoint Λ p) := by
    have hs : ContDiffAt ℝ 2 (fun X : ℝ ↦ pullback Λ F (X, p.2)) p.1 :=
      ((sliceY_smooth hF hp).comp p.1 (contDiffAt_const.mul contDiffAt_id)).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    unfold radialDifferential
    rw [affineProfile_partialY hF b c Λ hp]
    change p.1 * iteratedDeriv 2 (fun X ↦ b p.2 + c * pullback Λ F (X, p.2)) p.1 + _ = _
    rw [iteratedDeriv_const_add (by norm_num : 0 < (2 : ℕ)),
      iteratedDeriv_const_mul c hs, pullback_second_Y hF Λ hp]
    dsimp [rescalePoint]
    ring
  rw [affineProfile_radialDifferential hs.u_smooth (NaturalAxisData.U j) (1 / Λ) Λ 1 hp,
    affineProfile_partialY hs.u_smooth (NaturalAxisData.U j) (1 / Λ) Λ hp,
    affineProfile_partialY hs.pressure_smooth P0 (1 / Λ) Λ hp,
    affineProfile_partialEta hs.u_smooth (1 / Λ) Λ hp (uStar_hasDerivAt j p.2),
    affineProfile_partialEta hs.pressure_smooth (1 / Λ) Λ hp
      ((hP0.differentiable (by norm_num)).differentiableAt.hasDerivAt),
    transportW_reconstruct (σ := σ) P0 hs.average_smooth hp,
    transportH_reconstruct h j σ Λ P0 u p]
  simp only [one_div_mul_cancel hΛ, one_mul]
  have hL : NaturalAxisData.L h p.2 ≠ 0 :=
    (L_pos_on_window hsmall ⟨hp.2.1.le, hp.2.2.le⟩).ne'
  apply axial_rescale_identity hΛ hL
  simpa only [axialRemainder, naturalData, NaturalAxisData.Z, reconstructedH,
    rescalePoint, affineProfile, pullback, mul_assoc] using
      hs.axial_equation (rescalePoint Λ p) hp

/-- The rescaled domain contains the radial segment from the axis to each of its points. -/
theorem domain_segment {Λ : ℝ} (hΛ : 0 < Λ) {p : ℝ × ℝ} (hp : p ∈ domain Λ)
    {X : ℝ} (hX : X ∈ uIcc (0 : ℝ) p.1) : (X, p.2) ∈ domain Λ := by
  change (-20 < Λ * X ∧ Λ * X < 20) ∧ p.2 ∈ Ioo window.left window.right
  change (-20 < Λ * p.1 ∧ Λ * p.1 < 20) ∧ _ at hp
  refine ⟨?_, hp.2⟩
  rcases le_total 0 p.1 with hpos | hneg
  · rw [uIcc_of_le hpos] at hX
    constructor
    · have := mul_nonneg hΛ.le hX.1
      linarith
    · exact (mul_le_mul_of_nonneg_left hX.2 hΛ.le).trans_lt hp.1.2
  · rw [uIcc_of_ge hneg] at hX
    constructor
    · exact hp.1.1.trans_le (mul_le_mul_of_nonneg_left hX.1 hΛ.le)
    · have := mul_nonpos_of_nonneg_of_nonpos hΛ.le hX.2
      linarith

/-- The radial average identity passes from the scaled fields to the affine profiles. -/
private theorem average_integral_reconstruct {Λ : ℝ} (hΛ : 0 < Λ)
    (b : ℝ → ℝ) (c : ℝ) {u B : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ u (AxisEvaluation.strip window 20))
    (havg : ∀ q ∈ AxisEvaluation.strip window 20,
      q.1 * B q = ∫ Y in (0 : ℝ)..q.1, u (Y, q.2))
    {p : ℝ × ℝ} (hp : p ∈ domain Λ) :
    p.1 * affineProfile b c Λ B p =
      ∫ X in (0 : ℝ)..p.1, affineProfile b c Λ u (X, p.2) := by
  have hi : IntervalIntegrable (fun X : ℝ ↦ pullback Λ u (X, p.2))
      MeasureTheory.volume 0 p.1 := by
    apply ContinuousOn.intervalIntegrable
    exact (pullback_smooth hu Λ).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hx ↦ domain_segment hΛ hp hx)
  have hchange := intervalIntegral.integral_comp_mul_left
    (fun Y : ℝ ↦ u (Y, p.2)) hΛ.ne' (a := 0) (b := p.1)
  change p.1 * (b p.2 + c * B (rescalePoint Λ p)) =
    ∫ X in (0 : ℝ)..p.1, b p.2 + c * pullback Λ u (X, p.2)
  rw [intervalIntegral.integral_add intervalIntegrable_const (hi.const_mul c),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
  change _ = (p.1 - 0) * b p.2 + c * ∫ X in (0 : ℝ)..p.1, u (Λ * X, p.2)
  rw [hchange]
  simp only [mul_zero, smul_eq_mul, sub_zero]
  have hav := havg (rescalePoint Λ p) hp
  dsimp only [rescalePoint] at hav
  rw [← hav]
  dsimp [rescalePoint]
  field_simp

/-- Reconstruction preserves the full differential and integral system. -/
theorem reconstruct_solution {h j σ Λ : ℝ} {P0 a₀ : ℝ → ℝ}
    (hsmall : NaturalAxisRange.Parameters h j) (hΛ : 0 < Λ)
    (hP0 : ContDiff ℝ ∞ P0)
    (haSmooth : ContDiffOn ℝ ∞ a₀ (Ioo window.left window.right))
    (ha : ∀ η ∈ Ioo window.left window.right,
      HasDerivAt a₀ ((Λ * realGradient h j σ η) * a₀ η) η)
    {Φ u B P : ℝ × ℝ → ℝ}
    (hs : IsScaledSolution window (naturalData h j σ P0) (1 / Λ) a₀ Φ u B P) :
    IsNaturalSolution h j Λ P0 a₀ (angularProfile a₀ Λ Φ)
      (affineProfile (NaturalAxisData.U j) (1 / Λ) Λ u)
      (affineProfile (NaturalAxisData.U j) (1 / Λ) Λ B)
      (affineProfile P0 (1 / Λ) Λ P) := by
  have angularProfile_smooth {a : ℝ → ℝ}
      (ha : ContDiffOn ℝ ∞ a (Ioo window.left window.right))
      {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ (AxisEvaluation.strip window 20))
      (Λ : ℝ) : ContDiffOn ℝ ∞ (angularProfile a Λ Φ) (domain Λ) :=
    (ha.comp contDiff_snd.contDiffOn (fun _ ↦ And.right)).mul (pullback_smooth hΦ Λ)
  refine {
    f_smooth := angularProfile_smooth haSmooth hs.phi_smooth Λ
    U_smooth := affineProfile_smooth (uStar_smooth j).contDiffOn hs.u_smooth (1 / Λ) Λ
    average_smooth := affineProfile_smooth (uStar_smooth j).contDiffOn hs.average_smooth (1 / Λ) Λ
    pressure_smooth := affineProfile_smooth hP0.contDiffOn hs.pressure_smooth (1 / Λ) Λ
    U_axis := ?_
    average_axis := ?_
    pressure_equation := ?_
    average_integral := fun p hp ↦ average_integral_reconstruct hΛ (NaturalAxisData.U j)
      (1 / Λ) hs.u_smooth hs.average_integral hp
    pressure_integral := ?_
    angular_equation := fun p hp ↦ angular_equation_reconstruct hsmall hΛ.ne' hs hp (ha p.2 hp.2)
    axial_equation := fun p hp ↦ axial_equation_reconstruct hsmall hΛ.ne' hP0 hs hp
  }
  · intro η hη
    simp only [affineProfile, pullback, rescalePoint, mul_zero, hs.u_axis η hη, add_zero]
  · intro η hη
    simp only [affineProfile, pullback, rescalePoint, mul_zero, hs.average_axis η hη,
      hs.u_axis η hη, add_zero]
  · intro p hp
    rw [affineProfile_partialY hs.pressure_smooth P0 (1 / Λ) Λ hp,
      one_div_mul_cancel hΛ.ne', one_mul, hs.pressure_equation (rescalePoint Λ p) hp]
    simp only [angularProfile, pullback, rescalePoint, mul_pow]
  · intro p hp
    change P0 p.2 + (1 / Λ) * P (rescalePoint Λ p) - P0 p.2 = _
    rw [add_sub_cancel_left, hs.pressure_integral (rescalePoint Λ p) hp]
    have he := intervalIntegral.integral_comp_mul_left
      (fun Y : ℝ ↦ (a₀ p.2) ^ 2 * (Φ (Y, p.2)) ^ 2) hΛ.ne' (a := 0) (b := p.1)
    simpa only [angularProfile, pullback, rescalePoint, mul_zero, smul_eq_mul, mul_pow,
      one_div] using he.symm

/-- The logarithmic slope of an angular profile at `X = 4/Λ` is the scaled slope at `Y = 4`. -/
theorem angularProfile_log_slope_at_four {Λ : ℝ} (hΛ : 0 < Λ)
    {a : ℝ → ℝ} {Φ : ℝ × ℝ → ℝ}
    (hΦ : ContDiffOn ℝ ∞ Φ (AxisEvaluation.strip window 20))
    {η : ℝ} (hη : η ∈ Ioo window.left window.right)
    (ha : 0 < a η) (hval : 0 < Φ (4, η)) :
    -2 * (4 / Λ) * partialY (angularProfile a Λ Φ) (4 / Λ, η) /
        angularProfile a Λ Φ (4 / Λ, η) =
      -8 * partialY Φ (4, η) / Φ (4, η) := by
  have hrad : Λ * (4 / Λ) = 4 := by field_simp
  have hp : (4 / Λ, η) ∈ domain Λ := by
    change (Λ * (4 / Λ), η) ∈ AxisEvaluation.strip window 20
    rw [hrad]
    exact ⟨by norm_num, hη⟩
  rw [angularProfile_partialY hΦ a Λ hp]
  simp only [angularProfile, pullback, rescalePoint, hrad]
  field_simp; ring

/-- The constant in the uniform mixed error bound of the scaled fixed point. -/
@[expose] def profileErrorConstant {h j σ : ℝ} {P0 : ℝ → ℝ}
    (d : AnalyticInputs h j σ P0) : ℝ :=
  errorConstant window d.coefficients.epsilon_pos (d.coefficients.elements .chi)
    d.coefficients.axisData d.amplitudeBound d.amplitudeBound_nonneg

/-- The functions and estimates obtained from one coefficient-space
fixed point. All unscaled functions are explicit expressions in these fields. -/
structure ProfileFamily {h j σ : ℝ} {P0 : ℝ → ℝ}
    (d : AnalyticInputs h j σ P0) (Λ C : ℝ) where
  /-- The scaled angular factor `Φ(Y, η)`. -/
  phi : ℝ × ℝ → ℝ
  /-- The scaled axial correction `u(Y, η)`. -/
  u : ℝ × ℝ → ℝ
  /-- The scaled correction `ū(Y, η)` of the radial average. -/
  average : ℝ × ℝ → ℝ
  /-- The scaled pressure correction `P(Y, η)`. -/
  pressure : ℝ × ℝ → ℝ
  /-- The rescaled fields satisfy the natural-profile equations with the prescribed axis datum. -/
  natural : IsNaturalSolution h j Λ P0 (realAmplitude h j σ Λ C)
    (angularProfile (realAmplitude h j σ Λ C) Λ phi)
    (affineProfile (NaturalAxisData.U j) (1 / Λ) Λ u)
    (affineProfile (NaturalAxisData.U j) (1 / Λ) Λ average)
    (affineProfile P0 (1 / Λ) Λ pressure)
  /-- The rescaled angular profile is positive on the specified scaled-radius interval. -/
  positive : ∀ p ∈ domain Λ, 0 ≤ Λ * p.1 → Λ * p.1 ≤ 41 / 10 →
    0 < angularProfile (realAmplitude h j σ Λ C) Λ phi p
  /-- When `χ ≥ 99/100`, the normalized angular slope at radius `4/Λ` exceeds `23/10`. -/
  slope : ∀ η ∈ Ioo window.left window.right, 99 / 100 ≤ NaturalAxisData.chi h j σ η →
    23 / 10 <
      -2 * (4 / Λ) * partialY (angularProfile (realAmplitude h j σ Λ C) Λ phi) (4 / Λ, η) /
        angularProfile (realAmplitude h j σ Λ C) Λ phi (4 / Λ, η)

/-- The angular profile `f = a(η) Φ(Λ X, η)`. -/
@[expose] def ProfileFamily.f {h j σ Λ C : ℝ} {P0 : ℝ → ℝ} {d : AnalyticInputs h j σ P0}
    (F : ProfileFamily d Λ C) : ℝ × ℝ → ℝ :=
  angularProfile (realAmplitude h j σ Λ C) Λ F.phi

/-- The axial profile `U(η) + Λ⁻¹ u(Λ X, η)`. -/
@[expose] def ProfileFamily.U {h j σ Λ C : ℝ} {P0 : ℝ → ℝ} {d : AnalyticInputs h j σ P0}
    (F : ProfileFamily d Λ C) : ℝ × ℝ → ℝ :=
  affineProfile (NaturalAxisData.U j) (1 / Λ) Λ F.u

/-- The radial average `U(η) + Λ⁻¹ ū(Λ X, η)`. -/
@[expose] def ProfileFamily.Ubar {h j σ Λ C : ℝ} {P0 : ℝ → ℝ} {d : AnalyticInputs h j σ P0}
    (F : ProfileFamily d Λ C) : ℝ × ℝ → ℝ :=
  affineProfile (NaturalAxisData.U j) (1 / Λ) Λ F.average

/-- The pressure `P₀(η) + Λ⁻¹ P(Λ X, η)`. -/
@[expose] def ProfileFamily.Pi {h j σ Λ C : ℝ} {P0 : ℝ → ℝ} {d : AnalyticInputs h j σ P0}
    (F : ProfileFamily d Λ C) : ℝ × ℝ → ℝ :=
  affineProfile P0 (1 / Λ) Λ F.pressure

end NavierStokes.NaturalProfile

end
