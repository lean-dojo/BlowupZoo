/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Iteration.Localization.CurlRealization

/-!
# Wave identities at closed native-cell points

The pointwise identities behind the amplitude equation (7.5) and the curl construction of §7.4
in the paper, at a single point of a closed native cell. All derivatives are ambient
derivatives at the selected point, so no openness of a quantitative control cell and no zero
germ at its flat boundary is required.

The vector Laplacian and the linear residual of a harmonic mode split into principal and
remainder parts. The corrected amplitude is the curl (7.37) of the potential (7.38), and this curl
is divergence free, also for native copies. Once the principal equation is solved, the cutoff
residual (7.40) plus the source is the constructed good term plus the excluded slot error.

## Main definitions

* `GeometryAt`: the cylindrical frame identities at one ambient point.
* `AngularData`, `RawJetsAt`: the symmetries and input jets at the point.

## Main results

* `cylindricalCurl_vectorPotential_of_differentiable`: the curl identity (7.38) at a point.
* `RawJetsAt.cancellation`: the cutoff residual identity (7.40).
* `native_realizes_curl_at`, `native_divergence_zero_at`: the same for native copies.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 7.7 and equations (7.40) and (9.2): the curl (7.37) of the potential (7.38), its zero
  divergence, the cutoff residual and the principal split, at one point of a closed cell.
-/

open NavierStokes.HarmonicCalculus (ComplexVector)

namespace NavierStokes.ClosedNativeWaveIdentities

noncomputable section

open Set Function Filter HarmonicCalculus LinearWaveBounds WeightedClasses
open scoped Topology ContDiff BigOperators

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The vector Laplacian of an angle-independent mode splits into the viscous
remainder and the principal wave-number term. -/
private theorem vectorLaplacian_mode_split_at (R : D → ℝ) {Vr Vθ Vz : D → D} (κ : ℝ)
    {Φ : D → ℝ} {a : D → ComplexVector} {pθ : ℝ} {x : D}
    (hr : ContDiffAt ℝ ∞ Vr x) (hθ : ContDiffAt ℝ ∞ Vθ x) (hz : ContDiffAt ℝ ∞ Vz x)
    (hΦ : ContDiffAt ℝ ∞ Φ x) (ha : ∀ i, ContDiffAt ℝ ∞ (fun y ↦ a y i) x)
    (haθ : ∀ i, along Vθ (fun y ↦ a y i) =ᶠ[𝓝 x] fun _ ↦ 0)
    (hΦθ : along Vθ Φ =ᶠ[𝓝 x] fun _ ↦ pθ) :
    cylindricalVectorLaplacian R Vr Vθ Vz (vectorMode κ Φ a) x = fun i ↦
      (LinearWaveResidual.viscousRemainder R Vr Vθ Vz κ Φ a x i -
        (κ : ℂ) ^ 2 * Complex.ofReal (‖phaseNormal R Vr Vθ Vz Φ x‖ ^ 2) * a x i) *
        carrier κ Φ x := by
  have hc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : D → E} {c : E}
      (hf : along Vθ f =ᶠ[𝓝 x] fun _ ↦ c) : along Vθ (along Vθ f) x = 0 := by
    rw [(ParticularWaveAssembly.along_germ hf Vθ).self_of_nhds]
    simp [along]
  rw [cylindricalVectorLaplacian_mode_at R κ hr hθ hz hΦ ha]
  ext i
  fin_cases i <;>
    simp only [cylindricalVectorLaplacian, cylindricalLaplacian, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, Complex.real_smul, Complex.ofReal_inv, hc (haθ _), smul_zero,
      add_zero, angularGenerator, (haθ _).self_of_nhds, neg_zero, Matrix.cons_val_zero, mul_zero,
      Matrix.cons_val_one, zero_add, smul_neg, Complex.ofReal_pow, phaseCross, smul_eq_mul,
      hc hΦθ, Complex.ofReal_add, Complex.ofReal_mul, phaseNormal, div_eq_mul_inv, mul_neg,
      LinearWaveResidual.viscousRemainder, Matrix.cons_val, mul_eq_mul_right_iff] <;>
    (left; ring1)

/-- The linear residual of a mode splits into the principal part of (7.5) and a
remainder, times the carrier. -/
private theorem linearResidual_mode_split_at (ε κ : ℝ) (R b F G : D → ℝ)
    {Vr Vθ Vz : D → D} (Vf Vs : D → D) {Φ : D → ℝ} {a : D → ComplexVector}
    {p : D → ℂ} {pθ : ℝ} {x : D}
    (hr : ContDiffAt ℝ ∞ Vr x) (hθ : ContDiffAt ℝ ∞ Vθ x) (hz : ContDiffAt ℝ ∞ Vz x)
    (hΦ : ContDiffAt ℝ ∞ Φ x) (ha : ∀ i, ContDiffAt ℝ ∞ (fun y ↦ a y i) x)
    (hR : DifferentiableAt ℝ R x) (hF : DifferentiableAt ℝ F x)
    (hRx : R x ≠ 0) (hDr : along Vr R x = 1)
    (hBθ : ∀ i, along Vθ (fun y ↦ LinearWaveResidual.base R b F G y i) x = 0)
    (haθ : ∀ i, along Vθ (fun y ↦ a y i) =ᶠ[𝓝 x] fun _ ↦ 0)
    (hΦθ : along Vθ Φ =ᶠ[𝓝 x] fun _ ↦ pθ)
    (hp : DifferentiableAt ℝ p x) (hpθ : along Vθ p x = 0) :
    LinearWaveResidual.linearResidual ε R Vr Vθ Vz (LinearWaveResidual.timeDirection ε Vf Vs)
      (LinearWaveResidual.complexBase R b F G) (vectorMode κ Φ a) (mode κ Φ p) x = fun i ↦
      (LinearWaveResidual.principal ε κ R F G Vr Vθ Vz Vf Φ a p x i +
        LinearWaveResidual.remainder ε κ R b F G Vr Vθ Vz Vf Vs Φ a p x i) * carrier κ Φ x := by
  have dΦ := hΦ.differentiableAt (by simp)
  have da i := (ha i).differentiableAt (by simp)
  have hadv := LinearWaveResidual.linearAdvection_mode R b F G Vr Vθ Vz κ hR hF hRx hDr
    hBθ dΦ da (fun i ↦ (haθ i).self_of_nhds)
  have hlap := vectorLaplacian_mode_split_at R κ hr hθ hz hΦ ha haθ hΦθ
  have hg := LinearWaveResidual.gradient_mode R Vr Vθ Vz κ dΦ hp hpθ
  ext i
  have hadvi := congrFun hadv i
  have hlapi := congrFun hlap i
  have hgi := congrFun hg i
  unfold LinearWaveResidual.linearResidual
  rw [show along (LinearWaveResidual.timeDirection ε Vf Vs) (fun y ↦ vectorMode κ Φ a y i) x =
      (along (LinearWaveResidual.timeDirection ε Vf Vs) (fun y ↦ a y i) x +
        phaseFactor κ * Complex.ofReal (along (LinearWaveResidual.timeDirection ε Vf Vs) Φ x) *
            a x i) *
          carrier κ Φ x from along_mode _ κ dΦ (da i)]
  rw [add_assoc _ (LinearWaveResidual.transport R Vr Vθ Vz (LinearWaveResidual.complexBase R b F G)
    (vectorMode κ Φ a) x i) (LinearWaveResidual.transport R Vr Vθ Vz (vectorMode κ Φ a)
      (LinearWaveResidual.complexBase R b F G) x i)]
  rw [hadvi, hlapi, hgi]
  simp only [LinearWaveResidual.principal, LinearWaveResidual.remainder,
    LinearWaveResidual.slowTransport, LinearWaveResidual.materialPhaseDefect,
    LinearWaveResidual.along_timeDirection, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_pow]
  ring

section Curl

open CurlClassBounds

/-- The phase normal is smooth where its inputs are smooth and the radius is nonzero. -/
private theorem phaseNormal_contDiffAt {R : D → ℝ} {Vr Vθ Vz : D → D} {Φ : D → ℝ} {x : D}
    (hR : ContDiffAt ℝ ∞ R x) (hRn : R x ≠ 0)
    (hr : ContDiffAt ℝ ∞ Vr x) (hθ : ContDiffAt ℝ ∞ Vθ x) (hz : ContDiffAt ℝ ∞ Vz x)
    (hΦ : ContDiffAt ℝ ∞ Φ x) : ContDiffAt ℝ ∞ (phaseNormal R Vr Vθ Vz Φ) x := by
  apply (contDiffAt_piLp 2).mpr
  intro i
  fin_cases i
  · exact contDiffAt_along hr hΦ
  · exact (contDiffAt_along hθ hΦ).div hR hRn
  · exact contDiffAt_along hz hΦ

/-- The normal coefficient is smooth where the normal does not vanish. -/
private theorem normalCoefficient_contDiffAt {N : D → RealVector} {a : D → ComplexVector} {x : D}
    (hN : ContDiffAt ℝ ∞ N x) (ha : ContDiffAt ℝ ∞ a x) (hne : N x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y ↦ normalCoefficient (N y) (a y)) x := by
  have hnorm := (contDiff_norm_sq ℝ).contDiffAt.comp x hN
  exact (hnorm.inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))).smul
    ((complexCrossLinear.contDiff.contDiffAt.comp x
      (complexify.contDiff.contDiffAt.comp x hN)).clm_apply ha)

/-- The vector potential (7.38) is smooth where the phase normal does not vanish. -/
private theorem vectorPotential_contDiffAt (K : ℝ) {R : D → ℝ} {Vr Vθ Vz : D → D}
    {Φ : D → ℝ} {a : D → ComplexVector} {x : D}
    (hR : ContDiffAt ℝ ∞ R x) (hRn : R x ≠ 0)
    (hr : ContDiffAt ℝ ∞ Vr x) (hθ : ContDiffAt ℝ ∞ Vθ x) (hz : ContDiffAt ℝ ∞ Vz x)
    (hΦ : ContDiffAt ℝ ∞ Φ x) (ha : ContDiffAt ℝ ∞ a x)
    (hn : phaseNormal R Vr Vθ Vz Φ x ≠ 0) :
    ContDiffAt ℝ ∞ (vectorPotential K R Vr Vθ Vz Φ a) x := by
  have hB := normalCoefficient_contDiffAt (phaseNormal_contDiffAt hR hRn hr hθ hz hΦ) ha hn
  exact contDiffAt_pi.mpr fun i ↦ (contDiffAt_pi.mp (hB.const_smul (inverseCarrier K)) i).mul
    (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x hΦ)).cexp

/-- The curl remainder of a smooth coefficient is smooth. -/
private theorem curlRemainder_contDiffAt (K : ℝ) {R : D → ℝ} {Vr Vθ Vz : D → D}
    {B : D → ComplexVector} {x : D}
    (hR : ContDiffAt ℝ ∞ R x) (hRn : R x ≠ 0)
    (hr : ContDiffAt ℝ ∞ Vr x) (hθ : ContDiffAt ℝ ∞ Vθ x) (hz : ContDiffAt ℝ ∞ Vz x)
    (hB : ContDiffAt ℝ ∞ B x) : ContDiffAt ℝ ∞ (curlRemainder K R Vr Vθ Vz B) x := by
  have he : curlRemainder K R Vr Vθ Vz B =
      fun y ↦ inverseCarrier K • cylindricalCurl R Vr Vθ Vz B y :=
    funext (curlRemainder_eq K R Vr Vθ Vz B)
  have hb := contDiffAt_pi.mp hB
  have hDr i := contDiffAt_along hr (hb i)
  have hDθ i := contDiffAt_along hθ (hb i)
  have hDz i := contDiffAt_along hz (hb i)
  rw [he]
  refine ContDiffAt.const_smul (inverseCarrier K) (contDiffAt_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact ((hR.inv hRn).smul (hDθ 2)).sub (hDz 1)
  · exact (hDz 0).sub (hDr 2)
  · exact ((hDr 1).add ((hR.inv hRn).smul (hb 1))).sub ((hR.inv hRn).smul (hDθ 0))

/-- Curl realization itself uses the first coefficient derivatives and
tangency at the selected point, with no surrounding geometric identities. -/
theorem cylindricalCurl_vectorPotential_of_differentiable
    (R : D → ℝ) (Vr Vθ Vz : D → D) {K : ℝ} (hK : K ≠ 0)
    {Φ : D → ℝ} {a : D → ComplexVector} {x : D}
    (hΦ : DifferentiableAt ℝ Φ x)
    (hB : ∀ i, DifferentiableAt ℝ (fun y ↦ coefficient R Vr Vθ Vz Φ a y i) x)
    (hn : phaseNormal R Vr Vθ Vz Φ x ≠ 0)
    (ht : normalDot (phaseNormal R Vr Vθ Vz Φ x) (a x) = 0) :
    cylindricalCurl R Vr Vθ Vz (vectorPotential K R Vr Vθ Vz Φ a) x =
      vectorMode K Φ (realizedCoefficient K R Vr Vθ Vz Φ a) x := by
  have hcross := normalCross_normalCoefficient hn ht
  rw [vectorPotential, cylindricalCurl_vectorMode R Vr Vθ Vz K
    (B := fun y ↦ inverseCarrier K • coefficient R Vr Vθ Vz Φ a y) hΦ
    (fun i ↦ (hB i).const_smul (inverseCarrier K)),
    cylindricalCurl_const_smul R Vr Vθ Vz (inverseCarrier K) hB, normalCross_smul]
  change (fun i ↦ ((inverseCarrier K • cylindricalCurl R Vr Vθ Vz (coefficient R Vr Vθ Vz Φ a) x)
      i +
      phaseFactor K * (inverseCarrier K • normalCross (phaseNormal R Vr Vθ Vz Φ x)
        (normalCoefficient (phaseNormal R Vr Vθ Vz Φ x) (a x))) i) * carrier K Φ x) = _
  rw [hcross]
  ext i
  simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, vectorMode, mode,
    realizedCoefficient, Pi.add_apply, curlRemainder_eq]
  have hc : phaseFactor K * inverseCarrier K = -1 := by
    rw [mul_comm, inverseCarrier_phaseFactor hK]
  calc
    _ = (inverseCarrier K * cylindricalCurl R Vr Vθ Vz (coefficient R Vr Vθ Vz Φ a) x i -
        (phaseFactor K * inverseCarrier K) * a x i) * carrier K Φ x := by ring
    _ = _ := by rw [hc]; ring

/-- The curl identity (7.38) holds on a neighborhood when tangency holds on one. -/
private theorem cylindricalCurl_vectorPotential_germ {K : ℝ} (hK : K ≠ 0)
    {R : D → ℝ} {Vr Vθ Vz : D → D} {Φ : D → ℝ} {a : D → ComplexVector} {x : D}
    (hR : ContDiffAt ℝ ∞ R x) (hRn : R x ≠ 0)
    (hr : ContDiffAt ℝ ∞ Vr x) (hθ : ContDiffAt ℝ ∞ Vθ x) (hz : ContDiffAt ℝ ∞ Vz x)
    (hΦ : ContDiffAt ℝ ∞ Φ x) (ha : ContDiffAt ℝ ∞ a x)
    (hn : phaseNormal R Vr Vθ Vz Φ x ≠ 0)
    (ht : (fun y ↦ normalDot (phaseNormal R Vr Vθ Vz Φ y) (a y)) =ᶠ[𝓝 x] fun _ ↦ 0) :
    cylindricalCurl R Vr Vθ Vz (vectorPotential K R Vr Vθ Vz Φ a) =ᶠ[𝓝 x]
      vectorMode K Φ (realizedCoefficient K R Vr Vθ Vz Φ a) := by
  have hN := phaseNormal_contDiffAt hR hRn hr hθ hz hΦ
  have hB := normalCoefficient_contDiffAt hN ha hn
  filter_upwards [eventually_differentiableAt hΦ, eventually_differentiableAt hB,
    hN.continuousAt.eventually_ne hn, ht] with y hpy hby hny hty
  exact cylindricalCurl_vectorPotential_of_differentiable R Vr Vθ Vz hK hpy
    (fun i ↦ differentiableAt_pi.mp hby i) hny hty

/-- The cylindrical frame identities at one ambient point. -/
structure GeometryAt (R : D → ℝ) (Vr Vθ Vz : D → D) (x : D) : Prop where
  /-- The radius is smooth at the chosen point. -/
  radius_smooth : ContDiffAt ℝ ∞ R x
  /-- The radius is nonzero at the chosen point. -/
  radius_ne : R x ≠ 0
  /-- The radial vector field is smooth at the chosen point. -/
  radial_smooth : ContDiffAt ℝ ∞ Vr x
  /-- The angular vector field is smooth at the chosen point. -/
  angular_smooth : ContDiffAt ℝ ∞ Vθ x
  /-- The axial vector field is smooth at the chosen point. -/
  axial_smooth : ContDiffAt ℝ ∞ Vz x
  /-- The radial directional derivative of the radius is one at the point. -/
  radial_radius : along Vr R x = 1
  /-- The angular directional derivative of the radius vanishes at the point. -/
  angular_radius : along Vθ R x = 0
  /-- The axial directional derivative of the radius vanishes at the point. -/
  axial_radius : along Vz R x = 0
  /-- The radial and angular vector fields have zero bracket at the chosen point. -/
  radial_angular : fderiv ℝ Vθ x (Vr x) = fderiv ℝ Vr x (Vθ x)
  /-- The radial and axial vector fields have zero bracket at the chosen point. -/
  radial_axial : fderiv ℝ Vz x (Vr x) = fderiv ℝ Vr x (Vz x)
  /-- The angular and axial vector fields have zero bracket at the chosen point. -/
  angular_axial : fderiv ℝ Vz x (Vθ x) = fderiv ℝ Vθ x (Vz x)

/-- The cylindrical divergence of a cylindrical curl vanishes at a point where the
frame identities hold. -/
private theorem divergence_curl_zero_at {R : D → ℝ} {Vr Vθ Vz : D → D} {x : D}
    (G : GeometryAt R Vr Vθ Vz x) {B : D → ComplexVector} (hB : ContDiffAt ℝ ∞ B x) :
    cylindricalDivergence R Vr Vθ Vz (cylindricalCurl R Vr Vθ Vz B) x = 0 := by
  have hBi := contDiffAt_pi.mp hB
  have db i := (hBi i).differentiableAt (by simp)
  have dr i := (contDiffAt_along G.radial_smooth (hBi i)).differentiableAt (by simp)
  have dθ i := (contDiffAt_along G.angular_smooth (hBi i)).differentiableAt (by simp)
  have dz i := (contDiffAt_along G.axial_smooth (hBi i)).differentiableAt (by simp)
  have dinv := (G.radius_smooth.inv G.radius_ne).differentiableAt (by simp)
  change DifferentiableAt ℝ (fun y ↦ (R y)⁻¹) x at dinv
  have dR := G.radius_smooth.differentiableAt (by simp)
  have dVr := G.radial_smooth.differentiableAt (by simp)
  have dVθ := G.angular_smooth.differentiableAt (by simp)
  have dVz := G.axial_smooth.differentiableAt (by simp)
  have crθ i := along_commute (hBi i) dVr dVθ G.radial_angular
  have crz i := along_commute (hBi i) dVr dVz G.radial_axial
  have cθz i := along_commute (hBi i) dVθ dVz G.angular_axial
  have hir : along Vr (fun y ↦ (R y)⁻¹) x = -((R x)⁻¹) ^ 2 := by
    rw [along_inv Vr dR G.radius_ne, G.radial_radius]
    simp
  have hiz : along Vz (fun y ↦ (R y)⁻¹) x = 0 := by
    rw [along_inv Vz dR G.radius_ne, G.axial_radius, mul_zero]
  simp only [cylindricalDivergence, cylindricalCurl,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
  rw [along_sub Vr (dinv.fun_smul (dθ 2)) (dz 1),
    along_sub Vθ (dz 0) (dr 2),
    along_sub Vz ((dr 1).fun_add (dinv.fun_smul (db 1))) (dinv.fun_smul (dθ 0)),
    along_add Vz (dr 1) (dinv.fun_smul (db 1)), along_real_smul Vr dinv (dθ 2),
    along_real_smul Vz dinv (db 1), along_real_smul Vz dinv (dθ 0), hir, hiz, crθ 2, crz 1, cθz 0]
  simp only [zero_smul, zero_add, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_pow]
  ring

/-- The cylindrical divergence depends only on the germ of the field. -/
private theorem cylindricalDivergence_germ {R : D → ℝ} {Vr Vθ Vz : D → D}
    {a b : D → ComplexVector} {x : D} (h : a =ᶠ[𝓝 x] b) :
    cylindricalDivergence R Vr Vθ Vz a x = cylindricalDivergence R Vr Vθ Vz b x := by
  have hc (V : D → D) i : along V (fun y ↦ a y i) x = along V (fun y ↦ b y i) x :=
    (ParticularWaveAssembly.along_germ (h.fun_comp (fun z ↦ z i)) V).self_of_nhds
  unfold cylindricalDivergence
  rw [hc Vr 0, hc Vθ 1, hc Vz 2, h.self_of_nhds]

end Curl

/-! ## Cutoff and curl residual from pointwise data -/

/-- These are symmetries of the uncorrected input fields. -/
structure AngularData (a : WaveCoefficients D) (s : StripData D) (d : GraphDirections D)
    (ψ : ℕ → D → ℝ) (n : ℕ) : Prop where
  /-- The radius is invariant under translation in the angular direction. -/
  radius : CopyAngularInvariance.Invariant d.angular (a.radius n)
  /-- The radial base velocity is invariant under angular translation. -/
  radial_base : CopyAngularInvariance.Invariant d.angular (a.radialBase n)
  /-- The base angular frequency is invariant under angular translation. -/
  frequency_base : CopyAngularInvariance.Invariant d.angular (a.frequencyBase n)
  /-- The axial base velocity is invariant under angular translation. -/
  axial_base : CopyAngularInvariance.Invariant d.angular (a.axialBase n)
  /-- The radial vector field is invariant under angular translation. -/
  radial_field : CopyAngularInvariance.Invariant d.angular (d.radialField n)
  /-- The phase is affine with a constant rate along angular translations. -/
  phase : ∃ p : ℝ, CopyAngularInvariance.AffinePhase d.angular p (a.phase n)
  /-- The wave amplitude is invariant under angular translation. -/
  amplitude : CopyAngularInvariance.Invariant d.angular (a.amplitude n)
  /-- The wave pressure is invariant under angular translation. -/
  pressure : CopyAngularInvariance.Invariant d.angular (a.pressure n)
  /-- The cutoff is invariant under angular translation. -/
  cutoff : CopyAngularInvariance.Invariant d.angular (ψ n)

/-- Only input jets and pointwise nondegeneracy enter this record. -/
structure RawJetsAt (a : WaveCoefficients D) (s : StripData D) (d : GraphDirections D)
    (ψ : ℕ → D → ℝ) (n : ℕ) (x : D) : Prop where
  /-- The radial direction profile is smooth at the chosen point. -/
  radial_profile : ContDiffAt ℝ ∞ d.radialProfile x
  /-- The wave phase is smooth at the chosen point. -/
  phase : ContDiffAt ℝ ∞ (a.phase n) x
  /-- The wave radius is smooth at the chosen point. -/
  radius : ContDiffAt ℝ ∞ (a.radius n) x
  /-- The base angular frequency is differentiable at the chosen point. -/
  frequency_base : DifferentiableAt ℝ (a.frequencyBase n) x
  /-- The wave amplitude is smooth at the chosen point. -/
  amplitude : ContDiffAt ℝ ∞ (a.amplitude n) x
  /-- The wave pressure is differentiable at the chosen point. -/
  pressure : DifferentiableAt ℝ (a.pressure n) x
  /-- The cutoff is smooth at the chosen point. -/
  cutoff : ContDiffAt ℝ ∞ (ψ n) x
  /-- The wave radius is nonzero at the chosen point. -/
  radius_ne : a.radius n x ≠ 0
  /-- The wave normal is nonzero at the chosen point. -/
  normal_ne : a.normal s d n x ≠ 0

namespace RawJetsAt

variable {a : WaveCoefficients D} {s : StripData D} {d : GraphDirections D}
  {ψ : ℕ → D → ℝ} {n : ℕ} {x : D} (h : RawJetsAt a s d ψ n x)

include h

/-- The radial field is smooth at the point. -/
theorem radial_field : ContDiffAt ℝ ∞ (d.radialField n) x :=
  contDiffAt_const.add ((h.radial_profile.smul contDiffAt_const).const_smul (d.radialScale n))

/-- The curl correction of the cutoff coefficients is smooth at the point. -/
private theorem curlCorrection : ContDiffAt ℝ ∞ ((a.withCutoff ψ).curlCorrection s d n) x :=
  curlRemainder_contDiffAt (a.frequency n) h.radius h.radius_ne h.radial_field
    contDiffAt_const contDiffAt_const (normalCoefficient_contDiffAt
      (phaseNormal_contDiffAt h.radius h.radius_ne h.radial_field contDiffAt_const contDiffAt_const
          h.phase)
      (h.cutoff.smul h.amplitude) h.normal_ne)

/-- The corrected amplitude is smooth at the point. -/
theorem corrected_amplitude : ContDiffAt ℝ ∞ ((a.corrected s d ψ).amplitude n) x :=
  (h.cutoff.smul h.amplitude).add h.curlCorrection

/-- The harmonic residual of the corrected coefficients is the principal part plus the
remainder, times the carrier. -/
private theorem corrected_residual (g : AngularData a s d ψ n)
    (hDr : along (d.radialField n) (a.radius n) x = 1) :
    (a.corrected s d ψ).harmonicResidual s d n x = fun j ↦
      ((a.corrected s d ψ).principal s d n x j + (a.corrected s d ψ).remainder s d n x j) *
        carrier (a.frequency n) (a.phase n) x := by
  obtain ⟨pθ, hpθ⟩ := g.phase
  have hamp : CopyAngularInvariance.Invariant d.angular ((a.corrected s d ψ).amplitude n) :=
    CopyAngularInvariance.realizedCoefficient_invariant g.radius g.radial_field
      (CopyAngularInvariance.Invariant.const _) (CopyAngularInvariance.Invariant.const _) hpθ
      (g.cutoff.map₂ g.amplitude (fun r v ↦ r • v)) (a.frequency n)
  have hpres : CopyAngularInvariance.Invariant d.angular ((a.corrected s d ψ).pressure n) :=
    g.cutoff.map₂ g.pressure (fun r p ↦ (r : ℂ) * p)
  exact linearResidual_mode_split_at (s.epsilon n) (a.frequency n)
    (a.radius n) (a.radialBase n) (a.frequencyBase n) (a.axialBase n)
    (d.fastField n) (fun _ ↦ d.slow) h.radial_field contDiffAt_const contDiffAt_const
    h.phase (contDiffAt_pi.mp h.corrected_amplitude) (h.radius.differentiableAt (by simp))
    h.frequency_base h.radius_ne hDr
    (fun j ↦ ((CopyAngularInvariance.base_invariant g.radius g.radial_base
      g.frequency_base g.axial_base).component j).along_zero x)
    (fun j ↦ Filter.Eventually.of_forall (fun y ↦ (hamp.component j).along_zero y))
    ((eventually_differentiableAt h.phase).mono (fun y hy ↦ hpθ.directional_eq hy))
    (((Complex.ofRealCLM.hasFDerivAt.comp x
      (h.cutoff.differentiableAt (by simp)).hasFDerivAt).differentiableAt).mul h.pressure)
    (hpres.along_zero x)

/-- The cutoff residual identity (7.40) for the corrected coefficients: once the principal
equation is solved, the residual plus the source is the good term plus the excluded slot
error. -/
theorem cancellation (g : AngularData a s d ψ n)
    (hDr : along (d.radialField n) (a.radius n) x = 1)
    (source : ℕ → D → ComplexVector) (hsolve : a.principal s d n x = -source n x) :
    (a.corrected s d ψ).harmonicResidual s d n x +
        (fun j ↦ source n x j * carrier (a.frequency n) (a.phase n) x) =
      (fun j ↦ (a.constructedGood s d ψ n x j + excludedSlotError d ψ a.amplitude source n x j) *
        carrier (a.frequency n) (a.phase n) x) := by
  rw [h.corrected_residual g hDr]
  have he := LocalizedWaveBounds.corrected_coefficient_eq_good_add_excluded_at
    a s d ψ ((a.withCutoff ψ).curlCorrection s d) source n x
    (fun j ↦ (contDiffAt_pi.mp h.amplitude j).differentiableAt (by simp))
    (h.cutoff.differentiableAt (by simp))
    (fun j ↦ (contDiffAt_pi.mp h.curlCorrection j).differentiableAt (by simp)) hsolve
  ext j
  have hej := congrFun he j
  simp only [Pi.add_apply] at hej ⊢
  rw [← add_mul]
  exact congrArg (· * _) hej

end RawJetsAt

section Copies

variable {I : Type} {a : PeriodizedWaveBounds.CopyData D I} {s : StripData D}
  {d : GraphDirections D} {C : ℕ → I → Set D} {P : ℕ → I → D → ℝ} {α κ : ℝ}

/-- The curl of the localized potential of a native copy is the mode of its
corrected amplitude. -/
theorem native_realizes_curl_at (n : ℕ) (i : I) (x : D)
    (h : RawJetsAt (a.raw i) s d (fun n ↦ a.cutoff n i) n x)
    (hK : a.background.frequency n ≠ 0)
    (ht : normalDot (a.background.normal s d n x) (a.amplitude n i x) = 0) :
    CurlClassBounds.cylindricalCurl (a.background.radius n) (d.radialField n) (fun _ ↦ d.angular)
      (d.axialField s n) ((a.localized i).curlPotential s d n) x =
      vectorMode (a.background.frequency n) (a.background.phase n)
        ((a.corrected s d i).amplitude n) x := by
  have hB := normalCoefficient_contDiffAt (phaseNormal_contDiffAt h.radius h.radius_ne
    h.radial_field contDiffAt_const contDiffAt_const h.phase)
        (h.cutoff.smul h.amplitude) h.normal_ne
  apply cylindricalCurl_vectorPotential_of_differentiable _ _ _ _ hK
      (h.phase.differentiableAt (by simp))
    (fun i ↦ (contDiffAt_pi.mp hB i).differentiableAt (by simp)) h.normal_ne
  change normalDot (a.background.normal s d n x) (a.cutoff n i x • a.amplitude n i x) = 0
  rw [LocalizedCurlRealization.normalDot_real_smul, ht, mul_zero]

/-- The corrected mode of a native copy is divergence-free at the point. -/
theorem native_divergence_zero_at (n : ℕ) (i : I) (x : D)
    (h : RawJetsAt (a.raw i) s d (fun n ↦ a.cutoff n i) n x)
    (G : GeometryAt (a.background.radius n) (d.radialField n) (fun _ ↦ d.angular)
      (d.axialField s n) x)
    (hK : a.background.frequency n ≠ 0)
    (ht : (fun y ↦ normalDot (a.background.normal s d n y) (a.amplitude n i y)) =ᶠ[𝓝 x]
      fun _ ↦ 0) :
    cylindricalDivergence (a.background.radius n) (d.radialField n) (fun _ ↦ d.angular)
      (d.axialField s n) (vectorMode (a.background.frequency n) (a.background.phase n)
        ((a.corrected s d i).amplitude n)) x = 0 := by
  have ht' : (fun y ↦ normalDot (a.background.normal s d n y)
      (a.cutoff n i y • a.amplitude n i y)) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [ht] with y hy
    rw [LocalizedCurlRealization.normalDot_real_smul, hy, mul_zero]
  have hg := cylindricalCurl_vectorPotential_germ hK G.radius_smooth G.radius_ne G.radial_smooth
    G.angular_smooth G.axial_smooth h.phase (h.cutoff.smul h.amplitude) h.normal_ne ht'
  refine (cylindricalDivergence_germ hg.symm).trans ?_
  exact divergence_curl_zero_at G (vectorPotential_contDiffAt _ G.radius_smooth G.radius_ne
    G.radial_smooth G.angular_smooth G.axial_smooth h.phase (h.cutoff.smul h.amplitude) h.normal_ne)

end Copies

end

end NavierStokes.ClosedNativeWaveIdentities
