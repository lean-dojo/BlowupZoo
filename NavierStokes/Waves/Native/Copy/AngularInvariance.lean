/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Waves.Native.Copy.SolveCompatibility
import NavierStokes.Waves.Bounds.Linear
import NavierStokes.Torus.Harmonics.Fields.Basic
import CAS.CEGA

/-!
# Angular invariance of constructed stripped copy and curl coefficients

The wave construction of §7.2 and the curl of §7.4 in the paper produce coefficients independent of
the angle, while the carrier `e^{ikmΦ}` carries the whole angular dependence. The hypotheses are
only translation identities for the primitive inputs along a fixed direction. The copy solve of
Proposition 7.2, its pressure (7.13), and the stripped cylindrical curl (7.37) inherit those
identities. A phase that is affine along the direction gives a carrier that picks up a constant
factor, so only the coefficient is invariant. These invariances give the exactness conditions used
by the pointwise residual identities.

## Main definitions

* `Invariant`, `AffinePhase`: invariance and affine growth along a direction.
* `TangentInvariant`: invariance of all tangent inputs under a slow translation.
* `copyPressure`: the complex copy pressure `i p / K` of (7.13).

## Main results

* `TangentInvariant.copySolve_invariant`, `TangentInvariant.copyPressure_invariant`: the copy
  solve and its pressure are invariant.
* `realizedCoefficient_invariant`: the realized curl coefficient is invariant.
* `mode_translate`, `vectorMode_translate`: modes pick up the carrier factor.
* `corrected_amplitude_invariant`, `corrected_pressure_invariant`: the corrected coefficients.
-/

noncomputable section

namespace NavierStokes.CopyAngularInvariance

open Set Function Filter
open scoped ContDiff Topology BigOperators InnerProductSpace
open CommonCoverSolve TorusInverse

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- A function is invariant under translation along the direction `θ`. -/
noncomputable def Invariant (θ : D) {E : Type} (f : D → E) : Prop :=
  ∀ (x : D) (t : ℝ), f (x + t • θ) = f x

/-- A phase grows at the constant rate `m` along the direction `θ`. -/
noncomputable def AffinePhase (θ : D) (m : ℝ) (Φ : D → ℝ) : Prop :=
  ∀ (x : D) (t : ℝ), Φ (x + t • θ) = Φ x + m * t

namespace Invariant

variable {θ : D} {E F G : Type} {f : D → E} {g : D → F}

/-- Constant functions are invariant. -/
theorem const (e : E) : Invariant θ (fun _ : D ↦ e) := fun _ _ ↦ rfl

/-- Postcomposition preserves invariance. -/
theorem map (hf : Invariant θ f) (T : E → F) : Invariant θ (fun x ↦ T (f x)) := by
  intro x t
  exact congrArg T (hf x t)

/-- A pointwise combination of two invariant functions is invariant. -/
theorem map₂ (hf : Invariant θ f) (hg : Invariant θ g) (T : E → F → G) :
    Invariant θ (fun x ↦ T (f x) (g x)) := by
  intro x t
  exact congrArg₂ T (hf x t) (hg x t)

/-- Each component of an invariant function is invariant. -/
theorem component {ι : Type} {F : ι → Type} {f : D → ∀ i, F i}
    (hf : Invariant θ f) (i : ι) : Invariant θ (fun x ↦ f x i) := hf.map (fun v ↦ v i)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- A sum of invariant functions is invariant. -/
theorem tsum_invariant {ι : Type} {f : ι → D → E} (hf : ∀ i, Invariant θ (f i)) :
    Invariant θ (fun x ↦ ∑' i, f i x) := by
  intro x t
  apply tsum_congr
  intro i
  exact hf i x t

/-- A directional derivative of an invariant function along an invariant field is
invariant. -/
theorem along {V : D → D} (hf : Invariant θ f) (hV : Invariant θ V) :
    Invariant θ (HarmonicCalculus.along V f) := by
  intro x t
  have he : (fun y ↦ f (y + t • θ)) = f := funext (fun y ↦ hf y t)
  simp only [HarmonicCalculus.along, hV x t]
  rw [← fderiv_comp_add_right (t • θ), he]

/-- An invariant function has zero derivative in the invariant direction. -/
theorem directional_zero (hf : Invariant θ f) (x : D) : fderiv ℝ f x θ = 0 := by
  by_cases hd : DifferentiableAt ℝ f x
  · have hline : HasDerivAt (fun t : ℝ ↦ f (x + t • θ)) (fderiv ℝ f x θ) 0 := by
      apply hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      · simpa only [one_smul, id_eq] using (((hasDerivAt_id (0 : ℝ)).smul_const θ).const_add x)
      · simp
    have he : (fun t : ℝ ↦ f (x + t • θ)) = fun _ ↦ f x := funext (hf x)
    rw [he] at hline
    exact hline.unique (hasDerivAt_const 0 (f x))
  · rw [fderiv_zero_of_not_differentiableAt hd, _root_.zero_apply]

/-- The derivative along the constant invariant field vanishes. -/
theorem along_zero (hf : Invariant θ f) (x : D) :
    HarmonicCalculus.along (fun _ ↦ θ) f x = 0 := hf.directional_zero x

end Invariant

namespace AffinePhase

variable {θ : D} {m : ℝ} {Φ : D → ℝ}

/-- A directional derivative of an affine phase along an invariant field is
invariant. -/
theorem along_invariant (hΦ : AffinePhase θ m Φ) {V : D → D} (hV : Invariant θ V) :
    Invariant θ (HarmonicCalculus.along V Φ) := by
  intro x t
  have he : (fun y ↦ Φ (y + t • θ)) = fun y ↦ Φ y + m * t := funext (fun y ↦ hΦ y t)
  simp only [HarmonicCalculus.along, hV x t]
  rw [← fderiv_comp_add_right (t • θ), he, fderiv_add_const]

/-- The derivative of an affine phase in its direction is its rate. -/
theorem directional_eq (hΦ : AffinePhase θ m Φ) {x : D} (hd : DifferentiableAt ℝ Φ x) :
    fderiv ℝ Φ x θ = m := by
  have hline : HasDerivAt (fun t : ℝ ↦ Φ (x + t • θ)) (fderiv ℝ Φ x θ) 0 := by
    apply hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    · simpa only [one_smul, id_eq] using (((hasDerivAt_id (0 : ℝ)).smul_const θ).const_add x)
    · simp
  have he : (fun t : ℝ ↦ Φ (x + t • θ)) = fun t ↦ Φ x + m * t := funext (hΦ x)
  rw [he] at hline
  have href : HasDerivAt (fun t : ℝ ↦ Φ x + m * t) m 0 := by cas
  exact hline.unique href

end AffinePhase

/-! ## Tangent data, copy solves and the pressure formula -/

section Tangent

variable {P H : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {a b : ℝ}

/-- Invariance under a slow translation, written on a slow point and a plane point. -/
private theorem slow_shift_apply {F : Type} {f : P × Plane → F} {θ : P}
    (hf : Invariant (θ, (0 : Plane)) f) (p : P) (Y : Plane) (t : ℝ) :
    f (p + t • θ, Y) = f (p, Y) := by
  simpa using hf (p, Y) t

/-- Invariance of every input of the tangent data under a slow translation. -/
structure TangentInvariant (θ : P) (d : TangentData P H) : Prop where
  /-- The normal vector is invariant under translation in the selected angular direction. -/
  normal : Invariant (θ, (0 : Plane)) d.normal
  /-- The normal time derivative is invariant under the selected angular translation. -/
  normalDot : Invariant (θ, (0 : Plane)) d.normalDot
  /-- The linear action is invariant under translation in the selected angular direction. -/
  action : Invariant (θ, (0 : Plane)) d.action
  /-- The damping is invariant under translation in the selected angular direction. -/
  damping : Invariant (θ, (0 : Plane)) d.damping
  /-- The source is invariant under translation in the selected angular direction. -/
  source : Invariant (θ, (0 : Plane)) d.source

/-- The copy solve of invariant tangent data is invariant. -/
theorem TangentInvariant.copySolve_invariant {θ : P} {d : TangentData P H}
    (h : TangentInvariant θ d)
    (g : Geometry) (hab : a ≤ b) (j : Frequency) :
    Invariant (θ, (0 : Plane)) (d.linearData.copySolve g hab j) := by
  have hA : Invariant (θ, (0 : Plane)) d.linearData.coefficient := fun x t ↦ by
    simp only [TangentData.linearData, h.normal x t, h.normalDot x t, h.action x t, h.damping x t]
  have hB : Invariant (θ, (0 : Plane)) d.linearData.forcingMap := fun x t ↦ by
    simp only [TangentData.linearData, h.normal x t]
  have hf : Invariant (θ, (0 : Plane)) d.linearData.source := h.source
  have hs (s : ℝ) : Invariant (θ, (0 : Plane))
      (fun x ↦ d.linearData.anchoredSolve g hab j x s) := by
    rintro ⟨p, Y⟩ t
    change d.linearData.anchoredSolve g hab j (p + t • θ, Y + t • (0 : Plane)) s = _
    rw [smul_zero, add_zero]
    have hAp : d.linearData.coefficientPath (a := a) (b := b) g j (p + t • θ, Y) =
        d.linearData.coefficientPath g j (p, Y) := by
      apply pathFamily_congr_slice
      exact fun u ↦ slow_shift_apply hA p _ t
    have hfp : d.linearData.forcingPath (a := a) (b := b) g j (p + t • θ, Y) =
        d.linearData.forcingPath g j (p, Y) := by
      apply pathFamily_congr_slice
      intro u
      simp only [LinearData.forcingAlong, slow_shift_apply hB, slow_shift_apply hf]
    simp only [LinearData.anchoredSolve, hAp, hfp]
  rintro ⟨p, Y⟩ t
  change d.linearData.copySolve g hab j (p + t • θ, Y + t • (0 : Plane)) = _
  rw [smul_zero, add_zero]
  unfold LinearData.copySolve
  exact slow_shift_apply (hs _) p Y t

/-- The native point of a copy: slow coordinates kept, plane coordinates moved to
the copy chart. -/
noncomputable def _root_.NavierStokes.ParticularWaveBounds.nativePoint (g : Geometry)
    (k : Frequency) (p : P × Plane) : P × Plane :=
  (p.1, g.coordinates k p.2)

/-- Precomposition with the copy chart preserves slow invariance. -/
private theorem native_invariant {F : Type} {θ : P} {f : P × Plane → F}
    (hf : Invariant (θ, (0 : Plane)) f) (g : Geometry) (j : Frequency) :
    Invariant (θ, (0 : Plane)) (fun x ↦ f (ParticularWaveBounds.nativePoint g j x)) := by
  rintro ⟨p, Y⟩ t
  change f (ParticularWaveBounds.nativePoint g j (p + t • θ, Y + t • (0 : Plane))) = _
  rw [smul_zero, add_zero]
  unfold ParticularWaveBounds.nativePoint
  exact slow_shift_apply hf p _ t

/-- Same scalar formula as the particular-wave pressure, evaluated on the
constructed copy solve and the source at the current common point. -/
noncomputable def copyPressureReal (d : TangentData P H) (g : Geometry) (hab : a ≤ b)
    (j : Frequency) (x : P × Plane) : ℝ :=
  TangentProjection.pressureCoefficient (d.normal (ParticularWaveBounds.nativePoint g j x))
    (d.normalDot (ParticularWaveBounds.nativePoint g j x)) (d.linearData.copySolve g hab j x)
    (d.action (ParticularWaveBounds.nativePoint g j x) (d.linearData.copySolve g hab j x))
    (d.source x)

/-- The complex copy pressure `i p / K`, following (7.13). -/
noncomputable def copyPressure (d : TangentData P H) (g : Geometry) (hab : a ≤ b)
    (j : Frequency) (K : ℝ) (x : P × Plane) : ℂ :=
  Complex.I * (copyPressureReal d g hab j x : ℂ) / (K : ℂ)

/-- The complex copy pressure is invariant. -/
theorem TangentInvariant.copyPressure_invariant {θ : P} {d : TangentData P H}
    (h : TangentInvariant θ d) (g : Geometry) (hab : a ≤ b) (j : Frequency) (K : ℝ) :
    Invariant (θ, (0 : Plane)) (copyPressure d g hab j K) := by
  have hr : Invariant (θ, (0 : Plane)) (copyPressureReal d g hab j) := fun x t ↦ by
    simp only [copyPressureReal, native_invariant h.normal g j x t,
      native_invariant h.normalDot g j x t, native_invariant h.action g j x t,
      h.copySolve_invariant g hab j x t, h.source x t]
  exact hr.map (fun r : ℝ ↦ Complex.I * (r : ℂ) / (K : ℂ))

/-- A cutoff depending only on the plane coordinates is slow invariant. -/
theorem nativeCutoff_invariant (θ : P) (g : Geometry) (κ : Plane → ℝ) (j : Frequency) :
    Invariant (θ, (0 : Plane)) (fun x : P × Plane ↦ κ (g.coordinates j x.2)) := by
  have hY : Invariant (θ, (0 : Plane)) (fun x : P × Plane ↦ x.2) := by
    intro x t
    change x.2 + t • (0 : Plane) = x.2
    simp
  exact hY.map (fun Y ↦ κ (g.coordinates j Y))

end Tangent

/-! ## Invariance of the stripped cylindrical curl -/

section Curl

variable {θ : D} {R : D → ℝ} {Vr Vθ Vz : D → D} {Φ : D → ℝ} {m : ℝ}
  {a : D → HarmonicCalculus.ComplexVector}

/-- The phase normal is invariant under invariant frame data and an affine phase. -/
theorem phaseNormal_invariant (hR : Invariant θ R)
    (hr : Invariant θ Vr) (hθ : Invariant θ Vθ) (hz : Invariant θ Vz)
    (hΦ : AffinePhase θ m Φ) :
    Invariant θ (HarmonicCalculus.phaseNormal R Vr Vθ Vz Φ) := by
  intro x t
  simp only [HarmonicCalculus.phaseNormal, hΦ.along_invariant hr x t,
    hΦ.along_invariant hθ x t, hΦ.along_invariant hz x t, hR x t]

/-- The potential coefficient is invariant. -/
theorem coefficient_invariant (hR : Invariant θ R)
    (hr : Invariant θ Vr) (hθ : Invariant θ Vθ) (hz : Invariant θ Vz)
    (hΦ : AffinePhase θ m Φ) (ha : Invariant θ a) :
    Invariant θ (CurlClassBounds.coefficient R Vr Vθ Vz Φ a) :=
  (phaseNormal_invariant hR hr hθ hz hΦ).map₂ ha CurlClassBounds.normalCoefficient

/-- The curl remainder is invariant. -/
theorem curlRemainder_invariant (hR : Invariant θ R)
    (hr : Invariant θ Vr) (hθ : Invariant θ Vθ) (hz : Invariant θ Vz)
    (ha : Invariant θ a) (K : ℝ) :
    Invariant θ (CurlClassBounds.curlRemainder K R Vr Vθ Vz a) := by
  have hc : Invariant θ (CurlClassBounds.cylindricalCurl R Vr Vθ Vz a) := fun x t ↦ by
    simp only [CurlClassBounds.cylindricalCurl, hR x t,
      (ha.component 2).along hθ x t, (ha.component 1).along hz x t,
      (ha.component 0).along hz x t, (ha.component 2).along hr x t,
      (ha.component 1).along hr x t, (ha.component 0).along hθ x t, ha x t]
  exact hc.map (fun v ↦ (1 / K) • (Complex.I • v))

/-- The realized coefficient of the curl is invariant. -/
theorem realizedCoefficient_invariant (hR : Invariant θ R)
    (hr : Invariant θ Vr) (hθ : Invariant θ Vθ) (hz : Invariant θ Vz)
    (hΦ : AffinePhase θ m Φ) (ha : Invariant θ a) (K : ℝ) :
    Invariant θ (CurlClassBounds.realizedCoefficient K R Vr Vθ Vz Φ a) :=
  ha.map₂ (curlRemainder_invariant hR hr hθ hz (coefficient_invariant hR hr hθ hz hΦ ha) K)
    (fun u v ↦ u + v)

end Curl

/-! ## The carrier has its angular character; only the coefficient is invariant -/

section HarmonicPhase

variable {θ : D} {Φ : D → ℝ} {m : ℝ}

/-- A scalar mode with invariant amplitude picks up the carrier factor under
translation. -/
theorem mode_translate {a : D → ℂ} (ha : Invariant θ a) (hΦ : AffinePhase θ m Φ)
    (K : ℝ) (x : D) (t : ℝ) :
    HarmonicCalculus.mode K Φ a (x + t • θ) =
      Complex.exp (HarmonicCalculus.phaseFactor K * ((m * t : ℝ) : ℂ)) *
        HarmonicCalculus.mode K Φ a x := by
  simp only [HarmonicCalculus.mode, HarmonicCalculus.carrier, ha x t, hΦ x t,
    Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

/-- A vector mode with invariant amplitude picks up the carrier factor under
translation. -/
theorem vectorMode_translate {a : D → HarmonicCalculus.ComplexVector}
    (ha : Invariant θ a) (hΦ : AffinePhase θ m Φ) (K : ℝ) (x : D) (t : ℝ) :
    HarmonicCalculus.vectorMode K Φ a (x + t • θ) =
      Complex.exp (HarmonicCalculus.phaseFactor K * ((m * t : ℝ) : ℂ)) •
        HarmonicCalculus.vectorMode K Φ a x := by
  ext i
  exact mode_translate (ha.component i) hΦ K x t

end HarmonicPhase

section Slice

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A function invariant in the last coordinate equals its value on the zero slice. -/
theorem invariant_eq_zeroSlice {f : P × ℝ → E} (hf : Invariant ((0 : P), (1 : ℝ)) f)
    (p : P) (t : ℝ) : f (p, t) = f (p, 0) := by
  simpa using hf (p, 0) t

/-- An affine phase in the last coordinate is its zero-slice value plus the linear
term. -/
theorem affinePhase_eq_zeroSlice {Φ : P × ℝ → ℝ} {m : ℝ}
    (hΦ : AffinePhase ((0 : P), (1 : ℝ)) m Φ) (p : P) (t : ℝ) :
    Φ (p, t) = Φ (p, 0) + m * t := by
  simpa using hΦ (p, 0) t

end Slice

/-! ## ExactConditions for the corrected coefficient -/

section ExactConditions

open LinearWaveBounds WeightedClasses

variable {s : StripData D} {d : GraphDirections D} {a : WaveCoefficients D}

/-- The base field of the linear residual is invariant when its inputs are. -/
theorem base_invariant {θ : D} {R b F G : D → ℝ}
    (hR : Invariant θ R) (hb : Invariant θ b) (hF : Invariant θ F) (hG : Invariant θ G) :
    Invariant θ (LinearWaveResidual.base R b F G) := by
  intro x t
  simp only [LinearWaveResidual.base, hR x t, hb x t, hF x t, hG x t]

/-- The curl-corrected amplitude is invariant. -/
theorem corrected_amplitude_invariant (ψ : ℕ → D → ℝ)
    (hR : ∀ n, Invariant d.angular (a.radius n))
    (hr : ∀ n, Invariant d.angular (d.radialField n))
    (hz : ∀ n, Invariant d.angular (d.axialField s n))
    (hΦ : ∀ n, ∃ m, AffinePhase d.angular m (a.phase n))
    (ha : ∀ n, Invariant d.angular (a.amplitude n))
    (hψ : ∀ n, Invariant d.angular (ψ n)) (n : ℕ) :
    Invariant d.angular ((a.corrected s d ψ).amplitude n) := by
  obtain ⟨m, hm⟩ := hΦ n
  exact realizedCoefficient_invariant (hR n) (hr n) (Invariant.const _) (hz n) hm
    ((hψ n).map₂ (ha n) (fun r v ↦ r • v)) (a.frequency n)

/-- The corrected pressure is invariant. -/
theorem corrected_pressure_invariant (ψ : ℕ → D → ℝ)
    (hp : ∀ n, Invariant d.angular (a.pressure n))
    (hψ : ∀ n, Invariant d.angular (ψ n)) (n : ℕ) :
    Invariant d.angular ((a.corrected s d ψ).pressure n) :=
  (hψ n).map₂ (hp n) (fun r p ↦ (r : ℂ) * p)

end ExactConditions

end NavierStokes.CopyAngularInvariance
