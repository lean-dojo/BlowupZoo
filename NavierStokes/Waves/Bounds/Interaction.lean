/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Torus.Harmonics.Residual.Linear
import NavierStokes.Waves
import NavierStokes.Waves.Curl.ClassBounds

/-!
# All-jet bounds for nonlinear wave interactions

Lemma 9.2 gives the class bounds for the quadratic transport terms.
A wave in `W_α` advected by a mean field with tangential components in
`M_μ` and radial component in `M_{μ+1}`, or advecting it, gives nonzero
harmonics in `W_{α+μ-1/2}`. The half-power loss is the phase derivative
`k = O(ε^{-1/2})`. For two curl-generated waves of the same label, the
longitudinal identity (7.39) cancels the apparent half-power loss, and the
products lie in `W_{α+α'-κ}` or, for the zero harmonic, in `M_{α+α'-κ}`.
Only stripped coefficients are placed in the weighted classes, and the carrier
is kept in the exact identities and removed before estimating.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 9.2, with the identity (7.39) of Lemma 7.7 for two waves of one label.
-/

namespace NavierStokes.WaveInteractionBounds

noncomputable section

open Set Filter WeightedClasses HarmonicCalculus
open scoped ContDiff Topology BigOperators

variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A weighted class is closed under complex conjugation. -/
theorem class_conj {s : StripData D} {w : ℕ → D → ℝ} {α : ℝ}
    {f : ℕ → D → ℂ} (hf : MemClass s w α f) :
    MemClass s w α (fun n x ↦ star (f n x)) :=
  hf.map (Complex.conjCLE : ℂ →L[ℝ] ℂ)

/-- A weighted class is closed under complex constant multiples. -/
theorem class_const_cmul {s : StripData D} {w : ℕ → D → ℝ} {α : ℝ}
    {f : ℕ → D → ℂ} (hf : MemClass s w α f) (c : ℂ) :
    MemClass s w α (fun n x ↦ c * f n x) :=
  hf.map (ContinuousLinearMap.mul ℝ ℂ c)

/-- The geometric coefficient fields: radius, graph directions and their class bounds. -/
structure Geometry (s : StripData D) (κ : ℝ) where
  /-- The cylindrical radius `R_n` as a function of the chart point. -/
  radius : ℕ → D → ℝ
  /-- The coordinate direction `V_r` realizing the radial derivative. -/
  radial : ℕ → D → D
  /-- The coordinate direction `V_θ` realizing the angular derivative. -/
  angular : ℕ → D → D
  /-- The coordinate direction `V_z` realizing the axial derivative. -/
  axial : ℕ → D → D
  /-- The cylindrical radius is positive on the strip domain at every band. -/
  radius_pos : ∀ n x, x ∈ s.domain → 0 < radius n x
  /-- The radial vector fields have unweighted bounds of order `-κ`. -/
  radial_class : UnweightedClass s (-κ) radial
  /-- The axial vector fields have unweighted bounds of order one. -/
  axial_class : UnweightedClass s 1 axial
  /-- The reciprocal radii have unweighted bounds of order zero. -/
  inverse_radius_class : UnweightedClass s 0 (fun n x ↦ (radius n x)⁻¹)

/-- A graph direction `e + M_n a v` with `M` of order `-κ` is unweighted of order `-κ`. -/
theorem graph_vector_class {s : StripData D} {κ : ℝ} {M : ℕ → ℝ} {a : D → ℝ}
    (hκ : 0 ≤ κ) (hM : BandBound s (-κ) M)
    (ha : UnweightedClass s 0 (fun _ ↦ a)) (e v : D) :
    UnweightedClass s (-κ) (fun n x ↦ e + M n • (a x • v)) := by
  have he := (unweighted_const s e).mono_exponent (neg_nonpos.mpr hκ)
  have hav : UnweightedClass s 0 (fun _ x ↦ a x • v) := by
    unfold UnweightedClass
    simpa only [one_mul, zero_add] using MemClass.smul ha (unweighted_const s v)
  have hmv : UnweightedClass s (-κ) (fun n x ↦ M n • (a x • v)) := by
    unfold UnweightedClass
    simpa only [zero_add] using hav.band_smul hM
  exact he.add hmv

/-- The scaled axial direction `ε_n v` is unweighted of order one. -/
theorem axial_vector_class (s : StripData D) (v : D) :
    UnweightedClass s 1 (fun n _ ↦ s.epsilon n • v) := by
  unfold UnweightedClass
  simpa only [zero_add, Real.rpow_one] using (unweighted_const s v).band_smul (bandBound_rpow s 1)

/-- Band-indexed families of complex three-vector fields. -/
abbrev Family (D : Type*) := ℕ → D → ComplexVector

/-- Every component lies in the wave class `W_α`. -/
def WaveVector (s : StripData D) (P : ℕ → D → ℝ) (α : ℝ) (a : Family D) : Prop :=
  ∀ i, WaveClass s P α (fun n x ↦ a n x i)

/-- The radial component lies in `M_{μ+1}` and the tangential components in `M_μ`. -/
def MeanVector (s : StripData D) (μ : ℝ) (a : Family D) : Prop :=
  MeanClass s (μ + 1) (fun n x ↦ a n x 0) ∧
    MeanClass s μ (fun n x ↦ a n x 1) ∧ MeanClass s μ (fun n x ↦ a n x 2)

/-- The family does not depend on the angle. -/
def AngularIndependent {s : StripData D} {κ : ℝ} (G : Geometry s κ) (a : Family D) : Prop :=
  ∀ n i x, x ∈ s.domain → along (G.angular n) (fun y ↦ a n y i) x = 0

/-- The transport `(a · ∇*) b` of amplitudes with the carrier removed, including the cylindrical
connection. -/
noncomputable def strippedTransport {s : StripData D} {κ : ℝ}
    (G : Geometry s κ) (a b : Family D) : Family D := fun n x i ↦
  a n x 0 * along (G.radial n) (fun y ↦ b n y i) x +
    (a n x 1 / (G.radius n x : ℂ)) * angularGenerator (b n x) i +
    a n x 2 * along (G.axial n) (fun y ↦ b n y i) x

/-- `1 / R`, as a complex function, is unweighted of order zero. -/
theorem inverse_radius_complex {s : StripData D} {κ : ℝ} (G : Geometry s κ) :
    UnweightedClass s 0 (fun n x ↦ ((G.radius n x : ℂ))⁻¹) := by
  unfold UnweightedClass
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_inv] using
    G.inverse_radius_class.map Complex.ofRealCLM

/-- The stripped coefficient of `(w · ∇*) v + (v · ∇*) w` for a wave `w` and a mean `v`. -/
noncomputable def waveMeanCoefficient {s : StripData D} {κ : ℝ} (G : Geometry s κ)
    (Φ : ℕ → D → ℝ) (ν : ℕ → ℝ) (m a : Family D) : Family D := fun n x i ↦
  strippedTransport G m a n x i + strippedTransport G a m n x i +
    phaseFactor (ν n) * normalDot
      (phaseNormal (G.radius n) (G.radial n) (G.angular n) (G.axial n) (Φ n) x) (m n x) * a n x i

/-- `(ξ / ν) (i ν) = i ξ` for `ν ≠ 0`. -/
private theorem phaseFactor_ratio (ν ξ : ℝ) (hν : ν ≠ 0) :
    ((ξ / ν : ℝ) : ℂ) * phaseFactor ν = phaseFactor ξ := by
  have hc : (ν : ℂ) ≠ 0 := by exact_mod_cast hν
  simp only [phaseFactor, Complex.ofReal_div]
  field_simp

/-- The exact divergence cancellation, before taking any norm or any jet. -/
theorem switched_longitudinal (R : D → ℝ) (Vr Vθ Vz : D → D) (ν ξ : ℝ)
    (hν : ν ≠ 0) {Φ : D → ℝ} {a : D → ComplexVector} {x : D}
    (hΦ : DifferentiableAt ℝ Φ x) (ha : ∀ i, DifferentiableAt ℝ (fun y ↦ a y i) x)
    (haθ : along Vθ (fun y ↦ a y 1) x = 0)
    (hdiv : cylindricalDivergence R Vr Vθ Vz (vectorMode ν Φ a) x = 0) :
    phaseFactor ξ * normalDot (phaseNormal R Vr Vθ Vz Φ x) (a x) =
      (ξ / ν) • (-strippedDivergence R Vr Vz a x) := by
  rw [← phaseFactor_ratio ν ξ hν, mul_assoc,
    longitudinal_identity R Vr Vθ Vz ν hΦ ha haθ hdiv]
  rfl

/-- The stripped coefficient of the transport of one same-label harmonic by another. -/
noncomputable def sameCoefficient {s : StripData D} {κ : ℝ} (G : Geometry s κ)
    (Φ : ℕ → D → ℝ) (ξ : ℕ → ℝ) (a b : Family D) : Family D := fun n x i ↦
  strippedTransport G a b n x i + phaseFactor (ξ n) * normalDot
    (phaseNormal (G.radius n) (G.radial n) (G.angular n) (G.axial n) (Φ n) x) (a n x) * b n x i

/-- The complex operator restricts to the real cylindrical bilinear operator. -/
theorem transport_realLift (R : D → ℝ) (Vr Vθ Vz : D → D)
    (u v : D → Fin 3 → ℝ) (x : D) (i : Fin 3) :
    LinearWaveResidual.transport R Vr Vθ Vz
      (LinearWaveResidual.realLift u) (LinearWaveResidual.realLift v) x i =
        (LinearWaveResidual.realTransport R Vr Vθ Vz u v x i : ℂ) := by
  have hd (V : D → D) (j : Fin 3) := along_ofReal V (fun y ↦ v y j) x
  fin_cases i <;>
    simp [LinearWaveResidual.transport, LinearWaveResidual.realTransport,
      LinearWaveResidual.realLift, angularGenerator, LinearWaveResidual.realAngularGenerator,
      hd, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div]

end

end NavierStokes.WaveInteractionBounds
