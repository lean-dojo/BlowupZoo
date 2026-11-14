/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Waves.Particular.Wave.Copy

/-!
# Complex particular waves on the common torus

A complex harmonic source is split into real and imaginary parts, and each part is solved by
the real copy solve `LinearData.copySolve`. The two solutions give the particular inverse of
Proposition 7.2 in the paper for a complex source, with the pressure (7.13) and the exact
principal cancellation. Support and deck invariance of the source pass to the copy solutions,
so the periodized copy sum is a field on the common torus of §6.3. The last section reindexes
strips, classes and wave coefficients along a linear isometry, which moves the construction to
the coordinates of `PressureStream.Lift`.

## Main definitions

* `complexCopyVelocity`, `complexCopyPressure`: the particular coefficient of a complex source.
* `commonVelocity`, `commonPressure`: the periodized copy sums on the common torus.
* `reindexCoefficients`, `liftAssoc`: the reindexing along a linear isometry.

## Main results

* `complexCopy_principal_of_path`: the exact principal cancellation.
* `complexCopyVelocity_zero_of_path`: support passes along the copy path.
* `complexCopyVelocity_deck`, `complexCopyPressure_deck`: deck invariance.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 7.2: the solution (7.13) of a complex source, descending to the common torus.
-/

noncomputable section

namespace NavierStokes.ParticularWaveBounds

open Set Function Filter
open scoped ContDiff Topology InnerProductSpace BigOperators
open PrimaryPulseBounds

/-- A function of an interval and its order proof depends only on the endpoints. -/
theorem interval_congr {E : Type} (F : (a b : ℝ) → a ≤ b → E)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (ha : a = c) (hb : b = d) :
    F a b hab = F c d hcd := by grind

section ComplexSources

open CommonCoverSolve TorusInverse HarmonicCalculus WeightedClasses

/-- The real part of a complex vector, as a real linear map. -/
noncomputable def realPart : ComplexVector →L[ℝ] ℝ^3 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a ↦ !₂[(a 0).re, (a 1).re, (a 2).re]
    map_add' := by intro a b; ext i; fin_cases i <;> simp
    map_smul' := by intro c a; ext i; fin_cases i <;> simp }

/-- The imaginary part of a complex vector, as a real linear map. -/
noncomputable def imagPart : ComplexVector →L[ℝ] ℝ^3 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a ↦ !₂[(a 0).im, (a 1).im, (a 2).im]
    map_add' := by intro a b; ext i; fin_cases i <;> simp
    map_smul' := by intro c a; ext i; fin_cases i <;> simp }

/-- Components of the real and imaginary parts. -/
@[simp]
private theorem realPart_apply (a : ComplexVector) (i : Fin 3) : realPart a i = (a i).re := by
    fin_cases i <;> rfl
@[simp]
private theorem imagPart_apply (a : ComplexVector) (i : Fin 3) : imagPart a i = (a i).im := by
    fin_cases i <;> rfl

/-- Multiplication of a complex vector by `c`, as a real linear map. -/
noncomputable def complexScale (c : ℂ) : ComplexVector →L[ℝ] ComplexVector :=
  ContinuousLinearMap.pi fun i ↦ ((ContinuousLinearMap.mul ℝ ℂ) c).comp
      (ContinuousLinearMap.proj i)

/-- The complex scaling map is scalar multiplication. -/
@[simp] theorem complexScale_apply (c : ℂ) (a : ComplexVector) : complexScale c a = c • a := rfl

/-- A complex vector is its real part plus `i` times its imaginary part. -/
private theorem complex_parts (a : ComplexVector) :
    CurlClassBounds.complexify (realPart a) + Complex.I • CurlClassBounds.complexify (imagPart a) =
      a := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, CurlClassBounds.complexify_apply, realPart_apply,
    imagPart_apply, smul_eq_mul]
  rw [mul_comm, Complex.re_add_im]

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The tangent data with the real part of the complex source. -/
noncomputable def realData (t : TangentData P ℝ^3)
    (source : P × Plane → ComplexVector) : TangentData P ℝ^3 :=
  { t with source := fun p ↦ realPart (source p) }

/-- The tangent data with the imaginary part of the complex source. -/
noncomputable def imagData (t : TangentData P ℝ^3)
    (source : P × Plane → ComplexVector) : TangentData P ℝ^3 :=
  { t with source := fun p ↦ imagPart (source p) }

/-- The particular coefficient for an arbitrary complex harmonic
source, obtained from two real Volterra solves with the same geometry. -/
noncomputable def complexCopyVelocity (t : TangentData P ℝ^3)
    (source : P × Plane → ComplexVector) (g : Geometry) {a b : ℝ} (hab : a ≤ b)
    (copy : Frequency) (p : P × Plane) : ComplexVector :=
  copyVelocity (realData t source) g hab copy p +
    Complex.I • copyVelocity (imagData t source) g hab copy p

/-- The pressure coefficient of the complex copy velocity: the real-part
pressure plus `i` times the imaginary-part pressure. -/
noncomputable def complexCopyPressure (t : TangentData P ℝ^3)
    (source : P × Plane → ComplexVector) (g : Geometry) {a b : ℝ} (hab : a ≤ b)
    (copy : Frequency) (frequency : ℝ) (p : P × Plane) : ℂ :=
  copyPressure (realData t source) g hab copy frequency p +
    Complex.I * copyPressure (imagData t source) g hab copy frequency p

/-- Wave coefficients with the complex copy velocity and pressure as amplitude
and pressure, keeping the geometry of `base`. -/
noncomputable def complexCopyCoefficients (base : LinearWaveBounds.WaveCoefficients (P × Plane))
    (t : ℕ → TangentData P ℝ^3) (source : ℕ → P × Plane → ComplexVector)
    (g : ℕ → Geometry) (copy : ℕ → Frequency) (L : ℕ → ℝ) (hL : ∀ n, 0 < L n) :
    LinearWaveBounds.WaveCoefficients (P × Plane) :=
  { base with
    amplitude := fun n ↦ complexCopyVelocity (t n) (source n) (g n) (hL n).le (copy n)
    pressure :=
      fun n ↦ complexCopyPressure (t n) (source n) (g n) (hL n).le (copy n) (base.frequency n) }

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Complex linearity of the displayed principal operator. The directional
derivative terms are differentiated before the algebraic combination. -/
private theorem principal_add_smul (ε frequency : ℝ) (R F G Φ : E → ℝ) (Vr Vθ Vz Vf : E → E)
    (a b : E → ComplexVector) (p q : E → ℂ) (c : ℂ) {x : E}
    (ha : ∀ i, DifferentiableAt ℝ (fun y ↦ a y i) x)
    (hb : ∀ i, DifferentiableAt ℝ (fun y ↦ b y i) x) :
    LinearWaveResidual.principal ε frequency R F G Vr Vθ Vz Vf Φ
      (fun y ↦ a y + c • b y) (fun y ↦ p y + c * q y) x =
      LinearWaveResidual.principal ε frequency R F G Vr Vθ Vz Vf Φ a p x +
        c • LinearWaveResidual.principal ε frequency R F G Vr Vθ Vz Vf Φ b q x := by
  ext i
  have hcb : DifferentiableAt ℝ (fun y ↦ c * b y i) x := (differentiableAt_const c).mul (hb i)
  have hd : along Vf (fun y ↦ a y i + c * b y i) x =
      along Vf (fun y ↦ a y i) x + c * along Vf (fun y ↦ b y i) x := by
    rw [along_add Vf (ha i) hcb, along_const_mul Vf c (hb i)]
  simp only [LinearWaveResidual.principal, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hd]
  fin_cases i <;> simp [LinearWaveResidual.shear] <;> ring

/-- The shear term only sees the value of the amplitude at the point. -/
private theorem shear_at_constant (R F G : E → ℝ) (Vr : E → E) (a : E → ComplexVector) (x : E) :
    LinearWaveResidual.shear R F G Vr (fun _ ↦ a x) x = LinearWaveResidual.shear R F G Vr a x :=
      rfl

/-- The same exact cancellation with regularity required only along the
finite copy paths. -/
theorem complexCopy_principal_of_path (t : TangentData P ℝ^3)
    (source : P × Plane → ComplexVector) (g : Geometry) {a b : ℝ} (hab : a ≤ b)
    (copy : Frequency) {Ω : Set (P × Plane)}
    (hA : ContinuousOn (t.linearData.coefficientAlong g copy) (Ω ×ˢ Icc a b))
    (hfr : ContinuousOn ((realData t source).linearData.forcingAlong g copy) (Ω ×ˢ Icc a b))
    (hfi : ContinuousOn ((imagData t source).linearData.forcingAlong g copy) (Ω ×ˢ Icc a b))
    (ε frequency : ℝ) (hfrequency : frequency ≠ 0)
    (R F G Φ : P × Plane → ℝ) (Vr Vθ Vz : P × Plane → P × Plane)
    (p : P) (Y : Plane) (hp : (p, Y) ∈ Ω) (heta : (g.coordinates copy Y).2 ∈ Icc a b)
    (hur : DifferentiableAt ℝ ((realData t source).linearData.copySolve g hab copy) (p, Y))
    (hui : DifferentiableAt ℝ ((imagData t source).linearData.copySolve g hab copy) (p, Y))
    (hN : phaseNormal R Vr Vθ Vz Φ (p, Y) = t.normal (p, g.coordinates copy Y))
    (hδ : t.damping (p, g.coordinates copy Y) =
      ε * frequency ^ 2 * ‖phaseNormal R Vr Vθ Vz Φ (p, Y)‖ ^ 2)
    (hK : ∀ v : ℝ^3,
      CurlClassBounds.complexify (t.action (p, g.coordinates copy Y) v) =
        LinearWaveResidual.shear R F G Vr (fun _ ↦ CurlClassBounds.complexify v) (p, Y)) :
    LinearWaveResidual.principal ε frequency R F G Vr Vθ Vz
      (fun _ ↦ ((0 : P), slotDirection g)) Φ (complexCopyVelocity t source g hab copy)
      (complexCopyPressure t source g hab copy frequency) (p, Y) = -source (p, Y) := by
  have hd (t : TangentData P ℝ^3)
      (hu : DifferentiableAt ℝ (t.linearData.copySolve g hab copy) (p, Y)) (i : Fin 3) :
      DifferentiableAt ℝ (fun z ↦ copyVelocity t g hab copy z i) (p, Y) :=
    (((ContinuousLinearMap.proj i : ComplexVector →L[ℝ] ℂ).comp
      CurlClassBounds.complexify).differentiableAt).comp _ hu
  have hr :=
    copySolve_principal_of_path (realData t source) g hab copy hA hfr ε frequency hfrequency
    R F G Φ Vr Vθ Vz p Y hp heta hur hN hδ 
    ((hK _).trans (shear_at_constant R F G Vr (copyVelocity (realData t source) g hab copy) (p, Y)))
  have hi :=
    copySolve_principal_of_path (imagData t source) g hab copy hA hfi ε frequency hfrequency
    R F G Φ Vr Vθ Vz p Y hp heta hui hN hδ 
    ((hK _).trans (shear_at_constant R F G Vr (copyVelocity (imagData t source) g hab copy) (p, Y)))
  have hc := principal_add_smul ε frequency R F G Φ Vr Vθ Vz (fun _ ↦ ((0 : P), slotDirection g))
    (copyVelocity (realData t source) g hab copy) (copyVelocity (imagData t source) g hab copy)
    (copyPressure (realData t source) g hab copy frequency)
    (copyPressure (imagData t source) g hab copy frequency) Complex.I (hd _ hur) (hd _ hui)
  rw [hr, hi, smul_neg, ← neg_add] at hc
  exact hc.trans (congrArg Neg.neg (complex_parts (source (p, Y))))

/-- The coefficients of `base` with zero amplitude and pressure. -/
noncomputable def zeroAmplitudes (base : LinearWaveBounds.WaveCoefficients (P × Plane)) :
    LinearWaveBounds.WaveCoefficients (P × Plane) :=
  { base with amplitude := fun _ _ ↦ 0, pressure := fun _ _ ↦ 0 }

end ComplexSources

section SupportAndTorus

open CommonCoverSolve TorusInverse HarmonicCalculus

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Support is propagated along the earlier-point path. Pointwise
vanishing of the source at only the current point is not used. -/
theorem complexCopyVelocity_zero_of_path (t : TangentData P ℝ^3)
    (f : P × Plane → ComplexVector) (g : Geometry) {a b : ℝ} (hab : a ≤ b)
    (k : Frequency) (p : P) (Y : Plane)
    (hf : ∀ v ∈ Icc a b, f (p, g.path k Y v) = 0) :
    complexCopyVelocity t f g hab k (p, Y) = 0 := by
  have hr := (realData t f).linearData.copySolve_zero_of_source_zero g hab k p Y
    (fun v hv ↦ by change realPart (f (p, g.path k Y v)) = 0; rw [hf v hv, map_zero])
  have hi := (imagData t f).linearData.copySolve_zero_of_source_zero g hab k p Y
    (fun v hv ↦ by change imagPart (f (p, g.path k Y v)) = 0; rw [hf v hv, map_zero])
  simp only [complexCopyVelocity, copyVelocity, hr, hi, map_zero, smul_zero, add_zero]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The copy pressure vanishes where the source vanishes along the whole copy
path. -/
theorem copyPressure_zero_of_path (t : TangentData P ℝ^3) (g : Geometry)
    {a b : ℝ} (hab : a ≤ b) (k : Frequency) (frequency : ℝ) (p : P) (Y : Plane)
    (hf : ∀ v ∈ Icc a b, t.source (p, g.path k Y v) = 0)
    (hcurrent : t.source (p, Y) = 0) : copyPressure t g hab k frequency (p, Y) = 0 := by
  have hu := t.linearData.copySolve_zero_of_source_zero g hab k p Y hf
  simp [copyPressure, copyPressureReal, hu, hcurrent, TangentProjection.pressureCoefficient]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The complex copy pressure vanishes where the complex source vanishes along
the whole copy path. -/
theorem complexCopyPressure_zero_of_path (t : TangentData P ℝ^3)
    (f : P × Plane → ComplexVector) (g : Geometry) {a b : ℝ} (hab : a ≤ b)
    (k : Frequency) (frequency : ℝ) (p : P) (Y : Plane)
    (hf : ∀ v ∈ Icc a b, f (p, g.path k Y v) = 0)
    (heta : (g.coordinates k Y).2 ∈ Icc a b) :
    complexCopyPressure t f g hab k frequency (p, Y) = 0 := by
  have hcurrent : f (p, Y) = 0 := by simpa only [g.path_current] using hf _ heta
  have hr := copyPressure_zero_of_path (realData t f) g hab k frequency p Y
    (fun v hv ↦ by change realPart (f (p, g.path k Y v)) = 0; rw [hf v hv, map_zero])
    (by change realPart (f (p, Y)) = 0; rw [hcurrent, map_zero])
  have hi := copyPressure_zero_of_path (imagData t f) g hab k frequency p Y
    (fun v hv ↦ by change imagPart (f (p, g.path k Y v)) = 0; rw [hf v hv, map_zero])
    (by change imagPart (f (p, Y)) = 0; rw [hcurrent, map_zero])
  simp only [complexCopyPressure, hr, hi, mul_zero, add_zero]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The complex copy velocity is invariant under deck translations. -/
theorem complexCopyVelocity_deck (t : TangentData P ℝ^3)
    (f : P × Plane → ComplexVector) (g : Geometry) {a b : ℝ} (hab : a ≤ b)
    (k m : Frequency) (p : P) (hp : PeriodicAt f p) (Y : Plane) :
    complexCopyVelocity t f g hab (k + coverIndex g.gap m) (p, Y + TorusAverages.latticePoint m) =
      complexCopyVelocity t f g hab k (p, Y) := by
  have hr : PeriodicAt (realData t f).source p := fun Y m ↦ congrArg realPart (hp Y m)
  have hi : PeriodicAt (imagData t f).source p := fun Y m ↦ congrArg imagPart (hp Y m)
  simp only [complexCopyVelocity, copyVelocity,
      (realData t f).linearData.copySolve_deck g hab k m p hr Y,
    (imagData t f).linearData.copySolve_deck g hab k m p hi Y]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The complex copy pressure is invariant under deck translations. -/
theorem complexCopyPressure_deck (t : TangentData P ℝ^3)
    (f : P × Plane → ComplexVector) (g : Geometry) {a b : ℝ} (hab : a ≤ b)
    (k m : Frequency) (frequency : ℝ) (p : P) (hp : PeriodicAt f p) (Y : Plane) :
    complexCopyPressure t f g hab (k + coverIndex g.gap m) frequency
      (p, Y + TorusAverages.latticePoint m) =
      complexCopyPressure t f g hab k frequency (p, Y) := by
  have hr : PeriodicAt (realData t f).source p := fun Y m ↦ congrArg realPart (hp Y m)
  have hi : PeriodicAt (imagData t f).source p := fun Y m ↦ congrArg imagPart (hp Y m)
  simp only [complexCopyPressure, copyPressure, copyPressureReal, nativePoint, g.coordinates_deck,
    (realData t f).linearData.copySolve_deck g hab k m p hr Y,
    (imagData t f).linearData.copySolve_deck g hab k m p hi Y, hr Y m, hi Y m]

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- The periodized sum `∑ₖ κ(native point) F k` over all copies. -/
noncomputable def periodizedCopies (g : Geometry) (κ : Plane → ℝ)
    (F : Frequency → P × Plane → H) (p : P × Plane) : H :=
  ∑' k : Frequency, κ (g.coordinates k p.2) • F k p

/-- The complex velocity on the common torus: the periodized copy velocities. -/
noncomputable def commonVelocity (t : TangentData P ℝ^3)
    (f : P × Plane → ComplexVector) (g : Geometry) {a b : ℝ} (hab : a ≤ b) (κ : Plane → ℝ) :
    P × Plane → ComplexVector := periodizedCopies g κ (fun k ↦ complexCopyVelocity t f g hab k)

/-- The complex pressure on the common torus: the periodized copy pressures. -/
noncomputable def commonPressure (t : TangentData P ℝ^3)
    (f : P × Plane → ComplexVector) (g : Geometry) {a b : ℝ} (hab : a ≤ b) (κ : Plane → ℝ)
    (frequency : ℝ) : P × Plane → ℂ :=
      periodizedCopies g κ (fun k ↦ complexCopyPressure t f g hab k frequency)

end SupportAndTorus

section IsometricCoordinates

open WeightedClasses HarmonicCalculus LinearWaveBounds

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The strip data pulled back along a linear isometry. -/
noncomputable def reindexStrip (e : E ≃ₗᵢ[ℝ] F) (s : StripData F) : StripData E where
  domain := e ⁻¹' s.domain
  isOpen_domain := s.isOpen_domain.preimage e.continuous
  epsilon := s.epsilon
  epsilon_pos := s.epsilon_pos
  epsilon_le_one := s.epsilon_le_one
  slow := s.slow
  one_le_slow := s.one_le_slow
  delta := fun x ↦ s.delta (e x)
  delta_pos := fun x hx ↦ s.delta_pos (e x) hx
  zeta := fun x ↦ s.zeta (e x)
  zeta_smooth := s.zeta_smooth.comp e.toContinuousLinearEquiv.contDiff.contDiffOn (fun _ hx ↦ hx)
  zeta_nonneg := fun x hx ↦ s.zeta_nonneg (e x) hx

/-- A vector field pulled back along a linear isometry. -/
noncomputable def reindexVector (e : E ≃ₗᵢ[ℝ] F) (V : F → F) : E → E := fun x ↦ e.symm (V (e x))

/-- Directional derivatives commute with the pull-back. -/
theorem along_reindex (e : E ≃ₗᵢ[ℝ] F) (V : F → F) {f : F → H} {x : E}
    (hf : DifferentiableAt ℝ f (e x)) :
    along (reindexVector e V) (fun y ↦ f (e y)) x = along V f (e x) := by
  have hd := (hf.hasFDerivAt.comp x e.toContinuousLinearEquiv.hasFDerivAt).fderiv
  dsimp only [Function.comp_def] at hd
  unfold along reindexVector
  rw [hd]
  simp

/-- The phase normal commutes with the pull-back. -/
theorem phaseNormal_reindex (e : E ≃ₗᵢ[ℝ] F) (R : F → ℝ) (Vr Vθ Vz : F → F)
    {Φ : F → ℝ} {x : E} (hΦ : DifferentiableAt ℝ Φ (e x)) :
    phaseNormal (fun y ↦ R (e y)) (reindexVector e Vr) (reindexVector e Vθ) (reindexVector e Vz)
      (fun y ↦ Φ (e y)) x = phaseNormal R Vr Vθ Vz Φ (e x) := by
  simp only [phaseNormal, along_reindex e _ hΦ]

/-- Wave coefficients pulled back along a linear isometry. -/
noncomputable def reindexCoefficients (e : E ≃ₗᵢ[ℝ] F)
    (a : WaveCoefficients F) : WaveCoefficients E where
  radius n x := a.radius n (e x)
  radialBase n x := a.radialBase n (e x)
  frequencyBase n x := a.frequencyBase n (e x)
  axialBase n x := a.axialBase n (e x)
  phase n x := a.phase n (e x)
  amplitude n x := a.amplitude n (e x)
  pressure n x := a.pressure n (e x)
  frequency := a.frequency

/-- Graph directions pulled back along a linear isometry. -/
noncomputable def reindexDirections (e : E ≃ₗᵢ[ℝ] F)
    (d : GraphDirections F) : GraphDirections E where
  radial := e.symm d.radial
  auxiliary := e.symm d.auxiliary
  axial := e.symm d.axial
  angular := e.symm d.angular
  slow := e.symm d.slow
  fast := e.symm d.fast
  radialScale := d.radialScale
  fastScale := d.fastScale
  radialProfile := fun x ↦ d.radialProfile (e x)

/-- The pulled-back radial field is the pull-back of the radial field. -/
theorem reindex_radialField (e : E ≃ₗᵢ[ℝ] F) (d : GraphDirections F) (n : ℕ) :
    (reindexDirections e d).radialField n = reindexVector e (d.radialField n) := by
  funext x
  simp only [GraphDirections.radialField, reindexDirections, reindexVector, map_add, map_smul]

/-- The pulled-back axial field is the pull-back of the axial field. -/
theorem reindex_axialField (e : E ≃ₗᵢ[ℝ] F) (d : GraphDirections F) (s : StripData F) (n : ℕ) :
    (reindexDirections e d).axialField (reindexStrip e s) n =
      reindexVector e (d.axialField s n) := by
  funext x
  simp only [GraphDirections.axialField, reindexDirections, reindexStrip, reindexVector, map_smul]

/-- The pulled-back fast field is the pull-back of the fast field. -/
theorem reindex_fastField (e : E ≃ₗᵢ[ℝ] F) (d : GraphDirections F) (n : ℕ) :
    (reindexDirections e d).fastField n = reindexVector e (d.fastField n) := by
  funext x
  simp only [GraphDirections.fastField, reindexDirections, reindexVector, map_smul]

/-- Explicit associator from `PressureStream.Lift S` to the common-copy
domain with slow parameter `P = ℝ × S`. -/
noncomputable def liftAssoc (S : Type*) [NormedAddCommGroup S] [NormedSpace ℝ S] :
    (ℝ × (S × Plane)) ≃ₗᵢ[ℝ] ((ℝ × S) × Plane) :=
  (LinearIsometryEquiv.prodAssoc ℝ ℝ S Plane).symm

/-- The associator on points. -/
@[simp] theorem liftAssoc_apply (S : Type*) [NormedAddCommGroup S] [NormedSpace ℝ S]
    (x : ℝ × (S × Plane)) : liftAssoc S x = ((x.1, x.2.1), x.2.2) := rfl

end IsometricCoordinates

end NavierStokes.ParticularWaveBounds
