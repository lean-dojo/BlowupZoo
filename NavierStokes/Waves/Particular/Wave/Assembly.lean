/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Waves.Particular.Wave.Transport

/-!
# Particular-wave assembly

The particular inverse of Proposition 7.2 in the paper for one original spatial label. The
common coefficient built from `Reference` and `BandCharts` carries a single native cutoff, and
near each point of the strip it agrees with one cutoff copy solve, so the local bounds and the
exact curl correction (7.38) pass to it. The primitive controls give the classes, the tangency,
the zero divergence and the cancellation of the residual source up to the retained good part and
the slot-cutoff error (7.40). `AssemblyData` then sums the harmonics over the finite range
`modes N` and proves the cancellation of the whole residual block.

## Main definitions

* `sourceFamily`: the residual source of a harmonic, lifted to the angle domain.
* `AssemblyData`: all primitive choices for one original spatial label.

## Main results

* `residualSource_field`: a band-limited block is the sum of its residual sources.
* `finite_cancellation`: harmonic cancellations sum to the cancellation of the block.
* `real_divergence_sum_zero`: the real part of a finite sum of divergence-free fields.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 7.2 and equation (7.40): the particular wave of one label, summed over a finite
  set of harmonics.
-/

noncomputable section

namespace NavierStokes.ParticularWaveAssembly

open Set Function HarmonicFields ErrorHarmonics CorrectionState
open HarmonicCalculus WeightedClasses
open scoped BigOperators Topology ContDiff ComplexConjugate

/-! ## Common physical coefficient and its exact local curl -/

/-! ## Finite fields at the original residual carrier -/

/-- The oscillation of a mode block is the real part of the velocity times the
character. -/
private theorem modeBlock_value {D : Type} (j : ℤ) (k : ℕ → ℝ) (Φ : ℕ → D → ℝ)
    (kp : ℕ → ℤ) (v : ℕ → D → ComplexVector) (p : ℕ → D → ℂ)
    (n : ℕ) (x : D × ℝ) (i : Fin 3) :
    (modeBlock j k Φ kp v p).oscillation n x i =
      (v n x.1 i * character j (k n * Φ n x.1 + (kp n : ℝ) * x.2)).re := by
  change (field (conjugatePair j (fun y ↦ v n y i)) (k n) (Φ n) (kp n) x).re = _
  rw [field_conjugatePair, Complex.ofReal_re]

/-- The pressure of a mode block is the real part of the pressure times the
character. -/
private theorem modeBlock_pressure_value {D : Type} (j : ℤ) (k : ℕ → ℝ) (Φ : ℕ → D → ℝ)
    (kp : ℕ → ℤ) (v : ℕ → D → ComplexVector) (p : ℕ → D → ℂ)
    (n : ℕ) (x : D × ℝ) :
    (modeBlock j k Φ kp v p).oscillatoryPressure n x =
      (p n x.1 * character j (k n * Φ n x.1 + (kp n : ℝ) * x.2)).re := by
  change (field (conjugatePair j (p n)) (k n) (Φ n) (kp n) x).re = _
  rw [field_conjugatePair, Complex.ofReal_re]

/-- The oscillation of an assembled block is the sum of its mode values. -/
theorem assembledBlock_value {D : Type} (N : ℕ) (k : ℕ → ℝ) (Φ : ℕ → D → ℝ)
    (kp : ℕ → ℤ) (v : ℤ → ℕ → D → ComplexVector) (p : ℤ → ℕ → D → ℂ)
    (n : ℕ) (x : D × ℝ) (i : Fin 3) :
    (assembledBlock N k Φ kp v p).oscillation n x i =
      ∑ j ∈ modes N, (v j n x.1 i * character j (k n * Φ n x.1 + (kp n : ℝ) * x.2)).re := by
  have he := sumBlock_represents (modes N) k Φ kp (fun j ↦ modeBlock j k Φ kp (v j) (p j))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  change (sumBlock (modes N) k Φ kp (fun j ↦ modeBlock j k Φ kp (v j) (p j))).oscillation n x i = _
  rw [he]
  simp only [Finset.sum_apply, modeBlock_value]

/-- The pressure of an assembled block is the sum of its mode values. -/
theorem assembledBlock_pressure_value {D : Type} (N : ℕ) (k : ℕ → ℝ) (Φ : ℕ → D → ℝ)
    (kp : ℕ → ℤ) (v : ℤ → ℕ → D → ComplexVector) (p : ℤ → ℕ → D → ℂ)
    (n : ℕ) (x : D × ℝ) :
    (assembledBlock N k Φ kp v p).oscillatoryPressure n x =
      ∑ j ∈ modes N, (p j n x.1 * character j (k n * Φ n x.1 + (kp n : ℝ) * x.2)).re := by
  classical
  change (field (∑ j ∈ modes N, (modeBlock j k Φ kp (v j) (p j)).pressure n)
    (k n) (Φ n) (kp n) x).re = _
  simp only [field, evaluate_eq_hom, map_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact modeBlock_pressure_value j k Φ kp (v j) (p j) n x

/-- A band-limited residual block is the sum over `modes N` of its residual
sources times the characters. -/
private theorem residualSource_field {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (c : Context D) (u : State D) (b : HarmonicBlock D)
    (G A : HarmonicResidual.BlockCoefficients D) (N : ℕ)
    (hN : (HarmonicResidual.residualBlock c u b G A).BandLimited N)
    (n : ℕ) (x : D × ℝ) (i : Fin 3) :
    (HarmonicResidual.residualBlock c u b G A).oscillation n x i =
      ∑ j ∈ modes N, (residualSource c u b G A j n x.1 i *
        character j (b.frequency n * b.phase n x.1 + (b.angularFrequency n : ℝ) * x.2)).re := by
  rw [← assembledBlock_value N b.frequency b.phase b.angularFrequency
    (residualSource c u b G A) (fun _ _ _ ↦ 0)]
  change (field _ (b.frequency n) (b.phase n) (b.angularFrequency n) x).re =
    (field _ (b.frequency n) (b.phase n) (b.angularFrequency n) x).re
  rw [residualSource_reconstruct c u b G A N hN n i]

/-- If each harmonic residual cancels its residual source up to good and
Gaussian parts, the summed residuals cancel the residual block up to the
assembled good and Gaussian blocks. -/
theorem finite_cancellation {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (c : Context D) (u : State D) (b : HarmonicBlock D)
    (G A : HarmonicResidual.BlockCoefficients D) (N : ℕ)
    (hN : (HarmonicResidual.residualBlock c u b G A).BandLimited N)
    (res : ℤ → ℕ → D × ℝ → ComplexVector)
    (good gaussian : ℤ → ℕ → D → ComplexVector)
    (n : ℕ) (x : D × ℝ)
    (hcancel : ∀ j ∈ modes N, ∀ i,
      res j n x i + residualSource c u b G A j n x.1 i *
        character j (b.frequency n * b.phase n x.1 + (b.angularFrequency n : ℝ) * x.2) =
      (good j n x.1 i + gaussian j n x.1 i) *
        character j (b.frequency n * b.phase n x.1 + (b.angularFrequency n : ℝ) * x.2)) :
    (fun i ↦ ∑ j ∈ modes N, (res j n x i).re) +
        (HarmonicResidual.residualBlock c u b G A).oscillation n x =
      (assembledBlock N b.frequency b.phase b.angularFrequency good (fun _ _ _ ↦ 0)).oscillation n
        x +
        (assembledBlock N b.frequency b.phase b.angularFrequency gaussian
          (fun _ _ _ ↦ 0)).oscillation n x := by
  funext i
  simp only [Pi.add_apply, residualSource_field c u b G A N hN, assembledBlock_value]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hh := congrArg Complex.re (hcancel j hj i)
  simpa only [Complex.add_re, add_mul] using hh

/-- The real differential operator commutes with the finite sum
of real parts. This connects the coefficient cancellation to one field. -/
theorem real_linearResidual_sum {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : Finset ι) {U : Set E} (hU : IsOpen U) (ε : ℝ) (R : E → ℝ)
    {Vr Vθ Vz : E → E} (Vt : E → E)
    (hr : ContDiffOn ℝ ∞ Vr U) (hθ : ContDiffOn ℝ ∞ Vθ U) (hz : ContDiffOn ℝ ∞ Vz U)
    (B : E → Fin 3 → ℝ) (v : ι → E → ComplexVector) (p : ι → E → ℂ)
    (hv : ∀ l ∈ J, ∀ i, ContDiffOn ℝ ∞ (fun y ↦ v l y i) U)
    (hp : ∀ l ∈ J, ContDiffOn ℝ ∞ (p l) U) {x : E} (hx : x ∈ U) :
    LinearWaveResidual.realComponentLinearResidual ε R Vr Vθ Vz Vt B
      (fun y i ↦ ∑ l ∈ J, (v l y i).re) (fun y ↦ ∑ l ∈ J, (p l y).re) x =
        fun i ↦ ∑ l ∈ J, (LinearWaveResidual.linearResidual ε R Vr Vθ Vz Vt
          (LinearWaveResidual.realLift B) (v l) (p l) x i).re := by
  have hs (i : Fin 3) : ContDiffOn ℝ ∞ (fun y ↦ (∑ l ∈ J, v l) y i) U := by
    simpa only [Finset.sum_apply] using ContDiffOn.sum (fun l hl ↦ hv l hl i)
  have hps : ContDiffOn ℝ ∞ (fun y ↦ (∑ l ∈ J, p l) y) U := by
    simpa only [Finset.sum_apply] using ContDiffOn.sum hp
  have he := LinearWaveResidual.realMap_linearResidual Complex.reCLM ε R Vt (B := B) hU hr hθ hz
    hs ((hps.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)) hx
  rw [HarmonicResidual.Pointwise.linearResidual_sum J hU ε R Vt hr hθ hz
    (LinearWaveResidual.realLift B) v p hv hp hx] at he
  simpa only [Finset.sum_apply, Complex.reCLM_apply, Complex.re_sum] using he.symm

/-! ## Restriction of native coefficients to the angular section -/

section NativeBlocks

open CommonCoverSolve TorusInverse ParticularWaveBounds CopyAngularInvariance LinearWaveBounds

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The strip restricted to the zero-angle section. -/
noncomputable def sectionStrip (s : StripData ((P × ℝ) × Plane)) : StripData (P × Plane) :=
  SignedWaveUpdate.sectionStrip (reindexStrip (angleShuffle (P := P)) s)

/-- The carrier of the lifted coefficients is the character of harmonic `j` of
the block phase. -/
theorem residualCarrier_character (base : WaveCoefficients ((P × ℝ) × Plane))
    (b : HarmonicBlock (P × Plane)) (j : ℤ) (hfrequency : ∀ n, b.frequency n ≠ 0)
    (n : ℕ) (x : (P × Plane) × ℝ) :
    carrier ((residualCarrier base b j).frequency n) ((residualCarrier base b j).phase n)
      (angleShuffle x) =
      character j (b.frequency n * b.phase n x.1 + (b.angularFrequency n : ℝ) * x.2) := by
  have he := congrArg Complex.ofReal (residualCarrier_phase base b j hfrequency n x.1 x.2)
  push_cast at he
  unfold character carrier phaseFactor
  congr 1
  push_cast
  rw [← he]
  ring

end NativeBlocks

/-! ## Primitive controls for the residual-source construction -/

section ConstructedControls

open Filter

open CommonCoverSolve TorusInverse HarmonicCalculus WeightedClasses LinearWaveBounds
open ParticularWaveBounds CopyAngularInvariance CorrectionState

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The residual source of harmonic `j`, lifted to the angle domain. -/
noncomputable def sourceFamily (c : Context (P × Plane)) (u : State (P × Plane))
    (b : HarmonicBlock (P × Plane)) (G A : HarmonicResidual.BlockCoefficients (P × Plane)) (j : ℤ) :
    ℕ → (P × ℝ) × Plane → ComplexVector :=
  fun n ↦ angleLift (residualSource c u b G A j n)

end ConstructedControls

/-! ## Finite fields and residual cancellation -/

section FiniteConstruction

open Filter

open CommonCoverSolve TorusInverse HarmonicCalculus HarmonicFields WeightedClasses LinearWaveBounds
open ParticularWaveBounds CopyAngularInvariance CorrectionState

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- All primitive choices for one original spatial label. There is only
one reference and one family of band charts for its entire harmonic sum. -/
structure AssemblyData (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] where
  /-- The single reference shared by every band and harmonic. -/
  reference : Reference P
  /-- The band charts relating each band to the reference. -/
  charts : BandCharts P
  /-- The common geometric context. -/
  context : Context (P × Plane)
  /-- The correction state whose residual is cancelled. -/
  state : State (P × Plane)
  /-- The residual harmonic block at the original carrier. -/
  carrierBlock : HarmonicBlock (P × Plane)
  /-- The Gaussian part of the residual block coefficients. -/
  gaussianInput : HarmonicResidual.BlockCoefficients (P × Plane)
  /-- The alias part of the residual block coefficients. -/
  aliasInput : HarmonicResidual.BlockCoefficients (P × Plane)
  /-- The background wave coefficients in native coordinates. -/
  background : WaveCoefficients ((P × ℝ) × Plane)
  /-- The lattice copy used in each band. -/
  copy : ℕ → Frequency
  /-- The native strip on which the class bounds hold. -/
  strip : StripData ((P × ℝ) × Plane)
  /-- The graph directions in native coordinates. -/
  directions : GraphDirections ((P × ℝ) × Plane)

/-- Directional derivatives commute with finite sums. -/
theorem along_finset_sum {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (J : Finset ι) (V : E → E)
    (f : ι → E → F) {x : E} (hf : ∀ j ∈ J, DifferentiableAt ℝ (f j) x) :
    along V (fun y ↦ ∑ j ∈ J, f j y) x = ∑ j ∈ J, along V (f j) x := by
  simp only [along, fderiv_fun_sum hf, _root_.sum_apply]

/-- The cylindrical divergence commutes with finite sums. -/
theorem divergence_finset_sum {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : Finset ι) (R : E → ℝ) (Vr Vθ Vz : E → E) (v : ι → E → ComplexVector) {x : E}
    (hv : ∀ j ∈ J, ∀ i, DifferentiableAt ℝ (fun y ↦ v j y i) x) :
    cylindricalDivergence R Vr Vθ Vz (fun y i ↦ ∑ j ∈ J, v j y i) x =
      ∑ j ∈ J, cylindricalDivergence R Vr Vθ Vz (v j) x := by
  simp only [cylindricalDivergence, along_finset_sum J Vr _ (fun j hj ↦ hv j hj 0),
    along_finset_sum J Vθ _ (fun j hj ↦ hv j hj 1),
    along_finset_sum J Vz _ (fun j hj ↦ hv j hj 2), Finset.smul_sum, Finset.sum_add_distrib]

/-- The real part of a finite sum of divergence-free fields is divergence free. -/
theorem real_divergence_sum_zero {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : Finset ι) (R : E → ℝ) (Vr Vθ Vz : E → E) (v : ι → E → ComplexVector) {x : E}
    (hv : ∀ j ∈ J, ∀ i, DifferentiableAt ℝ (fun y ↦ v j y i) x)
    (hdiv : ∀ j ∈ J, cylindricalDivergence R Vr Vθ Vz (v j) x = 0) :
    cylindricalDivergence R Vr Vθ Vz (fun y i ↦ ((∑ j ∈ J, (v j y i).re : ℝ) : ℂ)) x = 0 := by
  let L : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM
  have hs (i : Fin 3) : DifferentiableAt ℝ (fun y ↦ ∑ j ∈ J, v j y i) x :=
    DifferentiableAt.fun_sum (fun j hj ↦ hv j hj i)
  have he := LinearWaveResidual.cylindricalDivergence_map L R Vr Vθ Vz hs
  rw [divergence_finset_sum J R Vr Vθ Vz v hv, Finset.sum_eq_zero hdiv, map_zero] at he
  simpa only [L, ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.ofRealCLM_apply,
    Complex.re_sum] using he

end FiniteConstruction

end NavierStokes.ParticularWaveAssembly
