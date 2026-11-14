/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Torus.Harmonics.Residual.Linear
import NavierStokes.Waves.Curl.ClassBounds
import NavierStokes.Waves.Gaussian.TailFlat

/-!
# Weighted bounds for the linear wave remainder

Proposition 9.1 gives the class bounds for a harmonic built by a curl.
The linearized residual splits into the principal operator (9.1),
which the amplitude equation (7.5) cancels, and the remainder (9.2). Every
term of the remainder lies in `W_{α+1/2-3κ}`, uniformly in the band, and the
curl correction `r_m` of Lemma 7.7 lies in `W_{α+1/2-κ}`. The pulse cutoff
`ψ` leaves the two terms `(1 - ψ) f_m + ψ' t_m` of (7.40), which are kept as
an explicit field and estimated in `GaussianTailFlat`. Radial graph
differentiation, axial rescaling and the fast direction are kept explicit.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 9.1: the remainder (9.2) beyond the principal operator (9.1), with the cutoff
  terms of (7.40) kept apart.
-/

noncomputable section

namespace NavierStokes.LinearWaveBounds

open WeightedClasses HarmonicCalculus Set Filter
open scoped ContDiff Topology BigOperators

variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The band parameter `ε` is bounded by `ε ^ 1`. -/
theorem band_epsilon (s : StripData D) : BandBound s 1 s.epsilon := by
  simpa only [Real.rpow_one] using bandBound_rpow s 1

/-- Raw direction data. Its numerical and class hypotheses are separate. -/
structure GraphDirections (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] where
  /-- The radial chart direction. -/
  radial : D
  /-- The auxiliary direction carrying the graph correction of the radial field. -/
  auxiliary : D
  /-- The axial chart direction, before the rescaling by `ε`. -/
  axial : D
  /-- The angular chart direction. -/
  angular : D
  /-- The slow-time direction. -/
  slow : D
  /-- The fast pulse direction, before scaling. -/
  fast : D
  /-- The band-dependent size of the graph correction in the radial field. -/
  radialScale : ℕ → ℝ
  /-- The band-dependent scale of the fast pulse direction. -/
  fastScale : ℕ → ℝ
  /-- The profile multiplying the auxiliary direction in the radial field. -/
  radialProfile : D → ℝ

namespace GraphDirections

/-- The graph radial direction `D_r`, the radial vector plus the auxiliary correction. -/
noncomputable def radialField (d : GraphDirections D) (n : ℕ) (x : D) : D :=
  d.radial + d.radialScale n • (d.radialProfile x • d.auxiliary)

/-- The rescaled axial direction `ε ∂_z`. -/
noncomputable def axialField (d : GraphDirections D) (s : StripData D) (n : ℕ) (_ : D) : D :=
  s.epsilon n • d.axial

/-- The fast pulse direction, scaled by `fastScale`. -/
noncomputable def fastField (d : GraphDirections D) (n : ℕ) (_ : D) : D :=
  d.fastScale n • d.fast

/-- Differentiation along the fast pulse direction. -/
noncomputable def fastDerivative (d : GraphDirections D) (f : ℕ → D → E) : ℕ → D → E :=
  fun n ↦ along (d.fastField n) (f n)

end GraphDirections

/-- Families of phase, base, velocity and pressure coefficients, indexed by the band. -/
structure WaveCoefficients (D : Type*) where
  /-- The cylindrical radius `R`. -/
  radius : ℕ → D → ℝ
  /-- The radial component `b` of the base flow. -/
  radialBase : ℕ → D → ℝ
  /-- The angular frequency `F` of the base flow, whose angular velocity is `R F`. -/
  frequencyBase : ℕ → D → ℝ
  /-- The axial component `G` of the base flow. -/
  axialBase : ℕ → D → ℝ
  /-- The phase `Φ` of the harmonic. -/
  phase : ℕ → D → ℝ
  /-- The complex velocity amplitude of the harmonic. -/
  amplitude : ℕ → D → ComplexVector
  /-- The complex pressure amplitude of the harmonic. -/
  pressure : ℕ → D → ℂ
  /-- The phase frequency `ν` of each band. -/
  frequency : ℕ → ℝ

namespace WaveCoefficients

/-- The phase normal `n_Φ` of (7.4). -/
noncomputable def normal (a : WaveCoefficients D) (s : StripData D) (d : GraphDirections D)
    (n : ℕ) : D → ℝ^3 :=
  phaseNormal (a.radius n) (d.radialField n) (fun _ ↦ d.angular) (d.axialField s n) (a.phase n)

/-- The phase transport defect `E` of (7.9). -/
noncomputable def defect (a : WaveCoefficients D) (s : StripData D) (d : GraphDirections D)
    (n : ℕ) : D → ℝ :=
  LinearWaveResidual.materialPhaseDefect (a.radius n) (a.radialBase n) (a.frequencyBase n)
    (a.axialBase n) (d.radialField n) (fun _ ↦ d.angular) (d.axialField s n)
    (LinearWaveResidual.timeDirection (s.epsilon n) (d.fastField n) (fun _ ↦ d.slow)) (a.phase n)

/-- The linearization remainder (9.2). -/
noncomputable def remainder (a : WaveCoefficients D) (s : StripData D) (d : GraphDirections D)
    (n : ℕ) : D → ComplexVector :=
  LinearWaveResidual.remainder (s.epsilon n) (a.frequency n) (a.radius n) (a.radialBase n)
    (a.frequencyBase n) (a.axialBase n) (d.radialField n) (fun _ ↦ d.angular)
    (d.axialField s n) (d.fastField n) (fun _ ↦ d.slow) (a.phase n) (a.amplitude n) (a.pressure n)

/-- The principal amplitude-pressure operator (9.1) applied to the amplitude and pressure. -/
noncomputable def principal (a : WaveCoefficients D) (s : StripData D) (d : GraphDirections D)
    (n : ℕ) : D → ComplexVector :=
  LinearWaveResidual.principal (s.epsilon n) (a.frequency n) (a.radius n) (a.frequencyBase n)
    (a.axialBase n) (d.radialField n) (fun _ ↦ d.angular) (d.axialField s n) (d.fastField n)
    (a.phase n) (a.amplitude n) (a.pressure n)

/-- The principal operator (9.1) applied to a velocity amplitude with zero pressure. -/
noncomputable def principalVelocity (a : WaveCoefficients D) (s : StripData D)
    (d : GraphDirections D)
    (f : ℕ → D → ComplexVector) (n : ℕ) : D → ComplexVector :=
  LinearWaveResidual.principal (s.epsilon n) (a.frequency n) (a.radius n) (a.frequencyBase n)
    (a.axialBase n) (d.radialField n) (fun _ ↦ d.angular) (d.axialField s n) (d.fastField n)
    (a.phase n) (f n) (fun _ ↦ 0)

/-- Add a velocity amplitude to the coefficients. -/
noncomputable def addAmplitude (a : WaveCoefficients D) (f : ℕ → D → ComplexVector) :
    WaveCoefficients D := {a with amplitude := fun n x ↦ a.amplitude n x + f n x}

/-- Multiply the amplitude and pressure by the pulse cutoff `ψ`. -/
noncomputable def withCutoff (a : WaveCoefficients D) (ψ : ℕ → D → ℝ) : WaveCoefficients D :=
  { a with
    amplitude := fun n x ↦ ψ n x • a.amplitude n x
    pressure := fun n x ↦ (ψ n x : ℂ) * a.pressure n x }

/-- The retained coefficient after cutoff and exact-curl correction.
The two slot tails are not included in this definition. -/
noncomputable def goodCoefficient (a : WaveCoefficients D) (s : StripData D)
    (d : GraphDirections D) (ψ : ℕ → D → ℝ) (f : ℕ → D → ComplexVector)
    (n : ℕ) (x : D) : ComplexVector :=
  a.principalVelocity s d f n x + ((a.withCutoff ψ).addAmplitude f).remainder s d n x

/-- The linearized Navier-Stokes residual of the harmonic `a e^{i k Φ}` with its pressure. -/
noncomputable def harmonicResidual (a : WaveCoefficients D) (s : StripData D)
    (d : GraphDirections D)
    (n : ℕ) : D → ComplexVector :=
  LinearWaveResidual.linearResidual (s.epsilon n) (a.radius n) (d.radialField n)
      (fun _ ↦ d.angular)
    (d.axialField s n) (LinearWaveResidual.timeDirection (s.epsilon n) (d.fastField n)
        (fun _ ↦ d.slow))
    (LinearWaveResidual.complexBase (a.radius n) (a.radialBase n) (a.frequencyBase n)
        (a.axialBase n))
    (vectorMode (a.frequency n) (a.phase n) (a.amplitude n))
    (mode (a.frequency n) (a.phase n) (a.pressure n))

end WaveCoefficients

namespace WaveCoefficients

/-- The coefficient error `r_m` from taking the curl of the normalized
harmonic vector potential. -/
noncomputable def curlCorrection (a : WaveCoefficients D) (s : StripData D)
    (d : GraphDirections D) (n : ℕ) : D → ComplexVector :=
  CurlClassBounds.curlRemainder (a.frequency n) (a.radius n) (d.radialField n)
    (fun _ ↦ d.angular) (d.axialField s n)
    (CurlClassBounds.coefficient (a.radius n) (d.radialField n) (fun _ ↦ d.angular)
      (d.axialField s n) (a.phase n) (a.amplitude n))

/-- The vector potential `C_m e^{i k Φ}` of (7.38). -/
noncomputable def curlPotential (a : WaveCoefficients D) (s : StripData D)
    (d : GraphDirections D) (n : ℕ) : D → ComplexVector :=
  CurlClassBounds.vectorPotential (a.frequency n) (a.radius n) (d.radialField n)
    (fun _ ↦ d.angular) (d.axialField s n) (a.phase n) (a.amplitude n)

/-- The cutoff coefficients with the curl correction added to the amplitude. -/
noncomputable def corrected (a : WaveCoefficients D) (s : StripData D)
    (d : GraphDirections D) (ψ : ℕ → D → ℝ) : WaveCoefficients D :=
  (a.withCutoff ψ).addAmplitude ((a.withCutoff ψ).curlCorrection s d)

/-- The retained coefficient for the curl correction of the cutoff amplitude. -/
noncomputable def constructedGood (a : WaveCoefficients D) (s : StripData D)
    (d : GraphDirections D) (ψ : ℕ → D → ℝ) : ℕ → D → ComplexVector :=
  a.goodCoefficient s d ψ ((a.withCutoff ψ).curlCorrection s d)

end WaveCoefficients

/-- The inclusion of `ℂ` as the `i`-th component of a complex three-vector. -/
noncomputable def insertComponent (i : Fin 3) : ℂ →L[ℝ] ComplexVector :=
  ContinuousLinearMap.pi fun j ↦ if j = i then ContinuousLinearMap.id ℝ ℂ else 0

/-- The two excluded slot terms remain explicit fields. They are the
terms `ψ' t_m` and `(1 - ψ) f_m` of (7.40), whose Gaussian flatness is proved separately. -/
noncomputable def excludedSlotError (d : GraphDirections D) (ψ : ℕ → D → ℝ)
    (a source : ℕ → D → ComplexVector) : ℕ → D → ComplexVector := fun n x ↦
  d.fastDerivative ψ n x • a n x + (1 - ψ n x) • source n x

end NavierStokes.LinearWaveBounds
