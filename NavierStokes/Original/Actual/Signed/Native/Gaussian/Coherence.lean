/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Actual.Signed.Coherence

/-!
# Chart coherence of the signed Gaussian error

The differentiated native cutoff is transported by the chart change before the copy sum is taken.
The source complement is kept, and the same copy index is used on both bands. The Gaussian block,
the conjugate-pair Fourier field with its full angular variable, then transforms with the weight
`bandVelocityScale ^ 2 * bandScale`. This is the Gaussian part of the chart compatibility of
Section 8.7 for the signed waves.

## Main results

* `gaussian_transport`: the global Gaussian term transforms between bands.
* `gaussianBlock_transport`: the Gaussian block transforms with the weight
  `bandVelocityScale ^ 2 * bandScale`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 8.7: the agreement of the constructions between charts.
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.SelectedSignedStageControls (SignedLabel)

noncomputable section

namespace NavierStokes.SelectedSignedGaussianCoherence

open Set Function Filter HarmonicCalculus LinearWaveBounds
open CorrectionState CorrectionStep GaugeStateCoherence
open CorrectionInitialization CorrectionInitialization.SelectedPrimary
open scoped Topology ContDiff

section EquivariantCutoff

variable {D E I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An invertible chart transports the fast derivative of the cutoff, including the totalized
derivative at nonsmooth points. -/
private theorem fast_cutoff_equiv (e : D ≃L[ℝ] E)
    (d : GraphDirections D) (dr : GraphDirections E)
    (a : PeriodizedWaveBounds.CopyData D I) (b : PeriodizedWaveBounds.CopyData E I)
    (n m : ℕ) (rate : ℝ) (i : I) (x : D)
    (hcutoff : a.cutoff n i = fun y ↦ b.cutoff m i (e y))
    (hfast : e (d.fastField n x) = rate • dr.fastField m (e x)) :
    d.fastDerivative (fun j ↦ a.cutoff j i) n x =
      rate * dr.fastDerivative (fun j ↦ b.cutoff j i) m (e x) := by
  have he := PhysicalResidualNaturality.along_pull e 1 rate
    (d.fastField n) (dr.fastField m) (b.cutoff m i) x hfast
  simp only [one_mul, smul_eq_mul] at he
  simpa only [GraphDirections.fastDerivative, hcutoff] using he

/-- Transport of the periodized Gaussian error through an invertible chart. Only copies with a
nonzero differentiated reference cutoff need an amplitude comparison. -/
private theorem globalGaussian_equiv (e : D ≃L[ℝ] E)
    (d : GraphDirections D) (dr : GraphDirections E)
    (a : PeriodizedWaveBounds.CopyData D I) (b : PeriodizedWaveBounds.CopyData E I)
    (n m : ℕ) (rate c : ℝ) (x : D)
    (hcutoff : ∀ i, a.cutoff n i = fun y ↦ b.cutoff m i (e y))
    (hfast : e (d.fastField n x) = rate • dr.fastField m (e x))
    (hamplitude : ∀ i, dr.fastDerivative (fun j ↦ b.cutoff j i) m (e x) ≠ 0 →
      a.amplitude n i x = c • b.amplitude m i (e x))
    (hsource : a.source n x = (rate * c) • b.source m (e x)) :
    a.globalGaussian d n x = (rate * c) • b.globalGaussian dr m (e x) := by
  have htail (i : I) : a.localTail d n i x =
      (rate * c) • b.localTail dr m i (e x) := by
    unfold PeriodizedWaveBounds.CopyData.localTail
    rw [fast_cutoff_equiv e d dr a b n m rate i x (hcutoff i) hfast]
    by_cases hz : dr.fastDerivative (fun j ↦ b.cutoff j i) m (e x) = 0
    · simp only [hz, mul_zero, zero_smul, smul_zero]
    · rw [hamplitude i hz, smul_smul, smul_smul]
      congr 1
      ring
  have hsum : a.globalTail d n x = (rate * c) • b.globalTail dr m (e x) := by
    change (∑' i, a.localTail d n i x) = (rate * c) • ∑' i, b.localTail dr m i (e x)
    calc
      _ = ∑' i, (rate * c) • b.localTail dr m i (e x) := tsum_congr htail
      _ = _ := tsum_const_smul'' (rate * c)
  have hcut : a.cutoffSum n x = b.cutoffSum m (e x) :=
    tsum_congr (fun i ↦ congrFun (hcutoff i) x)
  rw [PeriodizedWaveBounds.CopyData.globalGaussian, hsum, hcut, hsource]
  simp only [PeriodizedWaveBounds.CopyData.globalGaussian, smul_add, smul_smul]
  congr 1
  congr 1
  ring

end EquivariantCutoff

section FourierField

variable {B N0 : ℕ}

/-- The Gaussian block at angle `theta`, as the real part of the zero-angle periodized error times
its Fourier character. -/
private theorem gaussianBlock_formula
    (l : SelectedSignedStageControls.SignedLabel B N0)
    (s : WeightedClasses.StripData LocalSignedRequest.Point)
    (request : ℕ → LocalSignedRequest.Point × ℝ → Vec2)
    (n : ℕ) (x : LocalSignedRequest.Point) (theta : ℝ) (i : Fin 3) :
    ((SelectedSignedStageControls.parameters l).gaussianBlock s request).oscillation n (x,theta) i =
      (((SelectedSignedStageControls.parameters l).copyData s request).globalGaussian
        (SelectedSignedStageControls.directions B) n (x,0) i *
        HarmonicFields.character 1
          ((chartCoefficients l.2 l.1).frequency n * (chartCoefficients l.2 l.1).phase n (x,0) +
            (((SelectedSignedStageControls.parameters l).angularFrequency n : ℤ) : ℝ) *
              theta)).re :=
  SignedWaveUpdate.coefficientBlock_velocity _ _ _ _ _ n (x,theta) i

/-- The Gaussian block transforms with the same factor as its zero-angle coefficient. -/
private theorem gaussianBlock_field_transport
    (l : SelectedSignedStageControls.SignedLabel B N0)
    (s : WeightedClasses.StripData LocalSignedRequest.Point)
    (request : ℕ → LocalSignedRequest.Point × ℝ → Vec2)
    (n m k : ℕ) (hi : CommonWindow.index h n + k = CommonWindow.index h m)
    (x : LocalSignedRequest.Point) (theta a : ℝ) (i : Fin 3)
    (hg : ((SelectedSignedStageControls.parameters l).copyData s request).globalGaussian
        (SelectedSignedStageControls.directions B) n (x, 0) =
      a • ((SelectedSignedStageControls.parameters l).copyData s request).globalGaussian
        (SelectedSignedStageControls.directions B) m (bandChartEquiv h n m k x, 0)) :
    ((SelectedSignedStageControls.parameters l).gaussianBlock s request).oscillation n (x,theta) i =
      a * ((SelectedSignedStageControls.parameters l).gaussianBlock s request).oscillation
        m (bandChartEquiv h n m k x,theta) i := by
  rw [gaussianBlock_formula, gaussianBlock_formula, hg]
  have hp := SelectedInitialCoherence.block_phase_band l n m k hi x
  change (chartCoefficients l.2 l.1).frequency n * (chartCoefficients l.2 l.1).phase n (x,0) =
    (chartCoefficients l.2 l.1).frequency m *
      (chartCoefficients l.2 l.1).phase m (bandChartEquiv h n m k x,0) at hp
  rw [hp]
  rw [show (SelectedSignedStageControls.parameters l).angularFrequency n =
    (SelectedSignedStageControls.parameters l).angularFrequency m from rfl]
  simp only [Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

end FourierField

section Transport

open SelectedSignedCoherence

variable {B N0 : ℕ}

/-- The periodized Gaussian error transforms with `bandVelocityScale ^ 2 * bandScale` once the
request does. The same native copy and cutoff occur on both sides. -/
private theorem gaussian_transport_of_request (l : SignedLabel B N0) (u : State Point)
    (n m k : ℕ) (hi : CommonWindow.index h n + k = CommonWindow.index h m)
    (x : SelectedSignedCoherence.FullPoint)
    (hR : request B u n x = coefficientWeight n m ^ 2 • request B u m (chart n m k x)) :
    (copies l u).globalGaussian (SelectedSignedStageControls.directions B) n x =
      (bandVelocityScale h n m * bandVelocityScale h n m * bandScale n m) •
        (copies l u).globalGaussian (SelectedSignedStageControls.directions B) m
        (chart n m k x) := by
  have he := globalGaussian_equiv (chart n m k)
    (SelectedSignedStageControls.directions B) (SelectedSignedStageControls.directions B)
    (copies l u) (copies l u) n m (clockWeight n m) (bandVelocityScale h n m) x
    (fun copy ↦ funext (fun y ↦ cutoff_transport l n m k hi copy y))
    (chart_fast n m k hi x)
    (fun copy _ ↦ raw_amplitude_of_request l u n m k hi copy x hR)
    (by change (0 : ComplexVector) = _ • 0; simp only [smul_zero])
  have hw : clockWeight n m * bandVelocityScale h n m =
      bandVelocityScale h n m * bandVelocityScale h n m * bandScale n m := by
    rw [clockWeight_eq]
    ring
  simpa only [hw] using he

/-- The periodized Gaussian error transforms with `bandVelocityScale ^ 2 * bandScale` on the slow
overlap, from the coherence of the incoming state alone. -/
private theorem gaussian_transport (l : SignedLabel B N0) (u : State Point)
    (H : MeanStateRegularity.PrimitiveData SelectedInitialization.geometry.region
      SelectedInitialization.geometry.patch.a SelectedInitialization.geometry.patch.b
        (commonContext B) u)
    (hfixed : (VariableGaugeMean.reconstructState SelectedInitialization.geometry.gauge
      (commonContext B) u).pressure = u.pressure)
    (n m k : ℕ) (hi : CommonWindow.index h n + k = CommonWindow.index h m)
    (HS : PhysicalResidualNaturality.StateOn
      (PhysicalMeanDomain.slowDomain (SelectedInitialCoherence.overlap n m))
      (bandChartEquiv h n m k) (bandVelocityScale h n m) (bandScale n m) u u n m)
    (x : SelectedSignedCoherence.FullPoint) (hx : x.1.2.1 ∈ SelectedInitialCoherence.overlap n m) :
    (copies l u).globalGaussian (SelectedSignedStageControls.directions B) n x =
      (bandVelocityScale h n m * bandVelocityScale h n m * bandScale n m) •
        (copies l u).globalGaussian (SelectedSignedStageControls.directions B) m (chart n m k x) :=
  gaussian_transport_of_request l u n m k hi x
    (fullRequest_transport u H hfixed n m k hi HS x hx)

/-- The Gaussian component of `WaveOn` for the signed Fourier block, on all radial and free
auxiliary fibers and at every angle. -/
theorem gaussianBlock_transport (l : SignedLabel B N0) (u : State Point)
    (H : MeanStateRegularity.PrimitiveData SelectedInitialization.geometry.region
      SelectedInitialization.geometry.patch.a SelectedInitialization.geometry.patch.b
        (commonContext B) u)
    (hfixed : (VariableGaugeMean.reconstructState SelectedInitialization.geometry.gauge
      (commonContext B) u).pressure = u.pressure)
    (n m k : ℕ) (hi : CommonWindow.index h n + k = CommonWindow.index h m)
    (HS : PhysicalResidualNaturality.StateOn
      (PhysicalMeanDomain.slowDomain (SelectedInitialCoherence.overlap n m))
      (bandChartEquiv h n m k) (bandVelocityScale h n m) (bandScale n m) u u n m)
    (x : Point) (hx : x ∈ PhysicalMeanDomain.slowDomain (SelectedInitialCoherence.overlap n m))
    (theta : ℝ) (i : Fin 3) :
    ((SelectedSignedStageControls.parameters l).gaussianBlock SelectedInitialization.geometry.strip
      (request B u)).oscillation n (x,theta) i =
      (bandVelocityScale h n m * bandVelocityScale h n m * bandScale n m) *
        ((SelectedSignedStageControls.parameters l).gaussianBlock
          SelectedInitialization.geometry.strip
          (request B u)).oscillation m (bandChartEquiv h n m k x,theta) i := by
  apply gaussianBlock_field_transport l SelectedInitialization.geometry.strip (request B u)
    n m k hi x theta _ i
  exact gaussian_transport l u H hfixed n m k hi HS (x,0) hx

end Transport

end NavierStokes.SelectedSignedGaussianCoherence
